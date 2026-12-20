/**
 * Scenes Part 1:
 *   - Hero ambient 3-sunflower visual
 *   - Chapter 0: Playable 3-Sunflower Card Game (real subsets, live conflict detection, exact optima)
 *   - Chapter 1: Exponential Growth Race & Constant 49a Record Progression Chart
 */
import {
  C,
  ManimCanvas,
  clamp01,
  drawArrow,
  drawGlowDot,
  drawGrid,
  drawLabel,
  drawRoundRect,
  hexAlpha,
  lerp,
  smooth,
  wirePills,
} from './manim_engine.js';

const SYM_COLORS = [C.blue, C.gold, C.teal, C.purple];
const SYM_NAMES = ['A', 'B', 'C', 'D'];

function findSunflower(masks) {
  const n = masks.length;
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      const core = masks[i] & masks[j];
      for (let k = j + 1; k < n; k++) {
        if ((masks[i] & masks[k]) === core && (masks[j] & masks[k]) === core) {
          return { triple: [masks[i], masks[j], masks[k]], core };
        }
      }
    }
  }
  return null;
}

/* ==========================================================================
   Hero Ambient Canvas: 3-Sunflower Morph (click to toggle sunflower vs free)
   ========================================================================== */
export function initHeroScene() {
  const canvas = document.getElementById('canvas-hero');
  if (!canvas) return;
  let showFree = false;
  let morph = 0;

  canvas.addEventListener('click', () => {
    showFree = !showFree;
  });

  new ManimCanvas(canvas, 220, (ctx, w, h, dt, elapsed) => {
    morph = lerp(morph, showFree ? 1 : 0, Math.min(1, dt * 6));
    const t = smooth(morph);

    // Subtle radial backdrop
    const cx = w * 0.5;
    const cy = h * 0.52;
    const grad = ctx.createRadialGradient(cx, cy, 10, cx, cy, Math.min(w, h) * 0.65);
    grad.addColorStop(0, hexAlpha(showFree ? C.green : C.yellow, 0.12));
    grad.addColorStop(1, 'rgba(0,0,0,0)');
    ctx.fillStyle = grad;
    ctx.fillRect(0, 0, w, h);

    // Three overlapping ellipses forming a 3-sunflower (t=0) that shift into unequal overlaps (t=1)
    const petalColors = [C.blue, C.gold, C.teal];
    const baseAngles = [-Math.PI / 2, Math.PI / 6, (5 * Math.PI) / 6];
    const rot = Math.sin(elapsed * 0.5) * 0.06;
    const rCenter = lerp(44, 34, t);
    const rx = lerp(58, 56, t);
    const ry = lerp(28, 36, t);

    for (let i = 0; i < 3; i++) {
      const ang = baseAngles[i] + rot + (i === 1 ? t * 0.35 : i === 2 ? -t * 0.25 : 0);
      const px = cx + Math.cos(ang) * rCenter;
      const py = cy + Math.sin(ang) * rCenter;

      ctx.save();
      ctx.translate(px, py);
      ctx.rotate(ang);
      ctx.beginPath();
      ctx.ellipse(0, 0, rx, ry, 0, 0, Math.PI * 2);
      ctx.fillStyle = hexAlpha(petalColors[i], 0.16);
      ctx.fill();
      ctx.strokeStyle = hexAlpha(petalColors[i], 0.85);
      ctx.lineWidth = 2;
      ctx.stroke();
      ctx.restore();
    }

    // Center core highlight
    const coreR = lerp(19, 8, t);
    ctx.save();
    ctx.beginPath();
    ctx.arc(cx, cy, coreR, 0, Math.PI * 2);
    ctx.fillStyle = hexAlpha(showFree ? C.green : C.yellow, lerp(0.42, 0.2, t));
    ctx.fill();
    ctx.strokeStyle = showFree ? C.green : C.yellow;
    ctx.lineWidth = 2;
    ctx.stroke();
    ctx.restore();

    // Left & right caption labels
    const leftX = Math.max(24, cx - 280);
    const rightX = Math.min(w - 24, cx + 280);
    if (w > 600) {
      drawLabel(ctx, showFree ? 'SUNFLOWER-FREE' : 'FORBIDDEN 3-SUNFLOWER', leftX, cy - 22, {
        color: showFree ? C.green : C.red,
        size: 12,
        weight: '700',
        font: 'JetBrains Mono, monospace',
      });
      drawLabel(
        ctx,
        showFree ? 'Unequal pairwise overlaps' : 'Identical yellow core,',
        leftX,
        cy + 2,
        { color: C.text, size: 13 }
      );
      drawLabel(
        ctx,
        showFree ? '→ allowed in the family!' : 'disjoint outer petals!',
        leftX,
        cy + 20,
        { color: C.muted, size: 12.5 }
      );

      drawLabel(ctx, 'Click diagram to morph', rightX, cy, {
        color: C.muted,
        size: 12,
        align: 'right',
        font: 'Inter, sans-serif',
      });
    } else {
      drawLabel(
        ctx,
        showFree ? 'SUNFLOWER-FREE (click to toggle)' : 'FORBIDDEN 3-SUNFLOWER (click to toggle)',
        cx,
        h - 18,
        {
          color: showFree ? C.green : C.red,
          size: 11.5,
          align: 'center',
          font: 'JetBrains Mono, monospace',
        }
      );
    }
  });
}

/* ==========================================================================
   Chapter 0: Playable 3-Sunflower Card Game
   ========================================================================== */
export function initChapter0(erasureData) {
  const canvas = document.getElementById('canvas-sunflower-game');
  const readout = document.getElementById('readout-ch0');
  if (!canvas) return;

  const optHands = erasureData?.ch0_optimal_hands || {
    n3: [0, 3, 5, 6, 7],
    n4: [0, 3, 5, 6, 11, 13, 14, 15],
  };

  let nBits = 4;
  let selected = new Set([3, 5, 6]); // Start with a valid 3-card hand!
  let rejectedMask = null;
  let conflictInfo = null; // { triple: [a,b,c], core: mask, flash: 1.0 }
  let cardRects = [];
  let hoverMask = -1;

  function updateReadout() {
    const target = nBits === 3 ? optHands.n3.length : optHands.n4.length;
    const count = selected.size;
    if (conflictInfo) {
      const coreStr = maskToLabel(conflictInfo.core, nBits);
      readout.textContent = `Hand: ${count}/${target} | 3-SUNFLOWER! Shared core = ${coreStr}`;
      readout.style.color = C.red;
    } else if (count >= target) {
      readout.textContent = `Hand: ${count}/${target} | OPTIMAL! Every triple has distinct overlaps`;
      readout.style.color = C.green;
    } else {
      readout.textContent = `Hand: ${count}/${target} | Valid so far — click cards to pack more!`;
      readout.style.color = C.blueA;
    }
  }

  function maskToLabel(mask, n) {
    if (mask === 0) return '∅';
    const parts = [];
    for (let i = 0; i < n; i++) {
      if ((mask >> i) & 1) parts.push(SYM_NAMES[i]);
    }
    return '{' + parts.join(',') + '}';
  }

  wirePills(['btn-ch0-n3', 'btn-ch0-n4'], (mode) => {
    nBits = mode === 'n3' ? 3 : 4;
    selected = new Set(nBits === 3 ? [3, 5, 6] : [3, 5, 6, 11]);
    conflictInfo = null;
    rejectedMask = null;
    updateReadout();
  });

  const btnOpt = document.getElementById('btn-ch0-opt');
  const btnClear = document.getElementById('btn-ch0-clear');
  if (btnOpt) {
    btnOpt.addEventListener('click', () => {
      selected = new Set(nBits === 3 ? optHands.n3 : optHands.n4);
      conflictInfo = null;
      rejectedMask = null;
      updateReadout();
    });
  }
  if (btnClear) {
    btnClear.addEventListener('click', () => {
      selected.clear();
      conflictInfo = null;
      rejectedMask = null;
      updateReadout();
    });
  }

  canvas.addEventListener('mousemove', (ev) => {
    const r = canvas.getBoundingClientRect();
    const mx = ev.clientX - r.left;
    const my = ev.clientY - r.top;
    hoverMask = -1;
    for (const c of cardRects) {
      if (mx >= c.x && mx <= c.x + c.w && my >= c.y && my <= c.y + c.h) {
        hoverMask = c.mask;
        break;
      }
    }
  });

  canvas.addEventListener('mouseleave', () => {
    hoverMask = -1;
  });

  canvas.addEventListener('click', (ev) => {
    const r = canvas.getBoundingClientRect();
    const mx = ev.clientX - r.left;
    const my = ev.clientY - r.top;
    for (const c of cardRects) {
      if (mx >= c.x && mx <= c.x + c.w && my >= c.y && my <= c.y + c.h) {
        const m = c.mask;
        if (selected.has(m)) {
          selected.delete(m);
          conflictInfo = null;
          rejectedMask = null;
        } else {
          const test = Array.from(selected).concat([m]);
          const sf = findSunflower(test);
          if (sf) {
            // Show the exact sunflower conflict without keeping the illegal card
            rejectedMask = m;
            conflictInfo = { triple: sf.triple, core: sf.core, flash: 1.0 };
          } else {
            selected.add(m);
            conflictInfo = null;
            rejectedMask = null;
          }
        }
        updateReadout();
        break;
      }
    }
  });

  updateReadout();

  new ManimCanvas(canvas, 390, (ctx, w, h, dt) => {
    if (conflictInfo) {
      conflictInfo.flash = Math.max(0.35, conflictInfo.flash - dt * 0.6);
    }

    const total = 1 << nBits;
    const cols = nBits === 3 ? 4 : 8;
    const rows = total / cols;
    const padX = 24;
    const topY = 44;
    const gridH = 210;
    const gap = 10;
    const cardW = (w - padX * 2 - gap * (cols - 1)) / cols;
    const cardH = (gridH - gap * (rows - 1)) / rows;

    // Header
    const target = nBits === 3 ? optHands.n3.length : optHands.n4.length;
    drawLabel(
      ctx,
      `All ${total} possible cards on ${nBits} symbols (click cards to add/remove — goal: ${target} cards)`,
      padX,
      22,
      { color: C.muted, size: 12.5 }
    );

    cardRects = [];
    for (let m = 0; m < total; m++) {
      const col = m % cols;
      const row = Math.floor(m / cols);
      const x = padX + col * (cardW + gap);
      const y = topY + row * (cardH + gap);
      cardRects.push({ mask: m, x, y, w: cardW, h: cardH });

      const inHand = selected.has(m);
      const inConflict = conflictInfo && conflictInfo.triple.includes(m);
      const isHover = hoverMask === m;

      drawRoundRect(ctx, x, y, cardW, cardH, 8);
      if (inConflict) {
        ctx.fillStyle = hexAlpha(C.red, 0.24 * conflictInfo.flash + 0.08);
        ctx.fill();
        ctx.strokeStyle = C.red;
        ctx.lineWidth = 2.2;
        ctx.stroke();
      } else if (inHand) {
        ctx.fillStyle = hexAlpha(C.green, 0.18);
        ctx.fill();
        ctx.strokeStyle = C.green;
        ctx.lineWidth = 2;
        ctx.stroke();
      } else {
        ctx.fillStyle = isHover ? '#1A2434' : '#0E141E';
        ctx.fill();
        ctx.strokeStyle = isHover ? C.blue : '#232C3B';
        ctx.lineWidth = 1.2;
        ctx.stroke();
      }

      // Draw colored symbol dots inside the card
      const dotR = Math.min(8, cardW * 0.1);
      const spacing = Math.min(22, (cardW - 14) / nBits);
      const startX = x + cardW / 2 - ((nBits - 1) * spacing) / 2;
      const dotY = y + cardH * 0.42;

      for (let b = 0; b < nBits; b++) {
        const bit = (m >> b) & 1;
        const dx = startX + b * spacing;
        const isCoreBit = inConflict && ((conflictInfo.core >> b) & 1);
        if (bit) {
          drawGlowDot(ctx, dx, dotY, dotR, isCoreBit ? C.yellow : SYM_COLORS[b], isCoreBit ? 10 : 4);
          if (isCoreBit) {
            ctx.save();
            ctx.strokeStyle = '#FFFFFF';
            ctx.lineWidth = 1.4;
            ctx.beginPath();
            ctx.arc(dx, dotY, dotR + 2.5, 0, Math.PI * 2);
            ctx.stroke();
            ctx.restore();
          }
        } else {
          ctx.save();
          ctx.strokeStyle = '#2A3548';
          ctx.lineWidth = 1.2;
          ctx.beginPath();
          ctx.arc(dx, dotY, dotR * 0.65, 0, Math.PI * 2);
          ctx.stroke();
          ctx.restore();
        }
      }

      drawLabel(ctx, maskToLabel(m, nBits), x + cardW / 2, y + cardH * 0.78, {
        color: inConflict ? C.red : inHand ? C.blueA : C.muted,
        size: Math.min(11.5, cardW * 0.16),
        align: 'center',
        font: 'JetBrains Mono, monospace',
      });
    }

    // Bottom Inspector Panel: live visual diagnosis of either the detected 3-sunflower or current valid hand
    const panelY = topY + gridH + 18;
    const panelH = h - panelY - 16;
    drawRoundRect(ctx, padX, panelY, w - padX * 2, panelH, 8);
    ctx.fillStyle = '#0D121B';
    ctx.fill();
    ctx.strokeStyle = conflictInfo ? hexAlpha(C.red, 0.65) : '#232C3B';
    ctx.lineWidth = 1.2;
    ctx.stroke();

    if (conflictInfo) {
      const [a, b, c] = conflictInfo.triple;
      const core = conflictInfo.core;
      drawLabel(
        ctx,
        `BLOCKED! Adding ${maskToLabel(rejectedMask, nBits)} completes a 3-sunflower:`,
        padX + 16,
        panelY + 24,
        { color: C.red, size: 13.5, weight: '600' }
      );
      drawLabel(
        ctx,
        `${maskToLabel(a, nBits)},  ${maskToLabel(b, nBits)},  ${maskToLabel(c, nBits)}   —   all 3 pairwise overlaps equal ${maskToLabel(core, nBits)} (yellow), petals are disjoint!`,
        padX + 16,
        panelY + 50,
        { color: C.text, size: 12.5, font: 'JetBrains Mono, monospace' }
      );
      drawLabel(
        ctx,
        'Notice: no symbol appears on exactly 2 of the 3 cards (in binary, bit columns 011, 101, 110 are forbidden!).',
        padX + 16,
        panelY + 76,
        { color: C.yellow, size: 12.5 }
      );
    } else {
      const count = selected.size;
      const rate = count > 0 ? Math.pow(count, 1 / nBits) : 0;
      drawLabel(
        ctx,
        count >= target
          ? `Optimal hand on ${nBits} symbols! Size f(${nBits}) = ${count} cards (naive root ${count}^(1/${nBits}) = ${rate.toFixed(4)}).`
          : `Current hand: ${count} cards (no 3-sunflower!). Try clicking another card — even the empty card ∅ is sneaky!`,
        padX + 16,
        panelY + 28,
        { color: count >= target ? C.green : C.blueA, size: 13.5, weight: '600' }
      );
      drawLabel(
        ctx,
        'Bitwise test: 3 cards form a 3-sunflower iff NO bit column has two 1s and one 0.',
        padX + 16,
        panelY + 58,
        { color: C.muted, size: 12.2 }
      );
    }
  });
}

/* ==========================================================================
   Chapter 1: Exponential Growth Race & World Record Progression
   ========================================================================== */
export function initChapter1(manifest) {
  const canvas = document.getElementById('canvas-growth-race');
  const slider = document.getElementById('slider-ch1-n');
  const valN = document.getElementById('val-ch1-n');
  const readout = document.getElementById('readout-ch1');
  if (!canvas) return;

  let mode = 'scale'; // 'scale' | 'history'
  let morph = 0;
  let nDim = slider ? parseInt(slider.value, 10) : 1000;

  const bench = manifest?.benchmarks || [];

  function updateReadout() {
    if (valN) valN.textContent = `n = ${nDim.toLocaleString()}`;
    const rCode = 1.570593862443117;
    const rT1 = 1.57075037;
    const rT2 = 1.5716898544700801;
    const ratioT1 = Math.pow(rT1 / rCode, nDim);
    const ratioT2 = Math.pow(rT2 / rCode, nDim);
    if (mode === 'scale') {
      readout.textContent = `At n=${nDim.toLocaleString()}: Trophy #1 is ${ratioT1.toFixed(2)}× larger, Trophy #2 is ${ratioT2 > 999 ? ratioT2.toExponential(2) : ratioT2.toFixed(2)}× larger than code.md`;
    } else {
      readout.textContent = `53 years of Constant 49a: 1.551 → 1.57075037 (Trophy #1) → 1.571689854470 (Trophy #2)`;
    }
  }

  wirePills(['btn-ch1-scale', 'btn-ch1-history'], (m) => {
    mode = m;
    updateReadout();
  });

  if (slider) {
    slider.addEventListener('input', () => {
      nDim = parseInt(slider.value, 10);
      updateReadout();
    });
  }

  updateReadout();

  new ManimCanvas(canvas, 370, (ctx, w, h, dt) => {
    morph = lerp(morph, mode === 'history' ? 1 : 0, Math.min(1, dt * 7));
    const t = smooth(morph);

    const padL = 74;
    const padR = 30;
    const padT = 44;
    const padB = 54;
    const plotW = w - padL - padR;
    const plotH = h - padT - padB;

    if (t < 0.5) {
      // Scale view: log10 multiplier relative to code.md target as n grows from 0 to nDim
      ctx.save();
      ctx.globalAlpha = 1 - t * 2;
      drawGrid(ctx, padL, padT, plotW, plotH, 5, 4);
      drawLabel(
        ctx,
        `Relative Family Size vs. code.md Baseline (1.570594) across n = 0 .. ${nDim.toLocaleString()} symbols`,
        padL,
        22,
        { color: C.blueA, size: 13, weight: '600' }
      );

      const curves = [
        { name: 'Trophy #2 (1.57168985)', rate: 1.5716898544700801, color: C.green },
        { name: 'Tir2026 Record (1.57168981)', rate: 1.5716898072183875, color: C.blue },
        { name: 'Trophy #1 Clean-Room (1.570750)', rate: 1.57075037, color: C.gold },
        { name: 'code.md Target (1.570594)', rate: 1.570593862443117, color: C.muted },
      ];
      const baseRate = 1.570593862443117;
      const maxLog10 = Math.max(0.15, nDim * Math.log10(1.5716898544700801 / baseRate) * 1.15);

      // Axes
      ctx.strokeStyle = C.axis;
      ctx.lineWidth = 1.5;
      ctx.beginPath();
      ctx.moveTo(padL, padT);
      ctx.lineTo(padL, padT + plotH);
      ctx.lineTo(padL + plotW, padT + plotH);
      ctx.stroke();

      // Y ticks in multiplier
      for (let i = 0; i <= 4; i++) {
        const frac = i / 4;
        const lv = frac * maxLog10;
        const py = padT + plotH - frac * plotH;
        const mult = Math.pow(10, lv);
        const lbl = mult >= 1000 ? `10^${lv.toFixed(1)}×` : `${mult.toFixed(mult < 10 ? 2 : 0)}×`;
        drawLabel(ctx, lbl, padL - 10, py, { color: C.muted, size: 11, align: 'right', font: 'JetBrains Mono, monospace' });
      }
      for (let i = 0; i <= 5; i++) {
        const nv = Math.round((nDim * i) / 5);
        const px = padL + (plotW * i) / 5;
        drawLabel(ctx, `n=${nv}`, px, padT + plotH + 18, { color: C.muted, size: 11, align: 'center', font: 'JetBrains Mono, monospace' });
      }

      // Draw curves
      curves.forEach((c, idx) => {
        ctx.save();
        ctx.strokeStyle = c.color;
        ctx.lineWidth = idx === 0 ? 3 : idx === 2 ? 2.4 : 1.7;
        if (idx === 1) ctx.setLineDash([5, 4]);
        ctx.beginPath();
        const steps = 80;
        for (let s = 0; s <= steps; s++) {
          const frac = s / steps;
          const nv = frac * nDim;
          const lv = Math.max(0, nv * Math.log10(c.rate / baseRate));
          const px = padL + frac * plotW;
          const py = padT + plotH - clamp01(lv / maxLog10) * plotH;
          if (s === 0) ctx.moveTo(px, py);
          else ctx.lineTo(px, py);
        }
        ctx.stroke();
        ctx.restore();

        // Legend tag on left-top
        const ly = padT + 18 + idx * 20;
        drawGlowDot(ctx, padL + 16, ly, 4.5, c.color, 6);
        drawLabel(ctx, c.name, padL + 28, ly, { color: c.color, size: 12, font: 'JetBrains Mono, monospace' });
      });

      // Right-end annotation
      const endY = padT + plotH - clamp01((nDim * Math.log10(1.5716898544700801 / baseRate)) / maxLog10) * plotH;
      drawGlowDot(ctx, padL + plotW, endY, 5.5, C.green, 12);
      ctx.restore();
    } else {
      // History bar view: zoomed view of Constant 49a breakthroughs!
      ctx.save();
      ctx.globalAlpha = (t - 0.5) * 2;
      drawLabel(
        ctx,
        'Zoomed History of Constant 49a Lower Bounds (from 1.57050 to 1.57175)',
        24,
        22,
        { color: C.blueA, size: 13, weight: '600' }
      );

      const recent = bench.filter((b) => b.rate >= 1.57);
      const minR = 1.5705;
      const maxR = 1.5718;
      const leftPad = Math.min(255, w * 0.36);
      const barMaxW = w - leftPad - 135;
      const rowH = Math.min(44, (h - 70) / Math.max(1, recent.length));

      recent.forEach((b, i) => {
        const y = 52 + i * rowH;
        const frac = clamp01((b.rate - minR) / (maxR - minR));
        const bw = Math.max(8, frac * barMaxW);
        const col =
          b.category === 'trophy2'
            ? C.green
            : b.category === 'trophy1'
              ? C.gold
              : b.category === 'live_record'
                ? C.blue
                : C.muted;

        drawLabel(ctx, b.name, leftPad - 12, y + rowH * 0.42, {
          color: b.category.startsWith('trophy') ? '#FFFFFF' : C.muted,
          size: 12,
          align: 'right',
          weight: b.category.startsWith('trophy') ? '600' : '',
        });

        drawRoundRect(ctx, leftPad, y + 6, bw, rowH - 14, 5);
        ctx.fillStyle = hexAlpha(col, b.category.startsWith('trophy') ? 0.85 : 0.45);
        ctx.fill();
        ctx.strokeStyle = col;
        ctx.lineWidth = 1.4;
        ctx.stroke();

        drawLabel(ctx, b.rate_str.slice(0, 14), leftPad + bw + 8, y + rowH * 0.42, {
          color: col,
          size: 11.5,
          font: 'JetBrains Mono, monospace',
          weight: b.category.startsWith('trophy') ? '700' : '',
        });
      });

      drawLabel(
        ctx,
        'Note: Trophy #1 (gold) beats every 2-state chain paper clean-room; Trophy #2 (green) breaks the 21-state Dec 19 world record!',
        24,
        h - 18,
        { color: C.yellow, size: 12 }
      );
      ctx.restore();
    }
  });
}
