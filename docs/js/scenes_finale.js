/**
 * Scenes Finale:
 *   - Chapter 4: Our Two Breakthroughs (R vs R_max Asymmetric Gap + Low-Popcount Secret)
 *   - Chapter 5: Live Interactive 26-State Automaton X-Ray Explorer vs Existing 21-State Record
 *   - Chapter 6: Zero-Trust Pure-Integer Verifier Adversarial Sandbox
 */
import {
  C,
  ManimCanvas,
  clamp01,
  drawArrow,
  drawBitStrip,
  drawGlowDot,
  drawGrid,
  drawLabel,
  drawRoundRect,
  hexAlpha,
  lerp,
  smooth,
  wirePills,
} from './manim_engine.js';

/* ==========================================================================
   Chapter 4: Breakthrough A (R vs R_max) + Breakthrough B (Low-Popcount)
   ========================================================================== */
export function initChapter4(autoData) {
  const canvas = document.getElementById('canvas-breakthroughs');
  const btnRule = document.getElementById('btn-ch4-rule');
  const readout = document.getElementById('readout-ch4');
  if (!canvas) return;

  const base = autoData?.baseline || { total_sorted_triples: 1771, reachable_R: 587, safe_R_max: 1060, gap_R_max_minus_R: 473 };
  const hists = autoData?.popcount_histograms || {
    core_01: [0, 0, 0, 0, 0, 0, 0, 20, 290, 680, 620, 144, 0, 0, 0, 0],
    bottlenecks: [1, 0, 0, 11, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    new_states_21_25: [0, 0, 0, 1, 2, 10, 20, 40, 120, 350, 450, 200, 15, 0, 0, 0],
  };
  const harvestEdges = autoData?.phase1_harvest_edges || [];

  let tab = 'gap'; // 'gap' | 'pop'
  let asymmetricOn = true;
  let asymMorph = 1;
  let hoverPc = 3;

  function updateReadout() {
    if (btnRule) {
      btnRule.style.display = tab === 'gap' ? 'inline-block' : 'none';
      btnRule.textContent = asymmetricOn
        ? 'Rule: Exact Asymmetric R → R_max (+115 words!)'
        : 'Rule: Conservative R_max → R_max (+0 words)';
      btnRule.classList.toggle('green', asymmetricOn);
      btnRule.classList.toggle('purple', !asymmetricOn);
      btnRule.classList.add('active');
    }
    if (tab === 'gap') {
      readout.textContent = asymmetricOn
        ? `R = ${base.reachable_R} reachable ⊂ R_max = ${base.safe_R_max} safe (+${base.gap_R_max_minus_R} buffer!) → +115 free words in 61s!`
        : `Conservative rule requires ALL ${base.safe_R_max} triples in R_max to be clean → 0 free words found!`;
      readout.style.color = asymmetricOn ? C.green : C.purple;
    } else {
      const cCore = hists.core_01[hoverPc] || 0;
      const cBot = hists.bottlenecks[hoverPc] || 0;
      readout.textContent = `Popcount ${hoverPc}/15: Core {0,1} has ${cCore} words | Bottleneck seeds (8→4, 0→3, 23→3) have ${cBot} words`;
      readout.style.color = hoverPc <= 4 ? C.teal : C.blueA;
    }
  }

  wirePills(['btn-ch4-gap', 'btn-ch4-pop'], (m) => {
    tab = m;
    updateReadout();
  });

  if (btnRule) {
    btnRule.addEventListener('click', () => {
      asymmetricOn = !asymmetricOn;
      updateReadout();
    });
  }

  canvas.addEventListener('mousemove', (ev) => {
    if (tab !== 'pop') return;
    const r = canvas.getBoundingClientRect();
    const mx = ev.clientX - r.left;
    const padL = 62;
    const plotW = r.width - padL - 28;
    const idx = Math.floor(((mx - padL) / plotW) * 16);
    if (idx >= 0 && idx <= 15 && idx !== hoverPc) {
      hoverPc = idx;
      updateReadout();
    }
  });

  updateReadout();

  new ManimCanvas(canvas, 390, (ctx, w, h, dt) => {
    asymMorph = lerp(asymMorph, asymmetricOn ? 1 : 0, Math.min(1, dt * 6));
    const t = smooth(asymMorph);

    if (tab === 'gap') {
      const pad = 26;
      drawLabel(
        ctx,
        'Breakthrough A: The 473-Triple Blind Spot Inside Existing World Record Tir2026-49a-v2',
        pad,
        24,
        { color: C.purple, size: 13, weight: '600' }
      );

      // Left half: Nested Venn ellipses of All Triples (1,771) > R_max (1,060) > R (587)
      const cx = Math.min(w * 0.30, 270);
      const cy = h * 0.54;
      const rxOuter = Math.min(190, w * 0.25);
      const ryOuter = 132;

      // All 1,771 triples (including dangerous 711)
      ctx.save();
      ctx.beginPath();
      ctx.ellipse(cx, cy, rxOuter, ryOuter, 0, 0, Math.PI * 2);
      ctx.fillStyle = hexAlpha(C.red, 0.11);
      ctx.fill();
      ctx.strokeStyle = hexAlpha(C.red, 0.6);
      ctx.lineWidth = 1.6;
      ctx.stroke();
      ctx.restore();
      drawLabel(ctx, 'All 1,771 triples (711 unsafe → hit (0,1,1))', cx, cy - ryOuter + 18, {
        color: C.red,
        size: 11,
        align: 'center',
      });

      // R_max (1,060 backward-safe triples)
      const rxMid = rxOuter * 0.77;
      const ryMid = ryOuter * 0.74;
      ctx.save();
      ctx.beginPath();
      ctx.ellipse(cx, cy + 12, rxMid, ryMid, 0, 0, Math.PI * 2);
      ctx.fillStyle = hexAlpha(C.purple, lerp(0.28, 0.18, t));
      ctx.fill();
      ctx.strokeStyle = C.purple;
      ctx.lineWidth = 2;
      ctx.stroke();
      ctx.restore();
      drawLabel(ctx, `R_max = ${base.safe_R_max} safe (+${base.gap_R_max_minus_R} unreachable!)`, cx, cy + 12 - ryMid + 18, {
        color: C.purple,
        size: 11.2,
        align: 'center',
        weight: '600',
      });

      // R (587 actually reachable triples)
      const rxIn = rxOuter * 0.48;
      const ryIn = ryOuter * 0.44;
      ctx.save();
      ctx.beginPath();
      ctx.ellipse(cx, cy + 32, rxIn, ryIn, 0, 0, Math.PI * 2);
      ctx.fillStyle = hexAlpha(C.green, 0.22);
      ctx.fill();
      ctx.strokeStyle = C.green;
      ctx.lineWidth = 2.2;
      ctx.stroke();
      ctx.restore();
      drawLabel(ctx, `R = ${base.reachable_R}`, cx, cy + 26, {
        color: '#FFFFFF',
        size: 13.5,
        align: 'center',
        font: 'JetBrains Mono, monospace',
        weight: '700',
      });
      drawLabel(ctx, 'reachable', cx, cy + 44, {
        color: C.green,
        size: 11.5,
        align: 'center',
      });

      // Transition arrow showing source -> destination rule
      const srcX = lerp(cx + rxMid * 0.75, cx + rxIn * 0.65, t);
      const srcY = lerp(cy - 10, cy + 26, t);
      const dstX = cx + rxMid * 0.72;
      const dstY = cy + 62;
      drawArrow(ctx, srcX, srcY, dstX, dstY, t > 0.5 ? C.green : C.purple, 2.5, 9, -28);

      // Right half: Live bar chart of the 19 real edges unlocked by R -> R_max!
      const rx0 = Math.max(cx + rxOuter + 36, w * 0.54);
      const rw = w - rx0 - 24;
      drawLabel(
        ctx,
        asymmetricOn
          ? 'Real Phase-1 Harvest: +115 Free Words Unlocked!'
          : 'Conservative Screen (R_max → R_max): Locked at 0',
        rx0,
        58,
        { color: asymmetricOn ? C.green : C.muted, size: 12.5, weight: '700' }
      );

      const topEdges = harvestEdges.slice(0, 10);
      const maxAdd = Math.max(1, ...topEdges.map((e) => e.added));
      topEdges.forEach((e, idx) => {
        const y = 80 + idx * 26;
        const barW = Math.max(3, (e.added / maxAdd) * (rw - 115) * t);
        drawLabel(ctx, `(${e.src}→${e.dst})`, rx0, y + 9, {
          color: C.blueA,
          size: 11.5,
          font: 'JetBrains Mono, monospace',
        });
        drawRoundRect(ctx, rx0 + 62, y + 2, Math.max(2, barW), 15, 4);
        ctx.fillStyle = hexAlpha(C.green, 0.25 + 0.65 * t);
        ctx.fill();
        if (t > 0.15) {
          drawLabel(ctx, `+${Math.round(e.added * t)} w`, rx0 + 68 + barW, y + 9, {
            color: C.green,
            size: 11,
            font: 'JetBrains Mono, monospace',
            weight: '600',
          });
        }
      });

      drawLabel(
        ctx,
        'Only reachable triples in R must land in R_max (+115 words)!',
        rx0,
        h - 22,
        { color: C.yellow, size: 11.5 }
      );
      return;
    }

    // Tab === 'pop': Low-Popcount Secret Histogram (Real 15-bit Popcount Distribution!)
    const padL = 62;
    const padR = 28;
    const padT = 52;
    const padB = 96;
    const plotW = w - padL - padR;
    const plotH = h - padT - padB;

    drawGrid(ctx, padL, padT, plotW, plotH, 8, 4);
    drawLabel(
      ctx,
      'Breakthrough B: Why Sparse Low-Popcount Words (0–4 bits) Unlock Massive Funnels & Fan-Outs',
      padL,
      24,
      { color: C.teal, size: 13, weight: '600' }
    );

    const maxCore = Math.max(1, ...hists.core_01);
    const maxBot = Math.max(1, ...hists.bottlenecks);
    const colW = plotW / 16;

    // Shaded low-popcount zone (0..4)
    ctx.save();
    ctx.fillStyle = hexAlpha(C.teal, 0.08);
    ctx.fillRect(padL, padT, colW * 5, plotH);
    ctx.restore();
    drawLabel(ctx, 'SPARSE SECRET ZONE (0–4 bits)', padL + colW * 2.5, padT + 14, {
      color: C.teal,
      size: 10.5,
      align: 'center',
      font: 'JetBrains Mono, monospace',
      weight: '700',
    });

    for (let pc = 0; pc <= 15; pc++) {
      const x = padL + pc * colW;
      const isHover = pc === hoverPc;
      if (isHover) {
        ctx.fillStyle = 'rgba(255,255,255,0.05)';
        ctx.fillRect(x, padT, colW, plotH);
      }

      // Blue bar: Core {0, 1} normalized
      const hCore = ((hists.core_01[pc] || 0) / maxCore) * (plotH - 28);
      if (hCore > 0.5) {
        drawRoundRect(ctx, x + 3, padT + plotH - hCore, colW * 0.44, hCore, 3);
        ctx.fillStyle = hexAlpha(C.blue, isHover ? 0.95 : 0.65);
        ctx.fill();
      }

      // Teal bar: Bottleneck seeds normalized (scaled to own peak so they are crystal clear!)
      const hBot = ((hists.bottlenecks[pc] || 0) / maxBot) * (plotH - 36);
      if (hBot > 0.5) {
        drawRoundRect(ctx, x + colW * 0.48, padT + plotH - hBot, colW * 0.44, hBot, 3);
        ctx.fillStyle = hexAlpha(C.teal, isHover ? 1.0 : 0.85);
        ctx.fill();
      }

      drawLabel(ctx, `${pc}`, x + colW / 2, padT + plotH + 16, {
        color: isHover ? '#FFFFFF' : pc <= 4 ? C.teal : C.muted,
        size: 11,
        align: 'center',
        font: 'JetBrains Mono, monospace',
        weight: isHover ? '700' : '',
      });
    }

    drawLabel(ctx, 'Number of 1-bits out of 15 (hover any column)', padL + plotW / 2, padT + plotH + 34, {
      color: C.muted,
      size: 11.5,
      align: 'center',
    });

    // Legend
    drawGlowDot(ctx, padL + plotW - 220, padT + 14, 4.5, C.blue, 4);
    drawLabel(ctx, 'Dense {0,1} Core (1,754 w)', padL + plotW - 208, padT + 14, { color: C.blueA, size: 11 });
    drawGlowDot(ctx, padL + plotW - 220, padT + 32, 4.5, C.teal, 6);
    drawLabel(ctx, 'Key Funnel/Fan-Out Seeds', padL + plotW - 208, padT + 32, { color: C.teal, size: 11 });

    // Bottom spotlight on our discovered State 23 seed = 37 (000000000100101)!
    const footY = padT + plotH + 52;
    drawRoundRect(ctx, padL, footY, plotW, 34, 6);
    ctx.fillStyle = '#0E1622';
    ctx.fill();
    ctx.strokeStyle = hexAlpha(C.green, 0.55);
    ctx.stroke();
    drawLabel(ctx, 'Our State 23 Seed (w = 37, popcount 3):', padL + 12, footY + 17, {
      color: C.green,
      size: 11.5,
      weight: '700',
    });
    if (w > 760) {
      drawBitStrip(ctx, 37, 15, padL + 260, footY + 10, 10, 14, C.teal, '#182232');
      drawLabel(ctx, '→ 429 out-words, v[23]=0.2457!', padL + 448, footY + 17, {
        color: C.yellow,
        size: 11.5,
      });
    } else {
      drawLabel(ctx, '→ unlocked 429 out-words & v[23]=0.2457!', padL + 258, footY + 17, {
        color: C.yellow,
        size: 11.2,
      });
    }
  });
}

/* ==========================================================================
   Chapter 5: Live Interactive 26-State Automaton X-Ray Explorer
   ========================================================================== */
export function initChapter5(autoData) {
  const canvas = document.getElementById('canvas-live-automaton');
  const slider = document.getElementById('slider-ch5-step');
  const valStep = document.getElementById('val-ch5-step');
  const readout = document.getElementById('readout-ch5');
  if (!canvas || !autoData) return;

  const states = autoData.states || [];
  const edges = autoData.edges || [];
  const milestones = autoData.milestones || [];

  let viewMode = 'diff'; // 'base' | 'ours' | 'diff' | 'highway'
  let stepIdx = slider ? parseInt(slider.value, 10) : 5;
  let selectedState = 23; // Start focused on our superstar State 23!
  let hoverState = -1;
  let nodeCoords = [];

  const highwayNodes = new Set([0, 1, 3, 22, 23, 24]);
  const highwayEdges = new Set(['0->3', '3->22', '22->23', '23->0', '23->1', '24->23']);

  function activeMaxState() {
    if (viewMode === 'base') return 21;
    const ms = milestones[stepIdx];
    return ms ? ms.states : 26;
  }

  function updateInspector() {
    const s = states[selectedState] || states[0];
    if (!s) return;
    const setEl = (id, txt, col) => {
      const el = document.getElementById(id);
      if (el) {
        el.textContent = txt;
        if (col) el.style.color = col;
      }
    };
    setEl('insp-state-title', `State ${s.id}${s.is_new ? ' (NEW!)' : s.is_core ? ' (CORE)' : ''}`, s.is_new ? C.green : s.is_core ? C.blue : C.text);
    setEl('insp-state-role', s.role);
    setEl('insp-state-ev', `u=${s.u.toExponential(2)} | v=${s.v.toExponential(3)}`, s.v > 0.2 ? C.yellow : C.blueA);
    const dIn = s.in_words - s.in_words_base;
    const dOut = s.out_words - s.out_words_base;
    setEl(
      'insp-state-io',
      `IN: ${s.in_words} w (${dIn >= 0 ? '+' : ''}${dIn}) | OUT: ${s.out_words} w (${dOut >= 0 ? '+' : ''}${dOut})`,
      dIn + dOut > 0 ? C.green : C.text
    );
    const outStr = (s.top_out || []).slice(0, 4).map((e) => `→${e.dst}(${e.count})`).join(' ');
    const inStr = (s.top_in || []).slice(0, 3).map((e) => `${e.src}→(${e.count})`).join(' ');
    setEl('insp-state-edges', `Top In: ${inStr || '—'} | Top Out: ${outStr || '—'}`);
  }

  function updateReadout() {
    const ms = milestones[viewMode === 'base' ? 0 : stepIdx] || milestones[milestones.length - 1];
    if (valStep) valStep.textContent = ms ? ms.short : 'Final';
    if (readout && ms) {
      readout.textContent = `${ms.states} states | ${ms.edges} edges | ${ms.words.toLocaleString()} words | rate = ${ms.rate_str}`;
      readout.style.color = ms.states > 21 || ms.words > 7292 ? C.green : C.blueA;
    }
    if (selectedState >= activeMaxState()) {
      selectedState = 3;
    }
    updateInspector();
  }

  wirePills(['btn-ch5-base', 'btn-ch5-ours', 'btn-ch5-diff', 'btn-ch5-highway'], (m) => {
    viewMode = m;
    if (m === 'base' && slider) {
      slider.value = '0';
      stepIdx = 0;
    } else if (m !== 'base' && stepIdx === 0 && slider) {
      slider.value = '5';
      stepIdx = 5;
    }
    if (m === 'highway') selectedState = 23;
    updateReadout();
  });

  if (slider) {
    slider.addEventListener('input', () => {
      stepIdx = parseInt(slider.value, 10);
      if (stepIdx > 0 && viewMode === 'base') {
        viewMode = 'diff';
        document.getElementById('btn-ch5-base')?.classList.remove('active');
        document.getElementById('btn-ch5-diff')?.classList.add('active');
      }
      updateReadout();
    });
  }

  canvas.addEventListener('mousemove', (ev) => {
    const r = canvas.getBoundingClientRect();
    const mx = ev.clientX - r.left;
    const my = ev.clientY - r.top;
    hoverState = -1;
    for (const nc of nodeCoords) {
      if (Math.hypot(mx - nc.x, my - nc.y) <= nc.r + 6) {
        hoverState = nc.id;
        break;
      }
    }
  });

  canvas.addEventListener('click', (ev) => {
    const r = canvas.getBoundingClientRect();
    const mx = ev.clientX - r.left;
    const my = ev.clientY - r.top;
    for (const nc of nodeCoords) {
      if (Math.hypot(mx - nc.x, my - nc.y) <= nc.r + 8) {
        selectedState = nc.id;
        updateInspector();
        break;
      }
    }
  });

  updateReadout();

  // Compute deterministic radial/tiered layout for all 26 states:
  // Inner Core (0, 1) at center-left; Major Hubs (2, 3, 4, 8) on inner ring;
  // Remaining Baseline (5..20) on middle arc; NEW States (21..25) spotlighted on right crescent!
  function layoutNodes(w, h, nActive) {
    const cx = w * 0.43;
    const cy = h * 0.50;
    const coords = [];
    const fixed = {
      0: [cx - 56, cy - 34],
      1: [cx - 56, cy + 44],
      3: [cx + 58, cy - 76],
      8: [cx + 52, cy + 84],
      2: [cx + 76, cy + 4],
      4: [cx - 152, cy + 86],
    };
    const outerOld = [5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20];
    const rxOld = Math.min(255, w * 0.30);
    const ryOld = Math.min(162, h * 0.38);

    for (let s = 0; s < nActive; s++) {
      let x, y;
      if (fixed[s]) {
        [x, y] = fixed[s];
      } else if (s < 21) {
        const idx = outerOld.indexOf(s);
        // Place along left + top + bottom semicircle leaving the right side open for NEW states 21..25!
        const ang = lerp(Math.PI * 0.38, Math.PI * 1.62, idx / Math.max(1, outerOld.length - 1));
        x = cx + Math.cos(ang) * rxOld;
        y = cy + Math.sin(ang) * ryOld;
      } else {
        // Spotlight arc on the right for brand-new states 21..25!
        const idx = s - 21;
        const ny = lerp(h * 0.16, h * 0.84, idx / 4);
        const nx = w - Math.min(120, w * 0.14) - (idx === 2 ? 22 : 0);
        x = nx;
        y = ny;
      }
      const st = states[s];
      const rad = s <= 1 ? 20 : s === 3 || s === 8 || s === 23 ? 17 : s >= 21 ? 15 : 12;
      coords.push({ id: s, x, y, r: rad, st });
    }
    return coords;
  }

  new ManimCanvas(canvas, 440, (ctx, w, h, dt, elapsed) => {
    const nActive = activeMaxState();
    nodeCoords = layoutNodes(w, h, nActive);
    const posMap = new Map(nodeCoords.map((nc) => [nc.id, nc]));

    // Title + Right Zone label for NEW states
    drawLabel(
      ctx,
      viewMode === 'highway'
        ? 'Spotlight: New Multi-Hop Superhighway 0 → 3 → 22 → 23 → {0, 1} (Click any state to inspect)'
        : 'Real 26-State Automaton Graph (Click any state to inspect its real Perron weights & 15-bit words)',
      20,
      20,
      { color: C.blueA, size: 12.5, weight: '600' }
    );

    if (nActive > 21) {
      const boxX = w - Math.min(182, w * 0.22);
      drawRoundRect(ctx, boxX, 42, Math.min(168, w * 0.20), h - 62, 12);
      ctx.fillStyle = hexAlpha(C.green, 0.06);
      ctx.fill();
      ctx.strokeStyle = hexAlpha(C.green, 0.3);
      ctx.setLineDash([4, 4]);
      ctx.stroke();
      ctx.setLineDash([]);
      drawLabel(ctx, 'NEW STATES (21–25)', boxX + Math.min(84, w * 0.10), 56, {
        color: C.green,
        size: 10.5,
        align: 'center',
        font: 'JetBrains Mono, monospace',
        weight: '700',
      });
    }

    const focus = hoverState >= 0 ? hoverState : selectedState;

    // 1) Draw edges
    for (const e of edges) {
      if (e.src >= nActive || e.dst >= nActive) continue;
      if (e.src === e.dst) continue;
      const p1 = posMap.get(e.src);
      const p2 = posMap.get(e.dst);
      if (!p1 || !p2) continue;

      const isIncident = e.src === focus || e.dst === focus;
      const isNewOrGrown = e.is_new_edge || e.added > 0;
      const isHw = highwayEdges.has(`${e.src}->${e.dst}`);

      // Filter visual clutter while preserving highlighted edges
      let alpha = 0.09;
      let col = '#445875';
      let lw = 0.9;

      if (viewMode === 'highway') {
        if (isHw) {
          alpha = 0.95;
          col = C.green;
          lw = 3.0;
        } else if (isIncident) {
          alpha = 0.22;
          col = C.blue;
        } else {
          alpha = 0.03;
        }
      } else if (viewMode === 'diff') {
        if (isIncident) {
          alpha = 0.85;
          col = isNewOrGrown ? C.green : C.blue;
          lw = Math.min(3.2, 1.1 + Math.log2(1 + e.count) * 0.3);
        } else if (isNewOrGrown) {
          alpha = 0.34;
          col = C.green;
          lw = 1.25;
        } else {
          alpha = 0.05;
        }
      } else {
        if (isIncident) {
          alpha = 0.82;
          col = e.src === focus ? C.gold : C.blue;
          lw = Math.min(3.2, 1.1 + Math.log2(1 + e.count) * 0.3);
        } else if (e.count >= 25) {
          alpha = 0.14;
          col = C.blueD;
        }
      }

      if (alpha < 0.04) continue;

      const dx = p2.x - p1.x;
      const dy = p2.y - p1.y;
      const dist = Math.hypot(dx, dy) || 1;
      const sx = p1.x + (dx / dist) * (p1.r + 2);
      const sy = p1.y + (dy / dist) * (p1.r + 2);
      const ex = p2.x - (dx / dist) * (p2.r + 3);
      const ey = p2.y - (dy / dist) * (p2.r + 3);

      if (isHw || isIncident) {
        drawArrow(ctx, sx, sy, ex, ey, hexAlpha(col, alpha), lw, isHw ? 9 : 6, 12);
      } else {
        ctx.save();
        ctx.strokeStyle = hexAlpha(col, alpha);
        ctx.lineWidth = lw;
        ctx.beginPath();
        ctx.moveTo(sx, sy);
        ctx.lineTo(ex, ey);
        ctx.stroke();
        ctx.restore();
      }
    }

    // Animated pulse traveling along the new superhighway in highway mode!
    if (viewMode === 'highway' && nActive >= 24) {
      const chain = [0, 3, 22, 23, 0];
      const seg = Math.floor(elapsed * 0.85) % (chain.length - 1);
      const frac = smooth((elapsed * 0.85) % 1);
      const a = posMap.get(chain[seg]);
      const b = posMap.get(chain[seg + 1]);
      if (a && b) {
        drawGlowDot(ctx, lerp(a.x, b.x, frac), lerp(a.y, b.y, frac), 6, C.yellow, 14);
      }
    }

    // 2) Draw state nodes
    for (const nc of nodeCoords) {
      const isFocus = nc.id === focus;
      const isNew = nc.id >= 21;
      const isCore = nc.id <= 1;
      const isHw = highwayNodes.has(nc.id);

      let stroke = isNew ? C.green : isCore ? C.blue : '#485B78';
      let fill = isNew ? '#11291D' : isCore ? '#10253A' : '#121824';
      if (viewMode === 'highway' && !isHw) {
        stroke = '#253042';
        fill = '#0D1119';
      }
      if (isFocus) {
        stroke = C.yellow;
      }

      ctx.save();
      if (isFocus || (isNew && viewMode === 'diff')) {
        ctx.shadowColor = isFocus ? C.yellow : C.green;
        ctx.shadowBlur = isFocus ? 16 : 9;
      }
      ctx.beginPath();
      ctx.arc(nc.x, nc.y, nc.r, 0, Math.PI * 2);
      ctx.fillStyle = fill;
      ctx.fill();
      ctx.strokeStyle = stroke;
      ctx.lineWidth = isFocus ? 2.8 : isNew || isCore ? 2 : 1.3;
      ctx.stroke();
      ctx.restore();

      drawLabel(ctx, `${nc.id}`, nc.x, nc.y, {
        color: viewMode === 'highway' && !isHw ? '#4B576B' : '#FFFFFF',
        size: nc.r >= 17 ? 12.5 : 10.5,
        align: 'center',
        font: 'JetBrains Mono, monospace',
        weight: isFocus || isNew || isCore ? '700' : '',
      });
    }

    // Sample 15-bit word preview badge in bottom-left for the selected state!
    const sel = states[selectedState];
    if (sel && sel.top_out && sel.top_out.length > 0) {
      const smpEdge = sel.top_out[0];
      const smpWord = smpEdge.samples[0];
      drawRoundRect(ctx, 18, h - 42, Math.min(395, w - 36), 30, 6);
      ctx.fillStyle = 'rgba(13, 18, 27, 0.92)';
      ctx.fill();
      ctx.strokeStyle = '#263246';
      ctx.stroke();
      drawLabel(ctx, `Sample (${sel.id}→${smpEdge.dst}):`, 28, h - 27, {
        color: C.muted,
        size: 11,
        font: 'JetBrains Mono, monospace',
      });
      drawBitStrip(ctx, smpWord, 15, 138, h - 34, 10, 14, sel.is_new ? C.green : C.blue, '#182232');
      drawLabel(ctx, `w=${smpWord}`, 328, h - 27, {
        color: C.blueA,
        size: 11,
        font: 'JetBrains Mono, monospace',
      });
    }
  });
}

/* ==========================================================================
   Chapter 6: Zero-Trust Pure-Integer Verifier Adversarial Sandbox
   ========================================================================== */
export function initChapter6() {
  const canvas = document.getElementById('canvas-verifier-lab');
  const readout = document.getElementById('readout-ch6');
  if (!canvas) return;

  const checks = [
    { id: 'c1', name: '1. Exact Integer Parsing & Bounds', detail: 'Zero floats, exact ints in [0, 2^b), no duplicate words' },
    { id: 'c2', name: '2. Sperner Antichain Check', detail: 'No subset A ⊂ B on any tile or automaton edge' },
    { id: 'c3', name: '3. Strong 3-Sunflower-Free Check', detail: 'Exact pairwise intersection bucketing on every family' },
    { id: 'c4', name: '4. Intersecting Leaf Traces / Same-Dst Injectivity', detail: '0 disjoint pairs (Trophy #1) & exact merge check (Trophy #2)' },
    { id: 'c5', name: '5. Recomputed BFS Reachability (0,1,1) Forbidden', detail: 'Zero trust in supplied R: 359,183 edge triples checked' },
    { id: 'c6', name: '6. Exact Integer Collatz–Wielandt Power Proof', detail: 'P·v ≤ Q·(Mv) and bound_num^15 · Q < P · bound_den^15' },
  ];

  const attacks = {
    honest: {
      failAt: -1,
      verdict: 'VALID = TRUE — BOTH TROPHIES CERTIFIED (16/16 Tamper Controls Active)',
      msg: 'Every single integer inequality holds with zero floating-point rounding.',
    },
    sf: {
      failAt: 2,
      verdict: 'REJECTED at Step 3 — 3-SUNFLOWER DETECTED!',
      msg: 'Planted {001, 010, 100} has pairwise intersection 000 → caught immediately by exact bucketing.',
    },
    sperner: {
      failAt: 1,
      verdict: 'REJECTED at Step 2 — SPERNER ANTICHAIN VIOLATED!',
      msg: 'Adding superset mask 11111111111 creates A ⊂ B → rejected before transfer matrix even builds.',
    },
    disjoint: {
      failAt: 3,
      verdict: 'REJECTED at Step 4 — DISJOINT LEAF TRACES!',
      msg: 'Planted disjoint leaf pair breaks hole-safety in Blow-Up Erasure → rejected (VALID = False).',
    },
    '011': {
      failAt: 4,
      verdict: 'REJECTED at Step 5 — FORBIDDEN END TRIPLE (0,1,1) REACHED!',
      msg: 'Flat binary-trie BFS recomputes R from scratch and catches the sneaky path into (0, 1, 1).',
    },
    eigen: {
      failAt: 5,
      verdict: 'REJECTED at Step 6 — INFLATED EIGENVALUE P REJECTED!',
      msg: 'Pure big-integer arithmetic catches P·v[i] > Q·(Mv)[i] — impossible to fake a higher bound!',
    },
  };

  let attack = 'honest';
  let progress = 0;

  function updateReadout() {
    const a = attacks[attack];
    readout.textContent = a.verdict;
    readout.style.color = a.failAt === -1 ? C.green : C.red;
  }

  wirePills(
    ['btn-ch6-honest', 'btn-ch6-sf', 'btn-ch6-sperner', 'btn-ch6-disjoint', 'btn-ch6-011', 'btn-ch6-eigen'],
    (m) => {
      attack = m;
      progress = 0;
      updateReadout();
    }
  );

  updateReadout();

  new ManimCanvas(canvas, 345, (ctx, w, h, dt) => {
    const a = attacks[attack];
    const maxStep = a.failAt === -1 ? checks.length : a.failAt + 1;
    progress = Math.min(maxStep, progress + dt * 6.5);

    const pad = 24;
    drawLabel(
      ctx,
      'Standalone Zero-Trust Verifier Pipeline (Pure Python stdlib — zero external solvers, zero floats)',
      pad,
      22,
      { color: C.blueA, size: 12.5, weight: '600' }
    );

    const rowH = 42;
    checks.forEach((ck, idx) => {
      const y = 42 + idx * rowH;
      const reached = progress > idx;
      const isFail = a.failAt === idx && reached;
      const isPass = reached && !isFail && (a.failAt === -1 || idx < a.failAt);
      const isSkipped = a.failAt !== -1 && idx > a.failAt;

      drawRoundRect(ctx, pad, y, w - pad * 2, rowH - 7, 7);
      ctx.fillStyle = isFail
        ? hexAlpha(C.red, 0.2)
        : isPass
          ? hexAlpha(C.green, 0.1)
          : '#0D121B';
      ctx.fill();
      ctx.strokeStyle = isFail ? C.red : isPass ? hexAlpha(C.green, 0.55) : '#1E2736';
      ctx.lineWidth = isFail ? 2 : 1.2;
      ctx.stroke();

      // Status pill dot
      const badgeCol = isFail ? C.red : isPass ? C.green : '#37445B';
      drawGlowDot(ctx, pad + 18, y + (rowH - 7) / 2, 5.5, badgeCol, isFail || isPass ? 9 : 0);

      drawLabel(ctx, ck.name, pad + 34, y + 12, {
        color: isSkipped ? '#4B566A' : isFail ? C.red : '#FFFFFF',
        size: 12.5,
        weight: '600',
      });
      drawLabel(ctx, ck.detail, pad + 34, y + 27, {
        color: isSkipped ? '#3A4354' : C.muted,
        size: 11,
      });

      const tag = isFail ? 'FAIL ✕' : isPass ? 'PASS ✓' : isSkipped ? 'HALTED' : '...';
      drawLabel(ctx, tag, w - pad - 14, y + (rowH - 7) / 2, {
        color: isFail ? C.red : isPass ? C.green : '#4B566A',
        size: 11.5,
        align: 'right',
        font: 'JetBrains Mono, monospace',
        weight: '700',
      });
    });

    // Verdict banner
    const by = 42 + checks.length * rowH + 4;
    drawRoundRect(ctx, pad, by, w - pad * 2, 36, 7);
    ctx.fillStyle = a.failAt === -1 ? hexAlpha(C.green, 0.14) : hexAlpha(C.red, 0.16);
    ctx.fill();
    ctx.strokeStyle = a.failAt === -1 ? C.green : C.red;
    ctx.stroke();
    drawLabel(ctx, a.msg, pad + 14, by + 18, {
      color: a.failAt === -1 ? C.green : C.red,
      size: 12,
      weight: '600',
    });
  });
}
