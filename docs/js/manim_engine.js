/**
 * Manim-inspired Canvas 2D rendering engine & rate functions.
 * Exact 3b1b/manim palette + shifted logistic sigmoid transitions + HiDPI viewport-gated loop.
 */

export const C = {
  bg: '#000000',
  card: '#121722',
  grid: '#182232',
  axis: '#29ABCA',
  blueA: '#C7E9F1',
  blueB: '#9CDCEB',
  blue: '#58C4DD',
  blueD: '#29ABCA',
  blueE: '#236B8E',
  green: '#83C167',
  greenE: '#699C52',
  yellow: '#F7D96F',
  yellowE: '#E8C11C',
  gold: '#F0AC5F',
  teal: '#5CD0B3',
  purple: '#9A72AC',
  red: '#FC6255',
  text: '#ECEFF4',
  muted: '#9BA6B8',
};

export const clamp01 = (t) => (t < 0 ? 0 : t > 1 ? 1 : t);
export const lerp = (a, b, t) => a + (b - a) * t;

export function sigmoid(x) {
  return 1.0 / (1.0 + Math.exp(-x));
}

export function smooth(t, inflection = 10.0) {
  const err = sigmoid(-inflection / 2);
  return clamp01((sigmoid(inflection * (t - 0.5)) - err) / (1 - 2 * err));
}

export function rushInto(t, inflection = 10.0) {
  return 2 * smooth(t / 2, inflection);
}

export function rushFrom(t, inflection = 10.0) {
  return 2 * smooth(t / 2 + 0.5, inflection) - 1;
}

export function thereAndBack(t, inflection = 10.0) {
  return smooth(t < 0.5 ? 2 * t : 2 * (1 - t), inflection);
}

export function hexAlpha(hex, alpha) {
  const h = hex.replace('#', '');
  const r = parseInt(h.slice(0, 2), 16);
  const g = parseInt(h.slice(2, 4), 16);
  const b = parseInt(h.slice(4, 6), 16);
  return `rgba(${r}, ${g}, ${b}, ${alpha})`;
}

/**
 * Viewport-gated HiDPI Canvas wrapper.
 * Resizes smoothly via ResizeObserver and pauses RAF automatically when offscreen.
 */
export class ManimCanvas {
  constructor(canvas, height, onFrame) {
    this.canvas = canvas;
    this.ctx = canvas.getContext('2d');
    this.targetHeight = height;
    this.onFrame = onFrame;
    this.width = 800;
    this.height = height;
    this.visible = true;
    this.rafId = null;
    this.lastTs = null;
    this.elapsed = 0;

    this._measure();

    this.resizeObs = new ResizeObserver(() => {
      this._measure();
      this.renderOnce();
    });
    if (canvas.parentElement) {
      this.resizeObs.observe(canvas.parentElement);
    }

    this.interObs = new IntersectionObserver(
      (entries) => {
        const isVis = entries.some((e) => e.isIntersecting);
        this.visible = isVis;
        if (isVis && !this.rafId) {
          this.lastTs = null;
          this._loop();
        }
      },
      { threshold: 0.02 }
    );
    this.interObs.observe(canvas);
    this._loop();
  }

  _measure() {
    const parentW = this.canvas.parentElement
      ? this.canvas.parentElement.clientWidth
      : 800;
    const cssW = Math.max(280, Math.round(parentW));
    const cssH = this.targetHeight;
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    this.width = cssW;
    this.height = cssH;
    this.canvas.width = Math.round(cssW * dpr);
    this.canvas.height = Math.round(cssH * dpr);
    this.canvas.style.width = `${cssW}px`;
    this.canvas.style.height = `${cssH}px`;
    this.ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  }

  renderOnce() {
    this.ctx.save();
    this.ctx.fillStyle = C.bg;
    this.ctx.fillRect(0, 0, this.width, this.height);
    this.onFrame(this.ctx, this.width, this.height, 0, this.elapsed);
    this.ctx.restore();
  }

  _loop() {
    if (!this.visible) {
      this.rafId = null;
      return;
    }
    this.rafId = requestAnimationFrame((ts) => {
      const dt = this.lastTs === null ? 0.016 : Math.min(0.05, (ts - this.lastTs) / 1000);
      this.lastTs = ts;
      this.elapsed += dt;
      this.ctx.save();
      this.ctx.fillStyle = C.bg;
      this.ctx.fillRect(0, 0, this.width, this.height);
      this.onFrame(this.ctx, this.width, this.height, dt, this.elapsed);
      this.ctx.restore();
      this._loop();
    });
  }
}

/* ---------- Shared Manim Drawing Primitives ---------- */

export function setSafeFont(ctx, size, fontSpec = 'Inter, sans-serif') {
  if (/\b\d+(?:\.\d+)?px\b/i.test(fontSpec)) {
    ctx.font = fontSpec;
  } else {
    ctx.font = `${size}px ${fontSpec}`;
  }
}

export function drawLabel(
  ctx,
  text,
  x,
  y,
  {
    color = C.text,
    size = 13,
    font = 'Inter, system-ui, sans-serif',
    align = 'left',
    baseline = 'middle',
    weight = '',
  } = {}
) {
  ctx.save();
  ctx.fillStyle = color;
  ctx.textAlign = align;
  ctx.textBaseline = baseline;
  if (weight && !/\b\d+(?:\.\d+)?px\b/i.test(font)) {
    ctx.font = `${weight} ${size}px ${font}`;
  } else {
    setSafeFont(ctx, size, font);
  }
  ctx.fillText(text, x, y);
  ctx.restore();
}

export function drawRoundRect(ctx, x, y, w, h, r = 8) {
  const rr = Math.min(r, w / 2, h / 2);
  ctx.beginPath();
  ctx.moveTo(x + rr, y);
  ctx.lineTo(x + w - rr, y);
  ctx.quadraticCurveTo(x + w, y, x + w, y + rr);
  ctx.lineTo(x + w, y + h - rr);
  ctx.quadraticCurveTo(x + w, y + h, x + w - rr, y + h);
  ctx.lineTo(x + rr, y + h);
  ctx.quadraticCurveTo(x, y + h, x, y + h - rr);
  ctx.lineTo(x, y + rr);
  ctx.quadraticCurveTo(x, y, x + rr, y);
  ctx.closePath();
}

export function drawGlowDot(ctx, x, y, r, color, glow = 10) {
  ctx.save();
  ctx.fillStyle = color;
  if (glow > 0) {
    ctx.shadowColor = color;
    ctx.shadowBlur = glow;
  }
  ctx.beginPath();
  ctx.arc(x, y, r, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
}

export function drawArrow(ctx, x1, y1, x2, y2, color, lineWidth = 2, headLen = 9, curve = 0) {
  ctx.save();
  ctx.strokeStyle = color;
  ctx.fillStyle = color;
  ctx.lineWidth = lineWidth;
  ctx.lineCap = 'round';

  let angle;
  ctx.beginPath();
  ctx.moveTo(x1, y1);
  if (Math.abs(curve) > 0.5) {
    const mx = (x1 + x2) / 2;
    const my = (y1 + y2) / 2;
    const dx = x2 - x1;
    const dy = y2 - y1;
    const len = Math.hypot(dx, dy) || 1;
    const cx = mx - (dy / len) * curve;
    const cy = my + (dx / len) * curve;
    ctx.quadraticCurveTo(cx, cy, x2, y2);
    angle = Math.atan2(y2 - cy, x2 - cx);
  } else {
    ctx.lineTo(x2, y2);
    angle = Math.atan2(y2 - y1, x2 - x1);
  }
  ctx.stroke();

  ctx.beginPath();
  ctx.moveTo(x2, y2);
  ctx.lineTo(x2 - headLen * Math.cos(angle - 0.42), y2 - headLen * Math.sin(angle - 0.42));
  ctx.lineTo(x2 - headLen * Math.cos(angle + 0.42), y2 - headLen * Math.sin(angle + 0.42));
  ctx.closePath();
  ctx.fill();
  ctx.restore();
}

export function drawBitStrip(ctx, mask, bits, x, y, cellW = 10, cellH = 14, onColor = C.blue, offColor = '#192231') {
  ctx.save();
  for (let i = 0; i < bits; i++) {
    const bit = (mask >> (bits - 1 - i)) & 1;
    const cx = x + i * (cellW + 2);
    drawRoundRect(ctx, cx, y, cellW, cellH, 2.5);
    ctx.fillStyle = bit ? onColor : offColor;
    ctx.fill();
    if (bit) {
      ctx.strokeStyle = hexAlpha('#FFFFFF', 0.28);
      ctx.lineWidth = 0.8;
      ctx.stroke();
    }
  }
  ctx.restore();
}

export function drawGrid(ctx, x0, y0, w, h, nx = 6, ny = 4) {
  ctx.save();
  ctx.strokeStyle = C.grid;
  ctx.lineWidth = 1;
  for (let i = 0; i <= nx; i++) {
    const x = x0 + (w * i) / nx;
    ctx.beginPath();
    ctx.moveTo(x, y0);
    ctx.lineTo(x, y0 + h);
    ctx.stroke();
  }
  for (let j = 0; j <= ny; j++) {
    const y = y0 + (h * j) / ny;
    ctx.beginPath();
    ctx.moveTo(x0, y);
    ctx.lineTo(x0 + w, y);
    ctx.stroke();
  }
  ctx.restore();
}

export function wirePills(containerOrIds, onSelect) {
  const buttons = Array.isArray(containerOrIds)
    ? containerOrIds.map((id) => document.getElementById(id)).filter(Boolean)
    : Array.from(document.querySelectorAll(containerOrIds));
  buttons.forEach((btn) => {
    btn.addEventListener('click', () => {
      buttons.forEach((b) => b.classList.remove('active'));
      btn.classList.add('active');
      onSelect(btn.dataset.mode || btn.id, btn);
    });
  });
  return buttons;
}
