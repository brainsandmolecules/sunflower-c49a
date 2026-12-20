/**
 * Main boot controller: parallel JSON asset fetch, scrollspy, progress bar, KaTeX, and scene mounting.
 */
import { initChapter0, initChapter1, initHeroScene } from './scenes_part1.js';
import { initChapter2, initChapter3 } from './scenes_part2.js';
import { initChapter4, initChapter5, initChapter6 } from './scenes_finale.js';

function initNavigation() {
  const bar = document.getElementById('top-progress');
  const railLinks = Array.from(document.querySelectorAll('.chapter-rail a'));
  const sections = Array.from(document.querySelectorAll('section.chapter[id]'));

  const updateProgress = () => {
    const scrollTop = window.scrollY || document.documentElement.scrollTop;
    const maxScroll = Math.max(1, document.documentElement.scrollHeight - window.innerHeight);
    if (bar) bar.style.width = `${Math.min(100, (scrollTop / maxScroll) * 100)}%`;
  };
  window.addEventListener('scroll', updateProgress, { passive: true });
  updateProgress();

  if (sections.length > 0 && railLinks.length > 0) {
    const linkById = new Map(railLinks.map((a) => [a.getAttribute('href')?.slice(1), a]));
    const obs = new IntersectionObserver(
      (entries) => {
        entries.forEach((entry) => {
          if (entry.isIntersecting) {
            railLinks.forEach((a) => a.classList.remove('active'));
            const active = linkById.get(entry.target.id);
            if (active) active.classList.add('active');
          }
        });
      },
      { rootMargin: '-25% 0px -65% 0px', threshold: 0.01 }
    );
    sections.forEach((sec) => obs.observe(sec));
  }
}

function renderKaTeX() {
  if (typeof window.renderMathInElement === 'function') {
    window.renderMathInElement(document.body, {
      delimiters: [
        { left: '$$', right: '$$', display: true },
        { left: '$', right: '$', display: false },
      ],
      throwOnError: false,
    });
  }
}

async function boot() {
  initNavigation();
  renderKaTeX();
  window.addEventListener('load', renderKaTeX);
  // Also re-render KaTeX whenever a <details> drawer opens in case of lazy layout
  document.querySelectorAll('details').forEach((d) => {
    d.addEventListener('toggle', () => {
      if (d.open) renderKaTeX();
    });
  });

  try {
    const [manifest, erasureData, autoData] = await Promise.all([
      fetch('./assets/manifest.json').then((r) => r.json()),
      fetch('./assets/erasure_data.json').then((r) => r.json()),
      fetch('./assets/automaton_data.json').then((r) => r.json()),
    ]);

    initHeroScene();
    initChapter0(erasureData);
    initChapter1(manifest);
    initChapter2(erasureData);
    initChapter3();
    initChapter4(autoData);
    initChapter5(autoData);
    initChapter6();
  } catch (err) {
    console.error('Failed to boot Constant 49a explainer:', err);
  }
}

if (document.readyState === 'loading') {
  document.addEventListener('DOMContentLoaded', boot);
} else {
  boot();
}
