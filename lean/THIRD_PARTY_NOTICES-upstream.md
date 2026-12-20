# Third-Party Notices and Attribution

Original contributions and CC BY-NC-SA 4.0 adaptations in this repository (`c49a-sunflower-capacity`) are licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International), Copyright (c) 2026 G. Du; portions adapted from Will Kirschenman (CC BY-NC-SA 4.0). Upstream license scopes and verbatim MIT and CC0 1.0 notices are recorded below (the full CC BY-NC-SA 4.0 license text is in `LICENSE`).

## 1. Adapted Finite-State Walk Proofs and Shared Edge Data (CC BY-NC-SA 4.0 / MIT)

- **Direct Upstream Source**: Will Kirschenman, [`willk30/optimization-certificates`](https://github.com/willk30/optimization-certificates/tree/44f4759345d070c369faa4b25e743f8c84701044/c49a-sunflower-15bit), pinned commit `44f4759345d070c369faa4b25e743f8c84701044` (`c49a-sunflower-15bit/`).
- **Upstream Adaptation Chain**: As recorded in Kirschenman's pinned [`SOURCES.md`](https://github.com/willk30/optimization-certificates/blob/44f4759345d070c369faa4b25e743f8c84701044/c49a-sunflower-15bit/SOURCES.md), Kirschenman's 15-bit walk proof, growth argument, and replay tools adapt the [26-state development](https://github.com/willk30/optimization-certificates/tree/fd69526a46df8397ea8bf793ec46d7e681502b6f/c49a-sunflower-26) by Will Kirschenman and Manan Gupta, building on earlier Lean developments by Manan Gupta ([`mnn31/sunflower-49a@be47d47`](https://github.com/mnn31/sunflower-49a/tree/be47d47aee7f50af90993df0ef80125a697b6db7)), Mitchel Fultz ([`fitchmultz/c49a-sunflower-capacity@313ca12`](https://github.com/fitchmultz/c49a-sunflower-capacity/tree/313ca1236facb932f250767ff0053792955f41f3)), and G. Du (`v1`, commit `b5b9c627d75096ccbfd5288ec94977cd78437add`).
- **Upstream Licenses**:
  - `c49a-sunflower-15bit/Lean/` (`Lean/Walk.lean`, etc.): **CC BY-NC-SA 4.0** (matching this repository's license).
  - Repository root `LICENSE` and `c49a-sunflower-15bit/Replay/` (`Replay/LICENSE`): **MIT License** (verbatim license and copyright notice reproduced in Section 3 below).
  - `c49a-sunflower-15bit/Replay/Gupta-NOTICE.txt`: **CC0 1.0 Universal** for Manan Gupta's underlying set list and certificate data (reproduced in Section 2 below).
- **Adapted Lean Code (CC BY-NC-SA 4.0)**:
  - `lower-bound-lean/C49a/Automaton.lean` (lines 20–113, declarations `Rel3`, `Fam`, `Edges`, `Strong`, `Layer`, `split_disjSum`, `choices`, `emit`, `prepend`, `recover`, `prepend_strong`, `prepend_card`, `count`, `walks`) is adapted from `c49a-sunflower-15bit/Lean/Walk.lean` (renamed `split` to `split_disjSum` and ported to Lean 4.36.0 `module` syntax).
  - Additions in `lower-bound-lean/C49a/Automaton.lean` include the integer sub-eigenvector lower bound (`count_subeig_lower`) and stride-15 asymptotic transfer (`stride15_asymptotics`) for the 10-state automaton.
- **Shared Edge Word Data (`lower-bound-lean/C49a/Data.lean`)**:
  - No Lean or Python source code from `Replay/` is copied here. Among the 40 non-empty 15-bit edge tries (2,593 edge words total), 8 edges have decoded word sets matching those in Kirschenman's pinned `c49a-sunflower-15bit/Replay/*.txt` data files (1,875 words total):
    - Four `{0, 1} × {0, 1}` base edges (`0 -> 0`, `0 -> 1`, `1 -> 0`, `1 -> 1`; 1,754 words), reproduced from Kirschenman's `Replay/{0,1,4,5}.txt`. His README identifies the 17-point, 1,754-set family, and the `Replay/` directory includes Gupta's CC0 1.0 notice, reproduced below.
    - Four non-base edges (`0 -> 2` [12 words], `0 -> 3` [10 words], `2 -> 1` [35 words], `3 -> 1` [64 words]; 121 words total), matching decoded word sets from `Replay/{2,3,9,13}.txt` (MIT-licensed upstream directory; full MIT notice reproduced below).
  - Four edges among `{0, 1, 2, 3}` were modified by three insertions and three deletions in total (`2 -> 0`: 82 retained, +1; `3 -> 0`: 139 retained, -1; `3 -> 2`: 40 retained, +1/-1; `3 -> 3`: 1 retained, +1/-1), retaining 262 of their 265 original edge-word entries (together with the 8 unchanged edges, 2,137 of the 2,593 edge-word entries match upstream). The six added states `{4, 5, 6, 7, 8, 9}` contribute 453 new edge-word entries on 28 new edges.

## 2. Gupta's CC0 Notice Distributed with the Upstream Replay Files

The four `{0, 1} × {0, 1}` base edge word sets (1,754 words) are reproduced from Kirschenman's pinned `c49a-sunflower-15bit/Replay/{0,1,4,5}.txt` (`44f4759345d070c369faa4b25e743f8c84701044`). His README identifies the 17-point family, and the `Replay/` directory includes `Replay/Gupta-NOTICE.txt` (reproduced verbatim below). The original authorship of the 17-point family is not separately established here:

```text
CC0 1.0 Universal. To the extent possible under law, Manan Gupta has waived all copyright and related rights to the set list and certificate data in this repository. The code is released under the MIT License.
```

(Note: Manan Gupta's separate GitHub repository [`mnn31/sunflower-49a`](https://github.com/mnn31/sunflower-49a) documents a 26-point, 105,730-set construction; the 17-point, 1,754-set data reused here comes from Kirschenman's pinned `Replay/{0,1,4,5}.txt` files.)

## 3. Reproduced Upstream MIT License Notice (`Replay/LICENSE`)

Verbatim notice from [`willk30/optimization-certificates/c49a-sunflower-15bit/Replay/LICENSE`](https://github.com/willk30/optimization-certificates/blob/44f4759345d070c369faa4b25e743f8c84701044/c49a-sunflower-15bit/Replay/LICENSE) (commit `44f4759345d070c369faa4b25e743f8c84701044`):

```text
MIT License

Copyright (c) 2026 Will Kirschenman

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
