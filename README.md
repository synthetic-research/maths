# maths

Concrete mathematics in Narya, a proof assistant for higher observational type theory (HOTT), a computational form of homotopy type theory (HoTT). This is foundational research conducted through concrete examples: each topic is worth studying for its own sake, and formalising it tests what homotopy type theory can express.

## Objectives

1. Explore concrete mathematical topics and examples that show surprising connections between broad fields.
2. Formalise them, or even reformulate them, in Narya, a new HoTT-based prover, to test the expressive power of HoTT itself.
3. Create a mathematical library that shows concrete possibilities of synthetic mathematics.

## Layout

- `lib/`: the shared library. `lib/README.md` lists its files and conventions, and says what a passing check does and does not establish.
- `topics/`: one directory per exploration, each with its own README.
- `scripts/check-narya.sh`: type-checks every source under `lib/` and `topics/` with the pinned Narya 900e3a0, and rejects axioms and holes. It downloads Narya and verifies its hashes; set `NARYA` to use a binary already downloaded, whose hash is still verified. CI runs the script on every pull request and on every push to `main`.
- `scripts/recursion-audit.py`: a reading aid for what Narya does not check, namely termination, productivity and strict positivity. It lists the recursive definitions and datatypes, each with the argument it found that it is acceptable, and prints the rest for reading by hand. Its tests are in `scripts/recursion-audit-tests` and run with `--test`. CI runs neither, and a definition it accepts is not thereby proved; `lib/README.md` says what was read by hand.

## Licence

Unless a file says otherwise, the contents of this repository are licensed under the Apache License, Version 2.0; the text is in `LICENSE`.

Two files are exceptions: `lib/univalence.ny`, which is adapted from Narya's univalence example, and `topics/sandpiles/triangle_trees.ny`, which imports it. Like Narya, they are licensed under the GNU General Public License, version 3 or later, as each says at its top; the text is in `LICENSES/GPL-3.0-or-later.txt`. A file that imports a GPL-licensed file forms a combined work with it, which is distributed under GPL-3.0-or-later; the Apache-licensed files it uses remain available under Apache-2.0 on their own.
