import Std

/-!
# Verification · Semester 2

The 12 volumes contain 97 chapters, 109 exercises with worked solutions and 266 named results. The primer is counted separately below. These totals describe this edition. The full subject syllabi and exhaustive problem coverage remain open.

Each proof establishes the proposition printed before its proof term. A physical law or empirical fit may enter as a hypothesis. Check which variables range over rationals, integers or a finite set. A continuous argument in English can have only its algebraic step formalized. Each chapter closes with a scope note.

## Counts by module

* [A guide to physical reasoning and Lean](Primer/index.html) — 5 chapters, 5 exercises, 15 results.

* [Stellar Structure and Evolution](Stellar/index.html) — 8 chapters, 9 exercises, 23 results.

* [Radiation in High-Energy Astrophysics](Radiation/index.html) — 8 chapters, 9 exercises, 21 results.

* [Semiconductor Devices and Circuits](Electronics/index.html) — 10 chapters, 11 exercises, 26 results.

* [Quantum Collision Theory](ReactionTheory/index.html) — 8 chapters, 9 exercises, 21 results.

* [Symmetries and Reaction Observables](NuclearReactions/index.html) — 8 chapters, 9 exercises, 21 results.

* [Complex Systems](Complexity/index.html) — 9 chapters, 10 exercises, 26 results.

* [Quantum Information](QuantumInformation/index.html) — 8 chapters, 9 exercises, 24 results.

* [Nanoelectronics](Nanoelectronics/index.html) — 8 chapters, 9 exercises, 22 results.

* [Quantum Field Theory](QuantumFields/index.html) — 8 chapters, 9 exercises, 20 results.

* [The Standard Model](StandardModel/index.html) — 8 chapters, 9 exercises, 20 results.

* [Writing a Physics Thesis](Thesis/index.html) — 7 chapters, 8 exercises, 21 results.

* [LaTeX for Physics](Typesetting/index.html) — 7 chapters, 8 exercises, 21 results.

## Reproduce the checks

In the semester directory run `python verify.py` with Lean 4.36.0 on the path. Open `checks/coverage.json` to find a declaration, then look up its fully qualified name in `checks/lean.log`. Run `lake build` to build the modules independently.

The checker rejects missing proofs and inspects the axiom report of each named theorem and lemma. Its permitted foundations are propositional extensionality, classical choice and the quotient soundness principle. Neither measurements nor editorial advice can be validated by checking a proof term.
-/
