import Std

/-!
# Verification · Semester 2

The 12 volumes contain 109 chapters, 155 exercises with worked solutions and 317 named results. The primer is counted separately below. These totals describe this edition. The full subject syllabi and exhaustive problem coverage remain open.

Each proof establishes the proposition printed before its proof term. A physical law or empirical fit may enter as a hypothesis. Check which variables range over rationals, integers or a finite set. A continuous argument in English can have only its algebraic step formalized. Each chapter closes with a scope note.

## Counts by module

* [A guide to physical reasoning and Lean](Primer/index.html) — 5 chapters, 5 exercises, 15 results.

* [Stellar Structure and Evolution](Stellar/index.html) — 9 chapters, 13 exercises, 28 results.

* [Radiation in High-Energy Astrophysics](Radiation/index.html) — 9 chapters, 13 exercises, 25 results.

* [Semiconductor Devices and Circuits](Electronics/index.html) — 11 chapters, 16 exercises, 32 results.

* [Quantum Collision Theory](ReactionTheory/index.html) — 9 chapters, 12 exercises, 24 results.

* [Symmetries and Reaction Observables](NuclearReactions/index.html) — 9 chapters, 12 exercises, 24 results.

* [Complex Systems](Complexity/index.html) — 10 chapters, 15 exercises, 32 results.

* [Quantum Information](QuantumInformation/index.html) — 9 chapters, 12 exercises, 27 results.

* [Nanoelectronics](Nanoelectronics/index.html) — 9 chapters, 12 exercises, 25 results.

* [Quantum Field Theory](QuantumFields/index.html) — 9 chapters, 12 exercises, 23 results.

* [The Standard Model](StandardModel/index.html) — 9 chapters, 12 exercises, 23 results.

* [Writing a Physics Thesis](Thesis/index.html) — 8 chapters, 13 exercises, 27 results.

* [LaTeX for Physics](Typesetting/index.html) — 8 chapters, 13 exercises, 27 results.

## Reproduce the checks

In the semester directory run `python verify.py` with Lean 4.36.0 on the path. Open `checks/coverage.json` to find a declaration, then look up its fully qualified name in `checks/lean.log`. Run `lake build` to build the modules independently.

The checker rejects missing proofs and inspects the axiom report of each named theorem and lemma. Its permitted foundations are propositional extensionality, classical choice and the quotient soundness principle. Neither measurements nor editorial advice can be validated by checking a proof term.
-/
