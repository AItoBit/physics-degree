import Std

/-!
# Verification · Semester 1

The 11 volumes contain 89 chapters, 100 exercises with worked solutions and 234 named results. The primer is counted separately below. These totals describe this edition. The full subject syllabi and exhaustive problem coverage remain open.

Each proof establishes the proposition printed before its proof term. A physical law or empirical fit may enter as a hypothesis. Check which variables range over rationals, integers or a finite set. A continuous argument in English can have only its algebraic step formalized. Each chapter closes with a scope note.

## Counts by module

* [A guide to physical reasoning and Lean](Primer/index.html) — 5 chapters, 5 exercises, 15 results.

* [Electrodynamics](Electrodynamics/index.html) — 8 chapters, 9 exercises, 22 results.

* [Atomic Spectroscopy](Spectroscopy/index.html) — 8 chapters, 9 exercises, 20 results.

* [Electronic Structure and Density Functionals](ElectronicStructure/index.html) — 8 chapters, 9 exercises, 19 results.

* [Molecular Quantum Mechanics](QuantumChemistry/index.html) — 8 chapters, 9 exercises, 20 results.

* [Nuclear Models and Symmetries](NuclearModels/index.html) — 8 chapters, 9 exercises, 20 results.

* [Quantum Methods for Nuclear Physics](AppliedPhysics/index.html) — 8 chapters, 9 exercises, 20 results.

* [Fluid Physics](FluidPhysics/index.html) — 8 chapters, 9 exercises, 26 results.

* [Solid State Physics](SolidState/index.html) — 8 chapters, 9 exercises, 20 results.

* [Quantum Mechanics](QuantumMechanics/index.html) — 8 chapters, 9 exercises, 20 results.

* [Managing a Physics Project](Projects/index.html) — 8 chapters, 9 exercises, 24 results.

* [Spacetime and Gravitation](Relativity/index.html) — 9 chapters, 10 exercises, 23 results.

## Reproduce the checks

In the semester directory run `python verify.py` with Lean 4.36.0 on the path. Open `checks/coverage.json` to find a declaration, then look up its fully qualified name in `checks/lean.log`. Run `lake build` to build the modules independently.

The checker rejects missing proofs and inspects the axiom report of each named theorem and lemma. Its permitted foundations are propositional extensionality, classical choice and the quotient soundness principle. Neither measurements nor editorial advice can be validated by checking a proof term.
-/
