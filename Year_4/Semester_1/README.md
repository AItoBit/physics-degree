# Physics · Year four · Semester 1

[Download the offline Verso reader](Verso-Reader.zip?raw=true). Extract the archive and open `Verso/index.html`. The linked PDFs work independently. Each volume closes with a workshop of additional solved problems. Start with the primer for the background shared by the books. Every chapter combines an argument in English with a worked example, a hint, a solution and a note about what the model assumes.

| Book | Print | Source | Chapters | Exercises | Named results |
| --- | --- | --- | ---: | ---: | ---: |
| A guide to physical reasoning and Lean | [PDF](Primer.pdf) | [Lean & Verso](Primer.lean) | 5 | 5 | 15 |
| Electrodynamics | [PDF](01_Electrodynamics/Electrodynamics.pdf) | [Lean & Verso](01_Electrodynamics/Electrodynamics.lean) | 9 | 13 | 27 |
| Atomic Spectroscopy | [PDF](02_Atomic_Molecular_Physics/Spectroscopy.pdf) | [Lean & Verso](02_Atomic_Molecular_Physics/Spectroscopy.lean) | 9 | 12 | 23 |
| Electronic Structure and Density Functionals | [PDF](02_Atomic_Molecular_Physics/ElectronicStructure.pdf) | [Lean & Verso](02_Atomic_Molecular_Physics/ElectronicStructure.lean) | 9 | 12 | 22 |
| Molecular Quantum Mechanics | [PDF](02_Atomic_Molecular_Physics/QuantumChemistry.pdf) | [Lean & Verso](02_Atomic_Molecular_Physics/QuantumChemistry.lean) | 9 | 12 | 23 |
| Nuclear Models and Symmetries | [PDF](03_Nuclear_Particle_Physics/NuclearModels.pdf) | [Lean & Verso](03_Nuclear_Particle_Physics/NuclearModels.lean) | 9 | 12 | 24 |
| Quantum Methods for Nuclear Physics | [PDF](03_Nuclear_Particle_Physics/AppliedPhysics.pdf) | [Lean & Verso](03_Nuclear_Particle_Physics/AppliedPhysics.lean) | 9 | 12 | 23 |
| Fluid Physics | [PDF](04_Fluid_Physics/FluidPhysics.pdf) | [Lean & Verso](04_Fluid_Physics/FluidPhysics.lean) | 9 | 13 | 30 |
| Solid State Physics | [PDF](05_Solid_State_Physics/SolidState.pdf) | [Lean & Verso](05_Solid_State_Physics/SolidState.lean) | 9 | 12 | 23 |
| Quantum Mechanics | [PDF](06_Quantum_Mechanics/QuantumMechanics.pdf) | [Lean & Verso](06_Quantum_Mechanics/QuantumMechanics.lean) | 9 | 12 | 23 |
| Managing a Physics Project | [PDF](07_Projects/Projects.pdf) | [Lean & Verso](07_Projects/Projects.lean) | 9 | 14 | 30 |
| Spacetime and Gravitation | [PDF](08_General_Relativity/Relativity.pdf) | [Lean & Verso](08_General_Relativity/Relativity.lean) | 10 | 13 | 27 |

The 11 books have **100 chapters, 137 solved exercises and 275 named results** excluding the shared primer. This is a developing edition. These counts apply to exercises written here. Complete syllabus and exercise coverage is still in progress.

## Reading the proofs

Use the [exercise index](checks/exercises.md) to jump from individual problems to their Lean statements. Follow the [verification guide](Verification.lean) and compare the [declaration inventory](checks/coverage.json) with the [Lean axiom log](checks/lean.log). Each named theorem or lemma is checked in Lean 4.36.0 with the standard library. The hypotheses, domains and the scope notes matter. In particular, exact rational identities do not automatically establish real analysis or validate empirical laws. The prose also includes physical interpretations, estimates and practical advice outside the formal claims.

## Build from this folder

Use Python 3.10 or later, Lean 4.36.0 and Lake. For the last command put the Verso 4.36.0 executables `verso-literate` and `verso-literate-html` on PATH.

```sh
python verify.py
lake build
python build_verso.py
```

The checker imports Std once and concatenates the namespace-preserving book bodies. It audits named declarations with `#print axioms` and records SHA-256 digests of UTF-8 sources with LF line endings. The Verso build checks those digests before elaborating each source separately. The reader and the print edition use the same opening figures.

If local browser restrictions prevent search from loading, run `python -m http.server 8136 --bind 127.0.0.1` in the extracted folder and open [the local reader](http://127.0.0.1:8136/Verso/).

## Refresh the print edition

With the Python package `pypdf` and a Chromium-based browser installed, run `python build_print.py`. Set the `CHROME` environment variable to the browser executable if needed. Use `python build_print.py --html` for HTML previews in `.lake/print`. Choose a single book by passing its module name. The PDF builder checks the generated page count.
