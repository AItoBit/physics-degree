# Physics · Year four · Semester 2

[Download the offline Verso reader](Verso-Reader.zip?raw=true). Extract the archive and open `Verso/index.html`. The linked PDFs work independently. Start with the primer for the background shared by the books. Every chapter combines an argument in English with a worked example, a hint, a solution and a note about what the model assumes.

| Book | Print | Source | Chapters | Exercises | Named results |
| --- | --- | --- | ---: | ---: | ---: |
| A guide to physical reasoning and Lean | [PDF](Primer.pdf) | [Lean & Verso](Primer.lean) | 5 | 5 | 15 |
| Stellar Structure and Evolution | [PDF](01_Astrophysics/Stellar.pdf) | [Lean & Verso](01_Astrophysics/Stellar.lean) | 8 | 9 | 23 |
| Radiation in High-Energy Astrophysics | [PDF](01_Astrophysics/Radiation.pdf) | [Lean & Verso](01_Astrophysics/Radiation.lean) | 8 | 9 | 21 |
| Semiconductor Devices and Circuits | [PDF](02_Physical_Electronics/Electronics.pdf) | [Lean & Verso](02_Physical_Electronics/Electronics.lean) | 10 | 11 | 26 |
| Quantum Collision Theory | [PDF](03_Nuclear_Structure_Reactions/ReactionTheory.pdf) | [Lean & Verso](03_Nuclear_Structure_Reactions/ReactionTheory.lean) | 8 | 9 | 21 |
| Symmetries and Reaction Observables | [PDF](03_Nuclear_Structure_Reactions/NuclearReactions.pdf) | [Lean & Verso](03_Nuclear_Structure_Reactions/NuclearReactions.lean) | 8 | 9 | 21 |
| Complex Systems | [PDF](04_Complex_Systems/Complexity.pdf) | [Lean & Verso](04_Complex_Systems/Complexity.lean) | 9 | 10 | 26 |
| Quantum Information | [PDF](05_Quantum_Information/QuantumInformation.pdf) | [Lean & Verso](05_Quantum_Information/QuantumInformation.lean) | 8 | 9 | 24 |
| Nanoelectronics | [PDF](06_Nanoelectronics/Nanoelectronics.pdf) | [Lean & Verso](06_Nanoelectronics/Nanoelectronics.lean) | 8 | 9 | 22 |
| Quantum Field Theory | [PDF](07_Fields_Particles/QuantumFields.pdf) | [Lean & Verso](07_Fields_Particles/QuantumFields.lean) | 8 | 9 | 20 |
| The Standard Model | [PDF](07_Fields_Particles/StandardModel.pdf) | [Lean & Verso](07_Fields_Particles/StandardModel.lean) | 8 | 9 | 20 |
| Writing a Physics Thesis | [PDF](08_Final_Project/Thesis.pdf) | [Lean & Verso](08_Final_Project/Thesis.lean) | 7 | 8 | 21 |
| LaTeX for Physics | [PDF](08_Final_Project/Typesetting.pdf) | [Lean & Verso](08_Final_Project/Typesetting.lean) | 7 | 8 | 21 |

The 12 books have **97 chapters, 109 solved exercises and 266 named results** excluding the shared primer. This is a developing edition. These counts apply to exercises written here. Complete syllabus and exercise coverage is still in progress.

## Reading the proofs

Follow the [verification guide](Verification.lean) and compare the [declaration inventory](checks/coverage.json) with the [Lean axiom log](checks/lean.log). Each named theorem or lemma is checked in Lean 4.36.0 with the standard library. The hypotheses, domains and the scope notes matter. In particular, exact rational identities do not automatically establish real analysis or validate empirical laws. The prose also includes physical interpretations, estimates and practical advice outside the formal claims.

## Build from this folder

Use Python 3.10 or later, Lean 4.36.0 and Lake. For the last command put the Verso 4.36.0 executables `verso-literate` and `verso-literate-html` on PATH.

```sh
python verify.py
lake build
python build_verso.py
```

The checker imports Std once and concatenates the namespace-preserving book bodies. It audits named declarations with `#print axioms` and records SHA-256 digests of UTF-8 sources with LF line endings. The Verso build checks those digests before elaborating each source separately. PDFs are print snapshots. Rebuild them separately when editing the text.

If local browser restrictions prevent search from loading, run `python -m http.server 8136 --bind 127.0.0.1` in the extracted folder and open [the local reader](http://127.0.0.1:8136/Verso/).
