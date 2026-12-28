# Physics Degree · Year 2

Choose an independent book. Open the HTML files locally to read offline. Use the Lean sources for the interactive Verso edition and the exact formal statements.

1. [Direct Current](Semester_1/01_Circuits/01_Direct_Current/) · 13 chapters · 52 named results
2. [Alternating Current](Semester_1/01_Circuits/02_Alternating_Current/) · 14 chapters · 56 named results
3. [Classical Mechanics](Semester_1/02_Mechanics/01_Classical_Mechanics/) · 13 chapters · 52 named results
4. [Complex Analysis](Semester_1/03_Mathematical_Methods_I/01_Complex_Analysis/) · 13 chapters · 52 named results
5. [Differential Equations](Semester_1/04_Mathematical_Methods_II/01_Differential_Equations/) · 13 chapters · 52 named results
6. [Thermodynamics and Chemical Change](Semester_1/05_Thermodynamics/01_Thermodynamics_and_Chemistry/) · 15 chapters · 60 named results
7. [Statistical Mechanics](Semester_2/06_Thermodynamics_II/01_Statistical_Mechanics/) · 13 chapters · 52 named results

## Read and reproduce

Each source file is a standalone Lean module. Its module comments supply the English text for Verso Literate. No volume imports another. For offline reading open [the bookshelf](index.html) after downloading the directory. The per-book reader includes the figures, chapter links and collapsible worked solutions. The Lean editor and the Verso site provide the formal view.

Run the following in this directory with Elan and Python 3.11 or later. The pinned toolchain is Lean 4.36.0. Mathlib and Verso are pinned in the manifest. The first compilation needs network access for these dependencies.

```sh
lake exe cache get
lake build
lake env python verify.py
lake build :literateHtml
python -m http.server 8000 --directory .lake/build/literate-html
```

Open [the local site](http://localhost:8000/). On a memory-constrained machine build and verify individual libraries in sequence, for example with `lake build Thermodynamics` and `lake env python verify.py Thermodynamics`.

## What the evidence covers

The verification program re-elaborates the source, rejects warnings and unfinished proofs, then runs `#check` and `#print axioms` for each named result. A report includes the normalized source digest, declaration names, line numbers and the actual subset of Lean's standard foundational principles used by each proof. Inspect the verification page inside each book. Physical model assumptions, empirical validity, figure accuracy and agreement between prose and formulas require human review.

After changing a volume, run `lake env python verify.py --record` followed by `python readers.py` to regenerate the reports, offline books and site navigation. Review the evidence changes alongside the source.
