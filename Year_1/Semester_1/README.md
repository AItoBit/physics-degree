# Physics degree · First semester

Eleven English books across five subjects. The 164 chapters include 164 solved problems and 519 named results in Lean 4.

Each PDF has linked contents, a figure, three reading routes and a verification index. The Lean source doubles as the Verso edition.

[Start here · From a measurement to a proof](Reading.md) introduces the notation and works through a complete argument.

[Read all eleven books online in Verso](https://aitobit.github.io/physics-degree/Year_1/Semester_1/Verso/). For offline reading, [download the Verso edition](Verso.zip), extract the archive and follow START.txt.

## [Analysis I](01_Analysis_I/)

| Book | PDF | Lean and Verso | Chapters | Results | Solved problems |
|:--|:--|:--|--:|--:|--:|
| Differential Calculus | [Read](01_Analysis_I/Differential.pdf) | [Differential.lean](01_Analysis_I/AnalysisI/Differential.lean) | 12 | 36 | 12 |
| Integral Calculus | [Read](01_Analysis_I/Integral.pdf) | [Integral.lean](01_Analysis_I/AnalysisI/Integral.lean) | 13 | 39 | 13 |
| Real Analysis | [Read](01_Analysis_I/RealAnalysis.pdf) | [RealAnalysis.lean](01_Analysis_I/AnalysisI/RealAnalysis.lean) | 12 | 48 | 12 |

## [General Physics I](02_General_Physics_I/)

| Book | PDF | Lean and Verso | Chapters | Results | Solved problems |
|:--|:--|:--|--:|--:|--:|
| Laws of Physics | [Read](02_General_Physics_I/Laws.pdf) | [Laws.lean](02_General_Physics_I/GeneralPhysicsI/Laws.lean) | 16 | 48 | 16 |
| Mechanics and Waves | [Read](02_General_Physics_I/Mechanics.pdf) | [Mechanics.lean](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean) | 17 | 51 | 17 |
| Physical Models | [Read](02_General_Physics_I/Models.pdf) | [Models.lean](02_General_Physics_I/GeneralPhysicsI/Models.lean) | 13 | 52 | 13 |

## [Programming](03_Programming/)

| Book | PDF | Lean and Verso | Chapters | Results | Solved problems |
|:--|:--|:--|--:|--:|--:|
| Programming in C++ | [Read](03_Programming/Cpp.pdf) | [Cpp.lean](03_Programming/Programming/Cpp.lean) | 12 | 36 | 12 |
| Programming in Python | [Read](03_Programming/Python.pdf) | [Python.lean](03_Programming/Programming/Python.lean) | 16 | 49 | 16 |
| Programming in C | [Read](03_Programming/C.pdf) | [C.lean](03_Programming/Programming/C.lean) | 20 | 61 | 20 |

## [General Chemistry](04_General_Chemistry/)

| Book | PDF | Lean and Verso | Chapters | Results | Solved problems |
|:--|:--|:--|--:|--:|--:|
| General Chemistry | [Read](04_General_Chemistry/Chemistry.pdf) | [Chemistry.lean](04_General_Chemistry/GeneralChemistry/Chemistry.lean) | 18 | 54 | 18 |

## [Linear Algebra I](05_Linear_Algebra_I/)

| Book | PDF | Lean and Verso | Chapters | Results | Solved problems |
|:--|:--|:--|--:|--:|--:|
| Linear Algebra | [Read](05_Linear_Algebra_I/LinearAlgebra.pdf) | [LinearAlgebra.lean](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean) | 15 | 45 | 15 |

## Rebuild and check

Use the Lean version specified in lean-toolchain. From this directory with Lake and Python 3, run

    lake exe cache get
    lake build
    lake env python verify.py --built
    lake query :literateHtml
    python -m http.server 8000 --directory .lake/build/literate-html

The compiled audit imports all eleven volumes and checks the axiom dependencies of each named result. Run **lake env python verify.py** without the flag to recheck each source independently.

Open [the local edition](http://localhost:8000/). For a single book, try **lake build Programming.C** and **lake env python verify.py C**. Each book can be read on its own. The common project pins Mathlib and Verso for all five courses.

[Verification index](Verification.md) · [Programming examples](03_Programming/README.md)

The proof check covers the precise propositions in these volumes. A physical law introduced as an assumption remains an assumption. For C, C++ and Python the models describe selected values, transitions and invariants. The executable examples have separate tests.

## Regenerate the editions

Run python tools/navigation.py to rebuild the guides. To typeset the PDFs, install ReportLab and point BOOK_FONTS to a directory with Source Serif 4 and Source Sans 3 in Regular and Semibold, and JuliaMono Regular, as static TrueType files. Run python tools/print_books.py. Run python tools/study.py with PyMuPDF installed to refresh the figures in Verso. Rebuild the site with lake query :literateHtml and run python tools/package_site.py to check the book links, chapters and declaration names and create Verso.zip.
