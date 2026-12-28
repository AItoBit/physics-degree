# Physics Degree

[Read the Physics Degree library](https://aitobit.github.io/physics-degree/)

The repository and online library follow the same order: year, semester, numbered course, then book. Start with a semester to browse its course folders, or open its online index for the Verso books and available PDF editions.

| Year | Semester 1 | Semester 2 |
| --- | --- | --- |
| 1 | [GitHub](Year_1/Semester_1/) · [Read online](https://aitobit.github.io/physics-degree/Year_1/Semester_1/) | [GitHub](Year_1/Semester_2/) · [Read online](https://aitobit.github.io/physics-degree/Year_1/Semester_2/) |
| 2 | [GitHub](Year_2/Semester_1/) · [Read online](https://aitobit.github.io/physics-degree/Year_2/Semester_1/) | [GitHub](Year_2/Semester_2/) · [Read online](https://aitobit.github.io/physics-degree/Year_2/Semester_2/) |
| 3 | [GitHub](Year_3/Semester_1/) · [Read online](https://aitobit.github.io/physics-degree/Year_3/Semester_1/) | [GitHub](Year_3/Semester_2/) · [Read online](https://aitobit.github.io/physics-degree/Year_3/Semester_2/) |
| 4 | [GitHub](Year_4/Semester_1/) · [Read online](https://aitobit.github.io/physics-degree/Year_4/Semester_1/) | [GitHub](Year_4/Semester_2/) · [Read online](https://aitobit.github.io/physics-degree/Year_4/Semester_2/) |

[Physics in Eleven Experiments](https://aitobit.github.io/physics-degree/Year_3/Fieldbook/) accompanies both third-year semesters. Each course page links to its chapter where available.

To build the site locally, first run `lake build :literateHtml` in `Year_2/Semester_2/01_Astrophysics_Foundations` and copy the contents of its `.lake/build/literate-html/` to `_site/_readers/astrophysics/` at the repository root. From the root, run `python3 Pages/assemble.py` with Python 3.11 or later and serve `_site` over HTTP. GitHub Actions also exports the PDF editions using `--export-pdf`.
