# Physics Degree · Year 1, Semester 2

[Read the eleven books online](https://aitobit.github.io/physics-degree/Year_1/Semester_2/) · [Download the Verso website](Verso.zip)

Eleven standalone English volumes share one project. Choose a volume for its
reading routes, chapter index, solved exercises and Lean declarations.

## Analysis II

* [Multivariable Calculus](01_Analysis_II/01_Multivariable_Calculus/) — Track a signal on a landscape, bound its error and integrate over solids.
* [Vector Calculus](01_Analysis_II/02_Vector_Calculus/) — Follow a moving sensor from velocity to work, circulation and flux.
* [Basic Analysis II](01_Analysis_II/03_Basic_Analysis_II/) — Study how local measurements and limiting processes recover functions.

## General Physics II

* [Thermal and Electromagnetic Physics](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/) — Account for energy in a thermal system, circuit or field.
* [Optics and Modern Physics](02_General_Physics_II/02_Optics_and_Modern_Physics/) — Infer physical quantities from light, frequencies and particle counts.

## Numerical Methods

* [Numerical Methods for Engineers](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/) — Compare numerical models by stability, cost and conservation.
* [Numerical Analysis](03_Numerical_Methods/02_Numerical_Methods/) — Analyze rounding, convergence, interpolation and approximation error.

## Experimental Physics

* [Physics Laboratory](04_Experimental_Physics/01_Physics_Laboratory/) — Turn readings into tests of motion, balance and energy.
* [Data Analysis and Fitting](04_Experimental_Physics/02_Data_Analysis_and_Fitting/) — Use residuals, uncertainty and withheld data to compare models.

## Linear Algebra II

* [Linear Algebra II](05_Linear_Algebra_II/01_Linear_Algebra/) — Recover information from linear measurements and their spectra.
* [Tensor Calculus](05_Linear_Algebra_II/02_Tensor_Calculus/) — Track which quantities survive a change of coordinates.

## Reading with Verso

Run the following commands from this directory with Lean's toolchain manager
and Python 3.11 or newer available.

```sh
lake exe cache get
lake build
python verify.py
lake build :literateHtml
python -m http.server 8000 --directory .lake/build/literate-html
```

Open [the local reader](http://localhost:8000/). The web edition and the
checked proofs come from the same Lean modules. For one book, for example,
run `lake build BasicAnalysis`. To reduce peak memory use, build one volume
at a time.

[Verification guide](Verification.lean) · [Per-volume reports](Verification.md)

These volumes develop selected topics at undergraduate level. Each exercise
in this edition comes with its solution. The verification reports count
named declarations in this edition. They make no claim about the number of
other problems one could pose in a subject.
