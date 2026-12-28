# Differential Equations · Verification

Lean 4.36.0 checked every named result below. The audit allows only propext, Classical.choice and Quot.sound. The per-declaration record identifies the subset used.

From the Year_2 directory run `lake env python verify.py DifferentialEquations`. This checks the entire source, queries every declaration and compares the resulting audit with the saved evidence. The physical assumptions and choice of model require a separate scientific assessment.

| Declaration | Line | Foundational dependencies |
|---|---:|---|
| [drift](DifferentialEquations.lean#L53) | 53 | Classical.choice, Quot.sound, propext |
| [conserved](DifferentialEquations.lean#L64) | 64 | Classical.choice, Quot.sound, propext |
| [cart](DifferentialEquations.lean#L76) | 76 | Classical.choice, Quot.sound, propext |
| [unique_drift](DifferentialEquations.lean#L90) | 90 | Classical.choice, Quot.sound, propext |
| [mode](DifferentialEquations.lean#L114) | 114 | Classical.choice, Quot.sound, propext |
| [unique_mode](DifferentialEquations.lean#L127) | 127 | Classical.choice, Quot.sound, propext |
| [fit_mode](DifferentialEquations.lean#L143) | 143 | Classical.choice, Quot.sound, propext |
| [cooling](DifferentialEquations.lean#L160) | 160 | Classical.choice, Quot.sound, propext |
| [logistic_rest](DifferentialEquations.lean#L183) | 183 | Classical.choice, Quot.sound, propext |
| [logistic](DifferentialEquations.lean#L194) | 194 | Classical.choice, Quot.sound, propext |
| [midpoint](DifferentialEquations.lean#L209) | 209 | Classical.choice, Quot.sound, propext |
| [growth_ceiling](DifferentialEquations.lean#L222) | 222 | Classical.choice, Quot.sound, propext |
| [step_factor](DifferentialEquations.lean#L248) | 248 | Classical.choice, Quot.sound, propext |
| [steps](DifferentialEquations.lean#L260) | 260 | Classical.choice, Quot.sound, propext |
| [unstable](DifferentialEquations.lean#L275) | 275 | Classical.choice, Quot.sound, propext |
| [stable_window](DifferentialEquations.lean#L289) | 289 | Classical.choice, Quot.sound, propext |
| [square_rate](DifferentialEquations.lean#L318) | 318 | Classical.choice, Quot.sound, propext |
| [energy](DifferentialEquations.lean#L331) | 331 | Classical.choice, Quot.sound, propext |
| [orbit](DifferentialEquations.lean#L347) | 347 | Classical.choice, Quot.sound, propext |
| [oscillator_unique](DifferentialEquations.lean#L363) | 363 | Classical.choice, Quot.sound, propext |
| [driven_speed](DifferentialEquations.lean#L387) | 387 | Classical.choice, Quot.sound, propext |
| [forced](DifferentialEquations.lean#L400) | 400 | Classical.choice, Quot.sound, propext |
| [failed_trial](DifferentialEquations.lean#L414) | 414 | Classical.choice, Quot.sound, propext |
| [resonant](DifferentialEquations.lean#L428) | 428 | Classical.choice, Quot.sound, propext |
| [total](DifferentialEquations.lean#L455) | 455 | Classical.choice, Quot.sound, propext |
| [contrast](DifferentialEquations.lean#L471) | 471 | Classical.choice, Quot.sound, propext |
| [balanced](DifferentialEquations.lean#L487) | 487 | Classical.choice, Quot.sound, propext |
| [first_tank](DifferentialEquations.lean#L501) | 501 | Classical.choice, Quot.sound, propext |
| [sine_rate](DifferentialEquations.lean#L525) | 525 | Classical.choice, Quot.sound, propext |
| [sine_mode](DifferentialEquations.lean#L539) | 539 | Classical.choice, Quot.sound, propext |
| [node](DifferentialEquations.lean#L552) | 552 | Classical.choice, Quot.sound, propext |
| [read_mode](DifferentialEquations.lean#L566) | 566 | Classical.choice, Quot.sound, propext |
| [heat_time](DifferentialEquations.lean#L594) | 594 | Classical.choice, Quot.sound, propext |
| [heat_equation](DifferentialEquations.lean#L607) | 607 | Classical.choice, Quot.sound, propext |
| [heat_data](DifferentialEquations.lean#L625) | 625 | Classical.choice, Quot.sound, propext |
| [cooling_centre](DifferentialEquations.lean#L639) | 639 | Classical.choice, Quot.sound, propext |
| [pulse_rate](DifferentialEquations.lean#L666) | 666 | Classical.choice, Quot.sound, propext |
| [wave](DifferentialEquations.lean#L680) | 680 | Classical.choice, Quot.sound, propext |
| [wave_data](DifferentialEquations.lean#L703) | 703 | Classical.choice, Quot.sound, propext |
| [moving_probe](DifferentialEquations.lean#L717) | 717 | Classical.choice, Quot.sound, propext |
| [transform_exists](DifferentialEquations.lean#L745) | 745 | Classical.choice, Quot.sound, propext |
| [transformed_mode](DifferentialEquations.lean#L761) | 761 | Classical.choice, Quot.sound, propext |
| [unit_signal](DifferentialEquations.lean#L778) | 778 | Classical.choice, Quot.sound, propext |
| [resolvent](DifferentialEquations.lean#L792) | 792 | Classical.choice, Quot.sound, propext |
| [next_term](DifferentialEquations.lean#L823) | 823 | Classical.choice, Quot.sound, propext |
| [coefficients](DifferentialEquations.lean#L837) | 837 | Classical.choice, Quot.sound, propext |
| [third_term](DifferentialEquations.lean#L853) | 853 | Classical.choice, Quot.sound, propext |
| [residual](DifferentialEquations.lean#L868) | 868 | Classical.choice, Quot.sound, propext |
| [radial_identity](DifferentialEquations.lean#L897) | 897 | Classical.choice, Quot.sound, propext |
| [radial](DifferentialEquations.lean#L910) | 910 | Classical.choice, Quot.sound, propext |
| [radial_sign](DifferentialEquations.lean#L925) | 925 | Classical.choice, Quot.sound, propext |
| [circle_path](DifferentialEquations.lean#L941) | 941 | Classical.choice, Quot.sound, propext |
