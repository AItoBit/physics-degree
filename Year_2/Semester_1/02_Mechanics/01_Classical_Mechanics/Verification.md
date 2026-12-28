# Classical Mechanics · Verification

Lean 4.36.0 checked every named result below. The audit allows only propext, Classical.choice and Quot.sound. The per-declaration record identifies the subset used.

From the Year_2 directory run `lake env python verify.py ClassicalMechanics`. This checks the entire source, queries every declaration and compares the resulting audit with the saved evidence. The physical assumptions and choice of model require a separate scientific assessment.

| Declaration | Line | Foundational dependencies |
|---|---:|---|
| [flight_velocity](ClassicalMechanics.lean#L57) | 57 | Classical.choice, Quot.sound, propext |
| [speed_displacement](ClassicalMechanics.lean#L73) | 73 | Classical.choice, Quot.sound, propext |
| [same_height](ClassicalMechanics.lean#L87) | 87 | Classical.choice, Quot.sound, propext |
| [camera](ClassicalMechanics.lean#L103) | 103 | Classical.choice, Quot.sound, propext |
| [internal_impulse](ClassicalMechanics.lean#L128) | 128 | Classical.choice, Quot.sound, propext |
| [pair_decomposition](ClassicalMechanics.lean#L142) | 142 | Classical.choice, Quot.sound, propext |
| [sticking](ClassicalMechanics.lean#L154) | 154 | Classical.choice, Quot.sound, propext |
| [equal_masses](ClassicalMechanics.lean#L173) | 173 | Classical.choice, Quot.sound, propext |
| [spring_partials](ClassicalMechanics.lean#L210) | 210 | Classical.choice, Quot.sound, propext |
| [energy_rate](ClassicalMechanics.lean#L228) | 228 | Classical.choice, Quot.sound, propext |
| [passive_drag](ClassicalMechanics.lean#L243) | 243 | Classical.choice, Quot.sound, propext |
| [spring_conservation](ClassicalMechanics.lean#L258) | 258 | Classical.choice, Quot.sound, propext |
| [radial_square](ClassicalMechanics.lean#L292) | 292 | Classical.choice, Quot.sound, propext |
| [circular_minimum](ClassicalMechanics.lean#L307) | 307 | Classical.choice, Quot.sound, propext |
| [two_radii](ClassicalMechanics.lean#L332) | 332 | Classical.choice, Quot.sound, propext |
| [orbital_scale](ClassicalMechanics.lean#L344) | 344 | Classical.choice, Quot.sound, propext |
| [parallel_axes](ClassicalMechanics.lean#L372) | 372 | Classical.choice, Quot.sound, propext |
| [unique_axis](ClassicalMechanics.lean#L385) | 385 | Classical.choice, Quot.sound, propext |
| [rod_data](ClassicalMechanics.lean#L398) | 398 | Classical.choice, Quot.sound, propext |
| [force_couple](ClassicalMechanics.lean#L411) | 411 | Classical.choice, Quot.sound, propext |
| [harmonic_velocity](ClassicalMechanics.lean#L435) | 435 | Classical.choice, Quot.sound, propext |
| [amplitude](ClassicalMechanics.lean#L451) | 451 | Classical.choice, Quot.sound, propext |
| [quadrature](ClassicalMechanics.lean#L463) | 463 | Classical.choice, Quot.sound, propext |
| [response](ClassicalMechanics.lean#L479) | 479 | Classical.choice, Quot.sound, propext |
| [sum_mode](ClassicalMechanics.lean#L506) | 506 | Classical.choice, Quot.sound, propext |
| [relative_mode](ClassicalMechanics.lean#L520) | 520 | Classical.choice, Quot.sound, propext |
| [frequency_pair](ClassicalMechanics.lean#L532) | 532 | Classical.choice, Quot.sound, propext |
| [chain_mode](ClassicalMechanics.lean#L547) | 547 | Classical.choice, Quot.sound, propext |
| [profile](ClassicalMechanics.lean#L577) | 577 | Classical.choice, Quot.sound, propext |
| [wave_equation](ClassicalMechanics.lean#L596) | 596 | Classical.choice, Quot.sound, propext |
| [crest](ClassicalMechanics.lean#L616) | 616 | Classical.choice, Quot.sound, propext |
| [standing_wave](ClassicalMechanics.lean#L630) | 630 | Classical.choice, Quot.sound, propext |
| [rod_force](ClassicalMechanics.lean#L655) | 655 | Classical.choice, Quot.sound, propext |
| [series_stiffness](ClassicalMechanics.lean#L669) | 669 | Classical.choice, Quot.sound, propext |
| [unequal_rods](ClassicalMechanics.lean#L681) | 681 | Classical.choice, Quot.sound, propext |
| [joint_minimum](ClassicalMechanics.lean#L698) | 698 | Classical.choice, Quot.sound, propext |
| [narrow_pipe](ClassicalMechanics.lean#L725) | 725 | Classical.choice, Quot.sound, propext |
| [pressure_drop](ClassicalMechanics.lean#L740) | 740 | Classical.choice, Quot.sound, propext |
| [water](ClassicalMechanics.lean#L754) | 754 | Classical.choice, Quot.sound, propext |
| [depth](ClassicalMechanics.lean#L769) | 769 | Classical.choice, Quot.sound, propext |
| [unit_interval](ClassicalMechanics.lean#L794) | 794 | Classical.choice, Quot.sound, propext |
| [fixed_points](ClassicalMechanics.lean#L806) | 806 | Classical.choice, Quot.sound, propext |
| [merged_histories](ClassicalMechanics.lean#L824) | 824 | Classical.choice, Quot.sound, propext |
| [local_separation](ClassicalMechanics.lean#L839) | 839 | Classical.choice, Quot.sound, propext |
| [legendre](ClassicalMechanics.lean#L869) | 869 | Classical.choice, Quot.sound, propext |
| [canonical_partials](ClassicalMechanics.lean#L885) | 885 | Classical.choice, Quot.sound, propext |
| [ellipse_points](ClassicalMechanics.lean#L905) | 905 | Classical.choice, Quot.sound, propext |
| [area_rate](ClassicalMechanics.lean#L923) | 923 | Classical.choice, Quot.sound, propext |
| [action_gradient](ClassicalMechanics.lean#L955) | 955 | Classical.choice, Quot.sound, propext |
| [stationary_path](ClassicalMechanics.lean#L970) | 970 | Classical.choice, Quot.sound, propext |
| [euler_growth](ClassicalMechanics.lean#L993) | 993 | Classical.choice, Quot.sound, propext |
| [modified_energy](ClassicalMechanics.lean#L1009) | 1009 | Classical.choice, Quot.sound, propext |
