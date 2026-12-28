# Statistical Mechanics · Verification

Lean 4.36.0 checked every named result below. The audit allows only propext, Classical.choice and Quot.sound. The per-declaration record identifies the subset used.

From the Year_2 directory run `lake env python verify.py StatisticalMechanics`. This checks the entire source, queries every declaration and compares the resulting audit with the saved evidence. The physical assumptions and choice of model require a separate scientific assessment.

| Declaration | Line | Foundational dependencies |
|---|---:|---|
| [unique_state](StatisticalMechanics.lean#L57) | 57 | Classical.choice, Quot.sound, propext |
| [entropy_add](StatisticalMechanics.lean#L68) | 68 | Classical.choice, Quot.sound, propext |
| [three_bits](StatisticalMechanics.lean#L78) | 78 | Classical.choice, Quot.sound, propext |
| [more_states](StatisticalMechanics.lean#L93) | 93 | Classical.choice, Quot.sound, propext |
| [variance_sign](StatisticalMechanics.lean#L124) | 124 | Classical.choice, Quot.sound, propext |
| [second_moment](StatisticalMechanics.lean#L136) | 136 | Classical.choice, Quot.sound, propext |
| [unequal_readings](StatisticalMechanics.lean#L159) | 159 | Classical.choice, Quot.sound, propext |
| [fixed_reading](StatisticalMechanics.lean#L173) | 173 | Classical.choice, Quot.sound, propext |
| [information_term](StatisticalMechanics.lean#L204) | 204 | Classical.choice, Quot.sound, propext |
| [gibbs_inequality](StatisticalMechanics.lean#L219) | 219 | Classical.choice, Quot.sound, propext |
| [fair_bit](StatisticalMechanics.lean#L233) | 233 | Classical.choice, Quot.sound, propext |
| [maximum_entropy](StatisticalMechanics.lean#L250) | 250 | Classical.choice, Quot.sound, propext |
| [partition_pos](StatisticalMechanics.lean#L292) | 292 | Classical.choice, Quot.sound, propext |
| [canonical_probability](StatisticalMechanics.lean#L302) | 302 | Classical.choice, Quot.sound, propext |
| [energy_order](StatisticalMechanics.lean#L317) | 317 | Classical.choice, Quot.sound, propext |
| [energy_origin](StatisticalMechanics.lean#L334) | 334 | Classical.choice, Quot.sound, propext |
| [weight_rate](StatisticalMechanics.lean#L366) | 366 | Classical.choice, Quot.sound, propext |
| [thermal_response](StatisticalMechanics.lean#L380) | 380 | Classical.choice, Quot.sound, propext |
| [unbiased_levels](StatisticalMechanics.lean#L395) | 395 | Classical.choice, Quot.sound, propext |
| [binary_variance](StatisticalMechanics.lean#L413) | 413 | Classical.choice, Quot.sound, propext |
| [lost_work](StatisticalMechanics.lean#L440) | 440 | Classical.choice, Quot.sound, propext |
| [work_bound](StatisticalMechanics.lean#L453) | 453 | Classical.choice, Quot.sound, propext |
| [work_budget](StatisticalMechanics.lean#L467) | 467 | Classical.choice, Quot.sound, propext |
| [cycle_efficiency](StatisticalMechanics.lean#L482) | 482 | Classical.choice, Quot.sound, propext |
| [volume_rate](StatisticalMechanics.lean#L508) | 508 | Classical.choice, Quot.sound, propext |
| [gas_pressure](StatisticalMechanics.lean#L519) | 519 | Classical.choice, Quot.sound, propext |
| [dilute_sample](StatisticalMechanics.lean#L531) | 531 | Classical.choice, Quot.sound, propext |
| [density_correction](StatisticalMechanics.lean#L544) | 544 | Classical.choice, Quot.sound, propext |
| [exclusion](StatisticalMechanics.lean#L572) | 572 | Classical.choice, Quot.sound, propext |
| [occupation_gap](StatisticalMechanics.lean#L584) | 584 | Classical.choice, Quot.sound, propext |
| [half_weight](StatisticalMechanics.lean#L604) | 604 | Classical.choice, Quot.sound, propext |
| [occupation_target](StatisticalMechanics.lean#L617) | 617 | Classical.choice, Quot.sound, propext |
| [reversal](StatisticalMechanics.lean#L647) | 647 | Classical.choice, Quot.sound, propext |
| [disordered](StatisticalMechanics.lean#L659) | 659 | Classical.choice, Quot.sound, propext |
| [ordered_pair](StatisticalMechanics.lean#L672) | 672 | Classical.choice, Quot.sound, propext |
| [minima](StatisticalMechanics.lean#L689) | 689 | Classical.choice, Quot.sound, propext |
| [bond_flip](StatisticalMechanics.lean#L718) | 718 | Classical.choice, Quot.sound, propext |
| [pair_correlation](StatisticalMechanics.lean#L728) | 728 | Classical.choice, Quot.sound, propext |
| [magnet_sample](StatisticalMechanics.lean#L743) | 743 | Classical.choice, Quot.sound, propext |
| [aligned](StatisticalMechanics.lean#L755) | 755 | Classical.choice, Quot.sound, propext |
| [balance](StatisticalMechanics.lean#L780) | 780 | Classical.choice, Quot.sound, propext |
| [relaxation](StatisticalMechanics.lean#L794) | 794 | Classical.choice, Quot.sound, propext |
| [stationary_flux](StatisticalMechanics.lean#L809) | 809 | Classical.choice, Quot.sound, propext |
| [half_life](StatisticalMechanics.lean#L822) | 822 | Classical.choice, Quot.sound, propext |
| [walk_step](StatisticalMechanics.lean#L849) | 849 | Classical.choice, Quot.sound, propext |
| [walk_moment](StatisticalMechanics.lean#L861) | 861 | Classical.choice, Quot.sound, propext |
| [diffusion_scale](StatisticalMechanics.lean#L876) | 876 | Classical.choice, Quot.sound, propext |
| [diffusion_law](StatisticalMechanics.lean#L890) | 890 | Classical.choice, Quot.sound, propext |
| [drift](StatisticalMechanics.lean#L914) | 914 | Classical.choice, Quot.sound, propext |
| [conductivity](StatisticalMechanics.lean#L928) | 928 | Classical.choice, Quot.sound, propext |
| [carrier_data](StatisticalMechanics.lean#L940) | 940 | Classical.choice, Quot.sound, propext |
| [zero_flux](StatisticalMechanics.lean#L957) | 957 | Classical.choice, Quot.sound, propext |
