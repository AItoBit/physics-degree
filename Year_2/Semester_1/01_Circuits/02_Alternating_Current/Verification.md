# Alternating Current · Verification

Lean 4.36.0 checked every named result below. The audit allows only propext, Classical.choice and Quot.sound. The per-declaration record identifies the subset used.

From the Year_2 directory run `lake env python verify.py AlternatingCurrent`. This checks the entire source, queries every declaration and compares the resulting audit with the saved evidence. The physical assumptions and choice of model require a separate scientific assessment.

| Declaration | Line | Foundational dependencies |
|---|---:|---|
| [paired_mean](AlternatingCurrent.lean#L49) | 49 | Classical.choice, Quot.sound, propext |
| [quarter_mean](AlternatingCurrent.lean#L60) | 60 | Classical.choice, Quot.sound, propext |
| [ten_volt_peak](AlternatingCurrent.lean#L72) | 72 | Classical.choice, Quot.sound, propext |
| [missed_signal](AlternatingCurrent.lean#L88) | 88 | Classical.choice, Quot.sound, propext |
| [polar_form](AlternatingCurrent.lean#L112) | 112 | Classical.choice, Quot.sound, propext |
| [same_frequency](AlternatingCurrent.lean#L123) | 123 | Classical.choice, Quot.sound, propext |
| [opposite](AlternatingCurrent.lean#L134) | 134 | Classical.choice, Quot.sound, propext |
| [product_size](AlternatingCurrent.lean#L147) | 147 | Classical.choice, Quot.sound, propext |
| [turn](AlternatingCurrent.lean#L164) | 164 | Classical.choice, Quot.sound, propext |
| [wave_rate](AlternatingCurrent.lean#L177) | 177 | Classical.choice, Quot.sound, propext |
| [coil_reading](AlternatingCurrent.lean#L191) | 191 | Classical.choice, Quot.sound, propext |
| [rl_size](AlternatingCurrent.lean#L203) | 203 | Classical.choice, Quot.sound, propext |
| [half_turn](AlternatingCurrent.lean#L221) | 221 | Classical.choice, Quot.sound, propext |
| [capacitor_inverse](AlternatingCurrent.lean#L234) | 234 | Classical.choice, Quot.sound, propext |
| [capacitor_reading](AlternatingCurrent.lean#L246) | 246 | Classical.choice, Quot.sound, propext |
| [lost_offset](AlternatingCurrent.lean#L260) | 260 | Classical.choice, Quot.sound, propext |
| [inverse_pair](AlternatingCurrent.lean#L281) | 281 | Classical.choice, Quot.sound, propext |
| [parallel_admittance](AlternatingCurrent.lean#L296) | 296 | Classical.choice, Quot.sound, propext |
| [admittance_reading](AlternatingCurrent.lean#L308) | 308 | Classical.choice, Quot.sound, propext |
| [parallel_tuning](AlternatingCurrent.lean#L323) | 323 | Classical.choice, Quot.sound, propext |
| [series_tuning](AlternatingCurrent.lean#L342) | 342 | Classical.choice, Quot.sound, propext |
| [resonance_peak](AlternatingCurrent.lean#L356) | 356 | Classical.choice, Quot.sound, propext |
| [tuned_pair](AlternatingCurrent.lean#L369) | 369 | Classical.choice, Quot.sound, propext |
| [half_power](AlternatingCurrent.lean#L383) | 383 | Classical.choice, Quot.sound, propext |
| [recover_pair](AlternatingCurrent.lean#L404) | 404 | Classical.choice, Quot.sound, propext |
| [synthesis](AlternatingCurrent.lean#L417) | 417 | Classical.choice, Quot.sound, propext |
| [four_point_record](AlternatingCurrent.lean#L433) | 433 | Classical.choice, Quot.sound, propext |
| [four_point_energy](AlternatingCurrent.lean#L448) | 448 | Classical.choice, Quot.sound, propext |
| [complementary](AlternatingCurrent.lean#L468) | 468 | Classical.choice, Quot.sound, propext |
| [low_pass](AlternatingCurrent.lean#L479) | 479 | Classical.choice, Quot.sound, propext |
| [filter_corner](AlternatingCurrent.lean#L491) | 491 | Classical.choice, Quot.sound, propext |
| [cascade](AlternatingCurrent.lean#L506) | 506 | Classical.choice, Quot.sound, propext |
| [ideal_power](AlternatingCurrent.lean#L530) | 530 | Classical.choice, Quot.sound, propext |
| [reflected_load](AlternatingCurrent.lean#L542) | 542 | Classical.choice, Quot.sound, propext |
| [speaker_load](AlternatingCurrent.lean#L554) | 554 | Classical.choice, Quot.sound, propext |
| [winding_cascade](AlternatingCurrent.lean#L567) | 567 | Classical.choice, Quot.sound, propext |
| [neutral](AlternatingCurrent.lean#L589) | 589 | Classical.choice, Quot.sound, propext |
| [phase_square](AlternatingCurrent.lean#L602) | 602 | Classical.choice, Quot.sound, propext |
| [common_mode](AlternatingCurrent.lean#L614) | 614 | Classical.choice, Quot.sound, propext |
| [line_voltage](AlternatingCurrent.lean#L628) | 628 | Classical.choice, Quot.sound, propext |
| [active_mean](AlternatingCurrent.lean#L651) | 651 | Classical.choice, Quot.sound, propext |
| [power_triangle](AlternatingCurrent.lean#L665) | 665 | Classical.choice, Quot.sound, propext |
| [power_reading](AlternatingCurrent.lean#L676) | 676 | Classical.choice, Quot.sound, propext |
| [compensation](AlternatingCurrent.lean#L692) | 692 | Classical.choice, Quot.sound, propext |
| [delay](AlternatingCurrent.lean#L718) | 718 | Classical.choice, Quot.sound, propext |
| [meter_distinction](AlternatingCurrent.lean#L730) | 730 | Classical.choice, Quot.sound, propext |
| [wattmeter](AlternatingCurrent.lean#L743) | 743 | Classical.choice, Quot.sound, propext |
| [ac_bridge](AlternatingCurrent.lean#L758) | 758 | Classical.choice, Quot.sound, propext |
| [synchronous](AlternatingCurrent.lean#L783) | 783 | Classical.choice, Quot.sound, propext |
| [slip_range](AlternatingCurrent.lean#L794) | 794 | Classical.choice, Quot.sound, propext |
| [rotor_reading](AlternatingCurrent.lean#L805) | 805 | Classical.choice, Quot.sound, propext |
| [converted](AlternatingCurrent.lean#L819) | 819 | Classical.choice, Quot.sound, propext |
| [wave_balance](AlternatingCurrent.lean#L840) | 840 | Classical.choice, Quot.sound, propext |
| [reflection](AlternatingCurrent.lean#L855) | 855 | Classical.choice, Quot.sound, propext |
| [cable_reading](AlternatingCurrent.lean#L873) | 873 | Classical.choice, Quot.sound, propext |
| [delivered_fraction](AlternatingCurrent.lean#L887) | 887 | Classical.choice, Quot.sound, propext |
