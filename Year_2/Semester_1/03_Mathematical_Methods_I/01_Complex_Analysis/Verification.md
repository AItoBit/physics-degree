# Complex Analysis · Verification

Lean 4.36.0 checked every named result below. The audit allows only propext, Classical.choice and Quot.sound. The per-declaration record identifies the subset used.

From the Year_2 directory run `lake env python verify.py ComplexAnalysis`. This checks the entire source, queries every declaration and compares the resulting audit with the saved evidence. The physical assumptions and choice of model require a separate scientific assessment.

| Declaration | Line | Foundational dependencies |
|---|---:|---|
| [rotate](ComplexAnalysis.lean#L50) | 50 | Classical.choice, Quot.sound, propext |
| [mirror_product](ComplexAnalysis.lean#L60) | 60 | Classical.choice, Quot.sound, propext |
| [diagonal](ComplexAnalysis.lean#L70) | 70 | Classical.choice, Quot.sound, propext |
| [fixed_quarter_turn](ComplexAnalysis.lean#L83) | 83 | Classical.choice, Quot.sound, propext |
| [cross](ComplexAnalysis.lean#L113) | 113 | Classical.choice, Quot.sound, propext |
| [recover_input](ComplexAnalysis.lean#L125) | 125 | Classical.choice, Quot.sound, propext |
| [collapse](ComplexAnalysis.lean#L139) | 139 | Classical.choice, Quot.sound, propext |
| [inverse_chart](ComplexAnalysis.lean#L153) | 153 | Classical.choice, Quot.sound, propext |
| [opposite_phases](ComplexAnalysis.lean#L177) | 177 | Classical.choice, Quot.sound, propext |
| [strip_injective](ComplexAnalysis.lean#L188) | 188 | Classical.choice, Quot.sound, propext |
| [lost_turn](ComplexAnalysis.lean#L199) | 199 | Classical.choice, Quot.sound, propext |
| [half_phase](ComplexAnalysis.lean#L212) | 212 | Classical.choice, Quot.sound, propext |
| [square_slope](ComplexAnalysis.lean#L235) | 235 | Classical.choice, Quot.sound, propext |
| [square_signal](ComplexAnalysis.lean#L246) | 246 | Classical.choice, Quot.sound, propext |
| [quartic_at_i](ComplexAnalysis.lean#L256) | 256 | Classical.choice, Quot.sound, propext |
| [stationary_square](ComplexAnalysis.lean#L271) | 271 | Classical.choice, Quot.sound, propext |
| [entire_loop](ComplexAnalysis.lean#L302) | 302 | Classical.choice, Quot.sound, propext |
| [sample](ComplexAnalysis.lean#L317) | 317 | Classical.choice, Quot.sound, propext |
| [one_pole](ComplexAnalysis.lean#L328) | 328 | Classical.choice, Quot.sound, propext |
| [second_pole](ComplexAnalysis.lean#L343) | 343 | Classical.choice, Quot.sound, propext |
| [local_series](ComplexAnalysis.lean#L371) | 371 | Classical.choice, Quot.sound, propext |
| [reconstruct](ComplexAnalysis.lean#L383) | 383 | Classical.choice, Quot.sound, propext |
| [flat](ComplexAnalysis.lean#L394) | 394 | Classical.choice, Quot.sound, propext |
| [same_jet](ComplexAnalysis.lean#L409) | 409 | Classical.choice, Quot.sound, propext |
| [bounded_signal](ComplexAnalysis.lean#L435) | 435 | Classical.choice, Quot.sound, propext |
| [constant_slope](ComplexAnalysis.lean#L447) | 447 | Classical.choice, Quot.sound, propext |
| [zero_reading](ComplexAnalysis.lean#L459) | 459 | Classical.choice, Quot.sound, propext |
| [calibration](ComplexAnalysis.lean#L474) | 474 | Classical.choice, Quot.sound, propext |
| [radius_control](ComplexAnalysis.lean#L501) | 501 | Classical.choice, Quot.sound, propext |
| [gain_control](ComplexAnalysis.lean#L514) | 514 | Classical.choice, Quot.sound, propext |
| [forbidden_gain](ComplexAnalysis.lean#L526) | 526 | Classical.choice, Quot.sound, propext |
| [feedback](ComplexAnalysis.lean#L544) | 544 | Classical.choice, Quot.sound, propext |
| [fill_hole](ComplexAnalysis.lean#L572) | 572 | Classical.choice, Quot.sound, propext |
| [repair](ComplexAnalysis.lean#L584) | 584 | Classical.choice, Quot.sound, propext |
| [bounded_repair](ComplexAnalysis.lean#L597) | 597 | Classical.choice, Quot.sound, propext |
| [invisible_hole](ComplexAnalysis.lean#L612) | 612 | Classical.choice, Quot.sound, propext |
| [zeros](ComplexAnalysis.lean#L637) | 637 | Classical.choice, Quot.sound, propext |
| [continuation](ComplexAnalysis.lean#L651) | 651 | Classical.choice, Quot.sound, propext |
| [clustered](ComplexAnalysis.lean#L662) | 662 | Classical.choice, Quot.sound, propext |
| [no_switch](ComplexAnalysis.lean#L677) | 677 | Classical.choice, Quot.sound, propext |
| [image_dichotomy](ComplexAnalysis.lean#L706) | 706 | Classical.choice, Quot.sound, propext |
| [two_readings](ComplexAnalysis.lean#L718) | 718 | Classical.choice, Quot.sound, propext |
| [open_square](ComplexAnalysis.lean#L730) | 730 | Classical.choice, Quot.sound, propext |
| [single_channel](ComplexAnalysis.lean#L745) | 745 | Classical.choice, Quot.sound, propext |
| [potential_pair](ComplexAnalysis.lean#L770) | 770 | Classical.choice, Quot.sound, propext |
| [potential_lift](ComplexAnalysis.lean#L785) | 785 | Classical.choice, Quot.sound, propext |
| [log_amplitude](ComplexAnalysis.lean#L799) | 799 | Classical.choice, Quot.sound, propext |
| [calibrated_lift](ComplexAnalysis.lean#L814) | 814 | Classical.choice, Quot.sound, propext |
| [limit_law](ComplexAnalysis.lean#L844) | 844 | Classical.choice, Quot.sound, propext |
| [limit_slope](ComplexAnalysis.lean#L859) | 859 | Classical.choice, Quot.sound, propext |
| [limit_loop](ComplexAnalysis.lean#L872) | 872 | Classical.choice, Quot.sound, propext |
| [limit_rigidity](ComplexAnalysis.lean#L888) | 888 | Classical.choice, Quot.sound, propext |
