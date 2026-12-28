# Direct Current · Verification

Lean 4.36.0 checked every named result below. The audit allows only propext, Classical.choice and Quot.sound. The per-declaration record identifies the subset used.

From the Year_2 directory run `lake env python verify.py DirectCurrent`. This checks the entire source, queries every declaration and compares the resulting audit with the saved evidence. The physical assumptions and choice of model require a separate scientific assessment.

| Declaration | Line | Foundational dependencies |
|---|---:|---|
| [reference_shift](DirectCurrent.lean#L40) | 40 | Classical.choice, Quot.sound, propext |
| [collector](DirectCurrent.lean#L51) | 51 | Classical.choice, Quot.sound, propext |
| [pulse](DirectCurrent.lean#L61) | 61 | Classical.choice, Quot.sound, propext |
| [reversed_power](DirectCurrent.lean#L73) | 73 | Classical.choice, Quot.sound, propext |
| [ohmic_current](DirectCurrent.lean#L88) | 88 | Classical.choice, Quot.sound, propext |
| [passive](DirectCurrent.lean#L99) | 99 | Classical.choice, Quot.sound, propext |
| [one_watt](DirectCurrent.lean#L109) | 109 | Classical.choice, Quot.sound, propext |
| [budget](DirectCurrent.lean#L122) | 122 | Classical.choice, Quot.sound, propext |
| [loop](DirectCurrent.lean#L137) | 137 | Classical.choice, Quot.sound, propext |
| [series](DirectCurrent.lean#L147) | 147 | Classical.choice, Quot.sound, propext |
| [two_drops](DirectCurrent.lean#L159) | 159 | Classical.choice, Quot.sound, propext |
| [divider](DirectCurrent.lean#L172) | 172 | Classical.choice, Quot.sound, propext |
| [parallel](DirectCurrent.lean#L190) | 190 | Classical.choice, Quot.sound, propext |
| [current_split](DirectCurrent.lean#L200) | 200 | Classical.choice, Quot.sound, propext |
| [split_six](DirectCurrent.lean#L212) | 212 | Classical.choice, Quot.sound, propext |
| [nested](DirectCurrent.lean#L226) | 226 | Classical.choice, Quot.sound, propext |
| [millman](DirectCurrent.lean#L245) | 245 | Classical.choice, Quot.sound, propext |
| [superposition](DirectCurrent.lean#L258) | 258 | Classical.choice, Quot.sound, propext |
| [measured_node](DirectCurrent.lean#L270) | 270 | Classical.choice, Quot.sound, propext |
| [meshes](DirectCurrent.lean#L286) | 286 | Classical.choice, Quot.sound, propext |
| [loading_error](DirectCurrent.lean#L303) | 303 | Classical.choice, Quot.sound, propext |
| [underread](DirectCurrent.lean#L315) | 315 | Classical.choice, Quot.sound, propext |
| [reading](DirectCurrent.lean#L328) | 328 | Classical.choice, Quot.sound, propext |
| [bridge](DirectCurrent.lean#L341) | 341 | Classical.choice, Quot.sound, propext |
| [invert_signal](DirectCurrent.lean#L359) | 359 | Classical.choice, Quot.sound, propext |
| [unique_calibration](DirectCurrent.lean#L370) | 370 | Classical.choice, Quot.sound, propext |
| [temperature_signal](DirectCurrent.lean#L382) | 382 | Classical.choice, Quot.sound, propext |
| [lead_error](DirectCurrent.lean#L396) | 396 | Classical.choice, Quot.sound, propext |
| [norton](DirectCurrent.lean#L416) | 416 | Classical.choice, Quot.sound, propext |
| [identify_port](DirectCurrent.lean#L429) | 429 | Classical.choice, Quot.sound, propext |
| [battery_test](DirectCurrent.lean#L442) | 442 | Classical.choice, Quot.sound, propext |
| [battery_power](DirectCurrent.lean#L455) | 455 | Classical.choice, Quot.sound, propext |
| [mismatch](DirectCurrent.lean#L473) | 473 | Classical.choice, Quot.sound, propext |
| [maximum_transfer](DirectCurrent.lean#L484) | 484 | Classical.choice, Quot.sound, propext |
| [matched_load](DirectCurrent.lean#L498) | 498 | Classical.choice, Quot.sound, propext |
| [matched_share](DirectCurrent.lean#L514) | 514 | Classical.choice, Quot.sound, propext |
| [wire_length](DirectCurrent.lean#L533) | 533 | Classical.choice, Quot.sound, propext |
| [wire_area](DirectCurrent.lean#L545) | 545 | Classical.choice, Quot.sound, propext |
| [warm_wire](DirectCurrent.lean#L557) | 557 | Classical.choice, Quot.sound, propext |
| [fault_current](DirectCurrent.lean#L571) | 571 | Classical.choice, Quot.sound, propext |
| [parallel_capacitance](DirectCurrent.lean#L589) | 589 | Classical.choice, Quot.sound, propext |
| [series_capacitance](DirectCurrent.lean#L600) | 600 | Classical.choice, Quot.sound, propext |
| [electric_store](DirectCurrent.lean#L612) | 612 | Classical.choice, Quot.sound, propext |
| [capacitor_power](DirectCurrent.lean#L626) | 626 | Classical.choice, Quot.sound, propext |
| [series_inductance](DirectCurrent.lean#L645) | 645 | Classical.choice, Quot.sound, propext |
| [inductor_power](DirectCurrent.lean#L656) | 656 | Classical.choice, Quot.sound, propext |
| [coil_energy](DirectCurrent.lean#L667) | 667 | Classical.choice, Quot.sound, propext |
| [coupled_energy](DirectCurrent.lean#L681) | 681 | Classical.choice, Quot.sound, propext |
| [switch_value](DirectCurrent.lean#L701) | 701 | Classical.choice, Quot.sound, propext |
| [relaxation](DirectCurrent.lean#L712) | 712 | Classical.choice, Quot.sound, propext |
| [two_rates](DirectCurrent.lean#L729) | 729 | Classical.choice, Quot.sound, propext |
| [time_constant](DirectCurrent.lean#L745) | 745 | Classical.choice, Quot.sound, propext |
