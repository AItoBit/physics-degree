# Verification

The index links to 519 named proofs, including the 164 solved problems. Coverage refers to this edition. Physical observations, empirical laws and the semantics of external programming languages are outside the Lean kernel.

Use the [semester guide](README.md#rebuild-and-check) to check the pinned sources.

## Differential Calculus

| Chapter | Named declarations |
|---|---|
| 1. Calibrating a scale | [affine_change](01_Analysis_I/AnalysisI/Differential.lean#L36) · [affine_inverse](01_Analysis_I/AnalysisI/Differential.lean#L48) · [two_readings](01_Analysis_I/AnalysisI/Differential.lean#L61) |
| 2. The slope of a chord | [square_increment](01_Analysis_I/AnalysisI/Differential.lean#L83) · [square_secant](01_Analysis_I/AnalysisI/Differential.lean#L92) · [centered_square](01_Analysis_I/AnalysisI/Differential.lean#L105) |
| 3. Filling a hole by a limit | [square_slope_limit](01_Analysis_I/AnalysisI/Differential.lean#L132) · [filled_slope_continuous](01_Analysis_I/AnalysisI/Differential.lean#L148) · [settling_reading](01_Analysis_I/AnalysisI/Differential.lean#L160) |
| 4. From tangents to rules | [square_rate](01_Analysis_I/AnalysisI/Differential.lean#L187) · [product_rate](01_Analysis_I/AnalysisI/Differential.lean#L199) · [quadratic_rate](01_Analysis_I/AnalysisI/Differential.lean#L212) |
| 5. Composing motions | [chain_rate](01_Analysis_I/AnalysisI/Differential.lean#L241) · [sweeping_phase](01_Analysis_I/AnalysisI/Differential.lean#L252) · [oscillating_signal](01_Analysis_I/AnalysisI/Differential.lean#L265) |
| 6. Growth and relative change | [exponential_rate](01_Analysis_I/AnalysisI/Differential.lean#L287) · [relative_rate](01_Analysis_I/AnalysisI/Differential.lean#L298) · [log_quadratic](01_Analysis_I/AnalysisI/Differential.lean#L311) |
| 7. Constraints and related rates | [radial_constraint](01_Analysis_I/AnalysisI/Differential.lean#L338) · [recover_vertical_rate](01_Analysis_I/AnalysisI/Differential.lean#L355) · [sliding_ladder](01_Analysis_I/AnalysisI/Differential.lean#L371) |
| 8. Velocity and acceleration | [velocity](01_Analysis_I/AnalysisI/Differential.lean#L401) · [acceleration](01_Analysis_I/AnalysisI/Differential.lean#L411) · [highest_point](01_Analysis_I/AnalysisI/Differential.lean#L424) |
| 9. The mean value bridge | [mean_change](01_Analysis_I/AnalysisI/Differential.lean#L454) · [rate_ceiling](01_Analysis_I/AnalysisI/Differential.lean#L468) · [tank_limit](01_Analysis_I/AnalysisI/Differential.lean#L486) |
| 10. Designing for a maximum | [area_rate](01_Analysis_I/AnalysisI/Differential.lean#L510) · [best_frame](01_Analysis_I/AnalysisI/Differential.lean#L521) · [tolerance_loss](01_Analysis_I/AnalysisI/Differential.lean#L543) |
| 11. Tangent errors and Newton steps | [cubic_remainder](01_Analysis_I/AnalysisI/Differential.lean#L569) · [newton_average](01_Analysis_I/AnalysisI/Differential.lean#L581) · [newton_error](01_Analysis_I/AnalysisI/Differential.lean#L596) |
| 12. Reconstructing a signal | [shift_primitive](01_Analysis_I/AnalysisI/Differential.lean#L620) · [same_rate_offset](01_Analysis_I/AnalysisI/Differential.lean#L632) · [recover_signal](01_Analysis_I/AnalysisI/Differential.lean#L653) |

## Integral Calculus

| Chapter | Named declarations |
|---|---|
| 1. Adding thin strips | [index_sum](01_Analysis_I/AnalysisI/Integral.lean#L41) · [left_strips](01_Analysis_I/AnalysisI/Integral.lean#L56) · [strip_limit](01_Analysis_I/AnalysisI/Integral.lean#L72) |
| 2. Direction and additivity | [reverse_bounds](01_Analysis_I/AnalysisI/Integral.lean#L105) · [join_intervals](01_Analysis_I/AnalysisI/Integral.lean#L117) · [detour](01_Analysis_I/AnalysisI/Integral.lean#L131) |
| 3. Differentiating an accumulation | [read_rate](01_Analysis_I/AnalysisI/Integral.lean#L160) · [endpoint_change](01_Analysis_I/AnalysisI/Integral.lean#L172) · [double_ramp](01_Analysis_I/AnalysisI/Integral.lean#L185) |
| 4. Between curves and across slices | [power_integral](01_Analysis_I/AnalysisI/Integral.lean#L214) · [curved_strip](01_Analysis_I/AnalysisI/Integral.lean#L225) · [cone_volume](01_Analysis_I/AnalysisI/Integral.lean#L241) |
| 5. Substitution and changing direction | [change_variable](01_Analysis_I/AnalysisI/Integral.lean#L267) · [exponential_substitution](01_Analysis_I/AnalysisI/Integral.lean#L279) · [folded_path](01_Analysis_I/AnalysisI/Integral.lean#L296) |
| 6. Moving a derivative | [transfer_rate](01_Analysis_I/AnalysisI/Integral.lean#L323) · [exponential_moment](01_Analysis_I/AnalysisI/Integral.lean#L337) · [exponential_unit_moment](01_Analysis_I/AnalysisI/Integral.lean#L353) |
| 7. Trigonometric averages | [sine_arch](01_Analysis_I/AnalysisI/Integral.lean#L379) · [sine_energy](01_Analysis_I/AnalysisI/Integral.lean#L391) · [mean_square_sine](01_Analysis_I/AnalysisI/Integral.lean#L404) |
| 8. Unpacking rational rates | [split_rate](01_Analysis_I/AnalysisI/Integral.lean#L430) · [logarithmic_rate](01_Analysis_I/AnalysisI/Integral.lean#L443) · [rational_strip](01_Analysis_I/AnalysisI/Integral.lean#L456) |
| 9. Work and balance | [stretching_work](01_Analysis_I/AnalysisI/Integral.lean#L500) · [rod_measurements](01_Analysis_I/AnalysisI/Integral.lean#L513) · [balance_point](01_Analysis_I/AnalysisI/Integral.lean#L530) |
| 10. Measuring quadrature error | [trapezoid_error](01_Analysis_I/AnalysisI/Integral.lean#L557) · [midpoint_error](01_Analysis_I/AnalysisI/Integral.lean#L570) · [mixed_quadrature](01_Analysis_I/AnalysisI/Integral.lean#L586) |
| 11. Moving a boundary to infinity | [pulse_cutoff](01_Analysis_I/AnalysisI/Integral.lean#L611) · [pulse_total](01_Analysis_I/AnalysisI/Integral.lean#L622) · [pulse_tail](01_Analysis_I/AnalysisI/Integral.lean#L637) |
| 12. Summing a train of pulses | [geometric_balance](01_Analysis_I/AnalysisI/Integral.lean#L665) · [pulse_series](01_Analysis_I/AnalysisI/Integral.lean#L679) · [four_pulses](01_Analysis_I/AnalysisI/Integral.lean#L693) |
| 13. A series with a certified error | [exponential_series](01_Analysis_I/AnalysisI/Integral.lean#L728) · [linear_tail](01_Analysis_I/AnalysisI/Integral.lean#L742) · [decimal_certificate](01_Analysis_I/AnalysisI/Integral.lean#L756) |

## Real Analysis

| Chapter | Named declarations |
|---|---|
| 1. Errors as intervals | [error_band](01_Analysis_I/AnalysisI/RealAnalysis.lean#L41) · [sum_budget](01_Analysis_I/AnalysisI/RealAnalysis.lean#L55) · [simultaneous_errors](01_Analysis_I/AnalysisI/RealAnalysis.lean#L67) · [common_target](01_Analysis_I/AnalysisI/RealAnalysis.lean#L82) |
| 2. Approaching a least upper bound | [bracket_sup](01_Analysis_I/AnalysisI/RealAnalysis.lean#L110) · [near_sup](01_Analysis_I/AnalysisI/RealAnalysis.lean#L126) · [open_ray_sup](01_Analysis_I/AnalysisI/RealAnalysis.lean#L140) · [sup_inclusion](01_Analysis_I/AnalysisI/RealAnalysis.lean#L159) |
| 3. The quantifiers in a limit | [tail_constant](01_Analysis_I/AnalysisI/RealAnalysis.lean#L182) · [one_limit](01_Analysis_I/AnalysisI/RealAnalysis.lean#L196) · [add_limits](01_Analysis_I/AnalysisI/RealAnalysis.lean#L214) · [shrinking_cage](01_Analysis_I/AnalysisI/RealAnalysis.lean#L241) |
| 4. Finding a limit before knowing its value | [rising_limit](01_Analysis_I/AnalysisI/RealAnalysis.lean#L270) · [tail_pairs](01_Analysis_I/AnalysisI/RealAnalysis.lean#L288) · [ceiling_five](01_Analysis_I/AnalysisI/RealAnalysis.lean#L306) · [cauchy_unique](01_Analysis_I/AnalysisI/RealAnalysis.lean#L320) |
| 5. A series with a visible remainder | [geometric_cut](01_Analysis_I/AnalysisI/RealAnalysis.lean#L347) · [geometric_limit](01_Analysis_I/AnalysisI/RealAnalysis.lean#L366) · [half_payments](01_Analysis_I/AnalysisI/RealAnalysis.lean#L379) · [unpaid](01_Analysis_I/AnalysisI/RealAnalysis.lean#L393) |
| 6. Continuity and control of the input | [double_distance](01_Analysis_I/AnalysisI/RealAnalysis.lean#L417) · [double_continuous](01_Analysis_I/AnalysisI/RealAnalysis.lean#L429) · [pass_limit](01_Analysis_I/AnalysisI/RealAnalysis.lean#L446) · [calibrated_limit](01_Analysis_I/AnalysisI/RealAnalysis.lean#L464) |
| 7. A sign change and a missing number | [sign_crossing](01_Analysis_I/AnalysisI/RealAnalysis.lean#L495) · [root_two_exists](01_Analysis_I/AnalysisI/RealAnalysis.lean#L507) · [root_two_unique](01_Analysis_I/AnalysisI/RealAnalysis.lean#L525) · [peak_attained](01_Analysis_I/AnalysisI/RealAnalysis.lean#L544) |
| 8. Linear approximation with a remainder | [square_remainder](01_Analysis_I/AnalysisI/RealAnalysis.lean#L567) · [square_slope](01_Analysis_I/AnalysisI/RealAnalysis.lean#L579) · [square_at_origin](01_Analysis_I/AnalysisI/RealAnalysis.lean#L593) · [wrong_slope](01_Analysis_I/AnalysisI/RealAnalysis.lean#L606) |
| 9. Accumulation on a finite interval | [constant_area](01_Analysis_I/AnalysisI/RealAnalysis.lean#L632) · [two_stages](01_Analysis_I/AnalysisI/RealAnalysis.lean#L643) · [accumulated_slope](01_Analysis_I/AnalysisI/RealAnalysis.lean#L657) · [recover_endpoint](01_Analysis_I/AnalysisI/RealAnalysis.lean#L674) |
| 10. A common cutoff for a whole family | [uniform_envelope](01_Analysis_I/AnalysisI/RealAnalysis.lean#L702) · [vertical_shift](01_Analysis_I/AnalysisI/RealAnalysis.lean#L721) · [preserve_continuity](01_Analysis_I/AnalysisI/RealAnalysis.lean#L739) · [keep_zero](01_Analysis_I/AnalysisI/RealAnalysis.lean#L753) |
| 11. Distance without coordinates | [landmark](01_Analysis_I/AnalysisI/RealAnalysis.lean#L778) · [landmark_continuous](01_Analysis_I/AnalysisI/RealAnalysis.lean#L789) · [inside_radius](01_Analysis_I/AnalysisI/RealAnalysis.lean#L809) · [separated_balls](01_Analysis_I/AnalysisI/RealAnalysis.lean#L829) |
| 12. Turning iteration into a proof | [contraction_unique](01_Analysis_I/AnalysisI/RealAnalysis.lean#L857) · [all_starts](01_Analysis_I/AnalysisI/RealAnalysis.lean#L873) · [stopping_bound](01_Analysis_I/AnalysisI/RealAnalysis.lean#L886) · [halving_certificate](01_Analysis_I/AnalysisI/RealAnalysis.lean#L904) |

## Laws of Physics

| Chapter | Named declarations |
|---|---|
| 1. Reading a motion sensor | [midpointDisplacement](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L26) · [threeReadings](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L36) · [trackTest](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L51) |
| 2. Force, motion and work | [speedChange](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L71) · [workEnergy](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L82) · [brakingForce](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L95) |
| 3. An oscillator as an energy store | [extensionBound](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L115) · [oppositeEndpoint](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L125) · [springCrossing](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L138) |
| 4. Radiation spreading through space | [intensityInvariant](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L158) · [tripleRadius](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L169) · [detectorBackground](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L181) |
| 5. Heat exchange and equilibrium | [mixingTemperature](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L201) · [betweenTemperatures](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L212) · [calorimeter](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L229) |
| 6. Gas cycles and useful work | [pistonArea](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L249) · [deliveringCycle](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L258) · [rejectedHeat](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L270) |
| 7. Electric potential and charge | [fieldEnergy](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L289) · [chargeSharing](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L299) · [sharedWithEmpty](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L315) |
| 8. Where a battery delivers its power | [powerSplit](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L336) · [powerLimit](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L346) · [matchedLoad](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L359) |
| 9. Steering a charged particle | [magneticPower](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L383) · [selectedSpeed](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L392) · [doubledSelector](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L405) |
| 10. Induction and a sliding conductor | [railVoltage](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L426) · [generatorBalance](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L437) · [railForce](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L450) |
| 11. Finding the focus | [lensGap](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L469) · [minimumBench](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L478) · [lensLocation](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L490) |
| 12. Interference as a measurement | [interferenceData](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L513) · [fullCancellation](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L523) · [fringeAmplitudes](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L533) |
| 13. Clocks in relative motion | [boostFactor](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L557) · [intervalInvariant](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L566) · [travellingClock](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L577) |
| 14. Photons and a threshold | [frequencyThreshold](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L598) · [voltageSlope](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L608) · [fittedConstants](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L620) |
| 15. Counting unstable nuclei | [oneMoreInterval](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L640) · [decaySeparation](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L650) · [thirdReading](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L662) |
| 16. Energy and momentum in particle reactions | [photonPair](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L682) · [balancedBeams](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L691) · [collisionMass](02_General_Physics_I/GeneralPhysicsI/Laws.lean#L711) |

## Mechanics and Waves

| Chapter | Named declarations |
|---|---|
| 1. Timing a moving object | [speedUnits](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L27) · [equalLegs](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L37) · [outAndBack](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L51) |
| 2. Components and projection | [rotatedLength](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L71) · [reconstruct](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L80) · [surveyPoint](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L95) |
| 3. When two trains meet | [relativePosition](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L118) · [meetingTime](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L128) · [overtaking](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L140) |
| 4. Choosing a launch direction | [landingRange](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L162) · [rangeOptimum](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L175) · [rangePenalty](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L195) |
| 5. Two bodies and one string | [stringAcceleration](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L214) · [tensionExceedsDrag](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L225) · [gliderTrial](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L236) |
| 6. Friction on a banked surface | [noSlip](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L256) · [doubledMargin](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L266) · [steepRamp](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L277) |
| 7. A force that changes with position | [springWork](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L298) · [workThroughStop](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L307) · [springTrip](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L321) |
| 8. Choosing the zero of energy | [heightOrigin](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L342) · [descent](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L351) · [beadSpeed](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L364) |
| 9. Carts that lock together | [relativeEnergy](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L384) · [stickingLoss](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L394) · [lockedCarts](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L409) |
| 10. Rotation about a fixed axle | [rotationalEnergy](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L430) · [shiftedAxle](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L440) · [centralMinimum](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L451) |
| 11. Angular momentum and internal work | [spinEnergyInvariant](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L471) · [spinUp](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L482) · [riderWork](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L494) |
| 12. Balancing a beam | [beamReactions](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L515) · [pivotChoice](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L528) · [locateLoad](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L540) |
| 13. Measuring a planet from orbit | [orbitalParameter](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L563) · [orbitalScaling](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L574) · [outerSpeed](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L589) |
| 14. Flow through a narrowing pipe | [throatSpeed](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L608) · [throatPressure](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L618) · [waterDrop](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L630) |
| 15. An oscillator in phase space | [springVelocity](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L648) · [springCircle](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L658) · [phaseReading](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L669) |
| 16. A string with fixed ends | [standingPattern](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L687) · [modeLaw](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L697) · [stringPitch](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L707) |
| 17. Locating a wall by echoes | [echoDistance](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L725) · [echoDifference](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L734) · [echoTrial](02_General_Physics_I/GeneralPhysicsI/Mechanics.lean#L745) |

## Physical Models

| Chapter | Named declarations |
|---|---|
| 1. Two marks on a scale | [offset_cancels](02_General_Physics_I/GeneralPhysicsI/Models.lean#L31) · [two_marks](02_General_Physics_I/GeneralPhysicsI/Models.lean#L44) · [fit_scale](02_General_Physics_I/GeneralPhysicsI/Models.lean#L60) · [reject_third_mark](02_General_Physics_I/GeneralPhysicsI/Models.lean#L74) |
| 2. What repeats can tell us | [possible_lengths](02_General_Physics_I/GeneralPhysicsI/Models.lean#L100) · [compatible_pair](02_General_Physics_I/GeneralPhysicsI/Models.lean#L113) · [incompatible_pair](02_General_Physics_I/GeneralPhysicsI/Models.lean#L131) · [shared_bias](02_General_Physics_I/GeneralPhysicsI/Models.lean#L145) |
| 3. Reconstructing an acceleration | [symmetric_frames](02_General_Physics_I/GeneralPhysicsI/Models.lean#L169) · [second_difference](02_General_Physics_I/GeneralPhysicsI/Models.lean#L182) · [three_frames](02_General_Physics_I/GeneralPhysicsI/Models.lean#L196) · [fourth_frame](02_General_Physics_I/GeneralPhysicsI/Models.lean#L209) |
| 4. Testing a step of an oscillator | [energy_factor](02_General_Physics_I/GeneralPhysicsI/Models.lean#L235) · [exact_step](02_General_Physics_I/GeneralPhysicsI/Models.lean#L247) · [rational_rotation](02_General_Physics_I/GeneralPhysicsI/Models.lean#L262) · [euler_excess](02_General_Physics_I/GeneralPhysicsI/Models.lean#L276) |
| 5. Time of flight against a current | [separate_speeds](02_General_Physics_I/GeneralPhysicsI/Models.lean#L300) · [current_relation](02_General_Physics_I/GeneralPhysicsI/Models.lean#L312) · [measured_current](02_General_Physics_I/GeneralPhysicsI/Models.lean#L323) · [equal_times](02_General_Physics_I/GeneralPhysicsI/Models.lean#L336) |
| 6. Heat leaking from a mixing experiment | [inferred_loss](02_General_Physics_I/GeneralPhysicsI/Models.lean#L361) · [compare_losses](02_General_Physics_I/GeneralPhysicsI/Models.lean#L373) · [insulated_mix](02_General_Physics_I/GeneralPhysicsI/Models.lean#L386) · [missing_heat](02_General_Physics_I/GeneralPhysicsI/Models.lean#L399) |
| 7. What survives a capacitor connection | [shared_voltage](02_General_Physics_I/GeneralPhysicsI/Models.lean#L424) · [energy_decrease](02_General_Physics_I/GeneralPhysicsI/Models.lean#L437) · [capacitor_trial](02_General_Physics_I/GeneralPhysicsI/Models.lean#L450) · [no_energy_gain](02_General_Physics_I/GeneralPhysicsI/Models.lean#L466) |
| 8. Reading the slope of a battery test | [power_difference](02_General_Physics_I/GeneralPhysicsI/Models.lean#L493) · [equal_powers](02_General_Physics_I/GeneralPhysicsI/Models.lean#L505) · [twin_loads](02_General_Physics_I/GeneralPhysicsI/Models.lean#L519) · [peak_power](02_General_Physics_I/GeneralPhysicsI/Models.lean#L533) |
| 9. Two outputs of a light analyzer | [optical_total](02_General_Physics_I/GeneralPhysicsI/Models.lean#L557) · [recover_channels](02_General_Physics_I/GeneralPhysicsI/Models.lean#L569) · [split_beam](02_General_Physics_I/GeneralPhysicsI/Models.lean#L582) · [hidden_sign](02_General_Physics_I/GeneralPhysicsI/Models.lean#L597) |
| 10. A clock coordinate measured in metres | [light_coordinates](02_General_Physics_I/GeneralPhysicsI/Models.lean#L623) · [invariant_interval](02_General_Physics_I/GeneralPhysicsI/Models.lean#L635) · [boost_reading](02_General_Physics_I/GeneralPhysicsI/Models.lean#L649) · [undo_boost](02_General_Physics_I/GeneralPhysicsI/Models.lean#L664) |
| 11. Thresholds in a photon experiment | [photon_threshold](02_General_Physics_I/GeneralPhysicsI/Models.lean#L693) · [photon_difference](02_General_Physics_I/GeneralPhysicsI/Models.lean#L705) · [work_estimate](02_General_Physics_I/GeneralPhysicsI/Models.lean#L718) · [subthreshold](02_General_Physics_I/GeneralPhysicsI/Models.lean#L731) |
| 12. Following a population through half-lives | [half_step](02_General_Physics_I/GeneralPhysicsI/Models.lean#L753) · [population_invariant](02_General_Physics_I/GeneralPhysicsI/Models.lean#L766) · [after_three](02_General_Physics_I/GeneralPhysicsI/Models.lean#L779) · [infer_background](02_General_Physics_I/GeneralPhysicsI/Models.lean#L797) |
| 13. A differential balance | [signal_square](02_General_Physics_I/GeneralPhysicsI/Models.lean#L823) · [energy_rate](02_General_Physics_I/GeneralPhysicsI/Models.lean#L836) · [drag_rate](02_General_Physics_I/GeneralPhysicsI/Models.lean#L851) · [turning_rate](02_General_Physics_I/GeneralPhysicsI/Models.lean#L868) |

## Programming in C++

| Chapter | Named declarations |
|---|---|
| 1. A time stamp is an expression | [secondBound](03_Programming/Programming/Cpp.lean#L30) · [clockRestores](03_Programming/Programming/Cpp.lean#L38) · [clockTest](03_Programming/Programming/Cpp.lean#L48) |
| 2. Types and wraparound | [dialRange](03_Programming/Programming/Cpp.lean#L73) · [dialWrap](03_Programming/Programming/Cpp.lean#L81) · [dialInterior](03_Programming/Programming/Cpp.lean#L90) |
| 3. Branching without underflow | [gapSymmetric](03_Programming/Programming/Cpp.lean#L116) · [gapZero](03_Programming/Programming/Cpp.lean#L125) · [restoreTime](03_Programming/Programming/Cpp.lean#L136) |
| 4. Functions and contracts | [clipBound](03_Programming/Programming/Cpp.lean#L163) · [clipTwice](03_Programming/Programming/Cpp.lean#L170) · [clipLoss](03_Programming/Programming/Cpp.lean#L180) |
| 5. Iteration and a conserved total | [chunkProgress](03_Programming/Programming/Cpp.lean#L207) · [chunkStep](03_Programming/Programming/Cpp.lean#L214) · [chunkExit](03_Programming/Programming/Cpp.lean#L226) |
| 6. A recursive pulse train | [pulseBase](03_Programming/Programming/Cpp.lean#L256) · [pulseGrows](03_Programming/Programming/Cpp.lean#L263) · [pulseFour](03_Programming/Programming/Cpp.lean#L274) |
| 7. Strings and record boundaries | [highStep](03_Programming/Programming/Cpp.lean#L303) · [highBound](03_Programming/Programming/Cpp.lean#L310) · [highTest](03_Programming/Programming/Cpp.lean#L324) |
| 8. Structures and translation | [shiftGap](03_Programming/Programming/Cpp.lean#L350) · [shiftCase](03_Programming/Programming/Cpp.lean#L359) · [shiftFuse](03_Programming/Programming/Cpp.lean#L368) |
| 9. Vectors and safe lookup | [readHead](03_Programming/Programming/Cpp.lean#L398) · [readOutside](03_Programming/Programming/Cpp.lean#L405) · [missingAmbiguity](03_Programming/Programming/Cpp.lean#L421) |
| 10. A class invariant | [initialLegal](03_Programming/Programming/Cpp.lean#L449) · [raiseLegal](03_Programming/Programming/Cpp.lean#L456) · [badInitial](03_Programming/Programming/Cpp.lean#L467) |
| 11. Combining batches | [oneTotal](03_Programming/Programming/Cpp.lean#L494) · [totalAppend](03_Programming/Programming/Cpp.lean#L501) · [swapBatches](03_Programming/Programming/Cpp.lean#L514) |
| 12. Reading a stream safely | [emptyScore](03_Programming/Programming/Cpp.lean#L543) · [scoreBound](03_Programming/Programming/Cpp.lean#L550) · [scoreCase](03_Programming/Programming/Cpp.lean#L565) |

## Programming in Python

| Chapter | Named declarations |
|---|---|
| 1. Names, values and units | [rebinding](03_Programming/Programming/Python.lean#L29) · [combineMinutes](03_Programming/Programming/Python.lean#L36) · [minutesUnique](03_Programming/Programming/Python.lean#L46) |
| 2. A function for camera bias | [blankFrame](03_Programming/Programming/Python.lean#L75) · [commonOffset](03_Programming/Programming/Python.lean#L82) · [recoverRaw](03_Programming/Programming/Python.lean#L93) |
| 3. Missing data and branch order | [zeroPresent](03_Programming/Programming/Python.lean#L126) · [missingIff](03_Programming/Programming/Python.lean#L133) · [zeroAdjusted](03_Programming/Programming/Python.lean#L143) |
| 4. Strings and orientation | [mirrorLength](03_Programming/Programming/Python.lean#L177) · [mirrorJoin](03_Programming/Programming/Python.lean#L185) · [mirrorTwice](03_Programming/Programming/Python.lean#L195) |
| 5. Lists, slices and snapshots | [firstLength](03_Programming/Programming/Python.lean#L227) · [partitionJoin](03_Programming/Programming/Python.lean#L236) · [noRemainder](03_Programming/Programming/Python.lean#L247) |
| 6. Comprehensions as transformations | [calibrationLength](03_Programming/Programming/Python.lean#L276) · [combineBias](03_Programming/Programming/Python.lean#L284) · [calibrateBatches](03_Programming/Programming/Python.lean#L303) |
| 7. Thresholds and selection | [keepLength](03_Programming/Programming/Python.lean#L333) · [keptIff](03_Programming/Programming/Python.lean#L341) · [higherCutoff](03_Programming/Programming/Python.lean#L351) |
| 8. Pairs and synchronized iteration | [syncLength](03_Programming/Programming/Python.lean#L381) · [fullPairing](03_Programming/Programming/Python.lean#L389) · [discardedTail](03_Programming/Programming/Python.lean#L402) |
| 9. Dictionaries and frequency tables | [updatedKey](03_Programming/Programming/Python.lean#L434) · [untouchedKey](03_Programming/Programming/Python.lean#L442) · [eventOrder](03_Programming/Programming/Python.lean#L452) |
| 10. Recursion and the first detection | [equalHit](03_Programming/Programming/Python.lean#L487) · [firstKept](03_Programming/Programming/Python.lean#L495) · [notMaximum](03_Programming/Programming/Python.lean#L509) |
| 11. Iteration and the cost of a search | [oneProbe](03_Programming/Programming/Python.lean#L541) · [probeBound](03_Programming/Programming/Python.lean#L549) · [missCost](03_Programming/Programming/Python.lean#L563) |
| 12. Files and rejected records | [rejectedHead](03_Programming/Programming/Python.lean#L609) · [lineBalance](03_Programming/Programming/Python.lean#L617) · [recordCase](03_Programming/Programming/Python.lean#L631) |
| 13. Objects with value semantics | [mergeEmpty](03_Programming/Programming/Python.lean#L671) · [mergeLines](03_Programming/Programming/Python.lean#L680) · [mergeAssociative](03_Programming/Programming/Python.lean#L691) |
| 14. Inheritance and a stricter instrument | [strictImplies](03_Programming/Programming/Python.lean#L729) · [boundaryDisagreement](03_Programming/Programming/Python.lean#L739) · [shiftThreshold](03_Programming/Programming/Python.lean#L751) |
| 15. Halving a search interval | [midInside](03_Programming/Programming/Python.lean#L788) · [halveWidth](03_Programming/Programming/Python.lean#L797) · [stalledSearch](03_Programming/Programming/Python.lean#L809) |
| 16. An end-to-end observing run | [rawThreshold](03_Programming/Programming/Python.lean#L841) · [filterBefore](03_Programming/Programming/Python.lean#L850) · [runExample](03_Programming/Programming/Python.lean#L867) · [runBound](03_Programming/Programming/Python.lean#L878) |

## Programming in C

| Chapter | Named declarations |
|---|---|
| 1. A clock in four ticks | [displayLower](03_Programming/Programming/C.lean#L30) · [displayWindow](03_Programming/Programming/C.lean#L39) · [clockBoundary](03_Programming/Programming/C.lean#L51) |
| 2. Choosing a representation | [zeroCode](03_Programming/Programming/C.lean#L79) · [centreContract](03_Programming/Programming/C.lean#L86) · [driftReading](03_Programming/Programming/C.lean#L98) |
| 3. A switch that remembers | [memoryBand](03_Programming/Programming/C.lean#L127) · [lampStable](03_Programming/Programming/C.lean#L136) · [lampTrace](03_Programming/Programming/C.lean#L148) |
| 4. A contract for addition | [spaceForAddition](03_Programming/Programming/C.lean#L176) · [saturationLaw](03_Programming/Programming/C.lean#L184) · [splitBatch](03_Programming/Programming/C.lean#L198) |
| 5. A loop with a certificate | [loopStart](03_Programming/Programming/C.lean#L229) · [loopPass](03_Programming/Programming/C.lean#L236) · [loopExit](03_Programming/Programming/C.lean#L248) |
| 6. Arrays and a missing sample | [sampleFirst](03_Programming/Programming/C.lean#L282) · [sampleMissing](03_Programming/Programming/C.lean#L289) · [missingOrZero](03_Programming/Programming/C.lean#L305) |
| 7. Exchanging values through pointers | [aliasState](03_Programming/Programming/C.lean#L333) · [exchangeTwice](03_Programming/Programming/C.lean#L340) · [badExchange](03_Programming/Programming/C.lean#L351) |
| 8. Counting threshold hits | [hitLimit](03_Programming/Programming/C.lean#L382) · [hitBuffers](03_Programming/Programming/C.lean#L394) · [higherThreshold](03_Programming/Programming/C.lean#L407) |
| 9. Records that combine | [emptyRun](03_Programming/Programming/C.lean#L442) · [validCombination](03_Programming/Programming/C.lean#L450) · [weightedRun](03_Programming/Programming/C.lean#L460) |
| 10. One word, two channels | [packetWidth](03_Programming/Programming/C.lean#L489) · [unpackPacket](03_Programming/Programming/C.lean#L499) · [packetUnique](03_Programming/Programming/C.lean#L510) |
| 11. A string needs a boundary | [prefixBound](03_Programming/Programming/C.lean#L542) · [noTerminator](03_Programming/Programming/C.lean#L554) · [sameLengthDifferentStatus](03_Programming/Programming/C.lean#L569) |
| 12. Decoding decimal text | [badDigit](03_Programming/Programming/C.lean#L600) · [fieldBound](03_Programming/Programming/C.lean#L611) · [fieldRoundTrip](03_Programming/Programming/C.lean#L625) |
| 13. A file is a sequence of attempts | [frameRemainder](03_Programming/Programming/C.lean#L663) · [addPair](03_Programming/Programming/C.lean#L673) · [truncatedLog](03_Programming/Programming/C.lean#L683) |
| 14. Storage lifetime and ownership | [freshLength](03_Programming/Programming/C.lean#L714) · [allocationGuard](03_Programming/Programming/C.lean#L721) · [smallAllocator](03_Programming/Programming/C.lean#L731) |
| 15. Passing behaviour as data | [scaleLength](03_Programming/Programming/C.lean#L761) · [onePass](03_Programming/Programming/C.lean#L769) · [calibrationOrder](03_Programming/Programming/C.lean#L780) |
| 16. Recursion and a search boundary | [quietBound](03_Programming/Programming/C.lean#L810) · [quietAll](03_Programming/Programming/C.lean#L822) · [firstBurst](03_Programming/Programming/C.lean#L839) |
| 17. Quantization before floating point | [wholeSpeed](03_Programming/Programming/C.lean#L869) · [roundBounds](03_Programming/Programming/C.lean#L878) · [roundBoundary](03_Programming/Programming/C.lean#L890) |
| 18. One second of motion | [reverseStep](03_Programming/Programming/C.lean#L916) · [rectangleAndTriangle](03_Programming/Programming/C.lean#L923) · [prematureDivision](03_Programming/Programming/C.lean#L934) |
| 19. From a pair to a whole trajectory | [middleWeight](03_Programming/Programming/C.lean#L966) · [pathBound](03_Programming/Programming/C.lean#L976) · [packetFits](03_Programming/Programming/C.lean#L994) |
| 20. A distance report with an error budget | [acceptedReading](03_Programming/Programming/C.lean#L1031) · [acceptedFits](03_Programming/Programming/C.lean#L1040) · [distanceBudget](03_Programming/Programming/C.lean#L1054) · [fieldTrial](03_Programming/Programming/C.lean#L1074) |

## General Chemistry

| Chapter | Named declarations |
|---|---|
| 1. Reading a balance | [tare](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L25) · [densityTest](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L33) · [weighedSample](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L48) |
| 2. Inferring isotope abundances | [isotopeGap](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L67) · [isotopeWindow](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L76) · [isotopeShift](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L92) |
| 3. Charge and the formula unit | [evenAnions](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L113) · [neutralUnits](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L121) · [smallestUnit](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L137) |
| 4. Sharing electrons | [sharedPairs](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L157) · [chargeTotal](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L164) · [tripleBond](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L175) |
| 5. From a formula to a mass | [formulaSplit](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L194) · [compositionScale](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L202) · [waterMass](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L219) |
| 6. Solutions and dilution | [mixtureShift](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L238) · [mixtureInterior](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L247) · [aliquot](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L262) |
| 7. How far can a reaction go? | [extentBound](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L281) · [limitingExtent](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L290) · [recoveredYield](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L307) |
| 8. Gases and partial pressures | [doubleVolume](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L327) · [partialPressures](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L339) · [pressureSplit](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L359) |
| 9. Heat exchange and melting | [heatBalance](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L378) · [meltingWindow](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L387) · [partialMelt](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L403) |
| 10. Enthalpy as a state function | [enthalpyPath](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L422) · [cycleClosure](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L430) · [missingHeat](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L444) |
| 11. Reaction rates and repeated sampling | [lossFraction](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L463) · [retentionLaw](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L471) · [threeHalfLives](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L486) |
| 12. Equilibrium and the reaction quotient | [quotientScaling](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L507) · [equilibriumShift](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L517) · [suddenDilution](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L531) |
| 13. A weak acid and its physical root | [acidBounds](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L552) · [acidUnique](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L569) · [acidCase](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L581) |
| 14. The common-ion effect | [solubilityGap](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L602) · [commonIon](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L611) · [commonIonLevel](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L625) |
| 15. Temperature and free energy | [freeEnergyStep](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L644) · [threshold](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L653) · [crossoverExample](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L666) |
| 16. Voltage, charge and electrical work | [galvanicSign](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L686) · [voltageInvariant](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L695) · [cellWork](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L709) |
| 17. Counting bonds in carbon skeletons | [bondCost](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L729) · [unsaturation](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L738) · [sixCarbons](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L754) |
| 18. An isotope clock with a background signal | [detectorDifferences](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L773) · [inferRetention](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L784) · [isotopeClock](04_General_Chemistry/GeneralChemistry/Chemistry.lean#L804) |

## Linear Algebra

| Chapter | Named declarations |
|---|---|
| 1. What a row operation preserves | [rowReplacement](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L26) · [eliminate](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L39) · [detectorPair](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L55) |
| 2. A missing pivot | [compatibility](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L78) · [incompatible](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L89) · [freeLine](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L101) |
| 3. From arrows to subspaces | [combineScales](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L125) · [subspaceCombination](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L134) · [affinePlane](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L146) |
| 4. Coordinates and independence | [diagonalIndependent](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L168) · [diagonalCoordinates](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L177) · [firstAxis](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L189) |
| 5. Linear maps and their fibres | [imageCombination](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L212) · [sameReading](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L222) · [blindDirection](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L234) |
| 6. Counting visible directions | [visibleDimension](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L257) · [compareRanks](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L271) · [invisibleCount](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L287) |
| 7. Composing matrix actions | [identityTest](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L311) · [composition](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L328) · [orderMatters](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L340) |
| 8. Determinants and area | [columnShear](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L358) · [areaFactor](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L367) · [areaExample](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L379) |
| 9. Inverting a measurement | [adjugateStep](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L398) · [inverseRecovery](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L409) · [invisibleVector](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L428) |
| 10. Orthogonality and length | [pythagoras](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L448) · [planarCauchy](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L457) · [cauchyEquality](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L468) |
| 11. Fitting a line by projection | [normalEquation](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L494) · [fitPenalty](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L505) · [bestFit](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L517) |
| 12. Finding eigenvalues | [eigenCondition](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L546) · [mixerAxes](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L562) · [mixerSpectrum](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L574) |
| 13. Similarity and changing frames | [transportTwice](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L599) · [transportEigen](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L611) · [diagonalFrame](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L629) |
| 14. Predicting the thousandth step | [mixerStep](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L648) · [mixerRun](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L657) · [pulseResponse](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L675) |
| 15. When one eigenline is all we have | [shearEigen](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L699) · [shearObstruction](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L713) · [shearRun](05_Linear_Algebra_I/LinearAlgebraI/LinearAlgebra.lean#L727) |
