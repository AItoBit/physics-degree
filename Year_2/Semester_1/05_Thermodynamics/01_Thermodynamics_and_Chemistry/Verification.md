# Thermodynamics and Chemical Change · Verification

Lean 4.36.0 checked every named result below. The audit allows only propext, Classical.choice and Quot.sound. The per-declaration record identifies the subset used.

From the Year_2 directory run `lake env python verify.py Thermodynamics`. This checks the entire source, queries every declaration and compares the resulting audit with the saved evidence. The physical assumptions and choice of model require a separate scientific assessment.

| Declaration | Line | Foundational dependencies |
|---|---:|---|
| [convertReading](Thermodynamics.lean#L47) | 47 | Classical.choice, Quot.sound, propext |
| [densityScale](Thermodynamics.lean#L59) | 59 | Classical.choice, Quot.sound, propext |
| [sampleDensity](Thermodynamics.lean#L70) | 70 | Classical.choice, Quot.sound, propext |
| [equalVolumes](Thermodynamics.lean#L82) | 82 | Classical.choice, Quot.sound, propext |
| [positivePressure](Thermodynamics.lean#L102) | 102 | Classical.choice, Quot.sound, propext |
| [compression](Thermodynamics.lean#L116) | 116 | Classical.choice, Quot.sound, propext |
| [expansionReading](Thermodynamics.lean#L129) | 129 | Classical.choice, Quot.sound, propext |
| [virialSlope](Thermodynamics.lean#L141) | 141 | Classical.choice, Quot.sound, propext |
| [joinSteps](Thermodynamics.lean#L162) | 162 | Classical.choice, Quot.sound, propext |
| [pathDifference](Thermodynamics.lean#L173) | 173 | Classical.choice, Quot.sound, propext |
| [pistonBalance](Thermodynamics.lean#L184) | 184 | Classical.choice, Quot.sound, propext |
| [rectangleHeat](Thermodynamics.lean#L197) | 197 | Classical.choice, Quot.sound, propext |
| [engineGap](Thermodynamics.lean#L223) | 223 | Classical.choice, Quot.sound, propext |
| [carnotBound](Thermodynamics.lean#L237) | 237 | Classical.choice, Quot.sound, propext |
| [engineData](Thermodynamics.lean#L250) | 250 | Classical.choice, Quot.sound, propext |
| [strictLoss](Thermodynamics.lean#L263) | 263 | Classical.choice, Quot.sound, propext |
| [potentialSquare](Thermodynamics.lean#L287) | 287 | Classical.choice, Quot.sound, propext |
| [fixedPressure](Thermodynamics.lean#L299) | 299 | Classical.choice, Quot.sound, propext |
| [gibbsReading](Thermodynamics.lean#L311) | 311 | Classical.choice, Quot.sound, propext |
| [gibbsCriterion](Thermodynamics.lean#L324) | 324 | Classical.choice, Quot.sound, propext |
| [cubicRatio](Thermodynamics.lean#L342) | 342 | Classical.choice, Quot.sound, propext |
| [entropyDerivative](Thermodynamics.lean#L352) | 352 | Classical.choice, Quot.sound, propext |
| [crystalOrigin](Thermodynamics.lean#L365) | 365 | Classical.choice, Quot.sound, propext |
| [cooling](Thermodynamics.lean#L375) | 375 | Classical.choice, Quot.sound, propext |
| [pressurePrimitive](Thermodynamics.lean#L391) | 391 | Classical.choice, Quot.sound, propext |
| [reversibleWork](Thermodynamics.lean#L402) | 402 | Classical.choice, Quot.sound, propext |
| [twoStages](Thermodynamics.lean#L414) | 414 | Classical.choice, Quot.sound, propext |
| [expansionAdvantage](Thermodynamics.lean#L429) | 429 | Classical.choice, Quot.sound, propext |
| [latentHeat](Thermodynamics.lean#L452) | 452 | Classical.choice, Quot.sound, propext |
| [clapeyron](Thermodynamics.lean#L463) | 463 | Classical.choice, Quot.sound, propext |
| [transitionSlope](Thermodynamics.lean#L477) | 477 | Classical.choice, Quot.sound, propext |
| [contractionSlope](Thermodynamics.lean#L488) | 488 | Classical.choice, Quot.sound, propext |
| [moleFractions](Thermodynamics.lean#L509) | 509 | Classical.choice, Quot.sound, propext |
| [mixingPositive](Thermodynamics.lean#L521) | 521 | Classical.choice, Quot.sound, propext |
| [equimolar](Thermodynamics.lean#L534) | 534 | Classical.choice, Quot.sound, propext |
| [mixingMaximum](Thermodynamics.lean#L550) | 550 | Classical.choice, Quot.sound, propext |
| [tieDistance](Thermodynamics.lean#L576) | 576 | Classical.choice, Quot.sound, propext |
| [lever](Thermodynamics.lean#L586) | 586 | Classical.choice, Quot.sound, propext |
| [phaseSample](Thermodynamics.lean#L597) | 597 | Classical.choice, Quot.sound, propext |
| [admissible](Thermodynamics.lean#L608) | 608 | Classical.choice, Quot.sound, propext |
| [ionicNonnegative](Thermodynamics.lean#L628) | 628 | Classical.choice, Quot.sound, propext |
| [divalent](Thermodynamics.lean#L638) | 638 | Classical.choice, Quot.sound, propext |
| [saline](Thermodynamics.lean#L653) | 653 | Classical.choice, Quot.sound, propext |
| [dilution](Thermodynamics.lean#L664) | 664 | Classical.choice, Quot.sound, propext |
| [inventory](Thermodynamics.lean#L682) | 682 | Classical.choice, Quot.sound, propext |
| [limitingReagent](Thermodynamics.lean#L694) | 694 | Classical.choice, Quot.sound, propext |
| [limitingBatch](Thermodynamics.lean#L706) | 706 | Classical.choice, Quot.sound, propext |
| [calorimetry](Thermodynamics.lean#L717) | 717 | Classical.choice, Quot.sound, propext |
| [quotientForm](Thermodynamics.lean#L740) | 740 | Classical.choice, Quot.sound, propext |
| [drivingOrder](Thermodynamics.lean#L753) | 753 | Classical.choice, Quot.sound, propext |
| [standardState](Thermodynamics.lean#L762) | 762 | Classical.choice, Quot.sound, propext |
| [uniqueEquilibrium](Thermodynamics.lean#L773) | 773 | Classical.choice, Quot.sound, propext |
| [phaseRule](Thermodynamics.lean#L796) | 796 | Quot.sound, propext |
| [maxPhases](Thermodynamics.lean#L805) | 805 | Classical.choice, Quot.sound, propext |
| [triple](Thermodynamics.lean#L815) | 815 | propext |
| [binaryDiagram](Thermodynamics.lean#L830) | 830 | Classical.choice, Quot.sound, propext |
| [positiveCell](Thermodynamics.lean#L854) | 854 | Classical.choice, Quot.sound, propext |
| [nernst](Thermodynamics.lean#L865) | 865 | Classical.choice, Quot.sound, propext |
| [cellReading](Thermodynamics.lean#L878) | 878 | Classical.choice, Quot.sound, propext |
| [zeroVoltage](Thermodynamics.lean#L892) | 892 | Classical.choice, Quot.sound, propext |
