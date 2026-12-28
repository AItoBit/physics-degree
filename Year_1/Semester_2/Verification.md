# Verification and scope

Run `lake build` and `python verify.py` from this semester directory.
The checker imports every book, asks Lean for the type and transitive
axioms of every indexed declaration and rejects missing reports and
dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
Inspect `.lake/build/verification.log` for the types and `.lake/build/axioms.json`
for the foundations. CI also runs `lake build :literateHtml` for the Verso edition.

The proof count includes named lemmas, theorems, examples and exercise
solutions. Definitions are listed separately. Counts apply to these volumes.
One-variable calculus and elementary algebra are assumed where indicated.
A checked implication is only as applicable to an experiment as its model and
measurements. The scope note in each chapter states what is being assumed.

Lean 4.36.0 · [Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · [Verso revision](https://github.com/leanprover/verso/commit/6674cf83c82a2c260bf5827d44e58f26568f7cbe)

| Volume | Chapters | Proofs | Definitions |
|---|---:|---:|---:|
| [Multivariable Calculus](#multivariable) | 12 | 52 | 2 |
| [Vector Calculus](#vectorcalculus) | 12 | 44 | 4 |
| [Basic Analysis II](#basicanalysis) | 14 | 52 | 0 |
| [Heat, Charge and Light](#thermalfields) | 16 | 64 | 1 |
| [Optics and Modern Physics](#modernphysics) | 14 | 56 | 2 |
| [Numerical Methods for Engineers](#engineeringnumerics) | 11 | 59 | 10 |
| [Numerical Analysis](#numericalanalysis) | 12 | 50 | 13 |
| [Physics Laboratory](#laboratory) | 8 | 41 | 1 |
| [Data Analysis and Fitting](#datafitting) | 10 | 42 | 6 |
| [Linear Algebra II](#linearalgebraii) | 12 | 48 | 0 |
| [Tensor Calculus](#tensorcalculus) | 12 | 48 | 1 |
| **Total** | 133 | 556 | 40 |

## Multivariable

[Multivariable Calculus](01_Analysis_II/01_Multivariable_Calculus/) · `lake build Multivariable`

* [Measuring a shadow](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L32) — `twoSquares`, `shadow`, `shadowExact`, `wind`, `windExample`
* [Lines, planes and sections](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L84) — `lineTest`, `sectionRadius`, `missingSection`, `northPole`
* [Limits that depend on the road](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L133) — `signal`, `horizontal`, `diagonal`, `noExtension`, `partialTrap`
* [Differential and tangent plane](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L194) — `bowl`, `partialX`, `partialY`, `tangent`, `errorUpper`, `smallMove`
* [The chain rule along a track](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L247) — `track`, `levelDirection`, `levelExample`, `amplifier`
* [Curvature and a partial differential equation](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L293) — `mixed`, `squareRate`, `secondSquare`, `saddleHarmonic`
* [A minimum with a certificate](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L338) — `critical`, `coercive`, `minimumUnique`, `saddleTest`
* [Workshop on a constrained design](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L389) — `deficit`, `bestArea`, `balanced`, `multiplier`, `designExample`
* [Counting slices](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L436) — `rectangle`, `triangle`, `wedgeMass`, `centroid`
* [Polar coordinates and Jacobians](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L481) — `polarRadius`, `angularRate`, `radialRate`, `jacobian`, `sector`, `fullTurn`
* [Volume by three integrations](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L541) — `cylinder`, `belowCone`, `coneDifference`
* [Workshop on a tilted panel](01_Analysis_II/01_Multivariable_Calculus/Multivariable.lean#L586) — `panelNormal`, `panelStretch`, `constantDensity`, `panelExample`

## VectorCalculus

[Vector Calculus](01_Analysis_II/02_Vector_Calculus/) · `lake build VectorCalculus`

* [Velocity is a vector](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L34) — `velocity`, `parabola`, `tangentBelow`, `tangentContact`
* [A different clock](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L80) — `changeClock`, `stall`, `speedScale`
* [Circles, curvature and arc length](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L121) — `circleVelocity`, `circleAcceleration`, `unitTangent`, `unitCurvature`, `quarterLength`
* [Central forces and a conserved quantity](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L159) — `torque`, `central`, `conserved`
* [Work along a path](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L203) — `work`, `potentialWork`, `productPotential`, `closedProduct`
* [Circulation that survives a round trip](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L253) — `turningPower`, `circulation`, `obstruction`, `reverseWork`
* [Time substitution in an integral](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L300) — `clockIntegral`, `returningClock`, `twoLegs`
* [An oriented surface patch](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L348) — `triple`, `reverseNormal`, `planeFlux`, `grazing`, `verticalFlux`
* [Sources and rotation](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L394) — `first`, `second`, `slopes`, `divergence`, `curl`, `recoverField`
* [Green's formula on a rectangle](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L449) — `slices`, `greenRectangle`, `spinEdges`, `translated`
* [Outward flux and divergence](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L510) — `fluxBalance`, `boxFlux`, `cancellation`, `liveFace`
* [Workshop on Stokes' identity](01_Analysis_II/02_Vector_Calculus/VectorCalculus.lean#L557) — `pulledBack`, `tiltedStokes`, `reversedStokes`

## BasicAnalysis

[Basic Analysis II](01_Analysis_II/03_Basic_Analysis_II/) · `lake build BasicAnalysis`

* [Slices of a normed space](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L48) — `weighted_reading`, `convex_cut`, `vertical_cut`, `reading_error`
* [Linear response and the chain rule](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L112) — `response_continuous`, `compose_response`, `biased_sensor`, `product_error`
* [Recovering unknown coordinates](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L174) — `recover_coordinates`, `level_graph`, `shear_level`, `folded_level`
* [Two directions at once](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L255) — `exchange_directions`, `quadratic_step`, `opposite_step`, `sharp_curvature`
* [Differentiating a continuous family of readings](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L320) — `differentiate_readings`, `constant_power`, `gain_derivative`
* [Workshop on path independence](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L371) — `potential_rate`, `exact_work`, `closed_work`, `two_routes`
* [Rectangles and exceptional sets](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L440) — `rectangle_area`, `swap_slices`, `sparse_null`, `altered_readings`
* [Boundary flux](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L507) — `rectangular_flux`, `expansion_bulk`, `expansion_boundary`
* [Counting area once](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L567) — `transport`, `triangular_weight`, `folding_obstruction`
* [Passing to a limit](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L618) — `uniform_by_budget`, `limit_continuous`, `vanishing_bias`, `shared_target`
* [Series and complex phases](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L677) — `geometric_disk`, `phase`, `combine_phase`
* [Interior maxima and polynomial roots](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L726) — `interior_peak`, `complex_zero`, `imaginary_root`, `real_obstruction`
* [Compact families and approximation](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L782) — `select_signals`, `approximate`, `max_formula`, `min_formula`
* [Workshop on Fourier reconstruction](01_Analysis_II/03_Basic_Analysis_II/BasicAnalysis.lean#L868) — `mode_reading`, `recover_signal`, `constant_spectrum`, `distinguish_signals`

## ThermalFields

[Heat, Charge and Light](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/) · `lake build ThermalFields`

* [A thermometer that disturbs the sample](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L41) — `heatBalance`, `betweenReadings`, `immersedProbe`, `unknownCapacity`
* [Reading a pressure gauge microscopically](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L107) — `molecularScale`, `meanKinetic`, `gasSample`, `isotopeComparison`
* [Work around a piston cycle](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L168) — `pistonArea`, `cycleHeat`, `pistonTrial`, `reverseCycle`
* [Workshop on a proposed heat engine](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L225) — `reservoirTest`, `engineBound`, `balancedEngine`, `engineAudit`
* [Locating a point of zero electric field](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L285) — `nullField`, `fourfoldSource`, `nullTrial`, `locateNull`
* [Flux through nested spheres](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L349) — `equalEnclosure`, `outerSphere`, `reducedFlux`, `innerSphere`
* [A potential map with an arbitrary zero](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L411) — `referenceShift`, `quadraticSlope`, `uphillWork`, `midpointField`
* [Where does a capacitor's energy go?](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L468) — `sharingVoltage`, `sharingLoss`, `chargeTrial`, `sharingWithEmpty`
* [How a source shares power with its load](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L530) — `splitPower`, `loadBound`, `matchedTrial`, `matchedShare`
* [Workshop on the trace of a discharging capacitor](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L595) — `discharge`, `dischargeStart`, `dischargeLaw`, `dischargeTrace`, `rejectTrace`
* [Curving a beam without changing its speed](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L660) — `magneticPower`, `speedRate`, `sidewaysTrial`, `beamMomentum`
* [Inferring the current distribution](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L726) — `outsideWire`, `wireScaling`, `wireReadings`, `enclosedCurrent`
* [A generator and the force opposing motion](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L783) — `fluxRate`, `generatorPower`, `barTrial`, `doubleSpeed`
* [Where the energy in a coil goes](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L848) — `squareRate`, `loopEnergy`, `coilTrial`, `stationaryEnergy`
* [Resonance under a sinusoidal drive](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L910) — `resonance`, `acBound`, `tuningTrial`, `retune`
* [Workshop on radiation pressure](02_General_Physics_II/01_Thermal_and_Electromagnetic_Physics/ThermalFields.lean#L975) — `fieldPartition`, `pressureInterval`, `reflectionTrial`, `inferReflection`

## ModernPhysics

[Optics and Modern Physics](02_General_Physics_II/02_Optics_and_Modern_Physics/) · `lake build ModernPhysics`

* [A critical angle at a glass surface](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L39) — `rayBound`, `rayCriterion`, `grazing`, `beyondCritical`
* [A third polarizer between crossed sheets](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L99) — `crossedFraction`, `crossedLimit`, `horizontalSheet`, `diagonalSheet`
* [A lens bench with a fixed screen](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L154) — `focusRule`, `benchLength`, `minimumBench`, `focusPositions`
* [Two paths to a bright fringe](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L210) — `fringeIntensity`, `fringeBand`, `residualFringe`, `darkFringe`
* [Gratings and the ambiguity of color](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L262) — `orderCriterion`, `orderOverlap`, `gratingCutoff`, `crystalSpacing`
* [A change of inertial frame](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L314) — `boostInterval`, `inverseBoost`, `simultaneousFlashes`, `speedLimit`
* [A photon experiment with an unknown surface](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L373) — `photonDifference`, `photonFit`, `sampleSurface`, `comptonGain`
* [Amplitudes before probabilities](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L436) — `sumDifferenceSquares`, `splitterNorm`, `biasedOutput`, `splitterTwice`
* [Standing waves inside a box](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L489) — `modeSlope`, `modeEnergy`, `boxWalls`, `widerBox`
* [Hydrogen as a frequency ruler](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L549) — `energyCascade`, `frequencyCascade`, `firstVisibleLine`, `lineSeparation`
* [The energy gap between two coupled sites](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L600) — `couplingCost`, `energyWindow`, `localized`, `bonding`
* [Reading a radioactive clock](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L661) — `remaining`, `elapsed`, `halfLife`, `twoPeriods`, `clock`
* [Why colliders use opposing beams](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L720) — `fixedTarget`, `collisionGain`, `beamComparison`, `creationThreshold`
* [A redshift workshop](02_General_Physics_II/02_Optics_and_Modern_Physics/ModernPhysics.lean#L781) — `shift`, `stretch`, `combine`, `redLine`, `emissionScale`

## EngineeringNumerics

[Numerical Methods for Engineers](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/) · `lake build EngineeringNumerics`

* [Significant digits in a small difference](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L43) — `differenceError`, `cancellationBound`, `vanishedGap`, `differentialSensor`
* [A nonlinear update with a physical range](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L108) — `growth`, `population`, `peakGap`, `allSeasons`, `exhausted`, `excessiveGrowth`, `seasonDifference`, `complementarySeeds`
* [Choosing between a bracket and a tangent](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L191) — `rootStep`, `halves`, `squareOrdered`, `bracketTwo`, `tangentZero`, `squaredError`, `firstUpper`, `shrinkingStep`
* [Elimination and a small pivot](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L274) — `det`, `eliminate`, `oneSolution`, `swapTrial`, `nearlyParallel`
* [Workshop on finding the dominant mode](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L341) — `advance`, `powerLaw`, `modeRatio`, `alternatingMode`, `absentMode`
* [Integrating from three readings](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L404) — `chord`, `simpson`, `chordChecks`, `quadraticMix`, `cubicRule`, `quarticRefinement`, `quadratureBias`
* [A time step for cooling](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L491) — `euler`, `eulerBudget`, `eulerStable`, `overshoot`, `positiveCooling`, `errorGrowth`
* [Workshop on an oscillator that gains energy](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L593) — `oscillatorGain`, `oscillatorTrial`, `midpointEnergy`, `midpointExists`, `explicitMidpointGain`
* [A plate with fixed boundary temperatures](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L676) — `mean4`, `secondDifference`, `balancedNode`, `saddleField`, `jacobiUpper`, `jacobiTrial`
* [Which temperatures can an explicit scheme create?](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L752) — `diffuse`, `heatWeights`, `heatInterval`, `hotNode`, `unstableHeat`, `ringHeat`, `refinedStep`
* [Workshop on a stubborn alternating pattern](03_Numerical_Methods/01_Numerical_Methods_for_Engineers/EngineeringNumerics.lean#L840) — `checkerboard`, `backwardEquation`, `averagedEquation`, `backwardBudget`, `averagedBudget`, `schemeComparison`, `averagedThreshold`, `reversedMode`

## NumericalAnalysis

[Numerical Analysis](03_Numerical_Methods/02_Numerical_Methods/) · `lake build NumericalAnalysis`

* [A short significand and a long subtraction](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L35) — `nearestBound`, `cancellation`, `binaryExample`, `stableDifference`
* [An interval that remembers the root](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L98) — `midpointBound`, `bisect`, `bracketStep`, `monotoneTest`, `width`, `halvingLaw`, `eightSteps`
* [Newton and secant corrections](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L187) — `newton`, `newtonError`, `newtonBounds`, `newtonExample`, `secantError`
* [Elimination and the price of a small pivot](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L260) — `lowerUpper`, `solvePair`, `pivotExample`, `pivotControl`
* [Residuals, conditioning and coupled equations](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L330) — `residualDifference`, `sensitivity`, `badCondition`, `coupledNewton`
* [Fitting more data than unknowns](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L390) — `lineNormal`, `residualCost`, `fittedMinimum`, `fitExample`, `exactLine`
* [Interpolation between neighboring samples](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L468) — `mix`, `exactAffine`, `squareInterpolation`, `middleGap`, `bilinear`
* [Cubic segments with matched slopes](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L538) — `segment`, `segmentEnds`, `segmentDerivative`, `segmentSlopes`, `matchKnot`
* [Quadrature workshop on a curved signal](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L614) — `trap`, `middle`, `parabola`, `exactArea`, `ruleErrors`, `coarseRules`, `simpsonSquare`, `refinePanel`
* [Initial values and local truncation error](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L698) — `euler`, `midpointStep`, `cubicRate`, `cubicSolution`, `cubicSteps`, `cubicExample`, `halfSteps`
* [Stability over many steps](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L767) — `evolve`, `evolutionLaw`, `eulerStability`, `unstable`, `implicitStep`
* [Boundary values and vibration workshop](03_Numerical_Methods/02_Numerical_Methods/NumericalAnalysis.lean#L843) — `secondDifference`, `boundarySolve`, `modes`, `onlyModes`

## Laboratory

[Physics Laboratory](04_Experimental_Physics/01_Physics_Laboratory/) · `lake build Laboratory`

* [Can a camera locate the zero of position?](04_Experimental_Physics/01_Physics_Laboratory/Laboratory.lean#L40) — `subtractFrames`, `cameraBound`, `cameraTrial`, `cameraSharp`, `cameraRejection`
* [Separating a slope from friction](04_Experimental_Physics/01_Physics_Laboratory/Laboratory.lean#L130) — `accelerationStencil`, `slopeAndDrag`, `inclineTrial`, `frictionCheck`, `dragError`
* [Weighing by moments](04_Experimental_Physics/01_Physics_Laboratory/Laboratory.lean#L205) — `otherSupport`, `supportedLoad`, `beamTrial`, `springLocation`, `overhang`
* [Workshop on identifying rotational inertia](04_Experimental_Physics/01_Physics_Laboratory/Laboratory.lean#L282) — `markerRatio`, `inertiaFromPair`, `diskTrial`, `diskRejection`, `movingWeights`
* [Accounting for a missing joule](04_Experimental_Physics/01_Physics_Laboratory/Laboratory.lean#L355) — `residual`, `datumIndependent`, `equalLoss`, `rampTrial`, `poweredRun`, `speedBias`
* [A collision seen from two trains](04_Experimental_Physics/01_Physics_Laboratory/Laboratory.lean#L434) — `movingCamera`, `captureLoss`, `captureTrial`, `elasticTrial`, `rotorCatch`
* [Weighing a moving carriage by timing it](04_Experimental_Physics/01_Physics_Laboratory/Laboratory.lean#L518) — `reducedPeriod`, `identifySpring`, `springTrial`, `parallelSprings`, `totalTimeError`
* [Workshop on heating a moving fluid](04_Experimental_Physics/01_Physics_Laboratory/Laboratory.lean#L599) — `heatDifference`, `thermalFit`, `heatTrial`, `paddleTrial`, `settlingRatio`, `settlingRejection`

## DataFitting

[Data Analysis and Fitting](04_Experimental_Physics/02_Data_Analysis_and_Fitting/) · `lake build DataFitting`

* [Choosing a center by a loss function](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L36) — `loss`, `balance`, `centerIdentity`, `uniqueCenter`, `firstReadings`, `reweighted`
* [Scatter, units and pooling](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L121) — `pairVariance`, `betweenGroups`, `groupedReadings`, `changeUnits`
* [When averaging cannot eliminate an error](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L175) — `pairMeanVar`, `mixedTerm`, `pairedMoments`, `sharedNoise`, `recoverCovariance`
* [Combining instruments of unequal precision](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L237) — `blend`, `blendSquare`, `precisionWeight`, `unequalPair`, `averagingPenalty`
* [Calibration workshop with a straight line](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L301) — `lineCost`, `lineBalance`, `fittedLine`, `calibration`, `pinnedLine`
* [Normal equations for a general design](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L363) — `orthogonalSpan`, `normalMinimum`, `exampleNormal`, `redundantColumn`
* [Curves, interpolation and identifiability](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L428) — `signAmbiguity`, `negativeTarget`, `twoFits`, `quadraticInterpolation`
* [Error bars by removing one observation](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L493) — `deletionShift`, `jackknifeCenter`, `jackknife`, `jackknifeVariance`, `jackknifeExample`, `hiddenOffset`
* [From a score to an uncertainty interval](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L570) — `standardized`, `profileLine`, `slopeInterval`, `scaleScore`
* [Model selection workshop](04_Experimental_Physics/02_Data_Analysis_and_Fitting/DataFitting.lean#L643) — `interpolant`, `observedAndHeld`, `predictionSwitch`, `testPoint`, `penaltySwitch`

## LinearAlgebraII

[Linear Algebra II](05_Linear_Algebra_II/01_Linear_Algebra/) · `lake build LinearAlgebraII`

* [Invisible motion](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L51) — `invisible`, `blind_line`, `gauge`, `combine_blind`
* [Coordinates and calibration](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L102) — `reconstruct`, `calibrate`, `tilted_axes`, `calibration_unique`
* [Counting information](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L156) — `count`, `square_test`, `seven_to_four`, `compression`
* [Quotients and recovery](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L217) — `same_class`, `descend`, `lost_first`, `retained`
* [Duality and feedback](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L276) — `pull_readings`, `feedback`, `stable_reading`, `hidden_residual`
* [Polynomials as experiments](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L326) — `factor`, `product_test`, `frequencies`, `no_real_mode`
* [Eigenvectors, invariant spaces and powers](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L380) — `invariant`, `distinct_modes`, `iterate_mode`, `filter_mode`
* [Workshop on the closest signal](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L441) — `normal_residual`, `fit_cost`, `overshoot`, `unique_fit`
* [Orthogonal modes](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L504) — `orthogonal_modes`, `normal_modes`, `two_sensors`, `positive_rate`
* [Singular values and lost channels](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L576) — `squared_gain`, `positive_channels`, `two_channels`, `gains_detect`
* [Workshop on a hidden shear](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L647) — `shear_kernel`, `undo_shear`, `plane_shear`, `commutator_trace`
* [Area, composition and tensor products](05_Linear_Algebra_II/01_Linear_Algebra/LinearAlgebraII.lean#L698) — `slide_area`, `volume_chain`, `transfer_scale`, `paired_instrument`

## TensorCalculus

[Tensor Calculus](05_Linear_Algebra_II/02_Tensor_Calculus/) · `lake build TensorCalculus`

* [Free and summed indices](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L52) — `select_entry`, `select_row`, `dimension_count`, `double_delta`
* [Vectors, covectors and work](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L101) — `vector_round_trip`, `work_invariant`, `unit_change`, `same_scale`
* [Operators from tensor products](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L156) — `dyad`, `dyad_action`, `dyad_trace`, `blocked`, `dyad_projection`
* [Invariants of a mixed tensor](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L215) — `intertwine`, `trace_invariant`, `product_law`, `quadratic_invariant`
* [The quotient test](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L265) — `column_test`, `determined`, `quotient_test`, `one_probe_fails`
* [The metric and index placement](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L320) — `raise_after_lower`, `metric_change`, `preserve_angle_data`, `skew_grid`
* [Orientation and permutation signs](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L374) — `oriented_components`, `normal_to_plane`, `orientation_check`, `volume_cycle`
* [Two permutation symbols](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L428) — `double_permutation`, `area_square`, `triple_cross`, `half_turn`
* [Indexing the velocity gradient](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L483) — `diagonal_rates`, `affine_divergence`, `affine_curl`, `spin_reading`
* [From local changes to boundary flux](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L540) — `flux_slice`, `opposing_edges`, `rectangle_flux`, `window`
* [A moving frame on a line](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L602) — `moving_rate`, `covariant_rate`, `stationary_example`, `pairing_rate`
* [Workshop on a rotating frame](05_Linear_Algebra_II/02_Tensor_Calculus/TensorCalculus.lean#L658) — `skew_correction`, `length_rate`, `riding_frame`, `inertial_rest`
