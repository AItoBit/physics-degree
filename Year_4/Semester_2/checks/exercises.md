# Exercise index

Each link opens the question, hint and solution. The declarations in the last column follow the solution in the source. Consult the chapter scope for the part of the reasoning they cover.

## A guide to physical reasoning and Lean

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 · Compare two equal speeds](../Primer.lean#L78) | Choose a number system for the question | [`carts`](../Primer.lean#L92) |
| [Exercise 2 · A shared offset](../Primer.lean#L158) | State what a measurement guarantees | [`sharedOffset`](../Primer.lean#L174), [`timingExample`](../Primer.lean#L176) |
| [Exercise 3 · Convert to kilometres per hour](../Primer.lean#L230) | Carry units through every step | [`speedRoundTrip`](../Primer.lean#L247), [`speedNumbers`](../Primer.lean#L251) |
| [Exercise 4 · Correct a light budget](../Primer.lean#L313) | Scale lengths, areas and powers of ten | [`expandedSpot`](../Primer.lean#L327) |
| [Exercise 5 · A counter doubles](../Primer.lean#L391) | Prove a prediction for every step | [`doubling`](../Primer.lean#L411), [`eighthTick`](../Primer.lean#L416) |

## Stellar Structure and Evolution

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 · A different interpretation](../01_Astrophysics/Stellar.lean#L90) | 01 · Can two stars look equally bright? | [`ambiguity`](../01_Astrophysics/Stellar.lean#L103) |
| [Exercise 2 · A whole family of indistinguishable stars](../01_Astrophysics/Stellar.lean#L108) | 01 · Can two stars look equally bright? | [`scale_both`](../01_Astrophysics/Stellar.lean#L121) |
| [Exercise 3 · Half the radius](../01_Astrophysics/Stellar.lean#L167) | 02 · The mass hidden inside a radius | [`mean_and_core`](../01_Astrophysics/Stellar.lean#L176) |
| [Exercise 4 · A contracting model](../01_Astrophysics/Stellar.lean#L202) | 03 · How much pressure holds a star up? | [`uniform_factor`](../01_Astrophysics/Stellar.lean#L211), [`contraction`](../01_Astrophysics/Stellar.lean#L212) |
| [Exercise 5 · The energy ledger](../01_Astrophysics/Stellar.lean#L237) | 04 · Energy that leaves and heat that stays | [`ledger`](../01_Astrophysics/Stellar.lean#L246) |
| [Exercise 6 · More frequent collisions](../01_Astrophysics/Stellar.lean#L279) | 05 · Why photons take the long way out | [`diffusion_time`](../01_Astrophysics/Stellar.lean#L288) |
| [Exercise 7 · Diagnose a layer](../01_Astrophysics/Stellar.lean#L317) | 06 · Instability in a rising parcel | [`layers`](../01_Astrophysics/Stellar.lean#L326) |
| [Exercise 8 · Reconstruct a core](../01_Astrophysics/Stellar.lean#L353) | 07 · Two burning shells and a growing core | [`epochs`](../01_Astrophysics/Stellar.lean#L362) |
| [Exercise 9 · Exposed products](../01_Astrophysics/Stellar.lean#L391) | 08 · When the envelope disappears | [`exposure`](../01_Astrophysics/Stellar.lean#L400) |
| [Exercise 10 · Find a common clock](../01_Astrophysics/Stellar.lean#L423) | 09 · Workshop · The last years of a stellar envelope | [`track`](../01_Astrophysics/Stellar.lean#L433) |
| [Exercise 11 · Integrate a wind](../01_Astrophysics/Stellar.lean#L439) | 09 · Workshop · The last years of a stellar envelope | [`wind`](../01_Astrophysics/Stellar.lean#L451) |
| [Exercise 12 · Locate the exposed core](../01_Astrophysics/Stellar.lean#L457) | 09 · Workshop · The last years of a stellar envelope | [`windZeros`](../01_Astrophysics/Stellar.lean#L473) |
| [Exercise 13 · Gas and light under compression](../01_Astrophysics/Stellar.lean#L480) | 09 · Workshop · The last years of a stellar envelope | [`adiabatic`](../01_Astrophysics/Stellar.lean#L489), [`limits`](../01_Astrophysics/Stellar.lean#L493) |

## Radiation in High-Energy Astrophysics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 · The brighter cloud](../01_Astrophysics/Radiation.lean#L98) | 01 · Reading the order of two emitting clouds | [`two_readings`](../01_Astrophysics/Radiation.lean#L112) |
| [Exercise 2 · A second observation](../01_Astrophysics/Radiation.lean#L118) | 01 · Reading the order of two emitting clouds | [`background_change`](../01_Astrophysics/Radiation.lean#L132) |
| [Exercise 3 · An angular approximation](../01_Astrophysics/Radiation.lean#L171) | 02 · Radiation crossing a surface | [`angular_bins`](../01_Astrophysics/Radiation.lean#L180) |
| [Exercise 4 · A pumped population](../01_Astrophysics/Radiation.lean#L207) | 03 · Absorption, emission and a population inversion | [`inversion`](../01_Astrophysics/Radiation.lean#L216) |
| [Exercise 5 · Collect a belt of radiation](../01_Astrophysics/Radiation.lean#L243) | 04 · Angular structure of an accelerating charge | [`belt`](../01_Astrophysics/Radiation.lean#L253) |
| [Exercise 6 · The other side](../01_Astrophysics/Radiation.lean#L283) | 05 · The moving knot in a jet | [`twin_jets`](../01_Astrophysics/Radiation.lean#L292) |
| [Exercise 7 · The same colour](../01_Astrophysics/Radiation.lean#L322) | 06 · Synchrotron light and a cooling electron | [`fixed_colour`](../01_Astrophysics/Radiation.lean#L331) |
| [Exercise 8 · Backscatter twice](../01_Astrophysics/Radiation.lean#L358) | 07 · A photon scatters from a free electron | [`reversals`](../01_Astrophysics/Radiation.lean#L367) |
| [Exercise 9 · A stopping rule](../01_Astrophysics/Radiation.lean#L404) | 08 · A cascade remembers less with each generation | [`threshold`](../01_Astrophysics/Radiation.lean#L413) |
| [Exercise 10 · Two factors of the Doppler shift](../01_Astrophysics/Radiation.lean#L435) | 09 · Workshop · Radiation in different frames | [`beam`](../01_Astrophysics/Radiation.lean#L444) |
| [Exercise 11 · Balance on a moving plasma](../01_Astrophysics/Radiation.lean#L448) | 09 · Workshop · Radiation in different frames | [`limits`](../01_Astrophysics/Radiation.lean#L458) |
| [Exercise 12 · Count velocity dimensions](../01_Astrophysics/Radiation.lean#L462) | 09 · Workshop · Radiation in different frames | [`moments`](../01_Astrophysics/Radiation.lean#L471) |
| [Exercise 13 · A scale for the emission region](../01_Astrophysics/Radiation.lean#L475) | 09 · Workshop · Radiation in different frames | [`variability`](../01_Astrophysics/Radiation.lean#L484) |

## Semiconductor Devices and Circuits

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 · Set the bias](../02_Physical_Electronics/Electronics.lean#L102) | 01 · Choosing the operating point of a transistor | [`bias_example`](../02_Physical_Electronics/Electronics.lean#L114) |
| [Exercise 2 · Which limit clips first?](../02_Physical_Electronics/Electronics.lean#L120) | 01 · Choosing the operating point of a transistor | [`clipping`](../02_Physical_Electronics/Electronics.lean#L131) |
| [Exercise 3 · Infer the compensation](../02_Physical_Electronics/Electronics.lean#L191) | 02 · Count mobile carriers and fixed charge | [`compensation`](../02_Physical_Electronics/Electronics.lean#L205), [`illuminated`](../02_Physical_Electronics/Electronics.lean#L210) |
| [Exercise 4 · Predict the LED current](../02_Physical_Electronics/Electronics.lean#L259) | 03 · A forward drop and the current it permits | [`indicator`](../02_Physical_Electronics/Electronics.lean#L273) |
| [Exercise 5 · A loaded divider](../02_Physical_Electronics/Electronics.lean#L324) | 04 · When a shunt regulator leaves regulation | [`unloadedReference`](../02_Physical_Electronics/Electronics.lean#L337) |
| [Exercise 6 · Convert both directions](../02_Physical_Electronics/Electronics.lean#L389) | 05 · Translate between bipolar transistor gains | [`convertedGains`](../02_Physical_Electronics/Electronics.lean#L401) |
| [Exercise 7 · Find both equivalent capacitances](../02_Physical_Electronics/Electronics.lean#L451) | 06 · Feedback capacitance seen at the input | [`feedbackExample`](../02_Physical_Electronics/Electronics.lean#L465) |
| [Exercise 8 · Check the assumed drain region](../02_Physical_Electronics/Electronics.lean#L514) | 07 · A field effect transfer curve and its local slope | [`fixedGate`](../02_Physical_Electronics/Electronics.lean#L528) |
| [Exercise 9 · Estimate the gate slew rate](../02_Physical_Electronics/Electronics.lean#L576) | 08 · Pulse width and the charge needed to switch | [`gateCharge`](../02_Physical_Electronics/Electronics.lean#L590) |
| [Exercise 10 · Follow two stages](../02_Physical_Electronics/Electronics.lean#L641) | 09 · Keep power gain separate from power level | [`levelExample`](../02_Physical_Electronics/Electronics.lean#L655) |
| [Exercise 11 · Bracket the combined corner](../02_Physical_Electronics/Electronics.lean#L706) | 10 · Half power and cascaded frequency limits | [`cornerBracket`](../02_Physical_Electronics/Electronics.lean#L724) |
| [Exercise 12 · Clip both ends of a signal](../02_Physical_Electronics/Electronics.lean#L760) | 11 · Workshop on circuit limits and device losses | [`clipRange`](../02_Physical_Electronics/Electronics.lean#L781) |
| [Exercise 13 · Set a collector current](../02_Physical_Electronics/Electronics.lean#L788) | 11 · Workshop on circuit limits and device losses | [`chooseBase`](../02_Physical_Electronics/Electronics.lean#L804) |
| [Exercise 14 · Drive a floating load](../02_Physical_Electronics/Electronics.lean#L810) | 11 · Workshop on circuit limits and device losses | [`bridgeLoad`](../02_Physical_Electronics/Electronics.lean#L826) |
| [Exercise 15 · Quantify the loss in one transistor](../02_Physical_Electronics/Electronics.lean#L834) | 11 · Workshop on circuit limits and device losses | [`finiteSwitch`](../02_Physical_Electronics/Electronics.lean#L849) |
| [Exercise 16 · Trace the conducting diagonal](../02_Physical_Electronics/Electronics.lean#L856) | 11 · Workshop on circuit limits and device losses | [`fullBridge`](../02_Physical_Electronics/Electronics.lean#L872) |

## Quantum Collision Theory

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 — Locate the center](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L104) | 01 · What one scattering channel can tell us | [`centerExample`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L117) |
| [Exercise 2 — Ambiguity in a flux measurement](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L124) | 01 · What one scattering channel can tell us | [`reflection`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L137), [`ambiguousFlux`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L142) |
| [Exercise 3 · Change the observer](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L199) | 02 · Separating motion of the center and motion within a pair | [`movingObserver`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L212) |
| [Exercise 4 · Distinguish two angular patterns](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L259) | 03 · Angular averages and partial waves | [`angularAmbiguity`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L272) |
| [Exercise 5 · Diagnose a zero rate](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L320) | 04 · Coupled channels exchange probability current | [`alignedChannels`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L332) |
| [Exercise 6 · Refine the description](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L378) | 05 · What a continuum bin discards | [`halfDeviation`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L390) |
| [Exercise 7 · Recover a cross term](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L440) | 06 · Can one reconstruct an interior wave function? | [`reconstructPair`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L453) |
| [Exercise 8 · Account for all the weight](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L508) | 07 · Ordered evolution through three channels | [`cascadeNorm`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L521) |
| [Exercise 9 · More data without more information](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L571) | 08 · Identifiability from two independent observables | [`blindResponse`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L585) |
| [Exercise 10 · Recover an angle from momentum transfer](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L616) | 09 · Workshop on scattering data and model consistency | [`perpendicularTransfer`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L632) |
| [Exercise 11 · Match waves without fixing a normalization](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L640) | 09 · Workshop on scattering data and model consistency | [`normalizationFree`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L658) |
| [Exercise 12 · Separate two overlapping continuum packets](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L664) | 09 · Workshop on scattering data and model consistency | [`independentPacket`](../03_Nuclear_Structure_Reactions/ReactionTheory.lean#L681) |

## Symmetries and Reaction Observables

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 — Find the node](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L112) | 01 · Exchange symmetry in a two-body angular distribution | [`rightAngle`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L126), [`generalNode`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L131) |
| [Exercise 2 — Compare two directions](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L136) | 01 · Exchange symmetry in a two-body angular distribution | [`doubleCosine`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L149) |
| [Exercise 3 · Reverse the intrinsic parity product](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L209) | 02 · Selection rules for an outgoing pair | [`evenOutgoing`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L222) |
| [Exercise 4 · Pool two classes](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L268) | 03 · Statistical independence and hidden classes | [`pooledClasses`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L283) |
| [Exercise 5 · Include a constant background](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L332) | 04 · Reading the width of an isolated line | [`baselineMidpoint`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L345) |
| [Exercise 6 · Recover an axially symmetric shape](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L395) | 05 · Shape information in a quadrupole | [`axialReconstruction`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L407) |
| [Exercise 7 · Compare velocities without logarithms](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L458) | 06 · Longitudinal motion and rapidity differences | [`velocityTest`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L472) |
| [Exercise 8 · A missing line](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L524) | 07 · Redistributing transition strength among mixed states | [`darkLine`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L536) |
| [Exercise 9 · A boundary case without finite odds](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L600) | 08 · Detailed balance with fermionic exclusion | [`filledDestination`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L613) |
| [Exercise 10 · Recover a spin population from a contrast](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L645) | 09 · Workshop on polarization and collective response | [`polarizationInverse`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L661) |
| [Exercise 11 · Separate a collective oscillation from translation](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L667) | 09 · Workshop on polarization and collective response | [`collectiveDisplacement`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L683) |
| [Exercise 12 · Test the curvature of an energy curve](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L691) | 09 · Workshop on polarization and collective response | [`symmetricCurvature`](../03_Nuclear_Structure_Reactions/NuclearReactions.lean#L711) |

## Complex Systems

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Measure the velocity of a hole](../04_Complex_Systems/Complexity.lean#L136) | 01 · Traffic waves on a ring | [`backwardWave`](../04_Complex_Systems/Complexity.lean#L149) |
| [Exercise 2. Certify a long simulation](../04_Complex_Systems/Complexity.lean#L155) | 01 · Traffic waves on a ring | [`invariant`](../04_Complex_Systems/Complexity.lean#L173) |
| [Exercise 3 · Reject an impossible design](../04_Complex_Systems/Complexity.lean#L237) | 02 · Can all vertices have the same degree? | [`designCheck`](../04_Complex_Systems/Complexity.lean#L255) |
| [Exercise 4 · An edge without a triangle](../04_Complex_Systems/Complexity.lean#L312) | 03 · Short paths and local clusters | [`commonNeighbour`](../04_Complex_Systems/Complexity.lean#L326) |
| [Exercise 5 · Does the hub always gain share?](../04_Complex_Systems/Complexity.lean#L374) | 04 · Why following an edge favours hubs | [`shareCriterion`](../04_Complex_Systems/Complexity.lean#L388), [`starShares`](../04_Complex_Systems/Complexity.lean#L393) |
| [Exercise 6 · Remove a corner](../04_Complex_Systems/Complexity.lean#L439) | 05 · A stationary island in a cellular automaton | [`repairedBlock`](../04_Complex_Systems/Complexity.lean#L463) |
| [Exercise 7 · A numerical warning](../04_Complex_Systems/Complexity.lean#L512) | 06 · Diffusion without loss of material | [`oscillatingMix`](../04_Complex_Systems/Complexity.lean#L525) |
| [Exercise 8 · Reconstruct a missing count](../04_Complex_Systems/Complexity.lean#L571) | 07 · A sandpile with an open boundary | [`reconstruct`](../04_Complex_Systems/Complexity.lean#L586) |
| [Exercise 9 · Find the survival threshold](../04_Complex_Systems/Complexity.lean#L630) | 08 · Selection through survival and reproduction | [`survivalThreshold`](../04_Complex_Systems/Complexity.lean#L643) |
| [Exercise 10 · Reshuffle after each round](../04_Complex_Systems/Complexity.lean#L687) | 09 · Cooperation when encounters repeat | [`newPartners`](../04_Complex_Systems/Complexity.lean#L701), [`fourRounds`](../04_Complex_Systems/Complexity.lean#L705) |
| [Exercise 11 · Hold the expected edge count fixed](../04_Complex_Systems/Complexity.lean#L737) | 10 · Workshop on small systems that expose large effects | [`threeVertexLaws`](../04_Complex_Systems/Complexity.lean#L766) |
| [Exercise 12 · Measure the cost of a queue](../04_Complex_Systems/Complexity.lean#L774) | 10 · Workshop on small systems that expose large effects | [`shiftCost`](../04_Complex_Systems/Complexity.lean#L794) |
| [Exercise 13 · Locate a boundary artifact](../04_Complex_Systems/Complexity.lean#L802) | 10 · Workshop on small systems that expose large effects | [`boundaryAgreement`](../04_Complex_Systems/Complexity.lean#L820) |
| [Exercise 14 · Track a travelling background](../04_Complex_Systems/Complexity.lean#L832) | 10 · Workshop on small systems that expose large effects | [`travellingWord`](../04_Complex_Systems/Complexity.lean#L860) |
| [Exercise 15 · Change a single birth rule](../04_Complex_Systems/Complexity.lean#L867) | 10 · Workshop on small systems that expose large effects | [`birthDifference`](../04_Complex_Systems/Complexity.lean#L897) |

## Quantum Information

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Entangle a product input](../05_Quantum_Information/QuantumInformation.lean#L106) | 01 · What one qubit can tell us about two | [`controlledFlip`](../05_Quantum_Information/QuantumInformation.lean#L120) |
| [Exercise 2. Lose the relative sign](../05_Quantum_Information/QuantumInformation.lean#L126) | 01 · What one qubit can tell us about two | [`hiddenSign`](../05_Quantum_Information/QuantumInformation.lean#L141) |
| [Exercise 3 · Detect an impossible coherence](../05_Quantum_Information/QuantumInformation.lean#L230) | 02 · Which real matrices describe a qubit? | [`impossibleState`](../05_Quantum_Information/QuantumInformation.lean#L243) |
| [Exercise 4 · Recover the missing probability](../05_Quantum_Information/QuantumInformation.lean#L288) | 03 · A measurement whose result is forgotten | [`complementaryTest`](../05_Quantum_Information/QuantumInformation.lean#L301) |
| [Exercise 5 · Mix local instructions](../05_Quantum_Information/QuantumInformation.lean#L350) | 04 · The four correlations in a Bell test | [`localMixture`](../05_Quantum_Information/QuantumInformation.lean#L364), [`realizeScore`](../05_Quantum_Information/QuantumInformation.lean#L367) |
| [Exercise 6 · Is another identical channel a remedy?](../05_Quantum_Information/QuantumInformation.lean#L413) | 05 · Two noisy bit flips in succession | [`repeatFlip`](../05_Quantum_Information/QuantumInformation.lean#L426) |
| [Exercise 7 · Identify a blind detector](../05_Quantum_Information/QuantumInformation.lean#L484) | 06 · Distinguishing diagonal states through a detector | [`blindDetector`](../05_Quantum_Information/QuantumInformation.lean#L497) |
| [Exercise 8 · Prove that decoding works on superpositions](../05_Quantum_Information/QuantumInformation.lean#L553) | 07 · A circuit for reading Bell states | [`decodeBell`](../05_Quantum_Information/QuantumInformation.lean#L569) |
| [Exercise 9 · Pass through two fresh environments](../05_Quantum_Information/QuantumInformation.lean#L618) | 08 · Relaxation and the information carried away | [`successiveDecay`](../05_Quantum_Information/QuantumInformation.lean#L633) |
| [Exercise 10 · Reverse the control by changing bases](../05_Quantum_Information/QuantumInformation.lean#L666) | 09 · Workshop · Certifying gates and comparing pure states | [`reverseControl`](../05_Quantum_Information/QuantumInformation.lean#L695) |
| [Exercise 11 · Exchange both wires](../05_Quantum_Information/QuantumInformation.lean#L702) | 09 · Workshop · Certifying gates and comparing pure states | [`swapWires`](../05_Quantum_Information/QuantumInformation.lean#L717) |
| [Exercise 12 · Relate overlap to distance](../05_Quantum_Information/QuantumInformation.lean#L723) | 09 · Workshop · Certifying gates and comparing pure states | [`pureDistance`](../05_Quantum_Information/QuantumInformation.lean#L740) |

## Nanoelectronics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Exchange the reservoirs](../06_Nanoelectronics/Nanoelectronics.lean#L107) | 01 · Current through a single electronic level | [`reversal`](../06_Nanoelectronics/Nanoelectronics.lean#L120) |
| [Exercise 2. Allocate a fixed coupling budget](../06_Nanoelectronics/Nanoelectronics.lean#L130) | 01 · Current through a single electronic level | [`couplingBudget`](../06_Nanoelectronics/Nanoelectronics.lean#L144) |
| [Exercise 3 · Find a hidden degeneracy](../06_Nanoelectronics/Nanoelectronics.lean#L196) | 02 · Aspect ratio and subband crossings | [`accidentalDegeneracy`](../06_Nanoelectronics/Nanoelectronics.lean#L209) |
| [Exercise 4 · Scale a molecular plate](../06_Nanoelectronics/Nanoelectronics.lean#L260) | 03 · The cost of charging a small island | [`plateScale`](../06_Nanoelectronics/Nanoelectronics.lean#L274) |
| [Exercise 5 · Fill the three regions at half transmission](../06_Nanoelectronics/Nanoelectronics.lean#L321) | 04 · Multiple reflections in a quantum wire | [`halfWire`](../06_Nanoelectronics/Nanoelectronics.lean#L335) |
| [Exercise 6 · Track the resonance as drain voltage changes](../06_Nanoelectronics/Nanoelectronics.lean#L381) | 05 · Gate control of a molecular resonance | [`gateCompensation`](../06_Nanoelectronics/Nanoelectronics.lean#L394) |
| [Exercise 7 · Estimate the gain from a long ramp](../06_Nanoelectronics/Nanoelectronics.lean#L440) | 06 · Slowing a capacitive switch | [`rampHeat`](../06_Nanoelectronics/Nanoelectronics.lean#L454) |
| [Exercise 8 · Compare mirror energies](../06_Nanoelectronics/Nanoelectronics.lean#L509) | 07 · A narrow band with a changing effective mass | [`mirroredAcceleration`](../06_Nanoelectronics/Nanoelectronics.lean#L524) |
| [Exercise 9 · Double the defect strength](../06_Nanoelectronics/Nanoelectronics.lean#L579) | 08 · A localized electronic state at a sharp defect | [`strongerDefect`](../06_Nanoelectronics/Nanoelectronics.lean#L593) |
| [Exercise 10 · Open a gap in an alternating chain](../06_Nanoelectronics/Nanoelectronics.lean#L629) | 09 · Workshop · From a periodic chain to a logic device | [`alternatingChain`](../06_Nanoelectronics/Nanoelectronics.lean#L646) |
| [Exercise 11 · Classify four nanotubes](../06_Nanoelectronics/Nanoelectronics.lean#L658) | 09 · Workshop · From a periodic chain to a logic device | [`tubeTest`](../06_Nanoelectronics/Nanoelectronics.lean#L678) |
| [Exercise 12 · Use a majority cell and count lost inputs](../06_Nanoelectronics/Nanoelectronics.lean#L685) | 09 · Workshop · From a periodic chain to a logic device | [`majorityCell`](../06_Nanoelectronics/Nanoelectronics.lean#L710) |

## Quantum Field Theory

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 — Count after creating](../07_Fields_Particles/QuantumFields.lean#L124) | 01 · One field mode and the order of operations | [`countCreation`](../07_Fields_Particles/QuantumFields.lean#L136) |
| [Exercise 2 — Count after annihilating](../07_Fields_Particles/QuantumFields.lean#L147) | 01 · One field mode and the order of operations | [`countAnnihilation`](../07_Fields_Particles/QuantumFields.lean#L159) |
| [Exercise 3 · Compare opposite momenta](../07_Fields_Particles/QuantumFields.lean#L216) | 02 · Energy and momentum of a free field mode | [`oppositeModes`](../07_Fields_Particles/QuantumFields.lean#L229) |
| [Exercise 4 · Exclusion on every state](../07_Fields_Particles/QuantumFields.lean#L296) | 03 · Two fermionic modes and the exchange sign | [`exclusion`](../07_Fields_Particles/QuantumFields.lean#L310) |
| [Exercise 5 · Combine two contributions](../07_Fields_Particles/QuantumFields.lean#L366) | 04 · A gauge test for a scattering amplitude | [`cancellationBetweenTerms`](../07_Fields_Particles/QuantumFields.lean#L379) |
| [Exercise 6 · A fixed external process](../07_Fields_Particles/QuantumFields.lean#L429) | 05 · Counting loops in a quartic field theory | [`fourExternal`](../07_Fields_Particles/QuantumFields.lean#L442) |
| [Exercise 7 · A threshold between scales](../07_Fields_Particles/QuantumFields.lean#L489) | 06 · Changing the scale of a coupling | [`thresholdShift`](../07_Fields_Particles/QuantumFields.lean#L502) |
| [Exercise 8 · Compose two changes of mode](../07_Fields_Particles/QuantumFields.lean#L557) | 07 · When two definitions of a particle disagree | [`canonicalCascade`](../07_Fields_Particles/QuantumFields.lean#L570) |
| [Exercise 9 · Add helicity conjugates](../07_Fields_Particles/QuantumFields.lean#L623) | 08 · Why supersymmetric partners share positive energies | [`conjugateHelicities`](../07_Fields_Particles/QuantumFields.lean#L639) |
| [Exercise 10 · Sum a finite ladder of vacuum energies](../07_Fields_Particles/QuantumFields.lean#L670) | 09 · Workshop on modes, currents and sources | [`modeCutoff`](../07_Fields_Particles/QuantumFields.lean#L691) |
| [Exercise 11 · Keep the vector charge fixed](../07_Fields_Particles/QuantumFields.lean#L699) | 09 · Workshop on modes, currents and sources | [`sectorBalance`](../07_Fields_Particles/QuantumFields.lean#L716) |
| [Exercise 12 · Check a retarded response](../07_Fields_Particles/QuantumFields.lean#L721) | 09 · Workshop on modes, currents and sources | [`delayedResponse`](../07_Fields_Particles/QuantumFields.lean#L738) |

## The Standard Model

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 — Two three-quark states](../07_Fields_Particles/StandardModel.lean#L126) | 01 · How a neutral lepton constrains quark charges | [`threeQuarkCharges`](../07_Fields_Particles/StandardModel.lean#L138) |
| [Exercise 2 — Test the cubic coefficient](../07_Fields_Particles/StandardModel.lean#L145) | 01 · How a neutral lepton constrains quark charges | [`cubicCancellation`](../07_Fields_Particles/StandardModel.lean#L158) |
| [Exercise 3 · Shift a spinor](../07_Fields_Particles/StandardModel.lean#L215) | 02 · An invariant made from two spinors | [`spinorShift`](../07_Fields_Particles/StandardModel.lean#L227) |
| [Exercise 4 · The charge carried by a raising map](../07_Fields_Particles/StandardModel.lean#L279) | 03 · Noncommuting generators in a doublet | [`weightOfRaising`](../07_Fields_Particles/StandardModel.lean#L291) |
| [Exercise 5 · Remove odd powers](../07_Fields_Particles/StandardModel.lean#L339) | 04 · A continuous family of scalar vacua | [`symmetricResponse`](../07_Fields_Particles/StandardModel.lean#L352) |
| [Exercise 6 · Reconstruct the original fields](../07_Fields_Particles/StandardModel.lean#L405) | 05 · Why one neutral gauge mode stays massless | [`recoverNeutralFields`](../07_Fields_Particles/StandardModel.lean#L418) |
| [Exercise 7 · Where does the common part go?](../07_Fields_Particles/StandardModel.lean#L468) | 06 · Flavor mixing and cancellation between intermediate states | [`mixedTrace`](../07_Fields_Particles/StandardModel.lean#L481) |
| [Exercise 8 · Find the null directions](../07_Fields_Particles/StandardModel.lean#L546) | 07 · Boosts mix translation generators | [`boostDirections`](../07_Fields_Particles/StandardModel.lean#L559) |
| [Exercise 9 · Explain the equal energies](../07_Fields_Particles/StandardModel.lean#L606) | 08 · A length scale from competing energies | [`equalEnergyRadii`](../07_Fields_Particles/StandardModel.lean#L619) |
| [Exercise 10 · Fit the singlets to the doublet](../07_Fields_Particles/StandardModel.lean#L654) | 09 · Workshop on allowed interactions | [`singletHypercharges`](../07_Fields_Particles/StandardModel.lean#L672) |
| [Exercise 11 · Restore a right-handed neutrino](../07_Fields_Particles/StandardModel.lean#L678) | 09 · Workshop on allowed interactions | [`completeGeneration`](../07_Fields_Particles/StandardModel.lean#L695) |
| [Exercise 12 · Find the undetermined direction](../07_Fields_Particles/StandardModel.lean#L702) | 09 · Workshop on allowed interactions | [`shiftedGeneration`](../07_Fields_Particles/StandardModel.lean#L718) |

## Writing a Physics Thesis

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. The cost of rounding early](../08_Final_Project/Thesis.lean#L94) | 01 · Writing a physics thesis with traceable numbers | [`roundingOrder`](../08_Final_Project/Thesis.lean#L115) |
| [Exercise 2. Compare against a bounded prediction](../08_Final_Project/Thesis.lean#L121) | 01 · Writing a physics thesis with traceable numbers | [`overlap`](../08_Final_Project/Thesis.lean#L143), [`contact`](../08_Final_Project/Thesis.lean#L153) |
| [Exercise 3 · Rewrite an ambiguous improvement](../08_Final_Project/Thesis.lean#L236) | 02 · Turn a research question into a comparison | [`tradeoff`](../08_Final_Project/Thesis.lean#L250) |
| [Exercise 4 · Check a momentum axis](../08_Final_Project/Thesis.lean#L309) | 03 · Units that survive a change of convention | [`momentumLabel`](../08_Final_Project/Thesis.lean#L323) |
| [Exercise 5 · Identify a sign error](../08_Final_Project/Thesis.lean#L373) | 04 · Explain a background subtraction in full | [`correctedSign`](../08_Final_Project/Thesis.lean#L388) |
| [Exercise 6 · Merge two bins](../08_Final_Project/Thesis.lean#L438) | 05 · A figure caption that defines the vertical axis | [`mergedArea`](../08_Final_Project/Thesis.lean#L450) |
| [Exercise 7 · Reverse the order](../08_Final_Project/Thesis.lean#L502) | 06 · A selection table that readers can audit | [`reorderChecks`](../08_Final_Project/Thesis.lean#L515), [`reversedTable`](../08_Final_Project/Thesis.lean#L517) |
| [Exercise 8 · Find the missing record](../08_Final_Project/Thesis.lean#L579) | 07 · Trace a claim to data, code and credit | [`missingSource`](../08_Final_Project/Thesis.lean#L593) |
| [Exercise 9 · Give a logarithm a physical meaning](../08_Final_Project/Thesis.lean#L634) | 08 · Workshop on claims a reader can test | [`logInput`](../08_Final_Project/Thesis.lean#L651) |
| [Exercise 10 · Identify the calibration actually used](../08_Final_Project/Thesis.lean#L659) | 08 · Workshop on claims a reader can test | [`calibrationLine`](../08_Final_Project/Thesis.lean#L677) |
| [Exercise 11 · Separate shared and independent shifts](../08_Final_Project/Thesis.lean#L683) | 08 · Workshop on claims a reader can test | [`commonOffset`](../08_Final_Project/Thesis.lean#L700) |
| [Exercise 12 · Resolve a reversal in the summary table](../08_Final_Project/Thesis.lean#L706) | 08 · Workshop on claims a reader can test | [`mixtureReversal`](../08_Final_Project/Thesis.lean#L724) |
| [Exercise 13 · Limit a causal conclusion](../08_Final_Project/Thesis.lean#L732) | 08 · Workshop on claims a reader can test | [`isolateFilter`](../08_Final_Project/Thesis.lean#L751) |

## LaTeX for Physics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Add frames without overflowing](../08_Final_Project/Typesetting.lean#L125) | 01 · Typesetting a measurement in LaTeX | [`framedBudget`](../08_Final_Project/Typesetting.lean#L142), [`nextWidth`](../08_Final_Project/Typesetting.lean#L147) |
| [Exercise 2. Reserve room for a caption](../08_Final_Project/Typesetting.lean#L150) | 01 · Typesetting a measurement in LaTeX | [`captionLimit`](../08_Final_Project/Typesetting.lean#L167), [`extraSpace`](../08_Final_Project/Typesetting.lean#L172) |
| [Exercise 3 · Insert a calibration section](../08_Final_Project/Typesetting.lean#L269) | 02 · Build a document from its logical outline | [`insertedSection`](../08_Final_Project/Typesetting.lean#L281) |
| [Exercise 4 · Detect a transcription error](../08_Final_Project/Typesetting.lean#L342) | 03 · Break a derivation at its mathematical joints | [`commonShift`](../08_Final_Project/Typesetting.lean#L356), [`mistranscribed`](../08_Final_Project/Typesetting.lean#L359) |
| [Exercise 5 · Add a column for rejected pulses](../08_Final_Project/Typesetting.lean#L425) | 04 · Set a table with grouped headings | [`expandedRows`](../08_Final_Project/Typesetting.lean#L439) |
| [Exercise 6 · Reuse the lemma](../08_Final_Project/Typesetting.lean#L504) | 05 · Publish a theorem and its proof together | [`fourOdds`](../08_Final_Project/Typesetting.lean#L518) |
| [Exercise 7 · Rescale the printed diagram](../08_Final_Project/Typesetting.lean#L581) | 06 · Draw a calibration diagram from coordinates | [`drawingScale`](../08_Final_Project/Typesetting.lean#L594) |
| [Exercise 8 · Change the time unit](../08_Final_Project/Typesetting.lean#L656) | 07 · Reuse a notation command across a report | [`nanoScale`](../08_Final_Project/Typesetting.lean#L669), [`gateExample`](../08_Final_Project/Typesetting.lean#L673) |
| [Exercise 9 · Protect the first page link](../08_Final_Project/Typesetting.lean#L713) | 08 · Workshop on page geometry and PDF navigation | [`pageIdentity`](../08_Final_Project/Typesetting.lean#L741) |
| [Exercise 10 · Preserve an equation in a bookmark](../08_Final_Project/Typesetting.lean#L747) | 08 · Workshop on page geometry and PDF navigation | [`bookmarkGrouping`](../08_Final_Project/Typesetting.lean#L769) |
| [Exercise 11 · Divide a line with adjustable spaces](../08_Final_Project/Typesetting.lean#L775) | 08 · Workshop on page geometry and PDF navigation | [`flexibleSpaces`](../08_Final_Project/Typesetting.lean#L797) |
| [Exercise 12 · Center a label on the baseline](../08_Final_Project/Typesetting.lean#L802) | 08 · Workshop on page geometry and PDF navigation | [`centeredInk`](../08_Final_Project/Typesetting.lean#L824) |
| [Exercise 13 · Draw an arch with a specified peak](../08_Final_Project/Typesetting.lean#L830) | 08 · Workshop on page geometry and PDF navigation | [`archPeak`](../08_Final_Project/Typesetting.lean#L854) |
