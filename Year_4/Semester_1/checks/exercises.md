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

## Electrodynamics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 · A reversed reading](../01_Electrodynamics/Electrodynamics.lean#L98) | 01 · Where did the charge go? | [`reversed_reading`](../01_Electrodynamics/Electrodynamics.lean#L110) |
| [Exercise 2 · Diagnose a synchronization error](../01_Electrodynamics/Electrodynamics.lean#L117) | 01 · Where did the charge go? | [`residual`](../01_Electrodynamics/Electrodynamics.lean#L131), [`hidden_redistribution`](../01_Electrodynamics/Electrodynamics.lean#L147) |
| [Exercise 3 · Find the quiet point](../01_Electrodynamics/Electrodynamics.lean#L214) | 02 · Force, superposition and the field of two charges | [`locate_null`](../01_Electrodynamics/Electrodynamics.lean#L226) |
| [Exercise 4 · A leaky gap](../01_Electrodynamics/Electrodynamics.lean#L272) | 03 · Flux, sources and the displacement current | [`leaky_gap`](../01_Electrodynamics/Electrodynamics.lean#L284) |
| [Exercise 5 · Remove one potential](../01_Electrodynamics/Electrodynamics.lean#L326) | 04 · Potentials and a gauge change on a grid | [`scalar_only`](../01_Electrodynamics/Electrodynamics.lean#L338) |
| [Exercise 6 · Eliminate aligned sources](../01_Electrodynamics/Electrodynamics.lean#L390) | 05 · Duality of Maxwell's equations | [`remove_magnetic`](../01_Electrodynamics/Electrodynamics.lean#L406) |
| [Exercise 7 · Infer the weaker beam](../01_Electrodynamics/Electrodynamics.lean#L445) | 06 · Plane waves and energy flow | [`resolve_beams`](../01_Electrodynamics/Electrodynamics.lean#L456) |
| [Exercise 8 · Check a time integrator](../01_Electrodynamics/Electrodynamics.lean#L491) | 07 · A moving charge and the work of the magnetic field | [`magnetic_steps`](../01_Electrodynamics/Electrodynamics.lean#L505) |
| [Exercise 9 · Two viewing directions](../01_Electrodynamics/Electrodynamics.lean#L551) | 08 · Radiation from a short dipole | [`dipole_view`](../01_Electrodynamics/Electrodynamics.lean#L563) |
| [Exercise 10 · Perform the Legendre transform](../01_Electrodynamics/Electrodynamics.lean#L586) | 09 · Workshop · Which momentum does the field change? | [`legendre`](../01_Electrodynamics/Electrodynamics.lean#L595) |
| [Exercise 11 · Recover the time equation](../01_Electrodynamics/Electrodynamics.lean#L599) | 09 · Workshop · Which momentum does the field change? | [`timeComponent`](../01_Electrodynamics/Electrodynamics.lean#L608), [`hamiltonCancellation`](../01_Electrodynamics/Electrodynamics.lean#L611) |
| [Exercise 12 · Derive the spatial force](../01_Electrodynamics/Electrodynamics.lean#L615) | 09 · Workshop · Which momentum does the field change? | [`forceX`](../01_Electrodynamics/Electrodynamics.lean#L624) |
| [Exercise 13 · Test a change of gauge](../01_Electrodynamics/Electrodynamics.lean#L629) | 09 · Workshop · Which momentum does the field change? | [`gauge`](../01_Electrodynamics/Electrodynamics.lean#L638) |

## Atomic Spectroscopy

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Find an instrument offset](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L91) | 01 · Reconstructing atomic levels from spectral lines | [`recoverOffset`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L104) |
| [Exercise 2. Identify a blind spot](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L110) | 01 · Reconstructing atomic levels from spectral lines | [`gainInvisible`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L123) |
| [Exercise 3 · Audit the d-subshell inventory](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L183) | 02 · Counting an open subshell | [`dInventory`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L198) |
| [Exercise 4 · Locate the unsplit energy](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L242) | 03 · Spin and orbital coupling in a doublet | [`doubletCenter`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L255) |
| [Exercise 5 · Diagnose unequal level factors](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L300) | 04 · Reading a magnetic triplet | [`samePolarization`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L315) |
| [Exercise 6 · Infer a branching fraction](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L366) | 05 · Decay branches and measured power | [`equalPowerFraction`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L379) |
| [Exercise 7 · Expose a correlated error](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L431) | 06 · Decomposing the width of a line | [`correlatedWidths`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L445) |
| [Exercise 8 · Estimate the effect of a wrong line position](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L490) | 07 · Locating the limit of a spectral series | [`seriesSensitivity`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L505) |
| [Exercise 9 · Compare two decay branches](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L555) | 08 · How a hydrogenic lifetime changes with charge | [`ionicLifetime`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L569) |
| [Exercise 10 · Recover the composition of two levels](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L604) | 09 · Workshop · Extracting atomic data from indirect measurements | [`complementaryFactors`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L621) |
| [Exercise 11 · Remove a dark count](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L627) | 09 · Workshop · Extracting atomic data from indirect measurements | [`darkCorrection`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L645) |
| [Exercise 12 · Separate thermal and instrumental widths](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L654) | 09 · Workshop · Extracting atomic data from indirect measurements | [`thermalFit`](../02_Atomic_Molecular_Physics/Spectroscopy.lean#L673) |

## Electronic Structure and Density Functionals

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Change the energy reference](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L105) | 01 · How a potential changes the ground-state density | [`referenceCancels`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L119) |
| [Exercise 2. Test strict decrease](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L126) | 01 · How a potential changes the ground-state density | [`saturation`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L139) |
| [Exercise 3 · Check a local density](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L194) | 02 · What orbital rotations preserve | [`occupiedDensity`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L207) |
| [Exercise 4 · Restrict the occupation spectrum](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L248) | 03 · Occupation numbers of a determinant | [`occupationSpectrum`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L261) |
| [Exercise 5 · Remove an electron without relaxing the others](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L306) | 04 · Pair counting in Hartree–Fock energy | [`frozenRemoval`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L320) |
| [Exercise 6 · Locate the maximum](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L363) | 05 · Moving the center of a Gaussian product | [`gaussianCenter`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L376) |
| [Exercise 7 · Exchange density without changing the total](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L426) | 06 · The field generated by a discrete charge density | [`densityTransfer`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L439) |
| [Exercise 8 · Count the occupied electrons](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L492) | 07 · Density matrices in an overlapping basis | [`metricTrace`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L505) |
| [Exercise 9 · Constrain a correlation correction](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L550) | 08 · Where the missing electron goes | [`holeSumRules`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L566) |
| [Exercise 10 · Find a global constrained minimum](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L598) | 09 · Workshop · Constraints, basis sets and molecular dissociation | [`nearestPoint`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L614) |
| [Exercise 11 · Reconstruct the coefficients](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L631) | 09 · Workshop · Constraints, basis sets and molecular dissociation | [`inverseOverlap`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L646) |
| [Exercise 12 · Dissociate a two-electron molecule](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L656) | 09 · Workshop · Constraints, basis sets and molecular dissociation | [`neutralCombination`](../02_Atomic_Molecular_Physics/ElectronicStructure.lean#L673) |

## Molecular Quantum Mechanics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Find the upper endpoint](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L101) | 01 · Bonding with overlapping orbitals | [`antibondingBound`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L113) |
| [Exercise 2. Extract the splitting](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L122) | 01 · Bonding with overlapping orbitals | [`splitting`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L135) |
| [Exercise 3 · Test a proposed measured value](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L193) | 02 · When quantum operators fail to commute | [`squaredEnergy`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L208) |
| [Exercise 4 · Find the missing center](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L255) | 03 · Vibrational and rotational fingerprints | [`branchMean`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L269) |
| [Exercise 5 · Estimate a contamination bound](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L319) | 04 · Energy error in a variational calculation | [`contamination`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L331) |
| [Exercise 6 · Measure the approximation error](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L381) | 05 · Energy shifts from a weak interaction | [`mixingRemainder`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L393) |
| [Exercise 7 · Detect an accidental double count](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L446) | 06 · Which energy surface moves the nuclei? | [`doubleCount`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L459) |
| [Exercise 8 · Test the virial ratio at the optimum](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L513) | 07 · Optimizing a Gaussian for a hydrogenic ion | [`gaussianVirial`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L526) |
| [Exercise 9 · Convert expansion coefficients](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L573) | 08 · Antisymmetry and determinant normalization | [`pairInventory`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L590) |
| [Exercise 10 · Orthogonalize within a degenerate level](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L626) | 09 · Workshop · Three kinds of cancellation in molecular models | [`degeneratePartner`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L642) |
| [Exercise 11 · Resolve coincident box transitions](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L648) | 09 · Workshop · Three kinds of cancellation in molecular models | [`sameBoxGap`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L664) |
| [Exercise 12 · Test a numerical perturbation calculation](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L682) | 09 · Workshop · Three kinds of cancellation in molecular models | [`pairedCubic`](../02_Atomic_Molecular_Physics/QuantumChemistry.lean#L703) |

## Nuclear Models and Symmetries

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 — Identify an orbital](../03_Nuclear_Particle_Physics/NuclearModels.lean#L112) | 01 · Why a spin–orbit doublet keeps its center | [`identifyOrbital`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L123) |
| [Exercise 2 — Recover the splitting](../03_Nuclear_Particle_Physics/NuclearModels.lean#L130) | 01 · Why a spin–orbit doublet keeps its center | [`signedSplitting`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L144) |
| [Exercise 3 · Scale the distribution](../03_Nuclear_Particle_Physics/NuclearModels.lean#L207) | 02 · A radius measured by a slope | [`doubledBall`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L219) |
| [Exercise 4 · Extract a vector component](../03_Nuclear_Particle_Physics/NuclearModels.lean#L265) | 03 · Traces that read out spacetime components | [`gammaReadout`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L278) |
| [Exercise 5 · Locate the critical dimension](../03_Nuclear_Particle_Physics/NuclearModels.lean#L323) | 04 · Power counting across spacetime dimensions | [`quarticWeight`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L336) |
| [Exercise 6 · Find the obstruction](../03_Nuclear_Particle_Physics/NuclearModels.lean#L383) | 05 · What breaks a two-flavor symmetry | [`flavorRotation`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L396) |
| [Exercise 7 · Does current conservation suffice?](../03_Nuclear_Particle_Physics/NuclearModels.lean#L446) | 06 · Conserved currents and local phase changes | [`quadraticObstruction`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L462) |
| [Exercise 8 · Measure the spread](../03_Nuclear_Particle_Physics/NuclearModels.lean#L508) | 07 · The mean energy of a filled Fermi sphere | [`fermiVariance`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L522) |
| [Exercise 9 · Introduce a sextic scalar interaction](../03_Nuclear_Particle_Physics/NuclearModels.lean#L571) | 08 · Competing interactions at a critical dimension | [`higherWeights`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L586) |
| [Exercise 10 · A vector state and two neutral pions](../03_Nuclear_Particle_Physics/NuclearModels.lean#L617) | 09 · Workshop on identical particles and isospin | [`identicalNeutralPair`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L634) |
| [Exercise 11 · Which nucleon channels must agree?](../03_Nuclear_Particle_Physics/NuclearModels.lean#L639) | 09 · Workshop on identical particles and isospin | [`mixedIsospin`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L658), [`unlikeWitness`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L663) |
| [Exercise 12 · Predict the two-pion charge fractions](../03_Nuclear_Particle_Physics/NuclearModels.lean#L667) | 09 · Workshop on identical particles and isospin | [`pionFractions`](../03_Nuclear_Particle_Physics/NuclearModels.lean#L686) |

## Quantum Methods for Nuclear Physics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 — Reverse a relative sign](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L99) | 01 · Measuring a two-state quantum system | [`relativeSign`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L113) |
| [Exercise 2 — A definite vertical outcome](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L120) | 01 · Measuring a two-state quantum system | [`transverseBalance`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L132) |
| [Exercise 3 · Transport the displacement](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L193) | 02 · Why the order of operations matters | [`rotatedShift`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L205) |
| [Exercise 4 · Resolve an apparent paradox](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L251) | 03 · The widening gaps of a particle in a box | [`relativeGapBound`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L266) |
| [Exercise 5 · Test a proposed bound](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L313) | 04 · What an angular momentum average can tell us | [`momentWitness`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L327) |
| [Exercise 6 · Undo a pulse](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L375) | 05 · Reversible evolution of a pair of levels | [`undoPulse`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L389) |
| [Exercise 7 · Equal diagonal energies](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L436) | 06 · Coupling and the separation of spectral lines | [`resonantPair`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L449) |
| [Exercise 8 · Change the operator](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L509) | 07 · Eigenfunctions depend on the domain | [`dilationTwo`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L522) |
| [Exercise 9 · Find a second invariant](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L574) | 08 · The Heisenberg equation in a two-level system | [`drivenEnergy`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L586) |
| [Exercise 10 · A real matrix on the witness stand](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L615) | 09 · Workshop on spectra and probability | [`adjointTest`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L633) |
| [Exercise 11 · Find a particle in half a box](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L640) | 09 · Workshop on spectra and probability | [`reflectedWeights`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L659) |
| [Exercise 12 · Which magnetic states reach the uncertainty bound?](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L665) | 09 · Workshop on spectra and probability | [`uncertaintyEquality`](../03_Nuclear_Particle_Physics/AppliedPhysics.lean#L683) |

## Fluid Physics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 · Find the full loss](../04_Fluid_Physics/FluidPhysics.lean#L97) | 01 · What does a discrete fluid solver do to a sharp front? | [`ring_loss`](../04_Fluid_Physics/FluidPhysics.lean#L109) |
| [Exercise 2 · Violating the time-step restriction](../04_Fluid_Physics/FluidPhysics.lean#L116) | 01 · What does a discrete fluid solver do to a sharp front? | [`overshoot`](../04_Fluid_Physics/FluidPhysics.lean#L128) |
| [Exercise 3 · Reconstruct the field](../04_Fluid_Physics/FluidPhysics.lean#L180) | 02 · Particles, fields and the material derivative | [`two_probes`](../04_Fluid_Physics/FluidPhysics.lean#L192) |
| [Exercise 4 · Compare normal and tangential transport](../04_Fluid_Physics/FluidPhysics.lean#L236) | 03 · The conservative form of momentum | [`face_components`](../04_Fluid_Physics/FluidPhysics.lean#L248) |
| [Exercise 5 · A hidden energy source](../04_Fluid_Physics/FluidPhysics.lean#L292) | 04 · Energy flow and the pressure term | [`missing_work`](../04_Fluid_Physics/FluidPhysics.lean#L303) |
| [Exercise 6 · Recover the slope](../04_Fluid_Physics/FluidPhysics.lean#L349) | 05 · Following a steepening wave | [`ramp_clock`](../04_Fluid_Physics/FluidPhysics.lean#L361) |
| [Exercise 7 · A loop carried by the fluid](../04_Fluid_Physics/FluidPhysics.lean#L397) | 06 · Vorticity, stretching and circulation | [`endpoints`](../04_Fluid_Physics/FluidPhysics.lean#L423), [`closed_loop`](../04_Fluid_Physics/FluidPhysics.lean#L431) |
| [Exercise 8 · Does a change of frame affect the loss?](../04_Fluid_Physics/FluidPhysics.lean#L482) | 07 · Viscosity as a loss of kinetic energy | [`frame_change`](../04_Fluid_Physics/FluidPhysics.lean#L495) |
| [Exercise 9 · Test a proposed blow-up argument](../04_Fluid_Physics/FluidPhysics.lean#L547) | 08 · A priori bounds and what they control | [`pair_bound`](../04_Fluid_Physics/FluidPhysics.lean#L572), [`late_readings`](../04_Fluid_Physics/FluidPhysics.lean#L580) |
| [Exercise 10 · Compare two measures of smoothness](../04_Fluid_Physics/FluidPhysics.lean#L605) | 09 · Workshop · From local control to a global bound | [`secondOrder`](../04_Fluid_Physics/FluidPhysics.lean#L615) |
| [Exercise 11 · Find the best volume constant](../04_Fluid_Physics/FluidPhysics.lean#L622) | 09 · Workshop · From local control to a global bound | [`twoCells`](../04_Fluid_Physics/FluidPhysics.lean#L631) |
| [Exercise 12 · Two solutions with one initial condition](../04_Fluid_Physics/FluidPhysics.lean#L637) | 09 · Workshop · From local control to a global bound | [`noGrowth`](../04_Fluid_Physics/FluidPhysics.lean#L646) |
| [Exercise 13 · Entropy per particle](../04_Fluid_Physics/FluidPhysics.lean#L658) | 09 · Workshop · From local control to a global bound | [`entropy`](../04_Fluid_Physics/FluidPhysics.lean#L667) |

## Solid State Physics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Eliminate uniform motion](../05_Solid_State_Physics/SolidState.lean#L98) | 01 · Normal modes of a four-site crystal | [`zeroMean`](../05_Solid_State_Physics/SolidState.lean#L110) |
| [Exercise 2. Resolve an arbitrary displacement](../05_Solid_State_Physics/SolidState.lean#L119) | 01 · Normal modes of a four-site crystal | [`resolvePattern`](../05_Solid_State_Physics/SolidState.lean#L134) |
| [Exercise 3 · Recover the reciprocal cell area](../05_Solid_State_Physics/SolidState.lean#L184) | 02 · A reciprocal lattice for an oblique crystal | [`dualArea`](../05_Solid_State_Physics/SolidState.lean#L196) |
| [Exercise 4 · Suppress a geometrically allowed reflection](../05_Solid_State_Physics/SolidState.lean#L245) | 03 · Which reciprocal points scatter elastically? | [`extinction`](../05_Solid_State_Physics/SolidState.lean#L259) |
| [Exercise 5 · Close a two-site periodic chain](../05_Solid_State_Physics/SolidState.lean#L303) | 04 · A transfer matrix for a mass defect | [`periodicPair`](../05_Solid_State_Physics/SolidState.lean#L316) |
| [Exercise 6 · Restore a constant energy shift](../05_Solid_State_Physics/SolidState.lean#L367) | 05 · Heat capacity from a truncated phonon ladder | [`energyReference`](../05_Solid_State_Physics/SolidState.lean#L379) |
| [Exercise 7 · Infer double occupation from the gap](../05_Solid_State_Physics/SolidState.lean#L421) | 06 · Charging energy and a spin gap | [`doubleOccupation`](../05_Solid_State_Physics/SolidState.lean#L433) |
| [Exercise 8 · Keep the springs equal](../05_Solid_State_Physics/SolidState.lean#L480) | 07 · The gap in a diatomic lattice | [`equalSprings`](../05_Solid_State_Physics/SolidState.lean#L496), [`massRatio`](../05_Solid_State_Physics/SolidState.lean#L499) |
| [Exercise 9 · Find the floppy motion](../05_Solid_State_Physics/SolidState.lean#L555) | 08 · Shear stiffness in a square lattice | [`axialBranches`](../05_Solid_State_Physics/SolidState.lean#L572) |
| [Exercise 10 · Identify the reciprocal lattice](../05_Solid_State_Physics/SolidState.lean#L605) | 09 · Workshop · Integer coordinates and magnetic phases in a lattice | [`reciprocalParity`](../05_Solid_State_Physics/SolidState.lean#L622) |
| [Exercise 11 · Change a tetragonal cell](../05_Solid_State_Physics/SolidState.lean#L629) | 09 · Workshop · Integer coordinates and magnetic phases in a lattice | [`tetragonalSites`](../05_Solid_State_Physics/SolidState.lean#L647) |
| [Exercise 12 · Remove three bond phases](../05_Solid_State_Physics/SolidState.lean#L657) | 09 · Workshop · Integer coordinates and magnetic phases in a lattice | [`loopGauge`](../05_Solid_State_Physics/SolidState.lean#L673) |

## Quantum Mechanics

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Undo the experiment](../06_Quantum_Mechanics/QuantumMechanics.lean#L101) | 01 · Interference in a two-path experiment | [`inverseMixer`](../06_Quantum_Mechanics/QuantumMechanics.lean#L114) |
| [Exercise 2. Randomize the sign](../06_Quantum_Mechanics/QuantumMechanics.lean#L123) | 01 · Interference in a two-path experiment | [`randomSign`](../06_Quantum_Mechanics/QuantumMechanics.lean#L135) |
| [Exercise 3 · Reverse the process](../06_Quantum_Mechanics/QuantumMechanics.lean#L185) | 02 · The photon takes less than the level spacing | [`absorptionExcess`](../06_Quantum_Mechanics/QuantumMechanics.lean#L198) |
| [Exercise 4 · Infer an imbalance](../06_Quantum_Mechanics/QuantumMechanics.lean#L244) | 03 · A momentum packet with mirror symmetry | [`packetBias`](../06_Quantum_Mechanics/QuantumMechanics.lean#L257) |
| [Exercise 5 · Reverse the incidence](../06_Quantum_Mechanics/QuantumMechanics.lean#L303) | 04 · Current across a potential step | [`stepReversal`](../06_Quantum_Mechanics/QuantumMechanics.lean#L315) |
| [Exercise 6 · Account for a population transfer](../06_Quantum_Mechanics/QuantumMechanics.lean#L364) | 05 · A trace is independent of the starting factor | [`oppositeRates`](../06_Quantum_Mechanics/QuantumMechanics.lean#L378) |
| [Exercise 7 · Bound the response to a differential bias](../06_Quantum_Mechanics/QuantumMechanics.lean#L428) | 06 · How an eigenvalue responds to a control | [`biasBounds`](../06_Quantum_Mechanics/QuantumMechanics.lean#L440) |
| [Exercise 8 · Measure a localized state](../06_Quantum_Mechanics/QuantumMechanics.lean#L496) | 07 · A particle hopping around a triangle | [`localizedEnergy`](../06_Quantum_Mechanics/QuantumMechanics.lean#L510) |
| [Exercise 9 · Change the mass without changing a line spacing](../06_Quantum_Mechanics/QuantumMechanics.lean#L555) | 08 · A logarithmic trap and mass-independent spacings | [`massRescaling`](../06_Quantum_Mechanics/QuantumMechanics.lean#L573) |
| [Exercise 10 · Recover two spectral moments](../06_Quantum_Mechanics/QuantumMechanics.lean#L608) | 09 · Workshop · Invariants and splittings of small quantum systems | [`twoMoments`](../06_Quantum_Mechanics/QuantumMechanics.lean#L624) |
| [Exercise 11 · Transport a commutator in time](../06_Quantum_Mechanics/QuantumMechanics.lean#L631) | 09 · Workshop · Invariants and splittings of small quantum systems | [`evolveBracket`](../06_Quantum_Mechanics/QuantumMechanics.lean#L647) |
| [Exercise 12 · Split a planar rotor doublet](../06_Quantum_Mechanics/QuantumMechanics.lean#L656) | 09 · Workshop · Invariants and splittings of small quantum systems | [`rotorModes`](../06_Quantum_Mechanics/QuantumMechanics.lean#L677) |

## Managing a Physics Project

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1. Buy one improvement](../07_Projects/Projects.lean#L95) | 01 · Project management for a detector run | [`chooseJig`](../07_Projects/Projects.lean#L109) |
| [Exercise 2. A shared technician](../07_Projects/Projects.lean#L114) | 01 · Project management for a detector run | [`resourcePenalty`](../07_Projects/Projects.lean#L131), [`technicianExample`](../07_Projects/Projects.lean#L137), [`revisedPlan`](../07_Projects/Projects.lean#L152) |
| [Exercise 3 · A request at the last meeting](../07_Projects/Projects.lean#L214) | 02 · A scope statement that can settle a dispute | [`unapprovedRequest`](../07_Projects/Projects.lean#L226) |
| [Exercise 4 · Budget for review](../07_Projects/Projects.lean#L277) | 03 · Communication across a growing team | [`meetingBudget`](../07_Projects/Projects.lean#L290) |
| [Exercise 5 · Forecast a one-time repair](../07_Projects/Projects.lean#L341) | 04 · Reading an earned value report | [`singleRepair`](../07_Projects/Projects.lean#L358), [`midterm`](../07_Projects/Projects.lean#L363) |
| [Exercise 6 · Can this gauge ever approve a part?](../07_Projects/Projects.lean#L418) | 05 · Guard bands for incoming inspection | [`gaugeRequirement`](../07_Projects/Projects.lean#L430), [`excessiveError`](../07_Projects/Projects.lean#L435) |
| [Exercise 7 · Find the decision boundary](../07_Projects/Projects.lean#L488) | 06 · Deciding when to mitigate a risk | [`shelterThreshold`](../07_Projects/Projects.lean#L499), [`thresholdCases`](../07_Projects/Projects.lean#L503) |
| [Exercise 8 · Compare bids and a spending cap](../07_Projects/Projects.lean#L551) | 07 · Buying a prototype under uncertain scope | [`bidLimits`](../07_Projects/Projects.lean#L564) |
| [Exercise 9 · Catch a duplicate sign-off](../07_Projects/Projects.lean#L616) | 08 · Closing a project with evidence | [`invalidLedger`](../07_Projects/Projects.lean#L629) |
| [Exercise 10 · Route a decision before signing](../07_Projects/Projects.lean#L663) | 09 · Workshop on commitments, calendars and cash | [`routeChange`](../07_Projects/Projects.lean#L682) |
| [Exercise 11 · Schedule a shared finish](../07_Projects/Projects.lean#L688) | 09 · Workshop on commitments, calendars and cash | [`sharedFinish`](../07_Projects/Projects.lean#L704) |
| [Exercise 12 · Audit a progress claim](../07_Projects/Projects.lean#L714) | 09 · Workshop on commitments, calendars and cash | [`progressWeights`](../07_Projects/Projects.lean#L730) |
| [Exercise 13 · Separate setup from production](../07_Projects/Projects.lean#L736) | 09 · Workshop on commitments, calendars and cash | [`quoteRun`](../07_Projects/Projects.lean#L752) |
| [Exercise 14 · Reconcile transfers with invoices](../07_Projects/Projects.lean#L759) | 09 · Workshop on commitments, calendars and cash | [`reserveNeeded`](../07_Projects/Projects.lean#L780) |

## Spacetime and Gravitation

| Exercise | Chapter | Lean results |
| --- | --- | --- |
| [Exercise 1 — Follow two light rays](../08_General_Relativity/Relativity.lean#L108) | 01 · What two local observers agree on | [`nullScales`](../08_General_Relativity/Relativity.lean#L121) |
| [Exercise 2 — Compose two local boosts](../08_General_Relativity/Relativity.lean#L129) | 01 · What two local observers agree on | [`boostComposition`](../08_General_Relativity/Relativity.lean#L144) |
| [Exercise 3 · Try the same operation on vectors](../08_General_Relativity/Relativity.lean#L206) | 02 · Vectors move forward and covectors pull back | [`lostDirection`](../08_General_Relativity/Relativity.lean#L219) |
| [Exercise 4 · Infer the connection from free motion](../08_General_Relativity/Relativity.lean#L264) | 03 · Coordinate acceleration and the connection | [`universalSpeed`](../08_General_Relativity/Relativity.lean#L278) |
| [Exercise 5 · Can zero scalar curvature hide a source?](../08_General_Relativity/Relativity.lean#L323) | 04 · Reversing the trace in Einstein's equation | [`tracelessExample`](../08_General_Relativity/Relativity.lean#L337) |
| [Exercise 6 · Calibrate a rational direction](../08_General_Relativity/Relativity.lean#L387) | 05 · Reading the two polarizations of a weak wave | [`recoverCross`](../08_General_Relativity/Relativity.lean#L399) |
| [Exercise 7 · Reverse the comparison](../08_General_Relativity/Relativity.lean#L448) | 06 · Comparing static clocks at different radii | [`reciprocalClocks`](../08_General_Relativity/Relativity.lean#L463) |
| [Exercise 8 · Compare successive epochs](../08_General_Relativity/Relativity.lean#L511) | 07 · Expansion and the dilution of radiation | [`radiationEpochs`](../08_General_Relativity/Relativity.lean#L523) |
| [Exercise 9 · Change the potential](../08_General_Relativity/Relativity.lean#L580) | 08 · Why a potential satisfies the homogeneous field equations | [`unchangedField`](../08_General_Relativity/Relativity.lean#L593) |
| [Exercise 10 · Find the stationary limit](../08_General_Relativity/Relativity.lean#L649) | 09 · The tilt of a rotating light cone | [`stationaryBoundary`](../08_General_Relativity/Relativity.lean#L662), [`boundaryRates`](../08_General_Relativity/Relativity.lean#L669) |
| [Exercise 11 · Count two-form components in any dimension](../08_General_Relativity/Relativity.lean#L700) | 10 · Workshop on independent components and curved motion | [`countTwoForms`](../08_General_Relativity/Relativity.lean#L720), [`sixComponents`](../08_General_Relativity/Relativity.lean#L727) |
| [Exercise 12 · Curvature with constant connection matrices](../08_General_Relativity/Relativity.lean#L730) | 10 · Workshop on independent components and curved motion | [`constantConnection`](../08_General_Relativity/Relativity.lean#L746) |
| [Exercise 13 · A small advance per orbit](../08_General_Relativity/Relativity.lean#L752) | 10 · Workshop on independent components and curved motion | [`precessionRemainder`](../08_General_Relativity/Relativity.lean#L768) |
