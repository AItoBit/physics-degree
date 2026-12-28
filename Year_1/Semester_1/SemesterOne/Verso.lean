import Std

/-!
# Reading routes

The numbers in each path are chapters. On a book page, use the links above the text to follow a path.

## Differential Calculus

**Build a derivative** · 1 → 2 → 3 → 4 → 5. Start with a sensor reading, then turn a difference quotient into a reusable rule.

**Reconstruct a motion** · 4 → 7 → 8 → 9 → 12. Pass from instantaneous observations to a bound over a whole interval.

**Design and error** · 2 → 6 → 9 → 10 → 11. Use a tangent to compare an estimate with an attainable optimum.

## Integral Calculus

**From strips to area** · 1 → 2 → 3 → 4. Use signed area to understand the direction of an integral.

**Choose a method** · 3 → 5 → 6 → 7 → 8 → 9. Identify the derivative hidden in a rate before choosing a substitution or a product rule.

**Control the remainder** · 1 → 10 → 11 → 12 → 13. Quantify what is lost by replacing an infinite procedure with a finite computation.

## Real Analysis

**Why limits exist** · 1 → 2 → 3 → 4 → 5. Make a tolerance precise, then use completeness to produce a candidate limit.

**Continuous change** · 3 → 6 → 7 → 8 → 9. Connect control of inputs to roots, derivatives and the recovery of an accumulated quantity.

**Beyond the line** · 3 → 4 → 10 → 11 → 12. Look for a common cutoff and a contraction estimate that works for every starting point.

## Laws of Physics

**From motion to heat** · 1 → 2 → 3 → 5 → 6. Recognize how energy changes form without losing track of signs.

**Build an instrument** · 4 → 7 → 8 → 9 → 10 → 11 → 12. Connect field models and circuit readings to optical measurements.

**Investigate a threshold** · 3 → 13 → 14 → 15 → 16. Use constraints on possible states to interpret modern experiments.

## Mechanics and Waves

**Predict a trajectory** · 1 → 2 → 3 → 4 → 5 → 6. Choose coordinates, record the constraints and solve for a motion.

**Change the system boundary** · 7 → 8 → 9 → 10 → 11 → 12. Compare energy, momentum and torque in different choices of system.

**Read a signal** · 13 → 14 → 15 → 16 → 17. Move from periodic motion through travelling waves to a distance measurement.

## Physical Models

**Calibrate** · 1 → 2 → 3 → 5. Recover a parameter and check which observations remove a bias.

**Account for losses** · 4 → 6 → 7 → 8 → 13. Track what an update, a leak or a connection does to a balance.

**Indirect observation** · 1 → 9 → 10 → 11 → 12. Distinguish the quantity read by an instrument from the quantity inferred.

## Programming in C++

**Trust an expression** · 1 → 2 → 3 → 4. Identify types, possible values and the promise a function makes.

**Follow a state** · 3 → 5 → 6 → 10. Look for the quantity preserved by one step and the quantity that makes progress.

**Process a record** · 4 → 7 → 8 → 9 → 11 → 12. Read structured data safely and combine partial results.

## Programming in Python

**Build a computation** · 1 → 2 → 3 → 4 → 5. Trace names, branch decisions and the creation of new sequences.

**Process a collection** · 5 → 6 → 7 → 8 → 9. Pay attention to how many entries a transformation can return.

**Investigate a program** · 2 → 8 → 10 → 11 → 12 → 13 → 14 → 15 → 16. Use small observations to test a general contract and its limits.

## Programming in C

**Understand a value** · 1 → 2 → 3 → 4 → 5. Follow the path from a source file to a computed measurement.

**Follow the storage** · 6 → 7 → 8 → 9 → 10 → 11 → 12 → 13 → 14. Track how a function sees a value, how long that value lives and which operations are valid.

**Assemble an experiment** · 15 → 16 → 17 → 18 → 19 → 20. Combine partial results and make the assumptions of a numerical experiment explicit.

## General Chemistry

**Count particles** · 1 → 2 → 3 → 4 → 5 → 17. Connect measured mass and charge to a molecular formula.

**Plan a mixture** · 5 → 6 → 7 → 8 → 9 → 18. Separate the limiting supply from concentration and thermal effects.

**Compare states** · 9 → 10 → 11 → 12 → 13 → 14 → 15 → 16. Distinguish a balance between states from a rate of approach to equilibrium.

## Linear Algebra

**Solve and interpret** · 1 → 2 → 3 → 4 → 5. Move from equations to the geometry of their solution sets.

**Audit a transformation** · 4 → 5 → 6 → 7 → 8 → 9. Check which directions survive a map and when it has an inverse.

**Measure and fit** · 3 → 4 → 8 → 10 → 11 → 12 → 13 → 14 → 15. Use coordinates to compare lengths, areas and projection errors.

-/
