# From a measurement to a proof

A clock advances four ticks per second. You look at the display and see **2**. Could a pulse already have arrived at tick 11? To answer, separate three questions. What does the clock record? What does the program compute? What can one infer from the value it returns?

## Read the display backwards

The clock records whole ticks beginning at zero. The display counts groups of four and discards the remainder. At tick 11 there are two groups and three ticks left over. At tick 12 the third group completes.

| Tick | Complete groups | Unused ticks |
|---:|---:|---:|
| 7 | 1 | 3 |
| 8 | 2 | 0 |
| 9 | 2 | 1 |
| 10 | 2 | 2 |
| 11 | 2 | 3 |
| 12 | 3 | 0 |

The display **2** therefore tells us that the tick is one of 8, 9, 10 or 11. The same reasoning works for every display value. If the display reads *s*, the first possible tick is 4*s*. The next display starts at 4(*s* + 1). The last tick with the old reading is one less than that, or 4*s* + 3.

That argument establishes two directions. A tick that gives this reading belongs to the interval. Every tick in the interval gives this reading. An exact description needs both.

## Read the Lean declaration

Open [the first C chapter](03_Programming/Programming/C.lean) and find **displayWindow**.

    theorem displayWindow (t s : Nat) :
        seconds t = s ↔ 4*s ≤ t ∧ t ≤ 4*s + 3 := by
      unfold seconds
      omega

Read from the outside in. The name gives you something to cite. The parentheses introduce two arbitrary natural numbers, so negative ticks are excluded. Function application uses a space. The double arrow means “if and only if”. On the right the symbol ∧ requires both inequalities. The proof starts after **by**.

The first instruction replaces **seconds** by its definition. The remaining arithmetic involves division by a fixed positive integer and linear bounds. **omega** constructs a proof of those bounds. Lean checks that proof against the exact proposition. Change the final 3 to 2 on paper. The tick 11 with display 2 now violates the upper bound, which explains why the smaller interval cannot work.

## Compare proof, program and instrument

The corresponding C function uses unsigned integer division. The [executable example](03_Programming/measurements.c) tests both sides of the boundary. The mathematical model accepts every natural number. A C argument must fit the chosen integer type, and a real counter may wrap. A gap in the recorded ticks can also change the relation to elapsed time. Checking the arithmetic leaves those questions for the instrument designer.

The same distinction matters across the semester. In [calculus](01_Analysis_I/AnalysisI/Differential.lean), an exact affine scale has output *mx* + *b*. Inverting it requires a nonzero gain. Set the gain to zero and two distinct inputs give the same output. The counterexample tells you why the hypothesis belongs in the statement.

## A small dictionary for the remaining chapters

| Notation | Reading | What to check |
|:--|:--|:--|
| ℕ, ℤ, ℝ | natural numbers, integers, real numbers | Which subtractions and divisions have their intended meaning? |
| ∀, ∃, ∃! | for every, there exists, there exists exactly one | Which choices may depend on earlier variables? |
| →, ↔ | implication between propositions, equivalence | How many directions require proof? |
| ∧, ∨, ¬ | both, at least one, negation | Can the conclusion be split into parts or cases? |
| =, ≠, ≤ | equal, unequal, at most | Are the endpoints included? |
| **rfl**, **rw**, **simp** | use definitional equality, rewrite, simplify | Which definition or equality changes the expression? |
| **ring**, **linarith** | normalize polynomial identities, combine linear relations | Which algebraic assumptions or inequalities are available? |
| **decide** | check a decidable proposition by computation | Is this one concrete input or a statement for all inputs? |

## Study a chapter independently

1. Write the question in your own words. List the units and the domain of each input.
2. Cover the proof. Find a small example and a case just outside one hypothesis.
3. Read the argument. Mark where it uses that hypothesis. Compare with the formal statement in the [result index](Verification.md).
4. Attempt the exercise before opening the hint. After checking the solution, explain why another plausible method might fail.
5. Use [the build instructions](README.md#rebuild-and-check) to reproduce the check. If a program accompanies the chapter, run its tests and identify one assumption the tests cannot verify.

The PDF page numbers and chapter numbers are independent. The contents page links to chapters. The verification pages link back to the written results. Each volume has its own scope notes, so it can be read without completing the other subjects first.

## Follow a proof through the C laboratory

Chapter 20 turns raw readings into a distance. The input is a list of one to eight readings, a second apart. Each tick represents one eighth of a metre per second. Imagine receiving the packet **0, 16, 32, 48**. The diagram in the [C volume](03_Programming/C.pdf) shows the corresponding speeds.

| Interval | Speeds in m/s | Sum of the two endpoint speeds | Distance in metres |
|---|---|---:|---:|
| First | 0 and 2 | 2 | 1 |
| Second | 2 and 4 | 6 | 3 |
| Third | 4 and 6 | 10 | 5 |

The report contains 18 half-metres. Dividing once gives 9 metres. Dividing every pair first can lose a half-metre on each odd sum. The counterexample [prematureDivision](03_Programming/Programming/C.lean#L934) uses a rise from 0 to 1 and a fall back to 0. Together the two triangles cover one square unit, but both integer halves are zero.

### What prevents overflow?

1. The program rejects readings above 32767 before it adds 4. The largest shifted value is 32771. The integer quotient by 8 is at most 4096, as in [acceptedReading](03_Programming/Programming/C.lean#L1031).
2. Each adjacent pair contributes at most 8192 half-metres. At most seven pairs contribute. Their total is at most 57344. The proof [pathBound](03_Programming/Programming/C.lean#L976) first handles an arbitrary path length. The result [packetFits](03_Programming/Programming/C.lean#L994) specializes it to a packet.
3. The conversion preserves the number of samples. [acceptedFits](03_Programming/Programming/C.lean#L1040) connects the two bounds. All contributions are nonnegative, so the partial sums stay below the final bound as well.

### What has rounding cost?

Suppose the readings are **4, 4**. Both exact speeds are 0.5 m/s and both round up to 1. In one second the unrounded trapezoid has area 0.5 m. The report gives 1 m. This reaches the largest possible overestimate for one interval.

The raw endpoint sum is in sixteenths of a metre. To compare it with the report in half-metres, multiply the report by eight. The bounds in [roundBounds](03_Programming/Programming/C.lean#L878) allow an excess of four ticks or a deficit of three at each endpoint. That asymmetry comes from sending ties upward. The proof [distanceBudget](03_Programming/Programming/C.lean#L1054) adds the endpoint bounds over all intervals. The two worked packets are checked together by [fieldTrial](03_Programming/Programming/C.lean#L1074).

### Read the failure path

Open [measurements.c](03_Programming/measurements.c) and find the function **report**. Locate the sole write to the caller's output. There are two ways to leave before that write. A length outside 1 through 8 fails immediately. A reading above 32767 fails inside the loop. Even if some earlier readings have been converted, those conversions are in the local array. The tests at the end of **main** use a previously stored answer to check the failure path.

The caller still has work to do. For a valid length, the input must point to that many live, readable elements. A successful call requires writable output storage. The proof about numerical error assumes the sample times and the linear interpolation model. It cannot detect a dropped sample, a miscalibrated sensor or an invalid pointer.
