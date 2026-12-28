import Std

/-!
**Writing a Physics Thesis**

Turn measurements, uncertainty and evidence into an argument a reader can audit.

**Starting point.** A measured value, its unit, a stated uncertainty and the conditions of measurement belong together. A claim is a sentence whose support a reader can find and assess.

**Route.** Measurements and claims. Then explore evidence and revision.
-/

namespace YearFour.Thesis

/-!
# 01 · Writing a physics thesis with traceable numbers

A thesis table reports a flight time of `12.4 ms`. A figure caption gives
`12.3 ms` for the same run. Can both have come from the same measurement?
Answering this requires a declared convention for rounding, a record of the
raw data and a clear account of what the number measures.

## Build the argument around one question

Consider a transit experiment. The central question is whether the flight
time is compatible with a prediction of `12.5 ms`. A reader should be able
to retrace the reasoning from this question to the final comparison.

* In the introduction, define the measured interval and the prediction.
* In the methods, specify the start and stop signals, time base, latency
  correction and the rule for rejecting incomplete traces.
* In the results, report the corrected value, its unit and the meaning of
  the quoted uncertainty. Give each table row a run identifier.
* In the discussion, compare experiment and prediction using the declared
  uncertainty model. State which further measurements could distinguish
  between plausible explanations.

For the example below the timer stores whole hundredths of a millisecond.
Let `x` be the nonnegative corrected reading in these units. A displayed
integer `q` counts tenths of a millisecond. Round to nearest, assigning a
tie to the larger value. Adding five storage units before division by ten
implements this convention. Natural-number division discards the remainder.
-/

def display (x : Nat) : Nat := (x + 5) / 10

/-!
## What a printed digit implies

**Theorem.** A displayed value `q` is consistent with a stored reading
`x` precisely when `10q ≤ x + 5` and `x ≤ 10q + 4`.

**Proof.** The quotient is `q` precisely when `x + 5` lies between
`10q` and `10q + 9`, inclusive. Subtracting five from the upper bound
gives the claimed form. Leaving the lower bound as an addition also
handles readings close to zero.
-/

theorem roundingCell (x q : Nat) :
    display x = q ↔ 10 * q ≤ x + 5 ∧ x ≤ 10 * q + 4 := by
  unfold display
  omega

/-!
**Lemma.** Two raw readings that receive the same display differ by at
most nine storage units in either direction.

**Proof.** Write the common display as `q`. The larger reading is at
most `10q + 4`, and the smaller plus five is at least `10q`. Combining
these inequalities bounds the separation by nine.
-/

theorem hiddenSpread (x y : Nat) (h : display x = display y) :
    x ≤ y + 9 ∧ y ≤ x + 9 := by
  have hx := (roundingCell x (display y)).mp h
  have hy := (roundingCell y (display y)).mp rfl
  omega

/-!
**Example.** Readings of `12.35 ms` and `12.44 ms` both display as
`12.4 ms`, attaining that bound. At `12.45 ms` the display changes to
`12.5 ms`. The same stored reading cannot yield both printed values in
the opening example under this one convention.
-/

theorem tieCases :
    display 1235 = 124 ∧ display 1244 = 124 ∧ display 1245 = 125 ∧
    1244 - 1235 = 9 := by decide

theorem consistentCopy (x : Nat) :
    ¬ (display x = 124 ∧ display x = 123) := by omega

/-!
## Exercise 1. The cost of rounding early

Two accepted readings are `12.34 ms` and `12.44 ms`. Compare rounding
their mean once with averaging the two displayed readings and rounding
again to tenths.

**Hint.** The second calculation lands exactly on a tie.

**Solution.** The stored mean is `(1234 + 1244) / 2 = 1239`, giving
`12.4 ms`. The individual displays are `12.3 ms` and `12.4 ms`. Their
mean is `12.35 ms`, which also gives `12.4 ms`. Agreement here can be
misleading. Repeat with `12.25 ms` and `12.35 ms`. Their mean is
`12.30 ms`, while averaging their displays gives `12.35 ms` and hence
`12.4 ms`. Keep the stored precision until the last step. For both pairs
the raw sum is even, so the integer mean used below is exact.
-/

def meanThenRound (x y : Nat) : Nat := display ((x + y) / 2)

def roundThenMean (x y : Nat) : Nat := display (5 * (display x + display y))

theorem roundingOrder :
    meanThenRound 1234 1244 = 124 ∧ roundThenMean 1234 1244 = 124 ∧
    meanThenRound 1225 1235 = 123 ∧ roundThenMean 1225 1235 = 124 := by
  decide

/-!
## Exercise 2. Compare against a bounded prediction

Assume a corrected observation `12.39 ms` with a hard error bound of
`0.08 ms`. The prediction is `12.50 ms` with a hard bound of `0.03 ms`.
Can the intervals contain a common value? What changes if the prediction
increases by `0.01 ms`?

**Hint.** Compare the upper endpoint of the observation with the lower
endpoint of the prediction. Equality is allowed for closed intervals.

**Solution.** In storage units, the two intervals are `[1231,1247]` and
`[1247,1253]`. Only `1247` belongs to both. Raising the prediction moves
the second interval to `[1248,1254]`, so there is no common value.
In general, two closed intervals overlap exactly when each lower endpoint
is at most the other upper endpoint. To see sufficiency, choose the
greater lower endpoint. Both upper endpoints bound it. Necessity follows
by comparing any common point with the four endpoints.
-/

def compatible (x u y v : Int) : Prop :=
  ∃ z : Int, (x - u ≤ z ∧ z ≤ x + u) ∧ (y - v ≤ z ∧ z ≤ y + v)

theorem overlap (x u y v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    compatible x u y v ↔ x - u ≤ y + v ∧ y - v ≤ x + u := by
  constructor
  · rintro ⟨z, ⟨h₁, h₂⟩, h₃, h₄⟩
    omega
  · intro h
    by_cases hxy : x - u ≤ y - v
    · exact ⟨y - v, by omega⟩
    · exact ⟨x - u, by omega⟩

theorem contact :
    compatible 1239 8 1250 3 ∧ ¬ compatible 1239 8 1251 3 := by
  rw [overlap 1239 8 1250 3 (by decide) (by decide),
      overlap 1239 8 1251 3 (by decide) (by decide)]
  decide

/-!
## Workshop

Write a caption that a reader can interpret without searching the methods
for the bar convention. One possible caption is “Flight time for run 17
after trigger correction. The point marks 12.39 ms. The bar spans the
allowed interval from 12.31 to 12.47 ms. The prediction interval touches
it at 12.47 ms.” In the methods, identify the calibration record, the
analysis version and the justification for each bound. Cite the source of
any adopted prediction at its first use.

## Scope

The rounding results assume nonnegative integer readings and the specified
tie rule. The interval test uses signed integer endpoints and hard bounds.
A standard deviation describes spread. Treating one standard deviation as
a hard bound would require a different justification.
-/

end YearFour.Thesis

namespace YearFour.Thesis.Course

/-!
# 02 · Turn a research question into a comparison

An abstract begins, “The new discriminator greatly improves performance.”
A reader cannot tell which observation would contradict that sentence.
Begin the methods section by specifying a measurement and a criterion
for improvement.

## Define what better means

A discriminator labels incoming pulses as signal or background. Test
two versions on the same independent set of labelled pulses. Record
true positives `T`, genuine signals retained, and false positives `F`,
background pulses accepted by mistake. With common positive class
totals, comparing counts is equivalent to comparing retention rates
within each class.

A replacement dominates a baseline here if it retains at least as
many signals, accepts at most as much background and improves at least
one count strictly. This is an explicit criterion for this study.

**Theorem.** If version B dominates A and C dominates B, then C
dominates A.

**Proof.** Chain the two weak inequalities for retained signals and
the two reverse inequalities for background. At least one improvement
from A to B was strict. The second step cannot undo it, so the
corresponding comparison between A and C remains strict.
-/

def improves (t f tNew fNew : Nat) : Prop :=
  t ≤ tNew ∧ fNew ≤ f ∧ (t < tNew ∨ fNew < f)

theorem chainedImprovement (ta fa tb fb tc fc : Nat)
    (hab : improves ta fa tb fb) (hbc : improves tb fb tc fc) :
    improves ta fa tc fc := by
  unfold improves at *
  omega

/-!
## Worked example

A possible results paragraph reads as follows.

“On 100 labelled signal and 200 labelled background pulses, the revised
discriminator retained 92 signals and accepted 6 background pulses.
The baseline retained 88 and accepted 6. At the tested threshold the
signal retention rose by four percentage points, with the observed
background count unchanged.”

The paragraph states the denominator, comparator, operating condition
and observed effect. Reserve the discussion of transfer to another
detector for a separate paragraph.

## Exercise 3 · Rewrite an ambiguous improvement

A third version retains 96 signals and accepts 10 background pulses on
the same set. Can it be called superior to the revised discriminator
under the declared criterion?

**Hint.** Check the two coordinates separately.

**Solution.** It gains four signals at a cost of four extra background
events. Neither version dominates the other. Write “The third version
retained four additional signals and admitted four additional background
pulses.” A decision now needs a cost for each kind of error.
-/

theorem tradeoff :
    improves 88 6 92 6 ∧ ¬ improves 92 6 96 10 ∧ ¬ improves 96 10 92 6 := by
  unfold improves
  decide

/-!
## Scope

The formal statement compares observed counts on a common test set.
Sampling uncertainty, labelling errors and threshold selection affect
any claim about a wider population.

# 03 · Units that survive a change of convention

A report quotes a particle's rest energy in MeV, then labels an axis
of reconstructed mass in MeV without explaining the convention. A
reader who wants to restore SI units must infer a missing factor of `c²`.

## Record dimensions before choosing units

Represent a mechanical dimension by the exponents of mass, length and
time, in that order. Multiplication adds the corresponding exponents.
A velocity has vector `(0,1,−1)`. Squaring it doubles each component.
A mass has vector `(1,0,0)`.

**Theorem.** Multiplying mass by two powers of speed gives the dimension
of energy. More generally multiplying by speed squared and then
dividing by speed squared recovers the initial dimension.

**Proof.** Two speed factors add two length powers and subtract two time
powers. Applied to mass this gives `(1,2,−2)`, the dimensions of work
from force times displacement. Reversing the two changes restores
each component.
-/

structure Dim where
  mass : Int
  length : Int
  time : Int
  deriving DecidableEq

def timesSpeedSq (d : Dim) : Dim := ⟨d.mass, d.length + 2, d.time - 2⟩
def overSpeedSq (d : Dim) : Dim := ⟨d.mass, d.length - 2, d.time + 2⟩

theorem energyUnit : timesSpeedSq ⟨1, 0, 0⟩ = ⟨1, 2, -2⟩ := by decide

theorem restoreDimension (d : Dim) : overSpeedSq (timesSpeedSq d) = d := by
  cases d
  simp [overSpeedSq, timesSpeedSq]

/-!
## Worked example

A methods note can state “We keep the speed of light explicit. The
horizontal axis gives reconstructed mass in MeV/c². Rest energies in
the text are in MeV.” For a rest energy of 8 MeV the corresponding
mass is 8 MeV/c². A convention that sets `c = 1` gives the same
numerical entry, but must still be declared consistently.

## Exercise 4 · Check a momentum axis

A draft labels momentum in MeV/c². Determine the dimensions implied
by that label and repair it.

**Hint.** A momentum has dimensions mass times one velocity.

**Solution.** Dividing energy by speed squared returns mass. Dividing
by one speed instead leaves one length power and time exponent minus
one. Use MeV/c for the momentum axis and retain MeV/c² for mass.
-/

def overSpeed (d : Dim) : Dim := ⟨d.mass, d.length - 1, d.time + 1⟩

theorem momentumLabel :
    overSpeedSq ⟨1, 2, -2⟩ = ⟨1, 0, 0⟩ ∧
    overSpeed ⟨1, 2, -2⟩ = ⟨1, 1, -1⟩ ∧
    (⟨1, 1, -1⟩ : Dim) ≠ ⟨1, 0, 0⟩ := by decide

/-!
## Scope

The arithmetic certifies mechanical dimensions. Equal dimensions alone
do not establish an equation or determine a numerical conversion factor.

# 04 · Explain a background subtraction in full

A counter records 90 events with the source present and 24 with it
removed. The subtraction `90 − 24` is justified only if the two
exposures match. A methods paragraph should let the reader reconstruct
the scaling.

## Define the measurement before the symbols

Let `N` be the count during a source run of duration `t`, and `B` the
count in a background run of duration `u`. Assume positive durations,
unchanged efficiency and a stationary mean background rate. Define the
estimated net rate by `r = N/t − B/u`. Introduce the equation as a
clause in the sentence and finish the sentence after the equation.

**Identity.** A rate satisfying `tu r = Nu − Bt` also satisfies
`tu r + Bt = Nu`, and conversely. This gives a denominator-free check
on a transcribed result.

**Proof.** Multiplying the rate formula by the positive product `tu`
clears both denominators. Adding `Bt` to either side gives the check.
Subtracting the same term reverses the rearrangement.
-/

def rateCheck (n b t u r : Rat) : Prop := t * u * r + b * t = n * u

theorem rateRearrangement (n b t u r : Rat) :
    rateCheck n b t u r ↔ t * u * r = n * u - b * t := by
  unfold rateCheck
  constructor <;> intro h <;> grind

/-!
## Worked example

“During 30 seconds with the source present we recorded 90 events. A
separate 12-second background run yielded 24 events. Subtracting rates
gave `3 − 2 = 1` event per second, equivalent to 30 net events during
the source run.” The scaled background count is 60, not 24.

## Exercise 5 · Identify a sign error

A second pair of runs records 35 events in 10 seconds and 40 in
8 seconds. A draft reports a positive net rate of 1.5 per second.
Check both possible signs and give a defensible sentence.

**Hint.** Compare the observed rates before subtracting.

**Solution.** They are 3.5 and 5. The difference is minus 1.5 per
second. Write “The background-subtracted estimate was −1.5 events per
second during this exposure.” The sign describes a fluctuation or a
model discrepancy. It cannot by itself establish a negative emission
rate.
-/

theorem correctedSign :
    rateCheck 90 24 30 12 1 ∧ rateCheck 35 40 10 8 (-3/2) ∧
    ¬ rateCheck 35 40 10 8 (3/2) := by
  unfold rateCheck
  decide +kernel

/-!
## Scope

The checks cover rational arithmetic for a specified estimator.
Statistical uncertainty and possible drift must be evaluated separately
before interpreting an excess or deficit.

# 05 · A figure caption that defines the vertical axis

A spectrum has a narrow bin near a peak and a wide bin in the tail.
The tail contains more events. Should its bar be taller?

## Distinguish area from height

A histogram partitions a measured range into disjoint intervals. With
variable widths, a density histogram gives a bin of width `w` and
count `n` the height `h = n/w`. Its area then equals the count.
Suppose energy is measured in keV. Height is in events per keV.

**Theorem.** For two bins with positive widths, the first bar is
higher precisely when `n₁w₂ > n₂w₁`.

**Proof.** Substitute `n₁/w₁` and `n₂/w₂` for the heights and multiply
by the positive product of widths. The inequality direction is unchanged.
Both counts can be integers even when heights are fractional. The
following identity verifies the cross-products for any pair of
heights, with counts represented as height times width.
-/

theorem areaComparison (a b u v : Rat) :
    (a * u) * v - (b * v) * u = (a - b) * (u * v) := by grind

/-!
## Worked example

There are 24 events in the interval from 0 to 2 keV and 32 in the
interval from 2 to 6 keV. Heights are 12 and 8. A self-contained caption
could read “Deposited energy for run 8. Bars show events per keV.
The two intervals include the lower edge and exclude the upper edge.
Bar areas sum to the 56 recorded events inside the plotted window.”

The caption answers what was measured, how the boundary at 2 keV is
handled and what the reader can recover by integration.

## Exercise 6 · Merge two bins

Replace both bars by one spanning 0 through 6 keV. Find its height.
Explain why averaging 12 and 8 gives a misleading answer.

**Hint.** Preserve the total area.

**Solution.** The height is `56/6 = 28/3`. A height of ten would give
60 events. The merged height weights each old height by its bin width,
so the wider interval contributes more heavily.
-/

theorem mergedArea :
    (28 / 3 : Rat) * 6 = 12 * 2 + 8 * 4 ∧
    ((12 + 8 : Rat) / 2) * 6 ≠ 12 * 2 + 8 * 4 := by decide +kernel

/-!
## Scope

The identity checks the algebra of rectangular areas, and the examples
test a particular merge. The interpretation assumes unweighted events
and excludes underflow and overflow. Define any efficiency corrections
and error bars explicitly in an actual figure.

# 06 · A selection table that readers can audit

One table lists 1000 triggers, 140 noisy pulses and 90 late pulses.
The final row lists 800 accepted events. A reader subtracting both
rejection counts obtains 770. The missing information is the overlap.

## Use disjoint categories

Separate rejected events into noisy only `a`, late only `b` and both
`c`. Let `k` count the events passing both checks. Every trigger appears
exactly once in `a+b+c+k`. Totals for the noisy and late flags are
`a+c` and `b+c`.

**Theorem.** The two flag totals plus the accepted count equal the
trigger count plus the overlap.

**Proof.** Add `(a+c) + (b+c) + k`. The only duplicated term is `c`.
Collect one copy with the other three disjoint categories to recover
the full trigger count.
-/

theorem selectionBalance (a b c k : Nat) :
    (a + c) + (b + c) + k = (a + b + c + k) + c := by omega

/-!
## Worked example

The overlap is `140 + 90 + 800 − 1000 = 30`. If the noise test runs
first, only 60 further events are rejected by the time test. A suitable
table has a short title above it and labels the denominator in its
headings.

```text
Run 8. Counts after successive quality checks.
Stage              Removed at stage   Remaining
All triggers                 0          1000
Noise veto                 140           860
Time window                 60           800
```

## Exercise 7 · Reverse the order

Apply the time test first, with the same two fixed flags. Supply the
two rejection counts and prove that the final total agrees.

**Hint.** The first test removes the entire overlap.

**Solution.** Ninety fail the time test, leaving 910. The noise check
then removes `140−30 = 110`. Both orders leave 800. In general the
two disjoint rejection totals are `(a+c)+b` and `(b+c)+a`, which
coincide by reordering.
-/

theorem reorderChecks (a b c : Nat) : (a + c) + b = (b + c) + a := by omega

theorem reversedTable :
    (1000 - 90 : Nat) = 910 ∧ (910 - 110 : Nat) = 800 ∧
    (1000 - 140 - 60 : Nat) = 800 := by decide

/-!
## Scope

Commuting the filters presumes fixed flags. Retraining a classifier on
the survivors of the first stage changes the second test and requires
a new table.

# 07 · Trace a claim to data, code and credit

A student adapts an existing calibration routine, processes a shared
dataset and writes the interpretation. A reader needs to know which
steps are original and how to locate the inputs.

## Match each claim to its evidence

Give each non-original object a stable identifier. A bibliography
entry records who made it, what it is, the version and a locator.
A nearby citation connects it to a specific assertion. Include the
version of a changing dataset or program because the same title can
identify different results.

Model a draft by a list of keys used in the text and a list of keys
registered in its evidence log. Call a section covered when every key
it uses occurs in the log.

**Theorem.** Two sections concatenated into one are covered exactly
when each section is covered by the same log.

**Proof.** Every occurrence in the combined list comes from one of the
two sections. Section coverage therefore supplies a matching record.
For the reverse direction, each individual occurrence is still present
in the concatenation and inherits its match.
-/

def covered (uses logbook : List Nat) : Prop :=
  ∀ k, k ∈ uses → k ∈ logbook

theorem sectionCoverage (a b logbook : List Nat) :
    covered (a ++ b) logbook ↔ covered a logbook ∧ covered b logbook := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (List.mem_append.mpr (Or.inl hk)),
           fun k hk => h k (List.mem_append.mpr (Or.inr hk))⟩
  · rintro ⟨ha, hb⟩ k hk
    rcases List.mem_append.mp hk with h | h
    · exact ha k h
    · exact hb k h

/-!
## Worked example

An illustrative contribution paragraph reads “The laboratory acquired
run 17 and supplied the gain calibration. I implemented the saturation
test, repeated the analysis with two thresholds and wrote the uncertainty
discussion.” Place the dataset and calibration citations at their uses
in the methods. State any allowed editorial assistance, its extent and
your checks according to the applicable submission rules.

## Exercise 8 · Find the missing record

Methods use keys 2 and 5. A caption uses 5 and 9. The log contains
only 2 and 5. Identify the missing key and prove that adding it covers
the two sections together.

**Hint.** A repeated reference to 5 needs only one log entry.

**Solution.** Key 9 is absent. Its occurrence in the caption witnesses
failure of the original audit. With 9 added, every occurrence belongs
to the set of three recorded keys. Resolve key 9 to the precise figure
revision before releasing the draft.
-/

theorem missingSource :
    ¬ covered [2,5,5,9] [2,5] ∧ covered [2,5,5,9] [2,5,9] := by
  constructor
  · intro h
    have bad := h 9 (by decide)
    exact (by decide : 9 ∉ ([2,5] : List Nat)) bad
  · intro k hk
    simp at hk ⊢
    grind

/-!
## Scope

The list audit checks key membership. It cannot decide whether a citation
supports the claim, whether a locator works, whether reuse is permitted
or whether a contribution statement is truthful. Those checks require
the underlying records and a responsible author.
-/

end YearFour.Thesis.Course

namespace YearFour.Thesis.Workshop

/-!
# 08 · Workshop on claims a reader can test

Revise a results section by isolating its checkable claims. Identify
a quantity, its denominator and the comparison being made. If several
explanations remain possible, show the reader where the evidence ends.

**Worked example.** “The yield doubled” is ambiguous when exposure
changes. If two runs recorded 30 events in 5 minutes and 60 events
in 10 minutes, write “The event count doubled with exposure. Both
runs recorded six events per minute.” Cross multiplication checks
the equal rates without rounding.
-/

theorem yieldCheck : 60 = 2*30 ∧ 30*10 = 60*5 ∧ 30 = 6*(5 : Nat) := by
  decide

/-!
## Exercise 9 · Give a logarithm a physical meaning

A draft labels an axis “log energy (keV)”. The software computes
the base-ten logarithm of the numerical energy in keV. Repair the
label and explain how to reproduce the same coordinates when the
file stores positive energies in eV. Locate 100 keV on the axis.

**Hint.** The reference in the logarithm is itself an energy.

**Solution.** Label the coordinate `log₁₀(E / (1 keV))`. In eV
the same denominator is 1000 eV. If `x` is the numerical value in
keV, the ratio is `1000x/1000 = x`. Thus 100 keV and 100000 eV
both give argument `100 = 10²` and coordinate 2. Taking the log of
the raw eV number would instead give 5. State the conversion in the
caption if the archived table uses eV.
-/

theorem logInput (x : Rat) :
    1000*x/1000 = x ∧ (100000/1000 : Rat) = 10^2 ∧
    (100000 : Nat) = 10^5 := by
  constructor
  · grind
  · decide +kernel

/-!
## Exercise 10 · Identify the calibration actually used

The draft says “Voltage can be converted to temperature.” The run
log records a linear calibration from 1 V at 12 K to 4 V at 24 K.
The program processed a 2.5 V reading. Replace the sentence with
a reproducible numerical account. Is the line uniquely determined?

**Hint.** Write `T = aV+b` for numerical readings in the stated
units and subtract the two anchor equations.

**Solution.** The temperature difference is 12 K for a 3 V change,
so `a=4` and `b=12−4=8`. These two steps fix both parameters.
Write “We used a slope of 4 K/V and a zero-voltage intercept of
8 K, determined from the two calibration points. Interpolation
gave 18 K at 2.5 V.” Include the anchor readings in the methods.
The fitted intercept lies outside the observed interval.
-/

theorem calibrationLine (a b : Rat) :
    (a+b = 12 ∧ 4*a+b = 24) ↔
    (a = 4 ∧ b = 8 ∧ a*(5/2)+b = 18) := by
  grind

/-!
## Exercise 11 · Separate shared and independent shifts

Two fitted peaks at numerical positions `x` and `y` share a
calibration offset `b` in channel units. Their individual residual
shifts are `u` and `v`. The caption claims that all calibration
errors disappear in the separation. Which statement is defensible?

**Hint.** Keep the sign convention “second minus first” throughout.

**Solution.** The displayed difference is
`(y+b+v)−(x+b+u) = y−x+v−u`. It recovers the original separation
precisely when `u=v`. Write “Taking the separation cancels the
common additive offset. The remaining shift is the difference
of the two residuals.” A shared scale error would instead multiply
the separation, so the word “additive” carries information.
-/

theorem commonOffset (x y b u v : Rat) :
    (y+b+v) - (x+b+u) = y-x+(v-u) ∧
    ((y+b+v) - (x+b+u) = y-x ↔ u = v) := by
  grind

/-!
## Exercise 12 · Resolve a reversal in the summary table

Two detectors were tested on bright and faint pulses. Detector A
recorded 9 of 10 bright and 27 of 90 faint pulses. Detector B
recorded 72 of 90 bright and 2 of 10 faint pulses. A draft calls
B more efficient. Compare the pooled and within-class results.

**Hint.** Build a second comparison with equal numbers of bright
and faint pulses for each detector.

**Solution.** The pooled fractions are 36% and 74%. Yet A leads
90% to 80% on bright pulses and 30% to 20% on faint pulses. The
test mixes differ. Equal weights on the classes give A 60% and
B 50%. Write “B recorded a larger fraction in its test sample.
A had higher observed efficiency within both brightness classes.”
Label the equal-weight estimates as standardized comparisons.
-/

theorem mixtureReversal :
    (9+27 : Nat) = 36 ∧ 72+2 = 74 ∧ 36 < 74 ∧
    (9/10 : Rat) > 72/90 ∧ (27/90 : Rat) > 2/10 ∧
    ((9/10 + 27/90)/2 : Rat) = 3/5 ∧
    ((72/90 + 2/10)/2 : Rat) = 1/2 := by
  decide +kernel

/-!
## Exercise 13 · Limit a causal conclusion

A new filter and a new trigger were introduced together. Mean
latency fell from 20 to 14 ms. In an additive model, does the
comparison establish a six-millisecond benefit from the filter?
Supply two explanations and a follow-up measurement.

**Hint.** Let `f` and `t` denote signed reductions. How many
equations connect them to the observed difference?

**Solution.** The only equation is `f+t=6`. The pairs `(6,0)`
and `(−2,8)` fit equally well, even disagreeing on the sign of
the filter effect. Write “Mean latency fell by 6 ms after the
combined change.” Repeat the test with the new filter and old
trigger under matched conditions. If this gives `m` ms, the model
fixes `f=20−m` and `t=m−14`. Testing all four combinations would
also allow a check for interaction.
-/

theorem isolateFilter (f t m : Rat) :
    (6+0 : Int) = 6 ∧ (-2+8 : Int) = 6 ∧
    (f+t = 6 ∧ m = 20-f ↔ f = 20-m ∧ t = m-14) := by
  grind

/-!
## Scope

The checks establish the arithmetic behind the proposed sentences.
They do not inspect a manuscript or verify which instrument settings
were used. The efficiencies are observed proportions without any
sampling model. The final follow-up assumes stable conditions and
additive effects.
-/

end YearFour.Thesis.Workshop
