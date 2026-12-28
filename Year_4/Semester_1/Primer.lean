import Std

namespace YearFour.Primer

/-!
# Choose a number system for the question

A cart crosses a 3 m track in 2 s. A clock shows one complete second
after the first tick. A position sensor reports a displacement of
−2 m when the cart returns. These three observations need different
kinds of arithmetic. This chapter introduces the number systems and
the small language of proofs used throughout the courses.

## Counts, changes and fractions

A **natural number** counts complete objects. In Lean its type is
`Nat`, beginning with zero. Natural-number division counts complete
groups. The expression `(3 / 2 : Nat)` gives one. Natural subtraction
stops at zero, so `(2 - 5 : Nat)` gives zero.

An **integer**, of type `Int`, can be positive, negative or zero.
Use it for signed changes in whole units. The change from mark 5 to
mark 2 is `(2 - 5 : Int) = -3`.

A **rational number**, of type `Rat`, is a ratio of integers with a
nonzero denominator. Fractions with equal cross-products represent
the same value when both denominators are nonzero. In particular,
`(3 / 2 : Rat)` and `(6 / 4 : Rat)` are identical. A terminating
decimal is rational too, for example `0.125 = 125/1000 = 1/8`.

The expression after the colon in a parenthesized term specifies the
type. The same division symbol can mean different operations depending
on this type. The next check uses `∧`, read “and”, to demand all
three results together.
-/

theorem numberSystems :
    (3 / 2 : Nat) = 1 ∧ (2 - 5 : Int) = -3 ∧ (3 / 2 : Rat) = 6 / 4 := by
  decide +kernel

/-!
## From an observation to a theorem

Define a mean speed by dividing distance travelled by elapsed time.
An elapsed duration in a physical measurement is positive. The algebra
below needs only its consequence that the duration is nonzero.

**Theorem.** Multiplying mean speed by the same nonzero duration
recovers the distance.

**Proof.** Write the speed as `d/t`. Multiplying by `t` cancels its
denominator because `t ≠ 0`. This argument uses only the definition
of mean speed. It places no constraint on how the cart moved between
the endpoints.
-/

def meanSpeed (distance elapsed : Rat) : Rat := distance / elapsed

theorem recoverDistance (d t : Rat) (ht : t ≠ 0) :
    meanSpeed d t * t = d := by
  exact Rat.div_mul_cancel ht

/-!
Read the declaration as a sentence. The word `def` introduces a named
expression. The word `theorem` introduces a proposition that must be
proved. The variables `d` and `t` are rational. The hypothesis `ht`
records the nonzero condition. After `by`, the command `exact` supplies
a previously checked rule using that hypothesis. Lean checks that the
rule proves the stated conclusion.

## Worked example

For the cart the mean speed is `3/2` m/s. Multiplication by two
seconds returns three metres. Storing only the integer quotient would
give 1 m/s, and multiplying back would incorrectly give two metres.
No increase in clock precision repairs the wrong choice of division.

## Exercise 1 · Compare two equal speeds

A second cart covers 9 m in 6 s. Decide whether it has the same mean
speed. Then show what natural-number division would report for both.

**Hint.** Simplify each rational fraction before comparing it with the
number of complete groups.

**Solution.** Cancelling three from `9/6` gives `3/2`. Both natural
quotients are one, but this coincidence alone does not establish equal
speed. A third cart covering 7 m in 6 s also gives integer quotient
one, while its rational speed is smaller.
-/

theorem carts :
    meanSpeed 9 6 = meanSpeed 3 2 ∧
    (9 / 6 : Nat) = 1 ∧ (3 / 2 : Nat) = 1 ∧ (7 / 6 : Nat) = 1 ∧
    meanSpeed 7 6 < meanSpeed 3 2 := by
  unfold meanSpeed
  decide +kernel

/-!
## Scope

Lean defines division even at zero so expressions always denote a
value. This convention supplies no physical meaning for a zero-duration
speed. The hypothesis on the cancellation theorem matters. Rational
numbers also omit values such as the square root of two. Later models
sometimes work with squared quantities to keep comparisons exact.

# State what a measurement guarantees

A timer displays 2.00 s. Writing this as `200/100` lets a proof checker
compute exactly. Whether the event lasted precisely two seconds is a
different question. To answer it we need a model of the instrument.

## A reading and its possible values

Let `r` be the displayed value and `u ≥ 0` a guaranteed absolute
error bound in the same units. A possible true value `x` then obeys
`r−u ≤ x ≤ r+u`. Call this a closed interval because both endpoints
are included. A display increment alone does not provide a bound on
calibration bias. Here we assume the complete bound has been supplied.

Suppose a start reading `a` has bound `u` and a stop reading `b` has
bound `v`. Let the true start and stop be `x` and `y`. We report the
elapsed time as `b−a`.

**Theorem.** The true elapsed time `y−x` lies within `u+v` of the
reported difference.

**Proof.** To make the elapsed time smallest, take the earliest
allowed stop and latest allowed start. The lower endpoint is
`(b−v)−(a+u) = (b−a)−(u+v)`. The largest difference uses the
opposite endpoints and equals `(b−a)+(u+v)`. Every admissible pair
lies between these choices.
-/

def within (x r u : Rat) : Prop := r - u ≤ x ∧ x ≤ r + u

theorem elapsedBound (x y a b u v : Rat)
    (start : within x a u) (stop : within y b v) :
    within (y - x) (b - a) (u + v) := by
  unfold within at *
  constructor <;> grind

/-!
Here `Prop` is the type of propositions. The command `unfold` replaces
a name by its definition. The command `constructor` splits the two
inequalities joined by `∧` into separate goals. The tactic `grind`
finds a proof from the available equations and bounds. Lean checks the
result of that search.

## Worked example

A clock records the start at 1.20 s with bound 0.02 s and the stop at
3.50 s with bound 0.03 s. The difference is 2.30 s. Its guaranteed
interval is 2.25 through 2.35 s. These endpoints follow directly from
`3.47−1.22` and `3.53−1.18`.

## Exercise 2 · A shared offset

Suppose instead the only error is the very same additive clock offset
`c` in both readings. Prove that it cancels. What elapsed time follows
from the two readings in the example under this stronger assumption?

**Hint.** Write each reading as the true time plus `c` before
subtracting.

**Solution.** The recorded difference is `(y+c)−(x+c)`. The positive
and negative copies of `c` cancel, leaving exactly `y−x`. With the
given readings that is 2.30 s. The crude interval remains a valid
bound if its individual assumptions hold, but it loses the shared
error information.
-/

theorem sharedOffset (x y c : Rat) : (y + c) - (x + c) = y - x := by grind

theorem timingExample :
    (350 / 100 - 120 / 100 : Rat) = 230 / 100 ∧
    (347 / 100 - 122 / 100 : Rat) = 225 / 100 ∧
    (353 / 100 - 118 / 100 : Rat) = 235 / 100 := by decide +kernel

/-!
## Scope

A guaranteed bound differs from a standard deviation, which describes
statistical spread. No independence or probability distribution enters
this interval proof. Exact arithmetic propagates the premises one
supplies and cannot determine whether a clock actually satisfies them.

# Carry units through every step

A laboratory notebook gives a length of 240 mm and a transit time
of 80 ms. A student converts only the length and obtains a speed
smaller than expected by a factor of one thousand. A written unit
calculation makes the missing conversion visible.

## A quantity and its numerical value

A physical length can be represented by a number times a unit. Changing
the unit changes the number. One metre equals one thousand millimetres,
so a length represented by `x` metres has numerical value `1000x` in
millimetres. One second likewise equals one thousand milliseconds.

Add or subtract quantities after converting them to common units.
Multiplication and division combine units. Speed has units of length
divided by time. Acceleration has units of length divided by time
squared. A formula adding speed to acceleration would require another
quantity to match dimensions.

**Theorem.** If a speed `v` satisfies `d = vt`, multiplying both the
length and time numbers by a common scale preserves the relation.

**Proof.** Multiply the original equation by `s`. Associativity and
commutativity yield `sd = s(vt) = v(st)`. For positive elapsed time
and scale, division by the new duration gives the same speed number.
-/

theorem matchedScales (d v t s : Rat) (h : d = v * t) :
    s * d = v * (s * t) := by
  rw [h]
  grind

/-!
## Worked example

Use the original units first. The speed is `240/80 = 3` millimetres
per millisecond. Convert both measurements to metres and seconds and
obtain `0.240/0.080 = 3` m/s. The equality of the two speed numbers
is special to a common scale factor.

## Exercise 3 · Convert to kilometres per hour

Express the same speed in km/h. Derive the conversion by starting with
a general speed `v` in m/s. Show that reversing the conversion restores
the original rational number.

**Hint.** In one hour the cart would cover `3600v` metres at this
constant speed. Then convert the distance to kilometres.

**Solution.** The conversion factor is `3600/1000 = 18/5`. Thus
3 m/s is `54/5 = 10.8` km/h. The reverse factor is `5/18`. Multiplying
the two factors gives one, so a round trip recovers any input.
-/

def inKmh (v : Rat) : Rat := v * (18/5)
def inMetresPerSecond (v : Rat) : Rat := v * (5/18)

theorem speedRoundTrip (v : Rat) : inMetresPerSecond (inKmh v) = v := by
  unfold inMetresPerSecond inKmh
  rw [Rat.mul_assoc, show (18/5 : Rat) * (5/18) = 1 by decide +kernel, Rat.mul_one]

theorem speedNumbers :
    (240 / 80 : Rat) = (240 / 1000) / (80 / 1000) ∧
    (3600 / 1000 : Rat) = 18/5 ∧ inKmh 3 = 54/5 := by
  unfold inKmh
  decide +kernel

/-!
## Scope

The code treats the unit conversion factors as given rational constants.
Unit names in the explanation identify the intended quantities. Lean
will not catch a swapped metre and second when both are represented
by an unlabelled rational number.

# Scale lengths, areas and powers of ten

A circular beam spot doubles in diameter. The illuminated area grows
by a factor of four, so the same power spread uniformly over the spot
gives one quarter of the original irradiance. Why does a factor of two
appear twice?

## Read exponents as repeated multiplication

For a number `a` and natural exponent `n`, define `a⁰ = 1` and
`a^(n+1) = a^n × a`. Thus `a² = a × a`. For nonzero `a`, a negative
exponent denotes the reciprocal, so `10^(−3) = 1/1000`. Scientific
notation writes a nonzero quantity as a signed coefficient of magnitude
at least one and less than ten, multiplied by a power of ten.

For similar shapes write the area as `A = kL²`. A square has `k = 1`.
For a circle described by its diameter, geometry gives `k = π/4`.
The same shape has the same coefficient before and after scaling.

**Theorem.** Rescaling every length by `s` rescales the area by
`s²`. For a fixed total power `P`, the equation `P = IA` remains
true when the area is multiplied by `s²` and irradiance `I` is
divided by that same positive factor.

**Proof.** The new area is `k(sL)(sL)`. Reordering the factors produces
`(ss)(kLL)`. In the power calculation the new factors `s²` and
`1/s²` cancel. The algebra also applies to any nonzero area multiplier.
-/

def areaModel (k l : Rat) := k * l * l

theorem squareScaling (k l s : Rat) :
    areaModel k (s * l) = (s * s) * areaModel k l := by
  unfold areaModel
  grind

theorem powerFixed (i a factor : Rat) (h : factor ≠ 0) :
    i / factor * (factor * a) = i * a := by
  rw [← Rat.mul_assoc, Rat.div_mul_cancel h]

/-!
## Worked example

A rectangular sensor measures 3 mm by 4 mm. The area is 12 mm².
Converting each side to metres gives `(3/1000)(4/1000)` m², or
`12/1000000` m². In scientific notation that is `1.2 × 10^(−5)` m².
The unit conversion changes both factors of length.

## Exercise 4 · Correct a light budget

A square spot initially has side 2 mm and receives 24 mW uniformly.
It expands to side 6 mm at the same power. Compute the original and
final irradiances in mW/mm². Check the final total.

**Hint.** Square the length ratio, then divide the original irradiance
by the result.

**Solution.** The original area is 4 mm², giving 6 mW/mm². The
length ratio is three and the area ratio is nine. The final irradiance
is `6/9 = 2/3` mW/mm². Multiplying by 36 mm² returns 24 mW.
-/

theorem expandedSpot :
    areaModel 1 2 = 4 ∧ areaModel 1 6 = 36 ∧
    (24 / 4 : Rat) = 6 ∧ (6 / 9 : Rat) = 2/3 ∧
    (2/3 : Rat) * 36 = 24 := by
  unfold areaModel
  decide +kernel

/-!
## Scope

The scale identity is checked for rational coefficients and lengths.
The geometric constant for a true circle is irrational. The same
factor rearrangement applies to real numbers, while the formal square
example uses only rationals. An inhomogeneous beam needs a spatial
intensity profile to predict its peak.

# Prove a prediction for every step

A camera takes one exposure per tick. Its log reports the cumulative
number of counts at each tick. A formula fits the first three entries.
How can we justify using it for a thousand entries?

## A recurrence as a physical assumption

Let the initial count be `c`. Assume every tick contributes exactly
`d` counts. Let `C(n)` denote the total after `n` ticks. The model says
`C(0) = c` and `C(n+1) = C(n)+d`. This is a **recurrence**, a rule
defining the next value from a previous one.

**Theorem.** For every natural number `n`, the recurrence gives
`C(n) = c + nd`.

**Proof by induction.** At zero ticks the right side is `c`, agreeing
with the initial value. Now fix any `n` and suppose the formula is true
at that index. The next total is `C(n)+d = c+nd+d = c+(n+1)d`.
This proves the formula at the next index. The base case and the
implication from each index to its successor establish the conclusion
for every natural number.
-/

def counts (c d : Nat) : Nat → Nat
  | 0 => c
  | n + 1 => counts c d n + d

theorem linearCounts (c d n : Nat) : counts c d n = c + n * d := by
  induction n with
  | zero => simp [counts]
  | succ n ih =>
    rw [counts, ih, Nat.succ_mul, Nat.add_assoc]

/-!
The command `induction n` creates the zero case and the successor
case. In the latter, `ih` names the induction hypothesis. The command
`rw` rewrites the recurrence, substitutes the formula at step `n`,
expands the successor product and regroups the sum.

## Worked example

Starting at 17 with 6 counts per tick, the totals at ticks zero through
three are 17, 23, 29 and 35. The theorem gives `17 + 1000 × 6 = 6017`
after a thousand ticks. It is the recurrence that licenses the long
extrapolation. The first four numbers alone would allow many other
rules.

## Exercise 5 · A counter doubles

A simulation begins with one active cell. Every active cell makes one
new copy per tick and remains active. Assume that space is unlimited
and no copies conflict. Prove that the total after `n` ticks is `2^n`,
then compute the total after eight ticks.

**Hint.** In the successor case match the doubling rule with the
recursive definition of the exponent.

**Solution.** Initially one equals `2⁰`. If the old count is `2^n`,
the new count is twice that many, hence `2^(n+1)`. The result at
eight ticks is 256. A finite grid would invalidate the assumption of
free space once the population becomes large enough.
-/

def copies : Nat → Nat
  | 0 => 1
  | n + 1 => copies n * 2

theorem doubling (n : Nat) : copies n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, ih, Nat.pow_succ]

theorem eighthTick : copies 8 = 256 := by decide

/-!
## Scope

Induction establishes an unlimited sequence of exact consequences from
a rule. It does not establish that a detector responds linearly, or that
a physical population can keep doubling. To challenge a model, test its
premises and compare observations with its predictions.
-/

end YearFour.Primer
