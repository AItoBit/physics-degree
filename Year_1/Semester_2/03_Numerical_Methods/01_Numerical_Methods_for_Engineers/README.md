# Numerical Methods for Engineers

[Semester library](../../README.md) · [Lean source](EngineeringNumerics.lean) · [Verification](../../Verification.md#engineeringnumerics)

**11 chapters** · 59 named theorems and lemmas · 10 definitions

![Chapter 2. Start at the occupied fraction on the horizontal axis and read the next fraction on the vertical axis. With reproduction parameter 4 the curve touches the upper limit at one half. With parameter 5 the same starting fraction exceeds the physical limit by one quarter.](figure.svg)

*Chapter 2. Start at the occupied fraction on the horizontal axis and read the next fraction on the vertical axis. With reproduction parameter 4 the curve touches the upper limit at one half. With parameter 5 the same starting fraction exceeds the physical limit by one quarter.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [Significant digits in a small difference](#ch-1) | 4 | [L43](EngineeringNumerics.lean#L43) |
| 2 | [A nonlinear update with a physical range](#ch-2) | 8 | [L108](EngineeringNumerics.lean#L108) |
| 3 | [Choosing between a bracket and a tangent](#ch-3) | 8 | [L191](EngineeringNumerics.lean#L191) |
| 4 | [Elimination and a small pivot](#ch-4) | 5 | [L274](EngineeringNumerics.lean#L274) |
| 5 | [Workshop on finding the dominant mode](#ch-5) | 5 | [L341](EngineeringNumerics.lean#L341) |
| 6 | [Integrating from three readings](#ch-6) | 7 | [L404](EngineeringNumerics.lean#L404) |
| 7 | [A time step for cooling](#ch-7) | 6 | [L491](EngineeringNumerics.lean#L491) |
| 8 | [Workshop on an oscillator that gains energy](#ch-8) | 5 | [L593](EngineeringNumerics.lean#L593) |
| 9 | [A plate with fixed boundary temperatures](#ch-9) | 6 | [L676](EngineeringNumerics.lean#L676) |
| 10 | [Which temperatures can an explicit scheme create?](#ch-10) | 7 | [L752](EngineeringNumerics.lean#L752) |
| 11 | [Workshop on a stubborn alternating pattern](#ch-11) | 8 | [L840](EngineeringNumerics.lean#L840) |

A simulation returns a smooth temperature profile with six decimal places.
How can we tell whether the profile is physically possible? What could still
go wrong if every local update looks reasonable? In this book a calculation
comes with a test that could expose an error.

*Reading routes.* Follow 1 through 5 to learn how to control arithmetic and
solve small systems. For integration and time stepping take 1, 6, 7 and 8.
For diffusion start at 7 and finish with 9 through 11. The workshops in
5, 8 and 11 ask how a choice of algorithm changes an experiment.

*Conventions.* Scalars are real unless a count is explicitly a natural
number. An error is computed value minus target value. A residual is the
amount by which a candidate misses an equation. A step size is a positive
increment of an independent variable. A recurrence defines its initial
value and a rule taking one value to the next. Proof by induction checks
the initial case and verifies that a true statement at step $n$ implies
its counterpart at step $n+1$.

We work in exact arithmetic and introduce rounding explicitly as a
perturbation. In Lean a function on the reals can specify a calculation
without selecting a floating-point implementation. Before using any division
check the denominator. Physical examples are dimensionless after choosing
reference units.

<a id="ch-1"></a>

## 1. Significant digits in a small difference

Two pressure sensors differ by a tiny amount. Let $a,b$ be their ideal
readings and $e,f$ the measurement or storage errors. Subtracting two large
readings can leave a quantity comparable with the errors themselves.

*Scope.* Each error has magnitude at most $d$. The bound includes any final
rounding only if it has already been charged to one of the two input errors.

*Lemma.* The error in a difference is the difference of the errors.

*Proof.* Expand $(a+e)-(b+f)$ and subtract the ideal difference. Terms in
$a$ and $b$ cancel in pairs.

<details>
<summary>Lean 4 · differenceError</summary>

~~~lean
lemma differenceError (a b e f : ℝ) :
    ((a + e) - (b + f)) - (a - b) = e - f := by
  ring
~~~

</details>

*Theorem.* When the ideal readings differ, their computed difference has
relative error at most $2d/|a-b|$ in magnitude.

*Proof.* By the lemma the numerator of the relative error is $e-f$.
Each error lies between $-d$ and $d$. Using opposite extremes bounds the
difference by $2d$ on each side of zero. Division by the positive absolute
gap preserves the order.

<details>
<summary>Lean 4 · cancellationBound</summary>

~~~lean
theorem cancellationBound (a b e f d : ℝ) (hab : a ≠ b)
    (he : |e| ≤ d) (hf : |f| ≤ d) :
    |(((a + e) - (b + f)) - (a - b)) / (a - b)| ≤ 2 * d / |a - b| := by
  rw [differenceError, abs_div]
  apply (div_le_div_iff_of_pos_right (abs_pos.mpr (sub_ne_zero.mpr hab))).mpr
  rw [abs_le] at he hf ⊢
  constructor <;> linarith
~~~

</details>

*Example.* Two sensors should read $1+1/256$ and $1$ in the same units.
Suppose the first reads low by $1/512$ and the second reads high by
$1/512$. Both report $1+1/512$. Even exact subtraction now returns zero,
so the entire difference has been lost. The errors here arise in the
sensors before the readings reach the computer.

<details>
<summary>Lean 4 · vanishedGap</summary>

~~~lean
theorem vanishedGap :
    (1 + 1 / 256 : ℝ) - 1 / 512 = 1 + 1 / 512 ∧
    (1 + 1 / 256 : ℝ) - 1 ≠ 0 := by
  norm_num
~~~

</details>

*Exercise.* A calculation needs $x^2-y^2$ and receives $x-y$ directly
from a differential sensor. How can this extra input be used?

*Hint.* Keep the small signal separate from the large readings.

*Solution.* Multiply the supplied difference by the sum. Expansion cancels
the two mixed terms. If the difference is exact and only the sum has error
$e$, the absolute output error is $|x-y||e|$.

<details>
<summary>Lean 4 · differentialSensor</summary>

~~~lean
theorem differentialSensor (x y e : ℝ) :
    |(x - y) * (x + y + e) - (x ^ 2 - y ^ 2)| = |x - y| * |e| := by
  rw [show (x - y) * (x + y + e) - (x ^ 2 - y ^ 2) = (x - y) * e by ring]
  exact abs_mul _ _
~~~

</details>

<a id="ch-2"></a>

## 2. A nonlinear update with a physical range

Let $x$ denote the fraction of a resource occupied at the start of a season.
Model the next fraction by $F_r(x)=rx(1-x)$. The reproduction parameter
$r$ multiplies the product of the occupied and available fractions.

*Scope.* The normalized model requires $0\le x\le1$. A range proof
controls all future states. It need not predict convergence to one state.

<details>
<summary>Lean 4 · growth, population</summary>

~~~lean
def growth (r x : ℝ) : ℝ := r * x * (1 - x)

def population (r x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => growth r (population r x n)
~~~

</details>

*Lemma.* The gap between $r/4$ and the new fraction equals
$r(x-1/2)^2$. Expand the square and combine the two linear factors.
Consequently the largest output for $r\ge0$ occurs at $x=1/2$.

<details>
<summary>Lean 4 · peakGap</summary>

~~~lean
lemma peakGap (r x : ℝ) : r / 4 - growth r x = r * (x - 1 / 2) ^ 2 := by
  unfold growth
  ring
~~~

</details>

*Theorem.* Every season stays in the permitted range if the initial
fraction lies in it and $0\le r\le4$.

*Proof.* At season zero the given bounds apply. For the next season all
three factors are nonnegative. The gap identity bounds the result above
by $r/4$, itself at most one. This verifies the induction step.

<details>
<summary>Lean 4 · allSeasons</summary>

~~~lean
theorem allSeasons (r x : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 4)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    0 ≤ population r x n ∧ population r x n ≤ 1 := by
  induction n with
  | zero => exact ⟨hx, hx'⟩
  | succ n ih =>
    rw [population]
    constructor
    · exact mul_nonneg (mul_nonneg hr ih.1) (sub_nonneg.mpr ih.2)
    · have h := peakGap r (population r x n)
      have hp := mul_nonneg hr (sq_nonneg (population r x n - 1 / 2))
      linarith
~~~

</details>

*Example.* For $r=4$ and $x=1/2$ the next two seasons are one and zero.
The maximum population today can mean no unused resource tomorrow.

<details>
<summary>Lean 4 · exhausted</summary>

~~~lean
theorem exhausted :
    population 4 (1 / 2) 1 = 1 ∧ population 4 (1 / 2) 2 = 0 := by
  norm_num [population, growth]
~~~

</details>

*Exercise.* Can the upper bound on $r$ be increased uniformly?

*Hint.* Use the input that makes the gap vanish.

*Solution.* Half occupancy gives $r/4$. Every $r>4$ produces a first
step larger than one, so no enlargement works for every initial value.

<details>
<summary>Lean 4 · excessiveGrowth</summary>

~~~lean
theorem excessiveGrowth (r : ℝ) (hr : 4 < r) : 1 < growth r (1 / 2) := by
  unfold growth
  linarith
~~~

</details>

*Sensitivity check.* For inputs $x,y$ the output difference is
$r(x-y)(1-x-y)$. Subtract the two quadratic expressions and use the
difference of squares. At complementary inputs $y=1-x$ the last factor
vanishes, so a single observation cannot distinguish those starting states.

<details>
<summary>Lean 4 · seasonDifference, complementarySeeds</summary>

~~~lean
theorem seasonDifference (r x y : ℝ) :
    growth r x - growth r y = r * (x - y) * (1 - x - y) := by
  unfold growth
  ring

theorem complementarySeeds (r x : ℝ) : growth r x = growth r (1 - x) := by
  apply sub_eq_zero.mp
  rw [seasonDifference]
  ring
~~~

</details>

<a id="ch-3"></a>

## 3. Choosing between a bracket and a tangent

We seek a nonnegative root $s$ of $x^2-A=0$. A bracket $[a,b]$ encloses
the target. Bisection retains a half containing the target. Newton's
method instead replaces the graph at $x$ by its tangent line
$x^2-A+2x(t-x)$ and uses the intercept $t$.

*Scope.* For the tangent formula take $x>0$. Existence of the target
is given by $s^2=A$ when making error comparisons. Bounds describe exact
iterations.

<details>
<summary>Lean 4 · rootStep</summary>

~~~lean
def rootStep (A x : ℝ) : ℝ := (x + A / x) / 2
~~~

</details>

*Lemma.* Both halves of an interval have width $(b-a)/2$.

*Proof.* Subtract the left endpoint from the midpoint, then subtract the
midpoint from the right endpoint. Both simplify to the same difference
divided by two.

<details>
<summary>Lean 4 · halves</summary>

~~~lean
lemma halves (a b : ℝ) :
    (a + b) / 2 - a = (b - a) / 2 ∧ b - (a + b) / 2 = (b - a) / 2 := by
  constructor <;> ring
~~~

</details>

*Example.* On $[1,2]$ the square increases because the difference
of squares has two nonnegative factors in increasing order.
The midpoint squared is $9/4>2$. Any nonnegative root of $s^2=2$
therefore lies in the first half. A second midpoint $5/4$ squares
to $25/16<2$, narrowing the bracket from the left.

<details>
<summary>Lean 4 · squareOrdered, bracketTwo</summary>

~~~lean
theorem squareOrdered (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y + x by linarith)]

theorem bracketTwo (s : ℝ) (hs : 0 ≤ s) (h : s ^ 2 = 2) :
    5 / 4 ≤ s ∧ s ≤ 3 / 2 := by
  constructor <;> nlinarith
~~~

</details>

*Theorem.* The update is the tangent intercept and its new error is
$(x-s)^2/(2x)$.

*Proof.* Set the tangent line equal to zero and rearrange to obtain
$2xt=x^2+A$. Dividing by $2x$ gives the update. Subtract $s$ and
replace $A$ by $s^2$. The numerator becomes $x^2-2xs+s^2$.

<details>
<summary>Lean 4 · tangentZero, squaredError</summary>

~~~lean
theorem tangentZero (A x : ℝ) (hx : 0 < x) :
    x ^ 2 - A + 2 * x * (rootStep A x - x) = 0 := by
  unfold rootStep
  field_simp
  ring

theorem squaredError (s x : ℝ) (hx : 0 < x) :
    rootStep (s ^ 2) x - s = (x - s) ^ 2 / (2 * x) := by
  unfold rootStep
  field_simp
  ring
~~~

</details>

*Exercise.* Starting from any positive $x$, could the first update fall
below a positive root? Starting above the root, can the update move
further upward?

*Hint.* Inspect the sign of the new error and compare $s^2$ with $x^2$.

*Solution.* The new error is nonnegative. When $0\le s\le x$,
division of $s^2\le x^2$ by $x>0$ bounds the second term of the
average by $x$. Thus the average is at most $x$.

<details>
<summary>Lean 4 · firstUpper, shrinkingStep</summary>

~~~lean
theorem firstUpper (s x : ℝ) (hx : 0 < x) : s ≤ rootStep (s ^ 2) x := by
  apply sub_nonneg.mp
  rw [squaredError s x hx]
  positivity

theorem shrinkingStep (s x : ℝ) (hx : 0 < x) (hs : 0 ≤ s) (h : s ≤ x) :
    rootStep (s ^ 2) x ≤ x := by
  have hl : s ^ 2 / x ≤ x := (div_le_iff₀ hx).mpr (by
    simpa [sq] using squareOrdered s x hs h)
  unfold rootStep
  linarith
~~~

</details>

<a id="ch-4"></a>

## 4. Elimination and a small pivot

A pair of observations determines unknowns $x,y$ through
$ax+by=p$ and $cx+dy=q$. The determinant is $D=ad-bc$. A pivot is
the coefficient used to remove an unknown from another row.

*Scope.* The determinant certificates below do not require a particular
pivot. A row division would require a nonzero pivot even for an invertible
system. The last example models a perturbation in the observations alone.

<details>
<summary>Lean 4 · det</summary>

~~~lean
def det (a b c d : ℝ) : ℝ := a * d - b * c
~~~

</details>

*Lemma.* Elimination gives $Dx=dp-bq$ and $Dy=aq-cp$.

*Proof.* Multiply the first equation by $d$ and subtract the second times
$b$ to cancel $y$. To cancel $x$, multiply the second equation by $a$
and subtract the first times $c$.

<details>
<summary>Lean 4 · eliminate</summary>

~~~lean
lemma eliminate (a b c d p q x y : ℝ) (h : a * x + b * y = p)
    (k : c * x + d * y = q) :
    det a b c d * x = d * p - b * q ∧ det a b c d * y = a * q - c * p := by
  unfold det
  constructor
  · linear_combination d * h - b * k
  · linear_combination a * k - c * h
~~~

</details>

*Theorem.* For nonzero determinant, any two solutions coincide.

*Proof.* Apply elimination twice. Both candidates for $x$ give the same
product with $D$, hence agree by cancellation. Repeat for $y$.

<details>
<summary>Lean 4 · oneSolution</summary>

~~~lean
theorem oneSolution (a b c d p q x y X Y : ℝ) (hd : det a b c d ≠ 0)
    (hf : a * x + b * y = p) (hg : c * x + d * y = q)
    (hF : a * X + b * Y = p) (hG : c * X + d * Y = q) : x = X ∧ y = Y := by
  have h := eliminate a b c d p q x y hf hg
  have k := eliminate a b c d p q X Y hF hG
  exact ⟨mul_left_cancel₀ hd (h.1.trans k.1.symm),
    mul_left_cancel₀ hd (h.2.trans k.2.symm)⟩
~~~

</details>

*Example.* A zero first pivot in $0x+2y=6$, $x+y=7$ is harmless
after swapping the rows. The first original row gives $y=3$. The
remaining equation gives $x=4$.

<details>
<summary>Lean 4 · swapTrial</summary>

~~~lean
theorem swapTrial (x y : ℝ) (ha : 0 * x + 2 * y = 6) (hb : x + y = 7) :
    x = 4 ∧ y = 3 := by
  constructor <;> linarith
~~~

</details>

*Exercise.* A measured system reads $x+y=2$ and
$x+1.001y=2.001+e$. Compute the sensitivity to the error $e$.

*Hint.* Subtract before dividing.

*Solution.* Subtraction gives $0.001y=0.001+e$. Thus $y=1+1000e$
and $x=1-1000e$. Even a small change in the second reading can move
the reconstructed unknowns considerably.

<details>
<summary>Lean 4 · nearlyParallel</summary>

~~~lean
theorem nearlyParallel (x y e : ℝ) (ha : x + y = 2)
    (hb : x + 1.001 * y = 2.001 + e) :
    x = 1 - 1000 * e ∧ y = 1 + 1000 * e := by
  constructor <;> linarith
~~~

</details>

<a id="ch-5"></a>

## 5. Workshop on finding the dominant mode

An update scales two independent coordinates by $a$ and $b$. A mode is a
nonzero direction preserved up to a scalar factor. To detect which mode
dominates, track the ratio of the second component to the first. This
is a two-coordinate version of power iteration.

*Scope.* The ratio requires a nonzero first coordinate and nonzero leading
factor $a$. We study a diagonal update in known coordinates. Accuracy in
a nearly defective basis requires additional analysis.

<details>
<summary>Lean 4 · advance</summary>

~~~lean
def advance (a x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => a * advance a x n
~~~

</details>

*Lemma.* The component after $n$ updates is $a^n x$.

*Proof.* At step zero the power is one. Multiplying $a^n x$ by $a$
adds one to the exponent, giving the induction step.

<details>
<summary>Lean 4 · powerLaw</summary>

~~~lean
lemma powerLaw (a x : ℝ) (n : ℕ) : advance a x n = a ^ n * x := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance, ih, pow_succ]
    ring
~~~

</details>

*Theorem.* The component ratio after $n$ steps is
$(b/a)^n(y/x)$.

*Proof.* Substitute the power law in the numerator and denominator.
Separate the quotient into the factors $b^n/a^n$ and $y/x$. The power
of a quotient equals the quotient of the corresponding powers.

<details>
<summary>Lean 4 · modeRatio</summary>

~~~lean
theorem modeRatio (a b x y : ℝ) (ha : a ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    advance a x n ≠ 0 ∧
    advance b y n / advance a x n = (b / a) ^ n * (y / x) := by
  rw [powerLaw, powerLaw, div_pow]
  exact ⟨mul_ne_zero (pow_ne_zero n ha) hx, (div_mul_div_comm _ _ _ _).symm⟩
~~~

</details>

*Example.* Equal initial components with $a=4$, $b=-2$ produce a
ratio $-1/8$ after three steps. A negative mode alternates in sign,
so an absolute ratio is more informative when testing decrease.

<details>
<summary>Lean 4 · alternatingMode</summary>

~~~lean
theorem alternatingMode : advance (-2) 1 3 / advance 4 1 3 = -1 / 8 := by
  norm_num [powerLaw]
~~~

</details>

*Exercise.* Can a larger $a$ rescue a run started with $x=0$?

*Hint.* Inspect the power law before taking any ratio.

*Solution.* Every iterate in the first coordinate remains exactly zero.
No increase in $a$ creates a missing mode. This failure is visible even
with perfect arithmetic.

<details>
<summary>Lean 4 · absentMode</summary>

~~~lean
theorem absentMode (a : ℝ) (n : ℕ) : advance a 0 n = 0 := by
  rw [powerLaw, mul_zero]
~~~

</details>

<a id="ch-6"></a>

## 6. Integrating from three readings

A flow meter records rate at the start, middle and end of a sampling
interval. Normalize time to $t\in[0,1]$. A linear interpolation between
endpoint rates $u,v$ assigns value $(1-t)u+tv$ at time $t$. Its area is
the trapezoid average $(u+v)/2$. A midpoint rule uses only the middle
reading. Simpson's rule averages one copy of each endpoint and four
copies of the midpoint.

*Scope.* We check the quadrature algebra on polynomial data. For the exact
area we use the single-variable power rule, which integrates $t^k$ from
zero to one to give $1/(k+1)$. On an interval of duration $H$ multiply
the normalized area by $H$. These certificates describe specified
polynomials, without assuming that arbitrary measured data follow them.

<details>
<summary>Lean 4 · chord, simpson</summary>

~~~lean
def chord (u v t : ℝ) : ℝ := (1 - t) * u + t * v

def simpson (f : ℝ → ℝ) : ℝ := (f 0 + 4 * f (1 / 2) + f 1) / 6
~~~

</details>

*Lemma.* Linear interpolation returns the data at both ends, and its
middle value is their arithmetic mean.

*Proof.* At either end one coefficient vanishes and the other equals one.
At the midpoint both coefficients are one half.

<details>
<summary>Lean 4 · chordChecks</summary>

~~~lean
lemma chordChecks (u v : ℝ) :
    chord u v 0 = u ∧ chord u v 1 = v ∧ chord u v (1 / 2) = (u + v) / 2 := by
  unfold chord
  constructor
  · ring
  · constructor <;> ring
~~~

</details>

*Example.* For $f(t)=t^2$ the midpoint estimate is $1/4$, while the
trapezoid estimate is $1/2$. Weighting the first twice as heavily yields
$(2/4+1/2)/3=1/3$, the exact area.

<details>
<summary>Lean 4 · quadraticMix</summary>

~~~lean
theorem quadraticMix :
    (2 * (1 / 2 : ℝ) ^ 2 + (0 ^ 2 + 1 ^ 2) / 2) / 3 = 1 / 3 := by
  norm_num
~~~

</details>

*Theorem.* The same combination integrates every cubic exactly.

*Proof.* Insert $a+bt+ct^2+dt^3$ at the three nodes. The weights on
$a$ sum to one. The factors of $b,c,d$ after division by six are
respectively $3/6$, $2/6$ and $(3/2)/6$. They coincide with the
power rule for the three remaining terms.

<details>
<summary>Lean 4 · cubicRule</summary>

~~~lean
theorem cubicRule (a b c d : ℝ) :
    simpson (fun t => a + b * t + c * t ^ 2 + d * t ^ 3) =
      a + b / 2 + c / 3 + d / 4 := by
  unfold simpson
  ring
~~~

</details>

*Exercise.* Apply one panel, then two equal panels, to $t^4$. How
much does the signed error change?

*Hint.* Each half has width $1/2$. Map its endpoints and midpoint back
to the original time coordinate.

*Solution.* One panel gives $5/24$, exceeding $1/5$ by $1/120$.
The two panels use times $0,1/4,1/2,3/4,1$ and give $77/384$,
exceeding $1/5$ by $1/1920$. The finer error is one sixteenth of
the coarse error for this test.

<details>
<summary>Lean 4 · quarticRefinement</summary>

~~~lean
theorem quarticRefinement :
    simpson (fun t => t ^ 4) - 1 / 5 = 1 / 120 ∧
    (simpson (fun t => (t / 2) ^ 4) + simpson (fun t => ((1 + t) / 2) ^ 4)) / 2 -
      1 / 5 = 1 / 1920 := by
  norm_num [simpson]
~~~

</details>

*Instrument check.* If every rate measurement is shifted by $e$, the
normalized estimate shifts by exactly $e$. The three perturbations enter
the numerator with weights $1,4,1$. Their sum is $6e$, cancelling the
denominator. Refining the calculation cannot remove this calibration bias.

<details>
<summary>Lean 4 · quadratureBias</summary>

~~~lean
theorem quadratureBias (f : ℝ → ℝ) (e : ℝ) :
    simpson (fun t => f t + e) = simpson f + e := by
  unfold simpson
  ring
~~~

</details>

<a id="ch-7"></a>

## 7. A time step for cooling

Write $u$ for temperature above ambient. A continuous decay model gives
a rate of change $-ku$ with $k>0$. The forward Euler update adds the
rate at the start times the duration $h$. Define $z=kh$. A step becomes
$u\mapsto(1-z)u$. We call it nonamplifying when the magnitude never
increases.

*Scope.* The test is for a scalar mode with constant nonnegative $z$.
Stability of this update and closeness to a true trajectory are different
questions. Here we prove the stability criterion and a perturbation bound.

<details>
<summary>Lean 4 · euler</summary>

~~~lean
def euler (z u : ℝ) : ℝ := u - z * u
~~~

</details>

*Lemma.* The change in the squared magnitude is $z(z-2)u^2$.

*Proof.* Squaring the update gives $u^2-2zu^2+z^2u^2$. Subtract
the input square and factor out $zu^2$.

<details>
<summary>Lean 4 · eulerBudget</summary>

~~~lean
lemma eulerBudget (z u : ℝ) :
    euler z u ^ 2 - u ^ 2 = z * (z - 2) * u ^ 2 := by
  unfold euler
  ring
~~~

</details>

*Theorem.* For nonnegative $z$, the squared magnitude cannot increase
for any input precisely when $z\le2$.

*Proof.* If all inputs pass the test, insert $u=1$. The budget becomes
$z(z-2)\le0$, ruling out $z>2$. Conversely, throughout the allowed
interval the first factor is nonnegative and the second nonpositive.
Multiplication by a square preserves the nonpositive sign.

<details>
<summary>Lean 4 · eulerStable</summary>

~~~lean
theorem eulerStable (z : ℝ) (hz : 0 ≤ z) :
    (∀ u : ℝ, euler z u ^ 2 ≤ u ^ 2) ↔ z ≤ 2 := by
  constructor
  · intro h
    have h₁ := h 1
    unfold euler at h₁
    nlinarith
  · intro h u
    apply sub_nonpos.mp
    rw [eulerBudget]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr h)) (sq_nonneg _)
~~~

</details>

*Example.* At $z=1.5$ an excess of eight becomes minus four and then
two. The magnitude shrinks despite the unphysical crossings of ambient
temperature. At $z=2$ the excess simply changes sign.

<details>
<summary>Lean 4 · overshoot</summary>

~~~lean
theorem overshoot :
    euler 1.5 8 = -4 ∧ euler 1.5 (euler 1.5 8) = 2 ∧ euler 2 8 = -8 := by
  norm_num [euler]
~~~

</details>

*Exercise.* Find the more restrictive condition ensuring that no
nonnegative initial excess becomes negative.

*Hint.* Check a unit initial excess first.

*Solution.* The test gives $1-z\ge0$. Conversely $z\le1$ makes
the factor $1-z$ nonnegative, which works for every nonnegative input.

<details>
<summary>Lean 4 · positiveCooling</summary>

~~~lean
theorem positiveCooling (z : ℝ) :
    (∀ u : ℝ, 0 ≤ u → 0 ≤ euler z u) ↔ z ≤ 1 := by
  constructor
  · intro h
    have h₁ := h 1 zero_le_one
    unfold euler at h₁
    linarith
  · intro h u hu
    unfold euler
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hu]
~~~

</details>

*Accumulated error.* Suppose an error sequence $E_n$ starts at zero.
Each step propagates the old error with a gain of magnitude at most one
and introduces a fresh error of magnitude at most $d$. Then
$|E_n|\le nd$.

*Proof.* The first bound is an equality. At the next step the triangle
inequality adds at most $d$ to the old magnitude. By induction this
gives $nd+d=(n+1)d$. No cancellation of rounding errors is guaranteed.

<details>
<summary>Lean 4 · errorGrowth</summary>

~~~lean
theorem errorGrowth (E R : ℕ → ℝ) (g d : ℝ) (hg : |g| ≤ 1)
    (h₀ : E 0 = 0) (step : ∀ i, E (i + 1) = g * E i + R i)
    (bound : ∀ i, |R i| ≤ d) (n : ℕ) :
    |E n| ≤ (n : ℝ) * d := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [step, Nat.cast_succ]
    calc
      _ ≤ |g * E n| + |R n| := abs_add_le _ _
      _ = |g| * |E n| + |R n| := by rw [abs_mul]
      _ ≤ 1 * |E n| + d := add_le_add (mul_le_mul_of_nonneg_right hg (abs_nonneg _)) (bound n)
      _ ≤ _ := by linarith
~~~

</details>

<a id="ch-8"></a>

## 8. Workshop on an oscillator that gains energy

For a unit oscillator position $x$ changes at rate $v$, while velocity
$v$ changes at rate $-x$. The diagnostic $S=x^2+v^2$ is twice the
mechanical energy. Under the differential model its rate is
$2xv+2v(-x)=0$. Compare two methods stepping forward by $h$.

*Scope.* The spring constant and mass are one. We check the discrete
conservation laws in exact arithmetic. Conservation of a diagnostic
alone does not certify that phase or period is accurate.

*Lemma.* Simultaneous forward Euler gives $X=x+hv$, $V=v-hx$.
It multiplies $S$ by $1+h^2$.

*Proof.* Expand both new squares. The two mixed terms containing $hxv$
cancel, leaving a copy of $S$ and another multiplied by $h^2$.

<details>
<summary>Lean 4 · oscillatorGain</summary>

~~~lean
lemma oscillatorGain (x v h : ℝ) :
    (x + h * v) ^ 2 + (v - h * x) ^ 2 = (1 + h ^ 2) * (x ^ 2 + v ^ 2) := by
  ring
~~~

</details>

*Example.* From $(1,0)$ with $h=1/2$, the first Euler state is
$(1,-1/2)$. Its diagnostic is $5/4$. A second step gives
$(3/4,-1)$ with diagnostic $25/16$. Even with exact arithmetic the
amplitude has grown.

<details>
<summary>Lean 4 · oscillatorTrial</summary>

~~~lean
theorem oscillatorTrial :
    (1:ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2 = 5 / 4 ∧
    (3 / 4 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 25 / 16 := by
  norm_num
~~~

</details>

*Theorem.* In the implicit midpoint method the two updates are
$X-x=h(V+v)/2$ and $V-v=-h(X+x)/2$. Every solution of these equations
preserves $S$.

*Proof.* Multiply the position equation by $X+x$ and the velocity
equation by $V+v$. The right sides cancel on addition. The left sides
give the two differences of squares, proving conservation.

<details>
<summary>Lean 4 · midpointEnergy</summary>

~~~lean
theorem midpointEnergy (x v X V h : ℝ) (hx : X - x = h * (V + v) / 2)
    (hv : V - v = -h * (X + x) / 2) : X ^ 2 + V ^ 2 = x ^ 2 + v ^ 2 := by
  linear_combination (X + x) * hx + (V + v) * hv
~~~

</details>

*Exercise.* Show that the implicit step really exists for every real
$h$, and give a formula that can be evaluated directly.

*Hint.* Clear both factors of two and eliminate $V$ first.

*Solution.* The two linear equations have diagonal coefficients two
and off-diagonal coefficients $-h,h$. The determinant $4+h^2$ is
strictly positive. The numerators after elimination are
$(4-h^2)x+4hv$ and $(4-h^2)v-4hx$. Divide each by the determinant
and substitute back to check both equations.

<details>
<summary>Lean 4 · midpointExists</summary>

~~~lean
theorem midpointExists (x v h : ℝ) :
    let X := ((4 - h ^ 2) * x + 4 * h * v) / (4 + h ^ 2)
    let V := ((4 - h ^ 2) * v - 4 * h * x) / (4 + h ^ 2)
    X - x = h * (V + v) / 2 ∧ V - v = -h * (X + x) / 2 := by
  dsimp
  have hd : 0 < 4 + h ^ 2 := by positivity
  constructor <;> field_simp <;> ring
~~~

</details>

*Alternative method.* A two-stage explicit Runge–Kutta step first estimates
a half-step using the initial rates and then uses those predicted rates for
the full step. Does this remove the drift?

*Solution.* The full state is $X=x+h(v-hx/2)$ and
$V=v-h(x+hv/2)$. Expansion cancels the terms of order two, but the
factor $1+h^4/4$ remains. This method still increases the diagnostic
for nonzero steps and nonzero states.

<details>
<summary>Lean 4 · explicitMidpointGain</summary>

~~~lean
theorem explicitMidpointGain (x v h : ℝ) :
    (x + h * (v - h * x / 2)) ^ 2 + (v - h * (x + h * v / 2)) ^ 2 =
      (1 + h ^ 4 / 4) * (x ^ 2 + v ^ 2) := by
  ring
~~~

</details>

<a id="ch-9"></a>

## 9. A plate with fixed boundary temperatures

A steady temperature $u(x,y)$ without internal heating satisfies the
Laplace equation $u_{xx}+u_{yy}=0$. The subscripts designate second
derivatives in the two coordinate directions. At a grid point separated by
$h$ from its four neighbors, approximate each second derivative by the
corresponding second difference divided by $h^2$.

*Scope.* Use a uniform square grid. The model is the resulting discrete
equation at an interior point. We test its behavior on specified fields
without assuming a global error bound for arbitrary boundary data.

<details>
<summary>Lean 4 · mean4</summary>

~~~lean
def mean4 (l r b t : ℝ) : ℝ := (l + r + b + t) / 4
~~~

</details>

*Lemma.* The second difference of the quadratic $ax^2+bx+c$ equals
$2ah^2$. Thus after dividing by $h^2$ for $h\ne0$ it yields the exact
second derivative.

*Proof.* Expand the polynomial at $x+h$ and $x-h$. The opposite linear
increments cancel. Subtracting twice its value at $x$ leaves only the
two copies of $ah^2$.

<details>
<summary>Lean 4 · secondDifference</summary>

~~~lean
lemma secondDifference (a b c x h : ℝ) :
    (a * (x + h) ^ 2 + b * (x + h) + c) -
      2 * (a * x ^ 2 + b * x + c) +
      (a * (x - h) ^ 2 + b * (x - h) + c) = 2 * a * h ^ 2 := by
  ring
~~~

</details>

*Theorem.* A node satisfies the discrete equation exactly when it is
the average of its four neighbors.

*Proof.* Multiply the sum of second differences divided by $h^2$ by
the nonzero square. The center enters twice with coefficient $-2$.
Move it to the right and divide by four. Reversing the steps gives
the original equation.

<details>
<summary>Lean 4 · balancedNode</summary>

~~~lean
theorem balancedNode (l r b t u h : ℝ) (hh : h ≠ 0) :
    ((l - 2 * u + r) + (b - 2 * u + t)) / h ^ 2 = 0 ↔
      u = mean4 l r b t := by
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hh)]
  unfold mean4
  constructor <;> intro <;> linarith
~~~

</details>

*Example.* The saddle $u=x^2-y^2$ solves the discrete equation exactly
for every nonzero spacing. The horizontal difference contributes $2h^2$
and the vertical one contributes $-2h^2$, so their sum vanishes.

<details>
<summary>Lean 4 · saddleField</summary>

~~~lean
theorem saddleField (x y h : ℝ) :
    mean4 ((x - h) ^ 2 - y ^ 2) ((x + h) ^ 2 - y ^ 2)
      (x ^ 2 - (y - h) ^ 2) (x ^ 2 - (y + h) ^ 2) = x ^ 2 - y ^ 2 := by
  unfold mean4
  ring
~~~

</details>

*Exercise.* An iteration replaces every interior value by the average
of its previous four neighbors. Can a single such update exceed a
known upper bound $M$ on all four values?

*Hint.* Add the four inequalities before dividing.

*Solution.* The numerator is at most $4M$. Dividing by four bounds the
new value by $M$. With neighbors $10,20,30,40$ the update is 25.

<details>
<summary>Lean 4 · jacobiUpper, jacobiTrial</summary>

~~~lean
theorem jacobiUpper (l r b t M : ℝ) (hl : l ≤ M) (hr : r ≤ M)
    (hb : b ≤ M) (ht : t ≤ M) : mean4 l r b t ≤ M := by
  unfold mean4
  linarith

theorem jacobiTrial : mean4 10 20 30 40 = 25 := by
  norm_num [mean4]
~~~

</details>

<a id="ch-10"></a>

## 10. Which temperatures can an explicit scheme create?

On a rod with diffusivity $D$, the rate of change of temperature is
$D$ times the second spatial derivative. Use grid spacing $h$, time
increment $k$ and $r=Dk/h^2$. With adjacent temperatures $l,u,v$,
forward Euler and the central second difference give a new central
temperature $u+r(l-2u+v)$.

*Scope.* Nonnegative $r$ describes forward diffusion. We test an
interior update and a periodic grid of three nodes. A periodic grid
connects its two ends so that no heat leaves through a boundary.

<details>
<summary>Lean 4 · diffuse</summary>

~~~lean
def diffuse (r l u v : ℝ) : ℝ := u + r * (l - 2 * u + v)
~~~

</details>

*Lemma.* The three coefficients of the update are $r,1-2r,r$.
Expanding shows that they sum to one. Writing the new value in this
form lets us compare it with a constant reference temperature.

<details>
<summary>Lean 4 · heatWeights</summary>

~~~lean
lemma heatWeights (r l u v : ℝ) :
    diffuse r l u v = r * l + (1 - 2 * r) * u + r * v := by
  unfold diffuse
  ring
~~~

</details>

*Theorem.* Every interval of temperatures is preserved by a step
with $0\le r\le1/2$.

*Proof.* Under these bounds each weight is nonnegative. Subtracting
the lower limit from the new reading gives a weighted sum of three
nonnegative gaps. For the upper limit use the gaps in the opposite
direction. Each sum is nonnegative.

<details>
<summary>Lean 4 · heatInterval</summary>

~~~lean
theorem heatInterval (r l u v a b : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1 / 2)
    (hl : a ≤ l ∧ l ≤ b) (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b) :
    a ≤ diffuse r l u v ∧ diffuse r l u v ≤ b := by
  have hw : 0 ≤ 1 - 2 * r := by linarith
  rw [heatWeights]
  constructor
  · linarith [mul_nonneg hr (sub_nonneg.mpr hl.1),
      mul_nonneg hw (sub_nonneg.mpr hu.1), mul_nonneg hr (sub_nonneg.mpr hv.1)]
  · linarith [mul_nonneg hr (sub_nonneg.mpr hl.2),
      mul_nonneg hw (sub_nonneg.mpr hu.2), mul_nonneg hr (sub_nonneg.mpr hv.2)]
~~~

</details>

*Example.* An isolated hot node with unit temperature between two zeros
has new temperature $1-2r$. Taking $r=0.6$ drives it to $-0.2$.
This example also shows that the upper restriction on $r$ is sharp
for preservation of nonnegative data.

<details>
<summary>Lean 4 · hotNode, unstableHeat</summary>

~~~lean
theorem hotNode : diffuse 0.6 0 1 0 = -0.2 := by
  norm_num [diffuse]

theorem unstableHeat (r : ℝ) (hr : 1 / 2 < r) : diffuse r 0 1 0 < 0 := by
  unfold diffuse
  linarith
~~~

</details>

*Exercise.* On a periodic ring of three equally weighted nodes, does
conservation of the sum guarantee that all readings remain nonnegative?

*Hint.* Add the three updates, then revisit the isolated hot node.

*Solution.* Each old temperature receives two exterior weights $r$
and one central weight $1-2r$. The total is one for every $r$.
Yet with input $(0,1,0)$ the central output is negative at $r=0.6$.
Conservation alone misses this failure.

<details>
<summary>Lean 4 · ringHeat</summary>

~~~lean
theorem ringHeat (r a b c : ℝ) :
    diffuse r c a b + diffuse r a b c + diffuse r b c a = a + b + c := by
  unfold diffuse
  ring
~~~

</details>

*Grid refinement.* If the spatial spacing is halved, which time step
keeps $r$ fixed?

*Solution.* The square of the new spacing is a quarter of the old
square. Reduce the time step to one quarter as well, so the factors
cancel in the ratio.

<details>
<summary>Lean 4 · refinedStep</summary>

~~~lean
theorem refinedStep (D k h : ℝ) (hh : h ≠ 0) :
    D * (k / 4) / (h / 2) ^ 2 = D * k / h ^ 2 := by
  field_simp
  ring
~~~

</details>

<a id="ch-11"></a>

## 11. Workshop on a stubborn alternating pattern

An even periodic grid can support alternating temperatures $u,-u,u,-u$.
Treat them as deviations from a common reference value. The discrete
second difference at the first node is $-4u$. Set $z=4r$.
Forward Euler uses the old amplitude, backward Euler uses the new
amplitude, and the Crank–Nicolson method uses their mean.

*Scope.* We analyze exactly this alternating mode of the periodic grid.
The tests concern magnitude and sign of a single mode. Boundary forcing
and contributions from other modes require separate treatment.

*Lemma.* The explicit factor for the alternating mode is $1-4r$.
Both neighbors have the opposite value. Substituting gives
$u+r(-u-2u-u)$ and collecting terms proves the formula.

<details>
<summary>Lean 4 · checkerboard</summary>

~~~lean
lemma checkerboard (r u : ℝ) :
    diffuse r (-u) u (-u) = (1 - 4 * r) * u := by
  unfold diffuse
  ring
~~~

</details>

*Theorem.* The backward equation $U-u=-zU$ and averaged equation
$V-u=-z(V+u)/2$ have solutions
$U=u/(1+z)$ and $V=(2-z)u/(2+z)$, uniquely determined for $z\ge0$.

*Proof.* Collect the new amplitudes on the left. The coefficients
$1+z$ and $2+z$ are positive, so division is reversible. The resulting
equivalences give both existence by substitution and uniqueness.

<details>
<summary>Lean 4 · backwardEquation, averagedEquation</summary>

~~~lean
theorem backwardEquation (z u U : ℝ) (hz : 0 ≤ z) :
    U - u = -z * U ↔ U = u / (1 + z) := by
  rw [eq_div_iff (by positivity : 1 + z ≠ 0)]
  constructor <;> intro <;> linarith

theorem averagedEquation (z u V : ℝ) (hz : 0 ≤ z) :
    V - u = -z * (V + u) / 2 ↔ V = (2 - z) * u / (2 + z) := by
  rw [eq_div_iff (by positivity : 2 + z ≠ 0)]
  constructor <;> intro <;> linarith
~~~

</details>

*Theorem.* Both implicit methods have nonincreasing squared amplitude
for every nonnegative $z$.

*Proof.* Multiply the backward balance by $2U$. Rearranging gives
$U^2-u^2=-2zU^2-(U-u)^2$. For the averaged method multiply by $V+u$.
Then $V^2-u^2=-z(V+u)^2/2$. All terms on the two right sides are
nonpositive.

<details>
<summary>Lean 4 · backwardBudget, averagedBudget</summary>

~~~lean
theorem backwardBudget (z u U : ℝ) (hz : 0 ≤ z) (ha : U - u = -z * U) :
    U ^ 2 ≤ u ^ 2 := by
  have he : U ^ 2 - u ^ 2 = -2 * z * U ^ 2 - (U - u) ^ 2 := by
    linear_combination 2 * U * ha
  linarith [mul_nonneg hz (sq_nonneg U), sq_nonneg (U - u)]

theorem averagedBudget (z u V : ℝ) (hz : 0 ≤ z)
    (ha : V - u = -z * (V + u) / 2) : V ^ 2 ≤ u ^ 2 := by
  have he : V ^ 2 - u ^ 2 = -z * (V + u) ^ 2 / 2 := by
    linear_combination (V + u) * ha
  linarith [mul_nonneg hz (sq_nonneg (V + u))]
~~~

</details>

*Example.* With $r=1$, hence $z=4$, start from unit amplitude.
The explicit factor is $-3$. Backward Euler gives $1/5$, while the
averaged step gives $-1/3$. Only the backward step both reduces
magnitude and retains sign for this sample.

<details>
<summary>Lean 4 · schemeComparison</summary>

~~~lean
theorem schemeComparison :
    diffuse 1 (-1) 1 (-1) = -3 ∧ (1:ℝ) / (1 + 4) = 1 / 5 ∧
      (2 - 4 : ℝ) / (2 + 4) = -1 / 3 := by
  norm_num [diffuse]
~~~

</details>

*Exercise.* At what parameter does the averaged method first remove
a positive alternating amplitude in one step, and when does it reverse
its sign?

*Hint.* Isolate the numerator in the fraction for $V$.

*Solution.* At $z=2$ the numerator vanishes, so the next amplitude
is zero. Above two the numerator is strictly negative and the denominator
strictly positive. The test distinguishes reduction of magnitude from
faithful decay of a positive signal.

<details>
<summary>Lean 4 · averagedThreshold, reversedMode</summary>

~~~lean
theorem averagedThreshold (u : ℝ) :
    (2 - 2) * u / (2 + 2) = 0 := by
  norm_num

theorem reversedMode (u z : ℝ) (hu : 0 < u) (hz : 2 < z) :
    (2 - z) * u / (2 + z) < 0 := by
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hz) hu) (by linarith)

~~~

</details>
