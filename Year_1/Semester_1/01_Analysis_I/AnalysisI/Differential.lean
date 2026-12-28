import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology

namespace AnalysisI.Differential

/-!
# 01. Calibrating a scale

An instrument takes an input x and displays a reading y. A function assigns one reading
to each allowed input. Its inverse, when available, recovers the input from the reading.
We start with a scale whose gain is m and whose zero reading is b. The rule is y = mx + b.

All variables here are real numbers. To test a formula, substitute the whole expression
for its argument. To prove two functions equal, check their outputs at an arbitrary input.
A useful way to spot a faulty calibration is to compare two readings.

**Scope.** The instrument model is exact. Only inversion needs a nonzero gain.
-/

/-!
**Lemma.** Changing the input from x to x + h changes the display by mh, independently of b.

**Proof.** Distribute m across the sum. The two copies of mx and the two copies of b
cancel in the difference, leaving just the contribution from h.
-/
lemma affine_change (m b x h : ℝ) :
    (m * (x + h) + b) - (m * x + b) = m * h := by
  ring

/-!
**Theorem.** If the gain is nonzero, a reading y comes from x exactly when
x = (y − b)/m. Thus this formula is the inverse on the entire real line.

**Proof.** Subtract b from the display equation and divide by m. Conversely,
multiply the proposed inverse equation by m and add b. Both operations are
reversible because the gain is nonzero.
-/
theorem affine_inverse (m b x y : ℝ) (hm : m ≠ 0) :
    m * x + b = y ↔ x = (y - b) / m := by
  rw [eq_div_iff hm, mul_comm x m, eq_sub_iff_add_eq]

/-!
**Exercise.** Two readings at inputs one and three are five and eleven.
Determine both constants.

**Hint.** Subtract the first reading from the second before solving for the offset.

**Solution.** The input change of two produces six units, so twice the gain is six.
The gain is three. Putting this into the first equation leaves an offset of two.
-/
theorem two_readings (m b : ℝ) (h₁ : m * 1 + b = 5) (h₂ : m * 3 + b = 11) :
    m = 3 ∧ b = 2 := by
  constructor <;> linarith

/-!
# 02. The slope of a chord

For a graph of f, the line through two distinct points is a secant. Its slope is
the output change divided by the input change. Take f(x) = x². A sliding secant
will let us see a derivative before we have a definition of one.

A useful habit is to separate the numerator identity from the division. An
identity valid even at h = 0 can explain why a quotient has a removable gap.

**Scope.** In every ordinary difference quotient we require distinct inputs.
-/

/-!
**Lemma.** The increment of the square at x over a step h is h(2x + h).

**Proof.** Expand (x + h)² into x² + 2xh + h². Remove x² and factor out h.
-/
lemma square_increment (x h : ℝ) : (x + h)^2 - x^2 = h * (2 * x + h) := by
  ring

/-!
**Theorem.** For a nonzero step, the forward slope of the square is exactly 2x + h.

**Proof.** Replace the numerator by the preceding factorization. Cancel h against
the denominator. The remaining term h is the exact error relative to 2x.
-/
theorem square_secant (x h : ℝ) (hn : h ≠ 0) :
    ((x + h)^2 - x^2) / h = 2*x + h := by
  rw [square_increment, mul_div_cancel_left₀ _ hn]

/-!
**Workshop.** Measure at x + h and x − h instead. Show that this symmetric
secant has slope 2x for every nonzero h.

**Hint.** The horizontal separation is twice the step. Keep the signs on the cross terms.

**Solution.** The expansions have the same x² and h² terms. Subtraction gives
4xh, and division by 2h leaves 2x. Here symmetry removes the entire forward error.
-/
theorem centered_square (x h : ℝ) (hn : h ≠ 0) :
    ((x + h)^2 - (x - h)^2) / (2*h) = 2*x := by
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn)).2
  ring

/-!
# 03. Filling a hole by a limit

A limit L at a is a target that f approaches. Given any positive tolerance ε, we
must find a positive radius δ so that every nonzero distance from a below δ
gives an output within ε of L. The punctured neighborhood symbol 𝓝[≠] a excludes a.
Lean writes convergence as Tendsto, with the input and target neighborhoods last.

Continuity at a requires convergence to f(a), including the point itself.
At positive infinity a lower threshold replaces the small radius. Both definitions
permit us to reuse the limit laws for sums and products.

**Scope.** We work with finite real target values. The last problem lets the input grow without bound.
-/

/-!
**Theorem.** As a nonzero h approaches zero, the forward square slope approaches 2x.

**Proof.** On the punctured neighborhood the preceding secant rule replaces the
quotient by 2x + h. Its distance from 2x is exactly the absolute value of h,
so δ = ε works. In Lean this last limit follows by adding a constant to the identity.
-/
theorem square_slope_limit (x : ℝ) :
    Tendsto (fun h : ℝ => ((x + h)^2 - x^2) / h) (𝓝[≠] 0) (𝓝 (2*x)) := by
  have ht : Tendsto (fun h : ℝ => 2*x + h) (𝓝[≠] 0) (𝓝 (2*x)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := 2*x)).add
        (show Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hn
  exact (square_secant x h hn).symm

/-!
**Example.** The extended slope h ↦ 2x + h is continuous everywhere.

**Proof.** The identity and a constant are continuous. Their sum has the same
input differences as the identity, so moving h by less than ε suffices.
-/
theorem filled_slope_continuous (x : ℝ) : Continuous (fun h : ℝ => 2*x + h) :=
  continuous_const.add continuous_id

/-!
**Exercise.** A reading at positive time t has the form b + k/t. What value
does it approach as time grows?

**Hint.** Separate the constant offset from the vanishing reciprocal.

**Solution.** The reciprocal of t tends to zero because any positive tolerance
eventually exceeds 1/t. Multiply this limit by k and add b to obtain b.
-/
theorem settling_reading (b k : ℝ) :
    Tendsto (fun t : ℝ => b + k / t) atTop (𝓝 b) := by
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using
    (tendsto_const_nhds (x := b)).add
      ((tendsto_const_nhds (x := k)).mul
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)))

/-!
# 04. From tangents to rules

The derivative at x is the limit of the forward slopes as nonzero steps tend
to zero. A tangent line through the point has this slope. HasDerivAt f d x
asserts existence and gives the value d. Thus a proof of this proposition is
stronger than just assigning a value to a numerical derivative operator.

The sum rule adds derivatives because differences distribute over sums.
Multiplying the output by a constant scales every secant by that constant.

**Scope.** These are two-sided derivatives. All formulas here hold at every real input.
-/

/-!
**Theorem.** The square function has derivative 2x at x.

**Proof.** Write division by h as multiplication by the reciprocal of h.
This is the slope criterion for a derivative, and the preceding punctured limit supplies it.
-/
theorem square_rate (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [smul_eq_mul, div_eq_inv_mul] using square_slope_limit x

/-!
**Lemma.** For differentiable functions f and g with rates p and q at x,
the product has rate p g(x) + f(x) q.

**Proof.** Insert and subtract f(x)g(x + h) in the product increment. The quotient
splits into the secant of f times g(x + h) and f(x) times the secant of g.
Differentiability gives continuity of g, so taking limits yields the claimed sum.
-/
lemma product_rate (f g : ℝ → ℝ) (x p q : ℝ)
    (hf : HasDerivAt f p x) (hg : HasDerivAt g q x) :
    HasDerivAt (fun t => f t * g t) (p*g x + f x*q) x :=
  hf.mul hg

/-!
**Exercise.** Differentiate the calibration ax² + bx + c at an arbitrary x.

**Hint.** A constant shift disappears from every numerator.

**Solution.** The first term contributes a times 2x. The second contributes b,
since its slope is b at every step. The final constant contributes zero.
-/
theorem quadratic_rate (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ => a*t^2 + b*t + c) (2*a*x + b) x := by
  have hl := (hasDerivAt_id' x).const_mul b
  exact ((((square_rate x).const_mul a).add hl).add_const c).congr_deriv (by ring)

/-!
# 05. Composing motions

A composite g ∘ f runs an intermediate reading through another function.
If f is differentiable at x then f(x + h) = f(x) + ph + r(h), where r(h)/h tends
to zero. This description of a derivative survives even when the intermediate
reading repeats its previous value.

We measure angles in radians. The unit circle gives the familiar elementary
rates for sine and cosine, respectively cosine and negative sine. In the next
two computations the input angle changes at its own rate.

**Scope.** We use the elementary trigonometric derivatives supplied by Mathlib.
-/

/-!
**Theorem.** If f has rate p at x and g has rate q at f(x), the composite
has rate qp at x.

**Proof.** Let k be the change in f. The change in g is qk plus k times an
error tending to zero, with the error defined to be zero when k vanishes.
Divide by h. Since k/h tends to p and k tends to zero, the product of k/h
with the error vanishes. The surviving limit is qp.
-/
theorem chain_rate (f g : ℝ → ℝ) (x p q : ℝ)
    (hf : HasDerivAt f p x) (hg : HasDerivAt g q (f x)) :
    HasDerivAt (fun t => g (f t)) (q*p) x :=
  hg.comp x hf

/-!
**Example.** A signal sin(t²) has rate cos(x²) times 2x at time x.

**Proof.** Its phase is the square function. Apply the chain rule with the
cosine of the current phase as the outer rate and the square rate as the inner one.
-/
theorem sweeping_phase (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (t^2)) (Real.cos (x^2) * (2*x)) x :=
  (square_rate x).sin

/-!
**Exercise.** Find the derivative of cos(ωt + φ) for constant angular speed ω
and initial phase φ.

**Hint.** Keep the minus sign from the cosine derivative separate from the speed.

**Solution.** The affine phase changes at rate ω. Multiply that by negative sine
of the phase. If ω is zero the result correctly vanishes for every phase.
-/
theorem oscillating_signal (ω φ x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (ω*t + φ)) (-ω * Real.sin (ω*x + φ)) x := by
  exact ((((hasDerivAt_id' x).const_mul ω).add_const φ).cos).congr_deriv (by ring)

/-!
# 06. Growth and relative change

The real exponential exp is the positive function with unit value at zero
whose derivative equals itself. Its inverse on positive numbers is log.
A relative rate divides an instantaneous change by the current level.
This is useful for comparing samples of different initial sizes.

**Scope.** We use positive inputs to the logarithm and the standard exponential
and logarithm derivatives. Signed rates permit both growth and decay.
-/

/-!
**Theorem.** A sample A exp(kt) has derivative k times its current value.

**Proof.** The inner function kt has slope k. The chain rule multiplies the
exponential by this slope, and scaling by A preserves that factor k.
-/
theorem exponential_rate (A k x : ℝ) :
    HasDerivAt (fun t : ℝ => A * Real.exp (k*t)) (k * (A * Real.exp (k*x))) x := by
  exact ((((hasDerivAt_id' x).const_mul k).exp).const_mul A).congr_deriv (by ring)

/-!
**Lemma.** If f has positive value and rate p at x, log composed with f has
rate p/f(x).

**Proof.** At a positive number y the derivative of log is 1/y. Evaluate it at
f(x), multiply by p, and rewrite the product as a quotient.
-/
lemma relative_rate (f : ℝ → ℝ) (p x : ℝ) (h : HasDerivAt f p x) (hf : 0 < f x) :
    HasDerivAt (fun t => Real.log (f t)) (p / f x) x :=
  h.log hf.ne'

/-!
**Workshop.** Evaluate the derivative of log(t² + 1) everywhere. Explain
why no exceptional real input is needed.

**Hint.** Check the argument before invoking the derivative rule.

**Solution.** Every square is nonnegative, so t² + 1 is positive. Its derivative
is 2t. Dividing this by the argument gives 2t/(t² + 1).
-/
theorem log_quadratic (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (t^2 + 1)) (2*x / (x^2 + 1)) x := by
  exact ((square_rate x).add_const 1).log (by nlinarith [sq_nonneg x])

/-!
# 07. Constraints and related rates

A point (u(t), v(t)) can be described by a constraint instead of an explicit
formula for either coordinate. On a circle centered at the origin the squared
distance u² + v² stays fixed. The derivative of that sum measures whether
motion has a component away from the center.

In a related-rates problem, differentiate the relation while the coordinates
are still functions. Only then substitute the measurements at the instant of interest.

**Scope.** We assume the coordinate derivatives exist and the constraint holds
throughout a neighborhood of the instant. One isolated measurement would be insufficient.
-/

/-!
**Theorem.** Suppose u and v have rates p and q at x, and u² + v² equals
a constant C near x. Then u(x)p + v(x)q = 0.

**Proof.** The chain rule gives the squared-distance rate 2u(x)p + 2v(x)q.
The constraint gives the same function a zero rate near x. Uniqueness of
the derivative equates the two rates. Divide by two.
-/
theorem radial_constraint (u v : ℝ → ℝ) (x p q C : ℝ)
    (hu : HasDerivAt u p x) (hv : HasDerivAt v q x)
    (hr : ∀ᶠ t in 𝓝 x, u t ^ 2 + v t ^ 2 = C) :
    u x * p + v x * q = 0 := by
  have hc : HasDerivAt (fun t => u t ^ 2 + v t ^ 2) 0 x :=
    (hasDerivAt_const x C).congr_of_eventuallyEq hr
  have he := ((square_rate (u x)).comp x hu).add ((square_rate (v x)).comp x hv)
  have heq : 2 * u x * p + 2 * v x * q = 0 := he.unique hc
  linarith

/-!
**Example.** If the velocity of a point with coordinates (a,b) is (p,q)
and ap + bq vanishes, then a nonzero b determines q as −ap/b.

**Proof.** Move ap to the other side. Commuting the factors in bq permits
division by b. At b = 0 this division would lose the vertical tangent case.
-/
theorem recover_vertical_rate (a b p q : ℝ) (hb : b ≠ 0) (h : a*p + b*q = 0) :
    q = -(a*p) / b := by
  rw [eq_div_iff hb]
  linarith

/-!
**Workshop.** A ladder of length five slides along a floor and a vertical wall.
Its foot is three units from the wall and moving outward at speed two.
Its top is four units high. Find the vertical rate q.

**Hint.** Use the squared length near the observation time, then substitute three and four.

**Solution.** The foot and top coordinates satisfy the circle constraint
with C = 25. Insert the measured data into the radial equation. This gives
6 + 4q = 0, so q = −3/2. The negative sign records downward motion.
-/
theorem sliding_ladder (u v : ℝ → ℝ) (x q : ℝ)
    (hu : HasDerivAt u 2 x) (hv : HasDerivAt v q x)
    (hr : ∀ᶠ t in 𝓝 x, u t ^ 2 + v t ^ 2 = 25) (ha : u x = 3) (hb : v x = 4) :
    q = -3/2 := by
  have h := radial_constraint u v x 2 q 25 hu hv hr
  rw [ha, hb] at h
  linarith

/-!
# 08. Velocity and acceleration

Position, velocity and acceleration are successive readings of a motion and
its first two derivatives. They have different units. For a clock in seconds
and position in meters, a velocity has units of meters per second and an
acceleration has units of meters per second squared.

We study the polynomial path s(t) = (a/2)t² + ut + s₀. Its coefficients
encode the initial conditions. A turning time is a candidate for an extreme
position, which can be tested by comparing heights directly.

**Scope.** The path is stipulated. Interpreting an interval of it as unconstrained
vertical flight presumes a constant downward acceleration and no collisions.
-/

/-!
**Theorem.** The velocity of the polynomial path at x is ax + u.

**Proof.** Substitute a/2 as the leading coefficient in the quadratic rule.
Multiplying twice the coefficient by x gives ax. The initial position disappears.
-/
theorem velocity (a u s₀ x : ℝ) :
    HasDerivAt (fun t : ℝ => a/2*t^2 + u*t + s₀) (a*x + u) x :=
  (quadratic_rate (a/2) u s₀ x).congr_deriv (by ring)

/-!
**Example.** The velocity function t ↦ at + u has acceleration a everywhere.

**Proof.** Differentiating the linear part returns its coefficient. The
constant u has no effect on a difference of two velocity readings.
-/
theorem acceleration (a u x : ℝ) :
    HasDerivAt (fun t : ℝ => a*t + u) a x :=
  (((hasDerivAt_id' x).const_mul a).add_const u).congr_deriv (by ring)

/-!
**Exercise.** Consider the height −5t² + 20t + 1. Prove that at t = 2 its
velocity is zero and every height is at most 21.

**Hint.** Complete the square after differentiating.

**Solution.** The rate −10t + 20 is zero at two. Subtract the height from 21
to obtain 5(t − 2)², which is nonnegative. At two the difference vanishes.
-/
theorem highest_point (t : ℝ) :
    HasDerivAt (fun s : ℝ => -5*s^2 + 20*s + 1) 0 2 ∧
    -5*t^2 + 20*t + 1 ≤ 21 ∧ -5*(2:ℝ)^2 + 20*2 + 1 = 21 := by
  refine ⟨(quadratic_rate (-5) 20 1 2).congr_deriv (by norm_num), ?_, by norm_num⟩
  nlinarith [sq_nonneg (t-2)]

/-!
# 09. The mean value bridge

An instrument continuously records f on a closed interval from a to b.
The average rate uses just its two endpoint readings. The mean value theorem
connects this pair of readings to a single derivative inside the interval.

Here Icc a b denotes the closed interval, including both endpoints. Ioo a b
omits them. The notation c ∈ Ioo a b therefore gives both strict inequalities.
The function v records the instantaneous rate.

**Scope.** We assume a precedes b, continuity through both endpoints and
differentiability only in the interior. We use Rolle's theorem for the existence step.
-/

/-!
**Theorem.** At some interior point c, the change in f equals v(c) times
the interval length.

**Proof.** Subtract the line through the endpoint readings from the graph.
The residual is continuous, differentiable inside, and zero at both ends.
By Rolle's theorem it has an interior zero derivative. Thus v(c) is the
slope of that line. Multiply by the positive interval length.
-/
theorem mean_change (f v : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (v x) x) :
    ∃ c ∈ Ioo a b, f b - f a = v c * (b-a) := by
  obtain ⟨c, hmem, h⟩ := exists_hasDerivAt_eq_slope f v hab hc hd
  exact ⟨c, hmem, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h).symm⟩

/-!
**Theorem.** If every interior rate is at most M, the total increase is
at most M(b − a).

**Proof.** Select the point from the mean value theorem. Its rate is at most M.
Multiplying by the positive length preserves order. Replace the product by
the measured endpoint change.
-/
theorem rate_ceiling (f v : ℝ → ℝ) (a b M : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (v x) x)
    (hm : ∀ x ∈ Ioo a b, v x ≤ M) :
    f b - f a ≤ M * (b-a) := by
  obtain ⟨c, hmem, h⟩ := mean_change f v a b hab hc hd
  rw [h]
  exact mul_le_mul_of_nonneg_right (hm c hmem) (sub_nonneg.mpr hab.le)

/-!
**Exercise.** A tank receives at most three liters per minute between minutes
two and seven. Under the continuity and rate assumptions, can its level rise
by sixteen liters?

**Hint.** Apply the rate ceiling to the actual elapsed time.

**Solution.** The elapsed time is five minutes. Multiply by three to obtain
the upper bound fifteen liters. A rise of sixteen would exceed that bound.
-/
theorem tank_limit (f v : ℝ → ℝ) (hc : ContinuousOn f (Icc 2 7))
    (hd : ∀ x ∈ Ioo 2 7, HasDerivAt f (v x) x)
    (hm : ∀ x ∈ Ioo 2 7, v x ≤ 3) : f 7 - f 2 ≤ 15 := by
  have h := rate_ceiling f v 2 7 3 (by norm_num) hc hd hm
  linarith

/-!
# 10. Designing for a maximum

A rectangular frame has side lengths x and s − x. Fixing their sum fixes
the perimeter at 2s. The area A(x) = x(s − x) is now a function of one
variable. Its derivative proposes a design, while an exact difference of
areas certifies the optimum and quantifies the cost of a small error.

**Scope.** For a physical frame s is positive and x lies between zero and s.
Our polynomial comparison holds for all real x and s.
-/

/-!
**Lemma.** The area derivative is s − 2x at x.

**Proof.** The first factor grows at unit rate and the second shrinks at
unit rate. Apply the product rule to obtain (s − x) − x.
-/
lemma area_rate (s x : ℝ) : HasDerivAt (fun t : ℝ => t * (s-t)) (s-2*x) x := by
  have h := (hasDerivAt_id' x).const_sub s
  exact ((hasDerivAt_id' x).mul h).congr_deriv (by ring)

/-!
**Theorem.** The area is at most s²/4, with equality exactly for x = s/2.

**Proof.** The derivative vanishes at the proposed midpoint. The gap between
s²/4 and the area expands to (x − s/2)². A square is nonnegative, and it
vanishes exactly when its base vanishes. This proves both optimality and uniqueness.
-/
theorem best_frame (s x : ℝ) :
    x*(s-x) ≤ s^2/4 ∧ (x*(s-x) = s^2/4 ↔ x = s/2) := by
  have h : s^2/4 - x*(s-x) = (x - s/2)^2 := by ring
  constructor
  · linarith [sq_nonneg (x - s/2)]
  · constructor
    · intro he
      have hz : (x - s/2)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro he
      rw [he]
      ring

/-!
**Workshop.** A perimeter of forty gives a target side of ten. If one side
is too long by e while the other is too short by e, how much area is lost?

**Hint.** Compare against the area of the square and use the difference of squares.

**Solution.** Multiply (10 + e) by (10 − e). The terms linear in e cancel,
leaving 100 − e². The loss is precisely e², so halving the error quarters the loss.
-/
theorem tolerance_loss (e : ℝ) :
    100 - (10+e)*(10-e) = e^2 ∧ (e/2)^2 = e^2/4 := by
  constructor <;> ring

/-!
# 11. Tangent errors and Newton steps

A tangent predicts an output change by multiplying the derivative by the
input step. To assess the prediction, subtract it from the exact change.
For a polynomial this remainder is accessible by direct expansion.

Newton's method solves a different problem with the same line. To locate
a zero of f, find the zero of the tangent at the current guess. For f(x) =
x² − A the proposed update is x − (x² − A)/(2x).

**Scope.** The calculations describe exact remainders and a single update.
A convergence claim about every starting guess would require additional estimates.
-/

/-!
**Example.** For the cubic the error after the linear change 3x²h is
3xh² + h³. After also including the quadratic term only h³ remains.

**Proof.** Multiply (x + h) by its square. Collect terms according to the
power of h, then remove the constant, linear and finally quadratic terms.
-/
theorem cubic_remainder (x h : ℝ) :
    (x+h)^3 - x^3 - 3*x^2*h = 3*x*h^2 + h^3 ∧
    (x+h)^3 - x^3 - 3*x^2*h - 3*x*h^2 = h^3 := by
  constructor <;> ring

/-!
**Lemma.** If the current guess is nonzero, the Newton update for x² − A
is the arithmetic mean of x and A/x.

**Proof.** Use the common denominator 2x. Subtracting x² − A from 2x²
leaves x² + A. Split this numerator to recover the mean.
-/
lemma newton_average (x A : ℝ) (hx : x ≠ 0) :
    x - (x^2-A)/(2*x) = (x + A/x)/2 := by
  field_simp
  ring

/-!
**Exercise.** Suppose r² = A. Find the signed error of the new guess
in terms of the old error x − r.

**Hint.** Put the updated guess and r over the common denominator 2x.

**Solution.** The numerator becomes x² + r² − 2xr, which is the square of
the old error. Thus the new error is (x − r)²/(2x). A small denominator
can still make this large.
-/
theorem newton_error (x A r : ℝ) (hx : x ≠ 0) (hr : r^2 = A) :
    x - (x^2-A)/(2*x) - r = (x-r)^2/(2*x) := by
  rw [newton_average x A hx, ← hr]
  field_simp
  ring

/-!
# 12. Reconstructing a signal

An antiderivative of v is a function F whose derivative is v. Recovering a
signal from its rate requires a baseline reading. A constant shift is
invisible to differentiation, and the mean value theorem shows that on an
interval it is the only ambiguity.

**Scope.** Our comparison uses a fixed closed interval with two distinct
endpoints. A disconnected observation set could have a separate baseline on each component.
-/

/-!
**Lemma.** Adding a constant to an antiderivative preserves its derivative at x.

**Proof.** In each difference the same constant is added twice with opposite
signs. Hence the difference quotient and its limit are unchanged.
-/
lemma shift_primitive (F : ℝ → ℝ) (x p C : ℝ) (hf : HasDerivAt F p x) :
    HasDerivAt (fun t => F t + C) p x :=
  hf.add_const C

/-!
**Theorem.** If two continuous signals have the same interior rate, their
difference at the right endpoint equals their difference at the left endpoint.

**Proof.** Form the continuous difference of the two signals. Its derivative
is the common rate minus itself, hence zero. The mean value theorem gives
a change of zero times the interval length. Rearrangement yields the endpoint identity.
-/
theorem same_rate_offset (F G v : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt F (v x) x)
    (dg : ∀ x ∈ Ioo a b, HasDerivAt G (v x) x) :
    F b - G b = F a - G a := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun t => F t - G t) 0 x :=
    fun x hx => ((df x hx).sub (dg x hx)).congr_deriv (sub_self _)
  obtain ⟨c, _, h⟩ := mean_change (fun t => F t - G t) (fun _ => 0)
    a b hab (hf.sub hg) hd
  exact sub_eq_zero.mp (h.trans (zero_mul _))

/-!
**Workshop.** An unknown continuous signal has rate 2t between times zero
and three. It begins at four. Recover the reading at three.

**Hint.** Use the square function as a comparison signal. It has a convenient zero.

**Solution.** The square function has exactly the required rate. Its initial
value is zero, so the unknown signal exceeds it by four. This difference
persists at time three. The required reading is nine plus four, or thirteen.
-/
theorem recover_signal (F : ℝ → ℝ) (hc : ContinuousOn F (Icc 0 3))
    (hd : ∀ t ∈ Ioo 0 3, HasDerivAt F (2*t) t) (h₀ : F 0 = 4) : F 3 = 13 := by
  have h := same_rate_offset F (fun t => t^2) (fun t => 2*t) 0 3
    (by norm_num) hc (continuous_id.pow 2).continuousOn hd (fun t _ => square_rate t)
  norm_num [h₀] at h
  linarith

end AnalysisI.Differential
