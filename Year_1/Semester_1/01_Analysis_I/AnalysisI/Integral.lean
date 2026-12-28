import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped Topology Real

namespace AnalysisI.Integral

/-!
# 01. Adding thin strips

If a pump delivers fluid at rate f(t), the product of a short time and a
sampled rate approximates the delivered amount. Split the unit interval into
n equal pieces. For the rate f(t) = t the left samples are i/n, with i
running from zero through n − 1. Each strip has width 1/n. Its contribution
is i/n².

A finite sum over range n includes zero and excludes n. As n grows without
bound the width shrinks to zero. A sequence tends to L if every positive
tolerance eventually contains all later terms within that distance of L.

**Scope.** We prove convergence for this particular sampling rule. General
integration below uses the interval integral on the real line.
-/

/-!
**Lemma.** Twice the sum of indices from zero through n − 1 is n(n − 1),
interpreted over the reals.

**Proof.** The empty sum gives the formula at zero. Adding the next index n
adds 2n to the doubled sum. The previous answer n(n − 1) plus 2n is n(n + 1),
which is exactly the formula for the next size.
-/
lemma index_sum (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * (n - 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-!
**Example.** For positive n, the left strip sum equals 1/2 − (1/2)/n.

**Proof.** Pull the common divisor n² out of the sum. Replace the sum of
indices by n(n − 1)/2. Cancel one factor of n and split the numerator.
The missing amount is exactly half a strip width.
-/
theorem left_strips (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, (i : ℝ) / (n : ℝ)^2) = 1/2 - (1/2)/(n : ℝ) := by
  rw [← Finset.sum_div]
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  <;> nlinarith [index_sum n]

/-!
**Exercise.** Show that the left sums converge to one half.

**Hint.** A sequence limit is unchanged if finitely many starting terms are ignored.

**Solution.** The constant half remains fixed. Given any positive tolerance ε,
choose n greater than 1/(2ε). Then the missing amount is below ε. The Lean
limit law for a constant divided by n implements that estimate.
-/
theorem strip_limit :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (i : ℝ) / (n : ℝ)^2)
      atTop (𝓝 (1/2 : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ) - (1/2)/(n : ℝ)) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1/2 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (left_strips n hn).symm

/-!
# 02. Direction and additivity

For a continuous rate, the definite integral is the limit of signed strip
sums as the largest width tends to zero. Mathlib gives the same value by
integrating with respect to ordinary length. On a forward interval a to b
its convention includes the right endpoint and discards the left. A single
point has length zero, so that choice has no effect on a continuous rate.

An oriented integral reverses sign when the endpoints are exchanged. This
convention makes it possible to track change even on a trip that doubles back.

**Scope.** We use continuous rates for addition. The reversal identity follows
from the definition of oriented integration.
-/

/-!
**Lemma.** For any real-valued integrand, reversing the bounds negates the integral.

**Proof.** The oriented definition subtracts the backward contribution from
the forward contribution. Swapping the bounds exchanges the two terms and
therefore negates the difference.
-/
lemma reverse_bounds (f : ℝ → ℝ) (a b : ℝ) :
    (∫ t in b..a, f t) = -(∫ t in a..b, f t) :=
  intervalIntegral.integral_symm a b

/-!
**Theorem.** For a continuous f and any three endpoints, integrating from a
to b and then b to c gives the same total as going directly from a to c.

**Proof.** If the middle endpoint lies between the others, split the interval
into adjacent pieces and add the contributions. Otherwise the extra piece is
traversed in both directions and cancels. Continuity guarantees both integrals exist.
-/
theorem join_intervals (f : ℝ → ℝ) (hf : Continuous f) (a b c : ℝ) :
    (∫ t in a..b, f t) + (∫ t in b..c, f t) = ∫ t in a..c, f t :=
  intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-!
**Workshop.** A constant rate r is integrated from two to nine and then back
to five. Determine the net result.

**Hint.** Remove the detour before computing either integral.

**Solution.** Additivity joins the pieces into the interval from two to five.
The oriented length is three. Each strip has height r, giving a total of 3r.
-/
theorem detour (r : ℝ) :
    (∫ _ in (2 : ℝ)..9, r) + (∫ _ in (9 : ℝ)..5, r) = 3*r := by
  rw [join_intervals (fun _ => r) continuous_const, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-!
# 03. Differentiating an accumulation

The derivative is the limit of output changes divided by the corresponding
nonzero input changes. HasDerivAt F d x expresses existence of this limit with
value d. An antiderivative of f is a function with derivative f. Integration
from a fixed origin constructs one when f is continuous.

The fundamental theorem of calculus also runs in reverse. If a known function
has the required derivative, two endpoint values suffice to evaluate the integral.

**Scope.** We use the two fundamental theorem results for continuous real
rates, supplied by Mathlib. Continuity on the full real line simplifies the domain checks.
-/

/-!
**Theorem.** The derivative at b of the integral of a continuous f from a
to a moving upper endpoint is f(b).

**Proof.** The numerator in the difference quotient reduces by additivity to
the integral from b to b + h. Subtract f(b) from its average value. For
sufficiently small steps, continuity makes every sampled difference smaller
than any prescribed tolerance, so the average error also tends to zero.
-/
theorem read_rate (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun u => ∫ t in a..u, f t) (f b) b :=
  (hf.integral_hasStrictDerivAt a b).hasDerivAt

/-!
**Theorem.** If F has continuous derivative f, its endpoint difference
F(b) − F(a) equals the integral of f from a to b.

**Proof.** Subtract the accumulation starting at a from F. The preceding
theorem gives derivative zero for the difference. By the mean value theorem
the difference is constant, and evaluating it at a gives F(a). Rearrange at b.
-/
theorem endpoint_change (F f : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t, HasDerivAt F (f t) t) (a b : ℝ) :
    (∫ t in a..b, f t) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hf.intervalIntegrable _ _)

/-!
**Exercise.** Integrate 2t between arbitrary real endpoints a and b.

**Hint.** Which polynomial has derivative 2t?

**Solution.** The square function has derivative 2t by the power rule. Its
derivative is continuous, so subtract the two endpoint squares in order.
-/
theorem double_ramp (a b : ℝ) :
    (∫ t in a..b, 2*t) = b^2 - a^2 := by
  apply endpoint_change (fun t => t^2) (fun t => 2*t) (continuous_const.mul continuous_id)
  intro t
  simpa using hasDerivAt_pow 2 t

/-!
# 04. Between curves and across slices

The area between two ordered curves is the integral of their height
difference. For a solid described by planar slices perpendicular to an
axis, integrating the cross-sectional area over that axis gives its volume.
In either case a short strip or slab supplies the approximation.

For powers the natural-number exponent counts the factors. The derivative
of the next power gives the desired integrand after dividing by that new exponent.

**Scope.** We calculate the stated area and volume integrals. The geometric
interpretation assumes the usual slicing rule and, for disks, area π times radius squared.
-/

/-!
**Theorem.** For a natural exponent n the integral of t to the power n is
the change of the next power divided by n + 1.

**Proof.** Differentiate the power n + 1 and divide by its positive exponent.
The result is the continuous function t to the power n, so endpoint evaluation applies.
The denominator stays nonzero even for n = 0.
-/
theorem power_integral (n : ℕ) (a b : ℝ) :
    (∫ t in a..b, t^n) = (b^(n+1) - a^(n+1)) / ((n : ℝ)+1) :=
  integral_pow n

/-!
**Example.** The area between t and t² on the unit interval is 1/6.

**Proof.** The gap t(1 − t) is nonnegative on this interval. Both functions
are continuous, so subtract their integrals. The first is 1/2 and the
second is 1/3, giving a difference of 1/6.
-/
theorem curved_strip :
    (∫ t in (0 : ℝ)..1, t - t^2) = 1/6 := by
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
    (intervalIntegral.intervalIntegrable_pow 2)]
  norm_num [integral_id, integral_pow]

/-!
**Workshop.** The cross section of a cone at height t above its tip is a
disk of radius t. Integrate its area from zero to height h. For a physical cone, h ≥ 0 and the base radius is h.

**Hint.** Pull π out of the integral and integrate a square.

**Solution.** Each disk contributes area πt². The power rule gives h³/3
between zero and h. Restoring π gives πh³/3, a third of the cylinder with
the same base and height.
-/
theorem cone_volume (h : ℝ) :
    (∫ t in (0 : ℝ)..h, Real.pi * t^2) = Real.pi * h^3 / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  <;> ring

/-!
# 05. Substitution and changing direction

To recognize a substitution, look for a pattern g(f(t)) multiplied by the
rate at which f is changing. The chain rule says this is the derivative of
an antiderivative of g evaluated at f(t). Changing variables therefore
changes both endpoints as well as the integrand.

**Scope.** We take g continuous and f continuously differentiable everywhere.
The substitution formula is oriented, so f can reverse direction.
-/

/-!
**Theorem.** If f has continuous derivative v and g is continuous, integrate
g(f(t))v(t) from a to b by integrating g from f(a) to f(b).

**Proof.** Let G be the accumulation of g from zero. It has derivative g.
By the chain rule G composed with f has derivative g(f(t))v(t).
Evaluate its endpoint difference and use additivity to combine the two accumulations.
-/
theorem change_variable (f v g : ℝ → ℝ) (a b : ℝ)
    (hd : ∀ t, HasDerivAt f (v t) t) (hv : Continuous v) (hg : Continuous g) :
    (∫ t in a..b, g (f t) * v t) = ∫ u in f a..f b, g u :=
  intervalIntegral.integral_comp_mul_deriv (fun t _ => hd t) hv.continuousOn hg

/-!
**Example.** The integral of exp(t²) times 2t from zero to b equals exp(b²) − 1.

**Proof.** Substitute the square of t. Its derivative supplies the factor 2t.
The new lower endpoint is zero and the upper one is b². The exponential
is its own antiderivative, with value one at zero.
-/
theorem exponential_substitution (b : ℝ) :
    (∫ t in (0 : ℝ)..b, Real.exp (t^2) * (2*t)) = Real.exp (b^2) - 1 := by
  have h : ∀ t : ℝ, HasDerivAt (fun u => u^2) (2*t) t :=
    fun t => by simpa using hasDerivAt_pow 2 t
  rw [change_variable (fun t => t^2) (fun t => 2*t) Real.exp 0 b h
    (continuous_const.mul continuous_id) Real.continuous_exp, integral_exp]
  norm_num

/-!
**Exercise.** Integrate g(t²) times 2t from −b to b for a continuous g.

**Hint.** Compare the transformed endpoints before looking for a formula for g.

**Solution.** Both endpoints square to b². Substitution gives an integral
with identical limits, which is zero. The signed contributions cancel even
though the square function runs through some values twice.
-/
theorem folded_path (g : ℝ → ℝ) (hg : Continuous g) (b : ℝ) :
    (∫ t in (-b)..b, g (t^2) * (2*t)) = 0 := by
  have h : ∀ t : ℝ, HasDerivAt (fun u => u^2) (2*t) t :=
    fun t => by simpa using hasDerivAt_pow 2 t
  rw [change_variable (fun t => t^2) (fun t => 2*t) g (-b) b h
    (continuous_const.mul continuous_id) hg, neg_sq, intervalIntegral.integral_same]

/-!
# 06. Moving a derivative

Integration by parts is useful when one factor becomes simpler upon
differentiation and another has an accessible antiderivative. Its boundary
term is essential. Forgetting the lower endpoint can change even the sign
of a definite integral.

**Scope.** Both functions have continuous derivatives on the real line.
The example uses the exponential as a function equal to its own derivative.
-/

/-!
**Theorem.** If u has rate p and v has rate q, integrate uq by subtracting
the integral of pv from the endpoint change of uv.

**Proof.** The product rule gives the derivative of uv as pv + uq. Integrate
both sides. The left side becomes the endpoint difference. Split the integral
of the sum by linearity and isolate the term with q.
-/
theorem transfer_rate (u v p q : ℝ → ℝ) (a b : ℝ)
    (du : ∀ t, HasDerivAt u (p t) t) (dv : ∀ t, HasDerivAt v (q t) t)
    (hp : Continuous p) (hq : Continuous q) :
    (∫ t in a..b, u t * q t) = u b * v b - u a * v a - (∫ t in a..b, p t * v t) :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => du t) (fun t _ => dv t) (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)

/-!
**Example.** From zero to b the integral of t exp(t) is (b − 1)exp(b) + 1.

**Proof.** Choose u(t) = t and v(t) = exp(t). Their derivatives are one and
exp(t). The boundary term is b exp(b) and the remaining integral is exp(b) − 1.
Subtract and collect the exponential terms.
-/
theorem exponential_moment (b : ℝ) :
    (∫ t in (0 : ℝ)..b, t * Real.exp t) = (b-1) * Real.exp b + 1 := by
  have h := transfer_rate (fun t => t) Real.exp (fun _ => 1) Real.exp 0 b
    (fun t => hasDerivAt_id' t) Real.hasDerivAt_exp continuous_const Real.continuous_exp
  simp only [one_mul, zero_mul, sub_zero, integral_exp, Real.exp_zero] at h
  rw [h]
  ring

/-!
**Exercise.** Find the exact integral of t exp(t) from zero to one.

**Hint.** Evaluate the previous result before approximating exp(1).

**Solution.** At b = 1 the coefficient of exp(1) vanishes. The constant
term from evaluating at zero survives, leaving exactly one.
-/
theorem exponential_unit_moment : (∫ t in (0 : ℝ)..1, t * Real.exp t) = 1 := by
  rw [exponential_moment]
  ring

/-!
# 07. Trigonometric averages

For a continuous signal on a positive time interval, its mean is its
integral divided by the duration. A signal alternating between positive
and negative values can have a small mean. Squaring the signal before
averaging measures its size without cancellation.

We use radians. The number π is the angle of a half turn, and sine vanishes
at both ends of that half turn. The derivatives of sine and cosine are
cosine and negative sine, respectively.

**Scope.** These computations use the elementary trigonometric identities
and derivatives on the real line. The final average is over a half turn.
-/

/-!
**Example.** The integral of sine from zero to π is two.

**Proof.** An antiderivative is negative cosine. At π its value is one, while
at zero its value is negative one. Subtract the initial value to get two.
-/
theorem sine_arch : (∫ t in (0 : ℝ)..Real.pi, Real.sin t) = 2 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi]
  norm_num

/-!
**Theorem.** From zero to b the integral of the square of sine equals
(b − sin(b)cos(b))/2.

**Proof.** The derivative of sin(t)cos(t) is cos²(t) − sin²(t). Replacing
cos²(t) by 1 − sin²(t) gives 1 − 2sin²(t). Integrate and solve for the
unknown integral, using sin(0) = 0.
-/
theorem sine_energy (b : ℝ) :
    (∫ t in (0 : ℝ)..b, Real.sin t ^ 2) = (b - Real.sin b * Real.cos b) / 2 := by
  rw [integral_sin_sq, Real.sin_zero]
  ring

/-!
**Exercise.** Compute the mean square of sine over a half turn.

**Hint.** Evaluate the boundary term before dividing by the duration.

**Solution.** The sine at π is zero, so the integral reduces to π/2.
Divide by the positive duration π. The mean square is 1/2.
-/
theorem mean_square_sine :
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 2) / Real.pi = 1/2 := by
  rw [sine_energy, Real.sin_pi, zero_mul, sub_zero, div_eq_iff Real.pi_ne_zero]
  ring

/-!
# 08. Unpacking rational rates

A product of two linear factors in the denominator suggests splitting
a rate into simpler fractions. One can verify the split by multiplying
through by the common denominator. Each reciprocal then integrates to
a logarithm on a positive interval.

A logarithm measures a ratio. Multiplying both bounds by the same positive
factor leaves the integral of the reciprocal unchanged.

**Scope.** The calculation stays away from poles. No integral through
a singularity is assigned a value by cancellation.
-/

/-!
**Lemma.** For positive t, the reciprocal of t(t + 1) equals 1/t − 1/(t + 1).

**Proof.** Both factors are positive. Multiplying through by their product
changes the right side to (t + 1) − t and the left side to one.
-/
lemma split_rate (t : ℝ) (ht : 0 < t) :
    1 / (t * (t + 1)) = 1 / t - 1 / (t + 1) := by
  have hp : 0 < t + 1 := by linarith
  field_simp
  <;> ring

/-!
**Theorem.** For positive a and b, integrating 1/t between them gives log(b/a).

**Proof.** The logarithm has derivative 1/t throughout the interval. Its
endpoint difference is log(b) − log(a), equal to the logarithm of the ratio
because both arguments are positive.
-/
theorem logarithmic_rate (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, 1 / t) = Real.log (b/a) :=
  integral_one_div_of_pos ha hb

/-!
**Workshop.** Integrate 1 divided by t(t + 1) from one to two.

**Hint.** Use the split rate and translate the bounds of the second integral by one.

**Solution.** The first reciprocal contributes log(2). After translation the
second contributes log(3/2). Subtract them in that order. Both terms are
continuous on the original interval, which justifies splitting the integral.
-/
theorem rational_strip :
    (∫ t in (1 : ℝ)..2, 1 / (t * (t + 1))) = Real.log 2 - Real.log (3/2) := by
  have ht : ∀ t ∈ Set.uIcc (1:ℝ) 2, 0 < t := by
    intro t h
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at h
    exact lt_of_lt_of_le zero_lt_one h.1
  have h₁ : IntervalIntegrable (fun t : ℝ => 1 / t) volume 1 2 :=
    intervalIntegral.intervalIntegrable_one_div (f := fun t => t)
      (fun t h => (ht t h).ne') continuousOn_id
  have h₂ : IntervalIntegrable (fun t : ℝ => 1 / (t + 1)) volume 1 2 :=
    intervalIntegral.intervalIntegrable_one_div (f := fun t => t + 1)
      (fun t h => (add_pos (ht t h) zero_lt_one).ne') (continuous_id.add continuous_const).continuousOn
  calc
    _ = ∫ t in (1 : ℝ)..2, 1 / t - 1 / (t + 1) :=
      intervalIntegral.integral_congr (fun t h => split_rate t (ht t h))
    _ = _ := by
      rw [intervalIntegral.integral_sub h₁ h₂,
        intervalIntegral.integral_comp_add_right (fun t : ℝ => 1 / t) 1,
        logarithmic_rate 1 2 (by norm_num) (by norm_num),
        logarithmic_rate (1+1) (2+1) (by norm_num) (by norm_num)]
      norm_num

/-!
# 09. Work and balance

Work along a straight path is the integral of the component of force in
the direction of increasing position. Changing the path orientation changes
the sign of the work. For a thin rod, integrating linear density gives mass.
Integrating position times density gives the first moment about the origin.

The center of mass is the moment divided by the total mass. A rod with more
mass near one end should balance closer to that end.

**Scope.** We adopt one-dimensional work and center-of-mass formulas as the
physical model. The proofs evaluate the integrals and their ratios.
-/

/-!
**Theorem.** The work of a stretching force kx from extension a to b
is k(b² − a²)/2.

**Proof.** Pull the stiffness k out of the integral. The remaining integrand
is x with antiderivative x²/2. Evaluate and multiply by the stiffness.
-/
theorem stretching_work (k a b : ℝ) :
    (∫ x in a..b, k*x) = k * (b^2 - a^2) / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-!
**Example.** A unit rod with density x at position x has mass 1/2 and
first moment 1/3.

**Proof.** The density integral is the area of a unit right triangle.
For the moment, multiply x by the density x. Integrating x² gives the
difference of cubes divided by three, hence 1/3.
-/
theorem rod_measurements :
    (∫ x in (0 : ℝ)..1, x) = 1/2 ∧ (∫ x in (0 : ℝ)..1, x*x) = 1/3 := by
  constructor
  · norm_num [integral_id]
  · simp_rw [← sq]
    norm_num [integral_pow]

/-!
**Exercise.** Locate the balance point of the rod and show that it lies
to the right of the midpoint.

**Hint.** Distinguish the moment in the numerator from the mass in the denominator.

**Solution.** Divide one third by one half. This gives two thirds.
The difference from one half is one sixth, positive as expected for
density increasing to the right.
-/
theorem balance_point :
    (∫ x in (0 : ℝ)..1, x*x) / (∫ x in (0 : ℝ)..1, x) = 2/3 ∧ (1/2 : ℝ) < 2/3 := by
  rw [rod_measurements.1, rod_measurements.2]
  norm_num

/-!
# 10. Measuring quadrature error

Quadrature replaces an integral by a weighted sum of a few function values.
On a single interval the trapezoid estimate is its width times the average
of the endpoint heights. The midpoint estimate is its width times the
height halfway across.

A formula can be tested on a simple curve before it is trusted on a complex
signal. Comparing the exact errors also suggests a better weighting.

**Scope.** We analyze a single panel on the square function. No estimate for
a general smooth integrand is assumed from this test.
-/

/-!
**Lemma.** On the interval from zero to h the trapezoid estimate for x²
minus its integral equals h³/6.

**Proof.** The endpoint heights are zero and h². Their mean multiplied
by h gives h³/2. Subtracting the exact value h³/3 leaves h³/6.
-/
lemma trapezoid_error (h : ℝ) :
    h * (0^2 + h^2) / 2 - (∫ x in (0 : ℝ)..h, x^2) = h^3/6 := by
  rw [integral_pow]
  norm_num
  <;> ring

/-!
**Example.** The midpoint estimate minus the same integral is −h³/12.

**Proof.** The midpoint height is h²/4, so the estimate is h³/4.
Subtract the integral h³/3. The resulting error has the opposite sign
and half the magnitude of the trapezoid error.
-/
theorem midpoint_error (h : ℝ) :
    h * (h/2)^2 - (∫ x in (0 : ℝ)..h, x^2) = -(h^3)/12 := by
  rw [integral_pow]
  norm_num
  <;> ring

/-!
**Workshop.** Form one third of the trapezoid estimate plus two thirds
of the midpoint estimate. Prove that this gives the exact integral of x².

**Hint.** Subtract the same integral from each estimate and combine the errors.

**Solution.** The weighted error is h³/18 − h³/18, which vanishes.
The weights add to one, so combining the exact terms leaves one copy of
the desired integral.
-/
theorem mixed_quadrature (h : ℝ) :
    (h * (0^2 + h^2) / 2 + 2 * (h * (h/2)^2)) / 3 = ∫ x in (0 : ℝ)..h, x^2 := by
  linarith [trapezoid_error h, midpoint_error h]

/-!
# 11. Moving a boundary to infinity

To integrate from zero to infinity, first stop at a finite cutoff b.
The improper integral is the limit of these finite totals as b grows
without bound. This order matters. Direct substitution of an infinite
endpoint into a real function would be meaningless.

The decaying pulse exp(−t) has initial value one. It gives a model where
one can calculate both the truncated total and its tail exactly.

**Scope.** We use the limit definition of an improper integral with one
unbounded endpoint. The pulse is continuous at the finite endpoint.
-/

/-!
**Lemma.** Integrating exp(−t) from zero to b gives 1 − exp(−b).

**Proof.** Reflect the variable by setting u = −t. The reversal of bounds
absorbs the negative sign. Integrate exp(u) from −b to zero, then use exp(0) = 1.
-/
lemma pulse_cutoff (b : ℝ) :
    (∫ t in (0 : ℝ)..b, Real.exp (-t)) = 1 - Real.exp (-b) := by
  rw [intervalIntegral.integral_comp_neg Real.exp, neg_zero, integral_exp, Real.exp_zero]

/-!
**Theorem.** The improper integral of this pulse from zero to infinity is one.

**Proof.** The exponential of the negative cutoff tends to zero as the
cutoff increases. Subtracting that vanishing quantity from one shows
that the finite totals converge to one.
-/
theorem pulse_total :
    Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, Real.exp (-t)) atTop (𝓝 1) := by
  simp_rw [pulse_cutoff]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero

/-!
**Exercise.** Stop at time log(10). What fraction of the full unit total
is still missing?

**Hint.** A negative exponent gives the reciprocal of the positive exponential.

**Solution.** The missing amount is exp(−log(10)). Take the reciprocal of
exp(log(10)) = 10. Exactly one tenth remains.
-/
theorem pulse_tail :
    1 - (∫ t in (0 : ℝ)..Real.log 10, Real.exp (-t)) = 1/10 := by
  rw [pulse_cutoff, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-!
# 12. Summing a train of pulses

A series adds contributions indexed by the natural numbers. A partial sum
of length n uses terms from zero through n − 1. Its limit, when it exists,
is the sum in the usual sequence sense. Lean's HasSum sums over all finite
subsets. For the nonnegative geometric series the two views agree.

Suppose the first pulse contributes one unit and each new pulse is r times
its predecessor. The term with index i contributes r raised to the power i.

**Scope.** The finite identity allows any real ratio. For the infinite sum
we assume a nonnegative ratio strictly below one.
-/

/-!
**Lemma.** Multiply the first n geometric terms added together by 1 − r.
The product is one minus the nth power of r.

**Proof.** Subtract r times the finite sum from itself. The shifted sum
has exactly the same interior powers, so all of those cancel and only
the two boundary terms remain. The empty case gives zero on both sides.
-/
lemma geometric_balance (r : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, r^i) * (1-r) = 1 - r^n :=
  geom_sum_mul_neg r n

/-!
**Theorem.** For a nonnegative ratio r below one the whole geometric
series has sum 1/(1 − r).

**Proof.** At zero all terms beyond the first vanish. Otherwise the powers
of r tend to zero since the reciprocal grows by a fixed factor greater than
one. Divide the finite identity by 1 − r and take the limit. Because every
term is nonnegative, finite subsets are bounded above by long enough initial
sums and converge to the same value.
-/
theorem pulse_series (r : ℝ) (hr : 0 ≤ r) (hs : r < 1) :
    HasSum (fun i : ℕ => r^i) (1/(1-r)) := by
  rw [one_div]
  exact hasSum_geometric_of_lt_one hr hs

/-!
**Workshop.** If the ratio is one half, prove the total is two and compute
the missing amount after four pulses.

**Hint.** Four pulses use the exponents zero, one, two and three.

**Solution.** Substitution gives one divided by one half, or two. The four
terms add to fifteen eighths. The difference from two is exactly one eighth.
-/
theorem four_pulses :
    HasSum (fun i : ℕ => (1/2 : ℝ)^i) 2 ∧
    2 - (∑ i ∈ Finset.range 4, (1/2 : ℝ)^i) = 1/8 := by
  constructor
  · have h := pulse_series (1/2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · norm_num [Finset.sum_range_succ]

/-!
# 13. A series with a certified error

A power series uses powers of a variable and a coefficient for each exponent.
In the exponential series the coefficient of degree n is the reciprocal of
n factorial, the product of the integers from one to n with empty product one.
Factorials force later terms to shrink quickly at any fixed real input.

A numerical approximation needs a bound on the omitted tail. The linear
Taylor approximation to exp(x) is 1 + x. We will certify a tolerance for it
without approximating the value of the exponential itself.

**Scope.** The series identity holds at every real input. Our elementary
tail estimate is restricted to absolute inputs at most one.
-/

/-!
**Theorem.** Summing the terms x to the power n divided by n factorial,
starting at zero, gives exp(x).

**Proof.** The real exponential is defined by the convergent exponential
series. For fixed x, once n + 1 exceeds twice the absolute value of x, the
next absolute term is at most half the present one. A geometric bound
makes the tail summable. The library's series theorem identifies this
sum with the real exponential.
-/
theorem exponential_series (x : ℝ) :
    HasSum (fun n : ℕ => x^n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-!
**Theorem.** If the absolute value of x is at most one, the error in
approximating exp(x) by 1 + x is at most x² in absolute value.

**Proof.** Remove the terms of degrees zero and one. For each degree n
from two onward, the absolute power is at most x² and the factorial is
at least two raised to n − 1. The reciprocal bounds sum to one by the
geometric formula. The triangle inequality gives the estimate.
-/
theorem linear_tail (x : ℝ) (hx : |x| ≤ 1) : |Real.exp x - (1+x)| ≤ x^2 := by
  rw [← sub_sub]
  exact Real.abs_exp_sub_one_sub_id_le hx

/-!
**Exercise.** Give a certified absolute error for using 1.01 to estimate
the exponential at 0.01.

**Hint.** Express the decimal inputs as exact fractions first.

**Solution.** The input is one hundredth, inside the allowed interval.
Adding one gives 101/100. Squaring one hundredth gives the error bound
1/10000. No rounded exponential values are used.
-/
theorem decimal_certificate :
    |Real.exp (1/100) - 101/100| ≤ 1/10000 := by
  have h := linear_tail (1/100) (by norm_num)
  norm_num at h
  exact h

end AnalysisI.Integral
