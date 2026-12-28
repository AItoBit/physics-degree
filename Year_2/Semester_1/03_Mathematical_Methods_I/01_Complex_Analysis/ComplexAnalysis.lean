import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Complex Set Metric Filter InnerProductSpace
open scoped Topology Real ComplexConjugate

namespace ComplexAnalysis

/-!
# Complex Analysis

A wave amplitude has two real coordinates. A law written in one complex variable
can tie those coordinates together so tightly that measurements near a single
point determine the law everywhere. We start by learning the arithmetic of
rotations and end by reconstructing functions from local data.

Read ℝ as the ordered real line, ℂ as the complex plane, and ℕ as the counting
numbers beginning at zero. A statement with free parameters holds for every
choice satisfying its listed assumptions. Each calculation below is accompanied
by a proof term that Lean checks with Mathlib. The prose supplies the argument
and identifies the analytic principles used in that calculation.

## 1. A coordinate system for rotations

Write z = x + iy, where i² = −1. The ordered pair (x,y) specifies z uniquely.
Products follow by distribution using i² = −1. Conjugation reverses the sign
of y. The squared norm is x² + y², and the norm is its nonnegative square root.

**Scope.** These are identities on the whole plane, including the origin.
-/

/-!
**Lemma.** Multiplication on the right by i sends (x,y) to (−y,x).

**Proof.** The real contribution is x times zero minus y times one. The imaginary
contribution is x times one plus y times zero. This gives the two coordinates
of a counterclockwise quarter turn.
-/
lemma rotate (z : ℂ) : (z * I).re = -z.im ∧ (z * I).im = z.re := by
  simp

/-!
**Theorem.** A complex number times its conjugate is its squared norm, embedded
as a real number in the complex plane.

**Proof.** Expand (x + iy)(x − iy). The two imaginary terms cancel, and
−i²y² contributes y² to the real part. Thus the coordinates are (x² + y²,0).
-/
theorem mirror_product (z : ℂ) : z * conj z = (normSq z : ℂ) := by
  apply Complex.ext <;> simp [normSq_apply]
  ring

/-!
**Example.** Squaring 1 + i gives 2i.

**Proof.** The two unit squares have opposite signs and the cross term is twice i.
This doubles the angle while squaring the length.
-/
theorem diagonal : (1 + I)^2 = 2 * I := by
  rw [add_sq, I_sq]
  ring

/-!
**Exercise.** A sensor reports the same amplitude after a quarter turn. Which
amplitudes are possible?

**Hint.** Equate the coordinates one at a time.

**Solution.** The rotation rule forces x = −y and y = x. Adding the equations
gives 2x = 0, then y = 0. Conversely the origin is fixed under multiplication.
-/
theorem fixed_quarter_turn (z : ℂ) : z * I = z ↔ z = 0 := by
  constructor
  · intro h
    have hr := (rotate z).1
    have hi := (rotate z).2
    rw [h] at hr hi
    apply Complex.ext <;> simp only [zero_re, zero_im] <;> linarith
  · rintro rfl
    simp

/-!
## 2. Fractional maps and their exceptional points

A fractional map sends z to (az+b)/(cz+d). Its determinant is ad−bc.
The denominator specifies the finite points where division has a geometric
meaning. Lean assigns a total value to division, so the domain assumptions
are part of the mathematical work.

**Scope.** We work in the finite chart of the plane and use a nonzero determinant
for injectivity. Values at poles are excluded.
-/

noncomputable def frac (a b c d z : ℂ) := (a*z + b) / (c*z + d)

/-!
**Lemma.** Cross multiplication at two arguments factors through the determinant.

**Proof.** Expand both products. The terms aczw and bd cancel in the difference.
Group the remaining terms as ad(z−w) and −bc(z−w).
-/
lemma cross (a b c d z w : ℂ) :
    (a*z+b)*(c*w+d) - (a*w+b)*(c*z+d) = (a*d-b*c)*(z-w) := by
  ring

/-!
**Theorem.** Any two admissible inputs of a fractional map with nonzero
determinant are equal if their images are equal.

**Proof.** Clear the two nonzero denominators. The difference of the cross
products vanishes, so the lemma gives a zero product. Its determinant factor
cannot vanish. Thus z−w = 0, which recovers the input.
-/
theorem recover_input (a b c d z w : ℂ) (hd : a*d-b*c ≠ 0)
    (hz : c*z+d ≠ 0) (hw : c*w+d ≠ 0)
    (h : frac a b c d z = frac a b c d w) : z = w := by
  unfold frac at h
  have e := sub_eq_zero.mpr ((div_eq_div_iff hz hw).mp h)
  rw [cross] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd)

/-!
**Example.** A vanishing determinant can collapse every admissible point to 2.

**Proof.** For coefficients 2, 2, 1, 1 the numerator is exactly twice z + 1.
Cancellation is legal whenever z + 1 is nonzero.
-/
theorem collapse (z : ℂ) (hz : z + 1 ≠ 0) : frac 2 2 1 1 z = 2 := by
  unfold frac
  rw [one_mul, div_eq_iff hz]
  ring

/-!
**Exercise.** Invert the map w = (z−1)/(z+1) under the conditions z+1 ≠ 0
and 1−w ≠ 0.

**Hint.** Bring all terms containing z to the left.

**Solution.** Multiplying by z+1 gives wz+w = z−1. Rearranging gives
z(1−w) = 1+w. Divide by the second nonzero denominator to get the answer.
-/
theorem inverse_chart (z w : ℂ) (hz : z+1 ≠ 0) (hw : 1-w ≠ 0)
    (h : w = (z-1)/(z+1)) : z = (1+w)/(1-w) := by
  rw [eq_div_iff hz] at h
  rw [eq_div_iff hw]
  linear_combination -h

/-!
## 3. Phase, exponential and the principal logarithm

The exponential sends x + iy to exp(x)(cos y + i sin y). A nonzero number has a
positive radius and many angles differing by full turns. The principal logarithm
takes the real logarithm of the radius and selects the angle in (−π,π].

**Scope.** Logarithmic recovery of the input requires this strip. Operations on
the branch boundary here are value calculations, without derivative claims.
-/

/-!
**Lemma.** Exponentials of opposite arguments multiply to one.

**Proof.** The exponential addition law follows by multiplying its absolutely
convergent power series and grouping terms by total degree. Here the sum of
the arguments is zero, whose exponential is one.
-/
lemma opposite_phases (z : ℂ) : exp z * exp (-z) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

/-!
**Theorem.** Two numbers in the principal strip having the same exponential
are equal.

**Proof.** On that strip the selected angle is already the given imaginary
part. The logarithm of the positive radius recovers the real part. Apply this
left inverse to the given equality and simplify on each side.
-/
theorem strip_injective (z w : ℂ) (hz : -Real.pi < z.im) (hz' : z.im ≤ Real.pi)
    (hw : -Real.pi < w.im) (hw' : w.im ≤ Real.pi) (h : exp z = exp w) : z = w := by
  simpa only [log_exp hz hz', log_exp hw hw'] using congrArg log h

/-!
**Example.** The principal logarithm of the product of two negative units
differs from the sum of their principal logarithms by −2πi.

**Proof.** The product is one and has principal angle zero. Each negative
unit has principal angle π and radius one. Subtracting the angles gives −2π.
-/
theorem lost_turn : log ((-1 : ℂ)*(-1)) - (log (-1) + log (-1)) =
    -2 * Real.pi * I := by
  rw [neg_mul_neg, one_mul, log_one, log_neg_one]
  ring

/-!
**Exercise.** Construct a square root of any nonzero z using its logarithm.

**Hint.** Halve the entire logarithm, including its real part.

**Solution.** Multiplication of two copies of exp(log(z)/2) adds the arguments
to log(z). Exponentiation restores both the radius and the angle of z.
-/
theorem half_phase (z : ℂ) (hz : z ≠ 0) : exp (log z / 2) ^ 2 = z := by
  rw [sq, ← exp_add, add_halves, exp_log hz]

/-!
## 4. The complex derivative

A derivative a at z means f(z+h) = f(z) + ah + r(h) with ‖r(h)‖/‖h‖ tending
to zero as h tends to zero through nonzero complex increments. The linear
part uses the same multiplier in every direction. A function is holomorphic
on an open set if this derivative exists at every point there. An entire
function is holomorphic throughout the plane.

**Scope.** We use pointwise derivatives. The two first-order expansions in
a composition are taken at different base points.
-/

/-!
**Lemma.** The derivative of z² at z is 2z.

**Proof.** Subtract z² from (z+h)². The remainder after 2zh is h²,
whose norm divided by ‖h‖ is ‖h‖. Equivalently, apply the product rule to
two copies of the identity map.
-/
lemma square_slope (z : ℂ) : HasDerivAt (fun w : ℂ => w^2) (2*z) z := by
  simpa [sq, two_mul] using! (hasDerivAt_id' z).mul (hasDerivAt_id' z)

/-!
**Theorem.** If f has derivative a at z, then its pointwise square has derivative
2f(z)a there.

**Proof.** The inner increment is ah plus an error negligible against h. The
outer square multiplies this by 2f(z), with a quadratic error. The chain rule
therefore gives the product of these multipliers.
-/
theorem square_signal (f : ℂ → ℂ) (a z : ℂ) (h : HasDerivAt f a z) :
    HasDerivAt (fun w => f w ^ 2) (2 * f z * a) z :=
  (square_slope (f z)).comp z h

/-!
**Example.** The derivative of (z²)² at i is −4i.

**Proof.** The outer multiplier at i² is −2. The inner multiplier at i is 2i.
Their product is −4i.
-/
theorem quartic_at_i : HasDerivAt (fun z : ℂ => (z^2)^2) (-4*I) I := by
  convert square_signal _ _ _ (square_slope I) using 1

  rw [I_sq]
  ring

/-!
**Exercise.** Determine all stationary points of the square map.

**Hint.** A derivative at a fixed point is unique.

**Solution.** Its derivative must equal the value 2z already computed.
Over the complex numbers 2z vanishes exactly at zero. Substitution at zero
gives the reverse implication.
-/
theorem stationary_square (z : ℂ) :
    HasDerivAt (fun w : ℂ => w^2) 0 z ↔ z = 0 := by
  constructor
  · intro h
    simpa using (square_slope z).unique h
  · rintro rfl
    simpa using square_slope 0

/-!
## 5. Cauchy integrals and a single pole

Integrating g around a circle of radius R about c means integrating
g(c + R exp(it)) times iR exp(it) as t goes from 0 to 2π. The factor multiplying g
is the velocity along the path. The orientation is counterclockwise.
The open disc B(c,R) consists of points w with ‖w−c‖ < R.

**Scope.** We use the disc form of Cauchy's theorem. In the evaluation formulas
the numerator is differentiable on the closed disc and the sampled point lies
strictly inside. No integral through a pole occurs.
-/

/-!
**Lemma.** The integral of an entire function on any circle of positive radius
vanishes.

**Proof.** On the disc the function is holomorphic, and on its closure it is
continuous. Apply Cauchy's theorem for a disc. The cancellation behind it is
that the derivative in the imaginary direction equals i times the derivative
in the real direction, so the two interior contributions to the boundary
integral cancel.
-/
lemma entire_loop (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ)
    (R : ℝ) (hR : 0 < R) : (∮ z in C(c, R), f z) = 0 := by
  have h : DiffContOnCl ℂ f (ball c R) :=
    ⟨hf.differentiableOn, hf.continuous.continuousOn⟩
  exact h.circleIntegral_eq_zero hR.le

/-!
**Theorem.** Integrating f(z)/(z−w) around the circle gives 2πi f(w).

**Proof.** Split f(z) as f(w) + (f(z)−f(w)). The difference quotient extends
at w by f′(w), so its loop integral vanishes. The remaining integral is
f(w) times the integral of the reciprocal around w. Shrinking to a circle
about w preserves that integral, and parameterization there leaves i dt.
This is the Cauchy integral formula, used below in its scalar form.
-/
theorem sample (c w : ℂ) (R : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hw : w ∈ ball c R) :
    (∮ z in C(c, R), f z / (z-w)) = 2 * Real.pi * I * f w := by
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hf.circleIntegral_sub_inv_smul hw

/-!
**Example.** The reciprocal kernel alone integrates to 2πi for every interior w.

**Proof.** The constant numerator 1 is differentiable everywhere. Its sampled
value is 1, leaving just the normalization factor in the preceding theorem.
-/
theorem one_pole (c w : ℂ) (R : ℝ) (hw : w ∈ ball c R) :
    (∮ z in C(c, R), 1 / (z-w)) = 2 * Real.pi * I := by
  simpa only [mul_one] using sample c w R (fun _ => 1) (differentiableOn_const _) hw

/-!
**Exercise.** Integrate z²/(z−c)² around a positive circle centred at c.

**Hint.** Differentiating the kernel with respect to its sampled point gives
the reciprocal square with a positive sign.

**Solution.** Cauchy's first derivative formula replaces the loop by 2πi
times the derivative of the numerator at c. Differentiation under the integral
is valid because the kernel stays a positive distance from its pole for sample
points close to c. The derivative of the square is 2c, giving 4πic.
-/
theorem second_pole (c : ℂ) (R : ℝ) (hR : 0 < R) :
    (∮ z in C(c, R), (1 / (z-c)^2) • z^2) = 4 * Real.pi * I * c := by
  have hd : Differentiable ℂ (fun z : ℂ => z^2) := fun z => (square_slope z).differentiableAt
  rw [hd.differentiableOn.deriv_eq_smul_circleIntegral hR, (square_slope c).deriv, smul_eq_mul]
  ring

/-!
## 6. Series and the information in one point

A power series at c is a sum of coefficients times (z−c)ⁿ. Analyticity means
that some such series converges to the function throughout a neighbourhood.
An iterated derivative of order zero is the original function, and order n+1
means differentiating the derivative of order n. Factorial n! is the product
1 through n, with 0! = 1.

**Scope.** The global Taylor expansion below uses entire functions. Local
holomorphy alone would restrict how far we may evaluate a single series.
-/

/-!
**Lemma.** Every entire function is analytic near each point of the plane.

**Proof.** Fix a centre and a circle of positive radius. In Cauchy's formula,
expand the kernel using the geometric series in the displacement of the
sample point divided by the displacement of the boundary point. On each
smaller concentric disc the ratio is uniformly less than one. Termwise
integration gives the required convergent series at the centre.
-/
lemma local_series (f : ℂ → ℂ) (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f univ :=
  analyticOnNhd_univ_iff_differentiable.mpr hf

/-!
**Theorem.** The Taylor series of an entire function at c sums to f(z) at
every z. The coefficient of degree n is the nth derivative at c divided by n!.

**Proof.** Choose a circle about c with radius larger than ‖z−c‖. The kernel
expansion from the lemma is valid at z. Cauchy's formula for successive
derivatives identifies the nth integrated coefficient with the stated
quotient. No restriction on the radius remains since f is entire.
-/
theorem reconstruct (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c z : ℂ) :
    (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c * (z-c)^n) = f z :=
  taylorSeries_eq_of_entire' (c := c) (z := z) hf

/-!
**Example.** An entire function with all derivatives, including order zero,
vanishing at c is zero everywhere.

**Proof.** For arbitrary z use the reconstruction formula at c. Each term
has a zero factor and the sum of the zero series is zero.
-/
theorem flat (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ)
    (h : ∀ n : ℕ, iteratedDeriv n f c = 0) (z : ℂ) : f z = 0 := by
  rw [← reconstruct f hf c z]
  simp [h]

/-!
**Exercise.** Two entire functions have the same derivatives of every order
at one point. Prove equality as functions.

**Hint.** Use a common centre for both expansions.

**Solution.** Fix an arbitrary evaluation point. Each pair of terms agrees
because the coefficients and powers agree. The sums therefore agree, and
function extensionality converts these pointwise equalities into equality.
-/
theorem same_jet (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (c : ℂ) (h : ∀ n : ℕ, iteratedDeriv n f c = iteratedDeriv n g c) : f = g := by
  funext z
  rw [← reconstruct f hf c z, ← reconstruct g hg c z]
  simp only [h]

/-!
## 7. Bounded signals and Liouville's theorem

A set is bounded if some finite ball contains it. The range of f consists
of its actual outputs. A bound on an entire function controls derivatives
through Cauchy's formula on arbitrarily large circles.

**Scope.** Boundedness refers to one common bound over the plane. A different
bound for every disc would give no such conclusion.
-/

/-!
**Lemma.** A bounded entire function takes its value at zero everywhere.

**Proof.** If the output norm is bounded by M, Cauchy's derivative formula
on a circle of radius R gives a derivative norm at most M/R. Indeed its
length contributes 2πR, the kernel contributes 1/R², and the normalization
contributes 1/(2π). Let R tend to infinity. The derivative is zero everywhere,
so integrating along any straight segment from zero gives no change.
-/
lemma bounded_signal (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hb : Bornology.IsBounded (range f)) (z : ℂ) : f z = f 0 :=
  hf.apply_eq_apply_of_bounded hb z 0

/-!
**Theorem.** If the derivative of an entire function has bounded range, its
slope is constant.

**Proof.** Complex differentiability supplies local power series. Termwise
differentiation on smaller discs makes the derivative itself entire. The
lemma applies to this derivative, with its bound supplied by hypothesis.
-/
theorem constant_slope (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hb : Bornology.IsBounded (range (deriv f))) (z : ℂ) :
    deriv f z = deriv f 0 :=
  bounded_signal _ hf.deriv hb z

/-!
**Example.** A bounded entire signal whose value at zero vanishes is
identically zero.

**Proof.** The lemma makes every output equal to the recorded value at
the origin. Substitute the reading and apply function extensionality.
-/
theorem zero_reading (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hb : Bornology.IsBounded (range f)) (h : f 0 = 0) : f = 0 := by
  funext z
  exact (bounded_signal f hf hb z).trans h

/-!
**Exercise.** Two entire signals differ by a bounded error. If they agree
at one calibration point c, prove that they agree everywhere.

**Hint.** Apply Liouville to the error itself.

**Solution.** The difference is entire by linearity of differentiation. Its
values at z and c agree by boundedness. At c the difference vanishes, and
hence at z the original two values must coincide.
-/
theorem calibration (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hb : Bornology.IsBounded (range (f - g))) (c : ℂ) (hc : f c = g c) : f = g := by
  funext z
  have h := (hf.sub hg).apply_eq_apply_of_bounded hb z c
  simpa [Pi.sub_apply, hc, sub_eq_zero] using h

/-!
## 8. The Schwarz bound on a disc

Consider a transfer law f with zero output at the origin. A global range
restriction on the open unit disc can force a sharper bound at every smaller
radius. In Lean, MapsTo f A B means that each input in A has output in B.

**Scope.** Inputs lie strictly inside the disc. Outputs may lie in the
closed disc. Each estimate compares with the origin rather than an arbitrary
pair of points.
-/

/-!
**Lemma.** A holomorphic map from the open unit disc to the closed unit
disc fixing zero satisfies ‖f(z)‖ ≤ ‖z‖ throughout the open disc.

**Proof.** The quotient f(z)/z has a removable singularity at zero with
value f′(0). On a circle of radius r between ‖z‖ and 1, its norm is at most
1/r. The maximum modulus principle extends this estimate to the interior.
Take r upwards to 1 and multiply by ‖z‖. At zero the conclusion holds directly.
-/
lemma radius_control (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) (h : f 0 = 0)
    (z : ℂ) (hz : ‖z‖ < 1) : ‖f z‖ ≤ ‖z‖ :=
  norm_le_norm_of_mapsTo_ball hd hm h hz

/-!
**Theorem.** Under the same hypotheses the derivative at the origin has
norm at most one.

**Proof.** The continued quotient in the proof of the lemma has norm at
most 1/r even at the centre. Passing to the limit gives the derivative
bound there. To use the centred form, rewrite the output centre as f(0).
-/
theorem gain_control (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) (h : f 0 = 0) :
    ‖deriv f 0‖ ≤ 1 :=
  norm_deriv_le_one_of_mapsTo_ball hd (by rw [h]; exact hm) zero_lt_one

/-!
**Example.** A response with derivative 2 at zero cannot obey both the
range bound and the zero calibration if it is holomorphic.

**Proof.** The gain theorem would give ‖2‖ ≤ 1. Since this norm equals 2,
the inequality contradicts the order of the reals.
-/
theorem forbidden_gain (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) (h : f 0 = 0) :
    deriv f 0 ≠ 2 := by
  intro he
  have h1 := gain_control f hd hm h
  rw [he] at h1
  norm_num at h1

/-!
**Exercise.** Show that feeding the output back once still gives a norm
bounded by the norm of the original input.

**Hint.** Verify that the first output is in the open disc before applying
the lemma again.

**Solution.** First ‖f(z)‖ ≤ ‖z‖ < 1. Hence the next application is
permitted and gives ‖f(f(z))‖ ≤ ‖f(z)‖. Transitivity finishes the estimate.
-/
theorem feedback (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) (h : f 0 = 0)
    (z : ℂ) (hz : ‖z‖ < 1) : ‖f (f z)‖ ≤ ‖z‖ := by
  have h1 := radius_control f hd hm h z hz
  exact (radius_control f hd hm h (f z) (h1.trans_lt hz)).trans h1

/-!
## 9. Repairing a puncture

A punctured neighbourhood allows points arbitrarily near c but excludes c
itself. The notation 𝓝[≠] c records this restriction. A property holds
eventually there when some deleted disc about c satisfies it at every point.

**Scope.** Continuity at the missing point is a hypothesis on the chosen
extension. We do not assume differentiability at the point to be repaired.
-/

/-!
**Lemma.** A function continuous at c and complex differentiable throughout
a punctured neighbourhood is analytic at c.

**Proof.** Restrict to a small closed disc on which no other point is
exceptional. In the integral formula the missing point can be encircled
by a shrinking circle. Continuity bounds the function there and makes the
inner contribution tend to zero for evaluation away from c. The resulting
power series agrees with f off the centre and therefore also there by
continuity. This is the removable singularity theorem.
-/
lemma fill_hole (f : ℂ → ℂ) (c : ℂ) (hc : ContinuousAt f c)
    (h : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z) : AnalyticAt ℂ f c :=
  analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt h hc

/-!
**Theorem.** Differentiability on the complement of c, together with
continuity at c, makes the extended function entire.

**Proof.** Apply the puncture criterion on the whole plane, which is a
neighbourhood of c. At c the preceding extension argument gives differentiability,
and at every other point the original assumption applies on an open set.
-/
theorem repair (f : ℂ → ℂ) (c : ℂ) (hc : ContinuousAt f c)
    (h : DifferentiableOn ℂ f (univ \ {c})) : Differentiable ℂ f := by
  exact differentiableOn_univ.mp
    ((differentiableOn_compl_singleton_and_continuousAt_iff (s := univ)
      (c := c) univ_mem).mp ⟨h, hc⟩)

/-!
**Example.** If the repaired function is bounded then every value equals
the filled value.

**Proof.** Repair gives an entire function on the plane. Its bound now
applies to the range in Liouville's theorem. Compare any z directly with c.
-/
theorem bounded_repair (f : ℂ → ℂ) (c : ℂ) (hc : ContinuousAt f c)
    (h : DifferentiableOn ℂ f (univ \ {c})) (hb : Bornology.IsBounded (range f))
    (z : ℂ) : f z = f c :=
  (repair f c hc h).apply_eq_apply_of_bounded hb z c

/-!
**Exercise.** Determine whether the loop integral of a repaired function
can detect the old puncture.

**Hint.** Decide first if the centre of the loop must equal the puncture.

**Solution.** Repair gives differentiability everywhere, so the centre can
be arbitrary. The integral along every positive circle vanishes by Cauchy's
result even if the circle itself contains c.
-/
theorem invisible_hole (f : ℂ → ℂ) (c : ℂ) (hc : ContinuousAt f c)
    (h : DifferentiableOn ℂ f (univ \ {c})) (a : ℂ) (R : ℝ) (hr : 0 < R) :
    (∮ z in C(a, R), f z) = 0 :=
  entire_loop f (repair f c hc h) a R hr

/-!
## 10. What a cluster of zeros reveals

The notation ∃ᶠ at a puncture means that every deleted disc contains
a witness. The witnesses need not be the same at different radii.
A connected set cannot be split into two disjoint nonempty relatively
open parts. This is the topological ingredient behind continuation.

**Scope.** Start locally with analytic germs, meaning functions considered
only near the point. The global conclusions use the connected plane.

**Lemma.** Near a given point c an analytic function either vanishes
throughout a neighbourhood or has no zeros in a sufficiently small
deleted disc.

**Proof.** Expand at c. If all coefficients vanish then so does the sum.
Otherwise let m be the first nonzero index. Factoring out (z−c)ᵐ leaves
a series with a nonzero constant term. By continuity the latter stays
nonzero on a small disc. The removed power is nonzero off the centre.
-/
lemma zeros (f : ℂ → ℂ) (c : ℂ) (hf : AnalyticAt ℂ f c) :
    (∀ᶠ z in 𝓝 c, f z = 0) ∨ ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 :=
  hf.eventually_eq_zero_or_eventually_ne_zero

/-!
**Theorem.** Two entire functions agreeing arbitrarily close to c at
points distinct from c must coincide on the whole plane.

**Proof.** Apply the lemma to their difference. Agreement accumulates at
c, excluding the second alternative. The set of points with a neighbourhood
of agreement is open. Every boundary point would again have accumulating
zeros and hence its own neighbourhood of agreement. The set is therefore
closed as well. Connectedness makes this nonempty set the whole plane.
-/
theorem continuation (f g : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (c : ℂ) (h : ∃ᶠ z in 𝓝[≠] c, f z = g z) : f = g :=
  (local_series f hf).eq_of_frequently_eq (local_series g hg) h

/-!
**Example.** An entire function with zeros accumulating at a finite point
is identically zero.

**Proof.** Use the zero function as the second entire function. The given
zeros supply precisely the accumulating agreements needed for continuation.
-/
theorem clustered (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ)
    (h : ∃ᶠ z in 𝓝[≠] c, f z = 0) : f = 0 :=
  continuation f (fun _ => 0) hf (differentiable_const _) c h

/-!
**Exercise.** Two entire factors have product zero everywhere. Can each
factor still take at least one nonzero value?

**Hint.** A nonzero value persists throughout some small disc.

**Solution.** If the first factor vanishes everywhere we are done.
Otherwise continuity gives a disc on which it never vanishes, forcing the
second factor to be zero on that disc. Continuation propagates this zero
throughout the plane. The factor that vanishes can thus be chosen globally.
-/
theorem no_switch (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, f z * g z = 0) : f = 0 ∨ g = 0 := by
  rcases (local_series f hf).eq_zero_or_eq_zero_of_mul_eq_zero
      (local_series g hg) (fun z _ => h z) isPreconnected_univ with h₁ | h₂
  · exact Or.inl (funext fun z => h₁ z (mem_univ z))
  · exact Or.inr (funext fun z => h₂ z (mem_univ z))

/-!
## 11. How an image occupies the plane

An open map sends every open set to an open set. Local invertibility
would suffice for openness, but even a square at the origin covers a
whole neighbourhood of its value.

**Scope.** Work with entire maps. To prove nonconstancy we use a pair
of inputs with different images. IsOpenMap includes every open subset.

**Lemma.** Every entire function is constant or open.

**Proof.** In the nonconstant case the difference from the value at a
point has an isolated zero there. On a small surrounding circle the
norm of this difference has a positive minimum m. For any target less
than m/2 from the centre value, the distance to the target is smaller
at the centre than anywhere on the boundary. Its minimum on the closed
disc lies inside. If positive, the reciprocal difference would attain
an interior maximum in modulus and hence be constant by the maximum
modulus principle. This contradicts isolation. Thus every such target
is attained. The circle may be chosen inside any open input set.
-/
lemma image_dichotomy (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    (∃ w, ∀ z, f z = w) ∨ IsOpenMap f :=
  (local_series f hf).is_constant_or_isOpenMap

/-!
**Theorem.** Two distinct readings of an entire function suffice to
ensure that the image of each open set is open.

**Proof.** The constant possibility gives the same value at the two
inputs by transitivity, contradicting the readings. The other possibility
is precisely the required open mapping property.
-/
theorem two_readings (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a b : ℂ)
    (hab : f a ≠ f b) : IsOpenMap f := by
  rcases image_dichotomy f hf with ⟨w, hw⟩ | h
  · exact (hab ((hw a).trans (hw b).symm)).elim
  · exact h

/-!
**Example.** Squaring is open even though its derivative vanishes at zero.

**Proof.** We already computed the complex derivative at each point.
The values at zero and one are distinct, so the theorem applies.
-/
theorem open_square : IsOpenMap (fun z : ℂ => z^2) := by
  apply two_readings _ (fun z => (square_slope z).differentiableAt) 0 1
  norm_num

/-!
**Exercise.** An entire signal has the same real part everywhere. How
many complex outputs can occur?

**Hint.** Can a vertical line contain an open disc?

**Solution.** A ball about any point contains a small horizontal
displacement, so no nonempty open set lies in a vertical line.
The image of the plane lies on such a line and contains f(0).
The open mapping dichotomy forces the constant alternative.
-/
theorem single_channel (f : ℂ → ℂ) (hf : Differentiable ℂ f) (x : ℝ)
    (h : ∀ z, (f z).re = x) : ∀ z, f z = f 0 := by
  obtain ⟨w, hw⟩ := (local_series f hf).eq_const_of_re_eq_const
    (fun z _ => h z) isOpen_univ isConnected_univ
  exact fun z => (hw z (mem_univ z)).trans (hw 0 (mem_univ 0)).symm

/-!
## 12. Harmonic potentials and their invisible constant

A real potential u is harmonic when it has continuous second derivatives
and uₓₓ + uᵧᵧ = 0. A harmonic conjugate v makes u + iv analytic.
The Cauchy–Riemann equations uₓ = vᵧ and uᵧ = −vₓ express agreement of
the complex derivative computed horizontally and vertically.

**Scope.** Harmonicity is local. The construction of one global conjugate
uses the whole plane, where loops may be contracted to points.

**Lemma.** The real and imaginary components of a function analytic near
z are harmonic there.

**Proof.** Power series permit two continuous differentiations. Differentiate
the first Cauchy–Riemann equation in x and the second in y. Adding gives
uₓₓ + uᵧᵧ = vᵧₓ − vₓᵧ = 0 by equality of mixed partials. Interchange u
and v with the appropriate sign change to obtain the other equation.
-/
lemma potential_pair (f : ℂ → ℂ) (z : ℂ) (h : AnalyticAt ℂ f z) :
    HarmonicAt (fun w => (f w).re) z ∧ HarmonicAt (fun w => (f w).im) z :=
  ⟨h.harmonicAt_re, h.harmonicAt_im⟩

/-!
**Theorem.** Every real harmonic potential on the plane is the real part
of an entire function.

**Proof.** The field uₓ − i uᵧ satisfies the Cauchy–Riemann equations by
harmonicity and equality of mixed partials. Its continuous first partials
give complex differentiability. Integrate it from zero to z. The integral
is path independent by Cauchy's theorem on the plane. The real part of
the primitive has the same two first partials as u, so their difference
is constant. Correct that constant by matching the value at zero.
-/
theorem potential_lift (u : ℂ → ℝ) (h : HarmonicOnNhd u univ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (fun z => (f z).re) = u := by
  obtain ⟨f, hf, he⟩ := h.exists_analyticOnNhd_univ_re_eq
  exact ⟨f, analyticOnNhd_univ_iff_differentiable.mp hf, he⟩

/-!
**Example.** At every point where a local analytic signal is nonzero,
the logarithm of its amplitude is harmonic.

**Proof.** Continuity keeps nearby values in a small disc excluding zero.
Choose a local angle there, rotating the disc first if it meets the
principal cut. The resulting local analytic logarithm has real part
ln ‖f‖. Its real part is harmonic by the lemma.
-/
theorem log_amplitude (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z)
    (hz : f z ≠ 0) : HarmonicAt (fun w => Real.log ‖f w‖) z :=
  hf.harmonicAt_log_norm hz

/-!
**Workshop.** Two entire functions model the same real potential.
Show that one complex calibration at the origin makes them identical.

**Hint.** The difference has a constant real part.

**Solution.** Subtract the signals. The real part of the difference
vanishes at all inputs. The single-channel exercise makes the whole
difference equal to its value at zero. Calibration sets that value to
zero. Thus the two reconstructed signals agree everywhere.
-/
theorem calibrated_lift (f g : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ z, (f z).re = (g z).re) (h0 : f 0 = g 0) :
    f = g := by
  funext z
  have he := single_channel (f - g) (hf.sub hg) 0
    (fun w => by simp [h w]) z
  simpa [h0, sub_eq_zero] using he

/-!
## 13. Taking limits inside the derivative

A sequence converges locally uniformly to f when each point has a
neighbourhood on which one index threshold works simultaneously for
all inputs at any given error tolerance. The threshold may depend on
the neighbourhood and the tolerance. In formulas atTop means that
indices run to infinity.

**Scope.** Each approximation is holomorphic throughout an open region.
No claim here concerns derivative convergence at its boundary.

**Lemma.** A locally uniform limit of holomorphic functions on an open
set is holomorphic there.

**Proof.** Around each point take a closed disc inside the region.
Compactness turns the local estimates into uniform convergence there
by taking the maximum threshold over a finite cover. The Cauchy
formulas for the approximants pass to the limit on the circle.
Inside, the resulting integral depends holomorphically on the sample
point by the same geometric expansion as in Chapter 6.
-/
lemma limit_law (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ) (ho : IsOpen U)
    (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hl : TendstoLocallyUniformlyOn F f atTop U) : DifferentiableOn ℂ f U :=
  hl.differentiableOn (Eventually.of_forall hd) ho

/-!
**Theorem.** The derivatives converge locally uniformly to the derivative
of this limit.

**Proof.** On a concentric disc of half the radius R, points stay at
least R/2 from the original boundary. Cauchy's derivative formula for
the difference bounds the derivative error there by 4/R times the
largest boundary error. That error tends uniformly to zero, proving
the required local convergence.
-/
theorem limit_slope (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ) (ho : IsOpen U)
    (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hl : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) atTop U :=
  hl.deriv (Eventually.of_forall hd) ho

/-!
**Example.** Every positive circle integrates the locally uniform limit
of entire approximations to zero.

**Proof.** Restrict the general result to the open plane. Its conclusion
is global complex differentiability, exactly the input to the loop lemma.
-/
theorem limit_loop (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (hd : ∀ n, Differentiable ℂ (F n))
    (hl : TendstoLocallyUniformlyOn F f atTop univ) (c : ℂ) (R : ℝ) (hr : 0 < R) :
    (∮ z in C(c, R), f z) = 0 :=
  entire_loop f (differentiableOn_univ.mp (limit_law F f univ isOpen_univ
    (fun n => (hd n).differentiableOn) hl)) c R hr

/-!
**Workshop.** Suppose the limiting function in the example is bounded
on the plane. Can it distinguish any two inputs?

**Hint.** Decide which function needs the bound to invoke Liouville.

**Solution.** Local uniform convergence makes the limit entire. Its own
bounded range suffices for Liouville, regardless of the individual bounds
of the approximants. The readings at arbitrary a and b coincide.
-/
theorem limit_rigidity (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (hd : ∀ n, Differentiable ℂ (F n))
    (hl : TendstoLocallyUniformlyOn F f atTop univ) (hb : Bornology.IsBounded (range f))
    (a b : ℂ) : f a = f b := by
  have he := differentiableOn_univ.mp (limit_law F f univ isOpen_univ
    (fun n => (hd n).differentiableOn) hl)
  exact he.apply_eq_apply_of_bounded hb a b

end ComplexAnalysis
