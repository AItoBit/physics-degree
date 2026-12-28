import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DifferentialEquations

open Real Set MeasureTheory

/-!
# Differential Equations

A detector gives a reading and a rate of change. How much of tomorrow's
signal do they determine? We will turn that question into a succession
of precise problems, ranging from a single drift rate to a temperature
field. Along the way we distinguish finding a candidate, verifying the
equation, fitting data and proving uniqueness.

**Reading routes.** Read Chapters 1 and 2 first. For computations, continue
through 3 and 4, then try the series workshop. For vibrations, follow
5 through 7 and compare the wave chapter. For diffusion, study the spatial
modes before the heat and transform chapters.

**Tools.** Time, positions and parameters are real numbers unless an index
is a natural number, beginning at zero. A prime denotes the derivative.
In Lean, HasDerivAt y v t means that the difference quotient
(y(t+h)−y(t))/h tends to v as nonzero h tends to zero. We use the product
rule (fg)′ = f′g + fg′ and chain rule (f ∘ g)′ = (f′ ∘ g)g′. A derivative
value at a given point is unique. The functions exp, sin and cos have
derivatives exp, cos and −sin. Angles are measured in radians.

## 1. Data, drift and uniqueness

An ordinary differential equation constrains a function of one variable
and its derivatives. Its order is the highest derivative that occurs.
An initial condition specifies a reading at a chosen time. A solution
must satisfy both requirements on the stated domain.

**Scope.** On the entire real line we study y′ = v with constant drift v.
The mean value theorem used below says that the secant slope between
two distinct points equals an intermediate derivative for a function
continuous on that closed interval and differentiable inside.

**Lemma.** The derivative of b + vt is v at every t.

**Proof.** The identity has derivative one. Scale by v and add the
constant b, whose derivative is zero. The resulting rate is v.
-/
lemma drift (b v t : ℝ) : HasDerivAt (fun s : ℝ => b + v*s) v t := by
  simpa using ((hasDerivAt_id' t).const_mul v).const_add b

/-!
**Theorem.** A differentiable function with derivative zero everywhere
has the same value at every pair of times.

**Proof.** Equal times give the same value directly. For distinct times
the mean value theorem gives a secant slope of zero. Multiplying by
the nonzero time difference makes the change in value zero.
-/
theorem conserved (u : ℝ → ℝ) (h : ∀ t, HasDerivAt u 0 t) (a b : ℝ) :
    u a = u b :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) a b

/-!
**Example.** A cart at position 7 moves at velocity −2 for three time
units. Confirm its rate and final position.

**Proof.** In the drift formula use b = 7 and v = −2. The displacement
is −6, so the final coordinate is 1.
-/
theorem cart : (∀ t : ℝ, HasDerivAt (fun s : ℝ => 7 + (-2)*s) (-2) t) ∧
    (7 : ℝ) + (-2)*3 = 1 := by
  exact ⟨drift 7 (-2), by norm_num⟩

/-!
**Exercise.** Prove that every solution of y′ = v with value b at time a
has the form b + v(t−a).

**Hint.** Find a quantity whose derivative is zero.

**Solution.** Subtract vt from the unknown function. The two rates
cancel. The difference at time t equals its value b−va at time a.
Adding vt to both sides gives the formula.
-/
theorem unique_drift (y : ℝ → ℝ) (v a b : ℝ) (h : ∀ t, HasDerivAt y v t)
    (ha : y a = b) (t : ℝ) : y t = b + v*(t-a) := by
  have k (s : ℝ) : HasDerivAt (fun x => y x - v*x) 0 s := by
    simpa using! (h s).sub (drift 0 v s)
  have he : y t - v*t = y a - v*a := conserved _ k t a
  rw [ha] at he
  linarith

/-!
## 2. A rate proportional to the reading

Consider y′ = ky. Positive k describes growth for positive y, while
negative k gives decay. A first-order linear equation has the form
y′ + a(t)y = b(t). An integrating factor is a multiplier that turns
its left side into a single product derivative.

**Scope.** The coefficient k is constant. The integrating factor below
works even for zero initial data and never divides by the unknown y.

**Lemma.** A mode t ↦ exp(kt) has derivative k times itself.

**Proof.** Differentiate the exponent kt to obtain k. The chain rule
multiplies exp(kt) by k. Commute the factors to place the rate first.
-/
lemma mode (k t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (k*s)) (k*exp (k*t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul k).exp

/-!
**Theorem.** Every global solution of y′ = ky satisfies
y(t) = y(0) exp(kt).

**Proof.** Differentiate y(t) exp(−kt). The terms ky(t) exp(−kt)
and −ky(t) exp(−kt) cancel. The result is constant by Chapter 1,
hence equals y(0). Since exp(−kt) is the reciprocal of exp(kt),
multiplication by exp(kt) recovers the solution.
-/
theorem unique_mode (y : ℝ → ℝ) (k : ℝ)
    (h : ∀ t, HasDerivAt y (k*y t) t) (t : ℝ) : y t = y 0 * exp (k*t) := by
  have hi (s : ℝ) : HasDerivAt (fun u => y u * exp (-k*u)) 0 s := by
    convert (h s).mul (mode (-k) s) using 1
    ring
  have he : y t * exp (-k*t) = y 0 * exp (-k*0) := conserved _ hi t 0
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, mul_zero, exp_zero, mul_one] at he
  exact (div_eq_iff (exp_pos _).ne').mp he

/-!
**Example.** An initial amplitude A times exp(kt) indeed solves y′ = ky
and takes the value A at time zero.

**Proof.** The constant multiplier scales the mode derivative. Regroup
the factors to give k times the reading. At time zero the exponential is one.
-/
theorem fit_mode (A k : ℝ) :
    (∀ t, HasDerivAt (fun s : ℝ => A * exp (k*s)) (k*(A*exp (k*t))) t) ∧
    A * exp (k*0) = A := by
  refine ⟨fun t => ?_, by simp⟩
  convert (mode k t).const_mul A using 1
  ring

/-!
**Exercise.** A body at temperature y cools towards a constant bath
temperature b according to y′ = −k(y−b). Recover y at every time.

**Hint.** Use the difference from the bath as the dependent variable.

**Solution.** The difference y−b has the same derivative as y. It
satisfies the homogeneous equation with coefficient −k, so its initial
value is multiplied by exp(−kt). Add the bath temperature back.
-/
theorem cooling (y : ℝ → ℝ) (k b : ℝ)
    (h : ∀ t, HasDerivAt y (-k*(y t-b)) t) (t : ℝ) :
    y t = b + (y 0-b)*exp (-k*t) := by
  have he : y t-b = (y 0-b)*exp (-k*t) :=
    unique_mode (fun u => y u - b) (-k) (fun s => (h s).sub_const b) t
  linarith

/-!
## 3. Equilibria and nonlinear saturation

An autonomous equation y′ = F(y) has no explicit dependence on time.
A root of F produces a constant solution called an equilibrium.
Normalize a population by its carrying capacity and rescale time to
obtain the logistic law y′ = y(1−y).

**Scope.** We classify the scalar field on all real inputs and build
a trajectory within the physical interval between zero and one.

**Lemma.** The logistic field vanishes exactly at 0 and 1.

**Proof.** A real product vanishes precisely when a factor does.
The first factor gives zero, while 1−y = 0 gives one.
-/
lemma logistic_rest (y : ℝ) : y*(1-y) = 0 ↔ y = 0 ∨ y = 1 := by
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-!
**Theorem.** The function y(t) = 1/(1+exp(−t)) solves the logistic law.

**Proof.** The denominator is strictly positive. Its derivative is
−exp(−t), so the derivative of the reciprocal is exp(−t)/(1+exp(−t))².
Subtract the reciprocal from one to get exp(−t)/(1+exp(−t)). Multiplying
by y gives the same expression as the derivative.
-/
theorem logistic (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 + exp (-s))⁻¹)
      ((1 + exp (-t))⁻¹ * (1 - (1 + exp (-t))⁻¹)) t := by
  have hp : 0 < 1 + exp (-t) := by positivity
  have hi : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  convert (hi.exp.const_add 1).inv hp.ne' using 1
  field_simp
  ring

/-!
**Example.** At time zero our logistic curve has slope one quarter.

**Proof.** The exponential is one there. The population and its
remaining fraction are both one half, giving one quarter.
-/
theorem midpoint : HasDerivAt (fun s : ℝ => (1 + exp (-s))⁻¹) (1/4) 0 := by
  convert logistic 0 using 1
  norm_num

/-!
**Exercise.** Prove that this midpoint slope is the largest possible
logistic growth rate and identify all states attaining it.

**Hint.** Complete a square in y.

**Solution.** The difference between 1/4 and y(1−y) is (y−1/2)².
The square is nonnegative, and it vanishes exactly when y = 1/2.
-/
theorem growth_ceiling (y : ℝ) :
    y*(1-y) ≤ 1/4 ∧ (y*(1-y) = 1/4 ↔ y = 1/2) := by
  have h : 1/4 - y*(1-y) = (y - 1/2)^2 := by ring
  constructor
  · nlinarith [sq_nonneg (y - 1/2)]
  · rw [← sub_eq_zero, ← neg_sub (1/4 : ℝ), h, neg_eq_zero]
    simp [sub_eq_zero]

/-!
## 4. Euler steps and numerical stability

Euler's method advances the state by h times its current slope. For
y′ = ky this gives the recurrence yₙ₊₁ = (1+hk)yₙ. The amplification
factor controls how errors propagate, independently of units.

**Scope.** Constant time step h and exact arithmetic. The contraction
criterion concerns a single step and permits equality at the endpoints.
-/

noncomputable def step (h k x : ℝ) := x + h*(k*x)

/-!
**Lemma.** One Euler step on the linear field multiplies the state by 1+hk.

**Proof.** Distribute the factor x and associate the product hkx.
-/
lemma step_factor (h k x : ℝ) : step h k x = (1+h*k)*x := by
  unfold step
  ring

/-!
**Theorem.** After n Euler steps the amplitude is the initial amplitude
times the nth power of the amplification factor.

**Proof.** The zeroth power is one. If the formula holds after n steps,
the next step contributes one additional factor. Multiplication of
powers increases the exponent to n+1, completing induction.
-/
theorem steps (y : ℕ → ℝ) (h k : ℝ) (hy : ∀ n, y (n+1) = step h k (y n))
    (n : ℕ) : y n = (1+h*k)^n * y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hy, step_factor, ih, pow_succ]
    ring

/-!
**Example.** For y′ = −y, a step of length 3 takes an amplitude 1
to −2, then to 4.

**Proof.** Each step multiplies by 1−3 = −2. Two such multiplications
give four and reverse the sign twice.
-/
theorem unstable :
    step 3 (-1) 1 = -2 ∧ step 3 (-1) (step 3 (-1) 1) = 4 := by
  norm_num [step]

/-!
**Workshop.** Determine precisely when a step on the unit decay equation
does not enlarge the magnitude of any input.

**Hint.** For necessity test the initial value 1.

**Solution.** Testing one requires |1−h| ≤ 1. This is equivalent to
−1 ≤ 1−h ≤ 1, or 0 ≤ h ≤ 2. Conversely this bound on the factor
multiplied by the nonnegative input magnitude bounds every output.
-/
theorem stable_window (h : ℝ) :
    (∀ x, |step h (-1) x| ≤ |x|) ↔ 0 ≤ h ∧ h ≤ 2 := by
  constructor
  · intro hs
    have he := hs 1
    rw [step_factor, mul_one, abs_one, abs_le] at he
    constructor <;> linarith
  · intro hh x
    rw [step_factor, abs_mul]
    have hb : |1+h*(-1)| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg x)


/-!
## 5. The free oscillator

A mass attached to a spring experiences a force opposite to displacement.
Choose units with mass and stiffness one. Introducing velocity v writes
the second-order equation as a pair of first-order equations x′ = v
and v′ = −x. A pair of functions satisfying this system is a trajectory.

**Scope.** Free motion on the whole line, without damping or forcing.
Twice the mechanical energy is x² + v².

**Lemma.** If y has derivative a at t then y² has derivative 2y(t)a.

**Proof.** Use the product rule on y times itself. The two summands
are equal by commutativity and add to twice either summand.
-/
lemma square_rate (y : ℝ → ℝ) (a t : ℝ) (h : HasDerivAt y a t) :
    HasDerivAt (fun s => y s ^ 2) (2*y t*a) t := by
  have hsq : HasDerivAt (fun s => y s ^ 2) (a*y t+y t*a) t := by
    simpa only [sq] using! h.mul h
  rw [show 2*y t*a = a*y t+y t*a by ring]
  exact hsq

/-!
**Theorem.** Twice the energy of a free oscillator is constant.

**Proof.** Differentiate the displacement square and the velocity square.
The rates 2xv and −2vx cancel. Chapter 1 makes their sum constant.
-/
theorem energy (x v : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-x t) t) (a b : ℝ) :
    x a ^ 2 + v a ^ 2 = x b ^ 2 + v b ^ 2 := by
  apply conserved (fun t => x t ^ 2 + v t ^ 2) _ a b
  intro t
  convert (square_rate _ _ _ (hx t)).add (square_rate _ _ _ (hv t)) using 1
  ring

/-!
**Example.** The pair sin t and cos t solves the oscillator system and
has twice-energy one.

**Proof.** Differentiating sine gives cosine. Differentiating cosine
gives negative sine. At zero the pair is (0,1), and conservation extends
the sum of squares there to all times.
-/
theorem orbit (t : ℝ) : HasDerivAt sin (cos t) t ∧
    HasDerivAt cos (-sin t) t ∧ sin t ^ 2 + cos t ^ 2 = 1 := by
  exact ⟨hasDerivAt_sin t, hasDerivAt_cos t,
    sin_sq_add_cos_sq t⟩

/-!
**Exercise.** Prove that two free motions agreeing in position and
velocity at a single time are identical.

**Hint.** Consider the energy of the difference.

**Solution.** Subtracting the equations shows that the differences
also form a free oscillator. Their initial sum of squares is zero.
Conservation keeps this sum zero. Both squares are nonnegative, so
each difference vanishes at every time.
-/
theorem oscillator_unique (x v y w : ℝ → ℝ) (a : ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-x t) t)
    (hy : ∀ t, HasDerivAt y (w t) t) (hw : ∀ t, HasDerivAt w (-y t) t)
    (h : x a = y a) (k : v a = w a) (t : ℝ) : x t = y t ∧ v t = w t := by
  have he := energy (x-y) (v-w) (fun u => (hx u).sub (hy u))
    (fun u => by simpa [Pi.sub_apply, sub_eq_add_neg, add_comm] using! (hv u).sub (hw u)) t a
  simp only [Pi.sub_apply, h, k, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  constructor <;> nlinarith [sq_nonneg (x t-y t), sq_nonneg (v t-w t)]

/-!
## 6. External driving and resonance

A force cos(ωt) changes the velocity equation to v′ = −x + cos(ωt).
When the drive frequency equals the free frequency, a bounded periodic
trial can fail even though the forcing itself remains bounded.

**Scope.** Unit mass and stiffness, zero damping. We test a single
cosine mode away from resonance and construct an exact resonant response.

**Lemma.** A displacement A cos(ωt) has velocity −Aω sin(ωt).

**Proof.** Differentiate the cosine and multiply by the inner rate ω
and by the outer amplitude A. Regroup the three factors.
-/
lemma driven_speed (A ω t : ℝ) :
    HasDerivAt (fun u => A*cos (ω*u)) (-A*ω*sin (ω*t)) t := by
  convert (((hasDerivAt_id' t).const_mul ω).cos).const_mul A using 1
  ring

/-!
**Theorem.** For ω² different from one, A = 1/(1−ω²) makes this velocity
satisfy the forced acceleration equation.

**Proof.** Differentiating the velocity gives −Aω² cos(ωt).
Adding the displacement leaves A(1−ω²) cos(ωt). The nonzero denominator
allows cancellation, giving the desired forcing.
-/
theorem forced (A ω t : ℝ) (ho : 1-ω^2 ≠ 0) (ha : A = 1/(1-ω^2)) :
    HasDerivAt (fun u => -A*ω*sin (ω*u)) (-(A*cos (ω*t))+cos (ω*t)) t := by
  convert (((hasDerivAt_id' t).const_mul ω).sin).const_mul (-A*ω) using 1
  rw [ha]
  field_simp
  ring

/-!
**Example.** At ω = 1 no constant amplitude can satisfy the matching
condition A(1−ω²) = 1.

**Proof.** The left side vanishes for every A. This rules out the
single cosine trial and leaves open another form of solution.
-/
theorem failed_trial (A : ℝ) : A*(1-(1:ℝ)^2) ≠ 1 := by
  norm_num

/-!
**Workshop.** At resonance verify x(t) = t sin(t)/2 and its velocity
v(t) = (sin t + t cos t)/2, starting from rest at the origin.

**Hint.** The derivative of the factor t contributes an extra term.

**Solution.** The product rule gives the claimed velocity. In its
derivative, the two cosine terms combine into cos t and the remaining
term is −t sin(t)/2. This is the required acceleration. Evaluating
the two functions at zero gives the zero initial conditions.
-/
theorem resonant (t : ℝ) :
    HasDerivAt (fun u => u*sin u/2) ((sin t + t*cos t)/2) t ∧
    HasDerivAt (fun u => (sin u + u*cos u)/2) (-(t*sin t/2)+cos t) t ∧
    0*sin 0/2 = 0 ∧ (sin 0 + 0*cos 0)/2 = 0 := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · convert ((hasDerivAt_id' t).mul (hasDerivAt_sin t)).div_const 2 using 1
    ring
  · convert ((hasDerivAt_sin t).add ((hasDerivAt_id' t).mul
      (hasDerivAt_cos t))).div_const 2 using 1
    ring

/-!
## 7. Two linked reservoirs

Suppose the exchange rate between two well-mixed reservoirs is k times
their concentration difference. With equal volumes and no external
exchange the rates are x′ = k(y−x) and y′ = k(x−y). A mode is a
combination of the readings satisfying its own scalar equation.

**Scope.** The algebra holds for any real coefficient. For physical
exchange take k positive. Add and subtract the readings to separate modes.

**Lemma.** The total x+y is conserved.

**Proof.** Add the two rates. Each outflow appears as an equal inflow
to the other chamber, leaving zero. Apply the constant-rate theorem.
-/
lemma total (x y : ℝ → ℝ) (k : ℝ)
    (hx : ∀ t, HasDerivAt x (k*(y t-x t)) t)
    (hy : ∀ t, HasDerivAt y (k*(x t-y t)) t) (t : ℝ) :
    x t+y t = x 0+y 0 := by
  apply conserved (x+y) _ t 0
  intro u
  convert (hx u).add (hy u) using 1
  ring

/-!
**Theorem.** The concentration difference evolves as a mode of rate −2k.

**Proof.** Subtract the two equations. The difference derivative is
−2k times the difference itself. The integrating-factor theorem recovers
the exact exponential time dependence.
-/
theorem contrast (x y : ℝ → ℝ) (k : ℝ)
    (hx : ∀ t, HasDerivAt x (k*(y t-x t)) t)
    (hy : ∀ t, HasDerivAt y (k*(x t-y t)) t) (t : ℝ) :
    x t-y t = (x 0-y 0)*exp (-2*k*t) := by
  apply unique_mode (x-y) (-2*k) _ t
  intro u
  simp only [Pi.sub_apply]
  convert (hx u).sub (hy u) using 1
  ring

/-!
**Example.** Two equal initial concentrations remain equal.

**Proof.** The initial contrast vanishes. Multiplication by any
exponential leaves zero, so subtraction of the readings gives zero.
-/
theorem balanced (x y : ℝ → ℝ) (k : ℝ)
    (hx : ∀ t, HasDerivAt x (k*(y t-x t)) t)
    (hy : ∀ t, HasDerivAt y (k*(x t-y t)) t) (h : x 0 = y 0) (t : ℝ) :
    x t = y t := by
  simpa [h, sub_eq_zero] using contrast x y k hx hy t

/-!
**Exercise.** Reconstruct the first reading from both initial readings.

**Hint.** Add the total and contrast equations.

**Solution.** Their sum cancels y(t), leaving 2x(t). Replace the total
by its initial value and the contrast by its decaying mode. Divide by two.
-/
theorem first_tank (x y : ℝ → ℝ) (k : ℝ)
    (hx : ∀ t, HasDerivAt x (k*(y t-x t)) t)
    (hy : ∀ t, HasDerivAt y (k*(x t-y t)) t) (t : ℝ) :
    x t = (x 0+y 0 + (x 0-y 0)*exp (-2*k*t))/2 := by
  linarith [total x y k hx hy t, contrast x y k hx hy t]

/-!
## 8. Boundary data and sine modes

A boundary value problem prescribes data at separated positions.
For a string on [0,π] with fixed ends we seek spatial profiles X
satisfying −X″ = λX and X(0) = X(π) = 0. A nonzero such profile
is an eigenfunction and λ its eigenvalue. Fourier methods build
spatial approximations by adding weighted profiles.

**Scope.** We construct the sine family and prove a coefficient
recovery identity for two modes. Completeness of infinite expansions
lies outside the finite calculation.

**Lemma.** The derivative of sin(nx) is n cos(nx).

**Proof.** The inner linear function has derivative n. Apply the chain
rule and commute the factors.
-/
lemma sine_rate (n x : ℝ) :
    HasDerivAt (fun u => sin (n*u)) (n*cos (n*x)) x := by
  convert ((hasDerivAt_id' x).const_mul n).sin using 1
  ring

/-!
**Theorem.** The sine mode has second derivative −n² sin(nx). For
natural n it vanishes at both endpoints.

**Proof.** Differentiate the first derivative using the cosine rule.
Each differentiation contributes a factor n. At zero the angle
is zero. At π the angle is an integer multiple of π whose sine
vanishes by repeated application of the angle-addition formula.
-/
theorem sine_mode (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u => (n:ℝ)*cos (n*u)) (-(n:ℝ)^2*sin (n*x)) x ∧
    sin ((n:ℝ)*0) = 0 ∧ sin ((n:ℝ)*π) = 0 := by
  refine ⟨?_, by simp, Real.sin_nat_mul_pi n⟩
  convert (((hasDerivAt_id' x).const_mul (n:ℝ)).cos).const_mul (n:ℝ) using 1
  ring

/-!
**Example.** The first mode has value one at the midpoint while the
second mode vanishes there.

**Proof.** The two arguments are π/2 and π, giving one and zero.
-/
theorem node : sin (π/2) = 1 ∧ sin (2*(π/2)) = 0 := by
  rw [show 2*(π/2) = π by ring]
  exact ⟨sin_pi_div_two, sin_pi⟩

/-!
**Exercise.** A profile consists of A sin x + B sin(2x). What does
the midpoint reading tell us about A?

**Hint.** Use the node calculation before solving for any coefficients.

**Solution.** At the midpoint the first basis signal becomes one and
the second zero. The weighted sum reduces to A. The reading is
insensitive to B.
-/
theorem read_mode (A B : ℝ) : A*sin (π/2)+B*sin (2*(π/2)) = A := by
  rw [node.1, node.2]
  ring


/-!
## 9. A cooling rod

A partial differential equation relates rates in several variables.
Write u(t,x) for the temperature relative to a fixed bath. The heat
equation uₜ = κuₓₓ balances the temporal rate with spatial curvature.
Here a subscript indicates the variable differentiated while the
other is held fixed. Choosing a single sine shape turns the evolution
into an ordinary equation for its amplitude.

**Scope.** We verify one classical solution on a rod with zero endpoint
data. A physical diffusivity κ is positive, though the identities hold
for every real κ. Time evolution for the physical model begins at zero.
-/

noncomputable def heat (κ t x : ℝ) := exp (-κ*t) * sin x

/-!
**Lemma.** The temperature rate at fixed x equals −κ times the temperature.

**Proof.** The spatial factor is constant in time. Differentiate the
decaying mode of rate −κ and multiply by that factor.
-/
lemma heat_time (κ t x : ℝ) :
    HasDerivAt (fun u => heat κ u x) (-κ * heat κ t x) t := by
  unfold heat
  convert (mode (-κ) t).mul_const (sin x) using 1
  ring

/-!
**Theorem.** The field satisfies the heat equation pointwise.

**Proof.** At fixed time the spatial derivative is exp(−κt) cos x.
Another derivative gives −exp(−κt) sin x. Multiplying this curvature
by κ gives the temporal derivative in the preceding lemma.
-/
theorem heat_equation (κ t x : ℝ) :
    HasDerivAt (fun u => heat κ u x)
      (κ * deriv (deriv (heat κ t)) x) t := by
  have dx : deriv (heat κ t) = fun s => exp (-κ*t) * cos s := by
    funext s
    exact ((hasDerivAt_sin s).const_mul (exp (-κ*t))).deriv
  rw [dx, ((hasDerivAt_cos x).const_mul (exp (-κ*t))).deriv]
  convert heat_time κ t x using 1
  unfold heat
  ring

/-!
**Example.** The initial temperature is sin x and the endpoints stay
at zero.

**Proof.** At t = 0 the exponential is one. At either endpoint the
sine vanishes independently of t.
-/
theorem heat_data (κ t x : ℝ) :
    heat κ 0 x = sin x ∧ heat κ t 0 = 0 ∧ heat κ t π = 0 := by
  simp [heat]

/-!
**Exercise.** Suppose κ is strictly positive. Prove that a later
midpoint measurement is strictly lower.

**Hint.** Compare the two exponents at the midpoint.

**Solution.** At π/2 the spatial multiplier is one. Multiplication
by −κ reverses the time inequality, and the exponential is strictly
increasing. Combining these facts proves the strict drop.
-/
theorem cooling_centre (κ t u : ℝ) (hk : 0 < κ) (htu : t < u) :
    heat κ u (π/2) < heat κ t (π/2) := by
  simp only [heat, sin_pi_div_two, mul_one, exp_lt_exp]
  exact mul_lt_mul_of_neg_left htu (neg_neg_of_pos hk)

/-!
## 10. Travelling signals

Without dissipation a profile can retain its shape while moving.
For a pulse F the field u(t,x) = F(x−ct) translates by c times the
elapsed time. The wave equation is uₜₜ = c²uₓₓ. Unlike diffusion,
it requires both an initial displacement and an initial velocity.

**Scope.** A twice differentiable profile on the entire line. Write
G and H for its first and second derivatives. This construction gives
the single family of right-moving profiles when c is positive.
-/

noncomputable def pulse (F : ℝ → ℝ) (c t x : ℝ) := F (x-c*t)

/-!
**Lemma.** The time derivative of the pulse is −c times the slope of
the original profile at the translated coordinate.

**Proof.** The argument x−ct changes at rate −c. Apply the chain rule
to the profile at that argument.
-/
lemma pulse_rate (F G : ℝ → ℝ) (hf : ∀ u, HasDerivAt F (G u) u) (c t x : ℝ) :
    HasDerivAt (fun s => pulse F c s x) (G (x-c*t)*(-c)) t := by
  have h : HasDerivAt (fun s : ℝ => x-c*s) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_sub x
  exact (hf (x-c*t)).comp t h

/-!
**Theorem.** The translating pulse solves the wave equation.

**Proof.** Each spatial derivative contributes the inner rate one.
The spatial second derivative is therefore H(x−ct). Each time derivative
instead contributes −c, giving H(x−ct)(−c)². Their ratio of factors
is c², proving the equation without division, including at c = 0.
-/
theorem wave (F G H : ℝ → ℝ) (hf : ∀ u, HasDerivAt F (G u) u)
    (hg : ∀ u, HasDerivAt G (H u) u) (c t x : ℝ) :
    deriv (deriv (fun s => pulse F c s x)) t =
      c^2 * deriv (deriv (pulse F c t)) x := by
  have dx (A B : ℝ → ℝ) (ha : ∀ u, HasDerivAt A (B u) u) :
      deriv (pulse A c t) = pulse B c t := by
    funext v
    have h := (ha (v-c*t)).comp v ((hasDerivAt_id' v).sub_const (c*t))
    rw [mul_one] at h
    exact h.deriv
  have dt : deriv (fun s => pulse F c s x) = fun s => pulse G c s x * (-c) :=
    funext fun s => (pulse_rate F G hf c s x).deriv
  rw [dt, ((pulse_rate G H hg c t x).mul_const (-c)).deriv, dx F G hf, dx G H hg]
  unfold pulse
  ring

/-!
**Example.** A sinusoidal pulse has initial displacement sin x and
initial velocity −c cos x.

**Proof.** At zero the shift vanishes. Insert the derivative cosine
into the temporal chain rule at that time.
-/
theorem wave_data (c x : ℝ) : pulse sin c 0 x = sin x ∧
    HasDerivAt (fun s => pulse sin c s x) (-c*cos x) 0 := by
  refine ⟨by simp [pulse], ?_⟩
  simpa only [mul_zero, sub_zero, mul_comm (cos x) (-c)] using pulse_rate sin cos hasDerivAt_sin c 0 x

/-!
**Exercise.** A probe starts at a and travels at speed c. Which reading
does it see at time t?

**Hint.** Evaluate along the line x = a + ct.

**Solution.** The displacement of the probe cancels the translation
of the pulse. The argument of F stays a for every time.
-/
theorem moving_probe (F : ℝ → ℝ) (a c t : ℝ) :
    pulse F c t (a+c*t) = F a := by
  simp [pulse]

/-!
## 11. The Laplace transform

For a signal y on positive times the Laplace transform at s integrates
exp(−st)y(t) from zero to infinity. Absolute integrability makes this a
finite number. In Lean the integral over Ioi 0 runs over t > 0. For
continuous bounded signals near zero the endpoint itself contributes
no area. IntegrableOn is a separate assertion and must be established.

**Scope.** Real s and a single exponential signal, including the unit
step on positive times. Restrict to the convergence region s > k.
-/

noncomputable def transform (y : ℝ → ℝ) (s : ℝ) :=
  ∫ t in Ioi (0:ℝ), exp (-s*t) * y t

/-!
**Lemma.** The weighted mode exp(−st) exp(kt) is integrable on
positive times for s > k.

**Proof.** Combine the exponents into (k−s)t. With negative coefficient,
the positive integrand has antiderivative exp((k−s)t)/(k−s) tending
to zero at infinity. Its absolute integral is therefore finite.
-/
lemma transform_exists (k s : ℝ) (h : k < s) :
    IntegrableOn (fun t => exp (-s*t)*exp (k*t)) (Ioi (0:ℝ)) := by
  have he (t : ℝ) : exp (-s*t)*exp (k*t) = exp ((k-s)*t) := by
    rw [← exp_add]
    congr 1
    ring
  simp_rw [he]
  exact integrableOn_exp_mul_Ioi (sub_neg.mpr h) 0

/-!
**Theorem.** The transform of exp(kt) is 1/(s−k) for s > k.

**Proof.** Use the integrable exponential in the lemma and evaluate its
primitive at the two limits. The upper contribution is zero. Subtracting
the value at zero gives −1/(k−s), which equals 1/(s−k).
-/
theorem transformed_mode (k s : ℝ) (h : k < s) :
    transform (fun t => exp (k*t)) s = 1/(s-k) := by
  have he (t : ℝ) : exp (-s*t)*exp (k*t) = exp ((k-s)*t) := by
    rw [← exp_add]
    congr 1
    ring
  unfold transform
  simp_rw [he]
  rw [integral_exp_mul_Ioi (sub_neg.mpr h) 0, mul_zero, exp_zero,
    ← neg_sub s k, neg_div_neg_eq]

/-!
**Example.** The constant signal one has transform 1/s at positive s.

**Proof.** It is the exponential of rate zero. Substitute zero for k
and simplify the denominator.
-/
theorem unit_signal (s : ℝ) (h : 0 < s) : transform (fun _ => 1) s = 1/s := by
  simpa using transformed_mode 0 s h

/-!
**Workshop.** A signal starts at one and satisfies y′ = ky. Show
directly that its transform Y obeys (s−k)Y = 1 for s > k.

**Hint.** Combine uniqueness with the transform computation.

**Solution.** The initial-value theorem in Chapter 2 forces y(t) =
exp(kt). Substitute its transform and cancel the nonzero factor s−k.
This derives the algebraic equation without a general transform rule
for derivatives.
-/
theorem resolvent (y : ℝ → ℝ) (k s : ℝ) (h : k < s)
    (hy : ∀ t, HasDerivAt y (k*y t) t) (h0 : y 0 = 1) :
    (s-k)*transform y s = 1 := by
  have he : y = fun t => exp (k*t) := by
    funext t
    simpa [h0] using unique_mode y k hy t
  rw [he, transformed_mode k s h]
  have hp := sub_pos.mpr h
  field_simp


/-!
## 12. Series coefficients as a recurrence

A power-series ansatz writes y(t) as a sum of aₙ tⁿ. Differentiating
formally shifts the sequence of coefficients, so the coefficient of
tⁿ becomes (n+1)aₙ₊₁. For y′ = ky this yields a recurrence. Work
coefficient by coefficient before asking where a series converges.

**Scope.** The results concern the exact coefficient recurrence and a
finite polynomial residual. No interchange of an infinite sum and a
derivative is needed. The actual exponential solution was proved in
Chapter 2. For a natural number n, n! is the product of the positive
integers up to n, with 0! = 1.

**Lemma.** A coefficient satisfying (n+1)aₙ₊₁ = kaₙ is uniquely
determined by its predecessor.

**Proof.** The natural index starts at zero. Thus n+1 is strictly
positive as a real number. Divide the recurrence by this nonzero number.
-/
lemma next_term (a : ℕ → ℝ) (k : ℝ)
    (h : ∀ n : ℕ, ((n:ℝ)+1)*a (n+1) = k*a n) (n : ℕ) :
    a (n+1) = k*a n / ((n:ℝ)+1) := by
  rw [eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0), mul_comm]
  exact h n

/-!
**Theorem.** For any coefficient sequence obeying the recurrence,
aₙ equals a₀ kⁿ/n!.

**Proof.** The formula at zero uses 0! = 1. Assume it holds at n.
Multiply by k and divide by n+1 using the lemma. The extra factor k
raises the power by one, and (n+1)n! gives the next factorial.
-/
theorem coefficients (a : ℕ → ℝ) (k : ℝ)
    (h : ∀ n : ℕ, ((n:ℝ)+1)*a (n+1) = k*a n) (n : ℕ) :
    a n = a 0 * k^n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [next_term a k h n, ih, Nat.factorial_succ, pow_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-!
**Example.** With a₀ = 3 and k = 2, find the third coefficient.

**Proof.** The numerator is 3 times 8, and 3! is 6. Their quotient is 4.
-/
theorem third_term (a : ℕ → ℝ) (h0 : a 0 = 3)
    (h : ∀ n : ℕ, ((n:ℝ)+1)*a (n+1) = 2*a n) : a 3 = 4 := by
  rw [coefficients a 2 h 3, h0]
  norm_num [Nat.factorial]

/-!
**Exercise.** For k = 1 and a₀ = 1, the quadratic approximation is
p(t) = 1+t+t²/2. Find the residual r for which p′ = p + r.

**Hint.** Compare powers after differentiation.

**Solution.** The derivative of p is 1+t. Subtract p itself. The
constant and linear terms cancel, leaving −t²/2. This exposes the
first error induced by truncation.
-/
theorem residual (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1+s+s^2/2) ((1+t+t^2/2) - t^2/2) t := by
  convert ((hasDerivAt_id' t).const_add 1).add
    ((square_rate _ _ _ (hasDerivAt_id' t)).div_const 2) using 1
  ring

/-!
## 13. Nonlinear motion around a circle

A phase portrait draws each pair of state variables as a point in
a plane. Put r² = x²+y². The vector field (−y,x) gives unit angular
speed. Adding (1−r²)(x,y) gives a radial correction. Its direction
depends on whether the point lies inside or outside the unit circle.

**Scope.** We establish the exact radial rate, its signs and a trajectory
on the circle. Claims about convergence from all initial states would
also require existence and long-time arguments.
-/

noncomputable def vx (x y : ℝ) := -y + (1-(x^2+y^2))*x
noncomputable def vy (x y : ℝ) := x + (1-(x^2+y^2))*y

/-!
**Lemma.** Twice the dot product of the state with the field equals
2r²(1−r²).

**Proof.** The two cross terms −2xy and 2yx from the rotation cancel.
Factor 2(1−r²) out of the remaining terms, leaving x²+y².
-/
lemma radial_identity (x y : ℝ) :
    2*x*vx x y + 2*y*vy x y = 2*(x^2+y^2)*(1-(x^2+y^2)) := by
  unfold vx vy
  ring

/-!
**Theorem.** Along any trajectory the squared radius ρ satisfies
ρ′ = 2ρ(1−ρ).

**Proof.** Apply the derivative rule for squares separately to both
state components. Adding gives the left side of the radial identity.
Its right side is the announced scalar equation.
-/
theorem radial (x y : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (vx (x t) (y t)) t)
    (hy : HasDerivAt y (vy (x t) (y t)) t) :
    HasDerivAt (fun u => x u ^ 2 + y u ^ 2)
      (2*(x t ^ 2+y t ^ 2)*(1-(x t ^ 2+y t ^ 2))) t := by
  rw [← radial_identity]
  exact (square_rate _ _ _ hx).add (square_rate _ _ _ hy)

/-!
**Example.** The radial rate is positive at every 0 < ρ < 1 and
negative whenever ρ > 1.

**Proof.** The first factor 2ρ is positive in both regions. The factor
1−ρ changes sign as ρ crosses one, so the product has the stated signs.
-/
theorem radial_sign (ρ : ℝ) (hp : 0 < ρ) :
    (ρ < 1 → 0 < 2*ρ*(1-ρ)) ∧ (1 < ρ → 2*ρ*(1-ρ) < 0) := by
  exact ⟨fun h => mul_pos (by positivity) (sub_pos.mpr h),
    fun h => mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)⟩

/-!
**Workshop.** Verify that x = cos t and y = sin t trace an exact
trajectory of this nonlinear field.

**Hint.** Evaluate the radial correction before differentiating.

**Solution.** The trigonometric identity makes the squared radius one.
The radial correction vanishes and the two field components become
−sin t and cos t. These are precisely the derivatives of the proposed
coordinates, giving a complete orbit on the circle.
-/
theorem circle_path (t : ℝ) :
    HasDerivAt cos (vx (cos t) (sin t)) t ∧
    HasDerivAt sin (vy (cos t) (sin t)) t := by
  have hs : cos t ^ 2 + sin t ^ 2 = 1 := by
    rw [add_comm, sin_sq_add_cos_sq]
  simp only [vx, vy, hs, sub_self, zero_mul, add_zero]
  exact ⟨hasDerivAt_cos t, hasDerivAt_sin t⟩

end DifferentialEquations
