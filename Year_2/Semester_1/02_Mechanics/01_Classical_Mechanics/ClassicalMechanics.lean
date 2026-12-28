import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ClassicalMechanics

/-!
# Classical Mechanics

How can a measured speed tell us where a body can go? Start with a falling
particle, then ask the same question of two bodies, a spinning object, an
elastic medium and a fluid. In each case the decisive step is to identify
which quantities cross the boundary of the system.

Use one inertial reference frame unless the frame is changed explicitly.
Lengths, times and masses are measured in compatible units, for example
metres, seconds and kilograms. A signed velocity is a rate of change of a
coordinate. Acceleration is the rate of change of velocity. A derivative
statement `HasDerivAt f d t` means that the difference quotient of f tends
to d as a nonzero time increment tends to zero at t. We use the ordinary
product and chain rules. Each variable of type ℝ ranges over real numbers.

Read the mathematical argument before inspecting the Lean proof. In the code,
`ring` expands and collects polynomial terms, `linarith` combines linear
constraints and `field_simp` clears denominators. A hypothesis in parentheses
is an input. In particular, the balance laws and material models are physical
inputs. The predictions that follow them are mathematical conclusions.
-/

/-!
## 1. Recovering motion from a clock

A camera records the height of a bead at equal intervals. The clock can be
eliminated from a constant-acceleration trajectory, but the direction of
travel can then become ambiguous. Choose a positive coordinate direction
before assigning signs.

**Scope.** One coordinate, constant acceleration a, initial position x
and initial velocity u. The time t may be negative when we extend the
trajectory back through its initial event.
-/

noncomputable def flight (x u a t : ℝ) := x + u * t + a * t ^ 2 / 2

/-!
**Lemma.** At time t the velocity of this trajectory is u + at.

**Proof.** A constant contributes zero. The derivative of ut is u.
The square rule gives twice t for the derivative of t², cancelling
the factor of one half in the final term.
-/
lemma flight_velocity (x u a t : ℝ) :
    HasDerivAt (fun s => flight x u a s) (u + a * t) t := by
  have h := hasDerivAt_id' t
  convert ((h.const_mul u).const_add x).add (((h.pow 2).const_mul a).div_const 2) using 1
  · rfl
  · simp
    ring

/-!
**Theorem.** The change in squared velocity equals twice the acceleration
times the signed displacement, even at a turning point.

**Proof.** On squaring u + at and removing u² we get 2uat + a²t².
The displacement is ut + at²/2. Multiplying it by 2a produces exactly
the two surviving terms. No division by the velocity is needed.
-/
theorem speed_displacement (x u a t : ℝ) :
    (u + a * t) ^ 2 - u ^ 2 = 2 * a * (flight x u a t - x) := by
  unfold flight
  ring

/-!
**Example.** A ball starts at height 2 with velocity 10 and acceleration
−10. Find its heights and velocities after half a second and after
one and a half seconds.

**Solution.** Substitution gives 2 + 5 − 5/4 and 2 + 15 − 45/4.
Both are 23/4. The two velocities are 5 and −5, respectively, which
explains the sign information lost by squaring.
-/
theorem same_height :
    flight 2 10 (-10) (1/2) = 23/4 ∧ flight 2 10 (-10) (3/2) = 23/4 ∧
    (10 : ℝ) - 10 * (1/2) = 5 ∧ (10 : ℝ) - 10 * (3/2) = -5 := by
  norm_num [flight]

/-!
**Exercise.** Given three positions at t − h, t and t + h, recover the
acceleration for any nonzero sampling interval h.

**Hint.** A symmetric second difference removes both the constant and
the first-degree terms.

**Solution.** Add the outer positions and subtract twice the middle one.
The quadratic factor contributes (t + h)² − 2t² + (t − h)² = 2h².
The result is ah², so division by h² isolates a.
-/
theorem camera (x u a t h : ℝ) (hh : h ≠ 0) :
    (flight x u a (t+h) - 2 * flight x u a t + flight x u a (t-h)) / h^2 = a := by
  rw [div_eq_iff (pow_ne_zero 2 hh)]
  unfold flight
  ring

/-!
## 2. Recoil and the energy of a pair

In one dimension momentum is mass times velocity, and kinetic energy is
half the mass times squared velocity. Impulse J is the change in momentum
delivered during an interaction. Put a boundary around both particles.
An impulse internal to that boundary appears twice, with opposite signs.

**Scope.** Particles have fixed masses m and n. Equations for impulses
are supplied data. Elasticity, when used, means conservation of total
kinetic energy in addition to conservation of momentum.
-/

/-!
**Lemma.** Equal and opposite impulses conserve the momentum of the pair.

**Proof.** Adding the changes m(v − u) and n(z − w) cancels J against −J.
Move the initial momentum to the other side.
-/
lemma internal_impulse (m n u w v z J : ℝ)
    (h₁ : m * (v-u) = J) (h₂ : n * (z-w) = -J) :
    m*v + n*z = m*u + n*w := by
  linear_combination h₁ + h₂

/-!
**Theorem.** Twice the kinetic energy times total mass is the sum of
squared total momentum and the mass product times squared relative velocity.

**Proof.** Expand (mu + nw)². Its mixed term 2mnuw cancels the mixed
term of mn(u − w)². The coefficients left on u² and w² are m(m + n)
and n(m + n). For positive total mass the identity separates the cost
of carrying the centre of mass from that of internal motion.
-/
theorem pair_decomposition (m n u w : ℝ) :
    (m+n) * (m*u^2 + n*w^2) = (m*u + n*w)^2 + m*n*(u-w)^2 := by
  ring

/-!
**Example.** A mass of 2 moving at speed 6 sticks to a stationary mass
of 4. Find their common velocity and the energy dissipated.

**Solution.** The initial momentum is 12, so 6v = 12 and v = 2.
Initial kinetic energy is 36 and final kinetic energy is 12. The loss
of 24 measures conversion to other forms of energy.
-/
theorem sticking (v : ℝ) (hp : 2*6 + 4*0 = (2+4)*v) :
    v = 2 ∧ (2*6^2 - (2+4)*v^2)/2 = 24 := by
  have hv : v = 2 := by linarith
  norm_num [hv]

/-!
**Workshop.** Decide whether conservation alone forces two identical
particles to exchange velocities.

**Exercise.** Classify all pairs (v,z) with v + z = u + w and
v² + z² = u² + w².

**Hint.** Eliminate z. The resulting quadratic has an obvious root u.

**Solution.** Write z = u + w − v in the energy equation. Collecting
terms gives 2(v − u)(v − w) = 0. A product of reals vanishes only when
a factor vanishes. The sum fixes the second coordinate in either case.
The unchanged pair also satisfies the two conservation laws.
-/
theorem equal_masses (u w v z : ℝ) (hp : v+z = u+w)
    (he : v^2 + z^2 = u^2 + w^2) :
    (v = u ∧ z = w) ∨ (v = w ∧ z = u) := by
  have hz : z = u+w-v := by linarith
  rw [hz] at he
  have h : (v-u)*(v-w) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with hu | hw
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-!
## 3. A Lagrangian and a conservation law

For a spring let q denote extension, v its rate, m the inertial mass and
k the stiffness. Kinetic energy is mv²/2 and potential energy is kq²/2.
The Lagrangian L is kinetic minus potential energy. The Euler–Lagrange
rule equates the time derivative of the velocity derivative of L to its
position derivative. A linear drag adds the force −bv to the latter.

**Scope.** An ideal spring in one coordinate with constant coefficients.
We take the resulting equation ma + kq + bv = 0 as a model input.
Differentiability of a trajectory is required wherever it is used.
-/

noncomputable def lagrangian (m k q v : ℝ) := (m*v^2 - k*q^2)/2
noncomputable def energy (m k q v : ℝ) := (m*v^2 + k*q^2)/2

/-!
**Lemma.** The velocity derivative of L is the momentum mv and the
position derivative is the restoring force −kq.

**Proof.** Hold q fixed and differentiate the v² term to obtain
2mv/2. Then hold v fixed and differentiate the negative quadratic in
q, obtaining −2kq/2.
-/
lemma spring_partials (m k q v : ℝ) :
    HasDerivAt (fun s => lagrangian m k q s) (m*v) v ∧
    HasDerivAt (fun x => lagrangian m k x v) (-(k*q)) q := by
  constructor
  · convert ((((hasDerivAt_id' v).pow 2).const_mul m).sub_const (k*q^2)).div_const 2 using 1
    simp [lagrangian]
    ring
  · convert ((((hasDerivAt_id' q).pow 2).const_mul k).const_sub (m*v^2)).div_const 2 using 1
    simp [lagrangian]
    ring

/-!
**Theorem.** Along the damped trajectory the energy derivative is −bv².

**Proof.** The chain rule gives mva + kqv. Factor out v and use the
equation of motion to replace ma + kq by −bv. This establishes an
instantaneous balance, including the instants when v vanishes.
-/
theorem energy_rate (m k b t a : ℝ) (q v : ℝ → ℝ)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (law : m*a + k*q t + b*v t = 0) :
    HasDerivAt (fun s => energy m k (q s) (v s)) (-b * v t ^ 2) t := by
  convert (((hv.pow 2).const_mul m).add ((hq.pow 2).const_mul k)).div_const 2 using 1
  simp [energy]
  linear_combination -v t * law

/-!
**Example.** For a nonnegative drag coefficient the energy rate cannot
be positive.

**Solution.** A real square is nonnegative. Multiply it by the
nonpositive number −b to obtain the required sign.
-/
theorem passive_drag (b v : ℝ) (hb : 0 ≤ b) : -b*v^2 ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg v)

/-!
**Exercise.** Prove that the energy without damping agrees at any two
times if the trajectory satisfies the equation on the entire real line.

**Hint.** First prove the derivative vanishes at every time. Then use
the mean value theorem on the interval between the readings.

**Solution.** Put b = 0 in the energy-rate formula. Every derivative of
the composite energy is zero. The mean value theorem says its change on
an interval equals the interval length times one such derivative. Thus
the energy is constant, also for readings taken in reverse order.
-/
theorem spring_conservation (m k : ℝ) (q v a : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (law : ∀ t, m*a t + k*q t = 0) (s t : ℝ) :
    energy m k (q s) (v s) = energy m k (q t) (v t) := by
  let E := fun u => energy m k (q u) (v u)
  have h : ∀ u, HasDerivAt E 0 u := by
    intro u
    simpa [E] using energy_rate m k 0 u (a u) q v (hq u) (hv u) (by simp [law])
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) s t

/-!
## 4. Circular motion as an energy minimum

For a particle of unit mass moving in a plane under an attractive force
of magnitude μ/r², the angular momentum per unit mass is ℓ = r²ω, with
ω the angular rate. The tangential kinetic energy ℓ²/(2r²) combines
with the potential −μ/r to give an effective radial potential U. Write
a = ℓ². The remaining kinetic term is half the squared radial speed.

**Scope.** The angular momentum is fixed, a and μ are strictly positive
for the minimum argument, and r is a positive radius. We study the
reduced energy law, without assuming every orbit is circular.
-/

noncomputable def radial (a μ r : ℝ) := a / (2*r^2) - μ/r

/-!
**Lemma.** Adding μ²/(2a) to U produces a single square divided by
2ar² whenever a and r are nonzero.

**Proof.** Bring the three fractions to denominator 2ar². The numerator
a² − 2aμr + μ²r² factors as (a − μr)².
-/
lemma radial_square (a μ r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    radial a μ r + μ^2/(2*a) = (a-μ*r)^2 / (2*a*r^2) := by
  unfold radial
  field_simp
  ring

/-!
**Theorem.** The lower energy bound is −μ²/(2a). Equality occurs exactly
at the circular radius a/μ.

**Proof.** The denominator in the square formula is positive, so the
correction cannot be negative. It vanishes precisely when a − μr is
zero. Dividing by μ isolates r. Conversely, that radius makes the
numerator zero.
-/
theorem circular_minimum (a μ r : ℝ) (ha : 0 < a) (hμ : 0 < μ) (hr : 0 < r) :
    -(μ^2/(2*a)) ≤ radial a μ r ∧
    (radial a μ r = -(μ^2/(2*a)) ↔ r = a/μ) := by
  have h := radial_square a μ r ha.ne' hr.ne'
  have hd : 0 < 2*a*r^2 := by positivity
  constructor
  · linarith [div_nonneg (sq_nonneg (a-μ*r)) hd.le]
  · rw [eq_div_iff hμ.ne']
    constructor
    · intro e
      have hs : (a-μ*r)^2 = 0 := by
        have hz : (a-μ*r)^2 / (2*a*r^2) = 0 := by linarith
        exact (div_eq_zero_iff.mp hz).resolve_right hd.ne'
      nlinarith
    · intro e
      rw [mul_comm μ, e, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at h
      linarith

/-!
**Example.** Set a = 12 and μ = 3. Evaluate the effective potential at
the predicted radius 4 and at twice that radius.

**Solution.** At 4 the terms give 12/32 − 3/4 = −3/8.
At 8 they give 12/128 − 3/8 = −9/32, which is higher.
-/
theorem two_radii : radial 12 3 4 = -3/8 ∧ radial 12 3 8 = -9/32 := by
  norm_num [radial]

/-!
**Exercise.** A circular trajectory has rω² = μ/r². Eliminate the
acceleration to obtain the cubic radius law for angular frequency.

**Hint.** Multiply both sides by r².

**Solution.** The radius is positive, so this multiplication cancels the
denominator. The three factors of r on the left give ω²r³ = μ.
-/
theorem orbital_scale (r ω μ : ℝ) (hr : 0 < r) (force : r*ω^2 = μ/r^2) :
    ω^2*r^3 = μ := by
  rw [eq_div_iff (pow_ne_zero 2 hr.ne')] at force
  linear_combination force

/-!
## 5. A rigid pair and a moving axis

Imagine two beads mounted on a light rod with signed coordinates x and
y. An axis through c is perpendicular to the rod. The beads have speeds
proportional to their distances from that axis, so the rotational kinetic
energy is Iω²/2, where I is the mass-weighted sum of squared distances.

**Scope.** An ideal rigid rod of negligible mass and a fixed axis. A
centred pair means mx + ny = 0. Torque is measured with the sign of
angular acceleration.
-/

noncomputable def inertia (m n x y c : ℝ) := m*(x-c)^2 + n*(y-c)^2

/-!
**Lemma.** For a centred pair, shifting the axis from zero to c adds
(m + n)c² to its moment of inertia.

**Proof.** Expand the squared distances. The terms linear in c have sum
−2c(mx + ny), zero by the centring condition. Both quadratic terms
survive.
-/
lemma parallel_axes (m n x y c : ℝ) (hc : m*x + n*y = 0) :
    inertia m n x y c = inertia m n x y 0 + (m+n)*c^2 := by
  unfold inertia
  linear_combination -2*c * hc

/-!
**Theorem.** For a centred pair of positive total mass, every nonzero
shift strictly increases the inertia.

**Proof.** A nonzero shift has positive square. Multiply by the positive
total mass in the parallel-axis formula to obtain a strictly positive
increase.
-/
theorem unique_axis (m n x y c : ℝ) (hc : m*x + n*y = 0)
    (hm : 0 < m+n) (hs : c ≠ 0) :
    inertia m n x y 0 < inertia m n x y c := by
  rw [parallel_axes m n x y c hc]
  exact lt_add_of_pos_right _ (mul_pos hm (sq_pos_of_ne_zero hs))

/-!
**Example.** A bead of mass 2 is at −1 and a bead of mass 1 is at 2.
Compare moments about zero and about the right bead.

**Solution.** The first moment is 2 + 4 = 6. About the right bead the
left one is three units away, giving 2 times 9 = 18.
-/
theorem rod_data : inertia 2 1 (-1) 2 0 = 6 ∧ inertia 2 1 (-1) 2 2 = 18 := by
  norm_num [inertia]

/-!
**Exercise.** Two tangential forces of equal magnitude F act in opposite
directions at distances d on either side of the axis. If their torques
add and Iα equals the torque, determine α for I > 0.

**Hint.** Reverse both the lever arm and the force for the second bead.

**Solution.** The second product (−d)(−F) equals dF. Divide the sum 2dF
by I. The couple can accelerate rotation even when the net force is zero.
-/
theorem force_couple (I α d F : ℝ) (hI : 0 < I)
    (law : I*α = d*F + (-d)*(-F)) : α = 2*d*F/I := by
  rw [eq_div_iff hI.ne']
  linear_combination law

/-!
## 6. Driving a damped oscillator

A drive F cos(ωt) acts on the spring of Chapter 3. Try a response
A cos(ωt) + B sin(ωt). Its velocity mixes the two components and its
acceleration multiplies each by −ω². The coefficients of cosine and sine
in the equation of motion therefore give dA + cB = F and dB − cA = 0,
where d = k − mω² and c = bω.

**Scope.** A single prescribed frequency. We solve for the steady
harmonic response. Decay of an arbitrary transient is a separate question.
-/

/-!
**Lemma.** The trial response has velocity −Aω sin(ωt) + Bω cos(ωt).

**Proof.** Apply the chain rule to both trigonometric functions. Each
acquires a factor ω, and only the cosine acquires a minus sign.
-/
lemma harmonic_velocity (A B ω t : ℝ) :
    HasDerivAt (fun s => A * Real.cos (ω*s) + B * Real.sin (ω*s))
      (-A*ω*Real.sin (ω*t) + B*ω*Real.cos (ω*t)) t := by
  have h := (hasDerivAt_id' t).const_mul ω
  convert (h.cos.const_mul A).add (h.sin.const_mul B) using 1
  simp
  ring

/-!
**Theorem.** The squared response amplitude times d² + c² equals F².

**Proof.** Square the two coefficient equations and add them. The cross
terms 2dcAB and −2dcAB cancel. The diagonal terms factor into the
desired product. In the exceptional case d = c = 0 the equations then
require F = 0.
-/
theorem amplitude (A B d c F : ℝ) (hc : d*A + c*B = F) (hs : d*B - c*A = 0) :
    (A^2 + B^2)*(d^2 + c^2) = F^2 := by
  calc
    _ = (d*A+c*B)^2 + (d*B-c*A)^2 := by ring
    _ = _ := by rw [hc, hs]; ring

/-!
**Example.** At d = 0 with c = 3 and F = 6, determine the response.

**Solution.** The sine equation forces A = 0. The cosine equation
becomes 3B = 6, so the whole response is a sine with coefficient 2.
-/
theorem quadrature (A B : ℝ) (hc : 0*A + 3*B = 6) (hs : 0*B - 3*A = 0) :
    A = 0 ∧ B = 2 := by
  constructor <;> linarith

/-!
**Workshop.** Design an amplitude and phase calculation that still works
at zero detuning.

**Exercise.** Recover both coefficients when d² + c² is nonzero.

**Hint.** Use two different linear combinations. Never divide by d.

**Solution.** Multiply the cosine equation by d and subtract c times the
sine equation. This leaves (d² + c²)A = dF. Adding c times the first to
d times the second gives (d² + c²)B = cF. Divide by the common factor.
-/
theorem response (A B d c F : ℝ) (hc : d*A + c*B = F) (hs : d*B - c*A = 0)
    (hn : d^2 + c^2 ≠ 0) : A = d*F/(d^2+c^2) ∧ B = c*F/(d^2+c^2) := by
  constructor
  · rw [eq_div_iff hn]
    linear_combination d * hc - c * hs
  · rw [eq_div_iff hn]
    linear_combination c * hc + d * hs

/-!
## 7. From two modes to a chain

Take two unit masses with identical grounding springs k and a coupling
spring c. Their extensions are x and y, with accelerations a and b.
Each grounding spring pulls toward zero and the coupling pulls toward
the other mass. A normal coordinate is a combination whose acceleration
depends only on that combination.

**Scope.** Linear restoring forces and identical masses. The chain
calculation concerns an interior site, so it requires no end conditions.
-/

/-!
**Lemma.** The sum coordinate x + y feels only the grounding springs.

**Proof.** Add the force balances. The coupling contributes
−c(x − y) − c(y − x), which vanishes identically.
-/
lemma sum_mode (k c x y a b : ℝ) (h₁ : a = -k*x - c*(x-y))
    (h₂ : b = -k*y - c*(y-x)) : a + b = -k*(x+y) := by
  rw [h₁, h₂]
  ring

/-!
**Theorem.** The relative coordinate x − y has squared angular
frequency k + 2c when the latter is positive, in the sense that its
acceleration equals −(k + 2c) times the coordinate.

**Proof.** Subtract the second balance from the first. Each coupling
term now contributes −c(x − y). Combining them with −k(x − y) gives
the asserted acceleration identity for all k and c.
-/
theorem relative_mode (k c x y a b : ℝ) (h₁ : a = -k*x - c*(x-y))
    (h₂ : b = -k*y - c*(y-x)) : a - b = -(k+2*c)*(x-y) := by
  rw [h₁, h₂]
  ring

/-!
**Example.** With k = 4 and c = 6, compare the squared frequencies.

**Solution.** The sum has coefficient 4 = 2². The difference has
coefficient 4 + 12 = 16 = 4². Opposite displacements stretch the
coupling spring and raise the oscillation frequency.
-/
theorem frequency_pair : (4 : ℝ) = 2^2 ∧ (4 : ℝ) + 2*6 = 4^2 := by
  norm_num

/-!
**Exercise.** A chain site with phase θ has displacement cos θ. Its
neighbours have phases θ − φ and θ + φ. Reduce the net restoring force
c times the sum of neighbour displacements minus twice its own
displacement, with the same factor c on all three terms.

**Hint.** Expand each shifted cosine and compare the sine terms.

**Solution.** The two sine products have opposite signs. The remaining
sum is 2 cos θ cos φ. Subtraction gives −2c(1 − cos φ) cos θ, so
the stiffness seen by a mode depends on the phase step.
-/
theorem chain_mode (c θ φ : ℝ) :
    c*(Real.cos (θ-φ) + Real.cos (θ+φ) - 2*Real.cos θ) =
      -(2*c*(1-Real.cos φ))*Real.cos θ := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-!
## 8. Waves that travel and waves that stand

An ideal stretched string has displacement u at position x and time t.
The wave equation says that its second time derivative equals the second
space derivative times c². Here c is the speed determined by tension and
linear mass density. Try the profile cos(kx − ωt). A crest stays at a
fixed phase, so its displacement along the string can be read from that
phase alone.

**Scope.** A uniform, lossless, one-dimensional medium. The frequency
and wavenumber are angular quantities in radians per second and radians
per metre. The equality of the two second derivatives below means equality
after scaling the spatial one by c².
-/

/-!
**Lemma.** For the profile cos(az + b), the first derivative is
−a sin(az + b) and the derivative of that expression is −a² cos(az + b).

**Proof.** The inner argument has derivative a. Differentiating the
outer cosine gives negative sine. A second differentiation replaces
sine by cosine and brings down a second factor a.
-/
lemma profile (a b z : ℝ) :
    HasDerivAt (fun y => Real.cos (a*y+b)) (-a*Real.sin (a*z+b)) z ∧
    HasDerivAt (fun y => -a*Real.sin (a*y+b)) (-(a^2)*Real.cos (a*z+b)) z := by
  have h := ((hasDerivAt_id' z).const_mul a).add_const b
  constructor
  · convert h.cos using 1
    ring
  · convert h.sin.const_mul (-a) using 1
    ring

/-!
**Theorem.** With ω = ck the travelling cosine solves the wave equation.
The first derivatives used in the equation are ω sin(kx − ωt) in time
and −k sin(kx − ωt) in position.

**Proof.** Apply the preceding rule at fixed x with slope −ω, then at
fixed t with slope k. The second derivatives are −ω² and −k² times the
same cosine. Substitution of ck for ω gives the factor c².
-/
theorem wave_equation (k ω c x t : ℝ) (h : ω = c*k) :
    HasDerivAt (fun s => ω*Real.sin (k*x-ω*s))
      (c^2 * (-(k^2)*Real.cos (k*x-ω*t))) t ∧
    HasDerivAt (fun y => -k*Real.sin (k*y-ω*t))
      (-(k^2)*Real.cos (k*x-ω*t)) x := by
  constructor
  · convert (profile (-ω) (k*x) t).2 using 1
    · ext s
      rw [neg_neg, neg_mul, add_comm, sub_eq_add_neg]
    · rw [show -ω*t+k*x = k*x-ω*t by ring, h]
      ring
  · simpa only [sub_eq_add_neg] using (profile k (-(ω*t)) x).2

/-!
**Example.** A crest of phase zero has k = 3 and ω = 12. Locate it
after five seconds if it starts at the origin.

**Solution.** Set 3x − 60 equal to zero and divide by three. The crest
has travelled twenty metres.
-/
theorem crest (x : ℝ) (h : 3*x - 12*5 = 0) : x = 20 := by
  linarith

/-!
**Exercise.** Superpose two equal cosine waves with opposite propagation
directions. Show the result factors into a fixed shape and a time factor.

**Hint.** Use both cosine addition formulas with spatial phase X and
temporal phase T.

**Solution.** The sine products cancel upon addition. The two identical
cosine products sum to twice their common value. Thus a point where
cos X vanishes stays at rest throughout the motion.
-/
theorem standing_wave (X T : ℝ) :
    Real.cos (X-T) + Real.cos (X+T) = 2*Real.cos X*Real.cos T := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-!
## 9. How a composite rod shares strain

A rod of length L extends by x under tension F. Its strain is x/L,
its stress is F divided by cross-sectional area A, and the elastic
modulus E relates stress to strain by the law F/A = E(x/L). A rod
therefore acts as a spring whose stiffness is EA/L. In a pair of
segments in series, each carries the same tension.

**Scope.** Small reversible extensions, uniform stress in each segment,
and a massless joint. The energy calculation allows any signed extension.
-/

/-!
**Lemma.** With positive area and length, the stress law gives
F = (EA/L)x.

**Proof.** Multiply by A and rearrange the factors of E, A and x,
leaving L as the sole denominator.
-/
lemma rod_force (F A E L x : ℝ) (hA : 0 < A) (hL : 0 < L)
    (law : F/A = E*(x/L)) : F = (E*A/L)*x := by
  field_simp at law ⊢
  linear_combination law

/-!
**Theorem.** The stiffness of segments of positive stiffness k and l
in series is kl/(k + l).

**Proof.** The common force equals kx and also ly. Multiply the first
equality by l and the second by k. Adding gives (k + l)F = kl(x + y).
Since k + l is positive we may divide to express F in terms of total
extension.
-/
theorem series_stiffness (k l x y F : ℝ) (hk : 0 < k) (hl : 0 < l)
    (h₁ : F = k*x) (h₂ : F = l*y) : F = k*l/(k+l)*(x+y) := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : k+l ≠ 0)]
  linear_combination l * h₁ + k * h₂

/-!
**Example.** With stiffnesses 12 and 6 and total extension 3, find each
extension and the tension.

**Solution.** The stiffer segment stretches half as far. Solving
x + 2x = 3 gives x = 1, then y = 2 and F = 12.
-/
theorem unequal_rods (x y F : ℝ) (h : x+y = 3) (a : F = 12*x)
    (b : F = 6*y) : x = 1 ∧ y = 2 ∧ F = 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-!
**Workshop.** Test whether the static solution is stable.

**Exercise.** Displace the joint by any nonzero amount d at fixed total
extension. Prove that the elastic energy rises when k + l > 0.

**Hint.** Replace x by x + d and y by y − d. The linear term is a
force imbalance.

**Solution.** Expansion of the two quadratic energies gives a change
of (kx − ly)d + (k + l)d²/2. Equilibrium removes the first term. The
second is strictly positive for the prescribed displacement.
-/
theorem joint_minimum (k l x y d : ℝ) (he : k*x = l*y)
    (hk : 0 < k+l) (hd : d ≠ 0) :
    (k*x^2+l*y^2)/2 < (k*(x+d)^2 + l*(y-d)^2)/2 := by
  have h : 0 < (k+l)*d^2/2 := by positivity
  linarith [congrArg (fun a : ℝ => a*d) he]

/-!
## 10. Speed and pressure in a pipe

For steady flow the volume crossing a section in unit time is area
times mean normal speed. In a pipe without leaks, incompressibility
makes this flux the same at every section. Along an ideal streamline
the Bernoulli balance equates the sum of pressure, kinetic energy per
unit volume and gravitational energy per unit volume at two points.

**Scope.** Uniform sections with steady speed, positive density ρ,
negligible viscosity and no pumps. The speed comparison assumes flow
in the same positive direction at both sections.
-/

/-!
**Lemma.** Narrowing a pipe from area A to B increases speed from u to
v if Au = Bv and u > 0.

**Proof.** Since B < A, multiplying by u gives Bu < Au = Bv. Cancel
the positive factor B to obtain u < v.
-/
lemma narrow_pipe (A B u v : ℝ) (h : B < A) (hB : 0 < B) (hu : 0 < u)
    (flow : A*u = B*v) : u < v := by
  apply (mul_lt_mul_iff_right₀ hB).mp
  rw [← flow]
  exact mul_lt_mul_of_pos_right h hu

/-!
**Theorem.** In a horizontal constriction under these assumptions, the
downstream pressure q is less than the upstream pressure p.

**Proof.** The speed rises by the lemma, so its square rises as well.
Multiplying by the positive density preserves this increase. Equality
of pressure plus half the density times squared speed forces the
pressure to fall.
-/
theorem pressure_drop (A B u v p q ρ : ℝ) (h : B < A) (hB : 0 < B)
    (hu : 0 < u) (hr : 0 < ρ) (flow : A*u = B*v)
    (balance : p + ρ*u^2/2 = q + ρ*v^2/2) : q < p := by
  have hv := narrow_pipe A B u v h hB hu flow
  have hs : u^2 < v^2 := by nlinarith
  linarith [mul_lt_mul_of_pos_left hs hr]

/-!
**Example.** Water of density 1000 flows at speeds 1 and 3 in compatible
SI units. Determine the pressure loss between equal heights.

**Solution.** The increase of squared speed is 8. Multiply by half the
density to find a pressure difference of 4000 pascals.
-/
theorem water (p q : ℝ) (h : p + 1000*1^2/2 = q + 1000*3^2/2) :
    p-q = 4000 := by
  linarith

/-!
**Exercise.** With both speeds zero, write the hydrostatic pressure
increase on descending from height z to height z − d.

**Hint.** Keep the gravitational energy per unit volume ρgz on each
side of the balance.

**Solution.** Subtract the common ρgz after expanding ρg(z − d).
The pressure at the deeper point exceeds the other by ρgd when density,
gravity and depth are positive.
-/
theorem depth (p q ρ g z d : ℝ) (h : p + ρ*g*z = q + ρ*g*(z-d)) :
    q-p = ρ*g*d := by
  linear_combination -h

/-!
## 11. Nonlinear iteration and sensitivity

A stroboscope observes a system once per cycle. Its state may then be
described by a sequence x, f(x), f(f(x)), … . Consider the logistic map
f(x) = 4x(1 − x), where x is a fraction. The growth factor 4 amplifies
small populations while the factor 1 − x suppresses growth near capacity.

**Scope.** Exact real arithmetic on the unit interval. We distinguish
amplification in one step from a claim about long-term chaos. A fixed
point is a state x with f(x) = x.
-/

noncomputable def step (x : ℝ) := 4*x*(1-x)

/-!
**Lemma.** The map sends the closed unit interval into itself.

**Proof.** Each factor is nonnegative there. For the upper bound, subtract
the product from 1. The difference is (2x − 1)², which is nonnegative.
-/
lemma unit_interval (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 ≤ step x ∧ step x ≤ 1 := by
  unfold step
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h₁), by nlinarith [sq_nonneg (2*x-1)]⟩

/-!
**Theorem.** The only real fixed points are 0 and 3/4.

**Proof.** Subtract x from the map and factor the difference as
x(3 − 4x). Either x is zero or the second factor vanishes, giving
x = 3/4. Substitution verifies both values.
-/
theorem fixed_points (x : ℝ) : step x = x ↔ x = 0 ∨ x = 3/4 := by
  unfold step
  constructor
  · intro h
    have h' : x*(3-4*x) = 0 := by linarith
    rcases mul_eq_zero.mp h' with a | b
    · exact Or.inl a
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-!
**Example.** Compare the states starting at 1/4 and 3/4 after a single
step, then follow the first state for one more step.

**Solution.** In both products the factors 1/4 and 3/4 occur once,
yielding 3/4 after multiplication by 4. Applying the map again gives
the fixed point 3/4.
-/
theorem merged_histories :
    step (1/4) = step (3/4) ∧ step (step (1/4)) = 3/4 := by
  norm_num [step]

/-!
**Exercise.** Let 0 ≤ y < x ≤ 1/4. Show that a single step at least
doubles the separation x − y and keeps the lower image nonnegative.

**Hint.** Factor the difference of the two images.

**Solution.** The difference is 4(x − y)(1 − x − y). Since x + y ≤ 1/2
the last factor is at least 1/2. The positive separation preserves
the inequality. The conclusion only persists while both states stay
in the specified neighbourhood. The interval lemma also gives 0 ≤ f(y).
-/
theorem local_separation (x y : ℝ) (hy : 0 ≤ y) (h : y < x) (hx : x ≤ 1/4) :
    2*(x-y) ≤ step x - step y ∧ 0 ≤ step y := by
  refine ⟨?_, (unit_interval y hy (by linarith)).1⟩
  unfold step
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (by linarith : 0 ≤ 1/2-x-y)]

/-!
## 12. Momentum as a coordinate

The Hamiltonian H(q,p) is a function of position q and momentum p.
For an oscillator with p = mv the change of variables from the
Lagrangian is H = pv − L. Hamilton's equations prescribe the velocity
as the momentum derivative of H and the momentum rate as the negative
position derivative of H.

**Scope.** One degree of freedom and a time-independent quadratic
Hamiltonian. The final exercise assumes canonical equations for two
solutions of the same system.
-/

noncomputable def hamiltonian (m k q p : ℝ) := p^2/(2*m) + k*q^2/2

/-!
**Lemma.** If p = mv and m is positive, the oscillator Hamiltonian is
pv minus the Lagrangian.

**Proof.** Replace p by mv. The kinetic term m²v²/(2m) reduces to
mv²/2. In pv − L, the full mv² is reduced by the same half, while the
potential term acquires a positive sign.
-/
lemma legendre (m k q p v : ℝ) (_hm : 0 < m) (hp : p = m*v) :
    hamiltonian m k q p = p*v - lagrangian m k q v := by
  rw [hp]
  unfold hamiltonian lagrangian
  field_simp
  ring

/-!
**Theorem.** At fixed position the momentum derivative is p/m. At fixed
momentum the position derivative is kq.

**Proof.** The derivative of p² divided by the constant 2m is
2p/(2m), hence p/m. The second term is constant in p. At fixed
momentum the roles interchange, and the quadratic position term
contributes 2kq/2. In the mechanical interpretation m is positive.
-/
theorem canonical_partials (m k q p : ℝ) (hm : 0 < m) :
    HasDerivAt (fun s => hamiltonian m k q s) (p/m) p ∧
    HasDerivAt (fun x => hamiltonian m k x p) (k*q) q := by
  constructor
  · convert ((((hasDerivAt_id' p).pow 2).div_const (2*m)).add_const (k*q^2/2)) using 1
    simp [hamiltonian]
    field_simp
    ring
  · convert (((((hasDerivAt_id' q).pow 2).const_mul k).div_const 2).const_add (p^2/(2*m))) using 1
    simp [hamiltonian]
    ring

/-!
**Example.** A spring has m = 2, k = 8 and energy 16. Check whether
(q,p) = (2,0) and (0,8) lie on this energy curve.

**Solution.** At the first point the potential term is 8 times 4
divided by 2. At the second point the kinetic term is 64 divided by
4. Both terms evaluate to 16 with the other contribution zero.
-/
theorem ellipse_points :
    hamiltonian 2 8 2 0 = 16 ∧ hamiltonian 2 8 0 8 = 16 := by
  norm_num [hamiltonian]

/-!
**Workshop.** Compare two solutions by the signed area of the
parallelogram spanned by their phase vectors.

**Exercise.** For (q,p) and (r,s) obeying the oscillator equations,
prove that the time derivative of qs − rp is zero at any common time.

**Hint.** Apply the product rule twice. The products of momenta cancel
separately from the products of positions.

**Solution.** The first product differentiates to ps/m − kqr. The
second differentiates to sp/m − krq. Commutativity of multiplication
makes their difference zero.
-/
theorem area_rate (m k t : ℝ) (q p r s : ℝ → ℝ)
    (hq : HasDerivAt q (p t/m) t) (hp : HasDerivAt p (-k*q t) t)
    (hr : HasDerivAt r (s t/m) t) (hs : HasDerivAt s (-k*r t) t) :
    HasDerivAt (fun u => q u*s u - r u*p u) 0 t := by
  convert (hq.mul hs).sub (hr.mul hp) using 1
  ring

/-!
## 13. A variational path and its numerical shadow

The action of a path is the time integral of its Lagrangian. For a free
unit mass on two straight segments of unit duration, each velocity equals
the displacement during its segment. The action is therefore half the sum
of the two squared displacements. We can vary the intermediate point while
keeping the endpoints fixed.

**Scope.** This is a finite-dimensional variational problem. The final
comparison examines two exact update formulas for the unit oscillator,
with step size h and frequency one. It does not require the continuous
equations to hold between successive sample times.
-/

noncomputable def action (a x b : ℝ) := ((x-a)^2 + (b-x)^2)/2

/-!
**Lemma.** The derivative of the two-segment action with respect to the
intermediate point is 2x − a − b.

**Proof.** The first displacement contributes x − a. The second,
whose derivative with respect to x is −1, contributes −(b − x).
Adding yields the mismatch of the two velocities.
-/
lemma action_gradient (a x b : ℝ) :
    HasDerivAt (fun y => action a y b) (2*x-a-b) x := by
  have hx := hasDerivAt_id' x
  convert ((((hx.sub_const a).pow 2).add ((hx.const_sub b).pow 2)).div_const 2) using 1
  simp [action]
  ring

/-!
**Theorem.** The unique minimizer is the midpoint. Every other choice
strictly increases the action.

**Proof.** Subtract the action at the midpoint. Expansion gives exactly
the square of the displacement from that midpoint. It is nonnegative
and vanishes precisely for zero displacement.
-/
theorem stationary_path (a x b : ℝ) :
    action a ((a+b)/2) b ≤ action a x b ∧
    (action a ((a+b)/2) b = action a x b ↔ x = (a+b)/2) := by
  have h : action a x b - action a ((a+b)/2) b = (x-(a+b)/2)^2 := by
    unfold action
    ring
  constructor
  · linarith [sq_nonneg (x-(a+b)/2)]
  · constructor
    · intro he
      have hz : (x-(a+b)/2)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · rintro rfl
      rfl

/-!
**Example.** Advance q and p simultaneously using the old oscillator
rates p and −q. What happens to twice the energy q² + p²?

**Solution.** Expand the squared updates. The cross terms have opposite
signs while the squared increments add h² times the initial sum. The
result is the initial sum multiplied by 1 + h².
-/
theorem euler_growth (q p h : ℝ) :
    (q+h*p)^2 + (p-h*q)^2 = (1+h^2)*(q^2+p^2) := by
  ring

/-!
**Exercise.** Update the momentum first to P = p − hq, then update
the position to Q = q + hP. Find a conserved quadratic expression
by subtracting hqp from the initial sum of squares.

**Hint.** Substitute Q directly and keep P grouped until the last line.

**Solution.** Expanding Q² − hQP leaves q² + hqP. Add P² and factor
P(P + hq) = Pp. Replacing P by p − hq gives q² + p² − hqp. The
modified expression is preserved exactly, even though it differs from
twice the continuous energy.
-/
theorem modified_energy (q p h Q P : ℝ) (hp : P = p-h*q)
    (hq : Q = q+h*P) : Q^2+P^2-h*Q*P = q^2+p^2-h*q*p := by
  rw [hq, hp]
  ring

end ClassicalMechanics
