import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GeneralPhysicsI.Mechanics

/-!
# 01. Timing a moving object

A camera measures a distance d in metres over t seconds. The average speed for straight travel without reversal is d/t. Converting to kilometres per hour replaces d by d/1000 and t by t/3600. The value changes even though the journey stays the same.

For several legs of a trip, add distances and times separately before dividing. An arithmetic mean of the individual speeds weights every leg equally. That agrees with the whole trip only under special conditions.

**Scope.** We use real numbers for numerical values in compatible units. Units and signs are stated in the text. A theorem about a quotient uses explicit nonzero hypotheses whenever the derivation cancels a factor.
-/

/-!
**Lemma.** The speed computed in kilometres per hour is 18/5 times the speed in metres per second.

**Proof.** Dividing by t/3600 multiplies the numerator by 3600 and divides by t. Combine this factor with the length conversion 1/1000. Their ratio reduces to 18/5.
-/
lemma speedUnits (d t : ℝ) (ht : 0 < t) :
    (d / 1000) / (t / 3600) = 18 / 5 * (d / t) := by
  field_simp
  <;> ring

/-!
**Theorem.** For two equal distances d covered at positive speeds u and v, the overall speed equals 2uv/(u + v), provided d is positive.

**Proof.** The times are d/u and d/v. Their sum is d(u + v)/(uv). Divide the distance 2d by this sum and cancel the nonzero distance. The slower leg occupies more time, so it receives more weight.
-/
theorem equalLegs (d u v : ℝ) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    (2 * d) / (d / u + d / v) = 2 * u * v / (u + v) := by
  have ht : 0 < d / u + d / v := by positivity
  apply (div_eq_iff ht.ne').2
  field_simp
  <;> ring

/-!
**Workshop.** A runner completes the outward half of a course at 6 metres per second and the return half at 3. Determine the average speed and compare it with the arithmetic mean.

**Hint.** Imagine each half is 18 metres long.

**Solution.** The two example times are 3 and 6 seconds. A distance of 36 metres in 9 seconds gives 4 metres per second, below the arithmetic mean of 4.5. The equal distance theorem makes the answer independent of the chosen length.
-/
theorem outAndBack (d : ℝ) (hd : 0 < d) :
    2 * d / (d / 6 + d / 3) = 4 ∧ (4 : ℝ) < (6 + 3) / 2 := by
  rw [equalLegs d 6 3 hd (by norm_num) (by norm_num)]
  norm_num

/-!
# 02. Components and projection

A plane displacement is a pair (x, y) measured along perpendicular axes. Its squared length is x² + y². A direction (a, b) of length one gives a signed component ax + by along that direction. A perpendicular direction is (−b, a), obtained by rotating a quarter turn.

These two readings should carry the same information as the original pair. We will verify that the rotated coordinates preserve length and reconstruct the original point. This matters when an instrument is aligned with a slope rather than a horizontal axis.

**Scope.** The axes are orthogonal with a common scale. The identity a² + b² = 1 is the normalization of the measuring direction.
-/

/-!
**Theorem.** The sum of squares of the two rotated components equals the squared length of the displacement.

**Proof.** Expand both squares. The mixed terms 2abxy and −2abxy cancel. Both x² and y² have coefficient a² + b², which equals one.
-/
theorem rotatedLength (a b x y : ℝ) (h : a^2 + b^2 = 1) :
    (a * x + b * y)^2 + (-b * x + a * y)^2 = x^2 + y^2 := by
  linear_combination (x^2 + y^2) * h

/-!
**Lemma.** From rotated readings p and q, the original coordinates are x = ap − bq and y = bp + aq.

**Proof.** Substitute p = ax + by and q = −bx + ay. In ap − bq the y terms cancel and x acquires coefficient a² + b². In bp + aq the x terms cancel and y acquires the same coefficient.
-/
lemma reconstruct (a b x y p q : ℝ) (h : a^2 + b^2 = 1)
    (hp : p = a * x + b * y) (hq : q = -b * x + a * y) :
    x = a * p - b * q ∧ y = b * p + a * q := by
  rw [hp, hq]
  constructor
  · linear_combination -x * h
  · linear_combination -y * h

/-!
**Exercise.** A direction has components 3/5 and 4/5. A survey instrument reports 10 metres along this direction and 5 metres across it. Find x and y.

**Hint.** The two readings are taken on rotated axes. Rotate them back.

**Solution.** The direction has unit length since 9 + 16 = 25. For the first coordinate subtract 4 from 6 to obtain 2 metres. For the second add 8 and 3 to obtain 11 metres. Both descriptions give squared length 125.
-/
theorem surveyPoint (x y : ℝ) (hp : 10 = 3 / 5 * x + 4 / 5 * y)
    (hq : 5 = -(4 / 5) * x + 3 / 5 * y) :
    x = 2 ∧ y = 11 ∧ x^2 + y^2 = 125 := by
  have hx : x = 2 := by linarith
  have hy : y = 11 := by linarith
  rw [hx, hy]
  norm_num

/-!
# 03. When two trains meet

Let the front of a train have position x + ut, measured in metres at time t seconds. The constant u is the signed velocity. Two trains on parallel tracks have the same longitudinal position when the difference of their two position functions is zero.

A moving observer subtracts the same position from both readings at each instant. The difference is unchanged. Subtracting the motion of the slower train often reduces the problem to one moving object and one fixed marker.

**Scope.** The fronts are treated as points. The meeting time may be negative if the crossing already occurred. When velocities agree, equality of initial positions must be examined separately.
-/

/-!
**Lemma.** Subtracting an observer's position z + wt from both trains leaves the relative position x − y + (u − v)t.

**Proof.** Distribute the subtraction across the second reading. The two occurrences of z and wt have opposite signs. Group the remaining constant terms and the terms multiplying t.
-/
lemma relativePosition (x y u v z w t : ℝ) :
    (x + u * t - (z + w * t)) - (y + v * t - (z + w * t))
      = x - y + (u - v) * t := by
  ring

/-!
**Theorem.** For distinct velocities, the trains meet exactly at time (y − x)/(u − v).

**Proof.** Rearrange equality of the positions to obtain t(u − v) = y − x. Since the relative velocity is nonzero this is equivalent to the quotient formula. Multiplying back shows that the proposed time actually gives equal positions.
-/
theorem meetingTime (x y u v t : ℝ) (h : u ≠ v) :
    x + u * t = y + v * t ↔ t = (y - x) / (u - v) := by
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  constructor <;> intro he <;> linarith

/-!
**Exercise.** A train at 24 metres per second trails one at 16 metres per second by 400 metres. Compare the meeting time with the time needed to be 80 metres ahead.

**Hint.** Both intervals involve the same closing speed.

**Solution.** The closing speed is 8 metres per second. It takes 400/8 = 50 seconds to draw level. A lead of 80 metres needs a further 10 seconds, for 60 seconds in total.
-/
theorem overtaking (s t : ℝ) (hs : 24 * s = 400 + 16 * s)
    (ht : 24 * t = 400 + 16 * t + 80) :
    s = 50 ∧ t - s = 10 ∧ t = 60 := by
  constructor
  · linarith
  · constructor <;> linarith

/-!
# 04. Choosing a launch direction

A ball leaves level ground with horizontal velocity u and vertical velocity v. At time t its horizontal displacement is ut and its height is vt − gt²/2. Here g is the positive magnitude of the downward gravitational acceleration.

Holding the launch speed fixed amounts to holding u² + v² fixed. Trading horizontal speed for upward speed gives more flight time but less horizontal progress each second. A square identity tells us exactly where the tradeoff is best.

**Scope.** We neglect drag and use uniform gravity, a horizontal landing plane and point motion. The landing time is the nonzero root of the height equation.
-/

/-!
**Lemma.** At nonzero landing time t the horizontal range d satisfies gd = 2uv.

**Proof.** Factor the height equation as t times v − gt/2 equal to zero. Since t is nonzero, gt = 2v. Multiply by u and replace ut by d.
-/
lemma landingRange (u v g t d : ℝ) (ht : t ≠ 0)
    (hy : v * t - g * t^2 / 2 = 0) (hd : d = u * t) :
    g * d = 2 * u * v := by
  have hp : t * (g * t - 2 * v) = 0 := by linear_combination -2 * hy
  have hz := (mul_eq_zero.mp hp).resolve_left ht
  rw [hd]
  linear_combination u * hz

/-!
**Theorem.** At positive g the range cannot exceed the squared launch speed divided by g. Equality holds precisely when u and v agree.

**Proof.** Multiply the bound by g. Its gap is u² + v² − 2uv = (u − v)², which cannot be negative. A zero gap means u − v vanishes, and conversely equal components make the gap zero.
-/
theorem rangeOptimum (u v d g : ℝ) (hg : 0 < g) (hd : g * d = 2 * u * v) :
    d ≤ (u^2 + v^2) / g ∧ (d = (u^2 + v^2) / g ↔ u = v) := by
  rw [le_div_iff₀ hg, eq_div_iff hg.ne']
  constructor
  · linarith [sq_nonneg (u - v)]
  · constructor
    · intro he
      have hz : (u - v)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro he
      rw [he] at hd ⊢
      linarith

/-!
**Workshop.** With g taken as 10 metres per second squared, a ball has launch components 6 and 8 metres per second. How much range is lost relative to equal components at the same speed?

**Hint.** Compute the gap using the squared difference of the components.

**Solution.** The squared speed is 100. The ideal range is 10 metres, whereas the actual range is 96/10 metres. The difference is 4/10, or two fifths of a metre.
-/
theorem rangePenalty (d : ℝ) (hd : 10 * d = 2 * 6 * 8) :
    (6^2 + 8^2) / 10 - d = 2 / 5 := by
  linarith

/-!
# 05. Two bodies and one string

Connect a hanging mass M to a glider of mass m on a horizontal track by a taut string passing over a pulley. Choose positive directions downward for M and toward the pulley for m. The string constraint gives a common acceleration a. A resisting force f opposes the glider.

Newton's law states that the net force is mass times acceleration. The hanging body therefore satisfies Mg − T = Ma and the glider satisfies T − f = ma, where T denotes the tension. Adding these equations removes the internal force.

**Scope.** We use kilograms, metres, seconds and newtons. The string has negligible mass and stretch, the pulley has negligible inertia, and the specified resistance is constant while the glider moves forward.
-/

/-!
**Theorem.** With positive total mass the acceleration is (Mg − f)/(M + m).

**Proof.** Add the equations for the two bodies, cancelling T. Factor out a on the right. Dividing by total mass gives the result, including zero acceleration when the resistance matches the hanging weight.
-/
theorem stringAcceleration (M m g T f a : ℝ) (hs : 0 < M + m)
    (hM : M * g - T = M * a) (hm : T - f = m * a) :
    a = (M * g - f) / (M + m) := by
  apply (eq_div_iff hs.ne').2
  linarith

/-!
**Lemma.** For a glider with positive mass and positive acceleration the tension exceeds the resistance.

**Proof.** The difference T − f equals ma. Each factor in the product is positive. A positive difference means that the pull exceeds the resistance.
-/
lemma tensionExceedsDrag (m T f a : ℝ) (hm : 0 < m) (ha : 0 < a)
    (h : T - f = m * a) : f < T := by
  linarith [mul_pos hm ha]

/-!
**Exercise.** A 2 kg hanging mass drives a 3 kg glider against 5 newtons of resistance. Use g = 10 metres per second squared. Determine a and T.

**Hint.** Find the common acceleration before recovering the internal force.

**Solution.** The hanging weight is 20 newtons. The net driving force is 15 newtons on 5 kg, giving 3 metres per second squared. Accelerating the glider takes 9 newtons beyond the resistance, so the tension is 14 newtons.
-/
theorem gliderTrial (a T : ℝ)
    (hM : 2 * 10 - T = 2 * a) (hm : T - 5 = 3 * a) :
    a = 3 ∧ T = 14 := by
  constructor <;> linarith

/-!
# 06. Friction on a banked surface

Consider a crate resting on an inclined ramp. Resolve its weight W into a downhill component Ws and a normal component Wc. The positive numbers s and c are the sine and cosine of the ramp angle. Static friction can adjust up to a maximum equal to its coefficient μ times the normal force.

With no other applied forces, equilibrium requires an uphill friction force Ws. The available capacity is μWc. To test whether rest is possible, compare the required force with this capacity. Setting friction equal to its maximum at every angle would erase the distinction between rest and impending slip.

**Scope.** We assume a rigid body without tipping and use the dry static friction model. The inequality addresses possible equilibrium, not the motion after sliding starts.
-/

/-!
**Theorem.** For positive weight and cosine, the force requirement is met exactly when μ is at least s/c.

**Proof.** Factor W from both sides of Ws ≤ μWc. Positivity permits cancellation without reversing the inequality. The remaining s ≤ μc is equivalent to s/c ≤ μ since c is positive.
-/
theorem noSlip (W s c μ : ℝ) (hW : 0 < W) (hc : 0 < c) :
    W * s ≤ μ * (W * c) ↔ s / c ≤ μ := by
  rw [div_le_iff₀ hc, show μ * (W * c) = W * (μ * c) by ring]
  exact mul_le_mul_iff_right₀ hW

/-!
**Example.** If the crate rests at a given angle, doubling its weight while keeping the coefficient fixed doubles the available margin of friction.

**Proof.** Subtract the required force from the capacity at weight 2W. Both terms have the common factor two. Factoring it out leaves the original margin, regardless of its sign.
-/
theorem doubledMargin (W s c μ : ℝ) :
    μ * (2 * W * c) - 2 * W * s = 2 * (μ * (W * c) - W * s) := by
  ring

/-!
**Exercise.** A ramp has s = 3/5 and c = 4/5. Can a crate of any positive weight remain at rest with μ = 7/10?

**Hint.** Compare two ratios without assigning a mass.

**Solution.** The minimum coefficient is (3/5)/(4/5) = 3/4. The specified 7/10 is smaller. Therefore the required force exceeds capacity at every positive weight in this model.
-/
theorem steepRamp (W : ℝ) (hW : 0 < W) :
    ¬ W * (3 / 5) ≤ (7 / 10) * (W * (4 / 5)) := by
  rw [noSlip W (3 / 5) (4 / 5) (7 / 10) hW (by norm_num)]
  norm_num


/-!
# 07. A force that changes with position

A spring pulls a cart with force F(x) = −kx when stretched x metres from equilibrium. Define a potential energy U(x) = kx²/2. For a force varying linearly with position, the signed work from a to b is displacement times the mean of the two endpoint forces. This is the signed area of a trapezoid under the force graph.

The sign matters. During stretching, the spring pulls opposite to the displacement and stores energy. During return, its force can accelerate the cart. Splitting the trip at an intermediate position should leave the total work unchanged.

**Scope.** We adopt the trapezoid rule as the exact work formula for an affine force. The spring has a fixed stiffness and no hysteresis.
-/

/-!
**Theorem.** The work done by the spring equals the initial potential minus the final potential.

**Proof.** The mean endpoint force is −k(a + b)/2. Multiply by b − a. The product (a + b)(b − a) reduces to b² − a², so the negative sign reverses the order of the potentials.
-/
theorem springWork (k a b : ℝ) :
    ((-k * a) + (-k * b)) / 2 * (b - a) = k * a^2 / 2 - k * b^2 / 2 := by
  ring

/-!
**Lemma.** Inserting an intermediate stop c gives the same total spring work, even if the cart reverses direction there.

**Proof.** Apply the potential difference formula to each leg. The first leg contributes −U(c) at its end, while the second begins with U(c). They cancel. The remaining endpoint terms give the direct work.
-/
lemma workThroughStop (k a b c : ℝ) :
    ((-k * a) + (-k * c)) / 2 * (c - a) +
    ((-k * c) + (-k * b)) / 2 * (b - c) =
    ((-k * a) + (-k * b)) / 2 * (b - a) := by
  rw [springWork, springWork, springWork]
  ring

/-!
**Workshop.** A spring of stiffness 200 newtons per metre moves from extension 0.1 m to 0.3 m and back to 0.2 m. Find its work on each leg and the total.

**Hint.** Compute the three stored energies first.

**Solution.** The energies are 1, 9 and 4 joules. The first leg transfers −8 joules to the cart and the second returns 5 joules. Together they transfer −3 joules, as a direct move from the first to last extension would.
-/
theorem springTrip :
    (200 : ℝ) * (1 / 10)^2 / 2 - 200 * (3 / 10)^2 / 2 = -8 ∧
    (200 : ℝ) * (3 / 10)^2 / 2 - 200 * (2 / 10)^2 / 2 = 5 ∧
    (-8 : ℝ) + 5 = -3 := by
  norm_num

/-!
# 08. Choosing the zero of energy

Near the surface of a planet, a mass m at height y has gravitational potential mgy relative to the chosen floor. Its kinetic energy at speed v is mv²/2. If gravity is the only force doing work, the sum is constant between two points on a trajectory.

Changing the reference floor affects the numerical value assigned to potential energy. It should have no effect on a predicted speed. We can expose this symmetry by translating every height by the same distance.

**Scope.** Gravity is uniform and points downward. Speeds are magnitudes. The model describes translation without friction or changes of internal energy.
-/

/-!
**Lemma.** Subtracting a common reference height z from two heights a and b preserves the difference of their potentials.

**Proof.** Distribute mg over both shifted heights. Each contains the term −mgz. The subtraction cancels those equal terms and leaves mg(a − b).
-/
lemma heightOrigin (m g a b z : ℝ) :
    m * g * (a - z) - m * g * (b - z) = m * g * (a - b) := by
  ring

/-!
**Theorem.** A nonzero mass descending from a to b with conserved mechanical energy gains 2g(a − b) in squared speed.

**Proof.** Rearrange the energy equation to put the change in kinetic energy on one side and the lost gravitational potential on the other. Multiply by two and cancel the common mass. The track shape has disappeared.
-/
theorem descent (m g a b u v : ℝ) (hm : m ≠ 0)
    (he : m * u^2 / 2 + m * g * a = m * v^2 / 2 + m * g * b) :
    v^2 - u^2 = 2 * g * (a - b) := by
  apply mul_left_cancel₀ hm
  linear_combination -2 * he

/-!
**Exercise.** A bead starts at 2 metres per second and descends 3 metres. Use g = 10 metres per second squared. What speed does the energy balance predict?

**Hint.** Square the initial speed before adding the gravitational contribution.

**Solution.** The squared speed becomes 4 + 60 = 64. The nonnegative root is 8 metres per second. The direction of travel would require additional information about the track.
-/
theorem beadSpeed (v : ℝ) (hv : 0 ≤ v) (he : v^2 - 2^2 = 2 * 10 * 3) :
    v = 8 := by
  have h : (v - 8) * (v + 8) = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h <;> linarith

/-!
# 09. Carts that lock together

A cart of mass m moves at signed velocity u and another of mass n moves at velocity v. During a short collision they lock and depart at common velocity w. Linear momentum is mass times velocity. With negligible external impulse the total momentum is unchanged, so (m + n)w = mu + nv.

The question of kinetic energy needs its own calculation. A loss of kinetic energy can appear as deformation, heat or vibration. Relative velocity, measured before impact, will determine the amount.

**Scope.** We assume one dimensional motion and sticking after impact. Energy loss refers only to the translational kinetic energy of the two carts.
-/

/-!
**Lemma.** The initial doubled kinetic energy times total mass, minus total momentum squared, is mn(u − v)².

**Proof.** Expand (m + n)(mu² + nv²). Removing (mu + nv)² cancels the terms in m² and n². The remaining terms have common factor mn and form the square u² − 2uv + v².
-/
lemma relativeEnergy (m n u v : ℝ) :
    (m + n) * (m * u^2 + n * v^2) - (m * u + n * v)^2 =
      m * n * (u - v)^2 := by
  ring

/-!
**Theorem.** When total mass is positive, the kinetic energy lost on sticking is mn(u − v)² divided by twice the total mass.

**Proof.** Multiply the proposed loss by 2(m + n). The final kinetic term becomes the square of the final momentum. Replace this by the initial momentum squared using conservation. The preceding identity now gives the numerator.
-/
theorem stickingLoss (m n u v w : ℝ) (hs : 0 < m + n)
    (hp : (m + n) * w = m * u + n * v) :
    m * u^2 / 2 + n * v^2 / 2 - (m + n) * w^2 / 2 =
      m * n * (u - v)^2 / (2 * (m + n)) := by
  apply (eq_div_iff (by positivity : 2 * (m + n) ≠ 0)).2
  rw [← relativeEnergy, ← hp]
  ring

/-!
**Workshop.** A 2 kg cart travels right at 4 metres per second and a 1 kg cart travels left at 2 metres per second. Find their joint velocity and energy loss.

**Hint.** Give the second velocity a negative sign.

**Solution.** The total momentum is 8 − 2 = 6 kilogram metres per second. Divide by 3 kg to get 2 metres per second to the right. Kinetic energy falls from 18 to 6 joules, a loss of 12 joules.
-/
theorem lockedCarts (w : ℝ) (hp : (2 + 1) * w = 2 * 4 + 1 * (-2)) :
    w = 2 ∧ 2 * 4^2 / 2 + 1 * (-2)^2 / 2 - (2 + 1) * w^2 / 2 = 12 := by
  have hw : w = 2 := by linarith
  rw [hw]
  norm_num

/-!
# 10. Rotation about a fixed axle

A point on a wheel at radius r has tangential speed rω when the wheel turns at angular speed ω radians per second. Summing the kinetic energies of the moving parts suggests the moment of inertia I, the sum of each mass times its squared distance to the axle.

For a pair of identical masses on opposite ends of a light rod, shifting the axle changes both distances. The linear terms in the shift have opposite signs. Their cancellation explains why the centre is a special place to put the axle.

**Scope.** The rod is rigid and massless. Positions along the rod can be signed since only squared distances enter the inertia.
-/

/-!
**Lemma.** The rotational energy of two point masses m and n at radii r and s equals Iω²/2 with I = mr² + ns².

**Proof.** Use the tangential speeds rω and sω in the translational energy formula. Both squared speeds contain ω². Factoring out ω²/2 leaves the sum defining I.
-/
lemma rotationalEnergy (m n r s ω : ℝ) :
    m * (r * ω)^2 / 2 + n * (s * ω)^2 / 2 =
      (m * r^2 + n * s^2) * ω^2 / 2 := by
  ring

/-!
**Theorem.** Two equal masses m at positions r and −r gain 2md² in inertia if the axle shifts from the centre to d.

**Proof.** Square each offset from d. The mixed terms are −2rd and 2rd. Their sum vanishes. The two r² contributions recover the centre inertia, and the two d² contributions give the increase.
-/
theorem shiftedAxle (m r d : ℝ) :
    m * (r - d)^2 + m * (-r - d)^2 = 2 * m * r^2 + 2 * m * d^2 := by
  ring

/-!
**Exercise.** Prove that for positive mass no axle displacement can reduce the inertia below the centre value.

**Hint.** Look at the sign of the correction term.

**Solution.** The difference from the centre value is twice the mass times a square. Both factors are nonnegative. Thus the centre gives a minimum even if the shift takes the axle outside the rod.
-/
theorem centralMinimum (m r d : ℝ) (hm : 0 < m) :
    2 * m * r^2 ≤ m * (r - d)^2 + m * (-r - d)^2 := by
  rw [shiftedAxle]
  exact le_add_of_nonneg_right (by positivity)

/-!
# 11. Angular momentum and internal work

A spinning platform and rider have angular momentum L = Iω about the vertical axle. With negligible external torque this product is conserved. Drawing a mass toward the axis reduces I, so the platform spins faster.

To see where the extra kinetic energy comes from, multiply the energy Iω²/2 by twice the inertia. The product equals L². At fixed angular momentum the energy is therefore inversely proportional to inertia. The rider's muscles can supply the difference.

**Scope.** We compare two steady rotations about the same axis. Inertia is positive and the body's internal motions have stopped at each observation.
-/

/-!
**Theorem.** If the initial inertia and speed are I and u and the final values are J and v, conservation gives J times the final energy equal to I times the initial energy.

**Proof.** Square the equation Jv = Iu. Divide by two and group one inertia factor with each squared speed to expose the corresponding kinetic energy.
-/
theorem spinEnergyInvariant (I J u v : ℝ) (h : J * v = I * u) :
    J * (J * v^2 / 2) = I * (I * u^2 / 2) := by
  have hs := congrArg (fun x : ℝ => x^2) h
  change (J * v)^2 = (I * u)^2 at hs
  linear_combination (1 / 2) * hs

/-!
**Example.** If the final inertia is half the initial inertia, the angular velocity doubles.

**Proof.** Substitute J = I/2 into momentum conservation. Multiply by two and cancel the nonzero initial inertia. This preserves the direction of rotation.
-/
theorem spinUp (I u v : ℝ) (hi : 0 < I) (h : I / 2 * v = I * u) :
    v = 2 * u := by
  apply mul_left_cancel₀ hi.ne'
  linear_combination 2 * h

/-!
**Exercise.** A platform initially spins at 3 radians per second with inertia 8 kilogram metres squared. Its inertia falls to 4 in the same units. How much work must be supplied if all work increases kinetic energy?

**Hint.** Determine the new angular velocity first.

**Solution.** Angular momentum is 24, giving final angular velocity 6 radians per second. The energies are 36 and 72 joules. Their difference requires 36 joules of internal work.
-/
theorem riderWork (v W : ℝ) (h : 4 * v = 8 * 3)
    (hw : W = 4 * v^2 / 2 - 8 * 3^2 / 2) : W = 36 := by
  have hv : v = 6 := by linarith
  rw [hw, hv]
  norm_num

/-!
# 12. Balancing a beam

A light horizontal beam spans a distance L between two supports. An object of weight W rests a distance x from the left end. Let A and B be the upward support forces at the left and right ends. Equilibrium requires both zero net force and zero net torque.

Torque about a pivot is the signed moment of force. A perpendicular force acting farther from the pivot has a larger turning effect. Taking moments about the left support removes A and gives BL = Wx. Vertical balance gives A + B = W.

**Scope.** The beam has negligible weight and does not bend. We consider a single vertical point load and reactions at the endpoints.
-/

/-!
**Theorem.** The two support forces are A = W(L − x)/L and B = Wx/L when the span is positive.

**Proof.** Divide the moment equation by L for B. To find A multiply the force balance by L and subtract the moment equation. The remaining AL is W(L − x). Divide once more by L.
-/
theorem beamReactions (A B W L x : ℝ) (hl : 0 < L)
    (hf : A + B = W) (ht : B * L = W * x) :
    A = W * (L - x) / L ∧ B = W * x / L := by
  constructor
  · apply (eq_div_iff hl.ne').2
    linear_combination L * hf - ht
  · exact (eq_div_iff hl.ne').2 ht

/-!
**Lemma.** If both balances hold, the net torque vanishes about any point p on the line of the beam.

**Proof.** The lever arms of the reactions are −p and L − p. The load arm is x − p. Expanding the total signed moment leaves BL − Wx minus p times A + B − W. Each difference vanishes independently.
-/
lemma pivotChoice (A B W L x p : ℝ)
    (hf : A + B = W) (ht : B * L = W * x) :
    A * (-p) + B * (L - p) - W * (x - p) = 0 := by
  linear_combination ht - p * hf

/-!
**Workshop.** A 6 metre beam carries a 450 newton load. The right reaction is twice the left reaction. Locate the load.

**Hint.** Force balance fixes the reactions before the load position is known.

**Solution.** Three copies of the smaller reaction add to 450 newtons. Thus A is 150 and B is 300. Balancing moments gives 450x = 1800, so x is 4 metres from the left.
-/
theorem locateLoad (A B x : ℝ) (hf : A + B = 450)
    (hr : B = 2 * A) (ht : B * 6 = 450 * x) :
    A = 150 ∧ B = 300 ∧ x = 4 := by
  constructor
  · linarith
  · constructor <;> linarith


/-!
# 13. Measuring a planet from orbit

A satellite in a circular orbit turns even at constant speed. Its acceleration points inward and has magnitude v²/r. Model the gravitational acceleration by μ/r², where μ is the gravitational parameter of the central body. Equating them at a positive radius gives rv² = μ.

A useful comparison needs no value for the planet's mass. Measure the radius from the centre, in metres, and the speed in metres per second. The product rv² should be constant across circular orbits. A failure of this test can signal an eccentric orbit or a poor radius estimate.

**Scope.** A point mass moves under one central attraction. The orbit is circular and the radius is positive. Atmospheric drag and the motion of the central body are ignored.
-/

/-!
**Lemma.** The acceleration balance implies rv² = μ.

**Proof.** Multiply the equality by the square of the radius. It is a legal cancellation because the radius is positive. The left side retains one factor of r and the right side retains none.
-/
lemma orbitalParameter (r v μ : ℝ) (hr : 0 < r) (h : v^2 / r = μ / r^2) :
    r * v^2 = μ := by
  have h₁ := (div_eq_div_iff hr.ne' (pow_ne_zero 2 hr.ne')).mp h
  apply mul_right_cancel₀ hr.ne'
  linear_combination h₁

/-!
**Theorem.** At four times the radius the nonnegative circular speed is half as large.

**Proof.** Equate the two products and cancel the original positive radius. The first speed squared equals the square of twice the second. Factor the difference of squares. If their sum vanishes, both speeds are zero. Otherwise their difference vanishes.
-/
theorem orbitalScaling (r u v : ℝ) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : r * u^2 = (4*r) * v^2) : u = 2*v := by
  have h₁ : u^2 = 4 * v^2 := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination h
  have h₂ : (u - 2*v) * (u + 2*v) = 0 := by linear_combination h₁
  rcases mul_eq_zero.mp h₂ with p | p <;> linarith

/-!
**Workshop.** An inner satellite travels at 7600 m/s. The outer radius is four times as large. Find the outer speed.

**Hint.** Use the speed ratio before substituting any gravitational constant.

**Solution.** The inner speed equals twice the outer speed. Dividing 7600 by two gives 3800 m/s.
-/
theorem outerSpeed (r v : ℝ) (hr : 0 < r) (hv : 0 ≤ v)
    (h : r * 7600^2 = (4*r) * v^2) : v = 3800 := by
  linarith [orbitalScaling r 7600 v hr (by norm_num) hv h]

/-!
# 14. Flow through a narrowing pipe

Trace a plug of liquid through a tube. At speed v the plug moves a distance vt in time t. Multiplying by cross-sectional area A gives its volume. Volume per second is therefore Av. A steady stream cannot store liquid between two cross sections.

The increase of speed in a narrow throat also changes pressure. For an ideal horizontal stream, use the balance p + ρv²/2 = constant, where ρ is density. This equation adds pressure and kinetic energy per unit volume, both measured in pascals.

**Scope.** Steady incompressible flow, uniform section speeds, equal elevations and negligible dissipation are model assumptions.
-/

/-!
**Lemma.** Halving a nonzero area doubles the speed at fixed volume flow.

**Proof.** Replace the second area by A/2. Multiply by two and cancel A. The result equates the new speed to twice the original one.
-/
lemma throatSpeed (A u v : ℝ) (hA : 0 < A) (h : A*u = (A/2)*v) :
    v = 2*u := by
  apply mul_left_cancel₀ hA.ne'
  linear_combination -2*h

/-!
**Theorem.** Doubling the speed from u to 2u reduces the static pressure by 3ρu²/2.

**Proof.** Subtract the two energy balances. The kinetic term at the throat is four times its inlet value, so the increase is three inlet kinetic terms. The pressure drop supplies precisely that difference.
-/
theorem throatPressure (p q ρ u v : ℝ) (hv : v = 2*u)
    (h : p + ρ*u^2/2 = q + ρ*v^2/2) : p - q = 3*ρ*u^2/2 := by
  rw [hv] at h
  linear_combination h

/-!
**Exercise.** Water of density 1000 kg/m³ enters at 2 m/s. Its speed doubles. Find the pressure drop in pascals.

**Hint.** Square the inlet speed before applying the density factor.

**Solution.** Three halves times 1000 times four is 6000. The throat is 6000 Pa below the inlet pressure.
-/
theorem waterDrop (p q : ℝ) (h : p + 1000*2^2/2 = q + 1000*4^2/2) :
    p - q = 6000 := by linarith

/-!
# 15. An oscillator in phase space

A spring moves a mass back and forth. Describe the state by position x and velocity v. Newton's equation for an ideal spring has acceleration a = −ω²x. For a trial motion x(t) = A cos(ωt), differentiation determines both the velocity and the acceleration.

The ordered pair (ωx,v) moves around a circle. This is a picture of the changing state, not a drawing of the mass moving on the bench. At a turning point the entire radius lies along the first coordinate.

**Scope.** Time is in seconds, displacement in metres and ω in radians per second. There is no external drive or damping.
-/

/-!
**Lemma.** The derivative of A cos(ωt) is A times the product of −sin(ωt) and ω.

**Proof.** The phase ωt has derivative ω. Apply the chain rule to cosine and multiply the result by the constant amplitude.
-/
lemma springVelocity (A ω t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.cos (ω*s))
      (A * (-Real.sin (ω*t) * ω)) t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul ω).cos).const_mul A

/-!
**Theorem.** For this motion, (ωx)² + v² equals (ωA)² at every phase θ.

**Proof.** Substitute x = A cos θ and v = −Aω sin θ. Factor the common square (ωA)². The remaining sum of squared sine and cosine is one.
-/
theorem springCircle (A ω θ : ℝ) :
    (ω * (A * Real.cos θ))^2 + (A * (-Real.sin θ * ω))^2 = (ω*A)^2 := by
  linear_combination (ω*A)^2 * Real.sin_sq_add_cos_sq θ

/-!
**Exercise.** A phase circle has radius five in speed units. Find the nonnegative velocity when the first coordinate is three.

**Hint.** Compute the squared second coordinate.

**Solution.** Subtraction leaves sixteen. The two algebraic roots are four and negative four. The indicated direction selects four.
-/
theorem phaseReading (v : ℝ) (hv : 0 ≤ v) (h : 3^2 + v^2 = 5^2) :
    v = 4 := by nlinarith

/-!
# 16. A string with fixed ends

Send a sinusoidal disturbance down a string and reflect it. A wave of the same amplitude returns. Adding the two displacements separates a spatial factor from a time factor. A node is a position where the displacement vanishes at every time.

For the pattern 2A sin(kx) cos(ωt), the position x = 0 is a node. If the other end is a node after n half wavelengths, then nλ = 2L. With speed c = fλ this predicts a frequency proportional to n.

**Scope.** The displacements superpose linearly. Both waves have the same amplitude and frequency. A physical mode uses positive length, speed, wavelength and mode number.
-/

/-!
**Theorem.** Adding sine waves with phases α − β and α + β gives 2 sin α cos β for unit amplitude.

**Proof.** Expand both sines. The terms containing cos α sin β have opposite signs and cancel. The two surviving copies of sin α cos β combine.
-/
theorem standingPattern (α β : ℝ) :
    Real.sin (α-β) + Real.sin (α+β) = 2 * Real.sin α * Real.cos β := by
  rw [Real.sin_sub, Real.sin_add]
  ring

/-!
**Lemma.** The mode and speed equations imply 2Lf = nc.

**Proof.** Replace 2L by nλ and c by fλ. The two expressions now contain the same three factors.
-/
lemma modeLaw (L f n c wave : ℝ) (h : n*wave = 2*L) (hc : c = f*wave) :
    2*L*f = n*c := by rw [← h, hc]; ring

/-!
**Workshop.** A 0.75 m string has a wave speed of 150 m/s. Find the frequency of its third mode.

**Hint.** Three half wavelengths fit into the length.

**Solution.** The mode law gives 1.5f = 450. Division yields 300 cycles per second.
-/
theorem stringPitch (f : ℝ) (h : 2 * (3/4) * f = 3 * 150) :
    f = 300 := by linarith

/-!
# 17. Locating a wall by echoes

A pulse travels to a wall and returns along the same path. If the wall is d metres away and the speed is c metres per second, the total journey lasts 2d/c seconds. The electronics may add a fixed delay b to every reading.

Two readings with the same delay can reveal a change of distance even if b is unknown. This is a useful experimental pattern. Remove the nuisance parameter before inferring the quantity of interest.

**Scope.** The wall is stationary during each measurement. Sound speed and electronic delay are constant between readings. No Doppler correction is included.
-/

/-!
**Lemma.** Removing the common delay from a reading and multiplying by the speed gives twice the distance.

**Proof.** Subtract the delay. The remaining time is the round-trip distance divided by the nonzero speed. Multiplication cancels that divisor.
-/
lemma echoDistance (d c b : ℝ) (hc : 0 < c) :
    c * ((2*d/c + b) - b) = 2*d := by
  rw [add_sub_cancel_right, mul_div_cancel₀ _ hc.ne']

/-!
**Theorem.** The speed multiplied by the difference of the two measured times equals twice the change of distance.

**Proof.** Subtract the two corrected distance equations. The terms involving the common delay cancel, leaving only the difference of the raw readings.
-/
theorem echoDifference (d e c b : ℝ) (hc : 0 < c) :
    c * ((2*e/c+b) - (2*d/c+b)) = 2*(e-d) := by
  linear_combination echoDistance e c b hc - echoDistance d c b hc

/-!
**Exercise.** The later echo arrives 0.02 seconds later at speed 340 m/s. Find the change in distance.

**Hint.** Separate the round-trip length from the one-way distance.

**Solution.** The extra round trip is 6.8 metres. Halving this gives a wall displacement of 3.4 metres away from the receiver.
-/
theorem echoTrial (d e : ℝ) (h : 340 * (2/100) = 2*(e-d)) :
    e-d = 17/5 := by linarith

end GeneralPhysicsI.Mechanics
