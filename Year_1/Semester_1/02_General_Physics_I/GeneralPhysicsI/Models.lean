import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GeneralPhysicsI.Models

/-!
# 01. Two marks on a scale

A sensor returns y counts at physical input x metres. Our first model is
y = g x + b. The gain g is in counts per metre and the offset b is in
counts. Calibration means inferring these two unknowns from known inputs.
Every equation we use is a mathematical assumption about a device. A Lean
proof certifies its consequences. An experiment decides whether those
assumptions describe the device well enough.

**Scope.** We represent quantities by real readings in the units specified.
The units are part of the model description. Lean checks the algebra on
the readings. Noise, rounding and drift are excluded in this chapter.
-/

/-!
**Lemma.** The difference in output between two inputs equals the gain
times their separation, independently of the offset.

**Proof.** Subtract the first expression from the second. The identical
offsets cancel. Factoring out g leaves the signed input separation.
-/
lemma offset_cancels (g b x₁ x₂ : ℝ) :
    (g * x₂ + b) - (g * x₁ + b) = g * (x₂ - x₁) := by
  ring

/-!
**Theorem.** Two affine calibrations agreeing at two distinct inputs must
have the same gain and the same offset.

**Proof.** Subtract the agreement equations. The difference of the gains
times the input separation vanishes. The separation is nonzero, so the
gains agree. Substitute into the first agreement equation and cancel the
common product to recover equality of offsets.
-/
theorem two_marks {g b G B x y : ℝ} (hxy : x ≠ y)
    (hx : g * x + b = G * x + B) (hy : g * y + b = G * y + B) :
    g = G ∧ b = B := by
  have h : (g - G) * (x - y) = 0 := by linarith
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hxy))
  subst G
  exact ⟨rfl, by linarith⟩

/-!
**Example.** A reading of 7 counts at zero metres and 19 counts at
three metres fixes the gain at 4 and the offset at 7.

**Proof.** At the origin only the offset remains. Subtract the seven
counts from the second reading to obtain 12 counts over three metres,
or four counts per metre.
-/
theorem fit_scale {g b : ℝ} (h₀ : g * 0 + b = 7) (h₃ : g * 3 + b = 19) :
    g = 4 ∧ b = 7 := by
  constructor <;> linarith

/-!
**Workshop.** Can the same scale read 16 counts at two metres without
changing its calibration?

**Hint.** Use the two original marks before examining the third.

**Solution.** The marks force gain 4 and offset 7. At two metres the
predicted output is 8 + 7 = 15 counts. A reading of 16 is incompatible
with those exact data. Which mark is faulty cannot be inferred.
-/
theorem reject_third_mark {g b : ℝ} (h₀ : g * 0 + b = 7) (h₃ : g * 3 + b = 19) :
    g * 2 + b ≠ 16 := by
  obtain ⟨rfl, rfl⟩ := fit_scale h₀ h₃
  norm_num

/-!
# 02. What repeats can tell us

Let z be a length in millimetres. An instrument with tolerance r promises
that every reported value x satisfies |x − z| ≤ r. The absolute value
discards the sign of the error. A repeated measurement can test this
promise even without a standard of known length.

**Scope.** All readings are assumed to concern the same fixed length.
These are worst-case statements. We assume no distribution and no
statistical independence.
-/

/-!
**Lemma.** If the reading x is within r of z, then the possible true
lengths run from x − r to x + r, inclusive.

**Proof.** The tolerance says that x − z is between −r and r. Solving
the right inequality gives the lower bound on z. Solving the left gives
the upper bound.
-/
lemma possible_lengths {x z r : ℝ} (hx : |x - z| ≤ r) :
    x - r ≤ z ∧ z ≤ x + r := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  constructor <;> linarith

/-!
**Theorem.** Two readings x and y can share some real target z at
tolerance r exactly when their distance is at most 2r.

**Proof.** If z exists, apply the triangle inequality through z.
Conversely take z to be the midpoint. The two signed errors are half
the difference and its opposite. Both magnitudes are therefore at most r.
-/
theorem compatible_pair (x y r : ℝ) :
    (∃ z, |x - z| ≤ r ∧ |y - z| ≤ r) ↔ |x - y| ≤ 2 * r := by
  constructor
  · rintro ⟨z, hx, hy⟩
    obtain ⟨a, b⟩ := possible_lengths hx
    obtain ⟨c, d⟩ := possible_lengths hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨a, b⟩ := abs_le.mp h
    refine ⟨(x + y) / 2, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-!
**Example.** Readings 80 and 83 millimetres cannot both be within
one millimetre of the same true value.

**Proof.** The separation is 3 millimetres, while twice the tolerance
is only 2. The compatibility test fails.
-/
theorem incompatible_pair :
    ¬ ∃ z : ℝ, |80 - z| ≤ 1 ∧ |83 - z| ≤ 1 := by
  rw [compatible_pair]
  norm_num

/-!
**Exercise.** Both readings have a common positive bias r. Does their
arithmetic mean reduce this error?

**Hint.** Substitute z + r for both readings before taking the difference.

**Solution.** Their sum is 2z + 2r. Division by two and subtraction of
z leave precisely r. Repetition alone gives no reduction in this case.
-/
theorem shared_bias (z r : ℝ) : ((z + r) + (z + r)) / 2 - z = r := by
  ring

/-!
# 03. Reconstructing an acceleration

For a cart moving along a track, let the position in metres at time t
seconds be x + vt + at² / 2. Here x is the initial position, v the
initial velocity in metres per second, and a a constant acceleration in
metres per second squared. A camera taking equally spaced frames sees
positions rather than velocities.

**Scope.** Sampling is exact and all times refer to one clock. The
quadratic trajectory is a hypothesis that can be challenged with data.
-/

/-!
**Lemma.** The signed displacement between the frames at t − h and t + h
is 2h times the central velocity v + at.

**Proof.** The initial positions cancel. The linear terms contribute
2hv. The difference of squares of the times is 4th, producing 2ath
after multiplication by a / 2. Factor the common 2h.
-/
lemma symmetric_frames (x v a t h : ℝ) :
    (x + v * (t + h) + a * (t + h)^2 / 2) -
      (x + v * (t - h) + a * (t - h)^2 / 2) = 2 * h * (v + a * t) := by
  ring

/-!
**Theorem.** Add the outer positions and subtract twice the central one.
The result is a times h², independent of initial position and velocity.

**Proof.** The constant and linear terms cancel exactly in this
combination. Expanding the quadratic terms leaves two copies of h².
The coefficient a / 2 turns these into ah².
-/
theorem second_difference (x v a t h : ℝ) :
    (x + v * (t + h) + a * (t + h)^2 / 2) -
      2 * (x + v * t + a * t^2 / 2) +
      (x + v * (t - h) + a * (t - h)^2 / 2) = a * h^2 := by
  ring

/-!
**Example.** Three frames at two-second spacing show positions 3, 5
and 15 metres. If they satisfy the second difference law, the acceleration
is 2 metres per second squared.

**Proof.** The second difference is 15 − 10 + 3 = 8 metres. The square
of the spacing is 4 seconds squared. Dividing gives 2.
-/
theorem three_frames {a : ℝ} (h : 15 - 2 * 5 + 3 = a * 2^2) : a = 2 := by
  linarith

/-!
**Workshop.** A fourth frame reads 30 metres. Can the two overlapping
triples follow the same constant acceleration at the original spacing?

**Hint.** Reuse the acceleration obtained from the first triple.

**Solution.** The next second difference is 30 − 30 + 5 = 5 metres.
The first triple predicts 8 metres for every such difference. Thus
no single acceleration can satisfy both equations.
-/
theorem fourth_frame :
    ¬ ∃ a : ℝ, 15 - 2 * 5 + 3 = a * 2^2 ∧ 30 - 2 * 15 + 5 = a * 2^2 := by
  rintro ⟨a, h, h'⟩
  linarith [three_frames h]

/-!
# 04. Testing a step of an oscillator

Choose displacement and velocity units so that the conserved energy of
an ideal harmonic oscillator is proportional to x² + v². A numerical
step replaces the pair by (cx + sv, cv − sx). The coefficients are
dimensionless. We can test a proposed integrator without knowing the
future trajectory.

**Scope.** The result is a statement about one discrete update in
normalized coordinates. Energy preservation does not ensure the
correct time or direction of travel.
-/

/-!
**Lemma.** The energy expression after one step equals the old expression
multiplied by c² + s².

**Proof.** Expand the two squares. The mixed products are 2csvx and
−2csvx, so they cancel. Both remaining squares have coefficient c² + s².
-/
lemma energy_factor (x v c s : ℝ) :
    (c * x + s * v)^2 + (c * v - s * x)^2 = (c^2 + s^2) * (x^2 + v^2) := by
  ring

/-!
**Theorem.** The update preserves energy for every input pair exactly
when c² + s² = 1.

**Proof.** To prove necessity use the single input x = 1 and v = 0.
The new energy is c² + s² while the old energy is one. For sufficiency
insert the unit factor into the preceding identity for arbitrary inputs.
-/
theorem exact_step (c s : ℝ) :
    (∀ x v : ℝ, (c * x + s * v)^2 + (c * v - s * x)^2 = x^2 + v^2) ↔
      c^2 + s^2 = 1 := by
  constructor
  · intro h
    simpa using h 1 0
  · intro h x v
    rw [energy_factor, h, one_mul]

/-!
**Example.** The rational coefficients 3 / 5 and 4 / 5 work exactly.

**Proof.** Their squared numerators add to 9 + 16 = 25. Both squares
have denominator 25, so the criterion holds for all starting states.
-/
theorem rational_rotation (x v : ℝ) :
    (3 / 5 * x + 4 / 5 * v)^2 + (3 / 5 * v - 4 / 5 * x)^2 = x^2 + v^2 :=
  (exact_step (3 / 5) (4 / 5)).mpr (by norm_num) x v

/-!
**Exercise.** The forward Euler update uses c = 1 and s = h.
Compute the excess energy in normalized units.

**Hint.** Subtract the original expression after extracting the energy factor.

**Solution.** The multiplier is 1 + h². Removing the old energy leaves
h² times the original expression. This is the systematic error that
appears even in exact arithmetic.
-/
theorem euler_excess (x v h : ℝ) :
    (x + h * v)^2 + (v - h * x)^2 - (x^2 + v^2) = h^2 * (x^2 + v^2) := by
  ring

/-!
# 05. Time of flight against a current

A pulse travels a fixed distance L metres downstream in d seconds and
upstream in u seconds. Its speed relative to the medium is c and the
medium moves at speed w, both in metres per second. The two travel
equations are L = (c + w)d and L = (c − w)u.

**Scope.** Use collinear velocities, constant speeds and equal distances
in both directions. The positive-time condition is explicit whenever
we divide. The equations are a classical velocity model.
-/

/-!
**Lemma.** If the downstream and upstream speeds are p and q, the pulse
speed is their arithmetic mean and the current is half their difference.

**Proof.** Add p = c + w and q = c − w to cancel w. Subtract the
second from the first to cancel c. Divide each result by two.
-/
lemma separate_speeds {p q c w : ℝ} (hp : p = c + w) (hq : q = c - w) :
    c = (p + q) / 2 ∧ w = (p - q) / 2 := by
  constructor <;> linarith

/-!
**Theorem.** The travel equations imply c(u − d) = w(u + d).
Consequently the unknown path length disappears.

**Proof.** Both products equal the same length. Expand their equality
and move the terms containing c to one side and those containing w
to the other. Factor each side.
-/
theorem current_relation {L c w d u : ℝ} (hd : L = (c + w) * d)
    (hu : L = (c - w) * u) : c * (u - d) = w * (u + d) := by
  linarith

/-!
**Example.** Travelling 120 metres in 4 seconds downstream and 6
seconds upstream yields c = 25 and w = 5 metres per second.

**Proof.** The observed speeds are 30 and 20. Their mean is 25 and
half their difference is 5.
-/
theorem measured_current {c w : ℝ} (hd : 120 = (c + w) * 4)
    (hu : 120 = (c - w) * 6) : c = 25 ∧ w = 5 := by
  constructor <;> linarith

/-!
**Exercise.** Equal nonzero travel times are recorded. Show that the
current must vanish.

**Hint.** A nonzero time allows cancellation of a common factor.

**Solution.** Equate the two expressions for the same path length and
cancel the time. This gives c + w = c − w, hence 2w = 0.
-/
theorem equal_times {L c w t : ℝ} (ht : t ≠ 0)
    (hd : L = (c + w) * t) (hu : L = (c - w) * t) : w = 0 := by
  have he := mul_right_cancel₀ ht (hd.symm.trans hu)
  linarith

/-!
# 06. Heat leaking from a mixing experiment

A hot object of heat capacity A and a cold object of heat capacity B
start at H and C kelvin. They end at T kelvin. Heat capacity in joules
per kelvin converts a temperature change to a heat transfer. Denote the
heat lost to the room by Q joules. Conservation of energy gives
A(H − T) = B(T − C) + Q.

**Scope.** Capacities are treated as constants. The model omits phase
changes and mechanical work. Q is signed and may be negative.
-/

/-!
**Lemma.** The inferred heat loss equals the initial weighted temperature
sum minus the final weighted temperature sum.

**Proof.** Expand the two changes and isolate Q. The two terms containing
T have the common factor −T. This leaves AH + BC − (A + B)T.
-/
lemma inferred_loss {A B H C T Q : ℝ} (h : A * (H - T) = B * (T - C) + Q) :
    Q = A * H + B * C - (A + B) * T := by
  linarith

/-!
**Theorem.** If two trials share initial data and capacities, their
difference in heat loss is the total capacity times the drop in final
temperature from the first trial to the second.

**Proof.** Apply the loss formula to both trials. The initial weighted
sums are identical and cancel on subtraction. Factor out A + B.
-/
theorem compare_losses {A B H C T U Q R : ℝ}
    (h : A * (H - T) = B * (T - C) + Q) (k : A * (H - U) = B * (U - C) + R) :
    R - Q = (A + B) * (T - U) := by
  rw [inferred_loss h, inferred_loss k]
  ring

/-!
**Example.** With capacities 2 and 3 joules per kelvin and starting
temperatures 360 and 300 kelvin, perfect insulation predicts 324 kelvin.

**Proof.** Zero heat loss gives 2 times 360 plus 3 times 300 equal to
5T. Divide the weighted sum 1620 by 5.
-/
theorem insulated_mix {T : ℝ} (h : 2 * (360 - T) = 3 * (T - 300)) : T = 324 := by
  linarith

/-!
**Workshop.** The same trial actually ends at 321 kelvin. Infer the
missing energy.

**Hint.** Compare with the insulated prediction before redoing the balance.

**Solution.** The final temperature is 3 kelvin lower. The combined
capacity is 5 joules per kelvin, so the deficit is 15 joules. Direct
substitution gives 78 joules released and 63 absorbed.
-/
theorem missing_heat {Q : ℝ} (h : 2 * (360 - 321) = 3 * (321 - 300) + Q) :
    Q = 15 := by
  linarith


/-!
# 07. What survives a capacitor connection

Two identical capacitors, each of capacitance C farads, start at
voltages u and v volts. Charge on a chosen plate is C times voltage.
Stored energy in joules is C times the squared voltage divided by two.
Connect corresponding plates and wait for a common voltage w.

**Scope.** The connected pair is electrically isolated. We assume a
final equilibrium and neglect external work. The energy comparison
alone cannot distinguish radiation from heat.
-/

/-!
**Lemma.** For nonzero C, conservation of the charge on the connected
plates forces the final voltage to be (u + v) / 2.

**Proof.** The initial charge is Cu + Cv. The final charge is 2Cw.
Cancel C in the balance to obtain u + v = 2w, then divide by two.
-/
lemma shared_voltage {C u v w : ℝ} (hc : C ≠ 0)
    (h : C * u + C * v = 2 * C * w) : w = (u + v) / 2 := by
  have he : C * (u + v) = C * (2 * w) := by linarith
  linarith [mul_left_cancel₀ hc he]

/-!
**Theorem.** Under the same charge balance, the energy decrease is
C(u − v)² / 4.

**Proof.** Start with C(u² + v²) / 2. Both final contributions together
are Cw². Substitute the mean voltage and put both terms over four.
The remaining polynomial is u² − 2uv + v², the square of the difference.
-/
theorem energy_decrease {C u v w : ℝ} (hc : C ≠ 0)
    (h : C * u + C * v = 2 * C * w) :
    C * (u^2 + v^2) / 2 - C * w^2 = C * (u - v)^2 / 4 := by
  rw [shared_voltage hc h]
  ring

/-!
**Example.** Two capacitors of 2 farads start at 4 and 0 volts.
Their energy decreases by 8 joules.

**Proof.** The equilibrium voltage is 2 volts. Initial energy is 16
joules, while the two final energies sum to 8. Subtracting gives 8.
-/
theorem capacitor_trial {w : ℝ} (h : 2 * 4 + 2 * 0 = 2 * 2 * w) :
    2 * ((4 : ℝ)^2 + 0^2) / 2 - 2 * w^2 = 8 := by
  have he : w = 2 := by linarith
  rw [he]
  norm_num

/-!
**Exercise.** The voltage difference is unknown. Show that a positive
capacitance rules out a gain of stored energy after connection.

**Hint.** Determine the sign of the squared voltage difference first.

**Solution.** The difference squared is nonnegative. Multiplication by
positive C and division by four preserve that sign. The energy formula
therefore says the initial energy is at least the final energy.
-/
theorem no_energy_gain {C u v w : ℝ} (hc : 0 < C)
    (h : C * u + C * v = 2 * C * w) :
    C * w^2 ≤ C * (u^2 + v^2) / 2 := by
  apply sub_nonneg.mp
  rw [energy_decrease hc.ne' h]
  exact div_nonneg (mul_nonneg hc.le (sq_nonneg _)) (by norm_num)

/-!
# 08. Reading the slope of a battery test

A source supplies a terminal voltage V = E − rI at current I. The
open-circuit voltage E is in volts, internal resistance r in ohms,
current in amperes. Delivered power in watts is current times terminal
voltage. A larger current can reduce the delivered power.

**Scope.** The linear source model holds only in the working range of
the source. A theoretical optimum need not be a safe operating point.
-/

/-!
**Lemma.** The difference between the powers delivered at currents i
and j is (i − j) times (E − r(i + j)).

**Proof.** Expand both products. Their linear terms give E(i − j).
The two quadratic terms involve i² − j², which factors as
(i − j)(i + j). Collect the common difference.
-/
lemma power_difference (E r i j : ℝ) :
    i * (E - r * i) - j * (E - r * j) = (i - j) * (E - r * (i + j)) := by
  ring

/-!
**Theorem.** If distinct currents give the same power, the sum of those
currents times r equals E.

**Proof.** The difference of powers vanishes. The first factor in the
preceding identity is nonzero, so the second factor vanishes. Rearrange
that equation to obtain the voltage.
-/
theorem equal_powers {E r i j : ℝ} (hij : i ≠ j)
    (h : i * (E - r * i) = j * (E - r * j)) : E = r * (i + j) := by
  have hz := power_difference E r i j
  rw [h, sub_self] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left (sub_ne_zero.mpr hij))

/-!
**Example.** A 12-volt source with two ohms internal resistance delivers
the same power at one ampere and five amperes.

**Proof.** At one ampere the voltage is 10 volts and the power is 10
watts. At five amperes the voltage is only 2 volts. Multiplying by
five again gives 10 watts.
-/
theorem twin_loads :
    (1 : ℝ) * (12 - 2 * 1) = 10 ∧ (5 : ℝ) * (12 - 2 * 5) = 10 := by
  norm_num

/-!
**Workshop.** Give a rigorous upper bound on the power for the same
source. Determine a current attaining it.

**Hint.** Complete the square about three amperes.

**Solution.** Subtract the delivered power from 18. Expansion gives
2(i − 3)², a nonnegative quantity. At three amperes the square vanishes.
The exact maximum is therefore 18 watts.
-/
theorem peak_power (i : ℝ) :
    i * (12 - 2 * i) ≤ 18 ∧ (3 : ℝ) * (12 - 2 * 3) = 18 := by
  constructor
  · nlinarith [sq_nonneg (i - 3)]
  · norm_num

/-!
# 09. Two outputs of a light analyzer

A polarized beam enters an ideal lossless analyzer. Let P be its power
in watts. Its two field components relative to the analyzer axes have
normalized real amplitudes c and s with c² + s² = 1. The output powers
are Pc² and Ps². Measuring both permits a check for missing power.

**Scope.** A single linear polarization and ideal detectors are assumed.
Relative phase and detector efficiency are outside the model.
-/

/-!
**Lemma.** Adding the two measured powers recovers the input.

**Proof.** Factor P out of the sum. The remaining squared amplitudes
sum to one by the normalization assumption.
-/
lemma optical_total (P : ℝ) {c s : ℝ} (h : c^2 + s^2 = 1) :
    P * c^2 + P * s^2 = P := by
  rw [← mul_add, h, mul_one]

/-!
**Theorem.** Knowing total power P and difference D between the outputs
recovers the first output as (P + D) / 2 and the second as (P − D) / 2.

**Proof.** Add the difference equation to the sum equation. The second
output cancels and the first appears twice. Subtract the difference
instead to isolate twice the second. Divide each equation by two.
-/
theorem recover_channels {P D c s : ℝ} (h : c^2 + s^2 = 1)
    (hd : D = P * c^2 - P * s^2) :
    P * c^2 = (P + D) / 2 ∧ P * s^2 = (P - D) / 2 := by
  have ht := optical_total P h
  constructor <;> linarith

/-!
**Example.** For total power 10 watts and difference 4 watts, the two
output powers are 7 and 3 watts.

**Proof.** Substitution gives half of 14 and half of 6, respectively.
The answers add to 10 and differ by 4, as required.
-/
theorem split_beam {c s : ℝ} (h : c^2 + s^2 = 1)
    (hd : 4 = 10 * c^2 - 10 * s^2) : 10 * c^2 = 7 ∧ 10 * s^2 = 3 := by
  have ht := optical_total 10 h
  constructor <;> linarith

/-!
**Exercise.** Can a power measurement distinguish the first amplitude
c from its negative?

**Hint.** Write both predicted readings, leaving the other component fixed.

**Solution.** The square of −c is c² and the second reading does not
involve c. The output pairs coincide. Recovering a sign would require
different information.
-/
theorem hidden_sign (P c s : ℝ) :
    (P * (-c)^2, P * s^2) = (P * c^2, P * s^2) := by
  rw [neg_sq]

/-!
# 10. A clock coordinate measured in metres

Write t for elapsed time multiplied by the speed of light, so both t and
position x have units of metres. A one-dimensional change of inertial
frame takes the pair to (at − bx, ax − bt) with a² − b² = 1. These
dimensionless coefficients absorb the relative speed. The interval
t² − x² can be positive, zero or negative.

**Scope.** The two coefficients specify a linear boost in one space
dimension. The square identity alone permits time reversal. An extra
sign convention would select time-oriented frames.
-/

/-!
**Lemma.** The sum of the transformed coordinates is (a − b)(t + x),
and their difference is (a + b)(t − x).

**Proof.** Group terms with coefficient a, then those with coefficient
b. For the sum both b terms have a negative sign. For the difference
the second b term changes sign, giving the factor a + b.
-/
lemma light_coordinates (a b t x : ℝ) :
    (a*t - b*x) + (a*x - b*t) = (a-b)*(t+x) ∧
    (a*t - b*x) - (a*x - b*t) = (a+b)*(t-x) := by
  constructor <;> ring

/-!
**Theorem.** A boost preserves the interval t² − x².

**Proof.** Multiply the sum and difference formulas. Their coefficient
is (a − b)(a + b) = a² − b² = 1. The remaining product is the original
interval. Expanding the transformed product gives its own interval.
-/
theorem invariant_interval {a b : ℝ} (h : a^2 - b^2 = 1) (t x : ℝ) :
    (a*t - b*x)^2 - (a*x - b*t)^2 = t^2 - x^2 := by
  calc
    _ = (a^2 - b^2) * (t^2 - x^2) := by ring
    _ = _ := by rw [h, one_mul]

/-!
**Example.** With coefficients 5 / 4 and 3 / 4 a separation of
a time coordinate ct of four metres and zero in space becomes (5, −3) in metres.

**Proof.** Multiplication by four cancels the denominators. The spatial
term has a minus sign. The new interval is 25 − 9 = 16 square metres,
the original value.
-/
theorem boost_reading :
    ((5 : ℝ)/4 * 4 - 3/4 * 0, (5 : ℝ)/4 * 0 - 3/4 * 4) = (5, -3) ∧
      (5 : ℝ)^2 - (-3)^2 = 4^2 := by
  norm_num

/-!
**Workshop.** A colleague attempts to undo a boost by negating b.
Check both recovered coordinates.

**Hint.** In the second transformation the mixed products have opposite signs.

**Solution.** Insert the two transformed coordinates into the map with
−b. In the first component the two abx terms cancel, leaving (a² − b²)t.
The second component is (a² − b²)x. The normalization restores both.
-/
theorem undo_boost {a b : ℝ} (h : a^2 - b^2 = 1) (t x : ℝ) :
    a*(a*t - b*x) + b*(a*x - b*t) = t ∧
    a*(a*x - b*t) + b*(a*t - b*x) = x := by
  constructor
  · calc
      _ = (a^2 - b^2) * t := by ring
      _ = _ := by rw [h, one_mul]
  · calc
      _ = (a^2 - b^2) * x := by ring
      _ = _ := by rw [h, one_mul]

/-!
# 11. Thresholds in a photon experiment

A photon of frequency f hertz carries energy hf joules, where h is a
positive constant in joule seconds. To free an electron requires work
W joules. If emission occurs, the maximum kinetic energy K in joules
satisfies K = hf − W and must be nonnegative.

**Scope.** This is an ideal single-photon balance. Passing an energy
threshold is a necessary energetic condition. It gives no emission rate.
-/

/-!
**Lemma.** Any admitted emission requires photon energy at least W.

**Proof.** Substitute the balance into the nonnegative kinetic energy
condition. Move W to the other side of the inequality.
-/
lemma photon_threshold {K h f W : ℝ} (he : K = h * f - W) (hk : 0 ≤ K) :
    W ≤ h * f := by
  linarith

/-!
**Theorem.** On the same material the kinetic energy difference between
two emitted electrons at their respective maxima equals h times the
frequency difference.

**Proof.** Write the two balances with the same W. Subtract the first
from the second. The work terms cancel and h factors out of the remainder.
-/
theorem photon_difference {K L h f g W : ℝ} (hk : K = h * f - W)
    (hl : L = h * g - W) : L - K = h * (g - f) := by
  rw [hk, hl]
  ring

/-!
**Example.** Switch to a laboratory scale where one frequency unit
corresponds to one energy unit. Readings 2 and 5 for kinetic energy
at frequencies 7 and 10 imply a common work of 5 energy units.

**Proof.** Subtract the kinetic reading from the frequency reading in
each case. The results are 7 − 2 and 10 − 5. Both are 5.
-/
theorem work_estimate {W₁ W₂ : ℝ} (h₁ : 2 = 7 - W₁) (h₂ : 5 = 10 - W₂) :
    W₁ = 5 ∧ W₂ = 5 := by
  constructor <;> linarith

/-!
**Exercise.** In those same units a model with work 5 is queried at
frequency 4. Can a nonnegative kinetic reading satisfy the balance?

**Hint.** Test the necessary condition before predicting a reading.

**Solution.** An emission would require 5 ≤ 4. Equivalently the formula
would return −1, outside the permitted range. There is no admissible K.
-/
theorem subthreshold : ¬ ∃ K : ℝ, 0 ≤ K ∧ K = 1 * 4 - 5 := by
  rintro ⟨K, hk, he⟩
  linarith

/-!
# 12. Following a population through half-lives

Let N n be the expected number of undecayed nuclei after n complete
half-lives. The model postulates N(n + 1) = N n / 2. Multiplying by
two for every elapsed step suggests a quantity that stays constant.
A proof by induction checks it for every natural number n.

**Scope.** N is a real-valued expectation. Actual counts are integers
and fluctuate. Each index counts one full half-life.
-/

/-!
**Lemma.** One extra step leaves 2ⁿ times the expected population unchanged.

**Proof.** Replace the next power by twice the previous power. Replace
the next population by half the previous one. The two factors cancel.
-/
lemma half_step (N : ℕ → ℝ) (h : ∀ n, N (n+1) = N n / 2) (n : ℕ) :
    2^(n+1) * N (n+1) = 2^n * N n := by
  rw [pow_succ, h n]
  ring

/-!
**Theorem.** The initial expected population equals 2ⁿ times the
expected population after n half-lives.

**Proof.** At zero steps the factor is one. If the scaled population
equals the initial one at n, the one-step lemma transfers the equality
to n + 1. Induction reaches every natural index.
-/
theorem population_invariant (N : ℕ → ℝ) (h : ∀ n, N (n+1) = N n / 2) (n : ℕ) :
    2^n * N n = N 0 := by
  induction n with
  | zero => simp
  | succ n ih => exact (half_step N h n).trans ih

/-!
**Example.** For an initial expectation of 960 nuclei, three half-lives
leave an expectation of 120.

**Proof.** Use the invariant with n = 3. This gives eight times the
new expectation equal to 960. Divide by eight.
-/
theorem after_three (N : ℕ → ℝ) (h : ∀ n, N (n+1) = N n / 2) (h₀ : N 0 = 960) :
    N 3 = 120 := by
  have he := population_invariant N h 3
  norm_num at he
  linarith

/-!
**Workshop.** A detector adds a constant background b to every expected
count. Consecutive readings are 68 and 38. Recover the first expected signal
and the background.

**Hint.** The difference cancels the background and equals half the
first count.

**Solution.** The difference is 30. The original population was therefore
60 and its successor 30. Subtract 60 from 68 to obtain background 8.
Both readings now satisfy the model.
-/
theorem infer_background {n b : ℝ} (h₁ : n + b = 68) (h₂ : n / 2 + b = 38) :
    n = 60 ∧ b = 8 := by
  constructor <;> linarith

/-!
# 13. A differential balance

Return to the normalized oscillator of Chapter 4. Let the displacement
x and velocity v be differentiable functions of dimensionless time.
A prime denotes the derivative, the limit of signed increments divided
by their time increments. The model assumes x′ = v and v′ = −x.
For products the derivative is the sum obtained by differentiating each
factor once and leaving the other unchanged.

**Scope.** We prove an instantaneous balance at a specified time. No
existence, numerical stability or global solution theorem is assumed.
HasDerivAt encodes the derivative value and its existence in one claim.
-/

/-!
**Lemma.** If a signal f has derivative d at t, the square of the signal
has derivative 2f(t)d there.

**Proof.** The product rule applied to the two copies gives d times
f(t) plus f(t) times d. The two terms agree by commutativity.
-/
lemma signal_square {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun s => f s * f s) (2 * f t * d) t := by
  rw [show 2 * f t * d = d * f t + f t * d by ring]
  exact hf.mul hf

/-!
**Theorem.** The derivative of the sum of squared displacement and
squared velocity is zero at every time satisfying the oscillator equations.

**Proof.** The first square contributes 2xv and the second contributes
2v times −x. These contributions cancel. The sum rule supplies the
derivative of their sum.
-/
theorem energy_rate {x v : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-x t) t) :
    HasDerivAt (fun s => x s * x s + v s * v s) 0 t := by
  have h := (signal_square hx).add (signal_square hv)
  rw [show 2*x t*v t + 2*v t*(-x t) = 0 by ring] at h
  exact h

/-!
**Theorem.** If a drag term −kv changes the second equation to
v′ = −x − kv, the energy derivative becomes −2kv².

**Proof.** The displacement contribution is unchanged. The new velocity
term is −2vx − 2kv². The first part again cancels 2xv. Only the drag
term survives.
-/
theorem drag_rate {x v : ℝ → ℝ} {t k : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-x t - k * v t) t) :
    HasDerivAt (fun s => x s * x s + v s * v s) (-2 * k * (v t)^2) t := by
  have h := (signal_square hx).add (signal_square hv)
  rw [show 2*x t*v t + 2*v t*(-x t - k*v t) = -2*k*(v t)^2 by ring] at h
  exact h

/-!
**Exercise.** At a turning point the velocity is zero. What does the
drag formula predict for the instantaneous energy derivative?

**Hint.** Evaluate the square of the velocity before considering the drag coefficient.

**Solution.** The squared speed vanishes, so the drag term contributes
zero regardless of the coefficient. This describes one instant and
does not rule out a decrease before or after it.
-/
theorem turning_rate {x v : ℝ → ℝ} {t k : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-x t - k * v t) t)
    (hz : v t = 0) : HasDerivAt (fun s => x s * x s + v s * v s) 0 t := by
  simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using drag_rate hx hv

end GeneralPhysicsI.Models
