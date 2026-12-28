import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AlternatingCurrent

/-!
# Alternating Current

An engineer records two 10 V sinusoids. Their sum might read 20 V, zero,
or anything between. Which missing measurement decides the answer? This
book follows phase from the clock on an oscilloscope to a reflected wave
at the end of a cable.

Use seconds for time, hertz for cycles per second and radians for angles.
A current is a signed rate of charge transfer in amperes. A voltage is
energy per charge in volts. With current entering the positive terminal
the absorbed power is voltage times current, in watts. A circuit node is
a group of points held at one potential by ideal wires. Currents into a
node sum to zero when counted with signs. Signed voltage changes sum to
zero round a loop. These conservation rules and the specified element
laws are inputs to our models.

**Reading routes.** Follow 1–6 for the single-frequency method. Continue
with 7, 8 and 12 for measurement, or 9–11 and 13 for energy conversion.
Take 2, 5, 9 and 14 together for the impedance route. Work with real
numbers, ordinary algebra and the derivatives of sine and cosine. In a
Lean statement HasDerivAt f d t says that the instantaneous rate of
change of f at t equals d.

## 1. A voltage on a clock

**Scope.** A sinusoid is A cos(ωt + φ), where A is peak amplitude, ω is
angular frequency and φ is the phase at time zero. One revolution advances
the angle by 2π. The four equally spaced readings starting at phase x
are A cos x, −A sin x, −A cos x and A sin x. We study the mean of
their squares. Its nonnegative square root is a sampled root mean square,
abbreviated RMS.

**Lemma.** The arithmetic mean of the four signed readings vanishes.

**Proof.** The third reading cancels the first and the fourth cancels
the second, even if neither of the first two is zero.
-/
lemma paired_mean (u v : ℝ) : (u + v + (-u) + (-v)) / 4 = 0 := by
  ring

/-!
**Theorem.** Four quarter-turn samples of a sinusoid have mean square
A²/2 regardless of the starting phase.

**Proof.** Each of the two squared coordinates occurs twice. Factor out
2A². The remaining sum of squared cosine and sine is the squared radius
of the unit circle, equal to one. Division by four gives A²/2.
-/
theorem quarter_mean (A x : ℝ) :
    ((A * Real.cos x)^2 + (-A * Real.sin x)^2 + (-A * Real.cos x)^2 +
      (A * Real.sin x)^2) / 4 = A^2 / 2 := by
  have h := congrArg (fun y : ℝ => A^2 * y) (Real.sin_sq_add_cos_sq x)
  linarith

/-!
**Example.** Find the mean square in V² for a 10 V peak sinusoid.

**Solution.** Apply the quarter-turn identity. Squaring the peak gives
100 and halving it gives 50. The reading is independent of trigger time.
-/
theorem ten_volt_peak (x : ℝ) :
    ((10 * Real.cos x)^2 + (-10 * Real.sin x)^2 + (-10 * Real.cos x)^2 +
      (10 * Real.sin x)^2) / 4 = 50 := by
  rw [quarter_mean]
  norm_num

/-!
**Exercise.** A trigger records phases x and x + π only. Can two such
samples distinguish a zero signal from a unit sine for every x?

**Hint.** Start the clock at a zero crossing.

**Solution.** At zero and π both sine values vanish. A pair of zero
readings therefore fits either the unit sine or the identically zero
signal. The unit sine reaches one at the intervening quarter cycle.
-/
theorem missed_signal :
    Real.sin 0 = 0 ∧ Real.sin Real.pi = 0 ∧ Real.sin (Real.pi / 2) = 1 :=
  ⟨Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two⟩

/-!
## 2. Building a phasor

**Scope.** Store the two coefficients of a sinusoid as an ordered pair
(a,b). The associated value at angle x is a cos x − b sin x. This sign
makes multiplication by the imaginary unit j a positive quarter turn
(a,b) ↦ (−b,a). The complex product of (a,b) and (c,d) is
(ac − bd, ad + bc), obtained by distributing with j² = −1. The squared
length is a² + b². Pair coordinates can represent peak or RMS values
provided every term in a sum uses the same scale and frequency.
-/

noncomputable def wave (a b x : ℝ) := a * Real.cos x - b * Real.sin x

/-!
**Lemma.** The phasor (A cos φ, A sin φ) represents the wave A cos(x + φ).

**Proof.** Expand the cosine of the sum and distribute the amplitude.
The coefficients in front of cos x and −sin x give the two coordinates.
-/
lemma polar_form (A φ x : ℝ) :
    wave (A * Real.cos φ) (A * Real.sin φ) x = A * Real.cos (x + φ) := by
  rw [wave, Real.cos_add]
  ring

/-!
**Theorem.** Adding equal-frequency waves adds both coordinates.

**Proof.** Collect the two terms containing cos x, then collect the
terms containing −sin x. A single pair now gives the sum at every time.
-/
theorem same_frequency (a b c d x : ℝ) :
    wave a b x + wave c d x = wave (a+c) (b+d) x := by
  unfold wave
  ring

/-!
**Example.** Combine two equal signals in opposite phase.

**Solution.** Opposite vectors have opposite coordinates. Their sum
has both coordinates zero, so its value vanishes at every angle.
-/
theorem opposite (a b x : ℝ) : wave a b x + wave (-a) (-b) x = 0 := by
  rw [same_frequency]
  simp [wave]

/-!
**Exercise.** Prove that complex multiplication multiplies squared lengths.

**Hint.** Watch the two products containing all four coordinates.

**Solution.** Expand both squared components of the product. The mixed
terms −2abcd and 2abcd cancel. The four remaining terms are the
distributive expansion of (a² + b²)(c² + d²).
-/
theorem product_size (a b c d : ℝ) :
    (a*c - b*d)^2 + (a*d + b*c)^2 = (a^2 + b^2) * (c^2 + d^2) := by
  ring

/-!
## 3. Resistors, coils and differentiation

**Scope.** Impedance is the complex multiplier taking a current phasor
to a voltage phasor. A resistor obeys v = Ri with R in ohms. An ideal
inductor obeys v = L di/dt with L in henries. Series elements carry a
common current and their voltages add. We study sinusoidal steady state.

**Lemma.** A quarter turn preserves squared length.

**Proof.** Squaring erases the sign change and the two squares simply
exchange order.
-/
lemma turn (a b : ℝ) : (-b)^2 + a^2 = a^2 + b^2 := by
  ring

/-!
**Theorem.** Differentiating the signal with coordinates (a,b) at
angular frequency ω produces coordinates (−ωb, ωa). A coil therefore
multiplies current by jωL.

**Proof.** The inner angle ωt has derivative ω. The chain rule changes
cosine to negative sine and sine to cosine, both multiplied by ω.
Collect the cosine coefficient and the negative sine coefficient.
The coil law scales these coordinates by L.
-/
theorem wave_rate (a b ω t : ℝ) :
    HasDerivAt (fun s => wave a b (ω*s)) (wave (-ω*b) (ω*a) (ω*t)) t := by
  have h := (hasDerivAt_id' t).const_mul ω
  unfold wave
  convert (h.cos.const_mul a).sub (h.sin.const_mul b) using 1
  ring

/-!
**Example.** At 200 rad/s a 25 mH coil carries the phasor (2,0) A.
Find the imaginary coordinate of its voltage.

**Solution.** Convert millihenries to henries by division by a thousand.
The inductive reactance ωL is 5 Ω. Its product with 2 A is 10 V.
-/
theorem coil_reading : (200 : ℝ) * (25 / 1000) * 2 = 10 := by
  norm_num

/-!
**Exercise.** Show that a series resistor and coil give squared voltage
(R² + (ωL)²) times squared current.

**Hint.** Replace the pair of devices by the multiplier (R,ωL).

**Solution.** Add (Ra,Rb) and (−ωLb,ωLa). The result is the complex
product of (R,ωL) with (a,b). Apply the product identity from Chapter 2.
-/
theorem rl_size (R ω L a b : ℝ) :
    (R*a - ω*L*b)^2 + (R*b + ω*L*a)^2 = (R^2 + (ω*L)^2) * (a^2 + b^2) :=
  product_size R (ω*L) a b

/-!
## 4. Capacitors and the inverse turn

**Scope.** An ideal capacitor has current i = C dv/dt where C is
capacitance in farads. Write k = ωC. The current coordinates for a
voltage (u,v) are (−kv,ku). To express voltage in terms of current,
we must invert this operation. We require k ≠ 0 and exclude any
constant voltage offset from the phasor.

**Lemma.** Two quarter turns give the negative of the original pair.

**Proof.** Apply the rule (u,v) ↦ (−v,u) once more to (−v,u).
Both coordinates now have their signs reversed.
-/
lemma half_turn (u v : ℝ) :
    let j : ℝ × ℝ → ℝ × ℝ := fun z => (-z.2,z.1)
    j (j (u,v)) = (-u,-v) := by
  rfl

/-!
**Theorem.** Current coordinates (a,b) uniquely determine the
capacitor voltage as (b/k,−a/k).

**Proof.** From a = −kv and b = ku divide each equation by k.
Conversely, multiplying the proposed coordinates by k and turning them
recovers a and b. This gives existence as well as uniqueness.
-/
theorem capacitor_inverse (k u v a b : ℝ) (hk : k ≠ 0) :
    (a = -k*v ∧ b = k*u) ↔ (u = b/k ∧ v = -a/k) := by
  rw [eq_div_iff hk, eq_div_iff hk]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

/-!
**Example.** At 1000 rad/s the capacitance is 100 μF. Current
coordinates are (3,0) A. Find the voltage pair in volts.

**Solution.** The product ωC equals 1/10. Divide zero and −3 by
this value to obtain (0,−30).
-/
theorem capacitor_reading :
    (0 : ℝ)/(1000 * (100 / 1000000)) = 0 ∧
    (-3 : ℝ)/(1000 * (100 / 1000000)) = -30 := by
  norm_num

/-!
**Exercise.** Diagnose the failure of the inverse formula at k = 0.

**Hint.** Test zero current with two different voltage pairs.

**Solution.** Every voltage pair produces zero current. The two
distinct choices (0,0) and (1,0) are explicit witnesses. A DC offset
cannot be inferred from a capacitor current alone.
-/
theorem lost_offset :
    ∃ u v : ℝ, u ≠ v ∧ 0 * u = 0 * v ∧ -(0 : ℝ)*0 = 0 := by
  exact ⟨0, 1, by norm_num, by norm_num, by norm_num⟩


/-!
## 5. Series impedance and parallel admittance

**Scope.** Series impedances add because a common current passes through
each element. In parallel the voltage is common. The convenient multiplier
is now admittance Y, which takes voltage to current. Write Y = (G,B),
where conductance G and susceptance B are in siemens. A finite inverse
requires a nonzero impedance.

**Lemma.** An impedance (R,X) with positive squared length D = R² + X²
has reciprocal (R/D, −X/D).

**Proof.** Multiply the two pairs. The real part is D divided by D.
In the imaginary part the two terms RX/D cancel. The product (1,0)
acts as the identity.
-/
lemma inverse_pair (R X D : ℝ) (hd : D = R^2 + X^2) (h : 0 < D) :
    R*(R/D) - X*(-X/D) = 1 ∧ R*(-X/D) + X*(R/D) = 0 := by
  constructor
  · field_simp
    nlinarith
  · ring

/-!
**Theorem.** Branch admittances (G,B) and (H,K) in parallel give
total admittance (G + H,B + K).

**Proof.** Calculate each branch current using the common voltage (u,v).
Add real coordinates and imaginary coordinates separately. Distribute in
reverse to read off the coefficients of u and v.
-/
theorem parallel_admittance (G B H K u v : ℝ) :
    (G*u - B*v) + (H*u - K*v) = (G+H)*u - (B+K)*v ∧
    (G*v + B*u) + (H*v + K*u) = (G+H)*v + (B+K)*u := by
  constructor <;> ring

/-!
**Example.** Find the admittance in siemens of the impedance (3,4) Ω.

**Solution.** The squared length is 25. Conjugate the impedance by
reversing the imaginary coordinate. Division by 25 gives (3/25,−4/25).
Multiplication checks both coordinates.
-/
theorem admittance_reading :
    (3 : ℝ)*(3/25) - 4*(-4/25) = 1 ∧ (3 : ℝ)*(-4/25) + 4*(3/25) = 0 := by
  norm_num

/-!
**Workshop.** Connect a branch of impedance (R,X) in parallel with a
capacitor of susceptance B. Find B to make the input current purely
real for a real nonzero voltage u. Let D be the positive squared impedance.

**Hint.** The first branch contributes −X/D siemens to susceptance.

**Solution.** With voltage (u,0), imaginary current is (B − X/D)u.
Since u is nonzero, this vanishes exactly when B = X/D. A positive
capacitor at positive frequency can realize this choice when X is positive.
-/
theorem parallel_tuning (u X D B : ℝ) (hu : u ≠ 0) :
    (B - X/D)*u = 0 ↔ B = X/D := by
  simp [mul_eq_zero, hu, sub_eq_zero]

/-!
## 6. Resonance as an optimization problem

**Scope.** A series resistance R, inductance L and capacitance C have
net reactance X = ωL − 1/(ωC). Fix the applied voltage magnitude.
Current squared is then voltage squared divided by R² + X². The
following results identify the maximum and the half-power criterion.

**Lemma.** When ω and C are positive, cancellation of the reactances
is equivalent to ω²LC = 1.

**Proof.** Move the capacitive term to the right and multiply through by
ωC. This product is positive, so division reverses the step exactly.
Reorder the factors to obtain the stated condition.
-/
lemma series_tuning (ω L C : ℝ) (hw : 0 < ω) (hc : 0 < C) :
    ω*L - 1/(ω*C) = 0 ↔ ω^2*L*C = 1 := by
  rw [sub_eq_zero, eq_div_iff (mul_pos hw hc).ne']
  ring_nf

/-!
**Theorem.** For positive resistance and nonnegative squared voltage S,
the squared current is at most S/R². The bound is attained at X = 0.

**Proof.** The denominator gains the nonnegative quantity X². Both
denominators are positive. After cross multiplication the difference
between the two sides is SX², which is nonnegative. Putting X = 0
in the original expression yields the bound.
-/
theorem resonance_peak (R X S : ℝ) (hr : 0 < R) (hs : 0 ≤ S) :
    S/(R^2 + X^2) ≤ S/R^2 ∧ S/(R^2 + (0 : ℝ)^2) = S/R^2 := by
  constructor
  · exact div_le_div_of_nonneg_left hs (by positivity) (le_add_of_nonneg_right (sq_nonneg X))
  · simp

/-!
**Example.** Let L = 20 mH and C = 50 μF. Check the proposed resonance
at 1000 rad/s.

**Solution.** The product LC in SI units is one millionth. The square
of 1000 is one million, giving a product of one and zero net reactance.
-/
theorem tuned_pair :
    (1000 : ℝ) * (20 / 1000) - 1/(1000*(50/1000000)) = 0 := by
  norm_num

/-!
**Exercise.** At fixed positive resistance, power dissipated in R is
proportional to current squared. Show that the fraction R²/(R² + X²)
of resonant power equals one half precisely when X² = R².

**Hint.** Cross multiply using the positive denominator.

**Solution.** Twice R² must equal R² + X². Subtraction gives equality of
the squares. Adding R² back gives the reverse implication.
-/
theorem half_power (R X : ℝ) (hr : 0 < R) :
    R^2/(R^2 + X^2) = 1/2 ↔ X^2 = R^2 := by
  rw [div_eq_div_iff (by positivity) (by norm_num : (2 : ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-!
## 7. A four-sample spectrum

**Scope.** Distinct frequencies do not share a single rotating frame.
Instead, look at four evenly spaced samples from one repeating pattern.
The constant mode is (1,1,1,1), the cosine and sine modes are (1,0,−1,0)
and (0,1,0,−1), and the fastest alternating mode is (1,−1,1,−1).
We can reconstruct any four real readings as a sum of these modes.
This model concerns the samples alone. Faster waves can agree on them.

**Lemma.** The difference of opposite samples recovers twice the
corresponding fundamental coordinate.

**Proof.** Constant and alternating terms agree at opposite indices.
Subtraction removes both, leaving a coefficient minus its negative.
-/
lemma recover_pair (m a b h : ℝ) :
    (m+a+h) - (m-a+h) = 2*a ∧ (m+b-h) - (m-b-h) = 2*b := by
  constructor <;> ring

/-!
**Theorem.** For readings w,x,y,z choose their average m, the two
half-differences a,b and the alternating average h. The mode sum returns
every reading exactly.

**Proof.** The sum m + h equals (w + y)/2, while m − h equals (x + z)/2.
Adding and subtracting a from the first average returns w and y.
Doing the same with b and the second average returns x and z.
-/
theorem synthesis (w x y z : ℝ) :
    let m := (w+x+y+z)/4
    let a := (w-y)/2
    let b := (x-z)/2
    let h := (w-x+y-z)/4
    m+a+h = w ∧ m+b-h = x ∧ m-a+h = y ∧ m-b-h = z := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-!
**Example.** The sample record (3,1,−1,1) has average one, cosine
coefficient two and no sine or alternating part.

**Solution.** The sum is four. The opposite differences are four and
zero. Alternately subtracting and adding the samples gives zero.
-/
theorem four_point_record :
    ((3 : ℝ)+1-1+1)/4 = 1 ∧ ((3 : ℝ)-(-1))/2 = 2 ∧
    ((1 : ℝ)-1)/2 = 0 ∧ ((3 : ℝ)-1-1-1)/4 = 0 := by
  norm_num

/-!
**Workshop.** Derive a mean-square formula from the four spectral
coefficients. Which coefficients carry a factor one half?

**Hint.** Pair the samples at opposite indices before expanding.

**Solution.** The first pair contributes 2(m + h)² + 2a². The other
contributes 2(m − h)² + 2b². Adding cancels the mh terms. Dividing
by four leaves m² and h² in full and half of a² + b².
-/
theorem four_point_energy (m a b h : ℝ) :
    ((m+a+h)^2 + (m+b-h)^2 + (m-a+h)^2 + (m-b-h)^2)/4 =
      m^2 + h^2 + (a^2 + b^2)/2 := by
  ring

/-!
## 8. Two outputs of one filter

**Scope.** Let x = ωRC. In a series RC network the input voltage is
(1,x) times the capacitor voltage in complex notation, meaning the
multiplier has real coordinate 1 and imaginary coordinate x. This follows
from i = C dv/dt and the resistor law. The squared gain to the capacitor
is 1/(1 + x²). The resistor receives squared gain x²/(1 + x²).

**Lemma.** The two squared gains add to one.

**Proof.** Add the fractions over the common denominator. The numerator
equals the denominator and the denominator is at least one. This is a
statement about quadrature voltages, with no assumption of equal loads.
-/
lemma complementary (x : ℝ) : 1/(1+x^2) + x^2/(1+x^2) = 1 := by
  rw [← add_div, div_self (by positivity : (1 : ℝ) + x^2 ≠ 0)]

/-!
**Theorem.** On the nonnegative frequency axis the capacitor squared
gain strictly decreases as x increases.

**Proof.** If y > x ≥ 0 then y² − x² = (y − x)(y + x) is positive.
Adding one preserves order. Taking reciprocals of these positive
numbers reverses the strict inequality.
-/
theorem low_pass (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
    1/(1+y^2) < 1/(1+x^2) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hxy) (by linarith : 0 < y+x)]

/-!
**Example.** For R = 2000 Ω and C = 1 μF, check the squared gain at
500 rad/s.

**Solution.** The time constant RC is 0.002 seconds. Angular frequency
times the time constant equals one, giving squared gain one half.
-/
theorem filter_corner :
    (1 : ℝ)/(1+(500*2000*(1/1000000))^2) = 1/2 := by
  norm_num

/-!
**Exercise.** Two ideal isolated stages each have the same x. The
first takes the resistor output and the second the capacitor output.
Prove that the squared gain x²/(1 + x²)² cannot exceed one quarter.

**Hint.** Compare 4x² to the square of 1 + x².

**Solution.** The difference is (1 − x²)², hence nonnegative.
Division by the positive denominator proves the bound. At x = 1
the square vanishes, giving a band-pass maximum.
-/
theorem cascade (x : ℝ) :
    x^2/(1+x^2)^2 ≤ 1/4 ∧ (1 : ℝ)^2/(1+1^2)^2 = 1/4 := by
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (1-x^2)]
  · norm_num

/-!
## 9. Ideal transformers and reflected loads

**Scope.** Let n be primary turns divided by secondary turns. Use primary
current entering the device and secondary current leaving it. Both
voltages are measured from like winding ends. For the ideal lossless
model the primary voltage u is n times the secondary voltage v and the
secondary current j is n times the primary current i. Begin with scalar
instantaneous values and then use in-phase RMS coordinates for resistive
loads. Leakage, losses and saturation are outside this model.

**Lemma.** The instantaneous power supplied at the primary equals the
power delivered by the secondary.

**Proof.** Substitute u = nv on the input side and j = ni on the output
side. Both expressions become nvi.
-/
lemma ideal_power (u v i j n : ℝ) (hu : u = n*v) (hj : j = n*i) : u*i = v*j := by
  rw [hu,hj]
  ring

/-!
**Theorem.** A load of resistance r on the secondary appears as n²r
on the primary.

**Proof.** The secondary voltage equals rj. Substituting j = ni gives
rni. The primary voltage is n times this number, giving u = n²ri.
No division by current is needed, so the law includes the zero reading.
-/
theorem reflected_load (u v i j n r : ℝ)
    (hu : u = n*v) (hj : j = n*i) (hr : v = r*j) : u = n^2*r*i := by
  rw [hu,hr,hj]
  ring

/-!
**Example.** What load does an amplifier see through a transformer
with n = 5 driving an 8 Ω speaker model?

**Solution.** The squared ratio is 25. Multiplying 8 Ω by 25 gives
200 Ω. The model treats the speaker as a pure resistance.
-/
theorem speaker_load : (5 : ℝ)^2 * 8 = 200 := by
  norm_num

/-!
**Workshop.** Two ideal transformers of ratios m and n occur in
succession. With a final load r, express its reflected resistance
using a single ratio. What happens when mn = 1?

**Hint.** Reflect the resistance through the last device first.

**Solution.** The last primary sees n²r and the first sees m²(n²r).
Regroup these factors to obtain (mn)²r. Unit total ratio restores r.
-/
theorem winding_cascade (m n r : ℝ) :
    m^2*(n^2*r) = (m*n)^2*r ∧ (m*n = 1 → m^2*(n^2*r) = r) := by
  have h : m^2*(n^2*r) = (m*n)^2*r := by ring
  refine ⟨h, fun hmn => ?_⟩
  rw [h,hmn]
  ring

/-!
## 10. Balanced three-phase geometry

**Scope.** At one instant represent a rotating wave by coordinates
(a,b). Project onto three unit axes separated by a third of a turn.
Their directions are (1,0), (−1/2,s) and (−1/2,−s) with s² = 3/4.
The three readings are a, −a/2 + sb and −a/2 − sb. In a star
connection one end of each branch meets the same neutral point.
In a delta connection each branch lies between two lines.

**Lemma.** Three balanced phase currents need no neutral return current.

**Proof.** Adding the last two currents cancels the b terms. Their sum
is −a, exactly the negative of the first current.
-/
lemma neutral (a b s : ℝ) : a + (-a/2 + s*b) + (-a/2 - s*b) = 0 := by
  ring

/-!
**Theorem.** The sum of the three squared readings equals three halves
of a² + b². For a rotating vector of fixed length feeding equal positive
resistances, this gives constant total dissipation after division by
the common resistance.

**Proof.** The mixed terms between a and b cancel between the second
and third squares. The remaining a terms add to 3a²/2. The b terms
give 2s²b², which is 3b²/2 by the axis condition.
-/
theorem phase_square (a b s : ℝ) (hs : s^2 = 3/4) :
    a^2 + (-a/2 + s*b)^2 + (-a/2 - s*b)^2 = 3/2*(a^2+b^2) := by
  have h := congrArg (fun y : ℝ => y * b^2) hs
  linarith

/-!
**Example.** A common harmonic contributes 2 A to each line at one
instant. Find its neutral contribution in the return direction.

**Solution.** Equal contributions have the same sign. Adding the three
readings gives 6 A even if the balanced fundamental cancels.
-/
theorem common_mode (a b s : ℝ) :
    (a+2) + (-a/2 + s*b+2) + (-a/2 - s*b+2) = 6 := by
  ring

/-!
**Exercise.** Two line-to-neutral phasors are (A,0) and (−A/2,sA).
Find the squared magnitude of the voltage between these lines.

**Hint.** Form a difference vector before squaring.

**Solution.** The vector between the lines has coordinates (3A/2,−sA).
Its squared length is (9/4 + 3/4)A² = 3A². The phase magnitude
squared is A². This explains the factor of three in squared voltage.
-/
theorem line_voltage (A s : ℝ) (hs : s^2 = 3/4) :
    (A - (-A/2))^2 + (0-s*A)^2 = 3*A^2 := by
  have h := congrArg (fun y : ℝ => y * A^2) hs
  linarith

/-!
## 11. Power and its quadrature component

**Scope.** A pair (u,v) now denotes RMS voltage coefficients. Its
instantaneous signal has coefficients (ku,kv), with positive k satisfying
k² = 2. Use the same convention for current (a,b). Define active power
P = ua + vb in watts, reactive power Q = va − ub in vars and apparent
power S as the product of RMS lengths in volt-amperes. The power factor
is P/S when S is positive. The convention makes Q positive for an
inductive load at positive frequency.

**Lemma.** Mean instantaneous power at four quarter-turn samples
starting at phase zero equals P.

**Proof.** The voltage samples are ku, −kv, −ku and kv. The paired
current samples have the same pattern with a,b. Two products equal
k²ua and two equal k²vb. Substitution of k² = 2 gives the result.
-/
lemma active_mean (k u v a b : ℝ) (hk : k^2 = 2) :
    ((k*u)*(k*a) + (-k*v)*(-k*b) + (-k*u)*(-k*a) + (k*v)*(k*b))/4 =
      u*a + v*b := by
  have h := congrArg (fun y : ℝ => y*(u*a+v*b)) hk
  linarith

/-!
**Theorem.** Active and reactive powers satisfy P² + Q² = S².

**Proof.** Complex multiplication of voltage by the conjugate current
(a,−b) gives (P,Q). Its squared length is the product of the two
squared lengths. Equivalently, expand directly and cancel the mixed
terms of opposite sign.
-/
theorem power_triangle (u v a b : ℝ) :
    (u*a + v*b)^2 + (v*a - u*b)^2 = (u^2+v^2)*(a^2+b^2) := by
  ring

/-!
**Example.** A 100 V reference phasor (100,0) supplies current (4,−3) A.
Find the active and reactive power and the power factor.

**Solution.** The coordinates give P = 400 W and Q = 300 var.
The current has length five, so S = 500 VA. The ratio is four fifths.
-/
theorem power_reading :
    (100 : ℝ)*4 + 0*(-3) = 400 ∧ (0 : ℝ)*4 - 100*(-3) = 300 ∧
    ((100 : ℝ)^2 + 0^2)*(4^2+(-3)^2) = 500^2 ∧ (400 : ℝ)/500 = 4/5 := by
  norm_num

/-!
**Workshop.** At a real supply voltage a load draws (a,b). An ideal
shunt adds purely imaginary current c. For which c is the squared
supply current minimal?

**Hint.** Regard a² as a fixed part of the objective.

**Solution.** The variable part (b + c)² is nonnegative and vanishes
exactly at c = −b. This value therefore attains the lower bound a²
and is its unique minimizer.
-/
theorem compensation (a b c : ℝ) :
    a^2 ≤ a^2 + (b+c)^2 ∧ (a^2 + (b+c)^2 = a^2 ↔ c = -b) := by
  refine ⟨le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  constructor
  · intro h
    have hz : b+c = 0 := sq_eq_zero_iff.mp (by linarith)
    linarith
  · intro h
    rw [h]
    ring

/-!
## 12. Phase, power and bridge measurements

**Scope.** A meter maps a sequence of readings to a number. Its meaning
depends on that map. The signed mean, the mean square, and the mean of
simultaneous voltage-current products answer different questions.
A null bridge instead compares complex voltage fractions by detecting
when their difference is zero.

**Lemma.** A time delay d in a tone of frequency f shifts the argument
back by 2πfd radians.

**Proof.** Substitute t − d for t and distribute multiplication by 2πf.
The term independent of t is the phase change.
-/
lemma delay (f t d : ℝ) :
    2*Real.pi*f*(t-d) = 2*Real.pi*f*t - 2*Real.pi*f*d := by
  ring

/-!
**Theorem.** With four evenly spaced readings u,v,−u,−v, the mean
square exceeds the square of the signed mean whenever u is nonzero.

**Proof.** The signed mean vanishes. Two copies of u² contribute a
strictly positive amount and the two copies of v² are nonnegative.
Positive division by four preserves strictness.
-/
theorem meter_distinction (u v : ℝ) (hu : u ≠ 0) :
    ((u+v+(-u)+(-v))/4)^2 < (u^2+v^2+(-u)^2+(-v)^2)/4 := by
  rw [paired_mean]
  nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]

/-!
**Example.** Simultaneous samples are (2,1), (0,3), (−2,−1) and
(0,−3) in volts and amperes. Compute the mean power.

**Solution.** Multiply before averaging. Only the first and third
products contribute, each two watts. Their total divided by four is
one watt even though the signed means of both records vanish.
-/
theorem wattmeter :
    ((2 : ℝ)*1 + 0*3 + (-2)*(-1) + 0*(-3))/4 = 1 := by
  norm_num

/-!
**Exercise.** Let a,b and c,d be complex impedances in two series arms.
Assume their sums are nonzero. Characterize equal middle-node voltage
fractions by an equation free of division.

**Hint.** Cross multiply b/(a + b) = d/(c + d).

**Solution.** The left product becomes bc + bd. The right product
becomes da + db. The common bd term cancels, leaving bc = ad.
Nonzero arm sums ensure the argument works in both directions.
-/
theorem ac_bridge (a b c d : ℂ) (h : a+b ≠ 0) (g : c+d ≠ 0) :
    b/(a+b) = d/(c+d) ↔ b*c = a*d := by
  rw [div_eq_div_iff h g, mul_add, mul_add, mul_comm d b, mul_comm d a]
  constructor
  · intro heq
    exact add_right_cancel heq
  · intro heq
    rw [heq]

/-!
## 13. Rotation and induction

**Scope.** In a machine with p pole pairs, one mechanical revolution
of the field corresponds to p electrical cycles. The synchronous speed
N in revolutions per minute satisfies pN = 60f at frequency f hertz.
For an induction rotor of speed n, slip is (N − n)/N. In the idealized
air-gap model rotor heating is the slip fraction of transferred power.
We make no torque or startup assumptions.

**Lemma.** The electrical frequency of the rotating field determines
its mechanical speed when p is positive.

**Proof.** There are 60f electrical cycles per minute. Divide the
balance pN = 60f by the positive number of pole pairs.
-/
lemma synchronous (p N f : ℝ) (hp : 0 < p) (h : p*N = 60*f) : N = 60*f/p := by
  rw [eq_div_iff hp.ne', mul_comm N]
  exact h

/-!
**Theorem.** For positive synchronous speed, a rotor between rest
and synchronous speed has slip between zero and one, inclusive.

**Proof.** The speed gap is nonnegative because n ≤ N. It is at most
N because n ≥ 0. Divide both comparisons by the positive N.
-/
theorem slip_range (N n : ℝ) (h : 0 < N) (hn : 0 ≤ n) (hs : n ≤ N) :
    0 ≤ (N-n)/N ∧ (N-n)/N ≤ 1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr hs) h.le, (div_le_one h).mpr (sub_le_self N hn)⟩

/-!
**Example.** A 50 Hz machine with two pole pairs runs at 1440 rpm.
Calculate the synchronous speed and the slip.

**Solution.** Divide 3000 cycles per minute by two. The speed gap is
60 rpm, which is 4 percent of 1500 rpm.
-/
theorem rotor_reading :
    (60 : ℝ)*50/2 = 1500 ∧ ((1500 : ℝ)-1440)/1500 = 4/100 := by
  norm_num

/-!
**Workshop.** Express the converted mechanical power in terms of air-gap
power A and the speed ratio n/N, given the heating model.

**Hint.** Subtract the heating term from A before introducing friction.

**Solution.** Express A as AN/N and subtract A(N − n)/N.
The terms AN cancel and the numerator becomes An. This converted power
still includes any power subsequently consumed by mechanical losses.
-/
theorem converted (A N n : ℝ) (h : 0 < N) :
    A - A*((N-n)/N) = A*(n/N) := by
  field_simp
  ring

/-!
## 14. A cable with a finite travel time

**Scope.** A uniform lossless line has positive real characteristic
impedance Z. At a resistive termination R let f denote incident voltage
and b reflected voltage. The total voltage is f + b. Current toward
the load is (f − b)/Z because the reflected wave travels backward.
With a single frequency and real termination we may use real amplitudes
here. Complex loads would require a complex coefficient.

**Lemma.** The load equation implies (R + Z)b = (R − Z)f.

**Proof.** Substitute the total voltage and current into the load law.
Multiplication by Z gives Zf + Zb = Rf − Rb. Collect terms carrying b
on one side and terms carrying f on the other.
-/
lemma wave_balance (R Z f b : ℝ) (hz : 0 < Z)
    (load : f+b = R*((f-b)/Z)) : (R+Z)*b = (R-Z)*f := by
  have h := congrArg (fun x : ℝ => x*Z) load
  rw [mul_assoc, div_mul_cancel₀ _ hz.ne'] at h
  linarith

/-!
**Theorem.** For a passive resistive load the reflected voltage equals
the incident voltage times (R − Z)/(R + Z). Matching R to Z eliminates
the reflection for any incident voltage.

**Proof.** Since R ≥ 0 and Z > 0, the sum R + Z cannot vanish.
Divide the balance by that sum. At a match its numerator is zero,
which forces the reflected amplitude to vanish.
-/
theorem reflection (R Z f b : ℝ) (hr : 0 ≤ R) (hz : 0 < Z)
    (load : f+b = R*((f-b)/Z)) :
    b = (R-Z)/(R+Z)*f ∧ (R = Z → b = 0) := by
  have h := wave_balance R Z f b hz load
  have g : b = (R-Z)/(R+Z)*f := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : R+Z ≠ 0), mul_comm b]
    exact h
  refine ⟨g, fun hm => ?_⟩
  rw [g,hm]
  simp

/-!
**Example.** A 50 Ω cable ends in a 75 Ω load. Find the reflected
voltage for a 10 V incident wave.

**Solution.** The load difference is 25 Ω and the sum 125 Ω.
One fifth of the incident amplitude returns, giving a positive 2 V.
-/
theorem cable_reading : ((75 : ℝ)-50)/(75+50)*10 = 2 := by
  norm_num

/-!
**Exercise.** Incident and reflected wave powers on the same line are
proportional to their squared RMS amplitudes. Show that the fraction
of incident power left after reflection is 4RZ/(R + Z)².

**Hint.** Use one minus the square of the reflection coefficient.

**Solution.** Put the two terms over (R + Z)². The difference of
the squared sum and squared difference leaves 4RZ. In particular
the expression covers a short circuit R = 0 without dividing by R.
-/
theorem delivered_fraction (R Z : ℝ) (hr : 0 ≤ R) (hz : 0 < Z) :
    1 - ((R-Z)/(R+Z))^2 = 4*R*Z/(R+Z)^2 := by
  have h : R+Z ≠ 0 := by positivity
  field_simp
  ring

end AlternatingCurrent
