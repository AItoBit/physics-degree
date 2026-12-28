import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GeneralPhysicsI.Laws

/-!
# 01. Reading a motion sensor

A cart crosses a track under a motion sensor. The sensor reports distance in metres, but its clock starts before the cart is released. Which features of the record survive a change of origin? We will make predictions that an experiment can test even when the origins are unknown.

Write x for the initial position, u for velocity in metres per second and a for acceleration in metres per second squared. Suppose the position reported at time t in seconds is x + ut + at²/2. A difference of readings measures displacement. A difference of successive displacements detects acceleration.

**Scope.** All quantities in this book are real numbers expressed in compatible units. Each physical law is a model assumption. Lean checks the mathematical conclusions within that model. Here we assume constant acceleration and equal sampling intervals.
-/

/-!
**Lemma.** For a quadratic position record, the displacement over the interval from t to t + h equals h times the velocity u + a(t + h/2) at the midpoint.

**Proof.** Subtract the initial reading from the final one. The two copies of x cancel and the linear terms leave uh. The square at the later time contributes an extra 2th + h². Multiplying by a/2 and factoring out h gives the formula.
-/
lemma midpointDisplacement (x u a t h : ℝ) :
    (x + u * (t + h) + a * (t + h)^2 / 2) - (x + u * t + a * t^2 / 2)
      = h * (u + a * (t + h / 2)) := by
  ring

/-!
**Theorem.** If the three readings at times t − h, t and t + h are p, q and r, then r − 2q + p equals ah².

**Proof.** Write the expression as the later displacement minus the earlier displacement. The midpoint velocities differ by ah because their times differ by h. Each displacement carries a further factor h. In particular a constant offset in the sensor cannot change this test.
-/
theorem threeReadings (x u a t h p q r : ℝ)
    (hp : p = x + u * (t - h) + a * (t - h)^2 / 2)
    (hq : q = x + u * t + a * t^2 / 2)
    (hr : r = x + u * (t + h) + a * (t + h)^2 / 2) :
    r - 2 * q + p = a * h^2 := by
  rw [hp, hq, hr]
  ring

/-!
**Workshop.** A sensor records 4, 7 and 18 metres at times 0, 2 and 4 seconds. Find the acceleration without finding the launch velocity.

**Hint.** Compare two displacements of the same duration.

**Solution.** The cart moves 3 metres and then 11 metres. Their difference is 8 metres. Divide by the square of the 2 second interval to obtain 2 metres per second squared. The record is consistent, for example with x = 4 and u = −1/2.
-/
theorem trackTest (x u a : ℝ) (hp : (4 : ℝ) = x)
    (hq : 7 = x + u * 2 + a * 2^2 / 2)
    (hr : 18 = x + u * 4 + a * 4^2 / 2) : a = 2 := by
  linarith

/-!
# 02. Force, motion and work

Imagine a constant net force F acting along the track. Newton's second law gives F = ma for a cart of mass m kilograms. Work is the signed product Fd for displacement d along the chosen axis. Its unit is the joule, one newton metre. A negative value represents energy removed from the motion.

For an interval of duration t use final velocity v = u + at and displacement d = ut + at²/2. The kinetic energy K at velocity v is mv²/2. By eliminating the unobserved time we can compare a force measurement directly with two speed readings.

**Scope.** We model translation of a fixed mass in an inertial frame. The sign of velocity matters in the equation of motion, even though its square occurs in the energy.
-/

/-!
**Lemma.** Constant acceleration implies v² − u² = 2ad.

**Proof.** Expand the square of u + at. Removing u² leaves 2uat + a²t². Factor out 2a to recover the displacement. No cancellation of a is needed, so uniform motion is included.
-/
lemma speedChange (u v a t d : ℝ)
    (hv : v = u + a * t) (hd : d = u * t + a * t^2 / 2) :
    v^2 - u^2 = 2 * a * d := by
  rw [hv, hd]
  ring

/-!
**Theorem.** The work done by the net force is the change in kinetic energy.

**Proof.** Start with the speed identity. Multiply both sides by m/2. The right side becomes mad, which is Fd. The left side is the difference of the final and initial kinetic energies.
-/
theorem workEnergy (m F u v a t d : ℝ)
    (hF : F = m * a) (hv : v = u + a * t) (hd : d = u * t + a * t^2 / 2) :
    F * d = m * v^2 / 2 - m * u^2 / 2 := by
  rw [hF]
  linear_combination (-m / 2) * speedChange u v a t d hv hd

/-!
**Exercise.** A 2 kg cart slows from 5 to 3 metres per second over 4 metres. Determine the signed constant force.

**Hint.** Compute the work first, retaining its sign.

**Solution.** The energy falls from 25 to 9 joules. The work is therefore −16 joules. A force acting through 4 metres must be −4 newtons. Its direction opposes the positive displacement.
-/
theorem brakingForce (F a t : ℝ) (hF : F = 2 * a)
    (hv : 3 = 5 + a * t) (hd : 4 = 5 * t + a * t^2 / 2) : F = -4 := by
  have hw := workEnergy 2 F 5 3 a t 4 hF hv hd
  linarith

/-!
# 03. An oscillator as an energy store

A mass on a spring trades kinetic energy for stored energy. Let k be the stiffness measured in newtons per metre and x the extension in metres. Take the stored energy to be kx²/2 relative to equilibrium. For a lossless oscillator released from rest at extension A, energy conservation reads mv² + kx² = kA² after doubling.

This equation limits the accessible positions. It does not specify which direction the mass travels or when it reaches each position. To reconstruct a trajectory we would also need a law for time evolution.

**Scope.** The spring is linear, its mass is neglected, and there is no friction. The energy comparison requires positive stiffness.
-/

/-!
**Theorem.** A nonnegative mass and positive stiffness imply that the squared extension never exceeds the squared release amplitude.

**Proof.** The kinetic contribution mv² is nonnegative. Subtract it from kA² to get kx². The result is at most kA². Dividing by the positive k preserves this inequality.
-/
theorem extensionBound (m k A x v : ℝ) (hm : 0 ≤ m) (hk : 0 < k)
    (he : m * v^2 + k * x^2 = k * A^2) : x^2 ≤ A^2 := by
  apply le_of_mul_le_mul_left _ hk
  linarith [mul_nonneg hm (sq_nonneg v)]

/-!
**Example.** If a mass of positive size reaches extension −A, its instantaneous velocity vanishes.

**Proof.** At −A the spring stores the same energy as at release. Subtraction leaves mv² = 0. The positive mass excludes the zero mass factor, so v² and then v vanish. This argument concerns a visit to −A and does not guarantee a visit.
-/
theorem oppositeEndpoint (m k A v : ℝ) (hm : 0 < m)
    (he : m * v^2 + k * (-A)^2 = k * A^2) : v = 0 := by
  have h : m * v^2 = 0 := by linarith
  have hz := (mul_eq_zero.mp h).resolve_left hm.ne'
  exact sq_eq_zero_iff.mp hz

/-!
**Exercise.** For a mass of 2 kg, stiffness 8 newtons per metre and amplitude 5 metres, determine the speed at extension 3 metres when the mass is moving to the right.

**Hint.** The positive direction points right. Energy determines two possible signs.

**Solution.** The doubled energy balance gives 2v² = 8 times the difference 25 − 9. Thus v² = 64. Factor v² − 64 into v − 8 and v + 8. The second factor is positive, leaving v = 8 metres per second.
-/
theorem springCrossing (v : ℝ) (hv : 0 ≤ v)
    (he : 2 * v^2 + 8 * 3^2 = 8 * 5^2) : v = 8 := by
  have hf : (v - 8) * (v + 8) = 0 := by linarith
  rcases mul_eq_zero.mp hf with h | h <;> linarith

/-!
# 04. Radiation spreading through space

A point source emits a constant power P in watts equally in all directions. The intensity I is the power crossing a unit area facing the source, measured in watts per square metre. A sphere of radius r has area cr², where c is the geometric factor four times pi.

If all the power crosses each sphere, then Icr² = P. This formulation allows us to eliminate both the source power and the geometric constant by comparing measurements. It also suggests a way to test for background light.

**Scope.** Assume an isotropic point source, no absorption and a detector small relative to r. A background is included only in the last problem.
-/

/-!
**Lemma.** For a fixed nonzero geometric factor, two readings of the same source satisfy I₁r² = I₂s².

**Proof.** The two power balances have the same right side. Equate their left sides and cancel c. This cancellation is valid even if the source is off because it uses the geometric factor alone.
-/
lemma intensityInvariant (c P i j r s : ℝ) (hc : c ≠ 0)
    (hi : i * (c * r^2) = P) (hj : j * (c * s^2) = P) :
    i * r^2 = j * s^2 := by
  apply mul_left_cancel₀ hc
  linear_combination hi - hj

/-!
**Theorem.** At three times a nonzero radius, the intensity is one ninth of the original intensity.

**Proof.** Substitute s = 3r into the invariant. The area factor acquires a multiplier of nine. Cancel the nonzero r² and solve the remaining linear equation for the farther reading.
-/
theorem tripleRadius (r i j : ℝ) (hr : r ≠ 0)
    (h : i * r^2 = j * (3 * r)^2) : j = i / 9 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hr)
  linear_combination (-1 / 9) * h

/-!
**Workshop.** A detector reads 20 and 4 watts per square metre at radii r and 3r. Its electronic background b is constant. Recover b.

**Hint.** Subtract the same unknown from both readings before applying the ratio.

**Solution.** The true readings are 20 − b and 4 − b. The latter must equal the former divided by nine. Multiplying through gives 36 − 9b = 20 − b. Therefore b is 2 watts per square metre. The corrected readings are 18 and 2.
-/
theorem detectorBackground (r b : ℝ) (hr : r ≠ 0)
    (h : (20 - b) * r^2 = (4 - b) * (3 * r)^2) : b = 2 := by
  have hratio := tripleRadius r (20 - b) (4 - b) hr h
  linarith

/-!
# 05. Heat exchange and equilibrium

Put two blocks in thermal contact, insulate the pair from its surroundings and let them settle at a common temperature T. A heat capacity C measures the energy needed for one kelvin of warming. For a constant heat capacity the signed energy gain is C times the final temperature minus C times the initial temperature.

If the starting temperatures are a and b and the capacities are C and D, insulation gives C(T − a) + D(T − b) = 0. This predicts a weighted average. It also provides a way of measuring an unknown heat capacity from temperature data.

**Scope.** The blocks do no work, exchange energy only with each other and undergo no phase change. Heat capacities are in joules per kelvin.
-/

/-!
**Theorem.** When the sum of heat capacities is nonzero, the common temperature equals (Ca + Db)/(C + D).

**Proof.** Expand both energy changes. Move the initial energy terms to the right and factor T out of CT + DT. The coefficient C + D is nonzero, so division gives the unique possible result.
-/
theorem mixingTemperature (C D a b T : ℝ) (hs : C + D ≠ 0)
    (h : C * (T - a) + D * (T - b) = 0) :
    T = (C * a + D * b) / (C + D) := by
  apply (eq_div_iff hs).2
  linear_combination h

/-!
**Lemma.** If a is at most b and the two capacities are positive, the final temperature lies between a and b.

**Proof.** Multiply T − a by C + D. Energy balance reduces the product to D(b − a), which is nonnegative. Likewise the product of b − T with C + D is C(b − a). Both differences are nonnegative because C + D is positive.
-/
lemma betweenTemperatures (C D a b T : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hab : a ≤ b) (h : C * (T - a) + D * (T - b) = 0) :
    a ≤ T ∧ T ≤ b := by
  have hs := add_pos hC hD
  constructor
  · apply le_of_mul_le_mul_left _ hs
    linarith [mul_nonneg hD.le (sub_nonneg.mpr hab)]
  · apply le_of_mul_le_mul_left _ hs
    linarith [mul_nonneg hC.le (sub_nonneg.mpr hab)]

/-!
**Exercise.** A block initially at 290 K is paired with a block of capacity 60 joules per kelvin initially at 350 K. The final temperature is 310 K. What is the first capacity?

**Hint.** One block warms by 20 K while the other cools by 40 K.

**Solution.** Cooling releases 60 times 40, or 2400 joules. The first block absorbs these 2400 joules in a rise of 20 K. Its capacity is 120 joules per kelvin, twice that of its partner.
-/
theorem calorimeter (C : ℝ) (h : C * (310 - 290) + 60 * (310 - 350) = 0) :
    C = 120 := by
  linarith


/-!
# 06. Gas cycles and useful work

In a piston, gas pressure p acts across area A to give force pA. A displacement d increases the gas volume by Ad. At fixed pressure the work done by the gas is therefore p times its volume change. Pressure in pascals times volume in cubic metres gives joules.

Let a gas expand from volume a to b at pressure H and return at pressure L. The changes of pressure at each endpoint occur at fixed volume. Over a full cycle the internal energy returns to its initial value, so the first law requires net heat input to equal net work output.

**Scope.** We assume a quasistatic rectangular cycle. Heat received and work delivered are positive. Energy balance alone supplies no limit on efficiency from reservoir temperatures.
-/

/-!
**Theorem.** The total work in one cycle equals the oriented area (H − L)(b − a) in the pressure and volume plane.

**Proof.** Expansion contributes H(b − a). Compression contributes L(a − b), which has the opposite volume change. The two vertical paths have zero displacement. Adding and factoring gives the stated area.
-/
theorem pistonArea (H L a b : ℝ) :
    H * (b - a) + L * (a - b) = (H - L) * (b - a) := by
  ring

/-!
**Example.** Expansion from a to b with a below b at a higher pressure than the return compression gives positive net work.

**Proof.** Both factors in the oriented area are positive under these hypotheses. Their product is positive. In particular the work required for compression is smaller than the work released on expansion.
-/
theorem deliveringCycle (H L a b : ℝ) (hp : L < H) (hv : a < b) :
    0 < H * (b - a) + L * (a - b) := by
  rw [pistonArea]
  exact mul_pos (sub_pos.mpr hp) (sub_pos.mpr hv)

/-!
**Workshop.** A cycle runs between 100 and 300 kilopascals and between 2 and 5 litres. It takes in 900 joules. How much heat does it reject?

**Hint.** One kilopascal times one litre equals one joule. Use the complete cycle to eliminate internal energy.

**Solution.** The pressure difference is 200 kilopascals and the swept volume is 3 litres. Work delivered is 600 joules. The energy left to discharge is 900 − 600 = 300 joules.
-/
theorem rejectedHeat (q : ℝ)
    (h : 900 - q = 300 * (5 - 2) + 100 * (2 - 5)) : q = 300 := by
  linarith

/-!
# 07. Electric potential and charge

Moving charge q through a potential rise V requires an increase qV in potential energy. A volt is a joule per coulomb. For an ideal capacitor of capacitance C the stored charge is q = CV. During slow charging the voltage rises linearly from zero to V, so its mean over the added charge is V/2.

That triangular area gives stored energy qV/2. Connecting two capacitors in parallel makes their voltages equal. Their total charge is conserved if no charge passes to the outside, but the energy in their electric fields may change.

**Scope.** We use positive, constant capacitances in farads and ideal initial and final states. Dissipative or radiative transfer during connection is allowed.
-/

/-!
**Lemma.** Substitution of q = CV in the charging energy gives CV²/2.

**Proof.** Replace q by CV in qV/2. The two voltage factors multiply to V². The result holds for either initial polarity.
-/
lemma fieldEnergy (q C V : ℝ) (h : q = C * V) :
    q * V / 2 = C * V^2 / 2 := by
  rw [h]
  ring

/-!
**Theorem.** For two equal capacitors at voltages a and b, charge conservation gives common voltage (a + b)/2 and field energy loss C(a − b)²/4.

**Proof.** Cancel the common, nonzero capacitance from the charge balance to obtain a + b = 2V. Insert this average into the final energy CV². Subtracting it from C(a² + b²)/2 leaves C times the square of the difference divided by four.
-/
theorem chargeSharing (C a b V : ℝ) (hc : 0 < C)
    (hq : C * a + C * b = 2 * C * V) :
    V = (a + b) / 2 ∧
    C * a^2 / 2 + C * b^2 / 2 - C * V^2 = C * (a - b)^2 / 4 := by
  have hav : V = (a + b) / 2 := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination (-1 / 2) * hq
  exact ⟨hav, by rw [hav]; ring⟩

/-!
**Exercise.** A charged capacitor at voltage a is connected to its initially uncharged twin. Prove that the pair retains half the initial field energy.

**Hint.** First find the final voltage from charge conservation.

**Solution.** The common voltage is a/2. Each capacitor now stores one quarter of the original energy because voltage is squared. Two such contributions give half the original energy.
-/
theorem sharedWithEmpty (C a V : ℝ) (hc : 0 < C) (hq : C * a = 2 * C * V) :
    C * V^2 = (C * a^2 / 2) / 2 := by
  have hav := (chargeSharing C a 0 V hc (by simpa using hq)).1
  rw [hav]
  ring

/-!
# 08. Where a battery delivers its power

A source supplies an electromotive force E and has internal resistance r. Connect a load of resistance R in series. Ohm's law and the voltage balance give E = (r + R)I, where I is current in amperes. Resistance in ohms times current in amperes gives volts.

Power is energy transferred per second. A current I carries I coulombs each second through a voltage drop RI. Hence load power is RI². Increasing resistance at a fixed source voltage also changes the current. To optimize power, both effects must be included.

**Scope.** Take r positive and hold E fixed as the load varies. We study steady direct current and constant resistances.
-/

/-!
**Lemma.** The source power EI splits into the sum of the internal and load powers.

**Proof.** Multiply the voltage equation by I. Distribute this factor across the two voltage drops. Each term becomes a resistance times the current squared.
-/
lemma powerSplit (E r R i : ℝ) (h : E = (r + R) * i) :
    E * i = r * i^2 + R * i^2 := by
  rw [h]
  ring

/-!
**Theorem.** For positive internal resistance the load power cannot exceed E²/(4r).

**Proof.** Multiply the proposed inequality by the positive 4r. After substituting the circuit equation, the right side minus the left is (r − R)²I². This is a square, so the difference is nonnegative. Choosing R = r makes it zero.
-/
theorem powerLimit (E r R i : ℝ) (hr : 0 < r) (h : E = (r + R) * i) :
    R * i^2 ≤ E^2 / (4 * r) := by
  apply (le_div_iff₀ (by positivity : 0 < 4 * r)).2
  rw [h]
  linarith [sq_nonneg ((r - R) * i)]

/-!
**Exercise.** Show that a matched load with R = r attains the upper bound. Does it receive all the source power?

**Hint.** Substitute twice the internal resistance for the total resistance.

**Solution.** The voltage is 2rI. Squaring and dividing by 4r gives rI², exactly the matched load power. The source supplies 2rI². The other half warms the internal resistor whenever current flows.
-/
theorem matchedLoad (E r i : ℝ) (hr : 0 < r) (h : E = (r + r) * i) :
    r * i^2 = E^2 / (4 * r) ∧ E * i = 2 * (r * i^2) := by
  constructor
  · apply (eq_div_iff (by positivity : 4 * r ≠ 0)).2
    rw [h]
    ring
  · rw [h]
    ring

/-!
# 09. Steering a charged particle

Let a particle carry charge q and travel in a plane with velocity components u and v. A uniform magnetic field B points perpendicular to the plane. Choose axes so the magnetic force has components qBv and −qBu. A force can change direction without changing speed.

Instantaneous power is the sum of each force component times the corresponding velocity component. A velocity selector adds an electric field E that can cancel the sideways force for one chosen forward speed.

**Scope.** We use the classical Lorentz force in prescribed fields. We neglect radiation, drag and any response of the fields to the particle.
-/

/-!
**Theorem.** The magnetic force transfers zero instantaneous power for every planar velocity and either sign of charge.

**Proof.** The horizontal contribution is qBvu and the vertical contribution is −qBuv. These products have equal magnitude and opposite sign. Their sum vanishes without requiring nonzero speed or charge.
-/
theorem magneticPower (q B u v : ℝ) :
    (q * B * v) * u + (-q * B * u) * v = 0 := by
  ring

/-!
**Lemma.** If the charge and the magnetic field are nonzero, a vanishing transverse force qE − qBu requires u = E/B.

**Proof.** Factor out q from the force balance. Its nonzero value implies E = Bu. Divide by the nonzero field. A neutral particle would pass without imposing a speed condition, which explains the first hypothesis.
-/
lemma selectedSpeed (q E B u : ℝ) (hq : q ≠ 0) (hb : B ≠ 0)
    (hf : q * E - q * B * u = 0) : u = E / B := by
  apply (eq_div_iff hb).2
  apply mul_left_cancel₀ hq
  linear_combination -hf

/-!
**Exercise.** A selector transmits a charged particle undeflected at 300 metres per second. With the same electric field, what speed passes after the magnetic field doubles?

**Hint.** Write both force balances using the same q and E.

**Solution.** The first balance fixes E = 300B. In the second balance the field is 2B. Thus 2Bu = 300B. Cancel B, which is nonzero, to get 150 metres per second.
-/
theorem doubledSelector (q E B u : ℝ) (hq : q ≠ 0) (hb : B ≠ 0)
    (h₁ : q * E - q * B * 300 = 0)
    (h₂ : q * E - q * (2 * B) * u = 0) : u = 150 := by
  apply mul_left_cancel₀ (mul_ne_zero hq hb)
  linear_combination (1 / 2) * h₁ - (1 / 2) * h₂

/-!
# 10. Induction and a sliding conductor

A conducting bar of length l slides along horizontal rails in a perpendicular field B. Set its position to x. The loop area is lx and the magnetic flux is Blx in webers. Define the signed induced voltage V by Faraday's law in the form Vt = −ΔΦ for a constant rate of change over t seconds.

The sign fixes a physical direction. For a closed resistive loop the resulting current opposes the change of flux. Even though a magnetic force on an individual charge does no work, the moving apparatus can transfer mechanical energy to heat.

**Scope.** The bar moves at constant velocity v. The field is uniform and stationary. For the power balance we neglect self-inductance and friction.
-/

/-!
**Theorem.** If the bar moves from x to x + vt over nonzero time t, the induced voltage is −Blv.

**Proof.** The flux change is Bl(x + vt) − Blx. The starting position cancels, leaving Blvt. Apply the negative sign in Faraday's law and cancel t from both sides.
-/
theorem railVoltage (B l v t x V : ℝ) (ht : t ≠ 0)
    (h : V * t = -(B * l * (x + v * t) - B * l * x)) :
    V = -B * l * v := by
  apply mul_right_cancel₀ ht
  linear_combination h

/-!
**Example.** With signed current I, terminal equation RI = −Blv and applied force F = −BlI, the mechanical power Fv equals the heating rate RI².

**Proof.** Replace F in the power expression by −BlI. Regroup the factors as the induced voltage −Blv times I. Use the terminal equation to replace that voltage by RI. The square of the current gives the same heating for either polarity.
-/
theorem generatorBalance (F B l i R v : ℝ)
    (hi : R * i = -B * l * v) (hf : F = -B * l * i) :
    F * v = R * i^2 := by
  rw [hf]
  linear_combination -i * hi

/-!
**Workshop.** An 8 ohm loop carries −3 amperes while the bar moves at 6 metres per second. Infer the applied force from the power balance.

**Hint.** Calculate the heat produced per second before considering the force.

**Solution.** The loss is 8 times 9, or 72 watts. The applied force must supply those 72 watts. Dividing by 6 metres per second yields 12 newtons along the direction of motion.
-/
theorem railForce (F : ℝ) (h : F * 6 = 8 * (-3)^2) : F = 12 := by
  linarith


/-!
# 11. Finding the focus

An ideal thin converging lens produces a sharp image on a screen. Measure the positive object distance u and positive image distance v from the lens in the same units. The focal length f is the image distance approached as the object is taken very far away.

For paraxial rays the thin lens model gives 1/f = 1/u + 1/v. Multiplying by fuv gives uv = f(u + v). We use this polynomial form to ask how little bench space is needed to form a real image.

**Scope.** The object and screen lie on opposite sides of a single lens. All distances in the optical interpretation are positive. We neglect aberrations and lens thickness.
-/

/-!
**Lemma.** For any distances satisfying the polynomial lens law, the product of u + v and u + v − 4f equals (u − v)².

**Proof.** Expand the product. Replace 4f(u + v) with 4uv by the lens law. The remaining terms are u² − 2uv + v², the square of the difference.
-/
lemma lensGap (u v f : ℝ) (h : u * v = f * (u + v)) :
    (u + v) * (u + v - 4 * f) = (u - v)^2 := by
  linear_combination 4 * h

/-!
**Theorem.** A positive total distance on the bench is at least four focal lengths whenever the lens law holds.

**Proof.** The gap identity has a square on its right side. Divide its nonnegative left side by the positive total distance. This leaves u + v − 4f nonnegative. At equal object and image distances the square vanishes.
-/
theorem minimumBench (u v f : ℝ) (ht : 0 < u + v)
    (h : u * v = f * (u + v)) : 4 * f ≤ u + v := by
  apply le_of_mul_le_mul_left _ ht
  linarith [lensGap u v f h, sq_nonneg (u - v)]

/-!
**Exercise.** A 15 cm lens forms a real image on a bench with exactly 60 cm between object and screen. Locate the lens.

**Hint.** Compare 60 cm with four focal lengths.

**Solution.** The second factor in the gap identity is zero. Therefore (u − v)² = 0, so u = v. Two equal distances summing to 60 cm must each be 30 cm.
-/
theorem lensLocation (u v : ℝ) (ht : u + v = 60) (h : u * v = 15 * (u + v)) :
    u = 30 ∧ v = 30 := by
  have hz : (u - v)^2 = 0 := by
    rw [← lensGap u v 15 h, ht]
    norm_num
  have he := sq_eq_zero_iff.mp hz
  constructor <;> linarith

/-!
# 12. Interference as a measurement

Two coherent beams arrive at a detector with nonnegative amplitudes a and b. Normalize the units so that one beam alone gives intensity equal to amplitude squared. When the beams arrive in phase the total intensity is P = (a + b)². With opposite phases it is M = (a − b)².

A scan between these settings separates two effects. The mean level measures total input from the individual beams. The swing depends on the product of the amplitudes. Both can be extracted without measuring either beam in isolation.

**Scope.** The waves have the same frequency and polarization. The two settings differ in phase by half a cycle. These identities do not address temporal coherence.
-/

/-!
**Theorem.** The mean of the bright and dark readings equals a² + b², and their difference is 4ab.

**Proof.** Expand the two squares. Addition cancels the opposite cross terms and doubles each individual intensity. Subtraction cancels the individual intensities and leaves two copies of 2ab.
-/
theorem interferenceData (a b : ℝ) :
    ((a + b)^2 + (a - b)^2) / 2 = a^2 + b^2 ∧
    (a + b)^2 - (a - b)^2 = 4 * a * b := by
  constructor <;> ring

/-!
**Lemma.** At the opposite-phase setting, a perfectly dark reading occurs precisely when the two amplitudes are equal.

**Proof.** A square of a real number vanishes exactly when its base vanishes. Apply this to a − b. The condition a − b = 0 is equivalent to equality of the amplitudes.
-/
lemma fullCancellation (a b : ℝ) : (a - b)^2 = 0 ↔ a = b := by
  rw [sq_eq_zero_iff, sub_eq_zero]

/-!
**Workshop.** Intensities 49 and 9 are observed at the two settings. Recover the amplitudes given that a is at least b and b is nonnegative.

**Hint.** The ordering determines the sign of a − b.

**Solution.** The nonnegative sum a + b must be 7. The nonnegative difference a − b must be 3. Add the two linear equations to obtain 2a = 10. Subtract them to obtain 2b = 4.
-/
theorem fringeAmplitudes (a b : ℝ) (ho : b ≤ a) (hb : 0 ≤ b)
    (hp : (a + b)^2 = 49) (hm : (a - b)^2 = 9) :
    a = 5 ∧ b = 2 := by
  have hs : (a + b - 7) * (a + b + 7) = 0 := by linarith
  have hd : (a - b - 3) * (a - b + 3) = 0 := by linarith
  have hs' := (mul_eq_zero.mp hs).resolve_right (by linarith)
  have hd' := (mul_eq_zero.mp hd).resolve_right (by linarith)
  constructor <;> linarith

/-!
# 13. Clocks in relative motion

Measure distance in light seconds and time in seconds so that light travels one distance unit per time unit. Let t and x denote the time and space separations of two events. Let b be the relative velocity in these units. A change of inertial frame along the line is modeled by T = g(t − bx) and X = g(x − bt).

The positive factor g satisfies g²(1 − b²) = 1. This normalization ensures that both observers assign the same value to t² − x², called the spacetime interval. They need not agree on the time separation alone.

**Scope.** We consider a single spatial direction in flat spacetime. The physical speed has magnitude below one. The algebraic results use only the displayed equations.
-/

/-!
**Lemma.** Before multiplication by g the transformed difference of squares is (1 − b²)(t² − x²).

**Proof.** Expand both squares. Each contains the same mixed term −2btx, which disappears on subtraction. Collect the terms in t² and x² to obtain the common factor 1 − b².
-/
lemma boostFactor (t x b : ℝ) :
    (t - b * x)^2 - (x - b * t)^2 = (1 - b^2) * (t^2 - x^2) := by
  ring

/-!
**Theorem.** A normalized change of frame preserves the spacetime interval.

**Proof.** Both squared coordinates acquire the factor g². The preceding factorization contributes another factor 1 − b². Their product equals one by normalization. Thus the original interval remains.
-/
theorem intervalInvariant (t x b g : ℝ) (hg : g^2 * (1 - b^2) = 1) :
    (g * (t - b * x))^2 - (g * (x - b * t))^2 = t^2 - x^2 := by
  rw [mul_pow, mul_pow, ← mul_sub, boostFactor, ← mul_assoc, hg, one_mul]

/-!
**Exercise.** Check the transformation of two ticks separated by 5 seconds and 3 light seconds for b = 3/5 and g = 5/4.

**Hint.** Compute the transformed spatial separation first.

**Solution.** The moving observer finds X = (5/4)(3 − 3) = 0. For the time separation, subtract 9/5 from 5 and multiply by 5/4 to obtain 4 seconds. The ticks occur at one location in this frame, and the interval is 16 in both.
-/
theorem travellingClock :
    (5 / 4 : ℝ) * (3 - 3 / 5 * 5) = 0 ∧
    (5 / 4 : ℝ) * (5 - 3 / 5 * 3) = 4 ∧
    (5 / 4 : ℝ)^2 * (1 - (3 / 5)^2) = 1 ∧ (5 : ℝ)^2 - 3^2 = 4^2 := by
  norm_num

/-!
# 14. Photons and a threshold

In a photoelectric experiment, light strikes a material and liberates electrons. A photon of frequency f carries energy hf. Here h is Planck's constant. The work function W is the minimum energy required to remove an electron. Above threshold the maximum emitted kinetic energy is K = hf − W.

A retarding voltage of magnitude V can stop the fastest electron when qV = K, with q the positive magnitude of the electron charge. We can use two voltage readings to eliminate the surface parameter W and measure a universal ratio.

**Scope.** We assume single photon absorption at a fixed surface. A negative formal difference hf − W signals that the emission equation with nonnegative kinetic energy is inapplicable.
-/

/-!
**Theorem.** Any event satisfying the energy balance K + W = hf with nonnegative K and positive h requires f at least W/h.

**Proof.** Add W to both sides of K ≥ 0. Replace K + W by hf. Since h is positive, dividing by h preserves the order and gives the frequency bound.
-/
theorem frequencyThreshold (K W h f : ℝ) (hk : 0 ≤ K) (hh : 0 < h)
    (he : K + W = h * f) : W / h ≤ f := by
  apply (div_le_iff₀ hh).2
  linarith

/-!
**Lemma.** For two measurements on the same surface the voltage change times q equals h times the frequency change.

**Proof.** Write qV + W = hf at each frequency. Subtract the first equation from the second. The surface term cancels, leaving the two scaled differences.
-/
lemma voltageSlope (q v w W h f g : ℝ)
    (hv : q * v + W = h * f) (hw : q * w + W = h * g) :
    q * (w - v) = h * (g - f) := by
  linear_combination hw - hv

/-!
**Workshop.** In scaled units the stopping voltages are 1 and 4 at frequencies 6 and 8. Determine h/q and W/q for nonzero q.

**Hint.** Use the voltage difference to infer h/q and substitute back at the lower frequency.

**Solution.** Subtraction gives 3q = 2h, hence h/q = 3/2. The first reading gives q + W = 6h = 9q. Therefore W/q = 8. The scaled values illustrate the extraction method.
-/
theorem fittedConstants (q W h : ℝ) (hq : q ≠ 0)
    (hv : q * 1 + W = h * 6) (hw : q * 4 + W = h * 8) :
    h / q = 3 / 2 ∧ W / q = 8 := by
  constructor <;> apply (div_eq_iff hq).2 <;> linarith

/-!
# 15. Counting unstable nuclei

A half-life is an interval after which one half of the expected population remains. Write N for the initial expected count and n for the number of complete half-lives. The model predicts N times (1/2) raised to n. A real-valued expectation can be fractional even though each observation is an integer.

A detector with constant background b reports a sum of the decaying signal and the background. Two samples one half-life apart can identify b. A third measurement then tests the model instead of merely fitting it.

**Scope.** We assume one independent decay process, a stable background and a linear detector. The equalities concern expected counts. Shot noise and time uncertainty are outside this model.
-/

/-!
**Lemma.** Advancing the model by one complete half-life halves the predicted population.

**Proof.** The rule for a successor exponent separates one factor of 1/2 from the power. Reassociate that factor with the previous population to obtain division by two.
-/
lemma oneMoreInterval (N : ℝ) (n : ℕ) :
    N * (1 / 2 : ℝ)^(n + 1) = N * (1 / 2 : ℝ)^n / 2 := by
  rw [pow_succ]
  ring

/-!
**Theorem.** For consecutive readings p = N + b and q = N/2 + b, the background equals 2q − p and the initial signal equals 2(p − q).

**Proof.** Double the second reading to match its signal contribution to the first. Subtract p to isolate one copy of the background. Alternatively, subtract the second reading from the first to isolate half the signal and then double it.
-/
theorem decaySeparation (N b p q : ℝ)
    (hp : p = N + b) (hq : q = N / 2 + b) :
    b = 2 * q - p ∧ N = 2 * (p - q) := by
  constructor <;> linarith

/-!
**Exercise.** The first two readings are 88 and 48. A third reading is proposed to be 30 after another half-life. Is this consistent with the ideal model?

**Hint.** Apply the half-life rule only to the signal after removing the background.

**Solution.** The first two readings imply a background of 8 and an initial signal of 80. The third signal must be 20. Restoring the background gives 28. A reading of 30 is incompatible with these exact equations, though a noisy measurement could differ from its expectation.
-/
theorem thirdReading (N b r : ℝ) (hp : 88 = N + b)
    (hq : 48 = N / 2 + b) (hr : r = N / 4 + b) :
    r = 28 ∧ r ≠ 30 := by
  constructor <;> linarith

/-!
# 16. Energy and momentum in particle reactions

Return to units in which the speed of light is one. A particle of rest mass m, energy E and momentum p along a line satisfies E² − p² = m². For a collection use the sum of energies and the signed sum of momenta before taking the difference of squares. Its nonnegative square root is called the invariant mass.

A photon has zero rest mass, yet a pair of photons can have positive invariant mass. The difference lies in their directions. A single massive final particle would have to inherit the total energy and momentum of the initial photons if no other products escaped.

**Scope.** We consider collinear photons in isolation. Conservation gives necessary kinematic tests. It cannot determine which interactions occur.
-/

/-!
**Theorem.** Photons of energies a and b moving in the same direction have zero squared invariant mass, while photons moving oppositely have squared invariant mass 4ab.

**Proof.** For parallel travel both sums are a + b, so their squares cancel. For opposite travel the energy is still a + b but the momentum is a − b. The difference of their squares is the product of 2a and 2b.
-/
theorem photonPair (a b : ℝ) :
    (a + b)^2 - (a + b)^2 = 0 ∧ (a + b)^2 - (a - b)^2 = 4 * a * b := by
  constructor <;> ring

/-!
**Lemma.** Among opposing photon pairs of given total energy E, the squared invariant mass is at most E². Equality requires equal photon energies.

**Proof.** Subtract 4ab from (a + b)². The result is (a − b)², a nonnegative quantity. Equality holds precisely when that square is zero. The two energies must then coincide.
-/
lemma balancedBeams (a b E : ℝ) (h : E = a + b) :
    4 * a * b ≤ E^2 ∧ (4 * a * b = E^2 ↔ a = b) := by
  rw [h]
  constructor
  · linarith [sq_nonneg (a - b)]
  · constructor
    · intro he
      have hz : (a - b)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro he
      rw [he]
      ring

/-!
**Workshop.** Two photons of energies 9 and 4 in common units collide head on. A proposed complete final state has one object of mass 13. Determine the mass required by conservation.

**Hint.** Keep the total momentum when forming the invariant. The two photons carry unequal energies.

**Solution.** Although the energy is 13, the momentum is 5. Their difference of squares is 169 − 25 = 144. The nonnegative mass is 12. Mass 13 would consume the entire energy as rest energy and leave none for motion.
-/
theorem collisionMass (m E p : ℝ) (hm : 0 ≤ m)
    (he : E = 9 + 4) (hp : p = 9 - 4) (h : E^2 - p^2 = m^2) :
    m = 12 ∧ m ≠ 13 := by
  rw [he, hp] at h
  have hf : (m - 12) * (m + 12) = 0 := by linarith
  have hv := (mul_eq_zero.mp hf).resolve_right (by linarith)
  constructor <;> linarith

end GeneralPhysicsI.Laws

