# Heat, Charge and Light

[Semester library](../../README.md) · [Lean source](ThermalFields.lean) · [Verification](../../Verification.md#thermalfields)

**16 chapters** · 64 named theorems and lemmas · 1 definitions

![Chapter 3. Follow the arrows clockwise. Expansion at 5 Pa delivers 15 J, compression at 2 Pa costs 6 J, and the enclosed pressure–volume area gives the 9 J net work.](figure.svg)

*Chapter 3. Follow the arrows clockwise. Expansion at 5 Pa delivers 15 J, compression at 2 Pa costs 6 J, and the enclosed pressure–volume area gives the 9 J net work.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [A thermometer that disturbs the sample](#ch-1) | 4 | [L41](ThermalFields.lean#L41) |
| 2 | [Reading a pressure gauge microscopically](#ch-2) | 4 | [L107](ThermalFields.lean#L107) |
| 3 | [Work around a piston cycle](#ch-3) | 4 | [L168](ThermalFields.lean#L168) |
| 4 | [Workshop on a proposed heat engine](#ch-4) | 4 | [L225](ThermalFields.lean#L225) |
| 5 | [Locating a point of zero electric field](#ch-5) | 4 | [L285](ThermalFields.lean#L285) |
| 6 | [Flux through nested spheres](#ch-6) | 4 | [L349](ThermalFields.lean#L349) |
| 7 | [A potential map with an arbitrary zero](#ch-7) | 4 | [L411](ThermalFields.lean#L411) |
| 8 | [Where does a capacitor's energy go?](#ch-8) | 4 | [L468](ThermalFields.lean#L468) |
| 9 | [How a source shares power with its load](#ch-9) | 4 | [L530](ThermalFields.lean#L530) |
| 10 | [Workshop on the trace of a discharging capacitor](#ch-10) | 5 | [L595](ThermalFields.lean#L595) |
| 11 | [Curving a beam without changing its speed](#ch-11) | 4 | [L660](ThermalFields.lean#L660) |
| 12 | [Inferring the current distribution](#ch-12) | 4 | [L726](ThermalFields.lean#L726) |
| 13 | [A generator and the force opposing motion](#ch-13) | 4 | [L783](ThermalFields.lean#L783) |
| 14 | [Where the energy in a coil goes](#ch-14) | 4 | [L848](ThermalFields.lean#L848) |
| 15 | [Resonance under a sinusoidal drive](#ch-15) | 4 | [L910](ThermalFields.lean#L910) |
| 16 | [Workshop on radiation pressure](#ch-16) | 4 | [L975](ThermalFields.lean#L975) |

A battery warms a resistor. A capacitor charges until its voltage matches the battery. A coil
returns energy to the circuit. How can we tell which changes can be reversed? This book
follows energy across the boundaries of a system, from a cup of water to a beam of light.

*Reading routes.* Read chapters 1–4 for heat engines, 5–10 for instruments and circuits,
and 11–16 for the route from a compass to radiation. For a shorter laboratory course,
visit 1, 3, 7, 8, 9, 10, 13 and 14 in that order. Stop before each hint and predict the
sign of the answer. The workshops in 4, 10 and 16 test a whole model against data.

*Conventions.* Each symbol denotes a real numerical value in consistent units. A joule
measures energy and a watt is a joule per second. Temperatures in ratios use kelvin.
A prime denotes the limiting rate of change, the limit of the change in a quantity
divided by elapsed time as that time tends to zero. We use the product and chain rules
and the fact that the exponential is its own derivative. In Lean, `HasDerivAt f v t`
means that the function `f` has derivative `v` at `t`.

*How to check a model.* Select the system, mark positive directions and list the observations.
An empirical law enters as an assumption or a definition. A proof gives its consequences.
Only cancel quantities known to be nonzero. Lean uses total division, so a formula with
a zero denominator must never be used to predict a physical measurement.

<a id="ch-1"></a>

## 1. A thermometer that disturbs the sample

An insulated cup contains a warm liquid at temperature $H$. A cold probe enters at
$L$. A body's heat capacity is the heat it absorbs per unit rise in temperature, in
joules per kelvin. Call the capacities of liquid and probe $a,b$. At equilibrium both
have temperature $T$. Heat lost by the liquid equals heat gained by the probe.

*Scope.* Both capacities are positive and constant over the temperature interval.
The cup exchanges no heat with its surroundings and neither body changes phase.
If the cup starts at the liquid temperature, include its heat capacity in $a$.
Otherwise assume that its heat capacity is negligible.

*Lemma.* The heat balance is equivalent to a linear equation for the final temperature.

*Proof.* Expand $a(H-T)=b(T-L)$. Move the terms involving the final temperature
to one side, then factor out $T$. Each operation is reversible.

<details>
<summary>Lean 4 · heatBalance</summary>

~~~lean
lemma heatBalance (a b H L T : ℝ) :
    a * (H - T) = b * (T - L) ↔ (a + b) * T = a * H + b * L := by
  constructor <;> intro h <;> linarith
~~~

</details>

*Theorem.* For a strictly warmer liquid the common temperature lies strictly between
the two initial readings.

*Proof.* If the final reading were at or below the probe's initial temperature,
the probe would absorb at most zero heat while the liquid lost a positive amount.
At or above the liquid's initial temperature the signs would be reversed. Neither
possibility is compatible with the balance.

<details>
<summary>Lean 4 · betweenReadings</summary>

~~~lean
theorem betweenReadings (a b H L T : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : L < H) (h : a * (H - T) = b * (T - L)) : L < T ∧ T < H := by
  constructor
  · by_contra! hT
    have := mul_pos ha (sub_pos.mpr (hT.trans_lt hl))
    have := mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hT)
    linarith
  · by_contra! hT
    have := mul_pos hb (sub_pos.mpr (hl.trans_le hT))
    have := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hT)
    linarith
~~~

</details>

*Example.* A probe of capacity 2 enters a sample of capacity 8. Their starting
temperatures are 290 K and 310 K. The equation gives ten times the reading equal
to 3060, so the probe reports 306 K.

<details>
<summary>Lean 4 · immersedProbe</summary>

~~~lean
theorem immersedProbe (T : ℝ) (h : 8 * (310 - T) = 2 * (T - 290)) :
    T = 306 := by
  linarith
~~~

</details>

*Exercise.* Find the sample capacity if the same probe now settles at 305 K.

*Hint.* Compare the two temperature changes.

*Solution.* The probe gains 30 J. The sample cools by 5 K, so its capacity is
6 J per kelvin.

<details>
<summary>Lean 4 · unknownCapacity</summary>

~~~lean
theorem unknownCapacity (a : ℝ) (h : a * (310 - 305) = 2 * (305 - 290)) :
    a = 6 := by
  linarith
~~~

</details>

<a id="ch-2"></a>

## 2. Reading a pressure gauge microscopically

Pressure is normal force per area and volume is denoted by $V$. A gas contains
$N$ identical particles of mass $m$. Let $s$ be their mean squared speed.
The kinetic model for isotropic motion assigns one third of this to each axis and
gives $3pV=Nms$. The ideal gas equation is $pV=NkT$, with Boltzmann constant
$k$. The average translational kinetic energy per particle is $ms/2$.

*Scope.* Translational motion is classical, the gas is dilute and the temperature
is absolute. No distribution of individual speeds is inferred from their mean square.

*Lemma.* The two pressure equations determine the product of mass and mean squared
speed independently of particle count.

*Proof.* Replace $pV$ in the kinetic equation by $NkT$. Both sides have a factor
$N$, which can be cancelled in a nonempty sample.

<details>
<summary>Lean 4 · molecularScale</summary>

~~~lean
lemma molecularScale (N p V m s k T : ℝ) (hN : 0 < N)
    (hg : p * V = N * k * T) (hk : 3 * (p * V) = N * m * s) :
    m * s = 3 * k * T := by
  apply mul_left_cancel₀ hN.ne'
  rw [hg] at hk
  linarith
~~~

</details>

*Theorem.* Translational energy per particle is three halves of $kT$.

*Proof.* Divide the preceding identity by two. The coefficient three counts the
three orthogonal directions with equal mean squared components. Isotropy gives
this equality without assuming statistical independence.

<details>
<summary>Lean 4 · meanKinetic</summary>

~~~lean
theorem meanKinetic (N p V m s k T : ℝ) (hN : 0 < N)
    (hg : p * V = N * k * T) (hk : 3 * (p * V) = N * m * s) :
    m * s / 2 = 3 * k * T / 2 := by
  rw [molecularScale N p V m s k T hN hg hk]
~~~

</details>

*Example.* In units with $k=1$, a gas at temperature 8 and particle mass 6
has mean squared speed 4. Indeed the product of mass and mean squared speed is 24.

<details>
<summary>Lean 4 · gasSample</summary>

~~~lean
theorem gasSample (s : ℝ) (h : 6 * s = 3 * 1 * 8) : s = 4 := by
  linarith
~~~

</details>

*Exercise.* A second species at the same temperature has four times the particle
mass. Find its mean squared speed in terms of the first.

*Hint.* Compare the products of mass and mean squared speed.

*Solution.* Both products equal the same thermal scale. Cancel the positive first
mass to obtain a factor of four between the mean squares.

<details>
<summary>Lean 4 · isotopeComparison</summary>

~~~lean
theorem isotopeComparison (m s u k T : ℝ) (hm : 0 < m)
    (h : m * s = 3 * k * T) (g : (4 * m) * u = 3 * k * T) :
    u = s / 4 := by
  apply mul_left_cancel₀ hm.ne'
  linarith
~~~

</details>

<a id="ch-3"></a>

## 3. Work around a piston cycle

Heat $Q$ is positive on entry. Work $W$ is positive when the gas pushes outward.
The first law says the internal energy change is $Q-W$. For a piston under constant
pressure $p$, work equals pressure times volume change. Draw volume horizontally
and pressure vertically. Expand along the high edge of a rectangle, cool at fixed
volume, compress along the low edge, then heat at fixed volume.

*Scope.* We count only pressure work, neglect changes of bulk kinetic energy and
assume the final state repeats the initial state. Pressure times volume has energy units.

*Lemma.* The two moving strokes deliver the area of the rectangle.

*Proof.* Fixed-volume strokes have zero displacement. On the return stroke the
volume change is the negative of that on the outward stroke. Factor the common width.

<details>
<summary>Lean 4 · pistonArea</summary>

~~~lean
lemma pistonArea (hi lo a b : ℝ) :
    hi * (b - a) + lo * (a - b) = (hi - lo) * (b - a) := by
  ring
~~~

</details>

*Theorem.* The net heat entering during a cycle equals this signed area.

*Proof.* Total internal energy change is zero. The first law therefore sets the
net heat equal to total work. Substitute the two strokes and use the area identity.

<details>
<summary>Lean 4 · cycleHeat</summary>

~~~lean
theorem cycleHeat (Q hi lo a b : ℝ)
    (h : 0 = Q - (hi * (b - a) + lo * (a - b))) :
    Q = (hi - lo) * (b - a) := by
  rw [pistonArea] at h
  linarith
~~~

</details>

*Example.* At pressures 5 and 2 pascals, a stroke from 1 to 4 cubic metres delivers
15 J and costs 6 J on return. The net work is 9 J.

<details>
<summary>Lean 4 · pistonTrial</summary>

~~~lean
theorem pistonTrial : (5 : ℝ) * (4 - 1) + 2 * (1 - 4) = 9 := by
  norm_num
~~~

</details>

*Exercise.* Reverse the cycle without changing the pressure levels. Determine its
net heat in terms of the original net heat.

*Hint.* Interchange the two endpoint volumes.

*Solution.* Reversing the horizontal strokes negates the width. The pressure
difference is unchanged, so the signed area and net heat change sign.

<details>
<summary>Lean 4 · reverseCycle</summary>

~~~lean
theorem reverseCycle (Q R hi lo a b : ℝ)
    (h : 0 = Q - (hi * (b - a) + lo * (a - b)))
    (g : 0 = R - (hi * (a - b) + lo * (b - a))) : R = -Q := by
  rw [cycleHeat _ _ _ _ _ h, cycleHeat _ _ _ _ _ g]
  ring
~~~

</details>

<a id="ch-4"></a>

## 4. Workshop on a proposed heat engine

An engine absorbs $A$ joules from a hot reservoir at $H$ kelvin and delivers
$B$ joules to a cooler reservoir at $L$ kelvin. Efficiency is the work delivered
divided by heat absorbed. A reservoir's entropy change is heat received divided
by absolute temperature. The second law requires the total entropy change of the
reservoirs to be nonnegative after a cycle.

*Scope.* The two reservoirs keep fixed positive temperatures. The engine is cyclic
and has no other heat exchanges. This gives a necessary test for a proposed design.

*Lemma.* The entropy test is equivalent to $AL\le BH$.

*Proof.* Entropy lost by the hot reservoir is $A/H$. Compare it to the gain
$B/L$ by multiplying both sides by the positive product $HL$.

<details>
<summary>Lean 4 · reservoirTest</summary>

~~~lean
lemma reservoirTest (A B H L : ℝ) (hH : 0 < H) (hL : 0 < L) :
    A / H ≤ B / L ↔ A * L ≤ B * H := by
  exact div_le_div_iff₀ hH hL
~~~

</details>

*Theorem.* Efficiency cannot exceed $1-L/H$.

*Proof.* Divide the cross-product inequality by $AH$ to obtain $L/H\le B/A$.
The work is $A-B$ by the cyclic energy balance. Subtract the rejected fraction
from one and reverse the inequality.

<details>
<summary>Lean 4 · engineBound</summary>

~~~lean
theorem engineBound (A B H L : ℝ) (hA : 0 < A) (hH : 0 < H) (hL : 0 < L)
    (h : A / H ≤ B / L) : (A - B) / A ≤ 1 - L / H := by
  have hc := (reservoirTest A B H L hH hL).mp h
  have hf : L / H ≤ B / A := (div_le_div_iff₀ hH hA).mpr (by linarith)
  rw [sub_div, div_self hA.ne']
  linarith
~~~

</details>

*Example.* With reservoirs at 600 K and 300 K, absorbing 120 J and rejecting 60 J
gives equal entropy changes in magnitude and converts half the input to work.

<details>
<summary>Lean 4 · balancedEngine</summary>

~~~lean
theorem balancedEngine :
    (120 : ℝ) / 600 = 60 / 300 ∧ (120 : ℝ) - 60 = 120 / 2 := by
  constructor <;> norm_num
~~~

</details>

*Exercise.* A design claims 75 J of work per 120 J absorbed at those temperatures.
Can any rejected heat satisfy both laws?

*Hint.* First infer the missing rejected heat from the work. Test entropy separately.

*Solution.* Energy balance forces 45 J of rejection. The cold reservoir receives
0.15 J per kelvin of entropy while the hot one loses 0.20. The total is negative,
so there is no such value.

<details>
<summary>Lean 4 · engineAudit</summary>

~~~lean
theorem engineAudit :
    ¬ ∃ B : ℝ, 120 - B = 75 ∧ (120 : ℝ) / 600 ≤ B / 300 := by
  rintro ⟨B, hw, hs⟩
  linarith
~~~

</details>

<a id="ch-5"></a>

## 5. Locating a point of zero electric field

Charge is measured in coulombs. The electric field is force per unit positive test
charge. Put two positive point charges $a,b$ at opposite ends of a line segment.
At an interior point let the distances from them be $x,y$. Taking right as positive,
Coulomb's law and superposition give the signed field $ka/x^2-kb/y^2$,
where $k$ is the positive electrostatic constant.

*Scope.* Sources are stationary in a uniform medium. The test charge has negligible
influence on them. We consider only points strictly between the two charges.

*Lemma.* The field vanishes exactly when $ay^2=bx^2$.

*Proof.* Equate the two field magnitudes. Both distances are positive, so we may
cross multiply. Cancel the common factor $k$. All these steps can be reversed.

<details>
<summary>Lean 4 · nullField</summary>

~~~lean
lemma nullField (k a b x y : ℝ) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    k * a / x ^ 2 - k * b / y ^ 2 = 0 ↔ a * y ^ 2 = b * x ^ 2 := by
  rw [sub_eq_zero, div_eq_div_iff (pow_ne_zero 2 hx.ne') (pow_ne_zero 2 hy.ne')]
  rw [mul_assoc, mul_assoc, mul_right_inj' hk.ne']
~~~

</details>

*Theorem.* For a source with four times the left charge on the right, the
cancellation point is twice as far from the stronger source.

*Proof.* The balance equation reduces to $y^2=4x^2$ after cancelling the charge.
Factor the difference of these squares. The sum $y+2x$ is strictly positive,
so only the difference can vanish.

<details>
<summary>Lean 4 · fourfoldSource</summary>

~~~lean
theorem fourfoldSource (k a x y : ℝ) (hk : 0 < k) (ha : 0 < a)
    (hx : 0 < x) (hy : 0 < y) (h : k * a / x ^ 2 - k * (4 * a) / y ^ 2 = 0) :
    y = 2 * x := by
  have hc := (nullField _ _ _ _ _ hk hx hy).mp h
  have hs : y ^ 2 = 4 * x ^ 2 := by
    apply mul_left_cancel₀ ha.ne'
    linarith
  have hp : (y - 2 * x) * (y + 2 * x) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (by positivity))
~~~

</details>

*Example.* With unit coupling and charges 2 and 8, take distances 3 and 6.
Both magnitudes are $2/9$, so the signed sum vanishes.

<details>
<summary>Lean 4 · nullTrial</summary>

~~~lean
theorem nullTrial : (2 : ℝ) / 3 ^ 2 - 8 / 6 ^ 2 = 0 := by
  norm_num
~~~

</details>

*Exercise.* Find the position of the null for the same charge ratio when the
separation is 15 metres.

*Hint.* Distances to the endpoints add to the length of the segment.

*Solution.* The longer distance is twice the shorter one. Split 15 metres into
three equal parts. The null lies 5 metres from the weaker source.

<details>
<summary>Lean 4 · locateNull</summary>

~~~lean
theorem locateNull (k a x y : ℝ) (hk : 0 < k) (ha : 0 < a)
    (hx : 0 < x) (hy : 0 < y) (hd : x + y = 15)
    (h : k * a / x ^ 2 - k * (4 * a) / y ^ 2 = 0) : x = 5 ∧ y = 10 := by
  have := fourfoldSource _ _ _ _ hk ha hx hy h
  constructor <;> linarith
~~~

</details>

<a id="ch-6"></a>

## 6. Flux through nested spheres

Electric flux adds the outward component of field times area over small patches.
For a radial field of constant strength on a sphere this is simply $4\pi r^2 E$,
where $E$ is signed outward. Gauss's law equates this flux to the enclosed charge
divided by the permittivity. Write $K$ for the common factor multiplying $r^2 E$
in the charge formula. In a medium of permittivity $\epsilon$, multiplying the
flux equation by $\epsilon$ gives $Q=4\pi\epsilon r^2 E$, so $K=4\pi\epsilon$.
In SI units $r^2 E$ is measured in newton metres squared per coulomb.

*Scope.* The source distribution is spherically symmetric. We distinguish a region
containing no additional charge from the interior of a uniformly charged ball.

*Lemma.* Two spherical surfaces enclosing equal charge have equal products of
squared radius and radial field.

*Proof.* Set the two expressions for enclosed charge equal. Since $K$ is positive,
it can be cancelled even if both enclosed charges are zero.

<details>
<summary>Lean 4 · equalEnclosure</summary>

~~~lean
lemma equalEnclosure (K r s E F Q : ℝ) (hK : 0 < K)
    (h : K * (r ^ 2 * E) = Q) (g : K * (s ^ 2 * F) = Q) :
    r ^ 2 * E = s ^ 2 * F :=
  mul_left_cancel₀ hK.ne' (h.trans g.symm)
~~~

</details>

*Theorem.* Outside a spherical charge distribution, doubling the radius quarters
the field.

*Proof.* Both surfaces enclose the entire charge. Replace the larger squared
radius by four times the smaller one. Cancel the nonzero smaller squared radius.

<details>
<summary>Lean 4 · outerSphere</summary>

~~~lean
theorem outerSphere (K r E F Q : ℝ) (hK : 0 < K) (hr : 0 < r)
    (h : K * (r ^ 2 * E) = Q) (g : K * ((2 * r) ^ 2 * F) = Q) :
    F = E / 4 := by
  have := equalEnclosure _ _ _ _ _ _ hK h g
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  linarith
~~~

</details>

*Example.* In scaled units the field is 12 at radius 2. At radius 4 a field of
3 gives the same reduced flux, 48.

<details>
<summary>Lean 4 · reducedFlux</summary>

~~~lean
theorem reducedFlux : (2 : ℝ) ^ 2 * 12 = 4 ^ 2 * 3 := by
  norm_num
~~~

</details>

*Exercise.* Now double the radius while staying inside a uniformly charged solid
ball. Enclosed charge scales with volume, so it increases eightfold. Find the field.

*Hint.* Compare the factor of eight in the source to the factor of four in the area.

*Solution.* The larger surface has four times the area and eight times the flux.
After cancelling the common area, the field has doubled.

<details>
<summary>Lean 4 · innerSphere</summary>

~~~lean
theorem innerSphere (r E F : ℝ) (hr : 0 < r)
    (h : (2 * r) ^ 2 * F = 8 * (r ^ 2 * E)) : F = 2 * E := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  linarith
~~~

</details>

<a id="ch-7"></a>

## 7. A potential map with an arbitrary zero

Electric potential $V$ is energy per unit charge, measured in volts. Moving a
charge $q$ from $a$ to $b$ gives the field work $q(V(a)-V(b))$. The signed
electric field on a line is the negative derivative of potential. Suppose a probe
reports a quadratic profile $V(x)=c+kx^2$.

*Scope.* The field is electrostatic and we follow a single straight line. The
constant $c$ represents a choice of reference voltage.

*Lemma.* Adding the same offset to both voltage readings leaves work invariant.

*Proof.* Expand the difference before multiplying by charge. The two copies of
the offset have opposite signs.

<details>
<summary>Lean 4 · referenceShift</summary>

~~~lean
lemma referenceShift (q u v c : ℝ) :
    q * ((u + c) - (v + c)) = q * (u - v) := by
  ring
~~~

</details>

*Theorem.* At position $x$ the potential has slope $2kx$, giving a field
$-2kx$ independent of the reference.

*Proof.* The identity map has derivative one. Squaring it yields derivative
$2x$ by the product rule. Multiplication by $k$ scales this by $k$ and the
constant contributes zero.

<details>
<summary>Lean 4 · quadraticSlope</summary>

~~~lean
theorem quadraticSlope (c k x : ℝ) :
    HasDerivAt (fun z : ℝ => c + k * z ^ 2) (2 * k * x) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul k).const_add c using 1
  ring
~~~

</details>

*Example.* A charge of 3 coulombs travels from 1 to 2 metres with $k=2$.
The potential rises by 6 volts, so the field does negative work of −18 J.

<details>
<summary>Lean 4 · uphillWork</summary>

~~~lean
theorem uphillWork (c : ℝ) :
    3 * ((c + 2 * 1 ^ 2) - (c + 2 * 2 ^ 2)) = -18 := by
  ring
~~~

</details>

*Exercise.* Compare the work per unit charge to the field at the midpoint times
the displacement for arbitrary endpoints.

*Hint.* Use the difference of two squares.

*Solution.* The potential drop is $k(a-b)(a+b)$. Absorb the sum into twice the
midpoint and reverse the first difference. This gives exactly the midpoint field
times $b-a$, even when the path crosses the origin.

<details>
<summary>Lean 4 · midpointField</summary>

~~~lean
theorem midpointField (a b k c : ℝ) :
    (c + k * a ^ 2) - (c + k * b ^ 2) = (-2 * k * ((a + b) / 2)) * (b - a) := by
  ring
~~~

</details>

<a id="ch-8"></a>

## 8. Where does a capacitor's energy go?

A capacitor of capacitance $C$ farads stores charge $CV$ coulombs at voltage
$V$ and energy $CV^2/2$ joules. Connect two isolated capacitors of equal
capacitance in parallel, joining corresponding plates. The total charge on those
plates is conserved, and after the transient they share one voltage.

*Scope.* Capacitance is constant. A dissipative path allows the system to settle.
We calculate energy removed from the capacitors without assigning every joule to
a particular loss mechanism.

*Lemma.* The final voltage is the arithmetic mean of the initial voltages.

*Proof.* Divide the charge balance by the common positive capacitance. Two copies
of the final voltage then add to the sum of the initial voltages.

<details>
<summary>Lean 4 · sharingVoltage</summary>

~~~lean
lemma sharingVoltage (C u v w : ℝ) (hC : 0 < C) (h : C * u + C * v = 2 * C * w) :
    w = (u + v) / 2 := by
  apply mul_left_cancel₀ hC.ne'
  linarith
~~~

</details>

*Theorem.* The energy lost is one quarter of capacitance times the squared
voltage difference, hence never negative.

*Proof.* Insert the mean voltage into the combined final energy $Cw^2$.
Expand the square of the sum. Subtracting from the initial energy leaves the
square of the difference with coefficient $C/4$. Both factors are nonnegative.

<details>
<summary>Lean 4 · sharingLoss</summary>

~~~lean
theorem sharingLoss (C u v w : ℝ) (hC : 0 < C) (h : C * u + C * v = 2 * C * w) :
    C * u ^ 2 / 2 + C * v ^ 2 / 2 - C * w ^ 2 = C * (u - v) ^ 2 / 4 ∧
    C * w ^ 2 ≤ C * u ^ 2 / 2 + C * v ^ 2 / 2 := by
  have he : C * u ^ 2 / 2 + C * v ^ 2 / 2 - C * w ^ 2 = C * (u - v) ^ 2 / 4 := by
    rw [sharingVoltage _ _ _ _ hC h]
    ring
  exact ⟨he, sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ C * (u - v) ^ 2 / 4))⟩
~~~

</details>

*Example.* Two 2 F capacitors initially at 5 V and 1 V settle at 3 V.
The stored energy falls from 26 J to 18 J.

<details>
<summary>Lean 4 · chargeTrial</summary>

~~~lean
theorem chargeTrial : ((5 : ℝ) + 1) / 2 = 3 ∧ (2 : ℝ) * (5 - 1) ^ 2 / 4 = 8 := by
  constructor <;> norm_num
~~~

</details>

*Exercise.* Connect a charged capacitor to an identical uncharged one.
What fraction of the original energy remains if the starting voltage is nonzero?

*Hint.* Find the voltage first, then count both capacitors.

*Solution.* Each now has half the original voltage and one quarter of the
starting energy. Together they retain half. The energy identity itself holds
also at zero initial voltage.

<details>
<summary>Lean 4 · sharingWithEmpty</summary>

~~~lean
theorem sharingWithEmpty (C u w : ℝ) (hC : 0 < C) (h : C * u + C * 0 = 2 * C * w) :
    C * w ^ 2 = (C * u ^ 2 / 2) / 2 := by
  rw [sharingVoltage _ _ _ _ hC h]
  ring
~~~

</details>

<a id="ch-9"></a>

## 9. How a source shares power with its load

Current $I$ in amperes measures the charge crossing a section per second. An ohmic
element of resistance $R$ ohms has voltage drop $RI$. Multiplying volts by amperes
gives watts. Consider a source of open-circuit voltage $E$ in series with an internal
resistance $r$ and an adjustable load $R$. The loop law is $E=(r+R)I$.

*Scope.* Resistances are constant during a trial. Only power in the load is useful.
Maximum load power and maximum fraction of power delivered are distinct design goals.

*Lemma.* The power supplied by the source splits into internal and useful heating.

*Proof.* Multiply the loop law by the current. Distribute over the two resistances
and collect each pair of current factors as a square.

<details>
<summary>Lean 4 · splitPower</summary>

~~~lean
lemma splitPower (E r R I : ℝ) (h : E = (r + R) * I) :
    E * I = r * I ^ 2 + R * I ^ 2 := by
  rw [h]
  ring
~~~

</details>

*Theorem.* For positive internal resistance, useful power is at most $E^2/(4r)$.
The bound is attained when the resistances match.

*Proof.* After multiplying by $4r$, the difference between the proposed bound and
the actual output becomes $(r-R)^2 I^2$. This square cannot be negative. If $R=r$,
the difference vanishes.

<details>
<summary>Lean 4 · loadBound</summary>

~~~lean
theorem loadBound (E r R I : ℝ) (hr : 0 < r) (h : E = (r + R) * I) :
    R * I ^ 2 ≤ E ^ 2 / (4 * r) ∧ (R = r → R * I ^ 2 = E ^ 2 / (4 * r)) := by
  rw [h]
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 4 * r)).mpr
    nlinarith [sq_nonneg ((r - R) * I)]
  · intro he
    rw [he]
    apply (eq_div_iff (by positivity : 4 * r ≠ 0)).mpr
    ring
~~~

</details>

*Example.* A 12 V source with internal resistance 3 ohms supplies a matched
load. The combined resistance is 6 ohms, so 2 A flows and the load receives 12 W.

<details>
<summary>Lean 4 · matchedTrial</summary>

~~~lean
theorem matchedTrial (I : ℝ) (h : 12 = (3 + 3) * I) :
    I = 2 ∧ 3 * I ^ 2 = 12 := by
  have hi : I = 2 := by linarith
  rw [hi]
  norm_num
~~~

</details>

*Exercise.* Show that at the matched setting the load receives half of source power.

*Hint.* Keep the current as a symbol.

*Solution.* Internal and external heating are equal because the same current runs
through equal resistances. Divide the power balance by two.

<details>
<summary>Lean 4 · matchedShare</summary>

~~~lean
theorem matchedShare (E r I : ℝ) (h : E = (r + r) * I) :
    r * I ^ 2 = E * I / 2 := by
  rw [splitPower _ _ _ _ h]
  ring
~~~

</details>

<a id="ch-10"></a>

## 10. Workshop on the trace of a discharging capacitor

Across a resistor the current is voltage divided by resistance. Outgoing current
reduces stored charge $CV$. Thus $CV'=-V/R$, or $V'=-kV$ with $k=1/(RC)$.
Here time is in seconds. Consider a trial voltage $V(t)=A\exp(-kt)$.

*Scope.* The resistor is ideal and capacitance is fixed. The recorder draws
negligible current. We check a solution and a diagnostic for equally spaced data.
The experiment uses $t\ge 0$ even though the formulas extend to all real times.

<details>
<summary>Lean 4 · discharge</summary>

~~~lean
def discharge (A k t : ℝ) : ℝ := A * Real.exp (-k * t)
~~~

</details>

*Lemma.* The trial starts at the specified voltage.

*Proof.* At time zero the exponent vanishes and the exponential equals one.

<details>
<summary>Lean 4 · dischargeStart</summary>

~~~lean
lemma dischargeStart (A k : ℝ) : discharge A k 0 = A := by
  simp [discharge]
~~~

</details>

*Theorem.* The trial has derivative $-kV$ at every time and satisfies the
discharge equation.

*Proof.* The inner linear function has derivative $-k$. Apply the chain rule
to the exponential, then multiply by the initial voltage. Move the constant
$-k$ to the front.

<details>
<summary>Lean 4 · dischargeLaw</summary>

~~~lean
theorem dischargeLaw (A k t : ℝ) :
    HasDerivAt (discharge A k) (-k * discharge A k t) t := by
  unfold discharge
  convert (((hasDerivAt_id' t).const_mul (-k)).exp.const_mul A) using 1
  ring
~~~

</details>

*Example.* Across two equal intervals the middle voltage squared equals the
product of the endpoint voltages. Indeed $\exp(-2kh)$ is the product of two
copies of $\exp(-kh)$, and both expressions contain $A^2$.

<details>
<summary>Lean 4 · dischargeTrace</summary>

~~~lean
theorem dischargeTrace (A k h : ℝ) :
    discharge A k h ^ 2 = discharge A k 0 * discharge A k (2 * h) := by
  rw [dischargeStart]
  unfold discharge
  rw [show -k * (2 * h) = -k * h + -k * h by ring, Real.exp_add]
  ring
~~~

</details>

*Exercise.* A trace gives exactly 12, 6 and 4 V at times $0,h,2h$. Can the
ideal model account for all three?

*Hint.* Test the product of the outer readings before fitting the rate constant.

*Solution.* The square of 6 is 36, whereas the product of 12 and 4 is 48.
This contradicts the trace identity for every initial value and every rate.

<details>
<summary>Lean 4 · rejectTrace</summary>

~~~lean
theorem rejectTrace (h : ℝ) :
    ¬ ∃ A k : ℝ, discharge A k 0 = 12 ∧ discharge A k h = 6 ∧
      discharge A k (2 * h) = 4 := by
  rintro ⟨A, k, h₀, h₁, h₂⟩
  have ht := dischargeTrace A k h
  rw [h₀, h₁, h₂] at ht
  norm_num at ht
~~~

</details>

<a id="ch-11"></a>

## 11. Curving a beam without changing its speed

Take a perpendicular magnetic field of signed strength $B$ in teslas. With planar
velocity $(u,v)$ the magnetic force on a charge $q$ is $(qBv,-qBu)$. Power is the
sum of the products of force and velocity in corresponding directions.

*Scope.* We use classical motion, a constant mass and no electric force. We
establish the instantaneous energy balance. In the orbit calculation the speed,
charge magnitude and field magnitude are positive.

*Lemma.* Magnetic force delivers zero instantaneous power.

*Proof.* Multiply the horizontal force by $u$ and the vertical force by $v$.
The two resulting products have the same magnitude and opposite signs.

<details>
<summary>Lean 4 · magneticPower</summary>

~~~lean
lemma magneticPower (q B u v : ℝ) :
    q * B * v * u + (-(q * B * u)) * v = 0 := by
  ring
~~~

</details>

*Theorem.* If the components of velocity obey Newton's law with this force,
the time derivative of squared speed is zero.

*Proof.* Differentiate $u^2+v^2$ by the product rule. Multiply by the nonzero
mass. Each mass times a derivative becomes a force component, leaving twice the
power, which vanishes. Divide by the mass.

<details>
<summary>Lean 4 · speedRate</summary>

~~~lean
theorem speedRate (u v : ℝ → ℝ) (t a b m q B : ℝ) (hm : 0 < m)
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t)
    (hx : m * a = q * B * v t) (hy : m * b = -(q * B * u t)) :
    HasDerivAt (fun s => u s * u s + v s * v s) 0 t := by
  have h : a * u t + u t * a + (b * v t + v t * b) = 0 := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination 2 * u t * hx + 2 * v t * hy
  exact h ▸ (hu.fun_mul hu).fun_add (hv.fun_mul hv)
~~~

</details>

*Example.* In a field of 2 T a charge of 3 C moving at $(4,5)$ metres per
second feels a force of $(30,-24)$ newtons. The power contributions are
120 W and −120 W.

<details>
<summary>Lean 4 · sidewaysTrial</summary>

~~~lean
theorem sidewaysTrial :
    (3 : ℝ) * 2 * 5 = 30 ∧ -(3 : ℝ) * 2 * 4 = -24 ∧
      (30 : ℝ) * 4 + (-24) * 5 = 0 := by
  norm_num
~~~

</details>

*Exercise.* A circular beam satisfies the centripetal force balance
$ms^2/r=qBs$. Here $q$ and $B$ denote magnitudes. Reversing the charge
reverses the bending direction, while this equation concerns magnitudes alone.
What is the momentum magnitude?

*Hint.* Multiply by the radius before cancelling speed.

*Solution.* Clear the denominator with the positive radius and cancel one
positive speed factor. Momentum $ms$ equals $qBr$.

<details>
<summary>Lean 4 · beamMomentum</summary>

~~~lean
theorem beamMomentum (m s r q B : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : m * s ^ 2 / r = q * B * s) : m * s = q * B * r := by
  have hc := (div_eq_iff hr.ne').mp h
  apply mul_left_cancel₀ hs.ne'
  linarith
~~~

</details>

<a id="ch-12"></a>

## 12. Inferring the current distribution

Around a long straight conductor take a circular path of radius $r$. By symmetry
the magnetic field is tangent and constant in magnitude along this path.
Ampère's law equates $2\pi r B$ to permeability times enclosed current.
Write the reduced relation $rB=KI$ with one constant $K$ for this medium.

*Scope.* The conductor is long compared to the observation radius, and the
current is steady. Inside a wire with uniform current density, enclosed
current scales as the area of the circular cross section.

*Lemma.* Outside a wire, the products of field and radius measured on two
circles agree.

*Proof.* Both products equal the same constant times the entire current.

<details>
<summary>Lean 4 · outsideWire</summary>

~~~lean
lemma outsideWire (r s B D K I : ℝ) (h : r * B = K * I) (g : s * D = K * I) :
    r * B = s * D := h.trans g.symm
~~~

</details>

*Theorem.* Tripling radius divides the field by three outside the wire and
multiplies it by three inside the uniformly conducting region.

*Proof.* Outside, the enclosed current stays fixed. Inside, it increases by
a factor of nine. In both cases divide by the tripled radius. These two
predictions concern two different pairs of readings.

<details>
<summary>Lean 4 · wireScaling</summary>

~~~lean
theorem wireScaling (r B D F G K I J : ℝ) (hr : 0 < r)
    (h : r * B = K * I) (g : (3 * r) * D = K * I)
    (u : r * F = K * J) (v : (3 * r) * G = K * (9 * J)) :
    D = B / 3 ∧ G = 3 * F := by
  constructor <;> apply mul_left_cancel₀ hr.ne' <;> linarith
~~~

</details>

*Example.* A field of 6 at radius 2 and a field of 2 at radius 6 give the
same product 12, consistent with the exterior model.

<details>
<summary>Lean 4 · wireReadings</summary>

~~~lean
theorem wireReadings : (2 : ℝ) * 6 = 6 * 2 := by norm_num
~~~

</details>

*Exercise.* On two circles the radius doubles and the field drops from 8 to
6 in common units. Find the ratio of enclosed currents as a scaling equation.

*Hint.* Inspect both products of field and radius.

*Solution.* The products are $8r$ and $12r$. Multiply the second by two
and the first by three. Equate them and cancel the positive medium constant.

<details>
<summary>Lean 4 · enclosedCurrent</summary>

~~~lean
theorem enclosedCurrent (r K I J : ℝ) (hK : 0 < K)
    (h : r * 8 = K * I) (g : (2 * r) * 6 = K * J) : 2 * J = 3 * I := by
  apply mul_left_cancel₀ hK.ne'
  linarith
~~~

</details>

<a id="ch-13"></a>

## 13. A generator and the force opposing motion

A moving bar of length $\ell$ closes a rectangular circuit. Coordinate $x$ is
the width. In a uniform perpendicular field the flux is $B\ell x$. The induced
voltage around the positive circuit is minus the rate of change of this flux.
Let $I$ denote the signed current in that same direction.

*Scope.* The bar moves at constant speed, inductance is negligible and the circuit
has resistance $R>0$. Choose positive flux so the magnetic force along the track
is $B\ell I$. An external agent supplies the opposite force.

*Lemma.* For $x=x_0+vt$ the flux has rate $B\ell v$.

*Proof.* The intercept is constant. The derivative of $vt$ is $v$, and the
geometrical factor $B\ell$ multiplies the entire rate.

<details>
<summary>Lean 4 · fluxRate</summary>

~~~lean
lemma fluxRate (B l x v t : ℝ) :
    HasDerivAt (fun s : ℝ => B * l * (x + v * s)) (B * l * v) t := by
  simpa using (((hasDerivAt_id' t).const_mul v).const_add x).const_mul (B * l)
~~~

</details>

*Theorem.* The external mechanical power equals the heating rate of the
resistor. In particular the external power is nonnegative.

*Proof.* Multiply the induced voltage equation $RI=-B\ell v$ by the signed
current. Reorder the right side to group force with speed. The left side is
a positive resistance times a square.

<details>
<summary>Lean 4 · generatorPower</summary>

~~~lean
theorem generatorPower (B l v R I : ℝ) (hR : 0 < R) (h : R * I = -(B * l * v)) :
    -(B * l * I) * v = R * I ^ 2 ∧ 0 ≤ -(B * l * I) * v := by
  have hg : -(B * l * I) * v = R * I ^ 2 := by linear_combination -I * h
  rw [hg]
  exact ⟨rfl, by positivity⟩
~~~

</details>

*Example.* For field 2, length 1, speed 3 and resistance 6 in SI units the
voltage is −6 V. The resulting current is −1 A and heating is 6 W.

<details>
<summary>Lean 4 · barTrial</summary>

~~~lean
theorem barTrial (I : ℝ) (h : 6 * I = -(2 * 1 * 3)) :
    I = -1 ∧ 6 * I ^ 2 = 6 := by
  have hi : I = -1 := by linarith
  rw [hi]
  norm_num
~~~

</details>

*Exercise.* Double the speed while keeping all other conditions fixed. Determine
the new heating rate relative to the previous rate.

*Hint.* Use the loop equation to compare the two currents first.

*Solution.* The induced voltage doubles. Cancelling resistance shows that the
current doubles too. Squaring yields four times the heating rate.

<details>
<summary>Lean 4 · doubleSpeed</summary>

~~~lean
theorem doubleSpeed (R B l v I J : ℝ) (hR : 0 < R)
    (h : R * I = -(B * l * v)) (g : R * J = -(B * l * (2 * v))) :
    R * J ^ 2 = 4 * (R * I ^ 2) := by
  have hj : J = 2 * I := by
    apply mul_left_cancel₀ hR.ne'
    linarith
  rw [hj]
  ring
~~~

</details>

<a id="ch-14"></a>

## 14. Where the energy in a coil goes

Inductance $L$ in henries relates the voltage across a coil to current rate
by $V=L I'$. A capacitor of capacitance $C$ and charge $q$ has voltage $q/C$.
Take current positive as charge increases, so $q'=I$. A source-free loop with a
resistor then has $LI'+RI+q/C=0$. Stored energy is the sum of the magnetic and
electric terms, $LI^2/2+q^2/(2C)$.

*Scope.* This is a lumped circuit model with constant component values. We use
positive capacitance and inductance. The resistor can be omitted by taking $R=0$.

*Lemma.* The derivative of a constant times a squared signal is twice the
constant times signal times signal rate.

*Proof.* Apply the product rule to two identical copies of the signal. Their
two contributions coincide. Multiply by the constant.

<details>
<summary>Lean 4 · squareRate</summary>

~~~lean
lemma squareRate (f : ℝ → ℝ) (k t d : ℝ) (h : HasDerivAt f d t) :
    HasDerivAt (fun s => k * (f s * f s)) (2 * k * f t * d) t := by
  convert (h.fun_mul h).const_mul k using 1
  ring
~~~

</details>

*Theorem.* The instantaneous rate of change of stored energy is $-RI^2$.

*Proof.* Apply the square rule separately with coefficients $L/2$ and $1/(2C)$.
Replace charge rate by current. The result is current times $LI'+q/C$.
The loop law makes this factor equal to $-RI$.

<details>
<summary>Lean 4 · loopEnergy</summary>

~~~lean
theorem loopEnergy (q I : ℝ → ℝ) (t d L C R : ℝ) (hC : 0 < C)
    (hq : HasDerivAt q (I t) t) (hi : HasDerivAt I d t)
    (h : L * d + R * I t + q t / C = 0) :
    HasDerivAt (fun s => L / 2 * (I s * I s) + 1 / (2 * C) * (q s * q s))
      (-(R * I t ^ 2)) t := by
  have h₁ := squareRate _ (L / 2) _ _ hi
  have h₂ := squareRate _ (1 / (2 * C)) _ _ hq
  convert h₁.fun_add h₂ using 1
  field_simp at h ⊢
  linear_combination -(I t) * h
~~~

</details>

*Example.* For a 4 H coil at 3 A and a 2 F capacitor with 4 C of charge,
the stored energies are 18 and 4 joules. The total is 22 joules.

<details>
<summary>Lean 4 · coilTrial</summary>

~~~lean
theorem coilTrial : (4 : ℝ) * 3 ^ 2 / 2 + 4 ^ 2 / (2 * 2) = 22 := by
  norm_num
~~~

</details>

*Exercise.* Suppose the resistance is strictly positive. Characterize the
instants at which the energy rate vanishes.

*Hint.* Use the zero-product property on the heating rate.

*Solution.* A product of positive resistance and squared current vanishes
exactly when the squared current does. A real square vanishes exactly at zero.

<details>
<summary>Lean 4 · stationaryEnergy</summary>

~~~lean
theorem stationaryEnergy (R I : ℝ) (hR : 0 < R) : -(R * I ^ 2) = 0 ↔ I = 0 := by
  simp [hR.ne']
~~~

</details>

<a id="ch-15"></a>

## 15. Resonance under a sinusoidal drive

At angular frequency $\omega$ radians per second, inductive and capacitive
reactances are $X=\omega L$ and $Y=1/(\omega C)$ ohms. A sinusoidal source
with root mean square voltage $U$ drives current of root mean square magnitude
$I$. A root mean square value is the square root of the average squared signal
over one cycle. The resistive voltage is in phase with the current. The net
reactive voltage is in quadrature, a quarter cycle away. Draw the two voltages
as perpendicular arrows with signed components $IR$ and $I(X-Y)$. By the
Pythagorean theorem their resultant satisfies $U^2=I^2(R^2+(X-Y)^2)$.
Average heat production is $RI^2$.

*Scope.* The steady state has been reached in a linear series circuit. Angular
frequency and component values are positive. We hold the source voltage fixed.

*Lemma.* Resonance, defined as cancellation of reactances, occurs precisely
when $\omega^2LC=1$.

*Proof.* Multiply by the positive denominator $\omega C$ and combine the
two frequency factors.

<details>
<summary>Lean 4 · resonance</summary>

~~~lean
lemma resonance (w L C : ℝ) (hw : 0 < w) (hC : 0 < C) :
    w * L = 1 / (w * C) ↔ w ^ 2 * L * C = 1 := by
  rw [eq_div_iff (by positivity : w * C ≠ 0)]
  ring_nf
~~~

</details>

*Theorem.* Power cannot exceed $U^2/R$, and at resonance it attains that bound.

*Proof.* The extra term $I^2(X-Y)^2$ in squared source voltage is nonnegative,
and vanishes at resonance. Drop it and divide by the positive resistance.

<details>
<summary>Lean 4 · acBound</summary>

~~~lean
theorem acBound (U I R X Y : ℝ) (hr : 0 < R)
    (h : U ^ 2 = I ^ 2 * (R ^ 2 + (X - Y) ^ 2)) :
    R * I ^ 2 ≤ U ^ 2 / R ∧ (X = Y → R * I ^ 2 = U ^ 2 / R) := by
  constructor
  · apply (le_div_iff₀ hr).mpr
    nlinarith [sq_nonneg (I * (X - Y))]
  · intro he
    rw [he] at h
    apply (eq_div_iff hr.ne').mpr
    linarith
~~~

</details>

*Example.* For $L=1/2$ H and $C=1/8$ F, angular frequency 4 makes both
reactances 2 ohms.

<details>
<summary>Lean 4 · tuningTrial</summary>

~~~lean
theorem tuningTrial : (4 : ℝ) * (1 / 2) = 2 ∧ (1 : ℝ) / (4 * (1 / 8)) = 2 := by
  norm_num
~~~

</details>

*Exercise.* Quadruple capacitance. Find a new frequency that restores resonance.

*Hint.* In the resonance condition, frequency enters as a square.

*Solution.* Half the original frequency gives a quarter of the squared
frequency. This cancels the factor of four in the new capacitance.

<details>
<summary>Lean 4 · retune</summary>

~~~lean
theorem retune (w L C : ℝ) (h : w ^ 2 * L * C = 1) :
    (w / 2) ^ 2 * L * (4 * C) = 1 := by
  linarith
~~~

</details>

<a id="ch-16"></a>

## 16. Workshop on radiation pressure

In a plane electromagnetic wave travelling in vacuum, the electric and magnetic
field magnitudes satisfy $E=cB$. The speed obeys $\epsilon\mu c^2=1$, where
$\epsilon$ is permittivity and $\mu$ permeability. The energy densities are
$\epsilon E^2/2$ and $B^2/(2\mu)$. A beam of intensity $S$ carries $S$ joules
through a square metre perpendicular to its path per second. For travelling
radiation the forward momentum per unit energy is $1/c$.

*Scope.* Use a uniform beam at normal incidence. An ideal surface reflects a
fraction $f$ of the energy straight back and absorbs the rest, with no transmission.
Re-emission is outside this model.

*Lemma.* The two field contributions to energy density are equal.

*Proof.* Substitute $cB$ for $E$ and clear the permeability denominator.
The coefficient of $B^2$ is then the product $\epsilon\mu c^2$, equal to one.

<details>
<summary>Lean 4 · fieldPartition</summary>

~~~lean
lemma fieldPartition (e m c E B : ℝ) (hm : 0 < m) (hc : e * m * c ^ 2 = 1)
    (h : E = c * B) : e * E ^ 2 / 2 = B ^ 2 / (2 * m) := by
  rw [h]
  apply (eq_div_iff (by positivity : 2 * m ≠ 0)).mpr
  linear_combination B ^ 2 * hc
~~~

</details>

*Theorem.* Pressure lies between $S/c$ and $2S/c$.

*Proof.* Incoming momentum per area per time is $S/c$. The outgoing momentum
is $-fS/c$ because its direction is reversed. Subtracting gives $(1+f)S/c$.
The reflected contribution is between zero and the incoming contribution.

<details>
<summary>Lean 4 · pressureInterval</summary>

~~~lean
theorem pressureInterval (S c f P : ℝ) (hs : 0 ≤ S) (hc : 0 < c)
    (hf : 0 ≤ f) (hg : f ≤ 1) (h : P = S / c - (-(f * S) / c)) :
    S / c ≤ P ∧ P ≤ 2 * S / c := by
  rw [h, neg_div, sub_neg_eq_add, ← add_div]
  constructor <;> apply (div_le_div_iff_of_pos_right hc).mpr <;> nlinarith
~~~

</details>

*Example.* A perfectly reflecting surface at $S=900$ watts per square metre
with the rounded speed $c=300000000$ metres per second receives a pressure of
six millionths of a pascal. Both momentum contributions are equal.

<details>
<summary>Lean 4 · reflectionTrial</summary>

~~~lean
theorem reflectionTrial :
    (900 : ℝ) / 300000000 - (-(1 * 900) / 300000000) = 6 / 1000000 := by
  norm_num
~~~

</details>

*Exercise.* A detector reports pressure $P=3S/(2c)$ with nonzero intensity.
Find the reflected fraction.

*Hint.* Express the measured pressure and the momentum balance with the same
denominator.

*Solution.* Multiply through by $2c$. The balance gives $2S+2fS=3S$.
Cancel the positive intensity to obtain $2f=1$. The result is consistent with
the assumed interval for a reflection fraction.

<details>
<summary>Lean 4 · inferReflection</summary>

~~~lean
theorem inferReflection (S c f : ℝ) (hs : 0 < S) (hc : 0 < c)
    (h : 3 * S / (2 * c) = S / c - (-(f * S) / c)) : f = 1 / 2 := by
  field_simp at h
  linarith

~~~

</details>
