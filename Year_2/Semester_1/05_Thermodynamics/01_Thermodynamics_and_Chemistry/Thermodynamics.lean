import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Thermodynamics

/-!
# Thermodynamics and chemical change

A gas in a cylinder can lift a weight, stir a fluid or drive a chemical separation.
How much of its energy is available for each task? Begin by drawing a boundary.
A piston inside the boundary stores mechanical energy. A piston outside the
boundary receives work. The choice changes the ledger even when the experiment
stays the same.

**Reading routes.** For engines, read 1–5, then 7 and 8. For phase diagrams,
read 1–3, 5 and 8–10, then 14. For cells, read 1–5, 9 and 11–13, then 15.
In each exercise try the hint with the solution covered. All logarithms are
natural and every logarithm of a physical ratio has a dimensionless argument.
Temperatures are absolute. Work delivered by the system is positive.

**Mathematical toolkit.** The scalar field is the real numbers. For a positive
denominator, multiplying an inequality by it preserves order. We use ln as the
inverse of exp on positive numbers. Its derivative is 1/x, and the chain rule
multiplies derivatives under composition. In Lean, HasDerivAt f a x says that
the derivative of f at x equals a. A letter Δ denotes final value minus initial
value. Empirical constitutive laws enter as hypotheses or model definitions.
-/

/-!
## 1. Measuring a state

**Scope.** Compare homogeneous samples at fixed composition. A reading is a
number times a unit. Extensive quantities scale with the amount collected.
Temperature and density are intensive. A useful first test of a formula is
whether it survives a change of scale.

**Lemma.** If one old unit contains k new units, the number x in the old unit
and the number kx in the new unit describe the same quantity.

**Proof.** Substitute k times the new unit for the old one. Associativity
moves the conversion factor next to the reading, where it multiplies x.
-/
theorem convertReading (x u v k : ℝ) (h : u = k * v) : x * u = (k * x) * v := by
  rw [h]
  ring

/-!
**Theorem.** Rescaling a sample's mass and volume by the same positive
factor preserves its density.

**Proof.** Form the quotient of the new mass by the new volume.
Both factors in the denominator are nonzero. Cancelling the common scale
leaves the original quotient.
-/
theorem densityScale (m V k : ℝ) (hV : 0 < V) (hk : 0 < k) :
    k * m / (k * V) = m / V := by
  field_simp

/-!
**Example.** A 45 g sample occupies 18 cubic centimetres. Find its density
in kilograms per cubic metre.

**Solution.** Divide the mass by 1000 and the volume by one million.
The quotient is 2.5 times a thousand, giving 2500.
-/
theorem sampleDensity : (45 / 1000 : ℝ) / (18 / 1000000) = 2500 := by
  norm_num

/-!
**Exercise.** Combine equal volumes of materials of densities a and b.
Assume volumes add. Find the mixture density.

**Hint.** Work with a common volume V before inserting numbers.

**Solution.** Mass conservation gives aV + bV. The final volume is 2V.
Factoring V upstairs and cancelling it gives the arithmetic mean.
-/
theorem equalVolumes (a b V : ℝ) (h : 0 < V) :
    (a * V + b * V) / (V + V) = (a + b) / 2 := by
  rw [← two_mul]
  field_simp


/-!
## 2. What the pressure gauge can tell us

**Scope.** A simple gas has pressure p, volume V, amount n and temperature T.
Use pV = nRT as the ideal model. R is a positive molar gas constant.
To model the leading deviation write pV/(nRT) = 1 + Bρ, where ρ is molar
density and the second virial coefficient B is held fixed at a given T.

**Lemma.** Positive amount, gas constant, temperature and volume force
the ideal pressure to be positive.

**Proof.** The right side of the equation of state is a product of positive
numbers. If p were nonpositive then the left side would be nonpositive.
-/
theorem positivePressure (p V n R T : ℝ) (hV : 0 < V) (hn : 0 < n)
    (hR : 0 < R) (hT : 0 < T) (gas : p * V = n * R * T) : 0 < p := by
  by_contra! h
  have hp : 0 < n * R * T := by positivity
  linarith [mul_nonpos_of_nonpos_of_nonneg h hV.le]

/-!
**Theorem.** Compressing a fixed amount of ideal gas at constant temperature
from volume V to v with 0 < v < V raises pressure if the initial pressure p
is positive.

**Proof.** At unchanged pressure the smaller volume would give pv < pV.
The new pressure q must restore the old product. Divide pv < qv by v.
-/
theorem compression (p q V v : ℝ) (hp : 0 < p) (hv : 0 < v)
    (h : v < V) (gas : q * v = p * V) : p < q := by
  apply lt_of_mul_lt_mul_right _ hv.le
  rw [gas]
  exact mul_lt_mul_of_pos_left h hp

/-!
**Example.** A piston triples a volume at fixed n and T. Starting at
120 kPa, where does the pressure finish?

**Solution.** In units of the initial volume the product rule reads
3q = 120. Dividing by three gives 40 kPa.
-/
theorem expansionReading (q : ℝ) (h : q * 3 = 120) : q = 40 := by
  linarith

/-!
**Exercise.** Recover the virial coefficient from two distinct densities
a and b with compressibility factors x and y in the linear model.

**Hint.** Subtract the readings to remove the intercept.

**Solution.** The difference y − x equals B(b − a). Distinct densities
make the slope identifiable. Dividing gives the requested value.
-/
theorem virialSlope (a b x y B : ℝ) (hab : b ≠ a)
    (hx : x = 1 + B * a) (hy : y = 1 + B * b) : (y - x) / (b - a) = B := by
  apply (div_eq_iff (sub_ne_zero.mpr hab)).2
  rw [hx, hy]
  ring

/-!
## 3. The first law and path dependence

**Scope.** A closed system exchanges heat Q and delivers work W.
Assume the first law ΔU = Q − W with no changes of bulk kinetic or
gravitational energy. Expansion against a constant external pressure p
delivers p times the increase of volume. Internal energy U belongs to a
state. Heat and work are signed transfers along a path.

**Lemma.** Two successive steps obey one balance with their heats and
works added.

**Proof.** Add the two energy changes. The intermediate energy cancels.
Regroup the remaining terms by transfer type.
-/
theorem joinSteps (a b c q r w v : ℝ) (h : b - a = q - w)
    (k : c - b = r - v) : c - a = (q + r) - (w + v) := by
  linarith

/-!
**Theorem.** For two paths with common endpoints the excess heat on
the first path equals its excess delivered work.

**Proof.** Both heat-minus-work expressions equal the same change in U.
Subtract the second equation from the first and collect the works.
-/
theorem pathDifference (d q r w v : ℝ) (a : d = q - w) (b : d = r - v) :
    q - r = w - v := by
  linarith

/-!
**Example.** A gas absorbs 900 J while expanding from 2 to 5 litres
against 100 kPa. Find its change of internal energy.

**Solution.** Each kPa litre is a joule. Multiplying the volume gain by
100 gives 300 J of work. Subtraction leaves 600 J.
-/
theorem pistonBalance : (900 : ℝ) - 100 * (5 - 2) = 600 := by
  norm_num

/-!
**Workshop.** Expand from a to b against p, then return against r.
Derive the net heat over a cycle if these are its only work terms.

**Hint.** The complete cycle has identical initial and final energies.

**Solution.** Combine the two balances. Zero total change makes the sum
of the heats equal to p(b − a) + r(a − b). Reversing the second
displacement exposes a signed rectangle in the pressure–volume plane.
-/
theorem rectangleHeat (x y a b p r q s : ℝ) (h : y - x = q - p * (b - a))
    (k : x - y = s - r * (a - b)) : q + s = (p - r) * (b - a) := by
  have t := joinSteps x y x q s (p * (b - a)) (r * (a - b)) h k
  linarith

/-!
## 4. Entropy and the ceiling on work

**Scope.** A cyclic engine takes heat Q from a hot reservoir at H and
rejects heat q into a cold one at C. The reservoirs stay at 0 < C < H.
The second law requires nonnegative total entropy production
σ = q/C − Q/H. The first law gives work Q − q. Efficiency is work
divided by heat input. The reversible case has σ = 0.
-/

noncomputable def production (Q q H C : ℝ) := q / C - Q / H
noncomputable def efficiency (Q q : ℝ) := (Q - q) / Q

/-!
**Lemma.** The shortfall from the reversible efficiency 1 − C/H
is Cσ/Q for positive temperatures and input.

**Proof.** Subtract the actual efficiency from the proposed ceiling.
The ones cancel, leaving q/Q − C/H. Factor C/Q from this difference.
The remaining factor is exactly the entropy production.
-/
theorem engineGap (Q q H C : ℝ) (hQ : 0 < Q) (hH : 0 < H) (hC : 0 < C) :
    1 - C / H - efficiency Q q = C * production Q q H C / Q := by
  unfold production efficiency
  field_simp
  ring

/-!
**Theorem.** Under the second law the efficiency is at most 1 − C/H.
The algebraic bound also holds if H and C are any positive temperatures.

**Proof.** The gap formula expresses the difference as a nonnegative
number multiplied by a positive temperature and divided by a positive
heat input. A nonnegative difference proves the inequality.
-/
theorem carnotBound (Q q H C : ℝ) (hQ : 0 < Q) (hH : 0 < H) (hC : 0 < C)
    (law : 0 ≤ production Q q H C) : efficiency Q q ≤ 1 - C / H := by
  apply sub_nonneg.mp
  rw [engineGap Q q H C hQ hH hC]
  exact div_nonneg (mul_nonneg hC.le law) hQ.le

/-!
**Example.** An engine receives 1200 J at 600 K and rejects 750 J at
300 K. Compute its efficiency and entropy production in J/K.

**Solution.** Output is 450 J, giving 3/8 efficiency. The cold reservoir
gains 5/2 J/K and the hot one loses 2 J/K. The difference is 1/2 J/K.
-/
theorem engineData :
    efficiency 1200 750 = 3 / 8 ∧ production 1200 750 600 300 = 1 / 2 := by
  norm_num [efficiency, production]

/-!
**Exercise.** Can a cycle with strictly positive entropy production
attain the ceiling?

**Hint.** Replace nonnegativity by positivity in the gap argument.

**Solution.** With C and Q positive, Cσ/Q is strictly positive. The
actual efficiency is therefore strictly smaller than the ceiling.
-/
theorem strictLoss (Q q H C : ℝ) (hQ : 0 < Q) (hH : 0 < H) (hC : 0 < C)
    (loss : 0 < production Q q H C) : efficiency Q q < 1 - C / H := by
  apply sub_pos.mp
  rw [engineGap Q q H C hQ hH hC]
  exact div_pos (mul_pos hC loss) hQ

/-!
## 5. Potentials and the cost of holding pressure fixed

**Scope.** For a uniform state define enthalpy H = U + pV, Helmholtz
energy A = U − TS and Gibbs energy G = H − TS. Entropy S measures the
reversible heat requirement per unit temperature for an infinitesimal
change. Keep the environment at fixed T and p when comparing Gibbs energies.
-/
noncomputable def enthalpy (u p v : ℝ) := u + p * v
noncomputable def helmholtz (u t s : ℝ) := u - t * s
noncomputable def gibbs (u p v t s : ℝ) := enthalpy u p v - t * s

/-!
**Lemma.** Adding the pressure–volume term to A gives G.

**Proof.** Expand the two potentials. Both contain U once and subtract
TS once. Only the pV term remains after subtraction.
-/
theorem potentialSquare (u p v t s : ℝ) :
    gibbs u p v t s = helmholtz u t s + p * v := by
  unfold gibbs helmholtz enthalpy
  ring

/-!
**Theorem.** At fixed pressure the heat supplied to a closed system
performing only expansion work is its increase in enthalpy.

**Proof.** Subtract the endpoint enthalpies to obtain ΔU + pΔV.
The first law gives ΔU = Q − pΔV. The work terms cancel exactly.
-/
theorem fixedPressure (a b p v w q : ℝ) (law : b - a = q - p * (w - v)) :
    enthalpy b p w - enthalpy a p v = q := by
  unfold enthalpy
  linarith

/-!
**Example.** A process increases enthalpy by 500 J and entropy by
2 J/K at 300 K. Find the Gibbs energy change.

**Solution.** The entropy term is 600 J. Subtracting this from 500 J
gives a decrease of 100 J.
-/
theorem gibbsReading : (500 : ℝ) - 300 * 2 = -100 := by norm_num

/-!
**Exercise.** At fixed T and p a system gains entropy s and absorbs heat q
from a reservoir. With expansion work only, show that nonnegative total
entropy production implies a nonpositive Gibbs energy change.

**Hint.** Add the reservoir term −q/T to s.

**Solution.** The entropy inequality gives q/T ≤ s. Multiply through by
T > 0. The preceding theorem replaces the enthalpy change by q, and
subtracting Ts gives the asserted sign.
-/
theorem gibbsCriterion (a b p v w t s q : ℝ) (ht : 0 < t)
    (law : b - a = q - p * (w - v)) (entropy : 0 ≤ s - q / t) :
    enthalpy b p w - enthalpy a p v - t * s ≤ 0 := by
  rw [fixedPressure a b p v w q law]
  linarith [(div_le_iff₀ ht).mp (sub_nonneg.mp entropy)]

/-!
## 6. Cooling toward absolute zero

**Scope.** For a perfect crystal with a unique ground state, adopt S(0) = 0.
In a low-temperature model let heat capacity be C(T) = aT³. The relation
S′ = C/T is used only for T > 0. The model is local and excludes a residual
entropy from disorder.

**Lemma.** In this range C/T reduces to aT².

**Proof.** Factor one T out of T³. Positivity allows cancellation.
-/
theorem cubicRatio (a t : ℝ) (ht : 0 < t) : a * t ^ 3 / t = a * t ^ 2 := by
  field_simp

/-!
**Theorem.** The entropy curve S(T) = (a/3)T³ has derivative C(T)/T
for every positive T.

**Proof.** The power rule gives 3T². Multiply by a/3 and invoke the
preceding cancellation to identify the required derivative.
-/
theorem entropyDerivative (a t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => a / 3 * x ^ 3) (a * t ^ 3 / t) t := by
  rw [cubicRatio a t ht]
  convert ((hasDerivAt_pow 3 t).const_mul (a / 3)) using 1
  norm_num
  ring

/-!
**Example.** Check the zero-temperature boundary condition for any a.

**Solution.** The third power of zero vanishes. The entropy formula has
no division by T, so it assigns zero at the endpoint directly.
-/
theorem crystalOrigin (a : ℝ) : a / 3 * (0 : ℝ) ^ 3 = 0 := by simp

/-!
**Exercise.** What fraction of the model entropy remains after halving T?

**Hint.** Apply the exponent to the factor 1/2 as well.

**Solution.** Three factors of one half give one eighth. This equality
also holds at zero without forming a ratio of entropies.
-/
theorem cooling (a t : ℝ) : a / 3 * (t / 2) ^ 3 = (a / 3 * t ^ 3) / 8 := by
  ring

/-!
## 7. Reversible expansion and response functions

**Scope.** Along an isotherm for an ideal gas, p(V) = k/V with k = nRT.
The work delivered in a reversible expansion is the integral of p dV.
To evaluate it, find a primitive and subtract endpoint values. We use
positive volumes in a common unit.

**Lemma.** For positive V the function k ln V has derivative k/V.

**Proof.** The derivative of ln V is the inverse of V. Scalar multiplication
preserves differentiability and scales that derivative by k.
-/
theorem pressurePrimitive (k V : ℝ) (h : 0 < V) :
    HasDerivAt (fun x => k * Real.log x) (k / V) V := by
  simpa [div_eq_mul_inv] using (Real.hasDerivAt_log h.ne').const_mul k

/-!
**Theorem.** The primitive difference between volumes a and b equals
k ln(b/a). The ratio expression makes the cancellation of units explicit.

**Proof.** Apply the quotient identity for logarithms to the positive
volumes. Distribute k over the difference of the logarithms.
-/
theorem reversibleWork (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    k * Real.log b - k * Real.log a = k * Real.log (b / a) := by
  rw [Real.log_div hb.ne' ha.ne']
  ring

/-!
**Example.** Expand first by a factor two and then by a factor three.
Determine the total work.

**Solution.** At fixed k the total is k times the sum of the two logarithms.
Their arguments multiply to six. The same work would result in one step.
-/
theorem twoStages (k : ℝ) :
    k * Real.log 2 + k * Real.log 3 = k * Real.log 6 := by
  rw [← mul_add, ← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num

/-!
**Workshop.** Expand by a factor r > 1. Compare the reversible work
k ln r with the work against the constant final pressure, k(1 − 1/r).

**Hint.** Apply ln x < x − 1 at x = 1/r.

**Solution.** The reciprocal is positive and strictly below one. Its
logarithm is −ln r. Reversing signs gives ln r > 1 − 1/r. Multiplication
by k > 0 preserves the comparison.
-/
theorem expansionAdvantage (k r : ℝ) (hk : 0 < k) (hr : 1 < r) :
    k * (1 - 1 / r) < k * Real.log r := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hr))
    (ne_of_lt (inv_lt_one_of_one_lt₀ hr))
  rw [Real.log_inv] at h
  apply mul_lt_mul_of_pos_left _ hk
  rw [one_div]
  linarith

/-!
## 8. Two phases on a coexistence curve

**Scope.** The chemical potential μ of a pure phase is its molar Gibbs
energy. At coexistence the two potentials agree. Along the common curve
assume dμ = −s dT + v dp per mole, with molar entropy s and volume v.
Use m for dp/dT where temperature is a valid coordinate.

**Lemma.** At a transition temperature T, equal molar Gibbs energies
imply a latent enthalpy difference T times the entropy difference.

**Proof.** Write μ = h − Ts for both phases. Move the two enthalpies
to one side of the equality and factor T from the other.
-/
theorem latentHeat (a b s t T : ℝ) (eq : a - T * s = b - T * t) :
    b - a = T * (t - s) := by linarith

/-!
**Theorem.** If the volume jump is nonzero, equality of potential
derivatives along coexistence gives the Clapeyron slope Δh/(TΔv).

**Proof.** Equal derivatives give m(v₂ − v₁) = s₂ − s₁. Multiplying by T
turns the right side into latent heat by the lemma. Divide by the
nonzero product T(v₂ − v₁).
-/
theorem clapeyron (a b s t T v w m : ℝ) (ht : 0 < T) (hv : w ≠ v)
    (eq : a - T * s = b - T * t) (tangent : -s + v * m = -t + w * m) :
    m = (b - a) / (T * (w - v)) := by
  apply (eq_div_iff (mul_ne_zero ht.ne' (sub_ne_zero.mpr hv))).2
  rw [latentHeat a b s t T eq]
  linear_combination -T * tangent

/-!
**Example.** A transition absorbs 6000 J/mol at 300 K while gaining
0.002 cubic metres per mole. Find the slope in pascals per kelvin.

**Solution.** The denominator is 300 times 0.002, or 0.6. Dividing the
latent enthalpy by this gives 10000 Pa/K.
-/
theorem transitionSlope : (6000 : ℝ) / (300 * (2 / 1000)) = 10000 := by norm_num

/-!
**Exercise.** What happens to the slope for an endothermic transition
that contracts the sample?

**Hint.** Locate the only negative factor.

**Solution.** A positive temperature times a negative volume jump is
negative. The positive latent enthalpy divided by this product is negative.
-/
theorem contractionSlope (L T d : ℝ) (hl : 0 < L) (ht : 0 < T) (hd : d < 0) :
    L / (T * d) < 0 :=
  div_neg_of_pos_of_neg hl (mul_neg_of_pos_of_neg ht hd)

/-!
## 9. Mixing and partial quantities

**Scope.** A binary mixture contains amounts a and b. Mole fractions are
amounts divided by their sum. In an ideal mixture the entropy of mixing
per mole divided by R is −x ln x − (1 − x) ln(1 − x), for 0 < x < 1.
The formula concerns distinguishable species.
-/
noncomputable def mixing (x : ℝ) :=
  -(x * Real.log x) - (1 - x) * Real.log (1 - x)

/-!
**Lemma.** For positive total amount the two mole fractions sum to one.

**Proof.** The denominators agree. Combine numerators and divide the
nonzero total by itself.
-/
theorem moleFractions (a b : ℝ) (h : 0 < a + b) :
    a / (a+b) + b / (a+b) = 1 := by
  rw [← add_div, div_self h.ne']

/-!
**Theorem.** Every interior composition gives strictly positive entropy
of mixing in the ideal model.

**Proof.** Both fractions lie between zero and one, so both logarithms are
negative. Multiplying by the respective positive fractions preserves the signs.
Taking the negative of their sum gives strict positivity.
-/
theorem mixingPositive (x : ℝ) (h : 0 < x) (k : x < 1) : 0 < mixing x := by
  have a := sub_pos.mpr k
  have b : 1 - x < 1 := by linarith
  unfold mixing
  linarith [mul_neg_of_pos_of_neg h (Real.log_neg h k),
    mul_neg_of_pos_of_neg a (Real.log_neg a b)]

/-!
**Example.** Evaluate the entropy in units of R for equal amounts.

**Solution.** Each fraction is one half, so the two contributions add
to −ln(1/2). The reciprocal identity gives ln 2.
-/
theorem equimolar : mixing (1/2) = Real.log 2 := by
  unfold mixing
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, one_div, Real.log_inv]
  ring

/-!
**Workshop.** Prove that no binary composition in the interior gives a
larger value than the equal mixture.

**Hint.** Compare each fraction u to 1/2 using ln((1/2)/u) ≤ (1/2)/u − 1.

**Solution.** Multiply this inequality by u. The resulting term
u(−ln 2 − ln u) is bounded by 1/2 − u. Add the estimates for x and 1 − x.
The two right sides sum to zero. The left side is mixing(x) − ln 2.
Use the example to identify the maximum.
-/
theorem mixingMaximum (x : ℝ) (h : 0 < x) (k : x < 1) :
    mixing x ≤ mixing (1/2) := by
  have step (u : ℝ) (hu : 0 < u) :
      u * (-Real.log 2 - Real.log u) ≤ 1/2 - u := by
    have t := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < (1/2:ℝ) / u by positivity)) hu.le
    rw [Real.log_div (by norm_num) hu.ne', one_div, Real.log_inv, mul_sub u (_ / u),
      mul_div_cancel₀ _ hu.ne', mul_one] at t
    simpa only [one_div] using t
  rw [equimolar]
  unfold mixing
  linarith [step x h, step (1-x) (sub_pos.mpr k)]

/-!
## 10. From phase compositions to phase amounts

**Scope.** A horizontal tie line at fixed temperature and pressure joins
phases with mole fractions a and b of one component, a < b. Its overall
fraction is z. Use f for the fraction of total moles in the second phase.
Ignoring interfaces gives z = (1 − f)a + fb.

**Lemma.** The distance from the first endpoint equals f times the
length of the tie line.

**Proof.** Expand the balance. Subtracting a leaves fb − fa.
-/
theorem tieDistance (a b f z : ℝ) (h : z = (1-f)*a + f*b) :
    z - a = f * (b - a) := by rw [h]; ring

/-!
**Theorem.** The measured overall composition uniquely determines the
phase fraction by the lever rule f = (z − a)/(b − a).

**Proof.** The endpoints are distinct, so their difference is nonzero.
Divide the previous distance equation by that difference.
-/
theorem lever (a b f z : ℝ) (hab : a < b) (h : z = (1-f)*a + f*b) :
    f = (z - a) / (b - a) :=
  (eq_div_iff (sub_pos.mpr hab).ne').mpr (tieDistance a b f z h).symm

/-!
**Example.** The endpoint percentages are 20 and 80. The overall
percentage is 35. How much material lies in the richer phase?

**Solution.** The endpoint distance is 60 percentage points. The sample
lies 15 points from the lean endpoint, hence the rich fraction is 1/4.
-/
theorem phaseSample : ((35:ℝ) - 20) / (80 - 20) = 1/4 := by norm_num

/-!
**Exercise.** Show that every point of the closed tie line yields a
physically admissible fraction.

**Hint.** Keep both endpoints in the inequality.

**Solution.** The numerator is nonnegative and no larger than the
positive denominator. Divide by that denominator to obtain both bounds.
-/
theorem admissible (a b z : ℝ) (h : a < b) (l : a ≤ z) (r : z ≤ b) :
    0 ≤ (z-a)/(b-a) ∧ (z-a)/(b-a) ≤ 1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr l) (sub_pos.mpr h).le,
    (div_le_one (sub_pos.mpr h)).mpr (by linarith)⟩

/-!
## 11. Charged solutions

**Scope.** Concentrations c and d of ions with signed charge numbers z and w
give ionic strength I = (cz² + dw²)/2. Bulk electroneutrality instead
requires cz + dw = 0. The two sums answer different experimental questions.
-/
noncomputable def ionic (c d z w : ℝ) := (c*z^2 + d*w^2)/2

/-!
**Lemma.** Ionic strength is nonnegative for nonnegative concentrations.

**Proof.** Squaring removes the signs of the charge numbers. Each product
is nonnegative. Addition and division by two preserve nonnegativity.
-/
theorem ionicNonnegative (c d z w : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ ionic c d z w := by unfold ionic; positivity

/-!
**Theorem.** With charge numbers +2 and −1, neutrality forces d = 2c
and the resulting ionic strength is 3c.

**Proof.** The charge equation reduces to 2c − d = 0. Thus the weighted
sum of squares is 4c + 2c. Halving it gives 3c.
-/
theorem divalent (c d : ℝ) (h : c*2 + d*(-1) = 0) :
    d = 2*c ∧ ionic c d 2 (-1) = 3*c := by
  have hd : d = 2*c := by linarith
  refine ⟨hd, ?_⟩
  rw [hd]
  unfold ionic
  ring

/-!
**Example.** Evaluate the ionic strength for concentrations 0.04 and
0.08 mol/L at these valences.

**Solution.** The first concentration contributes 0.16 to the numerator,
the second 0.08. Half the sum is 0.12 mol/L.
-/
theorem saline : ionic (4/100) (8/100) 2 (-1) = 12/100 := by norm_num [ionic]

/-!
**Exercise.** If both concentrations are diluted by the same factor,
what is the effect on ionic strength?

**Hint.** Hold charge numbers fixed.

**Solution.** The common factor occurs once in each term of the numerator.
Distributivity takes it outside the quotient.
-/
theorem dilution (k c d z w : ℝ) : ionic (k*c) (k*d) z w = k * ionic c d z w := by
  unfold ionic
  ring

/-!
## 12. Reaction extent and a calorimeter

**Scope.** Model the reaction A + 2B → C by an extent x in moles.
The final amounts are a − x, b − 2x and c + x. A constant-pressure
calorimeter of effective heat capacity K gains heat KΔT. Assume perfect
insulation of the combined reacting sample and calorimeter.

**Lemma.** Each unit of C carries one unit of A and two units of B.
The two corresponding inventories are independent of reaction extent.

**Proof.** Add the remaining A to the new C. The changes cancel. Add
twice the new C to the remaining B and cancel two copies of the extent.
-/
theorem inventory (a b c x : ℝ) :
    a-x + (c+x) = a+c ∧ b-2*x + 2*(c+x) = b+2*c := by
  constructor <;> ring

/-!
**Theorem.** For a forward extent x the reactants remain nonnegative
exactly when x ≤ min(a, b/2). The equivalence also holds for signed x.

**Proof.** The first constraint is x ≤ a. Moving the second consumption
term across the inequality and dividing by two gives x ≤ b/2.
Their conjunction is the minimum bound. Reverse both moves for sufficiency.
-/
theorem limitingReagent (a b x : ℝ) :
    (0 ≤ a-x ∧ 0 ≤ b-2*x) ↔ x ≤ min a (b/2) := by
  rw [le_min_iff, sub_nonneg, sub_nonneg]
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by linarith⟩

/-!
**Example.** With 3 mol of A and 5 mol of B, determine the largest
forward extent.

**Solution.** Compare 3 with 5/2. The latter is smaller and gives the
limiting extent, leaving half a mole of A.
-/
theorem limitingBatch : min (3:ℝ) (5/2) = 5/2 ∧ (3:ℝ) - 5/2 = 1/2 := by norm_num

/-!
**Exercise.** A calorimeter warms by d kelvin for an extent x > 0.
Find the constant molar reaction enthalpy h.

**Hint.** Include both heat changes in the insulation balance.

**Solution.** Conservation requires xh + Kd = 0. Isolate xh and divide
by x. A positive rise for positive K corresponds to negative h.
-/
theorem calorimetry (x h K d : ℝ) (hx : 0 < x) (bal : x*h + K*d = 0) :
    h = -(K*d)/x := by
  apply (eq_div_iff hx.ne').mpr
  linarith

/-!
## 13. Chemical equilibrium and activity

**Scope.** Activity is a dimensionless effective concentration relative
to a standard state. The reaction quotient Q multiplies product activities
and divides by reactant activities, each raised to its stoichiometric
coefficient. Model the molar Gibbs change by g° + RT ln Q. At equilibrium
the positive quotient K makes this change zero.
-/
noncomputable def reaction (g R T Q : ℝ) := g + R*T*Real.log Q

/-!
**Lemma.** The change at Q equals RT ln(Q/K) whenever K is an equilibrium
quotient and both quotients are positive.

**Proof.** Subtract the zero change at K from that at Q. The two standard
terms cancel, leaving RT times a difference of logarithms. Combine them.
-/
theorem quotientForm (g R T Q K : ℝ) (hq : 0 < Q) (hk : 0 < K)
    (eq : reaction g R T K = 0) : reaction g R T Q = R*T*Real.log (Q/K) := by
  unfold reaction at *
  rw [Real.log_div hq.ne' hk.ne']
  linarith

/-!
**Theorem.** At positive R and T the reaction Gibbs change increases
strictly with the positive quotient.

**Proof.** The logarithm is strictly increasing there. Multiplication by
RT preserves strict order, as does adding the same standard term.
-/
theorem drivingOrder (g R T x y : ℝ) (hr : 0 < R) (ht : 0 < T)
    (hx : 0 < x) (h : x < y) : reaction g R T x < reaction g R T y := by
  exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.log_lt_log hx h) (mul_pos hr ht)) g

/-!
**Example.** What value does the reaction change have at unit quotient?

**Solution.** The logarithm of one is zero. Only the standard term survives.
-/
theorem standardState (g R T : ℝ) : reaction g R T 1 = g := by simp [reaction]

/-!
**Exercise.** Prove uniqueness of a positive equilibrium quotient.

**Hint.** Compare the two proposed values in both orders.

**Solution.** If either value were smaller, strict increase would give
a strictly smaller Gibbs change. Both changes are zero, so either strict
ordering is impossible. Trichotomy leaves equality.
-/
theorem uniqueEquilibrium (g R T x y : ℝ) (hr : 0 < R) (ht : 0 < T)
    (hx : 0 < x) (hy : 0 < y) (ex : reaction g R T x = 0)
    (ey : reaction g R T y = 0) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · linarith [drivingOrder g R T x y hr ht hx h]
  · exact h
  · linarith [drivingOrder g R T y x hr ht hy h]

/-!
## 14. Reading a phase diagram

**Scope.** Count independent intensive coordinates for C components
and P phases without reactions. Each phase has C − 1 independent fractions.
All phases share temperature and pressure. Assume equality of each
chemical potential with its value in a reference phase supplies an
independent constraint for every additional phase. Counts are integers.
The count predicts local freedom where these assumptions hold.

**Lemma.** The coordinate count less the constraint count is C − P + 2.

**Proof.** There are 2 + P(C − 1) coordinates and C(P − 1) constraints.
Expanding both products cancels the mixed term CP.
-/
theorem phaseRule (C P : ℤ) : 2 + P*(C-1) - C*(P-1) = C-P+2 := by ring

/-!
**Theorem.** A nonnegative number of free coordinates restricts the number
of phases to at most C + 2.

**Proof.** Replace the difference of counts by the phase rule. Move P to
the opposite side of the resulting inequality.
-/
theorem maxPhases (C P : ℤ) (h : 0 ≤ 2 + P*(C-1) - C*(P-1)) : P ≤ C+2 := by
  rw [phaseRule] at h
  linarith

/-!
**Example.** Find the freedom of a pure substance at a triple point.

**Solution.** Insert one component and three phases. The result is zero,
so the count leaves no free intensive variable.
-/
theorem triple : (1:ℤ) - 3 + 2 = 0 := by norm_num

/-!
**Workshop.** At fixed pressure, a binary two-phase field has one
remaining intensive coordinate. Fix the temperature as well. The tie line
intersects the boundaries at mole fractions 0.1 and 0.7. For overall
fraction 0.5 find the fraction f in the richer phase and check the count.

**Hint.** Count intensive degrees separately from the relative amounts.

**Solution.** Fixing pressure consumes one of the two degrees and fixing
temperature consumes the other. Mark the endpoints, then measure the
distance 0.4 from the left endpoint and divide by the width 0.6.
The rich phase contains two thirds of the total amount.
-/
theorem binaryDiagram (f : ℝ) (h : 5/10 = (1-f)*(1/10) + f*(7/10)) :
    ((2:ℤ) - 2 + 2 - 1 = 1) ∧ f = 2/3 := by
  constructor
  · norm_num
  · rw [lever (1/10) (7/10) f (5/10) (by norm_num) h]
    norm_num

/-!
## 15. Reading a reversible cell

**Scope.** Let z > 0 be the number of moles of electrons transferred per
mole of reaction and F > 0 the charge per mole of electrons. With the
chosen forward direction the maximum electrical work is zFE = −ΔG.
Open-circuit reversible voltage is the model observable. Internal losses
under load require a separate circuit model.
-/
noncomputable def voltage (g z F : ℝ) := -g / (z*F)

/-!
**Lemma.** A negative reaction change produces positive voltage.

**Proof.** Negation makes the numerator positive and zF is positive.
The quotient inherits that sign.
-/
theorem positiveCell (g z F : ℝ) (hg : g < 0) (hz : 0 < z) (hf : 0 < F) :
    0 < voltage g z F := div_pos (neg_pos.mpr hg) (mul_pos hz hf)

/-!
**Theorem.** The voltage at quotient Q is the standard voltage less
(RT/zF) ln Q. This is the Nernst relation in the chosen model.

**Proof.** Insert the Gibbs change into the voltage definition. Distribute
the minus sign and divide the two terms by the same charge. The first
term is the standard voltage. Rearrange the second coefficient.
-/
theorem nernst (g R T Q z F : ℝ) (hz : 0 < z) (hf : 0 < F) :
    voltage (reaction g R T Q) z F = voltage g z F - R*T/(z*F)*Real.log Q := by
  unfold voltage reaction
  field_simp
  ring

/-!
**Example.** In consistent units take ΔG = −240, z = 2 and F = 96.
Compute the reversible voltage.

**Solution.** Each unit of reaction transfers 192 charge units.
The quotient 240/192 reduces to 5/4.
-/
theorem cellReading : voltage (-240) 2 96 = 5/4 := by norm_num [voltage]

/-!
**Workshop.** For a reversible cell with positive charge transfer and
positive temperature, show that a measured zero voltage identifies a
known positive equilibrium quotient K uniquely among all positive Q.

**Hint.** First recover the Gibbs change. Then apply uniqueness from
Chapter 13.

**Solution.** Multiply zero voltage by the nonzero charge zF. The
numerator must vanish, so the Gibbs change at Q is zero. At K it vanishes
by hypothesis. The two positive quotients must coincide by strict increase.
-/
theorem zeroVoltage (g R T Q K z F : ℝ) (hr : 0 < R) (ht : 0 < T)
    (hq : 0 < Q) (hk : 0 < K) (hz : 0 < z) (hf : 0 < F)
    (eq : reaction g R T K = 0) (readout : voltage (reaction g R T Q) z F = 0) :
    Q = K := by
  apply uniqueEquilibrium g R T Q K hr ht hq hk _ eq
  unfold voltage at readout
  have h := (div_eq_iff (mul_pos hz hf).ne').mp readout
  linarith


end Thermodynamics
