import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GeneralChemistry.Chemistry

/-!
# 01. Reading a balance

A balance reads 13.4 grams before we add a sample and 18.2 grams afterwards. The difference, 4.8 grams, measures the sample alone. This subtraction is called taring. It removes a fixed offset from both measurements. It cannot correct a change in the instrument between readings.

Density is mass per unit volume. In this chapter m denotes mass in grams, V denotes volume in millilitres and ρ denotes density in grams per millilitre. Write m = ρV to avoid dividing until we know the volume is positive. In a uniform material, samples of different sizes should give the same density.

**Scope.** We treat measurements as real numbers in the stated units. The balance has unit gain. The model separates offset errors from the effects of nonuniform density and temperature changes.
-/

/-!
**Lemma.** If a container weighs c and the instrument adds a fixed bias b, the difference between loaded and empty readings equals the sample mass m.

**Proof.** Expand the subtraction. Both readings contain one copy of c and one copy of b. Each cancels, leaving the single copy of m in the loaded reading.
-/
lemma tare (c b m : ℝ) : (c + m + b) - (c + b) = m := by
  ring

/-!
**Theorem.** For two samples of the same density, each mass multiplied by the other volume gives the same result. Conversely, with both volumes positive, this product test implies equal mass-to-volume ratios.

**Proof.** Substituting ρV and ρW in the products gives ρVW in either order. For the converse, divide the equality by the positive product VW. One volume cancels from each side.
-/
theorem densityTest (m n V W ρ : ℝ) (hv : 0 < V) (hw : 0 < W) :
    ((m = ρ * V ∧ n = ρ * W) → m * W = n * V) ∧
    (m * W = n * V → m / V = n / W) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    ring
  · exact (div_eq_div_iff hv.ne' hw.ne').mpr

/-!
**Exercise.** The readings above come from a 2 mL sample. Find its density. How much would 5 mL of the same material weigh?

**Hint.** Use the smaller sample to determine the mass of a single millilitre.

**Solution.** The net mass is 18.2 − 13.4 = 4.8 g. Two millilitres contain 4.8 g, so one contains 2.4 g. Multiplication by five gives 12 g.
-/
theorem weighedSample (ρ : ℝ) (h : 18.2 - 13.4 = ρ * 2) :
    ρ = 2.4 ∧ ρ * 5 = 12 := by
  constructor <;> linarith

/-!
# 02. Inferring isotope abundances

Atoms of an element have the same proton count. Its isotopes have different neutron counts. For a two-isotope sample let a and b be the lighter and heavier atomic masses in unified atomic mass units. A fraction x of the atoms are heavy. The light fraction must then be 1 − x.

The mean mass is the total mass of the atoms divided by their number. Grouping atoms by isotope gives M = (1 − x)a + xb. Measuring M can reveal the composition because the mean moves towards b as x grows. These are fractions of atoms, not fractions of total mass.

**Scope.** Only two isotopes are present. For the numerical example the masses are idealized values. We use positive separation of the masses to justify inversion.
-/

/-!
**Lemma.** The displacement of the mean above a is x times the mass gap.

**Proof.** Expand the light contribution to a − xa. Subtract a from the mean and factor x from the two terms that remain.
-/
lemma isotopeGap (a b x : ℝ) :
    (1 - x) * a + x * b - a = x * (b - a) := by
  ring

/-!
**Theorem.** If a is smaller than b and x lies between zero and one, then M lies between the two masses. The mean determines x as (M − a)/(b − a).

**Proof.** The product x(b − a) is nonnegative and equals M − a. The other distance b − M equals (1 − x)(b − a), also nonnegative. Dividing the first identity by the strictly positive difference b − a determines the only possible value of x.
-/
theorem isotopeWindow (a b x M : ℝ) (hab : a < b) (hx : 0 ≤ x)
    (hy : x ≤ 1) (hm : M = (1 - x) * a + x * b) :
    a ≤ M ∧ M ≤ b ∧ x = (M - a) / (b - a) := by
  have hg : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_nonneg hx hg.le]
  · linarith [mul_nonneg (sub_nonneg.mpr hy) hg.le]
  · rw [eq_div_iff hg.ne', hm, isotopeGap]

/-!
**Workshop.** Two isotopes have masses 10 and 11. Their mean is 10.2. Determine the heavy fraction and its change if the mean rises to 10.3.

**Hint.** First measure the gap between the pure isotope masses.

**Solution.** The gap is one unit. The initial displacement of 0.2 therefore gives a heavy fraction of 0.2. The new displacement is 0.3. The increase is 0.1, or ten percentage points.
-/
theorem isotopeShift (x y : ℝ)
    (h : 10.2 = (1 - x) * 10 + x * 11)
    (k : 10.3 = (1 - y) * 10 + y * 11) :
    x = 1 / 5 ∧ y - x = 1 / 10 := by
  constructor <;> linarith

/-!
# 03. Charge and the formula unit

A proton carries one positive unit of elementary charge. An electron carries one negative unit. A neutral atom has equal numbers of both. Removing electrons produces a positive ion, or cation. Adding electrons produces a negative ion, or anion.

A crystal can be electrically neutral even when its constituents are charged. For cations of charge +2 and anions of charge −3, a formula unit containing p cations and q anions must satisfy 2p = 3q. We seek the smallest positive counts. Integer arithmetic matters here because fractions of ions do not form individual units.

**Scope.** Only two species contribute charge. Counts are natural numbers, including zero. The balance condition alone does not establish that a solid exists.
-/

/-!
**Lemma.** A neutral collection of these two ion types has an even number of anions.

**Proof.** The cations contribute an even number of charge units. An odd number multiplied by three is odd. Thus an odd anion count could never match the positive charge.
-/
lemma evenAnions (p q : ℕ) (h : 2 * p = 3 * q) : q % 2 = 0 := by
  omega

/-!
**Theorem.** Neutrality holds exactly for counts p = 3k and q = 2k with some natural number k.

**Proof.** Since q is even, let k equal q divided by two. The balance becomes 2p = 6k. Cancelling two gives p = 3k. Conversely, substituting the proposed counts gives six positive and six negative charge units per copy.
-/
theorem neutralUnits (p q : ℕ) :
    2 * p = 3 * q ↔ ∃ k : ℕ, p = 3 * k ∧ q = 2 * k := by
  constructor
  · intro h
    have he := evenAnions p q h
    exact ⟨q / 2, by omega, by omega⟩
  · rintro ⟨k, rfl, rfl⟩
    ring

/-!
**Exercise.** How few ions can a nonempty neutral unit contain? Exhibit a pair of counts attaining the minimum.

**Hint.** Each possible total is a multiple of the sum of the two basic coefficients.

**Solution.** The total is 3k + 2k = 5k. A positive total requires k at least one, hence at least five ions. Three cations and two anions carry opposite charges of equal magnitude and give exactly five.
-/
theorem smallestUnit (p q : ℕ) (h : 2 * p = 3 * q) (hne : 0 < p + q) :
    5 ≤ p + q ∧ (2 * 3 = 3 * 2 ∧ 3 + 2 = (5 : ℕ)) := by
  obtain ⟨k, hp, hq⟩ := (neutralUnits p q).mp h
  exact ⟨by omega, by decide⟩

/-!
# 04. Sharing electrons

Valence electrons are the outer electrons counted in a simple bonding diagram. Draw a shared pair as a line between two atoms. A lone pair belongs to one atom. Formal charge compares the free atom's valence count with the electrons assigned to it in the diagram.

For each atom subtract its nonbonding electron count and one electron per incident bond line from its valence count. This splits a shared pair equally. Actual charge density can be very uneven even when both formal charges vanish.

**Scope.** The diagrams use ordinary two-electron bonds. Counts are integers so a formal charge can be negative. Electron accounting alone cannot choose the most stable structure.
-/

/-!
**Lemma.** A bond drawn with b lines assigns a total of 2b electrons to its two endpoints.

**Proof.** Each endpoint receives b electrons under equal sharing. Adding the two assignments gives twice b.
-/
lemma sharedPairs (b : ℤ) : b + b = 2 * b := by ring

/-!
**Theorem.** For a two-atom diagram with valence counts v and w, nonbonding counts n and m, and b shared pairs, the sum of formal charges equals the neutral valence total minus the diagram's electron count.

**Proof.** The individual formal charges are v − n − b and w − m − b. Collect the valence terms. The two deductions of b combine to 2b, which accounts for all bonding electrons. The remaining deductions count all unshared electrons.
-/
theorem chargeTotal (v w n m b : ℤ) :
    (v - n - b) + (w - m - b) = v + w - (n + m + 2 * b) := by
  ring

/-!
**Workshop.** A neutral pair of identical atoms has five valence electrons each. Each atom also has one lone pair. Find the required number of shared pairs and the formal charge on either atom.

**Hint.** Count nonbonding electrons before pairing what remains.

**Solution.** The ten available electrons include four nonbonding electrons. The remaining six form three shared pairs. Each atom receives two lone-pair electrons and three bonding electrons, giving formal charge 5 − 2 − 3 = 0.
-/
theorem tripleBond (b : ℤ) (h : 2 + 2 + 2 * b = 5 + 5) :
    b = 3 ∧ 5 - 2 - b = 0 := by
  omega

/-!
# 05. From a formula to a mass

A mole specifies an amount of substance by a fixed number of entities. Molar mass M is the mass of one mole, usually in grams per mole. For n moles the mass is nM grams. A chemical formula gives counts per entity, so its molar mass is the sum of the contributions of its constituent atoms.

Suppose each formula unit contains two atoms of A and one of B. Let their molar masses be a and b. Then each mole contributes 2a grams of A and b grams of B. A mass fraction divides one contribution by the whole mass.

**Scope.** We take a and b positive and use a fixed composition. Molar masses in the example are rounded teaching values.
-/

/-!
**Lemma.** The formula mass of n moles splits into the contributions of the two elements.

**Proof.** Distribute n across the molar mass 2a + b. The first term counts two moles of A per mole of formula units. The second counts one mole of B.
-/
lemma formulaSplit (n a b : ℝ) : n * (2 * a + b) = 2 * n * a + n * b := by
  ring

/-!
**Theorem.** The two mass fractions sum to one. Multiplying both atomic masses by the same positive conversion factor k leaves the fraction of B unchanged.

**Proof.** Both fractions have the same positive denominator. Adding their numerators recovers that denominator. After a unit conversion, both the numerator b and the total 2a + b acquire the common factor k. Cancel it to recover the original fraction.
-/
theorem compositionScale (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    2 * a / (2 * a + b) + b / (2 * a + b) = 1 ∧
    k * b / (2 * (k * a) + k * b) = b / (2 * a + b) := by
  have h : 0 < 2 * a + b := by positivity
  have h' : 0 < 2 * (k * a) + k * b := by positivity
  constructor
  · rw [← add_div, div_self h.ne']
  · rw [div_eq_div_iff h'.ne' h.ne']
    ring

/-!
**Exercise.** A 36 g sample of water has atomic molar masses 1 for hydrogen and 16 for oxygen. How many moles of water are present and how many grams of oxygen do they contain?

**Hint.** The formula contains two hydrogen atoms for each oxygen atom.

**Solution.** The molar mass is 2 × 1 + 16 = 18 g per mole. The sample contains two moles of water. Each mole contains 16 g of oxygen, so the oxygen mass is 32 g.
-/
theorem waterMass (n : ℝ) (h : n * (2 * 1 + 16) = 36) :
    n = 2 ∧ n * 16 = 32 := by
  constructor <;> linarith

/-!
# 06. Solutions and dilution

A solute is the dissolved component of a solution. Its molarity c is its amount in moles divided by the total solution volume in litres. The relation n = cV is especially useful when combining samples. Amounts add, while concentrations generally do not.

Let a and b be the concentrations in two portions of volumes u and v. If volumes add and no solute reacts, the mixture concentration c satisfies c(u + v) = au + bv. Adding pure solvent is the special case b = 0.

**Scope.** We assume positive volumes, a single conserved solute and additive volumes. If the mixture contracts, use the measured final volume instead.
-/

/-!
**Lemma.** Multiplying the difference c − a by the total volume gives v(b − a).

**Proof.** Expand (c − a)(u + v). Replace c(u + v) by the sum of the solute amounts. The term au cancels, leaving bv − av.
-/
lemma mixtureShift (a b c u v : ℝ) (h : c * (u + v) = a * u + b * v) :
    (c - a) * (u + v) = v * (b - a) := by
  linarith

/-!
**Theorem.** If the second portion is more concentrated than the first, the mixture lies strictly between their concentrations.

**Proof.** In the shift identity both v and b − a are positive. Since the total volume is positive, c − a is positive. Similarly (b − c)(u + v) = u(b − a) is positive, so c is below b. The strict inequalities rely on both portions being present.
-/
theorem mixtureInterior (a b c u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hab : a < b) (h : c * (u + v) = a * u + b * v) : a < c ∧ c < b := by
  have hg := sub_pos.mpr hab
  have ht := add_pos hu hv
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith [mul_pos hv hg]) ht.le
  · exact lt_of_mul_lt_mul_right (by linarith [mul_pos hu hg]) ht.le

/-!
**Workshop.** A solution initially occupies 0.2 L at 0.6 mol per litre. After dilution to 0.5 L, a 0.1 L portion is taken. Determine its concentration and solute amount.

**Hint.** Compute the total moles before focusing on the portion.

**Solution.** The stock contains 0.12 mol. The same 0.12 mol in 0.5 L gives 0.24 mol per litre. A homogeneous portion has that same concentration, hence 0.024 mol in 0.1 L.
-/
theorem aliquot (c n : ℝ) (h : c * 0.5 = 0.6 * 0.2) (hn : n = c * 0.1) :
    c = 0.24 ∧ n = 0.024 := by
  constructor <;> linarith

/-!
# 07. How far can a reaction go?

Consider the equation 2A + B → 2C. Its coefficients specify amounts consumed and produced together. A reaction extent ξ measured in moles consumes 2ξ moles of A and ξ moles of B. The product increases by 2ξ moles.

Starting with a moles of A and b moles of B, the remaining amounts are a − 2ξ and b − ξ. A limiting reagent is a reactant exhausted at the greatest feasible extent. The reagent with fewer starting moles need not be limiting because the coefficients matter.

**Scope.** The reaction proceeds only forwards, with no competing products. A maximum feasible extent gives a theoretical yield. A reaction approaching equilibrium may stop earlier.
-/

/-!
**Lemma.** Any extent leaving both reactant amounts nonnegative is at most the smaller of a/2 and b.

**Proof.** From a − 2ξ ≥ 0 we obtain ξ ≤ a/2. The other inequality gives ξ ≤ b. A value bounded above by both is bounded above by their minimum.
-/
lemma extentBound (a b ξ : ℝ) (ha : 0 ≤ a - 2 * ξ) (hb : 0 ≤ b - ξ) :
    ξ ≤ min (a / 2) b := by
  exact le_min (by linarith) (by linarith)

/-!
**Theorem.** For nonnegative starting amounts, the extent given by the smaller of a/2 and b is feasible and exhausts at least one reactant. Thus the upper bound is attained.

**Proof.** When a/2 ≤ b, taking ξ = a/2 leaves no A and leaves b − a/2 of B. When b ≤ a/2, taking ξ = b leaves no B and leaves a − 2b of A. Both choices are nonnegative. At equality both reactants are exhausted.
-/
theorem limitingExtent (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let ξ := min (a / 2) b
    0 ≤ ξ ∧ 0 ≤ a - 2 * ξ ∧ 0 ≤ b - ξ ∧ (a - 2 * ξ = 0 ∨ b - ξ = 0) := by
  dsimp
  rcases le_total (a / 2) b with h | h
  · rw [min_eq_left h]
    exact ⟨by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
  · rw [min_eq_right h]
    exact ⟨hb, by linarith, by linarith, Or.inr (by linarith)⟩

/-!
**Workshop.** Begin with 8 mol of A and 3 mol of B. Determine the maximum product amount and the leftover A. What fraction of the theoretical yield is recovered if only 4.5 mol of C are collected?

**Hint.** Express each starting amount as the number of complete reaction units it permits.

**Solution.** A can support four units and B only three. The maximum extent is three, giving 6 mol of C. Two moles of A remain. The recovered fraction is 4.5 divided by 6, equal to three quarters.
-/
theorem recoveredYield (ξ : ℝ) (h : ξ = min (8 / 2) 3) :
    2 * ξ = 6 ∧ 8 - 2 * ξ = 2 ∧ 4.5 / (2 * ξ) = 3 / 4 := by
  rw [h, min_eq_right (by norm_num : (3 : ℝ) ≤ 8 / 2)]
  norm_num

/-!
# 08. Gases and partial pressures

The ideal gas equation PV = nRT connects pressure P, volume V, amount n and absolute temperature T. In SI units P is in pascals, V in cubic metres, n in moles and T in kelvin. The constant R converts moles times kelvin to joules. Pressure times volume has the same units as energy.

The partial pressure of one component is the pressure that component would exert alone at the mixture's volume and temperature. Denote the two partial pressures by p and q. To compare them, the common factor RT can be kept symbolic.

**Scope.** We assume an ideal mixture of two gases at a shared temperature and positive volume. These equations do not model interactions between molecules.
-/

/-!
**Lemma.** At fixed amount and temperature, doubling the volume halves the pressure.

**Proof.** Both initial and final pressure-volume products equal the same value nRT. Thus pV = q(2V). Move the factor two beside q and cancel the positive volume V.
-/
lemma doubleVolume (p q V n R T : ℝ) (hv : 0 < V)
    (hp : p * V = n * R * T) (hq : q * (2 * V) = n * R * T) :
    q = p / 2 := by
  have he : 2 * q * V = p * V := by linarith
  have h := mul_right_cancel₀ hv.ne' he
  linarith

/-!
**Theorem.** The pressure of the mixture equals the sum of its partial pressures. Moreover, multiplying the first partial pressure by the total amount gives the total pressure times the first amount.

**Proof.** Add the two component equations to obtain (p + q)V = (a + b)RT = PV. Cancel V. For the second claim, multiply the equation for p by a + b and the equation for P by a. The right sides agree, so cancellation of V gives the desired relation.
-/
theorem partialPressures (p q P V a b R T : ℝ) (hv : 0 < V)
    (hp : p * V = a * R * T) (hq : q * V = b * R * T)
    (ht : P * V = (a + b) * R * T) :
    P = p + q ∧ p * (a + b) = P * a := by
  constructor
  · apply mul_right_cancel₀ hv.ne'
    linarith
  · apply mul_right_cancel₀ hv.ne'
    calc
      p * (a + b) * V = (p * V) * (a + b) := by ring
      _ = (P * V) * a := by rw [hp, ht]; ring
      _ = P * a * V := by ring

/-!
**Exercise.** A mixture has 2 mol of one gas and 3 mol of another. Its total pressure is 150 kPa. Find the two partial pressures.

**Hint.** The first gas contributes two fifths of the molecules.

**Solution.** The first partial pressure is 150 times two fifths, or 60 kPa. The second must complete the total, giving 90 kPa.
-/
theorem pressureSplit (p q : ℝ) (hp : p * (2 + 3) = 150 * 2) (ht : 150 = p + q) :
    p = 60 ∧ q = 90 := by
  constructor <;> linarith

/-!
# 09. Heat exchange and melting

Heat is energy crossing a boundary because of a temperature difference. A body of constant heat capacity C takes up C times its temperature change in joules. A temperature rise is positive. For a body cooling in an isolated pair, its energy loss equals the other body's gain.

At a melting point, heat can instead convert solid to liquid without raising the temperature. The specific latent heat L is the energy needed per unit mass. To melt mass m at that temperature requires mL joules. A temperature calculation must account for the phase change before using the heat capacity again.

**Scope.** An isolated pair has no energy losses or other work. The first model keeps both bodies in their original phases. The second starts at the melting point with a fixed total mass.
-/

/-!
**Lemma.** If two bodies with heat capacities A and B and initial temperatures u and v reach a common temperature t, zero total heat gain gives (A + B)t = Au + Bv.

**Proof.** Expand A(t − u) + B(t − v) = 0. Move both initial-temperature terms to the other side and factor t.
-/
lemma heatBalance (A B u v t : ℝ) (h : A * (t - u) + B * (t - v) = 0) :
    (A + B) * t = A * u + B * v := by
  linarith

/-!
**Theorem.** If heat Q is spent solely on melting and the latent heat is positive, the melted mass is between zero and the total mass M exactly when Q is between zero and ML.

**Proof.** Multiplication by positive L preserves the order of both bounds. The lower bound becomes zero and the upper bound becomes ML. Conversely, a violation of either mass bound would violate the corresponding heat bound after multiplication.
-/
theorem meltingWindow (Q L m M : ℝ) (hl : 0 < L) (hq : Q = m * L) :
    (0 ≤ m ∧ m ≤ M) ↔ (0 ≤ Q ∧ Q ≤ M * L) := by
  rw [hq]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨mul_nonneg h hl.le, mul_le_mul_of_nonneg_right k hl.le⟩
  · rintro ⟨h, k⟩
    exact ⟨le_of_mul_le_mul_right (by simpa using h) hl, le_of_mul_le_mul_right k hl⟩

/-!
**Workshop.** A 0.2 kg solid is at its melting point. It receives 25 kJ. Take L = 250 kJ per kg. Compute the liquid and solid masses and check that both phases remain.

**Hint.** Compare the supplied energy with the energy required to melt the entire sample.

**Solution.** Complete melting would take 50 kJ. The supplied energy melts 25/250 = 0.1 kg. Subtracting this from 0.2 kg leaves another 0.1 kg as solid. Both masses are positive.
-/
theorem partialMelt (m : ℝ) (h : 25 = m * 250) :
    m = 0.1 ∧ 0.2 - m = 0.1 ∧ 0 < m ∧ m < 0.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-!
# 10. Enthalpy as a state function

At constant pressure, with only pressure-volume work, heat transferred into a system equals the change in its enthalpy H. A state function assigns a value to each state. Only differences are needed, so a common choice of zero cancels.

Suppose states A and C can be connected through an intermediate state B. Denote their enthalpies in kilojoules for fixed amounts of material by a, b and c. A negative change means that the system releases heat under the stated conditions. Reversing a process changes the sign of its enthalpy difference.

**Scope.** States include composition, amount, temperature, pressure and phase. The endpoints must match exactly when steps are combined. Kinetics and the feasibility of a path are separate questions.
-/

/-!
**Lemma.** Adding the changes from A to B and from B to C gives the direct change from A to C.

**Proof.** The first step contributes b − a and the second c − b. The opposite occurrences of b cancel. Only c − a remains.
-/
lemma enthalpyPath (a b c : ℝ) : (b - a) + (c - b) = c - a := by
  ring

/-!
**Theorem.** If two paths between the same endpoints pass through B and D respectively, their measured step changes must satisfy a closure test. A missing final change from D to C is the sum along the first path less the first change along the second.

**Proof.** Both two-step sums telescope to c − a. Equate them, then subtract the change from A to D. This isolates the missing term without requiring the absolute enthalpy of any state.
-/
theorem cycleClosure (a b c d p q r s : ℝ)
    (hp : p = b - a) (hq : q = c - b) (hr : r = d - a) (hs : s = c - d) :
    p + q = r + s ∧ s = p + q - r := by
  have h : p + q = r + s := by
    rw [hp, hq, hr, hs, enthalpyPath, enthalpyPath]
  exact ⟨h, by linarith⟩

/-!
**Exercise.** A two-step conversion releases 75 kJ and then absorbs 20 kJ. Another route first releases 18 kJ. Find the signed change of its second step and of that step in reverse.

**Hint.** Write heat entering the system with a positive sign.

**Solution.** The total change is −75 + 20 = −55 kJ. The missing step contributes −55 − (−18) = −37 kJ. The reversed step therefore absorbs 37 kJ.
-/
theorem missingHeat (s : ℝ) (h : -75 + 20 = -18 + s) :
    s = -37 ∧ -s = 37 := by
  constructor <;> linarith

/-!
# 11. Reaction rates and repeated sampling

A concentration trace records how much reactant remains as time passes. The average disappearance rate over a positive interval is the decrease in concentration divided by elapsed time. A rate can slow down even when the same fraction vanishes during each interval.

In a simple first-order model, equal sampling intervals multiply concentration by the same retention factor r. A half-life is an interval for which r equals one half. Write C₀ for the initial concentration in moles per litre. After n intervals the model predicts C₀ times r raised to the power n.

**Scope.** The sampling interval, volume and conditions are fixed. This discrete model checks the predictions of constant fractional retention. It does not derive a kinetic law from molecular collisions.
-/

/-!
**Lemma.** The decrease in concentration during one interval from initial concentration c equals c times the lost fraction 1 − r.

**Proof.** The final concentration is cr. Subtract it from c and factor out the starting concentration.
-/
lemma lossFraction (c r : ℝ) : c - c * r = c * (1 - r) := by
  ring

/-!
**Theorem.** Every sequence of readings with fixed retention factor r satisfies the power formula at every natural sampling index.

**Proof.** At index zero the zeroth power is one, so the formula gives the initial reading. Assume it gives the reading at n. The next reading multiplies that result by r. The exponent law turns the new product into the power at n + 1. Induction proves the formula for all indices.
-/
theorem retentionLaw (C : ℕ → ℝ) (r : ℝ)
    (h : ∀ n, C (n + 1) = C n * r) (n : ℕ) :
    C n = C 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, pow_succ, mul_assoc]

/-!
**Workshop.** A reactant starts at 0.8 mol per litre. The half-life is ten minutes. Predict the concentration after thirty minutes and the fraction lost over the whole period.

**Hint.** Express the elapsed time in half-lives before applying the power formula.

**Solution.** Thirty minutes is three half-lives. The retained fraction is one eighth, giving 0.1 mol per litre. The lost fraction is 1 − 1/8 = 7/8.
-/
theorem threeHalfLives (C : ℕ → ℝ) (h₀ : C 0 = 0.8)
    (h : ∀ n, C (n + 1) = C n * (1 / 2)) :
    C 3 = 0.1 ∧ (C 0 - C 3) / C 0 = 7 / 8 := by
  rw [retentionLaw C (1 / 2) h 3, h₀]
  norm_num

/-!
# 12. Equilibrium and the reaction quotient

A reversible reaction can reach a state where the forward and reverse rates match. Both reactions continue, but concentrations stay constant. Consider A + B ⇌ C. Express concentrations relative to a fixed standard concentration. In the ideal solution model the reaction quotient is Q = c/(ab) for positive reactant activities a and b and product activity c.

Let K be the equilibrium value of Q. Comparing Q with K tests the direction of the initial response to a disturbance. If Q is below K the forward process is favoured. Compression or dilution can change Q even when all species are scaled together.

**Scope.** The direction rule is a chemical assumption at fixed temperature. We derive how the quotient changes immediately upon scaling, before any further reaction takes place.
-/

/-!
**Lemma.** Multiplying all three activities by a positive factor t divides the reaction quotient by t.

**Proof.** The product activity contributes one factor of t to the numerator. Two reactant activities contribute two factors to the denominator. Cancelling a common factor leaves one extra divisor t.
-/
lemma quotientScaling (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (t * c) / ((t * a) * (t * b)) = (c / (a * b)) / t := by
  field_simp
  <;> ring

/-!
**Theorem.** Starting at a positive equilibrium quotient K, scaling every activity by a factor t greater than one makes the new quotient strictly smaller than K.

**Proof.** The scaling law gives K/t. Since K is positive and t exceeds one, Kt exceeds K. Divide that inequality by t to obtain K/t below K.
-/
theorem equilibriumShift (a b c K t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < K) (ht : 1 < t) (he : c / (a * b) = K) :
    (t * c) / ((t * a) * (t * b)) < K := by
  have hp : 0 < t := by linarith
  rw [quotientScaling a b c t ha hb hp, he, div_lt_iff₀ hp]
  linarith [mul_pos hk (sub_pos.mpr ht)]

/-!
**Exercise.** The equilibrium quotient is 6. All three activities suddenly become half as large. Calculate the new quotient and decide which direction is favoured.

**Hint.** Write the new quotient as the original divided by the scale factor.

**Solution.** Dividing six by one half gives twelve. This is above six. The reverse process is favoured because consuming C while producing A and B lowers the quotient.
-/
theorem suddenDilution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (he : c / (a * b) = 6) :
    (1 / 2 * c) / ((1 / 2 * a) * (1 / 2 * b)) = 12 ∧ (6 : ℝ) < 12 := by
  rw [quotientScaling a b c (1 / 2) ha hb (by norm_num), he]
  norm_num

/-!
# 13. A weak acid and its physical root

A monoprotic acid HA can transfer a proton to water, producing one hydronium ion and one A ion of opposite charge. Start with acid concentration C and let x denote the amount dissociated per unit volume. In a dilute model with no other sources of ions, both ionic concentrations equal x and the remaining acid concentration is C − x.

Using concentrations divided by a common standard concentration, the equilibrium relation is x² = K(C − x) with acid constant K positive. The equation is quadratic and an algebraic root can be negative. Concentration must be nonnegative. This condition selects at most one root.

**Scope.** We neglect the contribution of water's own ionization and set activity coefficients to one. The uniqueness argument concerns the stated equation. The worked example checks existence by substitution.
-/

/-!
**Lemma.** If C and K are positive, any nonnegative solution lies strictly between zero and C.

**Proof.** If x were zero, the left side would vanish while KC is positive. Thus x is positive and x² is positive. If x were at least C, then K(C − x) would be nonpositive, contradicting the equation.
-/
lemma acidBounds (C K x : ℝ) (hc : 0 < C) (hk : 0 < K)
    (hx : 0 ≤ x) (h : x^2 = K * (C - x)) : 0 < x ∧ x < C := by
  have hp : 0 < x := by
    by_contra hn
    have he : x = 0 := by linarith
    rw [he] at h
    linarith [mul_pos hk hc]
  refine ⟨hp, ?_⟩
  by_contra hn
  have hm := mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr (le_of_not_gt hn))
  linarith [mul_pos hp hp]

/-!
**Theorem.** For a positive acid constant two nonnegative solutions of the same equilibrium equation must coincide.

**Proof.** Subtract the equations for x and y. Moving the linear terms to the left gives (x − y)(x + y + K) = 0. The second factor is positive because both concentrations are nonnegative and K is positive. Only the first factor can vanish.
-/
theorem acidUnique (C K x y : ℝ) (hk : 0 < K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 = K * (C - x)) (g : y^2 = K * (C - y)) : x = y := by
  have hf : (x - y) * (x + y + K) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by linarith))

/-!
**Workshop.** Take C = 0.11 and K = 0.001. Test x = 0.01 and show that no other nonnegative value works.

**Hint.** Compare the square of the candidate with the product of K and the undissociated amount.

**Solution.** The square is 0.0001. The remaining concentration is 0.10, and multiplying by 0.001 also gives 0.0001. The candidate is positive. The uniqueness result rules out every distinct nonnegative candidate.
-/
theorem acidCase :
    ∃! x : ℝ, 0 ≤ x ∧ x^2 = 0.001 * (0.11 - x) := by
  refine ⟨0.01, by norm_num, ?_⟩
  rintro y ⟨hy, h⟩
  exact acidUnique 0.11 0.001 y 0.01 (by norm_num) hy (by norm_num) h (by norm_num)

/-!
# 14. The common-ion effect

A sparingly soluble solid AB releases equal numbers of A and B ions. At saturation the product of their activities reaches the solubility product K. In pure solvent both activities equal s in an idealized concentration scale. Thus K = s².

Now suppose another dissolved salt supplies an initial amount c of B on the same scale. Dissolving AB adds t of each ion. The new saturation condition is K = t(t + c). A common ion changes the starting concentration of one product without changing the equilibrium constant at the same temperature.

**Scope.** The saturated solution is in contact with solid AB. We neglect changes in activity coefficients and any competing complexes. Concentrations are expressed relative to a standard concentration.
-/

/-!
**Lemma.** In the presence of a common ion, the difference s² − t² equals ct.

**Proof.** Equate the two expressions for K. Expand t(t + c) into t² + tc, then subtract t² from both sides.
-/
lemma solubilityGap (s t c K : ℝ) (hs : s^2 = K) (ht : t * (t + c) = K) :
    s^2 - t^2 = c * t := by
  linarith

/-!
**Theorem.** For positive c and positive dissolution t, the new solubility t is strictly smaller than the nonnegative pure-solvent solubility s.

**Proof.** The difference of squares equals the strictly positive product ct. If t were at least s, both t − s and t + s would be nonnegative. Their product t² − s² would then be nonnegative, contradicting the positive difference in the opposite direction.
-/
theorem commonIon (s t c K : ℝ) (hs : s^2 = K) (ht : t * (t + c) = K)
    (h₀ : 0 ≤ s) (h₁ : 0 < t) (h₂ : 0 < c) : t < s := by
  by_contra h
  have hn : 0 ≤ t - s := by linarith
  have hp : 0 ≤ t + s := by linarith
  linarith [solubilityGap s t c K hs ht, mul_pos h₂ h₁, mul_nonneg hn hp]

/-!
**Exercise.** The pure-solvent solubility is 0.002. What common-ion level would make a dissolved amount of 0.001 consistent with saturation?

**Hint.** Determine K from the first experiment before isolating c in the second.

**Solution.** The first equation gives K = 0.000004. Divide by 0.001 to obtain the total B concentration 0.004. Of this amount 0.001 comes from AB, leaving 0.003 from the common ion.
-/
theorem commonIonLevel (c K : ℝ) (hs : 0.002^2 = K)
    (ht : 0.001 * (0.001 + c) = K) : c = 0.003 := by
  linarith

/-!
# 15. Temperature and free energy

For a specified change at fixed temperature and pressure, the Gibbs free energy change is ΔG = ΔH − TΔS. Here ΔH is an enthalpy change in joules per mole, ΔS an entropy change in joules per mole per kelvin and T an absolute temperature in kelvin. Multiplying T by ΔS converts the entropy contribution to the same units as ΔH.

A negative ΔG favours the stated direction under these conditions. If ΔH and ΔS are both positive, the entropy contribution can outweigh the energy cost at sufficiently high temperature. The sign test gives no completion time for a reaction.

**Scope.** We model ΔH and ΔS as constants over the temperature interval. The conclusions compare thermodynamic driving forces under this approximation.
-/

/-!
**Lemma.** Increasing temperature by d changes the free energy difference by −d times the entropy change.

**Proof.** Subtract the expression at T from the expression at T + d. The enthalpy and the two terms involving T cancel, leaving −dΔS.
-/
lemma freeEnergyStep (H S T d : ℝ) :
    (H - (T + d) * S) - (H - T * S) = -d * S := by
  ring

/-!
**Theorem.** For positive entropy change S, the free energy change is negative exactly when the temperature exceeds H/S. At H/S it is zero.

**Proof.** Rearranging H − TS below zero gives H below TS. Dividing by S preserves this order because S is positive. To check the boundary, substitute H/S and cancel the nonzero S.
-/
theorem threshold (H S T : ℝ) (hs : 0 < S) :
    (H - T * S < 0 ↔ H / S < T) ∧ H - H / S * S = 0 := by
  constructor
  · rw [div_lt_iff₀ hs, sub_neg]
  · rw [div_mul_cancel₀ H hs.ne', sub_self]

/-!
**Workshop.** A transition has ΔH = 12 kJ per mole and ΔS = 40 J per mole per kelvin. Find the crossover temperature. Compare the signs at 280 and 320 kelvin.

**Hint.** Convert the enthalpy value to joules before taking the ratio.

**Solution.** Twelve kilojoules equal 12000 joules. The ratio 12000/40 is 300 kelvin. At 280 kelvin the change is +800 J per mole, while at 320 kelvin it is −800 J per mole. The two temperatures are equally far from the crossover.
-/
theorem crossoverExample :
    (12000 : ℝ) / 40 = 300 ∧ (12000 : ℝ) - 280 * 40 = 800 ∧
      (12000 : ℝ) - 320 * 40 = -800 := by
  norm_num

/-!
# 16. Voltage, charge and electrical work

Oxidation releases electrons and reduction accepts them. A cell couples these changes through an external circuit. If one mole of cell reaction transfers z moles of electrons, the transferred charge magnitude is zF coulombs per mole of reaction. The Faraday constant F is charge per mole of electrons.

A volt is a joule per coulomb. For reversible delivery of electrical work the model gives ΔG = −zFE, where E is the cell voltage. Changing the number of reaction units changes total available work. It does not change the voltage under identical conditions.

**Scope.** The sign convention uses a positive electron count in the chosen reaction direction. We assume reversible operation, fixed composition and positive F. Resistive losses in a working circuit are excluded.
-/

/-!
**Lemma.** With positive transferred amount z and positive F, a positive cell voltage gives a negative free energy change.

**Proof.** The product zFE is positive because every factor is positive. Its negative is strictly below zero.
-/
lemma galvanicSign (z F E : ℝ) (hz : 0 < z) (hf : 0 < F) (he : 0 < E) :
    -(z * F * E) < 0 := by
  exact neg_neg_of_pos (mul_pos (mul_pos hz hf) he)

/-!
**Theorem.** Suppose the free energy change and the amount of electrons transferred are both multiplied by the same positive factor k. The cell voltage inferred from the scaled reaction equals the original voltage.

**Proof.** The original energy is −zFE. Multiplication by k gives −kzFE. The scaled description gives −kzFE₂ for the same energy. Cancel the common nonzero factor kzF after removing the minus signs. This yields E₂ = E.
-/
theorem voltageInvariant (G z F E E₂ k : ℝ) (hz : 0 < z) (hf : 0 < F)
    (hk : 0 < k) (h : G = -(z * F * E)) (h₂ : k * G = -(k * z * F * E₂)) :
    E₂ = E := by
  apply mul_left_cancel₀ (show k * z * F ≠ 0 from (mul_pos (mul_pos hk hz) hf).ne')
  rw [h] at h₂
  linarith

/-!
**Exercise.** A steady current of 2 amperes flows for 965 seconds at 1.5 volts. With F approximated by 96500 coulombs per mole, calculate the charge, electron amount and delivered electrical work.

**Hint.** An ampere is one coulomb per second. Use the transferred charge in both remaining calculations.

**Solution.** The charge is 2 × 965 = 1930 coulombs. Dividing by 96500 gives 0.02 mol of electrons. Multiplying 1930 by 1.5 gives 2895 joules of electrical work.
-/
theorem cellWork (Q n W : ℝ) (hq : Q = 2 * 965)
    (hn : n * 96500 = Q) (hw : W = Q * 1.5) :
    Q = 1930 ∧ n = 0.02 ∧ W = 2895 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-!
# 17. Counting bonds in carbon skeletons

A hydrocarbon contains only carbon and hydrogen. In a simple structural model each carbon supplies four bond ends and each hydrogen supplies one. A single carbon-carbon bond consumes two carbon ends, while a carbon-hydrogen bond consumes one. A double bond counts as two bonds for this calculation.

Let n be the carbon count and b the total carbon-carbon bond order. A connected acyclic skeleton with single bonds has n − 1 links. Let u count extra bond orders beyond this baseline, arising from rings or multiple bonds. The convenient relation b + 1 = n + u avoids subtraction of natural numbers.

**Scope.** The model assumes neutral, closed-shell hydrocarbons with tetravalent carbon and monovalent hydrogen. Bond counting restricts possible formulas but cannot determine geometry or distinguish all isomers.
-/

/-!
**Lemma.** At fixed carbon count, adding one unit of carbon-carbon bond order reduces the required hydrogen count by two.

**Proof.** Write the carbon balance 4n = 2b + h before the change and 4n = 2(b + 1) + h₂ after it. Equal left sides force h = h₂ + 2.
-/
lemma bondCost (n b h h₂ : ℕ) (h₁ : 4 * n = 2 * b + h)
    (h₃ : 4 * n = 2 * (b + 1) + h₂) : h = h₂ + 2 := by
  omega

/-!
**Theorem.** The hydrogen count h and the excess bond count u satisfy h + 2u = 2n + 2. Consequently two skeletons with identical molecular formulas have the same excess bond count.

**Proof.** Double the relation b + 1 = n + u. Replace 2b by the part of 4n left after the hydrogen bonds are counted. Rearrangement gives the stated formula. For fixed h and n, subtracting the two copies of that formula gives twice the difference of the excess counts equal to zero.
-/
theorem unsaturation (n b h u : ℕ) (hc : 4 * n = 2 * b + h)
    (hu : b + 1 = n + u) :
    h + 2 * u = 2 * n + 2 ∧
    ∀ b₂ u₂ : ℕ, 4 * n = 2 * b₂ + h → b₂ + 1 = n + u₂ → u₂ = u := by
  constructor
  · omega
  · intro b₂ u₂ h₁ h₂
    omega

/-!
**Workshop.** A hydrocarbon has six carbons and ten hydrogens. Determine its total carbon-carbon bond order and excess bond count.

**Hint.** Remove the ten carbon ends bound to hydrogen before dividing the remaining ends into pairs.

**Solution.** Twenty-four ends are available. Removing ten leaves fourteen, hence seven carbon-carbon bond orders. The six-vertex acyclic baseline has five links. The excess is two. Counting alone does not specify how that excess is distributed.
-/
theorem sixCarbons (b u : ℕ) (hc : 4 * 6 = 2 * b + 10)
    (hu : b + 1 = 6 + u) : b = 7 ∧ u = 2 := by
  omega

/-!
# 18. An isotope clock with a background signal

Return to isotope measurements. A detector sees both a decaying signal and a steady background B. In equally spaced observation windows of equal duration let its expected readings be x, y and z. Let A be the initial signal above background and r the fraction of the signal retained from one window to the next. For a decaying signal, 0 ≤ r < 1. Then x = B + A, y = B + Ar and z = B + Ar².

The difficulty is to infer r without a separate measurement of B. Subtract successive readings and compare the resulting differences. This removes B, just as taring removed a fixed balance offset in the opening chapter.

**Scope.** We work with expected counts in equal windows, a constant background and a constant retention factor. Random counting fluctuations can make an observed difference small or negative. The inference requires a nonzero first difference.
-/

/-!
**Lemma.** The first decrease is A(1 − r). The second decrease equals the first decrease multiplied by r.

**Proof.** In each difference the two background terms cancel. The first leaves A − Ar. The second leaves Ar − Ar². Factor A from the first and Ar from the second to expose the common factor 1 − r.
-/
lemma detectorDifferences (A B r x y z : ℝ)
    (hx : x = B + A) (hy : y = B + A * r) (hz : z = B + A * r^2) :
    x - y = A * (1 - r) ∧ y - z = r * (x - y) := by
  rw [hx, hy, hz]
  constructor <;> ring

/-!
**Theorem.** With positive initial signal and retention below one, the difference ratio (y − z)/(x − y) is defined and equals r. If only background is present, both decreases vanish.

**Proof.** A positive A and positive 1 − r make the first decrease strictly positive. Divide the second identity by that decrease. If A is zero, the signal terms in every reading vanish. In this case the ratio cannot identify the retention factor.
-/
theorem inferRetention (A B r x y z : ℝ)
    (hx : x = B + A) (hy : y = B + A * r) (hz : z = B + A * r^2) :
    (0 < A → r < 1 → 0 < x - y ∧ (y - z) / (x - y) = r) ∧
    (A = 0 → x - y = 0 ∧ y - z = 0) := by
  obtain ⟨h, k⟩ := detectorDifferences A B r x y z hx hy hz
  constructor
  · intro ha hr
    have hp : 0 < x - y := by rw [h]; exact mul_pos ha (sub_pos.mpr hr)
    exact ⟨hp, (div_eq_iff hp.ne').mpr k⟩
  · intro ha
    rw [k, h, ha]
    simp

/-!
**Workshop.** The expected readings are 90, 50 and 30 counts in equal windows. Determine the retention factor, the initial signal and the background. Predict the next reading.

**Hint.** Use the two successive decreases first. Recover the signal amplitude from the first decrease and only then determine the background.

**Solution.** The decreases are forty and twenty, so the retention factor is one half. Losing half the initial signal removes forty counts, which gives A = 80. The first reading therefore includes ten background counts. The next signal is 80 divided by eight, giving a total of twenty counts.
-/
theorem isotopeClock (A B r : ℝ) (hx : 90 = B + A) (hy : 50 = B + A * r)
    (hz : 30 = B + A * r^2) :
    r = 1 / 2 ∧ A = 80 ∧ B = 10 ∧ B + A * r^3 = 20 := by
  obtain ⟨_, k⟩ := detectorDifferences A B r 90 50 30 hx hy hz
  have hr : r = 1 / 2 := by linarith
  rw [hr] at hy
  rw [hr]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> linarith

end GeneralChemistry.Chemistry
