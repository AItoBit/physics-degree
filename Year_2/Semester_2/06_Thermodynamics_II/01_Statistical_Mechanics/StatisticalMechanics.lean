import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace StatisticalMechanics

open Real

/-!
# Statistical Mechanics

A grain can absorb energy in a single jump. A thermometer touching many
such grains shows a smooth reading. To connect these descriptions we
need a list of microscopic possibilities and a rule for assigning them
probabilities. We will test each rule by calculating a quantity that an
experiment could distinguish, from a pressure to a relaxation time.

Use energy units in which the Boltzmann constant is one. Temperature T
then has units of energy and entropy is dimensionless. Restore ordinary
units by replacing each temperature in an energy formula by kᵦT and
multiplying dimensionless entropy by kᵦ. Logarithms are natural and
applied to dimensionless quantities. A prime denotes differentiation.
In Lean, `HasDerivAt f d x` means that the ratio of changes in f to
changes in its argument tends to d at x.

**Reading routes.** Chapters 1–5 build the equilibrium theory from
finite samples. Read 6–8 for thermodynamic predictions, 9–10 for
symmetry and collective effects, and 11–13 for relaxation and transport.
Each calculation identifies the part supplied by a physical model.
The proofs begin with these assumptions and follow their consequences.
-/

/-!
## 1. Counting states and measuring entropy

A microstate specifies the microscopic configuration. A macrostate
specifies measured information such as total energy and particle number.
Its multiplicity W counts compatible microstates. Assign equal weight
to the accessible microstates of an isolated system. In these units the
entropy of a macrostate is ln W.

**Scope.** Positive counts are embedded in the real numbers. Products of
counts describe independent choices with no extra joint constraint. The
logarithm changes a multiplicative count into an additive quantity.
-/

/-!
**Lemma.** A macrostate with exactly one microstate has zero entropy.

**Proof.** Since exp 0 = 1, applying the inverse logarithm to one gives
zero.
-/
lemma unique_state : log 1 = 0 := log_one

/-!
**Theorem.** If two independent systems have positive multiplicities
A and B, the entropy for the AB possible pairs is the sum of their
individual entropies.

**Proof.** Exponentiating ln A + ln B gives the product of A and B.
Both counts are positive, so taking the natural logarithm recovers the
sum. This is the product law for the logarithm.
-/
theorem entropy_add (A B : ℝ) (ha : 0 < A) (hb : 0 < B) :
    log (A*B) = log A + log B := log_mul ha.ne' hb.ne'

/-!
**Example.** Three distinguishable independent bits have eight possible
patterns. Determine their entropy in terms of the entropy of one bit.

**Solution.** Each bit doubles the number of patterns. Taking the
logarithm of 2³ brings down the exponent three.
-/
theorem three_bits : log 8 = 3 * log 2 := by
  rw [show (8 : ℝ) = 2^3 by norm_num, log_pow]
  norm_num

/-!
**Exercise.** The old multiplicity is A and the new one is B > A > 0.
Prove that the entropy change is the logarithm of the ratio and is
strictly positive.

**Hint.** The logarithm is strictly increasing on the positive axis.

**Solution.** The quotient law gives ln B − ln A = ln(B/A). Since
B exceeds A, their logarithms are in the same strict order, proving
that the difference is positive.
-/
theorem more_states (A B : ℝ) (ha : 0 < A) (h : A < B) :
    log B - log A = log (B/A) ∧ 0 < log B - log A := by
  exact ⟨(log_div (ha.trans h).ne' ha.ne').symm, sub_pos.mpr (log_lt_log ha h)⟩

/-!
## 2. A finite ensemble and its fluctuations

An ensemble is a list of possible states with probabilities assigned
to them. A finite set s labels the states. For an observable X, the
mean is the sum of pᵢXᵢ. Its variance is the mean squared deviation
from that mean. A constant observable has no fluctuations regardless
of how uncertain the state is.

**Scope.** The probabilities are nonnegative and add to one in the
physical model. The algebraic identities below explicitly display which
of these conditions each argument uses. Finite sums require no exchanges
of infinite limits.
-/

noncomputable def mean {ι : Type} (s : Finset ι) (p X : ι → ℝ) :=
  ∑ i ∈ s, p i * X i

noncomputable def variance {ι : Type} (s : Finset ι) (p X : ι → ℝ) :=
  ∑ i ∈ s, p i * (X i - mean s p X)^2

/-!
**Lemma.** For nonnegative weights the variance cannot be negative.

**Proof.** A square is nonnegative. Multiplying by a nonnegative weight
preserves that sign, and so does summing over the finite ensemble.
-/
lemma variance_sign {ι : Type} (s : Finset ι) (p X : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) : 0 ≤ variance s p X := by
  exact Finset.sum_nonneg fun i h => mul_nonneg (hp i h) (sq_nonneg _)

/-!
**Theorem.** With normalized weights the variance equals the mean of
the square minus the square of the mean.

**Proof.** Write m for the mean. Each term expands to pᵢXᵢ² −
2m pᵢXᵢ + m²pᵢ. The second term sums to −2m² and the third sums to
m² by normalization. Their combined contribution is −m².
-/
theorem second_moment {ι : Type} (s : Finset ι) (p X : ι → ℝ)
    (hn : ∑ i ∈ s, p i = 1) :
    variance s p X = mean s p (fun i => X i ^ 2) - (mean s p X)^2 := by
  let m := mean s p X
  calc
    _ = ∑ i ∈ s, (p i * X i ^ 2 - 2*m*(p i*X i) + m^2*p i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [m]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hn]
      unfold m mean
      ring

/-!
**Example.** Measurements 1 and 5 have probabilities 3/4 and 1/4.
Compute the mean and variance.

**Solution.** Their weighted sum is 2. Squared deviations are 1 and 9.
After weighting they contribute 3/4 and 9/4, giving variance 3.
-/
theorem unequal_readings :
    (3/4 : ℝ)*1 + 1/4*5 = 2 ∧ (3/4 : ℝ)*(1-2)^2 + 1/4*(5-2)^2 = 3 := by
  norm_num

/-!
**Exercise.** If every reading equals c, show that the mean is c and
the variance vanishes.

**Hint.** Pull the constant out of the sum before evaluating a single
squared deviation.

**Solution.** The mean is c times the total weight, which is one. Each
deviation is therefore c − c = 0, and every summand vanishes.
-/
theorem fixed_reading {ι : Type} (s : Finset ι) (p : ι → ℝ) (c : ℝ)
    (hn : ∑ i ∈ s, p i = 1) :
    mean s p (fun _ => c) = c ∧ variance s p (fun _ => c) = 0 := by
  have hm : mean s p (fun _ => c) = c := by
    simp [mean, ← Finset.sum_mul, hn]
  exact ⟨hm, by simp [variance, hm]⟩

/-!
## 3. Information and the uniform distribution

If an event has probability p, its information is −ln p. Its average
over an ensemble is the Shannon entropy H. Comparing a true distribution
p to a proposed distribution q gives the relative entropy
D = Σ pᵢ ln(pᵢ/qᵢ). The next inequality explains why the uniform
distribution is preferred when only the list of possibilities is known.

**Scope.** A finite alphabet and strictly positive probabilities. This
keeps all logarithms within their positive domain. On the boundary one
would have to introduce an explicit convention for zero weights.
-/

noncomputable def information {ι : Type} (s : Finset ι) (p : ι → ℝ) :=
  -(∑ i ∈ s, p i * log (p i))

/-!
**Lemma.** For positive x and y, the term x ln(x/y) is at least x − y.

**Proof.** The tangent bound ln t ≤ t − 1 at t = 1 follows from
exp u ≥ 1 + u with u = ln t. Apply it to y/x. Multiplication by x
and reversal of signs give x − y ≤ −x ln(y/x) = x ln(x/y).
-/
lemma information_term (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x * log (x/y) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', log_div hy.ne' hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith

/-!
**Theorem.** Relative entropy between strictly positive normalized
distributions on a finite set is nonnegative.

**Proof.** Apply the termwise inequality to each state and add. The
lower bound sums to the difference of the two total probabilities,
which is 1 − 1 = 0.
-/
theorem gibbs_inequality {ι : Type} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hn : ∑ i ∈ s, p i = 1) (hm : ∑ i ∈ s, q i = 1) :
    0 ≤ ∑ i ∈ s, p i * log (p i/q i) := by
  have h := Finset.sum_le_sum (s := s) fun i hi => information_term _ _ (hp i hi) (hq i hi)
  simpa only [Finset.sum_sub_distrib, hn, hm, sub_self] using h

/-!
**Example.** Find the mean information of a fair binary observation.

**Solution.** Each outcome has probability 1/2. Its logarithm is
−ln 2. Averaging two identical information values therefore yields
ln 2.
-/
theorem fair_bit : -((1/2)*log (1/2) + (1/2)*log (1/2)) = log 2 := by
  rw [one_div, log_inv]
  ring

/-!
**Workshop.** Derive an upper bound on information before designing a
code for N possible messages.

**Exercise.** Prove H(p) ≤ ln N for a positive distribution on a set of
positive cardinality N.

**Hint.** Compare p to qᵢ = 1/N. Check that q is normalized.

**Solution.** There are N identical weights 1/N, with sum one. The log
ratio is ln pᵢ + ln N. Its weighted sum equals −H(p) + ln N because the
pᵢ sum to one. Nonnegativity gives the upper bound.
-/
theorem maximum_entropy {ι : Type} (s : Finset ι) (p : ι → ℝ)
    (hs : 0 < (s.card : ℝ)) (hp : ∀ i ∈ s, 0 < p i)
    (hn : ∑ i ∈ s, p i = 1) : information s p ≤ log s.card := by
  have hm : ∑ _i ∈ s, (1/(s.card : ℝ)) = 1 := by
    simp [nsmul_eq_mul, hs.ne']
  have h := gibbs_inequality s p (fun _ => 1/(s.card : ℝ)) hp
    (fun _ _ => by positivity) hn hm
  have hd : (∑ i ∈ s, p i * log (p i/(1/(s.card : ℝ)))) =
      ∑ i ∈ s, (p i * log (p i) + p i * log s.card) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [log_div (hp i hi).ne' (by positivity), one_div, log_inv]
    ring
  rw [hd, Finset.sum_add_distrib, ← Finset.sum_mul, hn] at h
  unfold information
  linarith

/-!
## 4. Contact with a thermal reservoir

A small system can exchange energy with a much larger bath. The
canonical model assigns state i with energy Eᵢ the weight exp(−βEᵢ),
where β = 1/T. The sum of these weights is the partition function Z.
Dividing by Z converts each weight to a probability. Adding the same
constant to all energies should have no measurable effect.

**Scope.** A nonempty finite spectrum. The normalization argument works
even for negative β on such a spectrum. The ordering by energy requires
positive β. Independent systems have additive energies.
-/

noncomputable def weight (β E : ℝ) := exp (-β*E)
noncomputable def partition {ι : Type} (s : Finset ι) (β : ℝ) (E : ι → ℝ) :=
  ∑ i ∈ s, weight β (E i)

/-!
**Lemma.** For any real inverse temperature the partition function is
positive on a nonempty finite spectrum.

**Proof.** Each exponential is strictly positive. At least one term
occurs, so their sum is strictly positive.
-/
lemma partition_pos {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (β : ℝ) (E : ι → ℝ) : 0 < partition s β E :=
  Finset.sum_pos (fun _ _ => exp_pos _) hs

/-!
**Theorem.** The canonical probabilities sum to one.

**Proof.** Pull the common denominator out of the sum. The numerator
is the partition function itself. Its positivity permits cancellation.
-/
theorem canonical_probability {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (β : ℝ) (E : ι → ℝ) :
    (∑ i ∈ s, weight β (E i) / partition s β E) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (partition_pos s hs β E).ne'

/-!
**Example.** Which state is more likely at positive β if the energies
are a < b?

**Solution.** Multiplication by −β reverses the order and the exponential
preserves that reversed order. The weight at b is smaller, so division
by the same positive Z gives the lower probability there.
-/
theorem energy_order (a b β Z : ℝ) (h : a < b) (hb : 0 < β) (hz : 0 < Z) :
    weight β b/Z < weight β a/Z := by
  apply div_lt_div_of_pos_right _ hz
  exact exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos hb))

/-!
**Exercise.** Shift every level by c. Show that the probability attached
to any specified energy e is unchanged.

**Hint.** Factor exp(−βc) out of the sum over the shifted spectrum.

**Solution.** The exponential addition rule multiplies every weight
by the same positive factor. Distributivity gives the identical factor
in Z. Cancelling this factor proves invariance. The ratio identity
even holds algebraically when the sum is empty under Lean's division
convention. Only a nonempty spectrum gives probabilities.
-/
theorem energy_origin {ι : Type} (s : Finset ι) (β c e : ℝ) (E : ι → ℝ) :
    weight β (e+c) / partition s β (fun i => E i+c) =
      weight β e / partition s β E := by
  have h (x : ℝ) : weight β (x+c) = weight β x * weight β c := by
    unfold weight
    rw [mul_add, exp_add]
  unfold partition
  simp_rw [h]
  have hw : weight β c ≠ 0 := (exp_pos _).ne'
  rw [← Finset.sum_mul, mul_div_mul_right _ _ hw]

/-!
## 5. A fluctuation measures a response

Take a system with energies 0 and ε. Write w = exp(−βε). Its excited
state has probability w/(1 + w), so the mean energy is εw/(1 + w).
A thermometer can use this population ratio to estimate the inverse
temperature. How sensitive is that estimate?

**Scope.** Two distinct energy levels in the application, with fixed gap
ε. The formulas extend to ε = 0. The response is taken with respect to
β, with the energy spectrum held fixed.
-/

noncomputable def internalEnergy (ε β : ℝ) := ε * weight β ε / (1 + weight β ε)

/-!
**Lemma.** The derivative of w with respect to β is −εw.

**Proof.** The inner exponent has derivative −ε. By the chain rule
this multiplies the same exponential.
-/
lemma weight_rate (ε β : ℝ) :
    HasDerivAt (fun b => weight b ε) (-ε*weight β ε) β := by
  convert (((hasDerivAt_id' β).neg.mul_const ε).exp) using 1
  <;> simp [weight]
  ring

/-!
**Theorem.** The derivative of the mean energy with respect to β is
−ε²w/(1 + w)².

**Proof.** The numerator of the quotient rule is
εw′(1 + w) − εww′. The two terms involving ww′ cancel. Insert
w′ = −εw and divide by the squared partition function.
-/
theorem thermal_response (ε β : ℝ) :
    HasDerivAt (internalEnergy ε) (-(ε^2)*weight β ε/(1+weight β ε)^2) β := by
  have h := weight_rate ε β
  have hw : 0 < weight β ε := exp_pos _
  have h₁ : 1 + weight β ε ≠ 0 := by positivity
  unfold internalEnergy
  convert (h.const_mul ε).div (h.const_add 1) h₁ using 1
  ring

/-!
**Example.** Set β = 0 and gap ε = 6. Find the mean and its derivative.

**Solution.** Both weights are one, giving mean 3. The derivative is
−36/4 = −9, showing the local direction of change as β increases.
-/
theorem unbiased_levels :
    internalEnergy 6 0 = 3 ∧ HasDerivAt (internalEnergy 6) (-9) 0 := by
  constructor
  · norm_num [internalEnergy, weight]
  · convert thermal_response 6 0 using 1
    norm_num [weight]

/-!
**Exercise.** Show that for any positive excited-state weight w the
second moment minus the squared mean is ε²w/(1 + w)². Compare this
with the response.

**Hint.** The second moment is ε² times the excited-state probability.

**Solution.** Bring the difference to denominator (1 + w)². The two
terms in w² cancel and ε²w remains. With the canonical value of w this
is the negative of the derivative just proved.
-/
theorem binary_variance (ε w : ℝ) (hw : 0 < w) :
    ε^2*w/(1+w) - (ε*w/(1+w))^2 = ε^2*w/(1+w)^2 := by
  have h : 1+w ≠ 0 := by positivity
  field_simp
  ring

/-!
## 6. Work, heat and a free-energy test

The energy U of a closed system changes by heat received Q minus work
delivered W. A bath at fixed T loses entropy Q/T. The second law for
system and bath requires the change in system entropy S to be at least
Q/T. The Helmholtz free energy F = U − TS combines these two balances.

**Scope.** Positive fixed bath temperature, no particle exchange and all
work included. For an engine with two baths we apply the entropy balance
to a complete cycle. Heat rejected to the cold bath is then counted as
a positive magnitude.
-/

/-!
**Lemma.** The excess of the free-energy decrease over work output
equals T times the total entropy increase.

**Proof.** Substitute U₁ − U₀ = Q − W into F₀ − F₁ − W. The work terms
cancel, leaving T(S₁ − S₀) − Q. Factor out T.
-/
lemma lost_work (T U₀ U₁ S₀ S₁ Q W : ℝ) (ht : 0 < T)
    (energy : U₁-U₀ = Q-W) :
    (U₀-T*S₀) - (U₁-T*S₁) - W = T*(S₁-S₀-Q/T) := by
  rw [mul_sub, mul_div_cancel₀ _ ht.ne']
  linarith

/-!
**Theorem.** Work output cannot exceed the decrease in free energy.

**Proof.** The second law makes the total entropy change nonnegative.
Multiplication by positive T keeps it nonnegative. The lemma identifies
this product as the gap between the proposed bound and actual output.
-/
theorem work_bound (T U₀ U₁ S₀ S₁ Q W : ℝ) (ht : 0 < T)
    (energy : U₁-U₀ = Q-W) (entropy : Q/T ≤ S₁-S₀) :
    W ≤ (U₀-T*S₀) - (U₁-T*S₁) := by
  apply sub_nonneg.mp
  rw [lost_work T U₀ U₁ S₀ S₁ Q W ht energy]
  exact mul_nonneg ht.le (sub_nonneg.mpr entropy)

/-!
**Example.** A body loses 12 energy units while its entropy rises by
2 at T = 3. Find the free-energy decrease.

**Solution.** Subtracting TS contributes a further decrease of 6.
Together with the loss of 12, this gives a decrease of 18.
-/
theorem work_budget (U S : ℝ) :
    (U-3*S) - ((U-12)-3*(S+2)) = 18 := by
  ring

/-!
**Exercise.** An engine absorbs H from a hot bath at temperature a and
rejects C to a cold bath at temperature b. Prove that entropy balance
implies efficiency at most 1 − b/a.

**Hint.** Start with H/a ≤ C/b and multiply through by ab.

**Solution.** Rearranging gives Hb ≤ Ca. Divide by Ha to see that
C/H ≥ b/a. Since work per cycle is H − C, dividing it by H yields
the desired bound. The inequality itself needs only positive H, a and b.
-/
theorem cycle_efficiency (H C a b : ℝ) (hh : 0 < H) (ha : 0 < a)
    (hb : 0 < b) (entropy : H/a ≤ C/b) : (H-C)/H ≤ 1-b/a := by
  field_simp at entropy ⊢
  linarith

/-!
## 7. A gas in a box

Many molecules share a volume V at temperature T. In an ideal classical
gas each particle contributes one factor V to the partition function.
At fixed T the volume-dependent part of ln Z is therefore N ln V in
a fixed reference volume unit. Pressure is T times the derivative of
ln Z with respect to V. Interactions modify the equation of state.

**Scope.** Positive volume, fixed particle count N represented as a
real scalar, and classical equilibrium. For a dilute interacting gas we
use the truncated model P = Tρ(1 + Bρ), where ρ is number density and
B is a temperature-dependent coefficient.
-/

/-!
**Lemma.** The volume derivative of N ln V + C is N/V.

**Proof.** The constant C contributes zero. Multiply the derivative
1/V of the logarithm by the fixed particle count.
-/
lemma volume_rate (N V C : ℝ) (hv : 0 < V) :
    HasDerivAt (fun x => N*log x + C) (N/V) V := by
  simpa only [div_eq_mul_inv] using ((hasDerivAt_log hv.ne').const_mul N).add_const C

/-!
**Theorem.** If pressure is T times the volume derivative of the model
ln Z, then PV = NT.

**Proof.** Substitute the derivative N/V. Since the volume is positive,
multiplication by V cancels the denominator and leaves NT.
-/
theorem gas_pressure (N V C P T : ℝ) (hv : 0 < V)
    (pressure : P = T * deriv (fun x => N*log x+C) V) : P*V = N*T := by
  rw [pressure, (volume_rate N V C hv).deriv]
  field_simp

/-!
**Example.** At density 1/5, temperature 10 and B = −1/2, compare
the pressure to its ideal value.

**Solution.** The ideal product is 2. Multiplication by the correction
factor 1 − 1/10 gives 9/5.
-/
theorem dilute_sample :
    (10 : ℝ)*(1/5) = 2 ∧ (10 : ℝ)*(1/5)*(1+(-1/2)*(1/5)) = 9/5 := by
  norm_num

/-!
**Exercise.** Prove that doubling ρ at fixed T and B quadruples the
signed difference from the ideal pressure at that density.

**Hint.** First subtract Tρ.

**Solution.** Only TBρ² remains after subtraction. Replacing ρ with
2ρ multiplies this monomial by four.
-/
theorem density_correction (ρ T B : ℝ) :
    T*(2*ρ)*(1+B*(2*ρ))-T*(2*ρ) = 4*(T*ρ*(1+B*ρ)-T*ρ) := by
  ring

/-!
## 8. Filling a quantum level

A particle reservoir fixes the chemical potential μ. For a single level
of energy ε, each added particle carries relative weight
r = exp(−β(ε − μ)). A fermionic mode allows occupations zero and one.
A bosonic mode allows every nonnegative integer. The respective mean
occupations in the grand canonical model are r/(1 + r) and r/(1 − r).
The bosonic expression requires r < 1 for the geometric weights to decay.

**Scope.** One noninteracting mode. We take the occupation formulas
as inputs and study the exact consequences of their denominators.
-/

noncomputable def fermi (r : ℝ) := r/(1+r)
noncomputable def bose (r : ℝ) := r/(1-r)

/-!
**Lemma.** A positive weight gives a fermionic mean strictly between
zero and one.

**Proof.** Both numerator and denominator are positive. The numerator
is smaller than the denominator by exactly one.
-/
lemma exclusion (r : ℝ) (hr : 0 < r) : 0 < fermi r ∧ fermi r < 1 := by
  unfold fermi
  exact ⟨by positivity, (div_lt_one (by positivity : 0 < 1+r)).mpr (by linarith)⟩

/-!
**Theorem.** For 0 < r < 1, the bosonic occupation exceeds the
fermionic occupation by 2r²/(1 − r²).

**Proof.** Both denominators are positive. Bringing the fractions to
the common denominator (1 − r)(1 + r) leaves r(1 + r) − r(1 − r)
upstairs, equal to 2r². This quotient is strictly positive.
-/
theorem occupation_gap (r : ℝ) (hr : 0 < r) (h : r < 1) :
    bose r - fermi r = 2*r^2/(1-r^2) ∧ fermi r < bose r := by
  have hm : 0 < 1-r := by linarith
  have hp : 0 < 1+r := by positivity
  have hf : 1-r^2 = (1-r)*(1+r) := by ring
  have e : bose r - fermi r = 2*r^2/(1-r^2) := by
    unfold bose fermi
    rw [hf]
    field_simp
    ring
  refine ⟨e, sub_pos.mp ?_⟩
  rw [e, hf]
  positivity

/-!
**Example.** Evaluate the occupations at r = 1/2.

**Solution.** Divide 1/2 by 3/2 for fermions and by 1/2 for bosons.
The resulting means are 1/3 and 1.
-/
theorem half_weight : fermi (1/2) = 1/3 ∧ bose (1/2) = 1 := by
  norm_num [fermi, bose]

/-!
**Exercise.** For any prescribed positive target M exhibit a weight
strictly between zero and one with bosonic mean M.

**Hint.** Solve M(1 − r) = r.

**Solution.** Rearranging gives M = (1 + M)r. Thus r = M/(1 + M)
lies between zero and one by the fermionic bound. Substitution into
the bosonic formula returns M.
-/
theorem occupation_target (M : ℝ) (h : 0 < M) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ bose r = M := by
  obtain ⟨hp, hl⟩ := exclusion M h
  refine ⟨fermi M, hp, hl, ?_⟩
  unfold bose
  rw [div_eq_iff (sub_ne_zero.mpr hl.ne')]
  unfold fermi
  field_simp
  ring

/-!
## 9. How an ordered state appears

An order parameter m measures a collective preference for one of two
orientations. The symmetric state has m = 0. A simple Landau free
energy assigns a cost a m² + b m⁴. The coefficient a changes sign as
temperature varies. Positive b penalizes large deviations.

**Scope.** A spatially uniform scalar order parameter. We minimize a
specified polynomial on the real line. We make no assumption that this
polynomial describes fluctuations near every critical point.
-/

noncomputable def landau (a b m : ℝ) := a*m^2 + b*m^4

/-!
**Lemma.** The cost is invariant under reversing the orientation.

**Proof.** Both powers of m are even, so neither term changes sign.
-/
lemma reversal (a b m : ℝ) : landau a b (-m) = landau a b m := by
  unfold landau
  ring

/-!
**Theorem.** When a ≥ 0 and b > 0, every nonzero m is more costly than
the symmetric state.

**Proof.** The quadratic term is nonnegative. The quartic term is
strictly positive because m is nonzero. Their sum is therefore greater
than the value zero at the origin.
-/
theorem disordered (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hm : m ≠ 0) :
    landau a b 0 < landau a b m := by
  unfold landau
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), mul_zero,
    add_zero]
  positivity

/-!
**Example.** For a = −8 and b = 1 compare the states 0, 2 and −2.

**Solution.** Zero has cost zero. Each nonzero state has cost
−8 times 4 plus 16, giving −16. Reversal symmetry keeps the pair tied.
-/
theorem ordered_pair :
    landau (-8) 1 0 = 0 ∧ landau (-8) 1 2 = -16 ∧ landau (-8) 1 (-2) = -16 := by
  norm_num [landau]

/-!
**Workshop.** Classify the minimizing pair without solving a cubic.

**Exercise.** Suppose a = −2bu² and b > 0. Show that the excess cost
over the state u is nonnegative, with equality exactly at u and −u.

**Hint.** Factor the energy difference as a square of a difference
of squares.

**Solution.** Expansion gives b(m² − u²)². A positive factor times a
square is nonnegative. Equality requires m² = u², which over the reals
means m = u or m = −u. At u = 0 these two solutions coincide.
-/
theorem minima (m u b : ℝ) (hb : 0 < b) :
    landau (-2*b*u^2) b u ≤ landau (-2*b*u^2) b m ∧
    (landau (-2*b*u^2) b m = landau (-2*b*u^2) b u ↔ m = u ∨ m = -u) := by
  have h : landau (-2*b*u^2) b m - landau (-2*b*u^2) b u =
      b*(m^2-u^2)^2 := by unfold landau; ring
  constructor
  · apply sub_nonneg.mp
    rw [h]
    exact mul_nonneg hb.le (sq_nonneg _)
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hb.ne', sq_eq_zero_iff,
      sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-!
## 10. The smallest magnetic interaction

Two spins s and t take values ±1. A bond contributes energy −Jst.
For J > 0 the aligned states are favoured. In zero applied field
there are two aligned and two opposed states. Their individual weights
are a = exp(βJ) and b = exp(−βJ) respectively.

**Scope.** An exact two-spin calculation. The average product measures
correlation. Ordering of an infinite lattice requires a separate limit.
-/

/-!
**Lemma.** Reversing both spins preserves the bond energy.

**Proof.** The two sign changes cancel in the product.
-/
lemma bond_flip (J s t : ℝ) : -J*(-s)*(-t) = -J*s*t := by ring

/-!
**Theorem.** For positive weights a and b the mean spin product is
(a − b)/(a + b).

**Proof.** The aligned states contribute +a twice and the opposed
states contribute −b twice. Divide their sum by the total weight
2a + 2b and cancel the common factor two.
-/
theorem pair_correlation (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a+a-b-b)/(2*a+2*b) = (a-b)/(a+b) := by
  rw [← mul_add]
  field_simp
  ring

/-!
**Example.** The aligned microstates each have weight three and each
opposed state has weight one. Determine the probability of alignment and
the correlation.

**Solution.** Six units of the total eight favour alignment. Their
probability is 3/4. Subtract the remaining probability 1/4 to obtain
correlation 1/2.
-/
theorem magnet_sample : (6 : ℝ)/8 = 3/4 ∧ (3-1 : ℝ)/(3+1) = 1/2 := by
  norm_num

/-!
**Exercise.** Prove the correlation is positive whenever βJ > 0.

**Hint.** Compare exp x and exp(−x) directly.

**Solution.** If x = βJ is positive then −x < x. Strict monotonicity
of exp makes the numerator positive. The denominator is the sum of
two positive exponentials.
-/
theorem aligned (x : ℝ) (h : 0 < x) : 0 < (exp x-exp (-x))/(exp x+exp (-x)) := by
  exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by positivity)

/-!
## 11. Relaxation of a binary population

Suppose a particle jumps from state zero to state one with rate a and
returns with rate b. The occupation probability p increases by incoming
flux a(1 − p) and decreases by outgoing flux bp. A stationary distribution
has equal incoming and outgoing fluxes. A time-dependent imbalance
measures how far the system is from equilibrium.

**Scope.** Constant nonnegative transition rates with a positive total
in the probability model. The algebra of stationarity only requires a
nonzero total rate. The proposed trajectory is verified directly.
-/

/-!
**Lemma.** Stationarity is equivalent to p = a/(a + b) for nonzero
total rate.

**Proof.** Expand a(1 − p) = bp and collect the terms in p to get
a = (a + b)p. Divide by the total rate. Multiplication reverses the
argument.
-/
lemma balance (a b p : ℝ) (h : a+b ≠ 0) :
    a*(1-p) = b*p ↔ p = a/(a+b) := by
  rw [eq_div_iff h]
  constructor <;> intro he <;> linarith

/-!
**Theorem.** If q is a stationary occupation then
p(t) = q + (p₀ − q) exp(−(a + b)t) solves the rate equation.

**Proof.** Differentiating gives −(a + b) times the exponential
deviation. The right side a(1 − p) − bp splits into the stationary
part a(1 − q) − bq, which vanishes, and exactly the same multiple of
the deviation.
-/
theorem relaxation (a b q p₀ t : ℝ) (h : a*(1-q) = b*q) :
    HasDerivAt (fun s => q+(p₀-q)*exp (-(a+b)*s))
      (a*(1-(q+(p₀-q)*exp (-(a+b)*t))) - b*(q+(p₀-q)*exp (-(a+b)*t))) t := by
  have hd := ((hasDerivAt_id' t).const_mul (-(a+b))).exp
  convert (hd.const_mul (p₀-q)).const_add q using 1
  linear_combination h

/-!
**Example.** If a = 2 and b = 3, find the common stationary flux and
the stationary occupation.

**Solution.** The occupation is 2/5. There is probability 3/5 available
for entering, giving incoming flux 6/5. Multiplying 2/5 by three gives
the same outgoing flux.
-/
theorem stationary_flux :
    (2 : ℝ)/(2+3) = 2/5 ∧ (2 : ℝ)*(1-2/5) = 6/5 ∧ (3 : ℝ)*(2/5) = 6/5 := by
  norm_num

/-!
**Exercise.** If the total rate r is positive, find how long it takes
for an arbitrary initial deviation d to halve.

**Hint.** Set rt equal to ln 2.

**Solution.** At t = ln 2/r, the exponent becomes −ln 2. Its exponential
is the reciprocal of two. Multiplication by d therefore gives d/2.
-/
theorem half_life (r d : ℝ) (hr : 0 < r) :
    d*exp (-r*(log 2/r)) = d/2 := by
  rw [neg_mul, mul_div_cancel₀ _ hr.ne', exp_neg, exp_log (by norm_num : (0:ℝ)<2)]
  ring

/-!
## 12. A random walk as a diffusion model

At each time step a particle moves a distance h right or left with
equal probability. Conditional on its present location x, the next
reading is either x + h or x − h. An expectation is an average over
these alternatives. Squared displacement is particularly informative
because the direction cancels in the mean.

**Scope.** Unbiased motion in one dimension from the origin. The
conditional averages motivate the recurrence for the ensemble second
moment. The recurrence is an explicit assumption of the induction proof.
-/

/-!
**Lemma.** The conditional mean position is x and the conditional mean
square is x² + h².

**Proof.** In the first average, h cancels with −h. In the second, the
mixed terms 2xh and −2xh cancel, leaving two copies of x² + h² before
division by two.
-/
lemma walk_step (x h : ℝ) :
    ((x+h)+(x-h))/2 = x ∧ ((x+h)^2+(x-h)^2)/2 = x^2+h^2 := by
  constructor <;> ring

/-!
**Theorem.** If the ensemble second moment starts at zero and increases
by h² per step, it equals nh² after every natural number n of steps.

**Proof.** At n = 0 both sides vanish. Assume that n steps give nh².
The recurrence adds h² for the next step, giving (n + 1)h². Induction
therefore proves the formula at all nonnegative integer times.
-/
theorem walk_moment (M : ℕ → ℝ) (h : ℝ) (hz : M 0 = 0)
    (hs : ∀ n, M (n+1) = M n + h^2) (n : ℕ) : M n = (n : ℝ)*h^2 := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [hs, ih, Nat.cast_succ]
    ring

/-!
**Example.** A walk takes 400 steps each of length 1/10. Determine the
mean square and the positive root used as a typical distance.

**Solution.** Each step contributes 1/100. The sum is four, whose
positive square root is two.
-/
theorem diffusion_scale :
    (400 : ℝ)*(1/10)^2 = 4 ∧ (2 : ℝ)^2 = 4 ∧ 0 < (2 : ℝ) := by
  norm_num

/-!
**Exercise.** Each step takes positive time τ. Set D = h²/(2τ).
Express the second moment after n steps in terms of D and elapsed time.

**Hint.** The elapsed time is nτ.

**Solution.** Substitute D into 2D(nτ). The factors of two and τ cancel,
leaving nh². This gives the diffusion law in one spatial dimension at
the sampling times.
-/
theorem diffusion_law (h τ : ℝ) (n : ℕ) (ht : 0 < τ) :
    (n : ℝ)*h^2 = 2*(h^2/(2*τ))*(n*τ) := by
  field_simp

/-!
## 13. From microscopic drift to conductivity

A carrier with signed charge q in electric field E feels force qE.
The Drude model replaces collisions by a mean drag mv/τ, where m is
mass, v is mean velocity and τ is relaxation time. The current density
is nqv for carrier density n. The same current can arise from negative
carriers moving left or positive carriers moving right.

**Scope.** One-dimensional steady transport with constant parameters.
We take the balance between drag and applied force as a physical input.
The final exercise also includes a diffusion term in the particle flux.
-/

/-!
**Lemma.** At force balance the velocity is qEτ/m.

**Proof.** Multiply qE = mv/τ by the positive relaxation time. Then
divide by the positive mass to isolate the signed velocity.
-/
lemma drift (q E m v τ : ℝ) (hm : 0 < m) (ht : 0 < τ)
    (law : q*E = m*v/τ) : v = q*E*τ/m := by
  rw [eq_div_iff ht.ne'] at law
  rw [eq_div_iff hm.ne']
  linear_combination -law

/-!
**Theorem.** Current density is proportional to field with coefficient
nq²τ/m. The coefficient is nonnegative for nonnegative density.

**Proof.** Replace v in nqv by the drift formula. The two factors of q
form a square. The density and square are nonnegative and both τ and m
are positive, giving the asserted sign.
-/
theorem conductivity (n q E m v τ : ℝ) (hn : 0 ≤ n) (hm : 0 < m) (ht : 0 < τ)
    (law : q*E = m*v/τ) : n*q*v = n*q^2*τ/m*E ∧ 0 ≤ n*q^2*τ/m := by
  rw [drift q E m v τ hm ht law]
  exact ⟨by ring, by positivity⟩

/-!
**Example.** For density 4, charge −2, relaxation time 3 and mass 6,
find the coefficient and current in field 5.

**Solution.** The squared charge is 4, giving 4 times 4 times 3 divided
by 6, or 8. Multiplication by the field gives current density 40.
-/
theorem carrier_data :
    (4 : ℝ)*(-2)^2*3/6 = 8 ∧ (4 : ℝ)*(-2)^2*3/6*5 = 40 := by
  norm_num

/-!
**Workshop.** Infer a density gradient from a zero-flux measurement.

**Exercise.** A particle flux is nv − Dg, where g is the spatial rate
of change of density. Suppose D = Tτ/m, the drift formula holds and
the flux vanishes. Determine g when T, τ and m are positive.

**Hint.** Eliminate the common ratio τ/m before dividing by temperature.

**Solution.** Substituting both formulas gives
nqEτ/m = Tτg/m. Multiplication by m and division by τ give nqE = Tg.
Dividing by T yields a gradient independent of the collision time.
-/
theorem zero_flux (n q E m v D g T τ : ℝ) (hm : 0 < m) (ht : 0 < τ)
    (hT : 0 < T) (hd : D = T*τ/m) (hv : v = q*E*τ/m)
    (hf : n*v-D*g = 0) : g = n*q*E/T := by
  rw [hd, hv] at hf
  rw [eq_div_iff hT.ne']
  field_simp at hf
  have h : (g*T-n*q*E)*τ = 0 := by linear_combination -hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ht.ne')

end StatisticalMechanics
