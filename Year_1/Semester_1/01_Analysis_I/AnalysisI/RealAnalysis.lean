import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory
open scoped Topology NNReal

namespace AnalysisI.RealAnalysis

/-!
# 01. Errors as intervals

A number rounded to two decimals comes with a promise about an interval.
Write |x| for the larger of x and its opposite. Then |x − a| measures how
far x lies from the proposed value a. A tolerance is an upper bound on this
distance. Translating between distances and inequalities lets us combine
the promises made by several approximations.

**Scope.** We work over the ordered field of real numbers. All bounds are
deterministic. Equality at an endpoint is allowed.
-/

/-!
**Lemma.** An error at most r about a is equivalent to membership in
the closed interval from a − r to a + r.

**Proof.** The absolute value of x − a is at most r exactly when both
x − a and its negative are at most r. Move a across each inequality.
Reversing the moves proves the converse, even when r is negative.
-/
lemma error_band (x a r : ℝ) :
    |x - a| ≤ r ↔ x ∈ Icc (a - r) (a + r) := by
  rw [abs_le, mem_Icc]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

/-!
**Theorem.** If the errors in x and y about a and b are at most r and s,
respectively, then the error of their sum about a + b is at most r + s.

**Proof.** Write the total error as the sum of the two signed errors.
Taking absolute values can destroy cancellation, so the triangle inequality
bounds the result by the sum of the individual absolute values. Insert the
two given bounds.
-/
theorem sum_budget {x y a b r s : ℝ} (hx : |x - a| ≤ r) (hy : |y - b| ≤ s) :
    |(x + y) - (a + b)| ≤ r + s := by
  rw [show (x + y) - (a + b) = x - a + (y - b) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

/-!
**Example.** Each term can be off by its entire allowance at once.
For positive errors 1 and 2, the sum is off by exactly 3.

**Proof.** Substitute a + 1 and b + 2. Both reference values cancel,
leaving the absolute value of 3, which is 3.
-/
theorem simultaneous_errors (a b : ℝ) :
    |(a + 1 + (b + 2)) - (a + b)| = 3 := by
  rw [show a + 1 + (b + 2) - (a + b) = 3 by ring]
  norm_num

/-!
**Exercise.** Both x and y approximate the same a within r. How far
apart can they be?

**Hint.** Use the two ends of the interval in opposite orders.

**Solution.** The largest possible x is a + r and the smallest possible
y is a − r. Subtracting gives an upper bound of 2r for x − y. Swap
x and y for the lower bound. Combining them bounds the distance by 2r.
-/
theorem common_target {x y a r : ℝ} (hx : |x - a| ≤ r) (hy : |y - a| ≤ r) :
    |x - y| ≤ 2 * r := by
  obtain ⟨h₁, h₂⟩ := (error_band x a r).mp hx
  obtain ⟨h₃, h₄⟩ := (error_band y a r).mp hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-!
# 02. Approaching a least upper bound

An upper bound of a set S is a number at least as large as every member.
A least upper bound, or supremum, is an upper bound below every other
upper bound. Completeness of the reals says that every nonempty set
bounded above has such a number. In Lean, sSup names this value, and
BddAbove records that some upper bound exists.

**Scope.** Use completeness as a property of the real line. We do not
construct the reals. An empty set or an unbounded set falls outside the
supremum arguments below.
-/

/-!
**Lemma.** If all members of a nonempty set S lie between a and b, its
supremum lies between a and b too.

**Proof.** The right endpoint bounds S and hence bounds the least upper
bound. Select any member of S. It lies above a and below the supremum,
which proves the other inequality.
-/
lemma bracket_sup {S : Set ℝ} {a b : ℝ} (hne : S.Nonempty)
    (h : ∀ x ∈ S, x ∈ Icc a b) : sSup S ∈ Icc a b := by
  have hb : BddAbove S := ⟨b, fun x hx => (h x hx).2⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨(h x hx).1.trans (le_csSup hb hx),
    csSup_le ⟨x, hx⟩ (fun y hy => (h y hy).2)⟩

/-!
**Theorem.** For every positive tolerance e a nonempty, bounded-above
set S has a member x with zero ≤ sup S − x and sup S − x strictly below e.

**Proof.** Decreasing the supremum by e produces a number strictly below
the least upper bound. This smaller number fails to bound S, so some x
exceeds it. The original upper bound still dominates x. Subtract x from
the two bounds to finish.
-/
theorem near_sup {S : Set ℝ} (hne : S.Nonempty) (hb : BddAbove S)
    {e : ℝ} (he : 0 < e) :
    ∃ x ∈ S, 0 ≤ sSup S - x ∧ sSup S - x < e := by
  obtain ⟨x, hx, hgt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) he)
  exact ⟨x, hx, sub_nonneg.mpr (le_csSup hb hx), by linarith⟩

/-!
**Example.** The supremum of all reals strictly below b equals b, even
though the set excludes b.

**Proof.** The set contains b − 1 and is bounded above by b. If the
supremum were smaller, its midpoint with b would belong to the set and
exceed the supremum. That is impossible.
-/
theorem open_ray_sup (b : ℝ) : sSup (Iio b) = b := by
  have hb : BddAbove (Iio b) := ⟨b, fun _ hx => le_of_lt hx⟩
  have hn : (Iio b).Nonempty := ⟨b - 1, mem_Iio.mpr (sub_lt_self b zero_lt_one)⟩
  apply le_antisymm (csSup_le hn (fun _ hx => le_of_lt hx))
  by_contra! h
  have hm : (sSup (Iio b) + b) / 2 ∈ Iio b := by
    rw [mem_Iio]
    linarith
  linarith [le_csSup hb hm]

/-!
**Exercise.** Suppose S is contained in T, S is nonempty and T is
bounded above. Compare their suprema.

**Hint.** Find one upper bound for S by looking at T.

**Solution.** Every member of S is a member of T and hence at most
sup T. Thus sup T bounds S. Minimality of sup S gives sup S ≤ sup T.
-/
theorem sup_inclusion {S T : Set ℝ} (h : S ⊆ T) (hn : S.Nonempty)
    (hb : BddAbove T) : sSup S ≤ sSup T :=
  csSup_le hn (fun _ hx => le_csSup hb (h hx))

/-!
# 03. The quantifiers in a limit

A sequence u assigns a real number to each natural number starting at zero.
It tends to a if, for every positive e, some cutoff N makes the distance
from u n to a strictly smaller than e for every n ≥ N. Lean writes this
as Tendsto u atTop (𝓝 a). The symbol 𝓝 refers to neighborhoods and atTop
means that only the tail of the sequence matters.

**Scope.** All limits in this chapter are finite. A cutoff may depend
on the tolerance. It must work for every later term.
-/

/-!
**Lemma.** A sequence eventually equal to a has limit a.

**Proof.** Given any positive e, choose the index after which equality
holds. Each later term has distance zero from a, less than e.
-/
lemma tail_constant {u : ℕ → ℝ} {a : ℝ} (N : ℕ) (h : ∀ n ≥ N, u n = a) :
    Tendsto u atTop (𝓝 a) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro e he
  exact ⟨N, fun n hn => by rw [h n hn, dist_self]; exact he⟩

/-!
**Theorem.** A real sequence has at most one limit.

**Proof.** Suppose the two proposed limits have positive distance d.
Use tolerance d divided by two for each limit. At the larger cutoff
one term is strictly closer than d divided by two to both limits.
The triangle inequality then makes d strictly smaller than itself.
-/
theorem one_limit {u : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto u atTop (𝓝 b)) : a = b := by
  by_contra h
  have hd := half_pos (dist_pos.mpr h)
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp ha _ hd
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hb _ hd
  have hl := hi (max i j) (le_max_left _ _)
  have hr := hj (max i j) (le_max_right _ _)
  linarith [dist_triangle_left a b (u (max i j))]

/-!
**Theorem.** If u tends to a and v tends to b, their sum tends to a + b.

**Proof.** Split a positive error budget into two equal parts. Take the
larger of the cutoffs supplied by the two sequences. Beyond it, each
distance is strictly smaller than half the budget. The error of the sum
is at most their sum by the first chapter, so it fits the budget.
-/
theorem add_limits {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n + v n) atTop (𝓝 (a + b)) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro e he
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp hu _ (half_pos he)
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hv _ (half_pos he)
  refine ⟨max i j, ?_⟩
  intro n hn
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
  have hx := hi n h₁
  have hy := hj n h₂
  rw [Real.dist_eq] at hx hy ⊢
  exact lt_of_le_of_lt (sum_budget le_rfl le_rfl) (by linarith)

/-!
**Workshop.** Suppose u n lies between a and a + 1 divided by n + 1,
where the fraction means 1 / (n + 1). Prove convergence without a formula
for u.

**Hint.** Follow the two edges of the shrinking interval.

**Solution.** The left edge is constant. By the Archimedean property,
n + 1 eventually exceeds any chosen positive reciprocal 1 / e, so the
fraction tends to zero. Adding a gives a second edge tending to a.
Once both edges lie in the same open tolerance interval, u n lies there too.
-/
theorem shrinking_cage {u : ℕ → ℝ} (a : ℝ) (hl : ∀ n, a ≤ u n)
    (hr : ∀ n, u n ≤ a + 1 / ((n : ℝ) + 1)) : Tendsto u atTop (𝓝 a) := by
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hb : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    simpa only [add_zero] using add_limits ha
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb hl hr

/-!
# 04. Finding a limit before knowing its value

A sequence is monotone increasing in the weak sense if later terms never
decrease. A sequence is Cauchy if each positive tolerance eventually
bounds the distance between any two terms in its tail. This second test
requires no proposed limit.

**Scope.** Completeness of the real line is essential to the existence
claims. The Cauchy test alone would fail to produce a rational limit
for rational approximations to the square root of two.
-/

/-!
**Theorem.** An increasing real sequence bounded above tends to the
supremum of its range.

**Proof.** Let s be that supremum. For positive e the preceding approximation
theorem gives a term within e below s. Every later term is at least as
large and cannot exceed s. Its distance to s therefore remains below e.
-/
theorem rising_limit {u : ℕ → ℝ} (hu : Monotone u) (hb : BddAbove (range u)) :
    Tendsto u atTop (𝓝 (sSup (range u))) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨_, ⟨i, rfl⟩, _, hi⟩ := near_sup (range_nonempty u) hb he
  refine ⟨i, ?_⟩
  intro j hj
  have hj' := le_csSup hb (mem_range_self (f := u) j)
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj')]
  linarith [hu hj]

/-!
**Lemma.** Every convergent real sequence is Cauchy.

**Proof.** Given e, choose a tail in which every term lies within e / 2
of the limit. Connect any two terms through the limit. The sum of the two
distances is strictly smaller than e.
-/
lemma tail_pairs {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    CauchySeq u := by
  apply Metric.cauchySeq_iff.mpr
  intro e he
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp hu _ (half_pos he)
  refine ⟨i, fun m hm n hn => ?_⟩
  linarith [hi m hm, hi n hn, dist_triangle_right (u m) (u n) a]

/-!
**Exercise.** An increasing sequence has all terms at most 5. Show that
it passes the Cauchy test.

**Hint.** Use the bound to construct a limit, then forget its value.

**Solution.** The number 5 bounds every element of the range. The
increasing sequence therefore converges to the supremum of this range.
Apply the preceding lemma to obtain the pairwise tail estimates.
-/
theorem ceiling_five {u : ℕ → ℝ} (hu : Monotone u) (h : ∀ n, u n ≤ 5) :
    CauchySeq u := by
  apply tail_pairs (rising_limit hu ?_)
  exact ⟨5, by rintro _ ⟨n, rfl⟩; exact h n⟩

/-!
**Theorem.** A Cauchy sequence of real numbers has exactly one limit.

**Proof.** Completeness supplies existence. To see the mechanism, a
Cauchy tail of diameter at most one is bounded. Bisect a closed interval containing that tail and keep a half containing infinitely many terms. Repeating gives nested intervals shrinking to a point by completeness. Choosing increasing indices in them produces a convergent subsequence. The pairwise estimates
bring every sufficiently late term close to a sufficiently late member
of that subsequence. Thus the whole sequence has the same limit.
The uniqueness argument of Chapter 3 excludes every other value.
-/
theorem cauchy_unique {u : ℕ → ℝ} (hu : CauchySeq u) :
    ∃! a, Tendsto u atTop (𝓝 a) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu
  exact ⟨a, ha, fun _ hb => one_limit hb ha⟩


/-!
# 05. A series with a visible remainder

For a sequence of terms, the first n terms have indices zero through
n − 1. Their sum is the nth partial sum. A series converges when the
partial sums approach a finite limit. Lean's HasSum for a real series
uses the stronger condition of convergence over finite subsets. They
agree for the nonnegative terms used in the basic geometric series here.

**Scope.** The ratio r is real, nonnegative and strictly below one when
we sum infinitely many powers. Finite identities require no such restriction.
-/

/-!
**Lemma.** Multiplying the sum of the first n powers of r by 1 − r
gives 1 − r raised to the nth power, that is, 1 − rⁿ.

**Proof.** The identity starts at n = 0 with two zeros. Adding the term
rⁿ adds rⁿ − rⁿ⁺¹ to the product. This cancels the last negative term in
1 − rⁿ and leaves exactly the required next expression.
-/
lemma geometric_cut (r : ℝ) (n : ℕ) :
    (1 - r) * (∑ k ∈ Finset.range n, r ^ k) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-!
**Theorem.** For a nonnegative ratio r strictly below one, the powers
of r starting at exponent zero sum to the reciprocal of 1 − r.

**Proof.** The powers decrease and are bounded below by zero. Applying
monotone convergence to their negatives gives a limit L for the powers.
Shifting one step preserves that limit and multiplies it by r. Thus
L = rL forces L = 0. Divide the finite identity by the positive 1 − r
and take the limit. Every finite collection of indices is contained in
some initial segment, so nonnegativity gives the same sum over finite subsets.
-/
theorem geometric_limit {r : ℝ} (hl : 0 ≤ r) (hr : r < 1) :
    HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ :=
  hasSum_geometric_of_lt_one hl hr

/-!
**Example.** A sequence of payments starting at 6 and halving on every
step has total 12.

**Proof.** Substitute one half into the geometric sum. Its denominator
is one half, so the sum of the powers is 2. Multiply every term and the
sum by 6. This is valid because multiplication by a fixed scalar
commutes with finite sums and with passage to the limit.
-/
theorem half_payments : HasSum (fun n : ℕ => 6 * ((1 : ℝ) / 2) ^ n) 12 := by
  simpa only [show (6 : ℝ) * 2 = 12 by norm_num] using hasSum_geometric_two.mul_left 6

/-!
**Exercise.** Compute the exact unpaid balance after the first n
payments, including the case n = 0.

**Hint.** Keep the powers in a single finite sum until the last step.

**Solution.** The amount paid is six times the sum of the first n
powers of one half. Multiplying the finite identity by 12 makes its
left side this very amount. Subtract the result from 12 to obtain
12 times one half to the power n.
-/
theorem unpaid (n : ℕ) :
    12 - 6 * (∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k) =
      12 * ((1 : ℝ) / 2) ^ n := by
  linarith [geometric_cut ((1 : ℝ) / 2) n]

/-!
# 06. Continuity and control of the input

Continuity at a means that for each output tolerance e there is an input
radius d such that points within d of a map within e of f a. In uniform
continuity the same d must work at all centers. We start with an explicit
radius, then pass to a limit without recomputing cutoffs.

**Scope.** Distances on the real line are absolute differences. No
differentiability assumption enters the continuity argument.
-/

/-!
**Lemma.** The function x ↦ 2x + b doubles every distance on the line.

**Proof.** In the difference of the two outputs the two copies of b
cancel. Factor out 2 and use multiplicativity of absolute value. Since
2 is positive its absolute value is itself.
-/
lemma double_distance (x y b : ℝ) :
    dist (2 * x + b) (2 * y + b) = 2 * dist x y := by
  rw [Real.dist_eq, Real.dist_eq, show 2*x+b-(2*y+b) = 2*(x-y) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-!
**Theorem.** The function x ↦ 2x + b is continuous at every a.

**Proof.** Fix e positive and choose d = e / 2. A distance strictly
below d doubles to less than e. The distance identity proves the claim
and the radius works independently of a.
-/
theorem double_continuous (a b : ℝ) : ContinuousAt (fun x => 2 * x + b) a := by
  refine Metric.continuousAt_iff.mpr ?_
  intro e he
  refine ⟨e / 2, half_pos he, ?_⟩
  intro x hx
  rw [double_distance]
  linarith

/-!
**Theorem.** For a sequence u tending to a and a function f continuous at
a, the sequence f applied to u tends to f a.

**Proof.** Feed an arbitrary positive output tolerance into the continuity
condition. Its input radius becomes the tolerance for the sequence u.
Beyond the resulting cutoff, every u n lies inside that radius and its
image lies inside the original output tolerance.
-/
theorem pass_limit {u : ℕ → ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hf : ContinuousAt f a) :
    Tendsto (fun n => f (u n)) atTop (𝓝 (f a)) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨d, hd, hfd⟩ := Metric.continuousAt_iff.mp hf e he
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp hu d hd
  exact ⟨i, fun n hn => hfd (hi n hn)⟩

/-!
**Exercise.** A sequence tends to 3. Find the limit after doubling each
term and adding 1.

**Hint.** Apply the previous two results in succession.

**Solution.** The affine map is continuous at 3. The transformed sequence
therefore tends to the value of the map at 3, which is 7.
-/
theorem calibrated_limit {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 3)) :
    Tendsto (fun n => 2 * u n + 1) atTop (𝓝 7) := by
  have h := pass_limit hu (double_continuous 3 1)
  norm_num at h
  exact h

/-!
# 07. A sign change and a missing number

The closed interval from a to b includes both endpoints. A function
continuous on that interval may be examined only from inside at an
endpoint. We ask two existence questions. Can its values skip zero?
Can a sequence of larger and larger values approach a height the
function never attains?

**Scope.** The interval is nonempty, closed and bounded. These conditions
matter for attainment. For instance, the open ray of Chapter 2 has a
supremum outside the ray.
-/

/-!
**Theorem.** A continuous real function on the interval from a to b
which starts nonpositive and ends nonnegative has a zero in the interval.

**Proof.** If the left endpoint is a zero, use it. Otherwise take the
supremum c of the points where the value is nonpositive. This set contains
a and is bounded by b. A positive value at c would give a positive
neighborhood and contradict approximation from below. A negative value
would force c below b and give a negative point to its right. Both
possibilities fail, leaving zero.
-/
theorem sign_crossing {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ c ∈ Icc a b, f c = 0 :=
  intermediate_value_Icc hab hf (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha, hb⟩)

/-!
**Example.** A real number in the interval from 1 to 2 has square 2.

**Proof.** The function x ↦ x² − 2 is continuous by the product and
subtraction rules for limits. At 1 it equals −1, and at 2 it equals 2.
Apply sign crossing and add 2 to the equation at the resulting point.
-/
theorem root_two_exists : ∃ c ∈ Icc (1 : ℝ) 2, c * c = 2 := by
  have h : Continuous (fun x : ℝ => x * x - 2) :=
    (continuous_id.mul continuous_id).sub continuous_const
  obtain ⟨c, hc, he⟩ := sign_crossing (a := 1) (b := 2)
    (by norm_num) h.continuousOn (by norm_num) (by norm_num)
  exact ⟨c, hc, sub_eq_zero.mp he⟩

/-!
**Workshop.** Strengthen the previous example to exactly one solution
in the indicated interval.

**Hint.** Factor the difference between two squares. Decide which
factor cannot vanish.

**Solution.** Let c be one of the roots just obtained. Any other root y
satisfies (y − c)(y + c) = 0. Both roots are at least 1, so their sum
is positive. The difference must vanish, and y = c.
-/
theorem root_two_unique : ∃! c : ℝ, c ∈ Icc (1 : ℝ) 2 ∧ c * c = 2 := by
  obtain ⟨c, hc, he⟩ := root_two_exists
  refine ⟨c, ⟨hc, he⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  have h : (y - c) * (y + c) = 0 := by
    rw [show (y - c) * (y + c) = y * y - c * c by ring, hy', he, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (ne_of_gt (by linarith [hc.1, hy.1] : 0 < y + c)))

/-!
**Theorem.** A continuous function on a closed bounded nonempty interval
attains a maximum there.

**Proof.** Compactness means that every open cover admits a finite
subcover. The closed interval is compact, and pulling covers back along
the function shows that its image is compact too. A compact subset of
the real line is closed and bounded. By Chapter 2 its supremum belongs
to its closure, hence to the image. Choose a preimage to obtain the maximum.
-/
theorem peak_attained {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : ∃ x ∈ Icc a b, IsMaxOn f (Icc a b) x :=
  isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hf

/-!
# 08. Linear approximation with a remainder

A derivative d at a means that f(a + h) − f(a) equals d h plus a
remainder whose ratio to h tends to zero as nonzero h tends to zero.
Lean records the assertion, including existence, as HasDerivAt f d a.
For the square function we can see the remainder exactly.

**Scope.** Differentiation here uses real increments of either sign.
The formal proofs use the product rule and uniqueness of the derivative.
-/

/-!
**Lemma.** The error in the proposed linear change 2ah for the
square function at a equals h².

**Proof.** Expand the square of a + h, subtract a², and remove both
copies of ah. The only remaining product is h times itself.
-/
lemma square_remainder (a h : ℝ) :
    (a + h) * (a + h) - a * a - 2 * a * h = h ^ 2 := by
  ring

/-!
**Theorem.** The derivative of x ↦ x times x at a is 2a.

**Proof.** The preceding remainder divided by any nonzero h equals h,
which tends to zero. This verifies the defining approximation. Lean
obtains the same linear coefficient by differentiating each factor
in turn, giving 1 times a plus a times 1.
-/
theorem square_slope (a : ℝ) :
    HasDerivAt (fun x : ℝ => x * x) (2 * a) a := by
  have hd := (hasDerivAt_id' a).mul (hasDerivAt_id' a)
  rw [one_mul, mul_one, ← two_mul] at hd
  exact hd

/-!
**Example.** The square function is continuous even at the origin,
where the derivative vanishes.

**Proof.** At zero the function increment is just h², which tends to
zero. Equivalently, differentiability gives continuity because the
linear part and the smaller remainder both tend to zero.
-/
theorem square_at_origin : ContinuousAt (fun x : ℝ => x * x) 0 :=
  (square_slope 0).continuousAt

/-!
**Exercise.** A report claims that the slope of x² at 3 is 5.
Can the report be consistent with the defining limit?

**Hint.** A difference quotient cannot have two distinct limits.

**Solution.** The calculated slope is 2 times 3, namely 6.
If 5 were also a derivative, uniqueness would give 5 = 6, an
impossible equality. The proposed report is false.
-/
theorem wrong_slope : ¬ HasDerivAt (fun x : ℝ => x * x) 5 3 := by
  intro h
  have he := h.unique (square_slope 3)
  norm_num at he

/-!
# 09. Accumulation on a finite interval

A Riemann sum multiplies each subinterval length by a sample value
inside it and adds the products. For continuous functions these sums
approach the same number as the largest length tends to zero. We use
the oriented integral, which changes sign if its endpoints are exchanged.
Lean uses its interval integral against ordinary volume.

**Scope.** Only continuous integrands occur here. On this class the
interval integral agrees with the Riemann integral. We invoke the
fundamental theorem of calculus for the passage from slope to area.
-/

/-!
**Lemma.** The integral of the constant c from a to b equals (b − a)c.

**Proof.** Factor c out of the sum of rectangle areas. The widths
telescope to b − a. This already holds before passage to a limit.
Reversing the interval negates the formula on both sides.
-/
lemma constant_area (a b c : ℝ) : (∫ _ in a..b, c) = (b - a) * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-!
**Theorem.** A continuous integrand may be integrated in two stages
from a through b to c, even if b lies outside the interval.

**Proof.** When b lies between a and c, choose partitions containing b whose mesh tends to zero. Split each one at b. The two resulting sums add to the whole, and
taking limits preserves addition. If b lies outside, the repeated
segment has opposite orientations in the two stages and cancels.
-/
theorem two_stages {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x :=
  intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)

/-!
**Theorem.** Integrating the function t ↦ 2t from a to b gives b² − a².

**Proof.** The square function has derivative 2t everywhere by Chapter 8.
This derivative is continuous and hence integrable on every finite interval.
The fundamental theorem gives the endpoint difference. One can also see
this by applying the mean value theorem to the square on each subinterval.
The resulting sampled sum telescopes exactly to the endpoint difference.
-/
theorem accumulated_slope (a b : ℝ) :
    (∫ t in a..b, 2 * t) = b * b - a * a := by
  have h : Continuous (fun t : ℝ => 2 * t) := continuous_const.mul continuous_id
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t * t) (f' := fun t => 2 * t)
    (fun t _ => square_slope t) (h.intervalIntegrable a b)

/-!
**Workshop.** The signed integral of 2t from −2 to an unknown
nonnegative endpoint b is 5. Recover the endpoint.

**Hint.** The square of the lower endpoint contributes with a minus sign.

**Solution.** The formula gives b² − 4 = 5, so b² = 9.
Factoring b² − 9 yields (b − 3)(b + 3) = 0. The second factor is positive
because b is nonnegative, so b must equal 3.
-/
theorem recover_endpoint {b : ℝ} (hb : 0 ≤ b) (h : (∫ t in (-2 : ℝ)..b, 2 * t) = 5) :
    b = 3 := by
  rw [accumulated_slope] at h
  have hz : (b - 3) * (b + 3) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (ne_of_gt (by linarith : 0 < b + 3)))


/-!
# 10. A common cutoff for a whole family

For functions F n, pointwise convergence to f gives a separate cutoff
at each input x. Uniform convergence requires a single cutoff that works
for every x once a tolerance is fixed. Think of sliding the whole graph
inside a thin band around f.

**Scope.** The domain is the entire real line. Bounds below are absolute,
including at zeros of f, where relative error would be undefined.
-/

/-!
**Lemma.** Suppose a sequence e tends to zero and the distance between
f x and F n x is at most e n for every x and n. Then F tends uniformly to f.

**Proof.** Fix a positive tolerance r. Choose a cutoff after which the
absolute value of e n is less than r. Each distance is bounded by e n,
which is at most its absolute value. No part of the cutoff depends on x.
-/
lemma uniform_envelope {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ n x, dist (f x) (F n x) ≤ e n) :
    TendstoUniformly F f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro r hr
  refine (Metric.tendsto_nhds.mp he r hr).mono ?_
  intro n hn x
  rw [Real.dist_eq, sub_zero] at hn
  exact (hb n x).trans_lt ((le_abs_self _).trans_lt hn)

/-!
**Example.** Adding one half to the power n to every output of any
function f produces a sequence converging uniformly to f.

**Proof.** The vertical displacement is independent of the input.
Its magnitude is exactly the positive geometric term. The ratio is
strictly below one, so the sequence of displacements tends to zero.
Use it as the envelope.
-/
theorem vertical_shift (f : ℝ → ℝ) :
    TendstoUniformly (fun n : ℕ => fun x => f x + ((1 : ℝ) / 2) ^ n) f atTop := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  apply uniform_envelope he
  intro n x
  rw [dist_comm, Real.dist_eq, add_sub_cancel_left,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)]

/-!
**Theorem.** A uniform limit of continuous real functions is continuous.

**Proof.** At a chosen point a, take one approximating function within
one third of the output tolerance everywhere. By continuity its own
variation near a is less than one third. Starting at f a, pass to the
approximant at a, then to the approximant at x, then back to f x.
Each of the three distances costs less than one third of the tolerance.
-/
theorem preserve_continuity {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : TendstoUniformly F f atTop) (hc : ∀ n, Continuous (F n)) : Continuous f :=
  h.continuous (Eventually.of_forall hc).frequently

/-!
**Workshop.** Suppose F tends uniformly to f and each F n vanishes at
a fixed point a. What is f a?

**Hint.** Follow the sequence of values at a only.

**Solution.** The uniform cutoff also works at a, so the values tend to
f a. The very same values form the constant zero sequence. Uniqueness
of limits identifies f a with zero.
-/
theorem keep_zero {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (a : ℝ)
    (h : TendstoUniformly F f atTop) (hz : ∀ n, F n a = 0) : f a = 0 :=
  one_limit (h.tendsto_at a) (tail_constant 0 (fun n _ => hz n))

/-!
# 11. Distance without coordinates

A metric assigns a nonnegative distance to two points. Distance is
symmetric, vanishes precisely for equal points and obeys the triangle
inequality. The open ball of radius r about p consists of points whose
distance from p is strictly below r. A set is open when each of its
points has a small open ball contained in the set.

**Scope.** X may be any metric space. None of the arguments assumes
that points can be added, subtracted or joined by straight lines.
-/

/-!
**Lemma.** Distances to a fixed landmark p differ by at most the distance
between the observers x and y.

**Proof.** Travel from x to p through y. Subtract the length of the
last leg from the triangle inequality. Exchange x and y to get the
opposite bound. The two bounds give the absolute value estimate.
-/
lemma landmark {X : Type*} [MetricSpace X] (x y p : X) :
    |dist x p - dist y p| ≤ dist x y :=
  abs_dist_sub_le x y p

/-!
**Theorem.** Measuring distance to a fixed landmark is continuous.

**Proof.** At any center choose the input radius equal to the output
tolerance. The previous estimate bounds the change in the reading
by the distance moved, so every smaller move meets the tolerance.
-/
theorem landmark_continuous {X : Type*} [MetricSpace X] (p : X) :
    Continuous (fun x => dist x p) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.continuousAt_iff.mpr
  intro r hr
  refine ⟨r, hr, ?_⟩
  intro x hx
  rw [Real.dist_eq]
  exact (landmark x a p).trans_lt hx

/-!
**Theorem.** If x is inside a ball of radius r about p, the ball about x
of radius r − dist x p is contained in the original ball.

**Proof.** The available radius is positive because x is inside.
For any y in the smaller ball, add the distance from x to p to the
strict bound on the distance from y to x. The triangle inequality
puts y strictly inside the original ball.
-/
theorem inside_radius {X : Type*} [MetricSpace X] {p x : X} {r : ℝ}
    (hx : x ∈ Metric.ball p r) :
    0 < r - dist x p ∧ Metric.ball x (r - dist x p) ⊆ Metric.ball p r := by
  rw [Metric.mem_ball] at hx
  refine ⟨sub_pos.mpr hx, ?_⟩
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  linarith [dist_triangle y x p]

/-!
**Exercise.** Two open balls of radius r have centers at distance at
least 2r. Can a point belong to both?

**Hint.** Use the alleged point as a stop between the centers.

**Solution.** If the point lies in both balls, both legs have length
strictly below r. The distance between the centers would be strictly
below 2r, contradicting the given bound. This includes the case of
centers exactly 2r apart.
-/
theorem separated_balls {X : Type*} [MetricSpace X] {p q : X} {r : ℝ}
    (h : 2 * r ≤ dist p q) : Disjoint (Metric.ball p r) (Metric.ball q r) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [Metric.mem_ball] at hx hy
  linarith [dist_triangle_left p q x]

/-!
# 12. Turning iteration into a proof

A fixed point p of a map T satisfies T p = p. A contraction with factor
k multiplies every distance by at most k, where k is nonnegative and
strictly below one. Starting at x, write T iterated n times for the
result after n successive updates. At n = 0 the result is x.

**Scope.** We invoke the contraction mapping theorem for existence in a
nonempty complete metric space. The uniqueness and stopping tests use
only distances and the contraction bound.
-/

/-!
**Lemma.** Two fixed points of a contraction coincide.

**Proof.** Let their distance be d. Replacing both points by their
images leaves d unchanged, yet the contraction bound gives d ≤ kd.
Since 1 − k is positive and d is nonnegative, d must be zero.
The metric separates points.
-/
lemma contraction_unique {X : Type*} [MetricSpace X] {T : X → X} {k : ℝ≥0}
    (h : ContractingWith k T) {p q : X} (hp : T p = p) (hq : T q = q) : p = q :=
  h.fixedPoint_unique' hp hq

/-!
**Theorem.** On a nonempty complete metric space, a contraction admits
a fixed point reached in the limit from every starting point.

**Proof.** The first step has some length d. Inductively the nth step
has length at most d times kⁿ. By the geometric series, the distance
between any two iterates after step n is at most d times kⁿ divided
by 1 − k. This bound tends to zero. Completeness gives a limit and
continuity of T identifies its image with the limit of the shifted
iteration, hence with the same point. Uniqueness removes dependence
on the starting point.
-/
theorem all_starts {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {k : ℝ≥0} (h : ContractingWith k T) :
    ∃ p, T p = p ∧ ∀ x, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p) :=
  ⟨h.fixedPoint T, h.fixedPoint_isFixedPt, h.tendsto_iterate_fixedPoint⟩

/-!
**Theorem.** If p is a fixed point, the error at x is at most the
observable distance from x to T x divided by 1 − k.

**Proof.** Travel through T x to reach p. The first leg is the measured
step. The other is bounded by k times the original error because p is
fixed. Move this term to the left and divide by the positive 1 − k.
-/
theorem stopping_bound {X : Type*} [MetricSpace X] {T : X → X} {k : ℝ≥0}
    (h : ContractingWith k T) {p : X} (hp : T p = p) (x : X) :
    dist x p ≤ dist x (T x) / (1 - (k : ℝ)) :=
  h.dist_le_of_fixedPoint x hp

/-!
**Workshop.** An update replaces a real number x by (x + 6) / 2.
Find the equilibrium and decide whether a step of at most 0.001
certifies an error of at most 0.002.

**Hint.** Subtract the proposed equilibrium from the update and compare
the result with the step taken.

**Solution.** Substitution gives (6 + 6) / 2 = 6. The signed difference
x − 6 equals twice the observed difference x − (x + 6) / 2. Taking
absolute values yields exactly twice the step size, so the requested
certificate holds even when x lies below 6.
-/
theorem halving_certificate (x : ℝ) (h : |x - (x + 6) / 2| ≤ 1 / 1000) :
    ((6 : ℝ) + 6) / 2 = 6 ∧ |x - 6| ≤ 2 / 1000 := by
  constructor
  · norm_num
  · rw [show x - 6 = 2 * (x - (x + 6) / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

end AnalysisI.RealAnalysis
