module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
noncomputable section
namespace DataFitting

/-!
# Data Analysis and Fitting

A sensor measured one length three times. We want a report that someone else can
recompute, including what the scatter means and how a fitted model was chosen.
Work in a single system of units. A residual is a reading minus a prediction.
A sum of squared residuals is our first measure of discrepancy.

*Reading routes.* For measurement reports use chapters 1 through 4 and 8.
For model building start with chapter 1, continue through chapters 5 to 7 and
finish with chapters 9 and 10. Work the calibration and model selection workshops
before opening the corresponding Lean solutions.

*Notation.* Measurements, weights and parameters are real numbers. A finite set
of indices labels observations, so repeated values count separately. The sum
over an empty index set is zero. The proofs use distributivity, cancellation of
nonzero factors and nonnegativity of squares. In the formal text, a hypothesis
that a quantity is positive licenses the divisions used in the corresponding proof.
-/

/-!
## Choosing a center by a loss function

Let $x_i$ be readings and $w_i$ their fixed weights. Write $L(t)$ for the
sum of $w_i(x_i-t)^2$. The parameter $t$ is one constant prediction for the
whole sample. A mean $m$ balances the weighted residuals when their sum is zero.

*Scope.* We treat finite, fixed data. Nonnegative weights have a natural
interpretation as importance scores. The algebra needs only a positive total
weight for the minimum. We make no assumption that the data are Gaussian.
-/
def loss {ι : Type} (s : Finset ι) (x w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, w i * (x i - t)^2

/-!
*Lemma.* The weighted average balances the residuals whenever total weight is positive.

*Proof.* Distribute each weight over its residual. The first sum is the weighted
total of the readings. The second is the average times the sum of weights.
Cancelling the positive denominator makes these terms identical.
-/
lemma balance {ι : Type} (s : Finset ι) (x w : ι → ℝ) (hw : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * (x i - (∑ j ∈ s, w j * x j) / (∑ j ∈ s, w j))) = 0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_cancel₀ _ hw.ne', sub_self]

/-!
*Theorem.* Moving from any balanced center $m$ to $t$ changes the loss by
the total weight times $(t-m)^2$. The sign of this change depends on the
total weight. The next corollary uses positive total weight to prove minimality.

*Proof.* Write the new residual as $(x_i-m)-(t-m)$. Its square contributes
the old residual square, a mixed term and the same displacement square for
every reading. Summing kills the mixed term by balance. Factor out the
common displacement square from the last sum.
-/
theorem centerIdentity {ι : Type} (s : Finset ι) (x w : ι → ℝ) (m t : ℝ)
    (hm : (∑ i ∈ s, w i * (x i - m)) = 0) :
    loss s x w t = loss s x w m + (∑ i ∈ s, w i)*(t-m)^2 := by
  have step (i : ι) : w i * (x i-t)^2 =
      w i * (x i-m)^2 - w i*(x i-m)*(2*(t-m)) + w i*(t-m)^2 := by ring
  unfold loss
  simp_rw [step]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hm, zero_mul, sub_zero]

/-!
*Corollary.* If the total weight is positive, no other prediction has loss
as small as the balanced prediction.

*Proof.* A loss no greater than the minimum forces the added square term to
be nonpositive. Its positive coefficient then forces a zero square. The converse
is equality after substitution.
-/
theorem uniqueCenter {ι : Type} (s : Finset ι) (x w : ι → ℝ) (m t : ℝ)
    (hw : 0 < ∑ i ∈ s, w i) (hm : (∑ i ∈ s, w i * (x i - m)) = 0) :
    loss s x w t ≤ loss s x w m ↔ t = m := by
  rw [centerIdentity s x w m t hm]
  constructor
  · intro h
    by_contra hne
    have p := mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · intro h
    simp [h]

/-!
*Example.* Readings 2, 3 and 7 have mean 4. The residuals are $-2,-1,3$ and
their squares sum to 14.
-/
theorem firstReadings :
    (2+3+7 : ℝ)/3 = 4 ∧ (2-4 : ℝ)^2 + (3-4)^2 + (7-4)^2 = 14 := by norm_num

/-!
*Exercise.* Give the first two readings weight one each and the last weight two.
Find the minimizing prediction and cost.

*Hint.* The total weight becomes four. Complete a square in the trial prediction.

*Solution.* The weighted sum is 19, giving $19/4$. The constant cost is $83/4$.
Every displacement adds four times its square, so this is the unique minimum.
-/
theorem reweighted (t : ℝ) :
    (2-t)^2 + (3-t)^2 + 2*(7-t)^2 = 83/4 + 4*(t-19/4)^2 := by ring

/-!
## Scatter, units and pooling

For $n$ readings define the population variance of the recorded list as the
sum of squared deviations divided by $n$. A sample variance with the correction
for estimating one mean instead uses $n-1$. State which denominator is being used.

*Scope.* The formulas here are deterministic summaries. Claims about the bias of
an estimator require a probability model. We use positive group sizes as real
weights so the pooling argument also applies to fractional weights.

*Lemma.* For a pair of readings the population variance is a quarter of their
squared difference.

*Proof.* Each deviation from the midpoint is half the separation with opposite
signs. Squaring removes those signs. Averaging the equal squares changes nothing.
-/
lemma pairVariance (x y : ℝ) :
    ((x-(x+y)/2)^2 + (y-(x+y)/2)^2)/2 = (x-y)^2/4 := by ring

/-!
*Theorem.* Given group means $a,b$ with weights $u,v$, the additional sum
of squares when pooling the groups is $uv(a-b)^2/(u+v)$.

*Proof.* Apply the center identity within each group with the pooled mean
$(ua+vb)/(u+v)$. The two displacements have respective numerators
$v(a-b)$ and $u(b-a)$. After squaring and multiplying by group weights
the numerator has common factor $uv(u+v)$, cancelling one denominator.
-/
theorem betweenGroups (u v a b : ℝ) (hu : 0 < u) (hv : 0 < v) :
    u*(a-(u*a+v*b)/(u+v))^2 + v*(b-(u*a+v*b)/(u+v))^2 =
    u*v*(a-b)^2/(u+v) := by
  have h := add_pos hu hv
  field_simp
  ring

/-!
*Example.* Two readings at 3 and three readings at 8 have no scatter within
either group. Pooling gives a sum of squares $6\cdot25/5=30$.
-/
theorem groupedReadings : (2 : ℝ)*3*(3-8)^2/(2+3) = 30 := by norm_num

/-!
*Exercise.* A display transforms each value $x$ to $cx+d$. Compute the
new pair variance.

*Hint.* Subtract before squaring.

*Solution.* The common offset disappears and the difference acquires a
factor $c$. Variance therefore scales by $c^2$, including a reversal of the scale.
-/
theorem changeUnits (x y c d : ℝ) :
    ((c*x+d)-(c*y+d))^2/4 = c^2*((x-y)^2/4) := by ring

/-!
## When averaging cannot eliminate an error

For two centered errors with common variance $v$, let $c$ denote their
covariance, the mean of their product. The variance of the average is
obtained by averaging the square of its error. A shared offset can survive
even a very careful averaging procedure.

*Scope.* The moment calculation uses finite averages. For random errors it
applies with expectations if the second moments exist. The model equates
the two marginal variances. Uncorrelated means zero covariance.
-/
def pairMeanVar (v c : ℝ) : ℝ := (v+c)/2

/-!
*Lemma.* At a single pair of errors the square of their average includes
a mixed contribution of half their product.

*Proof.* Expand the square of the sum. Division by four turns the two
mixed products into one half of their common value.
-/
lemma mixedTerm (x y : ℝ) :
    ((x+y)/2)^2 = x^2/4+y^2/4+x*y/2 := by ring

/-!
*Theorem.* For finite centered lists with equal average squares $v$ and
average product $c$, the average squared mean error is $(v+c)/2$.

*Proof.* Sum the pointwise expansion. Each sum of squares contributes the
number of trials times $v$. The product sum contributes that number times
$c$. Divide the resulting expression by the trial count. We keep the count
on both sides to avoid introducing a division for an empty list.
-/
theorem pairedMoments {ι : Type} (s : Finset ι) (x y : ι → ℝ) (v c : ℝ)
    (hx : (∑ i ∈ s, x i ^ 2) = s.card*v) (hy : (∑ i ∈ s, y i ^ 2) = s.card*v)
    (hc : (∑ i ∈ s, x i * y i) = s.card*c) :
    (∑ i ∈ s, ((x i + y i)/2)^2) = s.card * pairMeanVar v c := by
  simp_rw [mixedTerm, div_eq_mul_inv]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, hx, hy, hc, pairMeanVar]
  ring

/-!
*Example.* With variance 16, independent centered errors with zero covariance
give 8. Identical errors with covariance 16 leave all 16 units of variance.
-/
theorem sharedNoise : pairMeanVar 16 0 = 8 ∧ pairMeanVar 16 16 = 16 := by
  norm_num [pairMeanVar]

/-!
*Exercise.* If the observed average has variance three quarters of the common
variance, recover the covariance.

*Hint.* Double the observation to isolate the sum of moments.

*Solution.* The sum of variance and covariance equals three halves of the
variance. Subtraction gives half the original variance.
-/
theorem recoverCovariance (v c : ℝ) (h : pairMeanVar v c = 3*v/4) : c = v/2 := by
  unfold pairMeanVar at h
  linarith

/-!
## Combining instruments of unequal precision

Two uncorrelated centered errors have positive variances $u$ and $v$.
Give the first reading weight $t$ and the second $1-t$. The coefficients add
to one, so they preserve a common true value. Expanding the square and using
zero average product gives the variance $V(t)=ut^2+v(1-t)^2$.

*Scope.* We choose fixed coefficients in a linear measurement model. Shared
calibration errors would contribute a covariance term. Variances here are
treated as known inputs, even though one may need a separate experiment to
estimate them.
-/
def blend (u v t : ℝ) := u*t^2 + v*(1-t)^2

/-!
*Lemma.* The difference between $(u+v)V(t)$ and $uv$ is a square.

*Proof.* Group terms by powers of $t$. The leading coefficient is $(u+v)^2$,
the linear coefficient is $-2v(u+v)$ and the constant is $v^2$.
-/
lemma blendSquare (u v t : ℝ) :
    (u+v)*blend u v t - u*v = ((u+v)*t-v)^2 := by unfold blend; ring

/-!
*Theorem.* The minimum possible variance is $uv/(u+v)$, reached precisely when
$t=v/(u+v)$.

*Proof.* Divide the square identity by the positive sum of variances. The
excess cannot be negative. Equality forces $(u+v)t-v=0$, and solving for $t$
gives the displayed weight. This is also the normalized reciprocal variance
of the first instrument.
-/
theorem precisionWeight (u v t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    u*v/(u+v) ≤ blend u v t ∧ (blend u v t = u*v/(u+v) ↔ t = v/(u+v)) := by
  have h := add_pos hu hv
  have s := blendSquare u v t
  constructor
  · rw [div_le_iff₀ h]
    nlinarith [sq_nonneg ((u+v)*t-v)]
  · rw [eq_div_iff h.ne', eq_div_iff h.ne', mul_comm (blend u v t), mul_comm t,
      ← sub_eq_zero, s, sq_eq_zero_iff, sub_eq_zero]

/-!
*Example.* Variances 1 and 4 give first weight $4/5$. Substitution yields
variance $16/25+4/25=4/5$.
-/
theorem unequalPair : blend 1 4 (4/5) = 4/5 := by norm_num [blend]

/-!
*Exercise.* How much variance is lost by choosing equal weights?

*Hint.* Evaluate the square identity at one half.

*Solution.* The square becomes $(u-v)^2/4$. Divide by the sum of variances
to get the exact excess. It vanishes when the two variances agree.
-/
theorem averagingPenalty (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    blend u v (1/2) - u*v/(u+v) = (u-v)^2/(4*(u+v)) := by
  have h := add_pos hu hv
  unfold blend
  field_simp
  ring

/-!
## Calibration workshop with a straight line

A sensor is tested at settings $-1,0,1$. Write its responses as $u,v,w$.
Our line predicts $a+bx$, where the intercept $a$ is the zero-setting response
and the slope $b$ is the change per unit setting. Fit by least squares.

*Scope.* The three settings are exact, equally spaced and equally weighted.
The next chapter generalizes the argument to arbitrary finite designs.
-/
def lineCost (u v w a b : ℝ) :=
  (u-(a-b))^2 + (v-a)^2 + (w-(a+b))^2

/-!
*Lemma.* The mean intercept and half-difference slope produce residuals
whose sum and signed first moment vanish.

*Proof.* Subtract all three predictions. The two slope terms cancel.
The remaining three intercepts add to the response sum. Subtract the two
end residuals instead and the intercept drops out, leaving $w-u-2b=0$.
-/
lemma lineBalance (u v w : ℝ) :
    let a := (u+v+w)/3
    let b := (w-u)/2
    (u-(a-b))+(v-a)+(w-(a+b)) = 0 ∧ (w-(a+b))-(u-(a-b)) = 0 := by
  dsimp
  constructor <;> ring

/-!
*Theorem.* The least possible cost is $(u-2v+w)^2/6$. Any other line adds
three times the squared intercept error and twice the squared slope error.

*Proof.* At the balanced line the residual pattern is $(r,-2r,r)$ with
$r=(u-2v+w)/6$. Its squared length is $6r^2$. Shift the fitted coefficients.
The mixed products with this residual pattern vanish by the lemma. The
intercept shift affects all three positions equally, while the slope shift
acts only at the ends with opposite signs, giving the two weights.
-/
theorem fittedLine (u v w a b : ℝ) :
    lineCost u v w a b = (u-2*v+w)^2/6 +
      3*(a-(u+v+w)/3)^2 + 2*(b-(w-u)/2)^2 := by unfold lineCost; ring

/-!
*Example.* The readings 1, 4, 10 give intercept 5 and slope $9/2$.
The three residuals are $1/2,-1,1/2$, with total squared cost $3/2$.
-/
theorem calibration :
    (1+4+10 : ℝ)/3 = 5 ∧ (10-1 : ℝ)/2 = 9/2 ∧ lineCost 1 4 10 5 (9/2) = 3/2 := by
  norm_num [lineCost]

/-!
*Workshop exercise.* Recalibrate under the instruction that the intercept
must equal the middle response, 4. Find the best slope and the resulting cost.

*Hint.* Use the two independent squares instead of solving a new system.

*Solution.* The fixed intercept adds three units to the minimum cost. The
slope still minimizes its own square at $9/2$. The new cost is $9/2$.
-/
theorem pinnedLine (b : ℝ) :
    lineCost 1 4 10 4 b = 9/2 + 2*(b-9/2)^2 := by unfold lineCost; ring

/-!
## Normal equations for a general design

For any two known columns $p_i,q_i$ the model predicts $ap_i+bq_i$.
This includes straight lines with columns $1,x$ and restricted polynomials
such as $ax+bx^2$. Define the inner product of two columns to be the sum
of the products of their corresponding entries. Orthogonal means this sum
is zero.

*Scope.* Parameters enter linearly, even when the columns depend nonlinearly
on the input. The proof establishes a minimum for any solution of the normal
equations. It does not require a unique choice of coefficients.

*Lemma.* Orthogonality to both columns gives orthogonality to every linear
combination of them.

*Proof.* Expand each product and take the two constant coefficients outside
their sums. Both remaining sums vanish by assumption.
-/
lemma orthogonalSpan {ι : Type} (s : Finset ι) (p q r : ι → ℝ) (a b : ℝ)
    (hp : (∑ i ∈ s, r i * p i) = 0) (hq : (∑ i ∈ s, r i * q i) = 0) :
    (∑ i ∈ s, r i * (a*p i+b*q i)) = 0 := by
  have step (i : ι) : r i * (a*p i+b*q i) = a*(r i*p i)+b*(r i*q i) := by ring
  simp_rw [step]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp, hq]
  ring

/-!
*Theorem.* Suppose the residual column $r$ is orthogonal to both predictors.
No change of the two fitted coefficients can reduce the squared error.

*Proof.* Denote the change of the predicted column by $d=ap+bq$. Summing the
identity $(r_i-d_i)^2=r_i^2-2r_i d_i+d_i^2$ gives the old error and a sum
of nonnegative squares, since orthogonality kills the middle term.
-/
theorem normalMinimum {ι : Type} (s : Finset ι) (p q r : ι → ℝ) (a b : ℝ)
    (hp : (∑ i ∈ s, r i * p i) = 0) (hq : (∑ i ∈ s, r i * q i) = 0) :
    (∑ i ∈ s, (r i)^2) ≤ ∑ i ∈ s, (r i - (a*p i+b*q i))^2 := by
  have step (i : ι) : (r i - (a*p i+b*q i))^2 =
      (r i)^2 - 2*(r i*(a*p i+b*q i)) + (a*p i+b*q i)^2 := by ring
  simp_rw [step]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      orthogonalSpan s p q r a b hp hq, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-!
*Example.* The residual vector $(1,-2,1)$ is orthogonal to the constant
column and the settings $(-1,0,1)$. Both inner products vanish by direct addition.
-/
theorem exampleNormal :
    (1 : ℝ) + (-2) + 1 = 0 ∧ (1 : ℝ)*(-1) + (-2)*0 + 1*1 = 0 := by norm_num

/-!
*Exercise.* The second predictor equals three times the first. Exhibit
a continuous family of coefficient pairs that leave every prediction unchanged.

*Hint.* The entire fit depends only on $a+3b$.

*Solution.* Increase $b$ by any $t$ and subtract $3t$ from $a$. The two
new contributions cancel for every input $x$. Even ideal data cannot
distinguish these pairs from their predictions.
-/
theorem redundantColumn (a b t x : ℝ) :
    (a-3*t)*x + (b+t)*(3*x) = a*x + b*(3*x) := by ring

/-!
## Curves, interpolation and identifiability

Suppose a calibration law predicts $t^2x$, with $t$ an unknown amplitude.
A problem linear in the coefficient $c=t^2$ becomes nonlinear in $t$.
Converting between the two requires tracking the admissible range and the
number of parameter values for a given prediction.

*Scope.* Here the inputs are fixed and the parameter is real. We compare
parameter identifiability and exact interpolation on a small design. The
sample gives no information about values between settings without a model.

*Lemma.* Two amplitudes produce the same square precisely when they agree
or differ by a sign.

*Proof.* Subtract the squares and factor as $(t-s)(t+s)$. A product in
the reals vanishes exactly when one of its factors vanishes.
-/
lemma signAmbiguity (t s : ℝ) : t^2 = s^2 ↔ t = s ∨ t = -s := by
  rw [← sub_eq_zero, show t^2-s^2 = (t-s)*(t+s) by ring,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-!
*Theorem.* A negative target $y$ is fitted by the square model at unit input
with least cost $y^2$. Equality occurs only at $t=0$.

*Proof.* The excess loss is $t^2(t^2-2y)$. The second factor is strictly
positive because $y$ is negative. Hence the excess is nonnegative and can
vanish only when $t$ vanishes. Zero also attains the bound.
-/
theorem negativeTarget (t y : ℝ) (hy : y < 0) :
    y^2 ≤ (y-t^2)^2 ∧ ((y-t^2)^2 = y^2 ↔ t = 0) := by
  have hp : 0 < t^2-2*y := by nlinarith [sq_nonneg t]
  have h : (y-t^2)^2 - y^2 = t^2*(t^2-2*y) := by ring
  constructor
  · rw [← sub_nonneg, h]
    exact mul_nonneg (sq_nonneg t) hp.le
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_left hp.ne', sq_eq_zero_iff]

/-!
*Example.* A target of nine instead gives exactly two zero-loss amplitudes.
The squared error vanishes when $t^2=3^2$, so $t$ is three or negative three.
-/
theorem twoFits (t : ℝ) : (9-t^2)^2 = 0 ↔ t = 3 ∨ t = -3 := by
  rw [sq_eq_zero_iff, sub_eq_zero, eq_comm, show (9 : ℝ) = 3^2 by norm_num, signAmbiguity]

/-!
*Exercise.* Interpolate the three responses $u,v,w$ at $-1,0,1$ with a quadratic.

*Hint.* Choose the constant term from the middle point. Compare the
sum and difference at the two ends.

*Solution.* The constant is $v$. Subtracting the two end equations gives
linear coefficient $(w-u)/2$. Adding them gives quadratic coefficient
$(w+u)/2-v$. Substitution verifies all three points exactly.
-/
theorem quadraticInterpolation (u v w : ℝ) :
    let P := fun x : ℝ => v+(w-u)/2*x+((w+u)/2-v)*x^2
    P (-1) = u ∧ P 0 = v ∧ P 1 = w := by
  dsimp
  constructor
  · ring
  · constructor <;> ring


/-!
## Error bars by removing one observation

Imagine that one reading was lost. Comparing the remaining means tells us
which observations matter most. For three readings $x,y,z$ write $m$ for
their mean and $m_x$ for the mean after omitting $x$. The jackknife is a
resampling method that computes the statistic once for each such omission.

*Scope.* This chapter derives the jackknife variance estimate of a mean for
three observations. A variance estimate measures squared units. Its positive
square root is the standard error when the estimate is positive. The size
of a systematic offset cannot be recovered from these omissions.

*Lemma.* Omitting a reading shifts the mean by negative one half of the
omitted reading's deviation from the original mean.

*Proof.* Write the remaining sum as $3m-x$. Divide by two and subtract
$m$. The resulting difference is $(m-x)/2$. A large positive deviation
therefore pulls the remaining mean downward when it is removed.
-/
lemma deletionShift (x y z : ℝ) :
    (y+z)/2-(x+y+z)/3 = - (x-(x+y+z)/3)/2 := by ring

/-!
*Lemma.* The mean of the three remaining-pair means is the original mean.

*Proof.* Each reading appears in two of the three pairs with coefficient
one half. Its total contribution before division by three is itself.
-/
lemma jackknifeCenter (x y z : ℝ) :
    ((y+z)/2+(x+z)/2+(x+y)/2)/3 = (x+y+z)/3 := by ring

/-!
*Theorem.* For the mean of three observations, take the sum of the three
squared deletion shifts and multiply by the jackknife factor $2/3$. The
result equals the sample variance divided by three.

*Proof.* Each squared deletion shift is one quarter the corresponding
squared deviation. The overall coefficient becomes $(2/3)(1/4)=1/6$.
The sample variance divides the original sum by two, so division by three
agrees exactly.
-/
def jackknife (x y z : ℝ) :=
  let m := (x+y+z)/3
  2/3 * (((y+z)/2-m)^2 + ((x+z)/2-m)^2 + ((x+y)/2-m)^2)

theorem jackknifeVariance (x y z : ℝ) :
    let m := (x+y+z)/3
    jackknife x y z = (((x-m)^2+(y-m)^2+(z-m)^2)/2)/3 := by
  dsimp [jackknife]
  ring

/-!
*Example.* For the opening sample the three deletion means are $5,9/2,5/2$.
Their shifts from four are $1,1/2,-3/2$. The estimated variance of the mean
is $7/3$ in squared units.
-/
theorem jackknifeExample :
    (3+7 : ℝ)/2 = 5 ∧ (2+7 : ℝ)/2 = 9/2 ∧ (2+3 : ℝ)/2 = 5/2 ∧
    jackknife 2 3 7 = 7/3 := by norm_num [jackknife]

/-!
*Exercise.* A calibration error adds $d$ to every reading. What changes
in the mean and in its jackknife variance?

*Hint.* Subtract the shifted overall mean from a shifted pair mean.

*Solution.* Each of the four means gains $d$. All deletion differences
are preserved, so the reported variance is unchanged. This is precisely
why a calibration uncertainty requires its own entry in the report.
-/
theorem hiddenOffset (x y z d : ℝ) :
    ((x+d)+(y+d)+(z+d))/3 = (x+y+z)/3+d ∧
    jackknife (x+d) (y+d) (z+d) = jackknife x y z := by
  unfold jackknife
  constructor <;> ring

/-!
## From a score to an uncertainty interval

A standard deviation $\sigma_i$ sets the scale for each residual $r_i$.
The sum of squared ratios $(r_i/\sigma_i)^2$ is the chi-square score.
To find an interval for one parameter, allow the score to rise by at
most a chosen amount above its minimum. Other parameters may be optimized
at each trial value. This procedure is called profiling.

*Scope.* We use a common positive error scale and the three-point design
from the calibration workshop. The interval is a set of admissible scores.
Its probability of covering an unknown slope depends on a noise model and
the threshold. No confidence level follows from the algebra alone.

*Lemma.* Dividing a residual by a positive scale before squaring is
equivalent to multiplying its square by the reciprocal variance.

*Proof.* Square numerator and denominator separately. Multiplication by
the reciprocal of a nonzero number is division by that number.
-/
lemma standardized (r σ : ℝ) (hσ : 0 < σ) :
    (r/σ)^2 * σ^2 = r^2 := by
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hσ.ne')]

/-!
*Theorem.* At any fixed slope $b$, choosing the response mean as intercept
minimizes the cost. The increase relative to the global minimum after
this choice is exactly twice the squared slope displacement.

*Proof.* Subtract the two instances of the fitted-line identity. The
intercept penalty $3(a-m)^2$ is nonnegative and vanishes at $m$.
After that substitution the slope penalty is the only term left.
-/
theorem profileLine (u v w a b : ℝ) :
    let m := (u+v+w)/3
    lineCost u v w m b ≤ lineCost u v w a b ∧
    lineCost u v w m b - (u-2*v+w)^2/6 = 2*(b-(w-u)/2)^2 := by
  dsimp
  rw [fittedLine, fittedLine]
  constructor
  · nlinarith [sq_nonneg (a-(u+v+w)/3)]
  · ring

/-!
*Example.* For readings $1,4,10$ and unit error scale, permit an increase
of two. With the optimal intercept 5 this is exactly the interval from
$7/2$ through $11/2$. Indeed $2(b-9/2)^2≤2$ is equivalent to requiring
the displacement to lie between negative one and one.
-/
theorem slopeInterval (b : ℝ) :
    lineCost 1 4 10 5 b ≤ 3/2+2 ↔ 7/2 ≤ b ∧ b ≤ 11/2 := by
  unfold lineCost
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (b-7/2), sq_nonneg (b-11/2)]
  · rintro ⟨hl,hu⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-!
*Exercise.* Three residuals are all measured with standard deviation $s$.
What happens to their total score if all assigned deviations are doubled?

*Hint.* Inspect a single squared ratio.

*Solution.* Each ratio is halved and each square is quartered. The
sum is quartered as well, even though the raw data have not moved.
-/
theorem scaleScore (x y z s : ℝ) (hs : 0 < s) :
    (x/(2*s))^2 + (y/(2*s))^2 + (z/(2*s))^2 =
    ((x/s)^2+(y/s)^2+(z/s)^2)/4 := by
  field_simp
  ring

/-!
## Model selection workshop

Two analysts fit the responses $1,4,10$ at settings $-1,0,1$. One proposes
the least-squares line. The other insists on a quadratic that passes through
all three readings. The two analysts must predict a fourth reading at $x=2$
before they see it. This separates training error from prediction error.

*Scope.* The comparison uses one held-out point. Results are conditional on
its value. A penalty for model size is a declared choice of loss. Neither
a penalty nor one test point can identify the true mechanism by itself.

*Lemma.* The interpolating polynomial is $4+(9/2)x+(3/2)x^2$ and predicts
19 at the withheld setting. The least-squares line predicts 14.

*Proof.* The middle observation fixes the constant at four. Half the
difference of the end responses gives $9/2$. Their average minus the
middle response gives $3/2$. The optimal line uses intercept five instead
and has no quadratic term. Substitute the four settings directly.
-/
def interpolant (x : ℝ) := 4+(9/2)*x+(3/2)*x^2

lemma observedAndHeld :
    interpolant (-1) = 1 ∧ interpolant 0 = 4 ∧ interpolant 1 = 10 ∧
    interpolant 2 = 19 ∧ (5 : ℝ)+(9/2)*2 = 14 := by norm_num [interpolant]

/-!
*Theorem.* If the new response is $y$, the line gives no greater squared
prediction error exactly when $y≤33/2$.

*Proof.* Subtract the two squared errors. The quadratic terms in $y$ cancel,
leaving $10y-165$. This is nonpositive exactly on the stated half-line.
The boundary lies at the midpoint of the two forecasts.
-/
theorem predictionSwitch (y : ℝ) :
    (y-14)^2 ≤ (y-interpolant 2)^2 ↔ y ≤ 33/2 := by
  rw [observedAndHeld.2.2.2.1]
  constructor <;> intro h <;> nlinarith

/-!
*Example.* Suppose the held-out measurement is 15. The line, despite
a training cost of $3/2$, incurs only one unit of squared error. The
interpolant incurs 16 after achieving zero training error.
-/
theorem testPoint :
    (15-14 : ℝ)^2 = 1 ∧ (15-interpolant 2)^2 = 16 ∧
    lineCost 1 4 10 5 (9/2) = 3/2 := by norm_num [interpolant, lineCost]

/-!
*Workshop exercise.* Withhold the new measurement again. Penalize each
free coefficient by $p$ in addition to training loss. When does this
criterion favor the line or give a tie?

*Hint.* Count two coefficients for the line and three for the quadratic.

*Solution.* Compare $3/2+2p$ with $3p$. The extra coefficient must cost
at least $3/2$ to offset the extra training error of the line. Report
the threshold and separate this decision from the test-point comparison.
-/
theorem penaltySwitch (p : ℝ) :
    lineCost 1 4 10 5 (9/2) + 2*p ≤ 3*p ↔ 3/2 ≤ p := by
  rw [calibration.2.2]
  constructor <;> intro h <;> linarith

end DataFitting
end
end
