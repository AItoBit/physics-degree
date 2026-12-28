# Numerical Analysis

[Semester library](../../README.md) · [Lean source](NumericalAnalysis.lean) · [Verification](../../Verification.md#numericalanalysis)

**12 chapters** · 50 named theorems and lemmas · 13 definitions

![Chapter 7. At x = 3 the straight chord between the two measured endpoints gives 10, while the parabola gives 9. The vertical gap is the interpolation error.](figure.svg)

*Chapter 7. At x = 3 the straight chord between the two measured endpoints gives 10, while the parabola gives 9. The vertical gap is the interpolation error.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [A short significand and a long subtraction](#ch-1) | 4 | [L35](NumericalAnalysis.lean#L35) |
| 2 | [An interval that remembers the root](#ch-2) | 7 | [L98](NumericalAnalysis.lean#L98) |
| 3 | [Newton and secant corrections](#ch-3) | 5 | [L187](NumericalAnalysis.lean#L187) |
| 4 | [Elimination and the price of a small pivot](#ch-4) | 4 | [L260](NumericalAnalysis.lean#L260) |
| 5 | [Residuals, conditioning and coupled equations](#ch-5) | 4 | [L330](NumericalAnalysis.lean#L330) |
| 6 | [Fitting more data than unknowns](#ch-6) | 5 | [L390](NumericalAnalysis.lean#L390) |
| 7 | [Interpolation between neighboring samples](#ch-7) | 5 | [L468](NumericalAnalysis.lean#L468) |
| 8 | [Cubic segments with matched slopes](#ch-8) | 5 | [L538](NumericalAnalysis.lean#L538) |
| 9 | [Quadrature workshop on a curved signal](#ch-9) | 8 | [L614](NumericalAnalysis.lean#L614) |
| 10 | [Initial values and local truncation error](#ch-10) | 7 | [L698](NumericalAnalysis.lean#L698) |
| 11 | [Stability over many steps](#ch-11) | 5 | [L767](NumericalAnalysis.lean#L767) |
| 12 | [Boundary values and vibration workshop](#ch-12) | 4 | [L843](NumericalAnalysis.lean#L843) |

A detector reports a voltage. The voltage must be converted to a temperature,
the temperatures fitted by a smooth curve and the curve integrated over time.
Each operation can amplify a small error. How much of a final digit can we
defend? Start with an exact identity, specify the uncertainty allowed at
its inputs, and follow that uncertainty through the computation.

*Reading routes.* For the first course read chapters 1 to 12 in order.
For a calibration project read 1, 2, 3, 5, 6, 7 and 9. For simulation read
1, 4, 5, 9, 10, 11 and 12, then return to the interpolation chapters.
The workshops ask for a decision as well as a number.

*Notation.* Unless specified otherwise, variables are real. Absolute error
means the magnitude of computed value minus exact value. Relative error divides
this by the magnitude of a nonzero exact answer. A residual is the discrepancy
left on inserting a candidate into the original equation. Square brackets
denote a closed interval, including both ends. A positive step is denoted by
$h$. Proofs distinguish exact arithmetic from a specified rounding model.

<a id="ch-1"></a>

## 1. A short significand and a long subtraction

A binary fraction uses powers of two. On the interval from one to two, keep
$p$ digits after the binary point. Consecutive grid values are separated by
$2^{-p}$. Rounding to the nearest grid value makes an absolute error of at
most half a spacing. At a tie either candidate has this accuracy.

*Scope.* We study local spacing and a relative error model for arithmetic.
The model excludes overflow, underflow, exceptional values and division by
zero. It does not simulate an entire processor or its tie-breaking policy.

*Lemma.* If $l≤x≤r$ and the closer endpoint is chosen, twice the error
is at most $r-l$.

*Proof.* The two distances $x-l$ and $r-x$ are nonnegative. Their sum is
$r-l$. Adding the smaller distance to itself cannot exceed their sum.

<details>
<summary>Lean 4 · nearestBound</summary>

~~~lean
lemma nearestBound (l x r : ℝ) (hl : l ≤ x) (hr : x ≤ r) :
    0 ≤ min (x-l) (r-x) ∧ 2 * min (x-l) (r-x) ≤ r-l := by
  constructor
  · exact le_min (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  · linarith [min_le_left (x-l) (r-x), min_le_right (x-l) (r-x)]
~~~

</details>

*Theorem.* Suppose two inputs are stored as $x(1+d)$ and $y(1+e)$.
Even if the subtraction itself is exact, the difference inherits an
absolute error bounded by $|x||d|+|y||e|$.

*Proof.* Subtract the ideal answer and cancel $x-y$. The remaining signed
error is $xd-ye$. The triangle inequality and the rule for the absolute
value of a product give the bound. Dividing by a small $|x-y|$ may turn
it into a large bound on relative error.

<details>
<summary>Lean 4 · cancellation</summary>

~~~lean
theorem cancellation (x y d e : ℝ) :
    |(x*(1+d)-y*(1+e))-(x-y)| ≤ |x| * |d| + |y| * |e| := by
  rw [show x*(1+d)-y*(1+e)-(x-y) = x*d-y*e by ring, ← abs_mul, ← abs_mul]
  exact abs_sub _ _
~~~

</details>

*Example.* In a grid with three fractional bits, $1.10$ lies between
$1$ and $9/8$. The upper endpoint is $1/40$ away, closer than the
lower endpoint, whose distance is $1/10$.

<details>
<summary>Lean 4 · binaryExample</summary>

~~~lean
theorem binaryExample :
    (9/8 : ℝ)-11/10 = 1/40 ∧ (11/10 : ℝ)-1 = 1/10 ∧ (1/40 : ℝ) < 1/10 := by
  norm_num
~~~

</details>

*Exercise.* An algorithm needs $(x^2-y^2)/(x-y)$ when the inputs nearly
agree. Find a formula that avoids the subtraction of squares.

*Hint.* Factor first and record the forbidden input.

*Solution.* The numerator factors as $(x-y)(x+y)$. For distinct inputs
the denominator cancels and the answer is $x+y$. This extension at equal
inputs is a new definition because the original fraction is undefined there.

<details>
<summary>Lean 4 · stableDifference</summary>

~~~lean
theorem stableDifference (x y : ℝ) (h : x ≠ y) :
    (x^2-y^2)/(x-y) = x+y := by
  rw [div_eq_iff (sub_ne_zero.mpr h)]
  ring
~~~

</details>

<a id="ch-2"></a>

## 2. An interval that remembers the root

For an increasing calibration law, a trial value below the target places
the solution to its right. A trial above the target places it to the left.
Bisection tests the midpoint. If it hits the target, stop. Otherwise keep
the half known to contain the root.

*Scope.* This argument starts with a root $r$ already known to lie in
$[a,b]$. The branch proofs use the certified side of the root. A sign test
alone requires additional information, such as continuity and a sign change,
to guarantee the existence of a root in the chosen half.

*Lemma.* The midpoint is within half a width of any root in the bracket.

*Proof.* Subtract $r$ from the midpoint. Replacing $r$ by the left endpoint
gives the largest possible difference, and replacing it by the right endpoint
gives the smallest. The extremes are opposite halves of the width.

<details>
<summary>Lean 4 · midpointBound</summary>

~~~lean
lemma midpointBound (a r b : ℝ) (ha : a ≤ r) (hb : r ≤ b) :
    |(a+b)/2-r| ≤ (b-a)/2 := by
  rw [abs_le]
  constructor <;> linarith
~~~

</details>

*Theorem.* One bisection step preserves the bracket and halves its width.

*How to read the branch.* The definition below uses the exact root $r$
to specify which half the proof must retain. In a calculation with a
strictly increasing function, evaluate the function at the midpoint.
A positive reading retains the left half and a negative reading retains
the right. At zero we can stop with the exact root. The formal step
keeps the left half in this case, with the root at its right endpoint.
The next result explains why the sign test identifies the correct half.

*Proof.* If the root is at or left of the midpoint, use the old lower
bound and the new upper bound. Otherwise the midpoint becomes a lower
bound and the old upper bound remains valid. Subtract the appropriate
endpoints in each branch.

<details>
<summary>Lean 4 · bisect, bracketStep</summary>

~~~lean
def bisect (a b r : ℝ) :=
  if r ≤ (a+b)/2 then (a,(a+b)/2) else ((a+b)/2,b)

theorem bracketStep (a r b : ℝ) (ha : a ≤ r) (hb : r ≤ b) :
    let q := bisect a b r
    q.1 ≤ r ∧ r ≤ q.2 ∧ q.2-q.1 = (b-a)/2 := by
  unfold bisect
  split
  · rename_i h
    exact ⟨ha, h, by ring⟩
  · rename_i h
    exact ⟨(lt_of_not_ge h).le, hb, by ring⟩
~~~

</details>

The formal branch uses the side of the root as an abstract input. To
operate from measured function values, suppose $f$ is strictly increasing,
meaning that $x<y$ implies $f(x)<f(y)$. If $f(r)=0$, then $r≤m$ exactly
when $0≤f(m)$. Order preservation gives one implication, and strict
increase excludes the opposite ordering for the other.

<details>
<summary>Lean 4 · monotoneTest</summary>

~~~lean
theorem monotoneTest (f : ℝ → ℝ) (hf : StrictMono f) (r m : ℝ) (hr : f r = 0) :
    r ≤ m ↔ 0 ≤ f m := by
  rw [← hr]
  exact hf.le_iff_le.symm
~~~

</details>

*Example and exercise.* Starting from width five, how many halvings
suffice for a midpoint error at most $1/100$?

*Hint.* Track the width recursively. Halve once more when converting
width to error.

*Solution.* After $n$ halvings the width is $5/2^n$. The initial case
is immediate and the recurrence divides by another two. Seven halvings
give a worst-case midpoint bound $5/256$, too large. Eight give $5/512$,
which suffices.

<details>
<summary>Lean 4 · width, halvingLaw, eightSteps</summary>

~~~lean
def width (w : ℝ) : ℕ → ℝ
  | 0 => w
  | n+1 => width w n / 2

theorem halvingLaw (w : ℝ) (n : ℕ) : width w n = w/2^n := by
  induction n with
  | zero => simp [width]
  | succ n ih => rw [width, ih, pow_succ, div_div]

theorem eightSteps : 1/100 < width 5 7 / 2 ∧ width 5 8 / 2 ≤ 1/100 := by
  norm_num [halvingLaw]
~~~

</details>

<a id="ch-3"></a>

## 3. Newton and secant corrections

To solve $x^2=A$, let $r$ denote an exact root. Replace the curve near
$x$ by $x^2+2x(t-x)$. Solving for $t$ gives the Newton update
$N(x)=(x+A/x)/2$. The secant rule instead fits a line through the
measurements at two distinct points $x,y$. Its slope is $x+y$, by the
identity from chapter 1.

*Scope.* These are exact identities for this quadratic. The bounds state
explicitly which denominators must stay away from zero. For other functions
additional smoothness and local information are needed.

<details>
<summary>Lean 4 · newton</summary>

~~~lean
def newton (A x : ℝ) := (x+A/x)/2
~~~

</details>

*Lemma.* The new signed error for $A=r^2$ is $(x-r)^2/(2x)$.

*Proof.* Put the three terms $x/2$, $r^2/(2x)$ and $-r$ over $2x$.
The numerator is precisely the expanded square of the old error.

<details>
<summary>Lean 4 · newtonError</summary>

~~~lean
lemma newtonError (r x : ℝ) (hx : x ≠ 0) :
    newton (r^2) x-r = (x-r)^2/(2*x) := by
  unfold newton
  field_simp
  ring
~~~

</details>

*Theorem.* For $x≥r>0$ the next estimate stays at or above the root,
does not exceed $x$, and its error is at most $(x-r)^2/(2r)$.

*Proof.* A nonnegative numerator and positive denominator give the first
claim. The inequality $r^2≤x^2$ gives $r^2/x≤x$, bounding the average.
Finally replacing the denominator $2x$ by $2r$ can only enlarge a
nonnegative quotient. This is an explicit quadratic error estimate.

<details>
<summary>Lean 4 · newtonBounds</summary>

~~~lean
theorem newtonBounds (r x : ℝ) (hr : 0 < r) (hx : r ≤ x) :
    r ≤ newton (r^2) x ∧ newton (r^2) x ≤ x ∧
    newton (r^2) x - r ≤ (x-r)^2/(2*r) := by
  have hp := hr.trans_le hx
  have h := newtonError r x hp.ne'
  constructor
  · rw [← sub_nonneg, h]
    positivity
  constructor
  · have hq : r^2 / x ≤ x := by rw [div_le_iff₀ hp]; nlinarith
    unfold newton
    linarith
  · rw [h]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
~~~

</details>

*Example.* Starting at two with target two gives $3/2$. The second
iterate is $17/12$, whose square exceeds the target by $1/144$.

<details>
<summary>Lean 4 · newtonExample</summary>

~~~lean
theorem newtonExample :
    newton 2 2 = 3/2 ∧ newton 2 (3/2) = 17/12 ∧ (17/12 : ℝ)^2-2 = 1/144 := by
  norm_num [newton]
~~~

</details>

*Exercise.* Derive the secant error for the same target $r^2$.

*Hint.* Subtract $r$ from the corrected value $x-(x^2-r^2)/(x+y)$.

*Solution.* Multiplication by $x+y$ leaves $(x-r)(x+y)-(x^2-r^2)$.
Cancel the common $x^2$ and factor the remaining terms to get
$(x-r)(y-r)$. Even two distinct sample points fail if their sum is zero.

<details>
<summary>Lean 4 · secantError</summary>

~~~lean
theorem secantError (r x y : ℝ) (hs : x+y ≠ 0) :
    x-(x^2-r^2)/(x+y)-r = (x-r)*(y-r)/(x+y) := by
  field_simp
  ring
~~~

</details>

<a id="ch-4"></a>

## 4. Elimination and the price of a small pivot

Write a two-equation system as $ax+by=u$ and $cx+dy=v$.
The number $a$ is the first pivot. Elimination subtracts $c/a$ times
the first equation from the second. This multiplier affects how much
a perturbation in the first right-hand side moves the second.

*Scope.* We work with two equations. Elimination through the first row
requires $a$ nonzero. The determinant test below still works when that
row needs to be exchanged with the other.

*Lemma.* Put $m=c/a$. A lower triangular matrix with rows $(1,0)$,
$(m,1)$ followed in the written product by an upper triangular matrix
with rows $(a,b),(0,d-mb)$ reconstructs the original matrix.

*Proof.* The first row is unchanged. In the second row $ma=c$ by
cancellation and $mb+d-mb=d$. These are the two entries to check in
the lower row of an LU factorization.

<details>
<summary>Lean 4 · lowerUpper</summary>

~~~lean
lemma lowerUpper (a b c d : ℝ) (ha : a ≠ 0) :
    (c/a)*a = c ∧ (c/a)*b+(d-(c/a)*b) = d := by
  exact ⟨div_mul_cancel₀ _ ha, by ring⟩
~~~

</details>

*Theorem.* If $D=ad-bc$ is nonzero the unique solution is
$x=(du-bv)/D$ and $y=(av-cu)/D$.

*Proof.* Multiply the first equation by $d$ and subtract $b$ times the
second. Only $Dx$ survives. Likewise $a$ times the second minus $c$
times the first isolates $Dy$. Conversely insert the formulas, clear
the nonzero denominator and collect $Du$ and $Dv$ respectively.

<details>
<summary>Lean 4 · solvePair</summary>

~~~lean
theorem solvePair (a b c d u v x y : ℝ) (h : a*d-b*c ≠ 0) :
    (a*x+b*y = u ∧ c*x+d*y = v) ↔
    (x = (d*u-b*v)/(a*d-b*c) ∧ y = (a*v-c*u)/(a*d-b*c)) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · rw [eq_div_iff h]
      linear_combination d*h₁ - b*h₂
    · rw [eq_div_iff h]
      linear_combination a*h₂ - c*h₁
  · rintro ⟨rfl,rfl⟩
    constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring
~~~

</details>

*Example.* The system $y=2$ and $3x+y=8$ has zero first pivot.
Exchange the rows, substitute $y=2$ and obtain $x=2$.

<details>
<summary>Lean 4 · pivotExample</summary>

~~~lean
theorem pivotExample (x y : ℝ) :
    (y = 2 ∧ 3*x+y = 8) ↔ (x = 2 ∧ y = 2) := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
~~~

</details>

*Exercise.* Choose the first pivot to have largest absolute value in its
column. Bound the amplification of a perturbation $\delta$ from the
first equation in the elimination step.

*Hint.* The change in the reduced right-hand side is $-(c/a)\delta$.

*Solution.* Since $|c|≤|a|$ and the pivot is nonzero, the multiplier
has magnitude at most one. Multiply this bound by $|\delta|$. This
controls one update, without bounding the full solution error.

<details>
<summary>Lean 4 · pivotControl</summary>

~~~lean
theorem pivotControl (a c δ : ℝ) (ha : a ≠ 0) (hc : |c| ≤ |a|) :
    |-(c/a)*δ| ≤ |δ| := by
  rw [abs_mul, abs_neg, abs_div]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (abs_pos.mpr ha)).mpr hc)
~~~

</details>

<a id="ch-5"></a>

## 5. Residuals, conditioning and coupled equations

A small residual can coexist with a large error. Take a model with
equations $x+y=u$ and $x+(1+e)y=v$. Let $X,Y$ be computed coordinates
and $x,y$ the exact ones. The two residuals are the changes in the
left-hand sides.

*Scope.* For a linear map the change and the derivative agree. For
a nonlinear map we also track the discarded quadratic terms explicitly.

*Lemma.* Subtracting the first residual from the second leaves
$e(Y-y)$.

*Proof.* Both contain the same error in $x$. The common unit multiple
of the error in $y$ cancels too.

<details>
<summary>Lean 4 · residualDifference</summary>

~~~lean
lemma residualDifference (e X Y x y : ℝ) :
    (X+(1+e)*Y-(x+(1+e)*y)) - (X+Y-(x+y)) = e*(Y-y) := by ring
~~~

</details>

*Theorem.* If both residuals have magnitude at most $s$ and $e$ is
positive, the error in $y$ has magnitude at most $2s/e$.

*Proof.* Apply the triangle inequality to the residual difference.
The sum of residual magnitudes is bounded by twice $s$. Divide by the
positive coefficient. A small $e$ therefore weakens the guarantee.

<details>
<summary>Lean 4 · sensitivity</summary>

~~~lean
theorem sensitivity (e X Y x y s : ℝ) (he : 0 < e)
    (h₁ : |X+Y-(x+y)| ≤ s) (h₂ : |X+(1+e)*Y-(x+(1+e)*y)| ≤ s) :
    |Y-y| ≤ 2*s/e := by
  rw [le_div_iff₀ he, mul_comm, ← abs_of_pos he, ← abs_mul,
    ← residualDifference e X Y x y]
  exact (abs_sub _ _).trans (by linarith)
~~~

</details>

*Example.* With exact solution zero, take $X=-1,Y=1$ and $e=1/1000$.
The residuals are zero and one thousandth, despite a whole unit of
error in the second coordinate.

<details>
<summary>Lean 4 · badCondition</summary>

~~~lean
theorem badCondition :
    (-1+1 : ℝ) = 0 ∧ (-1+(1+1/1000)*1 : ℝ) = 1/1000 := by norm_num
~~~

</details>

*Exercise.* For the coupled equations $x^2+y^2=1$ and $x-y=0$,
choose Newton corrections $p,q$ that cancel the constant and linear
terms. What residuals remain?

*Hint.* Write down the conditions $2xp+2yq=1-x^2-y^2$ and $p-q=y-x$.

*Solution.* Expansion leaves $p^2+q^2$ in the first equation. The second
equation is linear, so the correction solves it exactly. These conditions
are useful even before choosing an elimination method.

<details>
<summary>Lean 4 · coupledNewton</summary>

~~~lean
theorem coupledNewton (x y p q : ℝ) (h₁ : 2*x*p+2*y*q = 1-x^2-y^2)
    (h₂ : p-q = y-x) : (x+p)^2+(y+q)^2-1 = p^2+q^2 ∧ (x+p)-(y+q) = 0 := by
  constructor
  · nlinarith
  · linarith
~~~

</details>

<a id="ch-6"></a>

## 6. Fitting more data than unknowns

A transducer returns $u,v,w$ at settings $0,1,2$. The prediction is
$a+bx$. Unless the response increments agree, no line will meet all
three data points. Choose a line by minimizing the sum of squares of
its residuals. A residual here means observed minus fitted value.

*Scope.* We assign equal weights to the three measurements. A separate
argument would be needed to connect the criterion to a noise distribution.

*Lemma.* Change the predicted column by $(p,p+q,p+2q)$. If the
residuals sum to zero and their first moment vanishes, the total
squared error increases by exactly the squared length of this change.

*Proof.* Expand each new residual square. The mixed terms sum to
$-2p(r+s+t)-2q(s+2t)$, which vanishes by the two hypotheses. This
leaves only the original squares and the three adjustment squares.

<details>
<summary>Lean 4 · lineNormal</summary>

~~~lean
lemma lineNormal (r s t p q : ℝ) (hs : r+s+t = 0) (hm : s+2*t = 0) :
    (r-p)^2+(s-(p+q))^2+(t-(p+2*q))^2 =
    r^2+s^2+t^2 + (p^2+(p+q)^2+(p+2*q)^2) := by
  linear_combination -2*p*hs - 2*q*hm
~~~

</details>

*Theorem.* Write $m=(u+v+w)/3$ and $d=(w-u)/2$. Set $b=d$ and
$a=m-d$. This line minimizes the squared error over all intercepts
and slopes.

*Proof.* At the three settings the predictions are $m-d,m,m+d$.
The residuals sum to zero by the choice of $m$. Their first moment
is $v-m+2(w-m-d)$, also zero by substitution. Compare any other
line by taking its coefficient differences in the lemma. The added
cost cannot be negative because it is a sum of squares.

<details>
<summary>Lean 4 · residualCost, fittedMinimum</summary>

~~~lean
def residualCost (u v w a b : ℝ) :=
  (u-a)^2+(v-(a+b))^2+(w-(a+2*b))^2

theorem fittedMinimum (u v w a b : ℝ) :
    let m := (u+v+w)/3
    let d := (w-u)/2
    residualCost u v w (m-d) d ≤ residualCost u v w a b := by
  let m := (u+v+w)/3
  let d := (w-u)/2
  have decomp :
      residualCost u v w a b = residualCost u v w (m-d) d +
      ((a-(m-d))^2+(a+b-m)^2+(a+2*b-(m+d))^2) := by
    unfold residualCost m d
    ring
  dsimp only
  rw [decomp]
  exact le_add_of_nonneg_right (by positivity)
~~~

</details>

*Example.* Settings $0,1,2$ give responses $2,5,6$. The fitted
intercept is $7/3$ and the slope is two, giving cost $2/3$.

<details>
<summary>Lean 4 · fitExample</summary>

~~~lean
theorem fitExample :
    (2+5+6 : ℝ)/3-(6-2)/2 = 7/3 ∧ residualCost 2 5 6 (7/3) 2 = 2/3 := by
  norm_num [residualCost]
~~~

</details>

*Exercise.* Determine exactly when the readings admit an exact line.

*Hint.* Take the second difference, the change in successive increments.

*Solution.* For a line both increments are $b$, so $u-2v+w=0$.
Conversely put $a=u$ and $b=v-u$. The last prediction is $2v-u$,
equal to $w$ by the condition.

<details>
<summary>Lean 4 · exactLine</summary>

~~~lean
theorem exactLine (u v w : ℝ) :
    (∃ a b : ℝ, u = a ∧ v = a+b ∧ w = a+2*b) ↔ u-2*v+w = 0 := by
  constructor
  · rintro ⟨a,b,h₁,h₂,h₃⟩
    linarith
  · intro h
    exact ⟨u,v-u,rfl,by ring,by linarith⟩
~~~

</details>

<a id="ch-7"></a>

## 7. Interpolation between neighboring samples

Normalize the distance from the left node $a$ to a fraction $t$ of
the interval from $a$ to $b$. The value at the intermediate point is
estimated as $(1-t)u+tv$. A line through the end values determines the
entire segment. Connecting several such segments gives a piecewise
linear interpolant.

*Scope.* For $0≤t≤1$ this is interpolation. Outside this range it is
extrapolation. The algebra remains meaningful there, while the bound
by the two endpoint values can fail.

<details>
<summary>Lean 4 · mix</summary>

~~~lean
def mix (u v t : ℝ) := (1-t)*u+t*v
~~~

</details>

*Lemma.* Sampling any affine function $f(x)=cx+d$ at both ends and
interpolating exactly reproduces the function at the mixed coordinate.

*Proof.* The coefficients of $c$ give $c((1-t)a+tb)$. The two
constant terms add to $d$ because the weights add to one.

<details>
<summary>Lean 4 · exactAffine</summary>

~~~lean
lemma exactAffine (a b c d t : ℝ) :
    mix (c*a+d) (c*b+d) t = c*mix a b t+d := by unfold mix; ring
~~~

</details>

*Theorem.* On the square function, the predicted value minus the exact
value is $t(1-t)(b-a)^2$. For an interior point this lies between zero
and a quarter of the squared interval length.

*Proof.* Expand the square of the mixed coordinate. The difference
factors into the product displayed above. Both weights are nonnegative
inside the interval. Completing a square gives
$1/4-t(1-t)=(t-1/2)^2$, proving the upper bound.

<details>
<summary>Lean 4 · squareInterpolation</summary>

~~~lean
theorem squareInterpolation (a b t : ℝ) (hl : 0 ≤ t) (hr : t ≤ 1) :
    let E := mix (a^2) (b^2) t - (mix a b t)^2
    E = t*(1-t)*(b-a)^2 ∧ 0 ≤ E ∧ E ≤ (b-a)^2/4 := by
  have h : mix (a^2) (b^2) t - (mix a b t)^2 = t*(1-t)*(b-a)^2 := by
    unfold mix
    ring
  dsimp
  rw [h]
  have ht := sub_nonneg.mpr hr
  refine ⟨rfl, by positivity, ?_⟩
  nlinarith [sq_nonneg ((t-1/2)*(b-a))]
~~~

</details>

*Example.* Using samples at two and four to predict the square at
three gives ten. The exact value is nine, so the upper bound of one
is attained.

<details>
<summary>Lean 4 · middleGap</summary>

~~~lean
theorem middleGap : mix (2^2) (4^2) (1/2) - 3^2 = 1 := by norm_num [mix]
~~~

</details>

*Exercise.* Four corner values $a,b,c,d$ are arranged in two rows.
Interpolate first along rows then between rows. Does reversing that
order change the answer?

*Hint.* Compute the coefficient of each corner separately.

*Solution.* In either order the weights are $(1-x)(1-y)$, $x(1-y)$,
$(1-x)y$ and $xy$. Thus the two nested computations agree in exact
arithmetic. This procedure is bilinear interpolation.

<details>
<summary>Lean 4 · bilinear</summary>

~~~lean
theorem bilinear (a b c d x y : ℝ) :
    mix (mix a b x) (mix c d x) y = mix (mix a c y) (mix b d y) x := by
  unfold mix
  ring
~~~

</details>

<a id="ch-8"></a>

## 8. Cubic segments with matched slopes

Specify values $a,b$ at local coordinates zero and one and local slopes
$p,q$. A cubic Hermite segment is a polynomial meeting these four
conditions. A spline joins polynomial pieces at common nodes, or knots.
When the horizontal coordinates have been normalized, slopes must be
converted to the same physical units before matching them.

*Scope.* We construct a segment and match first derivatives on an equally
spaced unit grid. A twice continuously differentiable cubic spline needs
additional conditions on the second derivatives.

<details>
<summary>Lean 4 · segment</summary>

~~~lean
def segment (a b p q t : ℝ) :=
  a + p*t + (3*(b-a)-2*p-q)*t^2 + (2*(a-b)+p+q)*t^3
~~~

</details>

*Lemma.* The endpoints of the segment are $a$ and $b$.

*Proof.* At zero every nonconstant term vanishes. At one the slope
terms cancel, and the value terms add to $a+3(b-a)+2(a-b)=b$.

<details>
<summary>Lean 4 · segmentEnds</summary>

~~~lean
lemma segmentEnds (a b p q : ℝ) :
    segment a b p q 0 = a ∧ segment a b p q 1 = b := by
  unfold segment
  constructor <;> ring
~~~

</details>

*Theorem.* The derivative exists and equals $p+2At+3Bt^2$, where
$A$ and $B$ are the quadratic and cubic coefficients respectively.

*Proof.* Differentiate the constant and linear terms to get $p$.
The power rule gives $2t$ and $3t^2$ for the remaining powers. Their
constant coefficients can be carried through the derivative.

<details>
<summary>Lean 4 · segmentDerivative</summary>

~~~lean
theorem segmentDerivative (a b p q t : ℝ) :
    HasDerivAt (segment a b p q)
      (p+2*(3*(b-a)-2*p-q)*t+3*(2*(a-b)+p+q)*t^2) t := by
  have ht := hasDerivAt_id' t
  have D := ((((ht.const_mul p).const_add a).fun_add
    ((ht.pow 2).const_mul (3*(b-a)-2*p-q))).fun_add
    ((ht.pow 3).const_mul (2*(a-b)+p+q)))
  convert D using 1
  · rfl
  · norm_num
    ring
~~~

</details>

*Example.* Evaluate the rate at zero to get $p$ and at one to get
$p+2A+3B=q$. Consecutive segments that use the same slope for their
shared knot therefore have equal one-sided rates there.

<details>
<summary>Lean 4 · segmentSlopes</summary>

~~~lean
theorem segmentSlopes (a b p q : ℝ) :
    deriv (segment a b p q) 0 = p ∧ deriv (segment a b p q) 1 = q := by
  rw [(segmentDerivative a b p q 0).deriv, (segmentDerivative a b p q 1).deriv]
  constructor <;> ring
~~~

</details>

*Exercise.* Join a segment from $a$ to $b$ with a segment from $b$
to $c$. Use slopes $p,q,r$ at the three nodes. Verify both matching
conditions.

*Hint.* The right endpoint of the left piece has local coordinate one.

*Solution.* Both values equal $b$ by the endpoint lemma. Both local
derivatives equal $q$ by the slope calculation. Unit interval lengths
make the local and physical rates identical.

<details>
<summary>Lean 4 · matchKnot</summary>

~~~lean
theorem matchKnot (a b c p q r : ℝ) :
    segment a b p q 1 = segment b c q r 0 ∧
    deriv (segment a b p q) 1 = deriv (segment b c q r) 0 := by
  rw [(segmentEnds a b p q).2, (segmentEnds b c q r).1,
      (segmentSlopes a b p q).2, (segmentSlopes b c q r).1]
  exact ⟨rfl,rfl⟩
~~~

</details>

<a id="ch-9"></a>

## 9. Quadrature workshop on a curved signal

Suppose a sensor returns $f(t)=t^2$. A data logger may keep only the
endpoints or only the midpoint of an interval. On $[a,b]$ the trapezoid
rule multiplies width by the average of the endpoint values. The midpoint
rule multiplies width by the value at the center. We can measure their
errors exactly against the integral.

*Scope.* For integration we use the fundamental theorem of calculus,
which evaluates an integral of a continuous function by the endpoint
difference of an antiderivative. The polynomial calculations hold for
oriented intervals. Error signs stated in words assume $a<b$.

<details>
<summary>Lean 4 · trap, middle, parabola</summary>

~~~lean
def trap (f : ℝ → ℝ) (a b : ℝ) := (b-a)*(f a+f b)/2
def middle (f : ℝ → ℝ) (a b : ℝ) := (b-a)*f ((a+b)/2)
def parabola (t : ℝ) := t^2
~~~

</details>

*Lemma.* The exact integral is $(b^3-a^3)/3$.

*Proof.* Differentiating $t^3/3$ gives $t^2$. Apply the interval
power rule, proved in Mathlib from this antiderivative calculation.

<details>
<summary>Lean 4 · exactArea</summary>

~~~lean
lemma exactArea (a b : ℝ) : (∫ t in a..b, parabola t) = (b^3-a^3)/3 := by
  unfold parabola
  rw [integral_pow]
  norm_num
~~~

</details>

*Theorem.* For a single interval of width $h$, the trapezoid overestimates
area by $h^3/6$ while the midpoint underestimates by $h^3/12$.

*Proof.* Expand the exact area with $b=a+h$. It is
$a^2h+ah^2+h^3/3$. The two approximations have identical first two
terms. The final coefficients are $1/2$ and $1/4$ respectively.
Subtracting gives the signed errors.

<details>
<summary>Lean 4 · ruleErrors</summary>

~~~lean
theorem ruleErrors (a h : ℝ) :
    trap parabola a (a+h) - (∫ t in a..a+h, parabola t) = h^3/6 ∧
    middle parabola a (a+h) - (∫ t in a..a+h, parabola t) = -h^3/12 := by
  rw [exactArea]
  unfold trap middle parabola
  constructor <;> ring
~~~

</details>

*Example.* From zero to three the exact area is nine. The coarse
trapezoid gives $27/2$, while the midpoint gives $27/4$. A weighted
average with one part trapezoid and two parts midpoint gives nine.

<details>
<summary>Lean 4 · coarseRules</summary>

~~~lean
theorem coarseRules :
    trap parabola 0 3 = 27/2 ∧ middle parabola 0 3 = 27/4 ∧
    (∫ t in (0:ℝ)..3, parabola t) = 9 := by
  rw [exactArea]
  norm_num [trap,middle,parabola]
~~~

</details>

*Workshop exercise.* Does this cancellation work for every interval?
Can two narrower trapezoids help even if the logger stores only endpoints?

*Hint.* Compare the cubic terms, then halve the step twice in the sum
of the local errors.

*Solution.* The weighted error is $(h^3/6-2h^3/12)/3=0$. The resulting
rule has weights $1,4,1$ divided by six, Simpson's rule. Two trapezoids
give error $2(h/2)^3/6=h^3/24$, a quarter of the original error.
Thus the difference between the coarse and fine trapezoids equals three
times the remaining fine error in this model.

<details>
<summary>Lean 4 · simpsonSquare, refinePanel</summary>

~~~lean
theorem simpsonSquare (a h : ℝ) :
    (trap parabola a (a+h) + 2*middle parabola a (a+h))/3 =
      (∫ t in a..a+h, parabola t) := by
  obtain ⟨ht,hm⟩ := ruleErrors a h
  linarith

theorem refinePanel (a h : ℝ) :
    let fine := trap parabola a (a+h/2) + trap parabola (a+h/2) (a+h)
    fine - (∫ t in a..a+h, parabola t) = h^3/24 ∧
    trap parabola a (a+h) - fine = 3*(fine - (∫ t in a..a+h, parabola t)) := by
  dsimp only
  rw [exactArea]
  unfold trap parabola
  constructor <;> ring
~~~

</details>

<a id="ch-10"></a>

## 10. Initial values and local truncation error

An initial-value problem specifies a rate $y'=f(t,y)$ and a starting
value. Euler's step adds $h$ times the current rate. The explicit
midpoint method first predicts a half-step by Euler's rule, evaluates
the rate there and then uses that rate for the entire step. A local
error compares one step from exact data with the exact next value.

*Scope.* We analyze the exact solution $y(t)=t^3$ of $y'=3t^2$,
$y(0)=0$. The rate in this example ignores the current state.
We take signed error to mean approximate minus exact.

<details>
<summary>Lean 4 · euler, midpointStep, cubicRate</summary>

~~~lean
def euler (f : ℝ → ℝ → ℝ) (t y h : ℝ) := y+h*f t y
def midpointStep (f : ℝ → ℝ → ℝ) (t y h : ℝ) :=
  y+h*f (t+h/2) (euler f t y (h/2))
def cubicRate (t _y : ℝ) := 3*t^2
~~~

</details>

*Lemma.* The cubic has the specified initial value and derivative.

*Proof.* Its constant term is zero and the power rule contributes
the exponent three as multiplier, leaving the square.

<details>
<summary>Lean 4 · cubicSolution</summary>

~~~lean
lemma cubicSolution : (0:ℝ)^3 = 0 ∧
    ∀ t : ℝ, HasDerivAt (fun s => s^3) (cubicRate t (t^3)) t := by
  constructor
  · norm_num
  · intro t
    simpa [cubicRate] using! (hasDerivAt_id' t).fun_pow 3
~~~

</details>

*Theorem.* The Euler error is $-3th^2-h^3$. The midpoint error is
$-h^3/4$, independent of the starting time.

*Proof.* Expand $(t+h)^3$. Both methods reproduce $t^3+3t^2h$.
Midpoint also contributes $3th^2+3h^3/4$ from the displaced rate.
Subtract the exact cubic to recover the remaining terms.

<details>
<summary>Lean 4 · cubicSteps</summary>

~~~lean
theorem cubicSteps (t h : ℝ) :
    euler cubicRate t (t^3) h - (t+h)^3 = -3*t*h^2-h^3 ∧
    midpointStep cubicRate t (t^3) h - (t+h)^3 = -h^3/4 := by
  unfold midpointStep euler cubicRate
  constructor <;> ring
~~~

</details>

*Example.* From time one to time two the exact value rises from one
to eight. Euler gives four. Midpoint gives $31/4$, missing one quarter.

<details>
<summary>Lean 4 · cubicExample</summary>

~~~lean
theorem cubicExample :
    euler cubicRate 1 1 1 = 4 ∧ midpointStep cubicRate 1 1 1 = 31/4 ∧
    (2:ℝ)^3 = 8 := by norm_num [midpointStep,euler,cubicRate]
~~~

</details>

*Exercise.* Replace one midpoint step by two half-steps. Does the
second half-step correct the first error?

*Hint.* The rate is independent of the current state.

*Solution.* An error in the starting height passes unchanged into the
next step. Each half contributes $-(h/2)^3/4$, so the total is
$-h^3/16$. This is one quarter of the single-step error, with the same sign.

<details>
<summary>Lean 4 · halfSteps</summary>

~~~lean
theorem halfSteps (t h : ℝ) :
    let y := midpointStep cubicRate t (t^3) (h/2)
    midpointStep cubicRate (t+h/2) y (h/2) - (t+h)^3 = -h^3/16 := by
  dsimp [midpointStep,cubicRate]
  ring
~~~

</details>

<a id="ch-11"></a>

## 11. Stability over many steps

In the decay law $y'=-ky$ with $k>0$, a forward Euler step multiplies
the current value by $1-kh$. Let $z=kh$ measure the step relative to
the decay time. Stability for this test means that the magnitude never
increases, for any starting value. It allows an alternating sign.

*Scope.* We analyze propagation in exact arithmetic for the scalar
linear law. A stable step can still be inaccurate or change the sign of
a quantity that is physically nonnegative.

<details>
<summary>Lean 4 · evolve</summary>

~~~lean
def evolve (z y : ℝ) : ℕ → ℝ
  | 0 => y
  | n+1 => (1-z)*evolve z y n
~~~

</details>

*Lemma.* After $n$ steps, the value is $(1-z)^ny$.

*Proof.* At zero steps the factor is one. Given the formula at step
$n$, multiplying by the same factor introduces exactly one more power.

<details>
<summary>Lean 4 · evolutionLaw</summary>

~~~lean
lemma evolutionLaw (z y : ℝ) (n : ℕ) : evolve z y n = (1-z)^n*y := by
  induction n with
  | zero => simp [evolve]
  | succ n ih => rw [evolve, ih, pow_succ]; ring
~~~

</details>

*Theorem.* Every step is nonexpanding for every initial value exactly
when $0≤z≤2$.

*Proof.* Test a single step starting at one. Its magnitude is
$|1-z|$, which is at most one precisely on the indicated interval.
Conversely, multiplying any magnitude by a nonnegative factor at most
one cannot increase it. Apply this to the current value at every step.

<details>
<summary>Lean 4 · eulerStability</summary>

~~~lean
theorem eulerStability (z : ℝ) :
    (∀ y : ℝ, ∀ n : ℕ, |evolve z y (n+1)| ≤ |evolve z y n|) ↔ 0 ≤ z ∧ z ≤ 2 := by
  constructor
  · intro h
    have h₀ := h 1 0
    simp only [evolve,mul_one,abs_one,abs_le] at h₀
    constructor <;> linarith
  · rintro ⟨hl,hr⟩ y n
    have hz : |1-z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [evolve, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hz
~~~

</details>

*Example.* For $z=3$ and starting value one, the first three computed
values are negative two, four and negative eight. The signs alternate
and the magnitudes double.

<details>
<summary>Lean 4 · unstable</summary>

~~~lean
theorem unstable :
    evolve 3 1 1 = -2 ∧ evolve 3 1 2 = 4 ∧ evolve 3 1 3 = -8 := by
  norm_num [evolutionLaw]
~~~

</details>

*Exercise.* In backward Euler the new value $v$ solves $v=y-zv$.
Check the solution and bound its magnitude for every $z≥0$.

*Hint.* Collect the two multiples of $v$ before dividing.

*Solution.* The coefficient $1+z$ is at least one, so there is a unique
solution $y/(1+z)$. Divide the old magnitude by this positive number
to see that even a very large step remains nonexpanding.

<details>
<summary>Lean 4 · implicitStep</summary>

~~~lean
theorem implicitStep (y z v : ℝ) (hz : 0 ≤ z) :
    (v = y-z*v ↔ v = y/(1+z)) ∧ |y/(1+z)| ≤ |y| := by
  have hp : 0 < 1+z := by linarith
  constructor
  · rw [eq_div_iff hp.ne']
    constructor <;> intro h <;> nlinarith
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    nlinarith [mul_nonneg (abs_nonneg y) hz]
~~~

</details>

<a id="ch-12"></a>

## 12. Boundary values and vibration workshop

A boundary-value problem fixes values at two ends. Place two interior
nodes between fixed zero endpoints with spacing $h$. At one node, the
negative second-difference operator takes twice the center value minus
the left and right values, divided by $h^2$. For the two interior values
$x,y$ the scaled operator therefore returns $(2x-y,2y-x)$.

*Scope.* We solve this finite system and identify both of its vibration
modes. A mode is a nonzero vector that the operator scales without
changing its direction. A continuous string has additional modes that
this grid cannot resolve.

*Lemma.* On the quadratic $a t^2+bt+c$, the unscaled central second
difference is $2ah^2$.

*Proof.* Add the values at $t+h$ and $t-h$. Terms odd in $h$ cancel.
Subtracting twice the value at $t$ removes everything except the two
quadratic step terms. The negative operator reverses this sign.

<details>
<summary>Lean 4 · secondDifference</summary>

~~~lean
lemma secondDifference (a b c t h : ℝ) :
    let f := fun s => a*s^2+b*s+c
    f (t+h)-2*f t+f (t-h) = 2*a*h^2 := by
  dsimp
  ring
~~~

</details>

*Theorem.* For scaled loads $u,v$ the boundary system has unique
solution $x=(2u+v)/3$, $y=(u+2v)/3$.

*Proof.* Double the first equation and add the second to isolate $3x$.
Double the second and add the first to isolate $3y$. Substitution gives
the reverse implication, establishing existence and uniqueness together.

<details>
<summary>Lean 4 · boundarySolve</summary>

~~~lean
theorem boundarySolve (x y u v : ℝ) :
    (2*x-y = u ∧ 2*y-x = v) ↔ (x = (2*u+v)/3 ∧ y = (u+2*v)/3) := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
~~~

</details>

*Example.* Equal unit loads give unit displacements at both interior
nodes. Equal displacements give the same pair back under the scaled
operator. Opposite displacements instead acquire a factor of three.

<details>
<summary>Lean 4 · modes</summary>

~~~lean
theorem modes (t : ℝ) :
    (2*t-t,2*t-t) = (t,t) ∧ (2*t-(-t),2*(-t)-t) = (3*t,3*(-t)) := by
  constructor <;> apply Prod.ext <;> dsimp <;> ring
~~~

</details>

*Workshop exercise.* Could an additional eigenvalue be hidden in this
two-node system?

*Hint.* Add and subtract the two equations for a vector scaled by $k$.

*Solution.* Addition gives $(k-1)(x+y)=0$. Subtraction gives
$(k-3)(x-y)=0$. If $k$ were distinct from both one and three, then the
sum and difference would vanish together, forcing $x=y=0$. A mode must
be nonzero. The two examples therefore exhaust all possible eigenvalues.

<details>
<summary>Lean 4 · onlyModes</summary>

~~~lean
theorem onlyModes (x y k : ℝ) (hn : x ≠ 0 ∨ y ≠ 0)
    (hx : 2*x-y = k*x) (hy : 2*y-x = k*y) : k = 1 ∨ k = 3 := by
  by_cases h₁ : k = 1
  · exact Or.inl h₁
  by_cases h₃ : k = 3
  · exact Or.inr h₃
  have hs : (k-1)*(x+y) = 0 := by nlinarith
  have hd : (k-3)*(x-y) = 0 := by nlinarith
  have hsum := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr h₁)
  have hdiff := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h₃)
  rcases hn with h|h
  · exact (h (by linarith)).elim
  · exact (h (by linarith)).elim

~~~

</details>
