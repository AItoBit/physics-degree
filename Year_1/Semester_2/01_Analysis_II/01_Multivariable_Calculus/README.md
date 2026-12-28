# Multivariable Calculus

[Semester library](../../README.md) · [Lean source](Multivariable.lean) · [Verification](../../Verification.md#multivariable)

**12 chapters** · 52 named theorems and lemmas · 2 definitions

![Chapter 9. Read each vertical slice from the horizontal axis to the diagonal. Its height x weights the right side more heavily, placing the mean horizontal coordinate at two thirds of the base.](figure.svg)

*Chapter 9. Read each vertical slice from the horizontal axis to the diagonal. Its height x weights the right side more heavily, placing the mean horizontal coordinate at two thirds of the base.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [Measuring a shadow](#ch-1) | 5 | [L32](Multivariable.lean#L32) |
| 2 | [Lines, planes and sections](#ch-2) | 4 | [L84](Multivariable.lean#L84) |
| 3 | [Limits that depend on the road](#ch-3) | 5 | [L133](Multivariable.lean#L133) |
| 4 | [Differential and tangent plane](#ch-4) | 6 | [L194](Multivariable.lean#L194) |
| 5 | [The chain rule along a track](#ch-5) | 4 | [L247](Multivariable.lean#L247) |
| 6 | [Curvature and a partial differential equation](#ch-6) | 4 | [L293](Multivariable.lean#L293) |
| 7 | [A minimum with a certificate](#ch-7) | 4 | [L338](Multivariable.lean#L338) |
| 8 | [Workshop on a constrained design](#ch-8) | 5 | [L389](Multivariable.lean#L389) |
| 9 | [Counting slices](#ch-9) | 4 | [L436](Multivariable.lean#L436) |
| 10 | [Polar coordinates and Jacobians](#ch-10) | 6 | [L481](Multivariable.lean#L481) |
| 11 | [Volume by three integrations](#ch-11) | 3 | [L541](Multivariable.lean#L541) |
| 12 | [Workshop on a tilted panel](#ch-12) | 4 | [L586](Multivariable.lean#L586) |

A weather station measures a temperature at one point. An aircraft passing it
measures a rate. Which part of that rate comes from the landscape and which
part from the aircraft? We will keep the function, the point and the direction
separate, then use the same coordinates to count area and mass.

**Reading routes.** For a first reading, work through the chapters in order.
For optimization, take 1, 4–8. For mass and geometry, take 1–2 and 9–12.
A pair is written $(x,y)$. All coordinates are real. A derivative statement
asserts existence as well as the stated rate. An integral with exchanged
limits changes sign. We use the one-variable differentiation rules and the
fundamental theorem of calculus, identified where they enter.

<a id="ch-1"></a>

## 1. Measuring a shadow

*Scope.* Euclidean coordinates in the plane. Squared length is the sum of
the coordinate squares. The dot product of $(a,b)$ and $(x,y)$ is $ax+by$.
Their oriented area is the signed determinant $ay-bx$.

**Lemma (two squares).** The squared dot product plus the squared oriented
area equals the product of squared lengths. Expand both squares. Their mixed
terms are $2abxy$ and $-2abxy$, leaving exactly the four products on the right.

<details>
<summary>Lean 4 · twoSquares</summary>

~~~lean
lemma twoSquares (a b x y : ℝ) :
    (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2) := by ring
~~~

</details>

**Theorem (shadow bound).** The square of the dot product cannot exceed
that product. Dropping a nonnegative square proves the inequality. Equality
requires the oriented area to vanish, even when a vector is zero.

<details>
<summary>Lean 4 · shadow, shadowExact</summary>

~~~lean
theorem shadow (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  rw [← twoSquares]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem shadowExact (a b x y : ℝ) :
    (a*x+b*y)^2 = (a^2+b^2)*(x^2+y^2) ↔ a*y-b*x = 0 := by
  rw [← twoSquares]
  constructor
  · intro h
    have hzero : (a*y-b*x)^2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hzero
  · intro h
    simp [h]
~~~

</details>

**Exercise.** A unit heading $(x,y)$ points into a wind $(3,4)$. Can its
wind component exceed five? *Hint.* Bound the square before taking signs.
**Solution.** The squared component is at most $25$. A component larger than five has
larger square. The heading $(3/5,4/5)$ attains five and has unit length.

<details>
<summary>Lean 4 · wind, windExample</summary>

~~~lean
theorem wind (x y : ℝ) (h : x^2 + y^2 = 1) : 3*x + 4*y ≤ 5 := by
  have k := shadow 3 4 x y
  rw [h] at k
  nlinarith

theorem windExample :
    (3/5 : ℝ)^2 + (4/5 : ℝ)^2 = 1 ∧ 3*(3/5 : ℝ)+4*(4/5 : ℝ) = 5 := by
  norm_num
~~~

</details>

<a id="ch-2"></a>

## 2. Lines, planes and sections

*Scope.* A plane with normal $(a,b,c)$ through $(p,q,r)$ consists of points
satisfying $a(x-p)+b(y-q)+c(z-r)=0$. At least one normal component must
be nonzero to describe a proper plane.

**Line test.** Move by $t(u,v,w)$. Factoring out $t$ shows that every
point stays in the plane if and only if the direction has zero dot product
with the normal. For the reverse inference, inspect the point at time one.

<details>
<summary>Lean 4 · lineTest</summary>

~~~lean
theorem lineTest (a b c p q r u v w : ℝ) :
    (∀ t : ℝ, a*(p+t*u-p)+b*(q+t*v-q)+c*(r+t*w-r) = 0) ↔
      a*u+b*v+c*w = 0 := by
  constructor
  · intro h
    simpa using h 1
  · intro h t
    calc
      _ = t*(a*u+b*v+c*w) := by ring
      _ = 0 := by rw [h, mul_zero]
~~~

</details>

**Example.** A unit sphere cut by $z=h$ leaves squared planar radius
$1-h^2$. Subtract the same $h^2$ on each side. If $h>1$ this quantity is
negative, excluding every real point.

<details>
<summary>Lean 4 · sectionRadius, missingSection</summary>

~~~lean
theorem sectionRadius (x y h : ℝ) :
    x^2+y^2+h^2 = 1 ↔ x^2+y^2 = 1-h^2 := by constructor <;> intro <;> linarith

theorem missingSection (x y h : ℝ) (hh : 1 < h) :
    x^2+y^2+h^2 ≠ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
~~~

</details>

**Exercise.** Describe the cut at $h=1$. *Hint.* A sum of two squares
can vanish only if each vanishes. **Solution.** Nonnegativity gives
$x^2≤0$ and $y^2≤0$, hence the only possibility is the north pole.
Substitution proves that the pole belongs.

<details>
<summary>Lean 4 · northPole</summary>

~~~lean
theorem northPole (x y : ℝ) : x^2+y^2+(1:ℝ)^2 = 1 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  · rintro ⟨rfl,rfl⟩
    norm_num
~~~

</details>

<a id="ch-3"></a>

## 3. Limits that depend on the road

*Scope.* Continuity at a point means that every sufficiently close input
has an output as close to the target value as requested. A continuous map
must preserve limits along every continuous path.

**The problem.** The field $xy/(x^2+y^2)$ has no prescribed value at the
origin. Lean uses zero for division by zero. We test that particular
extension, then rule out every other choice by two incompatible traces.

<details>
<summary>Lean 4 · signal</summary>

~~~lean
def signal (p : ℝ × ℝ) : ℝ := p.1*p.2/(p.1^2+p.2^2)
~~~

</details>

**Example.** The horizontal trace vanishes because its numerator does.
On the diagonal off the origin cancel $t^2$ to get one half.

<details>
<summary>Lean 4 · horizontal, diagonal</summary>

~~~lean
lemma horizontal (t : ℝ) : signal (t,0) = 0 := by simp [signal]

lemma diagonal (t : ℝ) (ht : t ≠ 0) : signal (t,t) = 1/2 := by
  change t*t/(t^2+t^2) = 1/2
  have hp : 0 < t^2+t^2 := by positivity
  field_simp
  ring
~~~

</details>

**Theorem.** No continuous extension exists. Continuity at zero with
tolerance $1/5$ supplies a positive radius $d$. Both $(d/2,0)$ and
$(d/2,d/2)$ lie inside it in the product metric, which takes the larger
coordinate distance. Their readings differ by $1/2$. Two readings each
within $1/5$ of one number must differ by less than $2/5$, a contradiction.

<details>
<summary>Lean 4 · noExtension</summary>

~~~lean
theorem noExtension (f : ℝ × ℝ → ℝ)
    (hag : ∀ p, p ≠ (0,0) → f p = signal p) : ¬ ContinuousAt f (0,0) := by
  intro hc
  obtain ⟨d, hd, he⟩ := Metric.continuousAt_iff.mp hc (1/5) (by norm_num)
  have ht : 0 < d/2 := by linarith
  have hx := he (x := (d/2,0)) (by
    simp [Prod.dist_eq, abs_of_pos hd, hd])
  have hy := he (x := (d/2,d/2)) (by
    simp [Prod.dist_eq, abs_of_pos hd]; linarith)
  rw [hag _ (by simp [ht.ne']), horizontal, Real.dist_eq, abs_lt] at hx
  rw [hag _ (by simp [ht.ne']), diagonal _ ht.ne', Real.dist_eq, abs_lt] at hy
  linarith
~~~

</details>

**Exercise.** Do the partial derivatives at zero detect this failure?
*Hint.* Freeze one variable at zero. **Solution.** Both traces are the
constant zero, whose derivative is zero. The two partials miss every
diagonal approach.

<details>
<summary>Lean 4 · partialTrap</summary>

~~~lean
theorem partialTrap :
    HasDerivAt (fun t => signal (t,0)) 0 0 ∧
    HasDerivAt (fun t => signal (0,t)) 0 0 := by
  simp only [signal, zero_mul, mul_zero, zero_div]
  exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
~~~

</details>

<a id="ch-4"></a>

## 4. Differential and tangent plane

*Scope.* For a function of two real inputs, a differential is a continuous
linear map whose subtraction leaves an error negligible compared with the
input change. We study the graph $z=x^2+xy+y^2$.

**Partials.** Freeze $y$. Differentiation gives $2x+y$ because $y^2$
is constant. Freezing $x$ gives $x+2y$. A partial here is the ordinary
derivative of the indicated one-variable slice.

<details>
<summary>Lean 4 · bowl, partialX, partialY</summary>

~~~lean
def bowl (x y : ℝ) := x^2 + x*y + y^2

theorem partialX (x y : ℝ) : HasDerivAt (fun t => bowl t y) (2*x+y) x := by
  simpa [bowl] using (((hasDerivAt_id' x).pow 2).fun_add
    ((hasDerivAt_id' x).mul_const y)).add_const (y^2)

theorem partialY (x y : ℝ) : HasDerivAt (fun t => bowl x t) (x+2*y) y := by
  simpa [bowl] using (((hasDerivAt_id' y).const_mul x).const_add (x^2)).fun_add
    ((hasDerivAt_id' y).pow 2)
~~~

</details>

**Exact remainder.** Expand at $(x,y)$ in increments $(h,k)$. Terms
linear in the increments give the tangent plane. The three remaining
terms are exactly the same quadratic evaluated at $(h,k)$. Since
$(h-k)^2≥0$, this error is at most $3(h^2+k^2)/2$. Chapter 7 shows that the error
is nonnegative by completing the square. If $m$ is the larger absolute
increment and is positive, dividing the error by $m$ gives at most $3m$.
This tends to zero with the step. The checked identities below isolate
the expansion and the bound used in this differentiability argument.

<details>
<summary>Lean 4 · tangent, errorUpper</summary>

~~~lean
theorem tangent (x y h k : ℝ) :
    bowl (x+h) (y+k) = bowl x y + (2*x+y)*h + (x+2*y)*k + bowl h k := by
  unfold bowl
  ring

theorem errorUpper (h k : ℝ) : bowl h k ≤ 3*(h^2+k^2)/2 := by
  unfold bowl
  nlinarith [sq_nonneg (h-k)]
~~~

</details>

**Exercise.** Estimate the change from $(1,2)$ with increments
$(1/10,-1/10)$. *Hint.* The slopes are four and five.
**Solution.** The linear change is $-1/10$. The correction is $1/100$,
so the measured change is $-9/100$.

<details>
<summary>Lean 4 · smallMove</summary>

~~~lean
theorem smallMove :
    bowl (1+1/10) (2-1/10) - bowl 1 2 = -9/100 ∧
    bowl (1/10) (-1/10) = 1/100 := by norm_num [bowl]
~~~

</details>

<a id="ch-5"></a>

## 5. The chain rule along a track

*Scope.* A track supplies two differentiable functions of time. No
assumption about a constant velocity is needed.

**Theorem.** If the coordinates at $t$ have rates $u,v$, the reading
changes at rate $(2x+y)u+(x+2y)v$. Differentiate the three summands.
The product rule gives $uy+xv$ from the middle term. Sorting the
coefficients of $u$ and $v$ recovers the two partial derivatives.

<details>
<summary>Lean 4 · track</summary>

~~~lean
theorem track {x y : ℝ → ℝ} {t u v : ℝ} (hx : HasDerivAt x u t)
    (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => bowl (x s) (y s))
      ((2*x t+y t)*u+(x t+2*y t)*v) t := by
  have h := ((hx.pow 2).fun_add (hx.fun_mul hy)).fun_add (hy.pow 2)
  convert h using 1
  · rfl
  · norm_num
    ring
~~~

</details>

**Example.** At $(1,2)$ the gradient is $(4,5)$. The vector $(5,-4)$
is tangent to a level curve to first order. Form the dot product and the
two contributions cancel. This cancellation works for any gradient
$(a,b)$ and velocity $(b,-a)$.

<details>
<summary>Lean 4 · levelDirection, levelExample</summary>

~~~lean
lemma levelDirection (a b : ℝ) : a*b+b*(-a) = 0 := by ring

theorem levelExample : (2*1+2 : ℝ)*5+(1+2*2)*(-4) = 0 := by norm_num
~~~

</details>

**Exercise.** A reading is passed through a differentiable amplifier
$g$. What is the output rate? *Hint.* Treat the reading as a single
input. **Solution.** Multiply the previously computed rate by the
amplifier slope $m$ at the current reading, using the scalar chain rule.

<details>
<summary>Lean 4 · amplifier</summary>

~~~lean
theorem amplifier {x y g : ℝ → ℝ} {t u v m : ℝ} (hx : HasDerivAt x u t)
    (hy : HasDerivAt y v t) (hg : HasDerivAt g m (bowl (x t) (y t))) :
    HasDerivAt (fun s => g (bowl (x s) (y s)))
      (m*((2*x t+y t)*u+(x t+2*y t)*v)) t :=
  hg.comp t (track hx hy)
~~~

</details>

<a id="ch-6"></a>

## 6. Curvature and a partial differential equation

*Scope.* We compute second partials on the whole plane. The Laplacian
is the sum of the second coordinate derivatives. A function whose
Laplacian is zero is called harmonic.

**Lemma.** Both mixed derivatives of the bowl equal one. The first
partial in $x$ is $2x+y$. Taking its derivative in $y$ leaves one.
The other order starts from $x+2y$ and gives the same answer.

<details>
<summary>Lean 4 · mixed</summary>

~~~lean
theorem mixed (x y : ℝ) :
    deriv (fun v => deriv (fun u => bowl u v) x) y = 1 ∧
    deriv (fun u => deriv (fun v => bowl u v) y) x = 1 := by
  simp only [(partialX _ _).deriv, (partialY _ _).deriv]
  exact ⟨((hasDerivAt_id' y).const_add (2*x)).deriv,
    ((hasDerivAt_id' x).add_const (2*y)).deriv⟩
~~~

</details>

**Example.** The second derivative of a square is two. The first
derivative is $2t$. Differentiating this linear function removes $t$.

<details>
<summary>Lean 4 · squareRate, secondSquare</summary>

~~~lean
lemma squareRate (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
  simpa using hasDerivAt_pow 2 x

lemma secondSquare (x : ℝ) :
    deriv (fun s => deriv (fun t : ℝ => t^2) s) x = 2 := by
  simp only [(squareRate _).deriv]
  simp
~~~

</details>

**Exercise.** Is the saddle $x^2-y^2$ harmonic? *Hint.* Keep the minus
sign on the second slice. **Solution.** The first rates are $2x$ and
$-2y$. Differentiating again gives $2$ and $-2$, so the sum vanishes.

<details>
<summary>Lean 4 · saddleHarmonic</summary>

~~~lean
theorem saddleHarmonic (x y : ℝ) :
    deriv (fun s => deriv (fun t => t^2 - y^2) s) x +
    deriv (fun s => deriv (fun t => x^2 - t^2) s) y = 0 := by
  simp only [((squareRate _).sub_const (y^2)).deriv,
    ((squareRate _).const_sub (x^2)).deriv]
  simp
~~~

</details>

<a id="ch-7"></a>

## 7. A minimum with a certificate

*Scope.* A global minimum competes with every point. A local minimum
competes only in a neighborhood. A stationary differential alone gives
no comparison of values.

**Necessary condition.** At an interior local minimum any existing
differential vanishes. Along every line the two one-sided difference
quotients have opposite weak signs. Their common limit must be zero.
The differential applied to each direction is that limit. We invoke
the formal version of this argument in Mathlib.

<details>
<summary>Lean 4 · critical</summary>

~~~lean
theorem critical {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hm : IsLocalMin f p) (hd : HasFDerivAt f L p) : L = 0 :=
  hm.hasFDerivAt_eq_zero hd
~~~

</details>

**Sufficient comparison for the bowl.** Twice the height minus
$x^2+y^2$ equals $(x+y)^2$. Thus the height controls half the squared
distance, and equality with the height at zero forces both coordinates
to vanish.

<details>
<summary>Lean 4 · coercive, minimumUnique</summary>

~~~lean
lemma coercive (x y : ℝ) : x^2+y^2 ≤ 2*bowl x y := by
  unfold bowl
  nlinarith [sq_nonneg (x+y)]

theorem minimumUnique (x y : ℝ) :
    bowl x y ≤ bowl 0 0 ↔ x = 0 ∧ y = 0 := by
  have hc := coercive x y
  norm_num [bowl] at hc ⊢
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  · rintro ⟨rfl,rfl⟩
    norm_num
~~~

</details>

**Exercise.** Why does the same argument fail for the saddle?
*Hint.* Compare the coordinate axes. **Solution.** For every positive
step $h$, one axis gives $-h^2$ and the other gives $h^2$. This
produces values on both sides of the central height, however small
the step.

<details>
<summary>Lean 4 · saddleTest</summary>

~~~lean
theorem saddleTest (h : ℝ) (hp : 0 < h) :
    0^2-h^2 < 0 ∧ 0 < h^2-0^2 := by
  constructor <;> nlinarith
~~~

</details>

<a id="ch-8"></a>

## 8. Workshop on a constrained design

*Scope.* Choose real dimensions $x,y$ with $x+y=s$. For an actual
rectangle also impose nonnegative dimensions and $s≥0$.

**Area identity.** The deficit from $s^2/4$ is $(x-y)^2/4$.
Substitute the constraint and expand. The identity prices an imbalance
without solving a system of equations.

<details>
<summary>Lean 4 · deficit</summary>

~~~lean
lemma deficit (x y s : ℝ) (hs : x+y=s) :
    s^2/4 - x*y = (x-y)^2/4 := by rw [← hs]; ring
~~~

</details>

**Theorem.** No feasible product exceeds $s^2/4$. The balanced
dimensions attain this value. In the multiplier equations for $xy$
with constraint $x+y=s$, the gradient $(y,x)$ must equal a multiple
of $(1,1)$. Those equations pick exactly the balanced design.
We solve the stationarity equations for this particular constraint.
The global upper bound proves optimality independently of the general
multiplier theorem.

<details>
<summary>Lean 4 · bestArea, balanced, multiplier</summary>

~~~lean
theorem bestArea (x y s : ℝ) (hs : x+y=s) : x*y ≤ s^2/4 := by
  nlinarith [deficit x y s hs, sq_nonneg (x-y)]

theorem balanced (s : ℝ) : s/2+s/2 = s ∧ s/2*(s/2) = s^2/4 := by
  constructor <;> ring

theorem multiplier (x y s : ℝ) (hs : x+y=s) :
    (∃ m : ℝ, y=m ∧ x=m) ↔ x=s/2 ∧ y=s/2 := by
  constructor
  · rintro ⟨m, hm, hn⟩
    constructor <;> linarith
  · rintro ⟨hx,hy⟩
    exact ⟨s/2,hy,hx⟩
~~~

</details>

**Exercise.** A perimeter of 40 gives $s=20$. A proposed design has
sides 12 and 8. How much area is lost? *Hint.* Square the difference
before dividing. **Solution.** The square has area 100. The deficit
is $4^2/4=4$, leaving 96.

<details>
<summary>Lean 4 · designExample</summary>

~~~lean
theorem designExample : (20:ℝ)^2/4-12*8 = 4 ∧ (12:ℝ)*8 = 96 := by norm_num
~~~

</details>

<a id="ch-9"></a>

## 9. Counting slices

*Scope.* Integrals below are iterated interval integrals. For nonnegative
side lengths they count area or mass in the described regions. We use the
one-variable rule that integrating a constant multiplies it by interval
length, and integrating $x^n$ gives the endpoint change of $x^{n+1}/(n+1)$.

**Rectangle.** A strip of constant height $b$ has area $ab$ when
swept from zero to $a$. Integrate first in $y$ and then in $x$.

<details>
<summary>Lean 4 · rectangle</summary>

~~~lean
theorem rectangle (a b : ℝ) :
    (∫ _x in (0:ℝ)..a, ∫ _y in (0:ℝ)..b, (1:ℝ)) = a*b := by
  simp [integral_const, smul_eq_mul]
~~~

</details>

**Triangle.** The strip $0≤y≤x$ has length $x$. Integrating this
length up to $a$ gives $a^2/2$. With density $x$, each strip contributes
$x^2$ instead, giving mass $a^3/3$.

<details>
<summary>Lean 4 · triangle, wedgeMass</summary>

~~~lean
theorem triangle (a : ℝ) :
    (∫ x in (0:ℝ)..a, ∫ _y in (0:ℝ)..x, (1:ℝ)) = a^2/2 := by
  simp [integral_const, smul_eq_mul, integral_id]

theorem wedgeMass (a : ℝ) :
    (∫ x in (0:ℝ)..a, ∫ _y in (0:ℝ)..x, x) = a^3/3 := by
  simp only [integral_const, smul_eq_mul, sub_zero, ← sq]
  rw [integral_pow]
  norm_num
~~~

</details>

**Exercise.** Find the mean horizontal coordinate of the uniform
triangle. *Hint.* Use the mass integral above as the first moment.
**Solution.** Divide $a^3/3$ by $a^2/2$ to obtain $2a/3$. For a
physical mean we require $a>0$ to avoid a region of zero area.

<details>
<summary>Lean 4 · centroid</summary>

~~~lean
theorem centroid (a : ℝ) (ha : 0 < a) :
    (∫ x in (0:ℝ)..a, ∫ _y in (0:ℝ)..x, x) /
    (∫ x in (0:ℝ)..a, ∫ _y in (0:ℝ)..x, (1:ℝ)) = 2*a/3 := by
  rw [wedgeMass, triangle]
  field_simp
~~~

</details>

<a id="ch-10"></a>

## 10. Polar coordinates and Jacobians

*Scope.* Map $(r,t)$ to $(r\cos t,r\sin t)$. The Jacobian determinant
measures signed area scaling. We calculate the factor and evaluate
the weighted iterated integral. Identifying that integral with planar
area uses the change-of-variables theorem as a background principle.

**Radius check.** Squaring both coordinates and adding factors out
$r^2$. The remaining trigonometric sum equals one.

<details>
<summary>Lean 4 · polarRadius</summary>

~~~lean
theorem polarRadius (r t : ℝ) :
    (r*Real.cos t)^2 + (r*Real.sin t)^2 = r^2 := by
  nlinarith [congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq t)]
~~~

</details>

**Theorem.** The angular velocity is $(-r\sin t,r\cos t)$, from
the sine and cosine derivative rules. The radial velocity is
$(\cos t,\sin t)$ by linearity. Their determinant in radial then
angular order is $r(\cos^2 t+\sin^2 t)=r$. At the origin the angular
direction collapses.

<details>
<summary>Lean 4 · angularRate, radialRate, jacobian</summary>

~~~lean
theorem angularRate (r t : ℝ) :
    HasDerivAt (fun u => (r*Real.cos u,r*Real.sin u))
      (r*(-Real.sin t),r*Real.cos t) t :=
  ((Real.hasDerivAt_cos t).const_mul r).prodMk ((Real.hasDerivAt_sin t).const_mul r)

theorem radialRate (r t : ℝ) :
    HasDerivAt (fun s => (s*Real.cos t,s*Real.sin t))
      (Real.cos t,Real.sin t) r := by
  simpa using ((hasDerivAt_id' r).mul_const (Real.cos t)).prodMk
    ((hasDerivAt_id' r).mul_const (Real.sin t))

theorem jacobian (r t : ℝ) :
    Real.cos t*(r*Real.cos t) - Real.sin t*(r*(-Real.sin t)) = r := by
  nlinarith [congrArg (fun z : ℝ => r*z) (Real.sin_sq_add_cos_sq t)]
~~~

</details>

For a single sweep use $R\geq 0$ and $0\leq w\leq 2\pi$. At zero radius
all angles coincide. In a full turn the seam is traced twice. Both
exceptions have planar area zero. Larger angles can count area twice.

**Exercise.** Compute the weighted integral for a sector of angle
$w$ and radius $R$. *Hint.* Hold the angle fixed first.
**Solution.** The radial integral is $R^2/2$. This is constant in the
angle, so the outer integration multiplies it by $w$. For a full turn
$w=2\pi$ we obtain $\pi R^2$.

<details>
<summary>Lean 4 · sector, fullTurn</summary>

~~~lean
theorem sector (w R : ℝ) :
    (∫ _t in (0:ℝ)..w, ∫ r in (0:ℝ)..R, r) = w*R^2/2 := by
  simp [integral_id, integral_const, smul_eq_mul]

theorem fullTurn (R : ℝ) :
    (∫ _t in (0:ℝ)..2*Real.pi, ∫ r in (0:ℝ)..R, r) = Real.pi*R^2 := by
  rw [sector]
  ring
~~~

</details>

<a id="ch-11"></a>

## 11. Volume by three integrations

*Scope.* For a cylinder of radius $R$ and height $H$, sweep through one
full turn, then radii, then vertical coordinates from zero. Physical
lengths are nonnegative. The algebra also works with oriented intervals.

**Cylinder.** Integrate the weight $r$ vertically to get $Hr$.
The radial integration gives $HR^2/2$, independent of angle. The
last integral contributes a factor $2\pi$.

<details>
<summary>Lean 4 · cylinder</summary>

~~~lean
theorem cylinder (H R : ℝ) :
    (∫ _t in (0:ℝ)..2*Real.pi, ∫ r in (0:ℝ)..R, ∫ _z in (0:ℝ)..H, r) =
      Real.pi*R^2*H := by
  simp only [integral_const, smul_eq_mul, sub_zero]
  rw [integral_const_mul, integral_id]
  ring
~~~

</details>

**Example.** Restricting the height to $r$ describes the material
below the graph $z=r$ above a disk. The innermost integral now gives
$r^2$. Use the wedge mass calculation with one full angular sweep.

<details>
<summary>Lean 4 · belowCone</summary>

~~~lean
theorem belowCone (R : ℝ) :
    (∫ _t in (0:ℝ)..2*Real.pi, ∫ r in (0:ℝ)..R, ∫ _z in (0:ℝ)..r, r) =
      2*Real.pi*R^3/3 := by
  rw [wedgeMass, integral_const, smul_eq_mul]
  ring
~~~

</details>

**Exercise.** What volume remains when that material is removed from
the cylinder with $H=R$? *Hint.* Subtract before simplifying.
**Solution.** The cylinder has volume $\pi R^3$. Removing two thirds
leaves $\pi R^3/3$, the volume of the complementary solid cone.

<details>
<summary>Lean 4 · coneDifference</summary>

~~~lean
theorem coneDifference (R : ℝ) :
    (∫ _t in (0:ℝ)..2*Real.pi, ∫ r in (0:ℝ)..R, ∫ _z in (0:ℝ)..R, r) -
    (∫ _t in (0:ℝ)..2*Real.pi, ∫ r in (0:ℝ)..R, ∫ _z in (0:ℝ)..r, r) =
      Real.pi*R^3/3 := by
  rw [cylinder, belowCone]
  ring
~~~

</details>

<a id="ch-12"></a>

## 12. Workshop on a tilted panel

*Scope.* Model a planar panel by $z=ax+by$ over a rectangle of width
$w$ and height $h$. We take the area of a parallelogram to be the length
of the cross product of its adjacent edges.

**Area factor.** A unit change in each coordinate lifts to edges
$(1,0,a)$ and $(0,1,b)$. Their cross product is $(-a,-b,1)$. Its
squared length is $1+a^2+b^2$. The area factor is at least one, since
the square root is increasing on the nonnegative half-line.

<details>
<summary>Lean 4 · panelNormal, panelStretch</summary>

~~~lean
lemma panelNormal (a b : ℝ) :
    (0*b-a*1, a*0-1*b, (1:ℝ)*1-0*0) = (-a,-b,1) := by simp

theorem panelStretch (a b : ℝ) : 1 ≤ Real.sqrt ((-a)^2+(-b)^2+1) := by
  have h : (1:ℝ) ≤ (-a)^2+(-b)^2+1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  simpa using Real.sqrt_le_sqrt h
~~~

</details>

**Integration.** For any constant factor $c$, integrating over the
rectangle gives $whc$. This follows by multiplying successively by
the two interval lengths.

<details>
<summary>Lean 4 · constantDensity</summary>

~~~lean
theorem constantDensity (w h c : ℝ) :
    (∫ _x in (0:ℝ)..w, ∫ _y in (0:ℝ)..h, c) = w*h*c := by
  simp only [integral_const, smul_eq_mul, sub_zero]
  ring
~~~

</details>

**Exercise.** A panel covers a $3$ by $2$ base with slopes $2$ and
$2$. Find its area. *Hint.* Check the normal before multiplying by
the footprint. **Solution.** Its squared normal length is nine, so
the scale is three. Multiplying by the base area gives eighteen.

<details>
<summary>Lean 4 · panelExample</summary>

~~~lean
theorem panelExample :
    (∫ _x in (0:ℝ)..3, ∫ _y in (0:ℝ)..2, Real.sqrt ((-2)^2+(-2)^2+1)) = 18 := by
  rw [constantDensity]
  have h : ((-2:ℝ)^2+(-2)^2+1) = 3^2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

~~~

</details>
