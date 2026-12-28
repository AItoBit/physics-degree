# Basic Analysis II

[Semester library](../../README.md) · [Lean source](BasicAnalysis.lean) · [Verification](../../Verification.md#basicanalysis)

**14 chapters** · 52 named theorems and lemmas · 0 definitions

![Chapter 7. Compare the two ways of slicing a four-by-three rectangle. The highlighted strips show which variable is integrated first. Both orders recover the same area.](figure.svg)

*Chapter 7. Compare the two ways of slicing a four-by-three rectangle. The highlighted strips show which variable is integrated first. Both orders recover the same area.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [Slices of a normed space](#ch-1) | 4 | [L48](BasicAnalysis.lean#L48) |
| 2 | [Linear response and the chain rule](#ch-2) | 4 | [L112](BasicAnalysis.lean#L112) |
| 3 | [Recovering unknown coordinates](#ch-3) | 4 | [L174](BasicAnalysis.lean#L174) |
| 4 | [Two directions at once](#ch-4) | 4 | [L255](BasicAnalysis.lean#L255) |
| 5 | [Differentiating a continuous family of readings](#ch-5) | 3 | [L320](BasicAnalysis.lean#L320) |
| 6 | [Workshop on path independence](#ch-6) | 4 | [L371](BasicAnalysis.lean#L371) |
| 7 | [Rectangles and exceptional sets](#ch-7) | 4 | [L440](BasicAnalysis.lean#L440) |
| 8 | [Boundary flux](#ch-8) | 3 | [L507](BasicAnalysis.lean#L507) |
| 9 | [Counting area once](#ch-9) | 3 | [L567](BasicAnalysis.lean#L567) |
| 10 | [Passing to a limit](#ch-10) | 4 | [L618](BasicAnalysis.lean#L618) |
| 11 | [Series and complex phases](#ch-11) | 3 | [L677](BasicAnalysis.lean#L677) |
| 12 | [Interior maxima and polynomial roots](#ch-12) | 4 | [L726](BasicAnalysis.lean#L726) |
| 13 | [Compact families and approximation](#ch-13) | 4 | [L782](BasicAnalysis.lean#L782) |
| 14 | [Workshop on Fourier reconstruction](#ch-14) | 4 | [L868](BasicAnalysis.lean#L868) |

How much of a function can one recover from a measurement? A derivative
records the response to a small displacement. An integral combines readings
over a region. A Fourier coefficient selects a single oscillation. We
will ask which operations preserve these readings and when the readings
determine the function.

*Reading routes.* For local geometry, start with chapters 1–4 and take
the path workshop in chapter 6. For integration, read chapters 5–9 in
order. For approximation, begin with chapter 10 and end at chapter 14.
The last route uses the triangle inequality from chapter 1.

*Notation.* Real coordinates form ordered pairs. A function takes its
argument on the right, so `A x` means the value of A at x. The arrow
`→L[ℝ]` denotes a continuous real linear map. In Lean, `∀ᶠ` means
eventually, `𝓝 a` means the neighborhoods of a, and `∀ᵐ` means outside a
set of measure zero. A named library result used in a proof can be
inspected in the source. We use the real and complex number systems,
their completeness, and the usual calculus of one real variable.

<a id="ch-1"></a>

## 1. Slices of a normed space

*Scope.* Our vectors belong to a real normed space. Its norm measures
length, scales by the absolute value of a scalar, obeys the triangle
inequality, and vanishes exactly at zero. A set is convex if it contains
every weighted average of any two of its points with nonnegative weights
adding to one.

*Lemma.* A linear measurement preserves weighted averages, even without
restrictions on the weights.

*Proof.* First use additivity to separate the two terms. Homogeneity
then brings each real coefficient outside the measurement.

<details>
<summary>Lean 4 · weighted_reading</summary>

~~~lean
lemma weighted_reading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x y : E) (a b : ℝ) :
    L (a • x + b • y) = a * L x + b * L y := by
  simp
~~~

</details>

*Theorem.* Cutting the space by an upper bound on one linear measurement
gives a convex half-space.

*Proof.* Both endpoint readings are at most the cutoff. Multiplying
these inequalities by the nonnegative weights and adding gives at most
the cutoff times the sum of the weights. This sum is one.

<details>
<summary>Lean 4 · convex_cut</summary>

~~~lean
theorem convex_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (c : ℝ) : Convex ℝ {x | L x ≤ c} := by
  intro x hx y hy a b ha hb he
  change L (a • x + b • y) ≤ c
  rw [weighted_reading]
  calc
    _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, he, one_mul]
~~~

</details>

*Example.* In the coordinate plane the region to the left of the
vertical line $x=3$, including the line itself, is convex.

*Proof.* Read off the first coordinate and use the theorem with cutoff 3.

<details>
<summary>Lean 4 · vertical_cut</summary>

~~~lean
theorem vertical_cut : Convex ℝ {p : ℝ × ℝ | p.1 ≤ 3} :=
  convex_cut (ContinuousLinearMap.fst ℝ ℝ ℝ) 3
~~~

</details>

*Exercise.* Quantify how much an error in a vector can perturb its
reading. The operator norm is the least nonnegative constant bounding
output length by that constant times input length.

*Hint.* Apply the operator to a single difference.

*Solution.* Linearity expresses the change in reading as the reading
of the change. The defining norm bound now gives the estimate. This
also handles zero input error.

<details>
<summary>Lean 4 · reading_error</summary>

~~~lean
theorem reading_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x y : E) :
    ‖L x - L y‖ ≤ ‖L‖ * ‖x - y‖ := by
  rw [← map_sub]
  exact L.le_opNorm _
~~~

</details>

<a id="ch-2"></a>

## 2. Linear response and the chain rule

*Scope.* A Fréchet derivative at p is a continuous linear map A for
which the error $f(p+h)-f(p)-Ah$ divided in norm by $\|h\|$ tends
to zero through nonzero h. In the plane the product norm in Lean is
the larger absolute coordinate.

*Lemma.* A differentiable measurement is continuous at the same point.

*Proof.* The linear response tends to zero by the norm estimate of
chapter 1. The error is a factor tending to zero times the length of
the step, so it also tends to zero. Their sum is the actual change.

<details>
<summary>Lean 4 · response_continuous</summary>

~~~lean
lemma response_continuous {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {A : ℝ × ℝ →L[ℝ] ℝ} (h : HasFDerivAt f A p) : ContinuousAt f p :=
  h.continuousAt
~~~

</details>

*Theorem.* If a coordinate change g has derivative B at p and f has
derivative A at g(p), the composite has derivative $A\circ B$.

*Proof.* Write the inner change as $Bh+r(h)$. Its size is bounded by
a constant times the step size for small h. The outer error is thus
negligible compared with the original step, including steps whose
inner change vanishes. The additional term $Ar(h)$ is negligible by
the operator norm bound. The remaining term is $A(Bh)$.

<details>
<summary>Lean 4 · compose_response</summary>

~~~lean
theorem compose_response {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ × ℝ}
    {A : ℝ × ℝ →L[ℝ] ℝ} {B : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f A (g p)) (hg : HasFDerivAt g B p) :
    HasFDerivAt (f ∘ g) (A.comp B) p :=
  hf.comp p hg
~~~

</details>

*Example.* A sensor with a constant bias c and linear response L
still has derivative L at every point.

*Proof.* Subtraction of the two sensor values cancels c. The remaining
change is exactly linear, so its remainder is zero.

<details>
<summary>Lean 4 · biased_sensor</summary>

~~~lean
theorem biased_sensor (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q => L q + c) L p :=
  L.hasFDerivAt.add_const c
~~~

</details>

*Exercise.* Find the error of linearizing the product xy and bound it
by the square of the maximum coordinate step.

*Hint.* Expand before taking absolute values.

*Solution.* The constant and the two terms of degree one cancel. The
remaining product has factors bounded in absolute value by the same
nonnegative maximum. Multiply the bounds.

<details>
<summary>Lean 4 · product_error</summary>

~~~lean
theorem product_error (x y h k : ℝ) :
    |(x + h) * (y + k) - x * y - (y * h + x * k)| ≤ (max |h| |k|) ^ 2 := by
  rw [show (x + h) * (y + k) - x * y - (y * h + x * k) = h * k by ring,
    abs_mul, sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (le_max_left _ _))
~~~

</details>

<a id="ch-3"></a>

## 3. Recovering unknown coordinates

A continuous linear equivalence is a bijective linear map with continuous
forward and inverse maps. Continuity of the inverse is part of the data.
In the finite-dimensional plane every linear inverse is continuous.

*Scope.* Strict differentiation uses the same fixed linear map to
approximate differences between any two points approaching the base
point. A linear equivalence has a continuous linear inverse. Every
neighborhood conclusion below concerns only a possibly small region.

*Theorem.* A strictly differentiable planar map whose derivative A is a
linear equivalence has a two-sided local inverse with strict derivative
$A^{-1}$ at the image.

*Proof.* For a target y solve $x=x+A^{-1}(y-f(x))$. The strict
remainder estimate makes the right side a contraction in x on a small
closed ball. For y sufficiently near the image of its center, this map
takes that ball into itself. Completeness gives one fixed point, and
uniqueness gives the converse identity on a smaller neighborhood.
The contraction estimate bounds the difference of solutions by a
constant times the difference of targets. Apply the inverse linear
map to the original remainder estimate to obtain the strict derivative.
Lean packages these steps in the local inverse theorem.

<details>
<summary>Lean 4 · recover_coordinates</summary>

~~~lean
theorem recover_coordinates {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    {A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (h : HasStrictFDerivAt f (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) p) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, (∀ᶠ x in 𝓝 p, g (f x) = x) ∧
      (∀ᶠ y in 𝓝 (f p), f (g y) = y) ∧
      HasStrictFDerivAt g (A.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (f p) :=
  ⟨h.localInverse f A p, h.eventually_left_inverse, h.eventually_right_inverse,
    h.to_localInverse⟩
~~~

</details>

*Theorem.* For a strictly differentiable scalar field f with invertible
second partial derivative map B, the level through p is locally the graph
of a function with derivative $-B^{-1}A$. Here A is the first partial
map. The words first and second label coordinates, not orders.

*Proof.* Use the coordinate change $(x,y)\mapsto(x,f(x,y))$. Its linear
part sends a step to $(h,Ah+Bk)$. Recover h from the first slot and
solve for k using the inverse of B. The local inverse theorem applies.
Fixing the second output at the original level gives the graph and its
uniqueness. Setting the output step in that slot to zero gives the stated
derivative.

<details>
<summary>Lean 4 · level_graph</summary>

~~~lean
theorem level_graph {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    (h : HasStrictFDerivAt f D p) (hb : (D ∘L .inr ℝ ℝ ℝ).IsInvertible) :
    ∃ g : ℝ → ℝ, (∀ᶠ q in 𝓝 p, f q = f p ↔ g q.1 = q.2) ∧
      HasStrictFDerivAt g (-(D ∘L .inr ℝ ℝ ℝ).inverse ∘L (D ∘L .inl ℝ ℝ ℝ)) p.1 :=
  ⟨h.implicitFunctionOfProdDomain hb, h.eventually_apply_eq_iff_implicitFunctionOfProdDomain hb,
    h.hasStrictFDerivAt_implicitFunctionOfProdDomain hb⟩
~~~

</details>

*Example.* Every level c of the shear $x^2+y$ is a global graph.

*Proof.* Subtract the square from both sides. The resulting equation
specifies exactly one y for each x, with no smallness requirement.

<details>
<summary>Lean 4 · shear_level</summary>

~~~lean
theorem shear_level (x y c : ℝ) : x ^ 2 + y = c ↔ c - x ^ 2 = y := by
  constructor <;> intro h <;> linarith
~~~

</details>

*Exercise.* Could the level $y^2=x$ be a single graph over every x
between zero and a positive cutoff?

*Hint.* Test the positive endpoint as the square of a positive t.

*Solution.* At $x=t^2$ the two values t and its negative have the same
square. A proposed function representing every point there would take
both values. This would force t to vanish.

<details>
<summary>Lean 4 · folded_level</summary>

~~~lean
theorem folded_level (t : ℝ) (ht : 0 < t) :
    ¬ ∃ g : ℝ → ℝ, ∀ y : ℝ, y ^ 2 = t ^ 2 → g (t ^ 2) = y := by
  rintro ⟨g, hg⟩
  have hp := hg t rfl
  have hn := hg (-t) (by ring)
  linarith
~~~

</details>

<a id="ch-4"></a>

## 4. Two directions at once

*Scope.* The derivative D of a scalar field is itself a function
taking values in linear maps. Its derivative H at p is the Hessian.
Applying it to two successive directions produces a scalar.

*Theorem.* If D is the derivative everywhere and is differentiable at
p, then the two directions of H can be interchanged.

*Proof.* Around p form the alternating sum of values at the corners
of a small parallelogram with sides tv and tw. Across the two parallel
w edges, subtract the predicted linear changes using the expansion
of D at p. The mean value estimate on the edges makes their total
error negligible relative to $t^2$, leaving $t^2H(v,w)$.
The other pairing gives the same alternating sum with v and w exchanged.
Divide by the square and take the limit. The symmetry theorem in Lean
supplies this parallelogram argument.

<details>
<summary>Lean 4 · exchange_directions</summary>

~~~lean
theorem exchange_directions {f : ℝ × ℝ → ℝ} {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {H : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (h : ∀ q, HasFDerivAt f (D q) q) (hD : HasFDerivAt D H p)
    (v w : ℝ × ℝ) : H v w = H w v :=
  second_derivative_symmetric h hD v w
~~~

</details>

*Lemma.* For $q(x,y)=x^2+xy+y^2$ the remainder beyond first order
is q evaluated on the step.

*Proof.* Expand each square and the cross term. Gather the coefficients
of h and k and collect the three terms of degree two.

<details>
<summary>Lean 4 · quadratic_step</summary>

~~~lean
lemma quadratic_step (x y h k : ℝ) :
    (x + h)^2 + (x + h)*(y + k) + (y + k)^2 =
      (x^2 + x*y + y^2) + ((2*x + y)*h + (x + 2*y)*k) + (h^2 + h*k + k^2) := by
  ring
~~~

</details>

*Example.* Along the step $(t,-t)$ the quadratic remainder is exactly
one square. Expanding the three terms gives one positive square after
cancellation.

<details>
<summary>Lean 4 · opposite_step</summary>

~~~lean
theorem opposite_step (t : ℝ) : t^2 + t*(-t) + (-t)^2 = t^2 := by ring
~~~

</details>

*Exercise.* Find the largest constant c such that q dominates c times
the sum of the coordinate squares.

*Hint.* Double the difference at the candidate suggested by the example.

*Solution.* For one half the doubled difference is the square of h+k.
Conversely any admissible c tested at the step (1,−1) satisfies twice
c at most one.

<details>
<summary>Lean 4 · sharp_curvature</summary>

~~~lean
theorem sharp_curvature (c : ℝ) :
    (∀ h k : ℝ, c*(h^2 + k^2) ≤ h^2 + h*k + k^2) ↔ c ≤ 1/2 := by
  constructor
  · intro h
    linarith [h 1 (-1)]
  · intro hc h k
    have := mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg h) (sq_nonneg k))
    linarith [sq_nonneg (h+k)]
~~~

</details>

<a id="ch-5"></a>

## 5. Differentiating a continuous family of readings

*Scope.* We integrate over a finite, oriented time interval. Reversing
the endpoints changes the sign. A continuously differentiable function
has a derivative which varies continuously. The integral of a linear
map is evaluated in its normed space.

*Theorem.* Suppose a signal $F(x,t)$ is continuously differentiable in
both arguments. The response of its time integral to the parameter x
is the time integral of its partial derivative with respect to x.

*Proof.* Fix x and confine the parameter to a small closed interval
around it. On the product with the time interval the partial derivative
is uniformly continuous by compactness. The mean value theorem puts
the error in each difference quotient within the variation of this
derivative across the step. That variation tends uniformly to zero.
After integration the error is at most the interval length times this
bound. The formal proof uses the parametric integral theorem on the
entire parameter space, a neighborhood of x.

<details>
<summary>Lean 4 · differentiate_readings</summary>

~~~lean
theorem differentiate_readings (F : ℝ → ℝ → ℝ)
    (h : ContDiff ℝ 1 (Function.uncurry F)) (a b x : ℝ) :
    HasFDerivAt (fun y => ∫ t in a..b, F y t)
      (∫ t in a..b, fderiv ℝ (fun y => F y t) x) x :=
  intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := F) (u := univ) univ_mem h.contDiffOn
~~~

</details>

*Example.* A constant power x maintained from a to b delivers the
signed energy $(b-a)x$. All rectangle approximations have this same
area, so the integral agrees.

<details>
<summary>Lean 4 · constant_power</summary>

~~~lean
theorem constant_power (x a b : ℝ) : (∫ _t in a..b, x) = (b-a)*x := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
~~~

</details>

*Exercise.* Allow the power to vary as $xg(t)$ for continuous g. Find
the derivative with respect to x without differentiating g.

*Hint.* Pull x outside the integral before taking any limit.

*Solution.* The remaining factor is independent of x. The derivative
of the identity times that factor is the factor itself. This argument
still works with an arbitrary g under Lean's total integral convention.

<details>
<summary>Lean 4 · gain_derivative</summary>

~~~lean
theorem gain_derivative (g : ℝ → ℝ) (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ t in a..b, y * g t) (∫ t in a..b, g t) x := by
  simp_rw [intervalIntegral.integral_const_mul]
  simpa using (hasDerivAt_id' x).mul_const (∫ t in a..b, g t)
~~~

</details>

<a id="ch-6"></a>

## 6. Workshop on path independence

The endpoint theorem below assumes a derivative for the potential at
every point of the plane and for the path at every real time. Integrability
is required only between the two endpoints. On a piecewise smooth route,
apply the endpoint rule to each smooth leg and cancel the common endpoints.

*Scope.* A path is a map p from a real parameter interval to the
plane. Write v for its velocity. An exact differential assigns to a
point q the derivative A(q) of a single scalar potential U. Its work
along the path is the integral of $A(p(t))v(t)$.

*Lemma.* The instantaneous work rate is the derivative of the
potential measured on the path.

*Proof.* During a time increment h the displacement is hv plus an
error negligible compared with h. The chain rule of chapter 2 applies
with a scalar input, producing the response A applied to v.

<details>
<summary>Lean 4 · potential_rate</summary>

~~~lean
lemma potential_rate {U : ℝ × ℝ → ℝ} {p : ℝ → ℝ × ℝ}
    {t : ℝ} {A : ℝ × ℝ →L[ℝ] ℝ} {v : ℝ × ℝ}
    (h : HasFDerivAt U A (p t)) (hp : HasDerivAt p v t) :
    HasDerivAt (U ∘ p) (A v) t :=
  h.comp_hasDerivAt t hp
~~~

</details>

*Theorem.* With derivatives along the whole path and integrable work
rate, work is the final potential minus the initial potential.

*Proof.* Apply the lemma at each parameter, including the endpoints.
The one-dimensional fundamental theorem for an integrable derivative
identifies its integral with the endpoint difference.

<details>
<summary>Lean 4 · exact_work</summary>

~~~lean
theorem exact_work {U : ℝ × ℝ → ℝ} {p v : ℝ → ℝ × ℝ}
    {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ}
    (h : ∀ q, HasFDerivAt U (A q) q) (hp : ∀ t, HasDerivAt p (v t) t)
    (hi : IntervalIntegrable (fun t => A (p t) (v t)) volume a b) :
    (∫ t in a..b, A (p t) (v t)) = U (p b) - U (p a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := U ∘ p)
    (fun t _ => potential_rate (h (p t)) (hp t)) hi
~~~

</details>

*Example.* Under the hypotheses of the theorem a closed path does
zero work. Its two potential values agree and cancel.

<details>
<summary>Lean 4 · closed_work</summary>

~~~lean
theorem closed_work {U : ℝ × ℝ → ℝ} {p v : ℝ → ℝ × ℝ}
    {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ}
    (h : ∀ q, HasFDerivAt U (A q) q) (hp : ∀ t, HasDerivAt p (v t) t)
    (hi : IntervalIntegrable (fun t => A (p t) (v t)) volume a b)
    (loop : p b = p a) : (∫ t in a..b, A (p t) (v t)) = 0 := by
  rw [exact_work h hp hi, loop, sub_self]
~~~

</details>

*Exercise.* A traveller collects x times the vertical displacement.
Compare the total on the two routes from (0,0) to (1,1) along the
sides of the unit square.

*Hint.* The horizontal legs have zero vertical speed.

*Solution.* The upward leg has unit speed. East then north gives
the integral of one. North then east gives the integral of zero.
Their difference excludes a single potential representing both totals.

<details>
<summary>Lean 4 · two_routes</summary>

~~~lean
theorem two_routes :
    (∫ _t in (0 : ℝ)..1, (1 : ℝ)) - (∫ _t in (0 : ℝ)..1, (0 : ℝ)) = 1 := by
  rw [constant_power, constant_power]
  norm_num
~~~

</details>

<a id="ch-7"></a>

## 7. Rectangles and exceptional sets

An almost-everywhere statement may fail on a set of measure zero.
Absolute integrability requires measurability up to such a set and a
finite integral of the norm. Lean assigns a default value to an integral
outside its domain of integrability. Verify integrability separately
before interpreting the numerical value.

*Scope.* We use length on the line and its product measure in the
plane. A null set has measure zero. Integrability means absolute
integrability, which permits the interchange below. These are measure
integrals, with no claim that every integrable signal is Riemann
integrable.

*Lemma.* The area of a closed rectangle is the product of its two
side lengths, each truncated at zero if the endpoints are reversed.

*Proof.* Product measure multiplies the two lengths by its definition
on rectangles. The interval length formula includes the empty and
degenerate cases. The conversion to extended nonnegative reals clips
a negative difference to zero.

<details>
<summary>Lean 4 · rectangle_area</summary>

~~~lean
lemma rectangle_area (a b c d : ℝ) :
    (volume.prod volume) (Icc a b ×ˢ Icc c d) =
      ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
~~~

</details>

*Theorem.* For an integrable function on the plane, summing the
vertical readings first gives the same integral as summing the
horizontal readings first.

*Proof.* For rectangle indicators each order gives the area computed
above. The product measure construction extends this equality to
measurable indicators, then to nonnegative simple functions by
addition. Approximation from below gives nonnegative functions.
Absolute integrability allows subtraction of the finite positive and
negative contributions. We invoke Fubini's theorem with these measures.

<details>
<summary>Lean 4 · swap_slices</summary>

~~~lean
theorem swap_slices (f : ℝ → ℝ → ℝ)
    (hf : Integrable (Function.uncurry f) (volume.prod volume)) :
    (∫ x, ∫ y, f x y) = ∫ y, ∫ x, f x y :=
  integral_integral_swap hf
~~~

</details>

*Example.* A countable list of exceptional locations on a line is
null. Each singleton has length zero and the list is a countable
union, so countable subadditivity gives the result.

<details>
<summary>Lean 4 · sparse_null</summary>

~~~lean
theorem sparse_null {s : Set ℝ} (hs : s.Countable) : volume s = 0 :=
  hs.measure_zero volume
~~~

</details>

*Exercise.* Prove that a countable collection of altered readings
cannot change the integral of a real signal on the line.

*Hint.* Describe the set on which equality fails.

*Solution.* By the example this failure set is null, which is exactly
almost-everywhere equality. The integral identifies signals equal
almost everywhere.

<details>
<summary>Lean 4 · altered_readings</summary>

~~~lean
theorem altered_readings (f g : ℝ → ℝ) (h : {x | f x ≠ g x}.Countable) :
    (∫ x, f x) = ∫ x, g x :=
  integral_congr_ae (ae_iff.mpr (sparse_null h))
~~~

</details>

<a id="ch-8"></a>

## 8. Boundary flux

*Scope.* On an ordered rectangle the right and top normals point in
the positive coordinate directions. The divergence of the vector
field (f,g) is the first partial derivative of f plus the second of g.

*Theorem.* For a continuous field with continuous first derivatives
in the plane, if its divergence is integrable on the rectangle, then
the integral of the divergence equals the total outward flux. The
formal conclusion also allows merely existing derivatives everywhere
and uses oriented integrals.

*Proof.* Integrate the first partial in x, keeping y fixed. The two
endpoint values are the readings on the right and left edges. The
second partial gives top minus bottom by the same argument. Fubini
allows the appropriate order for each continuous partial. For the
stronger assertion where only the sum is known to be integrable,
the rectangular divergence theorem in Mathlib controls the combined
error on small boxes before taking the limit. Internal edge terms
occur twice with opposite signs.

<details>
<summary>Lean 4 · rectangular_flux</summary>

~~~lean
theorem rectangular_flux (f g : ℝ × ℝ → ℝ)
    (A B : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) (a b c d : ℝ)
    (hf : ∀ x, HasFDerivAt f (A x) x) (hg : ∀ x, HasFDerivAt g (B x) x)
    (hi : IntegrableOn (fun p => A p (1,0) + B p (0,1))
      (uIcc a b ×ˢ uIcc c d) volume) :
    (∫ x in a..b, ∫ y in c..d, A (x,y) (1,0) + B (x,y) (0,1)) =
      (∫ x in a..b, g (x,d)) - (∫ x in a..b, g (x,c)) +
      (∫ y in c..d, f (b,y)) - (∫ y in c..d, f (a,y)) :=
  integral2_divergence_prod_of_hasFDerivAt f g A B a c b d
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => hf x) (fun x _ => hg x) hi
~~~

</details>

*Example.* For the expansion field $(x,y)$ the divergence is two.
Its integral over a rectangle is twice the signed area, since the
two successive integrations each supply a side length.

<details>
<summary>Lean 4 · expansion_bulk</summary>

~~~lean
theorem expansion_bulk (a b c d : ℝ) :
    (∫ _x in a..b, ∫ _y in c..d, (2 : ℝ)) = 2*(b-a)*(d-c) := by
  simp_rw [constant_power]
  ring
~~~

</details>

*Exercise.* Compute the flux of this field directly.

*Hint.* The normal coordinate is constant along each edge.

*Solution.* The horizontal pair gives the height times the width.
The vertical pair gives a second copy. Adding reproduces the bulk
calculation without evaluating a partial derivative.

<details>
<summary>Lean 4 · expansion_boundary</summary>

~~~lean
theorem expansion_boundary (a b c d : ℝ) :
    (∫ _x in a..b, d) - (∫ _x in a..b, c) +
    (∫ _y in c..d, b) - (∫ _y in c..d, a) = 2*(b-a)*(d-c) := by
  simp_rw [constant_power]
  ring
~~~

</details>

<a id="ch-9"></a>

## 9. Counting area once

*Scope.* A change of variables sends input points in a measurable set
to output points. Its Jacobian is the determinant of its derivative.
Injectivity on the set prevents counting an image point twice.

*Theorem.* For an injective differentiable change on a measurable
planar set, integrating a scalar reading on the image amounts to
integrating the pulled-back reading weighted by the absolute Jacobian.

*Proof.* A linear map multiplies area by the absolute value of its
determinant. Local linear approximation yields this density at regular
points and zero density on singular pieces in the image measure. The
measure change theorem assembles the estimates on measurable pieces
and extends the identity from indicators to integrable readings. We
use its within-set form, so boundary derivatives suffice. The formal
equality uses total integrals, defined to be zero for nonintegrable
functions.

<details>
<summary>Lean 4 · transport</summary>

~~~lean
theorem transport (f : ℝ × ℝ → ℝ × ℝ) (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (g : ℝ × ℝ → ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (A x) s x) (hi : InjOn f s) :
    (∫ y in f '' s, g y ∂((volume : Measure ℝ).prod volume)) =
      ∫ x in s, |(A x).det| * g (f x) ∂((volume : Measure ℝ).prod volume) := by
  simpa only [smul_eq_mul] using
    integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume) hs hd hi g
~~~

</details>

*Example.* A triangular derivative with rows (a,b) and (0,d)
contributes the weight $|a||d|$. The product of the off-diagonal
entries vanishes, and absolute value distributes over multiplication.

<details>
<summary>Lean 4 · triangular_weight</summary>

~~~lean
theorem triangular_weight (a b d : ℝ) : |a*d-b*0| = |a| * |d| := by simp [abs_mul]
~~~

</details>

*Exercise.* Can the squaring map serve as a one-to-one substitution
on a set containing both signs of a positive radius?

*Hint.* Test the endpoints before differentiating.

*Solution.* Their squares coincide. Injectivity would identify the
two endpoints, contradicting positivity.

<details>
<summary>Lean 4 · folding_obstruction</summary>

~~~lean
theorem folding_obstruction {r : ℝ} (hr : 0 < r) {s : Set ℝ}
    (hp : r ∈ s) (hn : -r ∈ s) : ¬ InjOn (fun x : ℝ => x^2) s := by
  intro h
  have he := h hp hn (by simp)
  linarith
~~~

</details>

<a id="ch-10"></a>

## 10. Passing to a limit

*Scope.* A sequence of functions converges uniformly to f when each
positive tolerance has one index after which all points meet that
tolerance. Pointwise convergence allows the index to vary with the point.

*Lemma.* If every error at stage n is bounded by a real number e(n)
and those numbers converge to zero, convergence is uniform.

*Proof.* Choose the index making e(n) smaller than the desired tolerance.
The bound at each point then works simultaneously at every point.

<details>
<summary>Lean 4 · uniform_by_budget</summary>

~~~lean
lemma uniform_by_budget (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ n x, dist (f x) (F n x) ≤ e n) :
    TendstoUniformly F f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  exact (he.eventually (gt_mem_nhds hε)).mono fun n hn x => (h n x).trans_lt hn
~~~

</details>

*Theorem.* A uniform limit of continuous real functions is continuous.

*Proof.* Given an error allowance, fix one approximating function with
uniform error below one third of it. At the point under consideration
use that function's continuity with another third. The triangle
inequality spends the remaining third at the second point. Lean's
uniform limit theorem needs only frequently continuous approximants.

<details>
<summary>Lean 4 · limit_continuous</summary>

~~~lean
theorem limit_continuous {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hu : TendstoUniformly F f atTop) (h : ∀ n, Continuous (F n)) :
    Continuous f :=
  hu.continuous (Eventually.of_forall h).frequently
~~~

</details>

*Example.* Adding a bias tending to zero to any signal converges
uniformly to the original signal. The distance between the readings
is exactly the absolute bias independent of x.

<details>
<summary>Lean 4 · vanishing_bias</summary>

~~~lean
theorem vanishing_bias (f : ℝ → ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    TendstoUniformly (fun n x => f x + e n) f atTop := by
  apply uniform_by_budget _ _ (fun n => |e n|) (by simpa using he.abs)
  intro n x
  simp
~~~

</details>

*Exercise.* Estimate the discrepancy between two approximants whose
distances from the same value are both at most r.

*Hint.* Use the common value as a waypoint.

*Solution.* The distance between the approximants is bounded by the
sum of the two errors. The sum of the bounds is twice r.

<details>
<summary>Lean 4 · shared_target</summary>

~~~lean
theorem shared_target (a b c r : ℝ) (ha : dist a c ≤ r) (hb : dist b c ≤ r) :
    dist a b ≤ 2*r := by
  rw [two_mul]
  exact (dist_triangle a c b).trans (add_le_add ha ((dist_comm c b).trans_le hb))
~~~

</details>

<a id="ch-11"></a>

## 11. Series and complex phases

The phase identity here allows a complex argument. A real argument
produces a factor of modulus one. A complex argument can also change
the amplitude. For instance, putting $x=i$ gives the real factor
$\exp(-1)$ because $i^2=-1$.

*Scope.* The complex unit i squares to minus one. The norm of z is its
modulus. A power series sums powers of its argument with fixed
coefficients. A geometric series has every coefficient equal to one.

*Theorem.* Inside the open unit disk the sum of the nonnegative
integer powers of z is the reciprocal of $1-z$.

*Proof.* Multiplication of the partial sum through degree n by $1-z$
cancels all but the constant and the negative next power. The norm
of that power tends to zero geometrically. Since z differs from one,
division gives the desired limit.

<details>
<summary>Lean 4 · geometric_disk</summary>

~~~lean
theorem geometric_disk (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n) (1-z)⁻¹ :=
  hasSum_geometric_of_norm_lt_one hz
~~~

</details>

*Example.* The complex phase with parameter x is the cosine plus i
times the sine of x. In the exponential series, the even powers of i
give the alternating signs of cosine. The odd powers give the series
for sine with a common factor of i. Absolute convergence allows this
regrouping.

<details>
<summary>Lean 4 · phase</summary>

~~~lean
theorem phase (x : ℂ) :
    Complex.exp (x*Complex.I) = Complex.cos x + Complex.sin x * Complex.I :=
  Complex.exp_mul_I x
~~~

</details>

*Exercise.* Find the product of phases at x and y.

*Hint.* Add the exponents and factor out i.

*Solution.* The exponential addition identity turns multiplication
into the exponential of the sum of the exponents. Distributivity
identifies this sum with the exponent for the parameter x+y.

<details>
<summary>Lean 4 · combine_phase</summary>

~~~lean
theorem combine_phase (x y : ℂ) :
    Complex.exp (x*Complex.I) * Complex.exp (y*Complex.I) =
      Complex.exp ((x+y)*Complex.I) := by
  rw [add_mul, Complex.exp_add]
~~~

</details>

<a id="ch-12"></a>

## 12. Interior maxima and polynomial roots

*Scope.* A holomorphic function is complex differentiable on an open
set. A domain is a nonempty open connected set. Here the specified
point supplies nonemptiness. A polynomial root is a point at which
evaluation gives zero.

*Theorem.* A holomorphic function on a domain which attains its
largest modulus at an interior point is constant.

*Proof.* On any sufficiently small circle around a maximizing point,
the mean value formula recovers the central value. Averages of values
in a closed disk reach its boundary only when all values are that
boundary point, by strict convexity and continuity. A zero radius
bound already forces zero. The set where the function equals its
maximizing value is therefore open in the domain and is closed there
by continuity. Connectedness finishes the proof.

<details>
<summary>Lean 4 · interior_peak</summary>

~~~lean
theorem interior_peak {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hc : IsPreconnected U) (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hz : z ∈ U) (hm : IsMaxOn (norm ∘ f) U z) :
    ∀ w ∈ U, f w = f z :=
  fun _ hw => Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc ho hf hz hm hw
~~~

</details>

*Theorem.* A complex polynomial of positive degree has a complex root.

*Proof.* The leading term dominates the sum of lower powers outside
a sufficiently large disk, so the modulus tends to infinity. If there
were no zero, the reciprocal would be holomorphic everywhere, tending
to zero at infinity. Its positive modulus at the origin exceeds the
values outside a large disk. Compactness gives a global maximum inside
that disk. The preceding principle forces constancy, contradicting
the limit and the value at zero. We use the library's fundamental
theorem of algebra for the formal result.

<details>
<summary>Lean 4 · complex_zero</summary>

~~~lean
theorem complex_zero (p : ℂ[X]) (hp : 0 < p.degree) : ∃ z, p.IsRoot z :=
  Complex.exists_root hp
~~~

</details>

*Example.* The polynomial expression $z^2+1$ vanishes at i, because
the square contributes minus one.

<details>
<summary>Lean 4 · imaginary_root</summary>

~~~lean
theorem imaginary_root : Complex.I ^ 2 + 1 = 0 := by simp
~~~

</details>

*Exercise.* Can the same expression vanish at a real argument?

*Hint.* Compare with its constant term.

*Solution.* A real square is nonnegative. Adding one makes the
expression strictly positive, which excludes a root.

<details>
<summary>Lean 4 · real_obstruction</summary>

~~~lean
theorem real_obstruction (x : ℝ) : 0 < x^2 + 1 := by linarith [sq_nonneg x]
~~~

</details>

<a id="ch-13"></a>

## 13. Compact families and approximation

*Scope.* Let X be a compact space. The uniform norm is the supremum
of pointwise norms. A family is equicontinuous if at each point a
single neighborhood controls every member within the given tolerance.
A real subalgebra of continuous functions contains constants and is
closed under addition, scalar multiplication and multiplication. It
separates points when for every distinct pair some member distinguishes
them.

*Theorem.* A closed equicontinuous family of bounded continuous real
functions taking values in one compact set has a uniformly convergent
subsequence from any sequence of members, with limit in the family.

*Proof.* Equicontinuity and a finite cover of X reduce uniform
approximation to finitely many samples. Approximate the samples using
a finite net in the common compact target. Two members with the same
rounded samples are close everywhere by the triangle inequality.
This gives total boundedness. Closedness in the complete function
space gives compactness by Arzelà–Ascoli. Sequential compactness in
the uniform metric now gives the subsequence.

<details>
<summary>Lean 4 · select_signals</summary>

~~~lean
theorem select_signals (s : Set ℝ) (hs : IsCompact s)
    (A : Set (X →ᵇ ℝ)) (ha : IsClosed A)
    (hr : ∀ (f : X →ᵇ ℝ) (x : X), f ∈ A → f x ∈ s)
    (he : Equicontinuous (fun f : A => (f.val : X → ℝ)))
    (F : ℕ → X →ᵇ ℝ) (hF : ∀ n, F n ∈ A) :
    ∃ f ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 f) :=
  (BoundedContinuousFunction.arzela_ascoli₂ s hs A ha hr he).tendsto_subseq hF
~~~

</details>

*Theorem.* For any continuous real target and positive tolerance, a
point-separating real subalgebra contains a function within that
tolerance at every point.

*Proof.* The uniform closure of the algebra contains absolute values
by polynomial approximation of absolute value on bounded intervals.
Hence it contains pairwise maxima and minima. Affine transformations
of separating functions interpolate any two prescribed target values
at distinct points. With one point fixed, take a finite maximum of
interpolants to stay above the target minus a prescribed error on X.
Then take a finite minimum of these functions to achieve the upper
bound as well. Both finite choices follow by continuity and compactness.
Reserve half the error for passage from the closure to the algebra.
Lean invokes the real Stone–Weierstrass theorem.

<details>
<summary>Lean 4 · approximate</summary>

~~~lean
theorem approximate (A : Subalgebra ℝ C(X, ℝ)) (h : A.SeparatesPoints)
    (f : X → ℝ) (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∃ g : A, ∀ x, ‖g.val x - f x‖ < ε :=
  ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A h f hf ε he
~~~

</details>

*Example.* The maximum of two real readings equals half their sum
plus half their absolute difference. Checking the two possible orders
selects the larger value in each case.

<details>
<summary>Lean 4 · max_formula</summary>

~~~lean
theorem max_formula (x y : ℝ) : max x y = (x+y+|x-y|)/2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
~~~

</details>

*Exercise.* Derive the corresponding minimum using only sums and
absolute value.

*Hint.* Negate the inputs to the maximum formula.

*Solution.* Negation reverses order. Negating the maximum of the two
negatives therefore returns the smaller original value. Their absolute
difference remains unchanged.

<details>
<summary>Lean 4 · min_formula</summary>

~~~lean
theorem min_formula (x y : ℝ) : min x y = (x+y-|x-y|)/2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
~~~

</details>

<a id="ch-14"></a>

## 14. Workshop on Fourier reconstruction

*Scope.* Identify times differing by an integer multiple of a positive
period T. A mode n is the periodic function $e^{2\pi i n t/T}$.
Its coefficient in a signal f is the average over one period of f
times the conjugate mode. A summable complex family here has finite
total absolute mass. We work with continuous periodic signals.

*Lemma.* A single mode has coefficient one at its own frequency and
zero elsewhere.

*Proof.* Multiplying by the conjugate analyzing mode subtracts its
frequency. At frequency difference zero the product is one. Otherwise
integrating the exponential over the full period yields zero because
the primitive returns to its initial value.

<details>
<summary>Lean 4 · mode_reading</summary>

~~~lean
lemma mode_reading (n : ℤ) :
    fourierCoeff ⇑(fourier (T := T) n) = Pi.single n 1 :=
  fourierCoeff_fourier n
~~~

</details>

*Theorem.* A continuous periodic signal with summable coefficients is
the uniform sum of its weighted modes.

*Proof.* The modes have modulus one. Absolute summability therefore
bounds every tail uniformly and yields a continuous limit. Integrating
the series against a conjugate mode is justified by uniform convergence.
The lemma gives precisely the original coefficients. The difference
has zero pairing with every trigonometric polynomial. Density of these
polynomials in continuous periodic functions makes the integral of
the squared modulus of the difference zero. Continuity forces the
difference to vanish. The formal proof uses the reconstruction theorem
in the space of continuous functions with its uniform norm.

<details>
<summary>Lean 4 · recover_signal</summary>

~~~lean
theorem recover_signal (f : C(AddCircle T, ℂ)) (h : Summable (fourierCoeff ⇑f)) :
    HasSum (fun n => fourierCoeff ⇑f n • fourier n) f :=
  hasSum_fourier_series_of_summable h
~~~

</details>

*Example.* A constant signal c has only its zero coefficient. Take c
out of the average and integrate the conjugate mode as in the lemma.

<details>
<summary>Lean 4 · constant_spectrum</summary>

~~~lean
theorem constant_spectrum (c : ℂ) :
    fourierCoeff (fun _ : AddCircle T => c) = Pi.single 0 c :=
  fourierCoeff_const c
~~~

</details>

*Exercise.* A receiver sees the same coefficients from two continuous
signals. If the first coefficient family is summable, prove that the
signals coincide.

*Hint.* Transfer summability before invoking reconstruction.

*Solution.* Replace the second coefficient family by the first in its
summability test and then in its reconstruction. The two series are
identical. Uniqueness of a limit in the uniform norm gives equality.

<details>
<summary>Lean 4 · distinguish_signals</summary>

~~~lean
theorem distinguish_signals (f g : C(AddCircle T, ℂ)) (hf : Summable (fourierCoeff ⇑f))
    (he : fourierCoeff ⇑f = fourierCoeff ⇑g) : f = g := by
  have hg : Summable (fourierCoeff ⇑g) := he ▸ hf
  have hs := recover_signal g hg
  rw [← he] at hs
  exact (recover_signal f hf).unique hs
~~~

</details>
