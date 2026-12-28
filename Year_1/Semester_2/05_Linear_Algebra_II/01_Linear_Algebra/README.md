# Linear Algebra II

[Semester library](../../README.md) · [Lean source](LinearAlgebraII.lean) · [Verification](../../Verification.md#linearalgebraii)

**12 chapters** · 48 named theorems and lemmas · 0 definitions

![Chapter 8. Slide the candidate fit along the horizontal axis. Its squared distance to the signal equals the minimum squared distance plus the square of the horizontal displacement.](figure.svg)

*Chapter 8. Slide the candidate fit along the horizontal axis. Its squared distance to the signal equals the minimum squared distance plus the square of the horizontal displacement.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [Invisible motion](#ch-1) | 4 | [L51](LinearAlgebraII.lean#L51) |
| 2 | [Coordinates and calibration](#ch-2) | 4 | [L102](LinearAlgebraII.lean#L102) |
| 3 | [Counting information](#ch-3) | 4 | [L156](LinearAlgebraII.lean#L156) |
| 4 | [Quotients and recovery](#ch-4) | 4 | [L217](LinearAlgebraII.lean#L217) |
| 5 | [Duality and feedback](#ch-5) | 4 | [L276](LinearAlgebraII.lean#L276) |
| 6 | [Polynomials as experiments](#ch-6) | 4 | [L326](LinearAlgebraII.lean#L326) |
| 7 | [Eigenvectors, invariant spaces and powers](#ch-7) | 4 | [L380](LinearAlgebraII.lean#L380) |
| 8 | [Workshop on the closest signal](#ch-8) | 4 | [L441](LinearAlgebraII.lean#L441) |
| 9 | [Orthogonal modes](#ch-9) | 4 | [L504](LinearAlgebraII.lean#L504) |
| 10 | [Singular values and lost channels](#ch-10) | 4 | [L576](LinearAlgebraII.lean#L576) |
| 11 | [Workshop on a hidden shear](#ch-11) | 4 | [L647](LinearAlgebraII.lean#L647) |
| 12 | [Area, composition and tensor products](#ch-12) | 4 | [L698](LinearAlgebraII.lean#L698) |

Imagine recovering a vibration from a row of sensors. Which motions give
identical readings? How many measurements suffice? Can a choice of coordinates
turn the evolution into separate one-dimensional oscillations? These questions
organize the book. The first uses subspaces, the second dimension, the third
the spectrum of an operator.

*Reading routes.* For reconstruction read 1–5 and the workshop in 8. For
dynamics take 1–3, 6–7 and 9–11. For the bridge to tensor calculus read
1, 2, 5 and 12. In a first pass work out each numerical example on paper.
In a second pass read the formal statements and predict the first proof step.

*Conventions.* A real vector space has commutative addition, zero and
additive inverses. Real scalar multiplication distributes over both sums,
satisfies $(ab)x=a(bx)$ and $1x=x$. A field $K$ may replace the reals
in the algebraic arguments. Lean writes scalar multiplication as •.
A linear map preserves sums and scalar multiples. A map from a space
to itself is an operator. Every map here acts on the argument to its right.
The symbol ∀ means “for every”, ∃ means “there exists” and ↔ means “if and
only if”. We use field arithmetic, finite sums and induction.

<a id="ch-1"></a>

## 1. Invisible motion

*Scope.* A subspace contains zero and is closed under addition and scalar
multiplication. The kernel of a linear map $A$ consists of vectors it sends
to zero. The range consists of all outputs $Ax$. We allow infinite dimension.

*Lemma.* The difference of two states is invisible exactly when their
readings agree.

*Proof.* A vector is in the kernel when its reading is zero. By linearity
$A(x-y)=Ax-Ay$. A difference is zero precisely when its two terms agree.

<details>
<summary>Lean 4 · invisible</summary>

~~~lean
lemma invisible (A : V →ₗ[K] W) (x y : V) :
    x - y ∈ LinearMap.ker A ↔ A x = A y := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
~~~

</details>

*Theorem.* If a sensor misses a motion $v$, it misses every displacement
along that direction from any initial state.

*Proof.* Expand $A(x+tv)$ as $Ax+tAv$. The second term vanishes.

<details>
<summary>Lean 4 · blind_line</summary>

~~~lean
theorem blind_line (A : V →ₗ[K] W) (x v : V) (t : K)
    (h : v ∈ LinearMap.ker A) : A (x + t • v) = A x := by
  rw [map_add, map_smul, LinearMap.mem_ker.mp h, smul_zero, add_zero]
~~~

</details>

*Example.* A differential gauge reports $x-y$. Raising both inputs by
the same drift $d$ leaves the output unchanged. The two copies of $d$
cancel.

<details>
<summary>Lean 4 · gauge</summary>

~~~lean
theorem gauge (x y d : ℝ) : (x+d) - (y+d) = x-y := by ring
~~~

</details>

*Exercise.* Prove that if $A$ and $B$ miss $u$ and $v$ respectively in
the sense that **both** sensors miss **both** motions, they also miss
every linear combination of those motions.

*Hint.* Treat the set of simultaneous zeros as one subspace.

*Solution.* Its Lean notation is the intersection of the two kernels.
Scale each member there and add. This proof also works for any subspace.

<details>
<summary>Lean 4 · combine_blind</summary>

~~~lean
theorem combine_blind (A B : V →ₗ[K] W) (u v : V) (a b : K)
    (hu : u ∈ LinearMap.ker A ⊓ LinearMap.ker B)
    (hv : v ∈ LinearMap.ker A ⊓ LinearMap.ker B) :
    a • u + b • v ∈ LinearMap.ker A ⊓ LinearMap.ker B := by
  let S := LinearMap.ker A ⊓ LinearMap.ker B
  exact S.add_mem (S.smul_mem a hu) (S.smul_mem b hv)
~~~

</details>

<a id="ch-2"></a>

## 2. Coordinates and calibration

*Scope.* The span of a family consists of its finite linear combinations.
Independence means only zero coefficients give the zero vector. A basis
is an independent family spanning the space. We use a finite index set.
The dimension is the number of basis vectors. A change of basis preserves
the vector and generally changes its coordinates.

*Theorem.* A basis reconstructs a vector from its coordinates.

*Proof.* Spanning gives at least one expansion. Subtract two expansions.
Independence forces every coefficient difference to vanish. The coordinate
map therefore names the coefficients of that unique expansion. Its inverse
is the weighted sum below, implemented by the basis reconstruction law.

<details>
<summary>Lean 4 · reconstruct</summary>

~~~lean
theorem reconstruct {ι : Type*} [Fintype ι] (b : Basis ι K V) (x : V) :
    ∑ i, b.repr x i • b i = x := b.sum_repr x
~~~

</details>

*Corollary.* A calibration on the basis determines every output.

*Proof.* Reconstruct the input, pass the map through the finite sum by
additivity and pull every coefficient outside by homogeneity.

<details>
<summary>Lean 4 · calibrate</summary>

~~~lean
theorem calibrate {ι : Type*} [Fintype ι] (b : Basis ι K V)
    (A : V →ₗ[K] W) (x : V) :
    ∑ i, b.repr x i • A (b i) = A x := by
  simpa only [map_sum, map_smul] using congrArg A (reconstruct b x)
~~~

</details>

*Example.* In the plane choose the tilted axes $(1,1)$ and $(1,-1)$.
Solving $s+t=x$ and $s-t=y$ gives $s=(x+y)/2$, $t=(x-y)/2$. Substitute
both coefficients to check every input.

<details>
<summary>Lean 4 · tilted_axes</summary>

~~~lean
theorem tilted_axes (x y : ℝ) :
    (x+y)/2 + (x-y)/2 = x ∧ (x+y)/2 - (x-y)/2 = y := by
  constructor <;> ring
~~~

</details>

*Exercise.* Two devices agree on all basis inputs. Must they agree
everywhere? *Hint.* Compare the two calibrated sums term by term.

*Solution.* Choose any input. The coordinates in the two sums are the
same. Equal basis readings make the summands equal, proving equality of
outputs at every point and hence equality of the maps.

<details>
<summary>Lean 4 · calibration_unique</summary>

~~~lean
theorem calibration_unique {ι : Type*} [Fintype ι] (b : Basis ι K V)
    (A B : V →ₗ[K] W) (h : ∀ i, A (b i) = B (b i)) : A = B := by
  apply LinearMap.ext
  intro x
  rw [← calibrate b A x, ← calibrate b B x]
  simp_rw [h]
~~~

</details>

<a id="ch-3"></a>

## 3. Counting information

*Scope.* The domain is finite dimensional. The rank is the dimension of
the range and the nullity is the dimension of the kernel. An injective
map never confuses distinct inputs. A surjective map reaches every output.

*Theorem (rank and nullity).* Rank plus nullity equals input dimension.

*Proof.* Extend a basis of the kernel to a basis of the domain. The images
of the added vectors span the range because the old vectors map to zero.
If a combination of the added images vanishes, its input lies in the
kernel. Express that input in the old basis. Subtraction gives a relation
among the extended basis vectors. Independence forces every added
coefficient to vanish. The added images thus form a basis of the range.
The formal proof invokes the corresponding finite-dimensional theorem.

<details>
<summary>Lean 4 · count</summary>

~~~lean
theorem count [FiniteDimensional K V] (A : V →ₗ[K] W) :
    finrank K (LinearMap.range A) + finrank K (LinearMap.ker A) =
      finrank K V := A.finrank_range_add_finrank_ker
~~~

</details>

*Theorem.* For equal finite dimensions, injectivity and surjectivity
are equivalent.

*Proof.* Injectivity means zero nullity. By the count, this means the
range has full dimension. A proper subspace would admit an additional
basis vector, so full dimension means the entire output space. All steps
reverse.

<details>
<summary>Lean 4 · square_test</summary>

~~~lean
theorem square_test [FiniteDimensional K V] [FiniteDimensional K W]
    (A : V →ₗ[K] W) (h : finrank K V = finrank K W) :
    Function.Injective A ↔ Function.Surjective A :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
~~~

</details>

*Example.* Seven inputs with four independent output directions leave
three invisible dimensions. Substitute the two dimensions in the count
and solve the resulting natural number equation.

<details>
<summary>Lean 4 · seven_to_four</summary>

~~~lean
theorem seven_to_four [FiniteDimensional K V] (A : V →ₗ[K] W)
    (h : finrank K V = 7) (r : finrank K (LinearMap.range A) = 4) :
    finrank K (LinearMap.ker A) = 3 := by
  have e := count A
  rw [h,r] at e
  omega
~~~

</details>

*Exercise.* Prove that fewer output dimensions than input dimensions
prevent injectivity. *Hint.* Bound the rank by the output dimension.

*Solution.* If the kernel were zero, the rank would equal the larger
input dimension. This violates the bound. Use the nontrivial kernel
criterion and the equivalence between injectivity and a zero kernel.

<details>
<summary>Lean 4 · compression</summary>

~~~lean
theorem compression [FiniteDimensional K V] [FiniteDimensional K W]
    (A : V →ₗ[K] W) (h : finrank K W < finrank K V) :
    ¬ Function.Injective A := by
  intro hinj
  exact (LinearMap.ker_ne_bot_of_finrank_lt (f := A) h) (LinearMap.ker_eq_bot.mpr hinj)
~~~

</details>

<a id="ch-4"></a>

## 4. Quotients and recovery

*Scope.* A coset $x+S$ collects the vectors that differ from $x$ by
a member of the subspace $S$. The quotient has these cosets as its
vectors. Its projection sends $x$ to $x+S$. Addition and scaling of
representatives are well defined because $S$ is a subspace.

*Theorem.* Projecting onto the quotient by the kernel identifies exactly
the states with equal readings.

*Proof.* Equality of cosets means the representatives differ by a kernel
vector. Apply the difference test from chapter 1.

<details>
<summary>Lean 4 · same_class</summary>

~~~lean
theorem same_class (A : V →ₗ[K] W) (x y : V) :
    (LinearMap.ker A).mkQ x = (LinearMap.ker A).mkQ y ↔ A x = A y := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact invisible A x y
~~~

</details>

*Theorem.* A reading descends to a quotient precisely when changing a
representative by a discarded vector cannot affect it. In particular,
if $S$ lies in the kernel there exists a linear map on the quotient
whose composition with projection recovers $A$.

*Proof.* Define the new map on a coset by reading any representative.
The difference test proves independence of the choice. Addition and
scaling follow from linearity on representatives. The map constructed
by this rule is called the quotient lift.

<details>
<summary>Lean 4 · descend</summary>

~~~lean
theorem descend (S : Submodule K V) (A : V →ₗ[K] W) (h : S ≤ LinearMap.ker A) :
    ∃ B : (V ⧸ S) →ₗ[K] W, B.comp S.mkQ = A :=
  ⟨S.liftQ A h, S.liftQ_mkQ A h⟩
~~~

</details>

*Example and converse.* A device built by projecting away $S$ and
then processing the result must miss all of $S$. Each element of $S$
projects to zero, which the last linear stage sends to zero.

<details>
<summary>Lean 4 · lost_first</summary>

~~~lean
theorem lost_first (S : Submodule K V) (B : (V ⧸ S) →ₗ[K] W) :
    S ≤ LinearMap.ker (B.comp S.mkQ) := by
  intro x hx
  have h : x ∈ LinearMap.ker S.mkQ := by rwa [S.ker_mkQ]
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp h, map_zero]
~~~

</details>

*Exercise.* Show that quotienting by the kernel leaves as many degrees
of freedom as there are in the range.

*Hint.* Send the class of $x$ to $Ax$.

*Solution.* This map reaches every range element by definition. The
same-class theorem proves injectivity. The resulting linear equivalence
carries a basis to a basis, so the dimensions coincide.

<details>
<summary>Lean 4 · retained</summary>

~~~lean
theorem retained [FiniteDimensional K V] (A : V →ₗ[K] W) :
    finrank K (V ⧸ LinearMap.ker A) = finrank K (LinearMap.range A) :=
  A.quotKerEquivRange.finrank_eq
~~~

</details>

<a id="ch-5"></a>

## 5. Duality and feedback

*Scope.* A covector is a scalar-valued linear map. All such maps form the
dual space. Pulling a covector back along $A$ means composing it with
$A$. A rank-one update sends $x$ to $\phi(x)u$ for a fixed vector $u$.
Its rank can drop to zero.

*Lemma.* Pullback is linear in the covector.

*Proof.* Evaluate the sum of scaled readings at $Ax$. Addition and
scaling of maps are defined pointwise, so one obtains the corresponding
combination of pulled-back measurements.

<details>
<summary>Lean 4 · pull_readings</summary>

~~~lean
lemma pull_readings (A : V →ₗ[K] W) (φ ψ : W →ₗ[K] K) (a b : K) :
    (a • φ + b • ψ).comp A = a • (φ.comp A) + b • (ψ.comp A) := by
  apply LinearMap.ext
  intro x
  rfl
~~~

</details>

*Theorem.* Two passes through a rank-one update are equivalent to one
pass followed by scaling by $\phi(u)$.

*Proof.* The second reading is $\phi(\phi(x)u)=\phi(x)\phi(u)$.
Commute the scalars and regroup their action on $u$.

<details>
<summary>Lean 4 · feedback</summary>

~~~lean
theorem feedback (φ : V →ₗ[K] K) (u x : V) :
    φ (φ x • u) • u = φ u • (φ x • u) := by
  rw [map_smul, smul_eq_mul, smul_smul, mul_comm]
~~~

</details>

*Example.* If $\phi(u)=1$, feeding the output back does nothing.
Such a map is called idempotent. Substitute one in the feedback law.

<details>
<summary>Lean 4 · stable_reading</summary>

~~~lean
theorem stable_reading (φ : V →ₗ[K] K) (u x : V) (h : φ u = 1) :
    φ (φ x • u) • u = φ x • u := by rw [feedback, h, one_smul]
~~~

</details>

*Exercise.* Show that the difference between input and stable output
lies in the kernel. *Hint.* Read the difference once.

*Solution.* The residual reading is $\phi(x)-\phi(x)\phi(u)$. Under
the normalization this equals zero. Thus the output and residual split
the input into a multiple of $u$ and an invisible component.

<details>
<summary>Lean 4 · hidden_residual</summary>

~~~lean
theorem hidden_residual (φ : V →ₗ[K] K) (u x : V) (h : φ u = 1) :
    x - φ x • u ∈ LinearMap.ker φ := by
  rw [LinearMap.mem_ker, map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self]
~~~

</details>

<a id="ch-6"></a>

## 6. Polynomials as experiments

*Scope.* A polynomial is a finite sum of scalar multiples of powers
of an indeterminate $X$. Evaluation substitutes a scalar for $X$.
The notation $C(a)$ denotes the constant polynomial of value $a$.
A root is an input where the evaluation vanishes.

*Theorem (factor test).* The linear polynomial $X-a$ divides $p$ if
and only if $p(a)=0$.

*Proof.* Divide $p$ by the monic polynomial $X-a$. Long division removes
the highest remaining term at each step, leaving a constant $r$. Substitution
in $p=(X-a)q+r$ gives $p(a)=r$. The remainder is zero precisely when
division is exact. The library factor theorem supplies this argument.

<details>
<summary>Lean 4 · factor</summary>

~~~lean
open Polynomial in
theorem factor (p : Polynomial K) (a : K) :
    X - C a ∣ p ↔ p.eval a = 0 := Polynomial.dvd_iff_isRoot
~~~

</details>

*Lemma.* A product of polynomials vanishes at a point exactly when at
least one factor does. Evaluation respects multiplication by distributivity.
A field has no nonzero factors whose product is zero.

<details>
<summary>Lean 4 · product_test</summary>

~~~lean
lemma product_test (p q : Polynomial K) (a : K) :
    (p*q).eval a = 0 ↔ p.eval a = 0 ∨ q.eval a = 0 := by
  rw [Polynomial.eval_mul, mul_eq_zero]
~~~

</details>

*Example.* The two frequencies $2$ and $5$ occur as the only roots of
$(X-2)(X-5)$. Apply the product test, evaluate each linear factor and
solve the resulting differences.

<details>
<summary>Lean 4 · frequencies</summary>

~~~lean
open Polynomial in
theorem frequencies (x : ℝ) :
    ((X - C 2)*(X - C 5) : Polynomial ℝ).eval x = 0 ↔ x = 2 ∨ x = 5 := by
  rw [product_test]
  simp [sub_eq_zero]
~~~

</details>

*Exercise.* The polynomial $X^2+1$ has degree two. Does it admit a
linear factor over the reals? *Hint.* Evaluate it at a hypothetical root.

*Solution.* Every real square is nonnegative. Adding one gives a positive
number, so the factor test excludes every monic linear factor. Dividing a
nonconstant linear factor by its leading coefficient would make it monic.

<details>
<summary>Lean 4 · no_real_mode</summary>

~~~lean
open Polynomial in
theorem no_real_mode (x : ℝ) : ¬ X - C x ∣ (X^2 + 1 : Polynomial ℝ) := by
  rw [factor]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  nlinarith [sq_nonneg x]
~~~

</details>

<a id="ch-7"></a>

## 7. Eigenvectors, invariant spaces and powers

*Scope.* For an operator $T$, the eigenspace at $a$ is the set of
solutions of $Tv=av$. A nonzero solution is an eigenvector and its
scalar is an eigenvalue. A subspace is invariant under $S$ when $S$
sends its members back into it. Operator multiplication denotes composition.

*Theorem.* A second operator $S$ commuting with $T$ preserves every
eigenspace of $T$.

*Proof.* Given $Tv=av$, calculate $T(Sv)=S(Tv)=S(av)=aSv$. This
also handles $Sv=0$, which still belongs to the eigenspace.

<details>
<summary>Lean 4 · invariant</summary>

~~~lean
theorem invariant (T S : End K V) (h : ∀ x, T (S x) = S (T x))
    (a : K) (v : V) (hv : v ∈ T.eigenspace a) :
    S v ∈ T.eigenspace a := by
  rw [mem_eigenspace_iff, h v, mem_eigenspace_iff.mp hv, map_smul]
~~~

</details>

*Lemma.* If the same vector belongs to two eigenspaces with distinct
scalars, the vector is zero.

*Proof.* Subtract the two expressions for $Tv$. The difference is
$(a-b)v=0$. The scalar is nonzero, so its multiplication is injective.

<details>
<summary>Lean 4 · distinct_modes</summary>

~~~lean
lemma distinct_modes (T : End K V) (a b : K) (hab : a ≠ b) (v : V)
    (ha : v ∈ T.eigenspace a) (hb : v ∈ T.eigenspace b) : v = 0 := by
  have h : (a-b) • v = 0 := by
    rw [sub_smul, ← mem_eigenspace_iff.mp ha, ← mem_eigenspace_iff.mp hb, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)
~~~

</details>

*Example.* After $n$ applications the mode $v$ has acquired a factor
$a^n$. At zero passes the identity leaves it unchanged. Each additional
pass brings out another factor $a$ by homogeneity.

<details>
<summary>Lean 4 · iterate_mode</summary>

~~~lean
theorem iterate_mode (T : End K V) (a : K) (v : V)
    (hv : T.HasEigenvector a v) (n : ℕ) : (T^n) v = a^n • v := hv.pow_apply n
~~~

</details>

*Exercise.* A two-stage filter forms $T^2v-7Tv+10v$. Find its effect
on an eigenvector with eigenvalue $a$. *Hint.* Collect the coefficients
of $v$ before factoring.

*Solution.* Applying the eigenvector relation twice gives $a^2v$.
Collect terms to get $(a^2-7a+10)v$. Factoring gives the two roots
from chapter 6.

<details>
<summary>Lean 4 · filter_mode</summary>

~~~lean
theorem filter_mode {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : End ℝ E) (a : ℝ) (v : E) (hv : T v = a • v) :
    T (T v) - (7:ℝ) • T v + (10:ℝ) • v = ((a-2)*(a-5)) • v := by
  rw [hv, map_smul, hv]
  module

end Algebra

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
~~~

</details>

<a id="ch-8"></a>

## 8. Workshop on the closest signal

*Scope.* A real inner product is a symmetric bilinear pairing that
assigns strictly positive self-pairing to every nonzero vector.
The squared norm is the self-pairing. Two vectors are orthogonal if
their pairing is zero. We fit one direction $u$ of unit length.

*Lemma.* Subtracting $\langle x,u\rangle u$ from $x$ leaves an
orthogonal residual.

*Proof.* Pair the difference with $u$. The subtracted term contributes
the original reading times the self-pairing of $u$. That last factor is one.

<details>
<summary>Lean 4 · normal_residual</summary>

~~~lean
lemma normal_residual (x u : E) (hu : ‖u‖ = 1) :
    ⟪x - ⟪x,u⟫ • u, u⟫ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
  ring
~~~

</details>

*Theorem.* Fitting at a trial amplitude $t$ adds exactly
$(t-\langle x,u\rangle)^2$ to the optimal squared error.

*Proof.* Expand the squared norm using bilinearity. Symmetry combines
the two cross terms, giving $\|x\|^2-2t\langle x,u\rangle+t^2$.
Subtract its value at $t=\langle x,u\rangle$ and complete the square.

<details>
<summary>Lean 4 · fit_cost</summary>

~~~lean
theorem fit_cost (x u : E) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖x - t • u‖^2 = ‖x - ⟪x,u⟫ • u‖^2 + (t - ⟪x,u⟫)^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x u, real_inner_self_eq_norm_sq u, hu]
  ring
~~~

</details>

*Example.* An amplitude two units too large costs four additional
units of squared error, regardless of the original residual. Substitute
the shifted amplitude and cancel the original reading.

<details>
<summary>Lean 4 · overshoot</summary>

~~~lean
theorem overshoot (x u : E) (hu : ‖u‖ = 1) :
    ‖x - (⟪x,u⟫+2) • u‖^2 = ‖x - ⟪x,u⟫ • u‖^2 + 4 := by
  rw [fit_cost x u hu (⟪x,u⟫+2)]
  ring
~~~

</details>

*Exercise.* Show that matching or beating the projected error forces
the trial amplitude to equal the projection coefficient.

*Hint.* A nonpositive square vanishes.

*Solution.* Cancel the common optimal error in the cost formula. The
remaining square must be zero. Conversely, choosing the projection
coefficient makes both sides identical.

<details>
<summary>Lean 4 · unique_fit</summary>

~~~lean
theorem unique_fit (x u : E) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖x - t • u‖^2 ≤ ‖x - ⟪x,u⟫ • u‖^2 ↔ t = ⟪x,u⟫ := by
  constructor
  · intro h
    rw [fit_cost x u hu t] at h
    nlinarith [sq_nonneg (t - ⟪x,u⟫)]
  · intro h
    rw [h]
~~~

</details>

<a id="ch-9"></a>

## 9. Orthogonal modes

*Scope.* An operator is symmetric when it can move between the two slots
of the inner product without changing the result. An orthonormal basis
consists of mutually orthogonal unit vectors. The spectral theorem below
requires finite dimension.

*Lemma.* Eigenvectors of a symmetric operator with different eigenvalues
are orthogonal.

*Proof.* Move $T$ from the first slot to the second and substitute the
eigenvector equations. The difference of the two eigenvalues times
the inner product is zero. The first factor is nonzero.

<details>
<summary>Lean 4 · orthogonal_modes</summary>

~~~lean
lemma orthogonal_modes (T : End ℝ E) (hT : T.IsSymmetric) (x y : E)
    (a b : ℝ) (ha : T x = a • x) (hb : T y = b • y) (hab : a ≠ b) :
    ⟪x,y⟫ = 0 := by
  have h := hT x y
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right] at h
  have hz : (a-b)*⟪x,y⟫ = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)
~~~

</details>

*Theorem (real spectral theorem).* Every symmetric operator in finite
dimension has an orthonormal basis of eigenvectors with the eigenvalues
listed in decreasing order, allowing ties.

*Proof.* In positive dimension maximize $\langle Tv,v\rangle$ on the
compact unit sphere. For any $w$ orthogonal to the maximizer $v$, use
the trial vector $(v+tw)/\|v+tw\|$. Its squared normalization factor is
$1+t^2\|w\|^2$. The derivative of the trial value at zero is
$2\langle Tv,w\rangle$ and must vanish. Thus $Tv$ is a multiple of $v$.
Symmetry makes the orthogonal complement invariant, because pairing
$Tw$ with $v$ now gives zero. Repeat there, reducing dimension each time.
In dimension zero take the empty basis. Sorting the resulting vectors
by eigenvalue preserves orthonormality. The formal construction uses
Mathlib's finite-dimensional spectral theorem.

<details>
<summary>Lean 4 · normal_modes</summary>

~~~lean
variable [FiniteDimensional ℝ E]

theorem normal_modes (T : End ℝ E) (hT : T.IsSymmetric) {n : ℕ}
    (hn : finrank ℝ E = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (a : Fin n → ℝ),
      Antitone a ∧ ∀ i, T (b i) = a i • b i := by
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, hT.eigenvalues_antitone hn, ?_⟩
  intro i
  simp
~~~

</details>

*Example.* A symmetric two-sensor coupling $(x,y)\mapsto(2x-y,2y-x)$
preserves equal motion and triples opposite motion. Substituting $y=x$
and $y=-x$ gives the two rates.

<details>
<summary>Lean 4 · two_sensors</summary>

~~~lean
theorem two_sensors (x : ℝ) :
    (2*x-x, 2*x-x) = (x,x) ∧ (2*x-(-x), 2*(-x)-x) = (3*x,-3*x) := by
  constructor <;> apply Prod.ext <;> dsimp <;> ring
~~~

</details>

*Exercise.* Suppose $\langle v,Tv\rangle$ is never negative. Show
that a mode of unit length cannot have negative eigenvalue.

*Hint.* Evaluate the energy on that mode.

*Solution.* The energy equals its eigenvalue times its squared length,
which is one. Its sign is therefore the sign of the eigenvalue.

<details>
<summary>Lean 4 · positive_rate</summary>

~~~lean
omit [FiniteDimensional ℝ E] in
theorem positive_rate (T : End ℝ E) (h : ∀ x, 0 ≤ ⟪x,T x⟫)
    (v : E) (a : ℝ) (hv : ‖v‖ = 1) (he : T v = a • v) : 0 ≤ a := by
  simpa [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hv] using h v
~~~

</details>

<a id="ch-10"></a>

## 10. Singular values and lost channels

*Scope.* A map $A$ may have different input and output dimensions. Its
adjoint $A^*$ is characterized by $\langle Ax,y\rangle=\langle x,A^*y\rangle$.
In orthonormal coordinates the adjoint has the transposed matrix, which
also proves existence. The singular values are the nonnegative square
roots of the ordered eigenvalues of $A^*A$. We index from zero and extend
the finite list by zeros.

*Theorem.* Each squared singular value at an index below the input
dimension is an eigenvalue of $A^*A$.

*Proof.* The operator is symmetric by the adjoint identity. Its quadratic
form is $\|Ax\|^2$, so chapter 9 makes its eigenvalues nonnegative.
Squaring the defining square roots therefore recovers the corresponding
eigenvalues.

<details>
<summary>Lean 4 · squared_gain</summary>

~~~lean
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

theorem squared_gain (A : E →ₗ[ℝ] F) (i : ℕ) (hi : i < finrank ℝ E) :
    HasEigenvalue ((LinearMap.adjoint A).comp A) (A.singularValues i ^ 2) :=
  A.hasEigenvalue_adjoint_comp_self_sq_singularValues hi
~~~

</details>

*Theorem.* The positive singular values occupy exactly the indices
strictly below the rank.

*Proof.* The identity $\langle x,A^*Ax\rangle=\|Ax\|^2$ gives equal
kernels for $A$ and $A^*A$. In an orthonormal eigenbasis the zero
eigenvalues count the kernel dimensions. Rank and nullity count the
remaining ones. Descending order places those first.

<details>
<summary>Lean 4 · positive_channels</summary>

~~~lean
theorem positive_channels (A : E →ₗ[ℝ] F) (i : ℕ) :
    0 < A.singularValues i ↔ i < finrank ℝ (LinearMap.range A) :=
  A.singularValues_pos_iff_lt_finrank_range
~~~

</details>

*Example.* At rank two the second gain is positive and the third is zero.
Use the zero-based indexing convention and the first zero at rank.

<details>
<summary>Lean 4 · two_channels</summary>

~~~lean
theorem two_channels (A : E →ₗ[ℝ] F) (h : finrank ℝ (LinearMap.range A) = 2) :
    0 < A.singularValues 1 ∧ A.singularValues 2 = 0 := by
  constructor
  · rw [positive_channels, h]
    decide
  · simpa [h] using A.singularValues_finrank_range_self
~~~

</details>

*Exercise.* A sensor has one positive gain for every input dimension.
Can two different inputs still give identical readings?

*Hint.* Compare the number of positive gains with the dimension of
the kernel.

*Solution.* All modes have positive gain, so the kernel is trivial.
Conversely injectivity gives full rank and every input mode survives.
This is the finite-dimensional singular value criterion.

<details>
<summary>Lean 4 · gains_detect</summary>

~~~lean
theorem gains_detect (A : E →ₗ[ℝ] F) :
    Function.Injective A ↔ ∀ i < finrank ℝ E, 0 < A.singularValues i :=
  A.injective_iff_forall_lt_finrank_singularValues_pos

end Geometry

section Operators

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
~~~

</details>

<a id="ch-11"></a>

## 11. Workshop on a hidden shear

*Scope.* A nilpotent operator becomes zero after sufficiently many
applications. A generalized eigenvector at $a$ is a nonzero vector
annihilated by a power of $T-aI$. The arguments work over either the
real or the complex numbers. The trace in finite dimension is the sum
of the diagonal entries in any basis.

*Lemma.* If $N^2=0$, then every nonzero output of $N$ is an eigenvector
at zero. Indeed $N(Nx)=0$ and the specified output is nonzero.

<details>
<summary>Lean 4 · shear_kernel</summary>

~~~lean
lemma shear_kernel (N : End K V) (h : N^2 = 0) (x : V) (hx : N x ≠ 0) :
    N.HasEigenvector 0 (N x) := by
  refine ⟨mem_eigenspace_iff.mpr ?_, hx⟩
  rw [zero_smul, ← mul_apply_eq_comp, ← sq, h, LinearMap.zero_apply]
~~~

</details>

*Theorem.* A two-step nilpotent produces an exactly invertible shear.
In either order, the product of $I+N$ and $I-N$ equals $I$.

*Proof.* Distribute multiplication. The linear terms cancel and the
quadratic term vanishes. Commutation of unrelated operators is never
required.

<details>
<summary>Lean 4 · undo_shear</summary>

~~~lean
theorem undo_shear (N : End K V) (h : N^2 = 0) :
    (1+N)*(1-N) = 1 ∧ (1-N)*(1+N) = 1 := by
  have he : N*N = 0 := by rwa [← sq]
  constructor <;> simp [mul_add, mul_sub, add_mul, sub_mul, he]
~~~

</details>

*Example.* On the plane $N(x,y)=(y,0)$ vanishes on the second pass.
One positive shear followed by the negative shear recovers both input
coordinates. The first coordinate changes by $y$ and then by $-y$.

<details>
<summary>Lean 4 · plane_shear</summary>

~~~lean
theorem plane_shear (x y : ℝ) : (x+y-y,y) = (x,y) := by simp
~~~

</details>

*Exercise.* Show that a commutator $AB-BA$ has trace zero.

*Hint.* In coordinates expand the diagonal sum as a double sum.

*Solution.* Each term $A_{ij}B_{ji}$ from the first trace occurs in
the second trace with its scalar factors reversed and the indices
exchanged. The traces coincide. Subtract using linearity. The same cyclic
law explains basis independence by taking the trace of $S^{-1}AS$.

<details>
<summary>Lean 4 · commutator_trace</summary>

~~~lean
theorem commutator_trace [FiniteDimensional K V] (A B : End K V) :
    LinearMap.trace K V (A*B-B*A) = 0 := by
  rw [map_sub, LinearMap.trace_mul_comm K A B, sub_self]
~~~

</details>

<a id="ch-12"></a>

## 12. Area, composition and tensor products

*Scope.* An alternating bilinear form vanishes on pairs of equal vectors
and is linear in each input. The determinant is the factor by which a
linear operator scales oriented volume. In the plane our unit area
convention gives $D((x,y),(u,v))=xv-yu$.

*Lemma.* Adding any multiple of the first vector to the second preserves
oriented area. Expand the expression to obtain two extra terms with
opposite signs.

<details>
<summary>Lean 4 · slide_area</summary>

~~~lean
lemma slide_area (x y u v t : ℝ) : x*(v+t*y)-y*(u+t*x) = x*v-y*u := by ring
~~~

</details>

*Theorem.* Composing two operators multiplies their determinants.

*Proof.* Fix a basis and a volume form giving its ordered basis unit
volume. Applying $B$ to every input changes this volume by $\det B$.
Applying $A$ next scales it by $\det A$. Evaluating the combined change
on the basis gives the required product. Equivalently, multilinearity
expands a transformed volume as a sum over basis tuples. Alternation
kills repeated indices and leaves precisely the permutation formula.

<details>
<summary>Lean 4 · volume_chain</summary>

~~~lean
theorem volume_chain [FiniteDimensional K V] (A B : End K V) :
    LinearMap.det (A.comp B) = LinearMap.det A * LinearMap.det B :=
  LinearMap.det_comp A B
~~~

</details>

*Example.* The tensor product is generated by formal pairs $u\otimes v$
subject to bilinearity. A scalar on either side gives the same generator
multiple. This balance lets us move units from one factor to another.

<details>
<summary>Lean 4 · transfer_scale</summary>

~~~lean
theorem transfer_scale (u : V) (v : W) (c : K) :
    (c • u) ⊗ₜ[K] v = u ⊗ₜ[K] (c • v) := TensorProduct.smul_tmul c u v
~~~

</details>

*Exercise.* A bilinear instrument $B$ reads a pair $(u,v)$. Construct
one linear instrument on the tensor product and predict its reading on
$u\otimes(v+w)$.

*Hint.* Assign $B(u,v)$ to a generator and check the relations.

*Solution.* Bilinearity means that each defining relation of the tensor
product maps to zero. The prescription therefore extends to a linear
map through the quotient by those relations. Evaluating at the given
generator gives $B(u,v+w)$, which splits into the two readings.

<details>
<summary>Lean 4 · paired_instrument</summary>

~~~lean
theorem paired_instrument (B : V →ₗ[K] W →ₗ[K] K) :
    ∃ L : (V ⊗[K] W) →ₗ[K] K, ∀ (u : V) (v w : W),
      L (u ⊗ₜ[K] v) = B u v ∧ L (u ⊗ₜ[K] (v+w)) = B u v + B u w := by
  refine ⟨TensorProduct.lift B, ?_⟩
  intro u v w
  simp

~~~

</details>
