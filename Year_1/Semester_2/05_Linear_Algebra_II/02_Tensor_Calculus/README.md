# Tensor Calculus

[Semester library](../../README.md) · [Lean source](TensorCalculus.lean) · [Verification](../../Verification.md#tensorcalculus)

**12 chapters** · 48 named theorems and lemmas · 1 definitions

![Chapter 6. Track the two coordinate steps through the shear with s = 1. Their dot product becomes one, so the squared length of a general displacement contains the mixed term 2xy.](figure.svg)

*Chapter 6. Track the two coordinate steps through the shear with s = 1. Their dot product becomes one, so the squared length of a general displacement contains the mixed term 2xy.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [Free and summed indices](#ch-1) | 4 | [L52](TensorCalculus.lean#L52) |
| 2 | [Vectors, covectors and work](#ch-2) | 4 | [L101](TensorCalculus.lean#L101) |
| 3 | [Operators from tensor products](#ch-3) | 5 | [L156](TensorCalculus.lean#L156) |
| 4 | [Invariants of a mixed tensor](#ch-4) | 4 | [L215](TensorCalculus.lean#L215) |
| 5 | [The quotient test](#ch-5) | 4 | [L265](TensorCalculus.lean#L265) |
| 6 | [The metric and index placement](#ch-6) | 4 | [L320](TensorCalculus.lean#L320) |
| 7 | [Orientation and permutation signs](#ch-7) | 4 | [L374](TensorCalculus.lean#L374) |
| 8 | [Two permutation symbols](#ch-8) | 4 | [L428](TensorCalculus.lean#L428) |
| 9 | [Indexing the velocity gradient](#ch-9) | 4 | [L483](TensorCalculus.lean#L483) |
| 10 | [From local changes to boundary flux](#ch-10) | 4 | [L540](TensorCalculus.lean#L540) |
| 11 | [A moving frame on a line](#ch-11) | 4 | [L602](TensorCalculus.lean#L602) |
| 12 | [Workshop on a rotating frame](#ch-12) | 4 | [L658](TensorCalculus.lean#L658) |

Two observers describe the same experiment in different coordinates. A
force component doubles and a displacement component halves. Their measured
work agrees. What quantities have to change together for this to happen?
We answer with finite sums first, and then let the coordinate frame move.

*Reading routes.* For coordinate transformations read chapters 1–5.
For mechanics add chapters 6–8. For fields and transport read 1–4, 6 and
9–12. The workshop at the end compares two frame descriptions of the
same motion.

*Conventions.* Real components form arrays. A column with index set $I$
is a function $I\to\mathbb R$. A square matrix assigns a real number
to each ordered pair of indices. All sums run over the indicated finite
set. In symbolic notation an index repeated once above and once below
is summed. An index that remains free labels the output. In Lean we
always write a sum or a defined operation that performs it. No index is
implicitly contracted by the compiler.

We use arithmetic, the distributive law for finite sums, the product
rule for derivatives and the fundamental theorem of one-variable calculus.
A linear operation respects sums and scaling. A tensor is multilinear in
its argument slots, meaning linear in any one while the others are fixed.
Slots that accept covectors give upper component indices. Slots that
accept vectors give lower ones. The number of each kind is the type.

<a id="ch-1"></a>

## 1. Free and summed indices

*Scope.* The Kronecker symbol $\delta^i_j$ is one when $i=j$ and zero
otherwise. It is the component array of the identity map. Summing a product
over a repeated pair of indices is called contraction.

*Lemma.* Contraction with the Kronecker symbol selects a component.

*Proof.* Fix $i$. For every $j$ other than $i$ the corresponding
summand is zero. The one surviving term is $1v^i$.

<details>
<summary>Lean 4 · select_entry</summary>

~~~lean
lemma select_entry (v : I → ℝ) (i : I) :
    (∑ j, (if i = j then (1:ℝ) else 0) * v j) = v i := by
  simp
~~~

</details>

*Theorem.* The same contraction can select an entire row, leaving the
column index free. Holding the column $k$ fixed turns that column into a
vector, so the preceding lemma applies.

<details>
<summary>Lean 4 · select_row</summary>

~~~lean
theorem select_row (A : Matrix I I ℝ) (i k : I) :
    (∑ j, (if i = j then (1:ℝ) else 0) * A j k) = A i k :=
  select_entry (fun j => A j k) i
~~~

</details>

*Example.* Contracting the two indices of the identity produces the
dimension. Each diagonal entry contributes one. There are as many
diagonal positions as elements of $I$.

<details>
<summary>Lean 4 · dimension_count</summary>

~~~lean
theorem dimension_count (J : Type*) [Fintype J] [DecidableEq J] :
    (∑ i : J, (1 : Matrix J J ℝ) i i) = (Fintype.card J : ℝ) := by
  simp
~~~

</details>

*Exercise.* Contract two identity arrays over their adjacent indices.
Which two indices survive?

*Hint.* Treat the right factor as an array of columns.

*Solution.* The left identity selects row $i$ of the right identity.
Column $k$ remains free. The result is $\delta^i_k$, with no factor
of the dimension since we have not contracted $i$ with $k$.

<details>
<summary>Lean 4 · double_delta</summary>

~~~lean
theorem double_delta (i k : I) :
    (∑ j, (1 : Matrix I I ℝ) i j * (1 : Matrix I I ℝ) j k) =
      if i = k then (1:ℝ) else 0 := by
  rw [← Matrix.mul_apply, one_mul, Matrix.one_apply]
~~~

</details>

<a id="ch-2"></a>

## 2. Vectors, covectors and work

*Scope.* A covector $p$ sends a vector $v$ to the scalar
$p_i v^i$. A vector converts to new components by $v'=Pv$. We write
$Q$ for the reverse change. If $QP=I$ then the corresponding row of
covector components converts by $p'=pQ$. A physical example is work
by a constant force on a displacement.

*Lemma.* Conversion and reversal recover every vector.

*Proof.* The $i$th output is a finite sum over $j$ and $k$ of
$Q^i_j P^j_k v^k$. Sum over $j$ first. The resulting coefficient is the
identity component by hypothesis. Chapter 1 now selects $v^i$.

<details>
<summary>Lean 4 · vector_round_trip</summary>

~~~lean
lemma vector_round_trip (P Q : Matrix I I ℝ) (h : Q*P = 1) (v : I → ℝ) :
    Q *ᵥ (P *ᵥ v) = v := by rw [mulVec_mulVec, h, one_mulVec]
~~~

</details>

*Theorem.* Work is independent of these coordinate choices.

*Proof.* Regroup the same finite double sum to obtain
$(pQ)(Pv)=p(Q(Pv))$. The round trip replaces the last column by $v$.

<details>
<summary>Lean 4 · work_invariant</summary>

~~~lean
theorem work_invariant (P Q : Matrix I I ℝ) (h : Q*P = 1) (p v : I → ℝ) :
    (p ᵥ* Q) ⬝ᵥ (P *ᵥ v) = p ⬝ᵥ v := by
  rw [← Matrix.dotProduct_mulVec, vector_round_trip P Q h]
~~~

</details>

*Example.* Double the numerical value of one displacement coordinate
and halve its conjugate force component. The corresponding term in
the work sum is unchanged because the factors two cancel.

<details>
<summary>Lean 4 · unit_change</summary>

~~~lean
theorem unit_change (p v : ℝ) : (p/2)*(2*v) = p*v := by ring
~~~

</details>

*Exercise.* If both force and displacement are transformed by the same
factor $s$, when is every scalar pairing preserved?

*Hint.* Test the pair $(1,1)$.

*Solution.* Testing that pair forces $s^2=1$. Conversely, the two
copies of $s$ in every product multiply to one under precisely that
condition.

<details>
<summary>Lean 4 · same_scale</summary>

~~~lean
theorem same_scale (s : ℝ) :
    (∀ p v : ℝ, (s*p)*(s*v) = p*v) ↔ s^2 = 1 := by
  constructor
  · intro h
    simpa [sq] using h 1 1
  · intro h p v
    calc
      _ = s^2*(p*v) := by ring
      _ = p*v := by rw [h, one_mul]
~~~

</details>

<a id="ch-3"></a>

## 3. Operators from tensor products

*Scope.* A mixed tensor $A^i_j$ acts on a column by matrix multiplication.
A vector $u$ and a covector $p$ make the mixed tensor $D^i_j=u^i p_j$.
Its action has at most one independent output direction. We call this
product a dyad.

<details>
<summary>Lean 4 · dyad</summary>

~~~lean
def dyad (u p : I → ℝ) : Matrix I I ℝ := Matrix.of (fun i j => u i * p j)
~~~

</details>

*Theorem.* Applying the dyad to $v$ returns $p(v)u$.

*Proof.* In output component $i$, each term is $u^i p_j v^j$.
Factor out $u^i$ and sum the remaining terms. Real multiplication
commutes, so the scalar can be written first.

<details>
<summary>Lean 4 · dyad_action</summary>

~~~lean
omit [DecidableEq I] in
theorem dyad_action (u p v : I → ℝ) :
    (dyad u p) *ᵥ v = (p ⬝ᵥ v) • u := by
  funext i
  change (∑ j, (u i * p j) * v j) = (∑ j, p j * v j) * u i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring
~~~

</details>

*Lemma.* The trace of a dyad is the pairing $p(u)$.
By definition trace sums $D^i_i$. Commuting the scalar factors in
every summand gives the pairing.

<details>
<summary>Lean 4 · dyad_trace</summary>

~~~lean
omit [DecidableEq I] in
lemma dyad_trace (u p : I → ℝ) : (dyad u p).trace = p ⬝ᵥ u := by
  change (∑ i, u i * p i) = p ⬝ᵥ u
  exact dotProduct_comm u p
~~~

</details>

*Example.* A motion with $p(v)=0$ produces no output. This follows
immediately by multiplying $u$ by zero.

<details>
<summary>Lean 4 · blocked</summary>

~~~lean
omit [DecidableEq I] in
theorem blocked (u p v : I → ℝ) (h : p ⬝ᵥ v = 0) :
    (dyad u p) *ᵥ v = 0 := by rw [dyad_action, h, zero_smul]
~~~

</details>

*Exercise.* Suppose the instrument transmits its own output direction
with unit gain, $p(u)=1$. Show that two passes equal one.

*Hint.* Read $p$ on the output of the first pass.

*Solution.* The second reading is $p(v)p(u)=p(v)$. Both outputs
therefore equal $p(v)u$.

<details>
<summary>Lean 4 · dyad_projection</summary>

~~~lean
omit [DecidableEq I] in
theorem dyad_projection (u p v : I → ℝ) (h : p ⬝ᵥ u = 1) :
    dyad u p *ᵥ (dyad u p *ᵥ v) = dyad u p *ᵥ v := by
  rw [dyad_action, dyad_action, dotProduct_smul, h, smul_eq_mul, mul_one]
~~~

</details>

<a id="ch-4"></a>

## 4. Invariants of a mixed tensor

*Scope.* A mixed tensor transforms as $A'=PAQ$ with $QP=I$.
Its output transforms like a vector and its input slot like a covector.
We test possible invariant scalars built by tracing matrix products.

*Lemma.* The transformed operator acting on the transformed input
returns the transformed output.

*Proof.* Regroup $PAQ(Pv)$ so that $QP$ acts first. Cancel it, leaving
$P(Av)$. This calculation explains why the change on the right is reversed.

<details>
<summary>Lean 4 · intertwine</summary>

~~~lean
lemma intertwine (P Q A : Matrix I I ℝ) (h : Q*P = 1) (v : I → ℝ) :
    (P*A*Q) *ᵥ (P *ᵥ v) = P *ᵥ (A *ᵥ v) := by
  rw [mulVec_mulVec, mul_assoc (P*A) Q P, h, mul_one, mulVec_mulVec]
~~~

</details>

*Theorem.* Trace is invariant under a change of coordinates.

*Proof.* The trace of a product is unchanged by moving the last factor
to the front. Indeed the diagonal sum $\sum_{i,j}B^i_j C^j_i$ is
unchanged by exchanging the dummy indices and commuting the scalar
factors. Apply this to $B=PA$, $C=Q$ and cancel $QP$.

<details>
<summary>Lean 4 · trace_invariant</summary>

~~~lean
theorem trace_invariant (P Q A : Matrix I I ℝ) (h : Q*P = 1) :
    (P*A*Q).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]
~~~

</details>

*Example.* The product of two transformed tensors is the transform
of the product. Associate the middle $Q$ and $P$ first to remove them.

<details>
<summary>Lean 4 · product_law</summary>

~~~lean
theorem product_law (P Q A B : Matrix I I ℝ) (h : Q*P = 1) :
    (P*A*Q)*(P*B*Q) = P*(A*B)*Q := by
  simp only [mul_assoc]
  rw [← mul_assoc Q P, h, one_mul]
~~~

</details>

*Exercise.* Show that the trace of the square is invariant too.
*Hint.* Use the product law with the factors equal.

*Solution.* Expand the square as a matrix product, apply the product
law and then trace invariance. The result is the trace of $A^2$,
which generally differs from the square of its trace.

<details>
<summary>Lean 4 · quadratic_invariant</summary>

~~~lean
theorem quadratic_invariant (P Q A : Matrix I I ℝ) (h : Q*P = 1) :
    ((P*A*Q)^2).trace = (A^2).trace := by
  rw [sq, product_law P Q A A h, trace_invariant P Q _ h, sq]
~~~

</details>

<a id="ch-5"></a>

## 5. The quotient test

*Scope.* The tensor quotient test infers a transformation law by
contracting the unknown array against every test vector. Here the
name refers to testing all inputs. A single input is insufficient.

*Lemma.* Acting on the unit vector with a one in slot $j$ returns
column $j$.

*Proof.* All other terms are multiplied by zero. The surviving term
in row $i$ is $A^i_j$.

<details>
<summary>Lean 4 · column_test</summary>

~~~lean
lemma column_test (A : Matrix I I ℝ) (i j : I) :
    (A *ᵥ (fun k => if k = j then (1:ℝ) else 0)) i = A i j := by
  change (∑ k, A i k * (if k = j then 1 else 0)) = A i j
  simp
~~~

</details>

*Theorem.* Equal actions on every vector force equal matrices.

*Proof.* To compare a given pair of entries choose the unit input in
that column and compare the corresponding output components.

<details>
<summary>Lean 4 · determined</summary>

~~~lean
theorem determined (A B : Matrix I I ℝ)
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  apply Matrix.ext
  intro i j
  rw [← column_test A i j, h, column_test]
~~~

</details>

*Example.* In a coordinate comparison, suppose $B(Pv)=P(Av)$ on
every test vector. Assume also $PQ=I$. Feed the comparison $Qw$.
It gives $Bw=PAQw$ for arbitrary $w$, hence the mixed tensor law.

<details>
<summary>Lean 4 · quotient_test</summary>

~~~lean
theorem quotient_test (P Q A B : Matrix I I ℝ) (h : P*Q = 1)
    (test : ∀ v, B *ᵥ (P *ᵥ v) = P *ᵥ (A *ᵥ v)) : B = P*A*Q := by
  apply determined
  intro w
  have e := test (Q *ᵥ w)
  rw [vector_round_trip Q P h] at e
  rw [e, mulVec_mulVec, mulVec_mulVec]
~~~

</details>

*Exercise.* Give two different row sensors that agree on the first
basis input in a plane and disagree on the second.

*Hint.* Keep the first coefficient fixed.

*Solution.* Use $x+2y$ and $x-2y$. At $(1,0)$ both give one. At
$(0,1)$ they give two and negative two.

<details>
<summary>Lean 4 · one_probe_fails</summary>

~~~lean
theorem one_probe_fails :
    (1+2*0 : ℝ) = 1-2*0 ∧ (0+2*1 : ℝ) ≠ 0-2*1 := by norm_num
~~~

</details>

<a id="ch-6"></a>

## 6. The metric and index placement

*Scope.* A real metric at a point is a symmetric nondegenerate bilinear
form, represented by a matrix $G$. Nondegenerate means that $Gv=0$
forces $v=0$. In Euclidean geometry the form is also positive on nonzero
vectors. Its pairing is $g(u,v)=u^T Gv$. Lowering a vector index gives
the column $Gv$ of covector components. A matrix $H$ with $HG=I$
raises the index again.

*Lemma.* Raising after lowering recovers the starting vector.
This is the round trip of chapter 2 applied to the metric matrix.

<details>
<summary>Lean 4 · raise_after_lower</summary>

~~~lean
lemma raise_after_lower (G H : Matrix I I ℝ) (h : H*G = 1) (v : I → ℝ) :
    H *ᵥ (G *ᵥ v) = v := vector_round_trip G H h v
~~~

</details>

*Theorem.* If old coordinates are $Q$ times new coordinates, the metric
in the new frame is represented by $Q^T G Q$.

*Proof.* Evaluate the proposed pairing on two arbitrary new columns.
First associate $Q$ with the right input, then move $Q^T$ across the
ordinary dot product. This yields the old metric applied to the old
components of the two vectors.

<details>
<summary>Lean 4 · metric_change</summary>

~~~lean
omit [DecidableEq I] in
theorem metric_change (G Q : Matrix I I ℝ) (u v : I → ℝ) :
    u ⬝ᵥ ((Qᵀ*G*Q) *ᵥ v) = (Q *ᵥ u) ⬝ᵥ (G *ᵥ (Q *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
~~~

</details>

*Example.* With a Cartesian metric, an orthogonal coordinate change
satisfies $Q^TQ=I$ and preserves the ordinary dot product. Substituting
the identity matrix for $G$ in the metric formula proves the statement.

<details>
<summary>Lean 4 · preserve_angle_data</summary>

~~~lean
theorem preserve_angle_data (Q : Matrix I I ℝ) (h : Qᵀ*Q = 1) (u v : I → ℝ) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  simpa [h] using (metric_change 1 Q u v).symm
~~~

</details>

*Exercise.* A skew coordinate grid maps $(x,y)$ to $(x+sy,y)$.
Determine the mixed coefficient of its squared length.

*Hint.* Expand the Euclidean squared length in the old coordinates.

*Solution.* The mixed term is $2sxy$. The off-diagonal entries of the
symmetric metric are each $s$, since each occurs once in the contraction.
The second diagonal entry is $1+s^2$.

<details>
<summary>Lean 4 · skew_grid</summary>

~~~lean
theorem skew_grid (s x y : ℝ) :
    (x+s*y)^2 + y^2 = x^2 + 2*s*x*y + (1+s^2)*y^2 := by ring

~~~

</details>

<a id="ch-7"></a>

## 7. Orientation and permutation signs

*Scope.* Fix a right-handed orthonormal frame in three dimensions,
numbered 0, 1, 2. The permutation symbol $\varepsilon_{ijk}$ is 1 for
cyclic rearrangements of $(0,1,2)$, negative one for the reverse cycles
and zero when indices repeat. In this frame we may identify upper and
lower components. Reversing the orientation reverses the chosen signs.

*Definition.* The cross product $c=u\times v$ contracts two slots of
this symbol, $c_i=\varepsilon_{ijk}u_jv_k$. For fixed $i$ exactly
two terms survive with opposite signs. We use the resulting three
component formulas in the following lemma.

<details>
<summary>Lean 4 · oriented_components</summary>

~~~lean
lemma oriented_components (u v : Fin 3 → ℝ) :
    u ⨯₃ v = ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0] :=
  cross_apply u v
~~~

</details>

*Theorem.* The cross product is orthogonal to both inputs.

*Proof.* In $u_i\varepsilon_{ijk}u_jv_k$, exchanging $i$ and $j$
negates the permutation sign and leaves the other factors unchanged.
Every term thus cancels with its partner. For the second input exchange
$i$ and $k$. These two cancellations are also exact component identities.

<details>
<summary>Lean 4 · normal_to_plane</summary>

~~~lean
theorem normal_to_plane (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (u ⨯₃ v) = 0 ∧ v ⬝ᵥ (u ⨯₃ v) = 0 :=
  ⟨dot_self_cross u v, dot_cross_self u v⟩
~~~

</details>

*Example.* The first two coordinate directions in their stated order
produce the third. The two zero components involve a zero product in
each term. The final component is one minus zero.

<details>
<summary>Lean 4 · orientation_check</summary>

~~~lean
theorem orientation_check :
    (![1,0,0] : Fin 3 → ℝ) ⨯₃ ![0,1,0] = ![0,0,1] := by
  simp [cross_apply]
~~~

</details>

*Exercise.* Does rotating the roles of three vectors cyclically change
the oriented volume?

*Hint.* Count the number of index exchanges.

*Solution.* The cycle uses two exchanges. The sign changes twice and
returns to its initial value. Both contractions therefore give the same
oriented volume. Expanding by the first row also identifies the value
with the determinant having the three vectors as rows.

<details>
<summary>Lean 4 · volume_cycle</summary>

~~~lean
theorem volume_cycle (u v w : Fin 3 → ℝ) :
    u ⬝ᵥ (v ⨯₃ w) = v ⬝ᵥ (w ⨯₃ u) ∧ u ⬝ᵥ (v ⨯₃ w) = Matrix.det ![u,v,w] :=
  ⟨triple_product_permutation u v w, triple_product_eq_det u v w⟩
~~~

</details>

<a id="ch-8"></a>

## 8. Two permutation symbols

*Scope.* The contraction of two permutation symbols produces a
difference of two delta products. We work with the corresponding
multilinear identity for arbitrary real inputs in three dimensions.

*Theorem.* The dot product of $u\times v$ and $w\times x$ equals
$(u\cdot w)(v\cdot x)-(u\cdot x)(v\cdot w)$.

*Proof.* In the product $\varepsilon_{ijk}\varepsilon_{ilm}$ summed
over $i$, a repeated pair gives zero. Otherwise the first permutation
fixes the missing index $i$. The second permutation can then use
$(l,m)=(j,k)$ with positive product or $(k,j)$ with negative product.
The contraction is therefore
$\delta_{jl}\delta_{km}-\delta_{jm}\delta_{kl}$.
Applying the four component selectors gives the two dot products with
opposite signs. The formal proof uses the expanded identity.

<details>
<summary>Lean 4 · double_permutation</summary>

~~~lean
theorem double_permutation (u v w x : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (w ⨯₃ x) =
      (u ⬝ᵥ w)*(v ⬝ᵥ x) - (u ⬝ᵥ x)*(v ⬝ᵥ w) := cross_dot_cross u v w x
~~~

</details>

*Corollary.* Squared area equals the product of squared side lengths
minus the square of their pairing. Choose $w=u$ and $x=v$, then use
symmetry of the dot product.

<details>
<summary>Lean 4 · area_square</summary>

~~~lean
theorem area_square (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u)*(v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
  rw [double_permutation, dotProduct_comm v u, sq]
~~~

</details>

*Example.* In a nested cross product only the two vectors of the
inner product survive as directions. Apply the same two-delta reduction
to the two permutation symbols. The free component lands on the
first inner vector in the positive term and the second in the negative.

<details>
<summary>Lean 4 · triple_cross</summary>

~~~lean
theorem triple_cross (u v w : Fin 3 → ℝ) :
    u ⨯₃ (v ⨯₃ w) = (u ⬝ᵥ w) • v - (v ⬝ᵥ u) • w :=
  cross_cross_eq_smul_sub_smul' u v w
~~~

</details>

*Exercise.* A vector $v$ is perpendicular to a unit axis $u$. What
happens after applying the operation $v\mapsto u\times v$ twice?

*Hint.* Use the same axis in the first two slots of the previous result.

*Solution.* The first coefficient becomes zero and the second one.
The result is $-v$, a half turn in the perpendicular plane.

<details>
<summary>Lean 4 · half_turn</summary>

~~~lean
theorem half_turn (u v : Fin 3 → ℝ) (h : u ⬝ᵥ v = 0) (hu : u ⬝ᵥ u = 1) :
    u ⨯₃ (u ⨯₃ v) = -v := by
  rw [triple_cross, h, hu, zero_smul, one_smul, zero_sub]
~~~

</details>

<a id="ch-9"></a>

## 9. Indexing the velocity gradient

*Scope.* In a fixed Cartesian plane consider the affine velocity field
$U(x,y)=(ax+by+p,cx+dy+q)$. Its gradient matrix places the output
index first and the differentiation index second. The derivative of
a component with respect to one coordinate is the ordinary derivative
with the other coordinate fixed.

*Lemma.* The diagonal entries of the velocity gradient are $a$ and $d$.
Hold $y$ fixed in the first component, then hold $x$ fixed in the
second. Differentiating each linear term returns its coefficient and
the held terms contribute zero.

<details>
<summary>Lean 4 · diagonal_rates</summary>

~~~lean
lemma diagonal_rates (a b c d p q x y : ℝ) :
    HasDerivAt (fun t => a*t+b*y+p) a x ∧
    HasDerivAt (fun t => c*x+d*t+q) d y := by
  constructor
  · simpa using (((hasDerivAt_id' x).const_mul a).add_const (b*y)).add_const p
  · simpa using (((hasDerivAt_id' y).const_mul d).const_add (c*x)).add_const q
~~~

</details>

*Theorem.* Divergence, the trace of this gradient, equals $a+d$.
The diagonal rates above identify both summands, so translations by
$(p,q)$ do not affect the result.

<details>
<summary>Lean 4 · affine_divergence</summary>

~~~lean
theorem affine_divergence (a b c d p q x y : ℝ) :
    deriv (fun t => a*t+b*y+p) x + deriv (fun t => c*x+d*t+q) y = a+d := by
  obtain ⟨h,k⟩ := diagonal_rates a b c d p q x y
  rw [h.deriv,k.deriv]
~~~

</details>

*Example.* The planar curl is the first-coordinate derivative of the
second component minus the second-coordinate derivative of the first.
The two slopes are $c$ and $b$, so the result is $c-b$.

<details>
<summary>Lean 4 · affine_curl</summary>

~~~lean
theorem affine_curl (a b c d p q x y : ℝ) :
    deriv (fun t => c*t+d*y+q) x - deriv (fun t => a*x+b*t+p) y = c-b := by
  obtain ⟨h,k⟩ := diagonal_rates c d a b q p x y
  rw [h.deriv,k.deriv]
~~~

</details>

*Exercise.* A rigid rotation has velocity $(-wy,wx)$. Determine its
divergence and curl. *Hint.* The diagonal coefficients are both zero.

*Solution.* The divergence is zero. The off-diagonal slopes are $w$
and $-w$, so the curl is $2w$. This explains the factor of two when
inferring angular velocity from a curl measurement.

<details>
<summary>Lean 4 · spin_reading</summary>

~~~lean
theorem spin_reading (w x y : ℝ) :
    deriv (fun _ : ℝ => -w*y) x + deriv (fun _ : ℝ => w*x) y = 0 ∧
    deriv (fun t => w*t) x - deriv (fun t => -w*t) y = 2*w := by
  constructor
  · simp
  · rw [((hasDerivAt_id' x).const_mul w).deriv, ((hasDerivAt_id' y).const_mul (-w)).deriv]
    ring
~~~

</details>

<a id="ch-10"></a>

## 10. From local changes to boundary flux

*Scope.* An oriented interval integral changes sign when its endpoints
are exchanged. For a rectangle $[0,L]\times[0,H]$ with positive side
lengths, flux is the integral of the outward normal component on each
edge. We prove the full edge identity for the affine field from chapter
9 and a separate one-dimensional result for differentiable fluxes.

*Theorem.* Along one coordinate direction the integral of an integrable
derivative equals the final reading minus the initial one.

*Proof.* This is the fundamental theorem of calculus applied to the flux
component on the interval between the two endpoints. Reversing the
endpoints negates both sides. The interval in the derivative hypothesis
includes both ends, whichever is larger.

<details>
<summary>Lean 4 · flux_slice</summary>

~~~lean
theorem flux_slice (f g : ℝ → ℝ) (a b : ℝ)
    (h : ∀ t ∈ Set.uIcc a b, HasDerivAt f (g t) t)
    (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, g t) = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt h hg
~~~

</details>

*Lemma.* Opposing vertical edges have flux difference $aL$ per unit
height. Opposing horizontal edges give $dH$ per unit width. Each
subtraction eliminates terms independent of the crossed coordinate.

<details>
<summary>Lean 4 · opposing_edges</summary>

~~~lean
lemma opposing_edges (a b c d p q L H x y : ℝ) :
    (a*L+b*y+p) - (a*0+b*y+p) = a*L ∧
    (c*x+d*H+q) - (c*x+d*0+q) = d*H := by
  constructor <;> ring
~~~

</details>

*Example.* Pair opposing edges before integration. Both integrands
are now constant. The result is $HaL+LdH=LH(a+d)$, the area times
the divergence. This is the planar flux theorem for our affine family.

<details>
<summary>Lean 4 · rectangle_flux</summary>

~~~lean
theorem rectangle_flux (a b c d p q L H : ℝ) :
    (∫ y in (0:ℝ)..H, (a*L+b*y+p) - (a*0+b*y+p)) +
    (∫ x in (0:ℝ)..L, (c*x+d*H+q) - (c*x+d*0+q)) = L*H*(a+d) := by
  simp_rw [(opposing_edges a b c d p q L H 0 _).1,
    (opposing_edges a b c d p q L H _ 0).2]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  ring
~~~

</details>

*Exercise.* Let the horizontal expansion rate be $3$ and the vertical
rate $-2$. A rectangular window has dimensions four by five. What is
the net outward flux? *Hint.* A negative rate represents inward motion
across the opposing pair.

*Solution.* The divergence is one. Multiplying by twenty gives a net
outward flux of twenty even with nonzero shear and drift.

<details>
<summary>Lean 4 · window</summary>

~~~lean
theorem window (b c p q : ℝ) :
    (∫ y in (0:ℝ)..5, (3*4+b*y+p) - (3*0+b*y+p)) +
    (∫ x in (0:ℝ)..4, (c*x+(-2)*5+q) - (c*x+(-2)*0+q)) = 20 := by
  rw [rectangle_flux]
  norm_num
~~~

</details>

<a id="ch-11"></a>

## 11. A moving frame on a line

*Scope.* Let the physical vector have scalar component $v(t)$ relative
to a moving basis with signed scale $s(t)$ in a fixed frame. Its fixed
component is $s(t)v(t)$. We work at a single instant with $s(t)$ nonzero.
A prime means the derivative at that instant. A connection accounts for
changes in the chosen basis.

*Lemma.* The fixed-component velocity is $s'v+sv'$. Differentiate
the product, allowing each of its factors to vary in turn.

<details>
<summary>Lean 4 · moving_rate</summary>

~~~lean
lemma moving_rate (s v : ℝ → ℝ) (t a b : ℝ) (hs : HasDerivAt s a t)
    (hv : HasDerivAt v b t) :
    HasDerivAt (fun z => s z*v z) (a*v t+s t*b) t := hs.fun_mul hv
~~~

</details>

*Theorem.* Dividing the fixed velocity by the current basis scale gives
the covariant rate $Dv=v'+\Gamma v$ with $\Gamma=s'/s$.

*Proof.* Substitute the previous derivative, divide the two terms by
$s$ and cancel $s$ in the second term. A vanishing basis scale would
invalidate this step.

<details>
<summary>Lean 4 · covariant_rate</summary>

~~~lean
theorem covariant_rate (s v : ℝ → ℝ) (t a b : ℝ) (hs : HasDerivAt s a t)
    (hv : HasDerivAt v b t) (h : s t ≠ 0) :
    deriv (fun z => s z*v z) t / s t = b + a/s t*v t := by
  rw [(moving_rate s v t a b hs hv).deriv]
  field_simp
  ring
~~~

</details>

*Example.* A frame has scale two at an instant when its scale is increasing
by three units per second and the displayed component is four. A displayed component rate of
negative six gives zero covariant rate. Substitution gives
$-6+(3/2)4=0$.

<details>
<summary>Lean 4 · stationary_example</summary>

~~~lean
theorem stationary_example : (-6:ℝ) + 3/2*4 = 0 := by norm_num
~~~

</details>

*Exercise.* The moving covector rate is $Dp=p'-\Gamma p$.
Check that the two covariant rates differentiate the scalar contraction
$p v$ correctly.

*Hint.* Multiply the correction terms by the unmodified other factor.

*Solution.* In $(Dp)v+p(Dv)$ the corrections are $-\Gamma pv$ and
$+\Gamma pv$. They cancel, leaving the ordinary product rule. The
opposite signs encode the different transformation laws of the two slots.

<details>
<summary>Lean 4 · pairing_rate</summary>

~~~lean
theorem pairing_rate (p v : ℝ → ℝ) (t a b Γ : ℝ) (hp : HasDerivAt p a t)
    (hv : HasDerivAt v b t) :
    deriv (fun z => p z*v z) t = (a-Γ*p t)*v t + p t*(b+Γ*v t) := by
  rw [(hp.fun_mul hv).deriv]
  ring
~~~

</details>

<a id="ch-12"></a>

## 12. Workshop on a rotating frame

*Scope.* At an instant a positively oriented orthonormal frame has basis
vectors $e_1,e_2$ and basis rates $\dot e_1=w e_2$,
$\dot e_2=-w e_1$. The dots refer to time derivatives in a fixed frame.
A vector has moving components $(x,y)$ and component rates $(u,v)$.
We calculate the two corrected components of velocity.

*Lemma.* The frame correction is $(-wy,wx)$ and is perpendicular to
the original vector.

*Proof.* The two basis-rate contributions are $xw e_2$ and $-yw e_1$.
Pairing their sum with the original vector gives two opposite terms.

<details>
<summary>Lean 4 · skew_correction</summary>

~~~lean
lemma skew_correction (x y w : ℝ) : x*(-w*y)+y*(w*x) = 0 := by ring
~~~

</details>

*Theorem.* Adding the frame correction preserves the computed rate
of squared length. Indeed, the uncorrected derivative is $2xu+2yv$
by differentiation of each square. Expanding the corrected expression
adds only twice the zero pairing from the lemma.

<details>
<summary>Lean 4 · length_rate</summary>

~~~lean
theorem length_rate (x y : ℝ → ℝ) (t u v w : ℝ)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    deriv (fun z => (x z)^2 + (y z)^2) t =
      2*x t*(u-w*y t) + 2*y t*(v+w*x t) := by
  have hs : HasDerivAt (fun z => (x z)^2+(y z)^2)
      (2*x t*u + 2*y t*v) t := by
    simpa [Pi.pow_apply] using (hx.pow 2).fun_add (hy.pow 2)
  rw [hs.deriv]
  ring
~~~

</details>

*Example.* An observer reports $(x,y)=(3,4)$ with zero component rates
in a frame rotating at $w=2$. The physical velocity components are
$(-8,6)$. Their squared length is one hundred, although the derivative
of the squared position length is zero.

<details>
<summary>Lean 4 · riding_frame</summary>

~~~lean
theorem riding_frame :
    ((0-2*4 : ℝ), (0+2*3 : ℝ)) = (-8,6) ∧
    (-8:ℝ)^2+6^2 = 100 ∧ (2*3*(-8) : ℝ)+2*4*6 = 0 := by norm_num
~~~

</details>

*Exercise.* Determine which displayed component rates describe a vector
fixed in space.

*Hint.* Set both corrected components to zero.

*Solution.* The equations $u-wy=0$ and $v+wx=0$ give $u=wy$ and
$v=-wx$. Conversely those rates cancel the correction component by
component. The instrument sees the negative of the frame motion.

<details>
<summary>Lean 4 · inertial_rest</summary>

~~~lean
theorem inertial_rest (x y u v w : ℝ) :
    (u-w*y = 0 ∧ v+w*x = 0) ↔ (u = w*y ∧ v = -w*x) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

~~~

</details>
