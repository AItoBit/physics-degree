import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LinearAlgebraI.LinearAlgebra

/-!
# 01. What a row operation preserves

Two sensors measure different combinations of the same unknown signals. Write an equation for each reading. A solution is one choice of the unknowns that satisfies every equation at once. Solving the equations means finding the entire set of such choices.

A row records the coefficients followed by the observed value. Its residual is the left side minus the observed value. We can replace a row by itself plus a multiple of another row, including the observed value in the operation. The residuals change by the very same rule. This gives a short test for whether information survived the replacement.

**Scope.** All scalars in this book are real. Row operations here are exact. Arithmetic with rounded sensor data needs a separate error analysis.
-/

/-!
**Lemma.** Two residuals r and s vanish together exactly when r and s + kr vanish together, for any multiplier k.

**Proof.** If both original residuals vanish, the replacement is zero plus a multiple of zero. Conversely the retained equation still forces r to be zero. Substitution reduces the new equation to s = 0.
-/
lemma rowReplacement (r s k : ℝ) :
    (r = 0 ∧ s = 0) ↔ (r = 0 ∧ s + k * r = 0) := by
  constructor
  · rintro ⟨hr, hs⟩
    exact ⟨hr, by rw [hr, hs]; ring⟩
  · rintro ⟨hr, hs⟩
    exact ⟨hr, by simpa [hr] using hs⟩

/-!
**Theorem.** The equations x + ay = u and bx + cy = v are equivalent to x + ay = u and (c − ba)y = v − bu.

**Proof.** Subtract b times the first equation from the second. The terms in x cancel and the two terms in y combine to give the displayed coefficient. Adding back b times the retained equation reverses the calculation. The coefficient of y may be zero.
-/
theorem eliminate (x y a b c u v : ℝ) :
    (x + a*y = u ∧ b*x + c*y = v) ↔
    (x + a*y = u ∧ (c - b*a)*y = v - b*u) := by
  constructor
  · rintro ⟨h, g⟩
    exact ⟨h, by linear_combination g - b * h⟩
  · rintro ⟨h, g⟩
    exact ⟨h, by linear_combination g + b * h⟩

/-!
**Workshop.** A detector reports x + 2y = 11 and 3x − y = 5. Recover both signals and verify that your pair is the only answer.

**Hint.** Subtract three copies of the first reading from the second.

**Solution.** The difference gives −7y = −28, hence y = 4. The first reading now gives x = 3. These values yield 3 + 8 = 11 and 9 − 4 = 5. Elimination forced each coordinate and substitution confirms both equations.
-/
theorem detectorPair (x y : ℝ) :
    (x + 2*y = 11 ∧ 3*x - y = 5) ↔ (x = 3 ∧ y = 4) := by
  constructor
  · rintro ⟨h, g⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-!
# 02. A missing pivot

A pivot is a nonzero coefficient used to solve for one variable. In a triangular system we solve the last equation first, then work up by substitution. If the last row becomes 0 = w, its meaning depends entirely on w. It either rules out every candidate or adds no constraint.

A variable that can be chosen arbitrarily is called free. A parametrization should show both that each parameter gives a solution and that every solution occurs in the list. In Lean the symbol ↔ makes both obligations visible.

**Scope.** The classification below covers a normalized pair of equations. The argument uses the first row’s unit coefficient, so it does not divide by a possibly vanishing pivot.
-/

/-!
**Theorem.** When the second row has coefficients b and ba, the system is equivalent to the single formula x = u − ay together with the compatibility test v = bu.

**Proof.** Apply elimination. The coefficient ba − ba is zero, leaving 0 = v − bu. This says exactly v = bu. Moving ay across the first equation expresses x in terms of y. Reverse these steps to recover the system.
-/
theorem compatibility (x y a b u v : ℝ) :
    (x + a*y = u ∧ b*x + b*a*y = v) ↔
    (x = u - a*y ∧ v = b*u) := by
  rw [eliminate, sub_self, zero_mul]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

/-!
**Example.** There are no real x and y with x − 2y = 1 and 4x − 8y = 5.

**Proof.** Four copies of the first equation have the same left side as the second and right side four. Their difference would require four to equal five.
-/
theorem incompatible :
    ¬ ∃ x y : ℝ, x - 2*y = 1 ∧ 4*x - 8*y = 5 := by
  rintro ⟨x, y, h, g⟩
  linarith

/-!
**Exercise.** Describe every triple satisfying x + y + z = 4 and y − z = 2 with one free parameter.

**Hint.** Keep z unchanged and solve backwards.

**Solution.** Write z = t. Then y = 2 + t and x = 2 − 2t. For any t the three entries sum to four and the last two differ by two. Conversely, choosing t equal to the last coordinate of any solution gives exactly these formulas.
-/
theorem freeLine (x y z : ℝ) :
    (x + y + z = 4 ∧ y - z = 2) ↔
    ∃ t : ℝ, x = 2 - 2*t ∧ y = 2 + t ∧ z = t := by
  constructor
  · rintro ⟨h, g⟩
    exact ⟨z, by linarith, by linarith, rfl⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    constructor <;> ring

/-!
# 03. From arrows to subspaces

A real vector space has an addition operation making an abelian group and a scalar action by real numbers. Scaling by one leaves a vector unchanged. Successive scalings multiply, and scaling distributes over both vector sums and scalar sums. A linear combination is a finite sum of scaled vectors. Lean writes a • u for scaling u by a.

A subspace contains zero and is closed under addition and scaling. These two closure rules let us check any finite construction one step at a time. For example, the plane x + 2y − z = 0 contains zero. Its defining expression is linear, so a combination of two solutions again evaluates to zero.

**Scope.** The general results use an arbitrary real vector space V. Lean packages its additive and scalar laws as AddCommGroup and Module. A Submodule over the reals is a subspace.
-/

/-!
**Lemma.** In any real vector space the sum of a • u and b • u equals (a + b) • u.

**Proof.** Distribute the sum of scalars acting on u, then read that equality in the reverse direction.
-/
lemma combineScales {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : ℝ) (u : V) : a • u + b • u = (a + b) • u :=
  (add_smul a b u).symm

/-!
**Theorem.** Given two vectors in a subspace, every combination a • u + b • v belongs to that subspace.

**Proof.** Closure under scaling first gives membership for each term separately. Closure under addition gives membership for their sum. There is no restriction on the signs of a and b.
-/
theorem subspaceCombination {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (a b : ℝ) :
    a • u + b • v ∈ S :=
  S.add_mem (S.smul_mem a hu) (S.smul_mem b hv)

/-!
**Workshop.** Replace the plane equation by x + 2y − z = 1. For two points on this new plane, decide exactly when their weighted sum is also on the plane.

**Hint.** Evaluate the defining expression on the new coordinates before choosing weights.

**Solution.** The expression distributes over the weighted sum. Each point contributes its own weight times one, giving a + b. The sum lies on the plane exactly when a + b = 1. This also explains why a midpoint works while adding two points fails.
-/
theorem affinePlane (x y z u v w a b : ℝ)
    (h : x + 2*y - z = 1) (g : u + 2*v - w = 1) :
    ((a*x + b*u) + 2*(a*y + b*v) - (a*z + b*w) = 1) ↔ a+b = 1 := by
  have e : (a*x + b*u) + 2*(a*y + b*v) - (a*z + b*w) = a+b := by
    linear_combination a*h + b*g
  rw [e]

/-!
# 04. Coordinates and independence

The span of a list consists of all its linear combinations. The list is independent when the only way to combine it to obtain zero uses all zero coefficients. A basis is an independent spanning list. In such a list the coefficients of a vector are its coordinates. Order matters because each position refers to a particular vector.

Consider the two arrows (1,1) and (1,−1). In these directions the coefficients s and t produce the point (s + t, s − t). Finding a basis amounts to asking whether one can reverse this construction uniquely.

**Scope.** The coordinate formulas use the real plane. They prove existence and uniqueness directly, including the zero vector.
-/

/-!
**Lemma.** The arrows (1,1) and (1,−1) are independent.

**Proof.** A combination giving zero satisfies s + t = 0 and s − t = 0. Adding the equations forces s = 0. Subtracting forces t = 0.
-/
lemma diagonalIndependent (s t : ℝ) (h : s + t = 0) (g : s - t = 0) :
    s = 0 ∧ t = 0 := by
  constructor <;> linarith

/-!
**Theorem.** Every (x,y) has unique diagonal coordinates. They are s = (x + y)/2 and t = (x − y)/2.

**Proof.** Add x = s + t to y = s − t to isolate twice s. Take their difference to isolate twice t. Conversely, the sum of the two proposed halves is x and their difference is y, so both coordinates always exist.
-/
theorem diagonalCoordinates (x y s t : ℝ) :
    (s + t = x ∧ s - t = y) ↔
    (s = (x+y)/2 ∧ t = (x-y)/2) := by
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

/-!
**Exercise.** For which points can we use just the first arrow? Prove that a representation with t = 0 exists precisely on the line y = x.

**Hint.** Compare the two coordinates produced by s copies of the first arrow.

**Solution.** Setting t to zero gives (s,s), which forces equal coordinates. If y equals x, choose s equal to x. Both required equations then hold.
-/
theorem firstAxis (x y : ℝ) :
    (∃ s : ℝ, s + 0 = x ∧ s - 0 = y) ↔ y = x := by
  constructor
  · rintro ⟨s, h, g⟩
    linarith
  · intro h
    exact ⟨x, by ring, by linarith⟩

/-!
# 05. Linear maps and their fibres

A linear map F preserves sums and scalar multiples. It therefore sends zero to zero, since adding F(0) to itself leaves it unchanged. Its kernel consists of inputs sent to zero. Its image, also called its range, consists of outputs reached by at least one input. Both are subspaces by the linearity rules.

The fibre over a reading y is the set of all x satisfying F(x) = y. Once we have one solution p, subtract it from a general candidate. The output of the difference tests whether both generate the same reading.

**Scope.** V and W can have different dimensions. The expression V →ₗ[ℝ] W denotes a linear map with the indicated domain, scalar field and codomain.
-/

/-!
**Lemma.** A linear map sends a combination of two vectors to the same combination of their images.

**Proof.** Move F through the addition, then move each scalar outside F. These are exactly the two defining preservation laws.
-/
lemma imageCombination {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (F : V →ₗ[ℝ] W)
    (x y : V) (a b : ℝ) : F (a • x + b • y) = a • F x + b • F y := by
  rw [map_add, F.map_smul, F.map_smul]

/-!
**Theorem.** Two vectors have the same output if and only if their difference is in the kernel.

**Proof.** Apply F to the difference. Linearity gives F(x) − F(p). The result is zero exactly when the two outputs coincide. Hence every nonempty fibre is a translate of the kernel.
-/
theorem sameReading {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (F : V →ₗ[ℝ] W) (x p : V) :
    F x = F p ↔ x - p ∈ LinearMap.ker F := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-!
**Workshop.** An instrument reports only x + 3y. Starting with one input (x,y), list every input (u,v) having that reading.

**Hint.** Use the change in the second coordinate as the parameter.

**Solution.** Put t = v − y. Keeping the reading fixed requires u − x = −3t, so the full family is (x − 3t, y + t). Substitution cancels the changes for every t. Its direction (−3,1) spans the kernel.
-/
theorem blindDirection (x y u v : ℝ) :
    u + 3*v = x + 3*y ↔ ∃ t : ℝ, u = x - 3*t ∧ v = y + t := by
  constructor
  · intro h
    exact ⟨v-y, by linarith, by ring⟩
  · rintro ⟨t, rfl, rfl⟩
    ring

/-!
# 06. Counting visible directions

The dimension of a finite dimensional vector space is the number of vectors in a basis. Rank measures the dimension of a map’s image. Nullity measures the dimension of its kernel. To relate them, take a kernel basis and extend it to a basis of the domain. Only the added vectors can contribute to the image.

Their images span because the kernel terms disappear on applying the map. Their images are independent because any vanishing combination would put a combination of added vectors in the kernel, contradicting independence of the extended basis unless every coefficient was zero. Thus rank plus nullity equals the dimension of the domain.

**Scope.** This chapter uses finite dimensional rank and nullity over the reals. The Lean proofs invoke the general rank and nullity theorem from Mathlib and apply it to the stated dimension constraints.
-/

/-!
**Theorem.** If a map out of an n-dimensional space has kernel dimension k, its image has dimension n − k.

**Proof.** Count the added basis vectors in the argument above. Their number plus k is n. Since both counts are nonnegative integers, subtraction of k from n is exact.
-/
theorem visibleDimension {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V]
    (F : V →ₗ[ℝ] W) (n k : ℕ) (hn : Module.finrank ℝ V = n)
    (hk : Module.finrank ℝ (LinearMap.ker F) = k) :
    Module.finrank ℝ (LinearMap.range F) = n - k := by
  have h := F.finrank_range_add_finrank_ker
  rw [hn, hk] at h
  omega

/-!
**Theorem.** Two linear maps on the same finite dimensional domain have equal image dimensions exactly when they have equal kernel dimensions.

**Proof.** Write the rank and nullity equation for each map. Both totals equal the same dimension. Equal first terms force equal second terms by cancellation, and cancellation works in the other direction as well.
-/
theorem compareRanks {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V]
    (F G : V →ₗ[ℝ] W) :
    Module.finrank ℝ (LinearMap.range F) = Module.finrank ℝ (LinearMap.range G) ↔
    Module.finrank ℝ (LinearMap.ker F) = Module.finrank ℝ (LinearMap.ker G) := by
  have h := F.finrank_range_add_finrank_ker
  have g := G.finrank_range_add_finrank_ker
  omega

/-!
**Exercise.** A map takes five input coordinates to an output space. Its range has dimension three. How many independent changes can go undetected?

**Hint.** Undetected changes are exactly the vectors in the kernel.

**Solution.** Let the nullity be k. The dimension balance is 3 + k = 5, giving k = 2. The kernel contains infinitely many vectors but needs just two basis directions.
-/
theorem invisibleCount {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V]
    (F : V →ₗ[ℝ] W) (hn : Module.finrank ℝ V = 5)
    (hr : Module.finrank ℝ (LinearMap.range F) = 3) :
    Module.finrank ℝ (LinearMap.ker F) = 2 := by
  have h := F.finrank_range_add_finrank_ker
  rw [hn, hr] at h
  omega

/-!
# 07. Composing matrix actions

For a two by two matrix with rows (a,b) and (c,d), multiplying a column (x,y) gives (ax + by, cx + dy). The columns (a,c) and (b,d) are the outputs on the two coordinate arrows. Linearity then determines the output on every input.

If a second matrix acts first, each of its columns becomes an input to the first matrix. This explains the rule for matrix multiplication. Its order records the path of a signal through successive devices, starting on the right.

**Scope.** We work with real two by two matrices written entry by entry. In the proofs a pair of scalar equalities expresses equality of the two output coordinates.
-/

/-!
**Lemma.** A linear action with rows (a,b) and (c,d) fixes every vector exactly when a and d are one and b and c are zero.

**Proof.** Test the action on (1,0) and (0,1). Their required outputs determine all four entries. Conversely substituting these entries into the formula returns (x,y) for any column.
-/
lemma identityTest (a b c d : ℝ) :
    (∀ x y : ℝ, a*x+b*y = x ∧ c*x+d*y = y) ↔
    a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
  constructor
  · intro h
    have p := h 1 0
    have q := h 0 1
    simp only [mul_one, mul_zero, zero_add, add_zero] at p q
    exact ⟨p.1, q.1, p.2, q.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ x y
    constructor <;> ring

/-!
**Theorem.** Follow the action with rows (e,f) and (g,h) by the one with rows (a,b) and (c,d). The product has rows (ae + bg, af + bh) and (ce + dg, cf + dh).

**Proof.** Write the intermediate coordinates as ex + fy and gx + hy. Multiply these by a and b and add. Collecting the coefficients of x and y gives the first row. Repeating with c and d gives the second.
-/
theorem composition (a b c d e f g h x y : ℝ) :
    a*(e*x+f*y) + b*(g*x+h*y) = (a*e+b*g)*x + (a*f+b*h)*y ∧
    c*(e*x+f*y) + d*(g*x+h*y) = (c*e+d*g)*x + (c*f+d*h)*y := by
  constructor <;> ring

/-!
**Workshop.** One operation doubles the first coordinate. A second adds the second coordinate to the first. On which inputs do the two orders agree?

**Hint.** Compare 2x + y with 2(x + y).

**Solution.** The second coordinate always stays fixed. The first outputs differ by y, so the actions agree on the horizontal axis and nowhere else. For instance (0,1) separates the two orders.
-/
theorem orderMatters (x y : ℝ) : 2*x + y = 2*(x+y) ↔ y = 0 := by
  constructor <;> intro h <;> linarith

/-!
# 08. Determinants and area

The determinant of a matrix with rows (a,b) and (c,d) is the scalar ad − bc. It is the signed area of the parallelogram formed by its columns. Reversing the columns exchanges the signs of the two products. A zero determinant means the columns cannot provide two independent directions.

For a geometric interpretation, the signed area of arrows (x,y) and (u,v) is xv − yu. If the same matrix acts on both arrows, one factor controls the change in every such signed area.

**Scope.** This is a two dimensional derivation of determinant identities. Negative area records orientation. The ordinary geometric area is its absolute value.
-/

/-!
**Lemma.** Adding k times the first column to the second leaves the determinant unchanged.

**Proof.** The first product changes from ad to a(d + kc), gaining kac. The other changes from bc to (b + ka)c and also gains kac. Subtracting cancels these equal additions.
-/
lemma columnShear (a b c d k : ℝ) :
    a*(d+k*c) - (b+k*a)*c = a*d-b*c := by
  ring

/-!
**Theorem.** Applying a matrix to both arrows multiplies their signed area by the determinant of the matrix.

**Proof.** Expand the product of the first transformed horizontal coordinate and the second transformed vertical coordinate. Subtract the product in the other order. Terms in xu and yv cancel. The remaining coefficients of xv and yu are ad − bc and its negative. This also proves the product rule for two determinants, by viewing the arrows as the columns of a second matrix.
-/
theorem areaFactor (a b c d x y u v : ℝ) :
    (a*x+b*y)*(c*u+d*v) - (c*x+d*y)*(a*u+b*v) =
      (a*d-b*c)*(x*v-y*u) := by
  ring

/-!
**Exercise.** Apply the matrix with rows (2,1) and (1,−1) to the arrows (1,2) and (3,1). Find the new signed area.

**Hint.** Compute the two determinants separately before multiplying them.

**Solution.** The matrix determinant is −3. The original area is 1 − 6 = −5. The product is 15. As a check the transformed arrows are (4,−1) and (7,2), with signed area 8 + 7.
-/
theorem areaExample :
    ((2:ℝ)*1 + 1*2)*(1*3 - 1*1) - (1*1 - 1*2)*(2*3 + 1*1) = 15 := by
  norm_num

/-!
# 09. Inverting a measurement

A matrix has an inverse if we can reconstruct every input uniquely from its output. Suppose a pair of sensors reads u = ax + by and v = cx + dy. Eliminate y without selecting either coefficient as a pivot by multiplying the equations by d and b before subtracting.

This strategy also eliminates x by a second pair of multipliers. In both calculations the same coefficient appears, explaining why the determinant is the decisive number. Denote it by D = ad − bc.

**Scope.** Every displayed quotient used for reconstruction requires D to be nonzero. The elimination identities themselves hold even when D vanishes.
-/

/-!
**Lemma.** For an actual reading, du − bv equals Dx and av − cu equals Dy.

**Proof.** Substitute the reading formulas. In the first expression dby cancels bdy. In the second acx cancels cax. Factor the remaining terms in x and y respectively.
-/
lemma adjugateStep (a b c d x y u v : ℝ)
    (hu : a*x+b*y = u) (hv : c*x+d*y = v) :
    d*u-b*v = (a*d-b*c)*x ∧ a*v-c*u = (a*d-b*c)*y := by
  rw [← hu, ← hv]
  constructor <;> ring

/-!
**Theorem.** For D nonzero, the system is equivalent to x = (du − bv)/D and y = (av − cu)/D.

**Proof.** Apply the preceding identities to any solution and divide by D. Conversely, substitute the proposed coordinates in the first row. Its numerator becomes Du because the terms in v cancel. The second row has numerator Dv because the terms in u cancel. Thus the formulas solve both equations for every reading.
-/
theorem inverseRecovery (a b c d x y u v : ℝ) (h : a*d-b*c ≠ 0) :
    (a*x+b*y = u ∧ c*x+d*y = v) ↔
    (x = (d*u-b*v)/(a*d-b*c) ∧ y = (a*v-c*u)/(a*d-b*c)) := by
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨hp, hq⟩ := adjugateStep a b c d x y u v hu hv
    constructor
    · rw [eq_div_iff h, mul_comm x, hp]
    · rw [eq_div_iff h, mul_comm y, hq]
  · rintro ⟨rfl, rfl⟩
    constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

/-!
**Workshop.** The first row is (a,b) with b nonzero and the determinant is zero. Construct a nonzero change of input invisible to both sensors.

**Hint.** Exchange the entries of the first row and change one sign.

**Solution.** Take (b,−a). Its first component makes it nonzero. The first output is ab − ba = 0. The second is cb − da, the negative determinant, so it too is zero.
-/
theorem invisibleVector (a b c d : ℝ) (hb : b ≠ 0) (h : a*d-b*c = 0) :
    (b, -a) ≠ ((0:ℝ), (0:ℝ)) ∧ a*b+b*(-a) = 0 ∧ c*b+d*(-a) = 0 := by
  refine ⟨fun p => hb (congrArg Prod.fst p), by ring, ?_⟩
  linear_combination (-1)*h

/-!
# 10. Orthogonality and length

The dot product of two vectors (x,y) and (u,v) is xu + yv. The squared length of (x,y) is its dot product with itself, x² + y². Vectors with zero dot product are orthogonal. For nonzero arrows this is a right angle.

The sum of the squared dot product and the squared signed area turns out to depend only on the lengths. This will control how large one projection can be. Squared lengths are convenient because every term is polynomial and no choice of square root is needed.

**Scope.** We use the ordinary Euclidean dot product in real coordinates. The identities and the inequality also allow zero vectors.
-/

/-!
**Lemma.** For orthogonal arrows the squared length of their sum equals the sum of their squared lengths.

**Proof.** Expand the two squares of the component sums. The cross terms are twice the dot product, which vanishes by orthogonality.
-/
lemma pythagoras (x y u v : ℝ) (h : x*u+y*v = 0) :
    (x+u)^2 + (y+v)^2 = (x^2+y^2) + (u^2+v^2) := by
  linear_combination 2*h

/-!
**Theorem.** The square of the dot product is at most the product of squared lengths.

**Proof.** Subtract the squared dot product from the product of the squared lengths. The terms x²u² and y²v² cancel. The result x²v² − 2xyuv + y²u² equals (xv − yu)² and is nonnegative. This gives the planar Cauchy–Schwarz inequality.
-/
theorem planarCauchy (x y u v : ℝ) :
    (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  nlinarith only [sq_nonneg (x*v-y*u)]

/-!
**Exercise.** Isolate the equality case. Which pair of arrows attains the bound?

**Hint.** A real square vanishes exactly when its base does.

**Solution.** The gap is the squared area. It is zero exactly when xv − yu is zero. Hence equality occurs for collinear arrows, including the case where one arrow is zero.
-/
theorem cauchyEquality (x y u v : ℝ) :
    ((x*u+y*v)^2 = (x^2+y^2)*(u^2+v^2)) ↔ x*v-y*u = 0 := by
  have e : (x^2+y^2)*(u^2+v^2) - (x*u+y*v)^2 = (x*v-y*u)^2 := by ring
  constructor
  · intro h
    have z : (x*v-y*u)^2 = 0 := by rw [← e, h, sub_self]
    exact sq_eq_zero_iff.mp z
  · intro h
    rw [h] at e
    linarith

/-!
# 11. Fitting a line by projection

A model predicts a vector (ta,tb) from one parameter t. A measurement (x,y) need not lie on this line. Least squares chooses the parameter minimizing the sum of the squared discrepancies in the two channels. A residual is now the measured vector minus the predicted one.

For a candidate p, the residual has dot product a(x − pa) + b(y − pb) with the line direction. Making this zero separates a discrepancy we cannot remove from one we can still change by moving along the line.

**Scope.** The metric gives both channels equal weight in chosen units. The direction must be nonzero for unique recovery of the parameter.
-/

/-!
**Lemma.** If a² + b² is nonzero, the coefficient p = (ax + by)/(a² + b²) makes the residual orthogonal to the line.

**Proof.** Expand the dot product into ax + by − p(a² + b²). The denominator is nonzero, so multiplying the proposed coefficient by it recovers the numerator. The two terms cancel.
-/
lemma normalEquation (x y a b p : ℝ) (h : a^2+b^2 ≠ 0)
    (hp : p = (a*x+b*y)/(a^2+b^2)) :
    a*(x-p*a) + b*(y-p*b) = 0 := by
  rw [eq_div_iff h] at hp
  linear_combination (-1)*hp

/-!
**Theorem.** At any orthogonal fit p, moving to t increases squared error by exactly (a² + b²)(t − p)².

**Proof.** The residual at t is the residual at p minus (t − p) copies of the direction. The two terms are orthogonal. When their squared length is expanded the mixed term vanishes. The remaining increment is nonnegative, and it is strictly positive away from p for a nonzero direction.
-/
theorem fitPenalty (x y a b p t : ℝ) (h : a*(x-p*a)+b*(y-p*b) = 0) :
    (x-t*a)^2 + (y-t*b)^2 =
    (x-p*a)^2 + (y-p*b)^2 + (a^2+b^2)*(t-p)^2 := by
  linear_combination 2*(p-t)*h

/-!
**Workshop.** Fit (4,3) by (t,2t). Prove that no fit has squared error below five and find the unique equality case.

**Hint.** Divide the dot product ten by the squared direction length five.

**Solution.** The projection coefficient is two. Its residual (2,−1) has squared length five. Expanding the error at an arbitrary t gives 5 + 5(t − 2)². This is at least five with equality precisely at two.
-/
theorem bestFit (t : ℝ) :
    5 ≤ (4-t)^2 + (3-2*t)^2 ∧
    ((4-t)^2 + (3-2*t)^2 = 5 ↔ t = 2) := by
  have e : (4-t)^2 + (3-2*t)^2 = 5 + 5*(t-2)^2 := by ring
  rw [e]
  constructor
  · nlinarith [sq_nonneg (t-2)]
  · constructor
    · intro h
      have z : (t-2)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
    · rintro rfl
      norm_num

/-!
# 12. Finding eigenvalues

A nonzero vector is an eigenvector of an action when its image is a scalar multiple of itself. That scalar is the eigenvalue. The exclusion of zero matters because zero satisfies the scaling equation for every possible scalar.

For a two by two matrix A and a proposed eigenvalue t, subtract t from both diagonal entries. An eigenvector is now a nonzero solution of a homogeneous system. The determinant of this shifted matrix, (a − t)(d − t) − bc, is a polynomial in t. Its zeros are the candidates we must investigate.

**Scope.** We seek real eigenvalues only. A real matrix can have none. The determinant test here supplies a necessary condition, and the example and exercise verify their candidates by substitution.
-/

/-!
**Theorem.** If a nonzero pair (x,y) satisfies the eigenvector equations at t, the shifted determinant is zero.

**Proof.** Multiply the first shifted equation by d − t and subtract b times the second. The result is the shifted determinant times x, equal to zero. Eliminating x instead gives that determinant times y, also zero. At least one coordinate is nonzero, so cancellation forces the determinant to vanish.
-/
theorem eigenCondition (a b c d x y t : ℝ) (hne : x ≠ 0 ∨ y ≠ 0)
    (hx : a*x+b*y = t*x) (hy : c*x+d*y = t*y) :
    (a-t)*(d-t)-b*c = 0 := by
  rcases hne with h | h
  · have p : ((a-t)*(d-t)-b*c)*x = 0 := by
      linear_combination (d-t)*hx - b*hy
    exact (mul_eq_zero.mp p).resolve_right h
  · have p : ((a-t)*(d-t)-b*c)*y = 0 := by
      linear_combination (a-t)*hy - c*hx
    exact (mul_eq_zero.mp p).resolve_right h

/-!
**Example.** A symmetric mixer sends (x,y) to (2x + y, x + 2y). Its two diagonal basis directions have eigenvalues three and one respectively.

**Proof.** The input (1,1) produces (3,3). The input (1,−1) produces (1,−1). Both inputs have first coordinate one, so neither can be zero. The two directions already form the basis constructed earlier.
-/
theorem mixerAxes :
    ((2:ℝ)*1+1 = 3*1 ∧ (1:ℝ)+2*1 = 3*1) ∧
    ((2:ℝ)*1+(-1) = 1*1 ∧ (1:ℝ)+2*(-1) = 1*(-1)) := by
  norm_num

/-!
**Exercise.** Can this mixer have a real eigenvalue other than one and three?

**Hint.** Factor (2 − t)² − 1 as a difference of squares.

**Solution.** The determinant condition becomes (t − 1)(t − 3) = 0. A product of real numbers vanishes only when a factor vanishes. Thus the two directions already found account for every possible eigenvalue.
-/
theorem mixerSpectrum (x y t : ℝ) (hne : x ≠ 0 ∨ y ≠ 0)
    (hx : 2*x+y = t*x) (hy : x+2*y = t*y) :
    t = 1 ∨ t = 3 := by
  have p := eigenCondition 2 1 1 2 x y t hne
    (by simpa using hx) (by simpa using hy)
  have e : (t-1)*(t-3) = 0 := by linarith
  rcases mul_eq_zero.mp e with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-!
# 13. Similarity and changing frames

An invertible linear map P converts coordinates from one description to another. Suppose F describes an operation in the first frame and G describes the same operation in the second. Applying G after the change of coordinates must agree with changing coordinates after F. This relation is written GP = PF.

For square matrices the relation means G = P F P⁻¹. Such matrices are called similar. A change of description can alter individual entries dramatically, so we want features that survive it. The Lean type V ≃ₗ[ℝ] W records an invertible linear map and its inverse.

**Scope.** The transport argument is independent of dimension. The workshop computes a specific two dimensional change of coordinates.
-/

/-!
**Lemma.** If GP = PF, applying G twice after P gives the same result as applying P after two applications of F.

**Proof.** Use the relation at the original vector x to replace G(Px) by P(Fx). Apply the same relation at Fx to replace the remaining G(P(Fx)) by P(F(Fx)).
-/
lemma transportTwice {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (F : V →ₗ[ℝ] V) (G : W →ₗ[ℝ] W) (P : V ≃ₗ[ℝ] W)
    (h : ∀ u, G (P u) = P (F u)) (x : V) :
    G (G (P x)) = P (F (F x)) := by
  rw [h x, h (F x)]

/-!
**Theorem.** The change of coordinates P carries each eigenvector of F to a nonzero eigenvector of G with the same eigenvalue.

**Proof.** If Px were zero, it would equal P applied to zero. Injectivity of P would force x to be zero, contrary to the hypothesis. Next use GP = PF. Since F scales x by t and P preserves scaling, G scales Px by that same t.
-/
theorem transportEigen {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (F : V →ₗ[ℝ] V) (G : W →ₗ[ℝ] W) (P : V ≃ₗ[ℝ] W)
    (h : ∀ u, G (P u) = P (F u)) (x : V) (t : ℝ)
    (hx : x ≠ 0) (he : F x = t • x) :
    P x ≠ 0 ∧ G (P x) = t • P x := by
  constructor
  · intro hp
    exact hx (P.injective (hp.trans (map_zero P).symm))
  · rw [h x, he, map_smul]

/-!
**Workshop.** Convert a pair (s,t) of diagonal coordinates into the ordinary pair (s + t, s − t). Apply the symmetric mixer in ordinary coordinates. Identify the equivalent operation on (s,t).

**Hint.** Look for the sum and difference of a new pair of coefficients.

**Solution.** The first output is 2(s + t) + (s − t) = 3s + t. The second is (s + t) + 2(s − t) = 3s − t. These are the ordinary coordinates for the new pair (3s,t). In this frame one coordinate triples and the other stays fixed.
-/
theorem diagonalFrame (s t : ℝ) :
    2*(s+t)+(s-t) = 3*s+t ∧ (s+t)+2*(s-t) = 3*s-t := by
  constructor <;> ring

/-!
# 14. Predicting the thousandth step

Diagonalization means choosing a basis of eigenvectors. It turns repeated applications of a map into separate multiplications of the coordinates. We can predict a long run without multiplying the original matrix over and over.

Let x and y now be sequences indexed by natural numbers, with index zero denoting the initial state. At each step the mixer replaces (x,y) by (2x + y, x + 2y). The sum of the channels triples while their difference stays fixed. Tracking those two quantities gives a closed formula at any index.

**Scope.** The recurrence holds at every natural index and uses fixed real coefficients. The model has no saturation limit or rounding step.
-/

/-!
**Lemma.** The sum and difference of one output pair are three times the original sum and the unchanged original difference.

**Proof.** Addition gives three copies of x and three of y. Subtraction cancels one copy of each, leaving x − y. The formulas hold even if either channel vanishes.
-/
lemma mixerStep (x y : ℝ) :
    (2*x+y)+(x+2*y) = 3*(x+y) ∧ (2*x+y)-(x+2*y) = x-y := by
  constructor <;> ring

/-!
**Theorem.** At step n the sum equals 3ⁿ times the initial sum and the difference equals the initial difference.

**Proof.** At step zero the multiplier is one. Assume both formulas hold at step n. Applying the preceding lemma multiplies the sum by another three and leaves the difference unchanged. Combining the powers gives 3 raised to n + 1. Induction proves both formulas for every step.
-/
theorem mixerRun (x y : ℕ → ℝ)
    (hx : ∀ n, x (n+1) = 2*x n + y n)
    (hy : ∀ n, y (n+1) = x n + 2*y n) (n : ℕ) :
    x n + y n = 3^n*(x 0 + y 0) ∧ x n - y n = x 0 - y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hs, hd⟩ := mixerStep (x n) (y n)
    rw [hx n, hy n, hs, hd, ih.1, ih.2, pow_succ]
    exact ⟨by ring, rfl⟩

/-!
**Workshop.** Launch the mixer from (1,0). Give both channels at an arbitrary index n, including n = 1000, without expanding a huge integer.

**Hint.** Recover each coordinate from its sum and difference.

**Solution.** Both initial quantities are one. At step n we therefore know the sum 3ⁿ and the difference one. Adding these gives twice the first channel and subtracting gives twice the second. The answer is ((3ⁿ + 1)/2, (3ⁿ − 1)/2). Substituting 1000 for n is already an exact answer.
-/
theorem pulseResponse (x y : ℕ → ℝ)
    (hx : ∀ n, x (n+1) = 2*x n + y n)
    (hy : ∀ n, y (n+1) = x n + 2*y n)
    (h0 : x 0 = 1) (g0 : y 0 = 0) (n : ℕ) :
    x n = (3^n+1)/2 ∧ y n = (3^n-1)/2 := by
  obtain ⟨h, g⟩ := mixerRun x y hx hy n
  rw [h0, g0] at h g
  constructor <;> linarith

/-!
# 15. When one eigenline is all we have

Consider the shear (x,y) ↦ (x + y,y). Its matrix has both diagonal entries equal to one. The shifted determinant is (1 − t)², so the only possible eigenvalue is one. A repeated root does not guarantee enough independent eigenvectors to make a diagonal frame.

Repeated application is still tractable. A step adds a fixed vertical reading to the horizontal one. This is qualitatively different from independent exponential growth, even though the eigenvalue itself suggests no scaling at all.

**Scope.** The final example is an explicit obstruction to diagonalizing a two dimensional real action. The recurrence proof gives every iterate without assuming the existence of an eigenbasis.
-/

/-!
**Theorem.** Every nonzero eigenvector of the shear has eigenvalue one and vertical coordinate zero.

**Proof.** The determinant criterion makes (1 − t)² vanish. A real square is zero only at zero, giving t = 1. The first equation then becomes x + y = x, which forces y = 0. Thus all eigenvectors lie on one line.
-/
theorem shearEigen (x y t : ℝ) (hne : x ≠ 0 ∨ y ≠ 0)
    (hx : x+y = t*x) (hy : y = t*y) : t = 1 ∧ y = 0 := by
  have p := eigenCondition 1 1 0 1 x y t hne
    (by simpa using hx) (by simpa using hy)
  have e : (1-t)^2 = 0 := by linarith
  have ht : t = 1 := by linarith [sq_eq_zero_iff.mp e]
  rw [ht] at hx
  exact ⟨ht, by linarith⟩

/-!
**Theorem.** Any two nonzero shear eigenvectors form columns with determinant zero, even if their proposed eigenvalues are specified separately.

**Proof.** Apply the eigenvector classification to each column. Both bottom entries vanish, so both products in the determinant vanish. Such columns cannot span a vector with a nonzero bottom coordinate. An eigenbasis is impossible.
-/
theorem shearObstruction (x y u v t r : ℝ)
    (hp : x ≠ 0 ∨ y ≠ 0) (hq : u ≠ 0 ∨ v ≠ 0)
    (hx : x+y = t*x) (hy : y = t*y)
    (hu : u+v = r*u) (hv : v = r*v) : x*v-y*u = 0 := by
  rw [(shearEigen x y t hp hx hy).2, (shearEigen u v r hq hu hv).2]
  ring

/-!
**Workshop.** Starting at any point, prove that n passes through the shear add exactly n copies of the initial vertical reading to the horizontal one.

**Hint.** Carry a second statement through the induction recording the current vertical reading.

**Solution.** At zero passes the added amount is zero and the vertical value is unchanged. Assume these claims after n passes. The next pass adds the unchanged vertical value once more. The new horizontal value is the initial one plus (n + 1) copies of that vertical value. The vertical update is the identity, completing both parts.
-/
theorem shearRun (x y : ℕ → ℝ)
    (hx : ∀ n, x (n+1) = x n + y n)
    (hy : ∀ n, y (n+1) = y n) (n : ℕ) :
    x n = x 0 + (n : ℝ)*y 0 ∧ y n = y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx n, hy n, ih.1, ih.2, Nat.cast_succ]
    exact ⟨by ring, rfl⟩

end LinearAlgebraI.LinearAlgebra
