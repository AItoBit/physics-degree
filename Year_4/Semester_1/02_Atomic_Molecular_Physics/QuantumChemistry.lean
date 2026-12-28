import Std

/-!
**Molecular Quantum Mechanics**

Model bonds, vibrations and the errors of approximate energies.

**Starting point.** A wave function assigns an amplitude to each configuration. Integrating its squared magnitude gives its squared norm. Two states are orthogonal when their inner product vanishes.

**Route.** Orbitals and overlap. Then explore approximation and nuclear motion.
-/

namespace YearFour.QuantumChemistry

/-!
# 01 · Bonding with overlapping orbitals

Fix two identical nuclei and choose one normalized real orbital on
each, called `A` and `B`. In a molecule the two orbitals can occupy
the same region of space. Ignoring their overlap can change the
predicted energy gap even in the smallest useful basis.

## The trial state

Take the linear combination `xA + yB`. Use rational coefficients
and matrix elements. Write `s` for the inner product of `A` and `B`
and assume `-1 < s < 1`. Expanding the inner product of the trial
state with itself gives the squared norm `N = x² + 2sxy + y²`.

Measure energy from the common diagonal matrix element. Assume each
off-diagonal matrix element of this shifted Hamiltonian is `-t` with
`t > 0`. Its quadratic form is `H = -2txy`. The energy of a state
with positive norm is the Rayleigh quotient `H / N`.
-/

def normSq (s x y : Rat) := x^2 + 2*s*x*y + y^2
def form (t x y : Rat) := -2*t*x*y

/-!
**Norm decomposition.** Twice the squared norm is a weighted sum of
the squared symmetric and antisymmetric coefficients. Expand the
squares. Their diagonal terms have combined weight two, while their
cross terms have difference `4sxy`. Both weights are positive in the
assumed overlap range. A zero norm therefore forces both `x+y` and
`x-y` to vanish, which forces `x=y=0`.
-/

theorem normDecomposition (s x y : Rat) :
    2 * normSq s x y = (1+s)*(x+y)^2 + (1-s)*(x-y)^2 := by
  unfold normSq
  grind

/-!
## A variational bound with an exact remainder

**Claim.** The energy is at least `-t/(1+s)`. Multiply this proposed
inequality by the positive factor `(1+s)N`. What must be nonnegative
is `(1+s)H + tN`. Expanding it cancels the two overlap terms. The
result is `t(x-y)²`, which proves the bound and explains why taking
equal coefficients achieves it.
-/

theorem bondingRemainder (s t x y : Rat) :
    (1+s)*form t x y + t*normSq s x y = t*(x-y)^2 := by
  unfold form normSq
  grind

theorem bondingBound (s t x y : Rat) (ht : 0 ≤ t) :
    -t * normSq s x y ≤ (1+s)*form t x y := by
  have sq : 0 ≤ (x-y)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have pos := Rat.mul_nonneg ht sq
  have rem := bondingRemainder s t x y
  grind

/-!
**Attainment.** Choose `x=y=1`. The squared norm is `2(1+s)` and
the energy numerator is `-2t`. Their ratio equals the bound. The
lower estimate is thus sharp for every allowed overlap.
-/

theorem symmetricState (s t : Rat) :
    normSq s 1 1 = 2*(1+s) ∧ form t 1 1 = -2*t := by
  unfold normSq form
  grind

/-!
## Worked example

In units where `t = 3`, take `s = 1/2`. The symmetric combination
has norm squared three and numerator minus six, giving energy minus
two. The opposite combination has norm squared one and numerator six,
giving energy six. The splitting is eight energy units.
-/

example : normSq (1/2) 1 1 = 3 ∧ form 3 1 1 = -6 ∧
    normSq (1/2) 1 (-1) = 1 ∧ form 3 1 (-1) = 6 := by
  unfold normSq form
  grind

/-!
## Exercise 1. Find the upper endpoint

Prove an upper bound of `t/(1-s)` and identify a state that attains it.

**Hint.** Subtract the energy from the proposed upper bound before
clearing denominators.

**Solution.** The remaining numerator is `tN - (1-s)H`. Expand
to obtain `t(x+y)²`, which is nonnegative. It vanishes at `x=1`,
`y=-1`, where the norm squared is `2(1-s)` and hence positive.
-/

theorem antibondingBound (s t x y : Rat) (ht : 0 ≤ t) :
    (1-s)*form t x y ≤ t*normSq s x y ∧
    (1-s)*form t 1 (-1) = t*normSq s 1 (-1) := by
  have sq : 0 ≤ (x+y)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have pos := Rat.mul_nonneg ht sq
  unfold form normSq
  grind

/-!
## Exercise 2. Extract the splitting

Let `lo` and `hi` denote the two endpoint energies. Find a relation
between the splitting, hopping strength and overlap.

**Hint.** Multiply the two endpoint equations by complementary factors.

**Solution.** Multiply `(1-s)hi = t` by `1+s` and `(1+s)lo = -t`
by `1-s`. Subtracting gives `(1-s²)(hi-lo) = 2t`. Division by
`1-s²` is legitimate in the assumed range. At zero overlap the
splitting reduces to the familiar `2t`.
-/

theorem splitting (s t lo hi : Rat)
    (hl : (1+s)*lo = -t) (hh : (1-s)*hi = t) :
    (1-s^2)*(hi-lo) = 2*t := by
  have a := congrArg (fun z => (1+s)*z) hh
  have b := congrArg (fun z => (1-s)*z) hl
  grind

/-!
## Scope

Lean checks polynomial identities and inequalities with denominators
cleared. The physical quotient interpretation requires positive norm
and `-1 < s < 1`. These endpoints concern a fixed two-orbital trial
space. Predicting a bond length also requires the dependence on nuclear
separation and the repulsion between nuclei.
-/

end YearFour.QuantumChemistry

namespace YearFour.QuantumChemistry.Course

/-!
# 02 · When quantum operators fail to commute

## A two-state observable algebra

Work with rational real amplitudes `(x,y)`. Two symmetric matrices
represent observables on this restricted system. X swaps the two
components. Z changes the sign of the second. A product acts from
right to left. Define the commutator `[A,B] = AB−BA` as a measure
of order dependence. Applying a matrix to a vector here is an algebraic
operation. A projective measurement would also require an outcome rule.

On the input vector, XZ produces `(−y,x)`, whereas ZX produces
`(y,−x)`. Thus XZ is the negative of ZX and the commutator gives
`(−2y,2x)`. A common eigenvector would have to be annihilated by
the commutator because ordinary eigenvalues commute. Only the zero
vector meets this condition, and it is excluded from the set of
eigenvectors.
-/

def swapState (z : Rat × Rat) := (z.2,z.1)
def phaseState (z : Rat × Rat) := (z.1,-z.2)

theorem noCommonState (x y : Rat)
    (h : swapState (phaseState (x,y)) = phaseState (swapState (x,y))) :
    x=0 ∧ y=0 := by
  simp only [swapState, phaseState, Prod.mk.injEq] at h
  grind

/-!
## Worked example

For `(1,0)` the two orders give `(0,1)` and `(0,−1)`.
They differ by an overall sign. Although the matrix products differ,
the final states in isolation yield identical probabilities. The
commutator test concerns common eigenvectors.

## Exercise 3 · Test a proposed measured value

For `H=aZ+bX`, show that applying H twice is equivalent to multiplying
by `a²+b²`. What energies could occur when a = 3 and b = 4?

**Hint.** Square the sum and examine both cross products.

**Solution.** X and Z each square to the identity. The cross term is
`ab(XZ+ZX)`, which vanishes. Each energy therefore squares to 25,
leaving +5 and −5 as candidates. The vectors `(2,1)` and `(1,−2)`
realize those two values respectively.
-/

def twoState (a b x y : Rat) := (a*x+b*y, b*x-a*y)

theorem squaredEnergy (a b x y : Rat) :
    twoState a b (twoState a b x y).1 (twoState a b x y).2 =
    ((a^2+b^2)*x,(a^2+b^2)*y) := by
  simp only [twoState, Prod.mk.injEq]
  grind

/-!
## Scope

The algebra uses a finite real basis. The argument about observables
does not model a sequence of physical measurement updates.
-/

/-!
# 03 · Vibrational and rotational fingerprints

## Reading a diatomic spectrum

For a diatomic molecule approximate the displacement from equilibrium
by a harmonic oscillator and the rotation by a rigid rotor. Let w
be one vibrational quantum and B the rotational energy constant.
Treat both as positive rationals. The vibrational index v and rotational
index j are nonnegative integers. The energy is
`w(v+1/2)+Bj(j+1)`. The two terms are additive because the model
ignores coupling between rotation and vibration.

In a transition from `(v,j)` to `(v+1,j+1)` the zero-point energy
cancels. The rotational contribution is the difference of two
successive products, `B(j+1)[(j+2)−j]`. The total line energy is
therefore `w+2B(j+1)`. We check the algebra on rational labels so it
also holds at every physical integer label.
-/

def rovib (w B v j : Rat) := w*(v+1/2)+B*j*(j+1)

theorem upperBranch (w B v j : Rat) :
    rovib w B (v+1) (j+1) - rovib w B v j = w+2*B*(j+1) := by
  unfold rovib
  grind

/-!
## Worked example

Let w = 1000 and B = 4 in inverse centimetres. Initial j values
zero, one and two produce predicted lines at 1008, 1016 and 1024.
Their uniform gap of eight measures twice B.

## Exercise 4 · Find the missing center

A lower branch goes from `(v,j)` to `(v+1,j−1)` for j at least one.
Pair it with an upper-branch transition starting from `j−1`.
What does the mean of the two lines measure?

**Hint.** Reverse the rotational step but keep the vibrational step.

**Solution.** The lower branch loses `2Bj` of rotational energy
while its partner gains exactly that amount. Their sum is `2w`.
Thus the mean identifies the vibrational quantum even when there
is no observed line at that energy.
-/

theorem branchMean (w B v j : Rat) :
    (rovib w B (v+1) (j-1) - rovib w B v j) +
    (rovib w B (v+1) j - rovib w B v (j-1)) = 2*w := by
  unfold rovib
  grind

/-!
## Scope

The line assignments assume the indicated changes of quantum number.
Centrifugal distortion and vibration-dependent rotational constants
can shift the midpoint.
-/

/-!
# 04 · Energy error in a variational calculation

## A trial vector with excited-state contamination

Let a Hamiltonian have orthonormal eigenvectors u and v with energies
E and `E+g`, with g positive. A normalized trial vector `au+bv` has
real rational coefficients. Its mean energy equals
`Ea²+(E+g)b²`, since the off-diagonal matrix elements contain the
zero overlap of u with v.

Subtract E. The coefficient left multiplying E is `a²+b²−1`,
which vanishes by normalization. The error is exactly `gb²`.
Since a square is nonnegative, this both proves the variational
bound in this space and tells us how the gap controls the quality of
a state inferred from an energy.
-/

def trial (E g a b : Rat) := E*a^2 + (E+g)*b^2

theorem variationalError (E g a b : Rat) (unit : a^2+b^2=1)
    (hg : 0 ≤ g) : trial E g a b - E = g*b^2 ∧ E ≤ trial E g a b := by
  have n := congrArg (fun s => E*s) unit
  have s : 0 ≤ b^2 := Lean.Grind.OrderedRing.sq_nonneg
  have p := Rat.mul_nonneg hg s
  unfold trial
  grind

/-!
## Worked example

With a = 4/5, b = 3/5 and gap 2, the error is 18/25.
For the same trial vector a gap of 1/50 makes the error only
9/1250. An accurate energy alone can conceal a substantial
excited-state population.

## Exercise 5 · Estimate a contamination bound

A calculation lies no more than ε above E and the gap is at least
a known positive number G. Show that `G b² ≤ ε`.

**Hint.** Multiply the gap comparison by a nonnegative weight.

**Solution.** Normalization gives `gb² = trial−E`. From `G≤g`
and `b²≥0` we get `Gb²≤gb²`, which is at most ε. For G = 5 and
ε = 1/20 the squared contamination is at most one percent.
-/

theorem contamination (E g G a b ε : Rat)
    (unit : a^2+b^2=1) (gap : G ≤ g)
    (error : trial E g a b - E ≤ ε) : G*b^2 ≤ ε := by
  have s : 0 ≤ b^2 := Lean.Grind.OrderedRing.sq_nonneg
  have p := Rat.mul_nonneg (show 0 ≤ g-G by grind) s
  have n := congrArg (fun z => E*z) unit
  unfold trial at error
  grind

/-!
## Scope

The exact error expression concerns two stationary states. Using it
for a larger spectrum requires controlling the full excited subspace.
-/

/-!
# 05 · Energy shifts from a weak interaction

## Mixing two separated configurations

Start with unperturbed energies E and `E+g`, g positive. A real
off-diagonal interaction t mixes the two configurations. Suppose
the lower energy becomes `E−s`. Subtract this value from the
diagonal. The resulting matrix has diagonal entries s and `g+s`
and off-diagonal entries t.

For a nonzero eigenvector `(u,v)` with u nonzero we have
`su+tv=0` and `tu+(g+s)v=0`. Multiply the first by `g+s` and
subtract t times the second. The v terms cancel. Dividing the
remainder by u yields `s(g+s)=t²`. This is an exact relation,
with no small-coupling assumption.
-/

theorem mixingEquation (s g t u v : Rat) (nz : u ≠ 0)
    (row1 : s*u+t*v = 0) (row2 : t*u+(g+s)*v = 0) :
    s*(g+s) = t^2 := by
  have a := congrArg (fun z => (g+s)*z) row1
  have b := congrArg (fun z => t*z) row2
  have z : u*(s*(g+s)-t^2) = 0 := by grind
  have eq := (Rat.mul_eq_zero.mp z).resolve_left nz
  grind

/-!
## Worked example

For g = 15 and t = 4 the shift s = 1 satisfies the equation.
Indeed, `(4,−1)` solves both shifted rows. Neglecting s next to
g predicts `16/15`, slightly larger than the exact shift.

## Exercise 6 · Measure the approximation error

Define the second-order estimate r by `gr=t²`. Is this estimate
above or below the exact shift for positive g?

**Hint.** Subtract the two expressions for t².

**Solution.** Expansion gives `gr=gs+s²`, so `g(r−s)=s²`.
The square cannot be negative. A positive g therefore makes r an
upper estimate of the lowering. Its excess in the example is 1/15.
-/

theorem mixingRemainder (s g t r : Rat)
    (exactShift : s*(g+s) = t^2) (approxShift : g*r = t^2) (pos : 0 < g) :
    g*(r-s) = s^2 ∧ s ≤ r := by
  have sq : 0 ≤ s^2 := Lean.Grind.OrderedRing.sq_nonneg
  have e : g*(r-s) = s^2 := by grind
  refine ⟨e, ?_⟩
  apply Classical.byContradiction
  intro bad
  have h := Rat.mul_pos pos (show 0 < s-r by grind)
  grind

/-!
## Scope

The algebra covers the two-configuration model for rational data
satisfying the eigenvalue equations. Exact roots can be irrational.
The approximation breaks down as the unperturbed gap closes.
-/

/-!
# 06 · Which energy surface moves the nuclei?

## Restoring the nuclear repulsion

At fixed nuclear separation R, let the electronic energy be e.
In atomic units the repulsion of two nuclei is `Z/R`, where Z is
the product of their charges. The potential for slow nuclear motion
is the sum `e+Z/R`. At a single geometry the repulsion shifts every
electronic level by the same constant. Comparing geometries requires
restoring that shift.

At positive separations R and S, denote the full potentials by U and V
and the electronic contributions by e and f. From `R(U−e)=Z` and
`S(V−f)=Z`, multiply the first equation by S and the second by R.
Subtracting gives a repulsive correction `Z(R−S)` in the scaled
energy difference `RS(V−U)`.
-/

theorem surfaceDifference (R S U V e f Z : Rat)
    (a : R*(U-e)=Z) (b : S*(V-f)=Z) :
    R*S*(V-U) = R*S*(f-e) + Z*(R-S) := by
  have h := congrArg (fun x => S*x) a
  have k := congrArg (fun x => R*x) b
  grind

/-!
## Worked example

For Z = 1, an electronic energy of −2 at R = 1 gives a full
energy of −1. An electronic energy of −7/4 at S = 2 gives −5/4.
The larger separation is favored by the full potential despite
its less favorable electronic contribution.

## Exercise 7 · Detect an accidental double count

A program already includes nuclear repulsion. A second routine
adds it again. If the true energies at R and S coincide, find
the spurious difference in the reported energies A and B.

**Hint.** Treat the common true energy as the base in both equations.

**Solution.** Write `A=U+Z/R` and `B=U+Z/S`. Subtracting cancels U.
Thus `RS(B−A)=Z(R−S)`. The error favors larger separation when
Z is positive, even though the two correct energies are equal.
-/

theorem doubleCount (R S A B U Z : Rat)
    (a : R*(A-U)=Z) (b : S*(B-U)=Z) :
    R*S*(B-A)=Z*(R-S) := by
  have h := surfaceDifference R S A B U U Z a b
  grind

/-!
## Scope

This comparison assumes a single electronic surface and stationary
nuclei at each geometry. It omits nuclear kinetic energy and
transitions between electronic surfaces.
-/

/-!
# 07 · Optimizing a Gaussian for a hydrogenic ion

## Separating kinetic cost from attraction

In atomic units use the trial function `exp(−αr²)` with α positive.
For nuclear charge Z the Hamiltonian is `−Δ/2−Z/r`. Its normalized
mean energy is a quotient, so a common normalization cancels.

Here is the integral reduction. Write `Iₙ=∫₀^∞ rⁿ exp(−2αr²)dr`.
The radial measure supplies `4πI₂` in the denominator and the
potential contributes `−4πZI₁`. The elementary Gaussian moments
are `I₁=1/(4α)` and `I₂=√π/[4(2α)^(3/2)]`. For the kinetic
energy, the squared gradient contributes `2α²I₄/I₂`.
Integration by parts gives `I₄=3I₂/(4α)`, so the kinetic part
is `3α/2`.

Set `x=√α` and `B=2Z√(2/π)`. The energy becomes
`3x²/2−Bx`. Completing the square yields
`6E+B²=(3x−B)²`. The lowest trial energy is therefore
`−B²/6`, attained at `x=B/3`. The formal calculation uses
rational parameters after this integral reduction.
-/

def gaussianEnergy2 (B x : Rat) := 3*x^2 - 2*B*x

theorem gaussianMinimum (B x : Rat) :
    3*gaussianEnergy2 B x + B^2 = (3*x-B)^2 ∧
    -B^2 ≤ 3*gaussianEnergy2 B x := by
  have sq : 0 ≤ (3*x-B)^2 := Lean.Grind.OrderedRing.sq_nonneg
  unfold gaussianEnergy2
  grind

/-!
## Worked example

For hydrogen, Z = 1. The trial minimum is `−4/(3π)`, about
−0.424 in atomic energy units. It lies above the exact value −0.5.
Changing the width alone cannot remove the discrepancy.

## Exercise 8 · Test the virial ratio at the optimum

Show that twice the kinetic energy plus the potential energy
vanishes at the optimizing width. How does the optimal exponent
scale if the charge doubles?

**Hint.** Multiply `3x=B` by x.

**Solution.** The kinetic term is `3x²/2` and the potential
is `−Bx`. The stationary equation gives `3x²−Bx=0`. When B
doubles, the minimizing x doubles, so α, its square, quadruples.
-/

theorem gaussianVirial (B x y : Rat) (old : 3*x=B) (newWidth : 3*y=2*B) :
    3*x^2-B*x=0 ∧ y^2=4*x^2 := by
  have h := congrArg (fun z => z*x) old
  have e : y=2*x := by grind
  rw [e]
  grind

/-!
## Scope

The kinetic-energy integral uses vanishing boundary terms. The
Gaussian moments and analytic reduction are presented in prose.
Lean verifies the reduced polynomial optimization and scaling laws.
-/

/-!
# 08 · Antisymmetry and determinant normalization

## Exchanging two electrons

Consider real one-particle orbitals u and v with unit norm and
overlap s. Use the two-electron product states `A=u(1)v(2)` and
`B=v(1)u(2)`. Exchanging electron labels interchanges A and B.
The difference `A−B` therefore changes sign, as required for
identical fermions when spin is included in the coordinates.

The product inner product factors into one-electron inner products.
Thus A and B each have norm one and their mutual overlap is s².
Expansion gives `‖A−B‖²=2(1−s²)`. For orthogonal orbitals the
normalization factor is `1/√2`. For equal orbitals the vector
vanishes and no normalization can rescue it.
-/

def pairNorm (s a b : Rat) := a^2+b^2+2*s^2*a*b

theorem antisymmetricNorm (s c : Rat) :
    pairNorm s c (-c) = 2*c^2*(1-s^2) := by
  unfold pairNorm
  grind

/-!
## Worked example

Take s = 1/3. Before normalization the antisymmetric vector has
squared norm 16/9. Multiplication by 3/4 makes the norm one.
Blindly using the orthogonal factor would give squared norm 8/9.

## Exercise 9 · Convert expansion coefficients

In an orthonormal orbital basis a two-electron expansion groups
three antisymmetric differences with real coefficients x, y and z.
Each difference involves a different unordered orbital pair.
Find the squared length after converting to normalized determinants.

**Hint.** The difference is √2 times the normalized determinant.

**Solution.** Each new coefficient is √2 times the old coefficient.
The normalized determinants are orthogonal because distinct pairs
have at least one unmatched orbital. Thus the squared length is
`2x²+2y²+2z²`. Omitting the rescaling halves the inferred
population. In rational arithmetic we can work directly with the
squared normalization factors.
-/

theorem pairInventory (x y z : Rat) :
    pairNorm 0 x (-x) + pairNorm 0 y (-y) + pairNorm 0 z (-z) =
      2*(x^2+y^2+z^2) := by
  unfold pairNorm
  grind

example : pairNorm (1/3) (3/4) (-(3/4)) = 1 := by
  unfold pairNorm
  grind

/-!
## Scope

The first norm formula allows a real overlap within a pair. The
last exercise assumes entirely orthonormal orbitals, so distinct
determinants contribute no cross terms.
-/

end YearFour.QuantumChemistry.Course

namespace YearFour.QuantumChemistry.Workshop

/-!
# 09 · Workshop · Three kinds of cancellation in molecular models

A zero in a calculation can signal a choice of basis, a coincidence
between transition energies or a symmetry of the Hamiltonian. The
following problems distinguish those mechanisms.

## Worked example

A normalized state has equal probability on sites at coordinates
`−2` and `2`. Its mean position is zero, yet its mean squared
position is four. Symmetry cancels odd powers of position even when
the probability at the origin is zero.

## Exercise 10 · Orthogonalize within a degenerate level

Normalized real eigenstates u and v share energy E and have inner
product s with `s²<1`. Construct an orthogonal companion to u that
keeps energy E. Verify its overlap with u and its squared norm.

**Hint.** Subtract the projection onto u. A normalized companion is
unnecessary.

**Solution.** Set `w=v−su`. Linearity gives
`Hw=Ev−sEu=Ew`. Its overlap with u is `s−s·1=0`.
Its squared norm is `1−2s²+s²=1−s²`, which is positive. The
formal calculation checks the eigenvalue equation at arbitrary
component values a of u and b of v, together with the two scalar tests.
-/

theorem degeneratePartner (s e a b : Rat) (h : s^2<1) :
    e*b-s*(e*a)=e*(b-s*a) ∧ s-s*1=0 ∧
    1-2*s*s+s^2=1-s^2 ∧ 0<1-s^2 := by
  grind

/-!
## Exercise 11 · Resolve coincident box transitions

In a one-dimensional hard box write `Eₙ=Cn²` with `C>0` and
positive integer n. Find every upward transition with gap `15C`.
Can the line position alone identify the initial state?

**Hint.** Factor the difference of the squared quantum numbers.

**Solution.** For upper index m and lower index n, the positive
factors `m−n` and `m+n` multiply to 15. Since the second is larger,
the ordered pairs are `(1,15)` and `(3,5)`. Their half-sums and
half-differences give `(m,n)=(8,7)` or `(4,1)`. Both transitions
share the line position. For a finite check, `(n+1)²≤n²+15` bounds n
by 7, hence m by 8.
-/

theorem sameBoxGap (m n : Nat) (h : 0<n) (hm : n<m)
    (hg : m^2=n^2+15) :
    (m=8 ∧ n=7) ∨ (m=4 ∧ n=1) := by
  have ht := Nat.pow_le_pow_left hm 2
  have hn : n ≤ 7 := by grind
  have hu : m ≤ 8 := by
    apply Classical.byContradiction
    intro bad
    have ha := Nat.pow_le_pow_left (show 9 ≤ m by omega) 2
    have hb := Nat.pow_le_pow_left hn 2
    omega
  have test : ∀ a b : Fin 9, 0 < b.val →
      a.val^2=b.val^2+15 →
      (a.val=8 ∧ b.val=7) ∨ (a.val=4 ∧ b.val=1) := by
    decide
  exact test ⟨m, by omega⟩ ⟨n, by omega⟩ h hg

/-!
## Exercise 12 · Test a numerical perturbation calculation

A cubic perturbation is `V(x)=g x³`. Estimate its first-order shift
in an even probability density by a finite quadrature. Each record
`(x,w)` represents two nodes at opposite positions, each with weight
w including the density. Prove the sum is zero for any list of pairs.

**Hint.** Consider what appending one more mirrored pair does.

**Solution.** At the two nodes the density is identical and the cubic
has opposite signs. Each record therefore contributes
`wg[x³+(−x)³]=0`. The empty list sums to zero. Adding one pair to
a list with zero sum leaves zero. A nonzero numerical result under
these assumptions signals a broken symmetry in the implementation or
roundoff.
-/

def cubicSum (g : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (x,w) :: rest => w*g*(x^3+(-x)^3) + cubicSum g rest

theorem pairedCubic (g : Rat) (nodes : List (Rat × Rat)) :
    cubicSum g nodes=0 := by
  induction nodes with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨x,w⟩ := p
    rw [cubicSum, ih]
    grind

/-!
## Scope

The box calculation counts gaps without assigning transition
strengths. The quadrature identity is exact over rational inputs.
Higher-order perturbative corrections can survive the symmetry test.
-/

end YearFour.QuantumChemistry.Workshop
