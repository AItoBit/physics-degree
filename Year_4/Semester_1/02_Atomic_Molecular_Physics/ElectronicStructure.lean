import Std

/-!
**Electronic Structure and Density Functionals**

Connect electron density to energy minimization.

**Starting point.** An orbital is a one-electron state. Its squared amplitude gives a probability density after normalization. In a finite orthonormal basis, inner products are sums of pairwise coefficient products for real states.

**Route.** Ground states and variational reasoning. Then explore orbital bases, occupation and interaction.
-/

namespace YearFour.ElectronicStructure

/-!
# 01 · How a potential changes the ground-state density

Place one electron on two sites. We can raise the energy of the left
site relative to the right. Must the ground-state population of the
left site decrease? A comparison of just two trial densities answers
the question even if the internal energy is unknown.

## A two-site density functional

Let `p` be the fraction of the charge on the left. The right fraction
is `1 - p`, so a density is admissible when `0 ≤ p ≤ 1`. Use rational
numbers for both fractions and energies. The **functional** `F`
assigns an internal energy to each density. We keep it fixed while
varying an external energy difference `v`. With the right site as the
energy zero, the total energy is `F(p) + vp`.

A **ground density** is an admissible density with energy at most that
of every admissible competitor. This definition allows ties. We will
state explicitly whenever we need such a minimizer to exist.
-/

def Admissible (p : Rat) : Prop := 0 ≤ p ∧ p ≤ 1
def energy (F : Rat → Rat) (v p : Rat) := F p + v*p

def Ground (F : Rat → Rat) (v p : Rat) : Prop :=
  Admissible p ∧ ∀ q, Admissible q → energy F v p ≤ energy F v q

/-!
## Compare the two minima

**Claim.** If `p` minimizes the energy at bias `v` and `q` minimizes
it at bias `w`, then `(w - v)(q - p) ≤ 0`.

**Proof.** Try density `q` at the first bias. This gives
`F(p) + vp ≤ F(q) + vq`. Try `p` at the second bias to obtain
`F(q) + wq ≤ F(p) + wp`. Add the inequalities. Both internal
energies cancel. Moving the right side to the left and factoring
gives the stated product.
-/

theorem responseProduct (F : Rat → Rat) (v w p q : Rat)
    (hp : Ground F v p) (hq : Ground F w q) :
    (w - v)*(q - p) ≤ 0 := by
  have h₁ := hp.2 q hq.1
  have h₂ := hq.2 p hp.1
  unfold energy at h₁ h₂
  grind

/-!
**Consequence.** Raising the left-site energy cannot increase its
ground population. Otherwise both differences in the product would
be positive, contrary to the comparison just proved.
-/

theorem populationFalls (F : Rat → Rat) (v w p q : Rat)
    (hp : Ground F v p) (hq : Ground F w q) (h : v < w) : q ≤ p := by
  have bound := responseProduct F v w p q hp hq
  have hv : 0 < w - v := by grind
  apply Classical.byContradiction
  intro bad
  have hd : 0 < q - p := by grind
  have pos := Rat.mul_pos hv hd
  grind

/-!
## Worked example. A quadratic cost

Take `F(p) = p²`. Choose a target fraction `r` in the allowed interval
and set `v = -2r`. The energy at a competitor `q` minus the energy
at `r` is `q² - 2rq + r² = (q - r)²`. This is nonnegative, proving
that `r` is a ground density. In particular, bias `-1` selects an
equal division of charge.
-/

theorem quadraticGround (r : Rat) (hr : Admissible r) :
    Ground (fun p => p^2) (-2*r) r := by
  refine ⟨hr, ?_⟩
  intro q _
  have h : 0 ≤ (q - r)^2 := Lean.Grind.OrderedRing.sq_nonneg
  unfold energy
  grind

example : Ground (fun p => p^2) (-1) (1/2) := by
  have h := quadraticGround (1/2) (by unfold Admissible; grind)
  have e : -2 * ((1:Rat)/2) = -1 := by grind
  rw [e] at h
  exact h

/-!
## Exercise 1. Change the energy reference

With left and right site energies `L` and `R`, show that their
contribution `Lp + R(1 - p)` gives the same energy differences
between densities as the single bias `L - R`.

**Hint.** Collect the terms independent of the density.

**Solution.** Expansion yields `R + (L - R)p`. The term `R` is the
same at densities `p` and `q`, so subtracting the two total energies
removes it. In particular every comparison used in minimization is
preserved.
-/

theorem referenceCancels (F : Rat → Rat) (L R p q : Rat) :
    (F p + L*p + R*(1-p)) - (F q + L*q + R*(1-q)) =
    energy F (L-R) p - energy F (L-R) q := by
  unfold energy
  grind

/-!
## Exercise 2. Test strict decrease

For the quadratic cost, show that every nonnegative bias admits the
same ground density. Does increasing the bias always move charge?

**Hint.** Test the left endpoint of the admissible interval.

**Solution.** At zero population the cost and bias terms both vanish.
At any admissible `q`, the square `q²` and product `vq` are both
nonnegative. Thus zero minimizes the energy for every `v ≥ 0`.
The population can stay fixed even when the bias changes strictly.
-/

theorem saturation (v : Rat) (hv : 0 ≤ v) :
    Ground (fun p => p^2) v 0 := by
  refine ⟨by unfold Admissible; grind, ?_⟩
  intro q hq
  have s : 0 ≤ q^2 := Lean.Grind.OrderedRing.sq_nonneg
  have t := Rat.mul_nonneg hv hq.1
  unfold energy
  grind

/-!
## Scope

The comparison assumes a fixed functional and existing minima. It
establishes a response inequality for this discrete model. It neither
constructs the physical electronic functional nor proves uniqueness of
an external potential for a continuum electron system.
-/

end YearFour.ElectronicStructure

namespace YearFour.ElectronicStructure.Course

/-!
# 02 · What orbital rotations preserve

## Filling a two-dimensional subspace

Two identical fermions occupy two orthonormal spin orbitals u and v.
At two selected electron coordinates the orbital columns have values
`(a,b)` and `(c,d)`. The antisymmetric amplitude, with the shared
normalization omitted, is the determinant `ad−bc`.

Choose real rational p and q with `p² + q² = 1`. Replace u by
`pu+qv` and v by `−qu+pv`. An individual orbital usually changes
at every coordinate. Yet the determinant stays fixed. Expand each
diagonal product and subtract. The terms with two copies of u and
those with two copies of v cancel, leaving the old determinant
multiplied by `p² + q²`, which is one.
-/

def wedge (a b c d : Rat) := a*d-b*c

theorem occupiedRotation (a b c d p q : Rat) (unit : p^2 + q^2 = 1) :
    wedge (p*a+q*c) (p*b+q*d) (-q*a+p*c) (-q*b+p*d) = wedge a b c d := by
  calc
    _ = (p^2+q^2)*wedge a b c d := by unfold wedge; grind
    _ = _ := by rw [unit]; grind

/-!
## Worked example

Take orbital values `(1,0)` and `(0,1)`. A rotation with p = 3/5
and q = 4/5 changes the columns to `(3/5,4/5)` and `(−4/5,3/5)`.
Their determinant is still one because the numerator is 9 + 16.

## Exercise 3 · Check a local density

At the first coordinate the occupied density is `a²+c²`. Determine
whether the rotation changes this local observable.

**Hint.** Pair the cross term in each square with its partner.

**Solution.** The transformed sum has mixed terms `2pqac` and
`−2pqac`. The remaining terms factor as `(p²+q²)(a²+c²)`.
The result holds at each point and hence does not depend on
integrating over any region.
-/

theorem occupiedDensity (a c p q : Rat) (unit : p^2+q^2 = 1) :
    (p*a+q*c)^2 + (-q*a+p*c)^2 = a^2+c^2 := by
  have h := congrArg (fun t => t*(a^2+c^2)) unit
  grind

/-!
## Scope

This is a two-column real rotation within the occupied space.
Mixing with an unoccupied orbital can change the state and its density.
-/

/-!
# 03 · Occupation numbers of a determinant

## A rank-one density matrix

In a two-site basis a single normalized real orbital `u=(a,b)`
defines the density matrix `P = u uᵀ`. Its action on a vector
`z=(x,y)` is to return u scaled by the overlap `ax+by`. Applying it
again takes the overlap with u once more. This contributes the factor
`a²+b²`, equal to one. Consequently `P²z=Pz` for every input.
This property is called idempotence.
-/

def dot (a b x y : Rat) := a*x + b*y

theorem repeatOverlap (a b x y : Rat) (unit : a^2+b^2=1) :
    dot a b (a * dot a b x y) (b * dot a b x y) = dot a b x y := by
  calc
    _ = (a^2+b^2) * dot a b x y := by unfold dot; grind
    _ = _ := by rw [unit]; grind

/-!
## Worked example

For `u=(3/5,4/5)`, the site populations are 9/25 and 16/25.
They are fractional, even though P acts on the occupied orbital
with eigenvalue one and annihilates `(−4/5,3/5)`. Site populations
and matrix eigenvalues answer different questions.

## Exercise 4 · Restrict the occupation spectrum

Suppose any idempotent matrix has an eigenvector with eigenvalue t.
Show t must be zero or one. Use one nonzero component of the vector.

**Hint.** Apply the matrix twice to the eigenvector.

**Solution.** Applying twice multiplies the vector by `t²`, while
idempotence multiplies it by just t. At any nonzero component z,
`z t(t−1) = 0`. Cancel z. Either t is zero or the second factor
is zero, which gives one. The Lean result checks this scalar step.
-/

theorem occupationSpectrum (t z : Rat) (nz : z ≠ 0)
    (same : t*(t*z)=t*z) : t=0 ∨ t=1 := by
  have h : z*(t*(t-1)) = 0 := by grind
  have f := (Rat.mul_eq_zero.mp h).resolve_left nz
  have casesT := Rat.mul_eq_zero.mp f
  grind

/-!
## Scope

The overlap calculation uses a real orthonormal basis. Correlated
many-electron states need not have idempotent one-particle matrices.
-/

/-!
# 04 · Pair counting in Hartree–Fock energy

## Why an orbital energy sum is too large

Use three occupied spin orbitals with one-electron energies a, b, c.
Write u, v and w for the direct Coulomb contribution minus exchange
of pairs 12, 13 and 23 respectively. These real rational interactions
are symmetric under reversal of a pair. The determinant energy includes
each pair once.

The orbital energies are `a+u+v`, `b+u+w` and `c+v+w`.
Each pair is seen by both of its endpoints, so adding the orbital
energies counts each interaction twice. Subtract one copy of the
pair sum to recover the determinant energy.
-/

def totalThree (a b c u v w : Rat) := a+b+c+u+v+w

theorem pairCorrection (a b c u v w : Rat) :
    (a+u+v)+(b+u+w)+(c+v+w) - (u+v+w) = totalThree a b c u v w := by
  unfold totalThree
  grind

/-!
## Worked example

Take one-electron energies −9, −6, −4 and interactions 2, 1, 1.
The orbital energies are −6, −3, −2. Their sum is −11. Subtracting
the pair sum four gives −15, in agreement with direct counting.

## Exercise 5 · Remove an electron without relaxing the others

Calculate the energy required to remove orbital 2 while retaining
the other orbitals exactly as they were. Compare it to its orbital
energy.

**Hint.** Which of the three pairs survives?

**Solution.** Only pair 13 survives. The final energy is `a+c+v`.
Taking final minus initial removes a, c and v. The remaining
`−b−u−w` is the negative of orbital 2's energy. For the numerical
example the required energy is three.
-/

theorem frozenRemoval (a b c u v w : Rat) :
    a+c+v - totalThree a b c u v w = -(b+u+w) := by
  unfold totalThree
  grind

/-!
## Scope

This frozen-orbital removal identity does not account for relaxation
after ionization or correlation beyond a single determinant.
-/

/-!
# 05 · Moving the center of a Gaussian product

## A simplification for molecular integrals

Take two functions `exp[−a(x−A)²]` and `exp[−b(x−B)²]` on a line,
where a and b are positive. Their product has exponent equal to
minus the sum of the weighted squares. Let `p=a+b` and choose the
center P satisfying `pP=aA+bB`.

The sum of squares equals `p(x−P)² + ab(A−B)²/p`.
To prove this, multiply through by p. The coefficients of x² are
both p². The linear coefficients agree because of the definition
of P. For the constants, the difference
`p(aA²+bB²)−(aA+bB)²` expands to `ab(A−B)²`. The proof below
uses the numerator of the center, so there is no division.
-/

theorem gaussianProduct (a b A B x : Rat) :
    (a+b)*(a*(x-A)^2 + b*(x-B)^2) =
    ((a+b)*x - (a*A+b*B))^2 + a*b*(A-B)^2 := by
  grind

/-!
## Worked example

With widths a = 1, b = 3 and centers 0 and 4, the product is
`exp(−12) exp[−4(x−3)²]`. The center lies closer to the more
tightly localized function. The prefactor suppresses contributions
from widely separated centers.

## Exercise 6 · Locate the maximum

Show directly that moving a displacement d from P increases the
sum of weighted squares by `p d²`.

**Hint.** In the expansion, collect terms linear in d first.

**Solution.** The linear coefficient is
`2[a(P−A)+b(P−B)]`, zero by the defining equation for P.
The quadratic coefficient is p. Since p is positive, d = 0
minimizes the weighted sum and maximizes the exponential.
-/

theorem gaussianCenter (a b A B P d : Rat)
    (h : (a+b)*P = a*A+b*B) :
    a*(P+d-A)^2 + b*(P+d-B)^2 =
    a*(P-A)^2 + b*(P-B)^2 + (a+b)*d^2 := by
  have h' := congrArg (fun z => z*d) h
  grind

/-!
## Scope

Lean proves the rational quadratic identities. The exponential
interpretation uses its monotonicity. In three Cartesian dimensions
one can apply the same identity along each axis and add.
-/

/-!
# 06 · The field generated by a discrete charge density

## Differentiating a quadratic functional by expansion

For two density samples x and y, use a symmetric interaction matrix
with diagonal entries a and c and off-diagonal entry b. The classical
interaction energy is `U=(ax²+2bxy+cy²)/2`. A factor of one half
removes repeated pairs. Work in rational units with signed test
variations `(u,v)`.

The fields at the two sites are `ax+by` and `bx+cy`. Replace the
density by `(x+tu,y+tv)` and expand. The terms constant in t give U.
The two copies of each cross term cancel the factor of one half in
the linear coefficient, giving `u(ax+by)+v(bx+cy)`. The remainder
is exactly t² times the energy of the test variation. This identifies
the first variation without estimating a numerical derivative.
-/

def hartree2 (a b c x y : Rat) := a*x^2 + 2*b*x*y + c*y^2

theorem firstVariation (a b c x y u v t : Rat) :
    hartree2 a b c (x+t*u) (y+t*v) =
    hartree2 a b c x y + 2*t*(u*(a*x+b*y)+v*(b*x+c*y)) +
      t^2*hartree2 a b c u v := by
  unfold hartree2
  grind

/-!
## Worked example

Let a = c = 4, b = 1, x = 2 and y = 1. The fields are 9 and 6.
Moving a small amount from the left to the right has a linear
energy coefficient of −3. The positive quadratic cost limits the gain.

## Exercise 7 · Exchange density without changing the total

For equal diagonal entries k, derive the complete energy change
when the density becomes `(x−t,y+t)`. At what transfer are the
two fields equal if k differs from b?

**Hint.** The new population difference is `x−y−2t`.

**Solution.** Direct substitution gives the change
`(k−b)t(t−x+y)`. The field difference is `(k−b)(x−y−2t)`.
It vanishes when `2t=x−y`. In the example the transfer is one half.
-/

theorem densityTransfer (k b x y t : Rat) :
    hartree2 k b k (x-t) (y+t) - hartree2 k b k x y =
      2*(k-b)*t*(t-x+y) ∧
    (k*(x-t)+b*(y+t)) - (b*(x-t)+k*(y+t)) = (k-b)*(x-y-2*t) := by
  unfold hartree2
  grind

/-!
## Scope

This finite interaction functional represents the classical contribution
only. The kinetic and exchange-correlation energies change the stationary
density of an electronic system.
-/

/-!
# 07 · Density matrices in an overlapping basis

## The metric inside the product

Two normalized real basis functions have overlap s with `|s|<1`.
The overlap matrix S has unit diagonal and off-diagonal entries s.
An occupied orbital with coefficients `c=(a,b)` is normalized when
`a²+2sab+b²=1`. Its coefficient density is `P=ccᵀ`.

Multiplying two coefficient densities directly misses the overlap
between the basis functions. To see the correction, take an arbitrary
coefficient vector `z=(x,y)`. Its physical overlap with c is
`m=a(x+sy)+b(sx+y)`. Projection gives `cm`. Taking its overlap
with c again multiplies m by `a²+2sab+b²`, which is one.
In matrix terms the same calculation says
`PSP = c(cᵀSc)cᵀ = P`.
-/

def basisMetric (s a b x y : Rat) := a*(x+s*y)+b*(s*x+y)

theorem metricProjection (s a b x y : Rat)
    (norm : a^2+2*s*a*b+b^2=1) :
    basisMetric s a b (a*basisMetric s a b x y) (b*basisMetric s a b x y) =
      basisMetric s a b x y := by
  generalize basisMetric s a b x y = m
  calc
    _ = (a^2+2*s*a*b+b^2)*m := by unfold basisMetric; grind
    _ = _ := by rw [norm]; grind

/-!
## Worked example

Set a = b = 2/3 and s = 1/8. The Euclidean squared length is
8/9, while the overlap adds 1/9 and restores normalization.
Here the ordinary matrix square gives `P²=(8/9)P`. Inserting S
between the factors gives the correct projector identity.

## Exercise 8 · Count the occupied electrons

Which trace counts one electron, the trace of P or of PS?
Prove the appropriate identity and find the discrepancy.

**Hint.** Compute both diagonal entries of PS.

**Solution.** They are `a²+sab` and `b²+sab`. Their sum equals
one by normalization. The trace of P is only `a²+b²`, short
by the signed correction `2sab`. For the example the missing
population is 1/9.
-/

theorem metricTrace (s a b : Rat) (norm : a^2+2*s*a*b+b^2=1) :
    (a^2+s*a*b)+(b^2+s*a*b)=1 ∧ 1-(a^2+b^2)=2*s*a*b := by grind

/-!
## Scope

The explicit calculation treats one occupied real spin orbital.
For several occupied columns the corresponding matrix condition
is `CᵀSC=I`, yielding `CCᵀSCCᵀ=CCᵀ`.
-/

/-!
# 08 · Where the missing electron goes

## A conditional density for a closed shell

Two electrons of opposite spin share one spatial orbital. Divide
space into three cells, with single-orbital probabilities a, b and c
summing to one. The spin-summed density in a cell of probability p
is `2p`. In the independent doubly occupied state the ordered pair
density at a reference cell of probability r and a target cell of
probability p is `2rp`. The factor two counts the choice of which
electron is the reference.

Divide by the reference density `2r`, assuming r is nonzero.
The conditional density is p. The exchange hole, defined as conditional
density minus ordinary density, is `p−2p=−p`, or minus half the
ordinary density. It is independent of the reference cell.
-/

theorem singletHole (r p conditional : Rat) (nz : r ≠ 0)
    (pair : (2*r)*conditional = 2*r*p) :
    conditional=p ∧ 2*(conditional-2*p) = -(2*p) := by
  have prod : r*(conditional-p)=0 := by grind
  have z := (Rat.mul_eq_zero.mp prod).resolve_left nz
  grind

/-!
## Worked example

For probabilities `(1/2,1/3,1/6)` the density is
`(1,2/3,1/3)`. Conditional on a reference electron, the hole
has entries `(−1/2,−1/3,−1/6)`. It removes one electron in
total, distributed across all three cells.

## Exercise 9 · Constrain a correlation correction

Suppose interactions redistribute the conditional density into
values x, y and z adding to one, while the ordinary density is
unchanged. Determine the sum of the full hole and the sum of the
correlation correction relative to the independent state.

**Hint.** The reference electron is excluded from both conditional
counts.

**Solution.** The full hole sums to `(x+y+z)−2(a+b+c)=−1`.
Subtracting the exchange hole gives the correction
`(x−a,y−b,z−c)`, whose sum is zero. Correlation redistributes
the deficit without changing the total missing charge.
-/

theorem holeSumRules (a b c x y z : Rat) (orb : a+b+c=1)
    (cond : x+y+z=1) :
    (x-2*a)+(y-2*b)+(z-2*c) = -1 ∧
    (x-a)+(y-b)+(z-c)=0 := by grind

/-!
## Scope

The independent pair density assumes a spin singlet built from
one spatial orbital. The three-cell sum rules are finite versions
of the corresponding integrals. A zero-density reference cell
cannot define a conditional probability.
-/

end YearFour.ElectronicStructure.Course

namespace YearFour.ElectronicStructure.Workshop

/-!
# 09 · Workshop · Constraints, basis sets and molecular dissociation

An orbital calculation involves three separate choices. One specifies
the allowed trial states, the rule for measuring overlaps, and the
configurations retained in the expansion. Each can affect the result.

## Worked example

Take normalized basis functions A and B with overlap `1/3`. The state
`2A−B` has squared norm `4+1−4/3=11/3`. Treating the two coefficients
as orthogonal coordinates would give 5. The difference comes entirely
from the cross term.

## Exercise 10 · Find a global constrained minimum

A toy minimization restricts a point to the parabola `5y=(x−1)²`.
Which allowed point is closest to `(1,2)` in Euclidean distance?
Verify both global minimality and the equality case.

**Hint.** Eliminate the squared horizontal displacement before trying
to minimize the distance.

**Solution.** The constraint implies `y≥0`. The squared distance is
`5y+(y−2)²=4+y(y+1)`. Its lower bound is four because both factors
of the excess are nonnegative. Equality forces `y=0`, and then
`(x−1)²=0` gives `x=1`. The vertex satisfies the constraint and
attains distance two. This argument also works over the reals.
-/

theorem nearestPoint (x y : Rat) (h : 5*y=(x-1)^2) :
    4 ≤ (x-1)^2+(y-2)^2 ∧
    ((x-1)^2+(y-2)^2=4 ↔ x=1 ∧ y=0) := by
  have hx : 0 ≤ (x-1)^2 := Lean.Grind.OrderedRing.sq_nonneg
  rw [← h] at hx
  have hy : 0 ≤ y := by grind
  have hsq : 0 ≤ y^2 := Lean.Grind.OrderedRing.sq_nonneg
  have eq : (x-1)^2+(y-2)^2=4+(y+y^2) := by grind
  have zero : y=0 → x=1 := by
    intro yz
    have hxx : (x-1)*(x-1)=0 := by grind
    have h₁ := Rat.mul_eq_zero.mp hxx
    grind
  rw [eq]
  grind

/-!
## Exercise 11 · Reconstruct the coefficients

For normalized A and B with overlap s, the projections of `xA+yB`
are `u=x+sy` and `v=sx+y`. Derive an inverse when `s²≠1` and
prove both components using an arbitrary pair of coefficients.

**Hint.** Form a combination of the projections in which y cancels.

**Solution.** Subtracting s times the second projection from the first
gives `u−sv=(1−s²)x`. Interchanging the two equations gives
`v−su=(1−s²)y`. Divide by the common nonzero factor to recover the
coefficients. At `s=1` both projections collapse to the same sum, so
the restriction on the denominator has physical content.
-/

theorem inverseOverlap (x y s : Rat) (h : s^2 ≠ 1) :
    ((x+s*y)-s*(s*x+y))/(1-s^2)=x ∧
    ((s*x+y)-s*(x+s*y))/(1-s^2)=y := by
  have nz : 1-s^2 ≠ 0 := by grind
  have a : (x+s*y)-s*(s*x+y)=x*(1-s^2) := by grind
  have b : (s*x+y)-s*(x+s*y)=y*(1-s^2) := by grind
  rw [a, b]
  exact ⟨Rat.mul_div_cancel nz, Rat.mul_div_cancel nz⟩

/-!
## Exercise 12 · Dissociate a two-electron molecule

At large separation take A and B to be orthogonal atomic orbitals.
Use the spatial singlet configurations `G=(A+B)(A+B)/2` and
`U=(A−B)(A−B)/2`, with the first factor acting on electron one.
Which ratio in `cG+dU` removes both doubly occupied sites? Find the
surviving coefficient of each separated product.

**Hint.** Sort the four ordered products by the number of sites used.

**Solution.** AA and BB each carry `(c+d)/2`. AB and BA each carry
`(c−d)/2`. Both ionic terms vanish precisely when `d=−c`. The
coefficient of each separated product is then c. Any nonzero choice
of c yields the desired spatial state up to normalization. G alone
retains an ionic contribution even at infinite separation.
-/

theorem neutralCombination (c d : Rat) :
    ((c+d)/2=0 ↔ d= -c) ∧
    ((c+d)/2=0 → (c-d)/2=c) := by
  grind

/-!
## Scope

The proofs concern rational coordinates and coefficients. Orbital
orthogonality on dissociation is a limiting assumption. The final
calculation identifies the spatial part of a spin singlet.
-/

end YearFour.ElectronicStructure.Workshop
