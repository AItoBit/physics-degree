import Std

/-!
**Nuclear Models and Symmetries**

Test what measurements can tell us about size, spin and symmetry.

**Starting point.** A nucleus binds protons and neutrons. The number of a state’s independent magnetic orientations is its multiplicity. We group states with the same energy into a level.

**Route.** Splitting and the size of an object. Then explore relativistic structure and symmetry tests.
-/

namespace YearFour.NuclearModels

/-!
# 01 · Why a spin–orbit doublet keeps its center

A shell can split into two lines while its mean energy stays fixed.
Which mean should an observer use? The answer depends on how many
magnetic states each line represents.

## Counting the states

Work in units with `ℏ = 1`. Consider one nucleon of spin `s = 1/2`
in an orbital of angular momentum `l`, a nonnegative integer. Hold the
radial state and the nucleon species fixed. We assume the angular
momentum addition rule. For `l ≥ 1` the two total angular momenta are
`j = l + 1/2` and `j = l − 1/2`. For `l = 0` only the first exists.

Write `k = 2j`. The projections from `−j` to `j` in unit steps give
`k + 1` states. We use integers for the labels so the formulas for
differences have their ordinary signed meaning.
-/

def upper (l : Int) := 2*l + 1
def lower (l : Int) := 2*l - 1
def multiplicity (k : Int) := k + 1

/-!
**Counting theorem.** For a doublet the combined multiplicity is
`2(2l + 1)`, exactly the number of orbital projections times the
two spin choices.

**Proof.** The upper branch contains `2l + 2` states and the lower
branch contains `2l`. Their sum is `4l + 2`. The polynomial identity
extends to zero, where the lower count vanishes.
-/

theorem doubletCount (l : Int) :
    multiplicity (upper l) + multiplicity (lower l) = 2*(2*l+1) := by
  unfold multiplicity upper lower
  omega

/-!
## Energy shifts

Assume a perturbation `λ L·S` with one common coupling `λ` across
the orbital. Expanding `J² = (L + S)²` gives
`2 L·S = J² − L² − S²`. The squared magnitude for label `j` is
`j(j+1)`, and `s(s+1) = 3/4`. We can therefore work with an
integer coefficient `shift8 = 8 L·S`. The energy shift is this
coefficient times `λ/8`.
-/

def shift8 (l k : Int) := k*(k+2) - 4*l*(l+1) - 3

/-!
**Branch lemma.** The two coefficients are `4l` and `−4(l+1)`.

**Proof.** In the first branch the product `k(k+2)` expands to
`4l² + 8l + 3`. In the second it is `4l² − 1`. Subtracting
`4l² + 4l + 3` from each gives the claimed coefficients.
-/

theorem branchShifts (l : Int) :
    shift8 l (upper l) = 4*l ∧ shift8 l (lower l) = -4*(l+1) := by
  unfold shift8 upper lower
  grind

/-!
**Centroid theorem.** Counting every magnetic state once gives zero
total shift. Dividing by the positive state count then leaves the
initial mean energy unchanged.

**Proof.** The upper contribution is `(2l+2)4l = 8l(l+1)`.
The lower one is `2l(−4)(l+1) = −8l(l+1)`. These terms cancel for
every value of the common coupling.
-/

theorem zeroWeightedShift (l : Int) :
    multiplicity (upper l) * shift8 l (upper l) +
    multiplicity (lower l) * shift8 l (lower l) = 0 := by
  rw [(branchShifts l).1, (branchShifts l).2]
  unfold multiplicity upper lower
  grind

/-!
## Example — a p orbital

For `l = 1` the labels `k = 3, 1` give four and two states.
The shifts in units of `λ/8` are `4` and `−8`.
Thus `4·4 + 2·(−8) = 0`, whereas averaging just the two line
positions would give `(4−8)/2 = −2` in the same units.
-/

theorem pOrbital :
    multiplicity (upper 1) = 4 ∧ multiplicity (lower 1) = 2 ∧
    shift8 1 (upper 1) = 4 ∧ shift8 1 (lower 1) = -8 := by
  decide

/-!
## Exercise 1 — Identify an orbital

A complete doublet contains fourteen magnetic states for one species.
Determine `l` and both multiplicities.

**Hint.** Use the combined count before trying individual labels.

**Solution.** Solving `4l + 2 = 14` gives `l = 3`. The upper and
lower counts are respectively `2·3 + 2 = 8` and `2·3 = 6`.
-/

theorem identifyOrbital (l : Int)
    (h : multiplicity (upper l) + multiplicity (lower l) = 14) :
    l = 3 ∧ multiplicity (upper l) = 8 ∧ multiplicity (lower l) = 6 := by
  unfold multiplicity upper lower at *
  omega

/-!
## Exercise 2 — Recover the splitting

Find the signed upper-minus-lower energy difference in terms of `λ`
and `l`. When does its ordering reverse?

**Hint.** Subtract the shifts before restoring the unit `λ/8`.

**Solution.** The coefficient difference is
`4l − (−4(l+1)) = 4(2l+1)`. Hence the difference is
`λ(2l+1)/2`. For a physical doublet `2l+1` is positive, so changing
the sign of `λ` reverses the energy order. The words upper and lower
refer here to the angular momentum labels.
-/

theorem signedSplitting (l : Int) (hl : 1 ≤ l) :
    shift8 l (upper l) - shift8 l (lower l) = 4*(2*l+1) ∧
    0 < 2*l+1 := by
  rw [(branchShifts l).1, (branchShifts l).2]
  omega

/-!
## Scope

The proofs check state counting and the spectral coefficients under
the stated coupling rule. A measured line intensity can also depend
on populations and transition probabilities. The centroid here gives
equal weight to each magnetic state.
-/

end YearFour.NuclearModels

namespace YearFour.NuclearModels.Course

/-!
# 02 · A radius measured by a slope

## From a spherical distribution to a moment

Would the edge of a uniform ball coincide with its root mean square
radius? Let `R > 0` be the edge and write `u = r/R`. A shell has
volume proportional to `u² du`. The integral from zero to one of
`u²` is `1/3`, so the normalized weight is `3u² du`. Multiplication
by `r² = R²u²` changes the integral to `3R²/5`. This is the mean
square radius, with no square root needed yet.

Let `s` be squared momentum transfer in inverse length squared.
The normalized spherical form factor averages the kernel
`sin(r√s)/(r√s)` over the shells. Use its Taylor coefficients
`1 − r²s/6` through first order in `s`. Averaging gives the
linear approximation `F(s) = 1 − R²s/10`.

**Moment theorem.** The negative of six times the linear coefficient
equals the mean square radius. The linear approximation is normalized
at zero and its change over any step is the slope times that step.

**Proof.** Multiply `−R²/10` by `−6` to obtain `3R²/5`. At zero
the linear term disappears. Subtracting values at `s+h` and `s`
cancels both the constant and the term proportional to `s`.
-/

def ballMoment (r : Rat) := 3*r^2/5
def ballSlope (r : Rat) := -(r^2)/10
def linearForm (r s : Rat) := 1 + ballSlope r * s

theorem ballCalibration (r s h : Rat) :
    -6 * ballSlope r = ballMoment r ∧ linearForm r 0 = 1 ∧
    linearForm r (s+h) - linearForm r s = ballSlope r * h := by
  unfold linearForm ballSlope ballMoment
  grind

/-!
## Worked example

An edge of five length units gives slope `−25/10 = −5/2`.
The mean square radius is fifteen square units, less than the
squared edge radius of twenty-five because inner shells contribute.

## Exercise 3 · Scale the distribution

What happens to the slope and the second moment if every length
in the ball is doubled while total charge remains fixed?

**Hint.** The normalized shell weight only involves `u`.

**Solution.** Replacing `R` by `2R` multiplies `R²` by four.
Both the moment and the slope therefore quadruple. The constant
term stays one because the charge distribution is normalized.
-/

theorem doubledBall (r : Rat) :
    ballSlope (2*r) = 4*ballSlope r ∧
    ballMoment (2*r) = 4*ballMoment r ∧ linearForm (2*r) 0 = 1 := by
  unfold linearForm ballSlope ballMoment
  grind

/-!
## Scope

The polynomial checks use the stated shell integrals and expansion
coefficients. The linear expression is a local approximation near
zero transfer. At larger transfer, higher moments also matter.

# 03 · Traces that read out spacetime components

## The Clifford relation

A Dirac spinor in four dimensions has four complex components.
Its gamma matrices obey
`γᵘγᵛ + γᵛγᵘ = 2gᵘᵛ I`, with metric signature `(+ , − , − , −)`.
Here `I` is the four-dimensional identity. A trace sums diagonal
entries and is linear in its matrix argument.

**Trace theorem.** The trace of `γᵘγᵛ` is `4gᵘᵛ`.

**Proof.** For finite matrices `A,B`, summing `AᵢⱼBⱼᵢ` over both
indices gives the trace of `AB`. Exchanging the dummy indices and
commuting the scalar entries gives the trace of `BA`. Hence the
two traces on the left of the Clifford relation are equal. The
identity on the right has trace four. Calling the traces `x,y`
and the metric entry `g` gives `x+y = 8g` and `x=y`. Dividing
their sum by two proves the claim. Lean records the final scalar
implication, with both trace properties exposed as hypotheses.
-/

theorem gammaPairTrace (x y g : Rat) (hcyc : x = y) (hcl : x+y = 2*g*4) :
    x = 4*g := by
  grind

/-!
## Worked example

For the time matrix squared, `g = 1`, so the trace is four.
For two distinct coordinate matrices the metric entry vanishes
and the trace is zero. For a spatial matrix squared it is `−4`.

## Exercise 4 · Extract a vector component

Set `D = a γ⁰ + b γ¹ + c γ² + d γ³`. Find the trace of `D γ²`
and explain which index has been raised.

**Hint.** Use linearity before using the diagonal metric.

**Solution.** The four relevant pair traces are `0,0,−4,0`.
Only the third term survives, giving `−4c`. If `a,b,c,d` are the
covariant components of a vector, its upper component with index
two is `−c`. Thus a quarter of the trace recovers that component.
-/

theorem gammaReadout (a b c d t₀ t₁ t₂ t₃ : Rat)
    (h₀ : t₀ = 0) (h₁ : t₁ = 0) (h₂ : t₂ = -4) (h₃ : t₃ = 0) :
    (a*t₀ + b*t₁ + c*t₂ + d*t₃)/4 = -c := by
  rw [h₀, h₁, h₂, h₃]
  grind

/-!
## Scope

The scalar proof handles rational metric entries and coefficients.
It starts after the matrix identities have been traced. It does
not construct a representation of the full Clifford algebra.

# 04 · Power counting across spacetime dimensions

## The kinetic terms set the scale

Choose natural units with `ℏ = c = 1`. A derivative has mass
dimension one. The action is dimensionless, and the integration
measure in `d` spacetime dimensions has dimension `−d`. Each term
in the Lagrangian density must therefore have dimension `d`.

**Field dimension theorem.** A canonically normalized scalar has
dimension `(d−2)/2` and a Dirac field has dimension `(d−1)/2`.

**Proof.** The scalar kinetic term contains two fields and two
derivatives. If `b` is twice the scalar dimension, this contributes
`b+2`. The Dirac kinetic term has one derivative and two fields
of equal dimension, one of them conjugated. If `f` is twice the
Dirac dimension, it contributes `f+1`. Equating both sums to `d`
gives the stated dimensions. Doubled labels avoid rounding in odd
dimensions.
-/

theorem canonicalDimensions (d b f : Int) (hs : b+2 = d) (hf : f+1 = d) :
    b = d-2 ∧ f = d-1 ∧ f-b = 1 := by
  omega

/-!
## Worked example

In four dimensions the doubled labels are two and three. The
interaction of one scalar with a pair of fermions contributes
`1 + 3/2 + 3/2 = 4`, leaving a dimensionless coefficient.

## Exercise 5 · Locate the critical dimension

A scalar potential contains a quartic term. Find the dimension of
its coefficient and classify its sign for `d = 2,3,4,5`.

**Hint.** Four scalar factors together have dimension `2b`.

**Solution.** If the coefficient has dimension `w`, then
`w + 2(d−2) = d`. Thus `w = 4−d`, giving `2,1,0,−1` respectively.
The coefficient is marginal by engineering dimension at four.
It has negative dimension in every higher spacetime dimension.
-/

theorem quarticWeight (d b w : Int) (hb : b+2 = d) (hw : w+2*b = d) :
    w = 4-d ∧ (w < 0 ↔ d > 4) ∧ (w = 0 ↔ d = 4) := by
  omega

/-!
## Scope

These are canonical dimensions for the kinetic terms specified.
Power counting alone neither computes quantum corrections nor
settles nonperturbative behavior.

# 05 · What breaks a two-flavor symmetry

## Separating the common mass

Treat the light quark flavors as a column with components `x,y`.
Ignore electromagnetism and suppose the kinetic and strong
interaction terms act identically on both flavors. The mass
operator `M` multiplies the components by `u,d` respectively.
Write `I` for the identity and `T` for the map `(x,y) ↦ (x,−y)`.

**Decomposition theorem.** The mass operator is
`M = ((u+d)/2) I + ((u−d)/2) T`.

**Proof.** On the first component the two coefficients add to
`(u+d+u−d)/2 = u`. On the second the sign from `T` makes them
subtract, giving `(u+d−u+d)/2 = d`. Equality on arbitrary
components proves equality of the actions. The first term commutes
with every change of flavor basis.
-/

def averageMass (u d : Rat) := (u+d)/2
def splitMass (u d : Rat) := (u-d)/2

theorem flavorSplit (u d x y : Rat) :
    averageMass u d * x + splitMass u d * x = u*x ∧
    averageMass u d * y - splitMass u d * y = d*y := by
  unfold averageMass splitMass
  grind

/-!
## Worked example

For hypothetical masses three and five, the common part is four
and the splitting is minus one. Acting on `(2,1)` produces
`(8,4) + (−2,1) = (6,5)`, precisely the diagonal action.

## Exercise 6 · Find the obstruction

Let `J(x,y) = (−y,x)`. Determine when `M` commutes with `J` for
every input.

**Hint.** To prove necessity, test the first basis vector.

**Solution.** The actions `MJ` and `JM` give `(−uy,dx)` and
`(−dy,ux)`. With `x=1` and `y=0` equality requires `d=u`.
Conversely, equal masses make both components agree for every
input. A nonzero mass splitting therefore breaks this rotation.
-/

theorem flavorRotation (u d : Rat) :
    (∀ x y : Rat, -(u*y) = -(d*y) ∧ d*x = u*x) ↔ u = d := by
  constructor
  · intro h
    have h₁ := (h 1 0).2
    grind
  · intro h
    subst d
    exact fun _ _ => ⟨rfl, rfl⟩

/-!
## Scope

The calculation isolates the diagonal mass term on a rational
two-component space. Full isospin symmetry additionally requires
the rest of the dynamics to respect the flavor transformations.

# 06 · Conserved currents and local phase changes

## A closed three-link model

Place a real gauge potential `A,B,C` on oriented links from vertex
one to two, two to three and three back to one. The additive gauge
change with vertex values `x,y,z` adds `y−x, z−y, x−z` to the
respective links. A steady current with no sources or sinks has
the same value `j` on each link because every vertex has one
incoming and one outgoing link.

**Invariance theorem.** The circulation is unchanged. So is the
source coupling `j(A+B+C)`.

**Proof.** In the sum of the three increments each vertex value
appears once with each sign. The increment is zero. Multiplying
both circulations by the common current preserves equality. This
is a finite version of transferring a derivative from a gauge
parameter to the current in an action integral.
-/

theorem closedCurrent (A B C x y z j : Rat) :
    A+(y-x) + (B+(z-y)) + (C+(x-z)) = A+B+C ∧
    j*(A+(y-x)) + j*(B+(z-y)) + j*(C+(x-z)) = j*(A+B+C) := by
  grind

/-!
## Worked example

Starting at zero potential with vertex values `2,5,1` produces
link values `3,−4,1`. Their circulation vanishes. Their squared
sum, however, is `9+16+1 = 26`.

## Exercise 7 · Does current conservation suffice?

Add a term `w(A²+B²+C²)` to the coupling. Show that a nonzero
`w` spoils invariance even for a conserved current.

**Hint.** Start at zero potential and change just the second
vertex value by one.

**Solution.** The new links are `1,−1,0`. The current contribution
is still zero for arbitrary `j`. The new quadratic term is `2w`
while it originally vanished. Equality would force `w = 0`, so
this single change disproves invariance whenever `w ≠ 0`.
-/

def linkAction (w j A B C : Rat) := j*(A+B+C) + w*(A^2+B^2+C^2)

theorem quadraticObstruction (w j : Rat) (hw : w ≠ 0) :
    linkAction w j 1 (-1) 0 ≠ linkAction w j 0 0 0 := by
  unfold linkAction
  grind

/-!
## Scope

This finite model tests the logic of invariance under additive
link changes. It does not assert that a triangular graph describes
the propagating modes of a continuous gauge field.
-/

/-!
# 07 · The mean energy of a filled Fermi sphere

## Equal occupation does not mean equal radial weight

Assume a nonrelativistic ideal Fermi gas in three dimensions at
zero temperature. Each momentum state inside a sphere of radius
`P` is occupied with the same degeneracy. A shell between `p`
and `p+dp` carries weight proportional to `p² dp`. The overall
degeneracy and angular factors cancel in a normalized mean.

**Mean energy theorem.** With single-particle energy `p²/(2m)`
and surface energy `F=P²/(2m)`, the mean kinetic energy is `3F/5`.

**Proof.** Scale the momentum by `u=p/P` so that the energy is
`F u²`. The total radial weight is the integral of `u²` from
zero to one, giving `1/3`. The weighted energy is the integral of
`F u⁴` over the same interval, giving `F/5`. Division yields
`3F/5`. The following algebra uses precisely these two integral
values, with an unknown mean `K` defined by the weighted sum.
-/

theorem meanFermiEnergy (K F : Rat) (h : K*(1/3) = F/5) :
    K = 3*F/5 ∧ F-K = 2*F/5 := by
  grind

/-!
## Worked example

Set the surface energy to ten arbitrary units. The mean is six.
A guess of five would put too little weight near the outer surface,
where a radial step intersects more momentum states.

## Exercise 8 · Measure the spread

Find the variance of the kinetic energy in units of `F²`.

**Hint.** The squared energy contributes four powers of `u` before
the radial measure is included.

**Solution.** The weighted second moment is the integral of
`F²u⁶`, equal to `F²/7`. Divide by `1/3` to obtain `3F²/7`.
Subtracting the squared mean gives
`(3/7−9/25)F² = 12F²/175`. The nonzero variance for `F>0`
coexists with a sharply defined outer momentum.
-/

theorem fermiVariance (K S F : Rat)
    (h₁ : K*(1/3) = F/5) (h₂ : S*(1/3) = F^2/7) :
    S-K^2 = 12*F^2/175 := by
  rw [(meanFermiEnergy K F h₁).1]
  grind

/-!
## Scope

The integrals assume a continuum of occupied momenta and a
quadratic dispersion. The checked identities use the resulting
moment equations. Interactions and finite-temperature occupation
would change the radial averages.

# 08 · Competing interactions at a critical dimension

## Several couplings in one Lagrangian

A theory contains a real scalar `φ` and a Dirac field `ψ` in
`d` dimensions. Their canonical dimensions are `(d−2)/2` and
`(d−1)/2`. Consider both a Yukawa term `gφ ψ̄ψ` and an additional
term `hφ² ψ̄ψ`. Testing each term matters because the more
restrictive one controls whether the whole list passes the
nonnegative-dimension test.

**Power counting theorem.** Twice the dimension of `g` is `4−d`,
whereas the dimension of `h` is `3−d`. Both are nonnegative
exactly for `d ≤ 3`.

**Proof.** The fermion pair contributes `d−1`. One scalar consumes
`(d−2)/2` more, leaving `1−(d−2)/2` for `g`. Two scalars consume
`d−2`, leaving `1−(d−2)` for `h`. The two inequalities require
`d ≤ 4` and `d ≤ 3` simultaneously.
-/

theorem mixedWeights (d g₂ h : Int)
    (hg : g₂ + (d-2) + 2*(d-1) = 2*d)
    (hh : h + (d-2) + (d-1) = d) :
    g₂ = 4-d ∧ h = 3-d ∧ (0 ≤ g₂ ∧ 0 ≤ h ↔ d ≤ 3) := by
  omega

/-!
## Worked example

In four dimensions `g` is dimensionless but `h` has dimension
minus one. In three dimensions the two dimensions are one half
and zero respectively. The additional interaction changes which
dimensions pass this test.

## Exercise 9 · Introduce a sextic scalar interaction

Add `wφ⁶`. Determine its critical dimension and compare it with
that of a four-fermion term `f(ψ̄ψ)²`.

**Hint.** Double the dimensions of the elementary fields before
counting the factors.

**Solution.** Six scalars contribute `3(d−2)`, leaving
`w` with dimension `6−2d`. Four fermions contribute `2(d−1)`,
leaving `f` with dimension `2−d`. The sextic term is marginal
at three dimensions, the four-fermion term at two. They pass
the nonnegative-dimension test together only for `d ≤ 2`.
-/

theorem higherWeights (d w f : Int)
    (hw : w+3*(d-2) = d) (hf : f+2*(d-1) = d) :
    w = 6-2*d ∧ f = 2-d ∧ (0 ≤ w ∧ 0 ≤ f ↔ d ≤ 2) := by
  omega

/-!
## Scope

These are tree-level engineering dimensions. Passing a power
counting test does not guarantee that a proposed interaction list
contains all counterterms allowed by its symmetries.
-/

end YearFour.NuclearModels.Course

namespace YearFour.NuclearModels.Workshop

/-!
# 09 · Workshop on identical particles and isospin

A symmetry can force a channel to vanish or relate different
channels without fixing their overall strength. Use exact isospin
and ignore electromagnetic effects and small mass differences.

## Worked example

For two spinless particles with negative intrinsic parities the
product of intrinsic parities is positive. A relative orbital state
with label `l=1` contributes `(−1)¹=−1`. The pair then has negative
parity even though the product of intrinsic parities is positive.

## Exercise 10 · A vector state and two neutral pions

A parent of spin one would decay into two identical neutral pions.
Each pion has spin zero. Test whether a relative orbital state can
satisfy angular momentum conservation and Bose symmetry together.

**Hint.** Exchanging the two pions reverses their relative position.
A spherical harmonic of degree `l` acquires the factor `(−1)^l`.

**Solution.** The two spins combine to zero, so all the final angular
momentum must be orbital. Conservation forces `l=1`. The internal
state of two neutral pions is symmetric. The spatial state must
therefore be symmetric as well, requiring `l` even. The two
conditions are incompatible. No choice of energy can resolve
this symmetry conflict.
-/

theorem identicalNeutralPair :
    ¬ ∃ l : Nat, l = 1 ∧ l % 2 = 0 := by
  omega

/-!
## Exercise 11 · Which nucleon channels must agree?

For fixed spatial and spin labels let the scattering operator act
with real amplitudes `t` and `s` on the isospin triplet and singlet.
Compare like pairs with the ordered proton-neutron elastic channel.
Does isospin symmetry make all three intensities equal?

**Hint.** Each like pair is a pure triplet. The ordered mixed pair
has equal squared overlaps with the two isospin sectors.

**Solution.** A proton pair and a neutron pair both return with
amplitude `t`. Projecting the mixed state back onto itself gives
`(t+s)/2`. Its intensity equals `t²` exactly when
`(s−t)(s+3t)=0`, obtained by multiplying by four and factoring.
For `t=1,s=0` the mixed intensity is one quarter, so equality is
not required. The second root represents equal magnitude with
opposite amplitude sign.
-/

theorem mixedIsospin (t s : Rat) :
    ((t+s)/2)^2 = t^2 ↔ s = t ∨ s = -3*t := by
  have hf : ((t+s)/2)^2 - t^2 = (s-t)*(s+3*t)/4 := by grind
  grind

theorem unlikeWitness : (((1+0)/2 : Rat)^2 = 1/4) ∧ (1/4 : Rat) ≠ 1^2 := by
  grind

/-!
## Exercise 12 · Predict the two-pion charge fractions

An isospin-zero source produces two pions in an even orbital state.
The normalized isospin singlet has three ordered charge terms
`|+−⟩, |−+⟩, |00⟩` with equal coefficient magnitudes and relative
signs `+, +, −`. Find the charged and neutral fractions among these
two-pion events.

**Hint.** Distinguish the two momentum labels before grouping
events by observed charges.

**Solution.** Each orthogonal ordered term has a common probability
`w`. Normalization gives `3w=1`. The first two terms both count
as one positive and one negative pion, hence the charged fraction
is `2w=2/3`. The neutral fraction is `w=1/3`. The identical neutral
pair already occupies one of the three normalized basis states,
so there is no further division by two.
-/

theorem pionFractions (w : Rat) (hn : w+w+w=1) :
    w+w = 2/3 ∧ w = 1/3 ∧ (w+w)+w = 1 := by
  grind

/-!
## Scope

The formal checks start from the given angular momentum and
isospin rules. The fractions assume degenerate pion masses and
equal phase space. The mixed-channel model uses real amplitudes
and explicitly ordered outgoing labels.
-/

end YearFour.NuclearModels.Workshop
