import Std

/-!
**The Standard Model**

Use charges and transformations to constrain particle interactions.

**Starting point.** A symmetry is a transformation preserving a stated law. A representation assigns transformations to the components of a field. A multiplet groups components transformed into one another.

**Route.** Charges and transformation laws. Then explore consistency and interactions.
-/

namespace YearFour.StandardModel

/-!
# 01 · How a neutral lepton constrains quark charges

In an electroweak doublet the two charges differ by one elementary
charge. Their absolute values carry extra information. We will see
how the neutral member of the lepton doublet and one consistency
condition together determine the quark charges.

## A common integer scale

Use the convention `Q = T₃ + Y` for electric charge in units of
the positive elementary charge. The weak isospin component `T₃`
is `+1/2` for the upper member of a left-handed doublet and
`−1/2` for the lower. Both members share the same hypercharge `Y`.

Let `y = 6Y` and measure electric charge in sixths, so `Q₆ = 6Q`.
The two members have integer charges `y+3` and `y−3` in this
scale. Denote the quark and lepton doublet hypercharges in the
same scale by `q` and `l`.
-/

def upper (y : Int) := y + 3
def lower (y : Int) := y - 3

/-!
**Doublet lemma.** The upper charge exceeds the lower by six units,
and their sum is twice the scaled hypercharge.

**Proof.** Subtraction removes `y` and leaves `3 − (−3) = 6`.
Addition cancels the two isospin contributions, leaving `2y`.
-/

theorem doublet (y : Int) :
    upper y - lower y = 6 ∧ upper y + lower y = 2*y := by
  unfold upper lower
  omega

/-!
## One generation

Take three colors of one quark doublet and one colorless lepton
doublet. A gauge anomaly is a quantum obstruction to a classical
gauge symmetry. We impose the mixed weak-isospin and hypercharge
anomaly cancellation condition `3q + l = 0` as a physical input.
Its coefficient counts each quark color once.
-/

def mixed (q l : Int) := 3*q + l

/-!
**Charge theorem.** If the upper lepton is neutral and the mixed
coefficient vanishes, the hypercharges are uniquely `q = 1` and
`l = −3` in the chosen scale.

**Proof.** Neutrality gives `l + 3 = 0`, hence `l = −3`.
The mixed condition reduces to `3q − 3 = 0`, fixing `q = 1`.
Conversely the pair `(1,−3)` satisfies both equations directly.
-/

theorem uniqueAssignment (q l : Int) :
    (upper l = 0 ∧ mixed q l = 0) ↔ (q = 1 ∧ l = -3) := by
  unfold upper mixed
  omega

/-!
## Example — reading the charges

The upper and lower quarks have charges `4/6 = 2/3` and
`−2/6 = −1/3`. The lepton charges are zero and `−6/6 = −1`.
These are charges for individual particles. Color multiplicity
enters the consistency condition, without changing a particle's
charge.
-/

theorem generation :
    upper 1 = 4 ∧ lower 1 = -2 ∧ upper (-3) = 0 ∧ lower (-3) = -6 := by
  decide

/-!
## A second consistency test

For each charged particle include a right-handed weak singlet with
the same electric charge. Its isospin is zero, so its scaled
hypercharge equals its scaled electric charge. Omit a right-handed
neutrino. The cubic coefficient sums the cubes of the left-handed
hypercharges and subtracts those of the right-handed fields.

The two quarks in each of three colors give six left-handed fields,
and the two leptons give two. On the right there are three copies
of each quark and one charged lepton.
-/

def cubic (q l : Int) :=
  6*q^3 + 2*l^3 - 3*(upper q)^3 - 3*(lower q)^3 - (lower l)^3

/-!
**Factorization lemma.** The cubic coefficient equals
`(l+3)³ − 54(3q+l)`.

**Proof.** Since `(q+3)³ + (q−3)³ = 2q³ + 54q`, the net quark
contribution is `−162q`. The lepton contribution is
`2l³ − (l−3)³ = l³ + 9l² − 27l + 27 = (l+3)³ − 54l`.
Combining these expressions gives the identity.
-/

theorem cubicIdentity (q l : Int) :
    cubic q l = (upper l)^3 - 54 * mixed q l := by
  unfold cubic upper lower mixed
  grind

/-!
## Exercise 1 — Two three-quark states

Using the charge theorem, find the charges of the combinations
`uud` and `udd`, where `u` and `d` denote the two doublet members.

**Hint.** Sum the scaled charges before dividing by six.

**Solution.** The first sum is `4 + 4 − 2 = 6` and the second
is `4 − 2 − 2 = 0`. Their physical charges are therefore `+1`
and zero, respectively.
-/

theorem threeQuarkCharges (q l : Int) (hn : upper l = 0) (hm : mixed q l = 0) :
    2 * upper q + lower q = 6 ∧ upper q + 2 * lower q = 0 := by
  have h := (uniqueAssignment q l).mp ⟨hn, hm⟩
  rw [h.1]
  decide

/-!
## Exercise 2 — Test the cubic coefficient

Does the assignment derived from neutrality and the mixed condition
also cancel the cubic coefficient?

**Hint.** Use the factorization lemma. There is no need to evaluate
seven separate singlet contributions.

**Solution.** The first term is the cube of the neutral lepton
charge, hence zero. The second is a multiple of the vanishing
mixed coefficient. The cubic coefficient is therefore zero too.
-/

theorem cubicCancellation (q l : Int) (hn : upper l = 0) (hm : mixed q l = 0) :
    cubic q l = 0 := by
  rw [cubicIdentity, hn, hm]
  decide

/-!
## Scope

Lean checks the consequences of the stated representation content,
charge relation and anomaly coefficients. Deriving the coefficients
from quantum gauge theory is outside this algebraic model. Additional
charged fields could change the two consistency equations.
-/

end YearFour.StandardModel

namespace YearFour.StandardModel.Course

/-!
# 02 · An invariant made from two spinors

## An alternating contraction

A left-handed two-component spinor transforms by a complex matrix
of determinant one. To see why an antisymmetric tensor is useful,
restrict the entries to rational numbers. Set
`[u,v] = u₁v₂−u₂v₁`. The bracket changes sign when the two
arguments are exchanged. We use ordinary commuting components.

**Spinor theorem.** Applying the same matrix `M` to both spinors
multiplies the bracket by `det M`. In particular determinant-one
transformations preserve it.

**Proof.** Let the rows of `M` be `(a,b)` and `(c,d)`.
For `u=(x,y)` and `v=(z,w)` the transformed bracket is
`(ax+by)(cz+dw)−(cx+dy)(az+bw)`. The terms containing `xz`
and `yw` cancel. The remaining coefficients of `xw` and `yz`
are `ad−bc` and `bc−ad` respectively. Factoring out the first
gives precisely the determinant rule.
-/

def spinBracket (x y z w : Rat) := x*w-y*z

theorem spinorDeterminant (a b c d x y z w : Rat) :
    spinBracket (a*x+b*y) (c*x+d*y) (a*z+b*w) (c*z+d*w) =
      (a*d-b*c) * spinBracket x y z w := by
  unfold spinBracket
  grind

/-!
## Worked example

The shear `(x,y) ↦ (x+2y,y)` has determinant one.
The spinors `(1,2)` and `(3,1)` have bracket `−5`.
After the shear they become `(5,2)` and `(5,1)`, again giving
`5−10 = −5`. Individual components need not stay fixed.

## Exercise 3 · Shift a spinor

Replace `v` by `v+ku` while keeping `u` fixed. Prove that this
operation cannot change the bracket.

**Hint.** Expand the extra part and use commuting components.

**Solution.** The extra part is `k(xy−yx)` and therefore zero.
In particular the bracket with a parallel spinor vanishes, since
the bracket with the zero spinor is zero.
-/

theorem spinorShift (x y z w k : Rat) :
    spinBracket x y (z+k*x) (w+k*y) = spinBracket x y z w ∧
    spinBracket x y (k*x) (k*y) = 0 := by
  unfold spinBracket
  grind

/-!
## Scope

The proof concerns commuting spinor wave functions. Products of
fermion fields require graded signs. The rational case isolates
the determinant identity from the complex Lorentz representation.

# 03 · Noncommuting generators in a doublet

## Why a matrix-valued symmetry differs from a single charge

Consider the complexified weak-isospin algebra in its two-component
representation. Work on rational columns to display the simplest
generators. Let `E(x,y)=(y,0)` raise the lower basis state and
`F(x,y)=(0,x)` lower the upper one. Define `H(x,y)=(x,−y)`.
The generator of the third component is `H/2`. We use
`[A,B]u=A(Bu)−B(Au)`.

**Generator theorem.** The commutator `[E,F]` equals `H`.

**Proof.** First lowering and then raising maps an arbitrary
column to `(x,0)`. Reversing the order gives `(0,y)`.
The difference is `(x,−y)`. This is a nonzero generator of the
same algebra. Products of scalar charges would commute.
-/

abbrev Doublet := Rat × Rat
def upMap (p : Doublet) : Doublet := (p.2, 0)
def downMap (p : Doublet) : Doublet := (0, p.1)
def diagonal (p : Doublet) : Doublet := (p.1, -p.2)
def difference (p q : Doublet) : Doublet := (p.1-q.1, p.2-q.2)
def comm (A B : Doublet → Doublet) (p : Doublet) :=
  difference (A (B p)) (B (A p))

theorem raisingLowering (p : Doublet) :
    comm upMap downMap p = diagonal p := by
  apply Prod.ext <;> simp only [comm, difference, upMap, downMap, diagonal] <;> grind

/-!
## Worked example

On `(2,3)` the two orders give `(2,0)` and `(0,3)`.
Their difference `(2,−3)` separates the basis directions by
opposite eigenvalues. Dividing by two gives the weights
`+1/2` and `−1/2`.

## Exercise 4 · The charge carried by a raising map

Calculate `[H,E]`. How much does the third component change
when `E` maps the lower state to the upper one?

**Hint.** Compare `H(y,0)` with `E(x,−y)`.

**Solution.** The two results are `(y,0)` and `(−y,0)`.
Their difference is `(2y,0)=2E(x,y)`. With generator `H/2`
the commutator equals `E`, corresponding to one unit of change.
-/

theorem weightOfRaising (p : Doublet) :
    comm diagonal upMap p = (2*p.2, 0) := by
  apply Prod.ext <;> simp only [comm, difference, diagonal, upMap] <;> grind

/-!
## Scope

These matrices exhibit the raising and lowering algebra. They
are generators in a complexified basis. Individual raising maps
are not finite unitary gauge transformations.

# 04 · A continuous family of scalar vacua

## Separating the radial and tangential directions

Take two real scalar components and a potential
`V(x,y) = λ(x²+y²−v²)²` with `λ>0` and `v>0`. Every point
with `x²+y²=v²` has zero potential, a global minimum because
a square is nonnegative. Choose the representative `(v,0)`.

**Fluctuation theorem.** A radial displacement `h` gives
`λh²(2v+h)²`. A displacement `h` along the straight tangent
line gives only `λh⁴`.

**Proof.** Along the radius, `(v+h)²−v² = h(2v+h)`.
Along the tangent, `v²+h²−v² = h²`. Squaring these expressions
gives the two potentials. Thus the radial expansion contains a
quadratic term `4λv²h²`, while the tangential expansion starts
at fourth order. An exact motion on the circle costs no potential
energy at all.
-/

def scalarEnergy (coupling v x y : Rat) := coupling*(x^2+y^2-v^2)^2

theorem directionalEnergy (coupling v h : Rat) :
    scalarEnergy coupling v (v+h) 0 = coupling*h^2*(2*v+h)^2 ∧
    scalarEnergy coupling v v h = coupling*h^4 := by
  unfold scalarEnergy
  grind

/-!
## Worked example

For `λ=1` and `v=5` the points `(5,0)` and `(3,4)` both have
zero energy. A unit radial step from the first costs 121 and a
unit tangent step costs one. The tangent line eventually leaves
the circle, which explains its nonzero cost.

## Exercise 5 · Remove odd powers

Average the potential at equal positive and negative radial
displacements. Subtract the tangential cost. What remains?

**Hint.** The cubic terms have opposite signs.

**Solution.** The radial energies are
`λ(4v²h² ± 4vh³ + h⁴)`. Their average removes the cubic term.
The final subtraction removes `λh⁴` and leaves `4λv²h²`, the
quadratic response at the chosen vacuum.
-/

theorem symmetricResponse (coupling v h : Rat) :
    (scalarEnergy coupling v (v+h) 0 + scalarEnergy coupling v (v-h) 0)/2 -
      scalarEnergy coupling v v h = 4*coupling*v^2*h^2 := by
  unfold scalarEnergy
  grind

/-!
## Scope

The example treats a two-component potential at the classical
level. The full Higgs doublet has more components and its gauge
interactions change the interpretation of the tangential modes.

# 05 · Why one neutral gauge mode stays massless

## The neutral mass matrix

Let `g,h` denote the weak-isospin and hypercharge couplings.
Assume at least one coupling is nonzero so both modes have a direction.
Once a scalar chooses a nonzero vacuum value, assume that the
neutral quadratic mass term is proportional to
`(gW−hB)²`. Removing the common positive factor, the corresponding
matrix has rows `(g²,−gh)` and `(−gh,h²)`. The components `W,B`
refer to the two neutral gauge directions.

**Mode theorem.** The direction `(h,g)` has zero eigenvalue.
The orthogonal direction `(g,−h)` has eigenvalue `g²+h²`.

**Proof.** Acting on any pair `(x,y)` gives
`(g,−h)(gx−hy)`. For the first direction the factor is
`gh−hg = 0`. For the second it is `g²+h²`. Their scalar product
is zero. If the couplings do not both vanish, these vectors form
a basis. The massless combination is the photon direction.
-/

def neutralFirst (g h x y : Rat) := g^2*x-g*h*y
def neutralSecond (g h x y : Rat) := -(g*h*x)+h^2*y

theorem neutralModes (g h : Rat) :
    neutralFirst g h h g = 0 ∧ neutralSecond g h h g = 0 ∧
    neutralFirst g h g (-h) = (g^2+h^2)*g ∧
    neutralSecond g h g (-h) = (g^2+h^2)*(-h) ∧ h*g+g*(-h) = 0 := by
  unfold neutralFirst neutralSecond
  grind

/-!
## Worked example

Use the illustrative pair `g=4,h=3`. The two directions
`(3,4)` and `(4,−3)` have length five. The nonzero eigenvalue
of the reduced matrix is 25. The overall vacuum scale would
convert this into a squared mass.

## Exercise 6 · Reconstruct the original fields

Define unnormalized combinations `A=hW+gB` and `Z=gW−hB`.
Recover the original fields up to a common factor.

**Hint.** Combine the new fields to cancel one old field at a time.

**Solution.** Form `hA+gZ`. Its two cross terms involving `B`
cancel and its value is `(g²+h²)W`. Likewise `gA−hZ` gives
`(g²+h²)B`. Division is valid whenever at least one real coupling
is nonzero.
-/

theorem recoverNeutralFields (g h W B : Rat) :
    h*(h*W+g*B) + g*(g*W-h*B) = (g^2+h^2)*W ∧
    g*(h*W+g*B) - h*(g*W-h*B) = (g^2+h^2)*B := by
  grind

/-!
## Scope

The quadratic form is the physical input. This calculation
diagonalizes the neutral sector at tree level and leaves the
common mass scale symbolic.

# 06 · Flavor mixing and cancellation between intermediate states

## A two-generation model

The weak interaction can couple a given flavor to several mass
eigenstates. Use orthogonal rows `(c,s)` and `(−s,c)` with
`c²+s²=1` as a real two-generation mixing matrix. Suppose each
intermediate state contributes a response `f` or `g`, multiplied
by the entries connecting the incoming and outgoing flavors.

**Cancellation theorem.** The off-diagonal response is
`cs(g−f)`. A common shift of both responses has no effect.

**Proof.** The first intermediate state gives `−cs f`. The
second gives `sc g`. Factoring `cs` produces the difference.
Adding a constant `t` to both values changes that difference by
`t−t = 0`. In particular equal responses cancel even with nonzero
mixing. This is the algebra underlying flavor cancellation.
-/

def transition (c s f g : Rat) := c*(-s)*f+s*c*g
def diagonalOne (c s f g : Rat) := c^2*f+s^2*g
def diagonalTwo (c s f g : Rat) := s^2*f+c^2*g

theorem commonShift (c s f g t : Rat) :
    transition c s f g = c*s*(g-f) ∧
    transition c s (f+t) (g+t) = transition c s f g := by
  unfold transition
  grind

/-!
## Worked example

For `c=4/5`, `s=3/5` and responses two and seven, the mixed
response is `(12/25)·5 = 12/5`. Replacing the responses by
102 and 107 gives the very same result. The absolute baseline
has dropped out.

## Exercise 7 · Where does the common part go?

Compute the sum of the two diagonal responses. How does it change
when both intermediate responses increase by `t`?

**Hint.** Collect the coefficients of `f` and `g` separately.

**Solution.** The first diagonal entry is `c²f+s²g` and the
other is `s²f+c²g`. The sum equals `(c²+s²)(f+g) = f+g`.
The shifted sum is `f+g+2t`. The common part survives in the
trace even though it cancels from the transition.
-/

theorem mixedTrace (c s f g t : Rat) (hn : c^2+s^2 = 1) :
    diagonalOne c s f g + diagonalTwo c s f g = f+g ∧
    diagonalOne c s (f+t) (g+t) + diagonalTwo c s (f+t) (g+t) = f+g+2*t := by
  unfold diagonalOne diagonalTwo
  grind

/-!
## Scope

The two-generation real matrix captures orthogonality and response
differences. Three generations permit a complex phase, and actual
transition rates require dynamics beyond these mixing weights.
-/

/-!
# 07 · Boosts mix translation generators

## A small representation of spacetime symmetry

Work in one space and one time dimension. Drop the conventional
factor of `i` and let the translation generators on functions be
`T=∂ₜ` and `P=∂ₓ`. Choose boost generator `K=x∂ₜ+t∂ₓ`.
For `f=a+bt+cx`, store the three coefficients `(a,b,c)`.
Then `Tf=b`, `Pf=c` and `Kf=ct+bx`. All three operators
preserve this space of affine functions.
-/

structure Affine where
  constant : Rat
  time : Rat
  space : Rat

def timeMove (f : Affine) : Affine := ⟨f.time,0,0⟩
def spaceMove (f : Affine) : Affine := ⟨f.space,0,0⟩
def boostMap (f : Affine) : Affine := ⟨0,f.space,f.time⟩
def affineBracket (A B : Affine → Affine) (f : Affine) : Affine :=
  let u := A (B f)
  let v := B (A f)
  ⟨u.constant-v.constant,u.time-v.time,u.space-v.space⟩

/-!
**Commutator theorem.** With `[A,B]=AB−BA` we obtain
`[T,K]=P`, `[P,K]=T` and `[T,P]=0`.

**Proof.** Differentiating `Kf` in time extracts `c` and
differentiating it in space extracts `b`. The reverse orders
give zero because the boost generator kills constants. Two
successive translations also kill any affine function. Subtracting
the orders gives exactly the three claimed identities.
-/

theorem affinePoincare (f : Affine) :
    affineBracket timeMove boostMap f = spaceMove f ∧
    affineBracket spaceMove boostMap f = timeMove f ∧
    affineBracket timeMove spaceMove f = (⟨0,0,0⟩ : Affine) := by
  simp [affineBracket, timeMove, spaceMove, boostMap]
  grind

/-!
## Worked example

For `f=1+2t−3x` the boost gives `−3t+2x`. The time derivative
is minus three. Boosting the constant time derivative of `f`
gives zero, so their commutator equals the spatial derivative.

## Exercise 8 · Find the null directions

What does `K` do to `t+x` and `t−x`? What does `K²` do to
an arbitrary affine function?

**Hint.** The two linear coefficients exchange positions.

**Solution.** Their exchange fixes `(1,1)` and negates `(1,−1)`.
The eigenvalues on the two null coordinates are plus and minus
one. Two exchanges return the original linear coefficients, but
the constant has already vanished at the first step.
-/

theorem boostDirections (f : Affine) :
    boostMap ⟨0,1,1⟩ = ⟨0,1,1⟩ ∧
    boostMap ⟨0,1,-1⟩ = ⟨0,-1,1⟩ ∧
    boostMap (boostMap f) = ⟨0,f.time,f.space⟩ := by
  exact ⟨rfl,rfl,rfl⟩

/-!
## Scope

This checks the translation and boost brackets in a finite
invariant subspace. The full Poincaré algebra also contains spatial
rotations and more boost directions. The sign convention is
fixed by the differential operators above.

# 08 · A length scale from competing energies

## A simplified model of confinement

To understand how a characteristic size can emerge, let a positive
separation `r` carry idealized energy `E(r)=A/r+Br` with
`A,B>0`. The first term models the momentum cost of localization
and the second is a linear confining energy. Assume there is a
positive reference length `s` with `A=Bs²`.

**Minimum theorem.** The energy difference satisfies
`r(E(r)−2Bs)=B(r−s)²`. The minimum occurs uniquely at `r=s`.

**Proof.** Multiplying the defining energy by `r` gives
`A+Br²`. Substitute `A=Bs²` and subtract `2Brs`. Factoring
the square proves the identity. Since `B` and `r` are positive,
the energy difference cannot be negative. It vanishes only at
`r=s`. At that point each original term contributes `Bs`.
-/

theorem confinementSquare (A B r s E : Rat)
    (hs : A = B*s^2) (he : r*E = A+B*r^2) :
    r*(E-2*B*s) = B*(r-s)^2 := by
  grind

/-!
## Worked example

Choose `A=12` and `B=3`. The balancing length is two and the
minimum energy is twelve. At lengths one and four the energies
are both fifteen. Equal energies can occur at different distances
on opposite sides of the minimum.

## Exercise 9 · Explain the equal energies

Suppose two distinct positive separations `r,t` have the same
energy. Show that their product is the squared balancing length.

**Hint.** Eliminate the common energy by cross multiplication.

**Solution.** Multiply `rE=A+Br²` by `t` and `tE=A+Bt²` by
`r`. Subtracting gives `(r−t)(Brt−A)=0`. Since `r≠t`, the
second factor vanishes. With `A=Bs²` and `B≠0`, cancellation
gives `rt=s²`.
-/

theorem equalEnergyRadii (A B r t s E : Rat) (hs : A = B*s^2)
    (hr : r*E = A+B*r^2) (ht : t*E = A+B*t^2)
    (hd : r ≠ t) (hb : B ≠ 0) : r*t = s^2 := by
  have h : (r-t)*(B*(r*t-s^2)) = 0 := by
    calc
      _ = t*(A+B*r^2) - r*(A+B*t^2) := by rw [hs]; grind
      _ = 0 := by rw [← hr, ← ht]; grind
  grind

/-!
## Scope

The model illustrates scaling and balance with a positive linear
potential. It omits spin, running couplings and field dynamics.
The checked algebra uses the multiplied energy equations and
the assumed balancing scale.
-/

end YearFour.StandardModel.Course

namespace YearFour.StandardModel.Workshop

/-!
# 09 · Workshop on allowed interactions

A gauge-invariant interaction must carry zero total hypercharge.
For an Abelian symmetry the charges add under multiplication and
reverse sign under conjugation. We use `Q=T₃+Y` throughout.

## Worked example

A scalar doublet with hypercharge `1/2` has electric charges
`1/2+1/2=1` and `−1/2+1/2=0`. A vacuum pointing along the
second component is therefore neutral under the electric generator.

## Exercise 10 · Fit the singlets to the doublet

Let a left-handed quark doublet have hypercharge `q`. The scalar
doublet has hypercharge `h` and its conjugate has `−h`. The
down-type interaction contains the conjugated quark doublet,
the scalar and a right-handed singlet of charge `d`. The up-type
interaction uses the conjugate scalar and a singlet of charge `u`.
Determine `u,d` and check the mixed color condition.

**Hint.** The conjugated quark doublet contributes `−q` in both
products.

**Solution.** Neutrality gives `−q+h+d=0` and `−q−h+u=0`.
Hence `d=q−h` and `u=q+h`. Adding gives `u+d=2q`, precisely
the color condition after removing a common group factor. For
`q=1/6,h=1/2` the singlet charges are `2/3` and `−1/3`.
-/

theorem singletHypercharges (q h u d : Rat)
    (hd : -q+h+d=0) (hu : -q-h+u=0) :
    u = q+h ∧ d = q-h ∧ 2*q-u-d = 0 := by
  grind

/-!
## Exercise 11 · Restore a right-handed neutrino

Suppose a lepton doublet has hypercharge `l` and two right-handed
singlets have charges `l+h,l−h`. Use the analogous quark charges
from the previous exercise. Factor the difference of left and
right cubic charge sums, counting three quark colors.

**Hint.** Expand `(x+h)³+(x−h)³` before combining the sectors.

**Solution.** A single doublet with its two singlets contributes
`2x³−(x+h)³−(x−h)³=−6xh²`. One lepton doublet and three quark
copies therefore contribute `−6h²(l+3q)`. This vanishes whenever
the mixed weak condition `l+3q=0` holds, for every value of `h`.
-/

def cubicPair (x h : Rat) := 2*x^3-(x+h)^3-(x-h)^3

theorem completeGeneration (l q h : Rat) :
    cubicPair l h + 3*cubicPair q h = -6*h^2*(l+3*q) ∧
    (l+3*q = 0 → cubicPair l h + 3*cubicPair q h = 0) := by
  unfold cubicPair
  grind

/-!
## Exercise 12 · Find the undetermined direction

Shift all quark hypercharges by `b/3` and all lepton hypercharges
by `−b`, keeping the scalar charge fixed at `1/2`. Does the mixed
condition change? What further condition selects `b=0` if the
initial lepton doublet has charge `−1/2`?

**Hint.** Track the right-handed neutrino hypercharge `l+h`.

**Solution.** The shifts in `l+3q` cancel. The right-handed
neutrino originally has charge zero. After the shift it has
`−1/2−b+1/2=−b`. Requiring it to remain neutral fixes `b=0`.
This example exhibits a continuous freedom in the anomaly equations
when neutral-singlet behavior is left unspecified.
-/

theorem shiftedGeneration (l q b : Rat) :
    (l-b)+3*(q+b/3) = l+3*q ∧
    ((-1/2 : Rat)-b+1/2 = 0 ↔ b = 0) := by
  grind

/-!
## Scope

One generation with a right-handed neutrino and the specified
Yukawa terms is assumed in the last two problems. The calculations
test a family of assignments and do not classify all possible
chiral matter representations.
-/

end YearFour.StandardModel.Workshop
