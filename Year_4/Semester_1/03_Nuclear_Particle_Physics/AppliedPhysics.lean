import Std

/-!
**Quantum Methods for Nuclear Physics**

Use a small set of quantum states to reason about observations.

**Starting point.** A state vector lists amplitudes relative to chosen basis states. Squaring their magnitudes gives probabilities in that basis after normalization. An observable is represented by a self-adjoint operator.

**Route.** Measurement and operations. Then explore confinement, dynamics and coupling.
-/

namespace YearFour.AppliedPhysics

/-!
# 01 · Measuring a two-state quantum system

Two states can produce the same counts along one axis yet be easy to
distinguish along another. A spin doublet provides a minimal model in
which that difference is visible by exact arithmetic.

## Two measurement bases

Take a pure state `a|↑⟩ + b|↓⟩`. We restrict to real rational
amplitudes with `a² + b² = 1`. A measurement of spin along the
vertical axis has outcomes labeled `+1` and `−1`, in units of `ℏ/2`.
By the Born rule their probabilities are `a²` and `b²`. The mean
outcome is their difference, which we call `zMean`.

Along the transverse axis assume the orthonormal states
`(|↑⟩ + |↓⟩)/√2` and `(|↑⟩ − |↓⟩)/√2`. Squaring the overlaps
removes the square roots and gives the following probabilities.
-/

def zMean (a b : Rat) := a^2 - b^2
def xPlus (a b : Rat) := (a+b)^2 / 2
def xMinus (a b : Rat) := (a-b)^2 / 2
def xMean (a b : Rat) := xPlus a b - xMinus a b

/-!
**Normalization lemma.** The transverse probabilities sum to one.

**Proof.** Adding the two squared numerators cancels their mixed
terms. The sum becomes `(2a² + 2b²)/2 = 1` by normalization.
-/

theorem xTotal (a b : Rat) (h : a^2 + b^2 = 1) :
    xPlus a b + xMinus a b = 1 := by
  unfold xPlus xMinus
  grind

/-!
**Interference lemma.** The transverse mean is `2ab`.

**Proof.** Subtraction cancels the diagonal terms this time. The
remaining numerator is `2ab − (−2ab) = 4ab`. Division by two gives
the result, including the sign of the product.
-/

theorem xInterference (a b : Rat) : xMean a b = 2*a*b := by
  unfold xMean xPlus xMinus
  grind

/-!
## Predicting one measurement from the other

**Theorem.** The two means lie on the circle `x² + z² = 1`.

**Proof.** Insert `x = 2ab` and `z = a² − b²`. Their squared sum
is `4a²b² + a⁴ − 2a²b² + b⁴ = (a² + b²)²`, equal to one.
This fixes the magnitude of the transverse mean once the vertical
mean is known. Its sign still contains physical information.
-/

theorem meanCircle (a b : Rat) (h : a^2 + b^2 = 1) :
    (xMean a b)^2 + (zMean a b)^2 = 1 := by
  rw [xInterference]
  unfold zMean
  grind

/-!
## Example — almost certain along the transverse axis

For `a = 3/5` and `b = 4/5` the squared amplitudes add to
`9/25 + 16/25 = 1`. The vertical mean is `−7/25`. The transverse
probabilities are `(7/5)²/2 = 49/50` and `(−1/5)²/2 = 1/50`.
A count near unit probability is compatible with a small mean in
the original basis.
-/

theorem threeFourState :
    (3/5 : Rat)^2 + (4/5 : Rat)^2 = 1 ∧
    zMean (3/5) (4/5) = -7/25 ∧
    xPlus (3/5) (4/5) = 49/50 ∧ xMinus (3/5) (4/5) = 1/50 := by
  unfold zMean xPlus xMinus
  grind

/-!
## Exercise 1 — Reverse a relative sign

Change only the second amplitude from `b` to `−b`. Which predictions
survive, and which exchange places?

**Hint.** Compare the sum and difference of the new amplitudes.

**Solution.** Squaring `−b` leaves the vertical probabilities
unchanged. The new sum is `a−b`, and the new difference is `a+b`.
Thus the two transverse probabilities exchange places. In the
example this changes the chance of outcome `+1` from `49/50` to
`1/50`.
-/

theorem relativeSign (a b : Rat) :
    zMean a (-b) = zMean a b ∧
    xPlus a (-b) = xMinus a b ∧ xMinus a (-b) = xPlus a b := by
  unfold zMean xPlus xMinus
  grind

/-!
## Exercise 2 — A definite vertical outcome

Suppose a normalized state has mean vertical spin `+1` or `−1`.
Prove that both transverse outcomes have probability one half.

**Hint.** Express the premise as `z² = 1` and use the circle.

**Solution.** Substitution into the circle gives `x² = 0`, hence
`x = 0`. The probabilities have difference zero and sum one.
Adding and subtracting the equations gives `1/2` for each.
-/

theorem transverseBalance (a b : Rat) (h : a^2 + b^2 = 1)
    (hz : (zMean a b)^2 = 1) :
    xPlus a b = 1/2 ∧ xMinus a b = 1/2 := by
  have hc := meanCircle a b h
  have hx : xMean a b = 0 := by grind
  have ht := xTotal a b h
  unfold xMean at hx
  grind

/-!
## Scope

The model treats ideal projective measurements on separate copies
of one state. Complex relative phases require a third spin component.
The circle equation uses the real-amplitude assumption throughout.
-/

end YearFour.AppliedPhysics

namespace YearFour.AppliedPhysics.Course

/-!
# 02 · Why the order of operations matters

## Lab directions and moving axes

A quantum operator acts on a state, and the rightmost factor in
a product acts first. One way to learn this convention is to work
with transformations of a point before studying linear operators.

Let `R(x,y) = (y,−x)` rotate a point clockwise by a quarter turn
about the origin. Let `T` move it left by `d` along a fixed
laboratory axis. Positions and signed lengths are rational.

**Order theorem.** The two possible final points differ by
`(d,d)` when we subtract `TR` from `RT`.

**Proof.** Translating first gives `(x−d,y)`. Rotating this gives
`(y,d−x)`. In the other order rotation gives `(y,−x)` and
translation gives `(y−d,−x)`. Subtraction cancels the initial
position. This is why changing the initial point cannot repair
the disagreement for nonzero `d`.
-/

abbrev Point := Rat × Rat
def turn (p : Point) : Point := (p.2, -p.1)
def leftShift (d : Rat) (p : Point) : Point := (p.1-d, p.2)

theorem orderDisplacement (d : Rat) (p : Point) :
    (turn (leftShift d p)).1 - (leftShift d (turn p)).1 = d ∧
    (turn (leftShift d p)).2 - (leftShift d (turn p)).2 = d := by
  simp only [turn, leftShift]
  grind

/-!
## Worked example

Take the origin and `d = 3`. The first order ends at `(0,3)`
and the second at `(−3,0)`. Both points are three units from
the origin. Equal distances alone would miss the ordering effect.

## Exercise 3 · Transport the displacement

What translation after the turn reproduces a left shift before it
for every initial point?

**Hint.** Rotate the displacement vector as well as the point.

**Solution.** The vector `(−d,0)` becomes `(0,d)`. Adding it to
`(y,−x)` yields `(y,−x+d) = (y,d−x)`. Thus translating up in the
laboratory after the turn gives the desired equality.
-/

theorem rotatedShift (d : Rat) (p : Point) :
    turn (leftShift d p) = ((turn p).1, (turn p).2+d) := by
  apply Prod.ext <;> simp only [turn, leftShift] <;> grind

/-!
## Scope

The shifts are affine maps with fixed laboratory directions. The
example illustrates composition. A quantum commutator instead takes
the difference of two products of linear operators on a common domain.

# 03 · The widening gaps of a particle in a box

## A stationary spectrum

Take a one-dimensional infinite square well of length `L` with
zero potential inside. Vanishing endpoint values select standing
waves `sin(nπx/L)` with positive integer `n`. The free kinetic
operator multiplies each by `n²π²ℏ²/(2mL²)`, since two derivatives
bring down `−(nπ/L)²`. Measure energies in units of
`π²ℏ²/(2mL²)`. The dimensionless level is now `n²`.

**Gap theorem.** The gap to the next state is `2n+1`. Consecutive
gaps differ by two.

**Proof.** Expand `(n+1)² = n²+2n+1` and cancel the initial
energy. At the next index the gap is `2(n+1)+1`, exactly two
larger. Integer subtraction keeps the comparison signed.
-/

def boxLevel (n : Int) := n^2
def boxGap (n : Int) := boxLevel (n+1) - boxLevel n

theorem spacing (n : Int) :
    boxGap n = 2*n+1 ∧ boxGap (n+1) - boxGap n = 2 := by
  unfold boxGap boxLevel
  grind

/-!
## Worked example

A particle prepared in the normalized ground eigenstate has energy
one in these units with probability one. The levels one, four and
nine have gaps three and five. A high pair, one hundred and one
hundred twenty-one, has a larger absolute gap of twenty-one.

## Exercise 4 · Resolve an apparent paradox

Show that for every positive `n` the relative gap is at most
`3/n`. Explain how the levels can look dense on a relative scale.

**Hint.** Compare `2n+1` with `3n` before dividing.

**Solution.** Since `1 ≤ n`, the gap satisfies `2n+1 ≤ 3n`.
Divide by the positive level `n²` to obtain the claimed bound.
For any tolerance `ε > 0`, choosing `n > 3/ε` makes the bound
less than `ε`. Thus the relative gap vanishes even as the
absolute gap grows. Lean checks the integer inequality before
division.
-/

theorem relativeGapBound (n : Int) (hn : 1 ≤ n) :
    0 < boxGap n ∧ boxGap n ≤ 3*n := by
  rw [(spacing n).1]
  omega

/-!
## Scope

The exact gap law assumes perfectly reflecting walls and fixed
length. The relative bound describes level spacing. It does not
establish convergence of position distributions.

# 04 · What an angular momentum average can tell us

## Axial symmetry

Prepare an orbital eigenstate of `L²` and `L_z` with labels `l,m`.
Use units of `ℏ` for components. The squared total is `l(l+1)`
and the vertical component has definite value `m`. A rotation about
the vertical axis changes this state only by an overall phase.
A quarter turn exchanges the transverse axes up to a sign, so
their second moments `X = ⟨L_x²⟩` and `Y = ⟨L_y²⟩` coincide.

**Moment theorem.** Each transverse second moment is
`(l(l+1)−m²)/2`.

**Proof.** Taking the expectation of the decomposition of `L²`
gives `X + Y + m² = l(l+1)`. Replace `Y` by `X`, subtract `m²`
and divide by two. The same symmetry under a half turn forces
the transverse first moments to vanish, so these second moments
are also variances.
-/

theorem transverseMoment (l m X Y : Rat)
    (ht : X+Y+m^2 = l*(l+1)) (hs : X = Y) :
    X = (l*(l+1)-m^2)/2 ∧ Y = (l*(l+1)-m^2)/2 := by
  grind

/-!
## Worked example

For `l = 7` and `m = 5` the total is 56 and the fixed contribution
is 25. Each transverse second moment is therefore `31/2`.
The eigenvalues of a component range from minus seven to seven in
integer steps. Which ones occur with positive probability depends
on the state projected into that component's basis.

## Exercise 5 · Test a proposed bound

Can the value `31/2` alone exclude a reading of seven? Construct
a symmetric distribution on `−7,0,7` with that second moment.

**Hint.** Put probability `p` at each extreme.

**Solution.** The required equation is `98p = 31/2`. Thus
`p = 31/196` and the middle probability is `134/196`. The mean
is zero, but positive weight sits at seven. This distribution
tests an inference from moments alone. It need not equal the
actual spin measurement distribution.
-/

theorem momentWitness :
    (31/196 : Rat) + 134/196 + 31/196 = 1 ∧
    (-7 : Rat)*(31/196) + 7*(31/196) = 0 ∧
    (-7 : Rat)^2*(31/196) + 7^2*(31/196) = 31/2 ∧
    (31/196 : Rat) ≠ 0 := by
  grind

/-!
## Scope

The proof uses axial symmetry and the angular momentum spectrum
as physical inputs. Finding all individual probabilities would
require a rotation of the state into the measurement basis.

# 05 · Reversible evolution of a pair of levels

## A special unitary step

Let the two real components `x,y` be amplitudes in orthogonal
energy basis states. We consider the real rotation
`(x,y) ↦ (cx−sy,sx+cy)`, where `c²+s² = 1`. This describes one
possible coherent pulse on two levels. Squared components give
probabilities in the chosen basis when the initial norm is one.

**Norm theorem.** The step preserves the total squared amplitude
for every input, normalized or otherwise.

**Proof.** The first square contains `−2csxy` and the second
contains `+2csxy`. These mixed terms cancel. The coefficient of
each of `x²` and `y²` is `c²+s²`, which is one. A pulse can move
weight between the levels while conserving their total.
-/

def firstAfter (c s x y : Rat) := c*x-s*y
def secondAfter (c s x y : Rat) := s*x+c*y

theorem pulseNorm (c s x y : Rat) (h : c^2+s^2 = 1) :
    (firstAfter c s x y)^2 + (secondAfter c s x y)^2 = x^2+y^2 := by
  unfold firstAfter secondAfter
  grind

/-!
## Worked example

Take `c = 5/13` and `s = 12/13`. Starting from `(1,0)` gives
probabilities `25/169` and `144/169`. Their sum is one. The
sign of the second amplitude still matters for a later pulse.

## Exercise 6 · Undo a pulse

Find a second step that restores every initial pair. Explain why
only the sign of one parameter must change.

**Hint.** Reverse the rotation by replacing `s` with `−s`.

**Solution.** The recovered first component is
`c(cx−sy) + s(sx+cy) = (c²+s²)x`. The second is
`−s(cx−sy) + c(sx+cy) = (c²+s²)y`. Normalization of the rotation
parameters gives `x,y` again. The calculation acts on amplitudes
before any projective measurement is made.
-/

theorem undoPulse (c s x y : Rat) (h : c^2+s^2 = 1) :
    firstAfter c (-s) (firstAfter c s x y) (secondAfter c s x y) = x ∧
    secondAfter c (-s) (firstAfter c s x y) (secondAfter c s x y) = y := by
  unfold firstAfter secondAfter
  grind

/-!
## Scope

This is a real subgroup of two-level unitary transformations.
A measurement between pulses can remove coherence and invalidate
the reversal. No general time-dependent Hamiltonian is assumed.

# 06 · Coupling and the separation of spectral lines

## Two states with the same symmetry

Suppose a real symmetric Hamiltonian in an orthonormal basis has
diagonal energies `a,b` and equal off-diagonal coupling `v`.
At eigenvalue `E` the matrix `H−E I` has a nonzero null vector,
so its determinant vanishes. Thus `(E−a)(E−b) = v²`.

**Spectral theorem for the pair.** Every allowed energy satisfies
`(2E−a−b)² = (a−b)² + 4v²`.

**Proof.** On expansion, the left side minus `(a−b)²` is
`4E² − 4(a+b)E + 4ab`. Factor it as `4(E−a)(E−b)` and apply
the determinant condition. The two roots are symmetric around
`(a+b)/2`. Their separation is the square root of the right
side, so nonzero coupling prevents a crossing in this model.
-/

def secular (a b v E : Rat) := (E-a)*(E-b)-v^2

theorem squaredSeparation (a b v E : Rat) (h : secular a b v E = 0) :
    (2*E-a-b)^2 = (a-b)^2 + 4*v^2 := by
  unfold secular at h
  grind

/-!
## Worked example

Take `a = 1`, `b = 7` and `v = 4`. The squared spacing is
`36+64 = 100`. Centering the two levels about four gives
energies `−1` and `9`. Substitution yields products
`(−2)(−8) = 16` and `8·2 = 16`, as required.

## Exercise 7 · Equal diagonal energies

For `a=b` prove that the symmetric and antisymmetric vectors
have energies `a+v` and `a−v`. Check the characteristic equation.

**Hint.** Use the unnormalized vectors `(1,1)` and `(1,−1)`.

**Solution.** Matrix multiplication gives `(a+v,v+a)` for the
first vector and `(a−v,v−a)` for the second. Each is the original
vector times its claimed energy. In the determinant equation the
two identical factors are both `v` or both `−v`, yielding `v²`.
-/

theorem resonantPair (a v : Rat) :
    v+a = a+v ∧ v-a = -(a-v) ∧
    secular a a v (a+v) = 0 ∧ secular a a v (a-v) = 0 := by
  unfold secular
  grind

/-!
## Scope

The identities are exact for an isolated real symmetric two-state
Hamiltonian. Lean checks the polynomial relations at rational
inputs, without a claim that arbitrary spectra are rational.
-/

/-!
# 07 · Eigenfunctions depend on the domain

## Differentiation and boundary conditions

The eigenvalue equation `f' = λf` has a simple solution on a
finite interval. Multiply by `exp(−λx)` and differentiate. The
product rule gives zero, so `f(x)=C exp(λx)` for a constant
`C ≠ 0`. Without endpoint restrictions every complex `λ` is
possible. Requiring `f(L)=f(0)` instead gives `exp(λL)=1`.
Its modulus forces the real part of `λ` to vanish and its phase
forces `λ=2π i n/L` for an integer `n`.

To check the dependence on the state space algebraically, restrict
to polynomials of degree at most three. For coefficients
`a,b,c,d` in ascending powers, differentiation gives
`(b,2c,3d,0)`.

**Polynomial theorem.** A nonzero eigenpolynomial is constant
and has eigenvalue zero.

**Proof.** If `λ` were nonzero, the last coefficient equation
would give `d=0`. Successive equations then give `c=b=a=0`,
a contradiction. At `λ=0` the first three equations give
`b=c=d=0`. A nonzero constant indeed differentiates to zero.
-/

theorem polynomialDerivative (a b c d k : Rat)
    (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (h₀ : b = k*a) (h₁ : 2*c = k*b) (h₂ : 3*d = k*c) (h₃ : 0 = k*d) :
    k = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases hk : k = 0
  · grind
  · have hd : d = 0 := by grind
    have hc : c = 0 := by grind
    have hb : b = 0 := by grind
    grind

/-!
## Worked example

The polynomial `1+2x` differentiates to the constant two. Its
constant coefficient alone would suggest eigenvalue two, but the
coefficient of `x` would then have to be four. The full vector
equation rules out that guess.

## Exercise 8 · Change the operator

Replace differentiation by `x d/dx`. Classify the nonzero
polynomials of degree at most three with eigenvalue two.

**Hint.** Multiplication by `x` restores the degree lost in
differentiation.

**Solution.** The output coefficients are `(0,b,2c,3d)`.
Equating to `(2a,2b,2c,2d)` gives `a=b=d=0` with `c` free.
Thus precisely the nonzero multiples of `x²` qualify.
-/

theorem dilationTwo (a b c d : Rat) :
    (0 = 2*a ∧ b = 2*b ∧ 2*c = 2*c ∧ 3*d = 2*d) ↔
      a = 0 ∧ b = 0 ∧ d = 0 := by
  grind

/-!
## Scope

Lean checks the polynomial coefficient equations over the rationals.
The continuous exponential solutions use differentiability and the
indicated domain. A different boundary condition may change the
spectrum even for the same formal differential expression.

# 08 · The Heisenberg equation in a two-level system

## A population difference as a dynamical variable

For a Hamiltonian `H` and an observable `A` without explicit time
dependence, Schrödinger evolution in units `ℏ=1` gives
`d⟨A⟩/dt = i⟨HA−AH⟩`. This follows by differentiating the bra
and ket separately, which produces opposite signs.

Choose `H` with diagonal entries `d,−d` and real coupling `v`.
For state components `a+ib,c+ie` define
`X=2(ac+be)`, `Y=2(ae−bc)` and `Z=a²+b²−c²−e²`.
Here `Z` is the population imbalance and `X,Y` encode coherence.
Evaluating the commutators gives
`X' = −2dY`, `Y' = 2dX−2vZ` and `Z' = 2vY`.

**Invariant theorem.** The squared length `X²+Y²+Z²` is constant.

**Proof.** Its derivative is `2XX'+2YY'+2ZZ'`. The terms
proportional to `dXY` cancel, and the terms proportional to `vYZ`
also cancel. Each contribution is balanced by an opposite one.
-/

def rateX (d Y : Rat) := -2*d*Y
def rateY (d v X Z : Rat) := 2*d*X-2*v*Z
def rateZ (v Y : Rat) := 2*v*Y

theorem coherenceBalance (d v X Y Z : Rat) :
    2*X*rateX d Y + 2*Y*rateY d v X Z + 2*Z*rateZ v Y = 0 := by
  unfold rateX rateY rateZ
  grind

/-!
## Worked example

At `(X,Y,Z)=(0,0,1)` with `v=3` and `d=0`, the velocity is
`(0,−6,0)`. The imbalance initially has zero slope while the
coherence begins to change. The next instant can behave differently.

## Exercise 9 · Find a second invariant

For fixed `d,v` prove that the energy expectation `vX+dZ`
is constant. Does the argument survive a varying Hamiltonian?

**Hint.** Differentiate both the weights and the components.

**Solution.** For fixed weights, `vX'+dZ' = −2vdY+2dvY = 0`.
If the weights vary, the remaining derivative is `v'X+d'Z`.
There is then no general conservation statement.
-/

theorem drivenEnergy (d v X Y Z dd dv : Rat) :
    dv*X + v*rateX d Y + dd*Z + d*rateZ v Y = dv*X + dd*Z := by
  unfold rateX rateZ
  grind

/-!
## Scope

The three evolution laws are inputs to the checked conservation
identities. An open system can acquire dissipative terms and fail
to conserve the length even for constant energy parameters.
-/

end YearFour.AppliedPhysics.Course

namespace YearFour.AppliedPhysics.Workshop

/-!
# 09 · Workshop on spectra and probability

A numerical result can represent a possible outcome, its
probability, or an expectation. Keep these three roles distinct.

## Worked example

An observable has eigenvalues `−2` and `4` with probabilities
`1/3` and `2/3`. Its mean is `−2/3+8/3=2`. The mean lies between
the outcomes and is not itself a possible reading.

## Exercise 10 · A real matrix on the witness stand

Consider the real linear map `A(x,y)=(y,0)` with the Euclidean
inner product. Test whether it is self-adjoint. Determine its
adjoint and give one pair of vectors that detects the difference.

**Hint.** Move the map to the other argument of the inner product
before comparing the two actions.

**Solution.** The product of `A(x,y)` with `(u,v)` is `yu`.
Writing this as `x·0+y·u` identifies `A†(u,v)=(0,u)`.
Taking `(x,y)=(0,1)` and `(u,v)=(1,0)` gives one for the first
product and zero for the product of `(x,y)` with `A(u,v)`.
Real entries alone do not ensure self-adjointness.
-/

def pair (x y u v : Rat) := x*u+y*v

theorem adjointTest (x y u v : Rat) :
    pair y 0 u v = pair x y 0 u ∧
    pair 1 0 1 0 ≠ pair 0 1 0 0 := by
  unfold pair
  grind

/-!
## Exercise 11 · Find a particle in half a box

A normalized stationary state of an infinite well on `[0,L]`
has wave function proportional to `sin(nπx/L)` with positive
integer `n`. Find the probability of observing the particle in
the left half. What is the probability of either endpoint?

**Hint.** Reflect the position through the midpoint before
performing any integration.

**Solution.** The reflected sine is `(−1)^(n+1) sin(nπx/L)`.
Squaring removes the sign, so the density is reflection symmetric.
The change of variable `x ↦ L−x` interchanges the two half
integrals. They are equal and sum to one, hence each is one half.
Each endpoint and the shared midpoint have probability zero
because the position distribution has a continuous density.
Lean checks the resulting weight equations.
-/

theorem reflectedWeights (left right edge : Rat)
    (hs : left = right) (hn : left+right+edge=1) (he : edge=0) :
    left = 1/2 ∧ right = 1/2 ∧ left+right = 1 := by
  grind

/-!
## Exercise 12 · Which magnetic states reach the uncertainty bound?

For an orbital state `|l,m⟩` let `k=|m|≤l`. In units of `ℏ`,
the transverse means vanish and the two variances both equal
`[l(l+1)−k²]/2`. Determine exactly when the product of transverse
standard deviations attains the lower bound `k/2`.

**Hint.** Subtract twice the lower bound from twice the product
and factor the result.

**Solution.** Equal variances imply that the product of the two
standard deviations equals either variance. Twice the excess is
`l(l+1)−k²−k = (l−k)(l+k+1)`. The second factor is positive.
Thus the bound is attained precisely at `k=l`, including the
zero-angular-momentum state. Interior magnetic labels give a
strict excess.
-/

theorem uncertaintyEquality (l k : Int) (hk : 0 ≤ k) (hl : k ≤ l) :
    l*(l+1)-k^2 = k ↔ k = l := by
  have hpos : l+k+1 ≠ 0 := by omega
  have hf : l*(l+1)-k^2-k = (l-k)*(l+k+1) := by grind
  constructor
  · intro he
    have hz : (l-k)*(l+k+1) = 0 := by rw [← hf, he]; omega
    have hs := (Int.mul_eq_zero.mp hz).resolve_right hpos
    omega
  · intro he
    subst k
    grind

/-!
## Scope

The matrix example uses a real two-dimensional space. The well
and angular momentum arguments use normalized quantum states.
The formal proofs address the algebra after the physical symmetry
and variance relations have been identified.
-/

end YearFour.AppliedPhysics.Workshop
