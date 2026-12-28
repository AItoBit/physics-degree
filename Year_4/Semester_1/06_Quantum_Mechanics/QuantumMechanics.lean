import Std

/-!
**Quantum Mechanics**

Ask which effects survive a change of basis, loss of coherence or time evolution.

**Starting point.** A pure state is a unit vector up to an overall phase. In an orthonormal basis its components are probability amplitudes. For real coefficients the squared norm is the sum of their squares.

**Route.** Interference and dynamics. Then explore interactions and the limits of measurement.
-/

namespace YearFour.QuantumMechanics

/-!
# 01 · Interference in a two-path experiment

Two paths reach the same detector. A device in one arm reverses the
sign of its amplitude without changing the intensity in that arm.
Can a detector downstream notice the difference?

## A lossless mixer

Represent the incoming state by a pair of real rational amplitudes
`(a,b)`. Its total weight is `a² + b²`. For a nonzero state the Born
rule assigns a detector probability equal to its squared amplitude
divided by the total weight.

Our mixer takes the pair to `(ca - sb, sa + cb)`, with `c² + s² = 1`.
The opposite signs are essential. The two incoming basis vectors
must remain perpendicular after passing through the mixer.
-/

def first (c s a b : Rat) := c*a - s*b
def second (c s a b : Rat) := s*a + c*b
def weight (a b : Rat) := a^2 + b^2

/-!
**Conservation.** The mixer preserves total weight. Expand the two
squares. The first gives a cross term `-2csab`, and the second gives
`2csab`. The sum factors as `(c² + s²)(a² + b²)`. The first factor
is one by assumption.
-/

theorem lossless (c s a b : Rat) (h : c^2 + s^2 = 1) :
    weight (first c s a b) (second c s a b) = weight a b := by
  calc
    _ = (c^2 + s^2) * weight a b := by
      unfold first second weight
      grind
    _ = _ := by rw [h]; grind

/-!
## What changes if we record the path?

Assume an ideal path record distinguishes the alternatives and the
record is then ignored. The first detector receives separate weights
`(ca)²` and `(sb)²`, which we add. With no record, the amplitudes
are added with their signs before squaring.

**Interference term.** Subtracting the recorded-path weight from
the coherent weight leaves the cross term alone. It can have either
sign, even though each weight is a square or a sum of squares.
-/

def recorded (c s a b : Rat) := (c*a)^2 + (s*b)^2

theorem interference (c s a b : Rat) :
    first c s a b ^ 2 - recorded c s a b = -2*c*s*a*b := by
  unfold first recorded
  grind

/-!
**Sign test.** Reversing `b` reverses the cross term. The two separate
weights are unchanged. Therefore the change in the first detector
weight is twice the magnitude of the old cross term, with signed
change `4csab`.
-/

theorem signTest (c s a b : Rat) :
    first c s a (-b) ^ 2 - first c s a b ^ 2 = 4*c*s*a*b := by
  unfold first
  grind

/-!
## Worked example

Use a mixer with coefficients `3/5` and `4/5`. Feed it amplitudes
`4` and `3`. At the first detector the two contributions are both
`12/5` with opposite signs. At the second they add to `25/5`. The
entire weight of 25 arrives at the second detector. The following
check uses numerators, so both outputs have been multiplied by five.
-/

example : (3 : Rat)^2 + 4^2 = 5^2 ∧
    first 3 4 4 3 = 0 ∧ second 3 4 4 3 = 25 := by
  unfold first second
  grind

/-!
## Exercise 1. Undo the experiment

Which second mixer restores both original amplitudes for every input?

**Hint.** Transpose the two-by-two matrix of the first mixer.

**Solution.** Use `(c,-s)`. Its first output is
`c(ca - sb) + s(sa + cb) = (c² + s²)a`. Its second output is
`-s(ca - sb) + c(sa + cb) = (c² + s²)b`. The normalization makes
these exactly `a` and `b`. The inverse needs the outgoing amplitudes,
including their relative sign.
-/

theorem inverseMixer (c s a b : Rat) (h : c^2 + s^2 = 1) :
    first c (-s) (first c s a b) (second c s a b) = a ∧
    second c (-s) (first c s a b) (second c s a b) = b := by
  have ha : (c^2 + s^2)*a = a := by rw [h]; grind
  have hb : (c^2 + s^2)*b = b := by rw [h]; grind
  unfold first second
  grind

/-!
## Exercise 2. Randomize the sign

Suppose an unobserved fair coin determines whether to reverse the
second amplitude. Find the mean weight at the first detector.

**Hint.** Add the two possible weights before dividing by two.

**Solution.** The two squares `(ca - sb)²` and `(ca + sb)²` have
opposite cross terms. Their sum is `2[(ca)² + (sb)²]`. Thus
the mean reproduces the recorded-path prediction at this detector.
-/

theorem randomSign (c s a b : Rat) :
    first c s a b ^ 2 + first c s a (-b) ^ 2 = 2 * recorded c s a b := by
  unfold first recorded
  grind

/-!
## Scope

The argument concerns two real amplitudes and relative phases of
zero or half a turn. It assumes the Born rule and the probability
addition rule for distinguishable alternatives. The equality of two
mean weights does not identify the physical mechanism producing them.
-/

end YearFour.QuantumMechanics

namespace YearFour.QuantumMechanics.Course

/-!
# 02 · The photon takes less than the level spacing

## Recoil in spontaneous emission

Work in units with the speed of light equal to one. A free excited
atom initially at rest has rest energy M plus an internal excitation
D. After emission its rest energy is M. A photon of energy w carries
momentum of magnitude w, so the recoiling atom carries the same
magnitude in the opposite direction.

Energy conservation gives the final atomic energy `M+D−w`.
Using the relativistic energy relation for the atom,
`(M+D−w)² = M²+w²`. Expanding cancels w² and M² and gives
`2(M+D)w = D(2M+D)`. Consequently the shortfall of photon energy
from the level spacing obeys `2(M+D)(D−w) = D²`. It is positive
for positive M and D. Dividing this shortfall by Planck's constant
gives the corresponding frequency reduction.
-/

theorem emissionLoss (M D w : Rat)
    (massShell : (M+D-w)^2 = M^2+w^2) :
    2*(M+D)*(D-w) = D^2 := by grind

/-!
## Worked example

Choose M = 99 and D = 1. The photon has energy 199/200. Its
shortfall is 1/200, small compared with the transition energy.
For an excitation much smaller than the rest energy the leading
estimate is `D²/(2M)`.

## Exercise 3 · Reverse the process

A ground-state atom initially at rest absorbs a photon of energy q.
What excess above the internal excitation must the photon supply?

**Hint.** The final atom now has rest energy `M+D` and momentum q.

**Solution.** Its total energy is `M+q`. Squaring gives
`(M+q)²=(M+D)²+q²`. After cancellation we obtain
`2M(q−D)=D²`. Thus absorption requires more than D. The absorption
and emission frequencies of initially stationary free atoms differ.
-/

theorem absorptionExcess (M D q : Rat)
    (massShell : (M+q)^2 = (M+D)^2+q^2) :
    2*M*(q-D) = D^2 := by grind

/-!
## Scope

Conservation laws and the relativistic dispersion relations are
assumed. The calculation excludes lattice recoil and the thermal
motion of an ensemble.
-/

/-!
# 03 · A momentum packet with mirror symmetry

## From amplitudes to a mean momentum

Represent a free particle by three orthogonal momentum modes at
`p−d`, p and `p+d`, using rational momenta. For each mode let
the probability be the squared magnitude of its amplitude. Free
evolution changes the phase of each momentum component and leaves
these weights unchanged.

Suppose the outer weights are both a and the middle one is b,
with `2a+b=1`. The mean is
`a(p−d)+bp+a(p+d)`. The two displacement terms cancel, leaving
`p(2a+b)=p`. Any number of equally weighted mirror pairs has the
same cancellation pair by pair. The three-mode result includes a
central population, which need not equal the outer populations.
-/

def packetMean (p d l m r : Rat) := l*(p-d)+m*p+r*(p+d)

theorem mirrorMean (p d a b : Rat) (norm : 2*a+b=1) :
    packetMean p d a b a = p := by
  have h := congrArg (fun z => z*p) norm
  unfold packetMean
  grind

/-!
## Worked example

A packet has probabilities 1/4, 1/2, 1/4 at momenta −1, 2 and 5.
The mean is 2, but its variance is `(9+9)/4=9/2`. Zero spread
would require both outer modes to be absent.

## Exercise 4 · Infer an imbalance

Keep the same three momenta but give them weights l, m and r with
sum one. How far does the mean move from the central momentum?

**Hint.** Separate all terms proportional to p from those in d.

**Solution.** The first group sums to p. The remaining terms give
`d(r−l)`. For spacing 3 and a mean displacement of 3/5 the
right-hand mode exceeds the left by probability 1/5. Neither
probability is fixed separately by this measurement.
-/

theorem packetBias (p d l m r : Rat) (norm : l+m+r=1) :
    packetMean p d l m r - p = d*(r-l) := by
  have h := congrArg (fun z => z*p) norm
  unfold packetMean
  grind

/-!
## Scope

These proofs use a discrete probability distribution. Passing to a
continuum requires integrability of the corresponding momentum moments.
-/

/-!
# 04 · Current across a potential step

## Matching a stationary wave

Take a particle of fixed mass incident from the left on a finite
step. Let k and q be the positive wave numbers on the left and
right. The energy exceeds both potentials. Normalize the incident
amplitude to one. At the step let r be the reflected amplitude and
t the transmitted amplitude. The choice of origin at the interface
allows both coefficients to be real.

Continuity of the wave gives `1+r=t`. Continuity of its derivative
gives `k(1−r)=qt`, because the reflected wave moves in the opposite
direction. Multiply the derivative equation by t and substitute the
first equation. The left side becomes `k(1−r²)`. Rearrangement
gives `k=kr²+qt²`, conservation of current in common units ℏ/m.
-/

theorem stepCurrent (k q r t : Rat) (wave : 1+r=t)
    (slope : k*(1-r)=q*t) : k=k*r^2+q*t^2 := by
  have h := congrArg (fun z => z*t) slope
  rw [← wave] at h ⊢
  grind

/-!
## Worked example

Take k = 3 and q = 1. The matching equations give r = 1/2
and t = 3/2. Reflection probability is 1/4, and transmission
probability is `(q/k)t²=3/4`. A transmitted amplitude above one
does not violate conservation.

## Exercise 5 · Reverse the incidence

Interchange k and q. Let the new reflected amplitude be s. Show
that the reflected probability is unchanged.

**Hint.** Eliminate transmission to obtain an equation linear in r.

**Solution.** The original equations give `(k+q)r=k−q`. For
reverse incidence `(k+q)s=q−k`. Adding and cancelling the positive
sum of wave numbers yields `s=−r` and hence `s²=r²`.
-/

theorem stepReversal (k q r s : Rat) (nz : k+q ≠ 0)
    (left : k*(1-r)=q*(1+r)) (right : q*(1-s)=k*(1+s)) :
    s = -r ∧ s^2 = r^2 := by
  have h : (k+q)*(r+s)=0 := by grind
  have rel := (Rat.mul_eq_zero.mp h).resolve_left nz
  have sign : s = -r := by grind
  rw [sign]
  grind

/-!
## Scope

The step connects propagating waves of equal mass. Below threshold
the transmitted wave is evanescent and q cannot be treated as a
positive real wave number.
-/

/-!
# 05 · A trace is independent of the starting factor

## Reading a matrix product

Let a and b be square arrays in a finite basis. The trace is the
sum of diagonal entries. In `Tr(AB)`, row i of A meets column i of
B, giving the double sum of `Aᵢⱼ Bⱼᵢ`. Interchange the order of the
two finite sums, then commute the scalar factors. The result is
the double sum of `Bⱼᵢ Aᵢⱼ`, exactly `Tr(BA)`.

This proof applies to finite complex matrices. Below we verify it
explicitly for rational two-by-two matrices. The entries of the
first matrix in row order are a,b,c,d and those of the second are
e,f,g,h. The four products survive in a different order.
-/

def productTrace (a b c d e f g h : Rat) := (a*e+b*g)+(c*f+d*h)

theorem cyclicTrace (a b c d e f g h : Rat) :
    productTrace a b c d e f g h = productTrace e f g h a b c d := by
  unfold productTrace
  grind

/-!
## Worked example

Take A with only the upper-right entry one and B with only the
lower-left entry one. AB projects onto the first basis state and
BA onto the second. Both traces equal one, but neither diagonal
entry is preserved individually.

## Exercise 6 · Account for a population transfer

For a two-level system let the rate of a population be proportional
to the corresponding diagonal entry of `AB−BA`, with the same
factor for both levels. Find the relation between the rates.

**Hint.** Calculate the diagonal of the commutator directly.

**Solution.** The first entry is `bg−fc` because the terms ae and
ea cancel. The second is `cf−gb`, the negative of the first.
Multiplying by the same scale leaves the total rate zero even when
the two populations change.
-/

theorem oppositeRates (a b c d e f g h scale : Rat) :
    scale*((a*e+b*g)-(e*a+f*c)) =
    -scale*((c*f+d*h)-(g*b+h*d)) := by grind

/-!
## Scope

The cancellation is the trace argument behind conservation for
commutator dynamics. The rational calculation checks its algebraic
part, with no assumption about the infinite-dimensional trace.
-/

/-!
# 06 · How an eigenvalue responds to a control

## A differentiated eigenvalue equation

Consider a real symmetric two-state Hamiltonian with entries
`[[a,b],[b,c]]`. At a chosen control setting the eigenvector is
`(x,y)` with eigenvalue E. Assume the eigenpair has a differentiable
branch. Denote the vector derivative by `(u,v)`, the matrix
derivative by `[[p,q],[q,r]]` and the energy derivative by s.

Differentiate each row of the eigenvalue equation. Multiply the first
new equation by x and the second by y and add. Terms containing u
have coefficient `ax+by−Ex`, which vanishes by the first original
row. The v terms vanish by the second. Thus
`s(x²+y²)=px²+2qxy+ry²`. For a normalized eigenvector we obtain
the Hellmann–Feynman formula without needing its derivative.
-/

theorem energySlope (a b c E x y u v p q r s : Rat)
    (e₁ : a*x+b*y=E*x) (e₂ : b*x+c*y=E*y)
    (d₁ : p*x+q*y+a*u+b*v=s*x+E*u)
    (d₂ : q*x+r*y+b*u+c*v=s*y+E*v) :
    s*(x^2+y^2)=p*x^2+2*q*x*y+r*y^2 := by
  have h₁ := congrArg (fun z => z*u) e₁
  have h₂ := congrArg (fun z => z*v) e₂
  have h₃ := congrArg (fun z => z*x) d₁
  have h₄ := congrArg (fun z => z*y) d₂
  grind

/-!
## Worked example

A control raises the first diagonal entry at unit rate and leaves
all other entries fixed. For the normalized eigenvector (3/5,4/5)
the slope is 9/25. The energy response measures the fraction of
the state occupying the shifted site.

## Exercise 7 · Bound the response to a differential bias

The first diagonal entry rises at unit rate and the second falls
at the same rate. Bound the energy slope for a normalized state.

**Hint.** Express the slope using each population separately.

**Solution.** The formula gives `s=x²−y²`. Normalization rewrites
this as both `1−2y²` and `2x²−1`. Since both squared components
are nonnegative, the slope lies between −1 and 1.
-/

theorem biasBounds (x y s : Rat) (unit : x^2+y^2=1)
    (slope : s=x^2-y^2) : -1 ≤ s ∧ s ≤ 1 := by
  have hx : 0 ≤ x^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hy : 0 ≤ y^2 := Lean.Grind.OrderedRing.sq_nonneg
  grind

/-!
## Scope

The formal proof accepts the differentiated equations as premises.
It proves the cancellation step for rational matrix data and does
not guarantee a differentiable eigenvector at a crossing.
-/

/-!
# 07 · A particle hopping around a triangle

## The symmetric state and its orthogonal plane

Three identical localized states form an orthonormal basis. A
particle can hop between any two different sites with real matrix
element `−t`. Choose the common site energy as zero. On amplitudes
`(a,b,c)` the first Hamiltonian component is `−t(b+c)` and the
others follow by cyclic permutation.

Let S be the sum of amplitudes. The first component is
`ta−tS`. For equal amplitudes the sum is three times each entry,
giving energy `−2t`. Every vector with zero sum has energy t.
These possibilities exhaust the space. Subtracting the mean
`S/3` from each entry produces a vector in the zero-sum plane.
Thus an arbitrary vector splits into a symmetric component and a
component in the twice-degenerate energy sector.
-/

def triangleRow (t b c : Rat) := -t*(b+c)

theorem triangleModes (t a b c : Rat) (plane : a+b+c=0) :
    triangleRow t a a = (-2*t)*a ∧
    triangleRow t b c = t*a ∧ triangleRow t c a = t*b ∧
    triangleRow t a b = t*c := by
  unfold triangleRow
  grind

theorem triangleSplit (a b c : Rat) :
    ∃ m : Rat, 3*m=a+b+c ∧ (a-m)+(b-m)+(c-m)=0 := by
  refine ⟨(a+b+c)/3, ?_⟩
  grind

/-!
## Worked example

At t = 2 the energies are −4 and 2. A convenient pair of
independent zero-sum vectors is (1,−1,0) and (1,1,−2). Their
dot product vanishes. Their squared lengths are two and six,
so dividing each by its own length gives an orthonormal pair.

## Exercise 8 · Measure a localized state

Initially only the first site is occupied. For t nonzero, find
the probabilities of the two possible energy outcomes and check
their weighted average.

**Hint.** Project `(1,0,0)` onto the equal-amplitude direction.

**Solution.** The symmetric component has all entries 1/3, so
its weight is 1/3. The remainder is (2/3,−1/3,−1/3), of weight
2/3. The average is `(−2t)/3+2t/3=0`, precisely the diagonal
element of the original Hamiltonian.
-/

theorem localizedEnergy (t : Rat) :
    3*((1:Rat)/3)^2=1/3 ∧
    ((2:Rat)/3)^2 + 2*((-1:Rat)/3)^2=2/3 ∧
    (-2*t)*(1/3)+t*(2/3)=0 := by grind

/-!
## Scope

The decomposition assumes equal, real hopping elements and no
magnetic flux. When t is zero there is just one energy outcome.
-/

/-!
# 08 · A logarithmic trap and mass-independent spacings

## Using the virial relation

Consider a nonrelativistic bound state in the radial potential
`U(r)=C log(r/R)`, with C and R positive. Use a domain on which
dilations are allowed and the virial identity holds. For a stationary
state the expectation of the dilation generator has zero time
derivative. The kinetic part of that derivative gives `2⟨T⟩` and
the potential contributes `−⟨r U′(r)⟩`. Thus these two magnitudes
are equal.

The logarithmic derivative is `C/r`, so `r U′(r)=C` away from
the origin. Normalization gives `2⟨T⟩=C` and hence
`m⟨v²⟩=C`. All stationary states at the same mass have the
same mean squared speed even when their energies differ.
-/

theorem sharedSpeed (m C v w : Rat) (nz : m ≠ 0)
    (state1 : m*v=C) (state2 : m*w=C) : v=w := by
  have h : m*(v-w)=0 := by grind
  have q := (Rat.mul_eq_zero.mp h).resolve_left nz
  grind

/-!
## Worked example

Take C = 6 and m = 3 in consistent units. The mean kinetic
energy is three in every stationary state. If the total energy
increases by five, the entire change in mean energy lies in the
potential part.

## Exercise 9 · Change the mass without changing a line spacing

Replace m by `s²m` for positive s. Find the change in each
energy and in the gap between any two corresponding levels.

**Hint.** Introduce the scaled position `y=sr`. The Laplacian
gains two powers of s.

**Solution.** The kinetic prefactor becomes `1/(2s²m)` in units
with ℏ equal to one. Both factors of s cancel against the
transformed Laplacian. The potential becomes
`C log(y/R)−C log s`. Thus every energy acquires the same shift
`−C log s`. Taking a difference cancels the shift and leaves
each level spacing unchanged. For the algebraic check, write D for
minus the Laplacian of the original state at the scaled point and
u for its value there. Clear the kinetic denominator in each equation.
-/

theorem massRescaling (s m M E F C logS D U u : Rat) (newMass : M=s^2*m)
    (old : D+2*m*U*u = 2*m*E*u) :
    s^2*D + 2*M*(U-C*logS)*u = 2*M*(E-C*logS)*u ∧
    (F-C*logS)-(E-C*logS)=F-E := by
  have scaled := congrArg (fun z => s^2*z) old
  rw [newMass]
  grind

/-!
## Scope

The virial identity and the coordinate change are analytic steps in
the written proof. Lean checks the rational implications after
those steps. A fixed outer wall or a short-distance cutoff adds a
length scale that can spoil the rescaling.
-/

end YearFour.QuantumMechanics.Course

namespace YearFour.QuantumMechanics.Workshop

/-!
# 09 · Workshop · Invariants and splittings of small quantum systems

Two measurements in different bases can describe the same dynamics.
A perturbation can instead alter the spectrum itself. We will look
for tests that distinguish these situations.

## Worked example

A two-level Hamiltonian with diagonal entries 3 and 3 and both
off-diagonal entries 2 sends `(1,1)` to `(5,5)` and `(1,−1)` to
`(1,−1)`. Its eigenvalues are 5 and 1. Their sum is 6 and their
squared sum is 26. Both numbers can be found without the eigenvectors.

## Exercise 10 · Recover two spectral moments

A matrix has rows `(a,b)` and `(c,d)`. Its two eigenvalues r and s,
counted with multiplicity, factor the characteristic polynomial.
Recover `r+s` and `r²+s²` directly from the entries. Allow a repeated
root.

**Hint.** Compare coefficients of the linear and constant terms.

**Solution.** Expanding `(t−a)(t−d)−bc=(t−r)(t−s)` gives
`r+s=a+d` and `rs=ad−bc`. Then
`r²+s²=(a+d)²−2(ad−bc)=a²+2bc+d²`. This is the sum of the
diagonal entries of the squared matrix. Substitution of the opening
example gives `9+8+9=26`.
-/

theorem twoMoments (a b c d r s : Rat)
    (linear : -(r+s) = -(a+d)) (constant : r*s=a*d-b*c) :
    r+s=a+d ∧ r^2+s^2=a^2+2*b*c+d^2 := by
  have sq := congrArg (fun u : Rat => u^2) linear
  grind

/-!
## Exercise 11 · Transport a commutator in time

For a reversible evolution U with inverse V, the Heisenberg form of
an observable A is `VAU`. Suppose V preserves differences. Given
`AB−BA=C`, show that the transformed observables obey the same
commutator relation.

**Hint.** Apply both composite operators to a state and locate the
adjacent factors UV.

**Solution.** The first product becomes `VAUVBU=VABU` because
`UV=I`. The reverse product similarly reduces to `VBAU`. Taking
the difference inside V leaves `V(AB−BA)U=VCU`. Only the right
inverse property of V is needed in these two cancellations.
-/

theorem evolveBracket {S : Type} [Sub S] (A B C U V : S → S)
    (inv : ∀ x, U (V x) = x)
    (lin : ∀ x y, V (x-y)=V x-V y)
    (h : ∀ x, A (B x)-B (A x)=C x) (ψ : S) :
    V (A (U (V (B (U ψ))))) - V (B (U (V (A (U ψ))))) =
      V (C (U ψ)) := by
  rw [inv, inv, ← lin, h]

/-!
## Exercise 12 · Split a planar rotor doublet

The rotor spectrum is `Eₘ=Bm²` for `B>0`. A weak field connects
neighbors in m with matrix element `−v/2`. In the pair `m=±1`
the first-order block vanishes. Find both second-order shifts using
one contribution `(v/2)²/(B−Eₖ)` per two-step path through k.

**Hint.** Only k = 0 can connect the two different members.

**Solution.** Measure shifts in units `v²/(12B)` for nonzero v.
A return path through zero contributes 3. The path through the
adjacent state of magnitude two contributes −1 because its denominator
is `−3B`. Thus each diagonal entry is 2 and the common off-diagonal
entry is 3. Equal components give eigenvalue 5 and opposite components
give −1. The splitting is six units, or `v²/(2B)`. The proof checks
both modes at arbitrary amplitude x with unit scale u.
-/

def rotorBlock (u x y : Rat) :=
  (u*((3-1)*x+3*y), u*(3*x+(3-1)*y))

theorem rotorModes (u x : Rat) :
    rotorBlock u x x = (5*u*x,5*u*x) ∧
    rotorBlock u x (-x) = (-u*x,u*x) ∧
    5*u-(-u)=6*u := by
  simp only [rotorBlock, Prod.mk.injEq]
  grind

/-!
## Scope

Spectral moments use rational roots and coefficients. The commutator
identity applies wherever the maps and subtraction are defined on a
common state space. The rotor uses the second-order path formula as
a physical input and omits higher orders.
-/

end YearFour.QuantumMechanics.Workshop
