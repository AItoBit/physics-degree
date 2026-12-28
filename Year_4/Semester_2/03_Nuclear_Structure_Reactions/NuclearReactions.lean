import Std

/-!
**Symmetries and Reaction Observables**

Translate symmetry assumptions into tests on angular observations.

**Starting point.** A distribution gives relative weight per unit interval or solid angle. To obtain total weight one must sum or integrate using the matching measure. A scattering angle is measured from the incoming direction.

**Route.** Angular structure. Then explore kinematics and statistical tests.
-/

namespace YearFour.NuclearReactions

/-!
# 01 · Exchange symmetry in a two-body angular distribution

In the center-of-mass frame two identical outgoing particles have
opposite momenta. A detector that reports one direction cannot tell
which particle went that way. The two assignments lead to the same
final state, so their amplitudes must be combined before squaring.

## Even and odd angular components

Measure the angle `θ` from the incoming axis and write `x = cos θ`.
Exchanging the outgoing directions sends `θ` to `π − θ` and
`x` to `−x`. Keep only the first two angular functions, `1` and
`x`, with real rational coefficients `s` and `p`. Thus
`f(x) = s + p x`. This is a truncated partial wave model.

A symmetric spatial state uses the sum of the two assignments.
An antisymmetric spatial state uses the difference. We study
relative angular weights, so the same overall scale is omitted
throughout. Other degrees of freedom determine which spatial
symmetry is allowed.
-/

def amplitude (s p x : Rat) := s + p*x
def evenPart (s p x : Rat) := amplitude s p x + amplitude s p (-x)
def oddPart (s p x : Rat) := amplitude s p x - amplitude s p (-x)

/-!
**Selection lemma.** The sum is `2s` and the difference is `2px`.

**Proof.** The reflected amplitude is `s − px`. Adding it to the
original cancels the terms proportional to `x`. Subtracting it
cancels the constants. This explains the survival of just one
angular component in either case.
-/

theorem selectWaves (s p x : Rat) :
    evenPart s p x = 2*s ∧ oddPart s p x = 2*p*x := by
  unfold evenPart oddPart amplitude
  grind

/-!
## Angular weights

For real amplitudes the intensity is the square. Denote the
symmetric and antisymmetric angular weights by `wEven` and `wOdd`.
-/

def wEven (s p x : Rat) := (evenPart s p x)^2
def wOdd (s p x : Rat) := (oddPart s p x)^2

/-!
**Reflection theorem.** Each weight is unchanged when the two
directions are exchanged.

**Proof.** The symmetric amplitude is unchanged. The antisymmetric
amplitude changes sign, and squaring erases that sign. An angular
distribution can therefore be symmetric even when the underlying
amplitude is antisymmetric.
-/

theorem reflectWeights (s p x : Rat) :
    wEven s p (-x) = wEven s p x ∧ wOdd s p (-x) = wOdd s p x := by
  unfold wEven wOdd evenPart oddPart amplitude
  grind

/-!
**Sum rule.** Adding the two weights gives twice the sum of
the separate assignment intensities.

**Proof.** Call the two amplitudes `u` and `v`. Expanding
`(u+v)² + (u−v)²` cancels `2uv` against `−2uv`, leaving
`2u² + 2v²`. This identity concerns two symmetry sectors, each
computed coherently.
-/

theorem sumRule (s p x : Rat) :
    wEven s p x + wOdd s p x =
      2*((amplitude s p x)^2 + (amplitude s p (-x))^2) := by
  unfold wEven wOdd evenPart oddPart
  grind

/-!
## Example — equal weights at one angle

Take `s = 1`, `p = 2` and `x = 1/2`. The two assignments have
amplitudes `2` and `0`. Either sign gives intensity four. Moving
to a right angle changes both amplitudes to one and separates the
two predictions.
-/

theorem equalAtSixty :
    wEven 1 2 (1/2) = 4 ∧ wOdd 1 2 (1/2) = 4 := by
  unfold wEven wOdd evenPart oddPart amplitude
  grind

/-!
## Exercise 1 — Find the node

What does each sector predict at a right angle for arbitrary
coefficients? Which conclusion persists even with extra waves?

**Hint.** The reflected direction has the same cosine when `x = 0`.

**Solution.** Both assignments have amplitude `s` at zero cosine,
so the squared sum is `4s²` and the squared difference is zero.
For an amplitude depending only on the polar cosine, the difference reads
`f(0) − f(0)`. The antisymmetric node is independent of the
two-wave approximation.
-/

theorem rightAngle (s p : Rat) :
    wEven s p 0 = 4*s^2 ∧ wOdd s p 0 = 0 := by
  unfold wEven wOdd evenPart oddPart amplitude
  grind

theorem generalNode (f : Rat → Rat) :
    (f 0 - f (-0))^2 = 0 := by
  grind

/-!
## Exercise 2 — Compare two directions

At two physical cosines `x` and `2x`, how does each intensity
change? Assume `|x| ≤ 1/2` so both directions exist.

**Hint.** Apply the selection lemma before squaring.

**Solution.** The even amplitude stays at `2s`. The odd amplitude
changes from `2px` to `4px`. Its weight is therefore multiplied
by four. This multiplicative statement also works if `p = 0` or
`x = 0`, where a ratio would be undefined.
-/

theorem doubleCosine (s p x : Rat) :
    wEven s p (2*x) = wEven s p x ∧
    wOdd s p (2*x) = 4 * wOdd s p x := by
  unfold wEven wOdd
  rw [(selectWaves s p (2*x)).1, (selectWaves s p x).1,
      (selectWaves s p (2*x)).2, (selectWaves s p x).2]
  grind

/-!
## Scope

The polynomial equalities extend to all rational `x`. Only the
interval from minus one to one describes angles. Real coefficients
simplify the intensities, and additional partial waves can change
the scaling law. The node requires antisymmetry and independence of azimuth. Exchange also shifts the azimuth by half a turn, so an azimuth-dependent amplitude can evade this argument.
-/

end YearFour.NuclearReactions

namespace YearFour.NuclearReactions.Course

/-!
# 02 · Selection rules for an outgoing pair

## Combining spin and parity

Assume rotational symmetry and parity conservation in an abstract
two-body transition. The initial total angular momentum is three
and its parity is positive. The two outgoing spins can couple to
`s = 0` or `s = 1`. Their intrinsic parities have negative product.
Let `l` be the nonnegative relative orbital angular momentum.

The angular momentum triangle requires `l ≤ 3+s`,
`3 ≤ l+s` and `s ≤ l+3`. Spatial parity contributes `(−1)^l`.
A positive final parity therefore requires an odd `l`.

**Selection theorem.** The only orbital label left is three.

**Proof.** With `s ≤ 1` the first inequality gives `l ≤ 4`.
The second gives `l ≥ 2`. Among two, three and four, only three
is odd. For either value of `s` the triangle admits three. A
conservation law can exclude an amplitude without specifying
the size of the remaining one.
-/

def triangleAtThree (l s : Nat) : Prop :=
  l ≤ 3+s ∧ 3 ≤ l+s ∧ s ≤ l+3

theorem oddOutgoing (l s : Nat) (hs : s ≤ 1) :
    (triangleAtThree l s ∧ l % 2 = 1) ↔ l = 3 := by
  unfold triangleAtThree
  omega

/-!
## Worked example

With `s = 0` the inequalities reduce to `l ≤ 3` and `3 ≤ l`.
The orbital factor is then negative. Combined with the negative
intrinsic product it gives positive total parity.

## Exercise 3 · Reverse the intrinsic parity product

Keep the initial state but take a positive product of final
intrinsic parities. Which pairs `(l,s)` can pass both tests?

**Hint.** The orbital label must now be even.

**Solution.** The interval remains from two through four. The even
labels are two and four. Neither is allowed with spin zero since
that would force three. With spin one both endpoints satisfy all
three triangle inequalities.
-/

theorem evenOutgoing (l s : Nat) (hs : s ≤ 1) :
    (triangleAtThree l s ∧ l % 2 = 0) ↔ s = 1 ∧ (l = 2 ∨ l = 4) := by
  unfold triangleAtThree
  omega

/-!
## Scope

The proof uses the angular momentum addition rule and a specified
parity symmetry. Identical-particle exchange or extra conserved
quantities may impose additional restrictions.

# 03 · Statistical independence and hidden classes

## A test for a common distribution

Imagine a long-lived intermediate state reached from either of
two entrance labels. Suppose that once this state is specified,
the relative weights of two outcomes no longer depend on the
entrance. Write `x,y` for the total entrance weights and `p,1−p`
for the common conditional probabilities. The four joint weights
are `xp, x(1−p), yp, y(1−p)` in row order.

**Independence test.** The determinant of this table must vanish.

**Proof.** The two diagonal products each contain `xy p(1−p)`.
Subtracting gives zero even when one row is absent. This test
avoids division by a row total. A zero row, however, provides no
information about the conditional probabilities in that row.
-/

def tableDet (a b c d : Rat) := a*d-b*c

theorem singleClass (x y p : Rat) :
    tableDet (x*p) (x*(1-p)) (y*p) (y*(1-p)) = 0 := by
  unfold tableDet
  grind

/-!
## Worked example

For row weights four and twelve and common probability one
quarter, the rows are `(1,3)` and `(3,9)`. Their raw intensities
differ substantially. Nevertheless the determinant is
`1·9−3·3 = 0` and each conditional fraction is one quarter.

## Exercise 4 · Pool two classes

Suppose two unobserved classes have deterministic but different
outcomes. Class one gives rows `(3,0)` and `(1,0)`. Class two
gives `(0,1)` and `(0,3)`. Test the classes and their sum.

**Hint.** Add matching entries before taking the last determinant.

**Solution.** Each class has a zero column and thus determinant
zero. The combined rows are `(3,1)` and `(1,3)`, giving
`3·3−1·1 = 8`. The first outcome now occupies three quarters of
one row and one quarter of the other. Pooling classes with
different weights can create apparent memory of the entrance.
-/

theorem pooledClasses :
    tableDet 3 0 1 0 = 0 ∧ tableDet 0 1 0 3 = 0 ∧
    tableDet (3+0) (0+1) (1+0) (0+3) = 8 := by
  unfold tableDet
  grind

/-!
## Scope

The model adds probabilities for distinct unresolved classes.
If indistinguishable paths retain phase coherence, amplitudes
must be combined before forming intensities.

# 04 · Reading the width of an isolated line

## A dimensionless profile

Near a single isolated resonance, assume a complex response
proportional to `1/(x+i)`, with `x` the signed offset measured in
units of a positive scale `h`. Its squared magnitude, normalized
to one at the center, is `I = 1/(1+x²)`. The equivalent equation
`(1+x²)I = 1` is convenient for exact algebra.

**Half-height theorem.** The intensity is one half exactly when
the offset is `+1` or `−1`. The full width at half maximum is
therefore `2h` in the original units.

**Proof.** At half height the profile equation reads
`1+x² = 2`. The difference `x²−1` factors as `(x−1)(x+1)`.
There are no zero divisors among rational numbers, so one factor
vanishes. Conversely either offset gives `2I = 1`. The center
is indeed a maximum because `1+x²` cannot fall below one.
-/

def lineEquation (x I : Rat) : Prop := (1+x^2)*I = 1

theorem halfHeight (x I : Rat) (h : lineEquation x I) :
    I = 1/2 ↔ x = 1 ∨ x = -1 := by
  unfold lineEquation at h
  grind

/-!
## Worked example

A line centered at coordinate ten with scale three crosses half
height at seven and thirteen. The full width is six. Both points
are equally far from the center because the line depends on the
square of the displacement.

## Exercise 5 · Include a constant background

Suppose the observed signal is `B + A I` with `A ≠ 0`. At which
signal value should we measure the same width?

**Hint.** Halve the peak excess above the baseline.

**Solution.** The central signal is `B+A` and the baseline is
`B`. Their midpoint is `B+A/2`. Equating the observed signal to
this value gives `A(I−1/2)=0`. Since `A` is nonzero the original
half-height criterion follows, hence the offsets are unchanged.
-/

theorem baselineMidpoint (x I A B : Rat) (h : lineEquation x I) (ha : A ≠ 0) :
    B + A*I = B + A/2 ↔ x = 1 ∨ x = -1 := by
  rw [← halfHeight x I h]
  grind

/-!
## Scope

The line is isolated and the background adds to intensity. A
coherent background can alter the shape through interference,
and finite resolution can broaden a measured profile.

# 05 · Shape information in a quadrupole

## Removing uniform size

For a centered distribution let `X,Y,Z` be the mean squares of
the three Cartesian coordinates. Their sum `S` is the mean square
radius. Define a diagonal quadrupole component along the first
axis by `Qx = 3X−S`, and cyclically for the other two. An
isotropic distribution has equal second moments and hence zero
diagonal quadrupole.

**Trace theorem.** The three components sum to zero. Increasing
all three second moments by the same amount leaves every
quadrupole component unchanged.

**Proof.** The positive contributions in the sum give `3S` and
the three subtractions give `−3S`. Under a common increase `t`,
each numerator `3X` grows by `3t`, exactly the increase in `S`.
The components thus isolate directional differences.
-/

def quad (X Y Z : Rat) := 3*X-(X+Y+Z)

theorem quadrupoleTrace (X Y Z t : Rat) :
    quad X Y Z + quad Y Z X + quad Z X Y = 0 ∧
    quad (X+t) (Y+t) (Z+t) = quad X Y Z ∧
    quad (Y+t) (Z+t) (X+t) = quad Y Z X ∧
    quad (Z+t) (X+t) (Y+t) = quad Z X Y := by
  unfold quad
  grind

/-!
## Worked example

With `X=Y=2` and `Z=5` the total is nine and the quadrupole
components are `−3,−3,6`. A positive third component indicates
larger spread along that axis relative to the mean.

## Exercise 6 · Recover an axially symmetric shape

Suppose `X=Y`. Recover the transverse and longitudinal second
moments from `S` and the longitudinal quadrupole `Q`.

**Hint.** Solve the longitudinal definition for `Z` first.

**Solution.** Since `Q=3Z−S`, one has `Z=(S+Q)/3`.
Then `2X=S−Z=(2S−Q)/3`, so `X=Y=(2S−Q)/6`. The example gives
`Z=15/3=5` and `X=12/6=2`.
-/

theorem axialReconstruction (X Z S Q : Rat)
    (hs : S = 2*X+Z) (hq : Q = quad Z X X) :
    Z = (S+Q)/3 ∧ X = (2*S-Q)/6 := by
  unfold quad at hq
  grind

/-!
## Scope

These second moments do not specify a full distribution. We have
chosen principal axes so that mixed moments are absent. A general
quadrupole also includes off-diagonal entries.

# 06 · Longitudinal motion and rapidity differences

## Two useful momentum components

Use `c = 1`. For energy `E` and longitudinal momentum `p` define
`u=E+p` and `v=E−p`. Their product is `E²−p²`, the squared
transverse mass on the relativistic mass shell. Restrict to
`E>|p|` when taking logarithms. The rapidity is
`y = (1/2) log(u/v)`.

For a common longitudinal boost the components scale by positive
factors `a,b` with `ab=1`. Consequently each rapidity shifts by
`(1/2)log(a/b)`, independently of the particle.

**Pair theorem.** The cross products `u₁v₂` and `v₁u₂` are each
invariant. Their ratio encodes twice the rapidity difference
through its logarithm.

**Proof.** The transformed first product is `au₁·bv₂`. Collecting
the factors gives `ab u₁v₂ = u₁v₂`. The other product works in
the reverse order. Dividing the two products gives
`(u₁/v₁)/(u₂/v₂)`, so the logarithm subtracts the two doubled
rapidities.
-/

theorem longitudinalPairs (a b u₁ v₁ u₂ v₂ : Rat) (h : a*b = 1) :
    (a*u₁)*(b*v₂) = u₁*v₂ ∧ (b*v₁)*(a*u₂) = v₁*u₂ := by
  grind

/-!
## Worked example

Let the first pair be `(6,2)` and the second `(4,4)`.
The cross products are 24 and 8. Doubling every first component
and halving every second one gives `(12,1)` and `(8,2)`. The
cross products remain 24 and 8, hence the rapidity difference
is still half the logarithm of three.

## Exercise 7 · Compare velocities without logarithms

Show that equal cross products for two positive-energy particles
imply equal longitudinal velocities.

**Hint.** Write the products in terms of energies and momenta.

**Solution.** Subtracting the products cancels `E₁E₂` and
`p₁p₂`, giving `2(p₁E₂−p₂E₁)`. Equality therefore gives
`p₁E₂ = p₂E₁`. Division by the positive product of energies
gives equal velocities. The polynomial equivalence also proves
the converse.
-/

theorem velocityTest (E₁ p₁ E₂ p₂ : Rat) :
    (E₁+p₁)*(E₂-p₂) = (E₁-p₁)*(E₂+p₂) ↔ p₁*E₂ = p₂*E₁ := by
  grind

/-!
## Scope

The proofs check the multiplicative boost law and the velocity
criterion. Logarithms require strictly positive components. A
massless particle exactly along the axis lies at a singular limit.
-/

/-!
# 07 · Redistributing transition strength among mixed states

## A sum over a complete final pair

Let a single initial state couple to two orthogonal final basis
states through real amplitudes `u,v`. Suppose the observable final
states are rotated mixtures. With `c²+s² = 1` their transition
amplitudes are `cu+sv` and `−su+cv`. For these reduced strengths
we remove common kinematic factors and square each amplitude.

**Strength theorem.** The sum over the final pair equals `u²+v²`.
Moreover the difference of the two strengths equals
`(c²−s²)(u²−v²)+4csuv`.

**Proof.** In the sum, the mixed terms `2csuv` and `−2csuv`
cancel. In the difference they add. The remaining square
coefficients are `c²+s²` for both terms in the sum and opposite
values `±(c²−s²)` in the difference. The total is insensitive
to mixing, while an individual line can be very sensitive.
-/

def strengthA (c s u v : Rat) := (c*u+s*v)^2
def strengthB (c s u v : Rat) := (-s*u+c*v)^2

theorem strengthSum (c s u v : Rat) (h : c^2+s^2 = 1) :
    strengthA c s u v + strengthB c s u v = u^2+v^2 ∧
    strengthA c s u v - strengthB c s u v =
      (c^2-s^2)*(u^2-v^2) + 4*c*s*u*v := by
  unfold strengthA strengthB
  grind

/-!
## Worked example

For `(u,v)=(3,4)` and `(c,s)=(3/5,4/5)` the amplitudes after
mixing are five and zero. All 25 strength units sit in one line.
The absent second line does not imply a vanishing original
coupling to the second basis state.

## Exercise 8 · A missing line

Suppose `(u,v)=(kc,ks)` for some `k`. Find both strengths and
interpret why one vanishes.

**Hint.** Take the scalar product with each rotated basis vector.

**Solution.** The first projection is `k(c²+s²)=k`. The second
is `−skc+cks=0`. Thus the strengths are `k²` and zero. This
alignment argument works for any real sign of the scale.
-/

theorem darkLine (c s k : Rat) (h : c^2+s^2 = 1) :
    strengthA c s (k*c) (k*s) = k^2 ∧
    strengthB c s (k*c) (k*s) = 0 := by
  have hp : c*(k*c)+s*(k*s) = k := by grind
  unfold strengthA strengthB
  rw [hp]
  grind

/-!
## Scope

The sum is over the entire two-dimensional final subspace and
uses a common reduced normalization. Omitted final states and
different energy-dependent weights change the observable total.

# 08 · Detailed balance with fermionic exclusion

## A reversible pair transition

Take four distinct abstract one-particle states with occupation
probabilities `a,b,c,d` in the unit interval. Assume independent
occupations and equal microscopic transition coefficients in both
directions. To move a pair from the first two states to the last
two, both initial states must be filled and both final states
empty. The corresponding weight is `ab(1−c)(1−d)`.

**Balance theorem.** Suppose each occupation `f` has a finite
odds parameter `r` satisfying `f=r(1−f)`. Forward and reverse
weights agree whenever the products of the initial and final odds
agree.

**Proof.** Replace `a` and `b` by their odds times their vacancy
probabilities. The forward weight now equals the product of all
four vacancies times the first pair of odds. Applying the same
argument to `c,d` in the reverse weight gives the same vacancy
product and the other two odds. The hypothesis equates them.
-/

def pairWeight (a b c d : Rat) := a*b*(1-c)*(1-d)

theorem equilibriumWeight (a b c d r s u v : Rat)
    (ha : a = r*(1-a)) (hb : b = s*(1-b))
    (hc : c = u*(1-c)) (hd : d = v*(1-d)) (eq : r*s = u*v) :
    pairWeight a b c d = pairWeight c d a b := by
  have h₁ : a*b = (r*s)*((1-a)*(1-b)) := by
    calc
      a*b = (r*(1-a))*(s*(1-b)) := by rw [← ha, ← hb]
      _ = _ := by grind
  have h₂ : c*d = (u*v)*((1-c)*(1-d)) := by
    calc
      c*d = (u*(1-c))*(v*(1-d)) := by rw [← hc, ← hd]
      _ = _ := by grind
  unfold pairWeight
  rw [h₁, h₂, eq]
  grind

/-!
## Worked example

Take occupations `1/3,2/3,1/2,1/2`. Their odds are
`1/2,2,1,1`, so the products match. Both transition weights
equal `1/18`. Zero net change is compatible with ongoing
transitions in both directions.

## Exercise 9 · A boundary case without finite odds

If the third state is certainly occupied, evaluate both weights
and explain why the preceding odds argument cannot be used.

**Hint.** Substitute `c=1` directly into the vacancy factors.

**Solution.** The forward weight vanishes because `1−c=0`.
The reverse weight becomes `d(1−a)(1−b)`. No finite `u` can
solve `1=u(1−1)`. The original polynomial weights remain well
defined even though that parametrization fails.
-/

theorem filledDestination (a b d : Rat) :
    pairWeight a b 1 d = 0 ∧ pairWeight 1 d a b = d*(1-a)*(1-b) ∧
    ¬ ∃ u : Rat, 1 = u*(1-1) := by
  unfold pairWeight
  grind

/-!
## Scope

This is a discrete occupation model with factorized probabilities.
A full transport equation also accounts for correlations, phase
space, the interaction kernel and conservation constraints.
-/

end YearFour.NuclearReactions.Course

namespace YearFour.NuclearReactions.Workshop

/-!
# 09 · Workshop on polarization and collective response

A normalized asymmetry can reveal structure that disappears from
a total count. A collective mode can likewise preserve a total
while moving its components in opposite directions.

## Worked example

Suppose two spin projections carry weights eighteen and twelve.
Their total is thirty and their difference is six. The polarization,
defined as difference divided by total, is one fifth. Multiplying
both weights by ten gives the same ratio.

## Exercise 10 · Recover a spin population from a contrast

A pair of nonnegative populations `u,d` has positive total `N`
and polarization `P`, with `NP=u−d`. Determine both fractions.
For `P=−1/3` find the ratio of the two populations.

**Hint.** Add and subtract the equations for total and difference.

**Solution.** Adding yields `2u=N(1+P)` and subtracting gives
`2d=N(1−P)`. Division by `2N` gives the fractions
`(1+P)/2` and `(1−P)/2`. At the stated polarization these
are one third and two thirds, so the upper population is half
the lower. Writing the equations before division makes the role
of nonzero total explicit.
-/

theorem polarizationInverse (u d N P : Rat)
    (ht : u+d=N) (hp : u-d=N*P) :
    2*u = N*(1+P) ∧ 2*d = N*(1-P) ∧ (P = -1/3 → 2*u=d) := by
  grind

/-!
## Exercise 11 · Separate a collective oscillation from translation

Two overlapping components of a system have positive weights
`p,n` and small displacements `x,y` on a line. In the center frame
`px+ny=0`. If the measured relative displacement is `r=x−y`,
recover the two displacements and compare their signs.

**Hint.** Multiply the relative displacement by each weight in turn.

**Solution.** The equations give `nr=nx−ny=(p+n)x` and
`pr=px−py=−(p+n)y`. Hence `x=nr/(p+n)` and `y=−pr/(p+n)`.
A nonzero relative displacement makes the components move in
opposite directions. For equal weights their excursions have equal
magnitude. A common translation would instead have `r=0`.
-/

theorem collectiveDisplacement (p n x y r : Rat)
    (hc : p*x+n*y=0) (hr : r=x-y) :
    (p+n)*x=n*r ∧ (p+n)*y = -(p*r) ∧
    (p=n → (p+n)*(x+y)=0) := by
  rw [hr]
  grind

/-!
## Exercise 12 · Test the curvature of an energy curve

Let `u` denote density offset from a reference value. A local
energy per constituent is modeled by
`E(u)=a+bu+cu²+du³`. Show how three equally spaced samples
separate the quadratic stiffness from the constant, slope and
cubic asymmetry.

**Hint.** Compare the average of the two outer samples with the
middle one.

**Solution.** Adding `E(h)` and `E(−h)` cancels both odd powers.
The sum is `2a+2ch²`. Subtracting `2E(0)` leaves `2ch²`.
For nonzero `h` the second difference divided by `h²` thus gives
the curvature `2c` at the origin. A quartic correction `wu⁴`
would bias that estimate by `2wh²`.
-/

def energy (a b c d w u : Rat) := a+b*u+c*u^2+d*u^3+w*u^4

theorem symmetricCurvature (a b c d w h : Rat) :
    energy a b c d w h + energy a b c d w (-h) -
      2*energy a b c d w 0 = h^2*(2*c+2*w*h^2) := by
  unfold energy
  grind

/-!
## Scope

These are reduced descriptions of population imbalance, a single
collective coordinate and a local equation of state. The curvature
identity quantifies a polynomial approximation without assigning
material parameters or extrapolating beyond the sampled region.
-/

end YearFour.NuclearReactions.Workshop
