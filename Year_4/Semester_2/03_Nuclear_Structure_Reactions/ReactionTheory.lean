import Std

/-!
**Quantum Collision Theory**

Discover what a measured flux leaves undetermined.

**Starting point.** A channel labels a distinguishable asymptotic configuration. Each incoming or outgoing wave has an amplitude. In flux-normalized channels its squared magnitude measures fractional flux.

**Route.** Amplitudes and relative motion. Then explore partial waves and inference.
-/

namespace YearFour.ReactionTheory

/-!
# 01 · What one scattering channel can tell us

Suppose an incoming wave has unit flux. An observer can distinguish
the outgoing wave in the original channel, but several other final
states look identical to this observer. How much total probability
has gone into the unresolved channels?

## Amplitude and flux

Fix one angular momentum and one incoming state. Normalize outgoing
channel amplitudes so that squared moduli count fractions of the
incoming flux. Let `S` denote the complex amplitude for return to the
original channel. We write `S = 1 + 2 i t`, with `i² = −1` and
`t = a + i b`. Thus the real and imaginary parts of `S` are
`1 − 2b` and `2a`. The constant one is the undisturbed wave.

We represent the two components by rational numbers. For a pair
`(x,y)` the squared modulus is `x² + y²`. Assume conservation of
total probability across all channels. The remaining fraction is
then one minus the return probability.
-/

def normSq (x y : Rat) := x^2 + y^2
def returned (a b : Rat) := normSq (1 - 2*b) (2*a)
def missing (a b : Rat) := 1 - returned a b

/-!
**Flux identity.** The unresolved fraction is
`4(b − |t|²)`.

**Proof.** Expand `|S|² = (1 − 2b)² + 4a²` to obtain
`1 − 4b + 4b² + 4a²`. Subtraction from one gives the identity.
The term linear in `b` comes from interference with the undisturbed
wave.
-/

theorem fluxIdentity (a b : Rat) :
    missing a b = 4*(b - normSq a b) := by
  unfold missing returned normSq
  grind

/-!
**Elasticity criterion.** All flux returns in this channel exactly
when the imaginary component of `t` equals `|t|²`.

**Proof.** Full return means the missing fraction vanishes. In the
flux identity the factor four is nonzero, so the other factor must
vanish. Conversely, substituting `b = |t|²` into the same identity
gives zero missing flux.
-/

theorem elasticIff (a b : Rat) :
    returned a b = 1 ↔ b = normSq a b := by
  have h := fluxIdentity a b
  unfold missing at h
  grind

/-!
## Geometry of the amplitude

**Circle theorem.** The return probability is four times the
squared distance of `(a,b)` from `(0,1/2)`.

**Proof.** Rewrite `1 − 2b` as `−2(b − 1/2)` and square it.
The other component contributes `4a²`. Factoring out four gives
the result. Hence purely elastic amplitudes lie on the circle of
radius one half around this point.
-/

theorem circleForm (a b : Rat) :
    returned a b = 4 * normSq a (b - 1/2) := by
  unfold returned normSq
  grind

/-!
## Example — a nonzero amplitude with full return

Set `a = 3/10` and `b = 1/10`. Then `|t|² = 10/100 = b`.
Equivalently, the return wave has components `4/5` and `3/5`.
Their squares sum to one even though the wave has changed phase.
-/

theorem elasticExample :
    normSq (3/10) (1/10) = 1/10 ∧ returned (3/10) (1/10) = 1 := by
  unfold returned normSq
  grind

/-!
## Exercise 1 — Locate the center

At `a = 0`, `b = 1/2`, find the return probability and the
unresolved fraction. Explain why the amplitude `t` is nonzero here.

**Hint.** Compute the two components of `S` before squaring.

**Solution.** Both components vanish because `1 − 2(1/2) = 0`
and `2a = 0`. Thus the return probability is zero and the remaining
fraction is one. The contribution `2 i t = −1` has canceled the
undisturbed term. Indeed `|t|² = 1/4`.
-/

theorem centerExample :
    returned 0 (1/2) = 0 ∧ missing 0 (1/2) = 1 ∧
    normSq 0 (1/2) = 1/4 := by
  unfold missing returned normSq
  grind

/-!
## Exercise 2 — Ambiguity in a flux measurement

Show that replacing `(a,b)` by `(a,1−b)` preserves the missing
fraction. Can the measured fraction determine `b` uniquely?

**Hint.** Examine the real part of the return wave.

**Solution.** The real part becomes `1−2(1−b) = −(1−2b)`.
Its square is unchanged, and the imaginary part stays fixed.
Consequently both fluxes are unchanged. At `a = 0` the distinct
values `b = 1/4` and `b = 3/4` each give missing fraction `3/4`.
-/

theorem reflection (a b : Rat) :
    missing a (1-b) = missing a b := by
  unfold missing returned normSq
  grind

theorem ambiguousFlux :
    missing 0 (1/4) = 3/4 ∧ missing 0 (3/4) = 3/4 ∧
    (1/4 : Rat) ≠ 3/4 := by
  unfold missing returned normSq
  grind

/-!
## Scope

The equalities hold for rational components. A physical return
amplitude also requires `|S|² ≤ 1`, so a negative missing fraction
would signal inconsistent inputs. This single-channel description
leaves the distribution among other states undetermined.
-/

end YearFour.ReactionTheory

namespace YearFour.ReactionTheory.Course

/-!
# 02 · Separating motion of the center and motion within a pair

## Two free particles before a collision

Take two positive masses `m,n` moving along a line with velocities
`u,v`. The total momentum is `P = mu+nv`. A force that depends
only on separation acts on the relative coordinate, so it is
useful to know how much kinetic energy belongs to that coordinate.

**Energy partition theorem.** If `M=m+n` and `K=(mu²+nv²)/2`,
then `2MK = P² + mn(u−v)²`. Dividing by `2M` identifies a center
term `P²/(2M)` and a relative term with reduced mass `mn/M`.

**Proof.** Multiplying out `M(mu²+nv²)` gives the two diagonal
terms `m²u²,n²v²` and the extra terms `mn(u²+v²)`. The square
of the momentum contains the same diagonal terms and a cross term
`2mnuv`. Their difference is `mn(u²−2uv+v²)`. This argument
works independently along each Cartesian axis.
-/

def pairImpulse (m n u v : Rat) := m*u+n*v
def kineticPair (m n u v : Rat) := (m*u^2+n*v^2)/2

theorem energyPartition (m n u v : Rat) :
    2*(m+n)*kineticPair m n u v =
      (pairImpulse m n u v)^2 + m*n*(u-v)^2 := by
  unfold kineticPair pairImpulse
  grind

/-!
## Worked example

For masses two and one, velocities one and minus two give zero
total momentum. Directly, `K = (2+4)/2 = 3`. The reduced mass
is `2/3` and the relative speed is three. Its kinetic energy is
`(2/3)·9/2 = 3`, accounting for the entire total.

## Exercise 3 · Change the observer

Subtract a common speed `w` from both velocities. Which part
of the decomposition remains fixed?

**Hint.** Compute the transformed total momentum first.

**Solution.** The new momentum is `P−(m+n)w`. Subtracting the
shifted velocities still gives `u−v`. The relative energy is
therefore invariant, while the center energy may change. A frame
moving with `w=P/M` carries no center kinetic energy.
-/

theorem movingObserver (m n u v w : Rat) :
    pairImpulse m n (u-w) (v-w) = pairImpulse m n u v - (m+n)*w ∧
    m*n*((u-w)-(v-w))^2 = m*n*(u-v)^2 := by
  unfold pairImpulse
  grind

/-!
## Scope

The partition uses Galilean kinematics. The polynomial identity
also holds for formal mass labels, but interpreting the division
requires positive total mass.

# 03 · Angular averages and partial waves

## Why interference can disappear

Let `x = cos θ` and assume azimuthal symmetry. After division by
the full solid angle, averaging is integration over `−1 ≤ x ≤ 1`
with weight `1/2`. A monomial `x^(2k)` has average `1/(2k+1)`
by the power rule. Retain the angular functions `1` and
`P₂(x) = (3x²−1)/2` with real coefficients `a,b`.

**Average theorem.** For `F(x) = a+bP₂(x)`, the average of
`F²` is `a²+b²/5`.

**Proof.** Write `F = c+dx²` with `c=a−b/2` and `d=3b/2`.
Then `F² = c²+2cdx²+d²x⁴`. The averages of the three powers
are `1,1/3,1/5`. Substituting for `c,d` cancels `−ab` against
`ab` and leaves the coefficient `1/4−1/2+9/20 = 1/5` of `b²`.
-/

def meanEvenQuartic (w₀ w₂ w₄ : Rat) := w₀ + w₂/3 + w₄/5
def integratedPair (a b : Rat) :=
  meanEvenQuartic ((a-b/2)^2) (2*(a-b/2)*(3*b/2)) ((3*b/2)^2)

theorem angularMean (a b : Rat) : integratedPair a b = a^2+b^2/5 := by
  unfold integratedPair meanEvenQuartic
  grind

/-!
## Worked example

With `a = 1` and `b = 2` the amplitude is `3x²`. Its square
averages to `9/5`. At `x = 0` the two original angular components
cancel exactly, despite the positive integrated value.

## Exercise 4 · Distinguish two angular patterns

Reverse only the sign of `b`. Show what is lost by retaining just
the average and find the change in forward intensity.

**Hint.** At `x = 1` the second angular function has value one.

**Solution.** The average involves `b²` and so cannot distinguish
the signs. At the forward point the difference between the original
and reversed intensities is `(a+b)²−(a−b)² = 4ab`. The mixed
term survives at this particular direction.
-/

theorem angularAmbiguity (a b : Rat) :
    integratedPair a b = integratedPair a (-b) ∧
    (a+b)^2 - (a-b)^2 = 4*a*b := by
  rw [angularMean, angularMean]
  grind

/-!
## Scope

The average uses full angular coverage and two real partial waves.
The Lean calculation starts from the three stated monomial moments.

# 04 · Coupled channels exchange probability current

## The source term for one channel

Represent a pair of amplitudes by `z₁ = a+i b` and `z₂ = c+i d`.
Set `ℏ = 1`. Suppose their evolution obeys a two-channel Schrödinger
equation with diagonal energies `E,F` and common real coupling `v`.
For the first channel, `i z₁' = E z₁ + v z₂` implies
`a' = Eb+vd` and `b' = −Ea−vc`. The second channel obeys the
same rule with the components interchanged.

**Balance theorem.** The first population changes at rate
`2v(ad−bc)` and the second at its negative.

**Proof.** Differentiate `a²+b²` to get `2aa'+2bb'`.
Substitution cancels `2Eab` with `−2Eba`. What remains is
`2v(ad−bc)`. Exchanging the channels turns the determinant
`ad−bc` into `cb−da`, proving cancellation in the total rate.
-/

def populationRate (E v a b c d : Rat) :=
  2*a*(E*b+v*d) + 2*b*(-(E*a+v*c))

theorem channelBalance (E F v a b c d : Rat) :
    populationRate E v a b c d = 2*v*(a*d-b*c) ∧
    populationRate E v a b c d + populationRate F v c d a b = 0 := by
  unfold populationRate
  grind

/-!
## Worked example

Choose `z₁ = 3/5`, `z₂ = 4i/5` and `v = 1`. The state has unit
norm. The rates are `24/25` and `−24/25`. These are instantaneous
slopes, so they cannot simply be extrapolated over arbitrary times.

## Exercise 5 · Diagnose a zero rate

Suppose the second amplitude is a real multiple `k` of the first.
Does a nonzero coupling force an immediate population change?

**Hint.** Substitute `c=ka` and `d=kb` in the determinant.

**Solution.** The determinant becomes `akb−bka = 0`. The rate
therefore vanishes regardless of `E` and `v`. A subsequent change
of relative phase may make the future rate nonzero.
-/

theorem alignedChannels (E v a b k : Rat) :
    populationRate E v a b (k*a) (k*b) = 0 := by
  unfold populationRate
  grind

/-!
## Scope

The differential equation and the product rule are inputs to this
instantaneous algebraic calculation. Solving a time-dependent
scattering problem requires additional boundary data.

# 05 · What a continuum bin discards

## Averaging two samples

A continuum calculation replaces a range of states by a finite
description. Consider one interval sampled at two equally weighted
points. A real amplitude takes values `a,b`. If we replace it by
its average, how well is the average intensity represented?

**Resolution theorem.** The mean intensity exceeds the square of
the mean by `(a−b)²/4`, with equality exactly when `a=b`.

**Proof.** Use denominator four. The numerator of the discrepancy
is `2a²+2b²−(a²+2ab+b²) = (a−b)²`. A rational square is
nonnegative, and its only zero is at zero. The discrepancy
therefore measures variation within the interval.
-/

def meanAmplitude (a b : Rat) := (a+b)/2
def intensityDefect (a b : Rat) := (a^2+b^2)/2 - (meanAmplitude a b)^2

theorem unresolvedVariation (a b : Rat) :
    intensityDefect a b = (a-b)^2/4 ∧ (intensityDefect a b = 0 ↔ a=b) := by
  unfold intensityDefect meanAmplitude
  grind

/-!
## Worked example

For values one and minus one the representative amplitude is zero.
Both sample intensities equal one. The predicted discrepancy is
`(1−(−1))²/4 = 1`. Cancellation in an amplitude average can erase
all visible weight in this example.

## Exercise 6 · Refine the description

Write two samples as `m−h` and `m+h`. What happens to the discrepancy
if the deviation `h` is halved while the center stays fixed?

**Hint.** First express the discrepancy using only `h`.

**Solution.** The sample difference is `−2h`, so the defect is
`h²`. For half the deviation the difference is `−h` and the
defect becomes `h²/4`. In both cases the mean is exactly `m`.
-/

theorem halfDeviation (m h : Rat) :
    meanAmplitude (m-h) (m+h) = m ∧
    meanAmplitude (m-h/2) (m+h/2) = m ∧
    4*intensityDefect (m-h/2) (m+h/2) = intensityDefect (m-h) (m+h) := by
  unfold intensityDefect meanAmplitude
  grind

/-!
## Scope

This diagnostic isolates a two-sample averaging error. A physical
continuum basis also needs normalization and couplings between
intervals. The algebra alone does not bound the full calculation.

# 06 · Can one reconstruct an interior wave function?

## A model of limited sensitivity

Suppose a normalized state is described by an interior amplitude
`u` and a tail amplitude `v` in two orthogonal modes. An idealized
observable is sensitive to the tail alone and gives intensity
`v²`. A second observable can mix in a known fraction `k` of
the interior, producing `I(k) = (v+ku)²`. All amplitudes are real.

**Sensitivity theorem.** Reversing the interior sign leaves the
tail intensity unchanged. The difference of the mixed intensities
is `4kuv`.

**Proof.** At `k = 0` both amplitudes are `v`. At general `k`,
expanding the two squares gives equal terms `v²+k²u²` and mixed
terms `2kuv` and `−2kuv`. Subtraction leaves just their difference.
The contrast is zero if either component is absent.
-/

def mixedIntensity (k u v : Rat) := (v+k*u)^2

theorem interiorContrast (k u v : Rat) :
    mixedIntensity 0 u v = mixedIntensity 0 (-u) v ∧
    mixedIntensity k u v - mixedIntensity k (-u) v = 4*k*u*v := by
  unfold mixedIntensity
  grind

/-!
## Worked example

For `u = 3/5`, `v = 4/5`, the tail intensity is `16/25` either
way. Setting `k = 1` gives `49/25` and `1/25`. The response can
exceed one because this unnormalized linear functional measures
relative intensity.

## Exercise 7 · Recover a cross term

For the same state one measures both `I(1)` and `I(−1)`. Recover
the product `uv` and the squared norm. Is the overall sign fixed?

**Hint.** Add as well as subtract the measurements.

**Solution.** The difference is `4uv` and the sum is
`2(u²+v²)`. Divide by four and two respectively. Simultaneously
changing both signs reverses the amplitude at every `k`, leaving
all intensities unchanged. The overall sign is undetermined.
-/

theorem reconstructPair (u v k : Rat) :
    (mixedIntensity 1 u v - mixedIntensity (-1) u v)/4 = u*v ∧
    (mixedIntensity 1 u v + mixedIntensity (-1) u v)/2 = u^2+v^2 ∧
    mixedIntensity k (-u) (-v) = mixedIntensity k u v := by
  unfold mixedIntensity
  grind

/-!
## Scope

This two-mode inverse problem distinguishes accessible combinations
from unobserved signs. Real spatial wave functions have many more
degrees of freedom than the pair considered here.
-/

/-!
# 07 · Ordered evolution through three channels

## Two pairwise rotations

Let three orthogonal channel states have real amplitudes `x,y,z`.
The first stage rotates channels one and two by
`(x,y) ↦ (cx−sy,sx+cy)`. The second rotates channels two and
three using parameters `a,b` in the same convention. Assume
`c²+s² = a²+b² = 1`. Each stage conserves total probability.

**Ordering theorem.** For the same initial state, the final
third amplitude after the first stage followed by the second
exceeds its reverse-order value by the signed quantity
`b[sx+(c−1)y]`.

**Proof.** Forward order gives `b(sx+cy)+az`. In reverse order
the second stage first creates `by+az` in the third channel.
The other stage then leaves this channel alone. Subtract the two
expressions. The terms involving `z` cancel. This is a concrete
reason for ordering evolution operators in a time-dependent model.
-/

def thirdForward (a b c s x y z : Rat) := b*(s*x+c*y)+a*z
def thirdReverse (a b y z : Rat) := b*y+a*z

theorem orderingEffect (a b c s x y z : Rat) :
    thirdForward a b c s x y z - thirdReverse a b y z =
      b*(s*x+(c-1)*y) := by
  unfold thirdForward thirdReverse
  grind

/-!
## Worked example

Start in channel one and use two quarter turns. Each sine is one
and each cosine zero. Forward evolution transfers the entire state
through channel two into channel three. Reverse evolution fails
to transfer any amplitude into channel three.

## Exercise 8 · Account for all the weight

Start with `(1,0,0)`. Compute the forward occupation of each
channel and verify that their sum is one.

**Hint.** Only the second component of `(c,s,0)` participates in
the next rotation.

**Solution.** The final vector is `(c,as,bs)`. Its populations
sum to `c²+(a²+b²)s² = c²+s² = 1`. In particular the terminal
population `b²s²` depends on both rotations.
-/

theorem cascadeNorm (a b c s : Rat)
    (h₁ : c^2+s^2 = 1) (h₂ : a^2+b^2 = 1) :
    c^2 + (a*s)^2 + (b*s)^2 = 1 ∧
    (thirdForward a b c s 1 0 0)^2 = b^2*s^2 := by
  unfold thirdForward
  grind

/-!
## Scope

The ordered maps are discrete unitary steps on a real subspace.
They illustrate a composition effect without approximating an
arbitrary time-dependent propagator by an unordered exponential.

# 08 · Identifiability from two independent observables

## An inverse problem near a reference model

Imagine that a small change of binding parameter `x` and a change
of continuum parameter `y` both affect a spectrum. Around a fixed
reference, approximate two measured deviations by the linear
responses `r=ax+by` and `s=cx+dy`. The coefficients are known
sensitivities. A large response in one bin can arise from either
parameter.

**Reconstruction theorem.** For `D=ad−bc` the two equations
imply `Dx=dr−bs` and `Dy=as−cr`. If `D ≠ 0`, both parameter
changes are uniquely fixed.

**Proof.** Multiply the first response by `d` and the second by
`b`. Subtraction eliminates `y`. To eliminate `x`, multiply the
second by `a` and subtract `c` times the first. The same
determinant multiplies both unknowns. No division is needed to
establish the two identities.
-/

theorem responseReconstruction (a b c d x y r s : Rat)
    (h₁ : r = a*x+b*y) (h₂ : s = c*x+d*y) :
    (a*d-b*c)*x = d*r-b*s ∧ (a*d-b*c)*y = a*s-c*r := by
  rw [h₁, h₂]
  grind

/-!
## Worked example

Let the first response be `2x+y` and the second `x−y`.
Readings five and one imply `3x=6`. Therefore `x=2` and `y=1`.
The two parameters affect the signs of the responses differently,
making their separation possible.

## Exercise 9 · More data without more information

Let the two readings instead be `2x+y` and `6x+3y`. Construct
a family of parameter changes preserving both.

**Hint.** A change of one in `x` can be offset by a change of
minus two in `y`.

**Solution.** For arbitrary `t` set `x'=x+t` and `y'=y−2t`.
The change of the first reading is `2t−2t`, and the second
changes by three times that amount. For `t≠0` this gives a
distinct pair with the same data. The determinant is zero.
-/

theorem blindResponse (x y t : Rat) (ht : t ≠ 0) :
    2*(x+t)+(y-2*t) = 2*x+y ∧
    6*(x+t)+3*(y-2*t) = 6*x+3*y ∧ x+t ≠ x := by
  grind

/-!
## Scope

These are local linear sensitivities. A nonzero determinant gives
algebraic uniqueness, while small determinants can amplify
measurement errors. Nonlinear models require additional checks.
-/

end YearFour.ReactionTheory.Course

namespace YearFour.ReactionTheory.Workshop

/-!
# 09 · Workshop on scattering data and model consistency

Scattering theory often compresses a vector or a function into a
few numbers. Check what is preserved in each reduction.

## Worked example

At large distance `R` a spherical wave has amplitude proportional
to `1/R`. Its intensity falls as `1/R²`, while the area subtended
by a fixed angular patch grows as `R²`. Doubling the distance
gives four times the area and a quarter of the intensity, leaving
the integrated flux unchanged.

## Exercise 10 · Recover an angle from momentum transfer

A particle has incoming and outgoing momenta of the same nonzero
magnitude `p`. In the scattering plane take the vectors `(p,0)`
and `(pc,ps)` with `c²+s²=1`. Derive the squared momentum transfer
`q²` and infer the angle when `q²=2p²`.

**Hint.** Subtract the vectors before squaring their components.

**Solution.** The squared length is
`p²[(c−1)²+s²] = p²(c²+s²−2c+1) = 2p²(1−c)`.
The specified transfer therefore gives `2p²c=0`. Since `p≠0`,
the cosine vanishes. The two momenta are perpendicular, regardless
of the sign of the transverse component.
-/

theorem perpendicularTransfer (p c s : Rat) (hp : p ≠ 0)
    (hn : c^2+s^2 = 1) :
    (p*c-p)^2+(p*s)^2 = 2*p^2 ↔ c = 0 := by
  have h : (p*c-p)^2+(p*s)^2 = 2*p^2*(1-c) := by grind
  rw [h]
  grind

/-!
## Exercise 11 · Match waves without fixing a normalization

At an interface let `u,d` be an interior radial wave value and
derivative and `v,e` the corresponding exterior values. Both
wave values are nonzero. Show why the condition `dv=eu` is
independent of the two normalizations. What happens at a node?

**Hint.** Scale each wave and its derivative by the same factor.

**Solution.** Write the matching residual as `dv−eu`. Rescaling
the interior by `a` and the exterior by `b` multiplies the
residual by `ab`. For nonzero scale factors its vanishing is
unchanged. Where both values are nonzero this tests equality of
the logarithmic derivatives. At a common node the residual is zero
for arbitrary derivatives. A separate derivative match is then
needed, since neither logarithmic derivative exists.
-/

theorem normalizationFree (u d v e a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*d)*(b*v) = (b*e)*(a*u) ↔ d*v = e*u := by
  have h : (a*d)*(b*v)-(b*e)*(a*u) = a*b*(d*v-e*u) := by grind
  grind

/-!
## Exercise 12 · Separate two overlapping continuum packets

Take two normalized real packets `u,v` with overlap `s`. A
truncated calculation uses the combination `w=v−ku`. Determine
`k` so that `w` is orthogonal to `u`, and compute its squared
norm. What fails if `s=1`?

**Hint.** Expand the inner products using bilinearity. Each norm
squared of an input is one.

**Solution.** Orthogonality requires `s−k=0`. The squared norm
of the new packet is `1−2ks+k²`, which reduces to `1−s²`.
At overlap one the new packet has zero norm and cannot be
normalized. At overlap `3/5` its squared norm is `16/25` and the
normalizing multiplier is `5/4`.
-/

theorem independentPacket (s k : Rat) (h : s-k=0) :
    1-2*k*s+k^2 = 1-s^2 ∧
    (s = 1 → 1-2*k*s+k^2 = 0) ∧
    (s = 3/5 → (5/4)^2*(1-2*k*s+k^2) = 1) := by
  grind

/-!
## Scope

The calculations assume elastic planar kinematics, smooth real
radial solutions at the matching point, and a real inner product
for the packets. The overlap calculation checks the scalar
consequences of those inner products.
-/

end YearFour.ReactionTheory.Workshop
