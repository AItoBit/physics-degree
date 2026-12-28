import Std

/-!
**Atomic Spectroscopy**

Reconstruct levels and infer what a spectrometer resolves.

**Starting point.** An electron state has an energy and a set of quantum numbers. A transition from a higher to a lower level can release their energy difference as a photon.

**Route.** Line identification and calibration. Then explore multiplets, intensities and widths.
-/

namespace YearFour.Spectroscopy

/-!
# 01 · Reconstructing atomic levels from spectral lines

A spectrometer reports three lines. Two look like steps of a cascade,
and the third looks like a direct transition between its endpoints.
How can we test that assignment before we know the energies?

## The scale on which lines add

Assume that a photon carries the energy lost by the atom. Its energy
is `h c / λ`, where `h` is Planck's constant, `c` is the speed of light
and `λ` is the vacuum wavelength. Divide each level energy by `h c`
to obtain its **term value**. In these units the photon wavenumber
`1 / λ` is the difference of two term values. Use the same inverse
length unit throughout, for example inverse centimetres.

We represent term values by rationals. The signed interval from `u`
down to `l` is `u - l`. An emission line requires `u > l`. Signed
intervals also let us traverse an assignment in reverse.
-/

def line (u l : Rat) : Rat := u - l

/-!
## The cascade test

**Claim.** The direct interval equals the sum of the two cascade
intervals. Indeed, adding `u - m` and `m - l` cancels the intermediate
term `m`. This cancellation is why the test uses wavenumbers. Adding
wavelengths would instead add the reciprocals of the intervals.
-/

theorem cascade (u m l : Rat) : line u m + line m l = line u l := by
  unfold line
  grind

/-!
**Claim.** Changing the zero of energy leaves every interval intact.
Both endpoints gain the same offset, so subtraction removes it.
-/

theorem shift (u l z : Rat) : line (u + z) (l + z) = line u l := by
  unfold line
  grind

/-!
**Converse for three levels.** If two assignments agree on the two
cascade lines, the assignments differ by a single shift. Choose the
shift to match the lower terms. Equality of the lower intervals then
matches the middle terms, and equality of the upper intervals matches
the upper terms. No direct line is needed for this reconstruction.
-/

theorem reconstruct (u m l u' m' l' : Rat)
    (h₁ : line u m = line u' m') (h₂ : line m l = line m' l') :
    ∃ z : Rat, u' = u + z ∧ m' = m + z ∧ l' = l + z := by
  refine ⟨l' - l, ?_⟩
  unfold line at h₁ h₂
  grind

/-!
## Worked example

Fix the lowest term at 120. A lower step of 14 800 places the middle
term at 14 920. An upper step of 6 500 then puts the top at 21 420.
Subtract 120 to predict a direct line at 21 300. A missing direct
line need not invalidate the assignment. The interval calculation
says nothing about the transition probability.
-/

example : line 21420 14920 = 6500 ∧ line 14920 120 = 14800 ∧
    line 21420 120 = 21300 := by
  unfold line
  grind

/-!
## Exercise 1. Find an instrument offset

Each measured wavenumber includes the same additive error `b`.
Recover `b` from the measured upper step, lower step and direct line.

**Hint.** Count the copies of the error on each side of the cascade test.

**Solution.** Add the two measured steps and subtract the measured
direct line. The true intervals cancel. Two errors enter with a plus
sign and one with a minus sign, leaving exactly `b`. Readings 6503,
14803 and 21303 would therefore indicate an offset of 3.
-/

theorem recoverOffset (u m l b : Rat) :
    (line u m + b) + (line m l + b) - (line u l + b) = b := by
  have h := cascade u m l
  grind

/-!
## Exercise 2. Identify a blind spot

Suppose the instrument instead multiplies all intervals by a common
gain `g`. Can the cascade test detect this error?

**Hint.** Factor the gain out of the two measured steps.

**Solution.** The sum is `g` times the sum of the true steps. By
the cascade identity this is `g` times the true direct line, exactly
its measured value. Every gain passes the test. Determining that gain
requires an independent scale, such as a known nonzero reference line.
-/

theorem gainInvisible (u m l g : Rat) :
    g * line u m + g * line m l = g * line u l := by
  rw [← cascade u m l]
  grind

/-!
## Scope

These are exact identities for assigned levels and idealized instrument
errors. They do not identify a species, resolve blended lines or model
recoil. A successful sum test is a consistency check. Several unrelated
lines can satisfy it by coincidence.
-/

end YearFour.Spectroscopy

namespace YearFour.Spectroscopy.Course

/-!
# 02 · Counting an open subshell

## Why equivalent electrons matter

Fix one radial orbital with angular momentum number ℓ. Its projections run
from −ℓ to ℓ in unit steps. Each can carry either spin projection, giving
`m = 2(2ℓ + 1)` distinct slots. A slot can be occupied at most once.
We count independent two-electron basis states before interactions split
the energies.

## The pair count

There are `m²` ordered choices if repetition is allowed. Remove the
`m` choices that repeat a slot. Each unordered pair occurs in both
orders. Exchanging two electrons only reverses the sign of the
antisymmetric basis vector, so the two orders span the same line.
The dimension is therefore `m(m−1)/2`.

For the spin decomposition let `r = 2ℓ + 1`. There are `r²` pairs of
opposite spins, including equal projections. Each of the two parallel
spin sectors contributes `r(r−1)/2`. Adding gives the same total.
We keep the counts doubled in the equality to avoid rounding.
-/

theorem pairSectors (r : Nat) :
    (2*r) * (2*r) = 2*r + 2*(r*r) + 2*(r*(r-1)) := by
  cases r with
  | zero => decide
  | succ n =>
    simp only [Nat.succ_sub_one]
    grind

/-!
## Worked example

A p subshell has three orbital projections. Its 15 pairs split into
nine opposite-spin pairs and three in each parallel class. The
candidate terms ¹S, ¹D and ³P account for `1 + 5 + 9 = 15` states.
The leading number is the spin multiplicity and S, P, D denote
orbital angular momenta 0, 1, 2.

## Exercise 3 · Audit the d-subshell inventory

A proposed list for two d electrons contains singlets S, D, G and
triplets P, F. Check its dimension. Does the count alone establish
which terms occur?

**Hint.** Multiply each spin multiplicity by `2L + 1`.

**Solution.** The orbital letters correspond to L from zero through
four. The singlets supply 1, 5 and 9 states. The triplets supply
9 and 21. Their sum is 45, precisely the pair count for ten slots.
Agreement tests the dimension only. Different lists can have the same
sum, so antisymmetry and angular momentum still need separate checks.
-/

theorem dInventory :
    1 + 5 + 9 + 3*3 + 3*7 = 45 ∧ 2*45 = 10*(10-1) := by decide

/-!
## Scope

The counting assumes one open subshell. It says nothing about the
ordering of its energies or the admixture of other configurations.
-/

/-!
# 03 · Spin and orbital coupling in a doublet

## An interval set by one constant

Assume that orbital angular momentum L and spin S couple to a total J.
Use units with ℏ equal to one. Adopt an interaction energy `A L·S`.
Since `J = L + S`, taking the square gives
`2L·S = J² − L² − S²`. On an angular momentum state of label j, the
squared operator has eigenvalue `j(j+1)`.

Write `K(j)=j(j+1)`. For fixed L and S, subtracting the shift of j
from that of `j+1` cancels both constant terms. The remainder in
twice the energy is `A[(j+1)(j+2)−j(j+1)] = 2A(j+1)`. Use rational
labels to include half integers. Only allowed angular momenta represent
levels.
-/

def twiceShift (A L S j : Rat) :=
  A*(j*(j+1) - L*(L+1) - S*(S+1))

theorem adjacentLevels (A L S j : Rat) :
    twiceShift A L S (j+1) - twiceShift A L S j = 2*A*(j+1) := by
  unfold twiceShift
  grind

/-!
## Worked example

A doublet P term has L = 1 and S = 1/2. Its allowed j values are
1/2 and 3/2. The predicted interval is `3A/2`. If the upper-j
level lies 18 inverse centimetres higher, the coupling constant is
12 in those units.

## Exercise 4 · Locate the unsplit energy

For a doublet with L at least one, show that the degeneracy-weighted
mean of the shifts is zero.

**Hint.** The multiplicity of a j level is `2j+1`.

**Solution.** Substitution gives twice the lower-j shift as
`−A(L+1)` and twice the higher-j shift as `AL`. Their respective
weights are `2L` and `2L+2`. Multiplication gives equal and opposite
contributions. Division by the positive total weight preserves zero.
-/

theorem doubletCenter (A L : Rat) :
    (2*L)*twiceShift A L (1/2) (L-1/2) +
    (2*L+2)*twiceShift A L (1/2) (L+1/2) = 0 := by
  unfold twiceShift
  grind

/-!
## Scope

This model isolates one spin-orbit term. Strong configuration mixing
or additional magnetic interactions can change the intervals.
-/

/-!
# 04 · Reading a magnetic triplet

## From sublevels to photon energies

Use the weak-field approximation in which a level with magnetic
projection m has energy shift `g m b`. Here g is the level factor
and b is the product of the magnetic moment unit and the field.
All energies and factors below are rational. In emission the upper
shift enters with a plus sign and the lower one with a minus sign.

Let the lower projection be m and the upper one `m+q`. In an electric
dipole transition the permitted projection changes belong to
`−1, 0, 1`, subject to further selection rules. If both level factors
are g, subtracting the shifts cancels `gmb`. A fixed q therefore
gives the same photon energy for every admissible m.
-/

def component (E b gu gl m q : Rat) := E + b*(gu*(m+q)-gl*m)

theorem triplet (E b g m q : Rat) :
    component E b g g m q = E + b*g*q := by
  unfold component
  grind

/-!
## Worked example

With zero-field energy 800 and `bg = 3`, the three possible energies
are 797, 800 and 803. For the outer pair their mean recovers the
zero-field energy even if the central line is not visible.

## Exercise 5 · Diagnose unequal level factors

Two transitions have the same q. The lower projection in the second
is one unit larger. Compute their energy difference and explain
what a nonzero result implies in this model.

**Hint.** Keep the factors of the two levels separate.

**Solution.** Increasing m by one raises both magnetic projections.
The upper energy changes by `b gu` and the lower by `b gl`. Thus the
photon changes by `b(gu−gl)`. At nonzero field such a separation
requires different factors. For instance, factors 3/2 and 1 at
b = 4 give a separation of two energy units.
-/

theorem samePolarization (E b gu gl m q : Rat) :
    component E b gu gl (m+1) q - component E b gu gl m q =
    b*(gu-gl) := by
  unfold component
  grind

/-!
## Scope

The level factors and allowed transitions are inputs. Intensities,
polarization-dependent detection and strong-field reorganization
are outside the shift calculation.
-/

/-!
# 05 · Decay branches and measured power

## Two channels from one upper level

Suppose a population N can decay radiatively through two independent
channels with constant rates a and b. A rate is the expected number
of decays per excited atom per unit time. Assume no collisions or
reabsorption. The total rate per atom is `a+b`. Define lifetime τ
by `(a+b)τ = 1` and the first branching probability by `aτ`.
The sum of probabilities is one by distributivity.

For photon energies u and v, the powers are `Nu a` and `Nv b`.
To compare a power measurement with a branching fraction we must
undo the different photon energies. Multiplying the first power by v
and the second by u gives the common factor `Nuv` times the
respective decay rates.
-/

def power (N E rate : Rat) := N*E*rate

theorem bothBranches (a b τ : Rat) (h : (a+b)*τ = 1) :
    a*τ + b*τ = 1 := by grind

theorem photonWeight (N u v a b : Rat) :
    v*power N u a + u*power N v b = N*u*v*(a+b) := by
  unfold power
  grind

/-!
## Worked example

At rates three million and one million per second the lifetime is
250 nanoseconds. Three quarters of photons use the first branch.
If its photons carry twice the energy, its share of the emitted
power rises to `6/7`.

## Exercise 6 · Infer a branching fraction

The measured powers are equal. The first photon energy is twice
the second, with a nonzero population and nonzero second energy.
Find the first branching fraction.

**Hint.** Equal powers do not force equal photon counts.

**Solution.** Cancel the population and the second energy in the
power equality. The result is `2a=b`. Substitution in the lifetime
equation gives `3aτ=1`, so the first fraction is one third.
-/

theorem equalPowerFraction (N v a b τ : Rat)
    (hN : N ≠ 0) (hv : v ≠ 0)
    (same : power N (2*v) a = power N v b)
    (life : (a+b)*τ = 1) : 3*(a*τ) = 1 := by
  unfold power at same
  have z : N*(v*(2*a-b)) = 0 := by grind
  have z' := (Rat.mul_eq_zero.mp z).resolve_left hN
  have rel := (Rat.mul_eq_zero.mp z').resolve_left hv
  have scaled := congrArg (fun w => w*τ) rel
  grind

/-!
## Scope

The two channels exhaust the model. A nonradiative decay shortens
the lifetime and invalidates the photon normalization used here.
-/

/-!
# 06 · Decomposing the width of a line

## Unresolved velocity groups

A line can be broad because many atoms have different line-of-sight
velocities. Model an unresolved pair of equal-strength groups by
frequencies `c−d` and `c+d`. The center c includes any common
frequency shift. Each measurement has an independent instrumental
offset `−w` or `w` with equal probability.

The four possible observations have equal weights. Their offsets
from c sum to zero. The variance is the mean squared offset.
Pair opposite signs of w before averaging. Each pair contributes
`2d² + 2w²`, since its two mixed terms cancel. The observed
variance is therefore the sum of intrinsic and instrumental variances.
-/

def fourSquares (d w : Rat) :=
  (d+w)^2 + (d-w)^2 + (-d+w)^2 + (-d-w)^2

theorem independentWidths (d w : Rat) :
    fourSquares d w = 4*(d^2+w^2) := by
  unfold fourSquares
  grind

/-!
## Worked example

Two groups separated by 8 frequency units have d = 4. Instrumental
offsets of magnitude 3 give observed variance 25 and root-mean-square
width 5. Subtracting the widths directly would underestimate the
intrinsic spread.

## Exercise 7 · Expose a correlated error

Suppose the instrument always adds w to the upper group and subtracts
w from the lower group. What happens to the variance?

**Hint.** Only two of the four observations now occur.

**Solution.** Both observations lie a distance `|d+w|` from c.
The variance is `(d+w)²`, exceeding the independent expression by
the signed term `2dw`. For d = 4 and w = 3 it is 49. Independence
was responsible for the cancellation, even though the average
instrumental error was zero in both experiments.
-/

theorem correlatedWidths (d w : Rat) :
    4*(d+w)^2 - fourSquares d w = 8*d*w := by
  unfold fourSquares
  grind

/-!
## Scope

These are exact rational moments for a finite line model. A variance
is distinct from a full width at half maximum. Some ideal line profiles
do not even have a finite second moment.
-/

/-!
# 07 · Locating the limit of a spectral series

## Removing an unknown binding scale

Consider lines from one lower level to successively higher bound
states. Choose the lower level as the energy origin. Model the transition wavenumber by
`u = L − R/(n−δ)²`, where L is the series limit, R a positive
binding scale and δ a constant quantum defect. A nonzero defect
accounts approximately for the influence of a multielectron core.
Use an effective label `x=n−δ>0`.

Suppose the next line v has label `x+1`. The two missing intervals
satisfy `x²(L−u) = (x+1)²(L−v) = R`. Subtract the first
equation from the second. Since the difference of the two squared
labels is `2x+1`, one obtains
`(2x+1)L = (x+1)²v − x²u`. This determines the limit without
measuring the ionization edge directly.
-/

theorem seriesLimit (x L R u v : Rat)
    (firstLine : x^2*(L-u) = R) (secondLine : (x+1)^2*(L-v) = R) :
    (2*x+1)*L = (x+1)^2*v-x^2*u := by grind

/-!
## Worked example

For x = 2, take u = 775 and v = 900 in the same wavenumber
units. The weighted difference is `9·900−4·775=5000`.
Dividing by five gives L = 1000. The binding scale inferred
from the first line is `4·225=900`.

## Exercise 8 · Estimate the effect of a wrong line position

The higher line is measured too high by e. The lower line is
correct. Find the error in the inferred limit. Evaluate it when
x = 10 and e = 0.21.

**Hint.** Subtract the two reconstruction equations.

**Solution.** If U is the new limit, the lower-line contributions
cancel and `(2x+1)(U−L)=(x+1)²e`. The error is positive for a
positive shift. For the supplied numbers it is
`121·0.21/21=1.21`. Closely spaced high members amplify a
differential calibration error.
-/

theorem seriesSensitivity (x L U u v e : Rat)
    (old : (2*x+1)*L = (x+1)^2*v-x^2*u)
    (newFit : (2*x+1)*U = (x+1)^2*(v+e)-x^2*u) :
    (2*x+1)*(U-L) = (x+1)^2*e := by grind

example : (121 : Rat)*(21/100)/21 = 121/100 := by grind

/-!
## Scope

The defect was held fixed for adjacent levels. A varying defect
or an incorrectly assigned series produces a separate model error.
-/

/-!
# 08 · How a hydrogenic lifetime changes with charge

## Frequency and dipole strength compete

Compare a fixed electric dipole transition across ions with one
electron. Let Z be the nuclear charge in proton units. In the
nonrelativistic Coulomb model the energy scale grows as Z² and
the orbital length scale falls as 1/Z. Consequently the transition
frequency scales as Z² and the squared dipole matrix element as
1/Z², with angular factors unchanged.

Take the spontaneous rate to be `A=Cν³S`, where S denotes the
squared dipole strength and C is common to the comparison. Write f
and s for the reference frequency and strength. With
`ν=Z²f` and `Z²S=s`, the six powers of Z from frequency
leave four after accounting for the strength. Hence
`A=Z⁴ C f³s`.
-/

def dipoleRate (C f s : Rat) := C*f^3*s

theorem ionicRate (C Z f s S : Rat) (strength : Z^2*S = s) :
    dipoleRate C (Z^2*f) S = Z^4*dipoleRate C f s := by
  rw [← strength]
  unfold dipoleRate
  grind

/-!
## Worked example

For Z = 2 the transition frequency is four times the reference
frequency and the strength is one quarter as large. The rate
therefore rises by a factor of 16. A single-channel lifetime of
32 nanoseconds becomes 2 nanoseconds.

## Exercise 9 · Compare two decay branches

An excited level has two dipole branches with reference rates a
and b. Both scale by the same fourth power. Prove that the lifetime
scales inversely and that the first branching fraction is unchanged.

**Hint.** Use the rate sum times the lifetime as the normalization.

**Solution.** If τ and t are the old and new lifetimes,
`(a+b)τ=1=(a+b)Z⁴t`. Since the reference sum is nonzero we
obtain `Z⁴t=τ`. Multiplication by a now gives the equality of
branching fractions `Z⁴at=aτ`.
-/

theorem ionicLifetime (a b Z τ t : Rat) (nz : a+b ≠ 0)
    (old : (a+b)*τ=1) (scaled : (Z^4*a+Z^4*b)*t=1) :
    Z^4*t=τ ∧ Z^4*a*t=a*τ := by
  have prod : (a+b)*(Z^4*t-τ)=0 := by grind
  have z := (Rat.mul_eq_zero.mp prod).resolve_left nz
  have h : Z^4*t=τ := by grind
  rw [← h]
  grind

/-!
## Scope

The Coulomb scalings and dipole rate formula are physical inputs.
Finite nuclear mass, relativistic effects and other decay mechanisms
can change the ratios.
-/

end YearFour.Spectroscopy.Course

namespace YearFour.Spectroscopy.Workshop

/-!
# 09 · Workshop · Extracting atomic data from indirect measurements

A spectrometer gives a line position, shape or intensity. To infer an
atomic property, first ask which nuisance parameters cancel. We will
use rational quantities with calibration factors stated explicitly.

## Worked example

An unabsorbed beam yields 150 counts above background. In a line it
yields 120. The fraction removed is `(150−120)/150 = 1/5`. Multiplying
both counts by three leaves the fraction unchanged. Adding a background
of 30 to both before forming the ratio would instead give `30/180 = 1/6`.

## Exercise 10 · Recover the composition of two levels

Two orthonormal terms have magnetic factors `1` and `3/2`. In their
basis the magnetic operator is diagonal. A mixed level has weights
`1−p,p` and factor `27/20`. Infer the weight p and predict the factor
of its orthogonal partner, whose weights are interchanged.

**Hint.** The factor is the weighted mean. Add the two predicted means
before solving for the second one.

**Solution.** The first factor is `1+p/2`. Its excess of `7/20` above
one requires `p=7/10`. The weights of each term across both levels sum
to one, so the two factors sum to `5/2`. Subtracting `27/20` leaves
`23/20`. A single measured factor would generally be insufficient if
a third term also contributed.
-/

theorem complementaryFactors (p : Rat)
    (h : (1-p) + p*(3/2) = 27/20) :
    p = 7/10 ∧ p + (1-p)*(3/2) = 23/20 := by
  grind

/-!
## Exercise 11 · Remove a dark count

An instrument adds a constant dark signal d. Two exposures measure
the continuum and the line center at unit gain, yielding C and L.
Doubling the gain on the light alone gives D and M. An absorbing
sample removes a fraction w of the incident signal S. Recover w
without a separate dark exposure, and prove uniqueness if `S>0`.

**Hint.** Compare the gains at the same wavelength first.

**Solution.** With `C=S+d` and `D=2S+d` the difference `D−C` equals
S. Likewise `M−L=(1−w)S`. The fraction is therefore
`1−(M−L)/(D−C)`. A second proposed fraction q must give the same
transmitted signal. Subtracting the two equations gives
`(q−w)S=0`, so positivity of S forces equality. The proof keeps
the recovery equation in product form.
-/

theorem darkCorrection (s d w q : Rat) (hs : 0 < s)
    (hq : (1-q)*((2*s+d)-(s+d)) =
      (2*(1-w)*s+d)-((1-w)*s+d)) :
    ((2*s+d)-(s+d)) = s ∧ q = w := by
  have h : (q-w)*s = 0 := by grind
  have z := (Rat.mul_eq_zero.mp h).resolve_right (show s ≠ 0 by grind)
  grind

/-!
## Exercise 12 · Separate thermal and instrumental widths

For two species at one temperature, suppose the measured variance of
the fractional wavelength shift is `V=I+K/m`. Here I is the common
instrumental variance, K contains the temperature, and m is the
relative mass. Species of masses 4 and 20 give variances 13 and 5
in the same scaled units. Infer I and K and predict the variance
at mass 10.

**Hint.** The instrument contributes the same additive constant in
both observations.

**Solution.** The variance difference 8 equals
`K(1/4−1/20)=K/5`, giving `K=40`. The heavier species has thermal
contribution 2, leaving `I=3`. For mass 10 the result is `3+4=7`.
The inverse mass dependence applies to a variance. A Gaussian width
in wavelength units would also depend on the line center.
-/

theorem thermalFit (i k : Rat)
    (h₁ : i+k/4=13) (h₂ : i+k/20=5) :
    i=3 ∧ k=40 ∧ i+k/10=7 := by
  grind

/-!
## Scope

These inversions assume a closed two-term system, linear detector
response and independent Gaussian broadening in the last problem.
Other mechanisms can change the meaning of the inferred parameters.
-/

end YearFour.Spectroscopy.Workshop
