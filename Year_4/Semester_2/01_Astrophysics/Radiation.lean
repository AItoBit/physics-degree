import Std

/-!
**Radiation in High-Energy Astrophysics**

Read intensity, motion and electron energy from the radiation that escapes.

**Starting point.** A photon carries energy hν at frequency ν, where h is Planck’s constant. Specific intensity is energy per time, projected area, solid angle and frequency interval along a ray.

**Route.** Transfer and angular patterns. Then explore beaming, scattering and energetic particles.
-/

namespace YearFour.Radiation

/-!

# 01 · Reading the order of two emitting clouds

A telescope sees the combined light of two clouds. Each absorbs a
fraction of the light behind it, and each emits some light of its own.
If we interchange the clouds, does the image change?

## One direction and one narrow frequency band

Use the same intensity unit throughout. Assume that scattering from
other directions is negligible. The **transmission** `t` is the
fraction of the incident intensity that survives. In a passive layer
`0 ≤ t ≤ 1`. Write `s` for the intensity that would pass through that
layer unchanged. A linear response with slope `t` has the form
`t i + b`. Setting `i = s` and solving gives `b = (1-t)s`. This is
an effective model for a homogeneous layer at one frequency.
-/

def through (t s i : Rat) := t*i + (1-t)*s

/-!
**Lemma.** The contrast with the source intensity shrinks by the
transmission factor. In particular a beam already at the source
intensity is unchanged.

**Proof.** Subtract `s` from the output. The free `s` cancels and
`ti - ts = t(i-s)` remains. Set `i = s` to obtain the second claim.
-/

theorem contrast (t s i : Rat) :
    through t s i - s = t*(i-s) ∧ through t s s = s := by
  unfold through
  grind

/-!
**Theorem.** For two layers with a common source intensity, the effective
transmission is the product of their transmissions.

**Proof.** Apply the contrast lemma first with transmission `a`, then
with `b`. The outgoing contrast is `ba(i-s)`. Adding back `s` gives
precisely the output of a layer with transmission `ba`. This argument
does not require us to divide by the initial contrast, which may vanish.
-/

theorem combine (a b s i : Rat) :
    through b s (through a s i) = through (b*a) s i := by
  unfold through
  grind

/-!
**Theorem.** Let A and B have transmissions `a,b` and source intensities
`x,y`. Subtract the output with A in front from the output with B in front.
The difference is `(1-a)(1-b)(y-x)`.

**Proof.** The transmitted background is `abi` in either order. With B
in front the added terms are `b(1-a)x + (1-b)y`. With A in front they
are `a(1-b)y + (1-a)x`. Subtract the coefficients of each source
separately. They are opposites, with magnitude `(1-a)(1-b)` for passive
layers. Thus a brighter foreground source increases the reading whenever
both layers have transmission below one.
-/

theorem swap (a b x y i : Rat) :
    through b y (through a x i) - through a x (through b y i) =
      (1-a)*(1-b)*(y-x) := by
  unfold through
  grind

/-!
## Example · A limiting case

A fully opaque foreground cloud has `b = 0`. Its output is `y` regardless
of the background. With a transparent foreground, `b = 1`, all the light
from A passes through unchanged. These limits check the orientation used
in the subtraction.
-/

theorem limits (s i : Rat) : through 0 s i = s ∧ through 1 s i = i := by
  unfold through
  grind

/-!
## Exercise 1 · The brighter cloud

There is no background. Both transmissions are one half. The source
intensities are 2 and 10. Compute the two readings.

**Hint.** The farther cloud contributes half its source intensity before
the nearer cloud acts.

**Solution.** Passing through the dimmer cloud first gives 1. The bright
cloud transmits half of that and adds 5, giving `11/2`. In reverse the
first reading is 5. Half of it plus 1 is `7/2`. Their difference is 2,
which agrees with the swap theorem.
-/

theorem two_readings :
    through (1/2) 10 (through (1/2) 2 0) = 11/2 ∧
    through (1/2) 2 (through (1/2) 10 0) = 7/2 := by
  decide +kernel

/-!
## Exercise 2 · A second observation

Repeat an observation with input `j` in place of `i`, keeping both
layers fixed. What does differencing the outputs measure?

**Hint.** Separate the light from the background from the locally emitted
light before taking the difference.

**Solution.** Each observation contains the same two source contributions.
Only the background term changes. Subtracting leaves `ba(j-i)`. A known
nonzero input change can reveal the product, but the data in this
difference cannot separate the transmissions.
-/

theorem background_change (a b x y i j : Rat) :
    through b y (through a x j) - through b y (through a x i) =
    b*a*(j-i) := by
  unfold through
  grind

/-!
## Scope

All algebra uses rational intensities and transmissions. The model
specifies the response of a layer directly. A microscopic calculation
of emission, optical depth or relativistic frequency shifts would add
physical assumptions.
-/

end YearFour.Radiation

namespace YearFour.Radiation.Course

/-!
# 02 · Radiation crossing a surface

A ray has direction cosine `μ = cos θ` relative to the outward normal. Its projected area factor is `μ`. Specific intensity `I` measures energy per unit time, area perpendicular to the ray, solid angle and frequency. Work at a fixed frequency.

**Proposition.** A direction-independent intensity over the outward hemisphere gives outward flux `πI`. The same intensity over the full sphere gives zero net flux.

**Proof.** A band between direction cosines `μ` and `μ+dμ` sweeps solid angle `2πdμ`. The flux integral on the outward side is `2πI∫₀¹ μ dμ = πI`. On the inward side the same integral has the opposite sign. Opposite rays cancel even though each carries energy.
-/

def rays (μ a b : Rat) := μ*a + (-μ)*b
theorem opposing_rays (μ a b : Rat) : rays μ a b = μ*(a-b) := by
  unfold rays
  grind

/-!
## Example · A detector in a cavity

In an isotropic cavity a detector with a black front and insulated back absorbs energy from one side. Two identical faces absorb equal amounts. Net transport through an imaginary plane can vanish while the reading on one face is large.

## Exercise 3 · An angular approximation

Approximate hemispheric flux divided by `2π` with equal-width bins centred at `1/4` and `3/4`. Show that this rule works exactly for constant intensity. What does it predict for intensity `I = μ`?

**Hint.** Multiply intensity by the projection before averaging.

**Solution.** For constant intensity the average projection is `1/2`, exactly right. For `I = μ` we average the squares, giving `5/16`. Integrating `μ²` gives `1/3` instead. The estimate is low by `1/48`.
-/

theorem angular_bins (i : Rat) :
    (i*(1/4)+i*(3/4))/2 = i/2 ∧
    (1/3 : Rat) - ((1/4)^2+(3/4)^2)/2 = 1/48 := by grind

/-!
## Scope

Lean proves the opposing-ray identity and quadrature calculations. The conversion from solid angle to direction cosine uses the geometry of the sphere.

# 03 · Absorption, emission and a population inversion

Consider two atomic levels with number densities `n₁` and `n₂`. A photon can promote a lower atom or induce an upper atom to emit. Write `a` and `b` for the corresponding coefficients per unit radiation density `u`. Each upper atom can also decay spontaneously at rate `A`.

**Balance law.** At steady populations, `(n₁a − n₂b)u = n₂A`.

**Proof.** Promotions occur at rate `n₁au`. The upper population loses `n₂A` spontaneously and `n₂bu` by stimulation. Equate the two rates and collect both terms containing `u`. A positive spontaneous rate and upper population therefore require a positive net absorption coefficient for this closed, steady model.
-/

theorem level_balance (lo hi a b u rate : Rat)
    (steady : lo*a*u = hi*(rate+b*u)) :
    (lo*a-hi*b)*u = hi*rate := by grind

/-!
## Example · A sign matters

Take equal coefficients of one, 12 lower atoms and 8 upper atoms in a unit volume. With `A = 3`, spontaneous losses are 24 per unit time. The excess absorption coefficient is four, so `u = 6`.

## Exercise 4 · A pumped population

Reverse the populations and keep `A = 3`. Is there a nonnegative steady radiation density without another process?

**Hint.** Compare the sign of the radiation term with spontaneous loss.

**Solution.** The coefficient becomes `8 − 12 = −4`. The equation demands `−4u = 36`, hence `u = −9`. A physical density cannot meet that condition. External pumping could maintain such an inversion.
-/

theorem inversion (u : Rat) (hu : 0 ≤ u) : (8-12)*u ≠ 12*3 := by grind

/-!
## Scope

The coefficients and the two-level rate equations are inputs. Lean checks the rearrangement and rules out the proposed steady solution.

# 04 · Angular structure of an accelerating charge

In the slow-motion, far-field limit the radiating electric field is proportional to the component of acceleration perpendicular to the line of sight. Let `a` be the acceleration magnitude and `μ` the direction cosine relative to its axis.

**Proposition.** The power pattern apart from a common scale is `a²(1−μ²)`.

**Proof.** The parallel component has magnitude `|aμ|`. The Pythagorean identity leaves squared transverse magnitude `a² − (aμ)²`. Flux is proportional to squared field. Reversing the acceleration reverses the field and leaves the power unchanged. Oscillating back and forth along one fixed wire thus preserves the angular factor when averaged over time.
-/

def pattern (a μ : Rat) := a^2 - (a*μ)^2
theorem transverse (a μ : Rat) :
    pattern a μ = a^2*(1-μ^2) ∧ pattern (-a) μ = pattern a μ := by
  unfold pattern
  grind

/-!
## Example · An orientation error

A detector perpendicular to the wire has `μ = 0` and sees the maximum. On the axis it sees zero. A null signal need not imply a stationary charge.

## Exercise 5 · Collect a belt of radiation

How much power lies between `μ = −1/2` and `μ = 1/2` as a fraction of all power?

**Hint.** Solid angle is uniform in direction cosine after integrating over azimuth.

**Solution.** The primitive of `1−μ²` is `μ−μ³/3`. Symmetry cancels the factor two in the ratio. At one half it gives `11/24` and at one it gives `2/3`. The belt therefore carries `11/16` of the power despite occupying only half the sky.
-/

def primitive (μ : Rat) := μ-μ^3/3
theorem belt : primitive (1/2) = (11/16)*primitive 1 ∧
    (1/2 : Rat) < 11/16 := by decide +kernel

/-!
## Scope

Lean checks the projected pattern, reversal and integrated ratio after the primitive is supplied. The field law assumes a source much shorter than the wavelength.

# 05 · The moving knot in a jet

A compact feature travels at speed `βc` with `0 < β < 1`. Let `μ` be the cosine of its angle to the line of sight toward us. Over source time `T` it moves transversely by `βcT sin θ` and shortens the light path by `βcTμ`. Successive signals arrive separated by only `T(1−βμ)`.

**Theorem.** The apparent transverse speed in units of `c` is at most `β/√(1−β²)`, attained at `μ = β`.

**Proof.** Divide the transverse distance by the arrival interval. Square the result and compare it with the square of the proposed bound. Both denominators are positive. After removing the common factor `β²`, the required difference is `(1−βμ)² − (1−β²)(1−μ²)`. Expansion leaves `(μ−β)²`. A square cannot be negative and is zero at the stated angle.
-/

theorem gap (v μ : Rat) :
    (1-v*μ)^2 - (1-v^2)*(1-μ^2) = (μ-v)^2 := by grind
theorem upper (v μ : Rat) :
    (1-v^2)*(1-μ^2) ≤ (1-v*μ)^2 := by
  have h := gap v μ
  have k : 0 ≤ (μ-v)^2 := Lean.Grind.OrderedRing.sq_nonneg
  grind

/-!
## Example · A speed above one

For `β = 4/5` at the maximizing angle, `sin θ = 3/5`. The transverse displacement per source light time is `12/25` while the arrival interval factor is `9/25`. Their ratio is `4/3`. No material element travels faster than light.

## Exercise 6 · The other side

For a symmetric receding knot, find the apparent speed and the ratio of approaching to receding angular speeds. Use the same distance to both.

**Hint.** Change only the sign of the direction cosine.

**Solution.** The interval factor grows to `41/25` and the speed is `12/41`. Dividing `4/3` by this gives `41/9`. Equal intrinsic speeds can give strongly unequal angular motions.
-/

theorem twin_jets :
    ((12/25)/(1+16/25) : Rat) = 12/41 ∧
    ((4/3)/(12/41) : Rat) = 41/9 := by decide +kernel

/-!
## Scope

Lean checks the cleared bound and the ratios. The argument assumes a distant observer and uniform motion. Relating angular and physical separations requires a distance.

# 06 · Synchrotron light and a cooling electron

A magnetic field bends the path of a charged particle. The magnetic force is perpendicular to velocity, so the field alone does no mechanical work. Radiation carries energy away. Write `γ` for the particle energy divided by rest energy and `B` for the field strength.

Take two ultrarelativistic scaling laws at fixed pitch angle. The characteristic frequency is `ν = C B γ²` and power is `P = D B² γ²` with positive constants. Define the cooling time as instantaneous energy divided by power.

**Proposition.** Multiplying field by `b` and energy by `g` changes frequency by `bg²`, power by `b²g²` and cooling time by `1/(b²g)`.

**Proof.** Substitute the scaled quantities into both laws. Constants cancel, leaving their respective powers. Divide the energy multiplier `g` by the power multiplier. This compares initial rates even when the subsequent cooling is nonlinear.
-/

theorem ratios (b g B E : Rat) :
    (b*B)*(g*E)^2 = (b*g^2)*(B*E^2) ∧
    (b*B)^2*(g*E)^2 = (b^2*g^2)*(B^2*E^2) ∧
    b^2*g^2 = g*(b^2*g) := by grind

/-!
## Example · A cooling break

Double the electron energy in an unchanged field. The emission shifts to four times the frequency and the cooling time halves. An old source without fresh particles can consequently lose its highest frequency emission first.

## Exercise 7 · The same colour

Increase the field fourfold while keeping frequency fixed. What changes in energy, power and cooling time follow?

**Hint.** Solve `bg² = 1` with positive `g`.

**Solution.** Halving the energy compensates the field. Power grows by `16/4 = 4`. Half the original energy divided by four times the power gives one eighth of the cooling time.
-/

theorem fixed_colour :
    4*(1/2 : Rat)^2 = 1 ∧ 4^2*(1/2 : Rat)^2 = 4 ∧
    ((1/2)/4 : Rat) = 1/8 := by decide +kernel

/-!
## Scope

The frequency and power laws are physical inputs. Lean verifies their scaling consequences. A spectrum needs a distribution of energies and pitch angles.

# 07 · A photon scatters from a free electron

Measure energies in units of the electron rest energy and momenta in units of the rest mass times light speed. The electron starts at rest. Let `x` and `y` be incoming and outgoing photon energies, and `μ` the cosine of their separation angle.

**Compton relation.** After one scattering, `x − y = xy(1−μ)`.

**Proof.** The recoil electron energy is `1+x−y` by energy conservation. Momentum conservation gives squared recoil momentum `x²+y²−2xyμ`. The electron energy squared exceeds this by one. Expand the square on the energy side, cancel the equal constant and quadratic terms and divide by two. This gives the relation. Therefore `y = x/(1+x(1−μ))` for positive incoming energy.
-/

theorem recoil (x y μ : Rat)
    (mass : (1+x-y)^2 = 1+x^2+y^2-2*x*y*μ) :
    x-y = x*y*(1-μ) := by grind

/-!
## Example · Forward scattering

At `μ = 1` the outgoing energy equals the incoming energy. Direction is essential to any estimate of recoil.

## Exercise 8 · Backscatter twice

Take an initial photon of energy one. It reverses direction twice, each time on a fresh electron at rest. Find the final energy and the total energy transferred.

**Hint.** Divide the recoil relation by `xy` before iterating.

**Solution.** Each reversal adds two to reciprocal energy. Starting at one gives reciprocals three and five. The final photon has energy one fifth. The two electrons receive two thirds and two fifteenths respectively, a total of four fifths.
-/

theorem reversals (a b : Rat)
    (first : 1-a = 2*a) (second : a-b = 2*a*b) :
    a = 1/3 ∧ b = 1/5 ∧ (1-a)+(a-b) = 4/5 := by
  have h : a = 1/3 := by grind
  rw [h] at second
  grind

/-!
## Scope

Conservation laws and the relativistic electron dispersion relation are assumed. Lean verifies the reduction and the two successive collisions. No angular probability is inferred.

# 08 · A cascade remembers less with each generation

Suppose the energy flux per frequency behaves as `Fν ∝ ν^(−α)` over a selected band. In a simple cascade, energetic photons create pairs whose radiation feeds the next generation. Model the index by the recurrence `αₙ₊₁ = (αₙ + 1)/2`.

**Theorem.** The signed deviation of generation `n` from one is the initial deviation divided by `2ⁿ`.

**Proof.** Subtract one from the update. The new deviation is half the old one. At generation zero the multiplier is one. If multiplying the deviation at generation `n` by `2ⁿ` recovers the initial value, doubling that multiplier cancels the next halving. Induction proves the formula.
-/

theorem memory (f : Nat → Rat)
    (step : ∀ n, f (n+1) = (f n+1)/2) (n : Nat) :
    (2:Rat)^n * (f n-1) = f 0-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step, Rat.pow_succ]
    calc
      (2:Rat)^n*2*((f n+1)/2-1) = 2^n*(f n-1) := by grind
      _ = f 0-1 := ih

/-!
## Example · A fixed spectrum

Starting exactly at one keeps the index there. Starting at zero gives one half, three quarters, then seven eighths. A spectrum near one can arise for many initial indices after sufficiently many generations.

## Exercise 9 · A stopping rule

Start at `α₀ = 3`. When does the absolute error first fall strictly below 0.01?

**Hint.** Compare the powers of two bracketing 200.

**Solution.** The error is `2/2ⁿ`. At generation seven it is `1/64`, still too large. At generation eight it is `1/128`, below the threshold. Every step halves a positive error, so no earlier generation works.
-/

theorem threshold :
    (2/2^7 : Rat) ≥ 1/100 ∧ (2/2^8 : Rat) < 1/100 := by decide +kernel

/-!
## Scope

The cascade recurrence is a spectral model. Lean proves its exact invariant and threshold comparison. A finite energy budget can end a physical cascade well before this limit.
-/

end YearFour.Radiation.Course

namespace YearFour.Radiation.Workshop

/-!
# 09 · Workshop · Radiation in different frames

A radial beam overtakes moving matter. Which observer measures the flux that sets the force? Use a local inertial frame and a narrow, completely radial beam. A scatterer has cross section σ, meaning the effective intercepted area for incident momentum. The scatterer and proton move together. Treat gravity as an external inward force `GMm/r²` on each proton of mass m. Ignore electron mass, additional pairs and multiple scattering.

## Worked example

An isotropic source with luminosity L supplies flux `F = L/(4πr²)`. A stationary electron intercepts power `σF`. Each incident unit of energy carries radial momentum `1/c`, and scattering with zero mean final radial momentum therefore supplies force `σF/c`. Equating this to the gravitational force gives the reference luminosity `L₀ = 4πGMmc/σ`. Doubling radius reduces both forces by four, which explains why this reference contains no radius.

## Exercise 10 · Two factors of the Doppler shift

An electron moves radially at signed speed `βc`, positive outward. Derive the beam flux multiplication factor in its instantaneous rest frame.

**Hint.** Both photon energy and the arrival rate change.

**Solution.** The Lorentz transformation gives each photon the factor `D = γ(1−β)` in energy, where `γ²(1−β²) = 1`. The electron intercepts `1−β` times as many photons per laboratory time and there are γ laboratory time units per unit proper time. Its transverse area is unchanged. Consequently the rest flux is `D²F`. Cancel `1−β` from `(1−β)²/(1−β²)` to get `(1−β)/(1+β)`. Both factors being cancelled are nonzero at subluminal speeds.
-/

theorem beam (g2 b : Rat) (lorentz : g2*(1-b^2) = 1) :
    (g2*(1-b)^2)*(1+b) = 1-b := by grind

/-!
## Exercise 11 · Balance on a moving plasma

A thin gas contains N electron–proton pairs. Find both forces and the critical luminosity for inward and outward speeds of `3c/5`.

**Hint.** A three-force parallel to the boost has the same instantaneous value in both frames when the rest-frame power transfer vanishes.

**Solution.** In the electron frame scattering is elastic, so the time component of the four-force is zero. Boosting multiplies its radial component by γ. Dividing by `dt/dτ = γ` recovers the rest-frame three-force. The outward force is `NσFD²/c` and the inward magnitude is `NGMm/r²` in the stated gravity model. Cancel N. Balance occurs at `L/L₀ = (1+β)/(1−β)`. Infall gives one quarter and outflow four. These are instantaneous balances, since the speed can change along the trajectory.
-/

def critical (b : Rat) := (1+b)/(1-b)
theorem limits :
    critical (-3/5) = 1/4 ∧ critical (3/5) = 4 := by decide +kernel

/-!
## Exercise 12 · Count velocity dimensions

In a nonrelativistic thermal gas each independent velocity component has zero mean, variance `a = kT/m` and Gaussian density proportional to `exp(−v²/(2a))`. Find the speed density shape and mean square speed in one, two and three dimensions.

**Hint.** At a given speed count the directions with that speed.

**Solution.** On a line there are two signs. In a plane the circle length is `2πv`. In space the sphere area is `4πv²`. The speed density for nonnegative v therefore has the common exponential multiplied by a normalizing constant and `v^(d−1)`. The signed one-dimensional component itself ranges over the entire line. Squaring speed adds the squared components. Taking means gives a, 2a and 3a. In two dimensions the normalized speed density is `(v/a) exp(−v²/(2a))`, as the substitution `u = v²/(2a)` reduces its integral to the integral of `exp(−u)` from zero to infinity.
-/

theorem moments (a x y z : Rat) (hx : x=a) (hy : y=a) (hz : z=a) :
    x=a ∧ x+y=2*a ∧ x+y+z=3*a := by grind

/-!
## Exercise 13 · A scale for the emission region

Two pulses from a moving region arrive 12 hours apart. Take a frequency boost of 5 toward us and cosmological redshift `z = 1/2`. Under a coherent light-crossing interpretation, bound the rest-frame size in light hours.

**Hint.** Time intervals are multiplied by `(1+z)` and divided by the frequency boost.

**Solution.** Undo both factors. The intrinsic interval is `12 × 5 / 1.5 = 40` hours. For a signal moving no faster than light to coordinate the full event, its extent along the relevant path cannot exceed 40 light hours. An independent collection of small flares need not obey this particular size inference.
-/

theorem variability (dt size : Rat) (time : 3*dt = 2*12*5)
    (crossing : size ≤ dt) : dt = 40 ∧ size ≤ 40 := by grind

/-!
## Scope

The force law uses a radial beam, elastic scattering and a prescribed Newtonian gravitational force. Lean checks Doppler cancellation, ratios, additions of moments and the causal bound conditional on the clock relation. Velocity-space geometry and the boost laws are physical or mathematical inputs.
-/

end YearFour.Radiation.Workshop
