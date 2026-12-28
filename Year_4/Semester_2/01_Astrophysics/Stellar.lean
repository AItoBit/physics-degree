import Std

/-!
**Stellar Structure and Evolution**

Build a star from mass shells and trace the processes that change it.

**Starting point.** A solar unit expresses a quantity as a ratio to its value for the Sun. In spherical symmetry a thin shell of radius r and thickness dr has volume 4πr²dr to first order.

**Route.** Observations, pressure and mass. Then explore transport, evolution and remnants.
-/

namespace YearFour.Stellar

/-!

# 01 · Can two stars look equally bright?

A faint red point and a blue point deliver the same power per square
metre to a detector. A catalogue reports that the blue star is four
times as far away. How different must the stars themselves be?

## A model with three independent scales

**Luminosity** is emitted power. **Flux** here means received power per
unit area summed over wavelengths. For an isotropic source in empty space
the same power crosses each sphere centred on the star. A sphere has area
`4πd²`, so flux falls as the inverse square of distance `d`. Absorption
and directional emission would both require extra information.

Define effective temperature by the relation that the emitted power
per unit surface area is `σT⁴`, with the same positive constant `σ`
for each star. A sphere of radius `R` has luminosity `4πσR²T⁴`.
Use a reference star. Write `r` for the radius ratio, `t` for the
temperature ratio in kelvin, `d` for the distance ratio and `f` for
the flux ratio. All four are dimensionless. Dividing the two luminosities
cancels `4πσ`. Dividing the fluxes cancels the remaining common factors.

We represent positive measured ratios by rational numbers. The relation
below is cross-multiplied so that the physical requirement `d > 0` is visible.
-/

def powerRatio (r t : Rat) : Rat := r^2 * t^4
def fits (r t d f : Rat) : Prop :=
  0 < r ∧ 0 < t ∧ 0 < d ∧ f * d^2 = powerRatio r t

/-!
**Theorem.** Multiply the radius by `a` and the temperature by `b`.
The luminosity is multiplied by `a²b⁴`.

**Proof.** Squaring `ar` contributes `a²r²`. Raising `bt` to the fourth
power contributes `b⁴t⁴`. Regroup the new and old factors. This argument
uses only multiplication, so the algebraic identity holds even beyond
the physical range of the variables.
-/

theorem scaling (r t a b : Rat) :
    powerRatio (a*r) (b*t) = a^2*b^4*powerRatio r t := by
  unfold powerRatio
  grind

/-!
**Lemma.** Given the distance and flux ratios, every fitted model
has the same luminosity ratio.

**Proof.** Each model must supply exactly `f d²`. Replace the two
luminosities by this common value. There is no reason to conclude that
the radii also agree.
-/

theorem same_luminosity (r t s u d f : Rat)
    (h : fits r t d f) (k : fits s u d f) :
    powerRatio r t = powerRatio s u := h.2.2.2.symm.trans k.2.2.2

/-!
## Example · The two points of light

Choose the red star as reference. The blue star has `f = 1` and
`d = 4`, so it radiates sixteen times the power. If the radii match,
doubling the effective temperature supplies the factor `2⁴ = 16`.
A comparison through one coloured filter would not supply the required
total flux.
-/

theorem distant_hot_star : fits 1 2 4 1 ∧ powerRatio 1 2 = 16 := by
  unfold fits powerRatio
  grind

/-!
## Exercise 1 · A different interpretation

Could a star with the reference temperature fit the same observations?
Give a radius and show directly that the two radius estimates differ.

**Hint.** Think in terms of surface area.

**Solution.** At fixed temperature, a fourfold increase in radius
multiplies the area by sixteen. Thus `r = 4` works. Both this star and
the previous one have flux ratio one, but the radii are 4 and 1 in the
same units. Their equality is ruled out arithmetically.
-/

theorem ambiguity : fits 4 1 4 1 ∧ fits 1 2 4 1 ∧ (4 : Rat) ≠ 1 := by
  unfold fits powerRatio
  grind

/-!
## Exercise 2 · A whole family of indistinguishable stars

At fixed temperature, rescale both radius and distance by any positive
rational factor `a`. Prove that the original flux still fits.

**Hint.** Compare the factors multiplying the two sides of the model.

**Solution.** Both new lengths are positive. Substitute `ad` for `d`.
The new left side is `a² f d²`. By the old observation this equals
`a² r² t⁴`, exactly the predicted luminosity for radius `ar`.
An independent distance measurement can break this degeneracy.
-/

theorem scale_both (r t d f a : Rat) (obs : fits r t d f) (ha : 0 < a) :
    fits (a*r) t (a*d) f := by
  unfold fits powerRatio at *
  obtain ⟨hr, ht, hd, he⟩ := obs
  refine ⟨?_, ht, ?_, ?_⟩
  · exact Rat.mul_pos ha hr
  · exact Rat.mul_pos ha hd
  · calc
      f * (a*d)^2 = a^2*(f*d^2) := by grind
      _ = a^2*(r^2*t^4) := by rw [he]
      _ = (a*r)^2*t^4 := by grind

/-!
## Scope

We used a spherical photosphere, bolometric flux and a transparent
line of sight. Temperature was defined through surface flux. Spectral
line formation, the equation of state and the evolution of a stellar
interior are separate physical questions.
-/

end YearFour.Stellar

namespace YearFour.Stellar.Course

/-!
# 02 · The mass hidden inside a radius

A telescope gives a radius. To infer a mass we need a density profile. Let `R` be the outer radius, `x = r/R` and `ρc` the central density. Suppose `ρ = ρc(1 − x²)` on the unit interval. A thin spherical shell weighs `4πr²ρ dr` in mass units. Shrinking the shell width to zero defines the mass integral.

**Proposition.** The mass interior to `x` is `4πρc R³ F(x)` with `F(x) = x³/3 − x⁵/5`.

**Proof.** Substitute `r = Rx` into the shell expression. The two powers of radius and the differential supply three powers of `R`. The dimensionless integrand is `x² − x⁴`. Integrating a power increases its exponent by one and divides by that new exponent. Differentiation recovers both terms and the proposed primitive vanishes at zero. At `x = 1` the remaining factor is `2/15`, so `M = 8πρc R³/15`.
-/

def shell (x : Rat) := x^3/3 - x^5/5

theorem primitive_coefficients (x : Rat) :
    3*(1/3)*x^2 - 5*(1/5)*x^4 = x^2*(1-x^2) := by grind
theorem boundaries : shell 0 = 0 ∧ shell 1 = 2/15 := by decide +kernel

/-!
## Example · A density diagnostic

Divide the total mass by the volume `4πR³/3`. The mean density is `3 F(1) ρc = 0.4 ρc`. Using the central density everywhere would overestimate the mass by a factor of 2.5.

## Exercise 3 · Half the radius

Find the fraction of mass inside the sphere of radius `R/2`. Is that the volume fraction?

**Hint.** Keep the same normalisation in both integrals.

**Solution.** At half radius we get `1/24 − 1/160 = 17/480`. Dividing by `2/15` gives `17/64`. The volume fraction is `1/8`, smaller because the inner layers are denser.
-/

theorem mean_and_core :
    3 * shell 1 = 2/5 ∧ shell (1/2) = (17/64)*shell 1 ∧
    (1/8 : Rat) < 17/64 := by decide +kernel

/-!
## Scope

Lean checks the differentiated coefficients, endpoints and ratios. The shell geometry and power rule supply the continuous model.

# 03 · How much pressure holds a star up?

Take the outward direction as positive. The two faces of a small slab of area `A` and thickness `dr` feel a net pressure force `−A dP`. In a spherical star the interior mass `m` attracts the slab with force `−GmρA dr/r²`, where `G` is Newton’s gravitational constant. Dividing by slab mass gives `r″ = −(dP/dr)/ρ − Gm/r²`. In equilibrium both terms cancel.

**Theorem.** With zero surface pressure, the central pressure is at least `GM²/(8πR⁴)`.

**Proof.** Change variables using `dm = 4πρr² dr`. Pressure increases inward, so `Pc = ∫₀ᴹ Gm/(4πr⁴) dm`. Every shell radius is at most `R`. Replacing its fourth power by `R⁴` can only decrease the integral. The integral of `m` is `M²/2`. For an individual mass interval the following identity shows why a smaller radius increases its weight after clearing positive denominators.
-/

theorem shell_gap (r R : Rat) :
    R^4 - r^4 = (R-r)*(R+r)*(R^2+r^2) := by grind

/-!
## Example · A star of uniform density

Now `m = 4πρr³/3`, so the gradient is `−4πGρ²r/3`. Integrating inward gives `P(r) = 2πGρ²(R²−r²)/3`. Substitute `ρ = 3M/(4πR³)`. The central pressure is three times the bound.

## Exercise 4 · A contracting model

Keep the total mass and the dimensionless density profile fixed. Halve all radii. Find the density and pressure multipliers and, for an ideal gas of unchanged composition, the temperature multiplier.

**Hint.** Use `P ∝ ρT` and the mass-coordinate integral.

**Solution.** Volume falls by eight, so density rises by eight. The fourth power in the denominator makes pressure rise by sixteen. The ratio `P/ρ` doubles. This is one way a star can heat while losing energy.
-/

theorem uniform_factor : (2/3 : Rat)*(3/4)^2 = 3/8 := by decide +kernel
theorem contraction (k : Rat) :
    k^3*k = k^4 ∧ (2:Rat)^3 = 8 ∧ (2:Rat)^4 = 16 := by grind

/-!
## Scope

The integral comparison assumes finite central pressure, spherical Newtonian gravity and positive density in the interior. Lean checks the polynomial comparison identity and scaling factors.

# 04 · Energy that leaves and heat that stays

Define gravitational energy `Ω` as the work needed to assemble shells from infinity. A shell contributes `−Gm dm/r`. Let `U` be the internal energy of a nonrelativistic monatomic ideal gas. Its energy per volume is `3P/2`.

**Virial relation.** In static balance with a free surface, `Ω + 2U = 0`.

**Proof.** Multiply the pressure gradient by `4πr³ dr` and integrate. On the gravity side the result is `Ω`. Integration by parts on the pressure side gives the boundary term `4πr³P` at the endpoints minus `3∫P dV`. Finite central pressure kills the inner term, zero external pressure kills the outer one. The remaining term is `−2U`. Thus total energy `E = Ω + U = −U`.
-/

theorem virial (w u : Rat) (balance : w + 2*u = 0) :
    w + u = -u := by grind

/-!
## Example · A uniform sphere

Insert `m = M(r/R)³` and `dm = 3Mr²dr/R³` in the assembly work. The integral of `r⁴` from zero to `R` gives `R⁵/5`. We get `Ω = −3GM²/(5R)`, hence `E = −3GM²/(10R)`.

## Exercise 5 · The energy ledger

A star contracts between two equilibria. Its binding energy magnitude grows by 12 energy units. How much escapes if no other energy enters or leaves?

**Hint.** Apply the relation at both endpoints.

**Solution.** Gravity releases 12. Internal energy rises by 6 because the gravitational change is minus twice the thermal change. The remaining 6 escape. A constant luminosity of 2 units per year would sustain the loss for three years.
-/

theorem ledger (w u W U : Rat) (a : w + 2*u = 0)
    (b : W + 2*U = 0) (c : w-W = 12) :
    U-u = 6 ∧ (w+u)-(W+U) = 6 := by grind

/-!
## Scope

Lean checks the energy implications of the integrated virial relation. Rotation, surface confinement, degeneracy and radiation pressure can change this ledger.

# 05 · Why photons take the long way out

A photon travels a typical length `ℓ` before its direction changes. To isolate the effect of direction, let each step have exactly this length and choose a new independent isotropic direction. Write `S` for the displacement so far and `v` for the next step.

**Lemma.** Mean squared displacement increases by `ℓ²` per step.

**Proof.** Expand `|S + v|² = |S|² + 2 S·v + |v|²`. For fixed `S`, opposite directions have equal probability. Their cross terms cancel in the average. The last term is always `ℓ²`. Starting at zero and repeating gives `Nℓ²` after `N` steps.
-/

theorem opposed (s x : Rat) :
    ((s+x)^2 + (s-x)^2)/2 = s^2+x^2 := by grind

theorem spread (f : Nat → Rat) (a : Rat) (zero : f 0 = 0)
    (step : ∀ n, f (n+1) = f n + a) (n : Nat) :
    f n = (n : Rat)*a := by
  induction n with
  | zero => simp [zero]
  | succ n ih => rw [step, ih]; grind

/-!
## Example · Optical depth

Define optical depth here by `τ = R/ℓ`. Equating the root mean square displacement to `R` gives the estimate `N = τ²`. With speed `c` the time is `Nℓ/c = τR/c`.

## Exercise 6 · More frequent collisions

At fixed radius the step length falls from `R/100` to `R/300`. Compare the step count and travel time.

**Hint.** A step also takes less time.

**Solution.** The counts are 10,000 and 90,000. Each new step takes one third as long. The net time ratio is three.
-/

theorem diffusion_time :
    300^2 = 9*(100^2 : Nat) ∧ (300^2/300 : Rat) = 3*(100^2/100) := by
  decide +kernel

/-!
## Scope

The estimate describes spreading. First passage through a boundary is a different stochastic question. Lean proves the symmetry and recurrence algebra and the numerical comparison.

# 06 · Instability in a rising parcel

Imagine lifting a small gas parcel. Sound waves rapidly equalise pressure with its surroundings. Assume the parcel exchanges negligible heat. Let `a` and `b` be the local slopes of log temperature against log pressure for the parcel and environment respectively.

**Criterion.** For a positive upward log pressure drop `d`, the parcel is hotter after a small lift when `b > a`.

**Proof.** Initially temperatures match. The parcel loses `ad` in log temperature and its surroundings lose `bd`. Their difference is `(b−a)d`. For the same ideal gas at equal pressure a higher temperature implies lower density. Buoyancy then reinforces the original displacement.
-/

theorem contrast (t a b d : Rat) :
    (t-a*d)-(t-b*d) = (b-a)*d := by grind

theorem sign_test (a b d : Rat) (s : 0 < b-a) (p : 0 < d) :
    0 < (b-a)*d := Rat.mul_pos s p

/-!
## Example · A neutral layer

If the slopes agree, the lift leaves zero contrast to first order. A calculation that rounds both slopes to one digit can therefore miss a weak instability.

## Exercise 7 · Diagnose a layer

Use `a = 0.40` and `b = 0.45` over a log pressure drop of `0.02`. Find the log temperature contrast. Repeat with `b = 0.35`.

**Hint.** Subtract slopes before rounding.

**Solution.** The slope differences are positive and negative 0.05. Multiplication gives `+0.001` and `−0.001`. In the second case the cooler parcel sinks back.
-/

theorem layers :
    ((45/100-4/10)*(2/100) : Rat) = 1/1000 ∧
    ((35/100-4/10)*(2/100) : Rat) = -1/1000 := by decide +kernel

/-!
## Scope

The slope model takes equal composition and pressure relaxation as inputs. Lean checks the contrast, its positive sign under the stated assumptions and both substitutions.

# 07 · Two burning shells and a growing core

In a late giant star, shells burning hydrogen and helium can add mass to a compact carbon and oxygen core. Measure mass `m` in solar masses, luminosity `L` in solar luminosities and time in years. Adopt the local fit `L = 59000(m − 0.52)` and the growth law `dm/dt = 10⁻¹¹ L`.

**Proposition.** The luminosity grows exponentially with rate `k = 5.9 × 10⁻⁷` per year.

**Proof.** Differentiating the linear fit multiplies the mass growth by 59000. Thus `L′ = kL`. Multiplying by `exp(−kt)` gives a product with derivative zero, hence `L(t) = L₀ exp(kt)`. Rearranging the original fit yields `m(t) = 0.52 + L(t)/59000`.
-/

def light (m : Rat) := 59000*(m-52/100)
theorem growth (m : Rat) :
    59000 * (light m / 100000000000) = (59/100000000)*light m := by grind

/-!
## Example · Radius as a clock

At constant effective temperature the surface brightness is fixed, hence `L/L₀ = (R/R₀)²`. The radius grows as `exp(kt/2)`. A doubling time for luminosity is `ln(2)/k`, about 1.17 million years.

## Exercise 8 · Reconstruct a core

At one epoch `L = 5900`. Later the radius doubles at the same temperature. Find the two core masses.

**Hint.** The offset 0.52 belongs to both epochs.

**Solution.** The first excess mass is 0.10. The second is four times larger, 0.40. Adding the offset gives 0.62 and 0.92 solar masses. The core itself has grown by 0.30.
-/

theorem epochs :
    light (62/100) = 5900 ∧ light (92/100) = 4*5900 ∧
    (92/100 - 62/100 : Rat) = 3/10 := by decide +kernel

/-!
## Scope

The shell law is a local approximation. Envelope loss ends the sequence. Lean checks the growth coefficient and the two model evaluations. Exponential evolution follows from the calculus argument.

# 08 · When the envelope disappears

Massive stars blow winds. To estimate the fraction lost before core hydrogen runs out, set `x = log₁₀(M/M☉)` at birth. Use these empirical base-ten logarithms in solar units and years. Luminosity has log `l = 0.781 + 2.760x`, positive loss rate has log `w = −12.76 + 1.3l` and lifetime has log `t = 7.719 − 0.655x`.

**Proposition.** At frozen loss rate, the lost fraction has log `−4.0257 + 1.933x`.

**Proof.** Multiply rate by duration and divide by initial mass. Logs turn this into `w + t − x`. The constant term is `−12.76 + 1.3(0.781) + 7.719`. The slope is `1.3(2.760) − 0.655 − 1`. Combining like terms gives the stated fit.
-/

def logLoss (x : Rat) :=
  -1276/100 + (13/10)*(781/1000 + (276/100)*x) + 7719/1000 - (655/1000)*x - x

theorem slope (x : Rat) :
    logLoss x = -40257/10000 + (1933/1000)*x := by unfold logLoss; grind

/-!
## Example · Five estimates

For initial masses of 25, 40, 60, 85 and 120 solar masses, evaluate `10^(−4.0257) M^1.933` in solar units. The approximate percentages are 4.75, 11.78, 25.79, 50.57 and 98.48. A prediction near complete removal warns that holding rate and structure fixed has become implausible.

## Exercise 9 · Exposed products

For the 85 solar mass case, suppose the inner 83 percent is processed and the boundary stays fixed. When does processed material reach the surface?

**Hint.** The envelope occupies 17 percent of the initial mass.

**Solution.** The constant wind removes about 0.5057 of the initial mass in one lifetime. The required fraction of the lifetime is `0.17/0.5057 ≈ 0.336`. The lifetime fit gives roughly 2.85 million years, so exposure occurs after about 0.96 million years. The envelope criterion uses a mass coordinate, independent of how rapidly the radius changes.
-/

theorem exposure :
    (335/1000 : Rat) * (5057/10000) < 17/100 ∧
    (17/100 : Rat) < (337/1000)*(5057/10000) := by decide +kernel

/-!
## Scope

Lean checks the logarithmic simplification and bounds using the rounded wind fraction. Estimating real winds requires evolving composition and structure with the star.
-/

end YearFour.Stellar.Course

namespace YearFour.Stellar.Workshop

/-!
# 09 · Workshop · The last years of a stellar envelope

A star can lose mass while its dense core grows. Can both processes be followed with a single clock? Use years and solar units throughout the next three problems. In the fourth, switch to local pressures measured in the same unit. The distinction between total mass M and core mass m is essential.

## Worked example

At the start of a late giant phase choose `M₀ = 2`, `L₀ = 1000` and `T = 3000 K`. Adopt `R₀ = 117`, consistent to this precision with a solar temperature near 5771 K, since `R₀ = √1000 (T☉/3000)²`. The fit `L = 59000(m−0.52)` gives an initial core of `0.52 + 1/59`. Subtract this from 2 and the available envelope is about 1.463 solar masses. A model predicting more cumulative wind loss than this would already have passed its endpoint.

## Exercise 10 · Find a common clock

Take `dm/dt = 10⁻¹¹ L` and hold temperature fixed. Express L, R and m as functions of `s = exp(kt/2)`, determining k. Check a doubling in radius.

**Hint.** The linear fit makes the luminosity obey a constant fractional growth law.

**Solution.** Differentiate the fit. We get `L′ = kL` with `k = 5.9 × 10⁻⁷` per year. Thus `L = 1000 s²`, and the fixed temperature law gives `R = 117s`. Solving the fit yields `m = 0.52 + s²/59`. At twice the radius, luminosity has quadrupled and the core has gained `3/59`. All times are measured from the chosen initial state.
-/

def core (s : Rat) := 52/100+s^2/59
theorem track (s : Rat) :
    59000*(core s-52/100) = 1000*s^2 ∧ core 2-core 1 = 3/59 := by
  unfold core
  grind

/-!
## Exercise 11 · Integrate a wind

Use the wind law `M′ = −4 × 10⁻¹³ η LR/M` with constant efficiency η. Derive the remaining mass and check its initial slope.

**Hint.** Evolve the square of the mass. Multiply by `dt/ds = 2/(ks)`.

**Solution.** The wind gives `d(M²)/dt = −8 × 10⁻¹³ η LR`. Substitute `LR = 117000s³`. Changing time variable leaves a multiple of `s²`. Its integral from one to s is `(s³−1)/3`. Therefore `M² = 4 − Cη(s³−1)` with `C = 1.6 × 10⁻¹² × 117000/(3k)`. Take the positive square root. At s equal to one the derivative in years is `−3Cηk/2`, the required initial derivative of `M²`.
-/

def k : Rat := 59/100000000
def loss : Rat := (16/10000000000000)*117000/(3*k)
def massSq (e s : Rat) := 4-loss*e*(s^3-1)
theorem wind (e : Rat) :
    massSq e 1 = 4 ∧ -3*loss*e*k/2 = -(8/10000000000000)*e*117000 := by
  unfold massSq loss k
  grind

/-!
## Exercise 12 · Locate the exposed core

Stop when total mass equals core mass. Estimate the time, luminosity and remnant mass for η equal to 1, 3 and 9.

**Hint.** Find the zero of `F = M²−m²` by repeatedly halving a sign-changing interval.

**Solution.** For `s ≥ 1` the first square decreases and the second increases, so there is at most one root. Continuity and the endpoint signs certified below give existence in each interval. Evaluate `t = 2 ln(s)/k`, `1000s²` and `0.52+s²/59` at the roots. In order of increasing efficiency the estimates are as follows.

For η = 1 the root is near 3.24614, giving 3.991 million years, 10537 solar luminosities and 0.699 solar masses.

For η = 3 the root is near 2.31648, giving 2.848 million years, 5366 solar luminosities and 0.611 solar masses.

For η = 9 the root is near 1.69416, giving 1.787 million years, 2870 solar luminosities and 0.569 solar masses. A stronger wind leaves less time for the core to grow.
-/

def gap (e s : Rat) := massSq e s - (core s)^2
theorem windZeros :
    (0 < gap 1 (324614/100000) ∧ gap 1 (324615/100000) < 0) ∧
    (0 < gap 3 (231648/100000) ∧ gap 3 (231649/100000) < 0) ∧
    (0 < gap 9 (169416/100000) ∧ gap 9 (169417/100000) < 0) := by
  decide +kernel

/-!
## Exercise 13 · Gas and light under compression

Let `b = Pgas/P`. Find the adiabatic slope `Γ = d ln P / d ln ρ` for a monatomic ideal gas mixed with radiation. Use `Pgas ∝ ρT`, `Prad ∝ T⁴` and energy per volume `U = 3Pgas/2 + 3Prad`.

**Hint.** For fixed composition the first law along an adiabat is `dU = (U+P)d ln ρ`.

**Solution.** Set `q = d ln T / d ln ρ`. Differentiating the pressures gives `Γ = b + (4−3b)q`. Differentiating U and dividing the first law by `P d ln ρ` gives `3b/2 + (12−21b/2)q = 4−3b/2`. Solve for q and substitute. The result is `Γ = (32−24b−3b²)/(24−21b)`. The denominator stays positive for `0 ≤ b ≤ 1`. Pure radiation gives `4/3` and pure gas gives `5/3`.
-/

theorem adiabatic (b q g : Rat)
    (heat : 3*b + (24-21*b)*q = 8-3*b)
    (state : g = b+(4-3*b)*q) :
    (24-21*b)*g = 32-24*b-3*b^2 := by grind
theorem limits : (32/24 : Rat) = 4/3 ∧
    ((32-24-3)/(24-21) : Rat) = 5/3 := by decide +kernel

/-!
## Scope

Lean checks track algebra, the initial derivative coefficient, exact sign brackets and the thermal elimination. The integration, continuity argument and conversion to rounded ages are explained in English. The adopted radius and stationary wind efficiency limit the precision.
-/

end YearFour.Stellar.Workshop
