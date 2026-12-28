import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Atmosphere

A weather station reports a pressure. A station up the mountain often
reports a smaller one. To interpret the difference, ask first what a
pressure sensor measures, then which assumptions relate the two
locations. A hydrostatic column turns a vertical pressure difference
into a measure of the mass between the stations. Temperature and water
vapour enter when we try to infer thickness from that mass.

Throughout the book, height $z$ increases upward, $g>0$ denotes the
magnitude of gravitational acceleration, and $p$ is absolute pressure.
The SI unit of pressure is the pascal, one newton per square metre.
One hectopascal is 100 Pa. Distinguish a local station pressure from
a value reduced to sea level under an atmospheric model.

## 1. Pressure, column mass, and hydrostatic balance

### Balance of vertical forces

Consider a stationary slab of air of horizontal area $A$, thickness
$\Delta z$, and density $\rho$. The bottom face receives an upward
pressure force $p_b A$. The top face receives a downward pressure
force $p_t A$. Gravity exerts a downward force
$g\rho A\Delta z$. With zero vertical acceleration, force balance
gives $p_b-p_t=g\rho\Delta z$. If the slab accelerates, the net force
instead equals its mass times the acceleration. The equation can
therefore be a useful approximation in slowly evolving conditions
while being inappropriate inside a rapidly accelerating updraft.

For a continuous column, take the thin-slab limit to get
$dp/dz=-\rho g$. For constant $g$, integrate between two levels
to obtain
$p_b-p_t=g\int_{z_b}^{z_t}\rho(z)\,dz$. The integral has units
kg/m². In a uniform layer with thickness $h$, this reduces to
$g\rho h$. It represents the weight per unit area of the air
between the two levels.

### A finite model for layers

Let $\Sigma$ denote mass per unit area. For a layered column the
pressure jump across each layer is $g\Sigma$. With $g$ fixed, the
jumps add across an interface. To see this, subtract the pressure
at each layer's upper boundary from the pressure at its lower
boundary and add. The interface pressure then cancels. Equivalently,
distribute $g$ over the sum of the two column masses.
-/

namespace Atmosphere

noncomputable section

def pressureJump (gravity columnMass : ℝ) : ℝ := gravity * columnMass

theorem pressureJump_add (gravity first second : ℝ) :
    pressureJump gravity (first + second) =
      pressureJump gravity first + pressureJump gravity second := by
  unfold pressureJump
  ring

theorem pressureJump_nonnegative (gravity columnMass : ℝ)
    (hg : 0 ≤ gravity) (hm : 0 ≤ columnMass) :
    0 ≤ pressureJump gravity columnMass :=
  mul_nonneg hg hm

/-!
**Worked exercise.** In a uniform model let $g=9.8$ m/s²,
$\rho=1.2$ kg/m³, and $h=100$ m. What pressure drop would you
predict, in pascals and hectopascals?

**Solution.** The column mass is $120$ kg/m², and multiplying by
$9.8$ gives $1176$ Pa, or $11.76$ hPa. The calculation holds density
fixed over 100 m. For a much deeper column, density generally varies
significantly and must be modelled as a function of height.
-/

example : pressureJump (98 / 10) ((12 / 10) * 100) = 1176 := by
  norm_num [pressureJump]

/-!
### Pressure does not determine geometric thickness

Two uniform layers can have the same column mass and different
thicknesses. If one is half as dense and twice as deep, density
times thickness is unchanged, and the pressure difference is the
same. Thus a pressure difference alone identifies column mass in
this model. Geometric thickness requires a density estimate, which
can come from a temperature and composition model.

**Exercise.** Model a layer with density 1.0 kg/m³ and thickness
200 m. Compare it with a layer of density 0.8 kg/m³ and thickness
250 m. Which produces the greater hydrostatic drop?

**Solution.** Both masses per area are 200 kg/m², so the drops
are equal at the same gravity. This remains true even if the
two layers begin at different absolute pressures, provided
the densities used in the calculation are the stated ones.
-/

theorem equal_column_equal_drop (gravity ρ₁ h₁ ρ₂ h₂ : ℝ)
    (h : ρ₁ * h₁ = ρ₂ * h₂) :
    pressureJump gravity (ρ₁ * h₁) = pressureJump gravity (ρ₂ * h₂) := by
  rw [h]

example (gravity : ℝ) :
    pressureJump gravity (1 * 200) = pressureJump gravity ((8 / 10) * 250) := by
  apply equal_column_equal_drop
  norm_num

/-!
## 2. Temperature, density, and layer thickness

Pressure levels are useful coordinates because they can be compared across
stations and weather systems. Their geometric heights vary. Consider two
layers bounded by the same pair of pressures. A warmer layer typically has
a lower density at a given pressure and therefore must occupy more depth
to contain the same mass per unit area.

For dry air in the ideal-gas approximation, $p=\rho R_d T$. Here $R_d$
is the specific gas constant for dry air and $T$ is absolute temperature.
Combining this with hydrostatic balance gives
$d\log p/dz=-g/(R_dT)$, where the logarithmic derivative is shorthand for
$p^{-1}dp/dz$. Integrating assumes positive pressure throughout. For steady
gravity and an isothermal layer,
$p(z)=p_b\exp[-(z-z_b)/H]$, where $H=R_dT/g$.

For more general layers, integrate $dz=-(R_d/g)T\,d\log p$ from bottom to
top. Let $\overline T$ be temperature averaged with respect to
$-d\log p$ across this interval. The hypsometric equation is
$z_t-z_b=(R_d/g)\overline T\log(p_b/p_t)$. For moist air the corresponding
calculation uses virtual temperature, a temperature giving the same
density when used in the dry-air equation of state. A simple mean of
the temperatures at the two endpoints need not equal the required
log-pressure mean.

### Where the scaling enters

The formal model takes the log-pressure span as an input. This isolates
the algebraic claims from the integration described above. At a fixed
pressure ratio, thickness is proportional to the mean temperature in
kelvins. With a shared proportionality constant and mean temperature,
thicknesses add across adjacent intervals because their log-pressure
spans add.
-/

def thickness (gasOverGravity meanTemperature logPressureSpan : ℝ) : ℝ :=
  gasOverGravity * meanTemperature * logPressureSpan

theorem thickness_scale_temperature (k temperature span scale : ℝ) :
    thickness k (scale * temperature) span = scale * thickness k temperature span := by
  unfold thickness
  ring

theorem thickness_add_spans (k temperature lowerSpan upperSpan : ℝ) :
    thickness k temperature (lowerSpan + upperSpan) =
      thickness k temperature lowerSpan + thickness k temperature upperSpan := by
  unfold thickness
  ring

/-!
**Worked exercise.** For an illustrative $R_d/g=29$ m/K and a
log-pressure span of $0.2$, compare mean temperatures of 270 K and 300 K.

**Solution.** The thicknesses are $1566$ m and $1740$ m. The difference
is $174$ m. The two layers can have the same change in pressure and the
same column mass while their geometric thicknesses differ. A common
error is to use degrees Celsius in the multiplication. This would
replace a positive absolute temperature with a number having an
arbitrary offset.
-/

example : thickness 29 300 (1 / 5) - thickness 29 270 (1 / 5) = 174 := by
  norm_num [thickness]

/-!
**Exercise.** The lower layer has a log-pressure span of $0.1$
and a mean temperature of 300 K. The upper has a span of $0.2$
and a mean temperature of 270 K. What constant temperature gives
the same combined thickness?

**Solution.** The weights are $0.1$ and $0.2$, so the combined mean is
$(0.1\cdot300+0.2\cdot270)/0.3=280$ K. An equally weighted average
would give 285 K and therefore overestimate the thickness.
-/

example :
    thickness 29 300 (1 / 10) + thickness 29 270 (1 / 5) =
      thickness 29 280 (3 / 10) := by
  norm_num [thickness]

/-!
## 3. Dry thermodynamics and parcel stability

A lifted dry parcel expands as outside pressure falls. The expansion
does work and the parcel cools if its exchange of heat with the
environment is negligible. The temperature of the surrounding air need
not fall at the same rate. Buoyancy therefore depends on two temperature
profiles: the parcel's and the environment's.

### Derive the dry adiabatic lapse rate

For an ideal gas with approximately constant specific heat $c_p$,
the first law for a reversible adiabatic change can be written
$c_p\,dT=\alpha\,dp$, with $\alpha=1/\rho$ the specific volume.
Assume the parcel pressure adjusts rapidly to the ambient pressure.
Using $dp/dz=-\rho_{\mathrm{env}}g$ and comparing a parcel initially
in density equilibrium with its environment gives the local dry
adiabatic lapse rate $\Gamma_d=g/c_p$. Equivalently, this is the
temperature-gradient magnitude for a dry, hydrostatic, adiabatic
profile. In ordinary lower-tropospheric conditions it is close to
$9.8$ K/km. A parcel can depart from this idealization because of
mixing, radiation, or phase changes.

Let the environmental lapse rate be $\Gamma_e=-dT_{\mathrm{env}}/dz$.
In a short-displacement model with constant lapse rates, an initially
matching parcel lifted by $h>0$ has excess temperature
$(\Gamma_e-\Gamma_d)h$. At equal pressure and composition a warmer
ideal-gas parcel is less dense. When $\Gamma_e<\Gamma_d$,
the parcel is colder after an upward displacement and buoyancy
opposes the displacement. The converse holds when the environment
cools faster with height. Equal rates give neutral stability to
first order in this model.

### Compare the two temperatures directly
-/

def raisedTemperature (initial lapse displacement : ℝ) : ℝ :=
  initial - lapse * displacement

theorem parcel_temperature_excess (initial dry environmental displacement : ℝ) :
    raisedTemperature initial dry displacement -
        raisedTemperature initial environmental displacement =
      (environmental - dry) * displacement := by
  unfold raisedTemperature
  ring

theorem stable_parcel_cools_relative_to_environment
    (initial dry environmental displacement : ℝ)
    (h : environmental < dry) (hz : 0 < displacement) :
    raisedTemperature initial dry displacement <
      raisedTemperature initial environmental displacement := by
  have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr h) hz
  have heq := parcel_temperature_excess initial dry environmental displacement
  linarith only [heq, hneg]

/-!
**Worked exercise.** Use K and km. A parcel and its environment
start at 290 K. Raise the parcel by $0.5$ km with a parcel lapse
rate of $9.8$ K/km and an environmental rate of $6$ K/km.

**Solution.** The parcel cools by $4.9$ K to $285.1$ K, while the
environment cools by $3$ K to $287$ K. Their difference is $-1.9$ K.
The parcel is negatively buoyant in the dry equal-pressure model.
-/

example :
    raisedTemperature 290 (98 / 10) (1 / 2) -
      raisedTemperature 290 6 (1 / 2) = -(19 / 10) := by
  norm_num [raisedTemperature]

/-!
**Exercise.** A temperature inversion has $\Gamma_e<0$. What
does the dry model predict for small upward displacements?

**Solution.** Since $\Gamma_d>0$, the inversion satisfies
$\Gamma_e<\Gamma_d$. The parcel both cools while rising and encounters
warmer surroundings. The model therefore predicts stable dry
stratification. It does not rule out motion forced by mechanisms
other than local dry buoyancy.
-/

theorem inversion_is_dry_stable (initial dry environmental displacement : ℝ)
    (hd : 0 < dry) (he : environmental < 0) (hz : 0 < displacement) :
    raisedTemperature initial dry displacement <
      raisedTemperature initial environmental displacement :=
  stable_parcel_cools_relative_to_environment initial dry environmental displacement
    (he.trans hd) hz

end
end Atmosphere
