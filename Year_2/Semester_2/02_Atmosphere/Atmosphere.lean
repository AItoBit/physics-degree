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

end
end Atmosphere
