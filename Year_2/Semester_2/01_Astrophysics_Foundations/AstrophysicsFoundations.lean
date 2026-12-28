import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations of Astrophysics

Most of what we measure about a star arrives as light. The detector records
energy per unit time and per unit area, while the quantity we usually want
is the star's total power. To pass from one to the other, we need a model
for how the light spreads and a distance at which to evaluate it. The
difference between a measurement and a model-dependent inference will
guide this book.

## 1. Light, flux, and distance

**Prerequisites.** We use fractions, positive real numbers, and the formula
for the area of a sphere. Keep distances in metres and luminosities in
watts when calculating a flux in watts per square metre.

### What a detector measures

Let a source radiate a steady luminosity $L$. Assume that it emits equally
in every direction and that nothing absorbs or scatters its radiation.
A sphere at distance $r>0$ then carries total power $L$ through area
$4\pi r^2$. The flux $F$ is the power per unit area on that sphere.

For calculations comparing two distances, it is convenient to use
$C=L/(4\pi)$. The flux law becomes $F=C/r^2$. The constant $C$ is held
fixed when comparing observations of the same source.

The assumptions matter. A partially obscured source can have a smaller
measured flux than this model predicts. A source radiating preferentially
along one axis can look brighter along that axis. In either case a
distance deduced from the isotropic, unobscured model can be biased.
-/

namespace AstrophysicsFoundations

noncomputable section

/-- Flux for a source whose luminosity divided by 4π is `c`. -/
def flux (c r : ℝ) : ℝ := c / r ^ 2

/-!
### How flux changes with distance

Suppose we move from $r$ to $kr$, where $k>0$. The new sphere has $k^2$
times as much area. Algebraically $(kr)^2=k^2r^2$. Dividing the
same power by this larger area gives $F(kr)=F(r)/k^2$.
-/
theorem flux_scaled (c r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    flux c (k * r) = flux c r / k ^ 2 := by
  unfold flux
  field_simp [ne_of_gt hr, ne_of_gt hk] <;> ring

/-!
When $c>0$, flux strictly decreases with distance on the positive axis.
Indeed, $0<r<s$ implies $s^2-r^2=(s-r)(s+r)>0$. Dividing $c$ by the
larger positive denominator yields a smaller value.
-/
theorem flux_decreases (c r s : ℝ) (hc : 0 < c) (hr : 0 < r) (hrs : r < s) :
    flux c s < flux c r := by
  have hs : 0 < s := hr.trans hrs
  have hr2 : 0 < r ^ 2 := by positivity
  have hs2 : 0 < s ^ 2 := by positivity
  have hsq : r ^ 2 < s ^ 2 := by
    have h := mul_pos (sub_pos.mpr hrs) (add_pos hs hr)
    nlinarith only [h]
  unfold flux
  exact (div_lt_div_iff₀ hs2 hr2).2 (mul_lt_mul_of_pos_left hsq hc)

/-!
**Worked example.** Two detectors observe the same unobscured source from
distances $r$ and $2r$. The nearer detector reads 20 units of flux.
The farther one reads $20/2^2=5$ units. This comparison uses a
dimensionless ratio, so any consistent units of flux give the same answer.
-/
theorem flux_double (c r : ℝ) (hr : 0 < r) :
    flux c (2 * r) = flux c r / 4 := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    flux_scaled c r 2 hr (by norm_num)

/-!
### What a flux can tell us

If $r$ is independently known, infer $C=Fr^2$. Conversely, a single flux
cannot determine both the luminosity and distance. Moving the source to
$kr$ and increasing the luminosity by $k^2$ leaves the observed flux
unchanged. A calibrated standard candle supplies an estimate of luminosity
from another measurement and makes it possible to infer distance.
-/

theorem recover_scale (c r : ℝ) (hr : 0 < r) :
    flux c r * r ^ 2 = c := by
  unfold flux
  exact div_mul_cancel₀ c (pow_ne_zero _ (ne_of_gt hr))

theorem flux_degeneracy (c r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    flux (k ^ 2 * c) (k * r) = flux c r := by
  unfold flux
  field_simp [ne_of_gt hr, ne_of_gt hk] <;> ring

/-!
**Exercise 1.** A detector measures 81 units of flux at distance $r$.
What does the model predict at $3r$?

**Solution.** Set $k=3$. The sphere has nine times the area, so the new
flux is $81/9=9$ units.
-/
theorem flux_exercise (c r : ℝ) (hr : 0 < r) (h : flux c r = 81) :
    flux c (3 * r) = 9 := by
  rw [flux_scaled c r 3 hr (by norm_num), h]
  norm_num

/-!
**Exercise 2.** Source B has four times the luminosity of source A
and is twice as far away. Can one flux measurement distinguish them?

**Solution.** In this model, it cannot. For $k=2$, the candidate
luminosity changes by $k^2=4$, exactly cancelling the change in
area. An independent distance or spectral diagnostic could distinguish
the sources.
-/
theorem four_times_luminous_twice_as_far (c r : ℝ) (hr : 0 < r) :
    flux (4 * c) (2 * r) = flux c r := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    flux_degeneracy c r 2 hr (by norm_num)

/-!
## 2. Measuring distance by parallax

### Turn an angular displacement into a distance

Choose a baseline perpendicular to the original sightline. The baseline
length $b$ is the short leg of a right triangle, and the distance $d$
from the midpoint to the source is the long leg. At either end of a
symmetric baseline, the magnitude of the angular displacement is $p$,
where in this description $b$ denotes the half-baseline. The triangle
gives $\tan p=b/d$. Its opposite signs at opposite ends of the baseline
produce a total angular displacement of $2p$. Confusing the full and
half displacements produces a factor-of-two error in distance.

The Lean calculations use the slope $u=\tan p$ directly. The exact
triangle model gives $d=b/u$ for $u>0$. For sufficiently small positive
angles in radians, $\tan p\approx p$. Annual stellar parallax uses
approximately one astronomical unit as the half-baseline for the
largest projected displacement. With the small-angle relation and
the parsec convention, the numerical rule is
$d\,[\mathrm{pc}]\approx 1/p\,[\mathrm{arcsec}]$.
The rule does not apply to a raw displacement in degrees.
-/

/-- Distance in the right triangle, using a measured positive slope. -/
def distanceFromSlope (baseline slope : ℝ) : ℝ := baseline / slope

/-!
### How uncertainty in parallax changes distance

If $0<u_{min}\le u\le u_{max}$, the corresponding distance is between
$b/u_{max}$ and $b/u_{min}$. Multiplying each inequality by the two
positive denominators proves the order reversal. This yields exact
endpoints for a positive slope interval and does not assume that the
distance error is symmetric.
-/
theorem distance_interval (baseline lower slope upper : ℝ)
    (hb : 0 < baseline) (hl : 0 < lower)
    (hls : lower ≤ slope) (hsu : slope ≤ upper) :
    distanceFromSlope baseline upper ≤ distanceFromSlope baseline slope ∧
    distanceFromSlope baseline slope ≤ distanceFromSlope baseline lower := by
  have hs : 0 < slope := hl.trans_le hls
  have hu : 0 < upper := hs.trans_le hsu
  unfold distanceFromSlope
  exact ⟨(div_le_div_iff₀ hu hs).2 (mul_le_mul_of_nonneg_left hsu hb.le),
    (div_le_div_iff₀ hs hl).2 (mul_le_mul_of_nonneg_left hls hb.le)⟩

/-!
**Worked example.** Suppose a stellar parallax is $0.10$ arcseconds,
and the adopted positive interval is $[0.08,0.12]$ arcseconds.
In the small-angle parsec model the point estimate is 10 pc, but
the interval is $[25/3,25/2]$ pc, or approximately $[8.33,12.50]$ pc.
The upper side extends farther because reciprocal distance is nonlinear.
The Lean example checks the endpoints exactly as rational expressions
in the real numbers.
-/
example :
    distanceFromSlope 1 (12 / 100) = 25 / 3 ∧
    distanceFromSlope 1 (8 / 100) = 25 / 2 := by
  norm_num [distanceFromSlope]

/-!
**Exercise.** A second star has half the parallax slope of the first
when viewed from the same baseline. What does the triangle model
predict about their distances?

**Solution.** The distances are $b/u$ and $b/(u/2)=2b/u$. The star
with half the slope is twice as far away. If a noisy parallax estimate
is consistent with zero, direct inversion does not give a finite upper
distance bound. That case calls for a statistical distance model.
-/
theorem half_slope_twice_distance (baseline slope : ℝ) (hs : 0 < slope) :
    distanceFromSlope baseline (slope / 2) = 2 * distanceFromSlope baseline slope := by
  unfold distanceFromSlope
  field_simp [ne_of_gt hs] <;> ring

/-!
## 3. Magnitudes, thermal radiation, and stellar radii

### A logarithmic brightness scale

Astronomers report apparent brightness in magnitudes. For two positive
fluxes $F_1$ and $F_2$ measured through the same filter, the magnitude
difference is $m_2-m_1=-2.5\log_{10}(F_2/F_1)$. A larger flux therefore
corresponds to a smaller magnitude. A difference of five magnitudes
means a factor of one hundred in flux: if $F_2/F_1=1/100$, the base-ten
logarithm is $-2$ and $m_2-m_1=5$.

This comparison depends on the filter and applies to flux in that band.
The total flux across all wavelengths is called the bolometric flux.
A bolometric correction estimates the difference between a magnitude in a
particular band and one based on total flux. The correction depends on
the spectrum. It is not a universal constant.

### Inferring a radius from total flux

An ideal blackbody surface at absolute temperature $T$ radiates a total
power per unit area of $\sigma T^4$, where $\sigma$ is the
Stefan–Boltzmann constant. For a star, its effective temperature
$T_{\mathrm{eff}}$ is defined so that its total luminosity equals that
of a blackbody of the same surface area. This definition of temperature
does not require the spectrum to be a perfect blackbody.

For a spherical star of radius $R$, the surface has area $4\pi R^2$.
Its total luminosity is therefore $4\pi R^2\sigma T_{\mathrm{eff}}^4$.
In the unobscured isotropic model of Chapter 1 at distance $d$, the
flux at the detector is
$F=\sigma T_{\mathrm{eff}}^4(R/d)^2$.
In Lean, `surfaceExitance` is the total power per unit stellar surface
area, so it can represent $\sigma T_{\mathrm{eff}}^4$ directly.
The formula above follows by factoring out the dimensionless squared
radius-to-distance ratio. At fixed surface exitance and fixed distance
the detector flux is proportional to $R^2$.
-/

def thermalFlux (surfaceExitance radius distance : ℝ) : ℝ :=
  flux (surfaceExitance * radius ^ 2) distance

theorem thermalFlux_geometry (surfaceExitance radius distance : ℝ)
    (hd : 0 < distance) :
    thermalFlux surfaceExitance radius distance =
      surfaceExitance * (radius / distance) ^ 2 := by
  unfold thermalFlux flux
  field_simp [ne_of_gt hd] <;> ring

/-!
**Worked example.** A surface emits 36 power units per unit area. The
detector measures 1 unit per unit area and the distance is 12 length
units. The squared radius-to-distance ratio is $1/36$. The radius is
positive, so that ratio is $1/6$ and the inferred radius is 2 length
units. Here is the forward check with exact numbers.
-/
example : thermalFlux 36 2 12 = 1 := by
  norm_num [thermalFlux, flux]

/-!
**Exercise 1.** At the same distance, star A and star B have the same
surface exitance, but B has three times the radius. Find the ratio of
their bolometric fluxes.

**Solution.** Squaring the factor of three gives nine. Everything other
than radius is held fixed, so B's flux is nine times A's. The proof below
first divides by the common distance inside each radius ratio and then
uses the squared product rule.
-/

theorem thermalFlux_triple_radius (surfaceExitance radius distance : ℝ)
    (hd : 0 < distance) :
    thermalFlux surfaceExitance (3 * radius) distance =
      9 * thermalFlux surfaceExitance radius distance := by
  rw [thermalFlux_geometry _ _ _ hd, thermalFlux_geometry _ _ _ hd]
  rw [mul_div_assoc]
  ring

/-!
**Exercise 2.** Keep bolometric flux and distance fixed. Compare two
inferences for the same star when the second effective temperature
is twice the first. What happens to the inferred radius?

**Solution.** Doubling the temperature multiplies surface exitance by
$2^4=16$. The geometric factor must fall by the same factor to keep
flux fixed. With positive radii, the radius inferred from the higher
temperature is one quarter as large. The algebraic identity below
checks this invariance without taking a square root.
-/

theorem thermalFlux_temperature_radius_tradeoff
    (surfaceExitance radius distance : ℝ) (hd : 0 < distance) :
    thermalFlux (16 * surfaceExitance) (radius / 4) distance =
      thermalFlux surfaceExitance radius distance := by
  rw [thermalFlux_geometry _ _ _ hd, thermalFlux_geometry _ _ _ hd]
  ring

/-!
### What can invalidate the inference?

A filter measurement alone is not a bolometric measurement. Dust can
remove more blue light than red light, changing both the brightness and
an estimate of effective temperature based on colour. An unresolved
companion can contribute light without increasing the radius of either
star. Start by recording which flux was measured, whether and how
extinction was corrected, how the distance was obtained, and what
temperature model was used. Give a conditional radius estimate when
these assumptions cannot be checked independently.
-/

end
end AstrophysicsFoundations
