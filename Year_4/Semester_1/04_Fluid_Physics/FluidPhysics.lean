import Std

/-!
**Fluid Physics**

Separate transport, deformation and genuine energy loss.

**Starting point.** Treat the fluid as a continuum. A field gives a value at each position and time. A partial derivative measures change in one coordinate with the others fixed. Flux is transfer per unit area per unit time.

**Route.** Transport and local balances. Then explore circulation, dissipation and regularity.
-/

namespace YearFour.FluidPhysics

/-!

# 01 · What does a discrete fluid solver do to a sharp front?

A long, straight channel carries dye to the right. A camera sees the
average concentration in each of a row of equal cells. A dark band spreads
out in the computed movie. Is that evidence of molecular diffusion? We
can test a single step with no physical diffusion at all.

## Transport over one time step

Let the water move at a constant speed `u`. A cell of width `h > 0`
surrenders a fraction `c = u Δt / h` of its volume in time `Δt`. Assume
`0 ≤ c ≤ 1`, constant cross section, and uniform concentration within each
cell at the beginning of the step. The displaced portion is replaced by
water from the left. If the two concentrations are `a` upstream and `b`
locally, the new amount per unit volume is `(1 - c)b + ca`. This is the
first-order upwind rule. Concentrations are in the same units throughout.

We work on a ring of three cells. Leaving the last cell means entering
the first. A closed ring removes the need to prescribe inflow data.
-/

def step (c a b : Rat) : Rat := (1-c)*b+c*a

/-!
**Lemma.** A uniform state is unchanged.

**Proof.** The retained fraction and the incoming fraction add to one.
When both carry the same concentration, their sum is the old value.
-/

theorem uniform (c x : Rat) : step c x x = x := by
  unfold step
  grind

/-!
**Theorem.** The total dye is conserved by the simultaneous update.

**Proof.** Because the volumes agree, it suffices to track the sum of
the concentrations. The retained contributions sum to `(1-c)(x+y+z)`.
The incoming contributions are a cyclic rearrangement and sum to
`c(x+y+z)`. Adding recovers the original sum. Updating in place, with
an already changed value for an upstream cell, would break that argument.
-/

theorem conserve (c x y z : Rat) :
    step c z x + step c x y + step c y z = x+y+z := by
  unfold step
  grind

/-!
## A second diagnostic

**Identity.** The square of a mixed value falls short of the mixture of
squares by `c(1-c)(a-b)²`.

**Proof.** Expanding the square produces coefficients `c²` and `(1-c)²`
and a cross term `2c(1-c)ab`. Subtracting from the weighted squares
leaves `c(1-c)` times `a² - 2ab + b²`. The last factor is a square.
For a fraction between zero and one, the deficit cannot be negative.
-/

theorem mixing (c a b : Rat) :
    step c (a^2) (b^2) - (step c a b)^2 = c*(1-c)*(a-b)^2 := by
  unfold step
  grind

theorem deficit_nonnegative (c a b : Rat) (lo : 0 ≤ c) (hi : c ≤ 1) :
    0 ≤ step c (a^2) (b^2) - (step c a b)^2 := by
  rw [mixing]
  have hc : 0 ≤ 1 - c := by grind
  exact Rat.mul_nonneg (Rat.mul_nonneg lo hc) Lean.Grind.OrderedRing.sq_nonneg

/-!
## Example · Follow a narrow band

Take `c = 1/2` and initial concentrations `(2,0,0)`. The next frame is
`(1,1,0)`. Both frames sum to 2, yet the sum of squares falls from 4
to 2. Averaging alone has blurred the band. A measurement of total dye
would miss that change entirely.

## Exercise 1 · Find the full loss

Derive the change of the sum of squares around the ring.

**Hint.** First transport the three squared values as if they were dye.

**Solution.** The conservation theorem says the three transported squares
sum to the original sum of squares. Subtract the squares of the updated
concentrations and apply the mixing identity once at each cell. Each
adjacent difference occurs once and the common factor can be taken out.
-/

theorem ring_loss (c x y z : Rat) :
    x^2 + y^2 + z^2 - ((step c z x)^2 + (step c x y)^2 + (step c y z)^2) =
      c*(1-c)*((z-x)^2 + (x-y)^2 + (y-z)^2) := by
  unfold step
  grind

/-!
## Exercise 2 · Violating the time-step restriction

Use `c = 3/2` with the same initial band. Which diagnostic fails?

**Hint.** Look at the cell with no dye entering it.

**Solution.** The retained fraction is `-1/2`. The concentrations become
`(-1,3,0)`. The sum is still 2, but the first concentration is impossible
for a nonnegative tracer. The sum of squares increases to 10. A conservation
test alone would have certified this bad time step.
-/

theorem overshoot :
    step (3/2) 0 2 = -1 ∧ step (3/2) 2 0 = 3 ∧ step (3/2) 0 0 = 0 ∧
    (step (3/2) 0 2)^2 + (step (3/2) 2 0)^2 + (step (3/2) 0 0)^2 = 10 := by
  decide +kernel

/-!
## Scope

The identities are exact in rational arithmetic. The update follows from a
piecewise constant model. Neither convergence of this method nor existence
of smooth solutions to the three-dimensional Navier–Stokes equations is
asserted here.
-/

end YearFour.FluidPhysics

namespace YearFour.FluidPhysics.Course

/-!
# 02 · Particles, fields and the material derivative

The water passing a bridge is described in two useful ways. A gauge
at the bridge records a field at fixed position. A drifting sensor
records that field along a path. Even in a steady flow the second
sensor may register a change.

Let `x(t)` be the position of a fluid element and let `u(x,t)` be
the fluid velocity, so that `x′=u`. For a scalar field T the material
derivative D is the change seen by the moving element.
For differentiable fields the chain rule gives `DT = Tt + u Tx`.
The subscripts denote partial derivatives, taken with the other
independent variable held fixed.

**Theorem.** In an affine temperature field `T(x,t)=a x+b t+c`,
a particle with constant velocity v records the constant rate `av+b`.

**Proof.** In time h the position changes by vh. Evaluating T at both
events and subtracting removes the intercept and both initial
coordinates. The difference is exactly `(av+b)h`. No limit is needed
to establish the increment.
-/

def temperature (a b c x t : Rat) := a*x+b*t+c

theorem moving_probe (a b c x t v h : Rat) :
    temperature a b c (x+v*h) (t+h) - temperature a b c x t =
    (a*v+b)*h := by unfold temperature; grind

/-!
**Example.** A gradient of 2 K/m and a temporal rate of −3 K/s cancel
for a sensor moving at 1.5 m/s. A stationary sensor still sees cooling.

## Exercise 3 · Reconstruct the field

At rest the warming rate is 1 K/s. Moving at 3 m/s the rate becomes
7 K/s. What gradient and what rate at −2 m/s are consistent?

**Hint.** Subtract the stationary reading to remove the explicit time
dependence.

**Solution.** The gradient is (7−1)/3 = 2 K/m. At −2 m/s the
advective term is −4 K/s, giving a net rate of −3 K/s.
-/

theorem two_probes (a b : Rat) (fixed : b=1) (moving : a*3+b=7) :
    a=2 ∧ a*(-2)+b= -3 := by grind

/-!
## Scope

The chain rule motivates the model. The finite affine statement is
exact. A finite sensor may average temperature across several elements.

# 03 · The conservative form of momentum

Density ρ measures mass per volume. A fixed region gains mass through
inward flow. With outward normal n the signed outward flux per area is
`ρ v·n`. Conservation on every small volume gives
`∂tρ + div(ρv) = 0` under smoothness assumptions. Equivalently
`Dρ + ρ div v = 0`, by the product rule.

An ideal fluid transmits a normal compressive pressure p. With no body
forces the acceleration of a fluid element obeys
`ρ Dv = −grad p`. Consider the ith momentum component and let u denote
that component of v. A unit volume stores momentum ρu in this direction.

**Theorem.** Its outward flux in coordinate direction k is
`Πik = ρu vk + p δik`, where δik is one for equal indices and zero
otherwise.

**Proof.** Expand the time derivative of ρu and the divergence of
ρu v. Their sum is `u(Dρ+ρ div v)+ρ Du`. The first term vanishes
by continuity. The second equals `−∂i p`. The divergence of row i
of the pressure tensor adds exactly `∂i p`. Thus the local sum is zero.
Integrating over a fixed smooth region and applying the divergence
theorem gives the negative of the outward surface flux as the time
rate of momentum inside. The algebra below uses d for the divergence,
r for Dρ, a for Du and g for the ith pressure derivative.
-/

theorem momentum_balance (rho u r d a g : Rat)
    (mass : r+rho*d=0) (force : rho*a= -g) :
    r*u+rho*a+rho*u*d+g=0 := by grind

/-!
**Example.** A stationary fluid can transmit momentum through pressure
even when no particles cross a surface.

## Exercise 4 · Compare normal and tangential transport

On a face normal to x, take density 2, velocity components (3,−1) and
pressure 5 in consistent units. Find both momentum fluxes.

**Hint.** The pressure tensor is diagonal.

**Solution.** The normal component is `2·3²+5=23`. The y component
carried across the same face is `2·(−1)·3=−6`. Its negative sign
refers to the direction of the transported momentum.
-/

theorem face_components :
    (2:Rat)*3^2+5=23 ∧ (2:Rat)*(-1)*3= -6 := by decide +kernel

/-!
## Scope

This is inviscid momentum transport. The integral step assumes sufficient
regularity and is distinct from the formal local cancellation.

# 04 · Energy flow and the pressure term

Let ε be internal energy per unit mass, K the squared speed divided
by two, and e=K+ε. A parcel of volume V carries mass ρV and energy
ρVe. In addition, its upstream neighbours push it into the region.
A pressure p acting on area A through a distance s does work pAs.
Since As is the displaced volume, pressure contributes p per volume.

**Theorem.** For an adiabatic ideal fluid without external forces the
energy flux vector is `(ρe+p)v`, equivalently `ρ(K+h)v` with specific
enthalpy `h=ε+p/ρ` for positive density.

**Proof.** The kinetic energy equation comes from dotting the Euler
equation with v, giving `ρ DK = −v·grad p`. Compression raises internal
energy according to `ρ Dε = −p div v`. Addition gives
`ρ De = −div(pv)`. By continuity, the left side equals
`∂t(ρe)+div(ρev)`. Move the pressure divergence to the left. The new
flux contains both contributions to the energy passing a fixed face.
The formal calculation checks the product-rule expansion with
r=Dρ, k=DK, u=Dε, d=div v and g=v·grad p.
-/

theorem energy_balance (rho r e k u p d g : Rat)
    (mass : r+rho*d=0) (motion : rho*k= -g) (heat : rho*u= -p*d) :
    r*e+rho*(k+u)+rho*e*d+g+p*d=0 := by grind

theorem enthalpy_flux (rho k eps h p v : Rat)
    (spec : rho*h=rho*eps+p) :
    (rho*(k+eps)+p)*v = rho*(k+h)*v := by grind

/-!
**Example.** If density is 2 kg/m³, energy per mass 6 J/kg, pressure
3 Pa and normal velocity 4 m/s, advection contributes 48 W/m² and
pressure work another 12 W/m².

## Exercise 5 · A hidden energy source

A student measures the same conditions but reports only 48 W/m².
By what fraction of the true flux is that estimate low?

**Hint.** Use the full energy flux as the denominator.

**Solution.** The shortfall is 12 out of 60, or one fifth. Relative to
the student's own estimate the increase needed is one quarter.
-/

theorem missing_work :
    ((2:Rat)*6+3)*4=60 ∧ (60-48:Rat)/60=1/5 ∧ (60-48:Rat)/48=1/4 := by
  decide +kernel

/-!
## Scope

Viscous stresses and heat conduction would supply additional terms.
The identities certify the reduction under the displayed local laws.

# 05 · Following a steepening wave

A simple transport equation has velocity equal to the transported
quantity itself. Write it as `ut + u ux = 0`. Along a curve moving at
velocity u the material derivative is zero. A curve starting at label a
therefore travels at its initial speed `u₀(a)`, reaching
`X(a,t)=a+t u₀(a)`. Such a curve is a characteristic.

**Theorem.** In an initial ramp `u₀(a)=b−ka`, the separation between
two labels is multiplied by `1−kt`. For positive k all of the ramp's
characteristics meet at t=1/k.

**Proof.** Substitute the ramp into X. The result is `(1−kt)a+bt`.
Subtract the positions at two labels to eliminate the common displacement.
At `kt=1` even distinct labels have equal positions. Their velocities
remain different. A single-valued smooth velocity cannot then represent
both. The calculation diagnoses loss of smoothness for this model.
-/

def path (a b k t : Rat) := a+t*(b-k*a)

theorem separation (a d b k t : Rat) :
    path d b k t-path a b k t=(1-k*t)*(d-a) := by
  unfold path
  grind

theorem meeting (a d b k t : Rat) (h : k*t=1) :
    path d b k t=path a b k t := by
  have hs := separation a d b k t
  rw [h] at hs
  grind

/-!
**Example.** With b=3 and k=1 the labels 0 and 2 move at speeds 3
and 1. At t=1 both reach x=3.

## Exercise 6 · Recover the slope

Two probes label particles initially 6 m apart. Their separation
after one second is 3 m, before crossing. Determine k and the time of
collapse of the affine ramp.

**Hint.** The ratio of separations removes b.

**Solution.** The multiplier after one second is one half, so k is
one half per second. At two seconds the multiplier is zero.
-/

theorem ramp_clock (k : Rat) (obs : (1-k)*6=3) :
    k=1/2 ∧ 1-k*2=0 := by grind

/-!
## Scope

This model is the inviscid Burgers equation. It does not establish
singularity formation for the incompressible Euler or Navier–Stokes systems.

# 06 · Vorticity, stretching and circulation

Vorticity is the curl of velocity. In a smooth incompressible ideal
fluid of constant density with conservative body forces it satisfies
`Dω = (ω·grad)v`. The right side measures change
of velocity along the vortex direction. For planar motion
`v=(u(x,y),w(x,y),0)` the vorticity has only a z component
`∂xw−∂yu`. All z derivatives of v vanish, so the stretching term
vanishes. The scalar vorticity is carried unchanged by each particle.

**Lemma.** In a three-dimensional linear velocity field with diagonal
gradient entries a,b,c, incompressibility imposes `a+b+c=0` but
does not force the stretching of a vertical line to vanish.

**Proof.** The trace is the divergence. A vertical tangent vector with
component z has rate cz, which equals `−(a+b)z`. The two horizontal
rates can have nonzero sum even though the three rates sum to zero.
A tangent vector need not coincide with the vorticity of this field.
-/

theorem vertical_rate (a b c z : Rat) (inc : a+b+c=0) :
    c*z= -(a+b)*z := by grind

/-!
**Example.** The rates (−1,−1,2) keep the trace zero and stretch a
unit vertical tangent at rate 2.

## Exercise 7 · A loop carried by the fluid

In a constant-density ideal fluid with no body force, show that the
circulation around a closed material loop is constant. What changes if
the curve has endpoints?

**Hint.** Parameterize the loop by X(s,t) and differentiate both factors
of `v(X,t)·∂sX`.

**Solution.** Since `∂tX=v`, differentiation gives
`Dv·∂sX + v·∂sv`. Euler's equation turns the first term into
`−∂s(p/ρ)` and the second equals `∂s(|v|²/2)`. The integral therefore
equals the endpoint difference of `G=|v|²/2−p/ρ`. For a closed loop the
endpoints agree. For an open arc the difference need not vanish.
The proof below verifies the telescoping step for any finite partition
by induction on the list of sampled G values.
-/

def differences (start : Rat) : List Rat → Rat
  | [] => 0
  | x::xs => (x-start)+differences x xs

def terminal (start : Rat) : List Rat → Rat
  | [] => start
  | x::xs => terminal x xs

theorem endpoints (a : Rat) (xs : List Rat) :
    differences a xs = terminal a xs - a := by
  induction xs generalizing a with
  | nil => simp only [differences, terminal]; grind
  | cons b bs ih =>
    simp only [differences, terminal, ih b]
    grind

theorem closed_loop (a : Rat) (xs : List Rat) (h : terminal a xs=a) :
    differences a xs=0 := by rw [endpoints,h]; grind

/-!
## Scope

The material-loop argument assumes smoothness. The finite sum isolates
the endpoint cancellation from differentiation under the integral.

# 07 · Viscosity as a loss of kinetic energy

Take a periodic row of three equal cells with velocities x,y,z and
unit masses. Viscous exchange accelerates a cell in proportion to
the difference from each neighbour. A coefficient ν≥0 sets the time
scale. The x acceleration is `ν(y+z−2x)`. The other two are obtained
by cyclic permutation.

**Theorem.** Total kinetic energy cannot increase under this law. Its
rate is minus ν times the sum of the three squared velocity jumps.

**Proof.** Differentiating `(x²+y²+z²)/2` gives each velocity times
its acceleration. Group the two terms from a single edge. They give
`ν[x(y−x)+y(x−y)]=−ν(x−y)²`. Repeat on the other two edges.
In a smooth periodic fluid the analogous integration by parts is
`∫u Δu = −∫|grad u|²`. A boundary term is absent by periodicity.
The advective and pressure terms in incompressible flow are divergences
whose integrals also vanish. Equality is possible for uniform motion.
-/

def dissipation (x y z v : Rat) :=
  v*(x*(y+z-2*x)+y*(z+x-2*y)+z*(x+y-2*z))

theorem viscous_rate (x y z v : Rat) :
    dissipation x y z v = -v*((x-y)^2+(y-z)^2+(z-x)^2) := by
  unfold dissipation
  grind

theorem no_gain (x y z v : Rat) (hv : 0 ≤ v) :
    dissipation x y z v ≤ 0 := by
  have ha : 0 ≤ (x-y)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hb : 0 ≤ (y-z)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hc : 0 ≤ (z-x)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have ss : 0 ≤ (x-y)^2+(y-z)^2+(z-x)^2 := by grind
  have hh := Rat.mul_nonneg hv ss
  rw [viscous_rate]
  grind

/-!
**Example.** For (1,0,−1) the three squared jumps are 1,1,4.
At unit coefficient the energy decreases at rate 6.

## Exercise 8 · Does a change of frame affect the loss?

Add the same speed w to every velocity. Prove invariance and decide
whether strict decrease holds for every nonzero velocity field.

**Hint.** Start with the squared jumps.

**Solution.** Every difference loses the common w by subtraction.
In particular the moving uniform state (w,w,w) has the same rate as
(0,0,0), namely zero. Strict decrease requires a nonzero jump and
positive ν.
-/

theorem frame_change (x y z v w : Rat) :
    dissipation (x+w) (y+w) (z+w) v=dissipation x y z v ∧
    dissipation w w w v=0 := by
  unfold dissipation
  grind

/-!
## Scope

The discrete law is continuous in time. A numerical time step can
introduce additional stability restrictions.

# 08 · A priori bounds and what they control

An a priori estimate bounds a quantity using the input data and
declared hypotheses. The choice of quantity matters. On a finite grid
call the mean of the squares the mean energy. The largest absolute value
is the peak speed. Controlling the first does not uniformly control
the second as the grid becomes finer.

**Theorem.** On a grid of N² equal cells with N positive and integral,
put speed N in one cell and zero elsewhere. The mean energy is one
for every N while the peak is N.

**Proof.** The occupied cell contributes N². The number of cells is
also N². Their ratio is one. To defeat a proposed integral upper bound B
choose N=B+1. Below the k zeros are represented by a list. A count
of the cells and a sum of their squares certify the construction.
-/

def energySum : List Nat → Nat
  | [] => 0
  | a::xs => a*a+energySum xs

theorem zeros_cost (k : Nat) : energySum (List.replicate k 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, energySum, ih]

theorem concentrated (b : Nat) :
    let n := b+1
    let grid := n :: List.replicate (n*n-1) 0
    energySum grid = grid.length ∧ n > b ∧ n ∈ grid := by
  dsimp
  have pos : 0 < (b+1)*(b+1) := Nat.mul_pos (by omega) (by omega)
  simp only [energySum, zeros_cost, List.length_replicate]
  exact ⟨by omega, by omega, List.mem_cons_self⟩

/-!
**Example.** With 100 cells a peak of 10 can have the same mean energy
as a unit speed everywhere.

## Exercise 9 · Test a proposed blow-up argument

Does a divergent sum of nonnegative observations force the observations
to tend to infinity? Give a counterexample with arbitrarily large
readings as well as repeated zeros.

**Hint.** Use pairs. Prove a lower bound on the partial sums and
independently exhibit late zeros.

**Solution.** For k starting at zero use the pair (k+1,0).
The first n pairs have sum at least n by induction. Arbitrarily far
along the sequence an odd-indexed reading is zero, so there is no
limit of positive infinity. At the next even index a large reading
occurs. For a continuous-time analogue, on [0,1) take
`(1+sin(1/(1−t)))/(1−t)`. Substitution gives the integral of
`(1+sin u)/u` from 1 to infinity. The constant term diverges
logarithmically while integration by parts bounds the oscillating
integral. Zeros occur at `u=3π/2+2πk`.
-/

def reading (i : Nat) := if i%2=0 then i/2+1 else 0
def pairSum : Nat → Nat
  | 0 => 0
  | k+1 => pairSum k + reading (2*k) + reading (2*k+1)

theorem pair_bound (n : Nat) : n ≤ pairSum n := by
  induction n with
  | zero => simp [pairSum]
  | succ n ih =>
    rw [pairSum]
    have h : reading (2*n)=n+1 := by unfold reading; split <;> omega
    omega

theorem late_readings (b : Nat) :
    ∃ i ≥ b, reading i=0 ∧ reading (i+1)>b := by
  refine ⟨2*b+1, by omega, ?_, ?_⟩ <;> unfold reading <;> split <;> omega

/-!
## Scope

These counterexamples test general logical implications. They are not
fluid solutions. Any actual continuation theorem needs estimates in
the regularity class required by its local existence argument.
-/

end YearFour.FluidPhysics.Course

namespace YearFour.FluidPhysics.Workshop

/-!
# 09 · Workshop · From local control to a global bound

An estimate is useful when its constant is independent of the particular state. We will compare spectral weights, pass to norms on bounded domains, estimate differences of solutions and follow two transported densities. We use `‖f‖ₚ = (∫|f|ᵖ)^(1/p)` for finite p. An integral of a nonnegative function is nonnegative.

## Worked example

On a region of volume V, a constant field of magnitude A has norms `AV` and `A√V` for p equal to one and two. Their ratio is `√V` for positive A. This simple field detects any proposed bound `‖f‖₁ ≤ K ‖f‖₂` with `K < √V`. It also predicts trouble when a region has unlimited volume.

## Exercise 10 · Compare two measures of smoothness

For an integer `s ≥ 0`, use a unitary Fourier transform on the line. Define `‖f‖²_Hs` as the sum of squared L² norms of its derivatives of orders zero through s. Bound it above and below by constant multiples of `∫(1+ξ²)^s |f̂(ξ)|² dξ`. Assume smooth rapid decay.

**Hint.** Each derivative contributes a factor `iξ`. Compare the coefficients of powers of `x = ξ²`.

**Solution.** Preservation of the L² norm by the Fourier transform turns the derivative sum into the weight `W = 1+x+…+xˢ`. In `(1+x)^s` every binomial coefficient is at least one and at most their sum `2ˢ`. Since x is nonnegative, `2^(−s)(1+x)^s ≤ W ≤ (1+x)^s`. Multiply by the nonnegative spectral density and integrate. For s equal to two the excess of the binomial weight is exactly x. Indeed the sharper upper comparison with `2W` follows by subtracting, leaving `1+x²`.
-/

def w (x : Rat) := 1+x+x^2
theorem secondOrder (x : Rat) (hx : 0 ≤ x) :
    w x ≤ (1+x)^2 ∧ (1+x)^2 ≤ 2*w x := by
  have h : 0 ≤ x^2 := Lean.Grind.OrderedRing.sq_nonneg
  unfold w
  grind

/-!
## Exercise 11 · Find the best volume constant

For a finite positive volume V and `1 ≤ p ≤ q < ∞`, find the smallest K such that `‖f‖ₚ ≤ K ‖f‖_q` for all f with finite q-norm. Explain the role of bounded volume.

**Hint.** Normalize both the measure and the q-th power of the field.

**Solution.** For p equal to q take K equal to one. Otherwise put `a = p/q` and `Y = |f|^q / mean(|f|^q)`, treating the zero field separately. The concave function `y^a` lies below its tangent `1+a(y−1)` at one because its derivative decreases. Averaging gives `mean(Y^a) ≤ 1`. Undo the normalization and take a p-th root to get `K = V^(1/p−1/q)`. Constants attain equality. On the entire line, indicators of increasingly long intervals have unbounded norm ratios for p less than q. For two equal unit cells at p = 1 and q = 2 the gap after squaring reduces to a single square.
-/

theorem twoCells (a b : Rat) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by
  have h : 0 ≤ (a-b)^2 := Lean.Grind.OrderedRing.sq_nonneg
  grind

/-!
## Exercise 12 · Two solutions with one initial condition

Suppose the squared L² distance E between two smooth velocity fields satisfies `E′ ≤ C(t)E` on a time interval, with continuous C. Show that identical initial data force agreement. Give an analogous statement for nonnegative discrete errors with `eₙ₊₁ ≤ 3eₙ`.

**Hint.** Remove the growth rate before integrating. In discrete time start with the zero error.

**Solution.** Multiply E by `exp(−∫₀ᵗ C(s)ds)`. Differentiation yields the positive factor times `E′−CE`, hence a nonpositive derivative. The product starts at zero and cannot become positive. Nonnegativity forces zero throughout. A continuous field differing at any point would differ on a neighbourhood and give positive distance. For the discrete model an old error of zero forces the next error between zero and zero. Induction closes the argument.
-/

theorem noGrowth (e : Nat → Rat) (start : e 0 = 0)
    (nn : ∀ n, 0 ≤ e n) (step : ∀ n, e (n+1) ≤ 3*e n)
    (n : Nat) : e n = 0 := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have h := step n
    rw [ih] at h
    have k := nn (n+1)
    grind

/-!
## Exercise 13 · Entropy per particle

A smooth nondissipative flow carries entropy density s and positive particle density n. Each current is conserved. Write D for the derivative along the flow and θ for the divergence of its velocity. Show that entropy per particle stays fixed on each trajectory.

**Hint.** Expand the two divergences before applying the quotient rule.

**Solution.** Current conservation gives `Ds = −sθ` and `Dn = −nθ`. The derivative of `s/n` has numerator `n Ds − s Dn`. Substitute both laws. The terms cancel exactly and the denominator `n²` stays positive. Along different trajectories the initial ratios may differ. With a production term P added only to the entropy equation, the numerator becomes nP and the ratio grows at rate `P/n`.
-/

theorem entropy (s n ds dn t p : Rat)
    (hs : ds = -s*t+p) (hn : dn = -n*t) :
    n*ds-s*dn = n*p := by grind

/-!
## Scope

The general Fourier argument uses the unitary transform and its derivative rule. Lean verifies the second-order comparison, the two-cell inequality, the discrete uniqueness implication and the transport numerator. The continuous estimate is conditional on smoothness and the stated differential inequality.
-/

end YearFour.FluidPhysics.Workshop
