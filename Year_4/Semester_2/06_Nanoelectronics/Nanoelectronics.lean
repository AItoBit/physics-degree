import Std

/-!
**Nanoelectronics**

Connect quantum levels, contact populations and the current through a small device.

**Starting point.** Charge transfer per unit time gives current. A contact is a large electron reservoir. A level can hold an electron subject to the rules specified by the model. Occupation is a probability between zero and one.

**Route.** Occupation and confinement. Then explore transport and device limits.
-/

namespace YearFour.Nanoelectronics

/-!
# 01 · Current through a single electronic level

A small island exchanges electrons with two contacts. Making one
contact very transparent can fill the island rapidly. Does it also
maximize the current when the sum of the two coupling rates is fixed?

## A balance equation

The island has one available state. Its mean occupation is `n`.
The left and right reservoirs have occupation factors `f` and `g`
at the level energy. All three fractions lie between zero and one.
The contact rates `L` and `R` are nonnegative, with `L+R > 0`.
We use rational values and measure particle flux into the island as
positive. Electrical current requires an additional signed charge factor.

At a contact of rate `k` and occupation `p`, a particle enters at rate
`kp(1-n)` and leaves at rate `k(1-p)n`. These factors require the
destination to be empty. Subtraction cancels the joint term `kpn`,
so the net incoming rate is just `k(p-n)`.
-/

def flux (k p n : Rat) := k*(p-n)

theorem exclusionBalance (k p n : Rat) :
    k*p*(1-n) - k*(1-p)*n = flux k p n := by
  unfold flux
  grind

/-!
## Stationary occupation

In a steady state the island gains no net charge. The two incoming
fluxes must sum to zero. Expanding this balance and collecting all
terms in `n` gives `(L+R)n = Lf + Rg`. Thus the occupation is a
weighted average of the reservoir occupations. Conversely substituting
this identity back into the flux sum gives zero.
-/

def Steady (L R f g n : Rat) : Prop := flux L f n + flux R g n = 0

theorem steadyEquation (L R f g n : Rat) :
    Steady L R f g n ↔ (L+R)*n = L*f + R*g := by
  unfold Steady flux
  grind

/-!
**Uniqueness.** Subtract the two balance equations for any candidate
occupations. Their difference times `L+R` is zero. A nonzero total
rate forces the two occupations to coincide.
-/

theorem uniqueOccupation (L R f g n m : Rat) (ht : L+R ≠ 0)
    (hn : Steady L R f g n) (hm : Steady L R f g m) : n = m := by
  have a := (steadyEquation L R f g n).mp hn
  have b := (steadyEquation L R f g m).mp hm
  have eq : (L+R)*(n-m) = 0 := by grind
  have z := (Rat.mul_eq_zero.mp eq).resolve_left ht
  grind

/-!
## Eliminate the island

**Through-current law.** In steady state the left incoming flux
`J` equals the right outgoing flux. Multiply `J = L(f-n)` by
`L+R` and replace `(L+R)n` by `Lf+Rg`. The result is
`L((L+R)f - Lf - Rg) = LR(f-g)`. The product of the couplings
explains why either disconnected contact stops transport.
-/

theorem currentLaw (L R f g n : Rat) (h : Steady L R f g n) :
    (L+R)*flux L f n = L*R*(f-g) := by
  have eq := (steadyEquation L R f g n).mp h
  have scaled := congrArg (fun z => L*z) eq
  unfold flux
  grind

/-!
## Worked example

Let the left reservoir be full and the right one empty. Choose
`L=3` and `R=1` per unit time. The steady equation gives `4n=3`,
so the left flux is `3(1-3/4)=3/4` and the right flux is `-3/4`.
Particles move through the island while its mean charge stays fixed.
-/

example : Steady 3 1 1 0 (3/4) ∧ flux 3 1 (3/4) = 3/4 ∧
    flux 1 0 (3/4) = -3/4 := by
  unfold Steady flux
  grind

/-!
## Exercise 1. Exchange the reservoirs

Keep the contacts in place and exchange `f` and `g`. Must the new
current be the negative of the old one?

**Hint.** The island occupation may change. Eliminate it separately
in each experiment.

**Solution.** Adding the two current laws produces the factor
`(f-g) + (g-f) = 0` on the right. Divide the resulting equation by
the nonzero total rate to show that the currents sum to zero.
-/

theorem reversal (L R f g n m : Rat) (ht : L+R ≠ 0)
    (hn : Steady L R f g n) (hm : Steady L R g f m) :
    flux L g m = -flux L f n := by
  have a := currentLaw L R f g n hn
  have b := currentLaw L R g f m hm
  have eq : (L+R)*(flux L f n + flux L g m) = 0 := by grind
  have z := (Rat.mul_eq_zero.mp eq).resolve_left ht
  grind

/-!
## Exercise 2. Allocate a fixed coupling budget

For a fixed positive total rate and fixed positive drive `f-g`, what
choice of contacts maximizes the current?

**Hint.** Rewrite four times the product of the rates as a difference
of squares.

**Solution.** Since `4LR = (L+R)² - (L-R)²`, we have
`4LR ≤ (L+R)²`. Equality holds at equal rates. The current law
multiplies this product by the same positive factor `(f-g)/(L+R)`
for each allocation, so equal contacts attain the largest current.
-/

theorem couplingBudget (L R : Rat) :
    4*L*R ≤ (L+R)^2 ∧ 4*L*L = (L+L)^2 := by
  have sq : 0 ≤ (L-R)^2 := Lean.Grind.OrderedRing.sq_nonneg
  grind

/-!
## Scope

The rate model assumes independent sequential transfers through a
single level. It excludes coherent interference, additional levels
and occupation-dependent barriers. The balance equations remain
algebraically valid at zero coupling, but two disconnected contacts
do not determine a unique occupation.
-/

end YearFour.Nanoelectronics

namespace YearFour.Nanoelectronics.Course

/-!
# 02 · Aspect ratio and subband crossings

## A rectangular confinement model

A hard-wall rectangle of side lengths X and Y confines a particle of
constant effective mass. A standing wave must fit an integer number
of half wavelengths in each direction. Thus the two wave numbers
are `nπ/X` and `mπ/Y` for positive integers n and m. With parabolic
dispersion the energy above the band edge is proportional to
`n²/X² + m²/Y²`.

Use energy units of the first x-direction confinement energy and
write `r=X²/Y²`. The dimensionless energy becomes `n²+rm²`.
Comparing modes (3,1) and (2,2), the first pays five more units
along x but saves three times r along y. Their difference is
`5−3r`. This makes the aspect ratio a control over the ordering.
-/

def boxMode (r n m : Rat) := n^2+r*m^2

theorem modeCrossing (r : Rat) :
    boxMode r 3 1 - boxMode r 2 2 = 5-3*r := by
  unfold boxMode
  grind

/-!
## Worked example

In a square, r = 1. The two energies are 10 and 8. If the y
dimension is halved while X is held fixed, r becomes 4. The
energies are then 13 and 20, and the ordering has reversed.

## Exercise 3 · Find a hidden degeneracy

A device has `Y² = 3X²/5`. Which mode is lower, (3,1) or (2,2)?
What common dimensionless energy do you obtain if they coincide?

**Hint.** The ratio entering the energy is the inverse squared
aspect ratio.

**Solution.** Here r = 5/3. The difference is `5−3(5/3)=0`.
Each energy is 32/3. Equality need not come from a square
geometry. It can result from a compensation of the two costs.
-/

theorem accidentalDegeneracy :
    boxMode (5/3) 3 1 = 32/3 ∧ boxMode (5/3) 2 2 = 32/3 := by
  unfold boxMode
  grind

/-!
## Scope

The algebra compares ideal single-particle modes. Finite barriers,
anisotropic mass and mode mixing can move or split the crossing.
-/

/-!
# 03 · The cost of charging a small island

## One electron at a time

For an island of capacitance C the electrostatic energy of charge Q
is `Q²/(2C)`. Neglect the single-particle level spacing for now.
Let e be the positive magnitude of electronic charge and n the
number of excess electrons. Use the sign-independent energy
`U(n)=n²e²/(2C)`.

The addition energy is `U(n+1)−U(n)`. Multiplying by `2C` and
expanding the square leaves `(2n+1)e²`. Increasing n by one
therefore raises the next addition energy by `e²/C`. This spacing
is measured in energy units. The corresponding electric potential
step has magnitude `e/C`.
-/

def chargingNumerator (n e : Rat) := n^2*e^2

theorem chargingStep (n e : Rat) :
    chargingNumerator (n+1) e - chargingNumerator n e = (2*n+1)*e^2 := by
  unfold chargingNumerator
  grind

theorem chargingSpacing (n e : Rat) :
    chargingNumerator (n+2) e - 2*chargingNumerator (n+1) e +
      chargingNumerator n e = 2*e^2 := by
  unfold chargingNumerator
  grind

/-!
## Worked example

With C = 2 attofarads, an electron charge of approximately
`1.60 × 10⁻¹⁹ C` produces an 80 millivolt potential step.
The first addition from a neutral island costs 40 millielectronvolts.
The next costs 120 millielectronvolts.

## Exercise 4 · Scale a molecular plate

Two square islands are equally distant from a grounded plane in
the same dielectric. Their sides are 1 and 50 nanometres. In the
parallel-plate model, how do their charging steps compare?

**Hint.** Area grows with the square of the side.

**Solution.** Since `C=εA/d`, the larger capacitance is 2500
times the smaller. For the same nonzero capacitance C and charge
magnitude e, write `CV=e` and `2500CW=e`. Cancelling C gives
`V=2500W`. The larger island has the smaller potential step.
-/

theorem plateScale (C V W e : Rat) (nz : C ≠ 0)
    (small : C*V=e) (large : 2500*C*W=e) : V=2500*W := by
  have h : C*(V-2500*W)=0 := by grind
  have t := (Rat.mul_eq_zero.mp h).resolve_left nz
  grind

/-!
## Scope

The plate approximation is a scaling model. At molecular dimensions
fringing fields and other contacts can dominate the capacitance.
-/

/-!
# 04 · Multiple reflections in a quantum wire

## Occupations between two scatterers

Consider one energy inside a zero-temperature bias window. The left
reservoir injects a full right-moving mode and the right reservoir
injects an empty left-moving mode. Two identical elastic scatterers
have transmission T and reflection `1−T`. Assume that phases are
randomized between paths so we add occupations.

Let x and y be the right- and left-moving occupations between the
scatterers. The second reflects a fraction of x, giving
`y=(1−T)x`. The first provides its own injection and a reflection
of y, giving `x=T+(1−T)y`. Substitution gives
`[1−(1−T)²]x=T`. For positive T we cancel T and obtain
`(2−T)x=1`. Thus the transmitted fraction `Tx` is
`T/(2−T)`, which includes repeated reflections.
-/

theorem wireOccupation (T x y : Rat) (nonzero : T ≠ 0)
    (l : x=T+(1-T)*y) (r : y=(1-T)*x) : (2-T)*x=1 := by
  rw [r] at l
  have h : T*((2-T)*x-1)=0 := by grind
  have z := (Rat.mul_eq_zero.mp h).resolve_left nonzero
  grind

/-!
## Worked example

Perfect transmission gives x = 1 and y = 0. All three regions
share the same directional occupations. Even two scatterers in
series produce no loss if neither reflects.

## Exercise 5 · Fill the three regions at half transmission

Set T = 1/2 and give the directional occupations on the left,
in the middle and on the right, listing right movers first.

**Hint.** Subtract the transmitted fraction from one to find the
fraction returned to the source.

**Solution.** The middle equation gives x = 2/3 and y = 1/3.
The drain receives `Tx=1/3`. Reflection at the first scatterer
returns `1/2+y/2=2/3` to the source. Thus the three pairs are
(1,2/3), (2/3,1/3) and (1/3,0). All give the same net flux 1/3.
-/

theorem halfWire (x y : Rat) (l : x=1/2+y/2) (r : y=x/2) :
    x=2/3 ∧ y=1/3 ∧ 1/2+y/2=2/3 ∧ x/2=1/3 := by grind

/-!
## Scope

This model conserves particle flux but discards interference between
reflected amplitudes. It gives occupations within the bias window
only. Below both chemical potentials both incident modes are full.
-/

/-!
# 05 · Gate control of a molecular resonance

## A floating electrostatic node

A molecule couples capacitively to gate, source and drain, with
capacitances G, S and D. Denote their voltages by g, s and d.
Assume the molecule's excess charge Q is fixed while we compute
the electrostatic response. A capacitor attached to a node at
potential u stores charge `C(u−v)` on the node side.

Summing the three charges gives
`Q=(G+S+D)u−Gg−Ss−Dd`. Increase the gate by h while holding the
other voltages fixed. Subtracting the old charge equation from the
new one cancels Q and the contact terms. The molecular shift is
therefore `Gh/(G+S+D)`. The ratio is the gate lever arm.
-/

def nodeCharge (G S D g s d u : Rat) := G*(u-g)+S*(u-s)+D*(u-d)

theorem gateLever (G S D g s d u v h : Rat)
    (fixed : nodeCharge G S D (g+h) s d v = nodeCharge G S D g s d u) :
    (G+S+D)*(v-u)=G*h := by
  unfold nodeCharge at fixed
  grind

/-!
## Worked example

For capacitances 1, 10 and 10 attofarads the lever arm is 1/21.
A 6.3 volt gate increase raises the molecular potential by 0.3 volt.
The energy of an electron drops by 0.3 electronvolt. This is the
shift needed to bring a level initially 0.3 electronvolt above
a fixed contact energy into alignment.

## Exercise 6 · Track the resonance as drain voltage changes

Hold the source and molecular potential fixed. If the drain voltage
rises by t, what compensating gate change h keeps the charge fixed?

**Hint.** The gate and drain contributions must cancel.

**Solution.** With u unchanged the charge difference is `−Gh−Dt`.
At the example capacitances this vanishes for `h=−10t`. A drain
increase of 20 millivolts therefore needs a gate reduction of
200 millivolts.
-/

theorem gateCompensation (g s d u t h : Rat)
    (fixed : nodeCharge 1 10 10 (g+h) s (d+t) u =
      nodeCharge 1 10 10 g s d u) : h = -10*t := by
  unfold nodeCharge at fixed
  grind

/-!
## Scope

A capacitive transfer factor locates an electrostatic alignment.
Current and resonance width require a transport model, and changing
occupation feeds back into Q.
-/

/-!
# 06 · Slowing a capacitive switch

## Dissipation at fixed delivered charge

Consider a capacitor C charged by a current through resistance R.
Use piecewise constant currents and ignore leakage. During a pulse
of duration t and current i, charge delivered is `it` and resistive
heat is `Ri²t`. For two equal time intervals with currents a and b
the total heat is `Rt(a²+b²)`.

Replace both currents by their mean. The charge stays fixed because
the sum stays fixed. Twice the difference in heat is
`Rt[2(a²+b²)−(a+b)²]=Rt(a−b)²`. This is nonnegative for
nonnegative R and t. Uneven current delivery can only increase
resistive heating in this model.
-/

theorem smoothingHeat (R t a b : Rat) (hR : 0 ≤ R) (ht : 0 ≤ t) :
    R*t*(a+b)^2 ≤ 2*R*t*(a^2+b^2) := by
  have sq : 0 ≤ (a-b)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have pos := Rat.mul_nonneg (Rat.mul_nonneg hR ht) sq
  grind

/-!
## Worked example

Deliver 6 charge units in two unit intervals through unit resistance.
Currents 1 and 5 cost 26 heat units. Currents 3 and 3 deliver the
same charge at cost 18. The savings of eight equal half the square
of the current mismatch.

## Exercise 7 · Estimate the gain from a long ramp

A nearly uniform current charges the capacitor from zero to V in
time τ. Relate the heat E to the switching time and compare it
with the conventional step loss `CV²/2`.

**Hint.** Use charge conservation before substituting into the power.

**Solution.** With constant current I, `Iτ=CV` and `E=RI²τ`.
Multiplying the second equation by τ gives `Eτ=RC²V²`. Thus
the ratio to the step loss is `2RC/τ` for positive parameters.
At τ equal to 20 time constants the heat is one tenth of that loss.
-/

theorem rampHeat (R C V I τ E : Rat) (charge : I*τ=C*V)
    (heat : E=R*I^2*τ) : E*τ = R*C^2*V^2 := by
  calc
    _ = R*(I*τ)^2 := by rw [heat]; grind
    _ = _ := by rw [charge]; grind

/-!
## Scope

The last equality is exact for constant current. For a linear voltage
ramp through a resistor it estimates the slow-ramp limit. Short
transients, leakage and the cost of the driving circuit are excluded.
-/

/-!
# 07 · A narrow band with a changing effective mass

## Velocity and curvature from a single dispersion

Let a one-dimensional channel have lattice spacing a, hopping t
and dispersion `E(k)=E₀−2t cos(ka)`, with a and t positive.
Its semiclassical group velocity is `v=(1/ℏ)dE/dk` and its
inverse effective mass is `μ=(1/ℏ²)d²E/dk²`. Differentiation
gives `ℏv=2ta sin(ka)` and `ℏ²μ=2ta² cos(ka)`.

Eliminating the cosine gives `ℏ²μ=a²(E₀−E)`. The curvature is
positive below the middle of the band, zero at the middle and
negative above it. At zero curvature the inverse mass vanishes,
so reporting a finite mass there would be misleading. The velocity
can also be obtained from the energy alone up to its sign. Squaring
the velocity and using `sin²+cos²=1` yields
`(ℏv)² + a²(E−E₀)² = 4t²a²`.
-/

def bandEnergy (E₀ t c : Rat) := E₀-2*t*c

theorem bandCurvature (E₀ t a c : Rat) :
    2*t*a^2*c = a^2*(E₀-bandEnergy E₀ t c) := by
  unfold bandEnergy
  grind

theorem bandSpeed (E₀ t a c s : Rat) (circle : c^2+s^2=1) :
    (2*t*a*s)^2 + a^2*(bandEnergy E₀ t c-E₀)^2 = 4*t^2*a^2 := by
  have h := congrArg (fun z => 4*t^2*a^2*z) circle
  unfold bandEnergy
  grind

/-!
## Worked example

In units with ℏ = a = t = 1, put E₀ = 5. The band extends from
3 to 7. At E = 4 the inverse mass is 1 and the speed squared
is 3. At E = 6 the speed squared is still 3, but the inverse
mass is −1.

## Exercise 8 · Compare mirror energies

Take two states equally distant in energy from the band center.
Show that the scaled inverse masses cancel. What happens to the
sum of their accelerations under a common weak force?

**Hint.** Use the energy expression for inverse mass, then apply
`dv/dt=μF`.

**Solution.** The condition on the energies is `E₁+E₂=2E₀`.
It makes `(E₀−E₁)+(E₀−E₂)=0`. Multiplying the sum by the
common factor `Fa²/ℏ²` shows that the instantaneous accelerations
cancel. Equal speed alone would not reveal this sign reversal.
-/

theorem mirroredAcceleration (F a E₀ E₁ E₂ : Rat)
    (mirror : E₁+E₂=2*E₀) :
    F*a^2*(E₀-E₁) + F*a^2*(E₀-E₂) = 0 := by
  have h := congrArg (fun z => F*a^2*z) mirror
  grind

/-!
## Scope

The derivatives and the semiclassical force law are physical
inputs to the algebra. The result concerns a single band and
does not cover interband transitions or scattering.
-/

/-!
# 08 · A localized electronic state at a sharp defect

## The derivative jump

Consider an attractive one-dimensional potential `−gδ(x)` with
g positive. Let H denote ℏ² and m the positive effective mass. Away from
the origin a bound state of energy E below zero satisfies
`−Hψ″=2mEψ`. A decaying continuous solution has the form
`ψ(x)=A exp(−κ|x|)` with κ positive. Choose A real using the freedom
to change the overall phase. Substitution gives `2mE=−Hκ²`.

Integrate the Schrödinger equation across a short interval around
zero and shrink its length to zero. The finite energy term has
vanishing integral, while the delta term contributes `−gA`.
Hence `H[ψ′(0⁺)−ψ′(0⁻)]=−2mgA`. The one-sided slopes are
`−κA` and `κA`. Cancelling the nonzero amplitude gives
`Hκ=mg`. Substitution into the energy relation yields
`E=−mg²/(2H)`.
-/

theorem sharpDefect (H m g κ A E : Rat) (amp : A ≠ 0) (mass : m ≠ 0)
    (jump : H*(-κ*A-κ*A) = -2*m*g*A)
    (bulk : 2*m*E = -H*κ^2) :
    H*κ=m*g ∧ 2*H*E = -m*g^2 := by
  have h : A*(H*κ-m*g)=0 := by grind
  have z := (Rat.mul_eq_zero.mp h).resolve_left amp
  have root : H*κ=m*g := by grind
  have square := congrArg (fun w => w^2) root
  have scaled := congrArg (fun w => H*w) bulk
  have k : m*(2*H*E+m*g^2)=0 := by grind
  have e := (Rat.mul_eq_zero.mp k).resolve_left mass
  grind

/-!
## Worked example

Take H = 1, m = 2 and g = 1/2. The inverse decay length is one
and the energy is −1/4. The integral of `|ψ|²` on the whole line
is `A²/κ`. Thus A = 1 normalizes this example.

## Exercise 9 · Double the defect strength

At fixed H and m replace g by `2g`. Find the new localization
length and binding energy relative to the original ones.

**Hint.** The matching condition is linear in g. The bulk energy
is quadratic in the inverse length.

**Solution.** The new inverse length is twice the old one, so
the localization length is halved. The energy becomes four times
as negative, corresponding to four times the binding energy.
The wavefunction becomes more concentrated near the defect.
-/

theorem strongerDefect (H m g κ κ' E E' : Rat) (nz : H ≠ 0)
    (k : H*κ=m*g) (k' : H*κ'=m*(2*g))
    (e : 2*H*E = -m*g^2) (e' : 2*H*E' = -m*(2*g)^2) :
    κ'=2*κ ∧ E'=4*E := by
  have a : H*(κ'-2*κ)=0 := by grind
  have b : H*(E'-4*E)=0 := by grind
  have x := (Rat.mul_eq_zero.mp a).resolve_left nz
  have y := (Rat.mul_eq_zero.mp b).resolve_left nz
  grind

/-!
## Scope

The singular-potential matching rule and decay profile are justified
in prose. Lean checks the ensuing rational equations. A real defect
of finite range can support more than one bound state.
-/

end YearFour.Nanoelectronics.Course

namespace YearFour.Nanoelectronics.Workshop

/-!
# 09 · Workshop · From a periodic chain to a logic device

A band calculation tells us which energies are accessible, while
the device geometry can exclude particular wave vectors. At circuit
scale, the number of distinguishable inputs and outputs matters too.

## Worked example

Wrap a one-dimensional crystal of period a into a ring of six cells.
A Bloch phase of one third of a turn per cell accumulates two full
turns, so it is allowed. A quarter turn per cell accumulates one and
a half turns. That mode fails the periodic boundary condition.

## Exercise 10 · Open a gap in an alternating chain

A chain has two sites per cell with energies `e+δ` and `e−δ`.
Equal real nearest-neighbor hoppings t give an off-diagonal element
`t(1+exp(iθ))` and its conjugate. Derive an equation for the energy
offset `x=E−e` and find all offsets at the zone boundary `θ=π`.

**Hint.** In the determinant use `c=cos θ`, `s=sin θ` and
`c²+s²=1`.

**Solution.** The determinant is
`(δ−x)(−δ−x)−t²[(1+c)²+s²]`. The bracket reduces to `2(1+c)`.
Thus `x²=δ²+2t²(1+c)`. At the boundary `c=−1` the hopping terms
cancel and `(x−δ)(x+δ)=0`. The two offsets are ±δ, giving a gap
of twice the magnitude of the site contrast parameter δ.
-/

theorem alternatingChain (x d t c s : Rat) (unit : c^2+s^2=1)
    (det : (d-x)*(-d-x)-t^2*((1+c)^2+s^2)=0) :
    x^2=d^2+2*t^2*(1+c) ∧ (c= -1 → x=d ∨ x= -d) := by
  have h := congrArg (fun z => t^2*z) unit
  have e : x^2=d^2+2*t^2*(1+c) := by grind
  refine ⟨e, ?_⟩
  intro edge
  have z : (x-d)*(x+d)=0 := by grind
  have roots := Rat.mul_eq_zero.mp z
  grind

/-!
## Exercise 11 · Classify four nanotubes

Take a graphene band crossing whose Bloch phases along the two
primitive translations are `2/3` and `1/3` of a turn. Wrapping
`n` steps of the first and `m` of the second gives a metallic tube
when the accumulated phase is integral. Test `(0,6)`, `(N,N)`,
`(3,9)` and `(3,5)`, using positive N.

**Hint.** Compare `2n+m` with `3n`.

**Solution.** The phase closes when `2n+m` is divisible by three.
Subtracting `3n` gives the equivalent condition that `m−n` is
divisible by three. The four differences are 6, 0, 6 and 2. Only
the last tube misses the crossing and is semiconducting in this model.
The opposite valley changes the sign of the phase and gives the same
integrality test.
-/

def closes (n m : Int) : Prop := (2*n+m)%3=0

theorem tubeTest (n m k : Int) :
    (closes n m ↔ (m-n)%3=0) ∧ closes 0 6 ∧ closes k k ∧
    closes 3 9 ∧ ¬closes 3 5 := by
  unfold closes
  omega

/-!
## Exercise 12 · Use a majority cell and count lost inputs

A majority gate outputs one when at least two of its three bits are
one. Turn it into a two-input AND. Then release the fixed input and
feed three independent fair bits. How much logical information is
lost if only the majority result is retained?

**Hint.** Count the input triples giving each output separately.

**Solution.** Tie the third bit to zero. Both remaining bits must
be one to reach the threshold. With three free inputs the triples of
weight zero or one give output zero, four cases. The other four give
one. Each observed output leaves four equally likely possibilities,
so the lost information is `log₂ 4=2` bits. Lean checks the truth
table and counts the two groups.
-/

def vote (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

def decisions : List Bool :=
  [false,true].flatMap fun a =>
    [false,true].flatMap fun b =>
      [false,true].map fun c => vote a b c

theorem majorityCell :
    (∀ a b : Bool, vote a b false = (a && b)) ∧
    decisions.count true = 2^2 ∧ decisions.count false = 2^2 := by
  decide

/-!
## Scope

The chain uses orthogonal orbitals. The nanotube test neglects
curvature and interactions. Counting discarded bits does not specify
a switching protocol, its heat loss or its power consumption.
-/

end YearFour.Nanoelectronics.Workshop
