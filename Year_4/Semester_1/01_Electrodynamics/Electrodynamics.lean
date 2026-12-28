import Std

/-!
**Electrodynamics**

Follow charge from a tabletop measurement to radiation in the far field.

**Starting point.** A vector has components along three perpendicular axes. Its dot product with another vector is the sum of componentwise products. A positive flux points through the chosen normal.

**Route.** Charge balance and field direction. Then explore gauge choice, currents and radiation.
-/

namespace YearFour.Electrodynamics

/-!

# 01 · Where did the charge go?

A probe records a pulse entering a wire. At the other end a second probe
records a smaller pulse. Is the difference an error? Before blaming either
instrument, ask which part of the wire can store charge.

## The sign convention is part of the model

Imagine two small conducting regions, A and B, separated by one internal
surface. All arrows point to the right.

`outside ── L ──▶ [ A ] ── M ──▶ [ B ] ── R ──▶ outside`

Measure every charge in nanocoulombs. The signed quantities `L`, `M` and `R`
are **transfers over the same interval**, not instantaneous currents. When
current is constant, multiplying its value in milliamperes by the duration
in microseconds gives this number of nanocoulombs. A negative transfer
means that positive charge effectively moves against the arrow.

Assume no additional paths through the side walls. Conservation of charge
is a physical input. For a region that starts with charge `q`, receives `u`
and sends `v`, the input gives the following update rule.
-/

def after (q u v : Rat) : Rat := q + u - v

/-!
**Lemma.** If the left region finishes with charge `a'`, its internal
transfer is uniquely determined by the starting charge `a` and input `l`.
It equals `a + l - a'`.

**Proof.** From `a' = a + l - m`, add `m` to both sides, then subtract
`a'`. The resulting expression for `m` uses only the readings. This also
shows why recording the incoming pulse alone cannot determine the transfer.
-/

theorem infer_transfer (a next l m : Rat) (h : next = after a l m) :
    m = a + l - next := by
  unfold after at h
  grind

/-!
**Theorem.** The final charge in the union equals its initial charge plus
the external input minus the external output, for every internal transfer.

**Proof.** Write the two final charges as `a + l - m` and `b + m - r`.
A charge crossing the internal surface leaves A and enters B in the same
interval. Its two contributions therefore have opposite signs. Cancelling
them gives `(a + b) + l - r`. The internal surface disappears from the
balance even when the current changes direction.
-/

theorem join_regions (a b l m r : Rat) :
    after a l m + after b m r = after (a + b) l r := by
  unfold after
  grind

/-!
**Corollary.** Total charge stays constant exactly when both outside
transfers agree.

**Proof.** Apply the theorem. Subtract `a + b` from the proposed equality.
It reduces to `l - r = 0`, which is equivalent to `l = r`. Conversely,
substitution cancels the two transfers. This test does not require either
individual charge to remain constant.
-/

theorem unchanged_iff (a b l m r : Rat) :
    after a l m + after b m r = a + b ↔ l = r := by
  rw [join_regions]
  unfold after
  grind

/-!
## Example · A delayed pulse

Initially both regions are neutral. During one microsecond a current of
5 mA enters A, 2 mA crosses to B and 1 mA leaves. The transfers are
5, 2 and 1 nC, so A holds 3 nC and B holds 1 nC. The difference between
the two probe readings is precisely the 4 nC now stored.

## Exercise 1 · A reversed reading

A and B begin with 4 and −2 nC. The three transfers are 3, −1 and 2 nC.
Find both final charges and check the sum.

**Hint.** Negative outward transfer adds charge to A.

**Solution.** A gains `3 - (-1) = 4`, reaching 8 nC. B changes by
`-1 - 2 = -3`, reaching −5 nC. Their sum is 3 nC, also obtained by adding
the external gain of 1 nC to the initial total of 2 nC.
-/

theorem reversed_reading :
    after 4 3 (-1) = 8 ∧ after (-2) (-1) 2 = -5 ∧
    after 4 3 (-1) + after (-2) (-1) 2 = 3 := by
  unfold after
  grind

/-!
## Exercise 2 · Diagnose a synchronization error

The probes assign transfers `m` and `n` to the two sides of the same
internal surface. Find the spurious change in total charge relative to the
external balance. When can it vanish?

**Hint.** Leave both internal terms in the sum.

**Solution.** The observed sum is `a + l - m + b + n - r`. Subtracting
`a + b + l - r` leaves `n - m`. It vanishes precisely for matching
transfers. Agreement tests this particular accounting error. Equal offsets
on both probes would pass the test.
-/

theorem residual (a b l m n r : Rat) :
    after a l m + after b n r - after (a + b) l r = n - m ∧
    (after a l m + after b n r = after (a + b) l r ↔ n = m) := by
  unfold after
  grind

/-!
## Workshop · What can the probes actually distinguish?

Replace the internal transfer by `m + d` while keeping all external data.
A then loses an additional `d` and B gains exactly `d`. Every value of `d`
gives the same combined reading. A measurement of either final charge,
together with its initial reading and adjacent external transfer, removes
this ambiguity by the lemma.
-/

theorem hidden_redistribution (a b l m r d : Rat) :
    after a l (m+d) = after a l m - d ∧
    after b (m+d) r = after b m r + d := by
  unfold after
  grind

/-!
## Scope

The model uses rational signed quantities in common units. It treats a
finite time balance, with no claim about differentiability. Passing to
a pointwise continuity equation requires fields, flux integrals and a
limit argument. The finite cancellation proved here is the step that
survives when many adjacent regions are combined.
-/

end YearFour.Electrodynamics

namespace YearFour.Electrodynamics.Course

/-!
# 02 · Force, superposition and the field of two charges

Attach a test charge to a force probe. For a fixed source arrangement the
electrostatic field is the limiting force per unit test charge as that
charge tends to zero. Taking the limit keeps the probe from appreciably
rearranging the sources. The field points in the direction of the force
on a positive test charge. A negative one reverses the force.

In SI units the force is in newtons, charge in coulombs and electric
field in newtons per coulomb. In a vacuum we take Coulomb's law and
linear superposition as physical inputs. A source Q at distance r
contributes a field of signed strength `kQ/r²` along the outward radial
direction, with `k = 1/(4πε₀)`. Exclude the source point.

## Cancellation on a line

Put two positive sources A and B on a line. Between them their fields
oppose. At distances x and y from the left and right source respectively,
the field divided by k is `A/x² − B/y²`.

**Theorem.** The field vanishes exactly when `Ay² = Bx²`. In particular
the stronger charge must be farther from the null point.

**Proof.** Multiply by the common nonzero denominator `x²y²`. The
resulting numerator is `Ay² − Bx²`. The multiplication is reversible.
If `A > B > 0`, then `x²/y² = A/B > 1`, hence x exceeds y. We check
the equivalence in a form that also covers signed inputs, using two
field readings u and v expressed without division.
-/

theorem null_test (A B x y u v : Rat) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u*x^2 = A) (hv : v*y^2 = B) :
    u = v ↔ A*y^2 = B*x^2 := by
  constructor
  · intro h
    rw [← hu, ← hv, h]
    grind
  · intro h
    have hz : (u-v)*x^2*y^2 = 0 := by grind
    grind

/-!
**Example.** For equal charges separated by 6 cm the midpoint has
equal opposing contributions. The potential there is positive if its
zero is at infinity, since potentials add as scalars.

## Exercise 3 · Find the quiet point

Charges of 4 and 1 in common units are separated by 9 cm. Find the
unique null point on the segment.

**Hint.** Factor the difference of two squares before taking a root.

**Solution.** We need `x² = 4y²`. The factor `x + 2y` is positive,
so `x = 2y`. Combining this with `x+y = 9` gives x = 6 and y = 3 cm.
Substitution gives 4/36 = 1/9 in the common field scale.
-/

theorem locate_null (x y : Rat) (_hx : 0 < x) (hy : 0 < y)
    (dist : x+y=9) (h : x^2 = 4*y^2) : x=6 ∧ y=3 := by
  have p : (x-2*y)*(x+2*y) = 0 := by grind
  have hn : x+2*y ≠ 0 := by grind
  grind

/-!
## Scope

The algebra certifies a point-source model on a line. Outside the segment
both fields have the same sign for like charges.

# 03 · Flux, sources and the displacement current

The flux of a vector field through an oriented surface is the integral
of its normal component over area. Reversing the normal reverses the
sign. For a closed surface choose the outward normal. Gauss's law says
the electric flux is the enclosed charge divided by ε₀.

Consider a capacitor fed by a wire. A loop around the wire can be
spanned by a flat surface cutting the wire or a bulging surface passing
between the plates. The two surfaces share the same boundary. The second
has no conduction current through the gap in the ideal model.

**Theorem.** A correction by the rate of electric flux gives the same
total current on both surfaces if the charge change between them obeys
charge conservation and Gauss's law.

**Proof.** Orient both surfaces to induce the same loop direction.
Write `a,b` for integrated conduction transfers over one interval.
Take the charge gain in the intervening region to be `a-b`. The change
of outward electric flux is `g-f` in this orientation. Gauss's law
gives `a-b = ε₀(g-f)`. Moving the terms produces
`a + ε₀f = b + ε₀g`. Divide by the common duration to obtain the
statement for average currents.
-/

theorem surface_independence (a b e f g dq : Rat)
    (balance : dq = a-b) (gauss : dq = e*(g-f)) :
    a + e*f = b + e*g := by grind

/-!
**Example.** If 7 nC crosses the wire while the gap has zero
conduction, the electric flux through the gap must contribute 7 nC of
displacement transfer when the wire-side flux is steady.

## Exercise 4 · A leaky gap

The wire supplies 11 nC in an interval and the gap conducts 3 nC.
Assume steady wire-side flux. Find both the stored charge increase and
the displacement transfer.

**Hint.** Compare conduction transfers before adding the correction.

**Solution.** Charge storage accounts for the difference, 8 nC.
The missing term in the gap is also 8 nC. The total there is 11 nC.
-/

theorem leaky_gap (d q : Rat) (storage : q = 11-3)
    (gauss : d = q) : q=8 ∧ d=8 ∧ 3+d=11 := by grind

/-!
## Scope

This is an integrated compatibility argument. The laws relating
flux to charge and loop circulation to total current are physical inputs.

# 04 · Potentials and a gauge change on a grid

An electrostatic potential drop measures work done by the field per unit charge. A
time-dependent vector potential contributes an additional induced
field. Model one space-time cell with an oriented edge from left to right
and a time step from 0 to 1. Let L and R be the time integrals of scalar
potential at the endpoints. Let A₀ and A₁ be line integrals of vector
potential along the edge. The integrated electric signal is
`L − R − (A₁ − A₀)`. Every term has units of volt seconds.

**Theorem.** An arbitrary change of gauge at the four corners leaves
this signal unchanged.

**Proof.** Denote gauge values by l₀, r₀, l₁ and r₁. Subtract the time
difference of the gauge from each scalar integral. Add its spatial
difference to each vector integral. In the scalar contribution the
new terms are `−l₁+l₀+r₁−r₀`. In the vector contribution the same
terms occur with opposite signs. The sum is zero. This is the finite
counterpart of commuting mixed derivatives.
-/

def signal (l r a b : Rat) := l-r-(b-a)

theorem gauge_cell (l r a b l0 l1 r0 r1 : Rat) :
    signal (l-(l1-l0)) (r-(r1-r0)) (a+r0-l0) (b+r1-l1) =
    signal l r a b := by
  unfold signal
  grind

/-!
**Example.** Choosing the same gauge value at every corner makes every
gauge difference zero. A varying gauge gives a stronger test.

## Exercise 5 · Remove one potential

Choose a gauge setting both vector integrals to zero. Determine the
new scalar readings and show they recover the full signal.

**Hint.** Keep both left corner values zero.

**Solution.** Set the two right gauge values to −A₀ and −A₁. Each
new vector integral is zero. L is unchanged and R becomes R+A₁−A₀.
The new scalar difference therefore equals the original signal.
-/

theorem scalar_only (l r a b : Rat) :
    signal l (r+b-a) 0 0 = signal l r a b := by
  unfold signal
  grind

/-!
## Scope

This construction works on one edge. Setting the vector potential to
zero on every edge of a network may be impossible in the presence of
magnetic flux through its loops.

# 05 · Duality of Maxwell's equations

Use units with wave speed one and absorb the source constants into the
charge and current variables. To study a symmetry, allow two kinds of
sources. Gauss's equations have the form `div E = ρe` and
`div B = ρm`. The curl equations read
`curl B − ∂t E = je` and `−curl E − ∂t B = jm`. The divergence
measures local outward flux density and curl measures local circulation
density. Both operators and the time derivative are linear.

Let `c²+s²=1`. Rotate every electric and magnetic pair by the same
constant matrix, sending `(x,y)` to `(cx+sy,cy−sx)`. In particular,
the fields become `E′=cE+sB` and `B′=cB−sE`.

**Theorem.** This rotation preserves the form of all four equations.

**Proof.** Linearity immediately gives the two rotated divergences.
For the first curl equation expand `curl B′ − ∂t E′`. The coefficient
of c is the old electric current and that of s is the old magnetic
current. The second curl equation yields `c jm − s je`. Both match
the source transformation. The code checks this component by component,
with u and v standing for the old curls and p and q for time derivatives.
A second identity checks that the field norm is preserved.
-/

theorem rotate_curls (c s u v p q je jm : Rat)
    (he : v-p=je) (hm : -u-q=jm) :
    (c*v-s*u)-(c*p+s*q) = c*je+s*jm ∧
    -(c*u+s*v)-(c*q-s*p) = c*jm-s*je := by grind

theorem rotate_norm (c s x y : Rat) (unit : c^2+s^2=1) :
    (c*x+s*y)^2+(c*y-s*x)^2 = x^2+y^2 := by
  calc
    _ = (c^2+s^2)*(x^2+y^2) := by grind
    _ = _ := by rw [unit]; grind

/-!
**Example.** With c=0 and s=1 the new electric field is the old magnetic
field and the new magnetic field is minus the old electric field.

## Exercise 6 · Eliminate aligned sources

Suppose every pair of charge densities and every pair of current
components satisfies `c m = s e` for the same rotation, with c nonzero.
What equations remain?

**Hint.** Compute the second component first. Avoid dividing by e.

**Solution.** The entire magnetic source becomes `c m − s e = 0`.
Multiplying the new electric source by c gives
`c²e + cs m = (c²+s²)e = e`. Each electric source is therefore
rescaled by 1/c. Both magnetic source equations now have zero right
sides, while the electric equations retain the rescaled sources. One
constant rotation cannot eliminate arbitrary independent source ratios.
-/

theorem remove_magnetic (c s e m : Rat) (unit : c^2+s^2=1)
    (aligned : c*m=s*e) :
    c*m-s*e=0 ∧ c*(c*e+s*m)=e := by grind

/-!
## Scope

A fixed rotation commutes with differentiation. A space-dependent angle
would introduce extra derivative terms. Magnetic charges here are a
mathematical extension of the vacuum equations.

# 06 · Plane waves and energy flow

Use the same normalized units. A transverse plane wave moving along
positive z has electric and magnetic components of equal magnitude and
matching sign on the x and y axes. Reversing propagation reverses the
magnetic sign. These relations follow by substituting a profile of
`z−t` or `z+t` into the source-free curl equations and choosing zero
constant background field.

Let f and g denote the instantaneous amplitudes of the right-moving
and left-moving waves. Superposition gives `E=f+g` and `B=f−g`.
The energy density is `u=(E²+B²)/2` and longitudinal energy flux is
`S=EB` in these units.

**Theorem.** Energy adds and flux subtracts. In particular a standing
pattern can store energy at a point without a net local flux there.

**Proof.** The cross terms in the two squared fields have opposite
sign. Adding leaves twice the sum of the squared amplitudes. In the
product, the mixed terms cancel, leaving the difference of the squares.
-/

theorem counterpropagating (f g : Rat) :
    (f+g)^2+(f-g)^2 = 2*(f^2+g^2) ∧ (f+g)*(f-g)=f^2-g^2 := by grind

/-!
**Example.** Equal amplitudes 3 and 3 give E=6, B=0, u=18 and S=0.

## Exercise 7 · Infer the weaker beam

Two probes at one event read E=8 and B=2. Resolve the amplitudes and
compute both energy density and signed flux.

**Hint.** Add the fields to isolate the forward component.

**Solution.** The sum gives 2f=10 and the difference gives 2g=6.
The energy density is 25+9=34 and the flux is 25−9=16 toward positive z.
-/

theorem resolve_beams (f g : Rat) (he : f+g=8) (hb : f-g=2) :
    f=5 ∧ g=3 ∧ f^2+g^2=34 ∧ f^2-g^2=16 := by grind

/-!
## Scope

The derivation describes real instantaneous fields in vacuum with
a single polarization. Time averages of complex amplitudes use a
different normalization.

# 07 · A moving charge and the work of the magnetic field

The Lorentz force on charge q moving with velocity v is
`q(E + v × B)`. The cross product has components obtained by cyclically
permuting the indices in `v₂B₃ − v₃B₂`. Power is force dotted with
velocity, the sum of the products of corresponding components.

**Theorem.** The magnetic term contributes no power in the chosen
inertial frame.

**Proof.** Multiplication by the three velocity components produces six
triple products. Each appears once with each sign because the cross
product reverses sign when two arguments are exchanged. The remaining
power is the charge times the scalar product of velocity and electric
field. A perpendicular magnetic force can change direction while leaving
kinetic energy fixed.
-/

theorem magnetic_power (x y z a b c q : Rat) :
    q*(x*(y*c-z*b)+y*(z*a-x*c)+z*(x*b-y*a))=0 := by grind

/-!
**Example.** For velocity (2,0,0) m/s and magnetic field (0,0,3) T, the
magnetic force per unit charge is (0,−6,0) N/C. It has no x component.

## Exercise 8 · Check a time integrator

A magnetic update obeys `x′−x = h(y′+y)` and `y′−y = −h(x′+x)`.
Prove that the squared speed is unchanged. Compare a step of explicit
Euler, which instead adds `2hy` and `−2hx` to the old components.

**Hint.** Use the difference of squares on each component.

**Solution.** Multiply each update by the sum of its old and new
component. The right sides cancel exactly. Explicit Euler leaves two
extra positive squares, giving a factor `1+4h²`. Unless the velocity or
step vanishes, the explicit scheme introduces artificial energy.
-/

theorem magnetic_steps (x y u v h : Rat)
    (hx : u-x=h*(v+y)) (hy : v-y= -h*(u+x)) :
    u^2+v^2=x^2+y^2 ∧
    (x+2*h*y)^2+(y-2*h*x)^2=(1+4*h^2)*(x^2+y^2) := by
  have eq : (u-x)*(u+x)+(v-y)*(v+y)=0 := by rw [hx,hy]; grind
  grind

/-!
## Scope

This is a check on a constant-field update in two dimensions. It says
nothing about phase accuracy over many steps.

# 08 · Radiation from a short dipole

For a source much smaller than a wavelength, take the far-zone electric
dipole model. The electric amplitude is proportional to the component
of the dipole acceleration perpendicular to the viewing direction and
inversely proportional to distance. This model concerns the radiation
field outside the source. Near-field terms are omitted.

Let n be a unit direction and p a unit vector along the oscillation.
The transverse vector is `p−(p·n)n`. Its squared norm governs the
angular power pattern.

**Theorem.** Relative power is `1−(p·n)²`. Doubling distance reduces
the intensity by four but leaves the power in a fixed solid angle
unchanged.

**Proof.** Put d=p·n. Expanding the squared norm gives
`p·p−2d(p·n)+d²(n·n)=1−d²`. The amplitude law yields an inverse
square for intensity. The area intercepted by a fixed angular patch
is proportional to the square of distance, so the two powers cancel.
-/

theorem transverse_energy (d pp pn nn : Rat)
    (hp : pp=1) (hn : nn=1) (hd : pn=d) :
    pp-2*d*pn+d^2*nn=1-d^2 := by grind

theorem same_patch (r i j : Rat) (spread : 4*j=i) :
    (2*r)^2*j = r^2*i := by grind

/-!
**Example.** Along the axis d=1, so the radiated power vanishes. In
the equatorial plane d=0 and the relative power is one.

## Exercise 9 · Two viewing directions

A detector is moved from the equator to a direction with cosine 3/5.
At the same radius, what fraction of the initial intensity remains?
Does viewing from the opposite side change the answer?

**Hint.** The projection enters quadratically.

**Solution.** Subtract 9/25 from one to obtain 16/25. Reversing
the direction changes the sign of the cosine, preserving its square.
-/

theorem dipole_view :
    1-(3/5 : Rat)^2=16/25 ∧ 1-(-3/5 : Rat)^2=16/25 := by decide +kernel

/-!
## Scope

The formal checks use rational inputs to the projection and scaling
laws. They do not derive the retarded solution of the wave equation.
-/

end YearFour.Electrodynamics.Course

namespace YearFour.Electrodynamics.Workshop

/-!
# 09 · Workshop · Which momentum does the field change?

The energy of a charged particle depends on position through the potentials. Distinguishing mechanical from canonical momentum makes the Hamilton equations particularly useful. Set `c = 1` and take the metric signs to be `(+ , − , − , −)`. In repeated four-indices sum over time and the three spatial components. The metric lowers an index by changing the signs of the spatial components. Write `u` for four-velocity, `m > 0` for rest mass, q for charge and A for the four-potential.

## Worked example

Let spatial canonical momentum be `P = (5,2,0)` and let `qA = (2,−2,0)` in spatial vector notation. The mechanical momentum `P−qA` is `(3,4,0)` with magnitude 5. A mass of 12 then gives kinetic plus rest energy 13 by the relativistic energy relation. A scalar term `qφ = 2` makes the Hamiltonian 15. The canonical momentum alone gives the wrong square root.

## Exercise 10 · Perform the Legendre transform

Use proper time as parameter and take `L = m uᵅuₐ/2 + q uᵅAₐ`. Find the conjugate momentum and Hamiltonian. Explain why one must eliminate velocity before differentiating the Hamiltonian in phase space.

**Hint.** Differentiate the quadratic form before imposing the four-velocity normalization.

**Solution.** The metric is symmetric. Differentiating the quadratic term produces two equal contributions, giving `pₐ = m uₐ + q Aₐ`. In `pₐuᵅ−L` the linear term cancels. Substitute `m uₐ = pₐ−qAₐ` into what remains. The answer is `H = (p−qA)ᵅ(p−qA)ₐ/(2m)`. Inserting the normalization beforehand would replace H by a constant on the physical trajectory, losing its derivatives with respect to independent phase coordinates. The identity below applies to each diagonal term before multiplication by the metric sign.
-/

theorem legendre (m q a u p : Rat) (canonical : p=m*u+q*a) :
    2*m*(p*u-(m*u^2/2 + q*a*u)) = (p-q*a)^2 := by grind

/-!
## Exercise 11 · Recover the time equation

Show that the time component of Hamilton’s equation agrees with the change of the ordinary particle Hamiltonian `H₃ = qφ + √(m²+|P−qA|²)`. Allow both potentials to vary with time.

**Hint.** In four-dimensional Hamilton’s equations, hold all canonical momenta fixed in the coordinate derivative.

**Solution.** The first equation gives `dxᵅ/dτ = (p−qA)ᵅ/m = uᵅ`. The second gives `dp₀/dτ = q uᵅ ∂₀Aₐ`. Divide by `u⁰ = dt/dτ`. Lower spatial indices carry minus signs, so `dp₀/dt = q(∂ₜφ − v·∂ₜA)`. Along the ordinary Hamiltonian trajectory the position and momentum terms in its total derivative cancel by the two Hamilton equations. Its explicit time derivative is exactly this expression since `v = (P−qA)/√(m²+|P−qA|²)`. Finally `p₀ = m u⁰ + qφ = H₃` on the positive energy branch.
-/

theorem timeComponent (q t vx vy vz f a b c : Rat) :
    q*(t*f-(t*vx)*a-(t*vy)*b-(t*vz)*c) =
    t*(q*(f-(vx*a+vy*b+vz*c))) := by grind
theorem hamiltonCancellation (hp hx ht : Rat) :
    hx*hp+hp*(-hx)+ht = ht := by grind

/-!
## Exercise 12 · Derive the spatial force

In three-dimensional notation derive the x component of the equation for mechanical momentum `K = P−qA`. Why is a partial time derivative insufficient?

**Hint.** The particle samples A along its path, so its derivative also contains three spatial terms.

**Solution.** At fixed P, differentiating the square root yields `P′ₓ = q(−∂ₓφ + Σ vⱼ ∂ₓAⱼ)`. Subtract `q(∂ₜAₓ + Σ vⱼ ∂ⱼAₓ)`. The x terms cancel, leaving the electric term and `q[vᵧ(∂ₓAᵧ−∂ᵧAₓ) − v_z(∂_z Aₓ−∂ₓA_z)]`. The two differences are the z and y components of the curl. Hence `K′ₓ = q(Eₓ + vᵧB_z − v_z Bᵧ)`. The convective contribution supplies half of each curl difference.
-/

theorem forceX (q f t x y z xx xy xz yx zx : Rat) :
    q*(-f+x*xx+y*xy+z*xz)-q*(t+x*xx+y*yx+z*zx) =
    q*(-f-t+y*(xy-yx)-z*(zx-xz)) := by grind

/-!
## Exercise 13 · Test a change of gauge

In a new gauge, let the vector potential increase by the spatial gradient g of a function and let the scalar potential decrease by its time derivative h. How should the spatial canonical momentum transform? What happens to the Hamiltonian?

**Hint.** The same particle at the same event has the same mechanical momentum.

**Solution.** Add qg to P. Subtraction of the new qA then gives precisely the old K. The square root stays fixed, so `H₃` shifts by `−qh`. This is why the canonical energy by itself need not be independent of gauge. The proof uses a single arbitrary spatial component and denotes the unchanged square root by e.
-/

theorem gauge (p q g a f h e : Rat) :
    p+q*g-q*(a+g) = p-q*a ∧ q*(f-h)+e = (q*f+e)-q*h := by grind

/-!
## Scope

The derivation uses differentiable classical fields, a massive particle and the positive energy branch. The displayed Lean proofs check the component algebra after differentiation, including cancellation, index signs and the change of gauge.
-/

end YearFour.Electrodynamics.Workshop
