import Std

/-!
**Spacetime and Gravitation**

Connect measurements by local observers to geometry and cosmology.

**Starting point.** An event has time and space coordinates. A tangent vector describes a direction at an event. A metric pairs two tangent vectors to produce a scalar. Its signs distinguish timelike and spacelike directions.

**Route.** Frames and invariants. Then explore geometry and gravitational models.
-/

namespace YearFour.Relativity

/-!
# 01 · What two local observers agree on

At a spacetime event two freely falling observers can assign
different time and space components to the same tangent vector.
A local measurement of its squared length must be independent of
which observer supplies the coordinates. How does the change of
frame accomplish this?

## One spatial direction

Use units with light speed `c = 1` and the sign convention `(+ , −)`.
Take orthonormal frames at one event and suppress two transverse
directions. Write `t` and `x` for the remaining components.
The metric assigns the squared interval `t² − x²`. A positive
value is timelike, zero for a nonzero vector is null, and a
negative value is spacelike.

Represent a boost by rational parameters `a,b` with `a² − b² = 1`.
For a future-directed frame take `a > 0`. Its relative velocity is
`b/a`. The new components are `T = a t − b x` and `X = a x − b t`.
-/

def interval (t x : Rat) := t^2 - x^2
def newTime (a b t x : Rat) := a*t - b*x
def newSpace (a b t x : Rat) := a*x - b*t

/-!
**Metric lemma.** Even before imposing the boost condition, the
transformed interval factors as `(a²−b²)(t²−x²)`.

**Proof.** Expand both squares. The time square contributes
`a²t² − 2abtx + b²x²` and the space square contributes
`a²x² − 2abtx + b²t²`. Subtracting cancels the mixed terms and
leaves the stated product.
-/

theorem factorInterval (a b t x : Rat) :
    interval (newTime a b t x) (newSpace a b t x) =
    (a^2 - b^2) * interval t x := by
  unfold interval newTime newSpace
  grind

/-!
**Invariance theorem.** Every boost preserves the interval and hence
its sign.

**Proof.** The boost condition sets the first factor of the lemma
to one. Neither the value nor the causal classification changes.
The argument also applies to null vectors without dividing by
their interval.
-/

theorem invariant (a b t x : Rat) (h : a^2 - b^2 = 1) :
    interval (newTime a b t x) (newSpace a b t x) = interval t x := by
  rw [factorInterval, h]
  grind

/-!
## Reversing the change of frame

**Inverse theorem.** Keeping `a` and replacing `b` by `−b`
recovers both original components.

**Proof.** The second time transformation gives
`a(at−bx) + b(ax−bt) = (a²−b²)t`. The spatial transformation
gives `a(ax−bt) + b(at−bx) = (a²−b²)x`. Each prefactor equals
one. This also shows that a nonzero null vector stays nonzero.
-/

theorem inverseBoost (a b t x : Rat) (h : a^2 - b^2 = 1) :
    newTime a (-b) (newTime a b t x) (newSpace a b t x) = t ∧
    newSpace a (-b) (newTime a b t x) (newSpace a b t x) = x := by
  unfold newTime newSpace
  grind

/-!
## Example — a clock at rest

Set `a = 5/4` and `b = 3/4`. The relative speed is `3/5` and
`(25−9)/16 = 1`. A clock tangent scaled to `(4,0)` acquires
components `(5,−3)`. The new coordinate time is larger, but the
squared proper time is still `25 − 9 = 16`.
-/

theorem movingClock :
    (5/4 : Rat)^2 - (3/4 : Rat)^2 = 1 ∧
    newTime (5/4) (3/4) 4 0 = 5 ∧ newSpace (5/4) (3/4) 4 0 = -3 ∧
    interval 5 (-3) = interval 4 0 := by
  unfold newTime newSpace interval
  grind

/-!
## Exercise 1 — Follow two light rays

For right- and left-moving null vectors, find how the time
component scales. Prove the two factors are reciprocal.

**Hint.** Substitute `x = t` and `x = −t` separately.

**Solution.** Right-moving light gives `T = (a−b)t` and `X = T`.
Left-moving light gives `T = (a+b)t` and `X = −T`. The product
of the two scale factors is `a² − b² = 1`. Neither factor can
vanish, so each is the reciprocal of the other.
-/

theorem nullScales (a b t : Rat) (h : a^2 - b^2 = 1) :
    newTime a b t t = (a-b)*t ∧ newSpace a b t t = (a-b)*t ∧
    newTime a b t (-t) = (a+b)*t ∧ newSpace a b t (-t) = -((a+b)*t) ∧
    (a-b)*(a+b) = 1 := by
  unfold newTime newSpace
  grind

/-!
## Exercise 2 — Compose two local boosts

First use parameters `(a,b)` and then `(d,e)` in the same spatial
direction. Find the combined parameters and check their normalization.

**Hint.** Collect the coefficients of `t` and `x` in the twice
transformed time component.

**Solution.** Expanding gives `(da+eb)t − (db+ea)x`. The spatial
component has the exchanged form `(da+eb)x − (db+ea)t`.
For `A = da+eb` and `B = db+ea` the cross terms in `A²−B²`
cancel, leaving `(d²−e²)(a²−b²) = 1`. The composition is again
a metric-preserving change of frame.
-/

theorem boostComposition (a b d e t x : Rat)
    (h : a^2 - b^2 = 1) (k : d^2 - e^2 = 1) :
    newTime d e (newTime a b t x) (newSpace a b t x) =
      newTime (d*a+e*b) (d*b+e*a) t x ∧
    newSpace d e (newTime a b t x) (newSpace a b t x) =
      newSpace (d*a+e*b) (d*b+e*a) t x ∧
    (d*a+e*b)^2 - (d*b+e*a)^2 = 1 := by
  unfold newTime newSpace
  grind

/-!
## Scope

The proof is pointwise in a tangent space. A curved spacetime
admits local orthonormal frames, but comparing vectors based at
different events requires a prescription for transport. No global
inertial coordinates or field equations are assumed here.
-/

end YearFour.Relativity

namespace YearFour.Relativity.Course

/-!
# 02 · Vectors move forward and covectors pull back

## A map that forgets one direction

At a point, a tangent vector describes motion and a covector
returns a scalar when applied to a vector. If a smooth map sends
a plane to a line by `F(x,y)=ax+by`, its derivative sends a
tangent vector `(u,v)` to `au+bv`. A covector on the line is
multiplication by a number `p`.

**Pullback theorem.** Acting with `p` after the derivative has
the same effect as acting on the original vector with the plane
covector `(pa,pb)`. This plane covector is uniquely determined.

**Proof.** Distribution gives `p(au+bv) = (pa)u + (pb)v`.
If another pair `r,s` agrees on every vector, testing `(1,0)`
forces `r = pa` and testing `(0,1)` forces `s = pb`. Thus no
inverse map is needed to transport the covector backwards.
-/

theorem pullbackUnique (a b p r s : Rat) :
    (∀ u v : Rat, r*u+s*v = p*(a*u+b*v)) ↔ r=p*a ∧ s=p*b := by
  constructor
  · intro h
    have hu := h 1 0
    have hv := h 0 1
    grind
  · rintro ⟨hr, hs⟩ u v
    rw [hr, hs]
    grind

/-!
## Worked example

For `F(x,y)=2x−y` and `p=3` the pullback is `(6,−3)`.
The vector `(4,1)` maps to seven. Acting on seven gives 21,
just as the pulled-back covector gives `24−3 = 21`.

## Exercise 3 · Try the same operation on vectors

Can a vector on the line uniquely recover the plane vector that
produced it under `F(x,y)=2x−y`?

**Hint.** Find a nonzero vector that maps to zero.

**Solution.** The vector `(1,2)` maps to zero. Adding it to
`(u,v)` changes the first coordinate but leaves `2u−v` fixed.
Thus two distinct initial vectors give the same result. A rule
choosing one preimage needs additional information.
-/

theorem lostDirection (u v : Rat) :
    2*(u+1)-(v+2) = 2*u-v ∧ u+1 ≠ u := by
  grind

/-!
## Scope

The proof treats one linear derivative at a point. An invertible
derivative can transport vectors in both directions. A general
smooth map need not have one.

# 03 · Coordinate acceleration and the connection

## A geodesic in an unusual coordinate

Consider a flat line with distance element `ds² = dx²` on the
patch `x>0`. A free trajectory has constant velocity in the
Cartesian coordinate `x`. Switch to `y=x²`. The metric component
becomes `g = 1/(4y)` because `dy=2x dx`. In one dimension the
Levi-Civita coefficient is `Γ = (dg/dy)/(2g) = −1/(2y)`.

Write `u=dx/dτ` and `a=d²x/dτ²` for an affine parameter `τ`.
Differentiating twice gives `y' = 2xu` and
`y'' = 2u² + 2xa`.

**Connection theorem.** The combination `y'' + Γ(y')²` equals
`2xa`, the transformation law for a vector component.

**Proof.** Substitution gives `2u²+2xa+4Γx²u²`. The connection
satisfies `2x²Γ = −1`, so its contribution cancels `2u²`.
The surviving term is proportional to the original acceleration.
-/

theorem correctedAcceleration (x u a G : Rat) (h : 2*x^2*G = -1) :
    (2*u^2 + 2*x*a) + G*(2*x*u)^2 = 2*x*a := by
  grind

/-!
## Worked example

At `x=2`, `u=3` and `a=0` the new velocity is twelve and the
ordinary second derivative is eighteen. The connection is
`−1/8`, contributing `−144/8 = −18`. A free trajectory still
has zero covariant acceleration.

## Exercise 4 · Infer the connection from free motion

At a fixed positive `x` suppose a candidate coefficient `K`
cancels the coordinate acceleration for unit Cartesian speed.
Does it necessarily work at every speed?

**Hint.** Multiply the equation for unit speed by `u²`.

**Solution.** The unit-speed condition is `2+4Kx² = 0`.
After multiplication we have `2u²+4Kx²u²=0`, precisely the
free-motion equation at speed `u`. The coordinate singularity at
zero is outside the patch.
-/

theorem universalSpeed (x u K : Rat) (h : 2+K*(2*x)^2 = 0) :
    2*u^2+K*(2*x*u)^2 = 0 := by
  grind

/-!
## Scope

The coordinate transformation and differentiations provide the
input formulas. The polynomial proof explains the cancellation.
A nonzero connection coefficient here occurs even in flat space.

# 04 · Reversing the trace in Einstein's equation

## Separating the scalar curvature

In four spacetime dimensions use the field equation
`Rᵢⱼ − gᵢⱼ R/2 + Λgᵢⱼ = κTᵢⱼ`. The Ricci tensor is `Rᵢⱼ`,
its trace is `R`, and the source tensor has trace `T`. The metric
contracted with its inverse has trace four. Contracting the field
equation therefore gives `R − 2R + 4Λ = κT`.

**Trace theorem.** The scalar curvature is `4Λ−κT`. Each component
of the Ricci tensor can consequently be written as
`Rᵢⱼ = κ(Tᵢⱼ−gᵢⱼ T/2) + Λgᵢⱼ`.

**Proof.** The contracted equation is linear with coefficient
minus one on `R`. Solve it, move the two metric terms to the
right of the original equation, and insert the scalar result.
The two terms proportional to `Λ` combine as `2Λgᵢⱼ−Λgᵢⱼ`.
Lean uses `r,g,t` for one component of each tensor.
-/

theorem traceReversal (R T r g t k L : Rat)
    (ht : R-2*R+4*L = k*T)
    (hc : r-g*R/2+L*g = k*t) :
    R = 4*L-k*T ∧ r = k*(t-g*T/2)+L*g := by
  grind

/-!
## Worked example

In a region with zero source and `Λ=3` in chosen units, the trace
gives `R=12`. The component law becomes `r=3g`. Substitution
into the original left side gives `3g−6g+3g=0`.

## Exercise 5 · Can zero scalar curvature hide a source?

Take `Λ=0` and a source with zero trace. Determine the Ricci
component for `κ=2` and a source component equal to three.

**Hint.** Set the trace to zero without setting every component
to zero.

**Solution.** Contraction forces `R=0`. The component equation
then gives `r=2·3=6` for any value of the metric component.
A vanishing scalar trace therefore does not force every Ricci
component to vanish.
-/

theorem tracelessExample (R r g : Rat)
    (ht : R-2*R = 0) (hc : r-g*R/2 = 2*3) :
    R = 0 ∧ r = 6 := by
  grind

/-!
## Scope

The contraction assumes four dimensions and the stated sign
convention. The proof solves the resulting algebraic equations.
It neither constructs a metric nor solves differential field equations.

# 05 · Reading the two polarizations of a weak wave

## A transverse strain matrix

At a fixed event in the weak-field approximation, let a gravitational
wave propagate perpendicular to the plane of interest. The transverse
trace-free spatial perturbation has rows `(p,c)` and `(c,−p)`.
The diagonal coefficient `p` describes plus polarization and `c`
the cross polarization. For a unit direction `(x,y)` the first-order
fractional length change is half the contraction
`D(x,y) = p(x²−y²) + 2cxy`.

**Orthogonal response theorem.** The response along `(−y,x)`
is the negative of the response along `(x,y)`.

**Proof.** A quarter turn exchanges the squares and changes the
sign of the product. Both terms in `D` thus reverse sign. The
sum vanishes, which expresses the trace-free property. The
difference of the two fractional changes equals `D`.
-/

def strain (p c x y : Rat) := p*(x^2-y^2)+2*c*x*y

theorem orthogonalResponse (p c x y : Rat) :
    strain p c (-y) x = -(strain p c x y) ∧
    strain p c x y / 2 - strain p c (-y) x / 2 = strain p c x y := by
  unfold strain
  grind

/-!
## Worked example

With a horizontal first arm the differential response is `p`. For a diagonal
direction with `x²=y²=xy=1/2`, the diagonal terms cancel and
the differential response is `c`. The individual first-arm strains
are `p/2` and `c/2` respectively. Two distinct directions can therefore
distinguish components invisible along a single axis.

## Exercise 6 · Calibrate a rational direction

A second measurement uses the unit vector `(3/5,4/5)`. Recover
`c` from this reading `D` and the known horizontal reading `p`.

**Hint.** Evaluate the two coefficients in the strain separately.

**Solution.** The difference of squares is `−7/25` and twice
the product is `24/25`. Thus `25D = −7p+24c`. Rearrangement
gives `c = (25D+7p)/24`.
-/

theorem recoverCross (p c : Rat) :
    (25 * strain p c (3/5) (4/5) + 7*p)/24 = c := by
  unfold strain
  grind

/-!
## Scope

The response law is linear in the perturbation and assumes the
transverse trace-free description. The proof concerns a local
directional contraction, with propagation and higher orders omitted.

# 06 · Comparing static clocks at different radii

## A frequency ratio without square roots

Use geometrized units `G=c=1` outside a spherical mass `M`.
For a static observer at radius `r>2M` the squared ratio of
proper time to Schwarzschild coordinate time is
`A(r) = 1−2M/r`. A stationary train of wave crests has the
same coordinate separation at every radius. Its locally measured
frequency is inversely proportional to the proper period.

Denote the positive clock factors at three radii by `a,b,c`.
If `x` is the squared frequency ratio of receiver two to emitter
one, then `bx=a`. Define `y` for three relative to two, so `cy=b`.

**Composition theorem.** The squared ratio from one directly to
three satisfies `c(xy)=a`.

**Proof.** Group the product as `(cy)x`. The second comparison
turns this into `bx` and the first turns it into `a`. The
intermediate clock cancels, as it must for stationary observers.
-/

theorem compareThreeClocks (a b c x y : Rat) (hx : b*x=a) (hy : c*y=b) :
    c*(x*y) = a := by
  calc
    c*(x*y) = c*y*x := by grind
    _ = a := by rw [hy, hx]

/-!
## Worked example

Take factors `1/4,1/2,3/4`. The successive squared ratios are
`1/2` and `2/3`. Their product is `1/3`, the direct ratio of
the first factor to the third. The actual frequency ratio is
the positive square root.

## Exercise 7 · Reverse the comparison

If the observers exchange roles, show that the product of their
squared frequency ratios is one.

**Hint.** Multiply the first comparison equation by the reverse
ratio and use the second comparison to cancel the intermediate
quantity.

**Solution.** With `bx=a` and `ay=b` one gets `bxy=ay=b`.
For `b ≠ 0` cancellation yields `xy=1`. Identical clock factors
therefore produce no shift, and reversing a redshift gives the
reciprocal frequency ratio.
-/

theorem reciprocalClocks (a b x y : Rat) (hx : b*x=a) (hy : a*y=b)
    (hb : b ≠ 0) : x*y = 1 := by
  have hp := compareThreeClocks a b a x y hx hy
  have hq := compareThreeClocks b a b y x hy hx
  grind

/-!
## Scope

The stationary metric and the clock law are inputs. Static
observers are assumed to remain outside the horizon. Relative
motion would add another contribution to the measured frequency.

# 07 · Expansion and the dilution of radiation

## A comoving cell

In a homogeneous expanding universe, suppose the linear scale of a
comoving cell grows by a positive factor `a`. Its physical volume
grows by `a³`. If particle number in the cell is conserved, the
new number density `n'` satisfies `a³n' = n`. Cold matter carries
approximately fixed rest energy per particle. For freely propagating
photons the wavelength grows with the scale, so each photon
energy instead obeys `aE' = E`.

**Dilution theorem.** The radiation energy density obeys
`a⁴ n'E' = nE`. For a fixed energy `m` per particle the matter
energy density obeys `a³ n'm = nm`.

**Proof.** Multiply the number conservation law by the photon
energy law. The powers of `a` add to four. For cold matter,
multiply only by the unchanged particle energy. The extra factor
for radiation records the redshift of individual photons.
-/

theorem energyDilution (a n n' E E' m : Rat)
    (hn : a^3*n' = n) (he : a*E' = E) :
    a^4*(n'*E') = n*E ∧ a^3*(n'*m) = n*m := by
  rw [← hn, ← he]
  grind

/-!
## Worked example

Doubling the scale changes a comoving volume by a factor eight.
Matter density falls to one eighth, while radiation density falls
to one sixteenth. The radiation-to-matter ratio is halved.

## Exercise 8 · Compare successive epochs

Suppose the scale doubles and then triples. What is the final
fraction of the initial radiation energy density?

**Hint.** Apply the fourth-power law to each change.

**Solution.** If the successive densities are `r,s,t`, then
`16s=r` and `81t=s`. Hence `1296t=r`. The fraction is `1/1296`,
which agrees with applying the total expansion factor six once.
-/

theorem radiationEpochs (r s t : Rat) (h₁ : 16*s = r) (h₂ : 81*t = s) :
    6^4*t = r ∧ t = r/1296 := by
  grind

/-!
## Scope

This argument assumes a conserved population, free photon
propagation and negligible pressure for cold matter. It compares
densities between epochs without predicting the time dependence
of the cosmological scale factor.
-/

/-!
# 08 · Why a potential satisfies the homogeneous field equations

## Antisymmetry and mixed derivatives

In a coordinate patch take a twice continuously differentiable
electromagnetic potential `Aᵢ` and define its field by
`Fᵢⱼ = ∂ᵢAⱼ − ∂ⱼAᵢ`. Interchanging the two labels reverses
the sign. In four dimensions the independent pairs are
`01,02,03,12,13,23`. These six components encode the electric
and magnetic fields.

**Cyclic identity.** For any three indices `i,j,k` the sum
`∂ᵢFⱼₖ + ∂ⱼFₖᵢ + ∂ₖFᵢⱼ` vanishes.

**Proof.** Write `D(i,j,k)=∂ᵢ∂ⱼAₖ`. The first contribution is
`D(i,j,k)−D(i,k,j)`. Form the other two by cycling the three
indices. Every positive term has a negative partner with the
first two indices reversed. Equality of mixed derivatives cancels
all three pairs. The proof below treats `D` as a table obeying
that symmetry, so it even covers repeated indices.
-/

def fieldDerivative (D : Nat → Nat → Nat → Rat) (i j k : Nat) :=
  D i j k - D i k j

theorem cyclicField (D : Nat → Nat → Nat → Rat)
    (h : ∀ i j k, D i j k = D j i k) (i j k : Nat) :
    fieldDerivative D i j k + fieldDerivative D j k i +
    fieldDerivative D k i j = 0 := by
  unfold fieldDerivative
  have h₁ := h i j k
  have h₂ := h j k i
  have h₃ := h k i j
  grind

/-!
## Worked example

Use coordinates `(t,x,y,z)`, set `A_y=tx` and take the other
components zero. Then `F_xy=t`, `F_yt=−x` and `F_tx=0`.
The cyclic derivative for `t,x,y` is `1−1+0=0`. The cancellation
requires both a temporal and a spatial derivative.

## Exercise 9 · Change the potential

Replace `Aᵢ` by `Aᵢ+∂ᵢχ` for a twice continuously differentiable
scalar. Prove that the field component itself is unchanged.

**Hint.** Isolate the Hessian of `χ`.

**Solution.** The additional terms are
`∂ᵢ∂ⱼχ−∂ⱼ∂ᵢχ`, a difference of equal mixed derivatives.
Writing the matrix of potential derivatives as `G` and the
Hessian as `H` gives the exact cancellation below.
-/

theorem unchangedField (G H : Nat → Nat → Rat)
    (h : ∀ i j, H i j = H j i) (i j : Nat) :
    (G i j + H i j) - (G j i + H j i) = G i j - G j i := by
  rw [h i j]
  grind

/-!
## Scope

The symmetry of the derivative tables is the analytic input.
This local argument establishes the homogeneous identity from a
potential. It does not assert that a global potential exists on
every spacetime topology.

# 09 · The tilt of a rotating light cone

## Angular motion at one event

In a stationary axisymmetric geometry, hold radius and polar
angle instantaneously fixed. Use signature `(− , + , + , +)`
and assume `dt ≠ 0`. Divide the metric line element by `dt²`.
For angular velocity `w=dφ/dt` the result is
`C(w) = A + 2Bw + Dw²` with `A=g_tt`, `B=g_tφ` and `D=g_φφ>0`.
Null directions satisfy `C(w)=0` and timelike directions have
`C(w)<0`.

**Cone theorem.** Every null direction satisfies
`(Dw+B)² = B²−AD`. If `u,v` are distinct null rates, their sum
and product obey `D(u+v)=−2B` and `Duv=A`.

**Proof.** Multiply the null equation by `D` and complete the
square. For the second claim subtract the two null equations,
obtaining `(u−v)(2B+D(u+v))=0`. The first factor is nonzero,
so the sum relation follows. Substituting it in the original
null equation then leaves `A−Duv=0`.
-/

def angularCone (A B D w : Rat) := A+2*B*w+D*w^2

theorem coneRoots (A B D u v : Rat) (hu : angularCone A B D u = 0)
    (hv : angularCone A B D v = 0) (hne : u ≠ v) :
    (D*u+B)^2 = B^2-A*D ∧ D*(u+v) = -2*B ∧ D*u*v = A := by
  unfold angularCone at hu hv
  have h : (u-v)*(2*B+D*(u+v)) = 0 := by grind
  have hs : 2*B+D*(u+v) = 0 := by grind
  grind

/-!
## Worked example

With `A=3, B=−2, D=1` the polynomial factors as
`(w−1)(w−3)`. Both null directions have positive angular rate.
The timelike range between them is also positive. In this
coordinate system a stationary angular position is unavailable
to a timelike observer with the specified tangent.

## Exercise 10 · Find the stationary limit

At a point where `A=0`, identify the two null rates without
using a square root. For `B=−3,D=2` evaluate them explicitly.

**Hint.** The constant term is zero.

**Solution.** The null equation factors as `w(2B+Dw)=0`.
Thus `w=0` or `Dw=−2B`. For the given numbers the second
rate is three. These local tangent directions only describe the
instant at which the photon passes the chosen event.
-/

theorem stationaryBoundary (B D w : Rat) :
    angularCone 0 B D w = 0 ↔ w = 0 ∨ D*w = -2*B := by
  unfold angularCone
  have hp : 0+2*B*w+D*w^2 = w*(2*B+D*w) := by grind
  rw [hp]
  grind

theorem boundaryRates (w : Rat) :
    angularCone 0 (-3) 2 w = 0 ↔ w = 0 ∨ w = 3 := by
  rw [stationaryBoundary]
  grind

/-!
## Scope

The calculation uses a local metric block and assumes rational
components for the symbolic checks. A stationary limit is defined
by the time-translation direction becoming null. It need not
coincide with an event horizon.
-/

end YearFour.Relativity.Course

namespace YearFour.Relativity.Workshop

/-!
# 10 · Workshop on independent components and curved motion

Symmetry removes redundant components. In a curved geometry one
must also distinguish the connection, which depends on the frame,
from the curvature measured through transport.

## Worked example

A two-form in three dimensions has a skew matrix. Its diagonal
entries vanish and the entries below the diagonal are determined
by those above. Only the pairs `12,13,23` are independent.

## Exercise 11 · Count two-form components in any dimension

A two-form has coefficients `Fᵢⱼ=−Fⱼᵢ` over the real numbers.
Prove that there are `n(n−1)/2` independent coefficients in
dimension `n`. Specialize to spacetime dimension four.

**Hint.** Adding a new coordinate adds one pair with each old
coordinate. Prove a doubled identity to avoid division.

**Solution.** Write `C(n)` for the count. Since `C(0)=0` and
`C(n+1)=C(n)+n`, induction gives `2C(n)+n=n²`. Indeed the next
left side is `2C(n)+3n+1 = n²+2n+1`. Solving yields the formula.
At dimension four the six pairs split into three containing time
and three purely spatial pairs.
-/

def twoForms : Nat → Nat
  | 0 => 0
  | n+1 => twoForms n+n

theorem countTwoForms (n : Nat) : 2*twoForms n+n = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [twoForms, Nat.mul_add]
    grind

theorem sixComponents : twoForms 4 = 6 := by decide

/-!
## Exercise 12 · Curvature with constant connection matrices

On a rank-two bundle over a plane let the two covariant derivatives
be `D₁=∂₁+A` and `D₂=∂₂+B`, with constant actions
`A(x,y)=(y,x)` and `B(x,y)=(x,−y)`. Compute the commutator
and decide whether a nonzero vector can escape its action.

**Hint.** The ordinary derivatives commute and the constant
matrices commute with differentiation.

**Solution.** The derivative terms cancel, leaving `AB−BA`.
The products give `(−y,x)` and `(y,−x)`, so the curvature acts
by `(−2y,2x)`. The squared length of that output is four times
the input squared length. Only the zero vector maps to zero.
-/

theorem constantConnection (x y : Rat) :
    (-y-y)^2+(x-(-x))^2 = 4*(x^2+y^2) ∧
    (-y-y=0 ∧ x-(-x)=0 ↔ x=0 ∧ y=0) := by
  grind

/-!
## Exercise 13 · A small advance per orbit

Suppose a nearly circular orbit has radial frequency `(1−e)Ω`
and azimuthal frequency `Ω`, with `0<e<1`. Find the angular
advance beyond a full turn during one radial period. Isolate the
error made by retaining only first order in `e`.

**Hint.** Measure angles in turns and divide the two frequencies.

**Solution.** One radial period spans `1/(1−e)` azimuthal turns,
so the excess `x` satisfies `(1−e)x=e`. Subtracting the linear
approximation gives `(1−e)(x−e)=e²`. The exact correction is
`e²/(1−e)`, positive for the indicated range. When `e=1/10`,
the excess is `1/9` turn and the correction is `1/90` turn.
-/

theorem precessionRemainder (x e : Rat) (h : (1-e)*(1+x)=1) :
    (1-e)*x=e ∧ (1-e)*(x-e)=e^2 ∧
    (e=1/10 → x=1/9 ∧ x-e=1/90) := by
  grind

/-!
## Scope

The bundle example isolates the commutator term of curvature.
The orbital calculation assumes two frequencies and uses `e`
for their fractional difference. It does not derive that frequency
difference from a specific metric or identify it with eccentricity.
-/

end YearFour.Relativity.Workshop
