import Std

/-!
**Solid State Physics**

Use periodicity to predict motion and scattering.

**Starting point.** A lattice is a set of repeated positions. A displacement measures a change from equilibrium. Linear forces can be represented by a matrix acting on the column of displacements.

**Route.** Normal modes and periodic structure. Then explore defects, thermal response and interactions.
-/

namespace YearFour.SolidState

/-!
# 01 · Normal modes of a four-site crystal

Four equal masses form a periodic chain. Displacing every mass by
one unit costs no spring energy. Displacing alternate masses by
opposite amounts stretches every spring. What are the possible
oscillations between these extremes?

## Forces and periodic boundaries

Let `a,b,c,d` be rational longitudinal displacements in cyclic order.
Each mass has two nearest neighbours. All spring constants and all
masses are one in our units. A spring linking a site at displacement
`x` to a neighbour at `l` exerts force `l-x`. With two neighbours,
the total force is `l+r-2x`.

Write `K` for the **negative** of the force map. For an oscillation
in which all displacements share a common time factor, the equation
of motion reduces to `K u = λ u`, where `λ` is the squared angular
frequency. We call any nonzero vector satisfying this equation a
normal mode.
-/

def site (l x r : Rat) := 2*x - l - r

def ModeEquation (k a b c d : Rat) : Prop :=
  site d a b = k*a ∧ site a b c = k*b ∧
  site b c d = k*c ∧ site c d a = k*d

/-!
**Force balance.** The four forces sum to zero. Every displacement
enters its own restoring term twice and each adjacent term once with
opposite sign. The last site is adjacent to the first, so there are
no uncancelled end terms.
-/

theorem balance (a b c d : Rat) :
    site d a b + site a b c + site b c d + site c d a = 0 := by
  unfold site
  grind

/-!
**Energy identity.** Multiply each negative force by the corresponding
displacement and sum. Each adjacent pair `x,y` supplies
`x(x-y) + y(y-x) = (x-y)²`. Thus the sum is twice the potential
energy, since a unit spring stores half its squared extension.
-/

theorem elasticEnergy (a b c d : Rat) :
    a*site d a b + b*site a b c + c*site b c d + d*site c d a =
    (a-b)^2 + (b-c)^2 + (c-d)^2 + (d-a)^2 := by
  unfold site
  grind

/-!
## Three squared frequencies

A uniform displacement has two neighbours equal to itself, giving
`λ = 0`. In a pattern `(x,y,-x,-y)` each pair of neighbours sums
to zero, giving `λ = 2`. In the alternating pattern each neighbour
is the negative of the central displacement, giving `λ = 4`.
The zero vector satisfies these equations too, so exclude it when
choosing a physical mode.
-/

theorem families (x y : Rat) :
    ModeEquation 0 x x x x ∧ ModeEquation 2 x y (-x) (-y) ∧
    ModeEquation 4 x (-x) x (-x) := by
  unfold ModeEquation site
  grind

/-!
## Worked example

Take `(3,1,-3,-1)`. The squared extensions in order are 4, 16, 4,
16. The potential energy is 20. The squared length of the displacement
vector is also 20. Twice the energy divided by the squared length is
therefore 2, in agreement with the middle family.
-/

example : ModeEquation 2 3 1 (-3) (-1) := (families 3 1).2.1

/-!
## Exercise 1. Eliminate uniform motion

Show that every mode with nonzero squared frequency has zero mean
displacement.

**Hint.** Sum the four component equations before cancelling anything.

**Solution.** Force balance makes the sum of the left sides zero.
On the right we get `k(a+b+c+d)`. Since `k` is nonzero and rational
numbers have no zero divisors, the sum and hence its mean vanish.
-/

theorem zeroMean (k a b c d : Rat) (hk : k ≠ 0)
    (m : ModeEquation k a b c d) : a+b+c+d = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := m
  have h := balance a b c d
  rw [ha,hb,hc,hd] at h
  have fact : k*(a+b+c+d) = 0 := by grind
  exact (Rat.mul_eq_zero.mp fact).resolve_left hk

/-!
## Exercise 2. Resolve an arbitrary displacement

Show how to synthesize any initial pattern from the three families.

**Hint.** Add and subtract opposite sites. Multiply all displacements
by four to avoid fractions.

**Solution.** Put `u=a+b+c+d`, `v=a-b+c-d`, `x=2(a-c)` and
`y=2(b-d)`. The uniform and alternating contributions give
`u+v=2(a+c)` on sites one and three and `u-v=2(b+d)` on the other
two. Adding the pattern `(x,y,-x,-y)` gives precisely four times
the original vector. Dividing the four coefficients by four supplies
the desired superposition.
-/

theorem resolvePattern (a b c d : Rat) :
    ∃ u v x y : Rat, u+v+x = 4*a ∧ u-v+y = 4*b ∧
      u+v-x = 4*c ∧ u-v-y = 4*d := by
  refine ⟨a+b+c+d, a-b+c-d, 2*(a-c), 2*(b-d), ?_⟩
  grind

/-!
## Scope

The calculation treats a periodic four-site harmonic chain. It
verifies the spatial eigenvalue equations and the decomposition of
initial displacements. Time evolution, anharmonic effects and the
quantization of lattice vibrations are separate questions.
-/

end YearFour.SolidState

namespace YearFour.SolidState.Course

/-!
# 02 · A reciprocal lattice for an oblique crystal

## The dual basis in two dimensions

Write the primitive vectors as `u=(a,b)` and `v=(c,d)` with
nonzero oriented area `D=ad−bc`. Use reciprocal coordinates in
cycles per length, so multiplication by 2π gives angular wave numbers.
The reciprocal vector G indexed by integers h and k must satisfy
`G·u=h` and `G·v=k`.

Multiply the first equation by d and subtract b times the second.
The y coordinate disappears and `D Gₓ=hd−kb`. The complementary
elimination gives `D Gᵧ=ka−hc`. To verify that these formulas
work for the entire lattice, test their dot product with
`mu+nv`. Inside the expanded product the coefficients of m and n
are respectively Dh and Dk. Division by D leaves the integer
`mh+nk`. Thus a lattice translation changes phase by whole cycles.
-/

theorem reciprocalPhase (a b c d h k m n : Rat) :
    (h*d-k*b)*(m*a+n*c) + (k*a-h*c)*(m*b+n*d) =
    (a*d-b*c)*(m*h+n*k) := by grind

/-!
## Worked example

For u = (2,0), v = (1,3) and indices (1,1), D = 6 and G =
(1/2,1/6). The point `2u−v=(3,−3)` gives dot product one, as
predicted by `2−1`.

## Exercise 3 · Recover the reciprocal cell area

Take reciprocal vectors of indices (1,0) and (0,1). Find their
oriented area in units of (cycles per length)².

**Hint.** Compute with the two numerator columns before dividing.

**Solution.** The numerator columns are `(d,−c)` and `(−b,a)`.
Their determinant is D. Each column carries a denominator D, so
the reciprocal area is `D/D²=1/D`. Its sign records the orientation.
-/

theorem dualArea (a b c d A : Rat) (nz : a*d-b*c ≠ 0)
    (area : A*(a*d-b*c)^2 = d*a-(-b)*(-c)) :
    A*(a*d-b*c) = 1 := by
  have h : (a*d-b*c)*(A*(a*d-b*c)-1) = 0 := by grind
  have z := (Rat.mul_eq_zero.mp h).resolve_left nz
  grind

/-!
## Scope

The identities hold for rational coordinates. Integer indices and
translation coefficients are needed for the interpretation as a
periodic phase. A singular primitive basis has no reciprocal cell.
-/

/-!
# 03 · Which reciprocal points scatter elastically?

## The geometry of a diffraction peak

Use a two-dimensional scattering plane and angular wave vectors.
An incoming wave has components `(x,y)`. Let a reciprocal lattice
vector `G=(u,v)` be the momentum transfer in wave-number units.
A crystal peak requires the outgoing wave to have components
`(x−u,y−v)`. Elastic scattering also requires preservation of
the wave vector length.

Subtract the incoming squared length from the outgoing squared
length. Expansion leaves `u²+v²−2(xu+yv)`. Hence a proposed
reciprocal point satisfies the elastic condition exactly when
`2 k·G = |G|²`. For fixed nonzero G this describes the perpendicular
bisector of the segment from zero to G in wave-vector space.
-/

def length2 (x y : Rat) := x^2+y^2

theorem braggPlane (x y u v : Rat) :
    length2 (x-u) (y-v) = length2 x y ↔ 2*(x*u+y*v) = length2 u v := by
  unfold length2
  grind

/-!
## Worked example

For k = (3,4), the transfer G = (6,0) reflects the horizontal
component and preserves the vertical one. Both squared lengths
are 25. G = (4,0) instead gives squared length 17 and is excluded
from the elastic pattern at this incident vector.

## Exercise 4 · Suppress a geometrically allowed reflection

A cell contains two scatterers of real strengths a and b. For two
reflections the relative phases are respectively zero and half a
turn. Compare their intensities, assuming coherent addition.

**Hint.** A half turn changes the sign of an amplitude.

**Solution.** The intensities are `(a+b)²` and `(a−b)²`. Their
difference is `4ab`. For equal strengths the second vanishes. A
reciprocal point can satisfy the geometric constraint yet show no
peak because the two amplitudes cancel.
-/

theorem extinction (a b : Rat) :
    (a+b)^2 - (a-b)^2 = 4*a*b ∧ (a-a)^2 = 0 := by grind

/-!
## Scope

This is kinematic scattering with a two-site motif. Multiple
scattering, thermal motion and complex scattering factors require
additional physics.
-/

/-!
# 04 · A transfer matrix for a mass defect

## Propagating a vibration one site at a time

Equal springs of stiffness K join a line of masses. For a displacement
oscillating at angular frequency ω, let x and y be the amplitudes
at the current and preceding sites. Force balance gives the next
amplitude `z = (2−mω²/K)x−y`. Write the coefficient as p. A mass
defect changes p at just one site.

Consider two candidate patterns `(x,y)` and `(u,v)` at the same
frequency. Define their oriented area as `xv−yu`. Both propagate
with the same p. The new area is `(px−y)u−x(pu−v)`. The terms
in p cancel. This conservation holds even as the coefficient
changes from site to site.
-/

def nextSite (p x y : Rat) := p*x-y

theorem transferArea (p x y u v : Rat) :
    nextSite p x y * u - x * nextSite p u v = x*v-y*u := by
  unfold nextSite
  grind

/-!
## Worked example

Take `(x,y)=(2,1)` and `(u,v)=(1,0)`. At p = 1 the outgoing
pairs are (1,2) and (1,1). The area is −1 both before and after
propagation. The preserved area also shows that independent initial
pairs stay independent.

## Exercise 5 · Close a two-site periodic chain

Take successive coefficients p and q. A periodic pattern has
`px−y=y` and `qy−x=x`. For x nonzero, what restriction do the
coefficients satisfy?

**Hint.** Remove y by multiplying the first equation by q.

**Solution.** The equations imply `px=2y` and `qy=2x`. Hence
`pqx=2qy=4x`. Cancelling x gives `pq=4`. At zero frequency both
coefficients are two, which recovers the rigid translation.
-/

theorem periodicPair (p q x y : Rat) (nz : x ≠ 0)
    (a : nextSite p x y = y) (b : nextSite q y x = x) : p*q = 4 := by
  unfold nextSite at a b
  have h := congrArg (fun z => q*z) a
  have z : x*(p*q-4) = 0 := by grind
  have t := (Rat.mul_eq_zero.mp z).resolve_left nz
  grind

/-!
## Scope

A two-site periodic chain has two spring links between the sites.
The area identity holds for longer chains, while the two-step
closure condition is specific to this cell.
-/

/-!
# 05 · Heat capacity from a truncated phonon ladder

## A finite thermal model

A single vibration has equally spaced excitation energies. Keep
levels 0, ε and 2ε and drop the common zero-point shift. At inverse
temperature β let `q=exp(−βε)`. Their thermal weights are 1, q
and q². In units of ε the unnormalized zeroth, first and second
moments are `Z=1+q+q²`, `M=q+2q²` and `S=q+4q²`.

The variance of the excitation number is `S/Z−(M/Z)²`.
Expanding its numerator `SZ−M²` cancels the fourth powers.
The result is `q+4q²+q³`. For a canonical ensemble the heat
capacity in units of the Boltzmann constant is this variance times
`(βε)²`. The polynomial identity lets us evaluate the fluctuation
without subtracting two nearly equal measured means.
-/

def ladderZ (q : Rat) := 1+q+q^2
def ladderM (q : Rat) := q+2*q^2
def ladderS (q : Rat) := q+4*q^2

theorem ladderVariance (q : Rat) :
    ladderS q * ladderZ q - ladderM q ^ 2 = q+4*q^2+q^3 := by
  unfold ladderS ladderZ ladderM
  grind

/-!
## Worked example

For q = 1/2 the relative probabilities are 4, 2 and 1 out of seven.
The mean excitation is 4/7 and the second moment is 6/7. Their
combination gives a variance of `42/49−16/49=26/49`.

## Exercise 6 · Restore a constant energy shift

Add the same amount c to every excitation number. Compute the
resulting change in the variance.

**Hint.** The new first moment numerator is `M+cZ`.

**Solution.** The second is `S+2cM+c²Z`. Multiplying by Z and
subtracting the square of `M+cZ` cancels both new terms. Thus
restoring the zero-point shift has no effect on the heat capacity.
-/

theorem energyReference (Z M S c : Rat) :
    (S+2*c*M+c^2*Z)*Z - (M+c*Z)^2 = S*Z-M^2 := by grind

/-!
## Scope

The rational checks cover the moments, with the thermal weights
and fluctuation formula supplied as physical assumptions. A
three-level truncation is unreliable when higher levels are populated.
-/

/-!
# 06 · Charging energy and a spin gap

## A two-site Hubbard reduction

At half filling, two electrons can occupy separate sites or share
one site at energy cost U. In the symmetric two-site model take
the triplet energy as zero. Assume the singlet mixes with the
symmetric doubly occupied state via matrix element `−2t`. The
singlet matrix then has diagonal entries 0 and U.

Write its lower eigenvalue as `−J`, where J is the energy gain
relative to the triplet. The determinant at that energy must vanish,
so `J(U+J)=4t²`. This explains the second-order scale of
antiferromagnetic exchange at large positive U. The common estimate
`4t²/U` exceeds J by exactly `J²/U`. For positive U that excess
is nonnegative.
-/

theorem exchangeBound (U J t : Rat) (h : J*(U+J)=4*t^2) :
    4*t^2-U*J=J^2 ∧ U*J ≤ 4*t^2 := by
  have sq : 0 ≤ J^2 := Lean.Grind.OrderedRing.sq_nonneg
  grind

/-!
## Worked example

At U = 15 and t = 2, J = 1 solves the determinant equation.
The singlet amplitudes in the two sectors can be taken proportional
to (4,1), so the probability of double occupation is only 1/17.

## Exercise 7 · Infer double occupation from the gap

For amplitudes a and b suppose `Ja=2tb` and `(U+J)b=2ta`.
Find a relation between the sector weights and the gap.

**Hint.** Make both right sides equal to `2tab`.

**Solution.** Multiplying the first row by a and the second by b
gives `Ja²=(U+J)b²`. Add `Jb²` to both sides. Thus the fraction
`b²/(a²+b²)` is `J/(U+2J)` whenever the denominators are positive.
-/

theorem doubleOccupation (U J t a b : Rat)
    (h : J*a=2*t*b) (k : (U+J)*b=2*t*a) :
    J*(a^2+b^2)=(U+2*J)*b^2 := by
  have r := congrArg (fun z => z*a) h
  have s := congrArg (fun z => z*b) k
  grind

/-!
## Scope

The starting matrix is an effective two-site singlet block. Its
solution does not determine the magnetic order of an extended lattice.
-/

/-!
# 07 · The gap in a diatomic lattice

## Two ways to split the zone-edge frequencies

Let a periodic unit cell contain masses m and n connected by a spring
of stiffness a. A spring of stiffness b joins adjacent cells. Assume
all four parameters are positive. At the edge of the Brillouin zone
neighboring cells oscillate with opposite signs. For amplitudes u
and v within a cell the two forces therefore involve the combinations
`(a+b)u−(a−b)v` and `(a+b)v−(a−b)u`, with an overall minus sign.

Write λ for squared angular frequency. A nonzero amplitude vector
requires the determinant
`(a+b−mλ)(a+b−nλ)−(a−b)²` to vanish. Expanding gives
`mnλ²−(m+n)(a+b)λ+4ab`. Its discriminant can be decomposed as
`(m−n)²(a+b)² + 4mn(a−b)²`. Each term is nonnegative. The two
roots coincide only if both masses and both spring constants match.
-/

theorem zoneEdge (m n a b w : Rat) :
    (a+b-m*w)*(a+b-n*w)-(a-b)^2 =
      m*n*w^2-(m+n)*(a+b)*w+4*a*b ∧
    ((m+n)*(a+b))^2-16*m*n*a*b =
      (m-n)^2*(a+b)^2+4*m*n*(a-b)^2 := by grind

/-!
## Worked example

For m = n = 1, a = 3 and b = 1 the polynomial is
`λ²−8λ+12`. The squared frequencies are 2 and 6. A spring
contrast alone splits the branches even at equal mass.

## Exercise 8 · Keep the springs equal

For a = b = k, find the zone-edge squared frequencies and the
ratio of the larger to the smaller when n = 4m.

**Hint.** Examine the off-diagonal entry before using the
quadratic formula.

**Solution.** The coupling vanishes at the zone edge. Each mass
then oscillates against two springs with combined stiffness 2k.
The characteristic polynomial factors as
`(2k−mλ)(2k−nλ)`. The roots are `2k/m` and `2k/n`. With the
given mass ratio the squared frequencies differ by a factor of four
and the frequencies by a factor of two.
-/

theorem equalSprings (m n k w : Rat) :
    m*n*w^2-(m+n)*(k+k)*w+4*k*k = (2*k-m*w)*(2*k-n*w) := by grind

theorem massRatio (m k x y : Rat) (nz : m ≠ 0)
    (light : m*x=2*k) (heavy : 4*m*y=2*k) : x=4*y := by
  have h : m*(x-4*y)=0 := by grind
  have z := (Rat.mul_eq_zero.mp h).resolve_left nz
  grind

/-!
## Scope

Only the zone boundary is considered here. The proof establishes
the determinant and its discriminant there, without solving the
dispersion relation at all wave vectors.
-/

/-!
# 08 · Shear stiffness in a square lattice

## Springs along axes and diagonals

Take equal masses on a square grid of spacing one. Each nearest
neighbor is linked by an axial spring of stiffness A. Each diagonal
neighbor is linked by a central spring of stiffness B. A central
spring responds only to displacement along the bond.

For a plane wave of wave vector `(p,q)`, opposite neighbors along
a bond vector r contribute the scalar `2K[1−cos(k·r)]` times
projection onto the bond direction. The diagonal directions have
unit vectors `(1,±1)/√2`. Their projections have diagonal entries
1/2 and off-diagonal entries ±1/2. Summing the four bond pairs
gives diagonal force entries
`2A(1−cos p)+2B(1−cos p cos q)` and the same expression with
p and q exchanged. The off-diagonal entry is `2B sin p sin q`.

Along the diagonal p = q let c be the common cosine. The two
diagonal entries coincide at `D=2A(1−c)+2B(1−c²)`. The coupling
is `F=2B(1−c²)`. Applying the matrix to (1,1) and (1,−1) gives
eigenvalues `D+F` and `D−F`. The diagonal springs contribute
only to the longitudinal mode in this direction.
-/

def commonForce (A B c : Rat) := 2*A*(1-c)+2*B*(1-c^2)
def crossForce (B c : Rat) := 2*B*(1-c^2)

theorem diagonalBranches (A B c : Rat) :
    commonForce A B c + crossForce B c = 2*A*(1-c)+4*B*(1-c^2) ∧
    commonForce A B c - crossForce B c = 2*A*(1-c) := by
  unfold commonForce crossForce
  grind

/-!
## Worked example

With unit masses, A = 2 and B = 1, waves with p = q = π/2
have c = 0. The longitudinal squared frequency is 8 and the
transverse one is 4. Setting B to zero merges them at 4.

## Exercise 9 · Find the floppy motion

Travel instead along the x axis by setting q = 0. Derive the
two force eigenvalues. What happens if the diagonal links are
removed?

**Hint.** The sine of q vanishes, so the matrix is diagonal.

**Solution.** With `cos q=1`, the x stiffness becomes
`2(A+B)(1−c)`, while the y stiffness is `2B(1−c)`. If B is
zero the transverse restoring force vanishes for every p. Entire
columns can slide vertically relative to one another at no
quadratic energy cost.
-/

def axialEntry (A B c d : Rat) := 2*A*(1-c)+2*B*(1-c*d)

theorem axialBranches (A B c : Rat) :
    axialEntry A B c 1 = 2*(A+B)*(1-c) ∧
    axialEntry A B 1 c = 2*B*(1-c) ∧ axialEntry A 0 1 c = 0 := by
  unfold axialEntry
  grind

/-!
## Scope

Divide each stiffness eigenvalue by the common mass to obtain
squared frequency. The rational proofs check the reductions after
the plane-wave and trigonometric substitutions. The zero mode is
a statement about linearized central forces.
-/

end YearFour.SolidState.Course

namespace YearFour.SolidState.Workshop

/-!
# 09 · Workshop · Integer coordinates and magnetic phases in a lattice

A crystal can have more than one useful unit cell. To compare
descriptions we will track which integer coordinates correspond to
sites and which phases can be detected around a closed path.

## Worked example

A cell with conventional edges of length a contains a site at
`(a/2,a/2,0)`. Using half-edge units replaces this position by
`(1,1,0)`. Its dot product with the wave vector `(2π/a)(1,0,0)`
is π, giving a phase of −1. Doubling the wave vector restores phase +1.

## Exercise 10 · Identify the reciprocal lattice

In a face-centered cubic lattice use direct primitive vectors
`(0,1,1)`, `(1,0,1)` and `(1,1,0)` in half-edge units.
For a reciprocal vector in units of `2π/a`, derive the parity rule
on integer coordinates h,k,l. What conventional lattice results?

**Hint.** Each dot product with a direct primitive vector must be
a multiple of `2π`.

**Solution.** The three tests are evenness of `k+l`, `h+l` and
`h+k`. The sum of two integers is even exactly when both have the
same residue modulo two. Thus all three indices must be even or all
three odd. The even triples form a cubic grid of spacing `4π/a`.
The odd triples occupy the body centers of that grid.
-/

theorem reciprocalParity (h k l : Int) :
    ((k+l)%2=0 ∧ (h+l)%2=0 ∧ (h+k)%2=0) ↔
    (h%2=0 ∧ k%2=0 ∧ l%2=0) ∨
    (h%2=1 ∧ k%2=1 ∧ l%2=1) := by
  omega

/-!
## Exercise 11 · Change a tetragonal cell

Use half-edge units for a face-centered tetragonal cell with physical
edges a, a, c. Its sites satisfy `x+y+z` even. Choose new basal axes
`(a/2,a/2,0)` and `(a/2,−a/2,0)`, retaining the vertical axis c.
Show that this description is body-centered and all its sites occur.

**Hint.** The new half-edge coordinates are
`(u,v,w)=(x+y,x−y,z)`.

**Solution.** The new basal vectors are perpendicular and equally
long. Both u and v have the parity of `x+y`, equal to that of z.
The triples are therefore all even or all odd. Conversely, matching
parities make `x=(u+v)/2` and `y=(u−v)/2` integers. Their sum is u,
so adding w gives an even result. This proves equality of the site
sets in the new coordinates.
-/

theorem tetragonalSites (u v w : Int) :
    (∃ x y : Int, u=x+y ∧ v=x-y ∧ (x+y+w)%2=0) ↔
    (u%2=v%2 ∧ v%2=w%2) := by
  constructor
  · rintro ⟨x,y,h₁,h₂,h₃⟩
    omega
  · intro h
    exact ⟨(u+v)/2,(u-v)/2, by omega, by omega, by omega⟩

/-!
## Exercise 12 · Remove three bond phases

A square has directed hopping phases a,b,c,d in turns, taken in cyclic
order. Changing the phase at each vertex by `p,q,r,s` adds the final
vertex value minus the initial value to each edge. Choose the four
vertex values so that only the closing edge can carry a phase.

**Hint.** Fix the first vertex at zero and walk around the square.

**Solution.** Set `p=0`, `q=−a`, `r=−a−b` and `s=−a−b−c`.
The first three transformed phases vanish. The fourth is
`d+p−s=a+b+c+d`. In any gauge the four increments telescope,
so the total phase around the circuit cannot be removed unless
it is an integer number of turns.
-/

theorem loopGauge (a b c d p q r s : Rat) :
    (a+q-p)+(b+r-q)+(c+s-r)+(d+p-s)=a+b+c+d ∧
    ∃ x y z : Rat, a+x=0 ∧ b+y-x=0 ∧ c+z-y=0 ∧
      d-z=a+b+c+d := by
  refine ⟨by grind, -a, -a-b, -a-b-c, ?_⟩
  grind

/-!
## Scope

The direct lattices are ideal and the reciprocal coordinates are
integer indices. Hopping phases are rational representatives in turns.
The phase transformation is assumed as a model for the lattice.
-/

end YearFour.SolidState.Workshop
