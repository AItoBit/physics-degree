import Std

/-!
**Quantum Field Theory**

Read the physics encoded by operators, modes and symmetries.

**Starting point.** A mode is an independently specified pattern of a field. Occupation counts the excitations in that mode. Operators act on states in a prescribed order. The rightmost factor acts first.

**Route.** Operators and fields. Then explore symmetry and interactions.
-/

namespace YearFour.QuantumFields

/-!
# 01 · One field mode and the order of operations

A free bosonic mode behaves like a harmonic oscillator. Adding a
quantum and then removing one has a different effect from performing
the operations in reverse. The difference survives even on the
vacuum, where there is nothing to remove.

## An algebraic representation

Use the unnormalized basis `1, z, z², …`. The label `n` counts
quanta and a sequence `c` stores the coefficient `c n` of `zⁿ`.
Work with integer coefficients to isolate the algebra. Creation
`C` means multiplication by `z`, and annihilation `A` means formal
differentiation. These rules are assumptions of this representation.

For the coefficient at index `n+1`, creation copies the old
coefficient at `n`. The constant term becomes zero. Annihilation
reads one index higher and multiplies by that index, because
the derivative of `z^(n+1)` is `(n+1) zⁿ`.
-/

abbrev State := Nat → Int

def create (c : State) : State
  | 0 => 0
  | n+1 => c n

def annihilate (c : State) : State :=
  fun n => ((n : Int) + 1) * c (n+1)

def number (c : State) : State := create (annihilate c)

/-!
**Number lemma.** The product `N = CA` multiplies coefficient `n`
by `n`.

**Proof.** At index zero, creation supplies zero, agreeing with
`0 · c 0`. At index `m+1`, creation reads coefficient `m` of
the derivative. Its value is `(m+1)c(m+1)`. This covers every
index, including the lower boundary.
-/

theorem numberAt (c : State) (n : Nat) :
    number c n = (n : Int) * c n := by
  cases n with
  | zero => simp [number, create]
  | succ m => simp [number, create, annihilate]

/-!
**Reverse-order lemma.** The product `AC` multiplies coefficient
`n` by `n+1`.

**Proof.** Differentiation reads coefficient `n+1` after creation.
That coefficient is precisely `c n`. Multiplication by the
derivative factor gives `(n+1)c n`.
-/

theorem reverseAt (c : State) (n : Nat) :
    annihilate (create c) n = ((n : Int) + 1) * c n := by
  rfl

/-!
## The canonical commutator

For operators `U,V` define `[U,V]c = U(Vc) − V(Uc)`, subtracting
coefficients at equal indices.

**Theorem.** The commutator `[A,C]` is the identity.

**Proof.** The preceding formulas give
`(n+1)c n − n c n = c n` at every index. Two sequences with
identical coefficients are equal. In Lean, `funext` reduces
equality of functions to precisely these individual comparisons.
-/

def bracket (u v : State → State) (c : State) : State :=
  fun n => u (v c) n - v (u c) n

theorem canonical (c : State) : bracket annihilate create c = c := by
  funext n
  change annihilate (create c) n - number c n = c n
  rw [reverseAt, numberAt]
  grind

/-!
## Example — the vacuum

Represent the vacuum by the constant polynomial one. Its derivative
is zero at every index. Creating once gives `z` and differentiating
returns one. Thus the difference of the two orders recovers the
whole original state even at occupation zero.
-/

def vacuum : State
  | 0 => 1
  | _+1 => 0

theorem vacuumOrders :
    annihilate vacuum = (fun _ => 0) ∧
    annihilate (create vacuum) = vacuum := by
  constructor
  · funext n
    simp [annihilate, vacuum]
  · funext n
    rw [reverseAt]
    cases n <;> simp [vacuum]

/-!
## Exercise 1 — Count after creating

Prove `[N,C]c = Cc` for every sequence.

**Hint.** Treat the constant coefficient separately.

**Solution.** At index zero both terms on the left end in creation
and hence vanish, as does the right side. At index `m+1`, the
first term is `(m+1)c m` and the second is `m c m`. Subtracting
leaves `c m`, the coefficient of the created state.
-/

theorem countCreation (c : State) : bracket number create c = create c := by
  funext n
  cases n with
  | zero => rfl
  | succ m =>
    change number (create c) (m+1) - number c m = c m
    rw [numberAt, numberAt]
    simp [create]
    <;> grind

/-!
## Exercise 2 — Count after annihilating

Prove that `[N,A]c` is the negative of `Ac`.

**Hint.** The coefficient at `n` in both terms involves `c(n+1)`.

**Solution.** Write `d = (n+1)c(n+1)`. Applying `N` last yields
`n d`. Applying `N` first multiplies the input at index `n+1`
by `n+1`, so the other order yields `(n+1)d`. Their difference
is `−d`. This includes zero input coefficients.
-/

theorem countAnnihilation (c : State) :
    bracket number annihilate c = (fun n => -(annihilate c n)) := by
  funext n
  change number (annihilate c) n - annihilate (number c) n = -(annihilate c n)
  rw [numberAt]
  simp [annihilate, numberAt]
  <;> grind

/-!
## Scope

These identities concern a single bosonic mode and formal sequences.
Each output coefficient needs only finitely many inputs. No inner
product, probability normalization or convergence assumption is
required for this algebra. Constructing a Hilbert space and specifying
domains for unbounded operators are separate analytic tasks.
-/

end YearFour.QuantumFields

namespace YearFour.QuantumFields.Course

/-!
# 02 · Energy and momentum of a free field mode

## A plane wave as a consistency test

Take a free real scalar field on a line in units `c = ℏ = 1`.
Its equation is `∂ₜ²φ − ∂ₓ²φ + m²φ = 0`. A nonzero plane wave
`φ = A cos(kx−ωt)` has second derivatives `−ω²φ` and `−k²φ`.
Substituting gives the dispersion law `ω² = k²+m²`.

Consider the positive-frequency branch and two modes with the
same mass. How does frequency change over a finite momentum step?

**Secant theorem.** For momenta `k,q` and frequencies `u,v`,
`(u−v)(u+v) = (k−q)(k+q)`.

**Proof.** Subtract the two dispersion laws. The mass terms
cancel, leaving `u²−v² = k²−q²`. Factor both sides. For distinct
momenta and positive frequencies the secant slope is therefore
`(k+q)/(u+v)`. As the momenta approach one another on a smooth
positive branch this tends to the group velocity `k/u`.
-/

theorem dispersionSecant (m k q u v : Rat)
    (hu : u^2 = k^2+m^2) (hv : v^2 = q^2+m^2) :
    (u-v)*(u+v) = (k-q)*(k+q) := by
  grind

/-!
## Worked example

At mass three, momenta zero and four give frequencies three and
five. The secant slope is `(5−3)/(4−0) = 1/2`. The factored
form gives the same value from `(4+0)/(5+3)`.

## Exercise 3 · Compare opposite momenta

Two modes have momenta `k` and `−k`. Show that their frequencies
must agree if their sum is nonzero. Why is that hypothesis useful?

**Hint.** Use the factored equation without dividing by `k`.

**Solution.** The second momentum factor is `k+(−k) = 0`.
Hence `(u−v)(u+v)=0`. A nonzero sum forces `u=v`. If both
frequency signs are allowed, the pair `u=5,v=−5` at momenta
`4,−4` and mass three shows why the condition matters.
-/

theorem oppositeModes (m k u v : Rat)
    (hu : u^2 = k^2+m^2) (hv : v^2 = (-k)^2+m^2) (h : u+v ≠ 0) :
    u = v := by
  have hp := dispersionSecant m k (-k) u v hu hv
  grind

/-!
## Scope

The field equation, the plane wave ansatz and the derivative rules
motivate the mass-shell assumptions. Lean verifies identities for
two rational points on the shell. The limit interpretation assumes
smoothness of the chosen branch.

# 03 · Two fermionic modes and the exchange sign

## An ordered occupation basis

Each fermionic mode can contain zero or one particle. Use the
ordered basis vacuum, first mode, second mode, both modes. A state
in this algebraic model has four integer coefficients. Define the
state with both modes occupied by creating the second particle
first and then the first particle.

Creation in an occupied mode gives zero. Inserting a second-mode
creator past an existing first-mode creator introduces a minus
sign. These rules fix the following two linear maps, including
their behavior on a superposition.
-/

structure Occupation where
  empty : Int
  first : Int
  second : Int
  both : Int

def fillFirst (s : Occupation) : Occupation :=
  ⟨0, s.empty, 0, s.second⟩
def fillSecond (s : Occupation) : Occupation :=
  ⟨0, 0, s.empty, -s.first⟩
def opposite (s : Occupation) : Occupation :=
  ⟨-s.empty, -s.first, -s.second, -s.both⟩

/-!
**Exchange theorem.** Applying the two creation maps in opposite
orders gives states differing by an overall minus sign.

**Proof.** After both operations the only surviving input can
be the vacuum coefficient. Filling the second mode first puts
that coefficient into the second slot for single occupation.
Filling the first mode then transfers it to the double occupation.
The reverse order places its negative there. All other output
coefficients vanish.
-/

theorem fermionExchange (s : Occupation) :
    fillFirst (fillSecond s) = opposite (fillSecond (fillFirst s)) := by
  simp [fillFirst, fillSecond, opposite]

/-!
## Worked example

For coefficients `(2,3,5,7)`, filling the first mode gives
`(0,2,0,5)`. Filling the second mode next gives `(0,0,0,−2)`.
Reversing the operations gives `(0,0,0,2)`. The relative sign
matters when these two paths enter a common amplitude.

## Exercise 4 · Exclusion on every state

Verify that applying either creator twice annihilates the entire
state, including a superposition with a vacuum component.

**Hint.** Look at the two input coefficients each map reads.

**Solution.** The first map reads the vacuum and second-only
coefficients. It sets both of those to zero, so the second
application has nothing to transfer. The other map reads the
vacuum and first-only coefficients and sets those to zero in
turn. The sign convention never changes a zero.
-/

theorem exclusion (s : Occupation) :
    fillFirst (fillFirst s) = (⟨0,0,0,0⟩ : Occupation) ∧
    fillSecond (fillSecond s) = (⟨0,0,0,0⟩ : Occupation) := by
  simp [fillFirst, fillSecond]

/-!
## Scope

This is a finite representation of two creation operators.
It implements the fermion sign rule as input and does not derive
the spin-statistics theorem or an infinite Fock space.

# 04 · A gauge test for a scattering amplitude

## The longitudinal ambiguity

A massless vector particle with four-momentum `k` can be described
by polarization representatives differing by `λk`. In a scattering
calculation the polarization may appear through a contraction
`M = J·ε`. The vector `J` represents the rest of the amplitude.
Use the sign convention `(+ , − , − , −)`.

**Gauge test.** The amplitude changes by exactly `λ J·k`.
Thus a transverse current with `J·k = 0` makes every representative
give the same amplitude.

**Proof.** Expand each of the four components of `ε+λk` in the
contraction. The terms independent of `λ` reproduce `M`.
The remaining terms have common factor `λ` and signs fixed by
the metric, giving `λ J·k`. Conversely invariance for the shift
`λ=1` already forces the contraction with `k` to vanish.
-/

structure Four where
  t : Rat
  x : Rat
  y : Rat
  z : Rat

def contract (j e : Four) := j.t*e.t-j.x*e.x-j.y*e.y-j.z*e.z
def displaced (e k : Four) (a : Rat) : Four :=
  ⟨e.t+a*k.t, e.x+a*k.x, e.y+a*k.y, e.z+a*k.z⟩

theorem gaugeContrast (j e k : Four) (a : Rat) :
    contract j (displaced e k a) - contract j e = a * contract j k := by
  unfold contract displaced
  grind

/-!
## Worked example

For `k=(1,0,0,1)` the current `J=(2,3,0,2)` satisfies
`J·k=2−2=0`. A representative `ε=(0,1,0,0)` gives `−3`.
Adding `k` changes its time and longitudinal components but their
contributions cancel, leaving `−3`.

## Exercise 5 · Combine two contributions

Two terms respond to a gauge shift with contractions `s` and
`−s`. Must each term separately pass the gauge test?

**Hint.** Compute the change of their sum.

**Solution.** The first change is `λs` and the second is `−λs`.
These cancel for every `λ`, even when `s` is nonzero. The combined
amplitude therefore passes the test. For instance `s=1` and
`λ=1` change the individual terms by one and minus one.
-/

theorem cancellationBetweenTerms (j h e k : Four) (a : Rat)
    (hbal : contract j k + contract h k = 0) :
    contract j (displaced e k a) + contract h (displaced e k a) =
      contract j e + contract h e := by
  have h₁ := gaugeContrast j e k a
  have h₂ := gaugeContrast h e k a
  grind

/-!
## Scope

This is the algebraic content of a longitudinal polarization test.
A derivation that a particular quantum field theory supplies the
required transverse sum would need its interaction rules.

# 05 · Counting loops in a quartic field theory

## From a diagram to two equations

In a connected scalar diagram let `V` be the number of interaction
vertices, `I` the number of internal lines, `E` the number of
external legs and `L` the number of independent loops. Assume
every vertex has four attached line ends.

Each internal line uses two ends, even if both meet at the same
vertex. Each external leg uses one. Therefore `4V = 2I+E`.
A spanning tree joins the vertices with `V−1` internal lines.
Each additional internal line creates an independent cycle, so
`I+1 = L+V` for a nonempty connected graph.

**Counting theorem.** The labels satisfy `E+2L = 2V+2`.
In particular the external count is even.

**Proof.** Double the tree equation and replace `2I` by `4V−E`
using the end count. Rearranging gives the equality. Both `2L`
and the right side are even, hence so is `E`.
-/

theorem quarticGraph (V I E L : Nat) (ends : 4*V = 2*I+E)
    (tree : I+1 = L+V) :
    E+2*L = 2*V+2 ∧ E % 2 = 0 := by
  omega

/-!
## Worked example

With two quartic vertices and four external legs, the end count
gives two internal lines. One line connects the vertices as a
tree. The other closes a loop. The identity gives `4+2=4+2`.

## Exercise 6 · A fixed external process

For a connected four-leg diagram at loop order `L`, determine
both the vertex and internal-line counts. What happens when one
more loop is added?

**Hint.** Insert `E=4` before solving for `V`.

**Solution.** From `4+2L = 2V+2` obtain `V=L+1`. Substitution
in the tree equation gives `I=2L`. One additional loop therefore
requires one more vertex and two more internal lines.
-/

theorem fourExternal (V I L : Nat) (ends : 4*V = 2*I+4)
    (tree : I+1 = L+V) : V = L+1 ∧ I = 2*L := by
  omega

/-!
## Scope

Lean proves the counting consequences of the two graph equations.
Counting does not establish the existence of every labeled graph,
its symmetry factor or the value of a loop integral.

# 06 · Changing the scale of a coupling

## An inverse variable with a simple flow

Consider a positive dimensionless coupling `g` with the idealized
one-loop equation `dg/dt = −b g²`. The variable `t` measures a
logarithmic change of energy scale and `b` is constant. Where
`g` is nonzero the chain rule gives `d(1/g)/dt = b`.
Set `u=1/g`. A scale step of length `h` therefore advances
the inverse coupling by `bh`.

**Composition theorem.** Two successive steps give the same
answer as one step by their sum. A step and its reverse recover
the original inverse coupling.

**Proof.** Starting at `u` gives `u+bh` after the first step,
then `u+bh+bk` after the second. Distributivity combines the
increments to `b(h+k)`. Setting `k=−h` makes the increment zero.
-/

def advance (u b h : Rat) := u + b*h

theorem composeScales (u b h k : Rat) :
    advance (advance u b h) b k = advance u b (h+k) ∧
    advance (advance u b h) b (-h) = u := by
  unfold advance
  grind

/-!
## Worked example

Start with `g = 1/4` and take `b = 2`. A unit step increases
the inverse coupling from four to six. Another half step gives
seven. The coupling has fallen to `1/7`, exactly as it would
under a single step of length three halves.

## Exercise 7 · A threshold between scales

Suppose the slope is `b` for length `h` and `c` for length `k`.
How far is the final inverse coupling from the prediction that
uses `b` throughout? When is the difference zero?

**Hint.** Compare only the increments accumulated after the change.

**Solution.** The threshold gives `u+bh+ck`. The unchanged slope
gives `u+bh+bk`. The difference is `(c−b)k`. It vanishes exactly
when the slopes coincide or the second interval is empty.
-/

theorem thresholdShift (u b c h k : Rat) :
    advance (advance u b h) c k - advance u b (h+k) = (c-b)*k ∧
    (advance (advance u b h) c k = advance u b (h+k) ↔ c=b ∨ k=0) := by
  unfold advance
  grind

/-!
## Scope

The affine step is exact within the assumed differential equation.
The inverse variable ceases to describe a finite positive coupling
if it reaches zero. Higher orders and threshold matching can
modify the flow.
-/

/-!
# 07 · When two definitions of a particle disagree

## A mixed mode transformation

A time-dependent background can lead to different choices of
positive frequency at early and late times. In a single bosonic
mode let `a` be an initial annihilator and `a†` its creator.
They satisfy `[a,a†]=1`. Use real coefficients for the alternative
annihilator `b=ua+va†` and its adjoint `b†=ua†+va`.

**Transformation theorem.** The new commutator is `u²−v²`.
When this equals one the transformation is canonical and is
inverted by reversing the sign of `v`.

**Proof.** Expand the commutator bilinearly. Equal operators
commute with themselves, leaving `u²[a,a†]+v²[a†,a]`. The
brackets have opposite signs. For the inverse, compute
`ub−vb† = (u²−v²)a` and `ub†−vb=(u²−v²)a†`.
The scalar coefficient identities below check this cancellation
on two formal components.
-/

def modeCombination (u v x y : Rat) := u*x+v*y

theorem inverseModes (u v x y : Rat) (h : u^2-v^2 = 1) :
    modeCombination u (-v) (modeCombination u v x y) (modeCombination u v y x) = x ∧
    modeCombination u (-v) (modeCombination u v y x) (modeCombination u v x y) = y := by
  unfold modeCombination
  grind

/-!
## Worked example

Take `u=5/4` and `v=3/4`. The difference of squares is one.
On the initial vacuum `a|0⟩=0`, so `b|0⟩=v a†|0⟩`. The
one-particle state has norm one. The mean new occupation of the
old vacuum is therefore `v²=9/16`. An expectation need not be an
integer even when individual occupation measurements are integers.

## Exercise 8 · Compose two changes of mode

For a second canonical pair `r,s`, find the combined mixing
coefficients and check that they are still canonical.

**Hint.** Express `rb+sb†` in the original basis.

**Solution.** The coefficients are `U=ru+sv` and `V=rv+su`.
After expansion the mixed terms cancel, yielding
`U²−V²=(r²−s²)(u²−v²)=1`. Thus two successive changes preserve
the normalization of the commutator.
-/

theorem canonicalCascade (u v r s : Rat)
    (h : u^2-v^2 = 1) (k : r^2-s^2 = 1) :
    (r*u+s*v)^2 - (r*v+s*u)^2 = 1 := by
  grind

/-!
## Scope

The quantum interpretation assumes a normalized vacuum and a
canonical single mode. The formal results concern the coefficient
algebra. A field with many modes also requires control of the
infinite sums of occupation numbers.

# 08 · Why supersymmetric partners share positive energies

## A two-sector model

Split the state space into bosonic and fermionic components
`(x,y)`. Consider maps `Q(x,y)=(0,kx)` and
`Q†(x,y)=(ky,0)` with real coupling `k`. Each squares to zero
because its image lies in the sector it subsequently kills.
Define the Hamiltonian as the anticommutator
`H = QQ† + Q†Q`.

**Pair theorem.** Every vector in this two-state model has
`H(x,y)=k²(x,y)`. If `k ≠ 0`, both basis states have the same
positive energy and the two maps connect them.

**Proof.** Applying `Q†` before `Q` yields `(0,k²y)`. The other
order yields `(k²x,0)`. Their sum acts on the whole pair as a
scalar. The first operation sends a bosonic unit vector to `k`
times the fermionic one, and the adjoint reverses the assignment
with the same factor.
-/

def superQ (k : Rat) (p : Rat × Rat) : Rat × Rat := (0,k*p.1)
def superAdjoint (k : Rat) (p : Rat × Rat) : Rat × Rat := (k*p.2,0)
def superEnergy (k : Rat) (p : Rat × Rat) : Rat × Rat :=
  let u := superQ k (superAdjoint k p)
  let v := superAdjoint k (superQ k p)
  (u.1+v.1,u.2+v.2)

theorem pairedEnergy (k : Rat) (p : Rat × Rat) :
    superEnergy k p = (k^2*p.1,k^2*p.2) := by
  apply Prod.ext <;> simp only [superEnergy, superQ, superAdjoint] <;> grind

/-!
## Worked example

With `k=2`, both basis vectors have energy four. For `k=0` both
maps vanish. Zero-energy states therefore need separate analysis
when one counts partners by acting with a supercharge.

## Exercise 9 · Add helicity conjugates

In a massless two-state multiplet the helicities are `h` and
`h+1/2`. Conjugation reverses both signs. Show that adding the
conjugate pair gives zero total helicity and determine whether
the original pair could already have zero total helicity for
a half-integral or integral `h`.

**Hint.** Let `n=2h` be an integer.

**Solution.** The doubled labels are `n,n+1,−n,−n−1`, summing
to zero. The original pair sums to the odd integer `2n+1` in
these units, which cannot vanish. For `h=0` the completed set
has labels `0,1,0,−1`.
-/

theorem conjugateHelicities (n : Int) :
    n+(n+1)+(-n)+(-(n+1)) = 0 ∧ n+(n+1) ≠ 0 := by
  omega

/-!
## Scope

The finite Hamiltonian illustrates pairing in a graded space.
The helicity step and conjugation rule are independent physical
inputs from a massless multiplet. Neither calculation constructs
a spacetime supersymmetry representation.
-/

end YearFour.QuantumFields.Course

namespace YearFour.QuantumFields.Workshop

/-!
# 09 · Workshop on modes, currents and sources

A field calculation often becomes transparent after separating
which coefficients are fixed by boundary conditions, which are
conserved and which respond to an external source.

## Worked example

For a scalar field fixed to zero at both ends of an interval of
length `L`, a standing wave `sin(kx)` requires `kL=nπ`.
The first three positive frequencies of a massless field are
therefore in the ratio `1:2:3` when the wave speed is one.

## Exercise 10 · Sum a finite ladder of vacuum energies

Each oscillator of frequency `nω` contributes half that frequency
to the vacuum energy in units `ℏ=1`. Retain only labels one
through `N`. Find the sum and explain why finite length alone
cannot make the untruncated energy finite.

**Hint.** Work in units of `ω/2` and prove the formula by adding
one mode.

**Solution.** In those units let `S(0)=0` and
`S(N+1)=S(N)+N+1`. If `2S(N)=N(N+1)`, then
`2S(N+1)=N(N+1)+2(N+1)=(N+1)(N+2)`. The zero case starts
the induction. Restoring the unit gives `ωN(N+1)/4`. At any
fixed positive spacing this grows without bound.
-/

def sumModes : Nat → Nat
  | 0 => 0
  | n+1 => sumModes n + (n+1)

theorem modeCutoff (n : Nat) : 2*sumModes n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumModes, Nat.mul_add, ih]
    grind

/-!
## Exercise 11 · Keep the vector charge fixed

For massless right- and left-moving sectors let the vector charge
be `R+L` and the axial charge `R−L`. If the vector charge is
unchanged and the axial charge increases by `2k`, determine
the changes of the two sectors. Can integer sector charges give
an odd axial change under these conditions?

**Hint.** Add and subtract the changes of the two charges.

**Solution.** With changes `r,l` we have `r+l=0` and
`r−l=2k`. Hence `r=k` and `l=−k`. More generally `l=−r`
makes the axial change `2r`, which must be even for integer
charges. The bookkeeping allows an axial change with no net
vector change.
-/

theorem sectorBalance (r l k : Int) (hv : r+l=0) :
    (r-l) % 2 = 0 ∧ (r-l = 2*k ↔ r=k ∧ l = -k) := by
  omega

/-!
## Exercise 12 · Check a retarded response

Use the discrete field equation
`φ(n+1)−2aφ(n)+φ(n−1)=J(n)` with zero initial values
`φ(−1)=φ(0)=0`. A source acts only at times zero and one with
strengths `u,v`. Derive the first three responses. Show that
canceling the second response need not cancel the third.

**Hint.** Solve for the newest field value at each step.

**Solution.** Successive substitution gives `φ(1)=u`,
`φ(2)=2au+v` and `φ(3)=(4a²−1)u+2av`. The first response is
independent of the later source. Setting `v=−2au` makes the
second response zero but leaves `φ(3)=−u`, which survives
for every nonzero first impulse.
-/

theorem delayedResponse (a u v x y z : Rat)
    (h₁ : x=u) (h₂ : y-2*a*x=v) (h₃ : z-2*a*y+x=0) :
    y = 2*a*u+v ∧ z = (4*a^2-1)*u+2*a*v ∧
    (v = -2*a*u → y=0 ∧ z = -u) := by
  grind

/-!
## Scope

The finite cutoff sum precedes any renormalization of the vacuum
energy. The charge equations assume a specified transfer between
sectors. The last problem is a discrete causal model, with no
continuum propagator or anomaly coefficient assumed.
-/

end YearFour.QuantumFields.Workshop
