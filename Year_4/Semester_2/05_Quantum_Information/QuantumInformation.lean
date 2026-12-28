import Std

/-!
**Quantum Information**

Follow the information kept and discarded by a quantum operation.

**Starting point.** A bit has two possible values. A qubit has two complex amplitudes whose squared magnitudes sum to one in a normalized pure state. A joint basis labels outcomes by pairs of bits.

**Route.** Subsystems and entanglement. Then explore operations and information measures.
-/

namespace YearFour.QuantumInformation

/-!
# 01 · What one qubit can tell us about two

Two observers share a pure state. One observer discards the second
qubit. How much information about entanglement survives in the first?
We will connect two calculations, one on the joint amplitudes and
one on a single qubit.

## A table of amplitudes

Use real amplitudes represented by exact rational numbers. Write them
as two rows `(a,b)` and `(c,d)` in the basis order `00, 01, 10, 11`.
The row identifies the first bit and the column the second. The
weight `W` is the sum of the four squares. A physical state needs
`W > 0`. Keeping the common normalization factor outside the calculation
lets us work even with states whose unit vectors have irrational entries.

A **product state** has entries `xu, xv, yu, yv` for two single-qubit
vectors `(x,y)` and `(u,v)`. A pure state that cannot be written this
way is entangled. Test the determinant `D = ad - bc`.
-/

def weight (a b c d : Rat) := a*a + b*b + c*c + d*d
def det (a b c d : Rat) := a*d - b*c

/-!
**Product test.** Every product has zero determinant. The two diagonal
products both equal `xyuv` after reordering factors. Thus even a single
nonzero determinant rules out all product decompositions.
-/

theorem productDet (x y u v : Rat) :
    det (x*u) (x*v) (y*u) (y*v) = 0 := by
  unfold det
  grind

/-!
## Discarding a qubit

To take the **partial trace**, form the dot products of the two rows.
The diagonal entries are `p = a² + b²` and `q = c² + d²`. Both
off-diagonal entries are `r = ac + bd`. For the normalized matrix,
divide each entry by `W`. Its trace is one because `p + q = W`.

The **purity** is the trace of the square of that normalized matrix.
Multiplying out the diagonal gives `(p² + 2r² + q²) / W²`. The next
definition keeps only the numerator.
-/

def purityNumerator (a b c d : Rat) :=
  (a*a + b*b)^2 + 2*(a*c + b*d)^2 + (c*c + d*d)^2

/-!
**Claim.** The determinant of the unnormalized local matrix is
`D²`. Expand `pq - r²`. The terms `a²c²` and `b²d²` cancel, leaving
`a²d² - 2abcd + b²c²`, the square of the amplitude determinant.
-/

theorem localDet (a b c d : Rat) :
    (a*a + b*b)*(c*c + d*d) - (a*c + b*d)^2 = det a b c d ^ 2 := by
  unfold det
  grind

/-!
**Purity identity.** Subtract the purity numerator from `W²`.
The squares of the diagonal entries cancel, leaving `2(pq - r²)`.
The previous calculation identifies this difference with `2D²`.
For a product state the difference vanishes.
-/

theorem purityDeficit (a b c d : Rat) :
    weight a b c d ^ 2 - purityNumerator a b c d = 2 * det a b c d ^ 2 := by
  rw [← localDet]
  unfold weight purityNumerator
  grind

/-!
## Worked example

Take equal weights on `00` and `11` with amplitudes `1,0,0,1`.
Here `D = 1` rules out a product. The local matrix has equal diagonal
entries and no off-diagonal terms. Its normalized purity is `2/4`.
The joint state is pure even though the local state is mixed.
-/

example : det 1 0 0 1 = 1 ∧ weight 1 0 0 1 = 2 ∧
    purityNumerator 1 0 0 1 = 2 := by
  unfold det weight purityNumerator
  grind

/-!
## Exercise 1. Entangle a product input

A controlled bit flip swaps the last two amplitudes. For product input
`(x,y)` and `(u,v)`, factor the output determinant. When does this
test certify entanglement?

**Hint.** Write the second row in the opposite order.

**Solution.** The rows become `(xu,xv)` and `(yv,yu)`. Subtraction
of the cross products gives `xy(u² - v²)`. Hence two nonzero control
amplitudes and unequal target probabilities give a nonzero determinant.
For equal target amplitudes the swap leaves the input unchanged.
-/

theorem controlledFlip (x y u v : Rat) :
    det (x*u) (x*v) (y*v) (y*u) = x*y*(u^2 - v^2) := by
  unfold det
  grind

/-!
## Exercise 2. Lose the relative sign

Compare `(a,0,0,d)` with `(a,0,0,-d)`. Can the first observer
distinguish their relative sign using the local matrix?

**Hint.** Inspect its off-diagonal entry before squaring the matrix.

**Solution.** In both cases the rows have disjoint support. Their
dot product vanishes, and their squared lengths are `a²` and `d²`.
Both the local matrix and its normalizing weight agree. The determinant,
however, changes sign. Local data cannot recover that sign.
-/

def localEntries (a b c d : Rat) := (a*a + b*b, a*c + b*d, c*c + d*d)

theorem hiddenSign (a d : Rat) :
    localEntries a 0 0 d = localEntries a 0 0 (-d) ∧
    weight a 0 0 d = weight a 0 0 (-d) ∧
    det a 0 0 (-d) = -det a 0 0 d := by
  unfold localEntries weight det
  simp only [Prod.mk.injEq]
  grind

/-!
## Scope

These polynomial identities treat a pure two-qubit input with rational
real amplitudes. The determinant test proved here is a sufficient witness
when it is nonzero. The calculation does not classify arbitrary mixed
inputs or implement complex conjugation.
-/

end YearFour.QuantumInformation

namespace YearFour.QuantumInformation.Course

/-!
# 02 · Which real matrices describe a qubit?

## Positivity as a geometric constraint

Use a two-dimensional real basis and normalize the trace of a
density matrix to one. Write the matrix as
`[[1+z,x],[x,1−z]]/2`. Its diagonal entries are outcome probabilities
in the chosen basis. The off-diagonal entry controls interference.
For a physical state every real vector must give a nonnegative
quadratic form.

Denote the doubled quadratic form at `(u,v)` by Q. Completing a
square gives
`(1+z)Q = ((1+z)u+xv)² + (1−x²−z²)v²`.
Indeed the mixed term on both sides is `2x(1+z)uv`, and the second
diagonal term reduces to `(1−z²)v²`. Thus for `1+z>0` the disk
`x²+z²≤1` suffices for positivity. At z = −1 the disk forces
x = 0 and Q is simply `2v²`.

The disk is also necessary. First test (1,0) to obtain z ≥ −1.
If z > −1, test `(−x,1+z)`. Its value is
`(1+z)(1−x²−z²)`, so the second factor must be nonnegative.
At z = −1, the function `Q(u,1)=2xu+2` would take negative
values for u of sufficiently large magnitude and opposite sign
to a nonzero x. In particular u = −2/x would give −2.
-/

def qForm (x z u v : Rat) := (1+z)*u^2 + 2*x*u*v + (1-z)*v^2

theorem qubitSquare (x z u v : Rat) :
    (1+z)*qForm x z u v =
      ((1+z)*u+x*v)^2 + (1-x^2-z^2)*v^2 := by
  unfold qForm
  grind

theorem diskTest (x z : Rat) (positive : ∀ u v, 0 ≤ qForm x z u v) :
    x^2 + z^2 ≤ 1 := by
  have d := positive 1 0
  have e := positive (-x) (1+z)
  unfold qForm at d e
  by_cases hz : z = -1
  · by_cases hx : x = 0
    · rw [hz, hx]
      decide +kernel
    have b := positive (-2/x) 1
    unfold qForm at b
    have cancel : (-2/x)*x = -2 := by grind
    rw [hz] at b
    have value : (1+(-1:Rat))*(-2/x)^2+2*x*(-2/x)*1+(1-(-1))*1^2 = -2 := by grind
    rw [value] at b
    exact False.elim ((by decide +kernel : ¬ (0:Rat) ≤ -2) b)
  have h : 0 < 1+z := by grind
  have k : 0 ≤ (1+z)*(1-x^2-z^2) := by grind
  by_cases hs : x^2+z^2 ≤ 1
  · exact hs
  have bad : 0 < x^2+z^2-1 := by grind
  have hh := Rat.mul_pos h bad
  grind

/-!
## Worked example

At z = 3/5, positivity permits x as large as 4/5 in magnitude.
The corresponding matrix has diagonal entries 4/5 and 1/5 and
off-diagonal entry 2/5. Its determinant is zero, marking the
boundary of the real state disk.

## Exercise 3 · Detect an impossible coherence

An experiment reports z = 0 and x = 6/5. Both diagonal probabilities
look acceptable. Find a vector disproving positivity.

**Hint.** Set the two components opposite in sign.

**Solution.** On `(1,−1)` the diagonal contribution is two and the
mixed contribution is −12/5. Hence Q is −2/5. Normalizing the
vector only scales this by a positive number, so a measurement
would acquire a negative probability.
-/

theorem impossibleState : qForm (6/5) 0 1 (-1) = -2/5 ∧
    qForm (6/5) 0 1 (-1) < 0 := by
  unfold qForm
  grind

/-!
## Scope

The polynomial test covers the real slice of the qubit state space.
A complex off-diagonal entry contributes another squared coordinate.
-/

/-!
# 03 · A measurement whose result is forgotten

## Probabilities after projection

In a real two-state system let the density matrix have diagonal
entries a and d, off-diagonal entry b and trace one. A projective
measurement in this basis reports the first state with probability
a and the second with probability d. If the record is discarded,
the output ensemble has diagonal matrix `diag(a,d)`.

Test both ensembles with a second measurement onto the unit vector
`(u,v)`. Before the first measurement its success probability is
`a u²+2buv+d v²`. Afterward the two exclusive branches contribute
`a u²` and `d v²`. Subtracting leaves `2buv`. This explains how
the unobserved measurement affects later experiments even though it
preserves both original populations.
-/

def testWeight (a b d u v : Rat) := a*u^2 + 2*b*u*v + d*v^2

theorem measurementChange (a b d u v : Rat) :
    testWeight a b d u v - testWeight a 0 d u v = 2*b*u*v := by
  unfold testWeight
  grind

/-!
## Worked example

Take a = b = d = 1/2 and test along (3/5,4/5). Originally the
probability is 49/50. Forgetting the first measurement drops it
to 1/2. The loss 12/25 comes entirely from the coherence.

## Exercise 4 · Recover the missing probability

Consider the complementary test vector `(−v,u)`. Show that the
sum of the two outcomes remains one for both ensembles.

**Hint.** Add the weights before setting b to zero.

**Solution.** The complementary cross term is `−2buv`, so the
sum reduces to `(a+d)(u²+v²)`. Trace and vector normalization make
both factors one. This proof is independent of b and therefore
covers the discarded record as well.
-/

theorem complementaryTest (a b d u v : Rat) (tr : a+d=1)
    (unit : u^2+v^2=1) :
    testWeight a b d u v + testWeight a b d (-v) u = 1 := by
  calc
    _ = (a+d)*(u^2+v^2) := by unfold testWeight; grind
    _ = _ := by rw [tr,unit]; grind

/-!
## Scope

The update assumes an ideal projective measurement and a real
probe. Keeping the outcome would instead permit conditional predictions.
-/

/-!
# 04 · The four correlations in a Bell test

## A classical assignment

Two observers each choose between two settings and report +1 or −1.
In a deterministic local model one shared instruction assigns
answers a and b to the first observer and c and d to the second.
Each observer's answers are independent of the other observer's
choice. Define the score `ac+ad+bc−bd`.

Factor the score as `a(c+d)+b(c−d)`. If c equals d, the second
term vanishes and the first is ±2. Otherwise c and d are opposites,
so the first vanishes and the second is ±2. In either case the
square is four. The formal argument obtains the same conclusion
algebraically from the squared answers.
-/

def score (a b c d : Rat) := a*(c+d)+b*(c-d)

theorem localScore (a b c d : Rat) (ha : a^2=1) (hb : b^2=1)
    (hc : c^2=1) (hd : d^2=1) : score a b c d ^ 2 = 4 := by
  calc
    _ = a^2*(c+d)^2 + b^2*(c-d)^2 + 2*a*b*(c^2-d^2) := by
      unfold score
      grind
    _ = _ := by rw [ha,hb,hc,hd]; grind

/-!
## Worked example

For a = 1, b = −1, c = 1 and d = −1, only the second term
survives. The score is −2. Averaging runs can change this value
without changing any possible individual score.

## Exercise 5 · Mix local instructions

Let p be the probability of instructions scoring +2 and the
remaining probability give −2. Find the entire possible interval
of mean scores.

**Hint.** Collect p in the expression for the expectation.

**Solution.** The mean is `2p−2(1−p)=4p−2`. For p between zero
and one this lies in [−2,2]. Every value S in that interval is
obtained by taking `p=(S+2)/4`. Thus a shared mixture of local
instructions cannot exceed two in magnitude.
-/

theorem localMixture (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) :
    -2 ≤ 2*p-2*(1-p) ∧ 2*p-2*(1-p) ≤ 2 := by grind

theorem realizeScore (s : Rat) (lo : -2 ≤ s) (hi : s ≤ 2) :
    ∃ p : Rat, 0 ≤ p ∧ p ≤ 1 ∧ 2*p-2*(1-p)=s := by
  refine ⟨(s+2)/4, ?_⟩
  grind

/-!
## Scope

The bound concerns one setting-independent distribution of local
assignments. It does not derive a quantum violation or account for
sampling errors in a finite experiment.
-/

/-!
# 05 · Two noisy bit flips in succession

## Odd error parity

A bit-flip channel applies the Pauli X operation with probability p
and leaves a qubit alone otherwise. X swaps the two basis states and
its square is the identity. Run a second independent channel of the
same kind with probability q.

The final state is flipped precisely when the first channel acted
alone or the second acted alone. Those exclusive alternatives have
probabilities `p(1−q)` and `(1−p)q`. Their sum is
`p+q−2pq`. The expectation of the sign assigned to the two
basis states is scaled by `1−2p` under a single channel, since
a flip reverses the sign. Under composition the two factors multiply.
-/

def flipProbability (p q : Rat) := p*(1-q)+(1-p)*q

theorem flipContrast (p q : Rat) :
    1-2*flipProbability p q = (1-2*p)*(1-2*q) := by
  unfold flipProbability
  grind

/-!
## Worked example

Two channels with error probability 1/10 have a combined flip
probability of 18/100. The contrast factor is `(4/5)²=16/25`.
Adding error probabilities without subtracting the double flips
would overestimate the final error.

## Exercise 6 · Is another identical channel a remedy?

Find every rational value of p for which two independent identical
channels return the input perfectly for every state.

**Hint.** Require zero probability of an odd number of flips.

**Solution.** The error probability is `2p(1−p)`. A product over
the rationals vanishes only if a factor vanishes. Thus p is zero
or one. The latter corresponds to two certain flips, which undo
each other. Neither endpoint represents genuine uncertainty.
-/

theorem repeatFlip (p : Rat) : flipProbability p p = 0 ↔ p=0 ∨ p=1 := by
  constructor
  · intro h
    unfold flipProbability at h
    have z : p*(1-p)=0 := by grind
    have k := Rat.mul_eq_zero.mp z
    grind
  · intro h
    unfold flipProbability
    grind

/-!
## Scope

The composition rule assumes independent, classical random choices
of unitary operation. Correlated or coherent errors obey other laws.
-/

/-!
# 06 · Distinguishing diagonal states through a detector

## From a response matrix to a distance

Consider two diagonal qubit states. Their probabilities for the
first basis outcome are p and q. The trace distance reduces to the
absolute difference `|p−q|`, because the other diagonal difference
is its negative and the definition takes half the sum of magnitudes.

Let a detector click with probability a for the first basis state
and b for the second. For an input of weight p its click rate is
`ap+b(1−p)`. The difference of the two rates factors as
`(a−b)(p−q)`. Both a and b lie in [0,1], so the absolute
contrast can never exceed the input distance.
-/

def click (a b p : Rat) := a*p+b*(1-p)

theorem detectorContrast (a b p q : Rat) :
    click a b p - click a b q = (a-b)*(p-q) := by
  unfold click
  grind

theorem detectorContraction (a b p q : Rat)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (click a b p - click a b q)^2 ≤ (p-q)^2 := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-a+b by grind) (show 0 ≤ 1+a-b by grind)
  have sq : 0 ≤ (p-q)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have t := Rat.mul_nonneg h sq
  rw [detectorContrast]
  grind

/-!
## Worked example

A detector with a = 9/10 and b = 1/5 retains seven tenths of the
contrast. Inputs p = 3/4 and q = 1/4 have distance 1/2. The
click distributions have distance 7/20.

## Exercise 7 · Identify a blind detector

The click rates agree for two inputs known to have different first
populations. Show that the detector cannot distinguish any pair
of diagonal states.

**Hint.** Which factor in the contrast can vanish?

**Solution.** As `p−q` is nonzero, equality forces `a−b=0`.
The click rate then reduces to a for every input weight r, so
all diagonal states yield the same statistics.
-/

theorem blindDetector (a b p q : Rat) (different : p ≠ q)
    (same : click a b p = click a b q) : ∀ r : Rat, click a b r = a := by
  have z : (a-b)*(p-q)=0 := by rw [← detectorContrast,same]; grind
  have k := Rat.mul_eq_zero.mp z
  intro r
  unfold click
  grind

/-!
## Scope

The calculation establishes contraction for a binary measurement
on commuting states. It does not address optimization over all
measurements on general quantum systems.
-/

/-!
# 07 · A circuit for reading Bell states

## Encode with a Hadamard and a controlled flip

Use the order 00, 01, 10, 11 for amplitudes. A Hadamard operation
on the first qubit replaces the pair (a,c) by their sum and
difference divided by √2 and does the same to (b,d). A subsequent
controlled flip exchanges the last two components. The combined
output is `(a+c,b+d,b−d,a−c)/√2`.

For input 00 the two surviving amplitudes have equal sign on 00
and 11. Input 10 reverses the second sign. Input 01 gives equal
amplitudes on 01 and 10, while 11 gives opposite signs on those
positions. Thus the input bits label the sign and the parity of
the two output basis states. The factor √2 is common. The sum
of the four squared numerators equals twice the input weight by
pairing each sum with its corresponding difference.
-/

def bellNumerators (a b c d : Rat) := (a+c,b+d,b-d,a-c)

theorem bellTable :
    bellNumerators 1 0 0 0 = (1,0,0,1) ∧
    bellNumerators 0 1 0 0 = (0,1,1,0) ∧
    bellNumerators 0 0 1 0 = (1,0,0,-1) ∧
    bellNumerators 0 0 0 1 = (0,1,-1,0) := by
  simp only [bellNumerators, Prod.mk.injEq]
  grind

theorem bellWeights (a b c d : Rat) :
    (a+c)^2+(b+d)^2+(b-d)^2+(a-c)^2 = 2*(a^2+b^2+c^2+d^2) := by grind

/-!
## Worked example

The incoming Bell state with opposite signs on 01 and 10 becomes
the basis state 11 after applying the inverse circuit. A basis
measurement after decoding therefore reads both labels in one run.

## Exercise 8 · Prove that decoding works on superpositions

Construct the inverse in the correct gate order and verify it on
arbitrary real amplitudes, keeping both √2 factors outside.

**Hint.** Undo the permutation before taking sums and differences.

**Solution.** For incoming numerators `(p,q,r,s)`, swap the final
pair, then take `(p+s,q+r,p−s,q−r)`. Substitution of the encoding
returns `(2a,2b,2c,2d)`. Dividing by the combined normalization
of two restores the input. This also verifies every basis case
without measuring intermediate states.
-/

def bellInverse (p q r s : Rat) := (p+s,q+r,p-s,q-r)

theorem decodeBell (a b c d : Rat) :
    bellInverse (a+c) (b+d) (b-d) (a-c) = (2*a,2*b,2*c,2*d) := by
  simp only [bellInverse, Prod.mk.injEq]
  grind

/-!
## Scope

The circuit assumes ideal gates and coherent control. Rational
amplitudes suffice for the unnormalized algebra. The physical
normalization includes the common square-root factors.
-/

/-!
# 08 · Relaxation and the information carried away

## A two-state environment

A qubit has ground state 0 and excited state 1. Attach an environment
initially in its ground state. Leave 00 fixed and send 10 to
`c|10⟩+s|01⟩`, with real c and s satisfying `c²+s²=1`.
The first bit labels the qubit. The parameter s is the amplitude
for transferring the excitation to the environment.

For a qubit with amplitudes a and b, the environment-zero column
of the joint amplitude table is `(a,cb)`. The environment-one
column is `(sb,0)`. Forgetting the environment adds the two column
outer products. The output populations are `a²+s²b²` and `c²b²`
and the coherence is `cab`. Their trace equals the input weight.
Moreover the determinant is `s²c²b⁴`, since the term `a²c²b²`
cancels the square of the coherence. Partial decay can therefore
make a pure input mixed.
-/

theorem decayTrace (a b c s : Rat) (unit : c^2+s^2=1) :
    (a^2+s^2*b^2) + c^2*b^2 = a^2+b^2 := by
  have h := congrArg (fun z => z*b^2) unit
  grind

theorem decayDet (a b c s : Rat) :
    (a^2+s^2*b^2)*(c^2*b^2) - (c*a*b)^2 = s^2*c^2*b^4 := by grind

/-!
## Worked example

Take a = 0, b = 1, c = 3/5 and s = 4/5. The final excitation
probability is 9/25. The environment carries the remaining 16/25.
The reduced matrix is diagonal, with determinant 144/625.

## Exercise 9 · Pass through two fresh environments

The second interaction has amplitudes d and t with `d²+t²=1`.
Find the total deposited population and verify conservation.

**Hint.** The second environment can receive only the excitation
that survived the first interaction.

**Solution.** The first deposit is `s²b²` and the second is
`t²c²b²`. The remaining excitation is `d²c²b²`. The last two
quantities sum to `c²b²`, and adding the first restores `b²`.
The effective survival probability is the product of the two
individual survival probabilities.
-/

theorem successiveDecay (b c s d t : Rat) (firstStep : c^2+s^2=1)
    (secondStep : d^2+t^2=1) :
    s^2*b^2 + t^2*c^2*b^2 + d^2*c^2*b^2 = b^2 := by
  have h := congrArg (fun z => z*b^2) firstStep
  have k := congrArg (fun z => z*c^2*b^2) secondStep
  grind

/-!
## Scope

The model assumes a ground-state environment for each interaction.
Feedback from a previously excited environment can repopulate the
qubit and would require a different calculation.
-/

end YearFour.QuantumInformation.Course

namespace YearFour.QuantumInformation.Workshop

/-!
# 09 · Workshop · Certifying gates and comparing pure states

Order amplitudes as `00,01,10,11` with the first bit on the left.
A controlled bit flip exchanges two of these amplitudes and fixes
the other two. A permutation on basis labels also determines the
linear gate on a superposition.

## Worked example

Let the first bit control a flip of the second. The input label 10
becomes 11, while 01 stays 01. A general vector `(a,b,c,d)` therefore
becomes `(a,b,d,c)`. With roles reversed it becomes `(a,d,c,b)`.

## Exercise 10 · Reverse the control by changing bases

Apply a Hadamard gate on each wire, a flip controlled by the first
wire, then a Hadamard on each wire again. Prove that the result is a
flip controlled by the second wire. Use the single-wire Hadamard with
rows `(1,1)` and `(1,−1)` divided by `√2`.

**Hint.** On the pair of wires the two square roots combine to give
a factor of one half.

**Solution.** The four unscaled outputs after the first pair of
Hadamards are `a+b+c+d`, `a−b+c−d`, `a+b−c−d` and `a−b−c+d`.
Swap the last two. Forming the same four signed sums again gives
`(4a,4d,4c,4b)`. The scale factor is `1/4`, leaving precisely
the required permutation.
-/

abbrev Ket := Rat × Rat × Rat × Rat

def bothH : Ket → Ket
  | (a,b,c,d) =>
    ((a+b+c+d)/2,(a-b+c-d)/2,(a+b-c-d)/2,(a-b-c+d)/2)

def firstControls : Ket → Ket
  | (a,b,c,d) => (a,b,d,c)

def secondControls : Ket → Ket
  | (a,b,c,d) => (a,d,c,b)

theorem reverseControl (a b c d : Rat) :
    bothH (firstControls (bothH (a,b,c,d))) =
      secondControls (a,b,c,d) := by
  simp only [bothH, firstControls, secondControls, Prod.mk.injEq]
  grind

/-!
## Exercise 11 · Exchange both wires

Build an exact swap by alternating three controlled flips, starting
with a flip controlled by the first wire. Track the amplitudes of
both unequal labels and verify that equal labels return unchanged.

**Hint.** The middle gate has its control on the second wire.

**Solution.** Starting at `(a,b,c,d)`, the first gate gives
`(a,b,d,c)`. The second exchanges positions 01 and 11 to give
`(a,c,d,b)`. The last exchanges 10 and 11, giving `(a,c,b,d)`.
Thus the two unequal labels trade places and the equal labels keep
their amplitudes. This remains true on entangled inputs.
-/

theorem swapWires (a b c d : Rat) :
    firstControls (secondControls (firstControls (a,b,c,d))) =
    (a,c,b,d) := by
  rfl

/-!
## Exercise 12 · Relate overlap to distance

Two real pure qubits have unit coefficient vectors `(a,b)` and
`(c,d)`. Their fidelity F is the absolute inner product. Show that
the squared trace distance D² equals `1−F²`. For a traceless symmetric
matrix with rows `(p,q)` and `(q,−p)`, use the squared half trace
norm `p²+q²`.

**Hint.** Subtract the two rank-one projectors and read off p and q.

**Solution.** The first row of the difference is
`(a²−c²,ab−cd)`. Unit lengths give trace zero. Add the square of
the inner product to `p²+q²` and expand. Mixed terms cancel and
the result is `a²(a²+b²)+c²(c²+d²)+a²c²+b²d²−2a²c²`.
Substitute the unit lengths and `b²d²=(1−a²)(1−c²)` to obtain one.
-/

theorem pureDistance (a b c d : Rat) (x : a^2+b^2=1)
    (y : c^2+d^2=1) :
    (a^2-c^2)^2+(a*b-c*d)^2+(a*c+b*d)^2=1 := by
  have h := congrArg (fun t => a^2*t) x
  have k := congrArg (fun t => c^2*t) y
  have u := congrArg (fun t => t*d^2) x
  have v := congrArg (fun t => t*(1-a^2)) y
  grind

/-!
## Scope

The circuit proofs use rational amplitudes and ideal gates. The
distance formula uses the two-dimensional trace norm as an input.
No device noise or state-preparation uncertainty is modeled.
-/

end YearFour.QuantumInformation.Workshop
