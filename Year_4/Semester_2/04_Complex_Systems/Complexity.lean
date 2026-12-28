import Std

/-!
**Complex Systems**

Derive global behaviour from local update rules.

**Starting point.** A graph consists of vertices joined by edges. A state records values at the vertices. An update rule maps the current state to the next. Specify whether the updates occur simultaneously.

**Route.** Networks and motion. Then explore collective behaviour and repeated interactions.
-/

namespace YearFour.Complexity

/-!
# 01 · Traffic waves on a ring

A driver advances one space. A gap travels backwards. How can a direction
emerge that no driver follows? A short circular road lets us answer this
question exactly and test which observations survive a change of scale.

## A graph with a local rule

Represent road cells by vertices. An arrow from one vertex to the next
specifies an allowed move. Close the chain by drawing an arrow from the
last vertex to the first. Each vertex has one incoming and one outgoing
edge. Each cell contains zero or one car.

Time advances in ticks. A car moves if the next cell was empty **at the
start of the tick**. All decisions use the same snapshot. This is a
cellular automaton, a system whose cells apply the same local update in
parallel. Sequential updates could let a second car enter a cell just
vacated during the tick and would define a different model.

The **current** on an edge is the number of cars crossing it in one tick.
At a cell, add the incoming current to the old occupation and subtract
the outgoing current. The three inputs below are left neighbour, centre
and right neighbour, in the direction of traffic.
-/

def current (x y : Nat) : Nat := if x = 1 ∧ y = 0 then 1 else 0

def update (l c r : Nat) : Nat := c + current l c - current c r

/-!
**Lemma.** An outgoing current never exceeds the starting occupation.

**Proof.** In the moving case the starting cell has one car and sends
one. Otherwise the current is zero. This also rules out any loss of
information from subtraction on natural numbers.
-/

theorem available (x y : Nat) : current x y ≤ x := by
  unfold current
  split <;> omega

/-!
**Theorem.** The new occupation plus the outgoing current equals the old
occupation plus the incoming current. Moreover, a cell that starts with at
most one car still holds at most one.

**Proof.** The lemma bounds the amount subtracted by the old occupation,
so adding it back recovers the full sum. If the centre starts empty,
departures vanish and at most one car enters. If it starts occupied, no
car can enter. The occupant either stays or leaves. These cases exhaust
the two allowed occupations.
-/

theorem balance (l c r : Nat) :
    update l c r + current c r = c + current l c := by
  have h := available c r
  unfold update
  omega

theorem exclusion (l c r : Nat) (hc : c ≤ 1) : update l c r ≤ 1 := by
  unfold update current
  split <;> split <;> omega

/-!
## From one cell to a conserved quantity

Name the four cells `a, b, c, d` in road order. The last cell feeds the
first. A **configuration** records all four occupations. Its total count
is an observable, a single number extracted from the full state. The
density is this count divided by four, interpreted as a fraction.
-/

structure Road where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def tick (s : Road) : Road :=
  ⟨update s.d s.a s.b, update s.a s.b s.c,
   update s.b s.c s.d, update s.c s.d s.a⟩

def count (s : Road) : Nat := s.a + s.b + s.c + s.d

def moves (s : Road) : Nat :=
  current s.a s.b + current s.b s.c + current s.c s.d + current s.d s.a

/-!
**Theorem.** A tick conserves the number of cars.

**Proof.** Write the balance identity once per cell. The current from
`a` to `b` occurs on the left at `a` and on the right at `b`. The same
cancellation holds for the next two edges and for the closing edge from
`d` to `a`. After adding the four equations, subtract this common sum of
currents. Only the two total occupations remain.
-/

theorem conservation (s : Road) : count (tick s) = count s := by
  have ha := balance s.d s.a s.b
  have hb := balance s.a s.b s.c
  have hc := balance s.b s.c s.d
  have hd := balance s.c s.d s.a
  change update s.d s.a s.b + update s.a s.b s.c +
         update s.b s.c s.d + update s.c s.d s.a = s.a + s.b + s.c + s.d
  omega

/-!
**Example.** Write `1100` for two neighbouring cars followed by two empty
cells. Only the second car can move. The new state is `1010`. Now both
cars can move. Two configurations at the same density have different
currents because the order of neighbours matters.
-/

theorem sameDensityDifferentFlow :
    tick ⟨1,1,0,0⟩ = ⟨1,0,1,0⟩ ∧
    count ⟨1,1,0,0⟩ = count ⟨1,0,1,0⟩ ∧
    moves ⟨1,1,0,0⟩ = 1 ∧ moves ⟨1,0,1,0⟩ = 2 := by decide

/-!
## Exercise 1. Measure the velocity of a hole

Start at `1110`. Find the next four states and the velocity of the empty
cell in units of cells per tick. Take the direction of cars as positive.

**Hint.** Only the car immediately behind the gap can move.

**Solution.** The gap moves from `d` to `c`, then to `b`, then to `a`,
then back to `d`. The states are `1101`, `1011`, `0111` and `1110`.
Each displacement is one cell backwards, including the wrap. The hole
has velocity minus one even though each moving car travels forward.
-/

theorem backwardWave :
    tick ⟨1,1,1,0⟩ = ⟨1,1,0,1⟩ ∧ tick ⟨1,1,0,1⟩ = ⟨1,0,1,1⟩ ∧
    tick ⟨1,0,1,1⟩ = ⟨0,1,1,1⟩ ∧ tick ⟨0,1,1,1⟩ = ⟨1,1,1,0⟩ := by
  decide

/-!
## Exercise 2. Certify a long simulation

Prove that the total occupation after any number of ticks equals its
initial value. Do this without enumerating configurations.

**Hint.** Define a run of length `n + 1` as one more tick after a run of
length `n`.

**Solution.** Zero steps leave the state unchanged. Assume the claim after
`n` steps. One more application of conservation leaves the count at its
value after `n` steps, which equals the initial count by the assumption.
Induction completes the proof.
-/

def evolve (s : Road) : Nat → Road
  | 0 => s
  | n + 1 => tick (evolve s n)

theorem invariant (s : Road) (n : Nat) : count (evolve s n) = count s := by
  induction n with
  | zero => rfl
  | succ n ih => exact (conservation (evolve s n)).trans ih

/-!
## Workshop

To audit a simulator, first log the count and the number of moves on each
tick. The count detects disappearing cars. The `1100` example separately
tests the update order. An accidental sequential update can conserve
the count while producing the wrong next state.

## Scope

Physical interpretations use binary occupations, a closed four-cell road,
unit speeds and synchronous motion. The balance identity holds on any
single cell. The machine-checked global results use four cells. Long roads,
random braking and open boundaries require additional models.
-/

end YearFour.Complexity

namespace YearFour.Complexity.Course

/-!
# 02 · Can all vertices have the same degree?

Consider a network of identical sensors. Each sensor must speak directly
to exactly three others. Can seventeen sensors satisfy the specification
without a sensor talking to itself?

## Count endpoints

A simple undirected graph consists of vertices and unordered pairs of
distinct vertices called edges. No pair occurs twice. A vertex's degree
counts the edges touching it. A graph is **regular of degree k** if
each vertex has exactly `k` neighbours.

**Theorem.** A regular graph with odd degree has an even number of
vertices.

**Proof.** Count the incidences between edges and vertices. The vertex
count gives `nk`. The edge count gives `2m` because each edge has two
distinct endpoints. Write an odd degree as `2j + 1`. Expanding
`n(2j + 1) = 2m` gives `n = 2(m − nj)`. In Lean the incidence equation
also ensures that the indicated subtraction does not truncate.
-/

theorem oddDegree (n j m : Nat) (h : n * (2 * j + 1) = 2 * m) :
    ∃ t : Nat, n = 2 * t := by
  have he : 2 * (n * j) + n = 2 * m := by
    rw [← h]
    grind
  exact ⟨m - n * j, by omega⟩

/-!
## Worked example

Seventeen sensors of degree three would give 51 incidences, impossible
because every cable adds two. For eighteen sensors, place them on a
circle, join consecutive sensors and add the nine opposite pairs. Each
vertex now has its two ring neighbours and exactly one opposite.

## Exercise 3 · Reject an impossible design

A designer requests degree five on eleven vertices. Prove impossibility.
Then specify a construction for twelve vertices using offsets around a
circle and compute its edge count.

**Hint.** Separate paired offsets from the one offset equal to its own
negative modulo twelve.

**Solution.** Eleven times five is odd. On twelve vertices take offsets
`+1, −1, +2, −2, 6` modulo twelve. They are distinct, nonzero and closed
under negation. The opposite offset, six, contributes one neighbour.
The 60 incidences make 30 edges.
-/

def ringNeighbours (v : Nat) : List Nat :=
  [1, 11, 2, 10, 6].map (fun d => (v + d) % 12)

theorem designCheck :
    (∀ m : Nat, 11 * 5 ≠ 2 * m) ∧ (12 * 5 : Nat) = 2 * 30 ∧
    (∀ i : Fin 12, (ringNeighbours i.val).Nodup ∧ i.val ∉ ringNeighbours i.val) := by
  refine ⟨by omega, by decide, ?_⟩
  decide +kernel

/-!
## Scope

The general argument assumes the incidence equation, obtained above by
counting. The finite check tests distinct non-self neighbours at all
twelve locations. Regularity by itself gives no guarantee of connectivity.

# 03 · Short paths and local clusters

Two laboratories on opposite sides of a campus share a direct radio
link. One new edge can shorten distant routes without producing a
single new triangle. We need distinct observables for those effects.

## A certificate of distance

A path is a sequence of adjacent vertices. Its length counts edges.
A triangle is a set of three mutually adjacent vertices. Local clustering
at a vertex with at least two neighbours is the fraction of possible
neighbour pairs joined by an edge.

Give each vertex a natural-number label. Suppose moving along an edge
can increase the label by at most one. For undirected edges apply the
test in both directions.

**Theorem.** A path of length `n` ends at a label at most its initial
label plus `n`.

**Proof.** At zero edges the labels coincide. If the bound holds after
`n` edges, moving once increases the label by at most one. Adding this
to the inductive bound proves the next case. Reading off labels along
a walk turns the graph problem into a statement about a sequence.
-/

theorem pathBound (label : Nat → Nat)
    (step : ∀ i, label (i + 1) ≤ label i + 1) (n : Nat) :
    label n ≤ label 0 + n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := step n
    omega

/-!
## Worked example

On a six-cycle label the vertices in circular order `0,1,2,3,2,1`.
Each edge obeys the bound. Any route from label zero to label three
needs at least three edges. Walking clockwise achieves three, certifying
optimality. In breadth-first search these layers arise by processing
all vertices at one distance before exploring the next distance.

## Exercise 4 · An edge without a triangle

Join the vertices numbered zero and three in the six-cycle. Find the new
distance between them. Does the added edge create a triangle? Use ordinal
vertex numbers, rather than distance labels, for the neighbour lists.

**Hint.** A new triangle would need a common old neighbour.

**Solution.** One edge now suffices and zero cannot join distinct
vertices. The old neighbours of zero are one and five. Those of three
are two and four. Their intersection is empty. Thus the new edge
shortens the route by two and the triangle count stays zero.
-/

theorem commonNeighbour :
    (3 - 1 : Nat) = 2 ∧
    (∀ v : Nat, (v = 1 ∨ v = 5) → ¬ (v = 2 ∨ v = 4)) := by
  refine ⟨by decide, ?_⟩
  intro v
  omega

/-!
## Scope

Lean proves the label bound and the finite intersection calculation.
The six-cycle argument concerns one pair of vertices. A characteristic
path length would average over all pairs under a specified convention
for disconnected graphs.

# 04 · Why following an edge favours hubs

A survey chooses a person uniformly, then asks about their contacts.
A different survey samples one endpoint uniformly from all the edges.
These procedures give different weights to highly connected people.

## Build the sampling space

Give a vertex one ticket for each incident edge. With `m` undirected
edges there are `2m` tickets. A vertex of degree `d` then receives
probability `d/(2m)` when `m > 0`. This is also a rule for growing a
network by preferential attachment.

**Theorem.** When a new vertex adds one edge to an old vertex, the old
vertex gains one ticket, the new vertex gets one ticket and the ticket
count remains twice the edge count.

**Proof.** Write the old total as `d + rest = 2m`. The new sum is
`(d+1) + rest + 1 = 2m + 2 = 2(m+1)`. The tickets for all other
vertices remain unchanged.
-/

theorem attachment (d rest m : Nat) (h : d + rest = 2 * m) :
    (d + 1) + rest + 1 = 2 * (m + 1) := by omega

/-!
## Worked example

A star with five leaves has six vertices. A uniform vertex draw finds
the hub with probability `1/6`. Five of its ten edge endpoints belong
to the hub, so an endpoint draw finds it with probability `1/2`. The
change occurs in the sampling, even before the network grows.

## Exercise 5 · Does the hub always gain share?

Attach one new leaf to the hub or instead to an old leaf. Compute both
new hub shares. Prove a criterion for the chosen vertex's share to rise.

**Hint.** Compare `(d+1)/(2m+2)` with `d/(2m)` by multiplying by
positive denominators.

**Solution.** The shares are `6/12` and `5/12` respectively. In general
the cross-products are `2md + 2m` and `2md + 2d`. The first is greater
precisely when `d < m`. The hub already touches every edge, so keeping
all new edges cannot lift it above one half.
-/

theorem shareCriterion (d m : Nat) :
    d * (2 * m + 2) < (d + 1) * (2 * m) ↔ d < m := by
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

theorem starShares : (6 / 12 : Rat) = 1 / 2 ∧ (5 / 12 : Rat) < 1 / 2 := by
  decide +kernel

/-!
## Scope

The fraction comparison needs a positive old edge count. These one-step
identities do not establish a power law or identify the mechanism that
produced an observed network.

# 05 · A stationary island in a cellular automaton

A square island of living cells survives unchanged in an otherwise empty
plane. Does its survival depend on the size of the plane?

## Reduce the plane to local counts

Use a square lattice and the eight nearest surrounding sites, including
diagonals. Compute the next state everywhere from the same old grid. A
live cell survives with two or three live neighbours. An empty cell
becomes live with exactly three. The rule below returns a Boolean value.

**Lemma.** An empty cell with at most two live neighbours remains empty.
A live cell with three neighbours survives.

**Proof.** The first hypothesis excludes the only birth count. The
second satisfies the survival rule directly.
-/

def nextCell (alive : Bool) (n : Nat) : Bool :=
  decide (n = 3 ∨ (alive = true ∧ n = 2))

theorem quietBorder (n : Nat) (h : n ≤ 2) : nextCell false n = false := by
  have hne : n ≠ 3 := by omega
  simp [nextCell, hne]

theorem liveCorner : nextCell true 3 = true := by decide

/-!
## Worked example

In a solid two-by-two square each living site sees the other three.
An exterior site sees at most one row or one column of the square, hence
at most two cells. The two local statements imply that the square is a
fixed point on the unbounded lattice.

## Exercise 6 · Remove a corner

Erase one corner from this square. What is the next state? Check every
site in a four-by-four patch with the original square in its centre.

**Hint.** The three remaining cells are mutually adjacent. Place the
square at coordinate values one and two in each direction.

**Solution.** Each survivor has two neighbours. The missing corner
has three and is born. Exterior sites have at most two, since removing
a cell cannot increase their neighbour count. The original square is
restored in one tick. The code sums the contributions of the three
initial sites. It excludes a site's own contribution.
-/

def touches (x y a b : Nat) : Nat :=
  if x ≤ a + 1 ∧ a ≤ x + 1 ∧ y ≤ b + 1 ∧ b ≤ y + 1 ∧ (x ≠ a ∨ y ≠ b)
  then 1 else 0

def cornerTick (x y : Nat) : Bool :=
  nextCell (decide ((x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
    (touches x y 1 1 + touches x y 1 2 + touches x y 2 1)

set_option maxRecDepth 4096 in
theorem repairedBlock : ∀ i j : Fin 4,
    cornerTick i.val j.val =
    decide ((i.val = 1 ∨ i.val = 2) ∧ (j.val = 1 ∨ j.val = 2)) := by
  decide +kernel

/-!
## Scope

The finite computation includes the one-cell halo. Beyond it all
neighbour counts are zero by distance. A small torus with wrapped edges
could identify distinct neighbours and requires a different count.

# 06 · Diffusion without loss of material

Two well-mixed compartments exchange dye through a porous divider.
The total amount should be constant even when the concentration contrast
changes rapidly. A discrete update exposes both effects.

## One exchange step

Use equal unit volumes. At each tick transfer a fraction `r` of each
compartment to the other simultaneously. The left amount becomes
`(1−r)x + ry` and the right becomes `(1−r)y + rx`. Choose rational
amounts and `0 ≤ r ≤ 1` for a physical mixing step.

**Theorem.** The total remains `x+y` and the signed contrast becomes
`(1−2r)(x−y)`.

**Proof.** Add the two updates. The amount sent from each side is
added to its neighbour and cancels from the total. Subtract the second
update from the first. Collecting the coefficients of `x` and `y`
leaves `1−2r` and its negative.
-/

def mix (r x y : Rat) : Rat := (1 - r) * x + r * y

theorem massAndContrast (r x y : Rat) :
    mix r x y + mix r y x = x + y ∧
    mix r x y - mix r y x = (1 - 2 * r) * (x - y) := by
  unfold mix
  constructor <;> grind

/-!
## Worked example

With 10 units on the left, 2 on the right and `r = 1/4`, the next
amounts are 8 and 4. The contrast halves from 8 to 4. A second step
gives 7 and 5. Equal amounts are a fixed point because both flows agree.

## Exercise 7 · A numerical warning

Take `r = 3/4`. Starting again from 10 and 2, find the next two states.
Explain why checking only the total would miss the change in behaviour.

**Hint.** Inspect the sign of the contrast multiplier.

**Solution.** The factor is `−1/2`. The amounts are first 4 and 8,
then 7 and 5. Both totals are 12, but the leading side alternates.
This is possible for the discrete swap rule. A model intended to mimic
monotone relaxation should avoid reversing the contrast.
-/

theorem oscillatingMix :
    mix (3/4) 10 2 = 4 ∧ mix (3/4) 2 10 = 8 ∧
    mix (3/4) 4 8 = 7 ∧ mix (3/4) 8 4 = 5 := by
  unfold mix
  decide +kernel

/-!
## Scope

The identities cover a single equal-volume exchange. A continuum
diffusion equation also needs distances, time units, a flux law and
boundary conditions. No convergence to such an equation is assumed here.

# 07 · A sandpile with an open boundary

A pile can lose grains during an avalanche even if every interior
toppling transfers exactly as much as it removes. Keep a second ledger
for grains that leave the grid.

## One local event

A site holding at least four grains sends one grain in each cardinal
direction. Let `k` count the directions that remain inside the grid,
with `0 ≤ k ≤ 4`. The receiving sites jointly gain `k`, and the sink
outside the grid gains `4−k`.

**Theorem.** The sum of grains in the grid and in the sink is unchanged
by a legal toppling.

**Proof.** The active site loses four. Other sites and the sink jointly
gain `k + (4−k) = 4`. The guards ensure that both subtractions are
exact in natural numbers.
-/

theorem grainLedger (h others lost k : Nat) (enough : 4 ≤ h) (inside : k ≤ 4) :
    (h - 4) + (others + k) + (lost + (4 - k)) = h + others + lost := by
  omega

/-!
## Worked example

A corner of a large square has two neighbours inside. Toppling five
grains there leaves one, sends two to neighbours and loses two. A
non-corner boundary site would lose one. Recording the location of
topplings explains why avalanche size alone fails to predict loss.

## Exercise 8 · Reconstruct a missing count

A log reports seven topplings, three in the interior, and six grains
lost. Every remaining event took place at a corner or a non-corner edge.
How many were at corners?

**Hint.** Count non-interior events once, then count corner events a
second time to obtain the losses.

**Solution.** Four events occurred on the boundary. They account for
four losses plus one additional loss per corner. The two remaining
losses therefore identify two corner and two edge events. The equations
determine the counts uniquely.
-/

theorem reconstruct (c e : Nat) (events : 3 + c + e = 7)
    (loss : 2 * c + e = 6) : c = 2 ∧ e = 2 := by omega

/-!
## Scope

The reconstruction assumes a square at least three cells wide and no
grain additions during the recorded events. Conservation alone gives
neither the duration distribution nor a critical exponent.

# 08 · Selection through survival and reproduction

A strain leaves more offspring per survivor but fewer individuals
survive to reproduce. Predicting its frequency from offspring counts
alone confuses two stages of selection.

## Compare shares without dividing

Begin with positive counts `a` and `b`. Multiply them by nonnegative
net factors `u` and `v` to obtain the next cohort. A net factor may be
a survival fraction times a fertility rate. Use a common integer scale
for both factors. The scale cancels in a ratio.

**Identity.** The cross-product difference for comparing the new share
of the first group with its old share is `ab(u−v)`.

**Proof.** Cross-multiply `au/(au+bv)` and `a/(a+b)`, assuming the new
total is positive. Both products contain `a²u`, which cancels. What
remains is `abu−abv`. Since both initial counts are positive, the
direction of change follows the difference in net factors.
-/

theorem cohortComparison (a b u v : Int) :
    a * u * (a + b) - a * (a * u + b * v) = a * b * (u - v) := by
  grind

/-!
## Worked example

With equal starting counts, a survival fraction of one half and four
offspring gives a net factor of two. A survival fraction of one and
three offspring gives a net factor of three. The first group's share
falls from one half to two fifths despite higher fertility.

## Exercise 9 · Find the survival threshold

Suppose the first group produces five offspring per survivor and the
second group has a net factor of three. Survival of the first group is
measured in whole percentage points. What is the first value that
increases its share?

**Hint.** Multiply both net factors by one hundred.

**Solution.** The scaled comparison is `5s > 300`. At 60 percent the
two factors tie. The smallest integer strictly above the tie is 61.
-/

theorem survivalThreshold (s : Nat) : 300 < 5 * s ↔ 61 ≤ s := by omega

/-!
## Scope

The derivation compares deterministic cohort weights. Small populations,
random recruitment, mutation and interactions between neighbours can
change the observed outcome of a single generation.

# 09 · Cooperation when encounters repeat

Two agents can share a resource or take it for themselves. A tempting
first move can cost future opportunities if the partner remembers it.

## Fix the payoffs and the strategies

Score one agent's return. Mutual sharing earns three per round and
mutual taking earns one. Taking from a sharing partner earns five while
that partner earns zero. A responsive partner shares initially and then
copies the other agent's last action.

**Theorem.** Against this partner, sharing every round earns more than
taking every round exactly when the encounter lasts at least three
rounds.

**Proof.** With `m` additional rounds after the first, sharing returns
`3(m+1)`. Constant taking earns five initially, then one per additional
round. The difference is `2m−2`, positive exactly for `m ≥ 2`.
-/

def sharing (m : Nat) := 3 * (m + 1)
def taking (m : Nat) := 5 + m

theorem repeatedChoice (m : Nat) : taking m < sharing m ↔ 2 ≤ m := by
  unfold taking sharing
  omega

/-!
## Worked example

Two rounds give six for either constant strategy. Four rounds give
twelve for sharing and eight for taking. The memory of a fixed partner
changes the reward even though the one-round payoff table stays fixed.

## Exercise 10 · Reshuffle after each round

Four rounds are played against four new responsive partners who have
no history. Compare the two constant strategies. Find the gain from
reshuffling for the constant taker over any positive number of rounds.

**Hint.** Every new partner behaves as in the first round.

**Solution.** Sharing gives twelve again. Taking gives twenty instead
of eight. Over `m+1` rounds the taker earns `5(m+1)` instead of `5+m`,
a gain of `4m`. A simulation that reshuffles agents must specify whether
their memories are partner-specific.
-/

theorem newPartners (m : Nat) : 5 * (m + 1) = taking m + 4 * m := by
  unfold taking
  omega

theorem fourRounds : sharing 3 = 12 ∧ taking 3 = 8 ∧ (5 * 4 : Nat) = 20 := by
  decide

/-!
## Scope

Only two constant strategies and one response rule are compared.
A player who knows the final round can deviate on that round, so the
comparison does not prove optimality among all strategies.
-/

end YearFour.Complexity.Course

namespace YearFour.Complexity.Workshop

/-!
# 10 · Workshop on small systems that expose large effects

A tiny example lets us separate a structural effect from sampling
noise. Before simulating a large ensemble, count the outcomes of
a small one and record what the boundary does.

**Worked example.** In a simple graph on three labelled vertices,
three unordered pairs can carry an edge. If each edge is independently
present or absent with equal probability, the eight outcomes have
equal weight. Exactly one has no edges and one is complete.
-/

theorem threePairCount : 2^3 = 1 + 3 + 3 + (1 : Nat) := by
  decide

/-!
## Exercise 11 · Hold the expected edge count fixed

On these vertices compare a uniformly chosen two-edge graph with
a graph whose edges appear independently with probability `2/3`.
Calculate the mean edge count and probability of connectivity in
each model.

**Hint.** A pair of distinct edges on three vertices always shares
a vertex. Give each present edge weight two and each absent edge
weight one in the independent model.

**Solution.** A two-edge graph is always a spanning path, so its
count is two and connectivity probability one. In the other model
the weights for zero through three edges are `1, 3×2, 3×4, 8`.
They total 27. Their count-weighted sum is 54, again giving mean
two. Connectivity requires at least two edges. Its probability is
`(12+8)/27 = 20/27`. Matching means leaves different fluctuations.
-/

def edgeCounts : List Nat :=
  [0,1].flatMap fun a =>
    [0,1].flatMap fun b =>
      [0,1].map fun c => a+b+c

def totals (weight : Nat → Nat) :=
  ((edgeCounts.map weight).sum,
   (edgeCounts.map fun k => k*weight k).sum,
   ((edgeCounts.filter fun k => 2 ≤ k).map weight).sum)

theorem threeVertexLaws :
    totals (fun k => if k = 2 then 1 else 0) = (3,6,3) ∧
    totals (fun k => 2^k) = (27,54,20) ∧
    (6/3 : Rat) = 2 ∧ (54/27 : Rat) = 2 ∧
    (3/3 : Rat) = 1 ∧ (20/27 : Rat) < 1 := by
  decide +kernel

/-!
## Exercise 12 · Measure the cost of a queue

Run breadth-first search from the hub of a star with `n` leaves.
After the hub is removed, enqueue the leaves. Count the element
moves needed to remove all leaves from the front of a packed array
that shifts its remaining entries after every removal.

**Hint.** Removing the first of `n+1` entries shifts exactly `n`.

**Solution.** Write `M(n)` for the number of moves. An empty queue
costs zero. The first removal leaves an ordinary queue of length
`n`, so `M(n+1)=M(n)+n`. Inductively, if `2M(n)=n(n−1)` then
`2M(n+1)=n(n−1)+2n=n(n+1)`. This quadratic cost occurs even on
a tree. A queue with a moving head index avoids these shifts.
-/

def moves : Nat → Nat
  | 0 => 0
  | n+1 => moves n + n

theorem shiftCost (n : Nat) : 2*moves n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moves]
    grind

/-!
## Exercise 13 · Locate a boundary artifact

A binary row `(a,b,c)` is scanned by assigning the index
`4L+2C+R` to a neighborhood with left, center and right entries
`L,C,R`. Compute the three indices with zero padding and on a
ring. For which inputs do both scans agree everywhere?

**Hint.** Only the first and last windows can cross the boundary.

**Solution.** Padding gives `(2a+b,4a+2b+c,4b+2c)`. Wrapping
adds `4c` at the left and `a` at the right. Equality forces
`c=0` and `a=0`, and those values suffice for any middle entry.
For `(1,0,1)` the scans are `(2,5,2)` and `(6,5,3)`.
-/

def padded (a b c : Nat) := (2*a+b, 4*a+2*b+c, 4*b+2*c)
def wrapped (a b c : Nat) := (4*c+2*a+b, 4*a+2*b+c, 4*b+2*c+a)

theorem boundaryAgreement (a b c : Nat) :
    padded a b c = wrapped a b c ↔ a = 0 ∧ c = 0 := by
  constructor
  · intro h
    have left := congrArg Prod.fst h
    have right := congrArg (fun z => z.2.2) h
    simp [padded, wrapped] at left right
    omega
  · rintro ⟨rfl, rfl⟩
    simp [padded, wrapped]

/-!
## Exercise 14 · Track a travelling background

Rule 110 returns bit `4L+2C+R` of 110, counting from bit zero.
On a periodic row of fourteen cells start at `00010011011111`.
Find the least positive return time under synchronous updates.

**Hint.** Compare the next row with a rotation of the input.

**Solution.** Reading the bits of 110 from lowest to highest gives
`01110110`. The first update yields `00110111110001`, the initial
word rotated left by four. Every site uses the same neighborhood
rule, so a rotated input gives the correspondingly rotated output.
Successive shifts modulo 14 are 4, 8, 12, 2, 6, 10 and 0. The
unique run of six ones rules out any smaller rotational symmetry.
Thus the first return takes seven ticks.
-/

def background : List Nat := [0,0,0,1,0,0,1,1,0,1,1,1,1,1]

def ringStep (w : List Nat) : List Nat :=
  let atCell := fun i => w[(i : Nat) % 14]?.getD 0
  (List.range 14).map fun i =>
    let k := 4*atCell (i+13) + 2*atCell i + atCell (i+1)
    (110 / 2^k) % 2

def frames := [0,4,8,12,2,6,10].map fun n =>
  background.drop n ++ background.take n

theorem travellingWord :
    frames.head? = some background ∧
    frames.map ringStep = frames.tail ++ [background] ∧
    background ∉ frames.tail := by
  decide +kernel

/-!
## Exercise 15 · Change a single birth rule

A live cell survives with two or three live neighbors. An empty
cell becomes live with exactly three. Change only the birth rule
to allow six neighbors as well. Characterize every local input
whose output changes, then count such inputs among all binary
three-by-three blocks.

**Hint.** A central survivor never uses the birth rule. Count
the two empty positions among the eight neighbors.

**Solution.** For a live center both rules coincide. For an empty
center the additional case is exactly six live neighbors. Choose
two distinct empty positions in order in `8 × 7` ways and divide
by two for their exchange. This gives 28 of the `2^9 = 512`
blocks. Under a uniform block distribution the probability of
change is `7/128`. As an independent count, `patterns n k` counts
strings of length `n` with `k` live bits. A final zero preserves
the required count in the prefix. A final one reduces it by one.
-/

def nextCell (extra live : Bool) (n : Nat) : Prop :=
  n = 3 ∨ (live = true ∧ n = 2) ∨
    (live = false ∧ extra = true ∧ n = 6)

def patterns : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | n+1, 0 => patterns n 0
  | n+1, k+1 => patterns n (k+1) + patterns n k

theorem birthDifference (live : Bool) (n : Nat) :
    (¬ (nextCell true live n ↔ nextCell false live n) ↔
      live = false ∧ n = 6) ∧
    patterns 8 6 = 28 ∧
    ((8*7/2)/2^9 : Rat) = 7/128 := by
  constructor
  · unfold nextCell
    cases live <;> simp <;> omega
  · decide +kernel

/-!
## Scope

The counts concern the specified finite ensembles. The ring proof
checks each of the seven updates and the first return. The rotation
argument uses identical local rules at every site. The last
probability assumes independent fair bits at the sampled time,
which need not hold after even one deterministic update.
-/

end YearFour.Complexity.Workshop
