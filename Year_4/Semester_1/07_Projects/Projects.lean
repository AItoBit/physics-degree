import Std

/-!
**Managing a Physics Project**

Take an experiment from a promise to a documented handover.

**Starting point.** A dependency is a requirement that one activity finish before another begins. A milestone is an observable event with no duration. Use one calendar and one unit of cost throughout a calculation.

**Route.** Scope and schedules. Then explore evidence, risk and delivery.
-/

namespace YearFour.Projects

/-!
# 01 · Project management for a detector run

The laboratory offers one slot on Friday. Two people can work in parallel
before the run. One aligns a light source while the other calibrates the
readout. Should the team spend its last spare hour improving the source
mount or automating the calibration?

## From a deliverable to a schedule

A **deliverable** is an output someone can accept or reject. Here it is a
file of counts, paired with a calibration record and a dark run. Write the
acceptance test first. For instance, require all three files to carry the
same run identifier, and require ten consecutive calibration pulses to
fall inside an agreed channel window. Assign one person to check the
record before the apparatus is dismantled.

Break the work into tasks. A **precedence constraint** says that a task
must finish before another can start. We use four durations, in whole
hours, measured from a common start at hour zero.

* Preparation takes `prep` hours.
* Alignment and calibration then take `a` and `b` hours independently.
* Acquisition and acceptance together take `run` hours after both finish.

Assume the durations are fixed and the two specialists never need the same
equipment. A **path** follows consecutive dependencies. Its length is
the sum of its task durations. A longest path is **critical**. Extending
it extends the earliest finish.
-/

def finish (prep a b run : Nat) : Nat :=
  prep + (if a ≤ b then b else a) + run

/-!
## A feasibility certificate

**Theorem.** The team can finish by hour `due` exactly when both path
lengths are at most `due`.

**Proof.** Every schedule must complete preparation, alignment and the
run in that order. The same argument applies to calibration. These give
two necessary bounds. For sufficiency, begin both middle tasks the instant
preparation ends. Start acquisition when the slower one ends. The finish
equals the greater path length, so the two bounds suffice. At a tie both
paths are critical.
-/

theorem deadline (prep a b run due : Nat) :
    finish prep a b run ≤ due ↔
    prep + a + run ≤ due ∧ prep + b + run ≤ due := by
  unfold finish
  split <;> omega

/-!
**Lemma.** If alignment takes at least as long as calibration, calibration
can slip by `d` hours without changing the finish exactly when
`d ≤ a - b`. This difference is its **slack** relative to the earliest finish.

**Proof.** Initially the parallel phase lasts `a` hours. After the delay
it still lasts `a` precisely when `b + d ≤ a`. Subtract `b` on both sides.
The ordering assumption ensures that subtraction in natural numbers is exact.
-/

theorem slack (prep a b run d : Nat) (h : b ≤ a) :
    finish prep a (b + d) run = finish prep a b run ↔ d ≤ a - b := by
  unfold finish
  split <;> split <;> omega

/-!
**Example.** Preparation takes 2 hours, alignment 7, calibration 4 and
the run 3. The two paths last 12 and 9 hours. Calibration may use three
extra hours. A fourth hour changes the finish to hour 13.
-/

theorem calibrationWindow :
    finish 2 7 4 3 = 12 ∧ finish 2 7 7 3 = 12 ∧ finish 2 7 8 3 = 13 := by
  decide

/-!
## Exercise 1. Buy one improvement

The original job must finish by hour 11. A new alignment jig saves two
hours. A calibration script saves three. Only one is affordable. Which
purchase meets the deadline? How much time remains?

**Hint.** Recompute both path lengths after each change.

**Solution.** With the jig the paths last 10 and 9 hours. The run ends at
hour 10 with one hour in reserve. With the script the paths last 12 and 6
hours. The late alignment still blocks acquisition until hour 9, leaving
only two hours for a three-hour run.
-/

theorem chooseJig :
    finish 2 (7 - 2) 4 3 + 1 = 11 ∧ 11 < finish 2 7 (4 - 3) 3 := by
  decide

/-!
## Exercise 2. A shared technician

Suppose one technician must perform both middle tasks, without overlap.
Show that the extra time equals the shorter duration. Evaluate the loss
for the original job.

**Hint.** Compare the sum of the middle durations with the larger one.

**Solution.** Either order now takes `a + b` hours in the middle.
If `a ≤ b`, the parallel plan took `b`, leaving a loss of `a`. If
`b < a`, the plan took `a`, leaving a loss of `b`. Preparation and the
run are identical in both schedules. The job now takes 16 hours, a loss
of 4. The technician's availability belongs in the project risk register.
-/

def serialFinish (prep a b run : Nat) : Nat := prep + a + b + run

theorem resourcePenalty (prep a b run : Nat) :
    serialFinish prep a b run =
      finish prep a b run + (if a ≤ b then a else b) := by
  unfold serialFinish finish
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem technicianExample :
    serialFinish 2 7 4 3 = 16 ∧ serialFinish 2 7 4 3 = finish 2 7 4 3 + 4 := by
  decide

/-!
## Workshop

At a progress meeting, the calibration lead reports a revised duration of
eight hours after the jig was ordered. Record the decision in one line
that gives the cause, effect and owner. A suitable entry is “Calibration
now controls completion at hour 13. The calibration lead will request a
two-hour extension before the slot closes.” The calculation uses
`2 + 8 + 3 = 13` against the target of 11.
-/

theorem revisedPlan : finish 2 5 8 3 = 11 + 2 := by decide

/-!
## Scope

The certificates cover one fork and one join with known durations and
the stated staffing rules. Real approval also requires a viable budget,
access to equipment and an agreed response to a failed acceptance test.
The time bounds give no probability of passing that test.
-/

end YearFour.Projects

namespace YearFour.Projects.Course

/-!
# 02 · A scope statement that can settle a dispute

An optics group agrees to deliver a calibrated camera. At handover the
client asks for a live sky map. Both teams remember discussing maps. The
question is which discussion became a commitment.

## Define an acceptance rule

A project has a finite end and a specified output. Its **scope** records
the work needed to produce that output, its exclusions and who can accept a
change. A work breakdown divides it into checkable pieces. For the camera,
name the raw images, the correction table and the replay test. Give each
piece an owner, a deadline and an observable acceptance condition.

Let `base` mean that all three baseline pieces pass. Let `requested` mean
that a map has been proposed, `agreed` that the change authority signed
it off, and `map` that the new acceptance test passes. A change becomes
binding only when both proposal and approval are recorded.

**Claim.** Once a requested change is approved, delivery requires exactly
the baseline and the new test.

**Proof.** The two records activate the conditional requirement, so
acceptance implies the map test. The baseline remains mandatory.
Conversely, the two tests together satisfy both clauses of the rule.
-/

def accepts (base requested agreed map : Prop) : Prop :=
  base ∧ (requested ∧ agreed → map)

theorem approvedChange (b r a m : Prop) (hr : r) (ha : a) :
    accepts b r a m ↔ b ∧ m := by
  constructor
  · intro ok
    exact ⟨ok.1, ok.2 ⟨hr, ha⟩⟩
  · intro ok
    exact ⟨ok.1, fun _ => ok.2⟩

/-!
## Worked example

The client signed a request to deliver a map on the same date. The
camera passes its replay test but the map is blank. Acceptance fails.
The manager now records a recovery date and asks for a decision on
partial delivery. A new agreement would require its own record.

## Exercise 3 · A request at the last meeting

The map was proposed but the change authority declined it. Can the client
block the original delivery solely because the map is missing?

**Hint.** Test the antecedent of the extra requirement.

**Solution.** Without approval the conjunction activating the change
is false. The implication is then satisfied regardless of map quality.
The decision reduces exactly to the three original tests.
-/

theorem unapprovedRequest (b r a m : Prop) (ha : ¬ a) :
    accepts b r a m ↔ b := by
  exact ⟨fun h => h.1, fun hb => ⟨hb, fun h => False.elim (ha h.2)⟩⟩

/-!
## Scope

The proof checks the stated acceptance policy. The team must still
obtain authentic approvals and agree on how each test is observed.

# 03 · Communication across a growing team

A small instrument team can clear up an ambiguous unit by speaking to
everyone. The same plan becomes costly when five laboratories join.

## Count channels before scheduling meetings

Assume each pair of distinct people needs a private handoff in each
review cycle. Direction does not matter. Number the people in order of
arrival. The first has no partner. Person `n + 1` introduces `n` new
pairs, one with each earlier person. This counts each pair once.

**Theorem.** Twice the number of pairs among `n` people is `n(n−1)`.

**Proof.** Use the equivalent identity `2P(n) + n = n²` to avoid
subtraction at zero. Both sides vanish initially. Adding a person adds
`2n + 1` on the left. Expanding the next square gives the same increment,
which proves the identity by induction.
-/

def channels : Nat → Nat
  | 0 => 0
  | n + 1 => channels n + n

theorem pairIdentity (n : Nat) : 2 * channels n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [channels, Nat.add_mul, Nat.mul_add n n 1, Nat.one_mul, Nat.mul_one]
    omega

/-!
## Worked example

Four people require six handoffs. A fifth adds four and a sixth adds
five, making fifteen. For routine readings a named coordinator can
collect one report from each colleague instead. Record the document,
owner, recipients, decision date and acknowledgement in a communication
matrix. A useful file name such as `run17_gain_v03.csv` identifies the
run, quantity and revision.

## Exercise 4 · Budget for review

Eight colleagues reserve twelve minutes per pair. Compare the total
meeting time with a plan where a coordinator inside the team meets each
other person once. Assume meetings occur one after another.

**Hint.** The coordinator already belongs to the eight.

**Solution.** There are 28 pairs and seven coordinator meetings. The
plans consume 336 and 84 minutes. The saving is 252 minutes. A coordinator
must now route unresolved questions back to the relevant specialists.
-/

theorem meetingBudget :
    channels 8 * 12 = 336 ∧ (8 - 1 : Nat) * 12 = 84 ∧
    channels 8 * 12 - 7 * 12 = 252 := by decide

/-!
## Scope

Channel counts measure possible private handoffs. They do not measure
trust, message quality, simultaneous meetings or the value of direct
discussion during a failure.

# 04 · Reading an earned value report

A laboratory has spent only 54 of the 60 units planned by midterm.
Whether it is saving money depends on what has been delivered.

## Two independent comparisons

Assign each task a budget before work starts. Count a task when its
acceptance test passes. At one review date, let `P` be the budget of
tasks planned to be complete, `E` the budget of accepted work, and `A`
the actual cost incurred. These are planned value, earned value and
actual cost. Measure all three in the same currency units.

Schedule variance `E − P` values how much work is ahead or behind in
budget units. Cost variance `E − A` measures the budget allowance left
over for the work already earned. Negative values indicate shortfalls.

**Identity.** Cost variance equals schedule variance plus planned
spending minus actual spending.

**Proof.** Insert `−P + P` into `E − A`, then regroup. The split
explains how a large spending undershoot can hide a delivery delay.
-/

def scheduleGap (e p : Int) := e - p
def costGap (e a : Int) := e - a

theorem reconcile (e p a : Int) :
    costGap e a = scheduleGap e p + (p - a) := by
  unfold costGap scheduleGap
  omega

/-!
## Worked example

If accepted work is worth 45, schedule variance is `45 − 60 = −15`.
Spending is six below plan, so cost variance is `−15 + 6 = −9`.
Each unit of expenditure earned only `45/54 = 5/6` units of budgeted
output. The spending variance alone gave an incomplete picture.

## Exercise 5 · Forecast a one-time repair

The full budget is 120. Keep the example above. The excess cost came
from a repair that will not recur. The remaining work is expected to
cost exactly its original allowance. Forecast the total and prove how
far it differs from budget in general.

**Hint.** Remove the earned work from the full budget before adding
actual cost.

**Solution.** Remaining work costs `120 − 45 = 75`. Forecast final
cost is `54 + 75 = 129`. In general subtracting the budget from
`A + (B − E)` leaves `A − E`, the negative of current cost variance.
-/

def forecast (b e a : Int) := a + (b - e)

theorem singleRepair (b e a : Int) :
    forecast b e a - b = -costGap e a := by
  unfold forecast costGap
  omega

theorem midterm :
    scheduleGap 45 60 = -15 ∧ costGap 45 54 = -9 ∧ forecast 120 45 54 = 129 := by
  decide

/-!
## Scope

The forecast assumes unchanged scope, earned value at most the total
budget and a one-time overrun. Persistent inefficiency calls for another
estimate. Budget units of schedule variance do not determine days late.

# 05 · Guard bands for incoming inspection

A mount must fit a socket. A gauge that reads exactly at the upper
specification limit may still be measuring an oversized mount.

## Translate the specification into a decision

Use integer micrometres. A true width `x` is acceptable in the closed
interval from `lo` to `hi`. A gauge reading `y` has a certified absolute
error of at most `u`. Thus possible widths fill `[y−u, y+u]`. Assume
`u ≥ 0`. Use a **guard band** by accepting only if every possible
width fits.

**Theorem.** Guaranteed conformity is equivalent to requiring
`lo + u ≤ y ≤ hi − u`.

**Proof.** Both endpoints are possible because the error bound is
nonnegative. Applying conformity to the lower endpoint gives the first
inequality, and applying it to the upper endpoint gives the second.
Conversely, those inequalities put both endpoints within the specification.
Every width between them therefore fits.
-/

def assured (lo hi y u : Int) : Prop :=
  ∀ x : Int, y - u ≤ x → x ≤ y + u → lo ≤ x ∧ x ≤ hi

theorem guardBand (lo hi y u : Int) (hu : 0 ≤ u) :
    assured lo hi y u ↔ lo + u ≤ y ∧ y ≤ hi - u := by
  constructor
  · intro h
    have hl := (h (y - u) (by omega) (by omega)).1
    have hh := (h (y + u) (by omega) (by omega)).2
    omega
  · intro h x hx hy
    omega

/-!
## Worked example

Widths from 990 to 1010 are admissible. With error at most 3, the
acceptance window shrinks to 993 through 1007. A reading of 1008
requires another measurement because a true width of 1011 remains
possible. This is a decision about evidence, not a diagnosis of the part.

## Exercise 6 · Can this gauge ever approve a part?

Increase the error bound to 11. Show that no reading guarantees conformity
and derive a necessary condition for any such window to exist.

**Hint.** Compare the two inner endpoints.

**Solution.** The lower threshold becomes 1001 and the upper threshold
999. No number meets both. In general, combining the two inequalities
gives `lo + u ≤ hi − u`, hence `2u ≤ hi − lo`.
-/

theorem gaugeRequirement (lo hi y u : Int) (hu : 0 ≤ u)
    (h : assured lo hi y u) : 2 * u ≤ hi - lo := by
  have hm := (guardBand lo hi y u hu).mp h
  omega

theorem excessiveError (y : Int) : ¬ assured 990 1010 y 11 := by
  intro h
  have := gaugeRequirement 990 1010 y 11 (by decide) h
  omega

/-!
## Scope

The bounds concern individual conformance. Statistical control limits
describe how a process varies over time. A stable process can produce
parts outside a customer's specification.

# 06 · Deciding when to mitigate a risk

Rain can spoil a portable telescope campaign. A shelter costs money on
clear nights too. The team must make its decision before the forecast
resolves.

## A ledger of possible outcomes

Take 100 equally weighted scenarios and suppose a storm occurs in `p`
of them. Without protection a storm costs `loss`. With protection it
costs `residual`. The shelter costs `fee` in every scenario. All costs
are nonnegative whole units. The team chooses the lower mean cost.

**Theorem.** Protection breaks even or improves mean cost exactly when
its total fee over 100 scenarios does not exceed the avoided storm loss.

**Proof.** Write the original loss per storm as residual plus saving.
Multiply by the storm count and distribute. Subtract the common total
residual from both options, leaving `100 × fee ≤ p × saving`.
Comparing totals is equivalent to comparing means because both have the
same positive denominator.
-/

def coveredCost (p residual fee : Nat) := p * residual + 100 * fee

theorem shelterRule (p residual saved fee : Nat) :
    coveredCost p residual fee ≤ p * (residual + saved) ↔
    100 * fee ≤ p * saved := by
  unfold coveredCost
  rw [Nat.mul_add]
  omega

/-!
## Worked example

A storm costs 80 without a shelter and 20 with one. The fee is 9.
A register entry can specify the threat, the forecast used to estimate
its probability, the site lead who decides and the booking deadline.
With 20 storm scenarios, protection costs `400 + 900 = 1300` across all
outcomes, against 1600 for unprotected operations.

## Exercise 7 · Find the decision boundary

For the same prices, how many storm scenarios make protection worthwhile,
allowing a tie? Check the two consecutive counts around the boundary.

**Hint.** Each storm saves 60 and the fixed total fee is 900.

**Solution.** Divide `900 ≤ 60p` by 60 to obtain `p ≥ 15`. With 14
storms the cost is 1180 against 1120. With 15 both totals equal 1200.
-/

theorem shelterThreshold (p : Nat) : coveredCost p 20 9 ≤ p * 80 ↔ 15 ≤ p := by
  unfold coveredCost
  omega

theorem thresholdCases :
    coveredCost 14 20 9 = 1180 ∧ 14 * 80 = 1120 ∧
    coveredCost 15 20 9 = 15 * 80 := by decide

/-!
## Scope

Interpret `p` only between zero and 100. The calculation assumes fixed
losses and a decision based on expected cost. Some risks call for an
independent limit on worst-case loss.

# 07 · Buying a prototype under uncertain scope

A workshop can quote a fixed fee for a known drawing. For exploratory
machining the buyer might instead reimburse measured hours and a setup
charge. The two arrangements allocate the cost of extra hours differently.

## Identify the quantity that can change

Let the fixed quote be `F`. A second offer bills `S + r h` for setup
`S`, rate `r` and approved hours `h`. Require the same tolerances,
inspection evidence and delivery terms from both suppliers. Use integer
hours and currency units.

**Theorem.** Adding `d` hours raises the reimbursable bill by exactly
`r d`. Under unchanged specifications the fixed quote stays at `F`.

**Proof.** Distribute the rate over `h + d`. Group the first product
with the setup charge to reconstruct the original bill. A fixed quote
contains no hour variable. The contractor therefore carries this
particular overrun under the fixed offer.
-/

def invoice (setup rate hours : Nat) := setup + rate * hours

theorem additionalHours (s r h d : Nat) :
    invoice s r (h + d) = invoice s r h + r * d := by
  unfold invoice
  rw [Nat.mul_add, Nat.add_assoc]

/-!
## Worked example

A fixed job costs 480. The alternative is 120 plus 30 per hour.
Eight hours cost 360 and sixteen cost 600. For uncertain drawings,
agree on a review after eight hours and require written approval for
any additional work. The review gives both parties a stopping point.

## Exercise 8 · Compare bids and a spending cap

Find all durations at which the hourly offer costs at most 480. The
buyer can spend 510. How many hours can be authorized under that cap?

**Hint.** Pay setup before dividing the remaining allowance by the rate.

**Solution.** The quote permits `(480−120)/30 = 12` hours at parity
or better. The cap permits 13. Thus hour 13 is affordable but already
costlier than the fixed offer. A contractual limit on hours must be
agreed before work begins.
-/

theorem bidLimits (h : Nat) :
    (invoice 120 30 h ≤ 480 ↔ h ≤ 12) ∧
    (invoice 120 30 h ≤ 510 ↔ h ≤ 13) := by
  unfold invoice
  omega

/-!
## Scope

The arithmetic assumes the quotes cover equivalent work. Revisions,
delivery risk and the value of discovering that a prototype is infeasible
require an explicit decision outside this model.

# 08 · Closing a project with evidence

A detector works on the builder's laptop. The receiving laboratory
cannot reproduce its calibration. Which open item should prevent closure?

## Track obligations rather than files

A closeout list records an obligation, its owner, evidence and the
person empowered to accept it. Count each obligation once. Let `openN`
be the unresolved count, `newN` the defects opened during review and
`done` the items accepted in the same review. An item may be closed
only once. Require `done ≤ openN + newN` before updating the register.

**Theorem.** The next unresolved count plus accepted items equals the
old count plus discoveries. Closure is possible exactly when accepted
items exhaust that total.

**Proof.** Subtract the accepted count from the available obligations.
The bound prevents a negative result. Adding the subtracted count back
gives conservation. A zero remainder therefore forces equality, and
equality leaves a zero remainder.
-/

def pending (openN newN done : Nat) := openN + newN - done

theorem closureLedger (o n d : Nat) (h : d ≤ o + n) :
    pending o n d + d = o + n ∧ (pending o n d = 0 ↔ d = o + n) := by
  unfold pending
  omega

/-!
## Worked example

Three items remain, including a replay on the receiving machine.
Inspection opens a missing calibration file and a broken script.
Four items close. One obligation remains. Archive the accepted drawing,
raw run, calibration, exact script revision, replay output and signatures
with a common identifier so that another team can repeat the test.

## Exercise 9 · Catch a duplicate sign-off

A clerk enters six closures against those same five obligations. What
does natural-number subtraction report, and which check detects the error?

**Hint.** Evaluate the subtraction before relying on it as a decision.

**Solution.** Natural-number subtraction truncates at zero. A zero count
appears even though six exceeds five. Reject the update at the input
bound, reconcile the item identifiers, then record the discrepancy as a
lesson for the next review.
-/

theorem invalidLedger :
    pending 3 2 6 = 0 ∧ ¬ (6 ≤ (3 + 2 : Nat)) := by decide

/-!
## Scope

A count check detects impossible totals. Equal totals can still hide a
duplicate entry paired with a missing one. Final acceptance also needs
an item-by-item review and an independent replay.
-/

end YearFour.Projects.Course

namespace YearFour.Projects.Workshop

/-!
# 09 · Workshop on commitments, calendars and cash

A laboratory plans to commission a bank of detectors. Its project
manager must decide what requires approval, which dates can move
and when the money must arrive. In this workshop a day is an elapsed
interval and all monetary amounts use the same accounting currency.

**Worked example.** A two-day test starting at day 3 occupies
`[3,5)`. Another starting at day 5 can use the same test stand.
They share an endpoint but no operating time, since a time cannot
be strictly below five and at least five simultaneously.
-/

theorem handover (t : Rat) :
    ¬ ((3 ≤ t ∧ t < 3+2) ∧ (5 ≤ t ∧ t < 5+2)) := by
  grind

/-!
## Exercise 10 · Route a decision before signing

The sponsor must review any change whose cumulative extra cost
reaches 12 thousand units or whose total delay exceeds three days.
An earlier change added five thousand units and one day. Describe
exactly which new proposals the team can approve without review.
Test a further seven thousand and two days.

**Hint.** Cost and time have different boundary conventions.

**Solution.** Let `c` be the new cost in whole thousands and `d`
the delay in whole days. Avoiding review requires `5+c < 12` and
`1+d ≤ 3`. This gives at most six thousand and two days. The test
proposal reaches the cost limit exactly, so route it to the sponsor
even though the delay alone would be acceptable.
-/

def review (c d : Nat) : Prop := 12 ≤ 5+c ∨ 3 < 1+d

theorem routeChange (c d : Nat) :
    (¬ review c d ↔ c ≤ 6 ∧ d ≤ 2) ∧ review 7 2 := by
  unfold review
  omega

/-!
## Exercise 11 · Schedule a shared finish

The cooling test lasts seven days. Its final documentation takes
three days and may run in parallel. Both must finish together.
The test can start on day 2 at the earliest. The writer is available
only over `[8,13)`. Which integer finish dates work?

**Hint.** Express the start of each task in terms of the finish.

**Solution.** A finish `f` places the test start at `f−7` and
the writing start at `f−3`. The test requires `f ≥ 9`. Writing
requires `f ≥ 11` and `f ≤ 13`. Thus 11, 12 and 13 work.
Conversely, for each of these finishes the computed starts meet
both release dates and the entire writing interval fits.
-/

theorem sharedFinish (f : Int) :
    (∃ t w : Int, 2 ≤ t ∧ 8 ≤ w ∧ t+7 = f ∧
      w+3 = f ∧ f ≤ 13) ↔ 11 ≤ f ∧ f ≤ 13 := by
  constructor
  · rintro ⟨t, w, ht, hw, he, he', hf⟩
    omega
  · intro h
    exact ⟨f-7, f-3, by omega, by omega, by omega, by omega, by omega⟩

/-!
## Exercise 12 · Audit a progress claim

The team has completed nine checks worth two staff-hours each.
One 42-hour calibration has yet to begin. The dashboard reports
90% completion. Compute progress by budgeted effort. For which
positive calibration weights would the two methods agree?

**Hint.** Count both the items and the hours in each denominator.

**Solution.** The dashboard divides nine items by ten. The completed
effort share is `18/(18+42) = 3/10`. Report both percentages and
the unfinished calibration by name. With weight `w`, the fractions
agree exactly when `10 × 18 = 9(18+w)`. Subtraction gives `9w=18`,
so the last item must have the same two-hour weight as each check.
-/

theorem progressWeights (w : Nat) :
    10*18 = 3*(18+42) ∧
    (10*18 = 9*(18+w) ↔ w = 2) := by
  omega

/-!
## Exercise 13 · Separate setup from production

Runs of four and ten detector boards cost 460 and 880 units.
Assume one common setup charge plus a constant price per board.
Find both charges and estimate the cost of sixteen boards.
Explain the error in scaling the first total by four.

**Hint.** Subtract the trial invoices before dividing by a quantity.

**Solution.** Six additional boards cost 420, giving 70 per board.
The setup charge is `460−4 × 70 = 180`. One sixteen-board run
therefore costs 1300. Multiplying the smaller invoice by four gives
1840, charging for three extra setups. The 540-unit discrepancy
would disappear if four separate setups were actually needed.
-/

theorem quoteRun (setup rate : Nat) (a : setup + 4*rate = 460)
    (b : setup + 10*rate = 880) :
    setup = 180 ∧ rate = 70 ∧ setup + 16*rate = 1300 ∧
    4*460 = setup + 16*rate + 3*setup := by
  omega

/-!
## Exercise 14 · Reconcile transfers with invoices

Three weeks bring transfers of 20, 10 and 60 thousand units.
Payments are 32, 24 and 30 thousand, each due after that week's
transfer. Find the least opening reserve that avoids borrowing.
Can the reserve be returned after week three?

**Hint.** Track the cumulative balance at every payment date.

**Solution.** Net changes are −12, −14 and +30. With opening
reserve `r` the closing balances are `r−12`, `r−26` and `r+4`.
The second week forces `r ≥ 26`, which also covers the first.
With exactly 26 the balances are 14, 0 and 30. Returning the reserve
leaves four thousand. A positive final surplus alone would have
missed the funding gap.
-/

def funded (r : Int) : Prop :=
  0 ≤ r+20-32 ∧ 0 ≤ r+20-32+10-24 ∧
  0 ≤ r+20-32+10-24+60-30

theorem reserveNeeded (r : Int) :
    (funded r ↔ 26 ≤ r) ∧ r+20-32+10-24+60-30-r = 4 := by
  unfold funded
  omega

/-!
## Scope

The approvals follow the given local policy. Calendar reasoning
assumes continuous availability within each interval. Costs and
transfers are exact commitments in these exercises. Uncertain
durations, exchange rates and late payments require fresh estimates.
-/

end YearFour.Projects.Workshop
