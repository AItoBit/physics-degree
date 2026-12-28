import Std

namespace Programming.Python

/-!
# 01. Names, values and units

An observatory schedules a night in seconds, but the interface accepts whole minutes. Start a Python 3 interpreter or save the examples in a single file and run it with python observatory.py. A successful assertion is silent. A failed assertion stops execution and displays its line.

The equals sign binds a name to a value. The right side is evaluated first, so assigning a new value to minutes cannot alter an integer already bound to seconds. A double equals sign asks whether two values agree. Multiplication uses an asterisk.

```python
minutes = 7
seconds = 60 * minutes
minutes = minutes + 1
assert seconds == 420 and minutes == 8
```

**Scope.** Durations are nonnegative whole numbers. Python integers represent them exactly within available memory. In Lean, Nat denotes the natural numbers including zero.
-/

def seconds (minutes : Nat) := 60 * minutes

/-!
**Example.** A seven-minute exposure lasts 420 seconds. The next minute count is eight.

**Proof.** Multiplying seven by sixty gives 420. The reassignment increases seven by one. The old product has already been calculated.
-/
theorem rebinding : seconds 7 = 420 ∧ (7 : Nat) + 1 = 8 := by decide

/-!
**Theorem.** Converting a sum of durations gives the sum of their converted values.

**Proof.** Each minute contributes sixty seconds. Distribute the factor sixty over the two minute counts. This also explains why the two counts must use the same unit.
-/
theorem combineMinutes (m n : Nat) : seconds (m + n) = seconds m + seconds n := by
  exact Nat.mul_add 60 m n

/-!
**Exercise.** Could different whole-minute counts have identical second counts?

**Hint.** Compare the two products after conversion.

**Solution.** No. Increasing a whole-minute count by even one changes its conversion by at least sixty. Equality of the products forces equality of the counts.
-/
theorem minutesUnique (m n : Nat) (h : seconds m = seconds n) : m = n := by
  unfold seconds at h
  omega

/-!
# 02. A function for camera bias

A covered camera still records a background level. To correct a reading, subtract that level. The result can be negative, so using natural-number subtraction would discard useful information.

The def statement creates a function. Its indented body runs when we call it. The parameters raw and bias are local names. A caller may omit bias to use its default, or supply it by name. The return statement gives the caller a value that can be used in a larger expression.

```python
def correct(raw, bias=12):
    return raw - bias

assert correct(8) == -4
assert correct(8, bias=3) == 5
```

**Scope.** The model uses exact signed integers, written Int in Lean. A fixed additive background is a calibration assumption. Statistical uncertainty belongs to a different model.
-/

def correct (raw bias : Int) := raw - bias

/-!
**Lemma.** Correcting a reading equal to the bias yields zero.

**Proof.** A number minus itself is zero. No positivity assumption is required.
-/
theorem blankFrame (b : Int) : correct b b = 0 := by simp [correct]

/-!
**Theorem.** Adding the same integer offset to both reading and bias leaves the corrected value unchanged.

**Proof.** Expand the new difference as the old reading plus the offset minus the old bias minus the offset. The two additional terms cancel.
-/
theorem commonOffset (x b d : Int) : correct (x+d) (b+d) = correct x b := by
  unfold correct
  omega

/-!
**Workshop.** A frame corrected with bias twelve gives minus four. Recover its raw count and explain why there is only one answer.

**Hint.** Undo subtraction by adding twelve to each side.

**Solution.** The raw count is minus four plus twelve, or eight. Adding the same integer preserves equality and reverses the subtraction, so any count giving this result must be eight.
-/
theorem recoverRaw (x : Int) (h : correct x 12 = -4) : x = 8 := by
  unfold correct at h
  omega

/-!
# 03. Missing data and branch order

The archive uses None for a missing file. Zero is a valid count. A test of the form if raw would treat both values as false. Distinguish absence before applying arithmetic.

Python checks the condition following if. A return in the selected branch ends the call immediately. The expression is None tests identity with the unique missing-value object. A present value flows to the final return.

```python
def corrected_or_none(raw):
    if raw is None:
        return None
    return correct(raw)

assert corrected_or_none(None) is None
assert corrected_or_none(0) == -12
```

**Scope.** Inputs are either integers or None. In Lean, Option Int separates none from every present value some x. The bias stays at its default of twelve.
-/

def adjusted : Option Int → Option Int
  | none => none
  | some x => some (correct x 12)

/-!
**Lemma.** A present zero produces a present negative twelve.

**Proof.** Select the present branch, subtract twelve from zero and keep the result inside the present constructor.
-/
theorem zeroPresent : adjusted (some 0) = some (-12) := by decide

/-!
**Theorem.** A corrected reading is missing exactly when the input was missing.

**Proof.** Split on the two possible input forms. Absence returns absence. A present integer produces another present integer, which cannot equal the missing constructor.
-/
theorem missingIff (raw : Option Int) : adjusted raw = none ↔ raw = none := by
  cases raw <;> simp [adjusted]

/-!
**Exercise.** Determine the reading required to obtain a present zero.

**Hint.** First exclude a missing input. Then solve the correction equation.

**Solution.** A missing input cannot yield a present result. For a present count x, zero correction means x minus twelve is zero, so x is twelve.
-/
theorem zeroAdjusted (raw : Option Int) (h : adjusted raw = some 0) :
    raw = some 12 := by
  cases raw with
  | none => simp [adjusted] at h
  | some x =>
    simp [adjusted, correct] at h
    have hx : x = 12 := by omega
    rw [hx]

/-!
# 04. Strings and orientation

A label printed on a transparent plate appears reversed from the other side. To recover the original label, reverse its sequence of characters. A Python string is immutable, so this operation produces a value without editing the original.

The three slice fields are start, stop and step. In a backward slice both omitted bounds choose the full range in reverse order. The plus sign concatenates strings. Joining fragments before reversing changes their order as well as the order inside each fragment.

```python
def mirror(label):
    return label[::-1]

assert mirror("AB" + "17") == "71BA"
assert mirror(mirror("EAST")) == "EAST"
```

**Scope.** Labels are plain ASCII, modeled as lists of characters. For arbitrary human writing a visible symbol may consist of several Unicode code points. Reversing code points alone can separate them.
-/

def mirror (s : List Char) := s.reverse

/-!
**Lemma.** Mirroring preserves the number of characters.

**Proof.** Every input position contributes one output position in the opposite direction. The list reversal length identity makes this precise.
-/
theorem mirrorLength (s : List Char) : (mirror s).length = s.length := by
  simp [mirror]

/-!
**Theorem.** Mirroring two joined fragments yields the mirrored second fragment followed by the mirrored first.

**Proof.** Reading from the right consumes the second fragment entirely before reaching the first. Within each fragment the reading direction is also reversed. This is the reversal identity for concatenation.
-/
theorem mirrorJoin (a b : List Char) : mirror (a ++ b) = mirror b ++ mirror a := by
  simp [mirror]

/-!
**Exercise.** Prove that a second reversal repairs any label, including the empty label.

**Hint.** Follow the last character through both reversals.

**Solution.** The first pass exchanges front and back. The next pass exchanges them again. Every position returns to itself, which is the double-reversal identity for lists.
-/
theorem mirrorTwice (s : List Char) : mirror (mirror s) = s := by
  simp [mirror]

/-!
# 05. Lists, slices and snapshots

A list stores values in sequence. Two names can designate the same mutable list. In contrast, slicing makes a new outer list. This distinction matters when one process keeps an archive and another continues appending readings.

The expression xs[:k] takes entries before position k. The expression xs[k:] takes the remainder. Position zero is the first position. The comma in the return statement creates a pair, and unpacking binds its two components to separate names.

```python
def partition(xs, k):
    return xs[:k], xs[k:]

frames = [3, 5, 8]
first, rest = partition(frames, 2)
alias = frames
alias.append(13)
assert first + rest == [3, 5, 8]
assert len(frames) == 4
```

**Scope.** The proof concerns slices at one instant with nonnegative cut positions. Copying the outer list does not copy mutable objects stored inside it. The runtime check illustrates aliasing separately.
-/

def partition (xs : List Nat) (k : Nat) := (xs.take k, xs.drop k)

/-!
**Lemma.** The first slice contains the smaller of the requested count and the original length.

**Proof.** If the boundary lies inside the list, exactly k entries precede it. Otherwise all entries precede it. These two cases are the minimum formula for the length of a prefix.
-/
theorem firstLength (xs : List Nat) (k : Nat) :
    (partition xs k).1.length = min k xs.length := by
  simp [partition]

/-!
**Theorem.** Joining both slices recovers every entry in its original order.

**Proof.** Each entry lies either strictly before the boundary or at or after it. The two runs of positions are consecutive. The take-and-drop identity then returns the original list.
-/
theorem partitionJoin (xs : List Nat) (k : Nat) :
    (partition xs k).1 ++ (partition xs k).2 = xs := by
  exact List.take_append_drop k xs

/-!
**Workshop.** A device requests ten frames when only three exist. Find the length of the second slice and generalize.

**Hint.** The second slice drops the requested count from the front.

**Solution.** Dropping ten from three leaves no entries. In general the remaining length is the original length minus the cut, bounded below by zero. It vanishes as soon as the cut reaches the original length.
-/
theorem noRemainder (xs : List Nat) (k : Nat) (h : xs.length ≤ k) :
    (partition xs k).2.length = 0 := by
  simp [partition, Nat.sub_eq_zero_of_le h]

/-!
# 06. Comprehensions as transformations

A single correction rule must now apply to every exposure. A list comprehension specifies an output expression and the sequence from which local values are drawn. The expression is evaluated once per entry in order.

The name x below ranges over raw counts. Each correction produces a new value, leaving the inputs available for comparison. A second correction with a different bias gives a simple way to test whether two processing stages can be combined.

```python
def calibrate(xs, bias):
    return [correct(x, bias) for x in xs]

assert calibrate([10, 12, 15], 12) == [-2, 0, 3]
```

**Scope.** Each call acts independently on a finite list of integers. Lean map models a pure elementwise transformation. Functions that consult a changing clock or mutate their inputs may behave differently.
-/

def calibrate (xs : List Int) (bias : Int) :=
  xs.map (fun x => correct x bias)

/-!
**Lemma.** Calibration preserves the number of exposures.

**Proof.** The mapping operation emits one reading for each input and never filters an entry. Its length therefore equals the source length.
-/
theorem calibrationLength (xs : List Int) (b : Int) :
    (calibrate xs b).length = xs.length := by simp [calibrate]

/-!
**Theorem.** Correcting first by b and then by c equals correcting once by b plus c.

**Proof.** For a single entry, subtracting b and then c subtracts their sum. Apply this identity to the first entry and use induction for the remaining list. The empty input produces the same empty list either way.
-/
theorem combineBias (xs : List Int) (b c : Int) :
    calibrate (calibrate xs b) c = calibrate xs (b + c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : correct (correct x b) c = correct x (b + c) := by
      unfold correct
      omega
    change correct (correct x b) c :: calibrate (calibrate xs b) c =
      correct x (b + c) :: calibrate xs (b + c)
    rw [eq, ih]

/-!
**Exercise.** Can two nights of observations be calibrated separately and then joined?

**Hint.** Check whether processing a frame depends on its neighbors.

**Solution.** Yes. The same function is applied to each entry in both nights. Mapping over a concatenation is therefore the concatenation of the two mapped lists, in the same order.
-/
theorem calibrateBatches (xs ys : List Int) (b : Int) :
    calibrate (xs ++ ys) b = calibrate xs b ++ calibrate ys b := by
  simp [calibrate]

/-!
# 07. Thresholds and selection

A faint source may be hard to distinguish from background. Adopt a simple reporting rule. Keep an integer reading when it reaches a chosen cutoff. The choice of cutoff is a scientific decision separate from implementing it correctly.

An if clause in a comprehension controls whether a candidate reaches the output. The comparison includes equality. Entries with equal values remain separate detections. Their order is unchanged.

```python
def keep(xs, cutoff):
    return [x for x in xs if x >= cutoff]

assert keep([1, 4, 5, 4], 4) == [4, 5, 4]
assert keep([], 4) == []
```

**Scope.** The cutoff and the corrected readings are signed integers. A retained reading satisfies the reporting rule. The rule alone cannot establish that a physical source exists.
-/

def keep (xs : List Int) (cutoff : Int) :=
  xs.filter (fun x => decide (cutoff ≤ x))

/-!
**Lemma.** Filtering can never increase the number of detections.

**Proof.** Each inspected entry is either kept once or discarded. The general length bound for a filtered list applies to this particular test.
-/
theorem keepLength (xs : List Int) (c : Int) : (keep xs c).length ≤ xs.length := by
  exact List.length_filter_le _ _

/-!
**Theorem.** A reading occurs in the output exactly when it occurs in the input and reaches the cutoff.

**Proof.** For the forward direction, a retained entry came from the input and passed the comparison. For the reverse direction, any occurrence in the input that passes is retained when visited. Boolean decision agrees with the inequality.
-/
theorem keptIff (xs : List Int) (c x : Int) :
    x ∈ keep xs c ↔ x ∈ xs ∧ c ≤ x := by simp [keep]

/-!
**Workshop.** Raising the threshold should never introduce a new value. Prove this for arbitrary cutoffs.

**Hint.** Use membership to separate origin from magnitude.

**Solution.** A surviving reading occurred in the original list and reached the higher cutoff. Transitivity of order makes it reach the lower cutoff too. Use the membership criterion again to put it in the lower-threshold output.
-/
theorem higherCutoff (xs : List Int) (lo hi x : Int) (h : lo ≤ hi)
    (hx : x ∈ keep xs hi) : x ∈ keep xs lo := by
  obtain ⟨hmem, hval⟩ := (keptIff xs hi x).mp hx
  exact (keptIff xs lo x).mpr ⟨hmem, by omega⟩

/-!
# 08. Pairs and synchronized iteration

Two telescopes sample the same source. A comparison requires pairs of simultaneous readings. The built-in zip returns an iterator that yields tuples of corresponding entries until either input ends.

Calling list consumes the iterator, preserving those pairs for later use. The two fields of each tuple can be unpacked into names. When the data lengths differ, the excess entries are silently omitted by default.

```python
def synchronize(left, right):
    return list(zip(left, right))

pairs = synchronize([3, 4, 5], [7, 8])
assert pairs == [(3, 7), (4, 8)]
```

**Scope.** The sequences start together with no gaps and equal sampling periods. The proof guarantees pairing by position. Time alignment requires these extra data assumptions.
-/

def sync (a b : List Int) := a.zip b

/-!
**Lemma.** The number of available pairs is the length of the shorter sequence.

**Proof.** At position i both entries are needed. The first missing entry on either side ends pairing. This gives the minimum of the two lengths.
-/
theorem syncLength (a b : List Int) :
    (sync a b).length = min a.length b.length := by simp [sync]

/-!
**Theorem.** All entries on both sides participate in a pair exactly when the lengths match.

**Proof.** If both lengths equal the number of pairs, they equal each other. Conversely, if they are equal, taking their minimum returns that common length and neither sequence has a leftover suffix.
-/
theorem fullPairing (a b : List Int) :
    ((sync a b).length = a.length ∧ (sync a b).length = b.length) ↔
      a.length = b.length := by
  rw [syncLength]
  omega

/-!
**Exercise.** Can the value of an unpaired final sample be recovered from the pairs?

**Hint.** Construct two left-hand traces that differ only at the last entry.

**Solution.** No. Pair a single right-hand seven with two left-hand traces that start with three. Changing the unpaired second entry from four to five changes the trace but leaves the sole pair untouched.
-/
theorem discardedTail : ([3,4] : List Int) ≠ [3,5] ∧
    sync [3,4] [7] = sync [3,5] [7] := by decide

/-!
# 09. Dictionaries and frequency tables

A spectrometer reports a sequence of channel numbers. A dictionary associates a key with a value. Use a channel as the key and the number of visits as its value. For counting, an absent channel has the same meaning as a zero count.

The empty braces construct a new dictionary. The loop visits the channels in succession. For each key, get returns the current value or the default zero. The assignment writes the incremented value back to the same key.

```python
def histogram(channels):
    counts = {}
    for key in channels:
        counts[key] = counts.get(key, 0) + 1
    return counts

assert histogram([3, 8, 3]) == {3: 2, 8: 1}
assert histogram([]) == {}
```

**Scope.** Channel identifiers are natural numbers. The model represents a table by the count returned at each key. It describes lookup with default zero, without modeling storage layout or dictionary iteration order.
-/

def bump (table : Nat → Nat) (key query : Nat) :=
  if query = key then table query + 1 else table query

/-!
**Lemma.** The count returned at the updated key increases by one.

**Proof.** When the query equals the key, the test succeeds. The chosen expression is the previous value at that key plus one.
-/
theorem updatedKey (t : Nat → Nat) (k : Nat) : bump t k k = t k + 1 := by
  simp [bump]

/-!
**Theorem.** Updating a channel leaves every other channel unchanged.

**Proof.** Fix a different query. The comparison against the updated key fails. The fallback returns the old table value at the query, regardless of which other counts were present.
-/
theorem untouchedKey (t : Nat → Nat) (k q : Nat) (h : q ≠ k) :
    bump t k q = t q := by simp [bump, h]

/-!
**Workshop.** Can two consecutive events be exchanged without changing any returned count?

**Hint.** Fix an arbitrary query and consider its equality with each event key.

**Solution.** Yes. A query that matches neither key is unchanged. A query that matches just one gains one. A query that matches both gains two. In every case either event order yields the same value at the query. Equality at every key gives equal tables.
-/
theorem eventOrder (t : Nat → Nat) (a b : Nat) : bump (bump t a) b = bump (bump t b) a := by
  funext q
  by_cases ha : q = a <;> by_cases hb : q = b <;>
    simp only [bump, if_pos, if_neg, ha, hb] <;> grind

/-!
# 10. Recursion and the first detection

The first reading that crosses a threshold may mark the beginning of a transient. A recursive function solves a problem by calling itself on a smaller instance. The empty sequence is a base case, with no detection to report.

When the first reading qualifies, the function returns it immediately. Otherwise the recursive call receives a slice that is shorter by one. Each such call discards only a reading known to fail the test.

```python
def first_hit(xs, cutoff):
    if not xs:
        return None
    if xs[0] >= cutoff:
        return xs[0]
    return first_hit(xs[1:], cutoff)

assert first_hit([1, 9, 8], 5) == 9
```

**Scope.** The mathematical recursion terminates on every finite list. Python may exhaust its recursion limit on long traces, and each slice copies a suffix. The loop in the next chapter avoids these costs.
-/

def firstHit (cutoff : Int) : List Int → Option Int
  | [] => none
  | x :: xs => if cutoff ≤ x then some x else firstHit cutoff xs

/-!
**Lemma.** A reading equal to the cutoff at the front is returned immediately.

**Proof.** The comparison is inclusive, so equality is sufficient for the first branch. The rest of the list is irrelevant.
-/
theorem equalHit (c : Int) (xs : List Int) : firstHit c (c :: xs) = some c := by
  simp [firstHit]

/-!
**Theorem.** The recursive answer equals the first entry of the filtered sequence, with absence for an empty result.

**Proof.** Use induction on the trace. Both methods give absence on empty input. If the head qualifies, it is both the immediate answer and the first retained element. If it fails, both methods move to the tail, where the induction hypothesis applies.
-/
theorem firstKept (xs : List Int) (c : Int) : firstHit c xs = (keep xs c).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keep at ih ⊢
    by_cases hx : c ≤ x <;> simp [firstHit, hx, ih]

/-!
**Exercise.** The cutoff is five. Does the procedure select the largest value in the trace 2, 6, 11?

**Hint.** Track the first successful comparison.

**Solution.** Two fails. Six qualifies and ends the search before eleven is inspected. The first value above the threshold can be smaller than the maximum.
-/
theorem notMaximum : firstHit 5 [2,6,11] = some 6 ∧ (6 : Int) < 11 := by decide

/-!
# 11. Iteration and the cost of a search

An alternative search inspects one reading at a time in a for loop. The return statement exits the whole function as soon as a reading qualifies. The last line is reached only if the loop ends without a hit.

Count one comparison per visited reading. A successful step spends one comparison. A failed step spends one plus the cost of scanning the remaining trace. This recurrence lets us predict the running cost without timing a particular computer.

```python
def scan(xs, cutoff):
    for x in xs:
        if x >= cutoff:
            return x
    return None

assert scan([], 3) is None
assert scan([1, 9, 8], 5) == first_hit([1, 9, 8], 5)
```

**Scope.** This cost counts comparisons against the cutoff for a finite sequence. It excludes Python interpreter overhead, integer bit lengths and time spent acquiring an input reading.
-/

def probes (c : Int) : List Int → Nat
  | [] => 0
  | x :: xs => if c ≤ x then 1 else 1 + probes c xs

/-!
**Lemma.** Every nonempty trace starting with a qualifying entry costs one comparison.

**Proof.** The first comparison succeeds and exits the loop. There is no contribution from later entries.
-/
theorem oneProbe (x c : Int) (xs : List Int) (h : c ≤ x) :
    probes c (x :: xs) = 1 := by simp [probes, h]

/-!
**Theorem.** Scanning requires at most one comparison per entry.

**Proof.** Induct on the list. Empty input costs zero. A successful first comparison costs just one. After a failure, the remaining cost is bounded by the tail length. Adding one gives at most the original length.
-/
theorem probeBound (xs : List Int) (c : Int) : probes c xs ≤ xs.length := by
  induction xs with
  | nil => simp [probes]
  | cons x xs ih =>
    simp only [probes, List.length_cons]
    split <;> omega

/-!
**Workshop.** Prove that every unsuccessful search attains the length bound.

**Hint.** An absent answer implies a failed first comparison whenever a head exists.

**Solution.** On empty input both numbers vanish. Otherwise a successful head would contradict absence. The head fails and the tail search also fails. By induction it spends exactly the tail length, and the first comparison brings the total to the full length.
-/
theorem missCost (xs : List Int) (c : Int) (h : firstHit c xs = none) :
    probes c xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : c ≤ x
    · simp [firstHit, hx] at h
    · simp [firstHit, hx] at h
      simp [probes, hx, ih h, Nat.add_comm]

/-!
# 12. Files and rejected records

An observing run arrives as lines of text. Count malformed lines so that rejected data are visible. Detecting a missing segment also requires independent information such as sequence numbers. A stream is an object that yields lines one at a time. The same function accepts an open text file or a stream built in memory.

The conversion int may raise ValueError. A try block describes the attempted operation, while except handles that specific failure. A with block closes the stream even if another exception interrupts processing. For a disk file use open with the desired path and text encoding.

```python
from io import StringIO

def read_frames(lines):
    good, bad = [], 0
    for line in lines:
        try:
            good.append(int(line))
        except ValueError:
            bad += 1
    return good, bad

with StringIO("7\nbad\n-4\n") as stream:
    assert read_frames(stream) == ([7, -4], 1)
```

**Scope.** The proof starts at the converter output. Successful lines yield some integer and rejected lines yield none. Disk failures, Unicode decoding and the precise grammar recognized by int are external to this model.
-/

def records : List (Option Int) → List Int × Nat
  | [] => ([], 0)
  | none :: xs => ((records xs).1, (records xs).2 + 1)
  | some x :: xs => (x :: (records xs).1, (records xs).2)

/-!
**Lemma.** A rejected first record leaves the list of accepted readings unchanged.

**Proof.** The rejection branch changes only the second field of the returned pair. Projecting the first field gives the accepted readings from the suffix.
-/
theorem rejectedHead (xs : List (Option Int)) :
    (records (none :: xs)).1 = (records xs).1 := rfl

/-!
**Theorem.** The number of accepted readings plus the rejection count equals the number of lines processed.

**Proof.** Induct on the sequence of conversion outcomes. There are no lines in the base case. A rejection increases the second count by one. A success increases the length of the first field by one. In either case exactly one new line has been accounted for.
-/
theorem lineBalance (xs : List (Option Int)) :
    (records xs).1.length + (records xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [records, List.length_cons] <;> omega

/-!
**Exercise.** A file contains seven, an invalid token and negative four on separate lines. Find the accepted sequence and the number of failures.

**Hint.** Distinguish a negative integer from a malformed line.

**Solution.** Both signed integers convert successfully. The middle token fails once. The two successful values remain in their original order, so the result is the list containing seven and negative four together with count one.
-/
theorem recordCase : records [some 7, none, some (-4)] = ([7, -4], 1) := by decide

/-!
# 13. Objects with value semantics

A night report carries two related counts. A class defines the operations available on such a report. Calling the class creates an instance. A method receives that instance through its first parameter, conventionally named self.

The dataclass decorator supplies an initializer and equality by fields. With frozen enabled, ordinary field reassignment is forbidden. The merge method constructs a fresh object, so the two source reports are still available to inspect.

```python
from dataclasses import dataclass

@dataclass(frozen=True)
class Report:
    good: int
    bad: int

    def merge(self, other):
        return Report(self.good + other.good,
                      self.bad + other.bad)

assert Report(3, 1).merge(Report(2, 0)) == Report(5, 1)
```

**Scope.** The caller supplies nonnegative integers. Type annotations document that convention but Python does not enforce it. The corresponding Lean structure uses natural-number fields to enforce nonnegativity.
-/

structure Report where
  good : Nat
  bad : Nat

def merge (a b : Report) : Report := ⟨a.good + b.good, a.bad + b.bad⟩

def lines (a : Report) := a.good + a.bad

/-!
**Lemma.** Merging an empty report on the right preserves both fields.

**Proof.** Both additions have zero as their second argument. The resulting record has the same two fields as its input.
-/
theorem mergeEmpty (a : Report) : merge a ⟨0, 0⟩ = a := by
  cases a
  rfl

/-!
**Theorem.** The count of processed lines in a merged report equals the sum of the two original line counts.

**Proof.** Expand the fields. The merged count groups successes together and failures together. Commutativity and associativity regroup these four terms by observing run instead.
-/
theorem mergeLines (a b : Report) : lines (merge a b) = lines a + lines b := by
  simp only [lines, merge]
  omega

/-!
**Workshop.** Can three teams merge their reports in either grouping and obtain identical reports?

**Hint.** Compare the two fields independently.

**Solution.** Yes. In each field the two groupings differ only in which pair of counts is added first. Associativity of addition gives equality in the success field and in the rejection field, so the records coincide.
-/
theorem mergeAssociative (a b c : Report) :
    merge (merge a b) c = merge a (merge b c) := by
  simp [merge, Nat.add_assoc]

/-!
# 14. Inheritance and a stricter instrument

Two instruments share a reporting interface. One accepts readings at the threshold. The other accepts only values strictly above it. An inherited method can be replaced in a subclass by defining a method with the same name.

The call sensor.accepts(x) chooses a method using the object supplied at run time. The subclass inherits the initialization of cutoff. A common interface is useful only if the client knows which behavioral guarantees are shared.

```python
@dataclass(frozen=True)
class Sensor:
    cutoff: int

    def accepts(self, x):
        return x >= self.cutoff

class StrictSensor(Sensor):
    def accepts(self, x):
        return x > self.cutoff

assert Sensor(4).accepts(4)
assert not StrictSensor(4).accepts(4)
```

**Scope.** Lean represents the two method bodies as predicates, meaning conditions that can be proved or disproved. The proof concerns their input and output behavior, independently of Python method dispatch.
-/

def inclusive (c x : Int) : Prop := c ≤ x
def strictSensor (c x : Int) : Prop := c < x

/-!
**Lemma.** A reading accepted by the strict sensor is accepted by the inclusive sensor.

**Proof.** Being greater than a cutoff entails being at least as large as it. The strict set of accepted readings therefore lies inside the inclusive set.
-/
theorem strictImplies (c x : Int) (h : strictSensor c x) : inclusive c x := by
  unfold strictSensor at h
  unfold inclusive
  omega

/-!
**Theorem.** The two acceptance decisions disagree in favor of the inclusive instrument exactly at the threshold.

**Proof.** Inclusive acceptance puts the reading at or above the cutoff. Strict rejection puts it at or below the same cutoff. Together they force equality. Conversely the cutoff passes the inclusive test and fails the strict one.
-/
theorem boundaryDisagreement (c x : Int) :
    (inclusive c x ∧ ¬ strictSensor c x) ↔ x = c := by
  unfold inclusive strictSensor
  omega

/-!
**Exercise.** Replace a strict comparison with an inclusive comparison by changing only the integer threshold.

**Hint.** Identify the smallest integer strictly greater than c.

**Solution.** The next integer is c plus one. An integer above c is at least that successor, and every integer at or above the successor is strictly greater than c. This argument would fail on a continuous scale.
-/
theorem shiftThreshold (c x : Int) : strictSensor c x ↔ inclusive (c + 1) x := by
  unfold strictSensor inclusive
  omega

/-!
# 15. Halving a search interval

A sorted archive permits another search strategy. Find the first position whose reading reaches the cutoff. The candidate range starts at lo and stops just before hi. A range with equal endpoints is empty.

Floor division chooses the midpoint. If the midpoint reading is too small, sorted order rules out every earlier position as well. Otherwise the midpoint might be the answer, so it becomes the new upper boundary. At exit the common boundary is the insertion position. The length itself is returned when every reading is too small.

```python
def lower_bound(xs, cutoff):
    lo, hi = 0, len(xs)
    while lo < hi:
        mid = (lo + hi) // 2
        if xs[mid] < cutoff:
            lo = mid + 1
        else:
            hi = mid
    return lo

assert lower_bound([2, 4, 4, 9], 4) == 1
assert lower_bound([2, 4, 4, 9], 10) == 4
assert lower_bound([], 0) == 0
```

**Scope.** These results verify index safety and the decrease in candidate count in each branch. They concern the arithmetic of the loop. The search interpretation assumes a nondecreasing sequence and constant-time indexing.
-/

def midIndex (a b : Nat) := (a + b) / 2

/-!
**Lemma.** In a nonempty range, the midpoint is at least the lower endpoint and strictly below the upper endpoint.

**Proof.** The sum of the endpoints is at least twice the lower endpoint and strictly below twice the upper endpoint. Dividing by two and rounding down preserves the required bounds.
-/
theorem midInside (a b : Nat) (h : a < b) : a ≤ midIndex a b ∧ midIndex a b < b := by
  unfold midIndex
  omega

/-!
**Theorem.** Each branch leaves at most half the old number of positions, rounded down.

**Proof.** Writing the original width as twice k or twice k plus one places the midpoint k positions from the left. The left remainder has k positions. Removing the midpoint and everything to its left leaves either k minus one or k positions on the right.
-/
theorem halveWidth (a b : Nat) (h : a < b) :
    midIndex a b - a ≤ (b-a)/2 ∧ b - (midIndex a b + 1) ≤ (b-a)/2 := by
  unfold midIndex
  omega

/-!
**Workshop.** A proposed simplification sets the lower endpoint to the midpoint after a failed comparison. Show why this can loop forever.

**Hint.** Use a range with a single remaining position.

**Solution.** For the range from six up to but excluding seven, floor division of thirteen by two gives six. Retaining that midpoint leaves both endpoints unchanged after failure. Advancing past it gives seven and makes the range empty.
-/
theorem stalledSearch : midIndex 6 7 = 6 ∧ midIndex 6 7 + 1 = 7 := by decide

/-!
# 16. An end-to-end observing run

We can now build a complete small analysis from the earlier functions. Start with a text stream. Retain the successfully parsed readings, correct their bias, select those at or above a reporting threshold and count the rejected lines separately.

There are two legitimate places for the threshold test. Comparing a corrected value with the cutoff is equivalent to comparing the raw count with the cutoff plus the bias. The latter order allows us to discard unneeded frames before calibration. An equivalence proof protects both the values and their order.

```python
def process(stream, bias, cutoff):
    xs, bad = read_frames(stream)
    hits = keep(calibrate(xs, bias), cutoff)
    return hits, Report(len(xs), bad)

with StringIO("14\n?\n17\n6\n17\n") as stream:
    result = process(stream, 12, 5)
    assert result == ([5, 5], Report(4, 1))
```

**Scope.** The proof assumes a single integer bias for the run. Lean starts at the conversion outcomes. The Python example also checks the parser, record construction and stream interface on a concrete input.
-/

def process (rows : List (Option Int)) (b c : Int) :=
  let parsed := records rows
  (keep (calibrate parsed.1 b) c, Report.mk parsed.1.length parsed.2)

/-!
**Lemma.** A corrected reading reaches the cutoff exactly when the raw reading reaches the cutoff plus the bias.

**Proof.** Add the bias to both sides of the corrected comparison. Integer addition preserves order, and subtracting the bias reverses the operation.
-/
theorem rawThreshold (x b c : Int) : c ≤ correct x b ↔ c + b ≤ x := by
  unfold correct
  omega

/-!
**Theorem.** Filtering after correction returns precisely the same list as filtering at the shifted threshold before correction.

**Proof.** Induct on the raw list. Both methods preserve the empty list. At a new first entry the comparison lemma shows that both methods keep it or both discard it. In the former case they output the same corrected value. The induction hypothesis supplies identical tails, including all repeats.
-/
theorem filterBefore (xs : List Int) (b c : Int) :
    keep (calibrate xs b) c = calibrate (keep xs (c+b)) b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keep calibrate at ih ⊢
    by_cases h : c + b ≤ x
    · have h1 := (rawThreshold x b c).mpr h
      simp [h, h1, ih]
    · have h1 : ¬ c ≤ correct x b := fun hx => h ((rawThreshold x b c).mp hx)
      simp [h, h1, ih]

/-!
**Example.** The five-line run in the program yields two detections at five, four valid records and one rejected record.

**Proof.** The valid values are fourteen, seventeen, six and seventeen. Subtract twelve to obtain two, five, negative six and five. Both fives meet the inclusive threshold. The invalid line affects only the report.
-/
theorem runExample :
    let r := process [some 14, none, some 17, some 6, some 17] 12 5
    r.1 = [5,5] ∧ r.2.good = 4 ∧ r.2.bad = 1 := by decide

/-!
**Workshop.** Show that the detection count plus the rejection count never exceeds the input length. Explain when a strict inequality is possible.

**Hint.** Combine the filter length bound with the parser balance.

**Solution.** The number of retained readings is at most the number calibrated. Calibration preserves the number parsed successfully. Adding rejected lines to that number gives the input length. A valid reading below threshold is counted in the report but omitted from the detections, which can make the inequality strict.
-/
theorem runBound (rows : List (Option Int)) (b c : Int) :
    (process rows b c).1.length + (process rows b c).2.bad ≤ rows.length := by
  have hk := keepLength (calibrate (records rows).1 b) c
  rw [calibrationLength] at hk
  have hr := lineBalance rows
  change (keep (calibrate (records rows).1 b) c).length +
    (records rows).2 ≤ rows.length
  omega

end Programming.Python
