import Std

namespace Programming.Cpp

/-!
# 01. A time stamp is an expression

Use the accompanying instrument.cpp. It supplies the standard headers, type aliases and main function. Compile with c++ -std=c++17 -Wall -Wextra -pedantic instrument.cpp -o instrument and run the executable with assertions enabled.

A digital counter gives a whole number of seconds. To print a time stamp we need both the number of complete minutes and the seconds left over. A C++ function names the input type, the output type and the expression that computes the answer.

The name U abbreviates std::uint32_t, a 32-bit unsigned integer. The wider type Wide abbreviates std::uint64_t. A semicolon ends a statement. Integer division by 60 drops the remainder, and % recovers it. A pair stores the two outputs in order.

```cpp
std::pair<U, U> split_time(U s) {
    return {s / 60, s % 60};
}
```

**Scope.** Inputs fit in U. Division is by a fixed positive number. Lean uses natural numbers because these outputs and the reconstructed total fit in the original range.
-/

def clock (s : Nat) := (s / 60, s % 60)

/-!
**Lemma.** The second field is always less than sixty.

**Proof.** The remainder is bounded by the positive divisor. Apply the remainder bound with divisor sixty.
-/
theorem secondBound (s : Nat) : (clock s).2 < 60 := by
  exact Nat.mod_lt s (by decide : 0 < 60)

/-!
**Theorem.** The two fields determine the original count.

**Proof.** A quotient counts complete groups. Multiplying it by sixty and adding the remainder restores the dividend.
-/
theorem clockRestores (s : Nat) : 60 * (clock s).1 + (clock s).2 = s := by
  exact Nat.div_add_mod s 60

/-!
**Exercise.** A log records 125 seconds. What pair appears?

**Hint.** Find the largest multiple of sixty below 125.

**Solution.** Two full groups use 120 seconds. The five remaining seconds fill the other field.
-/
theorem clockTest : clock 125 = (2, 5) := by decide

/-!
# 02. Types and wraparound

A device has 256 dial positions numbered from 0 to 255. Turning from the last position to the first is intended here. On a bank balance it would be a bug. Choose a representation only after deciding what a boundary should mean.

The conversion to Wide occurs before addition. It protects the intermediate sum even at the largest U input. The final conversion to U is exact because a residue modulo 256 is at most 255.

```cpp
U advance(U x) {
    return static_cast<U>((Wide{x} + 1) % 256);
}
```

**Scope.** The dial function also normalizes out-of-range readings. The model describes this explicit reduction, without assuming that signed overflow wraps.
-/

def advance (x : Nat) := (x + 1) % 256

/-!
**Theorem.** The next reading is a valid position for every input.

**Proof.** Division by 256 leaves a residue strictly below 256, even if the original input was larger than one turn.
-/
theorem dialRange (x : Nat) : advance x < 256 := by
  exact Nat.mod_lt _ (by decide)

/-!
**Example.** The reading after 255 is zero.

**Proof.** The next integer is exactly one full turn. It has remainder zero.
-/
theorem dialWrap : advance 255 = 0 := by decide

/-!
**Exercise.** Prove that advancing agrees with ordinary addition before the last mark.

**Hint.** Bound the dividend.

**Solution.** If x is below 255 then x + 1 is below 256. The quotient is zero, so the input to the reduction is already the remainder.
-/
theorem dialInterior (x : Nat) (h : x < 255) : advance x = x + 1 := by
  exact Nat.mod_eq_of_lt (by omega)

/-!
# 03. Branching without underflow

A sensor measures elapsed time using two unsigned readings. The clocks can arrive out of order. Direct subtraction can then produce a very large number. A branch compares the readings first.

The expression before the question mark is a Boolean test. Only the selected branch is evaluated. Both branches here subtract the smaller value from the larger. This is a safe pattern even when one input is zero.

```cpp
U gap(U a, U b) {
    return a < b ? b - a : a - b;
}
```

**Scope.** The result is the absolute gap between two readings on a common linear clock. A clock that rolls over during the experiment needs a different model.
-/

def gap (a b : Nat) := if a < b then b - a else a - b

/-!
**Lemma.** Reversing the readings leaves the gap unchanged.

**Proof.** If the readings differ, reversal chooses the opposite branch with the same subtraction. Equal readings give zero in either order.
-/
theorem gapSymmetric (a b : Nat) : gap a b = gap b a := by
  unfold gap
  split <;> split <;> omega

/-!
**Theorem.** Exactly equal readings have gap zero, and no unequal pair does.

**Proof.** In the strict branch the positive difference cannot vanish. In the other branch zero means the first value is at most the second as well as at least as large.
-/
theorem gapZero (a b : Nat) : gap a b = 0 ↔ a = b := by
  unfold gap
  split <;> omega

/-!
**Workshop.** If the later reading is b and b is at least a, recover b from a and the gap.

**Hint.** Separate equality from strict order.

**Solution.** Equal readings add zero. Otherwise the gap is b minus a, and adding a reverses that subtraction.
-/
theorem restoreTime (a b : Nat) (h : a ≤ b) : a + gap a b = b := by
  unfold gap
  split <;> omega

/-!
# 04. Functions and contracts

An instrument must not send a value above its rated ceiling. A contract pairs a precondition on the input with a postcondition on the result. Here every unsigned value is accepted and the output must lie below or at the ceiling.

Arguments are passed by value. Assigning to the local parameter would leave the caller’s variable unchanged. The function returns the smaller input. A second call should therefore leave the result alone.

```cpp
U clip(U x, U ceiling) {
    return std::min(x, ceiling);
}
```

**Scope.** Clipping with a fixed ceiling discards information above the limit. These guarantees concern the output, not the recovery of the original signal.
-/

def clip (x cap : Nat) := min x cap

/-!
**Lemma.** The clipped value is at most the ceiling.

**Proof.** The smaller of two values cannot exceed the second.
-/
theorem clipBound (x cap : Nat) : clip x cap ≤ cap := Nat.min_le_right _ _

/-!
**Theorem.** Clipping twice has the same effect as clipping once.

**Proof.** After one pass the result already satisfies the bound. Taking the minimum again therefore returns that first result.
-/
theorem clipTwice (x cap : Nat) : clip (clip x cap) cap = clip x cap := by
  exact Nat.min_eq_left (clipBound x cap)

/-!
**Exercise.** Find two different readings that give the same output with ceiling eight.

**Hint.** Use the first two readings above the ceiling.

**Solution.** Both nine and ten exceed eight. Taking the smaller value in each comparison yields eight.
-/
theorem clipLoss : 9 ≠ (10 : Nat) ∧ clip 9 8 = clip 10 8 := by decide

/-!
# 05. Iteration and a conserved total

A logger stores a long exposure as full one-minute blocks and a residual count. Instead of dividing, imagine repeatedly removing sixty seconds. The loop condition is checked before each pass.

The variable q counts completed passes. The assignment -= decreases the remaining seconds, and ++ increments the block count. The expression 60q + s is an invariant, meaning its value stays constant across an iteration.

```cpp
std::pair<U,U> chunks(U s) {
    U q = 0;
    while (s >= 60) { s -= 60; ++q; }
    return {q, s};
}
```

**Scope.** The loop makes progress whenever its guard is true. This arithmetic argument assumes sufficient execution time and does not estimate wall-clock cost.
-/

def packed (q s : Nat) := 60 * q + s

/-!
**Lemma.** Each enabled pass decreases the remaining seconds.

**Proof.** At least sixty seconds remain. Removing sixty is an exact subtraction and leaves strictly less.
-/
theorem chunkProgress (s : Nat) (h : 60 ≤ s) : s - 60 < s := by omega

/-!
**Theorem.** One enabled iteration preserves the packed total.

**Proof.** Increasing q adds sixty to the first term. Subtracting sixty from s cancels that change exactly under the guard.
-/
theorem chunkStep (q s : Nat) (h : 60 ≤ s) :
    packed (q + 1) (s - 60) = packed q s := by
  unfold packed
  omega

/-!
**Workshop.** Prove that when the loop exits, both fields agree with direct division.

**Hint.** Use the exit condition as a remainder bound.

**Solution.** The residual is below sixty and the total is sixty times q plus that residual. Quotient and remainder are uniquely fixed by those two facts.
-/
theorem chunkExit (q s : Nat) (h : s < 60) : clock (packed q s) = (q,s) := by
  unfold clock packed
  apply Prod.ext <;> simp only <;> omega

/-!
# 06. A recursive pulse train

One pulse is emitted per tick. The first pulse contributes one unit, the second two, and so on. A recursive function can compute the total by removing the last pulse and solving the smaller problem.

The base case returns zero without another call. Each nonzero call reduces n by one, so it eventually reaches the base. Returning through the suspended calls adds back the removed contributions in order.

```cpp
Wide pulse(U n) {
    if (n == 0) return 0;
    return Wide{n} + pulse(n-1);
}
```

**Scope.** The exact total for U magnitudes fits in Wide. Deep recursion can exhaust the call stack. Use this implementation for small traces, and an iterative accumulator for long runs.
-/

def pulse : Nat → Nat
  | 0 => 0
  | n+1 => (n+1) + pulse n

/-!
**Lemma.** The empty trace has no charge.

**Proof.** The base branch directly returns zero.
-/
theorem pulseBase : pulse 0 = 0 := rfl

/-!
**Theorem.** Extending a trace by one pulse strictly increases its total.

**Proof.** Unfold the nonempty branch. The new term is the old total plus a positive integer.
-/
theorem pulseGrows (n : Nat) : pulse n < pulse (n+1) := by
  rw [pulse]
  omega

/-!
**Exercise.** What is the total after four ticks?

**Hint.** Unwind from the base.

**Solution.** The successive totals are zero, one, three, six and ten.
-/
theorem pulseFour : pulse 4 = 10 := by decide

/-!
# 07. Strings and record boundaries

A counter emits letters H and L for high and low samples. A string is a sequence of characters. We want to count the H samples without assuming a fixed trace length.

The type const std::string& borrows the caller’s string for reading without a copy. The range loop visits each stored character once. A failed comparison contributes zero, so a stray character is ignored by design.

```cpp
std::size_t highs(const std::string& s) {
    std::size_t n = 0;
    for (char c : s) if (c == 'H') ++n;
    return n;
}
```

**Scope.** The model uses a list of characters. It describes ASCII records whose lengths fit the return type. It does not validate the alphabet.
-/

def highs : List Char → Nat
  | [] => 0
  | c :: cs => (if c = 'H' then 1 else 0) + highs cs

/-!
**Lemma.** Prepending H increases the count by one.

**Proof.** The first comparison succeeds. The tail has not changed, so it contributes the original count.
-/
theorem highStep (s : List Char) : highs ('H' :: s) = 1 + highs s := by simp [highs]

/-!
**Theorem.** The count never exceeds the length of the record.

**Proof.** Induct on the list. An empty trace contributes zero. Adding a character increases the count by at most one while increasing the available length by exactly one.
-/
theorem highBound (s : List Char) : highs s ≤ s.length := by
  induction s with
  | nil => simp [highs]
  | cons c cs ih =>
    simp only [highs, List.length_cons]
    split <;> omega

/-!
**Exercise.** Process LHH followed by a question mark.

**Hint.** Test each character against H.

**Solution.** Only positions two and three match. The unrecognized final symbol contributes zero.
-/
theorem highTest : highs ['L', 'H', 'H', '?'] = 2 := by decide

/-!
# 08. Structures and translation

Two counters share the same origin. Group their values in a record so a transformation cannot accidentally forget the second channel. A struct gives names to the fields and a type to the whole collection.

The dot selects a field. In the return statement the braces fill both fields in declaration order. The parameter p is a copy. The input record therefore remains available for comparison with the shifted one.

```cpp
struct Pair { U left, right; };
Pair shift(Pair p, U d) {
    return {p.left + d, p.right + d};
}
```

**Scope.** Assume each translated coordinate fits in U. The natural-number proof has no wraparound. It is the contract a caller must satisfy before using this implementation.
-/

def shift (p : Nat × Nat) (d : Nat) := (p.1 + d, p.2 + d)

/-!
**Theorem.** A common shift preserves the gap.

**Proof.** Adding the same offset preserves order. Subtract the shifted lower reading from the shifted higher reading. The two offsets cancel in either branch.
-/
theorem shiftGap (a b d : Nat) : gap (a+d) (b+d) = gap a b := by
  unfold gap
  split <;> split <;> omega

/-!
**Example.** Shifting the record (3, 5) by seven gives (10, 12).

**Proof.** Add seven to each component separately. The gap stays two.
-/
theorem shiftCase : shift (3,5) 7 = (10,12) := by decide

/-!
**Exercise.** Show that two consecutive shifts can be fused into a single pass.

**Hint.** Compare the two coordinates separately.

**Solution.** In each coordinate we add d and then e. Associativity combines these offsets, so the pair agrees field by field.
-/
theorem shiftFuse (p : Nat × Nat) (d e : Nat) :
    shift (shift p d) e = shift p (d + e) := by
  simp [shift, Nat.add_assoc]

/-!
# 09. Vectors and safe lookup

A vector owns a resizable sequence of samples. Positions begin at zero. A vector of length n has no position n. A lookup needs a policy for missing samples as well as a computation for present ones.

The code first checks the index against size(). Only the true branch calls the indexing operator. A missing entry is reported as zero, a deliberate compromise when zero is a valid sample.

```cpp
U read_at(const std::vector<U>& x, std::size_t i) {
    return i < x.size() ? x[i] : 0;
}
```

**Scope.** The data are stable during a call. Lean lists and C++ vectors agree here on the values at each position, though their access costs differ.
-/

def readAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => readAt xs i

/-!
**Lemma.** Position zero of a nonempty vector returns its first element.

**Proof.** A nonempty vector passes the bounds check at zero. The head clause of the model returns the stored value.
-/
theorem readHead (x : Nat) (xs : List Nat) : readAt (x::xs) 0 = x := rfl

/-!
**Theorem.** Every index at least as large as the length returns zero.

**Proof.** Induct on the vector. The empty case uses the default. In the nonempty case the index must be positive. Remove one element and decrease the index together, preserving the inequality.
-/
theorem readOutside (xs : List Nat) (i : Nat) (h : xs.length ≤ i) : readAt xs i = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    cases i with
    | zero => omega
    | succ i => exact ih i (by omega)

/-!
**Workshop.** Show that the fallback cannot distinguish a recorded zero from a missing value.

**Hint.** Compare a singleton and an empty vector.

**Solution.** Reading zero at the head gives zero. The same index in the empty vector also returns zero, this time through the fallback.
-/
theorem missingAmbiguity : readAt [0] 0 = readAt [] 0 := rfl

/-!
# 10. A class invariant

An exposure controller keeps a bounded setting. A class can hide its representation and offer only operations that preserve a rule. The constructor establishes that rule before the first method call.

The private field is initialized to zero. A public method increments only below the limit, and the const observer reads without mutating. The invariant is that the current setting never exceeds ten.

```cpp
class Level {
    U n = 0;
public:
    void raise() { if (n < 10) ++n; }
    U value() const { return n; }
};
```

**Scope.** The model is sequential. It covers the constructor and the only mutating operation shown, with no external modification of storage.
-/

def raiseLevel (n : Nat) := if n < 10 then n + 1 else n

/-!
**Lemma.** The initial setting is legal.

**Proof.** The constructor writes zero, which lies below ten.
-/
theorem initialLegal : (0 : Nat) ≤ 10 := by decide

/-!
**Theorem.** Every legal setting remains legal after one call.

**Proof.** Below ten the next integer is at most ten. At ten the guard fails and the object remains unchanged. This establishes preservation for every reachable state by induction on calls.
-/
theorem raiseLegal (n : Nat) (h : n ≤ 10) : raiseLevel n ≤ 10 := by
  unfold raiseLevel
  split <;> omega

/-!
**Exercise.** Does one call repair an illegally initialized value of eleven?

**Hint.** Evaluate the guard first.

**Solution.** Eleven fails the guard. The value stays eleven, so the invariant needs its initialization hypothesis.
-/
theorem badInitial : raiseLevel 11 > 10 := by decide

/-!
# 11. Combining batches

Two instruments fill separate vectors. To account for all events we can concatenate their data or add their subtotals. An accumulator carries a sum from one loop iteration to the next.

The initial value Wide{0} sets the type used by std::accumulate. A plain 0 would choose an int accumulator. Widening only the return value would be too late to protect the additions.

```cpp
Wide total(const std::vector<U>& v) {
    return std::accumulate(v.begin(), v.end(), Wide{0});
}
```

**Scope.** The exact sum must fit in Wide. Nonnegative inputs then ensure that every intermediate subtotal fits as well.
-/

def total : List Nat → Nat
  | [] => 0
  | x::xs => x + total xs

/-!
**Lemma.** The total of a singleton is its entry.

**Proof.** The first term contributes its value and the empty suffix contributes zero.
-/
theorem oneTotal (x : Nat) : total [x] = x := by simp [total]

/-!
**Theorem.** The total of a concatenation equals the sum of the two totals.

**Proof.** Induct on the first batch. An empty batch contributes zero. Otherwise set the first entry aside, apply the induction hypothesis to the remaining batches and reassociate the additions.
-/
theorem totalAppend (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

/-!
**Workshop.** Show that swapping two complete batches leaves the total unchanged.

**Hint.** Split both totals first.

**Solution.** Apply the concatenation result twice. The two subtotals occur in reverse order, and addition is commutative.
-/
theorem swapBatches (xs ys : List Nat) : total (xs ++ ys) = total (ys ++ xs) := by
  rw [totalAppend, totalAppend, Nat.add_comm]

/-!
# 12. Reading a stream safely

Read whitespace-separated unsigned decimal inputs until extraction fails or reaches the end. Newlines alone do not stop the scan. Extraction can accept a sign or only the numeric prefix of a token, so start with validated nonnegative inputs. The extraction operation itself must decide whether another value exists. Testing the end flag before reading can process a stale value on the final pass.

The loop tries to extract a whole number. It stops on failure and discards the failed attempt. Each successful number contributes at most ten to the final score. The result is a sum of clipped values.

```cpp
Wide score(std::istream& in) {
    Wide sum = 0;
    U x;
    while (in >> x) sum += clip(x, 10);
    return sum;
}
```

**Scope.** The stream model begins after successful parsing and uses nonnegative integers that fit in U. The sum must fit in Wide. Parsing errors and hardware failure are outside the formal input domain.
-/

def score (xs : List Nat) := total (xs.map (fun x => clip x 10))

/-!
**Lemma.** An empty input produces zero.

**Proof.** Mapping over no entries yields an empty list. Its total is the initial accumulator.
-/
theorem emptyScore : score [] = 0 := rfl

/-!
**Theorem.** A parsed record of length n contributes at most ten times n.

**Proof.** Induct on the record. The empty score is zero. A new entry adds at most ten by the clipping bound. Adding ten to the old bound gives exactly the new bound.
-/
theorem scoreBound (xs : List Nat) : score xs ≤ 10 * xs.length := by
  induction xs with
  | nil => simp [score, total]
  | cons x xs ih =>
    have hx := clipBound x 10
    change clip x 10 + score xs ≤ 10 * (xs.length + 1)
    omega

/-!
**Workshop.** A stream yields 5 and 40 before a malformed token. Score the successful prefix and check its bound.

**Hint.** Clip each entry before adding.

**Solution.** The first contributes five and the second ten. Their sum is fifteen, at most twenty. Later tokens are outside the parsed prefix.
-/
theorem scoreCase : score [5,40] = 15 ∧ score [5,40] ≤ 20 := by decide

end Programming.Cpp
