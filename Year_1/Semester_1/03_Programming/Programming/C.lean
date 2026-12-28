import Std

namespace Programming.C

/-!
# 01. A clock in four ticks

A light gate records arrival times four times a second. A pulse arrives on tick 11. Does the display say two seconds or three? Start with the question the instrument can answer precisely. How many whole seconds have elapsed?

A C program is text. A compiler translates each source file to object code. A linker connects the pieces, including library routines. In a hosted program the function main starts our work. Use the accompanying measurements.c. It supplies the headers, main and test cases. With a C17 compiler run cc -std=c17 -Wall -Wextra -pedantic measurements.c -o measurements and then run the resulting executable. Leave assertions enabled. A failed assert reports the line and stops the test.

The function below accepts a nonnegative integer named ticks. Its unsigned return type promises another nonnegative integer. Static keeps this name local to the file. Braces group statements, a semicolon ends the return statement and integer division drops the fractional part. In Lean, Nat is the type of nonnegative whole numbers. A theorem gives a claim after the colon and its proof after the assignment sign.

```c
static unsigned whole_seconds(unsigned ticks) {
    return ticks / 4u;
}
```

**Scope.** The clock starts at tick zero. The input must fit in unsigned. Lean verifies the mathematical contract of each function under its stated assumptions. The C executable checks examples. It is not a verified compiler or runtime.
-/

def seconds (ticks : Nat) := ticks / 4

/-!
**Lemma.** At time t ticks the display in seconds, multiplied by four, cannot exceed t.

**Proof.** The quotient counts complete groups of four. Multiplying that quotient by four gives the size of those groups. Any unused ticks can only increase the original count.
-/
theorem displayLower (t : Nat) : 4 * seconds t ≤ t := by
  unfold seconds
  omega

/-!
**Theorem.** Knowing the display s confines the actual tick count to the four integers from 4s through 4s + 3. Conversely, each such count produces s.

**Proof.** Division by four leaves a remainder between zero and three. Thus every input displaying s lies in the stated interval. Conversely a count in the interval completes s groups but falls short of the next one.
-/
theorem displayWindow (t s : Nat) :
    seconds t = s ↔ 4*s ≤ t ∧ t ≤ 4*s + 3 := by
  unfold seconds
  omega

/-!
**Exercise.** What appears at tick 11? Find the earliest subsequent tick at which the display changes.

**Hint.** Compare the last tick of one group with the first tick of the next.

**Solution.** Tick 11 completes two groups and leaves three unused ticks. Tick 12 completes the third group. Consecutive integer ticks have no intervening reading.
-/
theorem clockBoundary : seconds 11 = 2 ∧ seconds 12 = 3 := by decide

/-!
# 02. Choosing a representation

A converter returns a code from 0 through 1023. Its electrical zero has code 512. Relative to that origin the same observation may be negative. A type specifies a set of values and the operations permitted on them. The signed type int can represent every integer from at least −32767 through 32767.

The cast (int) converts the operand before subtraction. Converting only after a subtraction in unsigned arithmetic can hide a very large wrapped value. Parentheses on the right of the assignment distinguish the conversion from the expression it acts on. The local variable raw ceases to exist when the function returns.

Use stdio.h for console input and output, assert.h for checks, stdbool.h for bool, stdint.h for integer types and limits.h for implementation bounds. A header is a file of declarations inserted by a preprocessor directive such as #include. The companion file places these directives before the functions.

```c
static int centre(unsigned code) {
    int raw = (int)code;
    return raw - 512;
}
```

**Scope.** Call only with a ten-bit code. All intermediate values fit in int. Lean uses Int for exact signed arithmetic and states the admissible input range explicitly.
-/

def centre (x : Int) := x - 512

/-!
**Lemma.** The reference code produces zero.

**Proof.** Subtracting a number from itself gives zero.
-/
theorem zeroCode : centre 512 = 0 := by decide

/-!
**Theorem.** Every admissible code produces a value between −512 and 511, and adding 512 recovers the code.

**Proof.** Subtract 512 from both endpoint inequalities. This gives the new bounds. Adding the same constant reverses the translation, so distinct input codes stay distinct.
-/
theorem centreContract (x : Int) (lo : 0 ≤ x) (hi : x ≤ 1023) :
    -512 ≤ centre x ∧ centre x ≤ 511 ∧ centre x + 512 = x := by
  unfold centre
  omega

/-!
**Workshop.** A detector drifts from code 480 to 510. Compute the two signed readings and their change.

**Hint.** Translate before subtracting, then compare with the change in raw codes.

**Solution.** The readings are −32 and −2. Their difference is 30. The origin cancels in a difference because the same 512 is subtracted twice.
-/
theorem driftReading : centre 480 = -32 ∧ centre 510 = -2 ∧
    centre 510 - centre 480 = 30 := by decide

/-!
# 03. A switch that remembers

A noisy signal crosses the trigger level repeatedly. To avoid chatter, use separate thresholds. A reading of at least eight turns a lamp on. A reading of at most five turns it off. Between those levels the previous state persists. This dependence on history is called hysteresis.

The type bool has two logical values, true and false. An if statement evaluates its condition and executes the following statement only when the condition is nonzero. Return ends the current call immediately. Here the final line can run only after both earlier comparisons failed. The function does not itself store a history. The caller supplies the previous state.

```c
static bool lamp(bool previous, unsigned x) {
    if (x >= 8u) return true;
    if (x <= 5u) return false;
    return previous;
}
```

**Scope.** The thresholds count integer units. A comparison cannot overflow. The model describes the state after a sample, without predicting electrical switching times.
-/

def lamp (previous : Bool) (x : Nat) :=
  if 8 ≤ x then true else if x ≤ 5 then false else previous

/-!
**Lemma.** A reading between six and seven inclusive preserves either previous state.

**Proof.** Neither threshold is reached. Both early returns fail, so the final return copies the input state.
-/
theorem memoryBand (p : Bool) (x : Nat) (h : 6 ≤ x) (k : x ≤ 7) :
    lamp p x = p := by
  simp [lamp, show ¬ 8 ≤ x by omega, show ¬ x ≤ 5 by omega]

/-!
**Theorem.** Processing the same reading twice has the same effect as processing it once.

**Proof.** At a high reading both calls return true. At a low reading both return false. In the middle both copy their previous state. These cases exhaust the possibilities.
-/
theorem lampStable (p : Bool) (x : Nat) : lamp (lamp p x) x = lamp p x := by
  by_cases hi : 8 ≤ x
  · simp [lamp, hi]
  by_cases lo : x ≤ 5 <;> simp [lamp, hi, lo]

/-!
**Exercise.** Starting with the lamp off, trace the samples 7, 8, 6, 5.

**Hint.** Carry the output into the next call.

**Solution.** Seven keeps the lamp off. Eight switches it on. Six retains that setting. Five switches it off. The two middle-band readings have different outputs because their histories differ.
-/
theorem lampTrace : lamp false 7 = false ∧ lamp false 8 = true ∧
    lamp true 6 = true ∧ lamp true 5 = false := by decide

/-!
# 04. A contract for addition

A fifteen-minute run reports more events than a 16-bit display can show. A counter can reject a reading, roll over or stop at its largest representable value. We choose the last policy, called saturation. The display ceiling is 65535 even on a machine with a wider unsigned type.

A contract pairs a precondition, which the caller must establish, with a postcondition, which the function promises. The suffix u denotes an unsigned constant. The conditional operator evaluates its test first and then exactly one of the two alternatives. This lets us check the available space before adding.

```c
static unsigned add_events(unsigned n, unsigned delta) {
    unsigned room = 65535u - n;
    return delta > room ? 65535u : n + delta;
}
```

**Scope.** The initial reading must lie in the display range. Even the narrowest conforming unsigned type can represent the ceiling. No overflowing sum is evaluated by the selected branch.
-/

def saturated (n d : Nat) :=
  if d > 65535 - n then 65535 else n + d

/-!
**Lemma.** When the increment fits in the remaining room, the exact sum is at most 65535.

**Proof.** Since the initial count is legal, subtracting it from 65535 is exact. Add the count to both sides of the room bound.
-/
theorem spaceForAddition (n d : Nat) (h : n ≤ 65535) (k : d ≤ 65535 - n) :
    n + d ≤ 65535 := by omega

/-!
**Theorem.** The result equals the smaller of 65535 and the exact mathematical sum.

**Proof.** If the increment exceeds the remaining space, the mathematical sum exceeds the ceiling. Otherwise the preceding bound shows that the sum itself is the smaller value. Equality is handled by the second branch.
-/
theorem saturationLaw (n d : Nat) (h : n ≤ 65535) :
    saturated n d = min 65535 (n+d) := by
  unfold saturated
  split
  · exact (Nat.min_eq_left (by omega)).symm
  · exact (Nat.min_eq_right (by omega)).symm

/-!
**Workshop.** Show that splitting a batch into two increments cannot change the final displayed count. Their sum is a mathematical integer. For a single C call its argument must fit the parameter type. Otherwise use the two calls without forming the sum in C.

**Hint.** Consider whether the first increment already uses up the room.

**Solution.** If the first batch fills the display, the second cannot lower it. Otherwise its initial reading is the exact partial sum. The final test then compares the combined sum with the same ceiling as a single update.
-/
theorem splitBatch (n a b : Nat) (h : n ≤ 65535) :
    saturated (saturated n a) b = saturated n (a+b) := by
  unfold saturated
  repeat first | split | omega

/-!
# 05. A loop with a certificate

A timer delivers pulses in groups of four. At the end of a run we would like to know how many pulses remain in the incomplete group. A while loop checks a guard before each pass. When the test fails, execution continues after the loop. The compound assignment -= subtracts and stores the new value.

Two facts explain a loop. An invariant states what survives every pass. A decreasing nonnegative quantity explains why the loop must finish. Here introduce q, the number of passes already made, as a mathematical bookkeeping variable. The program does not need to store it. The residual r is both data and a termination measure.

```c
static unsigned leftover(unsigned ticks) {
    while (ticks >= 4u) {
        ticks -= 4u;
    }
    return ticks;
}
```

**Scope.** The proof tracks the decomposition of the original count. Production code can use the remainder operator % to avoid a long loop when the count is large.
-/

def accounted (q r : Nat) := 4 * q + r

/-!
**Lemma.** The initial state accounts for all ticks.

**Proof.** Before the first pass no group has been removed. Four times zero contributes nothing, leaving the entire input.
-/
theorem loopStart (t : Nat) : accounted 0 t = t := by simp [accounted]

/-!
**Theorem.** One enabled pass preserves the accounted total and strictly decreases the residual.

**Proof.** Increasing q contributes four. Removing four from r is exact under the guard, so the changes cancel. The residual decreases by a positive amount and stays nonnegative. No infinite sequence of such subtractions can occur.
-/
theorem loopPass (q r : Nat) (h : 4 ≤ r) :
    accounted (q+1) (r-4) = accounted q r ∧ r-4 < r := by
  unfold accounted
  omega

/-!
**Exercise.** Prove that at exit the returned residual equals the original tick count modulo four.

**Hint.** Use both the invariant and the failed guard.

**Solution.** The original total is four times q plus r and r is below four. A multiple of four leaves zero remainder and the remaining r is already a legal remainder.
-/
theorem loopExit (t q r : Nat) (inv : accounted q r = t) (done : r < 4) :
    r = t % 4 := by
  unfold accounted at inv
  omega

/-!
# 06. Arrays and a missing sample

An array stores a sequence of objects of the same type in consecutive memory. The first element of a is a[0]. If n is the number of elements, the last valid position is n − 1 when n is positive. An empty sequence has no valid position at all.

A pointer holds an address or a distinguished null value. In a function parameter, array syntax such as a[] is adjusted to a pointer. It carries no length, so pass n separately. The type size_t represents sizes and indices. Const forbids writing through this access path. In the example the function returns false before accessing the array if the index is invalid. The caller supplies an address for the result. Writing through *out updates that object.

```c
static bool sample(const unsigned a[], size_t n,
                   size_t i, unsigned *out) {
    if (i >= n) return false;
    *out = a[i];
    return true;
}
```

**Scope.** The caller supplies n readable elements and a live writable output object. The model uses a list and reports either some value or none. It proves the index policy given those storage conditions.
-/

def sample : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i+1 => sample xs i

/-!
**Lemma.** Position zero of a nonempty list gives its head, including when that head is zero.

**Proof.** In the nonempty case with index zero, the second clause returns some x. This is a different result from absence.
-/
theorem sampleFirst (x : Nat) (xs : List Nat) : sample (x::xs) 0 = some x := rfl

/-!
**Theorem.** The lookup returns none exactly when the index is at least the length.

**Proof.** Induct on the list, allowing the index to vary. Every index fails on the empty list. With an initial element, index zero succeeds. For a positive index remove the head and decrease the index by one. The index and length decrease together, preserving their order.
-/
theorem sampleMissing (xs : List Nat) (i : Nat) :
    sample xs i = none ↔ xs.length ≤ i := by
  induction xs generalizing i with
  | nil => simp [sample]
  | cons x xs ih =>
    cases i with
    | zero => simp [sample]
    | succ j => simp [sample, ih]

/-!
**Exercise.** A three-element run contains 4, 0 and 9. Distinguish a valid zero from an absent fourth element.

**Hint.** Positions begin at zero.

**Solution.** Position one is present and holds zero. Position three equals the length and must return none. The C test also checks that a failed lookup leaves the output object alone.
-/
theorem missingOrZero : sample [4,0,9] 1 = some 0 ∧
    sample [4,0,9] 3 = none := by decide

/-!
# 07. Exchanging values through pointers

A data acquisition board delivers two channels in reverse order. The caller wants to exchange two stored readings. Function arguments in C are passed by value. Passing an integer therefore copies it. Passing its address copies a pointer, which still leads back to the caller’s object. The expression &x produces the address of x, while *p selects the object addressed by p.

Overwriting the first location immediately would lose its old value. Save that value in a temporary local object before either write. Two pointers that refer to the same object are aliases. In the aliased case both reads give the same initial value and neither write changes it.

```c
static void exchange(unsigned *a, unsigned *b) {
    unsigned saved = *a;
    *a = *b;
    *b = saved;
}
```

**Scope.** Both pointers designate writable unsigned objects. They may coincide or refer to disjoint objects. The pair model describes the values observed before and after the call. Void indicates that the function returns no value.
-/

def exchange (p : Nat × Nat) := (p.2, p.1)

/-!
**Lemma.** An exchange leaves two equal values unchanged.

**Proof.** The pair has the same component in both slots. Reversing the positions therefore returns the original pair.
-/
theorem aliasState (x : Nat) : exchange (x,x) = (x,x) := rfl

/-!
**Theorem.** Two exchanges restore every ordered pair.

**Proof.** Label the initial components x and y. After the first exchange the first slot contains y and the second contains x. Reversing these slots again puts each value in its original place.
-/
theorem exchangeTwice (p : Nat × Nat) : exchange (exchange p) = p := by
  cases p
  rfl

/-!
**Workshop.** Diagnose a version which overwrites the first slot with the second and then copies the new first slot back to the second. When can it pass a test?

**Hint.** Write the final pair as a function of x and y.

**Solution.** Both final entries equal y. The correct answer is (y, x). These pairs agree exactly when y equals x. A test with equal inputs cannot detect this bug.
-/
theorem badExchange (x y : Nat) : (y,y) = exchange (x,y) ↔ y = x := by
  simp [exchange]

/-!
# 08. Counting threshold hits

A trigger counts samples at or above a threshold. This counts occupied sample times, so a long plateau can contribute many hits. To count distinct bursts we would instead have to remember the previous state.

A for loop groups initialization, test and update in its header. The loop starts at i = 0. Each successful test reads the next element. The operator ++ adds one to its operand. At the start of iteration i, count records hits among the first i samples and cannot exceed i. Thus it is safe to increment count even if the chosen size type is narrow. In Lean the empty list is written [] and x :: xs places x before the tail xs.

```c
static size_t hits(const unsigned *a, size_t n, unsigned cut) {
    size_t count = 0;
    for (size_t i = 0; i < n; ++i)
        if (a[i] >= cut) ++count;
    return count;
}
```

**Scope.** The input spans n readable elements. A hit includes equality. The recursive model adds one contribution per element. This is the quantity accumulated by the loop.
-/

def hits (cut : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if cut ≤ x then 1 else 0) + hits cut xs

/-!
**Lemma.** The number of hits cannot exceed the number of samples.

**Proof.** The empty run has zero hits. Adding one sample adds at most one hit and increases the length by exactly one. Apply this step to the bound on the shorter run.
-/
theorem hitLimit (cut : Nat) (xs : List Nat) : hits cut xs ≤ xs.length := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    simp only [hits, List.length_cons]
    split <;> omega

/-!
**Theorem.** Splitting the input into two consecutive buffers preserves the total hit count when the two counts are added.

**Proof.** Induct on the first buffer. When it is empty only the second count remains. Otherwise set the first contribution aside and split the remaining input by induction. Reassociating the sum puts that contribution back in the count of the first buffer.
-/
theorem hitBuffers (cut : Nat) (xs ys : List Nat) :
    hits cut (xs ++ ys) = hits cut xs + hits cut ys := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih => simp [hits, ih, Nat.add_assoc]

/-!
**Exercise.** Prove that raising the threshold cannot raise the hit count.

**Hint.** Compare one sample with both thresholds before considering the rest.

**Solution.** A sample meeting the higher threshold also meets the lower one. The remaining samples satisfy the claim by induction. Add the two inequalities. The impossible case would put x above the higher threshold but below the lower one.
-/
theorem higherThreshold (lo hi : Nat) (h : lo ≤ hi) (xs : List Nat) :
    hits hi xs ≤ hits lo xs := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    simp only [hits]
    split <;> split <;> omega

/-!
# 09. Records that combine

Two telescopes monitor a common target for different lengths of time. Reporting the average of their hit fractions would give equal weight to unequal runs. Keep the numerator and denominator together and combine them before dividing.

A struct groups fields with names. The dot selects a field in a record. Typedef gives the structure the shorter type name Run. Braced initialization supplies fields in declaration order here. Passing or returning a Run by value copies both counters. A valid record has no more hits than samples. The empty record also satisfies this rule, even though its hit fraction is undefined.

```c
typedef struct { size_t yes, all; } Run;

static Run combine(Run a, Run b) {
    Run r = {a.yes + b.yes, a.all + b.all};
    return r;
}
```

**Scope.** Both records are valid and their total sample count must fit in size_t. This also bounds the total hits. Lean uses pairs in the same field order, with exact mathematical sums.
-/

def combine (a b : Nat × Nat) := (a.1 + b.1, a.2 + b.2)
def valid (r : Nat × Nat) := r.1 ≤ r.2

/-!
**Lemma.** The empty record is a left identity for combination.

**Proof.** Adding zero to each component of the incoming pair leaves that pair unchanged.
-/
theorem emptyRun (a : Nat × Nat) : combine (0,0) a = a := by
  simp [combine]

/-!
**Theorem.** Combining two valid records gives a valid record.

**Proof.** The first hit count is bounded by the first sample count. The same inequality holds in the second record. Adding these inequalities bounds the new numerator by the new denominator.
-/
theorem validCombination (a b : Nat × Nat) (ha : valid a) (hb : valid b) :
    valid (combine a b) := Nat.add_le_add ha hb

/-!
**Workshop.** A short observation has one hit in one sample. A longer observation has zero hits in nine. Find the combined record and decide whether its hit fraction equals one half.

**Hint.** Use the combined denominator and double the hit count to test for one half.

**Solution.** There is one hit in ten observations. Doubling one gives two, which differs from ten. Averaging the separate fractions would incorrectly predict a half.
-/
theorem weightedRun : combine (1,1) (0,9) = (1,10) ∧
    2 * (combine (1,1) (0,9)).1 ≠ (combine (1,1) (0,9)).2 := by decide

/-!
# 10. One word, two channels

Two four-bit readings fit in eight bits. A bit is a binary digit. Four bits in base two distinguish the sixteen values from zero to fifteen. To create a packet, move the first reading left by four places and place the second in the vacant low positions.

The left shift multiplies a bounded unsigned input by sixteen here. Bitwise OR combines the disjoint groups. Right shift removes the four low bits. Bitwise AND with 15 keeps only those four bits because the binary expansion of 15 has exactly four ones. An integer used to select bits in this way is called a mask. The packet is a number so its meaning does not depend on byte order in storage.

```c
static unsigned packet(unsigned hi, unsigned lo) {
    return (hi << 4u) | lo;
}
static unsigned upper(unsigned word) { return word >> 4u; }
static unsigned lower(unsigned word) { return word & 15u; }
```

**Scope.** Each field lies in 0 through 15. We use the positional arithmetic of the disjoint fields. The largest encoded word is 255. The code relies on unsigned, with at least 16 value bits.
-/

def packet (hi lo : Nat) := 16 * hi + lo
def unpack (word : Nat) := (word / 16, word % 16)

/-!
**Lemma.** The packet fits in eight bits whenever both fields fit in four.

**Proof.** The largest high field contributes 240 and the largest low field adds 15. Their sum is 255, strictly below 256.
-/
theorem packetWidth (hi lo : Nat) (h : hi < 16) (k : lo < 16) :
    packet hi lo < 256 := by
  unfold packet
  omega

/-!
**Theorem.** Dividing the packet into quotient and remainder recovers the original pair.

**Proof.** The high field contributes an exact multiple of sixteen. The low field is smaller than sixteen, so it accounts for the entire remainder without carrying into the quotient.
-/
theorem unpackPacket (hi lo : Nat) (k : lo < 16) :
    unpack (packet hi lo) = (hi,lo) := by
  apply Prod.ext <;> simp only [unpack, packet] <;> omega

/-!
**Exercise.** Can two distinct legal pairs produce the same packet?

**Hint.** Apply the decoder to both sides of a proposed equality.

**Solution.** Equal inputs to the decoder give equal outputs. The recovery theorem identifies those outputs with the original pairs. Hence a collision would force the pairs to be equal.
-/
theorem packetUnique (a b c d : Nat) (hb : b < 16) (hd : d < 16)
    (h : packet a b = packet c d) : (a,b) = (c,d) := by
  have eq := congrArg unpack h
  rwa [unpackPacket a b hb, unpackPacket c d hd] at eq

/-!
# 11. A string needs a boundary

An instrument identifies a channel with a short label. In C a string is a sequence of char objects ending in a zero character, written '\0'. The zero is part of its storage but does not count toward its length. The literal "UV" therefore occupies three characters. Single quotes denote one character constant and double quotes delimit a string literal.

A fixed-size record may be full of nonzero characters. A function that expects termination could then read beyond the record. Instead, search only the available positions. Return n to report that no terminator was found. The prefix length can be zero when the very first character is already the terminator.

```c
static size_t label_size(const char *s, size_t n) {
    for (size_t i = 0; i < n; ++i)
        if (s[i] == '\0') return i;
    return n;
}
```

**Scope.** Here n is the number of readable characters, including space for a terminator if present. The Lean model stores character codes as naturals and distinguishes zero from every other code.
-/

def labelSize : List Nat → Nat
  | [] => 0
  | c::cs => if c = 0 then 0 else 1 + labelSize cs

/-!
**Lemma.** The reported prefix length never exceeds the storage length.

**Proof.** An empty record permits no reads. A zero at the first position returns zero. A nonzero first character contributes one and leaves a shorter record, where the bound holds by induction.
-/
theorem prefixBound (s : List Nat) : labelSize s ≤ s.length := by
  induction s with
  | nil => simp [labelSize]
  | cons c s ih =>
    simp only [labelSize, List.length_cons]
    split <;> omega

/-!
**Theorem.** Returning the full length is equivalent to there being no zero code anywhere in the record.

**Proof.** The empty record contains no zero and both lengths are zero. For a nonempty record, a zero at the head shortens the prefix immediately. A nonzero head increases both lengths by one. Equality then reduces to the absence of a zero in the tail.
-/
theorem noTerminator (s : List Nat) : labelSize s = s.length ↔ 0 ∉ s := by
  induction s with
  | nil => simp [labelSize]
  | cons c s ih =>
    by_cases h : c = 0
    · simp [labelSize, h]
    · simp [labelSize, h, Nat.add_comm 1, ih, Ne.symm h]

/-!
**Exercise.** A buffer contains character codes 85, 86, 0 and 90. What lengths are reported when the search limit is four and when it is two?

**Hint.** Compare each reported length to its own search limit.

**Solution.** Both results are two. With four available positions this means a terminator was found. With only two it means the visible prefix fills the entire available range.
-/
theorem sameLengthDifferentStatus :
    labelSize [85,86,0,90] = 2 ∧ labelSize [85,86] = 2 := by decide

/-!
# 12. Decoding decimal text

A display transmits exactly two decimal characters per reading. The character '7' is a code for a printed symbol. To get the integer seven, subtract the code of '0'. The C execution character set places the ten decimal digits next to one another in increasing order.

A decoder should reject a malformed field before changing the result. The operator || means logical or and stops as soon as a true operand decides the answer. The extra parentheses around the second digit subtraction preserve the intended grouping. Validating both characters first makes each conversion to unsigned safe.

```c
static bool decimal_pair(const char *s, unsigned *out) {
    if (s[0] < '0' || s[0] > '9') return false;
    if (s[1] < '0' || s[1] > '9') return false;
    *out = 10u * (unsigned)(s[0] - '0')
         + (unsigned)(s[1] - '0');
    return true;
}
```

**Scope.** The caller supplies at least two readable characters and one writable output. The model begins with nonnegative digit offsets. Negative offsets are rejected by the C lower-bound guards.
-/

def decode (a b : Nat) : Option Nat :=
  if a < 10 ∧ b < 10 then some (10*a + b) else none

/-!
**Lemma.** Decoding fails exactly when at least one offset is ten or greater.

**Proof.** If both offsets are smaller than ten the successful branch returns a value. Otherwise at least one fails its upper-bound test and the function returns none.
-/
theorem badDigit (a b : Nat) : decode a b = none ↔ 10 ≤ a ∨ 10 ≤ b := by
  unfold decode
  split
  · simp; omega
  · simp; omega

/-!
**Theorem.** Any accepted number is strictly below one hundred.

**Proof.** On success the tens digit is at most nine and the units digit is at most nine. The largest result is ninety plus nine. On failure there is no accepted number.
-/
theorem fieldBound (a b n : Nat) (h : decode a b = some n) : n < 100 := by
  unfold decode at h
  split at h
  · simp only [Option.some.injEq] at h
    omega
  · contradiction

/-!
**Workshop.** Prove that every integer from zero through 99 can be sent as a two-digit field, including those needing a leading zero.

**Hint.** Use the quotient and remainder on division by ten.

**Solution.** The upper bound on the number forces its quotient below ten. The remainder is below ten by division. Decoding multiplies the quotient by ten and adds the remainder, reconstructing the number.
-/
theorem fieldRoundTrip (n : Nat) (h : n < 100) :
    decode (n / 10) (n % 10) = some n := by
  unfold decode
  rw [if_pos (by omega)]
  exact congrArg some (Nat.div_add_mod n 10)

/-!
# 13. A file is a sequence of attempts

A log holds fields back to back. A complete field occupies two characters without a separator. FILE, declared in stdio.h, represents a stream. The function fgetc returns the next character as an int or the special negative value EOF. Store the result in int until after the comparison. The indicator ferror distinguishes a read failure from ordinary end of input.

An enumeration gives names to the possible outcomes. A missing first character at a clean boundary means the run is complete. A missing second character is a broken frame. A successful pair still needs digit validation. The function below consumes at most two characters and preserves the old output on any unsuccessful path.

```c
typedef enum { READY, FINISHED, BROKEN } Status;

static Status read_pair(FILE *in, unsigned *out) {
    int a = fgetc(in);
    if (a == EOF) return ferror(in) ? BROKEN : FINISHED;
    int b = fgetc(in);
    if (b == EOF) return BROKEN;
    if (a < '0' || a > '9' || b < '0' || b > '9')
        return BROKEN;
    char pair[2] = {(char)a, (char)b};
    return decimal_pair(pair, out) ? READY : BROKEN;
}
```

**Scope.** Assume a readable stream with clear indicators initially and eight-bit input bytes. The formal model counts framing outcomes for valid digits and successful reads up to end of input. Device errors are handled separately by the C code.
-/

def frames (bytes : Nat) := (bytes / 2, bytes % 2)

/-!
**Lemma.** A stream can leave at most one unpaired character.

**Proof.** After forming all complete pairs, a remainder of two or more would itself form another pair. The remainder on division by two must be zero or one.
-/
theorem frameRemainder (n : Nat) : (frames n).2 ≤ 1 := by
  unfold frames
  simp only
  omega

/-!
**Theorem.** Reading one complete pair advances the completed count by one and preserves whether a partial field remains.

**Proof.** Write the length as twice a quotient plus a remainder smaller than two. Adding two increases the quotient by exactly one while leaving the remainder unchanged.
-/
theorem addPair (n : Nat) : frames (n+2) = ((frames n).1 + 1, (frames n).2) := by
  apply Prod.ext <;> simp only [frames] <;> omega

/-!
**Exercise.** A log ends after the characters 0, 7, 1, 2 and 9. Determine the completed fields and describe the last attempted read.

**Hint.** Group from the beginning.

**Solution.** The first two pairs decode to 7 and 12. The fifth digit lacks its partner. A clean end marker was expected before that digit, so the last call reports a broken frame.
-/
theorem truncatedLog : frames 5 = (2,1) ∧ decode 0 7 = some 7 ∧
    decode 1 2 = some 12 := by decide

/-!
# 14. Storage lifetime and ownership

A local array stops existing when execution leaves its block. Returning a pointer to it would leave a pointer with no live array to access. To keep a run after its creator returns, allocate storage with malloc from stdlib.h. The caller takes responsibility for releasing a successful allocation exactly once with free. Access after release is invalid.

A size request must be checked before multiplying. SIZE_MAX from stdint.h is the largest value of size_t. The expression sizeof *p gives the size of one referenced object in bytes. No element is read by that expression here. A null pointer signals that no buffer is supplied. Our policy uses this signal also for an empty request.

```c
static unsigned *new_run(size_t n) {
    unsigned *p;
    if (n == 0 || n > SIZE_MAX / sizeof *p) return NULL;
    p = malloc(n * sizeof *p);
    if (p == NULL) return NULL;
    for (size_t i = 0; i < n; ++i) p[i] = 0u;
    return p;
}
```

**Scope.** Lean verifies the size test and a model of initialized contents. A valid request can still fail. Allocator behaviour, provenance, ownership and the actual lifetime of memory remain C obligations.
-/

def fresh (n : Nat) := List.replicate n (0 : Nat)

/-!
**Lemma.** A successful model allocation contains exactly the requested number of elements.

**Proof.** Replicating zero n times contributes one element for each requested slot. The list length of a replication is its repeat count.
-/
theorem freshLength (n : Nat) : (fresh n).length = n := by simp [fresh]

/-!
**Theorem.** For any positive element size w and byte limit m, the test n ≤ m / w is equivalent to n times w fitting within m.

**Proof.** If n groups fit within the integer quotient, their combined size cannot exceed m. Conversely, if n times w fits, then at least n full groups fit. The largest number of full groups is precisely the quotient. This tests the product without evaluating a potentially overflowing expression.
-/
theorem allocationGuard (n w m : Nat) (h : 0 < w) :
    n ≤ m / w ↔ n * w ≤ m := Nat.le_div_iff_mul_le h

/-!
**Workshop.** Suppose a simulated storage system has limit 255 bytes and elements of four bytes. Identify the last legal positive request and the first oversized one.

**Hint.** Work with the integer quotient first.

**Solution.** The quotient of 255 by four is 63. The request for 63 uses 252 bytes while 64 would require 256. Three unused bytes cannot hold another element.
-/
theorem smallAllocator : 255 / 4 = (63 : Nat) ∧ 63 * 4 ≤ (255 : Nat) ∧
    255 < (64 : Nat) * 4 := by decide

/-!
# 15. Passing behaviour as data

Two instruments share a controller. One reports a raw count while another triples its input. A function pointer lets the controller choose a transformation at run time. A function passed to another function for later use is often called a callback.

The declaration of Rule names a pointer to a function that takes one unsigned value and returns another. The call f(a[i]) applies the selected function. The array elements are overwritten, so keep a copy of the original data if a later analysis needs them. The Lean representation instead constructs a fresh list with the same output values.

```c
typedef unsigned (*Rule)(unsigned);

static unsigned triple(unsigned x) { return 3u * x; }

static void transform(unsigned *a, size_t n, Rule f) {
    for (size_t i = 0; i < n; ++i) a[i] = f(a[i]);
}
```

**Scope.** Every array element is live and writable. The callback is valid, deterministic and free of side effects. Each exact result fits in unsigned. In particular, triple requires x ≤ UINT_MAX / 3.
-/

def scaleAll (f : Nat → Nat) (xs : List Nat) := xs.map f

/-!
**Lemma.** Applying a rule preserves the number of samples.

**Proof.** Each input element is replaced by one output. For an empty list no replacements occur. Extending the input adds exactly one output. This is the length property of list mapping.
-/
theorem scaleLength (f : Nat → Nat) (xs : List Nat) :
    (scaleAll f xs).length = xs.length := by simp [scaleAll]

/-!
**Theorem.** Applying f and then g to the entire buffer gives the same values as applying their composition in a single pass.

**Proof.** At each index the first pass produces f of the original entry. The second computes g of that result. No other index intervenes under the purity assumption. The map composition identity expresses this pointwise argument for the whole list.
-/
theorem onePass (f g : Nat → Nat) (xs : List Nat) :
    scaleAll g (scaleAll f xs) = scaleAll (fun x => g (f x)) xs := by
  simp [scaleAll, List.map_map, Function.comp_def]

/-!
**Workshop.** Can tripling and adding a bias of one be interchanged? Give a test that detects a reversal.

**Hint.** Start with one reading equal to zero.

**Solution.** Tripling zero and adding one gives one. Adding one first and then tripling gives three. This single different output is enough to disprove interchangeability.
-/
theorem calibrationOrder :
    scaleAll (fun x => 3*x+1) [0] ≠ scaleAll (fun x => 3*(x+1)) [0] := by
  decide

/-!
# 16. Recursion and a search boundary

A detector run may contain a long quiet interval before the first nonzero count. The function below returns the number of leading zeros. When it equals n there was no detection. A recursive call solves a smaller instance of the same problem.

The first test stops at an empty run before dereferencing a pointer. Otherwise *a reads the current value. A nonzero head needs no skipping. For zero, move the pointer by one element and shorten the length by one. In C pointer arithmetic steps in units of the referenced type. A pointer just beyond the final element may be formed but cannot be dereferenced.

```c
static size_t quiet(const unsigned *a, size_t n) {
    if (n == 0 || *a != 0u) return 0;
    return 1u + quiet(a + 1, n - 1);
}
```

**Scope.** Use a valid array and a run short enough for the call stack. The formal result bounds the returned index. It does not promise that a finite stack can hold arbitrary recursion depths.
-/

def quiet : List Nat → Nat
  | [] => 0
  | x :: xs => if x = 0 then 1 + quiet xs else 0

/-!
**Lemma.** The returned quiet length lies within the full run length.

**Proof.** An empty run or an immediate hit yields zero. Each skipped zero contributes one and leaves an answer bounded by the remaining length. This also bounds the sum during the return from recursion.
-/
theorem quietBound (xs : List Nat) : quiet xs ≤ xs.length := by
  induction xs with
  | nil => simp [quiet]
  | cons x xs ih =>
    simp only [quiet, List.length_cons]
    split <;> omega

/-!
**Theorem.** The returned length equals the entire length exactly when every reading is zero.

**Proof.** An empty list satisfies both conditions. With a nonzero first element the quiet length is zero while the total is positive, and the first element violates the all-zero condition. With a zero first element both lengths increase by one and the remaining condition concerns the tail.
-/
theorem quietAll (xs : List Nat) :
    quiet xs = xs.length ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp [quiet]
  | cons x xs ih =>
    by_cases h : x = 0
    · subst x
      simp [quiet, Nat.add_comm 1, ih]
    · simp [quiet, h]

/-!
**Exercise.** A burst begins with a nonzero reading x. Prove that appending any later observations after x cannot change the first detection after two initial zeros.

**Hint.** Trace just the first three calls.

**Solution.** Each zero adds one and passes the remaining run along. The third call sees x and returns zero without looking at the suffix. The two pending additions therefore give two.
-/
theorem firstBurst (x : Nat) (h : x ≠ 0) (tail : List Nat) :
    quiet (0 :: 0 :: x :: tail) = 2 := by simp [quiet, h]

/-!
# 17. Quantization before floating point

A device measures speed in eighths of a metre per second. A reading of 13 represents 1.625 m/s. The operator / on two integers would drop the fractional part. A cast to double requests floating-point arithmetic, which uses a finite set of representable numbers. Binary fractions such as 13/8 are exact in ordinary binary64. A decimal fraction such as 1/10 generally requires rounding in binary.

To send a whole number of metres per second, round to nearest with ties upward. Add half a unit, which is four ticks, then discard the fractional part by integer division. The bound below is expressed directly in ticks. It is a statement about quantization, independent of how the displayed decimal text is formatted.

```c
static double in_metres_per_second(unsigned ticks) {
    return (double)ticks / 8.0;
}

static unsigned round_speed(unsigned ticks) {
    return (ticks + 4u) / 8u;
}
```

**Scope.** Inputs are nonnegative and at most 32767 ticks. The displayed examples assume binary64 with ordinary correctly rounded operations. Lean checks exact integer rounding, not all floating-point evaluations.
-/

def roundSpeed (ticks : Nat) := (ticks + 4) / 8

/-!
**Lemma.** A speed that is already a whole number of units survives rounding unchanged.

**Proof.** Eight times the speed is an exact multiple of eight ticks. Adding four leaves a remainder of four, too small to change the quotient.
-/
theorem wholeSpeed (v : Nat) : roundSpeed (8*v) = v := by
  unfold roundSpeed
  omega

/-!
**Theorem.** The reconstructed reading is at most four ticks above and at most three ticks below the input.

**Proof.** Let q be the quotient after adding four. Then 8q is at most ticks + 4, while ticks + 4 is at most 8q + 7. Rearranging the second inequality gives the lower-side error bound. The unequal bounds record the direction chosen for ties.
-/
theorem roundBounds (t : Nat) :
    8 * roundSpeed t ≤ t + 4 ∧ t ≤ 8 * roundSpeed t + 3 := by
  unfold roundSpeed
  omega

/-!
**Workshop.** Find two consecutive readings on opposite sides of a rounding change and exhibit the maximum positive error.

**Hint.** Test eleven and twelve ticks.

**Solution.** Eleven becomes one whole unit and twelve becomes two. At twelve, reconstruction gives sixteen, four ticks above the original. That attains the bound even though the physical reading changed by only one tick.
-/
theorem roundBoundary : roundSpeed 11 = 1 ∧ roundSpeed 12 = 2 ∧
    8 * roundSpeed 12 = 12 + 4 := by decide

/-!
# 18. One second of motion

Two speeds u and v are recorded one second apart. Under the assumption of linear variation between readings, the distance is the area beneath the straight segment on a speed-time graph. This trapezoid has mean height (u + v)/2. Its width is one second. If the inputs are whole metres per second, the doubled distance is an integer measured in half-metres.

Store that doubled value until the final display. Dividing by two once per interval could discard a half-metre repeatedly. Below the model connects the trapezoid to a uniform increase in speed. The same sum treats decreasing endpoints in the opposite order.

```c
static unsigned doubled_step(unsigned u, unsigned v) {
    return u + v;
}
```

**Scope.** The two speeds are nonnegative and their sum fits in unsigned. Linear interpolation is a model assumption. The theorem concerns the exact discrete formula, including the factor of two in its units.
-/

def step (u v : Nat) := u + v

/-!
**Lemma.** Reversing the order of the two speeds leaves the distance estimate unchanged.

**Proof.** The doubled distance is a sum. Commutativity leaves that sum unchanged when the endpoints are exchanged.
-/
theorem reverseStep (u v : Nat) : step u v = step v u := Nat.add_comm u v

/-!
**Theorem.** When the final speed exceeds the initial speed by a, the doubled distance consists of twice the initial speed plus a.

**Proof.** Substitute v = u + a in the endpoint sum. Combine the two copies of u. In the diagram the first term is twice the rectangle and the second is twice the triangular excess.
-/
theorem rectangleAndTriangle (u a : Nat) : step u (u+a) = 2*u + a := by
  unfold step
  omega

/-!
**Exercise.** Compare summing two half-metre steps before division with dividing each separately. Use successive speeds 0, 1, 0.

**Hint.** Look at the parity of each doubled step.

**Solution.** Both doubled steps equal one. Adding before division gives two divided by two, or one metre. Separate integer divisions both give zero. The loss has accumulated to a full metre.
-/
theorem prematureDivision :
    (step 0 1 + step 1 0) / 2 = 1 ∧ step 0 1 / 2 + step 1 0 / 2 = 0 := by
  decide

/-!
# 19. From a pair to a whole trajectory

A sequence of n observations provides n − 1 adjacent intervals when n is positive. The previous function already knows how to handle one interval. A loop can now accumulate those contributions. Start at position one because the computation looks back to the previous position. With exactly one observation the body never runs.

The invariant after processing position i is that the accumulator contains the doubled distance up to and including the interval ending at i. In the model, path2 takes the current speed and a list of future speeds. One recursive step consumes one future reading. Unfolding the model and advancing the loop both add the same contribution.

```c
static unsigned doubled_path(const unsigned *v, size_t n) {
    unsigned sum = 0;
    for (size_t i = 1; i < n; ++i)
        sum += doubled_step(v[i - 1], v[i]);
    return sum;
}
```

**Scope.** The formal path starts with at least one observation. Inputs are accessible and nonnegative. Every intermediate sum must fit in unsigned. The following bound supplies a way to check this before processing a run.
-/

def path2 (v : Nat) : List Nat → Nat
  | [] => 0
  | w::ws => step v w + path2 w ws

/-!
**Lemma.** Three consecutive observations u, v, w give doubled distance u + 2v + w.

**Proof.** The two intervals have contributions u + v and v + w. The interior sample is shared between them and therefore occurs twice. Each endpoint occurs only once.
-/
theorem middleWeight (u v w : Nat) :
    path2 u [v,w] = u + 2*v + w := by
  simp only [path2, step]
  omega

/-!
**Theorem.** If each observed speed is at most 4096, the doubled distance is at most 8192 times the number of intervals.

**Proof.** Induct on the list of future speeds. With no interval the sum and bound are both zero. Otherwise the first contribution is at most twice 4096. Apply the induction hypothesis starting at the second reading, then add the first contribution. This argument also applies to each processed prefix.
-/
theorem pathBound (u : Nat) (ws : List Nat) (hu : u ≤ 4096)
    (hw : ∀ w ∈ ws, w ≤ 4096) :
    path2 u ws ≤ 8192 * ws.length := by
  induction ws generalizing u with
  | nil => simp [path2]
  | cons v vs ih =>
    have hv := hw v (by simp)
    have rest := ih v hv (fun w h => hw w (by simp [h]))
    simp only [path2, step, List.length_cons]
    omega

/-!
**Workshop.** A bus logs eight readings in a single packet. Show that the bound keeps every such run within a 16-bit unsigned accumulator.

**Hint.** Count intervals rather than samples.

**Solution.** The starting reading is followed by at most seven others. The largest permitted accumulated value is therefore 8192 times seven, or 57344. This is below 65536, so there is room even on the minimum-width implementation.
-/
theorem packetFits (u : Nat) (ws : List Nat) (hu : u ≤ 4096)
    (hw : ∀ w ∈ ws, w ≤ 4096) (hn : ws.length ≤ 7) :
    path2 u ws < 65536 := by
  have h := pathBound u ws hu hw
  omega

/-!
# 20. A distance report with an error budget

The final instrument receives one to eight speed readings, one second apart, each in eighths of a metre per second. It must output doubled distance in half-metres using rounded whole speeds. Reject out-of-range readings before committing the answer. A temporary array keeps the converted values local. The caller sees either a complete report or an unchanged output.

Compare the result with the trapezoid sum computed directly in the original ticks. The latter counts sixteenths of a metre because a speed tick is one eighth and the trapezoid divides by two. Each output half-metre corresponds to eight such units. That factor of eight puts the exact and rounded sums on one scale.

```c
static bool report(const unsigned *t, size_t n, unsigned *out) {
    if (n == 0 || n > 8) return false;
    unsigned v[8];
    for (size_t i = 0; i < n; ++i) {
        if (t[i] > 32767u) return false;
        v[i] = round_speed(t[i]);
    }
    *out = doubled_path(v,n);
    return true;
}
```

**Scope.** For an accepted packet the theorem bounds rounding relative to the unrounded discrete sum. The bound excludes sensor bias, variation in time spacing and the difference between real motion and the straight-line interpolation.
-/

def report2 (u : Nat) (ws : List Nat) :=
  path2 (roundSpeed u) (ws.map roundSpeed)

/-!
**Lemma.** A reading of at most 32767 ticks always rounds to at most 4096.

**Proof.** The largest shifted numerator is 32771. Integer division by eight gives 4096 and a remainder of three. A smaller numerator cannot produce a larger quotient.
-/
theorem acceptedReading (u : Nat) (h : u ≤ 32767) : roundSpeed u ≤ 4096 := by
  unfold roundSpeed
  omega

/-!
**Theorem.** Every accepted packet produces a doubled distance below 65536.

**Proof.** The first reading and all remaining readings satisfy the tick bound, so every rounded speed satisfies the speed bound. Mapping the rounding operation does not change the length. At most seven intervals remain. Apply the preceding packet bound to the converted sequence.
-/
theorem acceptedFits (u : Nat) (ws : List Nat) (hu : u ≤ 32767)
    (hw : ∀ w ∈ ws, w ≤ 32767) (hn : ws.length ≤ 7) :
    report2 u ws < 65536 := by
  apply packetFits _ _ (acceptedReading u hu)
  · intro w h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact acceptedReading t (hw t ht)
  · simpa using hn

/-!
**Theorem.** For k intervals, eight times the rounded report exceeds the raw doubled sum by at most 8k. In the other direction the raw sum exceeds the scaled report by at most 6k.

**Proof.** A rounded endpoint contributes at most four ticks too much or three too few by Chapter 17. Each interval has two endpoints, so its excess is at most eight and its shortfall at most six. An empty path incurs no error. Prefixing one interval adds these bounds to those for the tail. Induction gives the result even when neighbouring errors reinforce each other. Dividing the bounds by sixteen expresses the distance error in metres.
-/
theorem distanceBudget (u : Nat) (ws : List Nat) :
    8 * report2 u ws ≤ path2 u ws + 8 * ws.length ∧
    path2 u ws ≤ 8 * report2 u ws + 6 * ws.length := by
  unfold report2
  induction ws generalizing u with
  | nil => simp [path2]
  | cons v vs ih =>
    have h₁ := roundBounds u
    have h₂ := roundBounds v
    have rest := ih v
    simp only [List.map_cons, path2, step, List.length_cons]
    omega

/-!
**Workshop.** The speeds at successive seconds are 0, 2, 4 and 6 m/s. Predict the integer report, reconstruct the distance and check for rounding loss. Then find a one-interval trace that attains the upper error bound.

**Hint.** Convert all speeds into ticks before calling the instrument. Test a tie at both endpoints for the second task.

**Solution.** The inputs are 0, 16, 32 and 48. The doubled contributions are 2, 6 and 10. Their sum is 18 half-metres, or nine metres. The raw doubled sum is 144 and equals eight times the report. For two readings of four ticks, both ties round up. The raw sum is eight but the scaled report is sixteen. The eight-unit difference reaches the upper bound.
-/
theorem fieldTrial : report2 0 [16,32,48] = 18 ∧
    report2 0 [16,32,48] / 2 = 9 ∧
    path2 0 [16,32,48] = 8 * report2 0 [16,32,48] ∧
    8 * report2 4 [4] = path2 4 [4] + 8 := by decide

end Programming.C
