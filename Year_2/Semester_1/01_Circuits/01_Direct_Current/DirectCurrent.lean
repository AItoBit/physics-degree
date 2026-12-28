import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DirectCurrent

/-!
# Direct Current

A battery on a bench is marked 12 V. The load receives only 10 V.
What happened to the other two volts? Following that question from charge
to energy to a measurement is one route through this book.

Draw a dot for each node, meaning a set of points joined by ideal wire.
An edge joins two nodes and carries an arrow chosen by the analyst. A negative
answer means that the actual conventional current runs against the arrow.
Use real numbers throughout. Current in amperes counts coulombs per second,
voltage in volts counts joules per coulomb and power in watts counts joules
per second. Lean checks numerical relations after conversion to these units.
A prime on a function means its derivative with respect to time.

**Routes.** For a first reading work through Chapters 1–5 in order. Follow
a meter reading through Chapters 6–9, or pursue an energy audit through
Chapters 9–13. Try each workshop on paper with the proof covered. Translate
each hypothesis back into a label on the drawing.

## 1. Moving charge and choosing a reference

**Scope.** Work over a finite time interval. The charge transferred is the
signed average current times the duration. A potential difference is the
initial potential minus the final potential along an oriented edge.

**Lemma.** Moving the voltage reference by a constant leaves a drop unchanged.

**Proof.** The constant enters the initial and final readings once each.
Subtraction gives a positive and a negative copy which sum to zero.
-/
lemma reference_shift (u v c : ℝ) : (u + c) - (v + c) = u - v := by
  ring

/-!
**Theorem.** Suppose edge A carries charge q and edge B carries charge s
over the same nonzero duration t. If both arrows enter a collector, the
average incoming current is the sum of the two average currents.

**Proof.** Replace q and s by their current times duration. Factor the
common t out of the numerator. Since the duration is nonzero it cancels.
-/
theorem collector (q s a b t : ℝ) (ht : t ≠ 0)
    (ha : q = a * t) (hb : s = b * t) : (q + s) / t = a + b := by
  rw [ha, hb, ← add_mul, mul_div_cancel_right₀ _ ht]

/-!
**Example.** A 25 mA pulse lasts 80 ms. It delivers 2 mC.

**Proof.** The prefix milli divides the number by one thousand. Multiply the
two converted readings to get 2000 millionths of a coulomb, or 2 thousandths.
-/
theorem pulse : (25 / 1000 : ℝ) * (80 / 1000) = 2 / 1000 := by
  norm_num

/-!
**Exercise.** A branch carries signed current i along a drop u − v.
Reverse the orientation of the branch. Does its power change?

**Hint.** Change both readings referred to the arrow.

**Solution.** The reversed current is −i. Its new voltage v − u is the
negative of the old one. Multiplying the two negatives restores the product.
-/
theorem reversed_power (u v i : ℝ) : (v - u) * (-i) = (u - v) * i := by
  ring

/-!
## 2. Resistance and dissipation

**Scope.** A linear resistor obeys v = ri with fixed resistance r in ohms.
The arrow enters the terminal labelled positive. The product vi is power
absorbed by the element. Real materials can depart from this linear model.

**Lemma.** A nonzero resistance determines the current from the drop.

**Proof.** Interchange the two factors on the right of the resistor law
and divide by r. A zero resistance would leave the current undetermined.
-/
lemma ohmic_current (v r i : ℝ) (hr : r ≠ 0) (h : v = r * i) : i = v / r := by
  apply (eq_div_iff hr).mpr
  rw [mul_comm, h]

/-!
**Theorem.** A resistor of nonnegative resistance absorbs nonnegative
power for either orientation of the current.

**Proof.** Substitute ri for v in vi. The current then occurs twice,
so the product is r times its square. Both factors are nonnegative.
-/
theorem passive (v r i : ℝ) (hr : 0 ≤ r) (h : v = r * i) : 0 ≤ v * i := by
  rw [h, mul_assoc]
  exact mul_nonneg hr (mul_self_nonneg i)

/-!
**Example.** At 12 V a 144 Ω resistor draws one twelfth of an ampere
and absorbs one watt.

**Proof.** Divide 12 by 144, cancel 12, then multiply the result by 12 V.
-/
theorem one_watt : (12 / 144 : ℝ) = 1 / 12 ∧ (12 : ℝ) * (12 / 144) = 1 := by
  constructor <;> norm_num

/-!
**Exercise.** A device restricts ideal dissipation to a budget b.
If r is positive, find the exact condition on the square of the current.

**Hint.** Solve the inequality before taking any square roots.

**Solution.** Collect the two current factors. Dividing by positive r
preserves the order and gives i² ≤ b/r. Multiplying back recovers the
original condition. This is a model budget, never an equipment safety rating.
-/
theorem budget (r i b : ℝ) (hr : 0 < r) : r * i * i ≤ b ↔ i ^ 2 ≤ b / r := by
  rw [le_div_iff₀ hr, sq, mul_comm (i * i), mul_assoc]

/-!
## 3. Series paths and loops

**Scope.** In steady state an intermediate node with no other branches
stores no net charge. The same current therefore passes through its two
neighbours. A loop here has a single potential assigned to each node.

**Lemma.** The sum of oriented drops around a triangle is zero.

**Proof.** Start at u and visit v and w before returning to u. Each
potential is added on departure and subtracted on arrival.
-/
lemma loop (u v w : ℝ) : (u - v) + (v - w) + (w - u) = 0 := by
  ring

/-!
**Theorem.** Two series resistors between potentials u and w have total
drop equal to their summed resistance times the common current.

**Proof.** Add the two component laws. The intermediate potential v
cancels as in the loop lemma. Factor i on the right.
-/
theorem series (u v w r s i : ℝ) (h : u - v = r * i) (k : v - w = s * i) :
    u - w = (r + s) * i := by
  rw [add_mul, ← h, ← k]
  ring

/-!
**Example.** Two drops from 9 V to 3 V and then to ground correspond
to 200 Ω and 100 Ω carrying 30 mA. Their sum accounts for all 9 V.

**Proof.** Multiply 0.03 by each resistance to check 6 V and 3 V.
The series theorem adds these drops without a second current calculation.
-/
theorem two_drops : (9 : ℝ) - 0 = (200 + 100) * (30 / 1000) := by
  exact series 9 3 0 200 100 (30 / 1000) (by norm_num) (by norm_num)

/-!
**Exercise.** A source e drives a resistor r followed by s to ground.
Find the intermediate potential v when r + s is nonzero.

**Hint.** First solve the series equation for the common current.

**Solution.** Add e − v = ri and v = si to obtain e = (r + s)i.
Divide by the sum. The second resistor then drops se/(r + s), which
is the potential of its upper terminal relative to ground.
-/
theorem divider (e v r s i : ℝ) (hn : r + s ≠ 0)
    (h : e - v = r * i) (k : v = s * i) : v = s * e / (r + s) := by
  have he : e = (r + s) * i := by rw [add_mul, ← h, ← k]; ring
  rw [k, ohmic_current e (r+s) i hn he, mul_div_assoc]

/-!
## 4. Parallel paths and a nested network

**Scope.** Kirchhoff's current law at a steady node sets total current
entering equal to total current leaving. Conductance g is measured in
siemens and gives current gv for a voltage drop v. A zero conductance
represents an open branch.

**Lemma.** Two parallel conductances combine by addition.

**Proof.** The endpoints fix a common drop v. Add both outgoing currents
and take out the shared factor v by distributivity.
-/
lemma parallel (g h v : ℝ) : g * v + h * v = (g + h) * v := by
  exact (add_mul g h v).symm

/-!
**Theorem.** If the incoming current is i and g + h is nonzero, the
first branch carries the fraction g/(g + h) of i.

**Proof.** Use the lemma in the node equation. The total current is now
(g + h)v. Substitute this into the proposed share and cancel the sum.
-/
theorem current_split (g h i v : ℝ) (hn : g + h ≠ 0)
    (hi : i = g * v + h * v) : g * v = g / (g + h) * i := by
  rw [hi, parallel]
  field_simp

/-!
**Example.** A 6 A source drives 2 S and 1 S in parallel at 2 V.
The first branch takes 4 A.

**Proof.** The current law reads 6 = 4 + 2. The first share is two
thirds. Apply it to 6 to recover 4.
-/
theorem split_six : (4 : ℝ) = 2 / (2 + 1) * 6 := by
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
    current_split 2 1 6 2 (by norm_num) (by norm_num)

/-!
**Exercise.** Insert a series resistor r before the parallel pair. Given
input voltage e, find the voltage v across the pair.

**Hint.** Eliminate the series current using the node equation.

**Solution.** The input drop is the sum of ri and v. Replace i by
(g + h)v, factor out v and divide by 1 + r(g + h). If the second
branch opens, set h to zero directly in this expression.
-/
theorem nested (e r i g h v : ℝ) (hi : i = g * v + h * v) (he : e = r * i + v)
    (hn : 1 + r * (g + h) ≠ 0) : v = e / (1 + r * (g + h)) := by
  apply (eq_div_iff hn).mpr
  rw [he, hi]
  ring

/-!
## 5. Solving coupled networks

**Scope.** A node method takes potentials as unknowns. A mesh method takes
loop currents as unknowns and subtracts them on a shared edge. All sources
and conductances in this chapter are fixed.

**Lemma.** The weighted node equation g(u − x) + h(v − x) = 0 determines
x as the weighted average of the two source potentials when g + h ≠ 0.

**Proof.** Move the terms involving x to the other side. They have common
factor x and remaining coefficient g + h. Divide by that coefficient.
-/
lemma millman (g h u v x : ℝ) (hn : g + h ≠ 0)
    (hb : g * (u - x) + h * (v - x) = 0) : x = (g * u + h * v) / (g + h) := by
  apply (eq_div_iff hn).mpr
  linarith

/-!
**Theorem.** Superposition applies to the node balance. Add two solutions
with unchanged conductances and the result solves the summed source problem.

**Proof.** Expand each new voltage difference as a sum of the two old
differences. Distribute conductances and group by source experiment.
The two groups vanish separately by the two balance assumptions.
-/
theorem superposition (g h a b c d x y : ℝ)
    (hx : g * (a - x) + h * (b - x) = 0) (hy : g * (c - y) + h * (d - y) = 0) :
    g * ((a + c) - (x + y)) + h * ((b + d) - (x + y)) = 0 := by
  linarith

/-!
**Example.** Connect 8 V and 2 V to one node through conductances 2 S
and 1 S. The node is at 6 V.

**Proof.** The total conductance is 3 S, and the weighted source sum
is 18 A. The quotient is 6 V by the lemma.
-/
theorem measured_node (x : ℝ) (h : 2 * (8 - x) + 1 * (2 - x) = 0) : x = 6 := by
  rw [millman 2 1 8 2 x (by norm_num) h]
  norm_num

/-!
**Exercise.** Two clockwise mesh currents x and y traverse a shared 1 Ω
edge in opposite directions. Each loop has one more 1 Ω resistor. Sources
supply rises a and b respectively. Recover both currents.

**Hint.** The first loop drop is x + (x − y). Double that loop equation
and add the second.

**Solution.** The drops are 2x − y and 2y − x. Twice the first plus the
second cancels y to give 3x = 2a + b. Interchanging their roles gives
3y = a + 2b. Divide each by three.
-/
theorem meshes (a b x y : ℝ) (hx : x + (x - y) = a) (hy : y + (y - x) = b) :
    x = (2 * a + b) / 3 ∧ y = (a + 2 * b) / 3 := by
  constructor <;> linarith

/-!
## 6. Workshop on measurement error

**Scope.** A voltmeter draws current through an input resistance m. Regard
the observed circuit as an ideal source e with a positive series resistance r.
A bridge compares two divider outputs with an ideal zero-current detector.

**Lemma.** The shortfall between the unloaded voltage e and the meter
reading em/(r + m) is er/(r + m), provided the sum is nonzero.

**Proof.** Write e with denominator r + m. Expanding its numerator produces
er + em. The term em cancels the numerator of the reading.
-/
lemma loading_error (e r m : ℝ) (hn : r + m ≠ 0) :
    e - e * m / (r + m) = e * r / (r + m) := by
  field_simp
  ring

/-!
**Theorem.** When e, r and m are positive the displayed voltage is
strictly smaller than the unloaded voltage.

**Proof.** The numerator er of the error is positive, as is its denominator.
The positive difference means that the reading is strictly below e.
-/
theorem underread (e r m : ℝ) (he : 0 < e) (hr : 0 < r) (hm : 0 < m) :
    e * m / (r + m) < e := by
  apply sub_pos.mp
  rw [loading_error e r m (add_pos hr hm).ne']
  exact div_pos (mul_pos he hr) (add_pos hr hm)

/-!
**Example.** A 10 V source with 1 kΩ series resistance reads 9 V on a
9 kΩ instrument.

**Proof.** The kilo prefix cancels from the resistance ratio. Nine of
ten equal parts of the source voltage reach the instrument.
-/
theorem reading : (10 : ℝ) * 9 / (1 + 9) = 9 := by
  norm_num

/-!
**Exercise.** A bridge has left arms a above b, right arms c above d.
Characterize equal divider fractions when both column sums are nonzero.

**Hint.** Compare the fractions without changing either numerator.

**Solution.** Cross multiplication gives b(c + d) = d(a + b). Each
side contains bd. Removing it leaves bc = ad. Add bd back and reverse
the multiplication to see that the condition also suffices.
-/
theorem bridge (a b c d : ℝ) (hl : a + b ≠ 0) (hr : c + d ≠ 0) :
    b / (a + b) = d / (c + d) ↔ b * c = a * d := by
  rw [div_eq_div_iff hl hr]
  constructor <;> intro h <;> linarith

/-!
## 7. Calibration and four-terminal sensing

**Scope.** Model a sensor by a linear range between two endpoints.
Write the fraction of span as x, so that x = 0 means the low endpoint
and x = 1 the high endpoint. Treat sense leads as drawing zero current.

**Lemma.** The current signal I = 4 + 16x, expressed in mA, is inverted
by subtracting four and dividing by sixteen.

**Proof.** Subtract the offset from the signal. Only the span contribution
16x remains. Cancelling the nonzero scale gives the original fraction.
-/
lemma invert_signal (x : ℝ) : ((4 + 16 * x) - 4) / 16 = x := by
  ring

/-!
**Theorem.** If the two calibration endpoints are distinct, a reading
a + (b − a)x corresponds to a unique fraction of span.

**Proof.** Two equal readings have equal differences from a. Subtract
the two differences to obtain (b − a)(x − y) = 0. The first factor
cannot vanish by the endpoint assumption. Hence x − y is zero.
-/
theorem unique_calibration (a b x y : ℝ) (h : b ≠ a)
    (k : a + (b - a) * x = a + (b - a) * y) : x = y := by
  have hn : (b - a) * (x - y) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (sub_ne_zero.mpr h))

/-!
**Example.** A device reads 16 mA on a scale from −20 to 80 degrees.
The indicated value is 55 degrees.

**Proof.** The signal lies twelve of sixteen mA above the bottom reading.
Three quarters of the hundred-degree span is 75 degrees. Add that to −20.
-/
theorem temperature_signal : (-20 : ℝ) + (80 - (-20)) * ((16 - 4) / 16) = 55 := by
  norm_num

/-!
**Exercise.** A specimen of resistance r has current leads of resistances
a and b. At nonzero test current i compare a two-terminal voltage taken
across everything with a four-terminal voltage sensed at the specimen.

**Hint.** Divide the difference in measured voltages by the common current.

**Solution.** The voltages are (a + r + b)i and ri. Taking their
difference removes ri and leaves (a + b)i. The excess inferred
resistance equals a + b after cancelling i.
-/
theorem lead_error (a b r i : ℝ) (hi : i ≠ 0) :
    ((a + r + b) * i - r * i) / i = a + b := by
  rw [← sub_mul, mul_div_cancel_right₀ _ hi]
  ring

/-!
## 8. A battery as a two-terminal network

**Scope.** Take current i positive out of the positive terminal. The
open-circuit voltage e and internal resistance r are constant. A load
sees v = e − ri. This straight line is the Thévenin description of the
port. No chemical dynamics are assumed.

**Lemma.** For nonzero r the same port obeys the Norton equation
i = e/r − v/r, and conversely.

**Proof.** Merge the fractions and multiply by r. This gives ir = e − v.
Move v to the other side and subtract ri to recover the terminal
equation. Each operation is reversible.
-/
lemma norton (e v r i : ℝ) (hr : r ≠ 0) :
    v = e - r * i ↔ i = e / r - v / r := by
  rw [← sub_div, eq_div_iff hr]
  constructor <;> intro h <;> linarith

/-!
**Theorem.** Two distinct current readings on the same port recover
the internal resistance as the voltage decrease divided by current increase.

**Proof.** Subtract the second terminal voltage from the first. The open
voltage cancels. The remaining term is r times the second current minus
r times the first. Divide by their nonzero difference.
-/
theorem identify_port (e r i j u v : ℝ) (hd : j ≠ i)
    (hu : u = e - r * i) (hv : v = e - r * j) : r = (u - v) / (j - i) := by
  apply (eq_div_iff (sub_ne_zero.mpr hd)).mpr
  rw [hu, hv]
  ring

/-!
**Example.** A 12 V battery supplies 2 A at 10 V and gives 12 V
on open circuit. Its internal resistance is one ohm.

**Proof.** The zero-current reading fixes e at twelve. Subtract 10 V
and divide the 2 V loss by the increase of 2 A.
-/
theorem battery_test (r : ℝ) (h : 10 = 12 - r * 2) : r = 1 := by
  rw [identify_port 12 r 0 2 12 10 (by norm_num) (by ring) h]
  norm_num

/-!
**Exercise.** Account for every watt produced by the ideal source.

**Hint.** Multiply the port equation by the output current.

**Solution.** Multiplication gives vi = ei − ri². Rearrange the terms.
The internal and terminal powers sum to ei. In the example 20 W reaches
the load and 4 W heats the internal resistance.
-/
theorem battery_power (e r i v : ℝ) (hv : v = e - r * i) :
    e * i = v * i + r * i ^ 2 := by
  rw [hv]
  ring

/-!
## 9. Workshop on the best load

**Scope.** A resistive load s draws current e/(r + s). Its absorbed
power is P(s) = s(e/(r + s))². Take the source resistance r positive
and load resistance s nonnegative. The objective is delivered power.

**Lemma.** Subtracting four times rs from the square of the total
resistance leaves the square of the mismatch.

**Proof.** Expand (r + s)² as r² + 2rs + s². Removing 4rs flips
the middle sign and completes (r − s)².
-/
lemma mismatch (r s : ℝ) : (r + s) ^ 2 - 4 * r * s = (r - s) ^ 2 := by
  ring

/-!
**Theorem.** The power delivered to any allowed load is at most e²/(4r).

**Proof.** Multiply the desired inequality by positive 4r(r + s)².
On subtracting the left from the right, the difference becomes
e²((r + s)² − 4rs). The lemma makes this a product of two squares,
which cannot be negative.
-/
theorem maximum_transfer (e r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) :
    s * (e / (r + s)) ^ 2 ≤ e ^ 2 / (4 * r) := by
  have ht : 0 < r + s := add_pos_of_pos_of_nonneg hr hs
  have h := mul_nonneg (sq_nonneg e) (sq_nonneg (r - s))
  rw [← mismatch] at h
  field_simp
  linarith

/-!
**Example.** The bound is attained when s = r, for any nonzero r.

**Proof.** The total resistance is 2r. Squaring the current gives
e²/(4r²), so the extra factor r in load power cancels one power of r.
-/
theorem matched_load (e r : ℝ) (hr : r ≠ 0) :
    r * (e / (r + r)) ^ 2 = e ^ 2 / (4 * r) := by
  rw [← two_mul]
  field_simp
  ring

/-!
**Exercise.** At a matched load, what fraction of the electrical power
generated in the ideal source is dissipated in the load?

**Hint.** Compare the two resistances carrying the same current.

**Solution.** Write the source voltage as the drop across two equal
resistances. Multiplying that drop by i gives 2ri². The load dissipates
ri², exactly half the total. This identity remains valid at zero power.
-/
theorem matched_share (e r i : ℝ) (h : e = (r + r) * i) :
    r * i ^ 2 = e * i / 2 := by
  rw [h]
  ring

/-!
## 10. Conductors, temperature and fault models

**Scope.** In a uniform wire, resistance is resistivity ρ times length
ℓ divided by cross-sectional area A. The linear temperature law
R(T) = R₀(1 + α(T − T₀)) approximates a limited operating range.
All fault calculations here concern ideal drawings only.

**Lemma.** Two uniform segments with the same material and area have
the resistance of a single wire whose length is their summed length.

**Proof.** Add the two fractions over the common area. Their numerators
share the factor ρ, so the two lengths add.
-/
lemma wire_length (ρ a b A : ℝ) :
    ρ * a / A + ρ * b / A = ρ * (a + b) / A := by
  rw [← add_div, mul_add]

/-!
**Theorem.** At fixed material and length, increasing a positive area
strictly decreases the resistance when ρ and ℓ are positive.

**Proof.** Both resistances have the same positive numerator. Cross
multiplication by the positive areas reduces the claim to the original
strict inequality multiplied by that numerator.
-/
theorem wire_area (ρ l a b : ℝ) (hp : 0 < ρ) (hl : 0 < l) (ha : 0 < a) (hab : a < b) :
    ρ * l / b < ρ * l / a := by
  apply (div_lt_div_iff₀ (lt_trans ha hab) ha).mpr
  exact mul_lt_mul_of_pos_left hab (mul_pos hp hl)

/-!
**Example.** A 50 Ω specimen at 20 degrees with coefficient 0.004
per degree reaches 54 Ω at 40 degrees under the linear model.

**Proof.** Twenty degrees times 0.004 gives a fractional rise of 0.08.
Eight percent of 50 Ω adds another 4 Ω.
-/
theorem warm_wire : (50 : ℝ) * (1 + (4 / 1000) * (40 - 20)) = 54 := by
  norm_num

/-!
**Exercise.** Replace the load by a zero-resistance link while keeping
a positive internal resistance. Compare fault and load currents at
positive source voltage.

**Hint.** Compare r with r + s for a positive original load s.

**Solution.** The link removes s from the denominator, leaving r. Both
denominators are positive, so cross multiplication gives the gap es
between the cross products. It is positive by assumption.
-/
theorem fault_current (e r s : ℝ) (he : 0 < e) (hr : 0 < r) (hs : 0 < s) :
    e / (r + s) < e / r := by
  apply (div_lt_div_iff₀ (add_pos hr hs) hr).mpr
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right r hs) he

/-!
## 11. Electric storage

**Scope.** An ideal capacitor of constant capacitance C in farads stores
charge q = Cv. Its current is the rate of change of charge. We measure
stored energy from zero voltage. A derivative assertion at time t says
that the ratio of change to elapsed time tends to the stated rate.

**Lemma.** Parallel capacitors at voltage v store total charge (C + D)v.

**Proof.** Add their charges Cv and Dv. The common factor v leaves
the sum of their capacitances as the voltage coefficient.
-/
lemma parallel_capacitance (C D v : ℝ) : C * v + D * v = (C + D) * v := by
  ring

/-!
**Theorem.** Two series capacitors of nonzero capacitances and nonzero
sum, holding equal charge q, have equivalent capacitance CD/(C + D).

**Proof.** The terminal voltage is q/C + q/D. A common denominator turns
this into q(C + D)/(CD). Multiplication by CD/(C + D) restores q.
The equal-charge condition holds for an initially neutral floating junction.
-/
theorem series_capacitance (C D q : ℝ) (hc : C ≠ 0) (hd : D ≠ 0) (hs : C + D ≠ 0) :
    C * D / (C + D) * (q / C + q / D) = q := by
  field_simp
  ring

/-!
**Example.** A 2 mF capacitor at 5 V holds 10 mC and stores 25 mJ
according to the energy formula Cv²/2.

**Proof.** Multiply 0.002 by 5 for charge and by 25/2 for energy.
The factor of one half accounts for the rise from zero voltage.
-/
theorem electric_store :
    (2 / 1000 : ℝ) * 5 = 10 / 1000 ∧ (2 / 1000 : ℝ) * 5 ^ 2 / 2 = 25 / 1000 := by
  constructor <;> norm_num

/-!
**Exercise.** Justify that energy formula by showing that its derivative
is terminal power when voltage has rate d and current is Cd.

**Hint.** Differentiate v times itself using the product rule.

**Solution.** Differentiation gives dv + vd for the square. Both terms
are equal. Multiplying by C/2 leaves vCd, the product of voltage and
current. The candidate also vanishes at zero voltage.
-/
theorem capacitor_power (C t d : ℝ) (v : ℝ → ℝ) (hv : HasDerivAt v d t) :
    HasDerivAt (fun x => C / 2 * (v x * v x)) (v t * (C * d)) t := by
  convert (hv.mul hv).const_mul (C / 2) using 1
  ring

/-!
## 12. Magnetic storage and coupling

**Scope.** The flux linkage of a linear coil is Li, with inductance L
in henries. The terminal voltage drop is its time derivative. The induced
emf measured in the opposing direction has the opposite sign. A constant
mutual inductance M models a shared magnetic field between two coils.

**Lemma.** Uncoupled series coils at common current i have total linkage
(L + K)i.

**Proof.** Each contributes its own inductance times i. With no mutual
term, adding the two contributions and collecting i gives the formula.
-/
lemma series_inductance (L K i : ℝ) : L * i + K * i = (L + K) * i := by
  ring

/-!
**Theorem.** If current has derivative d then magnetic energy Li²/2
changes at rate (Ld)i, exactly the absorbed power.

**Proof.** Apply the product rule to i times i. Each of the two terms
contributes id. The factor of two cancels the half in the energy
formula. The remaining Ld is the coil voltage.
-/
theorem inductor_power (L t d : ℝ) (i : ℝ → ℝ) (hi : HasDerivAt i d t) :
    HasDerivAt (fun x => L / 2 * (i x * i x)) (L * d * i t) t := by
  convert (hi.mul hi).const_mul (L / 2) using 1
  ring

/-!
**Example.** A 0.5 H coil at 4 A holds 4 J of magnetic energy.

**Proof.** The squared current is sixteen. Half the inductance is
one quarter. Their product is four.
-/
theorem coil_energy : ((1 / 2 : ℝ) * 4 ^ 2 / 2) = 4 := by
  norm_num

/-!
**Exercise.** For coupled coils the energy is
W = (Li² + 2Mij + Kj²)/2. Prove nonnegativity when L is positive
and M² ≤ LK.

**Hint.** Multiply twice the energy by L and complete a square in i.

**Solution.** Multiplication gives (Li + Mj)² + (LK − M²)j².
Both terms are nonnegative. Divide by positive 2L to recover W.
The inequality on M limits how much the shared field can lower the energy.
-/
theorem coupled_energy (L K M i j : ℝ) (hl : 0 < L) (hm : M ^ 2 ≤ L * K) :
    0 ≤ (L * i ^ 2 + 2 * M * i * j + K * j ^ 2) / 2 := by
  apply nonneg_of_mul_nonneg_right _ hl
  have h := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg j)
  nlinarith [sq_nonneg (L * i + M * j)]

/-!
## 13. Workshop on switching transients

**Scope.** After a switch closes, suppose a state x relaxes toward a
constant target b. For a positive rate k let x(t) = b + (a − b) exp(−kt).
Here exp has value one at zero and equals its own derivative. We check
the initial value and differential equations for this proposed response.
Physical time starts at zero.

**Lemma.** The proposed response starts at a.

**Proof.** The exponent is zero at the switching instant. Multiplication
by exp(0) preserves a − b, which adds to b to give a.
-/
lemma switch_value (a b k : ℝ) : b + (a - b) * Real.exp (-k * 0) = a := by
  simp

/-!
**Theorem.** The time derivative is k times the remaining gap b − x(t).

**Proof.** The chain rule supplies the factor −k from the exponent.
Multiplication by a − b yields −k(a − b) exp(−kt). Subtracting x(t)
from b cancels the constant part, leaving precisely that exponential
term with its sign reversed.
-/
theorem relaxation (a b k t : ℝ) :
    HasDerivAt (fun x => b + (a - b) * Real.exp (-k * x))
      (k * (b - (b + (a - b) * Real.exp (-k * t)))) t := by
  have h := (((hasDerivAt_id' t).const_mul (-k)).exp.const_mul (a - b)).const_add b
  convert h using 1
  ring

/-!
**Example.** In an RC circuit the gap e − v drives current (e − v)/R
and the voltage rate is that current divided by C. In an RL circuit
the current rate is (e − Ri)/L. Their rates of relaxation are
1/(RC) and R/L respectively.

**Proof.** Combine the first two divisions into one denominator RC.
For the second expression factor R from e − Ri. The remaining gap
is e/R − i. Both formulas are valid with nonzero component values.
-/
theorem two_rates (R C L e v i : ℝ) (hr : R ≠ 0) (hc : C ≠ 0) (hl : L ≠ 0) :
    (e - v) / R / C = 1 / (R * C) * (e - v) ∧
    (e - R * i) / L = R / L * (e / R - i) := by
  constructor <;> field_simp

/-!
**Exercise.** At what time has the original gap been multiplied by
exp(−1)? Express the time as a reciprocal of the rate.

**Hint.** Set the exponent equal to minus one.

**Solution.** Put t = 1/k. The nonzero rate cancels, so −kt is −1.
Subtracting the resulting state from b leaves (b − a) exp(−1).
This duration is the time constant. In the two circuits above it reads
RC and L/R respectively.
-/
theorem time_constant (a b k : ℝ) (hk : k ≠ 0) :
    b - (b + (a - b) * Real.exp (-k * (1 / k))) = (b - a) * Real.exp (-1) := by
  rw [show -k * (1 / k) = -1 by field_simp]
  ring

end DirectCurrent
