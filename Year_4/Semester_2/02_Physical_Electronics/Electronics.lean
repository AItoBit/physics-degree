import Std

/-!
**Semiconductor Devices and Circuits**

Link the operating regime of a component to a measurable circuit response.

**Starting point.** Potential difference is work per unit charge. Current measures charge transferred per time. Ideal resistors obey V = IR, and currents into a junction must balance currents leaving when charge storage is negligible.

**Route.** Bias, switching and gain. Then explore power and frequency response.
-/

namespace YearFour.Electronics

/-!

# 01 · Choosing the operating point of a transistor

A common-emitter stage reproduces a small sinusoid but cuts off the
top of a larger one. An oscilloscope shows the collector resting at
8 V on a 12 V supply. Does moving the resting voltage down always help?

## Constructing the load line

Use an ideal voltage supply `V`, a resistor `R` from the supply to the
collector, and an emitter held at zero. Neglect any load drawing current
from the collector. A current `I` through the resistor produces a drop
`RI`. The potential remaining at the collector is `V - RI`.
With kilohms and milliamperes the product is in volts.

The **operating point** is the pair of current and voltage observed
without an applied signal. In this model the circuit allows the output
to range between a lower limit `L`, set by saturation, and an upper
limit `H`, set by the supply. Consider a symmetric excursion with
centre `q` and peak amplitude `a ≥ 0`. Its extremes must both fit.
-/

def voltage (supply resistance current : Rat) :=
  supply - resistance*current

def fits (lo hi q a : Rat) : Prop :=
  0 ≤ a ∧ lo ≤ q-a ∧ q+a ≤ hi

/-!
**Lemma.** Increasing the current by `d` changes the collector potential
by `-Rd`.

**Proof.** Subtract the old expression `V - RI` from the new expression
`V - R(I+d)`. The two supply terms cancel, as do the two terms containing
the original current. Only `-Rd` survives. This is the origin of the
voltage inversion for positive resistance and increasing current.
-/

theorem load_change (v r i d : Rat) :
    voltage v r (i+d) - voltage v r i = -(r*d) := by
  unfold voltage
  grind

/-!
**Theorem.** Every symmetric excursion that fits has peak-to-peak
amplitude at most `H-L`.

**Proof.** The lower constraint is `a ≤ q-L` and the upper one is
`a ≤ H-q`. Adding eliminates `q`. The resulting inequality is
`2a ≤ H-L`, so moving the operating point cannot beat this bound.
-/

theorem headroom (lo hi q a : Rat) (ok : fits lo hi q a) :
    2*a ≤ hi-lo := by
  unfold fits at ok
  grind

/-!
**Theorem.** The bound is attained at the midpoint. For a full-span
excursion no other centre works.

**Proof.** When `q = (H+L)/2` and `a = (H-L)/2`, direct subtraction gives
`q-a = L` and addition gives `q+a = H`. The amplitude is nonnegative
when `L ≤ H`. For uniqueness, the two nonnegative unused margins sum to
`H-L-2a`. If this is zero, each margin is zero. Adding the two endpoint
equations gives `2q = H+L`.
-/

theorem attain (lo hi : Rat) (order : lo ≤ hi) :
    fits lo hi ((hi+lo)/2) ((hi-lo)/2) := by
  unfold fits
  grind

theorem unique_center (lo hi q a : Rat) (ok : fits lo hi q a)
    (full : 2*a = hi-lo) : 2*q = hi+lo := by
  unfold fits at ok
  grind

/-!
## Example · Interpreting the trace

With limits 0.2 and 12 V, a centre of 8 V permits 7.8 V downward and
4 V upward. The smaller margin controls the peak amplitude. Moving to
6.1 V makes both margins 5.9 V. Moving farther down reduces the lower
margin, which answers the opening question.

## Exercise 1 · Set the bias

With a 12 V supply and a 2 kΩ collector resistor, find a current that
sets the midpoint for the limits in the example. Check both extremes.

**Hint.** The resistor must drop 5.9 V.

**Solution.** The current in milliamperes is `5.9/2 = 2.95`. At rest
the collector is at `12 - 2 × 2.95 = 6.1` V. Moving 5.9 V each way
touches 0.2 V and 12 V, as required.
-/

theorem bias_example :
    voltage 12 2 (295/100) = 61/10 ∧ fits (1/5) 12 (61/10) (59/10) := by
  unfold fits voltage
  decide +kernel

/-!
## Exercise 2 · Which limit clips first?

At the original 8 V operating point test amplitudes of 4 and 4.1 V.

**Hint.** Check the higher peak before the lower one.

**Solution.** At 4 V the signal spans 4 to 12 V, both allowed. At
4.1 V it spans 3.9 to 12.1 V. The upper peak exceeds the supply by
0.1 V, although the lower peak remains above saturation.
-/

theorem clipping :
    fits (1/5) 12 8 4 ∧ ¬fits (1/5) 12 8 (41/10) := by
  unfold fits
  decide +kernel

/-!
## Scope

The rational model enforces voltage limits and the resistor relation.
It does not predict nonlinear distortion, temperature drift or available
base drive. Touching a limit is allowed mathematically. A designer
reserves a margin before using this analysis to predict linear operation.
-/

end YearFour.Electronics

namespace YearFour.Electronics.Course

/-!
# 02 · Count mobile carriers and fixed charge

A semiconductor can contain many more mobile electrons than mobile
holes while remaining electrically neutral. The missing part of the
ledger is the charge on the lattice.

## Balance in a representative volume

Count mobile electrons `n`, mobile holes `p`, positively ionized donors
`d` and negatively ionized acceptors `a`. A hole is an unoccupied
electronic state whose motion is described as that of a positive carrier.
The ions stay on lattice sites in this model. Count elementary charges,
with positive and negative charges each represented by their magnitude.
Neglect surface charge and other charged defects.

Neutrality requires `p + d = n + a`. Translating an electron into a
mobile state leaves a hole behind, so creating `g` electron-hole pairs
increases the two mobile populations equally.

**Theorem.** Creating any number of pairs preserves neutrality in both
directions. The same operation cannot repair a pre-existing imbalance.

**Proof.** The updated equation is `p + g + d = n + g + a`. Cancelling
`g` gives the original equation, and adding `g` reverses the argument.
-/

def neutral (n p d a : Nat) : Prop := p + d = n + a

theorem pairCreation (n p d a g : Nat) :
    neutral (n + g) (p + g) d a ↔ neutral n p d a := by
  unfold neutral
  omega

/-!
## Worked example

A region contains 90 ionized donors, 20 ionized acceptors and five
holes. The positive count is 95. Twenty negative charges are fixed,
leaving 75 mobile electrons. Creating ten pairs yields 85 electrons
and 15 holes. The excess of electrons stays at 70.

## Exercise 3 · Infer the compensation

A neutral region contains 124 mobile electrons, nine mobile holes and
150 ionized donors. Find the ionized acceptor count and decide whether
a pulse creating 12 pairs changes your inference.

**Hint.** First balance all charges in the original region.

**Solution.** The positive count is 159. Subtracting the 124 mobile
electrons leaves 35 acceptors. After illumination 136 electrons and
21 holes still give the same answer. The pair-creation theorem explains
why a simultaneous change in both mobile counts cancels.
-/

theorem compensation (a : Nat) :
    neutral 124 9 150 a ↔ a = 35 := by
  unfold neutral
  omega

theorem illuminated : neutral 136 21 150 35 := by
  unfold neutral
  decide

/-!
## Scope

This is a bulk charge balance. It gives neither mobility nor a current
law. A depleted junction can sustain a local imbalance and electric field.

# 03 · A forward drop and the current it permits

An LED indicator in series with a resistor conducts only in the intended
direction. The useful first calculation asks whether a proposed current
is consistent with both the voltage sum and the assumed diode state.

## A piecewise model

Use volts, kilohms and milliamperes, so that `RI` is in volts. Assume a
positive series resistance `R` and a constant forward drop `F`. Below
the knee the idealized current is zero. Above it the resistor takes
`V−F`, giving `I = (V−F)/R`. This is an approximation to a continuous
current-voltage curve.

**Theorem.** With positive resistance and source above the knee, the
loop equation has at most one current.

**Proof.** If `F + Ri = V` and `F + Rj = V`, subtract the equations.
Then `R(i−j) = 0`. Since `R` is nonzero, the currents agree. The
uniqueness argument itself needs only a nonzero resistance.
-/

def diodeCurrent (v f r : Rat) := if v ≤ f then 0 else (v - f) / r

theorem loopUnique (r f i j v : Rat) (hr : r ≠ 0)
    (hi : f + r * i = v) (hj : f + r * j = v) : i = j := by
  have prod : r * (i - j) = 0 := by grind
  have hz := Rat.mul_eq_zero.mp prod
  rcases hz with h | h
  · contradiction
  · grind

/-!
## Worked example

A 6 V source, 10 kΩ resistor and forward-biased diode with a 0.7 V
drop give `5.3/10 = 0.53` mA. Reversing the diode places it on the
blocking branch provided breakdown is excluded.

## Exercise 4 · Predict the LED current

An ideal 5 V supply drives a series LED with a 2.1 V forward drop
through 330 Ω. Compute the current to two decimal places in mA. Then
reverse the LED, neglecting leakage and breakdown.

**Hint.** Convert 330 Ω to 0.33 kΩ. Reversing the orientation changes
the signed source voltage measured in the diode's forward direction.

**Solution.** The resistor takes 2.9 V, yielding `290/33` mA, about
8.79 mA. With reversed orientation the signed drive is −5 V, below
the forward knee, so the model gives zero.
-/

theorem indicator :
    diodeCurrent 5 (21/10) (33/100) = 290/33 ∧
    diodeCurrent (-5) (21/10) (33/100) = 0 := by
  unfold diodeCurrent
  decide +kernel

/-!
## Scope

Lean checks the ideal branch results and the uniqueness of the loop
solution. A reverse voltage rating, temperature dependence and leakage
must be considered separately for a physical device.

# 04 · When a shunt regulator leaves regulation

A reverse-biased reference diode can draw surplus current from a
divider. A common error is to impose the nominal reference voltage
before checking whether any surplus exists.

## Test a candidate voltage

Connect a positive source `s` through `r` to an output. A load `l`
connects the output to ground, in parallel with a reference diode of
ideal clamp voltage `z`. Assume `r,l > 0` and `0 < z < s`. At the
candidate output `z` the source delivers `(s−z)/r` and the load
draws `z/l`. The diode can draw the difference only when it is
nonnegative.

**Theorem.** The surplus-current condition, after clearing positive
denominators, is equivalent to `z(r+l) ≤ sl`.

**Proof.** Multiply the current inequality by `rl`. This gives
`zr ≤ (s−z)l`. Expand the right side and add `zl` to both sides.
Thus regulation is possible precisely when the unloaded diode branch
would see the divider voltage `sl/(r+l)` reach the clamp.
-/

def canClamp (s z r l : Rat) : Prop := z * r ≤ (s - z) * l

theorem clampCriterion (s z r l : Rat) :
    canClamp s z r l ↔ z * (r + l) ≤ s * l := by
  unfold canClamp
  constructor <;> intro h <;> grind

/-!
## Worked example

Take 12 V, a 1 kΩ series resistor and a 2 kΩ load. A 6 V clamp
requires 3 mA for the load. The series path supplies 6 mA, leaving
3 mA for the diode. The current balance is feasible.

## Exercise 5 · A loaded divider

Repeat the decision for 9 V, a 5.6 V reference, a series resistance
of 5.1 kΩ and a load of 3.9 kΩ. Find the actual ideal output.

**Hint.** Test the divider with the clamp removed.

**Solution.** The divider gives `9 × 3.9/(5.1+3.9) = 3.9` V.
It never reaches 5.6 V. At 3.9 V each resistor carries 1 mA, leaving
zero for the reference. Forcing 5.6 V would require a negative shunt
current.
-/

theorem unloadedReference :
    ¬ canClamp 9 (56/10) (51/10) (39/10) ∧
    (9 * (39/10) / (51/10 + 39/10) : Rat) = 39/10 ∧
    ((9 - 39/10) / (51/10) : Rat) = 1 := by
  unfold canClamp
  decide +kernel

/-!
## Scope

This is a two-state regulator with zero minimum sustaining current.
A real reference needs a specified operating range. The inequalities
test consistency of the idealized state only.

# 05 · Translate between bipolar transistor gains

A data table reports the ratio of collector to emitter current. A
circuit calculation needs the ratio of collector to base current.
Confusing the two can change the answer by orders of magnitude.

## One node equation and two conventions

Use nonnegative current magnitudes in forward active operation. Base
and collector currents enter and emitter current leaves, giving
`I_E = I_B + I_C`. Assume nonzero base current. Define common-emitter
gain `β = I_C/I_B` and common-base gain `α = I_C/I_E`.

**Identity.** The gains obey `α(1+β) = β`.

**Proof.** In units of one base current the three currents are
`1, β, 1+β`. Collector current is `α` times emitter current. Dividing
the resulting identity by the nonzero base current gives the formula.
Equivalently `β(1−α) = α`. The formal derivation first multiplies by
the common base current to avoid division.
-/

theorem gainBalance (a b ib ic : Rat)
    (hc : ic = b * ib) (he : ic = a * (ib + ic)) :
    (a * (1 + b) - b) * ib = 0 := by
  grind

theorem gainRearrangement (a b : Rat) :
    a * (1 + b) = b ↔ b * (1 - a) = a := by
  constructor <;> intro h <;> grind

/-!
## Worked example

At `I_B = 20` microamperes and `I_C = 1980` microamperes, the
emitter current is 2000 microamperes. The ratios are 99 and 0.99.
Changing the denominator accounts for the entire difference.

## Exercise 6 · Convert both directions

For a device with `α = 0.99`, infer `β`. For another device specified
by `β = 200`, infer `α`. Compare the base-current shares.

**Hint.** The base share of emitter current is `1−α`.

**Solution.** The first ratio is `0.99/0.01 = 99`. The second device
has `α = 200/201`. Its base carries `1/201` of emitter current,
less than the first device's `1/100`.
-/

theorem convertedGains :
    ((99/100) / (1 - 99/100) : Rat) = 99 ∧
    ((200/201) * (1 + 200) : Rat) = 200 ∧
    (1 - 200/201 : Rat) = 1/201 ∧ (1/201 : Rat) < 1/100 := by
  decide +kernel

/-!
## Scope

The ratios describe a specified operating point. A saturation model
or a prediction across changing collector current needs more data.

# 06 · Feedback capacitance seen at the input

A small capacitance between the input and output of an inverting
amplifier can demand more source current than its printed value
suggests. Both capacitor terminals move.

## Use a change in charge

Let the gain `A` be constant during a small excursion, so that the
output change is `AΔv` for an input change `Δv`. With capacitance
`C` and input-side charge `Q = C(v_in−v_out)`, the change in charge
is `C(Δv−AΔv)`.

**Theorem.** A grounded input capacitance `C(1−A)` requires the same
charge change for every input excursion in this model.

**Proof.** Subtract the old charge from the new. The starting
potentials cancel. Factor `Δv` out of the two remaining terms.
The coefficient is the desired equivalent capacitance.
-/

def bridgeCharge (c x y : Rat) := c * (x - y)
def inputCap (c a : Rat) := c * (1 - a)

theorem inputEquivalent (c a x y d : Rat) :
    bridgeCharge c (x + d) (y + a * d) - bridgeCharge c x y =
      inputCap c a * d := by
  unfold bridgeCharge inputCap
  grind

/-!
## Worked example

A 10 pF bridge around gain −9 sees ten times the input excursion.
It presents an input equivalent of 100 pF. Replacing the amplifier with a
unity follower (A = +1) would make both ends move together and the change in
charge vanish.

## Exercise 7 · Find both equivalent capacitances

Take `C = 200` pF and `A = −30`. Find the capacitance seen at each
end when the gain constraint holds.

**Hint.** From the output end the reciprocal gain relates the other
voltage change to the local one.

**Solution.** At the input the multiplier is 31, giving 6200 pF.
At the output it is `1−1/A = 31/30`, giving `620/3` pF. A single
large input capacitance and a much smaller output capacitance are
consistent because the terminal excursions differ by a factor of 30.
-/

theorem feedbackExample :
    inputCap 200 (-30) = 6200 ∧ inputCap 200 (1 / (-30)) = 620/3 := by
  unfold inputCap
  decide +kernel

/-!
## Scope

This relation assumes a fixed nonzero gain for the output equivalent.
Frequency-dependent gain and feedback loading can invalidate treating
both equivalent capacitances as fixed components.

# 07 · A field effect transfer curve and its local slope

In a junction field effect transistor, gate bias changes the conducting
channel. A voltage halfway to cutoff does not usually halve the current.
A square-law model explains the discrepancy.

## Normalize the gate voltage

For an n-channel device let `Voff < 0` denote the gate voltage at
cutoff. Let `q = VGS/Voff`, with `0 ≤ q ≤ 1`. In the saturated
drain-current regime assume `I = I₀(1−q)²`, where `I₀` is the current
at zero gate bias. The gate draws negligible current.

**Theorem.** A step `d` in normalized gate bias changes the current by
`−2I₀(1−q)d + I₀d²`.

**Proof.** Expand `(1−q−d)²`. The constant square cancels against
the original current. The term linear in `d` gives the local slope and
the remaining quadratic term gives the exact error of that linear
approximation.
-/

def channel (i0 q : Rat) := i0 * (1 - q) * (1 - q)

theorem gateStep (i0 q d : Rat) :
    channel i0 (q + d) - channel i0 q =
      -2 * i0 * (1 - q) * d + i0 * d * d := by
  unfold channel
  grind

/-!
## Worked example

With `I₀ = 40` mA and `q = 1/2` the channel carries 10 mA. Increasing
`q` by 0.1 gives a predicted linear change of −4 mA and a correction
of +0.4 mA. The exact new current is 6.4 mA.

## Exercise 8 · Check the assumed drain region

A grounded-source device has gate bias −2 V, cutoff −4 V and zero-gate
current 40 mA. The drain connects to 26 V through 1.2 kΩ. Find the
current and drain voltage. Test the assumed operating condition
`VDS ≥ VGS − Voff`.

**Hint.** Compute the normalized ratio before applying the load drop.

**Solution.** The ratio is one half, giving 10 mA. The resistor drops
12 V, leaving 14 V at the drain. The stated lower limit is 2 V, so
the assumed region is consistent.
-/

theorem fixedGate :
    channel 40 ((-2)/(-4)) = 10 ∧ (26 - 12/10 * 10 : Rat) = 14 ∧
    ((-2) - (-4) : Rat) ≤ 14 := by
  unfold channel
  decide +kernel

/-!
## Scope

The square law is a chosen transfer model over the indicated gate and
drain range. The expansion is exact within it. Scatter in device
parameters and finite output conductance are outside the calculation.

# 08 · Pulse width and the charge needed to switch

A switching amplifier alternates between two output levels. The ideal
average depends on pulse width, while the driver must move gate charge
during each transition. These impose distinct constraints.

## Average an ideal period

For a fraction `d` of each period the output is `+V` and for the rest
it is `−V`. The weighted mean is `dV + (1−d)(−V)`. Assume a positive
period and `0 ≤ d ≤ 1`.

**Theorem.** The mean is `(2d−1)V`. Replacing `d` by `1−d` reverses
the sign.

**Proof.** Expand the second contribution as `−V+dV` and collect
the two identical positive terms. Substituting the complementary
fraction negates the coefficient of `V`.
-/

def pulseMean (v d : Rat) := d * v + (1 - d) * (-v)

theorem complementaryPulses (v d : Rat) :
    pulseMean v d = (2*d - 1)*v ∧ pulseMean v (1-d) = -pulseMean v d := by
  unfold pulseMean
  constructor <;> grind

/-!
## Worked example

At levels ±4 V, duty fraction 3/4 yields a mean of 2 V. Complementing
it to 1/4 gives −2 V. A low-pass stage can retain the slowly varying
mean while attenuating the switching component. A real transition has
finite duration, so the rectangular waveform is an idealization.

## Exercise 9 · Estimate the gate slew rate

Treat a gate as a constant capacitor of 1.5 nF, driven with 50 mA.
Find the ideal voltage rise per microsecond and the time for a 5 V
change at that current.

**Hint.** Use `ΔQ = CΔV = IΔt`. One milliampere for one microsecond
delivers one nanocoulomb.

**Solution.** The rise rate is `50/1.5 = 100/3` V per microsecond.
A 5 V change requires 7.5 nC. At 50 mA the time is `7.5/50 = 0.15`
microseconds. Both computations use the same charge balance.
-/

theorem gateCharge :
    (50 / (3/2) : Rat) = 100/3 ∧
    ((3/2) * 5 : Rat) = 50 * (15/100) ∧ pulseMean 4 (3/4) = 2 := by
  unfold pulseMean
  decide +kernel

/-!
## Scope

The mean concerns ideal rectangular pulses and the charging example
assumes constant capacitance and current. Switching loss, voltage-dependent
gate charge and overlapping conduction require separate device models.

# 09 · Keep power gain separate from power level

One amplifier is labelled 12 dB and the next 16 dB. An input is marked
−18 dBW. The first two values are ratios in logarithmic form. The last
locates an absolute power relative to one watt.

## Follow a cascade

For positive powers `P₁,P₂` define the gain as
`10 log₁₀(P₂/P₁)` decibels. Define a level relative to a reference
power `R` as `10 log₁₀(P/R)`. Multiplication of ratios adds their
logarithms. Consequently the output level is the input level plus
the gain. At fixed power P, changing the reference R from 1 W to
1 mW multiplies the ratio by 1000, adding 30 to the level.

**Theorem.** In the additive model, converting an input level to dBm
before applying two gains gives the same answer as converting after
the cascade.

**Proof.** Either route adds the two gains and 30 exactly once to the
input reading. Associativity and commutativity identify the sums.
-/

def outLevel (input g h : Int) := input + g + h
def toMilliRef (wattsRef : Int) := wattsRef + 30

theorem referenceShift (p g h : Int) :
    outLevel (toMilliRef p) g h = toMilliRef (outLevel p g h) := by
  unfold outLevel toMilliRef
  omega

/-!
## Worked example

An input of −4 dBm and one of −34 dBW describe the same power.
Adding 8 dB of gain gives 4 dBm or −26 dBW. Comparing the bare
numbers without their suffixes would introduce a 30 dB error.

## Exercise 10 · Follow two stages

For the two gains and input level at the start of the chapter, find the
combined gain, intermediate output and final output. Express the final
power in watts as well.

**Hint.** Retain the original reference until after the second stage.

**Solution.** The gain is `12+16 = 28` dB. The intermediate level is
−6 dBW, and the final level is 10 dBW or 40 dBm. By the definition of
dBW, 10 dBW corresponds to `10^(10/10) = 10` watts. The linear power
gain is `10^(28/10)`.
-/

theorem levelExample :
    (12 + 16 : Int) = 28 ∧ (-18 + 12 : Int) = -6 ∧
    outLevel (-18) 12 16 = 10 ∧ toMilliRef 10 = 40 ∧
    (10 ^ (10 / 10 : Nat) : Nat) = 10 := by decide

/-!
## Scope

Lean checks the additive ledger and the integer power in the example.
The logarithm product rule is used in the explanation. Gains are assumed
to be the actual loaded stage gains, with no clipping.

# 10 · Half power and cascaded frequency limits

Two identical low-pass stages each pass half the input power at their
own corner frequency. Does their combination still pass half there?

## Compare squared magnitudes

Normalize frequency by the single-stage corner, `x = f/fc`. For an
ideal first-order low-pass stage take the complex transfer function
`1/(1 + ix)`. The squared magnitude of the denominator is `1+x²`.
For a high-pass numerator `ix` the corresponding squared magnitude is
`x²`. With equal reference impedances the squared voltage gain gives
the power fraction.

**Identity.** The two squared magnitudes sum to one.

**Proof.** Add `1/(1+x²)` and `x²/(1+x²)`. Their numerators add to
the common denominator. Equivalently the low-pass numerator and the
high-pass numerator sum to the denominator before division. The code
checks this polynomial relation and the special values used below.
-/

def lowNumerator : Rat := 1
def highNumerator (x : Rat) := x * x
def responseDen (x : Rat) := 1 + x * x
def lowPower (x : Rat) := lowNumerator / responseDen x
def highPower (x : Rat) := highNumerator x / responseDen x

theorem responseParts (x : Rat) :
    lowNumerator + highNumerator x = responseDen x := by rfl

/-!
## Worked example

At `x = 1` the fractions are both one half. At `x = 2` the low-pass
fraction is one fifth and the high-pass fraction is four fifths.
Complementarity here describes squared magnitudes. It makes no claim
that two physical circuits divide an input power between them.

## Exercise 11 · Bracket the combined corner

Cascade two buffered low-pass sections with the same corner. Compute
the combined fraction at `x = 1`, and test `x = 3/5` and `x = 2/3`
to locate the new half-power crossing.

**Hint.** The two squared gains multiply.

**Solution.** At the old corner the result is `1/4`. At `3/5` the
single-stage fraction is `25/34`, whose square exceeds one half.
At `2/3` it is `9/13`, whose square is below one half. The continuous
decreasing response for positive frequency therefore crosses between
the two test values. Solving `(1+x²)² = 2` gives the positive root
`√(√2−1)`.
-/

def doubleLow (x : Rat) := lowPower x * lowPower x

theorem cornerBracket :
    lowPower 1 = 1/2 ∧ highPower 1 = 1/2 ∧ doubleLow 1 = 1/4 ∧
    1/2 < doubleLow (3/5) ∧ doubleLow (2/3) < 1/2 := by
  unfold doubleLow lowPower highPower lowNumerator highNumerator responseDen
  decide +kernel

/-!
## Scope

The tests certify rational samples of the ideal power response. The
continuity argument is mathematical prose. Loading between unbuffered
sections, extra poles and parasitic feedback can alter the response.
-/

end YearFour.Electronics.Course

namespace YearFour.Electronics.Workshop

/-!
# 11 · Workshop on circuit limits and device losses

An ideal switch joins two nodes at equal voltage. With a finite
on-resistance that approximation can hide the largest heat source
in a design. Start with a circuit equation, solve it, then check
whether the assumed device state is consistent.

**Worked example.** A closed switch of resistance 0.1 Ω carries
4 A. Ohm's law gives a 0.4 V drop, and multiplying by the current
gives 1.6 W. The same power follows from `I²R`.
-/

theorem switchHeat :
    (4 : Rat) * (1/10) = 2/5 ∧ 4^2 * (1/10 : Rat) = 8/5 := by
  decide +kernel

/-!
## Exercise 12 · Clip both ends of a signal

A voltage source drives a node through a positive resistance. Design
a limiter using two ideal diodes and stiff reference rails to keep
the node between −5 V and 10 V. The load draws no current. Prove
both bounds and show which input values pass unchanged.

**Hint.** An upper clamp must carry current from the node to the
upper reference when the source drives too high.

**Solution.** Connect one anode to the node and its cathode to 10 V.
Connect the other anode to −5 V and its cathode to the node. Above
10 V the first diode diverts the excess current. Below −5 V the
second supplies the shortfall. Between the rails both can carry
zero current, leaving no resistor drop. Exactly at a rail the two
descriptions agree. The three cases yield the transfer law below.
-/

def clipped (v : Rat) : Rat :=
  if v < -5 then -5 else if 10 < v then 10 else v

theorem clipRange (v : Rat) :
    -5 ≤ clipped v ∧ clipped v ≤ 10 ∧
    (clipped v = v ↔ -5 ≤ v ∧ v ≤ 10) := by
  unfold clipped
  split <;> grind

/-!
## Exercise 13 · Set a collector current

An NPN emitter is grounded. A 5 V source biases the base through
a resistor. A 2 kΩ collector resistor runs to 25 V. Assume an active
gain of 100 and a 0.7 V base-emitter drop. Choose the base resistance
for 5 mA and test whether the collector lies above the base.

**Hint.** Use kΩ and mA so their product is in volts.

**Solution.** The base must draw `5/100 = 1/20` mA. The available
4.3 V across its resistor gives `4.3 × 20 = 86` kΩ. No other
resistance gives the same current because the base current is
nonzero. The collector drops from 25 to `25 − 2 × 5 = 15` V,
leaving the collector-base junction reverse biased as assumed.
-/

theorem chooseBase (r : Rat) :
    (7/10 + r*(5/100) = 5 ↔ r = 86) ∧
    (25 - 2*5 : Rat) = 15 ∧ (7/10 : Rat) < 15 := by
  grind

/-!
## Exercise 14 · Drive a floating load

A resistive load R is normally driven from one end with the other
end grounded. Now drive its two ends with simultaneous voltages
`v` and `−v`. What happens to instantaneous power and to the
current each amplifier must handle? Assume `R > 0`.

**Hint.** Use the potential difference across the load.

**Solution.** The load voltage becomes `2v`. Its current doubles
from `v/R` to `2v/R`. Both amplifiers must handle this magnitude,
one sourcing and the other sinking. Multiplying the doubled voltage
and current gives four times the original power at each instant.
Averaging preserves this factor if neither output clips.
-/

theorem bridgeLoad (r v i j : Rat) (hr : 0 < r)
    (hi : r*i = v) (hj : r*j = v - (-v)) :
    j = 2*i ∧ (v - (-v))*j = 4*(v*i) := by
  have h : r*(j - 2*i) = 0 := by grind
  have hz : j = 2*i := by grind
  grind

/-!
## Exercise 15 · Quantify the loss in one transistor

Model a conducting transistor as 0.012 Ω in series with an
8 Ω load and a 100 V source. Find the steady current, the switch
drop and the fraction of source power dissipated in the switch.

**Hint.** Write the total resistance as `2003/250` Ω.

**Solution.** The current is `25000/2003` A, about 12.48 A.
The switch takes `(3/250)(25000/2003) = 300/2003` V, about
0.150 V. Because the series current is common and positive, the
power ratio equals the voltage ratio, `3/2003`. Even this small
fraction corresponds to roughly 1.87 W of heat.
-/

theorem finiteSwitch (i : Rat) :
    ((8 + 3/250)*i = 100 ↔ i = 25000/2003) ∧
    (3/250 : Rat)*(25000/2003) = 300/2003 ∧
    (300/2003 : Rat) = 100*(3/2003) := by
  grind

/-!
## Exercise 16 · Trace the conducting diagonal

A full bridge operates between +75 V and −75 V. Each of its four
switches has on-resistance 0.02 Ω. With one diagonal conducting,
find the current through a 4 Ω load and the voltage across each
conducting device. What changes when the other diagonal conducts?

**Hint.** Draw the single closed path between the rails.

**Solution.** Two switches lie on that path. The rail separation
is 150 V and the series resistance is `4 + 2/50 = 101/25` Ω,
giving `3750/101` A. Each conducting switch drops `75/101` V
along the current. Reversing the diagonal reverses current in the
fixed load coordinates while leaving each on-state loss unchanged.
-/

theorem fullBridge (i : Rat) :
    ((4 + 2/50)*i = 75 - (-75) ↔ i = 3750/101) ∧
    (3750/101 : Rat)/50 = 75/101 ∧
    (4 + 2/50 : Rat)*(-(3750/101)) = -150 ∧
    (-i)^2/50 = i^2/50 := by
  grind

/-!
## Scope

The checks use steady device models or instantaneous resistive
relations. The bias calculation assumes a fixed gain. The bridge
calculation excludes switching transients and overlapping drive.
These idealized results do not specify component ratings.
-/

end YearFour.Electronics.Workshop
