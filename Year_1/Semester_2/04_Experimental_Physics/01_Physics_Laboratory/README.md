# Physics Laboratory

[Semester library](../../README.md) · [Lean source](Laboratory.lean) · [Verification](../../Verification.md#laboratory)

**8 chapters** · 41 named theorems and lemmas · 1 definitions

![Chapter 3. Measure each lever arm from the left support. The 40 N load acts at 0.60 m and the right reaction at 2.00 m. Balancing their moments gives 12 N at the right support and leaves 28 N at the left.](figure.svg)

*Chapter 3. Measure each lever arm from the left support. The 40 N load acts at 0.60 m and the right reaction at 2.00 m. Balancing their moments gives 12 N at the right support and leaves 28 N at the left.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [Can a camera locate the zero of position?](#ch-1) | 5 | [L40](Laboratory.lean#L40) |
| 2 | [Separating a slope from friction](#ch-2) | 5 | [L130](Laboratory.lean#L130) |
| 3 | [Weighing by moments](#ch-3) | 5 | [L205](Laboratory.lean#L205) |
| 4 | [Workshop on identifying rotational inertia](#ch-4) | 5 | [L282](Laboratory.lean#L282) |
| 5 | [Accounting for a missing joule](#ch-5) | 6 | [L355](Laboratory.lean#L355) |
| 6 | [A collision seen from two trains](#ch-6) | 5 | [L434](Laboratory.lean#L434) |
| 7 | [Weighing a moving carriage by timing it](#ch-7) | 5 | [L518](Laboratory.lean#L518) |
| 8 | [Workshop on heating a moving fluid](#ch-8) | 6 | [L599](Laboratory.lean#L599) |

A cart crosses a camera frame. You know its first and last positions. What can you
defend about its speed? A good notebook makes it possible for another reader to
distinguish a measurement from the model used to explain it.

Each laboratory starts with a question, a sketch of an experiment and a short set
of simulated observations. These numbers are supplied for analysis on paper.
You need no apparatus. Unless specified otherwise, use metres, seconds, kilograms
and kelvin. A newton is a kilogram metre per second squared. A joule is a newton
metre. A watt is a joule per second. A vector component is signed along a stated
axis. Lean represents the numerical parts of quantities by real numbers.

*Reading routes.* For a mechanics course follow 1 through 7. For an introduction
to model checking use 1, 2, 5 and 8. To compare ways of inferring an unknown from
two records, visit 1, 3, 7 and 8. The workshops in 4 and 8 combine several tests.

*Notebook method.* Label the axes and units. Record raw data before derived
quantities. State a model, derive a measurable prediction, and compare it with
the observations. Reserve a final sentence for what else could explain them.
Treat displayed equalities as exact within the simulation. For a bounded error
give an interval and keep extra digits until that interval is computed.

<a id="ch-1"></a>

## 1. Can a camera locate the zero of position?

Imagine two frames of a cart moving on a straight rail. The clock separation is
$h$ seconds. The coordinate on the rail increases to the right. Each reading has
an unknown common offset $b$ from the position origin and a separate error $e_i$
whose magnitude is bounded by $d$. The signed secant velocity is displacement
divided by elapsed time. A constant velocity model gives displacement $vh$.

*Scope.* Treat the clock as exact. A common origin error can be much larger
than $d$. The error guarantee below uses no probability distribution.

*Lemma.* Subtracting the two readings removes the common offset.

*Proof.* Expand both readings as true position plus offset plus error. The two
copies of $b$ have opposite signs. The true position difference and the error
difference remain.

<details>
<summary>Lean 4 · subtractFrames</summary>

~~~lean
lemma subtractFrames (x y b e f : ℝ) :
    (y + b + f) - (x + b + e) = (y - x) + (f - e) := by
  ring
~~~

</details>

*Theorem.* The error in the inferred velocity is at most $2d/h$ in magnitude.

*Proof.* Subtract $v$ from the measured secant slope and multiply by positive
$h$. The true displacement cancels, leaving $f-e$. Since each error lies
between $-d$ and $d$, their difference lies between $-2d$ and $2d$. Divide by
the same positive time to restore the velocity units.

<details>
<summary>Lean 4 · cameraBound</summary>

~~~lean
theorem cameraBound (x y b e f h d v : ℝ) (ht : 0 < h)
    (he : |e| ≤ d) (hf : |f| ≤ d) (hm : y - x = v * h) :
    |((y + b + f) - (x + b + e)) / h - v| ≤ 2 * d / h := by
  rw [subtractFrames, hm, add_div, mul_div_cancel_right₀ _ ht.ne',
    add_sub_cancel_left, abs_div, abs_of_pos ht]
  apply (div_le_div_iff_of_pos_right ht).mpr
  rw [abs_le] at he hf ⊢
  constructor <;> linarith
~~~

</details>

*Example.* At times 0 and 2 the readings are 0.15 and 1.35 m. The slope is
0.60 m/s. A position bound of 0.01 m permits a velocity error of 0.01 m/s,
so a constant velocity must lie in the interval from 0.59 to 0.61 m/s.

<details>
<summary>Lean 4 · cameraTrial</summary>

~~~lean
theorem cameraTrial (v : ℝ)
    (h : |((1.35 : ℝ) - 0.15) / 2 - v| ≤ 2 * 0.01 / 2) :
    0.59 ≤ v ∧ v ≤ 0.61 := by
  rw [abs_le] at h
  constructor <;> linarith
~~~

</details>

*Exercise.* Could the bound be improved for all pairs of readings with no
further assumptions?

*Hint.* Make the first error as negative as allowed and the last as positive
as allowed.

*Solution.* At $e=-d$ and $f=d$ the discrepancy is exactly $2d/h$. Thus the
upper endpoint is attained. The common offset can take any value.

<details>
<summary>Lean 4 · cameraSharp</summary>

~~~lean
theorem cameraSharp (x b v h d : ℝ) (ht : 0 < h) (hd : 0 ≤ d) :
    |-d| ≤ d ∧ |d| ≤ d ∧
      ((x + v * h + b + d) - (x + b + (-d))) / h - v = 2 * d / h := by
  rw [abs_neg, abs_of_nonneg hd]
  refine ⟨le_rfl, le_rfl, ?_⟩
  field_simp
  ring
~~~

</details>

*Notebook test.* Suppose a third frame halfway in time gives coordinate 0.85 m.
A constant signed velocity with exact positions would put it at 0.75 m. A reversal
of direction can preserve speed while changing velocity. Even allowing
a separate 0.01 m error at each frame, the second difference can have magnitude
at most 0.04 m. The observed second difference is −0.20 m.

*Proof.* A constant offset cancels in the second difference, as does constant
velocity. In the formal model $x$ absorbs the common offset and $u$ is the
signed displacement between successive frames. Minimize the error combination
by choosing the two end errors negative
and the middle one positive. This gives a lower bound of −0.04, excluding the data.

<details>
<summary>Lean 4 · cameraRejection</summary>

~~~lean
theorem cameraRejection :
    ¬ ∃ x u e f g : ℝ, |e| ≤ 0.01 ∧ |f| ≤ 0.01 ∧ |g| ≤ 0.01 ∧
      x + e = 0.15 ∧ x + u + f = 0.85 ∧ x + 2 * u + g = 1.35 := by
  rintro ⟨x, u, e, f, g, he, hf, hg, h₁, h₂, h₃⟩
  rw [abs_le] at he hf hg
  linarith
~~~

</details>

<a id="ch-2"></a>

## 2. Separating a slope from friction

A tracker records a cart on an incline. Take the positive axis downhill on both
passes. Over a short run assume constant acceleration, so
$x(t)=x_0+vt+at^2/2$. Write $g_s$ for the downhill acceleration due to gravity
and $f$ for the magnitude of the deceleration from kinetic friction. Newton's
law gives $a_d=g_s-f$ moving down and $a_u=g_s+f$ moving up.

*Scope.* The two runs use the same track and remain on one side of a reversal
throughout each three-frame record. Friction has the same magnitude in both.
Clock spacing is fixed.

*Lemma.* With equally spaced frames the second difference equals $ah^2$.

*Proof.* Evaluate the trajectory at times $0,h,2h$. Subtract twice the middle
position from the sum of the outer positions. The initial coordinate and initial
velocity cancel. The surviving quadratic terms are $2ah^2-ah^2$.

<details>
<summary>Lean 4 · accelerationStencil</summary>

~~~lean
lemma accelerationStencil (x v a h : ℝ) :
    (x + v * (2 * h) + a * (2 * h) ^ 2 / 2) -
      2 * (x + v * h + a * h ^ 2 / 2) + x = a * h ^ 2 := by
  ring
~~~

</details>

*Theorem.* The mean of the two accelerations isolates the gravity component.
Half their signed difference isolates friction.

*Proof.* Add the two force equations to eliminate friction. Subtract the downhill
equation from the uphill equation to eliminate gravity. Divide both by two.

<details>
<summary>Lean 4 · slopeAndDrag</summary>

~~~lean
theorem slopeAndDrag (d u g f : ℝ) (hd : d = g - f) (hu : u = g + f) :
    g = (u + d) / 2 ∧ f = (u - d) / 2 := by
  constructor <;> linarith
~~~

</details>

*Example.* Positions in metres at one-second intervals are $(0,2,6)$ downhill
and $(12,4,0)$ uphill. Their second differences are 2 and 4 metres respectively.
With unit time spacing the accelerations are 2 and 4 metres per second squared.
Thus the gravitational contribution is 3 and the friction contribution is 1.

<details>
<summary>Lean 4 · inclineTrial</summary>

~~~lean
theorem inclineTrial (g f : ℝ)
    (hd : 6 - 2 * 2 + 0 = g - f) (hu : 0 - 2 * 4 + 12 = g + f) :
    g = 3 ∧ f = 1 := by
  constructor <;> linarith
~~~

</details>

*Exercise.* A second team obtains downhill acceleration 5 and uphill
acceleration 3. Can nonnegative friction explain the pair?

*Hint.* Consider which acceleration should be larger.

*Solution.* Half the uphill acceleration minus half the downhill acceleration
is −1. This would require a negative friction magnitude, so check the direction
labels and the assumption of constant drag.

<details>
<summary>Lean 4 · frictionCheck</summary>

~~~lean
theorem frictionCheck :
    ¬ ∃ g f : ℝ, 0 ≤ f ∧ 5 = g - f ∧ 3 = g + f := by
  rintro ⟨g, f, hf, hd, hu⟩
  linarith
~~~

</details>

*Uncertainty check.* If each acceleration has an additive error of magnitude at
most $d$, the inferred friction has error at most $d$.

*Proof.* The error in the difference lies between $-2d$ and $2d$. The factor
one half restores the original bound.

<details>
<summary>Lean 4 · dragError</summary>

~~~lean
theorem dragError (u v e f d : ℝ) (he : |e| ≤ d) (hf : |f| ≤ d) :
    |((u + e) - (v + f)) / 2 - (u - v) / 2| ≤ d := by
  rw [abs_le] at he hf ⊢
  constructor <;> linarith
~~~

</details>

<a id="ch-3"></a>

## 3. Weighing by moments

A rigid beam rests on two supports separated by $L$. A downward force $W$
acts at distance $x$ from the left. The sensors report upward forces $A,B$.
The total vertical force is zero. Torque is force times signed perpendicular
lever arm. Taking torques about the left support gives $BL=Wx$.

*Scope.* Treat the beam as weightless and subtract instrument offsets before
recording the readings. The load is static. Ignore deformation, and allow only
upward reactions from the two supports. For a massive beam, subtracting its
unloaded readings would give changes in reactions. A negative change alone
would then be insufficient evidence of loss of contact.

*Lemma.* With force balance, the left sensor satisfies $AL=W(L-x)$.

*Proof.* Replace $A$ by $W-B$, distribute the length, then replace $BL$ by
the known load moment. Factor out the weight.

<details>
<summary>Lean 4 · otherSupport</summary>

~~~lean
lemma otherSupport (A B W L x : ℝ) (hf : A + B = W) (hm : B * L = W * x) :
    A * L = W * (L - x) := by
  linear_combination L * hf - hm
~~~

</details>

*Theorem.* For nonnegative weight and positive length, both reactions are
nonnegative when the load lies between the supports.

*Proof.* Both lever arms are nonnegative. Their products with the weight are
therefore nonnegative. The moment equations identify these products with the
reactions times the positive length. Division preserves the inequalities.

<details>
<summary>Lean 4 · supportedLoad</summary>

~~~lean
theorem supportedLoad (A B W L x : ℝ) (hL : 0 < L) (hw : 0 ≤ W)
    (hx : 0 ≤ x) (hy : x ≤ L) (hf : A + B = W) (hm : B * L = W * x) :
    0 ≤ A ∧ 0 ≤ B := by
  have ha := otherSupport A B W L x hf hm
  constructor
  · exact nonneg_of_mul_nonneg_left (ha.symm ▸ mul_nonneg hw (sub_nonneg.mpr hy)) hL
  · exact nonneg_of_mul_nonneg_left (hm.symm ▸ mul_nonneg hw hx) hL
~~~

</details>

*Example.* A 40 N load sits 0.6 m along a 2 m beam. The right sensor carries
24 newton metres divided by 2 metres, or 12 N. The left carries the remaining 28 N.

<details>
<summary>Lean 4 · beamTrial</summary>

~~~lean
theorem beamTrial (A B : ℝ) (hf : A + B = 40) (hm : B * 2 = 40 * 0.6) :
    A = 28 ∧ B = 12 := by
  constructor <;> linarith
~~~

</details>

*Exercise.* The same 40 N load is now at an unknown position. A spring in the
right support has stiffness 800 N/m and shortens 0.025 m. Locate the load.

*Hint.* Hooke's law for the magnitude is stiffness times compression.

*Solution.* The spring supplies 20 N, half the weight. Its moment is 40 newton
metres, so the load must be one metre from the left support.

<details>
<summary>Lean 4 · springLocation</summary>

~~~lean
theorem springLocation (B x : ℝ) (hs : B = 800 * 0.025) (hm : B * 2 = 40 * x) :
    x = 1 := by
  linarith
~~~

</details>

*Model check.* A positive load beyond the right end would require a negative
left reaction.

*Proof.* The left moment is $W(L-x)$, now strictly negative. A nonnegative
reaction times a positive length cannot realize this value.

<details>
<summary>Lean 4 · overhang</summary>

~~~lean
theorem overhang (A B W L x : ℝ) (hL : 0 < L) (hw : 0 < W) (hx : L < x)
    (hf : A + B = W) (hm : B * L = W * x) : A < 0 := by
  have ha := otherSupport A B W L x hf hm
  by_contra! h
  have := mul_nonneg h hL.le
  have := mul_neg_of_pos_of_neg hw (sub_neg.mpr hx)
  linarith
~~~

</details>

<a id="ch-4"></a>

## 4. Workshop on identifying rotational inertia

A rotating disk has angular position $\theta$ in radians. Its angular speed
$\omega$ measures radians per second, and its angular acceleration $\alpha$
measures the change in speed per second. For angular change $\theta$, the signed
arc displacement of a marker at radius $r$ is $r\theta$. For a single direction
of rotation the distance traveled is the absolute value of this displacement. The torque required for acceleration is $J\alpha$, where
$J$ is rotational inertia in kilogram metres squared.

*Scope.* The disk is rigid and rotates about a fixed axis. A constant resisting
torque $D$ opposes motion in both trials, which turn in the same direction.
Applied torques are independently known.

*Lemma.* A marker at twice the radius has twice the signed arc displacement
for the same angular change.

*Proof.* Factor two out of the difference of the two arc coordinates.

<details>
<summary>Lean 4 · markerRatio</summary>

~~~lean
lemma markerRatio (r a b : ℝ) :
    (2 * r) * b - (2 * r) * a = 2 * (r * b - r * a) := by
  ring
~~~

</details>

*Theorem.* If two distinct accelerations are measured, inertia equals the
torque difference divided by the acceleration difference.

*Proof.* Subtract $T_1=Ja+D$ from $T_2=Jb+D$. The unknown drag cancels.
Factor out inertia and divide by the nonzero difference $b-a$.

<details>
<summary>Lean 4 · inertiaFromPair</summary>

~~~lean
theorem inertiaFromPair (J D a b T U : ℝ) (hne : b ≠ a)
    (h : T = J * a + D) (g : U = J * b + D) :
    J = (U - T) / (b - a) := by
  apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
  linarith
~~~

</details>

*Example.* Applied torques 0.18 and 0.30 N m produce angular accelerations
4 and 7 rad/s². The slope of torque against acceleration is 0.04 kg m².
Extrapolating to zero
acceleration gives drag 0.02 newton metres.

<details>
<summary>Lean 4 · diskTrial</summary>

~~~lean
theorem diskTrial (J D : ℝ) (h : 0.18 = J * 4 + D) (g : 0.30 = J * 7 + D) :
    J = 0.04 ∧ D = 0.02 := by
  constructor <;> linarith
~~~

</details>

*Exercise.* Would the fitted model predict acceleration 10 at torque 0.40?

*Hint.* Use the first two records for the fit. Keep the last record for testing.

*Solution.* At acceleration 10 the predicted torque is 0.42. The discrepancy
of 0.02 rules out an exact fit to all three pairs.

<details>
<summary>Lean 4 · diskRejection</summary>

~~~lean
theorem diskRejection :
    ¬ ∃ J D : ℝ, 0.18 = J * 4 + D ∧ 0.30 = J * 7 + D ∧ 0.40 = J * 10 + D := by
  rintro ⟨J, D, h, g, k⟩
  linarith
~~~

</details>

*Extension.* A pair of equal point masses on opposite sides of the axis adds
$2mr^2$ to the inertia. Compare the increments at radii $r$ and $2r$.

*Solution.* Subtract the empty disk inertia before taking a ratio. The added
inertia depends on the square of the radius, so the second increment is four
times the first even if the disk itself is heavy.

<details>
<summary>Lean 4 · movingWeights</summary>

~~~lean
theorem movingWeights (J m r : ℝ) :
    (J + 2 * m * (2 * r) ^ 2) - J = 4 * ((J + 2 * m * r ^ 2) - J) := by
  ring
~~~

</details>

<a id="ch-5"></a>

## 5. Accounting for a missing joule

A simulated trolley starts at rest with a compressed spring and climbs a ramp.
Its initial elastic energy is $kx^2/2$, where $k$ is stiffness in newtons per
metre and $x$ is compression. On release the trolley gains gravitational energy
$mgh$ and kinetic energy $mv^2/2$. Here $m$ denotes mass, $g$ the positive
magnitude of gravity, $h$ the change in height and $v$ the final speed. Record
the unaccounted energy as a signed residual $Q$.

*Scope.* The system includes the trolley, spring and Earth, so gravity transfers
energy within the system. At the final gate the spring has relaxed. The ledger
includes no rotating parts, and no external agent supplies work. Passive energy loss
requires $Q\geq0$. A nonzero residual alone cannot identify a mechanism.

<details>
<summary>Lean 4 · residual</summary>

~~~lean
def residual (k x m g h v : ℝ) : ℝ :=
  k * x ^ 2 / 2 - m * g * h - m * v ^ 2 / 2
~~~

</details>

*Lemma.* Only differences in height matter.

*Proof.* Replacing the start and end readings by their readings relative to a
new zero subtracts the same number from each. Subtracting the new readings
recovers the original height difference.

<details>
<summary>Lean 4 · datumIndependent</summary>

~~~lean
lemma datumIndependent (k x m g a b v z : ℝ) :
    residual k x m g ((b - z) - (a - z)) v = residual k x m g (b - a) v := by
  rw [show b - z - (a - z) = b - a by ring]
~~~

</details>

*Theorem.* In two launches with identical springs, compressions and masses,
the difference in squared speeds equals twice gravity times the drop from
one gate height to the other when both runs lose the same energy.

*Proof.* Equate the residuals and remove the identical elastic terms.
Collect both kinetic terms on the left and both height terms on the right.
Multiplication by two and cancellation of the positive mass give the result.

<details>
<summary>Lean 4 · equalLoss</summary>

~~~lean
theorem equalLoss (k x m g h H v V : ℝ) (hm : 0 < m)
    (he : residual k x m g h v = residual k x m g H V) :
    v ^ 2 - V ^ 2 = 2 * g * (H - h) := by
  unfold residual at he
  apply mul_left_cancel₀ hm.ne'
  linear_combination -2 * he
~~~

</details>

*Example.* The notebook gives $k=200$, $x=0.30$, $m=1$, $g=10$,
$h=0.6$ and $v=2$. Of the nine joules supplied, six have gone into
height and two into motion. One joule remains unaccounted for.

<details>
<summary>Lean 4 · rampTrial</summary>

~~~lean
theorem rampTrial : residual 200 0.30 1 10 0.6 2 = 1 := by
  norm_num [residual]
~~~

</details>

*Exercise.* A second reading at the same height reports $3$ m/s. Could
passive dissipation alone explain it?

*Hint.* Evaluate the signed residual before naming it heat.

*Solution.* The required final energy is $6+4.5=10.5$ joules. This exceeds
the initial energy by 1.5 joules. Revisit the height, speed and assumption
that the trolley received no additional work.

<details>
<summary>Lean 4 · poweredRun</summary>

~~~lean
theorem poweredRun : residual 200 0.30 1 10 0.6 3 < 0 := by
  norm_num [residual]
~~~

</details>

*Calibration check.* A speed error $e$ shifts the residual by
$-mve-me^2/2$. To see why equal positive and negative errors matter
differently, expand $(v+e)^2$ and subtract $v^2$. The linear terms
reverse with the sign of the error but the quadratic term persists.

<details>
<summary>Lean 4 · speedBias</summary>

~~~lean
theorem speedBias (k x m g h v e : ℝ) :
    residual k x m g h (v + e) - residual k x m g h v =
      -m * v * e - m * e ^ 2 / 2 := by
  unfold residual
  ring
~~~

</details>

<a id="ch-6"></a>

## 6. A collision seen from two trains

Two carts of masses $m,n$ travel on a straight track with velocities $u,v$.
A catch locks them together at velocity $w$. Momentum along the track equals
mass times signed velocity. Compare a stationary camera with one travelling
at constant velocity $c$. The latter records every velocity reduced by $c$.

*Scope.* Assume an isolated pair over the short collision interval. The
momentum balance is a physical assumption. The energy identity below is
its mathematical consequence for a common final velocity.

*Lemma.* Changing the camera leaves the momentum imbalance unchanged.

*Proof.* The incoming momentum loses $(m+n)c$. The outgoing momentum loses
exactly the same quantity. The corrections cancel in their difference.

<details>
<summary>Lean 4 · movingCamera</summary>

~~~lean
lemma movingCamera (m n u v w c : ℝ) :
    m * (u - c) + n * (v - c) - (m + n) * (w - c) =
      m * u + n * v - (m + n) * w := by
  ring
~~~

</details>

*Theorem.* The translational kinetic energy lost on capture equals
$mn(u-v)^2/(2(m+n))$.

*Proof.* Multiply the energy difference by twice the total mass. The final
term becomes the square of total momentum. Replace it with $(mu+nv)^2$.
After cancellation of the two diagonal squares the remainder factors as
$mn(u-v)^2$. Divide by twice the positive total mass.

<details>
<summary>Lean 4 · captureLoss</summary>

~~~lean
theorem captureLoss (m n u v w : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hp : m * u + n * v = (m + n) * w) :
    m * u ^ 2 / 2 + n * v ^ 2 / 2 - (m + n) * w ^ 2 / 2 =
      m * n * (u - v) ^ 2 / (2 * (m + n)) := by
  apply (eq_div_iff (by positivity : 2 * (m + n) ≠ 0)).mpr
  linear_combination (m * u + n * v + (m + n) * w) * hp
~~~

</details>

*Example.* The masses are 2 and 1 kg and the velocities are $2$ and $-1$
m/s. Three units of momentum shared by three kilograms give $w=1$ m/s.
The energy falls from 4.5 J to 1.5 J.

<details>
<summary>Lean 4 · captureTrial</summary>

~~~lean
theorem captureTrial (w : ℝ) (hp : 2 * 2 + 1 * (-1) = (2 + 1) * w) :
    w = 1 ∧ 2 * (2:ℝ) ^ 2 / 2 + (-1:ℝ) ^ 2 / 2 - 3 * w ^ 2 / 2 = 3 := by
  have hw : w = 1 := by linarith
  rw [hw]
  norm_num
~~~

</details>

*Exercise.* In a second experiment with the same input, the carts do not
stick. The outgoing velocities are $0$ and $3$ m/s. Is this compatible
with an elastic collision?

*Hint.* An elastic collision conserves both momentum and kinetic energy.

*Solution.* The outgoing momentum is 3 and its kinetic energy is $9/2$.
Both agree with the input. Applying the capture formula here would incorrectly
force the two final velocities to agree.

<details>
<summary>Lean 4 · elasticTrial</summary>

~~~lean
theorem elasticTrial :
    2 * (2:ℝ) + (-1) = 2 * 0 + 3 ∧
      2 * (2:ℝ) ^ 2 / 2 + (-1:ℝ) ^ 2 / 2 = 2 * 0 ^ 2 / 2 + 3 ^ 2 / 2 := by
  norm_num
~~~

</details>

*Rotational extension.* Angular momentum about a fixed axis is inertia
times angular velocity. A rotor with inertia $J>0$ catches a stationary
ring of equal inertia. If external angular impulse vanishes, what changes?

*Solution.* Angular momentum balance gives $J\omega=2J\Omega$.
Cancel $J$ to find half the angular speed. The doubled inertia multiplies
a quarter of the original speed squared, leaving half the kinetic energy.

<details>
<summary>Lean 4 · rotorCatch</summary>

~~~lean
theorem rotorCatch (J w W : ℝ) (hj : 0 < J) (hp : J * w = (J + J) * W) :
    W = w / 2 ∧ (J + J) * W ^ 2 / 2 = (J * w ^ 2 / 2) / 2 := by
  have hw : W = w / 2 := by
    apply mul_left_cancel₀ hj.ne'
    linear_combination -hp / 2
  rw [hw]
  constructor <;> ring
~~~

</details>

<a id="ch-7"></a>

## 7. Weighing a moving carriage by timing it

A spring pulls a carriage back toward equilibrium. Displacement $x$ produces
force $-kx$. For a sinusoidal displacement the acceleration is $-\omega^2 x$,
where $\omega$ is angular frequency. Equating force and mass times acceleration
at a nonzero displacement gives $k=M\omega^2$. The period $T$ of one cycle
satisfies $\omega T=2\pi$. Use the reduced squared period
$s=(T/(2\pi))^2$ in seconds squared.

*Scope.* Motion is undamped and the same spring is used throughout. The
moving mass $M=m+b$ includes the labelled payload $m$ and an unknown fixed
carriage mass $b$. The period relation is an input to the model.

*Lemma.* For a nonzero angular frequency, $k/\omega^2=M$.

*Proof.* Divide the force relation by the positive square of frequency.
In the reduced units $1/\omega^2$ is the measured $s$.

<details>
<summary>Lean 4 · reducedPeriod</summary>

~~~lean
lemma reducedPeriod (k M w : ℝ) (hw : w ≠ 0) (hf : k = M * w ^ 2) :
    k / w ^ 2 = M := by
  rw [hf, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw)]
~~~

</details>

*Theorem.* Two distinct reduced periods identify both the spring constant
and the mass of the carriage.

*Proof.* Subtract $ks=m+b$ from $kt=n+b$. The carriage mass cancels.
Divide by $t-s$ and substitute into the first equation to recover $b$.

<details>
<summary>Lean 4 · identifySpring</summary>

~~~lean
theorem identifySpring (k b m n s t : ℝ) (hd : t ≠ s)
    (ha : k * s = m + b) (hb : k * t = n + b) :
    k = (n - m) / (t - s) ∧ b = (n - m) / (t - s) * s - m := by
  have hk : k = (n - m) / (t - s) := by
    apply (eq_div_iff (sub_ne_zero.mpr hd)).mpr
    linarith
  rw [← hk]
  exact ⟨rfl, by linarith⟩
~~~

</details>

*Example.* Payloads of 0.20 kg and 0.50 kg give $s=0.015$ and $t=0.030$.
Both readings are in seconds squared. For the timing record, recover the positive
period in seconds as $T=2\pi\sqrt{s}$ from its definition. The slope of mass
against the reduced squared period is $0.30/0.015=20$ N/m. The first measurement then implies a carriage mass of 0.10 kg.

<details>
<summary>Lean 4 · springTrial</summary>

~~~lean
theorem springTrial (k b : ℝ) (ha : k * 0.015 = 0.20 + b)
    (hb : k * 0.030 = 0.50 + b) : k = 20 ∧ b = 0.10 := by
  constructor <;> linarith
~~~

</details>

*Exercise.* A second identical spring is added in parallel. Both springs
experience the same displacement. Does this halve the period?

*Hint.* Add restoring forces and compare squared periods.

*Solution.* Stiffness doubles. For unchanged mass, the reduced squared
period falls by a factor of two. If the period itself halved, its square
would instead fall by a factor of four. These predictions differ for $s>0$.

<details>
<summary>Lean 4 · parallelSprings</summary>

~~~lean
theorem parallelSprings (k M s t : ℝ) (hk : 0 < k) (hs : 0 < s)
    (ha : k * s = M) (hb : (k + k) * t = M) : t = s / 2 ∧ t ≠ s / 4 := by
  have ht : t = s / 2 := by
    apply mul_left_cancel₀ hk.ne'
    linarith
  exact ⟨ht, by linarith⟩
~~~

</details>

*Timing check.* Let $N$ be the positive count of cycles timed together.
An additive error $e$ in the total time gives period error $e/N$.

*Proof.* Divide $NT+e$ by $N$, distribute division over addition and
cancel $N$ in the first summand. This explains why a long record helps
with a fixed start or stop error.

<details>
<summary>Lean 4 · totalTimeError</summary>

~~~lean
theorem totalTimeError (N T e : ℝ) (hn : 0 < N) :
    (N * T + e) / N - T = e / N := by
  field_simp
  ring
~~~

</details>

<a id="ch-8"></a>

## 8. Workshop on heating a moving fluid

A simulated vessel contains a liquid and a temperature probe. A heater delivers
power $P$, and each second a constant $L$ joules escape. The net power equals
$Cr$, where $C$ is the total heat capacity in joules per kelvin and $r$ is
the measured temperature rise per second. For a liquid mass $m$ of specific
heat $c$, the total capacity is $B+mc$, where $B$ accounts for the vessel
and probe.

*Scope.* Model short records starting near the same temperature with uniform
mixing. The loss is the same across power settings. The final settling test
uses a separate steady-motion model. All data are simulated.

*Lemma.* At fixed capacity, subtracting net powers eliminates loss.

*Proof.* Write each input power as loss plus capacity times slope. Subtract
the first balance from the second. The two copies of loss cancel.

<details>
<summary>Lean 4 · heatDifference</summary>

~~~lean
lemma heatDifference (P Q C L r s : ℝ) (ha : P - L = C * r)
    (hb : Q - L = C * s) : Q - P = C * (s - r) := by
  linarith
~~~

</details>

*Theorem.* Two distinct heating slopes determine the capacity. A single
additional record with a known change of liquid mass determines the specific
heat if the changed capacity is independently measured at the same vessel
capacity.

*Proof.* Divide the power difference by the slope difference. For the second
step subtract $C=B+mc$ from $D=B+nc$ and divide by the change $n-m$.

<details>
<summary>Lean 4 · thermalFit</summary>

~~~lean
theorem thermalFit (P Q C D L r s B m n c : ℝ) (hrs : s ≠ r) (hm : n ≠ m)
    (ha : P - L = C * r) (hb : Q - L = C * s)
    (hc : C = B + m * c) (hd : D = B + n * c) :
    C = (Q - P) / (s - r) ∧ c = (D - C) / (n - m) := by
  constructor
  · exact (eq_div_iff (sub_ne_zero.mpr hrs)).mpr (heatDifference P Q C L r s ha hb).symm
  · apply (eq_div_iff (sub_ne_zero.mpr hm)).mpr
    linarith
~~~

</details>

*Example.* The input powers are 30 and 50 W. The slopes are 0.10 and 0.20
K/s. Their differences give a capacity of 200 J/K and a loss of 10 W.
Adding 0.050 kg raises capacity to 390 J/K, so $c=190/0.050=3800$
joules per kilogram per kelvin.

<details>
<summary>Lean 4 · heatTrial</summary>

~~~lean
theorem heatTrial (C L c : ℝ) (ha : 30 - L = C * 0.10)
    (hb : 50 - L = C * 0.20) (hc : 390 - C = 0.050 * c) :
    C = 200 ∧ L = 10 ∧ c = 3800 := by
  constructor
  · linarith
  · constructor <;> linarith
~~~

</details>

*Exercise.* The heater is off. A paddle does 240 J of work over ten
seconds in the original vessel. Assume all work enters the thermal ledger.
What temperature rise should appear if the fitted loss still holds?

*Hint.* Subtract loss over the full time before dividing by capacity.

*Solution.* The surroundings receive 100 J. The remaining 140 J raises
a system of capacity 200 J/K by 0.70 K.

<details>
<summary>Lean 4 · paddleTrial</summary>

~~~lean
theorem paddleTrial (rise : ℝ) (he : 240 - 10 * 10 = 200 * rise) :
    rise = 0.70 := by
  linarith
~~~

</details>

*Independent test.* A ball falls at terminal speed through the liquid.
Here terminal means zero acceleration. Suppose buoyancy has already been
subtracted from weight to give a downward force $F$, balanced by linear
drag $dv$. A second ball of the same shape has twice the effective weight.

*Proof.* Doubling $F$ doubles $dv$. Cancel the positive drag coefficient
to predict twice the terminal speed. This assumes that changing the load
does not alter the coefficient.

<details>
<summary>Lean 4 · settlingRatio</summary>

~~~lean
theorem settlingRatio (F d v w : ℝ) (hd : 0 < d) (ha : F = d * v)
    (hb : 2 * F = d * w) : w = 2 * v := by
  apply mul_left_cancel₀ hd.ne'
  linarith
~~~

</details>

*Report workshop.* Test this prediction against two speed intervals
$[0.19,0.21]$ and $[0.28,0.30]$ m/s. Write a conclusion that separates
data, assumption and inference.

*Hint.* Use the smallest doubled speed and the largest reported second speed.

*Solution.* The first record forces the second speed to be at least 0.38 m/s
under the shared linear law. Its observed upper bound is only 0.30 m/s.
Thus no single positive coefficient fits both observations at the stated
precision. A varying drag coefficient or a failure to reach steady speed
could explain the discrepancy. More data would be needed to choose between
them.

<details>
<summary>Lean 4 · settlingRejection</summary>

~~~lean
theorem settlingRejection :
    ¬ ∃ F d v w : ℝ, 0 < d ∧ F = d * v ∧ 2 * F = d * w ∧
        0.19 ≤ v ∧ v ≤ 0.21 ∧ 0.28 ≤ w ∧ w ≤ 0.30 := by
  rintro ⟨F, d, v, w, hd, ha, hb, hlo, _, _, hhi⟩
  have h := settlingRatio F d v w hd ha hb
  linarith

~~~

</details>
