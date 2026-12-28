# Optics and Modern Physics

[Semester library](../../README.md) · [Lean source](ModernPhysics.lean) · [Verification](../../Verification.md#modernphysics)

**14 chapters** · 56 named theorems and lemmas · 2 definitions

![Chapter 3. Trace both rays from the top of the object. One passes straight through the lens center, while the initially parallel ray bends through the right focus. They meet 30 cm beyond the lens, forming an inverted image.](figure.svg)

*Chapter 3. Trace both rays from the top of the object. One passes straight through the lens center, while the initially parallel ray bends through the right focus. They meet 30 cm beyond the lens, forming an inverted image.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [A critical angle at a glass surface](#ch-1) | 4 | [L39](ModernPhysics.lean#L39) |
| 2 | [A third polarizer between crossed sheets](#ch-2) | 4 | [L99](ModernPhysics.lean#L99) |
| 3 | [A lens bench with a fixed screen](#ch-3) | 4 | [L154](ModernPhysics.lean#L154) |
| 4 | [Two paths to a bright fringe](#ch-4) | 4 | [L210](ModernPhysics.lean#L210) |
| 5 | [Gratings and the ambiguity of color](#ch-5) | 4 | [L262](ModernPhysics.lean#L262) |
| 6 | [A change of inertial frame](#ch-6) | 4 | [L314](ModernPhysics.lean#L314) |
| 7 | [A photon experiment with an unknown surface](#ch-7) | 4 | [L373](ModernPhysics.lean#L373) |
| 8 | [Amplitudes before probabilities](#ch-8) | 4 | [L436](ModernPhysics.lean#L436) |
| 9 | [Standing waves inside a box](#ch-9) | 4 | [L489](ModernPhysics.lean#L489) |
| 10 | [Hydrogen as a frequency ruler](#ch-10) | 4 | [L549](ModernPhysics.lean#L549) |
| 11 | [The energy gap between two coupled sites](#ch-11) | 4 | [L600](ModernPhysics.lean#L600) |
| 12 | [Reading a radioactive clock](#ch-12) | 5 | [L661](ModernPhysics.lean#L661) |
| 13 | [Why colliders use opposing beams](#ch-13) | 4 | [L720](ModernPhysics.lean#L720) |
| 14 | [A redshift workshop](#ch-14) | 5 | [L781](ModernPhysics.lean#L781) |

A screen records intensity, a spectrometer records wavelength and a counter records clicks.
How much can we infer about an unseen system from those readings? Each chapter starts with a
measurement rule, finds a consequence and tests it on data. Each mathematical proof has a corresponding Lean declaration below it. A model is an input to a deduction. Its experimental accuracy has to
be judged separately.

*Reading routes.* For an optics laboratory, read chapters 1 through 5 in order. For waves in
matter, begin with chapter 4 and follow chapters 7 through 11. For an investigation of
invariants, read chapters 6, 12, 13 and 14. The lens bench, spectrometer and redshift
workshops can be done with pencil and paper before opening the proofs.

*Conventions.* Use a consistent unit for each dimension in a calculation. Angles are in radians.
A frequency counts cycles per unit time. The angular frequency counts radians per unit time.
Numbers in the experiments are idealized so we can compute exactly. A symbol such as $x$
denotes a real number unless its type is specified. We use algebra, the unit circle, the
exponential and the chain rule. In Lean, `ring` collects polynomial terms, `linarith` combines
linear relations and `field_simp` clears denominators after checking that they are nonzero.

<a id="ch-1"></a>

## A critical angle at a glass surface

A ray crosses a plane interface. Its angle is measured from the normal. The refractive index
is the ratio of vacuum light speed to phase speed in the material. Fix one color. Snell's law
equates the incident quantity $q=n_1\sin\theta_1$ with $n_2\sin\theta_2$. Can a transmitted
direction be drawn at all?

*Scope.* We test the existence of a real ray in an isotropic medium of positive index. Include
grazing incidence and allow signed directions from $-\pi/2$ to $\pi/2$. We take $q\ge0$.
The amount of reflected power needs additional physics.

*Lemma.* A real solution forces the target quantity to be at most the receiving index.

*Proof.* The sine is the vertical coordinate on a unit circle. It cannot exceed one.
Multiplication by the nonnegative index preserves that bound.

<details>
<summary>Lean 4 · rayBound</summary>

~~~lean
lemma rayBound (q n θ : ℝ) (hn : 0 ≤ n) (h : q = n * sin θ) : q ≤ n := by
  rw [h]
  exact mul_le_of_le_one_right hn (sin_le_one θ)
~~~

</details>

*Theorem.* For a positive receiving index, a transmitted direction exists exactly when
$q\le n$.

*Proof.* Apply the lemma to any candidate. Conversely, divide by the positive index.
The ratio lies between zero and one. The sine runs continuously from negative one to one
on the allowed interval, so it takes this value there. Multiply back by the index.

<details>
<summary>Lean 4 · rayCriterion</summary>

~~~lean
theorem rayCriterion (q n : ℝ) (hq : 0 ≤ q) (hn : 0 < n) :
    (∃ θ ∈ Set.Icc (-(π / 2)) (π / 2), q = n * sin θ) ↔ q ≤ n := by
  constructor
  · rintro ⟨θ, _, h⟩
    exact rayBound q n θ hn.le h
  · intro h
    have low : -1 ≤ q / n := by linarith [div_nonneg hq hn.le]
    have high : q / n ≤ 1 := (div_le_one hn).2 h
    obtain ⟨θ, hθ, hs⟩ := Real.surjOn_sin (show q / n ∈ Set.Icc (-1 : ℝ) 1 from ⟨low, high⟩)
    exact ⟨θ, hθ, by rw [hs, mul_div_cancel₀ _ hn.ne']⟩
~~~

</details>

*Example.* An index of $3/2$ and an incident sine of $2/3$ give a grazing ray into air
of index one. Indeed their product is one, which is the sine at a right angle.

<details>
<summary>Lean 4 · grazing</summary>

~~~lean
theorem grazing : (3 / 2 : ℝ) * (2 / 3) = 1 * sin (π / 2) := by
  rw [sin_pi_div_two]
  norm_num
~~~

</details>

*Exercise.* Increase the incident sine to $3/4$. Can any real transmitted angle work?

*Hint.* Test the product before attempting an inverse sine.

*Solution.* The required product is $9/8$. This exceeds one, contradicting the ray bound.

<details>
<summary>Lean 4 · beyondCritical</summary>

~~~lean
theorem beyondCritical : ¬ ∃ θ : ℝ, (3 / 2 : ℝ) * (3 / 4) = 1 * sin θ := by
  rintro ⟨θ, h⟩
  have hb := rayBound _ _ _ (by norm_num) h
  norm_num at hb
~~~

</details>

<a id="ch-2"></a>

## A third polarizer between crossed sheets

A linear polarizer transmits the component of a field parallel to its axis. In units where
intensity is squared amplitude, a rotation by $\theta$ multiplies intensity by
$\cos^2\theta$. Start with unit intensity just after a horizontal sheet. Place a movable
sheet before a vertical analyzer.

*Scope.* We assume an ideal projection at each sheet, a single incident polarization and no
extra absorption. The input normalization is after the first sheet.

*Lemma.* The fraction transmitted by both remaining sheets is
$\cos^2\theta\sin^2\theta$.

*Proof.* After the movable sheet the polarization follows its axis. The second projection
therefore uses the complementary angle. The cosine of that angle equals the original sine.

<details>
<summary>Lean 4 · crossedFraction</summary>

~~~lean
lemma crossedFraction (θ : ℝ) :
    cos θ ^ 2 * cos (π / 2 - θ) ^ 2 = cos θ ^ 2 * sin θ ^ 2 := by
  rw [cos_pi_div_two_sub]
~~~

</details>

*Theorem.* No setting passes more than one quarter of the input.

*Proof.* Let $x=\cos^2\theta$. The unit circle gives the other factor as $1-x$.
Completing the square gives $x(1-x)=1/4-(x-1/2)^2$. Every square is nonnegative.

<details>
<summary>Lean 4 · crossedLimit</summary>

~~~lean
theorem crossedLimit (θ : ℝ) : cos θ ^ 2 * cos (π / 2 - θ) ^ 2 ≤ 1 / 4 := by
  rw [crossedFraction, sin_sq]
  nlinarith [sq_nonneg (cos θ ^ 2 - 1 / 2)]
~~~

</details>

*Example.* If the movable sheet stays horizontal, the last sheet receives horizontal light.
Its transmitted intensity vanishes since the complementary projection factor is zero.

<details>
<summary>Lean 4 · horizontalSheet</summary>

~~~lean
theorem horizontalSheet : cos 0 ^ 2 * cos (π / 2 - 0) ^ 2 = 0 := by
  rw [crossedFraction]
  simp
~~~

</details>

*Exercise.* Determine whether the bound is attained.

*Hint.* Seek equal projection factors.

*Solution.* At $\pi/4$ the sine and cosine agree. Their squares sum to one, so each
square is one half. The product gives exactly the upper bound.

<details>
<summary>Lean 4 · diagonalSheet</summary>

~~~lean
theorem diagonalSheet : cos (π / 4) ^ 2 * cos (π / 2 - π / 4) ^ 2 = 1 / 4 := by
  rw [crossedFraction]
  have eq : sin (π / 4) = cos (π / 4) := by rw [sin_pi_div_four, cos_pi_div_four]
  have sum := sin_sq_add_cos_sq (π / 4)
  rw [eq] at sum ⊢
  rw [show cos (π / 4) ^ 2 = 1 / 2 by linarith]
  norm_num
~~~

</details>

<a id="ch-3"></a>

## A lens bench with a fixed screen

Let $u$ be the distance from a luminous object to a thin lens and $v$ the distance from
the lens to a focused image on a screen. A positive focal length $f$ describes a converging
lens. The focusing rule is $1/u+1/v=1/f$. How short can the bench be?

*Scope.* Assume small angles to the axis, positive distances and a lens of negligible
thickness. The algebraic form $uv=f(u+v)$ avoids reciprocals.

*Lemma.* With all three distances nonzero the two forms of the focusing rule are equivalent.

*Proof.* Multiply by the nonzero product $uvf$ and distribute. Division by that same
product reverses the calculation.

<details>
<summary>Lean 4 · focusRule</summary>

~~~lean
lemma focusRule (u v f : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hf : f ≠ 0) :
    1 / u + 1 / v = 1 / f ↔ u * v = f * (u + v) := by
  field_simp
  constructor <;> intro h <;> linear_combination -h
~~~

</details>

*Theorem.* The object and screen must be separated by at least four focal lengths.

*Proof.* Subtract four times the product $uv$ from $(u+v)^2$. The remainder is
$(u-v)^2$, hence nonnegative. Replace the product by $f(u+v)$ and cancel the
positive common factor $u+v$.

<details>
<summary>Lean 4 · benchLength</summary>

~~~lean
theorem benchLength (u v f : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : u * v = f * (u + v)) : 4 * f ≤ u + v := by
  apply le_of_mul_le_mul_right _ (add_pos hu hv)
  nlinarith [sq_nonneg (u - v)]
~~~

</details>

*Example.* Take $f>0$. A lens halfway along a bench of length $4f$ focuses.
The distances are each $2f$, so both sides of the product rule equal $4f^2$.
The identity below also holds at zero, but only positive $f$ makes both distances
positive and licenses the original reciprocal equation in this example.

<details>
<summary>Lean 4 · minimumBench</summary>

~~~lean
theorem minimumBench (f : ℝ) : (2 * f) * (2 * f) = f * (2 * f + 2 * f) := by
  ring
~~~

</details>

*Workshop exercise.* A 12 cm lens focuses on a screen 50 cm from the object.
Find every possible distance from the object to the lens.

*Hint.* Substitute the remaining length for the image distance and factor the quadratic.

*Solution.* The distance product is 600 in square centimetres. Rearrangement gives
$u^2-50u+600=(u-20)(u-30)=0$. Either factor may vanish. Substitution verifies both
positions, which exchange the roles of the two distances.

<details>
<summary>Lean 4 · focusPositions</summary>

~~~lean
theorem focusPositions (u : ℝ) : u * (50 - u) = 12 * 50 ↔ u = 20 ∨ u = 30 := by
  rw [← sub_eq_zero, show u * (50 - u) - 12 * 50 = (u - 20) * (30 - u) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero, show (30 : ℝ) = u ↔ u = 30 from eq_comm]
~~~

</details>

<a id="ch-4"></a>

## Two paths to a bright fringe

A phase is a location on a cycle. Represent two waves at a detector by arrows with
coordinates $(a,0)$ and $(b\cos\phi,b\sin\phi)$. Add the arrows before squaring their
length. This distinguishes interference from simply adding two intensities.

*Scope.* Both waves have the same frequency and polarization, with a stable relative phase.
Amplitudes are real. We specify their signs when we compare brightness.

*Lemma.* The resulting intensity is $a^2+b^2+2ab\cos\phi$.

*Proof.* Squaring the horizontal component introduces the cross term. The vertical component
adds the missing sine square to the cosine square, leaving exactly $b^2$.

<details>
<summary>Lean 4 · fringeIntensity</summary>

~~~lean
lemma fringeIntensity (a b φ : ℝ) :
    (a + b * cos φ)^2 + (b * sin φ)^2 = a^2 + b^2 + 2 * a * b * cos φ := by
  linear_combination b^2 * sin_sq_add_cos_sq φ
~~~

</details>

*Theorem.* With nonnegative amplitudes, the intensity lies between the squared difference
and the squared sum of the amplitudes.

*Proof.* The cosine is bounded by negative one and one. Multiplying both bounds by the
nonnegative $2ab$ and adding the two separate intensities gives the advertised squares.

<details>
<summary>Lean 4 · fringeBand</summary>

~~~lean
theorem fringeBand (a b φ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2 + b^2 + 2*a*b*cos φ ∈ Set.Icc ((a-b)^2) ((a+b)^2) := by
  have hp : 0 ≤ 2*a*b := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos φ) hp]
  · linarith [mul_le_mul_of_nonneg_left (cos_le_one φ) hp]
~~~

</details>

*Example.* With amplitudes three and two, opposition of phase leaves one intensity unit.
The second arrow points left, so the remaining horizontal length is one.

<details>
<summary>Lean 4 · residualFringe</summary>

~~~lean
theorem residualFringe : (3 : ℝ)^2 + 2^2 + 2*3*2*cos π = 1 := by
  rw [cos_pi]
  norm_num
~~~

</details>

*Exercise.* At phase $\pi$, when is the detector completely dark?

*Hint.* Factor the intensity after evaluating the cosine.

*Solution.* The intensity becomes the squared difference. A real square vanishes exactly
when its base vanishes. Equal amplitudes are both sufficient and necessary.

<details>
<summary>Lean 4 · darkFringe</summary>

~~~lean
theorem darkFringe (a b : ℝ) : a^2 + b^2 + 2*a*b*cos π = 0 ↔ a = b := by
  rw [cos_pi, show a^2 + b^2 + 2*a*b*(-1) = (a-b)^2 by ring, sq_eq_zero_iff, sub_eq_zero]
~~~

</details>

<a id="ch-5"></a>

## Gratings and the ambiguity of color

A grating contains equally spaced openings a distance $d$ apart. For a distant detector
at angle $\theta$ the adjacent paths differ by $d\sin\theta$. A bright principal order
$m$ requires that difference to equal $m\lambda$, where $\lambda$ is the wavelength.

*Scope.* Light arrives normally. We study nonnegative integer orders and a positive spacing.
We test the phase condition, omitting the intensity envelope from individual openings.

*Theorem.* A nonnegative wavelength admits the order exactly when $m\lambda\le d$.

*Proof.* The equation for a direction is the one in chapter 1 with target $m\lambda$.
It is nonnegative since both factors are. The earlier criterion supplies both implications.

<details>
<summary>Lean 4 · orderCriterion</summary>

~~~lean
theorem orderCriterion (m : ℕ) (wave d : ℝ) (hw : 0 ≤ wave) (hd : 0 < d) :
    (∃ θ ∈ Set.Icc (-(π / 2)) (π / 2), m * wave = d * sin θ) ↔ m * wave ≤ d :=
  rayCriterion _ _ (by positivity) hd
~~~

</details>

*Example.* The third order of 400 nm and the second order of 600 nm share the same
direction whenever either equation holds. Both path differences are 1200 nm.

<details>
<summary>Lean 4 · orderOverlap</summary>

~~~lean
theorem orderOverlap (d θ : ℝ) : 3 * 400 = d * sin θ ↔ 2 * 600 = d * sin θ := by
  norm_num
~~~

</details>

*Exercise.* A grating has pitch 1500 nm. Exclude every order above three at 450 nm.

*Hint.* Translate a statement about integers to a real inequality.

*Solution.* Any order above three is at least four. Its path difference would be at least
1800 nm, beyond the pitch. The criterion rules out a ray.

<details>
<summary>Lean 4 · gratingCutoff</summary>

~~~lean
theorem gratingCutoff (m : ℕ) (hm : 3 < m) :
    ¬ ∃ θ ∈ Set.Icc (-(π / 2)) (π / 2), (m : ℝ) * 450 = 1500 * sin θ := by
  rw [orderCriterion m 450 1500 (by norm_num) (by norm_num)]
  have h : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m from hm)
  linarith
~~~

</details>

*Workshop.* Use first-order Bragg diffraction from crystal planes of spacing $d$.
The extra path is twice the projected spacing because a ray travels in and back out.
At a glancing angle of $\pi/6$, what spacing does a wavelength of 0.15 nm indicate?

*Solution.* The sine is one half. In $2d\sin\theta=\lambda$ the two factors cancel,
so the spacing must also be 0.15 nm.

<details>
<summary>Lean 4 · crystalSpacing</summary>

~~~lean
theorem crystalSpacing (d : ℝ) (h : 2 * d * sin (π / 6) = 0.15) : d = 0.15 := by
  rw [sin_pi_div_six] at h
  linarith
~~~

</details>

<a id="ch-6"></a>

## A change of inertial frame

Record the separation of two events as a pair $(t,x)$, measuring time in units that
make the speed of light one. A frame moving at velocity $v$ assigns coordinates
$T=g(t-vx)$ and $X=g(x-vt)$. The Lorentz factor $g$ is positive and satisfies
$g^2(1-v^2)=1$. Keeping this normalization explicit avoids a square root.

*Scope.* We work in one spatial dimension. The two polynomial identities below need only
the normalization. A physical boost takes the positive branch.

*Theorem.* Every such change preserves the interval $t^2-x^2$.

*Proof.* Expand both squares. The mixed products are identical and subtract to zero.
Both remaining coefficients contain $g^2(1-v^2)$, which is one.

<details>
<summary>Lean 4 · boostInterval</summary>

~~~lean
theorem boostInterval (t x v g : ℝ) (hg : g^2 * (1-v^2) = 1) :
    (g*(t-v*x))^2 - (g*(x-v*t))^2 = t^2 - x^2 := by
  linear_combination (t^2-x^2) * hg
~~~

</details>

*Lemma.* Reversing the velocity with the same factor recovers both coordinates.

*Proof.* Add $vX$ to $T$. The terms in $x$ cancel and a further multiplication by
$g$ returns $t$. Exchange time and position to obtain the companion calculation.

<details>
<summary>Lean 4 · inverseBoost</summary>

~~~lean
lemma inverseBoost (t x v g : ℝ) (hg : g^2 * (1-v^2) = 1) :
    g*(g*(t-v*x) + v*(g*(x-v*t))) = t ∧ g*(g*(x-v*t) + v*(g*(t-v*x))) = x := by
  constructor
  · linear_combination t * hg
  · linear_combination x * hg
~~~

</details>

*Example.* Two simultaneous flashes one unit apart in the laboratory have a time
separation of negative three quarters in a frame with $v=3/5$ and $g=5/4$.
Squaring verifies the normalization, then the time coordinate is $-gv$.

<details>
<summary>Lean 4 · simultaneousFlashes</summary>

~~~lean
theorem simultaneousFlashes :
    (5/4 : ℝ)^2 * (1-(3/5)^2) = 1 ∧ (5/4 : ℝ)*(0-3/5*1) = -3/4 := by
  norm_num
~~~

</details>

*Exercise.* A particle travels with velocity $u$. Prove that if both $u^2$ and
$v^2$ are below one, the transformed velocity $(u-v)/(1-uv)$ also has square below one.

*Hint.* Subtract the squared numerator from the squared denominator before dividing.

*Solution.* The difference factors as $(1-u^2)(1-v^2)$ and is positive. Thus the
denominator square is strictly larger than a nonnegative square. Divide by this positive
quantity to obtain the strict bound.

<details>
<summary>Lean 4 · speedLimit</summary>

~~~lean
theorem speedLimit (u v : ℝ) (hu : u^2 < 1) (hv : v^2 < 1) :
    ((u-v)/(1-u*v))^2 < 1 := by
  have gap := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)
  have lt : (u-v)^2 < (1-u*v)^2 := by nlinarith
  rw [div_pow]
  exact (div_lt_one (lt_of_le_of_lt (sq_nonneg _) lt)).mpr lt
~~~

</details>

<a id="ch-7"></a>

## A photon experiment with an unknown surface

A photon of frequency $f$ has energy $hf$. In the photoelectric model the surface
requires a fixed work $W$ to liberate an electron. The largest kinetic energy in the
emitted beam is $K=hf-W$. A measurement of the stopping potential multiplied by
the magnitude of the electron charge gives this energy.

*Scope.* We model single photon absorption on one surface. Below threshold the formula
has no interpretation as an emitted kinetic energy. The exercise switches to a separate
scattering model.

*Lemma.* Comparing two emissions eliminates the work function.

*Proof.* Write the larger energy minus the smaller in terms of the incident frequencies.
The two constant terms cancel, leaving the frequency separation multiplied by $h$.

<details>
<summary>Lean 4 · photonDifference</summary>

~~~lean
lemma photonDifference (h W f g : ℝ) :
    (h*g - W) - (h*f - W) = h*(g-f) := by
  ring
~~~

</details>

*Theorem.* If two measurements at distinct frequencies admit an exact fit,
its slope and surface work must satisfy $h=(B-A)/(g-f)$ and $W=hf-A$.
These necessary values give at most one fit. To interpret the result as a
physical surface, check the signs of the inferred constants and the emission
thresholds separately.

*Proof.* Subtract the equations as in the lemma. Divide by the nonzero frequency
difference. Solve the first original equation for the offset.

<details>
<summary>Lean 4 · photonFit</summary>

~~~lean
theorem photonFit (h W f g A B : ℝ) (hne : g ≠ f)
    (ha : A = h*f-W) (hb : B = h*g-W) :
    h = (B-A)/(g-f) ∧ W = h*f-A := by
  constructor
  · rw [eq_div_iff (sub_ne_zero.mpr hne), ha, hb, photonDifference]
  · linarith
~~~

</details>

*Example.* In scaled units the points $(4,3)$ and $(7,9)$ yield a slope of two
and work of five. The rise is six over a run of three, and $2\cdot4-3=5$.

<details>
<summary>Lean 4 · sampleSurface</summary>

~~~lean
theorem sampleSurface (h W : ℝ) (ha : 3 = h*4-W) (hb : 9 = h*7-W) :
    h = 2 ∧ W = 5 := by
  constructor <;> linarith
~~~

</details>

*Exercise.* In Compton scattering a photon gains wavelength
$L(1-\cos\theta)$ for a positive Compton length $L$. Bound the gain and show
that a reversal attains its largest value.

*Hint.* Use the complete range of the cosine.

*Solution.* Subtracting the cosine from one gives a number in the interval from zero
to two. Multiplication by $L$ preserves the order. Reversal has cosine negative one.

<details>
<summary>Lean 4 · comptonGain</summary>

~~~lean
theorem comptonGain (L θ : ℝ) (hL : 0 < L) :
    L*(1-cos θ) ∈ Set.Icc 0 (2*L) ∧ L*(1-cos π) = 2*L := by
  refine ⟨⟨mul_nonneg hL.le (sub_nonneg.mpr (cos_le_one θ)), ?_⟩, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos θ) hL.le]
  · rw [cos_pi]
    ring
~~~

</details>

<a id="ch-8"></a>

## Amplitudes before probabilities

Consider two possible paths. Real amplitudes $a,b$ with $a^2+b^2=1$ assign
probabilities $a^2,b^2$ to path measurements. When the paths recombine at a balanced
splitter without being measured, use outputs $s(a+b)$ and $s(a-b)$, where
$2s^2=1$. Signs now matter.

*Scope.* This is a real two-state model with chosen phase conventions. A general complex
state requires additional coordinates. The probability rule and splitter action are inputs.

*Lemma.* The sum of the squares of the sum and difference is twice the original sum
of squares.

*Proof.* The cross term in one expansion cancels the opposite cross term in the other.

<details>
<summary>Lean 4 · sumDifferenceSquares</summary>

~~~lean
lemma sumDifferenceSquares (a b : ℝ) :
    (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) := by ring
~~~

</details>

*Theorem.* The two output probabilities add to one for any normalized input.

*Proof.* Factor out the splitter coefficient squared and apply the sum and difference
identity. Both the resulting normalization factors equal one.

<details>
<summary>Lean 4 · splitterNorm</summary>

~~~lean
theorem splitterNorm (a b s : ℝ) (hin : a^2+b^2 = 1) (hs : 2*s^2 = 1) :
    (s*(a+b))^2 + (s*(a-b))^2 = 1 := by
  calc
    _ = s^2*((a+b)^2+(a-b)^2) := by ring
    _ = 1 := by rw [sumDifferenceSquares, hin]; linarith
~~~

</details>

*Example.* A state with path amplitudes $3/5$ and $4/5$ has left output probability
$49/50$. Squaring their sum gives $49/25$, which is halved by the splitter.

<details>
<summary>Lean 4 · biasedOutput</summary>

~~~lean
theorem biasedOutput (s : ℝ) (hs : 2*s^2 = 1) :
    (s*(3/5+4/5))^2 = 49/50 := by
  linear_combination (49/50)*hs
~~~

</details>

*Exercise.* Apply the same splitter twice. What amplitudes result?

*Hint.* Add the two intermediate outputs and then take their difference.

*Solution.* The sum removes $b$ and the difference removes $a$. A final scale factor
produces $2s^2a$ and $2s^2b$. The normalization returns the initial pair.

<details>
<summary>Lean 4 · splitterTwice</summary>

~~~lean
theorem splitterTwice (a b s : ℝ) (hs : 2*s^2 = 1) :
    s*(s*(a+b)+s*(a-b)) = a ∧ s*(s*(a+b)-s*(a-b)) = b := by
  constructor
  · linear_combination a*hs
  · linear_combination b*hs
~~~

</details>

<a id="ch-9"></a>

## Standing waves inside a box

An infinite square well confines a particle to the interval from zero to $L$.
Its walls are impenetrable.
In units with $\hbar^2/(2m)=1$ the stationary Schrödinger equation inside the box is
$-\psi''=E\psi$. At both ends the wave must vanish. Test $\psi(x)=\sin(kx)$.

*Scope.* We verify candidate modes before probability normalization. A physical mode
uses a positive integer index. The endpoint identity also covers the identically zero
function at index zero. Satisfying the wall conditions by itself does not
certify a nonzero state. The results below check the differential equation,
the wall conditions and energy scaling. They do not address completeness.

*Lemma.* The first derivative of the trial function is $k\cos(kx)$.

*Proof.* Differentiate the outer sine at its argument and multiply by the derivative
of the inner linear function. The inner derivative is $k$.

<details>
<summary>Lean 4 · modeSlope</summary>

~~~lean
lemma modeSlope (k x : ℝ) :
    HasDerivAt (fun y : ℝ => sin (k*y)) (cos (k*x)*k) x := by
  simpa using ((hasDerivAt_id' x).const_mul k).sin
~~~

</details>

*Theorem.* The trial wave satisfies the interior equation with energy $k^2$.

*Proof.* The previous lemma gives the derivative at every point. Differentiate that
cosine times its constant multiplier. Its derivative has a minus sign and acquires a
second factor of $k$. Negating the result gives the equation.

<details>
<summary>Lean 4 · modeEnergy</summary>

~~~lean
theorem modeEnergy (k x : ℝ) :
    -deriv (deriv (fun y : ℝ => sin (k*y))) x = k^2*sin (k*x) := by
  have h : deriv (fun y : ℝ => sin (k*y)) = (fun y => cos (k*y)*k) :=
    funext fun y => (modeSlope k y).deriv
  rw [h, ((((hasDerivAt_id' x).const_mul k).cos).mul_const k).deriv]
  ring
~~~

</details>

*Example.* Take $k=n\pi/L$ with positive width. The left argument is zero. At the
right wall the width cancels, leaving an integer multiple of $\pi$. Both sines vanish.

<details>
<summary>Lean 4 · boxWalls</summary>

~~~lean
theorem boxWalls (L : ℝ) (hL : 0 < L) (n : ℕ) :
    sin (n*π/L*0) = 0 ∧ sin (n*π/L*L) = 0 := by
  rw [mul_zero, sin_zero, div_mul_cancel₀ _ hL.ne', sin_nat_mul_pi]
  exact ⟨rfl, rfl⟩
~~~

</details>

*Exercise.* Double the width while keeping the mode index fixed. Find the new energy
as a fraction of the old one.

*Hint.* First compare the wave numbers.

*Solution.* The new wave number is one half as large. Squaring produces one quarter.
The statement below avoids dividing by the original energy.

<details>
<summary>Lean 4 · widerBox</summary>

~~~lean
theorem widerBox (L : ℝ) (hL : 0 < L) (n : ℕ) :
    (n*π/(2*L))^2 = (n*π/L)^2/4 := by
  field_simp
  ring
~~~

</details>

<a id="ch-10"></a>

## Hydrogen as a frequency ruler

In a hydrogen-like model the energy at a positive integer label $n$ is $-R/n^2$,
where $R$ is a positive energy scale. On a downward transition the energy of the
emitted photon is the starting energy minus the final energy.

*Scope.* We ignore fine structure and recoil. An energy difference predicts a possible
frequency subject to further selection rules. The first identity applies to any three
levels, independently of the formula.

*Lemma.* Two successive energy drops add to the direct drop.

*Proof.* The intermediate energy occurs once with each sign and cancels.

<details>
<summary>Lean 4 · energyCascade</summary>

~~~lean
lemma energyCascade (A B C : ℝ) : (A-B)+(B-C) = A-C := by ring
~~~

</details>

*Theorem.* If all three drops are expressed as photon energies with a common nonzero
Planck constant, the direct frequency equals the sum of the cascade frequencies.

*Proof.* Multiply the proposed sum by the common constant. Distribute, use the two
measured energies and telescope. The product equals the energy of the direct
transition, so the common factor cancels.

<details>
<summary>Lean 4 · frequencyCascade</summary>

~~~lean
theorem frequencyCascade (A B C h x y z : ℝ) (hh : h ≠ 0)
    (hx : h*x = A-B) (hy : h*y = B-C) (hz : h*z = A-C) : z = x+y := by
  apply mul_left_cancel₀ hh
  rw [mul_add, hx, hy, hz, energyCascade]
~~~

</details>

*Example.* In the transition from three to two the emitted fraction of $R$ is
$1/4-1/9=5/36$. The shift is positive for a positive scale.

<details>
<summary>Lean 4 · firstVisibleLine</summary>

~~~lean
theorem firstVisibleLine (R : ℝ) (hR : 0 < R) :
    -R/3^2 - (-R/2^2) = 5*R/36 ∧ 0 < 5*R/36 := by
  exact ⟨by ring, by positivity⟩
~~~

</details>

*Exercise.* Compare the photon energies from four to two and from three to two.

*Hint.* Remove the shared final energy.

*Solution.* The difference reduces to the initial level separation.
Subtracting the reciprocals of sixteen and nine in the required order yields
$(16-9)/144$ times the scale.

<details>
<summary>Lean 4 · lineSeparation</summary>

~~~lean
theorem lineSeparation (R : ℝ) :
    (-R/4^2 - (-R/2^2)) - (-R/3^2 - (-R/2^2)) = 7*R/144 := by
  ring
~~~

</details>

<a id="ch-11"></a>

## The energy gap between two coupled sites

An electron can occupy either of two equivalent sites. Its real amplitudes are $a,b$
with $a^2+b^2=1$. An isolated site costs energy $E$. Let $J>0$ measure the hopping
between sites. Use the energy rule $U=E(a^2+b^2)-2Jab$. The cross term rewards
constructive overlap of the two amplitudes.

*Scope.* This variational model keeps one orbital per site and a single electron.
We bound the energy and characterize equality at the lower endpoint. The
interval bound alone does not demonstrate attainment at both ends. Extended
crystals require additional states.

*Lemma.* The excess above $E-J$ equals $J(a-b)^2$ for any normalized state.

*Proof.* Replace the constant one in the term $J$ by the normalization. The cross term
then combines with the sum of squares into the square of a difference.

<details>
<summary>Lean 4 · couplingCost</summary>

~~~lean
lemma couplingCost (E J a b : ℝ) (h : a^2+b^2 = 1) :
    E*(a^2+b^2)-2*J*a*b - (E-J) = J*(a-b)^2 := by
  linear_combination (E-J)*h
~~~

</details>

*Theorem.* The energy belongs to the closed interval from $E-J$ to $E+J$.

*Proof.* The lemma proves the lower inequality by positivity of the square.
For the upper inequality, replace $b$ by $-b$. This preserves normalization while
reversing the cross term. The two energies sum to $2E$, giving the opposite bound.

<details>
<summary>Lean 4 · energyWindow</summary>

~~~lean
theorem energyWindow (E J a b : ℝ) (hJ : 0 < J) (h : a^2+b^2 = 1) :
    E*(a^2+b^2)-2*J*a*b ∈ Set.Icc (E-J) (E+J) := by
  have flipped : a^2+(-b)^2 = 1 := by simpa using h
  constructor
  · apply sub_nonneg.mp
    rw [couplingCost E J a b h]
    positivity
  · have alt := couplingCost E J a (-b) flipped
    rw [flipped] at alt
    rw [h]
    nlinarith [mul_nonneg hJ.le (sq_nonneg (a- -b))]
~~~

</details>

*Example.* Full localization on one site gives exactly the uncoupled energy.
One amplitude is zero so there is no cross term.

<details>
<summary>Lean 4 · localized</summary>

~~~lean
theorem localized (E J : ℝ) : E*(1^2+0^2)-2*J*1*0 = E := by ring
~~~

</details>

*Exercise.* Characterize every state that reaches the lower endpoint.

*Hint.* Determine when a product of a positive number and a square vanishes.

*Solution.* Vanishing excess is equivalent to a zero square because the coupling is
positive. The difference must vanish, so the two amplitudes coincide. Conversely, equal
amplitudes force zero excess.

<details>
<summary>Lean 4 · bonding</summary>

~~~lean
theorem bonding (E J a b : ℝ) (hJ : 0 < J) (h : a^2+b^2 = 1) :
    E*(a^2+b^2)-2*J*a*b = E-J ↔ a = b := by
  rw [← sub_eq_zero, couplingCost E J a b h, mul_eq_zero, or_iff_right hJ.ne',
    sq_eq_zero_iff, sub_eq_zero]
~~~

</details>

<a id="ch-12"></a>

## Reading a radioactive clock

For constant decay rate $k>0$ let the expected surviving population after time $t$
be $N(t)=N_0\exp(-kt)$. A half-life is a duration that halves any positive initial
population. It describes many trials, whereas one nucleus changes state at a random time.

*Scope.* One species decays without replenishment. The model treats the expected count
as a real number and takes the clock origin as arbitrary. We use nonnegative physical
durations even where identities extend to every real time.

<details>
<summary>Lean 4 · remaining</summary>

~~~lean
def remaining (N k t : ℝ) : ℝ := N * exp (-(k*t))
~~~

</details>

*Lemma.* Waiting for two successive intervals is equivalent to waiting for their sum.

*Proof.* The exponents add by distributivity. The exponential takes sums to products,
so the first survival factor can be absorbed into the initial count for the second wait.

<details>
<summary>Lean 4 · elapsed</summary>

~~~lean
lemma elapsed (N k s t : ℝ) :
    remaining N k (s+t) = remaining (remaining N k s) k t := by
  unfold remaining
  rw [mul_add, neg_add, exp_add, mul_assoc]
~~~

</details>

*Theorem.* At any starting time, waiting $\log(2)/k$ halves the expected count.
This verifies a halving duration. The statement makes no uniqueness claim.

*Proof.* Split off the added interval. Its exponent simplifies to $-\log 2$ because
the rate is nonzero. Exponentiation gives the reciprocal of two.

<details>
<summary>Lean 4 · halfLife</summary>

~~~lean
theorem halfLife (N k t : ℝ) (hk : 0 < k) :
    remaining N k (t + log 2/k) = remaining N k t / 2 := by
  rw [elapsed, remaining, mul_div_cancel₀ _ hk.ne', exp_neg, exp_log (by norm_num : (0 : ℝ) < 2),
    div_eq_mul_inv]
~~~

</details>

*Example.* Starting with an expected population of 80, two half-lives leave 20.
Apply the halving law twice and evaluate the exponential at time zero.

<details>
<summary>Lean 4 · twoPeriods</summary>

~~~lean
theorem twoPeriods (k : ℝ) (hk : 0 < k) :
    remaining 80 k (0 + log 2/k + log 2/k) = 20 := by
  rw [halfLife _ _ _ hk, halfLife _ _ _ hk, remaining]
  norm_num
~~~

</details>

*Exercise.* Recover the elapsed time from a positive initial population and its modeled
surviving count.

*Hint.* Take a logarithm after cancelling the initial population.

*Solution.* Division by the initial count gives the exponential alone. Its logarithm is
$-kt$. Negate and divide by the rate, which is positive, to isolate the time.

<details>
<summary>Lean 4 · clock</summary>

~~~lean
theorem clock (N k t : ℝ) (hN : 0 < N) (hk : 0 < k) :
    -log (remaining N k t / N) / k = t := by
  rw [remaining, mul_div_cancel_left₀ _ hN.ne', log_exp, neg_neg]
  field_simp
~~~

</details>

<a id="ch-13"></a>

## Why colliders use opposing beams

Use units in which light speed is one. A particle of mass $m$, energy $E$ and signed
momentum $p$ satisfies $E^2-p^2=m^2$. For an isolated pair, total energy and total
momentum add. The square of the energy available in their center of momentum frame is
the interval formed from those two totals.

*Scope.* The two incoming masses are equal. Compare a projectile striking an identical
stationary target with two opposed beams of equal energy per particle. The comparison
holds the projectile energy fixed, while allowing construction cost and total beam power to differ.

*Lemma.* With a stationary target the squared available energy equals $2m(m+E)$.

*Proof.* The target adds energy $m$ and zero momentum. In the expanded interval replace
the projectile's own interval by $m^2$. This leaves two mass squares and the mixed term.

<details>
<summary>Lean 4 · fixedTarget</summary>

~~~lean
lemma fixedTarget (m E p : ℝ) (shell : E^2-p^2 = m^2) :
    (E+m)^2 - p^2 = 2*m*(m+E) := by
  linear_combination shell
~~~

</details>

*Theorem.* At energy $E>m>0$ the opposed beams have strictly more squared available energy.

*Proof.* Opposite momenta cancel. Subtract the fixed target result from $4E^2$.
The difference factors into $2(E-m)(2E+m)$, a product of positive factors.

<details>
<summary>Lean 4 · collisionGain</summary>

~~~lean
theorem collisionGain (m E p : ℝ) (hm : 0 < m) (hE : m < E)
    (shell : E^2-p^2 = m^2) : (E+m)^2-p^2 < (E+E)^2-(p+ -p)^2 := by
  rw [fixedTarget m E p shell]
  have h : 0 < 2*E+m := by linarith
  nlinarith [mul_pos (sub_pos.mpr hE) h]
~~~

</details>

*Example.* Take mass three, momentum four and energy five. The mass equation holds
by the 3–4–5 triangle. The two squared energies are 48 and 100 respectively.

<details>
<summary>Lean 4 · beamComparison</summary>

~~~lean
theorem beamComparison :
    (5 : ℝ)^2-4^2 = 3^2 ∧ (5+3 : ℝ)^2-4^2 = 48 ∧ (5+5 : ℝ)^2-(4+ -4)^2 = 100 := by
  norm_num
~~~

</details>

*Exercise.* Find the minimum projectile energy allowed by the fixed target invariant
for a final state whose total rest mass is four times the incoming particle mass.

*Hint.* Require at least the square of the final rest energy.

*Solution.* The inequality is $16m^2\le 2m(m+E)$. Subtract $2m^2$ and cancel
$2m>0$ to obtain $E\ge 7m$. Reversing the algebra proves sufficiency for this inequality.
Other conservation laws may still prevent a reaction.

<details>
<summary>Lean 4 · creationThreshold</summary>

~~~lean
theorem creationThreshold (m E p : ℝ) (hm : 0 < m) (shell : E^2-p^2 = m^2) :
    (4*m)^2 ≤ (E+m)^2-p^2 ↔ 7*m ≤ E := by
  rw [fixedTarget m E p shell]
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ hm
    nlinarith
  · intro h
    nlinarith [mul_le_mul_of_nonneg_right h hm.le]
~~~

</details>

<a id="ch-14"></a>

## A redshift workshop

Define the redshift of a spectral line as the change in wavelength divided by its
emitted wavelength. In a uniform expanding model wavelengths increase in proportion to
the cosmological scale factor. Comparing successive stretches can reveal the expansion
over an interval without knowing the absolute normalization of that factor.

*Scope.* Input wavelengths and scale factors are positive. We exclude additional local
motion and gravitational shifts. We infer ratios only. A distance would require an
expansion history.

<details>
<summary>Lean 4 · shift</summary>

~~~lean
def shift (x y : ℝ) : ℝ := (y-x)/x
~~~

</details>

*Lemma.* One plus the shift is the wavelength ratio.

*Proof.* Write one over the common denominator as $x/x$. In the numerator the
original wavelength cancels, leaving the final wavelength alone.

<details>
<summary>Lean 4 · stretch</summary>

~~~lean
lemma stretch (x y : ℝ) (hx : 0 < x) : 1 + shift x y = y/x := by
  unfold shift
  field_simp
  ring
~~~

</details>

*Theorem.* Two consecutive shifts $z,w$ combine as $z+w+zw$.

*Proof.* The two wavelength ratios multiply, since the intermediate wavelength
cancels between numerator and denominator. Expand $(1+z)(1+w)$, then subtract one.

<details>
<summary>Lean 4 · combine</summary>

~~~lean
theorem combine (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) :
    shift x z = shift x y + shift y z + shift x y * shift y z := by
  have h : 1 + shift x z = (1 + shift x y) * (1 + shift y z) := by
    rw [stretch x z hx, stretch x y hx, stretch y z hy]
    field_simp
  linarith
~~~

</details>

*Example.* A line at 400 nm stretches to 500 nm and then 750 nm. The first fractional
increase is a quarter and the second is a half. Relative to 400 nm the final increase
is $350/400=7/8$.

<details>
<summary>Lean 4 · redLine</summary>

~~~lean
theorem redLine :
    shift 400 500 = 1/4 ∧ shift 500 750 = 1/2 ∧ shift 400 750 = 7/8 := by
  norm_num [shift]
~~~

</details>

*Workshop exercise.* Today the scale factor is one. A line emitted at wavelength $x$
arrives at wavelength $y$. If its redshift is three, determine the emission scale $a$.

*Hint.* Write proportionality without division as $ay=x$.

*Solution.* The definition of redshift gives $y-x=3x$, so $y=4x$. Substitution
gives $4ax=x$. The positive wavelength cancels, leaving $a=1/4$.

<details>
<summary>Lean 4 · emissionScale</summary>

~~~lean
theorem emissionScale (x y a : ℝ) (hx : 0 < x) (h : a*y = x)
    (hz : shift x y = 3) : a = 1/4 := by
  unfold shift at hz
  rw [div_eq_iff hx.ne'] at hz
  rw [show y = 4*x by linarith] at h
  apply mul_right_cancel₀ hx.ne'
  linarith

~~~

</details>
