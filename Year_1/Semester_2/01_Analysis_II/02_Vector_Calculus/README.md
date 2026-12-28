# Vector Calculus

[Semester library](../../README.md) · [Lean source](VectorCalculus.lean) · [Verification](../../Verification.md#vectorcalculus)

**12 chapters** · 44 named theorems and lemmas · 4 definitions

![Chapter 10. Follow the arrows counterclockwise in the field (−y, x). Add opposite edges first. Each pair contributes six units of circulation around this three-by-two rectangle.](figure.svg)

*Chapter 10. Follow the arrows counterclockwise in the field (−y, x). Add opposite edges first. Each pair contributes six units of circulation around this three-by-two rectangle.*

## Contents

| Chapter | Topic | Declarations | Lean |
|---:|---|---:|---|
| 1 | [Velocity is a vector](#ch-1) | 4 | [L34](VectorCalculus.lean#L34) |
| 2 | [A different clock](#ch-2) | 3 | [L80](VectorCalculus.lean#L80) |
| 3 | [Circles, curvature and arc length](#ch-3) | 5 | [L121](VectorCalculus.lean#L121) |
| 4 | [Central forces and a conserved quantity](#ch-4) | 3 | [L159](VectorCalculus.lean#L159) |
| 5 | [Work along a path](#ch-5) | 4 | [L203](VectorCalculus.lean#L203) |
| 6 | [Circulation that survives a round trip](#ch-6) | 4 | [L253](VectorCalculus.lean#L253) |
| 7 | [Time substitution in an integral](#ch-7) | 3 | [L300](VectorCalculus.lean#L300) |
| 8 | [An oriented surface patch](#ch-8) | 5 | [L348](VectorCalculus.lean#L348) |
| 9 | [Sources and rotation](#ch-9) | 6 | [L394](VectorCalculus.lean#L394) |
| 10 | [Green's formula on a rectangle](#ch-10) | 4 | [L449](VectorCalculus.lean#L449) |
| 11 | [Outward flux and divergence](#ch-11) | 4 | [L510](VectorCalculus.lean#L510) |
| 12 | [Workshop on Stokes' identity](#ch-12) | 3 | [L557](VectorCalculus.lean#L557) |

An instrument dragged around a loop measures two different quantities.
Mounted along the path, it records circulation. Turn it a quarter turn and
it records flux. A sign error can turn one answer into the other.

**Routes.** Read 1–4 for motion, 5–7 for work, and 8–12 for orientation
and balance laws. The workshop in 12 uses 5, 8 and 10. All coordinates are
real. We write a plane vector as a pair, take the dot product by multiplying
matching entries and adding, and take length to be the square root of the
dot product with itself. A derivative is a limit of difference quotients.
In Lean, HasDerivAt records existence and the value of that limit.
Integrals are oriented, so reversing endpoints negates the answer.
For integration we use the one-variable fundamental theorem, which turns
the integral of a continuous derivative into an endpoint difference.

<a id="ch-1"></a>

## 1. Velocity is a vector

*Scope.* A parametrized curve assigns a point to each time. We use smooth
curves here. A stationary point is allowed.

**Lemma.** The rate vector of $(x(t),y(t))$ consists of the two coordinate
rates. Subtract two positions and divide both entries by the same elapsed
time. Convergence in the product is exactly coordinatewise convergence.

<details>
<summary>Lean 4 · velocity</summary>

~~~lean
lemma velocity {x y : ℝ → ℝ} {t u v : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => (x s,y s)) (u,v) t := hx.prodMk hy
~~~

</details>

**Example.** The parabola $(t,t^2)$ has velocity $(1,2t)$. Apply
the identity and square derivative rules to its two coordinates.
The slope of the tangent line is $2t$, since the horizontal rate is one.

<details>
<summary>Lean 4 · parabola</summary>

~~~lean
theorem parabola (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s,s^2)) (1,2*t) t := by
  apply velocity (hasDerivAt_id' t)
  simpa using hasDerivAt_pow 2 t
~~~

</details>

**Exercise.** Show that the tangent to this parabola at time $a$ lies
below the entire graph, and identify the intersection. *Hint.* Compute
height minus tangent height. **Solution.** Subtract $a^2+2a(t-a)$ from
$t^2$. The result is $(t-a)^2$, nonnegative and zero only at $a$.

<details>
<summary>Lean 4 · tangentBelow, tangentContact</summary>

~~~lean
theorem tangentBelow (a t : ℝ) :
    a^2+2*a*(t-a) ≤ t^2 := by nlinarith [sq_nonneg (t-a)]

theorem tangentContact (a t : ℝ) :
    a^2+2*a*(t-a) = t^2 ↔ t = a := by
  constructor
  · intro h
    have : (t-a)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  · intro h
    rw [h]
    ring
~~~

</details>

<a id="ch-2"></a>

## 2. A different clock

*Scope.* The new time variable passes through a differentiable clock
function. Its derivative may vanish or change sign.

**Chain rule.** If the old velocity is $v$ at the corresponding instant
and the clock rate is $k$, the new velocity is $kv$. The position
increment is the old velocity times the clock increment to first order.
The clock increment is itself $k$ times the time increment to first
order. The vector chain rule combines these estimates.

<details>
<summary>Lean 4 · changeClock</summary>

~~~lean
theorem changeClock {r : ℝ → ℝ × ℝ} {f : ℝ → ℝ} {v : ℝ × ℝ} {k t : ℝ}
    (hr : HasDerivAt r v (f t)) (hf : HasDerivAt f k t) :
    HasDerivAt (r ∘ f) (k • v) t := hr.scomp t hf
~~~

</details>

**Example.** Choose $f(t)=t^2$. At zero the clock stalls. Even if the
old curve is moving there, the derivative of the composite is zero.

<details>
<summary>Lean 4 · stall</summary>

~~~lean
theorem stall {r : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hr : HasDerivAt r v 0) :
    HasDerivAt (fun t : ℝ => r (t^2)) (0 : ℝ × ℝ) 0 := by
  have h : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0:ℝ)
  have h' : HasDerivAt r v ((0:ℝ)^2) := by simpa using hr
  simpa [Function.comp_def] using changeClock (f := fun s : ℝ => s^2) h' h
~~~

</details>

**Exercise.** Compare the speeds under opposite clocks. *Hint.* Speed
is a length, so square it before comparing. **Solution.** Each velocity
entry acquires a factor of $k$, so squared speed acquires $k^2$.
Taking the nonnegative root multiplies speed by $|k|$.

<details>
<summary>Lean 4 · speedScale</summary>

~~~lean
theorem speedScale (k u v : ℝ) :
    Real.sqrt ((k*u)^2+(k*v)^2) = |k| * Real.sqrt (u^2+v^2) := by
  rw [show (k*u)^2+(k*v)^2 = k^2*(u^2+v^2) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs]
~~~

</details>

<a id="ch-3"></a>

## 3. Circles, curvature and arc length

*Scope.* On a curve of unit speed, curvature is the length of the rate
of change of its unit tangent. The next calculation uses radians.

**Example.** The circle $(\cos t,\sin t)$ has tangent
$(-\sin t,\cos t)$ and acceleration $(-\cos t,-\sin t)$. Differentiate
each component twice. Both vectors have squared length one by the
trigonometric identity. Thus the parameter already measures length
and the curvature is one.

<details>
<summary>Lean 4 · circleVelocity, circleAcceleration, unitTangent, unitCurvature</summary>

~~~lean
theorem circleVelocity (t : ℝ) :
    HasDerivAt (fun s => (Real.cos s,Real.sin s)) (-Real.sin t,Real.cos t) t :=
  velocity (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)

theorem circleAcceleration (t : ℝ) :
    HasDerivAt (fun s => (-Real.sin s,Real.cos s)) (-Real.cos t,-Real.sin t) t :=
  velocity (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)

lemma unitTangent (t : ℝ) : Real.sqrt ((-Real.sin t)^2+Real.cos t^2) = 1 := by
  rw [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

theorem unitCurvature (t : ℝ) :
    Real.sqrt ((-Real.cos t)^2+(-Real.sin t)^2) = 1 := by
  rw [neg_sq, neg_sq, add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]
~~~

</details>

**Exercise.** Integrate the speed from zero to $\pi/2$.
*Hint.* Simplify the integrand first. **Solution.** The integrand is
one, so the length is the interval width $\pi/2$.

<details>
<summary>Lean 4 · quarterLength</summary>

~~~lean
theorem quarterLength :
    (∫ t in (0:ℝ)..Real.pi/2, Real.sqrt ((-Real.sin t)^2+Real.cos t^2)) = Real.pi/2 := by
  simp [integral_const, smul_eq_mul]
~~~

</details>

<a id="ch-4"></a>

## 4. Central forces and a conserved quantity

*Scope.* A plane trajectory has unit mass. Position is $(x,y)$,
velocity $(u,v)$ and acceleration $(p,q)$. The scalar $xv-yu$ measures
oriented angular momentum about the origin.

**Theorem.** The rate of angular momentum equals the torque $xq-yp$.
Differentiate both products. The two terms involving the product
of the velocity components cancel, leaving only the acceleration terms.

<details>
<summary>Lean 4 · torque</summary>

~~~lean
theorem torque {x y u v : ℝ → ℝ} {p q t : ℝ}
    (hx : HasDerivAt x (u t) t) (hy : HasDerivAt y (v t) t)
    (hu : HasDerivAt u p t) (hv : HasDerivAt v q t) :
    HasDerivAt (fun s => x s*v s-y s*u s) (x t*q-y t*p) t := by
  have h := (hx.fun_mul hv).fun_sub (hy.fun_mul hu)
  convert h using 1
  ring
~~~

</details>

**Example.** For a central acceleration $k(x,y)$ the torque is zero
because $xky=ykx$. The scalar $k$ can depend on position or time.

<details>
<summary>Lean 4 · central</summary>

~~~lean
lemma central (x y k : ℝ) : x*(k*y)-y*(k*x) = 0 := by ring
~~~

</details>

**Exercise.** Prove equality of angular momentum at times $a$ and $b$
when the torque vanishes throughout. *Hint.* Integrate its rate.
**Solution.** Write $L$ for the angular momentum. Its rate is the
constant zero, which is continuous and integrable. For angular momentum
take $L(t)=x(t)v(t)-y(t)u(t)$ with the position and velocity derivatives
specified in the torque theorem. Substitute the central acceleration there
at each time. The central torque lemma eliminates the entire right side. The fundamental
theorem makes $L(b)-L(a)$ equal to zero.

<details>
<summary>Lean 4 · conserved</summary>

~~~lean
theorem conserved {L : ℝ → ℝ} (a b : ℝ)
    (h : ∀ t ∈ uIcc a b, HasDerivAt L 0 t) : L b = L a := by
  have k := integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) h
    (continuous_const.intervalIntegrable a b)
  exact sub_eq_zero.mp (by simpa using k.symm)
~~~

</details>

<a id="ch-5"></a>

## 5. Work along a path

*Scope.* A field assigns a vector $(P,Q)$ to a point. Pulling it back
along a moving point gives two time functions. Instantaneous power is
$Pu+Qv$ where $u,v$ are velocity components. Work is its time integral.

**Work law.** If a potential evaluated on the path has power as its
continuous derivative, the work equals the final potential minus the
initial potential. Integrate the derivative. Continuity on the line
supplies the interval integrability required by the fundamental theorem.

<details>
<summary>Lean 4 · work, potentialWork</summary>

~~~lean
def work (a b : ℝ) (P Q u v : ℝ → ℝ) : ℝ := ∫ t in a..b, P t*u t+Q t*v t

theorem potentialWork (a b : ℝ) (P Q u v U : ℝ → ℝ)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt U (P t*u t+Q t*v t) t)
    (hc : Continuous (fun t => P t*u t+Q t*v t)) :
    work a b P Q u v = U b-U a :=
  integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)
~~~

</details>

**Example.** The field $(y,x)$ has potential $xy$. For a track with differentiable coordinates and continuous velocities
on the whole real line, apply the product rule. Its first term is $uy$, equal to $yu$,
and the second is $xv$, giving precisely the required power.

<details>
<summary>Lean 4 · productPotential</summary>

~~~lean
theorem productPotential {x y u v : ℝ → ℝ} (a b : ℝ)
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hu : Continuous u) (hv : Continuous v) :
    work a b y x u v = x b*y b-x a*y a := by
  apply potentialWork a b y x u v (fun t => x t*y t)
  · intro t _
    simpa only [mul_comm (u t)] using (hx t).fun_mul (hy t)
  · exact ((continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt).mul hu).add
      ((continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt).mul hv)
~~~

</details>

**Exercise.** Show that every closed track of this regularity gives
zero work. *Hint.* Replace the two terminal values separately.
**Solution.** Closure makes the terminal product identical to the initial
product. Their difference vanishes even for a self-intersecting track.

<details>
<summary>Lean 4 · closedProduct</summary>

~~~lean
theorem closedProduct {x y u v : ℝ → ℝ} (a b : ℝ)
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hu : Continuous u) (hv : Continuous v) (ex : x b=x a) (ey : y b=y a) :
    work a b y x u v = 0 := by
  rw [productPotential a b hx hy hu hv, ex, ey, sub_self]
~~~

</details>

<a id="ch-6"></a>

## 6. Circulation that survives a round trip

*Scope.* The rotating field $(-y,x)$ acts on the unit circle. We orient
the path by increasing angle.

**Lemma.** Both the field and the velocity on the circle equal
$(-\sin t,\cos t)$. Their dot product is one. Integrating from zero
to one full turn gives $2\pi$.

<details>
<summary>Lean 4 · turningPower, circulation</summary>

~~~lean
lemma turningPower (t : ℝ) :
    (-Real.sin t)*(-Real.sin t)+Real.cos t*Real.cos t = 1 := by
  simpa [sq] using Real.sin_sq_add_cos_sq t

theorem circulation :
    work 0 (2*Real.pi) (fun t => -Real.sin t) Real.cos
      (fun t => -Real.sin t) Real.cos = 2*Real.pi := by
  unfold work
  simp only [turningPower, integral_const, smul_eq_mul, sub_zero, mul_one]
~~~

</details>

**Example.** A potential on this closed track would have equal
endpoint values. That would give zero work by Chapter 5, contradicting
the positive value $2\pi$. Even a scalar function of time with unit
derivative everywhere on the real line cannot return to the same value over this interval.

<details>
<summary>Lean 4 · obstruction</summary>

~~~lean
theorem obstruction (U : ℝ → ℝ) (h : ∀ t, HasDerivAt U 1 t) :
    U (2*Real.pi) ≠ U 0 := by
  have k := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*Real.pi)
    (f' := fun _ => (1:ℝ)) (fun t _ => h t) (continuous_const.intervalIntegrable _ _)
  simp only [integral_const, smul_eq_mul, sub_zero, mul_one] at k
  intro he
  linarith [Real.pi_pos]
~~~

</details>

**Exercise.** Exchange the integration endpoints for an arbitrary
power trace. *Hint.* Use oriented intervals. **Solution.** The two
oriented integrals have opposite signs, so their sum is zero.

<details>
<summary>Lean 4 · reverseWork</summary>

~~~lean
theorem reverseWork (a b : ℝ) (P Q u v : ℝ → ℝ) :
    work b a P Q u v = -work a b P Q u v := by
  unfold work
  rw [integral_symm]
~~~

</details>

<a id="ch-7"></a>

## 7. Time substitution in an integral

*Scope.* A scalar density $g$ is continuous. A clock $f$ has continuous
rate $v$ on the unoriented interval between $a$ and $b$. Signed work
counts a segment traversed twice with opposite signs as zero.

**Substitution law.** Integrate $g(f(t))v(t)$ to obtain the integral
of $g$ from $f(a)$ to $f(b)$. Indeed, integrate $g$ from zero to the
current clock reading to form a primitive. The chain rule gives the
stated integrand as the rate of the primitive. The endpoint rule
then gives the claim. Mathlib's substitution theorem implements this
argument without a monotonicity assumption.

<details>
<summary>Lean 4 · clockIntegral</summary>

~~~lean
theorem clockIntegral {f v g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (v t) t)
    (hv : ContinuousOn v (uIcc a b)) (hg : Continuous g) :
    (∫ t in a..b, g (f t)*v t) = ∫ s in f a..f b, g s :=
  integral_comp_mul_deriv hf hv hg
~~~

</details>

**Example.** The clock $t^2$ runs backward from time $-1$ to zero
and forward from zero to one. Both endpoint readings are one, so
the signed integral is zero for any continuous density.

<details>
<summary>Lean 4 · returningClock</summary>

~~~lean
theorem returningClock (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ t in (-1:ℝ)..1, g (t^2)*(2*t)) = 0 := by
  have hd : ∀ t ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    intro t _
    simpa using hasDerivAt_pow 2 t
  rw [clockIntegral (f := fun t : ℝ => t^2) (v := fun t => 2*t) hd
    (continuous_const.mul continuous_id).continuousOn hg]
  norm_num
~~~

</details>

**Exercise.** For unit density count both legs positively.
*Hint.* Use $-2t$ on the negative leg. **Solution.** Each leg
contributes one by integrating the linear function. The distance
is two even though the signed displacement vanished.

<details>
<summary>Lean 4 · twoLegs</summary>

~~~lean
theorem twoLegs :
    (∫ t in (-1:ℝ)..0, (-2:ℝ)*t) + (∫ t in (0:ℝ)..1, (2:ℝ)*t) = 2 := by
  rw [integral_const_mul, integral_const_mul, integral_id, integral_id]
  norm_num
~~~

</details>

<a id="ch-8"></a>

## 8. An oriented surface patch

*Scope.* The patch lies on the plane $z=pu+qv$ above a parameter
rectangle. An oriented area vector is the cross product of the first
and second tangent vectors, in that order.

**Lemma.** The dot product of $A$ with $B$ crossed with $C$ changes
sign if $B$ and $C$ are exchanged. Expand the three minors in the
determinant. Each minor switches sign. This also shows why a signed
flux depends on the order of the parameters.

<details>
<summary>Lean 4 · triple, reverseNormal</summary>

~~~lean
def triple (x y z a b c d e f : ℝ) := x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)

theorem reverseNormal (x y z a b c d e f : ℝ) :
    triple x y z d e f a b c = -triple x y z a b c d e f := by
  unfold triple
  ring
~~~

</details>

**Example.** The parameter tangents are $(1,0,p)$ and $(0,1,q)$.
The upward area vector is $(-p,-q,1)$. A uniform field $(x,y,z)$
therefore contributes $z-px-qy$ per unit parameter area. In
particular, a field parallel to the first tangent contributes zero.

<details>
<summary>Lean 4 · planeFlux, grazing</summary>

~~~lean
lemma planeFlux (x y z p q : ℝ) :
    triple x y z 1 0 p 0 1 q = z-p*x-q*y := by unfold triple; ring

theorem grazing (p q : ℝ) : triple 1 0 p 1 0 p 0 1 q = 0 := by
  rw [planeFlux]
  ring
~~~

</details>

**Exercise.** Compute the upward flux of a vertical unit field
through this patch over a base of width $a$ and height $b$.
*Hint.* The stretching and the inclination are both accounted for
by the cross product. **Solution.** Its vertical component is one.
Two integrations of a constant give $ab$, independent of slope.

<details>
<summary>Lean 4 · verticalFlux</summary>

~~~lean
theorem verticalFlux (a b p q : ℝ) :
    (∫ _u in (0:ℝ)..a, ∫ _v in (0:ℝ)..b, triple 0 0 1 1 0 p 0 1 q) = a*b := by
  simp [planeFlux, integral_const, smul_eq_mul]
~~~

</details>

<a id="ch-9"></a>

## 9. Sources and rotation

*Scope.* For a plane field $(P,Q)$ define divergence as $P_x+Q_y$
and scalar curl as $Q_x-P_y$. Here we evaluate these derivatives
for a rotation combined with a uniform expansion.

**Model.** Take $P=ax-by$ and $Q=bx+ay$. Freezing one coordinate
leaves an affine map in the other. Its derivative is its slope.
The two diagonal slopes are $a$, and the off-diagonal slopes are
$b$ and $-b$ in the order $Q_x,P_y$.

<details>
<summary>Lean 4 · first, second, slopes</summary>

~~~lean
def first (a b x y : ℝ) := a*x-b*y
def second (a b x y : ℝ) := b*x+a*y

lemma slopes (a b x y : ℝ) :
    deriv (fun u => first a b u y) x = a ∧
    deriv (fun v => second a b x v) y = a ∧
    deriv (fun u => second a b u y) x = b ∧
    deriv (fun v => first a b x v) y = -b := by
  unfold first second
  refine ⟨?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
~~~

</details>

**Theorem.** The divergence is $2a$ and the curl is $2b$. Add the
diagonal entries and subtract the off-diagonal ones. Pure rotation
has zero divergence even though its velocity can be large.

<details>
<summary>Lean 4 · divergence, curl</summary>

~~~lean
theorem divergence (a b x y : ℝ) :
    deriv (fun u => first a b u y) x + deriv (fun v => second a b x v) y = 2*a := by
  obtain ⟨h,k,_⟩ := slopes a b x y
  rw [h,k]
  ring

theorem curl (a b x y : ℝ) :
    deriv (fun u => second a b u y) x - deriv (fun v => first a b x v) y = 2*b := by
  obtain ⟨_,_,h,k⟩ := slopes a b x y
  rw [h,k]
  ring
~~~

</details>

**Exercise.** Recover $a,b$ from measured divergence six and curl
minus four. *Hint.* These measurements are independent.
**Solution.** Solving $2a=6$ and $2b=-4$ gives $3,-2$.

<details>
<summary>Lean 4 · recoverField</summary>

~~~lean
theorem recoverField (a b : ℝ) (hd : 2*a=6) (hc : 2*b= -4) :
    a=3 ∧ b= -2 := by constructor <;> linarith
~~~

</details>

<a id="ch-10"></a>

## 10. Green's formula on a rectangle

*Scope.* Integrate along two pairs of opposite sides. The double
integrals retain their natural slicing orders. This avoids exchanging
integrals and needs only one-dimensional regularity on each slice.

**Slice lemma.** Fix the transverse coordinate $s$. Integrating the
longitudinal derivative $D(s,t)$ from $a$ to $b$ gives the difference
of the two face values of $F$. This equality holds for every $s$.
Integration in $s$ therefore gives the same result on both sides.
We assume continuous partials along each line. The formal equality
uses total integrals, so to interpret either outer integral as a
finite measurement its integrand must also be integrable.

<details>
<summary>Lean 4 · slices</summary>

~~~lean
lemma slices (a b c d : ℝ) (F D : ℝ → ℝ → ℝ)
    (hd : ∀ s t, HasDerivAt (F s) (D s t) t)
    (hc : ∀ s, Continuous (D s)) :
    (∫ s in c..d, ∫ t in a..b, D s t) = ∫ s in c..d, F s b-F s a := by
  apply integral_congr
  intro s _
  exact integral_eq_sub_of_hasDerivAt (fun t _ => hd s t) ((hc s).intervalIntegrable a b)
~~~

</details>

**Theorem.** Traverse the bottom, right, top and left edges in that
order for $a<b$ and $c<d$. The vertical contribution is right minus
left. The horizontal contribution is bottom minus top. Applying the
slice lemma to each pair gives the integral of $Q_x$ along horizontal
lines of fixed $y$, minus the integral of $P_y$ at fixed $x$.
The arguments of $Q$ below are written in the order $(y,x)$ so its
second slot is always the variable differentiated.

<details>
<summary>Lean 4 · greenRectangle</summary>

~~~lean
theorem greenRectangle (a b c d : ℝ) (P Q Py Qx : ℝ → ℝ → ℝ)
    (hp : ∀ x y, HasDerivAt (P x) (Py x y) y) (cp : ∀ x, Continuous (Py x))
    (hq : ∀ y x, HasDerivAt (Q y) (Qx y x) x) (cq : ∀ y, Continuous (Qx y)) :
    (∫ y in c..d, Q y b-Q y a) - (∫ x in a..b, P x d-P x c) =
    (∫ y in c..d, ∫ x in a..b, Qx y x) - (∫ x in a..b, ∫ y in c..d, Py x y) := by
  rw [slices a b c d Q Qx hq cq, slices c d a b P Py hp cp]
~~~

</details>

**Example.** In a rotating field $(-y,x)$ each pair of sides contributes
the rectangle area. Substituting the edge values makes both integrands
constant. The circulation is twice that area.

<details>
<summary>Lean 4 · spinEdges</summary>

~~~lean
theorem spinEdges (a b c d : ℝ) :
    (∫ _y in c..d, b-a) - (∫ _x in a..b, -d-(-c)) = 2*(b-a)*(d-c) := by
  rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul]
  ring
~~~

</details>

**Exercise.** Translate both intervals by arbitrary amounts $h,k$.
Does the circulation change? *Hint.* Only edge lengths enter.
**Solution.** Both offsets disappear from their respective differences.

<details>
<summary>Lean 4 · translated</summary>

~~~lean
theorem translated (a b c d h k : ℝ) :
    2*((b+h)-(a+h))*((d+k)-(c+k)) = 2*(b-a)*(d-c) := by ring
~~~

</details>

<a id="ch-11"></a>

## 11. Outward flux and divergence

*Scope.* For a rectangle, sum the outward contributions from opposite
faces. For a box we evaluate the three pairs explicitly for a diagonal
linear field.

**Theorem.** Opposite fluxes add as right minus left plus top minus
bottom. The slice rule in each coordinate replaces each difference by
the integral of the corresponding partial derivative. For the horizontal
component the argument order is $(y,x)$, and for the vertical component
it is $(x,y)$. As in Chapter 10, use finite outer integrals for a
physical reading.

<details>
<summary>Lean 4 · fluxBalance</summary>

~~~lean
theorem fluxBalance (a b c d : ℝ) (P Q Px Qy : ℝ → ℝ → ℝ)
    (hp : ∀ y x, HasDerivAt (P y) (Px y x) x) (cp : ∀ y, Continuous (Px y))
    (hq : ∀ x y, HasDerivAt (Q x) (Qy x y) y) (cq : ∀ x, Continuous (Qy x)) :
    (∫ y in c..d, P y b-P y a) + (∫ x in a..b, Q x d-Q x c) =
    (∫ y in c..d, ∫ x in a..b, Px y x) + (∫ x in a..b, ∫ y in c..d, Qy x y) := by
  rw [slices a b c d P Px hp cp, slices c d a b Q Qy hq cq]
~~~

</details>

**Example.** A box runs from zero to $(a,b,c)$. For the field
$(px,qy,rz)$ the three lower faces contribute zero. The upper
faces have fluxes $pabc,qabc,rabc$. Their sum equals the volume
integral of the constant divergence $p+q+r$ by three integrations.

<details>
<summary>Lean 4 · boxFlux</summary>

~~~lean
theorem boxFlux (a b c p q r : ℝ) :
    p*a*(b*c)+q*b*(a*c)+r*c*(a*b) =
      ∫ _x in (0:ℝ)..a, ∫ _y in (0:ℝ)..b, ∫ _z in (0:ℝ)..c, p+q+r := by
  simp only [integral_const, smul_eq_mul, sub_zero]
  ring
~~~

</details>

**Exercise.** Set $r=-(p+q)$. Does zero net flux force every
individual face flux to vanish? *Hint.* Use a unit cube with
$p=1$ and $q=0$. **Solution.** The total cancels for any dimensions.
The example has positive flux one through the right face.

<details>
<summary>Lean 4 · cancellation, liveFace</summary>

~~~lean
theorem cancellation (a b c p q : ℝ) :
    p*a*(b*c)+q*b*(a*c)+(-(p+q))*c*(a*b) = 0 := by ring

theorem liveFace : (1:ℝ)*1*(1*1) ≠ 0 := by norm_num
~~~

</details>

<a id="ch-12"></a>

## 12. Workshop on Stokes' identity

*Scope.* We prove the circulation and curl-flux equality for a specific
family of tilted rectangles and a rotational field. No assertion for
arbitrary manifolds is needed.

**Setup.** Parameterize by $(u,v,pu+qv)$. The field $(-y,x,0)$
has curl $(0,0,2)$. Here the curl of $(P,Q,R)$ is
$(R_y-Q_z,P_z-R_x,Q_x-P_y)$. Compute the last component, using Chapter 9 with $a=0,b=1$ and zero
vertical terms. Dotting the field with the parameter tangents gives
$-v$ and $u$. The third entry contributes zero even on a steep tilt.

<details>
<summary>Lean 4 · pulledBack</summary>

~~~lean
lemma pulledBack (u v p q : ℝ) :
    (-v*1+u*0+0*p, -v*0+u*1+0*q) = (-v,u) := by simp
~~~

</details>

**Theorem.** The oriented circulation found from these components
equals the surface integral of curl. Chapter 10 gives twice the
parameter area on the boundary. The upward area vector has last
entry one, so the flux integrand is two. Integrating twice gives
the same value.

<details>
<summary>Lean 4 · tiltedStokes</summary>

~~~lean
theorem tiltedStokes (a b c d p q : ℝ) :
    (∫ _y in c..d, b-a) - (∫ _x in a..b, -d-(-c)) =
    (∫ _u in a..b, ∫ _v in c..d, triple 0 0 2 1 0 p 0 1 q) := by
  rw [spinEdges]
  simp only [planeFlux, mul_zero, sub_zero, integral_const, smul_eq_mul]
  ring
~~~

</details>

**Exercise.** An observer exchanges the two parameter tangents.
Which boundary integral still agrees with the new flux?
*Hint.* A cross product reverses sign. **Solution.** Reverse the
boundary orientation too. The resulting negative circulation is the
integral with the exchanged normal, since each side is now minus
twice the parameter area.

<details>
<summary>Lean 4 · reversedStokes</summary>

~~~lean
theorem reversedStokes (a b c d p q : ℝ) :
    -((∫ _y in c..d, b-a) - (∫ _x in a..b, -d-(-c))) =
    (∫ _u in a..b, ∫ _v in c..d, triple 0 0 2 0 1 q 1 0 p) := by
  rw [spinEdges]
  simp only [triple, integral_const, smul_eq_mul]
  ring

~~~

</details>
