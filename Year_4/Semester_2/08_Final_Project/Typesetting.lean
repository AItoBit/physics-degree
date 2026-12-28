import Std

/-!
**LaTeX for Physics**

Compose reproducible mathematical documents from text, figures and equations.

**Starting point.** LaTeX reads a plain-text source and typesets a document. Commands begin with a backslash. Braces delimit arguments and groups. Lengths and page budgets need a common unit.

**Route.** Structure and mathematical notation. Then explore figures, cross-references and publication.
-/

namespace YearFour.Typesetting

/-!
# 01 · Typesetting a measurement in LaTeX

A pair of plots must share a line. They should remain aligned when a
thesis is printed with wider margins. Hard-coded widths often break at
this stage. We will design a figure from its available width, then check
the arithmetic independently of the typesetting program.

## A minimal report

A LaTeX source file contains a **preamble** describing the document and
a **body** containing the text. An environment begins with `\begin`
and ends with `\end`. A figure environment creates a **float**, a unit
that LaTeX can move to a suitable location. The letters `htbp` permit
placement here, at a page top, at a page bottom or on a float page.

Save the following complete document as `flight.tex`. Run
`pdflatex flight.tex` twice in its directory. The first run records
the numbers associated with labels. The second resolves references.
Repeat if the log says that labels have changed.

```latex
\documentclass{article}
\newlength{\panelwidth}
\begin{document}
\section{Transit time}
For run 17 the corrected time is
\begin{equation}
  t = t_{\mathrm{stop}} - t_{\mathrm{start}}
    = 12.39\,\mathrm{ms}. \label{eq:transit}
\end{equation}
Figure~\ref{fig:signals} shows the two inputs to
equation~(\ref{eq:transit}).

\begin{figure}[htbp]
  \centering
  \setlength{\panelwidth}{\dimexpr(\linewidth-12pt)/2\relax}
  \makebox[\panelwidth]{Start pulse}%
  \hspace{12pt}%
  \makebox[\panelwidth]{Stop pulse}
  \caption{Trigger labels for run 17, in acquisition order.}
  \label{fig:signals}
\end{figure}
\end{document}
```

The subscript groups keep the words together. The command `\mathrm`
sets the unit upright, and `\,` inserts a thin space between the number
and the unit. The unbreakable space `~` keeps each descriptive word with
its reference. Put the figure label after the caption so it records the
figure counter. A percent sign suppresses the end of a source line,
preventing an extra interword space between the two boxes and the gap.

## Budgeting the line

Let `w` be the available line width and `g` the horizontal gap. Both use
the same integer unit. For example, one may count whole typographic
points in a design sketch or scaled points for a finer calculation.
Each panel is an unframed box with no extra padding. The width of the
contents must also be checked. A long label can protrude from its box.

**Definition.** Reserve the gap first, then divide the remaining width
equally between two panels. Round down to the chosen unit. The gap must
fit the line before this construction can be used.
-/

def panel (w g : Nat) : Nat := (w - g) / 2

def occupied (p g : Nat) : Nat := 2 * p + g

/-!
**Theorem.** The two panels and their gap fit. At most one unit remains.

**Proof.** With `g ≤ w`, write `w - g = 2p + r` by division by two.
The remainder is zero or one. Restoring the gap gives
`w = (2p + g) + r`, which gives both bounds.
-/

theorem fit (w g : Nat) (h : g ≤ w) :
    occupied (panel w g) g ≤ w ∧ w ≤ occupied (panel w g) g + 1 := by
  unfold occupied panel
  omega

/-!
**Lemma.** No equal-width design with the same gap can use wider panels.

**Proof.** If the candidate width is `p`, feasibility means
`2p + g ≤ w`. Subtract the gap and divide by two. Since `p` is integral,
it is at most the integer quotient defining the panel width.
-/

theorem optimal (w g p : Nat) (h : occupied p g ≤ w) :
    p ≤ panel w g := by
  unfold occupied at h
  unfold panel
  omega

/-!
**Example.** With a 345 point line and a 12 point gap, the available
333 points yield two whole-point widths of 166 with one point left.
At half-point precision, each panel gets 333 half-points and the row
fills exactly. A point is 65536 scaled points, so the half-point result
is also exactly representable in TeX.
-/

theorem precision :
    panel 345 12 = 166 ∧ occupied 166 12 = 344 ∧
    panel 690 24 = 333 ∧ occupied 333 24 = 690 := by decide

/-!
## Exercise 1. Add frames without overflowing

The new page offers 360 points. Keep a gap of 12 points. Each panel
will have a 2 point inner separation and a 1 point rule on each side.
Find the largest whole-point content width. Check that adding one point
to each content box is impossible.

**Hint.** The horizontal cost of a frame is paid twice per panel.

**Solution.** Each outer width may be at most `(360 - 12) / 2 = 174`.
The frame consumes `2 × (2 + 1) = 6` points, leaving 168 for content.
Two such boxes use exactly 360 points. At 169 points each they use 362.
Increasing the content width only increases the total.
-/

def framed (content pad rule : Nat) : Nat := content + 2 * (pad + rule)

theorem framedBudget (p : Nat) :
    occupied (framed p 2 1) 12 ≤ 360 ↔ p ≤ 168 := by
  unfold occupied framed
  omega

theorem nextWidth : occupied (framed 169 2 1) 12 = 362 := by decide

/-!
## Exercise 2. Reserve room for a caption

A page has 180 points left. A 132 point image needs 12 points of
separation, and the caption uses 14 points per line. How many full caption
lines fit? What is the minimum extra space needed for three lines?

**Hint.** Subtract the image and separation before dividing by the line
height.

**Solution.** The caption has 36 points available. Two lines use 28 and
leave 8 points. Three lines use 42, bringing the total to 186 points.
The shortfall is 6 points. The second equivalence below shows that every
smaller increase fails.
-/

def floatHeight (lines : Nat) : Nat := 132 + 12 + 14 * lines

theorem captionLimit (lines : Nat) :
    floatHeight lines ≤ 180 ↔ lines ≤ 2 := by
  unfold floatHeight
  omega

theorem extraSpace (extra : Nat) :
    floatHeight 3 ≤ 180 + extra ↔ 6 ≤ extra := by
  unfold floatHeight
  omega

/-!
## Workshop

For the framed design, place the following group in the document body
on a line with at least 360 points of space. The braces keep the frame
settings local. To try it with the minimal report, set the text width
with `\setlength{\textwidth}{360pt}` in the preamble.

```latex
{\setlength{\fboxsep}{2pt}\setlength{\fboxrule}{1pt}%
\noindent\fbox{\makebox[168pt]{Start}}%
\hspace{12pt}%
\fbox{\makebox[168pt]{Stop}}\par}
```

## Scope

Lean checks integer width and height budgets. TeX dimension expressions
can round to the nearest scaled point, while the model rounds down.
The sample uses an exact halving at the stated width. Actual placement
also depends on font metrics, paragraph breaking, float queues and page
settings. Inspect the final pages and the log for unresolved references
and overfull boxes.
-/

end YearFour.Typesetting

namespace YearFour.Typesetting.Course

/-!
# 02 · Build a document from its logical outline

A thesis draft contains a heading in large bold type. It looks like a
section, yet the contents page omits it. A heading has jobs beyond its
appearance. It starts a unit of the argument, advances a counter and
provides a target for references.

## A complete report

Save each complete example in this course as a separate plain-text
`.tex` file. Compile the example below twice, for instance with
`pdflatex outline.tex`. During a first pass the program writes section
information to auxiliary files. A later pass can read those records
when it builds the contents page.

```latex
\documentclass{article}
\begin{document}
\tableofcontents
\section{Instrument}
\subsection{Clock}
The counter resolves one microsecond.
\subsection{Trigger}
A rising edge starts the counter.
\section[Timing]{Timing of the second detector}
\subsection{Delay}
The second trigger arrives later.
\section*{Acknowledgements}
The workshop provided the mount.
\end{document}
```

The optional short title appears in the contents. A starred section
has no automatic number or contents entry in this example.

## A counter model

Represent the current section and subsection by a pair. Starting a
numbered section increments the first counter and clears the second.
Starting a subsection increments only the second.

**Theorem.** Inserting a subsection before a new numbered section
cannot change the counters just after that new section.

**Proof.** The added subsection preserves the section number. The
following section increments that unchanged number and discards the
old subsection count. Both paths end at the same pair.
-/

def sectionStep (s : Nat × Nat) : Nat × Nat := (s.1 + 1, 0)
def subStep (s : Nat × Nat) : Nat × Nat := (s.1, s.2 + 1)

theorem sectionReset (s : Nat × Nat) :
    sectionStep (subStep s) = sectionStep s := by rfl

/-!
## Worked example

Starting at `(0,0)`, the instrument section gives `(1,0)`, the clock
and trigger give `(1,1)` and `(1,2)`, and the timing section gives
`(2,0)`. Delay is therefore numbered 2.1.

## Exercise 3 · Insert a calibration section

Insert a numbered section containing two subsections between Instrument
and Timing. What is the new number of Delay?

**Hint.** Begin at the end of Trigger and apply the reset twice.

**Solution.** Calibration starts at 2.0 in the counter model. Its
subsections finish at 2.2. Timing resets to 3.0 and Delay becomes 3.1.
Use a label for the heading instead of typing the number in prose.
-/

theorem insertedSection :
    subStep (sectionStep (subStep (subStep (sectionStep (1,2))))) = (3,1) := by
  decide

/-!
## Scope

The pair describes the numbered commands of the example. The class,
counter definitions and contents depth can change actual output. An
unresolved reference still requires checking the compilation log.

# 03 · Break a derivation at its mathematical joints

A long line of algebra obscures the step where the mean cancels.
One numbered equation with aligned intermediate steps gives a reader a
single reference and a visible route through the calculation.

## A two-reading variance

For readings `x` and `y` define `m = (x+y)/2` and define the population
variance by averaging the two squared deviations. The package amsmath
provides the aligned environment. The ampersand marks the alignment
column before each equality. The outer equation owns the number.

```latex
\documentclass{article}
\usepackage{amsmath}
\begin{document}
For $m=(x+y)/2$, the variance is
\begin{equation}\label{eq:spread}
\begin{aligned}
  v &= \tfrac12\bigl((x-m)^2+(y-m)^2\bigr)\\
    &= \tfrac14(x-y)^2.
\end{aligned}
\end{equation}
Equation~\eqref{eq:spread} is unchanged on swapping the readings.
\end{document}
```

**Theorem.** Four times the variance equals the squared difference.

**Proof.** The two deviations are `(x−y)/2` and `(y−x)/2`. Squaring
removes the sign, leaving two identical terms. Their average is
`(x−y)²/4`. The formal proof clears the denominator at the midpoint
through the relation `2m = x+y`.
-/

def squaredSpread (x y m : Rat) := (x - m) * (x - m) + (y - m) * (y - m)

theorem varianceLine (x y m : Rat) (h : 2 * m = x + y) :
    2 * squaredSpread x y m = (x - y) * (x - y) := by
  unfold squaredSpread
  grind

/-!
## Worked example

Readings 4 and 10 give mean 7 and deviations of magnitude 3. The two
rows each give variance 9. A single equation number lets the sentence
below refer to the whole derivation.

## Exercise 4 · Detect a transcription error

A revision changes the final difference into a sum. Find a quick
test and prove what happens to the correct result when the same
offset is added to both readings.

**Hint.** Try equal nonzero readings, then expand the difference.

**Solution.** At `x = y = 2` the correct variance is zero while
`(x+y)²/4` gives four. In general adding `d` to both readings changes
the difference to `x+d−(y+d) = x−y`. This gives a regression test for
the displayed equation.
-/

theorem commonShift (x y d : Rat) :
    (x + d - (y + d)) * (x + d - (y + d)) = (x - y) * (x - y) := by grind

theorem mistranscribed : (2 + 2 : Nat) * (2 + 2) = 16 ∧
    (2 - 2 : Nat) * (2 - 2) = 0 := by decide

/-!
## Scope

Lean checks the identity for rational data and the offset test. It
does not inspect the displayed equation. Compare the compiled formula
with the checked expression after editing.

# 04 · Set a table with grouped headings

A calibration table has a run identifier and two count columns.
The first row should place one heading over both counts. The second
row must still expose which number came before the veto.

## Read the column contract

The specification `lrr` declares three columns. The first aligns left
and the last two align right. An ordinary cell occupies one column.
A multicolumn cell consumes the declared number of columns even though
the source contains just one cell.

```latex
\documentclass{article}
\begin{document}
\begin{table}[ht]
\centering
\caption{Pulse counts before and after the veto.}
\begin{tabular}{lrr}
\hline
Run & \multicolumn{2}{c}{Counts}\\
    & Before & After\\
\hline
A & 105 & 98\\
B &  92 & 90\\
\hline
\end{tabular}
\end{table}
\end{document}
```

**Claim.** Joining two neighbouring cells of spans `a` and `b` into
one cell of span `a+b` preserves the number of columns used.

**Proof.** Count occupied columns by summing spans. The original
cells contribute `a + (b + rest)` and the merged cell contributes
`(a+b) + rest`. These are equal by associativity. Any preceding cells
add the same amount on both sides.
-/

def usedColumns : List Nat → Nat
  | [] => 0
  | a :: tail => a + usedColumns tail

theorem mergeSpans (a b : Nat) (tail : List Nat) :
    usedColumns ((a + b) :: tail) = usedColumns (a :: b :: tail) := by
  simp [usedColumns, Nat.add_assoc]

/-!
## Worked example

The grouped row has spans `[1,2]`. The second row has spans `[1,1,1]`.
The empty first entry on the second line still consumes one column.
Both rows fill the declared width of three columns.

## Exercise 5 · Add a column for rejected pulses

Put a fourth column under the same Counts heading. How should the
header and data rows change?

**Hint.** A missing numeric entry and a missing column are different
things.

**Solution.** Change the column specification to `lrrr` and the grouped
span to three. Use four ordinary cells on subsequent rows. The new
rejection counts are `105−98 = 7` and `92−90 = 2`. A grouped span of
four would consume five columns when the run identifier is included.
-/

theorem expandedRows :
    usedColumns [1,3] = 4 ∧ usedColumns [1,1,1,1] = 4 ∧
    usedColumns [1,4] = 5 ∧ (105 - 98 : Nat) = 7 ∧ (92 - 90 : Nat) = 2 := by
  decide

/-!
## Scope

The check enforces a design convention that each row uses all declared
columns. It counts spans, independent of the visual widths of the
strings, font choice, rules and padding.

# 05 · Publish a theorem and its proof together

A result may appear first as a lemma and later support a proposition.
Giving both a shared counter keeps their order visible. Giving each a
descriptive label keeps cross-references stable when text moves.

## A worked mathematical note

The optional counter name following the proposition environment name
in the preamble makes it share the lemma sequence. The proof environment
marks the end automatically. Compile twice to resolve the reference.

```latex
\documentclass{article}
\usepackage{amsthm}
\newtheorem{lemma}{Lemma}
\newtheorem{proposition}[lemma]{Proposition}
\begin{document}
\begin{lemma}\label{lem:pair}
The sum of two odd integers is even.
\end{lemma}
\begin{proof}
Write them as $2a+1$ and $2b+1$.
Their sum is $2(a+b+1)$.
\end{proof}
\begin{proposition}
Four odd integers have even sum.
\end{proposition}
\begin{proof}
Apply Lemma~\ref{lem:pair} to each pair.
Adding the two even totals preserves evenness.
\end{proof}
\end{document}
```

**Lemma.** For any integers `a,b`, the sum `(2a+1)+(2b+1)`
has an integer half.

**Proof.** Collect the two unit terms into a second copy of one
inside the factor of two. The witness is `a+b+1`. This witness also
works when one or both odd integers are negative.
-/

theorem oddPair (a b : Int) : ∃ k : Int, (2*a+1) + (2*b+1) = 2*k := by
  exact ⟨a+b+1, by omega⟩

/-!
## Worked example

The numbers −3 and 7 are obtained with `a = −2` and `b = 3`. Their
sum is four and the witness is two. The printed environments should
read Lemma 1 and Proposition 2.

## Exercise 6 · Reuse the lemma

Give a formal proof of the printed proposition that actually uses the
lemma twice. Explain why the cross-reference survives inserting another
lemma at the beginning of the note.

**Hint.** Extract an integer half for each pair.

**Solution.** Let the two halves be `u` and `v`. The total is
`2u + 2v = 2(u+v)`. Its witness is the sum of the halves. In the
document the descriptive key stays with its lemma when the shared
counter advances. Recompilation refreshes its displayed number.
-/

theorem fourOdds (a b c d : Int) :
    ∃ k : Int, ((2*a+1)+(2*b+1)) + ((2*c+1)+(2*d+1)) = 2*k := by
  obtain ⟨u, hu⟩ := oddPair a b
  obtain ⟨v, hv⟩ := oddPair c d
  exact ⟨u+v, by omega⟩

/-!
## Scope

Lean checks the two statements of parity. The print layout, final
proof mark and resolved reference must be inspected in the PDF.

# 06 · Draw a calibration diagram from coordinates

An instrument diagram shows how a reading varies between two known
points. A point chosen by eye can drift off the line during revision.
Choose its coordinates from the same rule as the line.

## Map a straight segment

The picture environment uses units given by `\unitlength`. The pair
after `picture` declares the width and height in those units. A
positive horizontal line length in a sloped `\line` command gives
its horizontal extent. A direction of `(2,1)` rises by one unit for
every two units of horizontal motion.

```latex
\documentclass{article}
\begin{document}
\setlength{\unitlength}{5mm}
\begin{picture}(14,9)
\put(1,1){\vector(1,0){12}}
\put(1,1){\vector(0,1){7}}
\put(2,2){\line(2,1){8}}
\put(2,2){\circle*{0.3}}
\put(6,4){\circle*{0.3}}
\put(10,6){\circle*{0.3}}
\put(6,5){\makebox(0,0){Midpoint}}
\end{picture}
\end{document}
```

**Theorem.** If two endpoints satisfy `2y = x + b`, the point with
their average coordinates satisfies the same equation.

**Proof.** Add the two endpoint equations. Divide by two. The left
side becomes twice the average ordinate and the right side becomes
the average abscissa plus `b`. The formal check uses the equivalent
doubled equations for both midpoint coordinates.
-/

theorem lineMidpoint (x y u v a c b : Rat)
    (left : 2 * y = x + b) (right : 2 * v = u + b)
    (hx : 2 * a = x + u) (hy : 2 * c = y + v) :
    2 * c = a + b := by grind

/-!
## Worked example

The starting point is `(2,2)` and the horizontal extent is eight.
The rise is four, giving `(10,6)` at the far end. The mean coordinates
are `(6,4)`. Every marker satisfies `2y = x + 2`.

## Exercise 7 · Rescale the printed diagram

Change the unit length from 5 mm to 3 mm. Find the horizontal span
and vertical rise of the drawn segment in millimetres. Does the slope
change?

**Hint.** Both coordinates acquire the same scale factor.

**Solution.** The printed displacements become 24 mm and 12 mm.
Their ratio is still one half. More generally `2(4s) = 8s`, so every
positive scale preserves the slope of this segment.
-/

theorem drawingScale (s : Nat) :
    2 * (4 * s) = 8 * s ∧ (8 * 3 : Nat) = 24 ∧ (4 * 3 : Nat) = 12 := by
  omega

/-!
## Scope

The coordinate calculation treats markers as points. Text and circles
have visible extent. Check that labels fit and do not cover important
features after resizing.

# 07 · Reuse a notation command across a report

The same instrument setting occurs in a caption, a table and a methods
paragraph. Repeating its punctuation and units by hand creates several
places where a small edit can produce a different quantity.

## A command with two arguments

Define a command for a duration expressed as a number of clock ticks.
Give it the tick count and the tick duration in microseconds. The
macro prints the arithmetic so a reviewer can see both inputs.
A hash followed by a digit refers to the corresponding argument.

```latex
\documentclass{article}
\newcommand{\clockspan}[2]{%
  \ensuremath{#1\times #2\,\mathrm{\mu s}}}
\begin{document}
The gate lasted \clockspan{12}{5}.
The reference interval was $\clockspan{3}{20}$.
Both lasted $60\,\mathrm{\mu s}$.
\end{document}
```

The percent sign removes the line ending immediately after the opening
brace. The math wrapper lets the command appear in ordinary text or
inside a formula. Keep the unit in the definition and the two numeric
inputs at the use site.

**Theorem.** Combining adjacent gates with the same tick duration gives
the sum of their printed durations.

**Proof.** At `u` microseconds per tick, `a+b` ticks last `(a+b)u`
microseconds. Distribute the product to obtain `au + bu`. This is
the arithmetic contract for using the macro with a combined count.
-/

def clockSpan (n u : Nat) := n * u

theorem combineGates (a b u : Nat) :
    clockSpan (a + b) u = clockSpan a u + clockSpan b u := by
  exact Nat.add_mul a b u

/-!
## Worked example

Twelve ticks of five microseconds and three ticks of twenty microseconds
both give 60 microseconds. The different arguments preserve how each
duration was measured. Replacing just the unit text would leave the
numerical scale unchanged and would misstate the measurement.

## Exercise 8 · Change the time unit

Prepare a nanosecond version of the first call. Which argument changes?
Show that the total gains a factor of one thousand for any count.

**Hint.** One microsecond consists of one thousand nanoseconds.

**Solution.** Keep the count at 12. Change the tick duration from 5 to
5000 and change the unit in a separately named macro. The displayed
total becomes 60000 nanoseconds. Associativity gives
`n(u × 1000) = (nu) × 1000` for every pair of inputs.
-/

theorem nanoScale (n u : Nat) :
    clockSpan n (u * 1000) = clockSpan n u * 1000 := by
  exact (Nat.mul_assoc n u 1000).symm

theorem gateExample :
    clockSpan 12 5 = clockSpan 3 20 ∧ clockSpan 12 5000 = 60000 := by decide

/-!
## Scope

The macro typesets the factors. It does not multiply them or check their
units. The Lean model verifies the arithmetic convention for integer
clock counts. Inspect punctuation and spacing separately after compiling.
-/

end YearFour.Typesetting.Course
