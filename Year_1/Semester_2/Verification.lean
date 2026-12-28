import Std

/-!
# Verification

**What to check.** A Lean theorem is the statement between its name and
the beginning of the proof. Read every variable type and every assumption.
For example, a solution that divides by a resistance needs a reason that
the resistance is nonzero. A calculation for a rectangle applies to the
region and orientation stated there.

**Running a check.** Open a terminal in the second semester directory.
Run `lake exe cache get` once, then `lake build`. Use
`lake build VectorCalculus` for a single volume. To render the collection
locally, run `lake build :literateHtml`. Serve the resulting
`.lake/build/literate-html` directory over HTTP.

**Try an inspection.** Create a scratch Lean file in this directory.
Import the module and ask Lean for its type and foundational dependencies.

```lean
import Multivariable
#check Multivariable.noExtension
#print axioms Multivariable.noExtension
```

Run `lake env lean Scratch.lean` if the scratch file is called Scratch.lean.
The proof excludes all continuous extensions of a particular two-variable
function. The nearby partial-derivative example concerns the zero extension.
These are distinct statements with different quantifiers.

**Scope of an audit.** The allowed standard foundations are propositional
extensionality, classical choice and the quotient soundness principle.
The theorem index in each volume's repository directory links the
mathematical text to its exact declarations. A successful check certifies
the formal statement. Agreement with a measurement still requires a
physical experiment, a calibration and a defensible model.
-/
