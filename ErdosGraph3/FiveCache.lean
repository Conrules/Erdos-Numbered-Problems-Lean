import ErdosGraph3.FiveVerify

/-!
# Evaluation of dot products in the kernel

Case analysis at the two numerical row indices lets different colour
patterns share the same vector computation. The equality to the
original definition follows for arbitrary row tables.
-/

namespace Bounds811.Five
namespace Atlas

variable {m : ℕ} (D : Atlas m)

def useNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | n+1 => f (n+1)

theorem useNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : useNat x f = f x := by
  cases x <;> rfl

def cached (x y : ℕ) : ℤ :=
  useNat x fun i => useNat y fun j => Pack.dot (D.rows i) (D.rows j)

def fastScore (a b c d e f g h i : C m) : ℤ :=
  2 * (addAll m fun t =>
    D.cached (D.rowId (key7 a b c d e f t)) (D.rowId (key7 a b c g h i t))) +
  D.price a b c d e f g + D.price a b c g h i d -
  scale * (rain a b c d e f + rain a b c g h i)

theorem fastScore_eq (a b c d e f g h i : C m) :
    D.fastScore a b c d e f g h i = D.score a b c d e f g h i := by
  simp only [fastScore,cached,useNat_eq,score,pair,vec]

def fastEntries (a b c d : C m) : Bool :=
  scan (extent a b c d) fun e =>
  let k := bump (extent a b c d) e
  scan k fun f =>
  let k := bump k f
  scan k fun g =>
  let k := bump k g
  scan k fun h =>
  let k := bump k h
  scan k fun i =>
  D.entry a b c d e f g h i == D.fastScore a b c d e f g h i

theorem fastEntries_eq : D.fastEntries = D.entries := by
  funext a b c d
  simp only [fastEntries,entries,fastScore_eq]

end Atlas
end Bounds811.Five
