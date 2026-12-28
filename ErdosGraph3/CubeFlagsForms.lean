import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
# Three-coordinate tests for the cube square problem

The first bit describes a root edge. The next three bits are
the two sides and opposite edge of one incident square, and
the last three bits the same for another square. Each row is
used at both endpoints. We keep all local calculations integral.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Flags

abbrev Row := Bool → Bool → Bool → Bool → ℤ
abbrev Factors := List (ℕ × Row)
abbrev Test := Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ

def gram : Factors → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ
  | [], _, _, _, _, _, _, _ => 0
  | (w,u)::l, a, b, c, d, e, f, g =>
    w * (u a b c d * u a e f g + u a c b d * u a f e g) + gram l a b c d e f g

def face (a b c d : Bool) : ℤ := if a && b && c && d then 1 else 0

def Represents (T : Test) (L A B C : ℕ) (l : Factors) :=
  ∀ a b c d e f g : Bool,
    (T a b c d e f g : ℤ) - L + gram l a b c d e f g =
      A * (face a b c d + face a e f g) - 2 * (B:ℤ) * (if a then 1 else 0) + 2 * (C:ℤ)

/-- Four parallel edges, with the other two directions in cyclic order. -/
def sector (T : Test) (a b c d e f g h i j k m : Bool) : ℕ :=
  T a e g b i j c + T b e g a k m d + T c f h d i j a + T d f h c k m b

def Valid (T : Test) (L : ℕ) :=
  ∀ a b c d e f g h i j k m : Bool, 12 * L ≤
    sector T a b c d e f g h i j k m +
    sector T e f g h i j k m a b c d +
    sector T i j k m a b c d e f g h

end Flags

#print axioms Flags.gram
#print axioms Flags.Represents
#print axioms Flags.sector
#print axioms Flags.Valid
end Bounds86
