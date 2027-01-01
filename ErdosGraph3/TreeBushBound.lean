import ErdosGraph3.TreeBushCount
import ErdosGraph3.TreePriceLimit
import ErdosGraph3.ErdosRadoBound

/-!
# A dimension-free bound for nonuniform tree colourings

The largest possible number of leaves is bounded by an initial
binomial sum. Neither the length of the strings nor the ambient
tree has to be bounded in advance.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

open Profile Real

def depth (k : ℕ) := Bounds562.R 2 k - 1

def rank (k : ℕ) := ⌊weight k k⌋₊ - 1

lemma depth_succ (p : 0 < k) : depth k+1 = Bounds562.R 2 k :=
  Nat.sub_add_cancel (p.trans_le (Bounds562.size_le 2 k))

lemma rank_succ (p : 0 < k) : rank k+1 = ⌊weight k k⌋₊ :=
  Nat.sub_add_cancel (Nat.le_floor (by simpa using one_le_weight p p))

lemma no_height (g : ¬ Has c S (k+1)) (p : 2 ≤ k) :
    ¬ Full e c (rank k+1) S := by
  intro v
  obtain ⟨T,i,w⟩ := v
  have a : Fits e c (rank k+1) k k :=
    ⟨T,w,(cap_mono c false i).trans (Nat.le_of_lt_succ (below g false)),
      (cap_mono c true i).trans (Nat.le_of_lt_succ (below g true))⟩
  have u := a.bound (by omega) envelope
  rw [rank_succ (by omega : 0 < k)] at u
  exact (Nat.lt_floor_add_one _).not_ge u

theorem Bush.binomial (w : Bush e c S) (g : ¬ Has c S (k+1)) (p : 2 ≤ k) :
    #S ≤ volume (depth k) (rank k) := by
  exact w.count (fun v => g (v.long (depth_succ (by omega)).ge)) (no_height g p)

theorem Bush.order (w : Bush e c S) (g : ¬ Has c S (k+1)) (p : 2 ≤ k) :
    #S ≤ (Bounds562.R 2 k)^(rank k) := by
  have t := (w.binomial g p).trans (volume_simple _ _)
  rwa [depth_succ (by omega : 0 < k)] at t

theorem arbitrary_subset {c : Finset (Cube.Word n) → Bool} {T : Finset (Cube.Word n)}
    (f : Cube.LocalRule c) (g : ¬ Has c T (k+1)) (p : 2 ≤ k) :
    #T ≤ (Bounds562.R 2 k)^(rank k) := by
  rcases T.eq_empty_or_nonempty with a|a
  · simp [a]
  exact (f.tree.bush.restrict (subset_univ T) a).order g p

#print axioms no_height
#print axioms Bush.binomial
#print axioms Bush.order
#print axioms arbitrary_subset
end Bounds564
