import ErdosGraph3.LocalGirthSeparate

/-!
# Non-returning walks and branch size

The branch contains at least the total count of walks of
lengths zero through k on that side of the given edge.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

/-- Number of continuations by k edges after traversing xy, with
immediate reversal forbidden. -/
def walks (G : SimpleGraph V) (S : Finset V) : ℕ → V → V → ℕ
  | 0, _, _ => 1
  | k+1, x, y => ∑ z ∈ (near G S y).erase x, walks G S k y z

lemma fan_size (i : x ∈ S) (e : G.Adj x y) :
    #((near G S y).erase x) + 1 = deg G S y :=
  card_erase_add_one (mem_near.mpr ⟨i,e.symm⟩)

theorem walks_pos (f : Floor G S 2) (i : x ∈ S) (j : y ∈ S)
    (e : G.Adj x y) (k : ℕ) : 0 < walks G S k x y := by
  induction k generalizing x y with
  | zero => simp [walks]
  | succ k ih =>
    have a := f y j
    have b := fan_size i e
    rw [walks]
    refine sum_pos (fun z r => ?_) (card_pos.mp (by omega))
    obtain ⟨l,t⟩ := mem_near.mp (mem_erase.mp r).2
    exact ih j l t

theorem branch_bound (s : Sparse G S p) (l : 2*k ≤ p)
    (j : y ∈ S) (e : G.Adj x y) :
    (∑ i ∈ range (k+1), walks G S i x y) ≤ #(branch G S k x y) := by
  induction k generalizing x y with
  | zero =>
    simpa [walks] using (show 1 ≤ #(branch G S 0 x y) from
      card_pos.mpr ⟨y,branch_head j e _⟩)
  | succ k ih =>
    have a := assemble s l j (erase_subset x _)
      (branch_head j e (k+1)) (fun _ h => branch_step s (by omega) e j h)
    rw [sum_range_succ',walks,add_comm]
    refine le_trans ?_ a
    simp only [walks]
    rw [sum_comm]
    refine Nat.add_le_add_left (sum_le_sum fun z r => ?_) _
    obtain ⟨h,t⟩ := mem_near.mp (mem_erase.mp r).2
    exact ih (by omega) h t
#print axioms fan_size
#print axioms walks_pos
#print axioms branch_bound
end Bounds667.Growth
