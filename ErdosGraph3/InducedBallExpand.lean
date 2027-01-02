import ErdosGraph3.InducedBallBranch

/-!
# Failure of local sparsity near a specified edge

Growing a branch away from the root forces a short cycle
inside the search region with the root restored.
-/

noncomputable section
namespace Bounds614.Balls
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}

def StrongOff (G : SimpleGraph V) (S W : Finset V) :=
  ∀ v ∈ S, v ∉ W → 3 ≤ deg G S v

theorem expand (f : Floor G S 2) (g : StrongOff G S W)
    (i : o ∈ S) (a : y ∈ S.erase o) (b : B = zone G S o y m)
    (s : Sparse G B (2*m)) (h : l+k ≤ m)
    (e : G.Adj u v) (t : u ∈ B) (j : v ∈ region G (S.erase o) y l)
    (w : o ∉ branch G B k u v) :
    2^(k-#(branch G B k u v ∩ W)) ≤ #(branch G B k u v) := by
  induction k generalizing l u v with
  | zero =>
    have d : v ∈ B := b.symm ▸ reaches j (by omega : l ≤ m)
    simp only [Nat.zero_sub,pow_zero]
    exact card_pos.mpr ⟨v,branch_head d e 0⟩
  | succ k ih =>
    have d : v ∈ B := b.symm ▸ reaches j (by omega : l ≤ m)
    have p : B ⊆ S := by rw [b]; exact zone_sub i a G m
    have q : deg G S v ≤ deg G B v := by rw [b]; exact full_degree j (by omega)
    apply combine s (by omega) t d e ((f _ (p d)).trans q)
      (fun c => (g _ (p d) c).trans q)
    intro z r
    have x := branch_step s (by omega : k+2 ≤ 2*m) e d r
    obtain ⟨c,u'⟩ := mem_near.mp (mem_erase.mp r).2
    have n : z ≠ o := fun v' => w (v' ▸ x (branch_head c u' k))
    exact ih (l:=l+1) (by omega) u' d (advance j (p c) n u') (fun j' => w (x j'))

theorem short (f : Floor G S 2) (g : StrongOff G S W)
    (i : o ∈ S) (a : y ∈ S) (e : G.Adj o y) (n : #S < 2^r) :
    ¬ Sparse G (zone G S o y (r+#W)) (2*(r+#W)) := by
  intro s
  let B := zone G S o y (r+#W)
  let H := branch G B (r+#W) o y
  have h : y ∈ S.erase o := mem_erase.mpr ⟨e.ne',a⟩
  have v : y ∈ region G (S.erase o) y 0 := mem_singleton_self y
  have w : 2^(r+#W-#(H ∩ W)) ≤ #H :=
    expand f g i h rfl s (by omega) e (mem_insert_self _ _) v (branch_tail _ _ _ _ _)
  have u : #H ≤ #S := card_le_card ((branch_sub _ _ _ _ _).trans (zone_sub i h G _))
  have c : #(H ∩ W) ≤ #W := card_le_card inter_subset_right
  exact n.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (w.trans u))

#print axioms expand
#print axioms short
end Bounds614.Balls
