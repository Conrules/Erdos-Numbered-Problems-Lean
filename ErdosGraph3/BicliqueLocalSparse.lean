import ErdosGraph3.BicliqueLocalBudget

/-!
# The gain for hosts without a four-clique

The two possible orientations of an opposite edge require a
four-clique. This gives a factor two improvement for all K₄-free hosts.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

variable [Fintype V]

lemma clique (h : G.Adj x y) (e : s(i,j) ∈ fours G x y) : G.IsNClique 4 {x,y,i,j} := by
  obtain ⟨u,v⟩ := mem_filter.mp e
  have w : G.Adj i j := mem_edgeFinset.mp (mem_sdiff.mp u).1
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := Sym2.forall_mem_pair.mp v
  apply (is3Clique_triple_iff.mpr ⟨b,d,w⟩).insert
  simp [h,a,c]

theorem no_fours (f : G.CliqueFree 4) (h : G.Adj x y) : fours G x y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e
  induction e with
  | _ i j => exact fun u => f _ (clique h u)

theorem single (f : G.CliqueFree 4) (h : G.Adj x y) :
    #(corners G x y) ≤ G.edgeSet.ncard := by
  have l := budget G x y
  rw [no_fours f h,card_empty,add_zero] at l
  exact l.trans (outside_le _ _ _)

theorem sparse (f : G.CliqueFree 4) (h : arrows G n n) (p : 2 ≤ n) :
    target n < exp 1 * (n:ℝ)^2 * (G.edgeSet.ncard:ℝ)^(n-1) := by
  obtain ⟨_,_,e,w⟩ := four_cycles h p
  exact w.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (single f e)) _) (by positivity))

theorem general (h : arrows G n n) (p : 2 ≤ n) :
    target n < exp 1 * (n:ℝ)^2 * (2*(G.edgeSet.ncard:ℝ))^(n-1) := by
  obtain ⟨x,y,_,w⟩ := four_cycles h p
  refine w.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
    (by positivity))
  exact_mod_cast twice G x y
#print axioms clique
#print axioms single
#print axioms sparse
#print axioms general
end Bounds560.Local
