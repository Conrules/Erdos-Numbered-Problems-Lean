import ErdosGraph3.ConfigLinkRename
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Counting all links

Sum over the n + 1 choices of a vertex to delete.
Each original edge contributes exactly r + 1 incidences.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


lemma sum_link [Fintype V] (p : Uniform H r) :
    ∑ x : V, #(link H x) = r * #H := by
  simp_rw [link_card,incident]
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (x : V) (e : Finset V) => x ∈ e) (s := univ) (t := H)).trans ?_
  simp only [bipartiteBelow,filter_mem_eq_inter,univ_inter]
  exact (sum_congr rfl (fun e m => p m)).trans (by rw [sum_const,smul_eq_mul,mul_comm])

lemma support [Fintype V] (H : Finset (Finset V)) (x : V) :
    ground (link H x) ⊆ univ.erase x := by
  intro y i
  obtain ⟨f,m,b⟩ := mem_biUnion.mp i
  obtain ⟨e,_,rfl⟩ := mem_image.mp m
  exact mem_erase.mpr ⟨(mem_erase.mp b).1,mem_univ _⟩

lemma complement_card [Fintype V] (x : V) :
    #(univ.erase x) = Fintype.card V - 1 := by
  rw [card_erase_of_mem (mem_univ _),card_univ]

theorem step (p : 0 < s) (q : v ≤ n) (r : ℕ) :
    (r+1) * ex (n+1) (r+1) (v+1) s ≤ (n+1) * ex n r v s := by
  obtain ⟨H,b,a,c⟩ := attained (n+1) (r+1) (v+1) p (by omega)
  rw [← c,← sum_link b]
  calc
    _ ≤ ∑ _ : Fin (n+1), ex n r v s := by
      refine sum_le_sum fun x _ => ?_
      exact on_support (link_uniform b x) (link_avoid a x) (support H x)
        ((complement_card x).trans (by rw [Fintype.card_fin,Nat.add_sub_cancel]))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

#print axioms sum_link
#print axioms support
#print axioms step
end Bounds1157.Links
