import ErdosGraph3.ConfigLinkVertex

/-!
# Ground size and partial growth inside a Hall obstruction

An obstruction for u-faces, u ≥ 2, has at most as many
vertices as edges. Independently, any prescribed number m
of its edges can be found on at most dm+u vertices, where
d is the codimension.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


theorem Deficit.incidence {A : Finset (Finset (Fin n))}
    (a : Deficit A (u+1)) (w : Uniform A (r+1)) (q : u ≤ r) :
    ((r+u).choose r + 1) * #(ground A) ≤ (r+1) * #A := by
  rw [← sum_link w]
  calc
    _ = ∑ _ ∈ ground A, ((r+u).choose r + 1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ ground A, #(link A x) := sum_le_sum fun _ i => a.degree w q i
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem Deficit.dense {A : Finset (Finset (Fin n))}
    (a : Deficit A u) (w : Uniform A (d+u)) (q : 2 ≤ u) :
    #(ground A) ≤ #A := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [show 2+l = l+1+1 by omega] at w a
  rw [← Nat.add_assoc] at w
  have h := a.incidence w (by omega)
  have z : d+(l+1)+1 ≤ (d+(l+1)+(l+1)).choose (d+(l+1)) := by
    calc
      _ = (d+(l+1)+1).choose (d+(l+1)) := by
        rw [Nat.choose_symm_add,Nat.choose_one_right]
      _ ≤ _ := Nat.choose_le_choose _ (by omega)
  exact Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (z.trans (Nat.le_succ _))).trans h) (by omega)

theorem Deficit.reach (a : Deficit F u) (w : Uniform F (d+u))
    (b : m ≤ #F) : ∃ E ⊆ F, #E = m ∧ #(ground E) ≤ d*m + u := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [ground]⟩
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      obtain ⟨e,i⟩ := card_pos.mp b
      exact ⟨{e},singleton_subset_iff.mpr i,card_singleton _,by simp [ground,w i]⟩
    obtain ⟨E,p,c,l⟩ := ih (by omega)
    have j : E ⊂ F := (ssubset_iff_of_subset p).mpr (exists_mem_notMem_of_card_lt_card
      (by omega))
    obtain ⟨g,h,t⟩ := a.connected j (card_pos.mp (by omega))
    obtain ⟨y,x⟩ := mem_sdiff.mp h
    refine ⟨insert g E,insert_subset y p,by rw [card_insert_of_notMem x,c],?_⟩
    have f := card_union_add_card_inter (ground E) g
    rw [w y] at f
    rw [ground_insert,Nat.mul_succ]
    omega

#print axioms Deficit.incidence
#print axioms Deficit.dense
#print axioms Deficit.reach
end Bounds1157.Links
