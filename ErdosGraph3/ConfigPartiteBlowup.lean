import ErdosGraph3.ConfigPartiteDescend

/-!
# Changing the ambient order

Use one copy of the original vertex set per part. Each
original edge contributes r! lifted edges. Taking the original
order to be floor(n/r) works for all n, even n smaller than
the configuration order.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

lemma renamed_uniform {W : Type} (h : Uniform H r) (i : V ↪ W) :
    Uniform (Links.rename i H) r := by
  intro e m
  obtain ⟨a,b,rfl⟩ := mem_image.mp m
  rw [card_map,h b]

lemma enlarge [Fintype V] (h : Uniform H r) (p : ¬Contains H v s)
    (l : Fintype.card V ≤ n) (b : v ≤ Fintype.card V ∨ n < v) :
    #H ≤ ex n r v s := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n) by simpa using l)
  rw [← Links.rename_card i H]
  rcases b with w | w
  · have t := (Links.rename_iff i).mpr ⟨h,avoid_of_not w p⟩
    exact le_ex t.1 t.2
  · apply le_ex_of_not
    · exact renamed_uniform h i
    rintro ⟨D,z,_⟩
    have u := card_le_univ D
    rw [z,Fintype.card_fin] at u
    omega

theorem enlarged (p : 0 < r) (w : 0 < v/r) (l : r*m ≤ n) (b : v ≤ r*m ∨ n < v) :
    boxNumber m r (v/r) * r.factorial ≤ ex n r v (volume r v) := by
  obtain ⟨H,u,f,e⟩ := achieves m r w
  rw [← e]
  refine (copied_card u).trans (enlarge (copied_uniform H r) (copy_free p w u f) ?_ ?_)
  · simpa using l
  · simpa using b

theorem blowup (p : 0 < r) (w : 0 < q) (n : ℕ) :
    boxNumber (n/r) r q * r.factorial ≤ ex n r (r*q) (q^r) := by
  have a : 0 < r*q/r := by rwa [Nat.mul_div_cancel_left _ p]
  have l : r*q ≤ r*(n/r) ∨ n < r*q := by
    rcases le_or_gt (r*q) n with b|b
    · exact Or.inl (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le p).mpr (by rwa [mul_comm])))
    exact Or.inr b
  simpa only [Nat.mul_div_cancel_left _ p,multiple p] using
    enlarged p a (Nat.mul_div_le n r) l

#print axioms enlarge
#print axioms enlarged
#print axioms blowup
end Bounds1157.Partite
