import ErdosGraph3.BoxExpansion
import Mathlib.Data.Fintype.Sigma

/-!
# Substitution without unfolding large codes

Only the number of colours is added in a substitution. Cartesian
products of the new copy indices realize the precise number of
copies. This avoids constructing tables of exponential size.
-/

namespace Bounds609.Box
open Finset
noncomputable section

def Lift (n m d : ℕ) : Prop :=
  0 < d ∧ ∃ F : ℤ → Bits (d-1) → Fin d → ℤ, Expansion m (fun _ => n) F

variable {I B : Type} {m n : ℕ} {p : I → ℕ} {F : ℤ → B → I → ℤ}

theorem Expansion.reindex {J C : Type} (h : Expansion m p F) (u : J ≃ I) (v : C ≃ B) :
    Expansion m (fun j => p (u j)) (fun s b j => F s (v b) (u j)) := by
  constructor
  · exact fun s hs b j => h.inside s hs _ _
  · intro s hs b
    obtain ⟨i,hi⟩ := h.ends s hs (v b)
    exact ⟨u.symm i,by simpa⟩
  · intro s s' b b' hs hs' hl hu hn
    obtain ⟨i,hi⟩ := h.near s s' (v b) (v b') hs hs' hl hu
      (hn.imp_right fun he hh => he (v.injective hh))
    exact ⟨u.symm i,by simpa⟩

variable {d : I → ℕ} (G : (i : I) → ℤ → Bits (d i-1) → Fin (d i) → ℤ)

def link (F : ℤ → B → I → ℤ) (s : ℤ)
    (v : B × ((i : I) → Bits (d i-1))) (j : Σ i, Fin (d i)) :=
  G j.1 (F s v.1 j.1) (v.2 j.1) j.2

theorem Expansion.substitute (h : Expansion m p F)
    (hg : ∀ i, Expansion (p i) (fun _ => n) (G i)) :
    Expansion m (fun _ => n) (link G F) := by
  constructor
  · rintro s hs ⟨b,w⟩ ⟨i,j⟩
    exact (hg i).inside _ (h.inside s hs b i) (w i) j
  · rintro s hs ⟨b,w⟩
    obtain ⟨i,hi⟩ := h.ends s hs b
    obtain ⟨j,hj⟩ := (hg i).ends _ hi (w i)
    exact ⟨⟨i,j⟩,hj⟩
  · rintro s s' ⟨b,w⟩ ⟨b',w'⟩ hs hs' hl hu hn
    by_cases he : s ≠ s' ∨ b ≠ b'
    · obtain ⟨i,hi⟩ := h.near _ _ _ _ hs hs' hl hu he
      unfold Hit at hi
      obtain ⟨j,hj⟩ := (hg i).near _ _ (w i) (w' i) (h.inside _ hs b i)
        (h.inside _ hs' b' i) (by omega) (by omega) (Or.inl (by omega))
      exact ⟨⟨i,j⟩,hj⟩
    push Not at he
    obtain ⟨rfl,rfl⟩ := he
    have hw : ∃ i, w i ≠ w' i := by
      by_contra! he'
      exact hn.elim (fun h' => h' rfl) (fun h' => h' (Prod.ext rfl (funext he')))
    obtain ⟨i,hi⟩ := hw
    obtain ⟨j,hj⟩ := (hg i).near _ _ (w i) (w' i) (h.inside _ hs b i)
      (h.inside _ hs b i) (by omega) (by omega) (Or.inr hi)
    exact ⟨⟨i,j⟩,hj⟩

theorem bits_card (d : ℕ) : Fintype.card (Bits d) = 2^d := by
  simp [Bits]

theorem assemble [Fintype I] [Fintype B] (hF : Expansion m p F)
    (hI : 0 < Fintype.card I) (hB : Fintype.card B = 2^(Fintype.card I-1))
    (h : ∀ i, Lift n (p i) (d i)) : Lift n m (∑ i, d i) := by
  classical
  choose G hG using (fun i => (h i).2)
  have he := hF.substitute G hG
  have hsum : (∑ i, d i) = (∑ i, (d i - 1)) + Fintype.card I := by
    have h₁ : (∑ _i : I, (1:ℕ)) = Fintype.card I := by simp
    rw [← h₁,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.sub_add_cancel (h i).1).symm
  refine ⟨by omega,?_⟩
  have hu : Fintype.card (Fin (∑ i, d i)) = Fintype.card (Σ i, Fin (d i)) := by
    simp [Fintype.card_sigma]
  have hv : Fintype.card (Bits ((∑ i, d i)-1)) =
      Fintype.card (B × ((i : I) → Bits (d i-1))) := by
    rw [bits_card,Fintype.card_prod,hB,Fintype.card_pi]
    simp only [bits_card,prod_pow_eq_pow_sum,← pow_add]
    congr 1
    omega
  exact ⟨_,he.reindex (Fintype.equivOfCardEq hu) (Fintype.equivOfCardEq hv)⟩

#print axioms assemble
end
end Bounds609.Box
