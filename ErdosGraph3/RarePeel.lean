import ErdosGraph3.RarePartners

/-!
# A large set on either side of a codegree dichotomy

Peel vertices having fewer than β partners in the current set. Either
at least half remain with minimum partner count β, or the first half
deleted have at most twice that average partner count among themselves.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

lemma peel {t : ℕ} (sz : t ≤ #U)
    (bad : ∀ S ⊆ U, #U < t + #S → ∃ x ∈ S, (#(partners G S x):ℝ) < β) :
    ∃ A ⊆ U, #A = t ∧ (pairs G A:ℝ) ≤ 2*β*t := by
  induction t generalizing U with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [pairs]⟩
  | succ t ih =>
    obtain ⟨x,hx,few⟩ := bad U Subset.rfl (by omega)
    have e := card_erase_add_one hx
    have sub := erase_subset x U
    obtain ⟨A,a,c,p⟩ := ih (U := U.erase x) (by omega)
      (fun S s h => bad S (s.trans sub) (by omega))
    have out : x ∉ A := fun h => notMem_erase x U (a h)
    have ins : insert x A ⊆ U := insert_subset hx (a.trans sub)
    refine ⟨insert x A,ins,by rw [card_insert_of_notMem out,c],?_⟩
    have b := card_le_card (pmono G ins x)
    have r : (pairs G (insert x A):ℝ) ≤ (pairs G A:ℝ) + 2 * #(partners G U x) := by
      exact_mod_cast (pair_insert G out).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 b) _)
    rw [Nat.cast_succ]
    linarith only [r,p,few]

theorem split_partners (G : SimpleGraph V) (U : Finset V) (β : ℝ) :
    (∃ S ⊆ U, #U ≤ 2*#S ∧ ∀ x ∈ S, β ≤ #(partners G S x)) ∨
    (∃ S ⊆ U, #U ≤ 2*#S ∧ (pairs G S:ℝ) ≤ 2*β*#S) := by
  by_cases h : ∃ S ⊆ U, #U ≤ 2*#S ∧ ∀ x ∈ S, β ≤ #(partners G S x)
  · exact Or.inl h
  push Not at h
  obtain ⟨S,s,c,p⟩ := peel (G := G) (β := β) (U := U) (t := (#U+1)/2)
    (by omega) (fun B b e => h B b (by omega))
  exact Or.inr ⟨S,s,by omega,by rw [c]; exact p⟩

#print axioms peel
#print axioms split_partners
end Bounds567.Packing.Rare
