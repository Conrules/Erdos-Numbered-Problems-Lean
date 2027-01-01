import ErdosGraph3.EarlyRamseyArrange

/-!
# Paying for all forbidden sets by the rarity bounds

Use the independent sample with common law and unit pair
weights. Charge each forbidden set to a single graph witnessing
it. One ordering per set suffices, even when the pair classes
overlap.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

variable {L : ℝ} {F : Family V L} {E : SimpleGraph V}

def forbidden (Γ : Finset (SimpleGraph V)) (c : Finset V → Bool) (a : ℕ) :=
  (univ : Finset (Finset V)).filter (fun Z => #Z = a ∧ ∃ E ∈ Γ, Red c E Z)

lemma forbidden_iff :
    Z ∈ forbidden Γ c a ↔ #Z = a ∧ ∃ E ∈ Γ, Red c E Z := by
  rw [forbidden,mem_filter,and_iff_right (mem_univ _)]

lemma one_graph [DecidableEq V] {𝓑 : Finset (Finset V)}
    (h : ∀ Z ∈ 𝓑, #Z = 2^i ∧ Red c E Z)
    (z : Rare F c μ r d i E) (x : 0 ≤ r) (l : 1 ≤ d) :
    ∑ Z ∈ 𝓑, wt μ Z ≤ exp (-d) := by
  let ν₀ := draw i (repeatLaw μ i)
  let Y := univ.filter (clique c E i)
  have y : ∑ s ∈ Y, ν₀ s ≤ exp (-d) := by
    have g := z _ (repeat_fits μ i x) _ (Bundle.one F l i _)
    simpa only [avg,mul_one,←sum_filter] using g
  apply le_trans _ y
  calc
    _ ≤ ∑ Z ∈ 𝓑, ∑ s ∈ Y with slots i s = Z, ν₀ s := by
      apply sum_le_sum
      intro Z u
      obtain ⟨a,b⟩ := h Z u
      obtain ⟨s,t,e⟩ := arrange μ a
      exact e.symm.le.trans (single_le_sum (f := ν₀.prob) (fun s _ => ν₀.pos s)
        (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ s,clique_slots s a t b⟩,t⟩))
    _ ≤ _ := by
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s _ _ => ν₀.pos s)

theorem initial [DecidableEq V] (g : #Γ ≤ q) (x : 0 ≤ r) (l : 1 ≤ d)
    (z : ∀ E ∈ Γ, Rare F c μ r d i E) :
    risk μ (forbidden Γ c (2^i)) ∅ ≤ q * exp (-d) := by
  let 𝓑 := forbidden Γ c (2^i)
  have j : ∀ Z ∈ 𝓑, ∃ E ∈ Γ, Red c E Z := fun _ v => (forbidden_iff.mp v).2
  choose! G h u using j
  have b : risk μ 𝓑 ∅ = ∑ Z ∈ 𝓑, wt μ Z := by simp [risk]
  refine b.le.trans ?_
  rw [←sum_fiberwise_of_maps_to h (wt μ)]
  calc
    _ ≤ ∑ _E ∈ Γ, exp (-d) := by
      apply sum_le_sum
      intro E e
      apply one_graph _ (z E e) x l
      intro Z m
      obtain ⟨a,rfl⟩ := mem_filter.mp m
      exact ⟨(forbidden_iff.mp a).1,u Z a⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) (exp_pos _).le

#print axioms one_graph
#print axioms initial
end Bounds562.Early
