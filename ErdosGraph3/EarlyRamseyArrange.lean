import ErdosGraph3.EarlyRamseyTerminal

/-!
# One ordered witness for each forbidden set

The probability of a red clique is taken under an ordered
independent list. To cover the risk of a forbidden set we only
use one ordering. This avoids a factorial in the later estimates.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

variable {L : ℝ} {F : Family V L} {E : SimpleGraph V}

def slots {V : Type} (i : ℕ) (s : Block V i) : Finset V := univ.image (entry i s)

def repeatLaw (μ : Law V) : (i : ℕ) → Laws V i
  | 0 => μ
  | i+1 => (repeatLaw μ i,repeatLaw μ i)

lemma repeat_fits (μ : Law V) (i : ℕ) (e : 0 ≤ r) :
    Fits r μ i (repeatLaw μ i) := by
  induction i with
  | zero => exact fun _ => Dom.refl _ e
  | succ i ih => exact ih.join ih

omit [Fintype V] in
lemma slots_join (s t : Block V i) : slots (i+1) (V := V) (s,t) = slots i s ∪ slots i t := by
  ext x
  simp only [slots,mem_image,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨j,rfl⟩
    change idx i ⊕ idx i at j
    cases j with
    | inl j => exact .inl ⟨j,rfl⟩
    | inr j => exact .inr ⟨j,rfl⟩
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact ⟨Sum.inl (β := idx i) j,rfl⟩
  exact ⟨Sum.inr (α := idx i) j,rfl⟩

theorem arrange (μ : Law V) (h : #Z = 2^i) :
    ∃ s : Block V i, slots i s = Z ∧ draw i (repeatLaw μ i) s = wt μ Z := by
  induction i generalizing Z with
  | zero =>
    obtain ⟨x,rfl⟩ := card_eq_one.mp (by simpa using h : #Z = 1)
    refine ⟨x,?_,?_⟩
    · ext y
      simp only [slots,mem_image,mem_univ,true_and,mem_singleton]
      exact ⟨fun ⟨_,e⟩ => e.symm,fun e => ⟨(),e.symm⟩⟩
    rw [wt,prod_singleton]
    rfl
  | succ i ih =>
    rw [pow_succ] at h
    obtain ⟨S,e,k⟩ := exists_subset_card_eq (by omega : 2^i ≤ #Z)
    have l : #(Z \ S) = 2^i := by rw [card_sdiff_of_subset e]; omega
    obtain ⟨s,f,v⟩ := ih k
    obtain ⟨t,g,w⟩ := ih l
    have y := union_sdiff_of_subset e
    refine ⟨(s,t),by rw [slots_join,f,g,y],?_⟩
    change draw i (repeatLaw μ i) s * draw i (repeatLaw μ i) t = _
    rw [v,w]
    unfold wt
    rw [←prod_union disjoint_sdiff_self_right,y]

omit [Fintype V] in
lemma clique_slots (s : Block V i) (h : #Z = 2^i) (l : slots i s = Z)
    (u : Red c E Z) : clique c E i s := by
  subst Z
  exact ⟨h,fun _ j _ k e => u.1 j k e,u.2⟩

#print axioms repeat_fits
#print axioms arrange
#print axioms clique_slots
end Bounds562.Early
