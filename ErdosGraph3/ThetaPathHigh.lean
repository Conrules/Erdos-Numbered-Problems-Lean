import ErdosGraph3.ThetaPathAugment

/-!
# At most one large unpaired second vertex

If two unused vertices each have at least t available first
vertices, every available choice is paired. One selected pair
then receives at least three incidences and can be replaced.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b u v : V}
  {t n k l m : ℕ} {S T : Finset (V × V)} {p q : V × V}

variable [Fintype V]

def Heavy (G : SimpleGraph V) (t : ℕ) (x b : V) : Prop := x = b ∨ t < #(joint G x b)

lemma heavy_comm (G : SimpleGraph V) (t : ℕ) (x b : V) :
    Heavy G t x b ↔ Heavy G t b x := by
  rw [Heavy,Heavy,joint_comm,eq_comm]

def score (A : Finset V) (p : V × V) :=
  (if p.1 ∈ A then 1 else 0 : ℕ) + (if p.2 ∈ A then 1 else 0 : ℕ)

omit [Fintype V] in
lemma scored {A : Finset V} (m : A ⊆ used S) : #A ≤ ∑ p ∈ S, score A p := by
  have u : A ⊆ (S.filter fun p => p.1 ∈ A).image Prod.fst ∪
      (S.filter fun p => p.2 ∈ A).image Prod.snd := by
    intro a h
    rcases mem_union.mp (m h) with r|r
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp r
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp,h⟩))
    obtain ⟨p,hp,rfl⟩ := mem_image.mp r
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp,h⟩))
  simp only [score,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact (card_le_card u).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le))

def choices (G : SimpleGraph V) (x y b : V) := (joint G x b).erase y

lemma available (yb : G.Adj y b) (xb : x ≠ b)
    (ha : a ∈ choices G x y b) : Route G x y (a,b) := by
  obtain ⟨ne,m⟩ := mem_erase.mp ha
  obtain ⟨l,r⟩ := mem_joint.mp m
  exact ⟨l,r.symm,yb,ne,xb.symm⟩

lemma numerous (h : Heavy G t x b) (xb : x ≠ b) (y : V) :
    t ≤ #(choices G x y b) := by
  have n := Or.resolve_left h xb
  exact le_trans (show t ≤ #(joint G x b)-1 by omega) pred_card_le_card_erase

theorem Top.unique_high (h : Top G x y S) (lt : #S < t)
    (yb : G.Adj y b) (yv : G.Adj y v) (xb : x ≠ b) (xv : x ≠ v)
    (hb : Heavy G t x b) (hv : Heavy G t x v) (nb : b ∉ used S) (nv : v ∉ used S) :
    b = v := by
  by_contra bv
  let A := choices G x y b
  let B := choices G x y v
  have e : A ⊆ used S := fun _ r => (h.block (available yb xb r)).resolve_right nb
  have f : B ⊆ used S := fun _ r => (h.block (available yv xv r)).resolve_right nv
  have w : ∀ p ∈ S, score A p + score B p ≤ 2 := by
    intro p hp
    have l : p.1 ∈ A → p.2 ∈ B → False := fun m n =>
      h.switch hp nb nv bv (available yb xb m) (available yv xv n)
    have r : p.1 ∈ B → p.2 ∈ A → False := fun m n =>
      h.switch hp nv nb (Ne.symm bv) (available yv xv m) (available yb xb n)
    unfold score
    split_ifs <;> first | omega | grind
  have u := sum_le_sum w
  rw [sum_add_distrib,sum_const,smul_eq_mul] at u
  have a : t ≤ ∑ p ∈ S, score A p := (numerous hb xb y).trans (scored e)
  have c : t ≤ ∑ p ∈ S, score B p := (numerous hv xv y).trans (scored f)
  omega

theorem heavy_budget (no : ¬theta t ⊑ G) (xy : x ≠ y) :
    #((ns G y).filter (Heavy G t x)) ≤ 2*t := by
  obtain ⟨S,h⟩ := optimal G x y
  have lt := h.1.bound xy no
  let H := (ns G y).filter (Heavy G t x)
  let A := insert x (used S)
  have d : #(H \ A) ≤ 1 := by
    apply card_le_one.mpr
    intro b hb v hv
    obtain ⟨s,c⟩ := mem_sdiff.mp hb
    obtain ⟨w,r⟩ := mem_sdiff.mp hv
    obtain ⟨yb,u⟩ := mem_filter.mp s
    obtain ⟨yv,z⟩ := mem_filter.mp w
    have i : b ≠ x ∧ b ∉ used S := by simpa [A] using c
    have j : v ≠ x ∧ v ∉ used S := by simpa [A] using r
    exact h.unique_high lt (mem_ns.mp yb) (mem_ns.mp yv) i.1.symm j.1.symm u z i.2 j.2
  have a : #(used S) ≤ #S + #S :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have q : #A ≤ #(used S)+1 := card_insert_le _ _
  have r := card_le_card (show H ⊆ A ∪ (H \ A) by intro b hb; simp [hb])
  have l := card_union_le A (H \ A)
  change #H ≤ _
  omega

#print axioms heavy_budget
#print axioms scored
#print axioms Top.unique_high
end Bounds766.Theta
