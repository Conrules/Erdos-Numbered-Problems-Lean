import ErdosGraph3.SevenForkPattern

/-!
# When the opposite pair has a large codegree

A pair with at least four common neighbours gives a set A.
Either every distinct pair in A has codegree at most two,
or A has size four and contains an edge of codegree at most
four. This alternative accounts for all possible coincidences.
-/

noncomputable section
namespace Bounds766.Fork
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c d x y z u v w : V}

variable [Fintype V] {A B : Finset V}

omit [Fintype V] in
lemma third (t : 2 < #A) (x y : V) : ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
  obtain ⟨z,h,k⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y} : Finset V) ≤ 2 from card_le_two).trans_lt t)
  exact ⟨z,h,by simpa only [mem_insert,mem_singleton,not_or] using k⟩

lemma other_side (p : a ∈ joint G x y) (q : b ∈ joint G x y) :
    x ∈ joint G a b ∧ y ∈ joint G a b := by
  obtain ⟨s,t⟩ := mem_joint.mp p
  obtain ⟨r,u⟩ := mem_joint.mp q
  exact ⟨mem_joint.mpr ⟨s.symm,r.symm⟩,mem_joint.mpr ⟨t.symm,u.symm⟩⟩

theorem opposite (no : ¬fork ⊑ G) (xy : x ≠ y) (ab : a ≠ b)
    (ha : a ∈ joint G x y) (hb : b ∈ joint G x y) (h : 2 < #(joint G x y)) :
    #(joint G a b) ≤ 4 := by
  obtain ⟨z,hz,za,zb⟩ := third h a b
  obtain ⟨hx,hy⟩ := other_side ha hb
  have t := erase_le no ab xy hx hy hz za zb
  have u := pred_card_le_card_erase (s := joint G a b) (a := z)
  omega

def coin (G : SimpleGraph V) (a b : V) : ℕ :=
  if a ≠ b ∧ (#(joint G a b) ≤ 2 ∨ G.Adj a b ∧ #(joint G a b) ≤ 4) then 1 else 0

lemma coin_symm (G : SimpleGraph V) (a b : V) : coin G a b = coin G b a := by
  unfold coin
  simp only [joint_comm G a b,adj_comm G a b,
    show a ≠ b ↔ b ≠ a from ne_comm]

theorem alternative (no : ¬fork ⊑ G) (xy : x ≠ y) (h : 3 < #(joint G x y)) :
    (∀ a ∈ joint G x y, ∀ b ∈ joint G x y, a ≠ b → coin G a b = 1) ∨
    (#(joint G x y) ≤ 4 ∧ ∃ a ∈ joint G x y, ∃ b ∈ joint G x y, a ≠ b ∧ coin G a b = 1) := by
  by_cases e : ∀ a ∈ joint G x y, ∀ b ∈ joint G x y, a ≠ b → #(joint G a b) ≤ 2
  · exact Or.inl fun a ha b hb ab => if_pos ⟨ab,.inl (e a ha b hb ab)⟩
  push Not at e
  obtain ⟨a,ha,b,hb,ab,m⟩ := e
  obtain ⟨z,hz,zx,zy⟩ := third m x y
  have t := erase_le no xy ab ha hb hz zx zy
  have u := pred_card_le_card_erase (s := joint G x y) (a := z)
  have w : z ∈ joint G x y := by
    by_contra bad
    rw [erase_eq_of_notMem bad] at t
    omega
  have az := (mem_joint.mp hz).1
  exact Or.inr ⟨by omega,a,ha,z,w,az.ne,
    if_pos ⟨az.ne,.inr ⟨az,opposite no xy az.ne ha w (by omega)⟩⟩⟩

#print axioms opposite
#print axioms alternative
end Bounds766.Fork
