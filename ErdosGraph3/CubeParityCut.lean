import ErdosGraph3.CubeCycle

/-!
# Two square-free colours from parity and an ordered threshold

In direction i complement all bits after i and drop bit i.
Compare the resulting weight to an arbitrary threshold m_i.
Keep the edge if the comparison agrees with the parity test
on the original word with bit i deleted. Changing parity in
the test gives the complementary colour. Both are square-free.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {i j : V} {x : Finset V}

def twisted (I : Finset V) (i : V) (x : Finset V) :=
  flips (post I i) (x.erase i)

def parityCut (I : Finset V) (m : V → ℕ) (c : ℕ) : Rules V :=
  fun i x => if ((x.erase i).card % 2 = c ↔ m i ≤ (twisted I i x).card) then 1 else 0

theorem parity_blind (I : Finset V) (m : V → ℕ) (c : ℕ) : Blind I (parityCut I m c) := by
  intro i _ x
  have v : (insert i x).erase i = x.erase i := by ext; simp
  unfold parityCut twisted
  rw [v]

theorem cut_test {m : V → ℕ} {c : ℕ} (u : i ∉ x) :
    parityCut I m c i x = 1 ↔ (x.card % 2 = c ↔ m i ≤ (twisted I i x).card) := by
  simp [parityCut,erase_eq_of_notMem u]

theorem twisted_up (u : j ∉ x) (h : j < i) :
    (twisted I i (insert j x)).card = (twisted I i x).card + 1 := by
  have z : j ∉ post I i := by simp [h.not_gt]
  have e : twisted I i (insert j x) = insert j (twisted I i x) := by
    ext a
    by_cases t : a = j
    · subst a
      simp [twisted,flips,z,h.ne]
    · simp [twisted,flips,t]
  rw [e,card_insert_of_notMem (by simp [twisted,flips,z,u])]

theorem twisted_down (u : j ∉ x) (hj : j ∈ I) (h : i < j) :
    (twisted I i (insert j x)).card + 1 = (twisted I i x).card := by
  have z := mem_post.mpr ⟨hj,h⟩
  have e : twisted I i x = insert j (twisted I i (insert j x)) := by
    ext a
    by_cases t : a = j
    · subst a
      simp [twisted,flips,z,u]
    · simp [twisted,flips,t]
  rw [e,card_insert_of_notMem (by simp [twisted,flips,z,h.ne'])]

theorem parity_free (I : Finset V) (m : V → ℕ) {c : ℕ} (hc : c ≤ 1) :
    SquareFree I (parityCut I m c) := by
  intro i _ j hj lt x ni nj a b d e
  rw [cut_test ni] at a
  rw [cut_test nj] at d
  rw [cut_test (by simp [lt.ne,ni]),card_insert_of_notMem nj] at b
  rw [cut_test (by simp [lt.ne',nj]),card_insert_of_notMem ni,twisted_up ni lt] at e
  have v := twisted_down (I := I) nj hj lt
  omega

theorem parity_side (I : Finset V) (m : V → ℕ) (c : ℕ) : SideSymmetric I (parityCut I m c) := by
  intro i _ a ha b hb s x na nb
  have e : (twisted I i (insert a x)).card = (twisted I i (insert b x)).card := by
    rcases s with l|r
    · rw [twisted_up na l.1,twisted_up nb l.2]
    · exact Nat.add_right_cancel ((twisted_down na ha r.1).trans (twisted_down nb hb r.2).symm)
  rw [parityCut,parityCut,e,erase_insert_of_ne s.ne.1,erase_insert_of_ne s.ne.2,
    card_insert_of_notMem (by simp [na]),card_insert_of_notMem (by simp [nb])]

theorem parity_opposite (I : Finset V) (m : V → ℕ) (i : V) (x : Finset V) :
    parityCut I m 1 i x = 1 ↔ parityCut I m 0 i x ≠ 1 := by
  simp only [parityCut,ite_eq_left_iff,zero_ne_one,imp_false,not_not,ne_eq]
  omega

#print axioms parity_free
#print axioms parity_side
#print axioms parity_opposite
end Bounds86
