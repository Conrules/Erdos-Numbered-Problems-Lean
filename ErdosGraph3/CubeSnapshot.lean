import ErdosGraph3.CubeConjugate

/-!
# What a pivot sees on a single color class

A snapshot at i consists of the ordered prefix, the bit at i and
the total product. The suffix can be recovered from these data.
Two insertions of the same effective letter on the same side of i
give exactly the same snapshot.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {G : Type*} [Group G]
  {i j k : V} {x y : Finset V} {g : V → G}

structure Same (g : V → G) (i : V) (x y : Finset V) : Prop where
  left : word g (pre x i) = word g (pre y i)
  bit : i ∈ x ↔ i ∈ y
  total : word g x = word g y

theorem around (g : V → G) (i : V) (x : Finset V) :
    word g x = word g (pre x i) * (if i ∈ x then g i else 1) * word g (post x i) := by
  by_cases t : i ∈ x
  · have e : pre x i ∪ insert i (post x i) = x := by
      ext j
      simp only [mem_union,mem_pre,mem_insert,mem_post]
      grind
    have l : ∀ a ∈ pre x i, ∀ b ∈ insert i (post x i), a < b := by
      simp only [mem_pre,mem_insert,mem_post]
      grind
    have z := word_append g l
    rw [e,word_min g (fun _ hk => (mem_post.mp hk).2),← mul_assoc] at z
    rw [if_pos t]
    exact z
  rw [if_neg t,mul_one]
  exact split_word g t

theorem Same.right (s : Same g i x y) : word g (post x i) = word g (post y i) := by
  have e := s.total
  rw [around g i x,around g i y,s.left] at e
  simp only [s.bit] at e
  exact mul_left_cancel e

theorem same_insert (li : SameSide k i j) (u : i ∉ x) (v : j ∉ x)
    (e : effective g x i = effective g x j) : Same g k (insert i x) (insert j x) := by
  constructor
  · rcases li with ⟨a,b⟩ | ⟨a,b⟩
    · rw [prefix_insert g a u,prefix_insert g b v,e]
    · rw [pre_late a.le,pre_late b.le]
  · simp only [mem_insert]
    unfold SameSide at li
    grind
  · rw [word_insert g u,word_insert g v,e]

theorem same_on_part {I : Finset V} {a : G}
    (hi : i ∈ part I (effective g) a x) (hj : j ∈ part I (effective g) a x)
    (li : SameSide k i j) (u : i ∉ y) (v : j ∉ y) :
    Same g k (paste (part I (effective g) a x) (insert i y) x)
      (paste (part I (effective g) a x) (insert j y) x) := by
  rw [paste_add_in hi,paste_add_in hj]
  exact same_insert li (by simp [hi,u]) (by simp [hj,v]) ((in_color hi y).trans (in_color hj y).symm)

end Stream

#print axioms Stream.Same.right
#print axioms Stream.same_on_part
end Bounds86
