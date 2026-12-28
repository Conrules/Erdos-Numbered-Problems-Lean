import ErdosGraph3.CubeDynamic
import Mathlib.Data.Finset.Sort

/-!
# The effective change of a noncommutative word

Read the selected factors in increasing order. Switching on the
letter at i acts on the whole product by left multiplication by a
conjugate. The same conjugate acts on every prefix ending past i.
No commutation assumption on the input factors is made.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {G : Type*} [Group G]
  {i j k : V} {x y : Finset V} {g : V → G}

def word (g : V → G) (x : Finset V) := ((x.sort (· ≤ ·)).map g).prod

def effective (g : V → G) (x : Finset V) (i : V) :=
  word g (pre x i) * g i * (word g (pre x i))⁻¹

theorem word_min (g : V → G) (l : ∀ k ∈ x, i < k) :
    word g (insert i x) = g i * word g x := by
  have n : i ∉ x := fun hi => (l i hi).false
  simp only [word,sort_insert _ (fun k hk => (l k hk).le) n,List.map_cons,List.prod_cons]

theorem word_append (g : V → G) (l : ∀ i ∈ x, ∀ j ∈ y, i < j) :
    word g (x ∪ y) = word g x * word g y := by
  induction x using Finset.induction_on_min with
  | empty => simp [word]
  | insert a x h ih =>
    have e : ∀ k ∈ x ∪ y, a < k := fun k hk => (mem_union.mp hk).elim
      (h k) (l a (mem_insert_self _ _) k)
    rw [insert_union,word_min g e,word_min g h,ih,mul_assoc]
    exact fun i hi => l i (mem_insert_of_mem hi)

theorem split_word (g : V → G) (n : i ∉ x) :
    word g x = word g (pre x i) * word g (post x i) := by
  have e : pre x i ∪ post x i = x := by
    ext k
    simp only [mem_union,mem_pre,mem_post]
    grind
  exact (congrArg (word g) e.symm).trans (word_append g
    (fun _ ha _ hb => (mem_pre.mp ha).2.trans (mem_post.mp hb).2))

theorem word_insert (g : V → G) (n : i ∉ x) :
    word g (insert i x) = effective g x i * word g x := by
  have e : pre x i ∪ insert i (post x i) = insert i x := by
    ext k
    simp only [mem_union,mem_insert,mem_pre,mem_post]
    grind
  have l : ∀ a ∈ pre x i, ∀ b ∈ insert i (post x i), a < b := by
    intro a ha b hb
    exact (mem_insert.mp hb).elim (fun t => t ▸ (mem_pre.mp ha).2)
      (fun t => (mem_pre.mp ha).2.trans (mem_post.mp t).2)
  rw [← e,word_append g l,word_min g (fun _ hk => (mem_post.mp hk).2),
    effective,split_word g n]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem pre_insert (lt : i < j) :
    pre (insert i x) j = insert i (pre x j) := by
  ext k
  simp only [mem_pre,mem_insert]
  grind

theorem pre_late (t : j ≤ i) : pre (insert i x) j = pre x j := by
  ext k
  simp only [mem_pre,mem_insert]
  grind

theorem pre_pre (lt : i < j) : pre (pre x j) i = pre x i := by
  ext k
  simp only [mem_pre]
  grind

theorem prefix_insert (g : V → G) (lt : i < j) (n : i ∉ x) :
    word g (pre (insert i x) j) = effective g x i * word g (pre x j) := by
  rw [pre_insert lt,word_insert g (by simp [n])]
  unfold effective
  rw [pre_pre lt]

theorem effective_insert (g : V → G) (lt : i < j) (n : i ∉ x) :
    effective g (insert i x) j = effective g x i * effective g x j * (effective g x i)⁻¹ := by
  rw [effective,prefix_insert g lt n,mul_inv_rev]
  simp only [effective,mul_assoc]

end Stream

#print axioms Stream.word_insert
#print axioms Stream.effective_insert
end Bounds86
