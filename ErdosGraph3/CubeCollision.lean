import ErdosGraph3.CubeStreamPredict
import ErdosGraph3.CubeSnapshot

/-!
# Tests on product collisions only

Consider a square where the two single insertions have the same
ordered product. Its lower corner splits the other letters into
three intervals. At such corners we allow the predictor for i,j
to read the three products. No restriction is made away from a
collision. The rule defining the graph need not read any products.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {G : Type*} [Group G]
  {i j k : V} {x y : Finset V} {g : V → G}

variable {I : Finset V} {P : Forecast V} {f : Rules V}

def middle (x : Finset V) (i j : V) := pre (post x i) j

def Meets (g : V → G) (i j : V) (x : Finset V) :=
  word g (insert i x) = word g (insert j x)

theorem meets_iff (g : V → G) (u : i ∉ x) (v : j ∉ x) :
    Meets g i j x ↔ effective g x i = effective g x j := by
  rw [Meets,word_insert g u,word_insert g v,mul_left_inj]

theorem Same.mid (s : Same g i x y) (t : Same g j x y)
    (l : i < j) (u : i ∉ x) :
    word g (middle x i j) = word g (middle y i j) := by
  have b (z : Finset V) (n : i ∉ z) :
      word g (pre z j) = word g (pre z i) * word g (middle z i j) := by
    have m : post (pre z j) i = middle z i j := by
      ext k
      simp [middle,and_comm,and_left_comm]
    rw [split_word g (show i ∉ pre z j by simp [n]),pre_pre l,m]
  have e := t.left
  rw [b x u,b y (mt s.bit.mpr u),s.left] at e
  exact mul_left_cancel e

def CollisionTest (I : Finset V) (g : V → G) (P : Forecast V) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x y, i ∉ x → j ∉ x → i ∉ y → j ∉ y →
    Meets g i j x → Meets g i j y →
    word g (pre x i) = word g (pre y i) →
    word g (middle x i j) = word g (middle y i j) →
    word g (post x j) = word g (post y j) → (P i j x ↔ P i j y)

def guarded (g : V → G) (f : Rules V) (P : Forecast V) : Forecast V :=
  fun i j x => if effective g x i = effective g x j then i ∉ x ∧ j ∉ x ∧ P i j x
    else twin f i j x = 1

theorem guarded_wrong (g : V → G) (f : Rules V) (P : Forecast V) (u : i ∉ x) (v : j ∉ x) :
    wrong f i j (guarded g f P i j) x ↔ Meets g i j x ∧ wrong f i j (P i j) x := by
  rw [meets_iff g u v]
  by_cases t : effective g x i = effective g x j
  · simp [wrong,guarded,t,u,v]
  simp only [guarded,wrong,t,false_and]
  tauto

theorem CollisionTest.matching (h : CollisionTest I g P) (f : Rules V) (hi : i ∈ I)
    (hj : j ∈ I) (l : i < j) (s : Same g i x y) (t : Same g j x y)
    (a : effective g x i = effective g x j) (b : effective g y i = effective g y j) :
    guarded g f P i j x ↔ guarded g f P i j y := by
  simp only [guarded,if_pos a,if_pos b]
  by_cases u : i ∈ x
  · simp [u,s.bit.mp u]
  by_cases v : j ∈ x
  · simp [v,t.bit.mp v]
  have w := mt s.bit.mpr u
  have z := mt t.bit.mpr v
  simp only [u,v,w,z,not_false_eq_true,true_and]
  exact h i hi j hj l x y u v w z ((meets_iff g u v).mpr a) ((meets_iff g w z).mpr b)
    s.left (s.mid t l u) t.right

theorem CollisionTest.parts (h : CollisionTest I g P) (f : Rules V) :
    OnParts I (effective g) (guarded g f P) := by
  intro x a i hi j hj l k hk m hm s t y u v
  have e (z : Finset V) := (in_color hi z).trans (in_color hj z).symm
  exact h.matching f (mem_filter.mp hi).1 (mem_filter.mp hj).1 l
    (same_on_part hk hm s u v) (same_on_part hk hm t u v) (e _) (e _)

end Stream

#print axioms Stream.meets_iff
#print axioms Stream.guarded_wrong
#print axioms Stream.CollisionTest.parts
end Bounds86
