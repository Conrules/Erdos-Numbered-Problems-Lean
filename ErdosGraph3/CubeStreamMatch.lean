import ErdosGraph3.CubeCollision
import ErdosGraph3.CubeStreamGraph

/-!
# Only monochromatic squares are charged

Multiplying by the indicator of a color match leaves each
within-class test unchanged. This removes all squares having
different colors from the cost, even when the coloring itself
depends on the lower corner.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}
  {N R : ℕ} {f : Rules V} {w : V → V → ℝ} {z : ℝ}

open Window

variable {C : Type*} {c : Finset V → V → C} {F : V → V → Finset V → ℝ}

theorem Controls.reprice (q : Controls N R I c f F) (p : Partition I c)
    {D : V → V → Finset V → ℝ} (same : ∀ i j x, c x i = c x j → D i j x = F i j x) :
    Controls N R I c f D := by
  intro x a J t b l
  have e (i : V) (hi : i ∈ J) (j : V) (hj : j ∈ J) :
      charge D (part I c a x) x i j = charge F (part I c a x) x i j := by
    apply (uniform V).congr
    intro y
    apply same
    have v (k : V) (hk : k ∈ J) : c (paste (part I c a x) y x) k = a := by
      have h : k ∈ part I c a (paste (part I c a x) y x) := by rw [p a x y]; exact t hk
      exact (mem_filter.mp h).2
    exact (v i hi).trans (v j hj).symm
  exact q x a J t b (fun i hi j hj ne => by
    rw [← e i hi j hj,← e j hj i hi]
    exact l i hi j hj ne)

abbrev Event (V : Type*) := V → V → Finset V → Prop

def price (N : ℕ) (A B : Event V) (i j : V) (x : Finset V) :=
  (N : ℝ)^2 / 2 * (ind (A i j x) + ind (B i j x))

omit [Fintype V] [LinearOrder V] in
theorem price_nn (N : ℕ) (A B : Event V) (i j : V) (x : Finset V) :
    0 ≤ price N A B i j x := mul_nonneg (by positivity) (add_nonneg (ind_nn _) (ind_nn _))

variable {G : Type*} [Group G]

def matched (g : V → G) (f : Rules V) : Event V :=
  fun i j x => Meets g i j x ∧ full f i j x

def misread (g : V → G) (f : Rules V) (P : Forecast V) : Event V :=
  fun i j x => Meets g i j x ∧ i < j ∧ i ∉ x ∧ j ∉ x ∧ wrong f i j (P i j) x

variable {g : V → G} {P : Forecast V}

omit [Fintype V] in
theorem price_match (N : ℕ) (f : Rules V) (P : Forecast V) (i j : V)
    (x : Finset V) (h : effective g x i = effective g x j) :
    price N (misread g f P) (matched g f) i j x = invoice N f (guarded g f P) i j x := by
  by_cases u : i ∈ x
  · simp [price,misread,matched,invoice,expense,mistake,full,u,ind]
  by_cases v : j ∈ x
  · simp [price,misread,matched,invoice,expense,mistake,full,v,ind]
  have w := (meets_iff g u v).mpr h
  simp only [price,misread,matched,invoice,expense,mistake,guarded_wrong g f P u v,
    w,true_and]

theorem CollisionTest.controls (a : CollisionTest I g P) (hp : 0 < N) (b : Blind I f) :
    Controls N (depthLimit N) I (effective g) f (price N (misread g f P) (matched g f)) :=
  ((a.parts f).controls hp b).reprice (effective_partition I g) (price_match N f P)

end Stream

#print axioms Stream.Controls.reprice
#print axioms Stream.price_match
#print axioms Stream.CollisionTest.controls
end Bounds86
