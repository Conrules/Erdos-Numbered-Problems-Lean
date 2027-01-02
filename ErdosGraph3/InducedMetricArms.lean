import ErdosGraph3.InducedMetricTriangle

/-!
# The length assignment in a triangle-to-star transformation

We double all old lengths and give each arm the triangle perimeter
minus twice the opposite edge length. Two arms then have the same
length as the doubled edge joining their outer endpoints.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

def arm (w : Finset V → ℕ) (T : Finset V) (y : V) :=
  mass w (triangle T) - 2*w (T.erase y)

def replace (w : Finset V → ℕ) (x : V) (T e : Finset V) :=
  if x ∈ e then ∑ y ∈ e.erase x, arm w T y else 2*w e

def Balanced (w : Finset V → ℕ) (T : Finset V) :=
  ∀ y ∈ T, 2*w (T.erase y) ≤ mass w (triangle T)

lemma balanced (p : Pairs F) (d : Dense F 4) (l : Lower w F k)
    (b : 2*mass w F < 11*k) (u : triangle T ⊆ F) (c : #T = 3) :
    Balanced w T := by
  have := l.dense p u (tri_dense c)
  intro y i
  have v := short_edge p d l b (u (mem_image_of_mem (fun y => T.erase y) i))
  omega

lemma arm_total (a : Balanced w T) (c : #T = 3) :
    ∑ y ∈ T, arm w T y = mass w (triangle T) := by
  have r (y) (i : y ∈ T) :
      arm w T y + 2*w (T.erase y) = mass w (triangle T) := Nat.sub_add_cancel (a y i)
  have b := sum_congr (s₁:=T) rfl r
  rw [sum_add_distrib,←mul_sum,←tri_sum,sum_const,smul_eq_mul,c] at b
  omega

lemma arm_pair (a : Balanced w T) (c : #T = 3) (i : S ⊆ T) (s : #S = 2) :
    ∑ y ∈ S, arm w T y = 2*w S := by
  obtain ⟨y,j,rfl⟩ := opposite c i s
  have v := arm_total a c
  rw [←sum_erase_add _ _ j] at v
  have b : arm w T y + 2*w (T.erase y) = mass w (triangle T) := Nat.sub_add_cancel (a y j)
  omega

lemma replace_old (w : Finset V → ℕ) (T : Finset V) (b : x ∉ nodes H) :
    mass (replace w x T) H = 2*mass w H := by
  rw [mass,mass,mul_sum]
  exact sum_congr rfl fun _ j => if_neg (fun t => b (in_nodes j t))

lemma replace_new (w : Finset V → ℕ) (T : Finset V) (b : x ∉ S) :
    mass (replace w x T) (spokes x S) = ∑ y ∈ S, arm w T y := by
  rw [spoke_mass]
  refine sum_congr rfl fun y j => ?_
  rw [replace,if_pos (mem_insert_self _ _),erase_insert (by
    rw [mem_singleton]; intro q;exact b (q ▸ j)),sum_singleton]

#print axioms balanced
#print axioms arm_total
#print axioms arm_pair
#print axioms replace_old
#print axioms replace_new
end Bounds614.Metric
