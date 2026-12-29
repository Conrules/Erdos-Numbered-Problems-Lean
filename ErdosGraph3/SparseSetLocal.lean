import ErdosGraph3.SparseSetSmooth
import ErdosGraph3.SparseSetProduct

/-!
# The contribution of one vertex

Write δ = exp(−L). On adding the two states at v, the expected
payment Lδ is covered by three units on inclusion and at most
eight times the energy near v on exclusion.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

def near (δ : ℝ) (H : Finset (Finset X)) (v : X) (I : Finset X) :=
  ∑ A ∈ link H v, δ ^ #(A \ I)

def pay (δ : ℝ) (H : Finset (Finset X)) (v : X) (I : Finset X) : ℝ :=
  if v ∈ I then 3 else 8 * near δ H v I

lemma bring_out (δ : ℝ) (H : Finset (Finset X)) (P : Finset X)
    (f g : Finset X → ℝ) :
    (∑ I ∈ P.powerset, weight δ H I * (2*f I + 8*δ*g I)) =
    2 * (∑ I ∈ P.powerset, weight δ H I * f I) +
    8*δ * (∑ I ∈ P.powerset, weight δ H I * g I) := by
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro I _
  ring

lemma Sparse.no_vertex (p : Sparse U H R) (v : X)
    (e : Real.exp (-L) = δ) (a : 0 ≤ δ) (b : δ ≤ 1/2) :
    (∑ I ∈ (U.erase v).powerset, weight δ H I * (L*δ)) ≤
    ∑ I ∈ (U.erase v).powerset,
      weight δ H I * (2*rate δ H v I + 8*near δ H v I) := by
  have h (I : Finset X) (hI : I ∈ (U.erase v).powerset) :=
    mul_le_mul_of_nonneg_left (product_budget e (link H v) (fun A => avg δ H v A I)
      (fun _ hA => p.avg_bounds hA (notMem_mono (mem_powerset.mp hI)
        (notMem_erase _ _)) a b)) (weight_nonneg δ H I)
  have q := sum_le_sum h
  rw [bring_out,← p.avg_prod, p.avg_loss,← bring_out] at q
  apply q.trans
  refine sum_le_sum fun I hI => mul_le_mul_of_nonneg_left ?_ (weight_nonneg ..)
  have i := notMem_mono (mem_powerset.mp hI) (notMem_erase _ _)
  have f := sum_le_sum (s := link H v) fun A hA => factor_cost a (mem_link.mp hA).2 i
  rw [← Finset.mul_sum] at f
  unfold near
  linarith only [f]

theorem Sparse.local_pay (p : Sparse U H R) (h : v ∈ U)
    (e : Real.exp (-L) = δ) (a : 0 ≤ δ) (b : δ ≤ 1/2) :
    (∑ I ∈ U.powerset, weight δ H I * (L*δ)) ≤
      ∑ I ∈ U.powerset, weight δ H I * pay δ H v I := by
  have z : L*δ ≤ 1 := by
    have g : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    exact (mul_le_mul_of_nonneg_right g a).trans_eq (by rw [← e,← Real.exp_add]; simp)
  rw [pair_sum h,pair_sum h,sum_add_distrib]
  apply (add_le_add (p.no_vertex v e a b) le_rfl).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro I hI
  have i := notMem_mono (mem_powerset.mp hI) (notMem_erase _ _)
  have r := mul_le_mul_of_nonneg_left z (weight_nonneg δ H (insert v I))
  rw [weight_insert δ H i] at r ⊢
  rw [pay,if_neg i,pay,if_pos (mem_insert_self ..)]
  linarith only [r]

#print axioms Sparse.no_vertex
#print axioms Sparse.local_pay
end Bounds766.Occupancy
