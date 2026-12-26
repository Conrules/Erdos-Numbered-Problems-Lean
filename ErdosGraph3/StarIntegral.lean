import ErdosGraph3.StarPermutation
import ErdosGraph3.StarRemove

/-!
# Comparing the real and integral adjacency matrices
-/

noncomputable section
namespace Bounds552.Two
open Matrix SimpleGraph Equiv
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ}

abbrev castR : ZMat V →+* Matrix V V ℝ := (Int.castRingHom _).mapMatrix

theorem faithful : Function.Injective (castR (V := V)) := by
  intro A B e
  ext i j
  have a : (A i j : ℝ) = (B i j : ℝ) := congrArg (fun m : Matrix V V ℝ => m i j) e
  exact_mod_cast a

theorem cast_adj (G : SimpleGraph V) [DecidableRel G.Adj] : castR (adj G) = M G := by
  ext i j
  change ((adj G i j) : ℝ) = M G i j
  simp [adj,M]

theorem cast_ones : castR (ones V) = J V := by
  ext i j
  change ((1 : ℤ) : ℝ) = 1
  simp

theorem cast_trace (X : ZMat V) : (castR X).trace = (X.trace : ℝ) := by
  simp only [Matrix.trace,diag_apply,Int.cast_sum]
  rfl

theorem cast_multiple (n : ℕ) (X : ZMat V) : castR (n • X) = (n:ℝ) • castR X := by
  rw [map_nsmul,Nat.cast_smul_eq_nsmul]

theorem integer_comm (h : Near G m 2) : Commute (adj G) (adj (gap G)) := by
  show adj G * adj (gap G) = adj (gap G) * adj G
  apply faithful
  rw [map_mul,map_mul,cast_adj,cast_adj,h.commute]

theorem integer_sq (h : Near G m 2) :
    (adj G+ones V)*(adj G+ones V) =
      m • (1 : ZMat V) + (1+2*(m+1)+Fintype.card V) • ones V - adj (gap G) := by
  apply faithful
  rw [map_mul,map_add,cast_adj,cast_ones,map_sub,map_add,cast_multiple,cast_multiple,
    map_one,cast_ones,cast_adj,add_mul,mul_add,mul_add,ones_left h.red,ones_right h.red,ones_sq,
    eq_sub_of_add_eq h.sq]
  push_cast
  simp only [add_smul,one_smul,mul_smul,two_smul]
  abel

theorem apply_projection {l : ℕ} (s : Steps (ZMat V)) (h : Near G m 2)
    (large : 2 < m) (per : s.p^(2*l+1) = 1)
    (d : adj (gap G) = s.w 2) (a : Commute (adj G) (s.w 1))
    (p : ones V * s.p = ones V) (c : Commute (ones V) (s.w 1))
    (tr : (adj G*s.total l).trace = 0) :
    (m:ℤ)-2 ∣ 9 := by
  let n := 3*(2*l+1)
  have b : (3*(2*l+1):ℕ) = n := rfl
  apply projection_nine (E := castR (s.total l)) (u := (n:ℝ)) h large (by unfold n; positivity)
  · rw [← map_mul,s.total_sq per,cast_multiple,b]
  · rw [← cast_adj]
    exact ((s.total_comm a l).symm.map castR)
  · rw [← cast_ones,← map_mul,s.total_count p,cast_multiple,b,cast_ones]
  · rw [← cast_ones,← map_mul,← (s.total_comm c l).eq,s.total_count p,cast_multiple,b,cast_ones]
  · have e : Commute (s.w 2) (s.total l) :=
      s.total_comm (s.step_comm (Commute.refl _) 2).symm l
    rw [← cast_adj,d,← map_mul,e.eq,s.total_double per,map_add]
  · rw [← cast_adj,← map_mul,cast_trace,tr,Int.cast_zero]

#print axioms integer_sq
#print axioms apply_projection
end Bounds552.Two
