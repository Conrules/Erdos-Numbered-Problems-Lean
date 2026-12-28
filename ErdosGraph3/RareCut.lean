import ErdosGraph3.RareSlice

/-!
# Local degree moment with a partner budget

For budget 8β at a centre, at least half its D red neighbours span a
graph of maximum degree L with D L² ≤ 32β + 2D. The additive term
allows β smaller than D.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}

lemma select_set (pos : 0 < #S) (bp : 0 < β)
    (total : (∑ x ∈ S, weight G S x : ℕ) ≤ 4*β*(#S:ℝ)) :
    ∃ A ⊆ S, #S ≤ 2*#A ∧ (∀ x ∈ A, (weight G S x:ℝ) ≤ 8*β) ∧
      ∃ x ∈ A, ∀ y ∈ A, deg G A y ≤ deg G A x := by
  let A := S.filter (fun x => (weight G S x:ℝ) ≤ 8*β)
  have sz : #S ≤ 2*#A := half S (weight G S) (by positivity) (by linarith only [total])
  obtain ⟨x,hx,m⟩ := exists_max_image A (deg G A) (card_pos.mp (by omega))
  exact ⟨A,filter_subset _ _,sz,fun _ hy => (mem_filter.mp hy).2,x,hx,m⟩

lemma cut (sub : U ⊆ S) (ax : ∀ i ∈ U, G.Adj x i)
    (sz : #U = D) (dp : 0 < D) (bp : 0 < β) (low : (weight G S x:ℝ) ≤ 8*β) :
    ∃ B ⊆ U, D ≤ 2*#B ∧ ∃ L : ℕ,
      (D:ℝ)*L^2 ≤ 32*β + 2*D ∧ ∀ y ∈ B, deg G B y ≤ L := by
  let f (y : V) := D * (deg G U y * (deg G U y - 1))
  let B := U.filter (fun y => (f y:ℝ) ≤ 16*β)
  have e : (∑ y ∈ U, f y : ℕ) ≤ (D:ℝ)*weight G S x := by
    unfold f
    rw [← Finset.mul_sum]
    exact_mod_cast Nat.mul_le_mul_left D (internal sub ax)
  have a : D ≤ 2*#B := by
    rw [← sz]
    apply half U f (by positivity)
    rw [sz]
    linarith only [e,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) D)]
  obtain ⟨y,hy,h⟩ := exists_max_image B (deg G U) (card_pos.mp (by omega))
  have s : B ⊆ U := filter_subset _ _
  refine ⟨B,s,a,deg G U y,?_,fun v hv => (deg_mono G s v).trans (h v hv)⟩
  have g (k : ℕ) : k^2 ≤ 2*(k*(k-1)) + 2 := by
    cases k with
    | zero => decide
    | succ k => rw [Nat.succ_sub_one]; nlinarith
  have r : (D:ℝ)*(deg G U y)^2 ≤ 2*(f y:ℝ) + 2*D := by
    exact_mod_cast (show D*(deg G U y)^2 ≤ 2*f y + 2*D by
      unfold f
      linarith only [Nat.mul_le_mul_left D (g (deg G U y))])
  linarith only [r,show (f y:ℝ) ≤ 16*β from (mem_filter.mp hy).2]

#print axioms select_set
#print axioms cut
end Bounds567.Packing.Rare
