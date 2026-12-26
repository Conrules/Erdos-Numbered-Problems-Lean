import ErdosGraph3.BooksCopies
import Mathlib.Tactic.Ring

/-!
# A finite averaging principle for graphs with independent copies

The number of copies of an ordered pair (x,y) factors. The hypothesis
only tests old edges, so the argument allows a different subgraph
before each duplication. The term B is a bound for the loss per edge.
-/

noncomputable section
namespace Bounds600
open SimpleGraph Finset
open scoped Classical
variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {n r m A B : ℕ}

theorem average (T : Finset I) (S : I → Finset V) (H : I → SimpleGraph V)
    (valid : ∀ i ∈ T, Valid (copies (H i) (S i)) r)
    (size : ∀ i ∈ T, Fintype.card V + #(S i) = m)
    (keep : ∀ ⦃x y⦄, G.Adj x y → A ≤ B + ∑ i ∈ T,
      (1+mark (S i) x)*(1+mark (S i) y)*arc (H i) x y) :
    A*#(edges G) ≤ B*#(edges G) + #T*F m r := by
  let w := fun (i : I) (x y : V) => (1+mark (S i) x)*(1+mark (S i) y)*arc (H i) x y
  have columns : ∀ i ∈ T, ∑ x, ∑ y, w i x y ≤ 2*F m r := by
    intro i hi
    have b := (valid i hi).bound
    rw [Fintype.card_sum,Fintype.card_coe,size i hi] at b
    exact (copies_sum _ _).ge.trans (Nat.mul_le_mul_left _ b)
  have rows : ∀ x y, A*arc G x y ≤ B*arc G x y + ∑ i ∈ T, w i x y := by
    intro x y
    by_cases e : G.Adj x y
    · rw [show arc G x y = 1 by simp [arc,e],Nat.mul_one,Nat.mul_one]
      exact keep e
    · simp [arc,e]
  have all := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => rows x y
  simp only [sum_add_distrib,← mul_sum,arc_sum] at all
  have swap : ∑ x, ∑ y, ∑ i ∈ T, w i x y = ∑ i ∈ T, ∑ x, ∑ y, w i x y := by
    conv_lhs =>
      arg 2
      ext
      rw [sum_comm]
    rw [sum_comm]
  rw [swap] at all
  have high := sum_le_sum columns
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at high
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = A*(2*#(edges G)) := by ring
    _ ≤ _ := all
    _ ≤ B*(2*#(edges G)) + #T*(2*F m r) := Nat.add_le_add_left high _
    _ = _ := by ring

private theorem singleton_sum (x : V) :
    ∑ i, mark ({i} : Finset V) x = 1 := by
  simp [mark]

theorem twin_clone (n r : ℕ) :
    (n+2)*F n r ≤ n*F (n+1) (r+1) := by
  obtain ⟨G,v,sz⟩ := extremizer n r
  have step : (n+2)*#(edges G) ≤ 0*#(edges G) + #(univ : Finset (Fin n))*F (n+1) (r+1) := by
    refine average _ (fun i => {i}) (fun _ => G) (fun i _ => v.one_copy i)
      (by simp) ?_
    intro x y adj
    have eq : arc G x y = 1 := by simp [arc,adj]
    rw [zero_add]
    simp only [eq,mul_one]
    calc
      _ = ∑ i : Fin n, (1 + mark {i} x + mark {i} y) := by
          rw [sum_add_distrib,sum_add_distrib,singleton_sum,singleton_sum]
          simp
      _ ≤ _ := sum_le_sum fun i _ => by nlinarith
  simpa [sz] using step

#print axioms twin_clone
end Bounds600
