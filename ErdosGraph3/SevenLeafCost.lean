import ErdosGraph3.SevenLeafPattern

/-!
# Removing edges incident to vertices of small degree

Keep the edges whose two endpoints had degree at least k in
the original graph. Charge every lost edge to a low endpoint.
This costs at most (k−1)n edges, including when k=1.
-/

noncomputable section
namespace Bounds766.Leaf
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
  {k l n : ℕ} {H : SimpleGraph (Fin k)} {a b : Fin k}

def kept (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ k ≤ D G x ∧ k ≤ D G y
  symm := by
    constructor
    intro x y e
    exact ⟨e.1.symm,e.2.2,e.2.1⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

def indicator (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

def lost (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ := if D G x < k then indicator G x y else 0

lemma count_row (G : SimpleGraph V) (x : V) : ∑ y, indicator G x y = D G x := by
  unfold indicator
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

lemma lost_row (G : SimpleGraph V) (k : ℕ) (x : V) : ∑ y, lost G k x y ≤ k-1 := by
  unfold lost
  rw [Finset.sum_ite_irrel,count_row,sum_const_zero]
  split <;> omega

lemma lost_charge (G : SimpleGraph V) (k : ℕ) (x y : V) :
    indicator G x y ≤ indicator (kept G k) x y + lost G k x y + lost G k y x := by
  by_cases e : G.Adj x y
  · by_cases u : D G x < k
    · simp [lost,indicator,u,e]
      omega
    by_cases v : D G y < k
    · simp [lost,indicator,v,e.symm,e]
    have q : (kept G k).Adj x y := ⟨e,le_of_not_gt u,le_of_not_gt v⟩
    simp [indicator,q,e]
    omega
  simp [indicator,e]

theorem cost (G : SimpleGraph V) (k : ℕ) :
    G.edgeSet.ncard ≤ (kept G k).edgeSet.ncard + (k-1)*Fintype.card V := by
  have t := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => lost_charge G k x y
  simp only [count_row,sum_add_distrib,total_degree] at t
  rw [sum_comm (f := fun x y => lost G k y x)] at t
  have q := sum_le_sum (s := univ) fun x _ => lost_row G k x
  rw [sum_const,smul_eq_mul,card_univ,mul_comm] at q
  omega

theorem cleaned_free (ab : H.Adj a b) (h : (attach H a).Free G) : H.Free (kept G k) := by
  intro t
  obtain ⟨i,p⟩ := isContained_iff_exists_le_comap.mp t
  exact h (extend i (fun _ _ e => (p e).1) (p ab).2.1)

theorem leaf_bound (ab : H.Adj a b) (n : ℕ) :
    extremalNumber n (attach H a) ≤ extremalNumber n H + (k-1)*n := by
  obtain ⟨G,f,t⟩ := maximal_free n (H := attach H a) (by rw [attached_size]; omega)
  have w := (cost G k).trans (Nat.add_le_add_right (free_le (cleaned_free ab f)) _)
  rwa [Fintype.card_fin,t] at w

#print axioms lost_row
#print axioms cost
#print axioms cleaned_free
#print axioms leaf_bound
end Bounds766.Leaf
