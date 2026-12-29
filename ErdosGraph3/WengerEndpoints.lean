import ErdosGraph3.WengerRoutes

/-!
# Counting short paths by their endpoints

Each ordered cross pair in a bipartition receives at most one
object, either an edge or a non-returning three-edge walk.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {x y a b u v : V} {p q : V × V} {k n m t l : ℕ}

variable [Fintype V]

variable {A B : Finset V}

def step (G : SimpleGraph V) (x y a b : V) : ℕ :=
  if Route G x y (a,b) then 1 else 0

def bill (G : SimpleGraph V) (x y : V) :=
  Leaf.indicator G x y + ∑ a, ∑ b, step G x y a b

def paths (G : SimpleGraph V) (x y : V) := univ.filter (Route G x y)

lemma bill_eq (G : SimpleGraph V) (x y : V) :
    bill G x y = Leaf.indicator G x y + #(paths G x y) := by
  unfold bill step
  have h := sum_product' univ univ
    (fun a b => if Route G x y (a,b) then (1 : ℕ) else 0)
  rw [← h,univ_product_univ,← sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

theorem Clear.each (s : Clear G) (x y : V) : bill G x y ≤ 1 := by
  rw [bill_eq,Leaf.indicator]
  split
  next e =>
    have l : paths G x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ h
      exact s.apart (mem_filter.mp h).2 e
    simp [l]
  rw [zero_add]
  apply card_le_one.mpr
  rintro ⟨a,b⟩ h ⟨u,v⟩ m
  have e := s.unique (mem_filter.mp h).2 (mem_filter.mp m).2
  exact Prod.ext e.1 e.2

lemma ends_across (w : G.IsBipartiteWith A B) (hx : x ∈ A) (hy : y ∉ B) :
    bill G x y = 0 := by
  have p : ¬ G.Adj x y := fun e => hy (isBipartiteWith_neighborSet_subset w hx e)
  have l : paths G x y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ m
    have r := (mem_filter.mp m).2
    have u : a ∈ B := isBipartiteWith_neighborSet_subset w hx r.1
    have v : b ∈ A := isBipartiteWith_neighborSet_subset w.symm u r.2.1
    exact hy (isBipartiteWith_neighborSet_subset w v r.2.2.1.symm)
  rw [bill_eq,l]
  simp [p,Leaf.indicator]

lemma Clear.side (s : Clear G) (w : G.IsBipartiteWith A B) :
    (∑ x ∈ A, ∑ y, bill G x y) ≤ #A * #B := by
  have h (x) (hx : x ∈ A) : (∑ y, bill G x y) ≤ #B := by
    rw [← sum_subset (subset_univ B) (fun y _ hy => ends_across w hx hy)]
    simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum
      (s := B) (fun y _ => s.each x y)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

theorem Clear.total (s : Clear G) (p : G.IsBipartite) :
    2*(∑ x, ∑ y, bill G x y) ≤ (Fintype.card V)^2 := by
  obtain ⟨A,w⟩ := bipartition p
  have v := Nat.add_le_add (s.side w) (s.side w.symm)
  rw [sum_add_sum_compl] at v
  rw [← card_add_card_compl A]
  have c : (4:ℤ)*#A*#Aᶜ ≤ ((#A:ℤ)+#Aᶜ)^2 := by
    nlinarith only [sq_nonneg ((#A:ℤ)-#Aᶜ)]
  have u : 4*#A*#Aᶜ ≤ (#A+#Aᶜ)^2 := by exact_mod_cast c
  linarith only [v,u]

#print axioms bill_eq
#print axioms Clear.each
#print axioms Clear.side
#print axioms Clear.total
end Bounds766.Wenger
