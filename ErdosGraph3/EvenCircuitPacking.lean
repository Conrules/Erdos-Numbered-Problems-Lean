import ErdosGraph3.EvenCircuitCount

/-!
# Counting all colours after vertex splitting

A packing of a complete bipartite graph into incidence graphs
with flat polygons yields a lower bound after cloning one side.
All colour classes may be counted at once.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

def Packing (k : ℕ) [NeZero k] (P L A : Type) :=
  ∃ f : P → L → A, ∀ c, Flat (fun x l => f x l = c) k

def Paint (k : ℕ) (P L A : Type) :=
  ∃ f : P → L → A, ∀ c, (cycleGraph (2*k)).Free (graph (fun x l => f x l = c))

theorem Packing.clone [NeZero k] {t : ℕ} (h : Packing k P L A) (w : t < k) :
    Paint k P (L × Fin t) A := by
  obtain ⟨f,h⟩ := h
  exact ⟨fun x l => f x l.1,fun c => clones (h c) w⟩

theorem Paint.total [Fintype P] [Fintype L] [Fintype A] [NeZero k]
    (h : Paint k P L A) (b : Fintype.card P + Fintype.card L ≤ n) :
    Fintype.card P * Fintype.card L ≤ Fintype.card A * ex n k := by
  obtain ⟨f,h⟩ := h
  let g := fun e : P × L => f e.1 e.2
  have s := card_eq_sum_card_fiberwise
    (show Set.MapsTo g (univ : Finset (P × L)) (univ : Finset A) from fun _ _ => mem_univ _)
  rw [card_univ,Fintype.card_prod] at s
  rw [s]
  calc
    _ ≤ ∑ _c : A, ex n k := sum_le_sum fun c _ =>
      count (h c) b (fun _ m => (mem_filter.mp m).2)
    _ = _ := by simp

theorem Packing.lower [Fintype P] [Fintype L] [Fintype A] [NeZero k]
    (h : Packing k P L A) (w : t < k)
    (b : Fintype.card P + Fintype.card L * t ≤ n) :
    Fintype.card P * (Fintype.card L * t) ≤ Fintype.card A * ex n k := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    (h.clone w).total (n := n) (by simpa using b)

theorem Packing.power [Fintype P] [Fintype L] [Fintype A] [NeZero k] {d : ℕ}
    (h : Packing k P L A) (w : t < k) (u : 0 < q)
    (p : Fintype.card P = q^(d+1)) (l : Fintype.card L = q^(d+1))
    (a : Fintype.card A = q^d) (b : (t+1)*q^(d+1) ≤ n) :
    t*q^(d+2) ≤ ex n k := by
  have e : Fintype.card P + Fintype.card L * t ≤ n := by
    rw [p,l,show q^(d+1)+q^(d+1)*t=(t+1)*q^(d+1) by ring]
    exact b
  have c := h.lower w e
  rw [p,l,a,show q^(d+1)*(q^(d+1)*t)=q^d*(t*q^(d+2)) by ring] at c
  exact Nat.le_of_mul_le_mul_left c (by positivity)

#print axioms Packing.clone
#print axioms Paint.total
#print axioms Packing.lower
#print axioms Packing.power
end Bounds572
