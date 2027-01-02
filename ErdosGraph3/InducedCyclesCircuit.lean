import ErdosGraph3.InducedCyclesTight

/-!
# Reducing an even edge set to degree two

A circuit here means a nonempty two-regular edge set. It can
have several components. Every nonempty even edge set contains one.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

lemma Tight.circuit (p : Pairs E) (h : Tight E 0) : Circuit E := by
  refine ⟨h.active,?_⟩
  intro x i
  refine (h.low _ i).eq_or_lt.elim Eq.symm fun r => ?_
  have d := sum_lt_sum (s:=nodes E) (f:=fun _ => 2) (g:=inc E)
    h.low ⟨x,i,r⟩
  rw [sum_const,smul_eq_mul,count p,h.size] at d
  omega

lemma Circuit.euler (h : Circuit E) : Euler E := by
  intro x
  by_cases i : x ∈ nodes E
  · rw [h.2 x i]
    exact even_two
  rw [off i]
  exact Even.zero

lemma Circuit.size (h : Circuit E) (p : Pairs E) : #E = #(nodes E) := by
  have w := sum_congr (s₁:=nodes E) rfl (fun x i => h.2 x i)
  rw [count p,sum_const,smul_eq_mul] at w
  omega

lemma Euler.dense (h : Euler E) (p : Pairs E) (i : E.Nonempty) : Dense E 0 := by
  have l (x) (j : x ∈ nodes E) : 2 ≤ inc E x := by
    obtain ⟨_,a⟩ := h x
    have := pos.mpr j
    omega
  have q := sum_le_sum l
  rw [sum_const,smul_eq_mul,count p] at q
  exact ⟨i,by omega⟩

theorem Dense.circuit (p : Pairs E) (d : Dense E r) : ∃ F ⊆ E, Circuit F := by
  obtain ⟨F,i,h⟩ := select_tight p (show Dense E 0 from ⟨d.1,by have := d.2; omega⟩)
  exact ⟨F,i,h.circuit (p.sub i)⟩

theorem Euler.circuit (h : Euler E) (p : Pairs E) (i : E.Nonempty) :
    ∃ F ⊆ E, Circuit F := (h.dense p i).circuit p

lemma Dense.drop (p : Pairs E) (h : Dense E (r+1)) (i : e ∈ E) :
    Dense (E.erase e) r := by
  have a := card_le_card (nodes_sub (erase_subset e E))
  have w := h.two_le p
  have l := card_erase_add_one i
  have := h.2
  exact ⟨card_pos.mp (by omega),by omega⟩

#print axioms Tight.circuit
#print axioms Circuit.euler
#print axioms Circuit.size
#print axioms Euler.circuit
#print axioms Dense.drop
end Bounds614.Cycles
