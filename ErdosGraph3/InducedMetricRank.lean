import ErdosGraph3.InducedMetricBase

/-!
# The fourth bound for arbitrary lengths

The intersection argument and deletion of a representative of each
signature class also work without any parity restriction on lengths.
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

lemma crosses (l : Lower w F k) (h : Covers F H) (q : mass w H < 4*k) : Cross F := by
  intro J K L a b c d
  by_contra! g
  have := four_sets w (h a) (h b) (h c) g
  have := l a
  have := l b
  have := l c
  have := l d
  omega

lemma cover (p : Pairs F) (d : Dense F 2) (l : Lower w F k) (h : Covers F H) :
    4*k ≤ mass w H := by
  obtain ⟨E,i,t⟩ := select_tight p d
  have q := p.sub i
  have u : Dense E 2 := ⟨t.active,t.size.ge⟩
  by_contra! b
  have c := crosses (l.sub i) (show Covers E H from fun _ a => h (a.up i)) b
  have y := few q t (no_even_part (r:=1) q u c)
  obtain ⟨J,K,L,a⟩ := three_rows (r:=0) q u
  have := seven a c
  omega

lemma class_cost (p : Pairs F) (d : Dense F 3) (l : Lower w F k)
    {α : Boundary.Tag V} (i : α ∈ signatures F) :
    4*k + mass w (part F α) ≤ mass w F := by
  obtain ⟨E,u,h,c⟩ := Boundary.deleting (r:=2) p d i
  have a := cover (p.sub u) h (l.sub u) c
  have q : mass w (F \ part F α) + mass w (part F α) = mass w F :=
    sum_sdiff (show part F α ⊆ F from part_sub)
  omega

theorem rank_four (p : Pairs F) (d : Dense F 3) (l : Lower w F k) :
    9*k ≤ 2*mass w F := by
  obtain ⟨E,u,t⟩ := select_tight p d
  have v := mass_le w u
  have h := l.sub u
  have b : Dense E 3 := ⟨t.active,t.size.ge⟩
  have y := p.sub u
  by_contra! g
  have a (α) (i : α ∈ signatures E) := class_cost y b h i
  have q : ∀ α ∈ signatures E, ¬ Euler (part E α) := by
    intro α i e
    have := h (show Row E (part E α) from ⟨part_sub,e,populated i⟩)
    have := a _ i
    omega
  have r := few y t q
  have s := sum_le_sum fun α i => show mass w (part E α) ≤ mass w E - 4*k by
    have := a α i
    omega
  have f : ∑ α ∈ signatures E, mass w (part E α) = mass w E := total_parts E w
  rw [f,sum_const,smul_eq_mul] at s
  have := s.trans (Nat.mul_le_mul_right _ r)
  have := cover y ⟨b.1,by have := b.2;omega⟩ h (H:=E) (fun _ j => j.sub)
  omega

#print axioms cover
#print axioms class_cost
#print axioms rank_four
end Bounds614.Metric
