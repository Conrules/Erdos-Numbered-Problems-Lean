import ErdosGraph3.InducedMetricParity

/-!
# Reduction to minimum degree three

Minimize the dense family, then suppress a vertex of degree two
whenever one remains. Each suppression strictly reduces the order.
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

lemma shrink (p : Pairs F) (t : Tight F 4) (l : Lower w F k)
    (m : 2*mass w F < 11*k) (v : inc F x = 2) :
    ∃ E u, Pairs E ∧ Dense E 4 ∧ Lower u E k ∧ mass u E = mass w F ∧
      (∀ z, RootParity z w F → RootParity z u E) ∧ #(nodes E) < #(nodes F) := by
  obtain ⟨H,S,rfl,b,q,a⟩ := star_split p x
  have d : Dense (H ∪ spokes x S) 4 := ⟨t.active,t.size.ge⟩
  have i := no_shortcut p d l m b q (a.trans v)
  refine ⟨insert S H,bypass w x S,?_,(star_dense b q i (a.trans v)).mp d,
    shortcut_lower l p b q (a.trans v),conserved w b i,
    fun _ j => j.step q (a.trans v),?_⟩
  · intro f y
    exact (mem_insert.mp y).elim (fun r => by rw [r,a,v]) (fun r => p _ (mem_union_left _ r))
  rw [(star_count b q (card_pos.mp (by omega))).2,(inserted i).2]
  omega

theorem suppress {F : Finset (Finset V)} {w : Finset V → ℕ} (p : Pairs F) (d : Dense F 4) (l : Lower w F k)
    (m : 2*mass w F < 11*k) :
    ∃ E u, Pairs E ∧ Tight E 4 ∧ Lower u E k ∧ mass u E ≤ mass w F ∧
      (∀ z, RootParity z w F → RootParity z u E) ∧ ∀ x ∈ nodes E, 3 ≤ inc E x := by
  obtain ⟨H,i,t⟩ := select_tight p d
  have v := mass_le w i
  by_cases r : ∀ x ∈ nodes H, 3 ≤ inc H x
  · exact ⟨H,w,p.sub i,t,l.sub i,v,fun _ a => a.sub i,r⟩
  push Not at r
  obtain ⟨x,j,b⟩ := r
  have := t.low _ j
  obtain ⟨J,f,u,a,g,q,y,z⟩ := shrink (p.sub i) t (l.sub i) (by omega)
    (show inc H x = 2 by omega)
  obtain ⟨E,s,h,e,w',c,b',v'⟩ := suppress (F:=J) (w:=f) u a g (by omega)
  exact ⟨E,s,h,e,w',by omega,fun z' o => b' z' (y z' (o.sub i)),v'⟩
termination_by #(nodes F)
decreasing_by exact z.trans_le (card_le_card (nodes_sub i))

#print axioms shrink
#print axioms suppress
end Bounds614.Metric
