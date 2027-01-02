import ErdosGraph3.InducedCyclesSeven

/-!
# A sharp obstruction from the cycle space

The seven patterns would require at least fourteen incidences
at vertices of degree at least three, while there are at most twelve.
Consequently an excess of three edges requires n ≥ 3k−1.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

lemma no_even_part (p : Pairs F) (d : Dense F (r+1)) (h : Cross F) :
    ∀ s ∈ signatures F, ¬ Euler (part F s) := by
  intro s j q
  obtain ⟨e,i,rfl⟩ := mem_image.mp j
  have a : Row F (part F (sig F e)) := ⟨part_sub,q,_,part_of i⟩
  obtain ⟨K,b⟩ := row (p.sub (erase_subset e F)) (d.drop p i)
  have c := b.up (erase_subset _ _)
  have eq : ∀ J : Finset (Finset V), J ∆ K ∆ J = K := by
    intro J
    ext f
    simp only [mem_symmDiff]
    tauto
  obtain ⟨f,u,v,_⟩ := h a c a (by rw [eq]; exact c)
  exact disjoint_left.mp (miss_part b) u v

/-- A cover of all even subfamilies must weigh at least four times k. -/
theorem cover_bound (p : Pairs F) (d : Dense F 2) (l : Long z F k)
    (h : Covers F H) : 4*k ≤ weight z H := by
  obtain ⟨E,i,t⟩ := select_tight p d
  have q := p.sub i
  have u : Dense E 2 := ⟨t.active,t.size.ge⟩
  by_contra! b
  have c := intersect_of_small (l.sub i) (show Covers E H from fun _ a => h (a.up i)) b
  have y := few q t (no_even_part (r:=1) q u c)
  obtain ⟨J,K,L,a⟩ := three_rows (r:=0) q u
  have := seven a c
  omega

theorem third (g : Avoids G S k) (p : 3000 ≤ k) (h : #S+1 < 3*k) :
    #(edges G S) ≤ target (#S) k + 2 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := reduce (r:=2) g p (by omega) (by omega)
  have := cover_bound d ⟨t.active,t.size.ge⟩ l (H:=F) (fun _ j => j.sub)
  omega

#print axioms no_even_part
#print axioms cover_bound
#print axioms third
end Bounds614.Cycles
