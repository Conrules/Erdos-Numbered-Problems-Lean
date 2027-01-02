import ErdosGraph3.InducedCyclesParity

/-!
# The first two independent even sets

Deleting a pivot edge guarantees a second nonempty row.
The xor bound yields the threshold 2n ≥ 5k for an excess of two.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

/-- A nonempty even subfamily. -/
structure Row (F J : Finset (Finset V)) : Prop where
  sub : J ⊆ F
  even : Euler J
  active : J.Nonempty

lemma Row.up (a : Row F J) (i : F ⊆ E) : Row E J := ⟨a.sub.trans i,a.even,a.active⟩

lemma Row.add (a : Row F J) (b : Row F K) (t : J ≠ K) : Row F (J ∆ K) :=
  ⟨xor_sub a.sub b.sub,a.even.xor b.even,symmDiff_nonempty.mpr t⟩

lemma Row.bound (a : Row F J) (l : Long z F k) : 2*k ≤ weight z J :=
  l a.sub a.active a.even

lemma row (p : Pairs F) (d : Dense F r) : ∃ J, Row F J := by
  obtain ⟨J,i,c⟩ := d.circuit p
  exact ⟨J,i,c.euler,c.1⟩

lemma rows (p : Pairs F) (d : Dense F (r+1)) :
    ∃ J K, Row F J ∧ Row F K ∧ ∃ e ∈ J, e ∉ K := by
  obtain ⟨J,a⟩ := row p d
  obtain ⟨e,i⟩ := a.active
  obtain ⟨K,b⟩ := row (p.sub (erase_subset _ _)) (d.drop p (a.sub i))
  exact ⟨J,K,a,b.up (erase_subset _ _),e,i,fun h => notMem_erase _ _ (b.sub h)⟩

theorem two_rows (p : Pairs F) (d : Dense F (r+1)) (l : Long z F k) :
    3*k ≤ weight z F := by
  obtain ⟨J,K,a,b,e,i,j⟩ := rows p d
  have c := a.add b (fun h => j (h ▸ i))
  have := a.bound l
  have := b.bound l
  have := c.bound l
  have := triangle z a.sub b.sub
  omega

theorem second (g : Avoids G S k) (p : 3000 ≤ k) (h : 2*#S < 5*k) :
    #(edges G S) ≤ target (#S) k + 1 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := reduce (r:=1) g p (by omega) (by omega)
  have := two_rows (r:=0) d ⟨t.active,t.size.ge⟩ l
  omega

#print axioms rows
#print axioms two_rows
#print axioms second
end Bounds614.Cycles
