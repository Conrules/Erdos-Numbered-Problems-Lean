import ErdosGraph3.InducedCyclesHigh

/-!
# Three independent rows

Erase two pivot edges to get a third row independently of the first two.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

/-- Independence of three rows, written out in the cycle space over two elements. -/
structure Triple (F J K L : Finset (Finset V)) : Prop where
  a : Row F J
  b : Row F K
  c : Row F L
  ab : Row F (J ∆ K)
  bc : Row F (K ∆ L)
  ca : Row F (L ∆ J)
  abc : Row F (J ∆ K ∆ L)

lemma Triple.rotate (a : Triple F J K L) : Triple F K L J := by
  refine ⟨a.b,a.c,a.a,a.bc,a.ca,a.ab,?_⟩
  rw [symmDiff_comm _ J,←symmDiff_assoc]
  exact a.abc

theorem three_rows (p : Pairs F) (d : Dense F (r+2)) : ∃ J K L, Triple F J K L := by
  obtain ⟨J,K,a,b,e,i,j⟩ := rows (r:=r+1) p d
  obtain ⟨f,u⟩ := b.active
  have m : f ∈ F.erase e :=
    mem_erase.mpr ⟨fun h => j (h ▸ u),b.sub u⟩
  have p' := p.sub (erase_subset e F)
  have d' := d.drop p (a.sub i)
  obtain ⟨L,y⟩ := row (p'.sub (erase_subset _ _)) (d'.drop p' m)
  have c := y.up ((erase_subset _ _).trans (erase_subset _ _))
  have w : e ∉ L := fun h => notMem_erase _ _ (mem_erase.mp (y.sub h)).2
  have v : f ∉ L := fun h => notMem_erase _ _ (y.sub h)
  have ab := a.add b (fun h => j (h ▸ i))
  refine ⟨J,K,L,a,b,c,ab,b.add c (fun h => v (h ▸ u)),
    c.add a (fun h => w (h.symm ▸ i)),ab.add c ?_⟩
  intro h
  have : e ∈ J ∆ K := mem_symmDiff.mpr (.inl ⟨i,j⟩)
  exact w (h ▸ this)

#print axioms Triple.rotate
#print axioms three_rows
end Bounds614.Cycles
