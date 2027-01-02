import ErdosGraph3.InducedSquaresMatch

/-!
# Coordinatizing the two faces

Use one opposite pair on the first square and pull back an
opposite pair on the second square. There are two possible alignments.
-/

noncomputable section
namespace Bounds614.Squares
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

structure List4 (A : Finset V) (p : Fin 4 → V) : Prop where
  inj : Function.Injective p
  inside : ∀ i, p i ∈ A

lemma complete_list (b : #A = 4) (i : x ∈ A) (j : y ∈ A) (s : y ≠ x)
    (l : z ∈ A) (p : z ≠ x) (q : z ≠ y) :
    ∃ r, List4 A r ∧ r 0 = x ∧ r 1 = y ∧ r 2 = z := by
  have v : #(((A.erase x).erase y).erase z) = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨q,mem_erase.mpr ⟨p,l⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨s,j⟩),card_erase_of_mem i,b]
  obtain ⟨w,u⟩ := card_pos.mp (show 0 < #(((A.erase x).erase y).erase z) by
    rw [v]; decide)
  simp only [mem_erase] at u
  obtain ⟨c,d,e,h⟩ := u
  refine ⟨![x,y,z,w],⟨?_,?_⟩,rfl,rfl,rfl⟩
  · intro m n
    fin_cases m <;> fin_cases n <;>
      simp [s,s.symm,p,p.symm,q,q.symm,c,c.symm,d,d.symm,e,e.symm]
  · intro m
    fin_cases m <;> simp [i,j,l,h]

def special (cube : Bool) : Fin 4 := if cube then 1 else 2

theorem lists {f : V → V} (link : Link G A B f) (a : Face G A) (b : Face G B) :
    ∃ (p : Fin 4 → V) (cube : Bool), List4 A p ∧
      ¬G.Adj (p 0) (p 1) ∧ ¬G.Adj (f (p 0)) (f (p (special cube))) := by
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < #A by rw [a.card]; decide)
  obtain ⟨y,j,s,o⟩ := opposite a i
  obtain ⟨t,m,r,n⟩ := opposite b (link.target _ i)
  rw [←link.onto] at m
  obtain ⟨z,l,rfl⟩ := mem_image.mp m
  by_cases q : z = y
  · subst z
    have h : #((A.erase x).erase y) = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨s,j⟩),card_erase_of_mem i,a.card]
    obtain ⟨u,v⟩ := card_pos.mp (show 0 < #((A.erase x).erase y) by rw [h]; decide)
    simp only [mem_erase] at v
    obtain ⟨p,w,g,e,_⟩ := complete_list a.card i j s v.2.2 v.2.1 v.1
    exact ⟨p,true,w,by rw [g,e]; exact o,by rw [g,show special true = 1 from rfl,e]; exact n⟩
  obtain ⟨p,w,g,e,d⟩ := complete_list a.card i j s l (fun ht => r (congrArg f ht)) q
  exact ⟨p,false,w,by rw [g,e]; exact o,by rw [g,show special false = 2 from rfl,d]; exact n⟩

#print axioms complete_list
#print axioms lists
end Bounds614.Squares
