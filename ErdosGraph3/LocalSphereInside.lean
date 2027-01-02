import ErdosGraph3.LocalSphereFan
import ErdosGraph3.LocalSphereCap

/-!
# Degree constraints at every distance layer

A predecessor accounts for one neighbour. Adding k more
neighbours in the ball would force excess k−1 on at most
p vertices. Thus each layer has maximum degree below k.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

theorem contacts (g : Limit G p r) (f : Floor G S p) (a : Fit p r k (i+1))
    (s : x ∈ S) (v : z ∈ shell G S x (i+1)) (j : w ∈ disk G S x i) (e : G.Adj z w) :
    #((near G (disk G S x (i+1)) z).erase w) < k := by
  by_contra! l
  obtain ⟨B,u,t⟩ := exists_subset_card_eq l
  have b : B ⊆ disk G S x (i+1) := fun y q =>
    (mem_near.mp (mem_erase.mp (u q)).2).1
  have c : z ∉ B := fun q => (mem_near.mp (mem_erase.mp (u q)).2).2.ne rfl
  have n : w ∉ B := fun q => (mem_erase.mp (u q)).1 rfl
  obtain ⟨T,d,h,m,y,R,o⟩ := fan s (ring_mem.mp v).2 j b c
  have p₀ : insert w B ⊆ near G (insert z T) z := by
    refine insert_subset (mem_near.mpr ⟨mem_insert_of_mem h,e⟩) fun u₁ u₂ => ?_
    exact mem_near.mpr ⟨mem_insert_of_mem (m u₂),(mem_near.mp (mem_erase.mp (u u₂)).2).2⟩
  have p₁ : k+1 ≤ deg G (insert z T) z := by
    have q := card_le_card p₀
    rw [card_insert_of_notMem n,t] at q
    exact q
  rw [t] at o
  exact reject g f (by have := a.cap; omega) d R (entry v).1 y
    ((Nat.add_le_add_right o 1).trans a.cost) p₁

lemma alone (G : SimpleGraph V) (x : V) : deg G {x} x = 0 := by
  have v : near G {x} x = ∅ := by
    ext y
    simp [mem_near]
    exact fun e h => h.ne e.symm
  rw [deg,v,card_empty]

theorem inward (g : Limit G p r) (f : Floor G S p) (a : Fit p r k i)
    (s : x ∈ S) (v : z ∈ shell G S x i) : deg G (disk G S x i) z ≤ k := by
  cases i with
  | zero =>
    rw [shell,mem_singleton] at v
    subst z
    rw [disk,alone]
    exact Nat.zero_le _
  | succ i =>
    obtain ⟨_,w,j,e⟩ := entry v
    have b := contacts g f a s v j e
    rw [card_erase_of_mem (mem_near.mpr ⟨old j,e⟩)] at b
    unfold deg
    omega

theorem inside (g : Limit G p r) (f : Floor G S p) (a : Fit p r k i)
    (s : x ∈ S) (v : z ∈ shell G S x i) : deg G (shell G S x i) z < k := by
  cases i with
  | zero =>
    rw [shell,mem_singleton] at v
    subst z
    rw [shell,alone]
    exact a.pos
  | succ i =>
    obtain ⟨_,w,j,e⟩ := entry v
    refine lt_of_le_of_lt (card_le_card ?_) (contacts g f a s v j e)
    intro u t
    obtain ⟨l,b⟩ := mem_near.mp t
    exact mem_erase.mpr ⟨fun q => (ring_mem.mp l).2 (q.symm ▸ j),mem_near.mpr ⟨boundary l,b⟩⟩

#print axioms contacts
#print axioms inward
#print axioms inside
end Bounds667.Sphere
