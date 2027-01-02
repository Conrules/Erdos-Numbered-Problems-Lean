import ErdosGraph3.InducedCoverAdjacent

/-!
# When the two unmatched vertices are nonadjacent

Each misses one of the four vertices. These two exceptions must
be distinct and adjacent, giving three paths of lengths two, two
and three.
-/

noncomputable section
namespace Bounds614.Packing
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

variable {U W R' : Finset V} {u v : V}

open Six

open Squares (Face Link List4)

lemma missing (v : #T = 4) (h : #(near G T u) = 3) :
    ∃ x ∈ T, ¬ G.Adj u x ∧ ∀ z ∈ T, z ≠ x → G.Adj u z := by
  obtain ⟨x,i,j⟩ := not_subset.mp (show ¬ T ⊆ near G T u from
    fun q => by have := card_le_card q; omega)
  have e : near G T u = T.erase x := eq_of_subset_of_card_le
    (fun _ g => mem_erase.mpr ⟨fun a => j (a ▸ g),(mem_near.mp g).1⟩)
    (by rw [card_erase_of_mem i,v,h])
  refine ⟨x,i,fun r => j (mem_near.mpr ⟨i,r⟩),?_⟩
  intro z q w
  have a : z ∈ near G T u := by rw [e];exact mem_erase.mpr ⟨w,q⟩
  exact (mem_near.mp a).2

lemma front_apart (g : Ten G S) (b : B ⊆ S) (r : Rest G B T u v)
    (e : ¬G.Adj u v) : ∃ p, List4 T p ∧ Front G u v p := by
  have p : #(near G T u) = 3 := by rw [r.contacts.1,if_neg e]
  have q : #(near G T v) = 3 := by rw [r.contacts.2,if_neg e]
  obtain ⟨x,i,h,a⟩ := missing r.size q
  obtain ⟨y,j,l,c⟩ := missing r.size p
  have m : x ≠ y := by
    rintro rfl
    have d := r.sub.trans b
    refine r.ne (twin_test g (b r.left_mem) (b r.right_mem)
      (T:=T.erase x) (by rw [card_erase_of_mem i,r.size]) ?_ ?_)
    · intro z t
      obtain ⟨o,f⟩ := mem_erase.mp t
      exact mem_near.mpr ⟨d f,c _ f o⟩
    intro z t
    obtain ⟨o,f⟩ := mem_erase.mp t
    exact mem_near.mpr ⟨d f,a _ f o⟩
  have s := c _ i m
  have t := a _ j m.symm
  have d : G.Adj x y := by
    have w := r.eqn x
    rw [r.on_set _ i,if_pos s,if_neg h] at w
    obtain ⟨z,k⟩ := card_pos.mp (show 0 < #(near G T x) by
      change 0 < deg G T x;omega)
    obtain ⟨o,f⟩ := mem_near.mp k
    by_cases y' : z = y
    · exact y' ▸ f
    exact (g.non_triangle (b r.left_mem) (b (r.sub i)) (b (r.sub o)) s (c z o y') f).elim
  let D := T \ {x,y}
  have n : #D = 2 := by
    unfold D
    rw [card_sdiff_of_subset (insert_subset i (singleton_subset_iff.mpr j)),card_pair m,r.size]
  obtain ⟨z,o,w,f,z'⟩ := one_lt_card.mp (show 1 < #D by omega)
  have k : Disjoint ({z,x} : Finset V) {w,y} := by
    have j := (mem_sdiff.mp o).2
    have i := (mem_sdiff.mp f).2
    simp only [mem_insert,mem_singleton,not_or] at i j
    simp [z'.symm,m.symm,Ne.symm j.2,i.1]
  obtain ⟨o',o''⟩ := mem_sdiff.mp o
  obtain ⟨f',f''⟩ := mem_sdiff.mp f
  simp only [mem_insert,mem_singleton,not_or] at o'' f''
  have v := union_subset (insert_subset o' (singleton_subset_iff.mpr i))
    (insert_subset f' (singleton_subset_iff.mpr j))
  exact ⟨_,list_pairs k v (show z ∈ ({z,x} : Finset V) by simp) (show x ∈ ({z,x} : Finset V) by simp)
    (show w ∈ ({w,y} : Finset V) by simp) (show y ∈ ({w,y} : Finset V) by simp) o''.1 f''.2,
    c _ o' o''.2,a _ f' f''.1,s,t,d,Or.inr ⟨c _ f' f''.2,a _ o' o''.1⟩⟩

#print axioms missing
#print axioms front_apart
end Bounds614.Packing
