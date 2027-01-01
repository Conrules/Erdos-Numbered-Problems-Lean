import ErdosGraph3.TreeBushBase

/-!
# Projecting a path onto pairs

Take one leaf from each side branch of a path to a terminal
leaf p. The colour of any triple from these leaves agrees with
the colour obtained from a pair in that triple and p.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

structure Path (e : V → V → I) (c : Finset V → Bool) (p : V) (S : Finset V) : Prop where
  outside : p ∉ S
  labels : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → e x y = e x p ∨ e x y = e y p
  project : ∀ E ⊆ S, #E = 3 → ∃ Q ⊆ E, #Q = 2 ∧ c E = c (insert p Q)

def Reaches (e : V → V → I) (c : Finset V → Bool) (d : ℕ) (S : Finset V) :=
  ∃ p ∈ S, ∃ X ⊆ S, #X = d ∧ Path e c p X

lemma Reaches.zero (e : V → V → I) (c : Finset V → Bool) (a : S.Nonempty) :
    Reaches e c 0 S := by
  obtain ⟨p,i⟩ := a
  refine ⟨p,i,∅,empty_subset _,rfl,notMem_empty _,by simp,?_⟩
  intro E j h
  simp [subset_empty.mp j] at h

lemma Path.step (g : Path e c p X) (t : Fork e c L R)
    (h : x ∈ L) (i : p ∈ R) (u : X ⊆ R) : Path e c p (insert x X) := by
  obtain ⟨a,v⟩ := t.label
  obtain ⟨f,w⟩ := t.right
  have n : x ∉ X := fun j => disjoint_left.mp t.sep h (u j)
  refine ⟨?_,?_,?_⟩
  · exact fun j => (disjoint_left.mp t.sep h)
      (((mem_insert.mp j).resolve_right g.outside) ▸ i)
  · intro y b z d l
    rcases mem_insert.mp b with rfl|byx
    · have q := u ((mem_insert.mp d).resolve_left l.symm)
      exact .inl ((v _ h _ q).1.trans (v _ h _ i).1.symm)
    rcases mem_insert.mp d with rfl|dzx
    · exact .inr ((v _ h _ (u byx)).2.trans (v _ h _ i).1.symm)
    exact g.labels y byx z dzx l
  intro E j q
  by_cases r : x ∈ E
  · have s : E.erase x ⊆ X := by
      intro y m
      obtain ⟨d,k⟩ := mem_erase.mp m
      exact (mem_insert.mp (j k)).resolve_left d
    obtain ⟨y,z,l,b⟩ := card_eq_two.mp
      (show #(E.erase x) = 2 by rw [card_erase_of_mem r,q])
    have m : E = {x,y,z} := by rw [←insert_erase r,b]
    rw [b] at s
    have a := s (show y ∈ ({y,z} : Finset V) by simp)
    have d := s (show z ∈ ({y,z} : Finset V) by simp)
    have ny : x ≠ y := fun o => n (o ▸ a)
    have nz : x ≠ z := fun o => n (o ▸ d)
    have yp : y ≠ p := fun o => g.outside (o ▸ a)
    have zp : z ≠ p := fun o => g.outside (o ▸ d)
    have eq : c E = f (e y z) := by
      rw [m,insert_comm x y,pair_comm x z]
      exact w y (u a) z (u d) l x h
    rcases g.labels y a z d l with k|k
    · refine ⟨{x,y},by rw [m]; simp,by simp [ny],?_⟩
      rw [eq,k,pair_comm x y,insert_comm p y]
      exact (w y (u a) p i yp x h).symm
    refine ⟨{x,z},by rw [m]; simp,by simp [nz],?_⟩
    rw [eq,k,pair_comm x z,insert_comm p z]
    exact (w z (u d) p i zp x h).symm
  exact g.project E (fun _ m => (mem_insert.mp (j m)).resolve_left
    (fun o => r (o ▸ m))) q

#print axioms Path.step
end Bounds564
