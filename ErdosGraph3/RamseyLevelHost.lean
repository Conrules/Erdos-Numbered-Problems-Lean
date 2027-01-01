import ErdosGraph3.RamseyLevelRead

/-!
# A split with a prescribed lowest coordinate

Embed a one-direction caterpillar using all but the greatest
coordinate of D. The other child has just two points and splits
on j, below every coordinate of D. Coordinates outside D and j
can be fixed to any chosen bit string.
-/

noncomputable section
namespace Bounds562.Step.Pattern
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r d : ℕ} {i j : Fin n} {x y w : Word n}
  {A B S T U V : Finset (Word n)} {D E J : Finset (Fin n)}
  {p q t u v : Shape} {b : Bool}
  {g : Finset (Word n) → Bool} {c : Finset (Fin n) → Bool}

def AboveIndex (j : Fin n) (D : Finset (Fin n)) := ∀ i ∈ D, j < i

def Frozen (S : Finset (Word n)) (w : Word n) (D : Finset (Fin n)) :=
  ∀ x ∈ S, ∀ i ∉ D, x i = w i

structure Host (i j : Fin n) (D : Finset (Fin n)) (A B : Finset (Word n)) : Prop where
  root : Split i A B
  atTop : i ∈ D
  above : AboveIndex j D
  tree : Form A (back (#D-1))
  support : levels A ⊆ D
  two : #B = 2
  bottom : levels B = {j}

lemma placed (D : Finset (Fin n)) (w : Word n) :
    ∃ S, Form S (back #D) ∧ levels S = D ∧ Frozen S w D := by
  obtain ⟨S,g,h⟩ := embed (back #D) D (back_size _).2.le w
  have u : levels S ⊆ D := by
    intro i q
    obtain ⟨x,b,y,t,_,e⟩ := mem.mp q
    by_contra v
    exact e ((h x b i v).trans (h y t i v).symm)
  exact ⟨S,g,eq_of_subset_of_card_le u (number g).ge,h⟩

theorem host (z : AboveIndex j D) (p : D.Nonempty) (w : Word n) :
    ∃ i A B, Host i j D A B ∧ Frozen (A ∪ B) w (insert j D) := by
  let i := D.max' p
  have e : i ∈ D := max'_mem D p
  have a := z i e
  obtain ⟨A,g,h,u⟩ := placed (D.erase i) (Function.update w i false)
  obtain ⟨B,t,l,v⟩ := placed {j} (Function.update w i true)
  have y : Frozen (A ∪ B) w (insert j D) := by
    intro x b r s
    have m : r ∉ D := fun k => s (mem_insert_of_mem k)
    have q : r ≠ i := fun o => m (o ▸ e)
    rcases mem_union.mp b with b|b
    · rw [u _ b _ (fun f => m (mem_erase.mp f).2),Function.update_of_ne q]
    rw [v _ b _ (fun f => s (mem_insert.mpr (.inl (mem_singleton.mp f)))),
      Function.update_of_ne q]
  refine ⟨i,A,B,⟨⟨g.nonempty,t.nonempty,?_,?_,?_⟩,e,z,?_,?_,?_,l⟩,y⟩
  · intro x b
    rw [u _ b _ (notMem_erase _ _),Function.update_self]
  · intro x b
    rw [v _ b _ (by simp [a.ne']),Function.update_self]
  · intro x b x' b' r o
    have q : r ∉ insert j D := by
      intro k
      rcases mem_insert.mp k with rfl|k
      · exact o.not_ge a.le
      exact o.not_ge (le_max' D r k)
    exact (y x b _ q).trans (y x' b' _ q).symm
  · rwa [card_erase_of_mem e] at g
  · rw [h]
    exact erase_subset _ _
  rw [t.size,(back_size _).1,card_singleton]

#print axioms placed
#print axioms host
end Bounds562.Step.Pattern
