import ErdosGraph3.RamseyShapeTracing

/-!
# Lifting every subset of a caterpillar's levels

The original caterpillar need not bend in a fixed direction.
Any chosen subset of its splitting coordinates can be realized
exactly, by a minor on one more vertex than the number of chosen
coordinates.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L R A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

lemma Minor.comb_of (h : Minor u t) (a : Comb t) : Comb u := by
  have := h.grow
  rw [←no_gap] at a ⊢
  omega

theorem Form.count (f : Form S t) (a : Comb t) : #(levels S) + 1 = #S := by
  induction t generalizing S with
  | tip => rw [f.single_levels,f.size,mass,card_empty]
  | join p q b d =>
    rw [Form] at f
    obtain ⟨i,L,R,s,rfl,l,h⟩ := f
    rw [s.trace,card_union_of_disjoint s.disjoint]
    rcases comb.mp a with ⟨rfl,y⟩|⟨rfl,y⟩
    · rw [l.single_levels,empty_union,card_insert_of_notMem s.fresh.2,d h y,l.size,mass,add_comm]
    rw [h.single_levels,union_empty,card_insert_of_notMem s.fresh.1,b l y,h.size,mass]

theorem Form.lift_levels (f : Form S t) (a : Comb t) (u : D ⊆ levels S) :
    ∃ T ⊆ S, ∃ v, Minor v t ∧ Form T v ∧ levels T = D := by
  induction t generalizing D S with
  | tip =>
    rw [f.single_levels,subset_empty] at u
    exact ⟨S,Subset.rfl,_,.refl _,f,f.single_levels.trans u.symm⟩
  | join p q b d =>
    rw [Form] at f
    obtain ⟨i,L,R,s,rfl,l,h⟩ := f
    rw [s.trace] at u
    have u : D.erase i ⊆ levels L ∪ levels R := by
      intro j e
      obtain ⟨g,m⟩ := mem_erase.mp e
      exact (mem_insert.mp (u m)).resolve_left g
    rcases comb.mp a with ⟨rfl,y⟩|⟨rfl,y⟩
    · rw [l.single_levels,empty_union] at u
      obtain ⟨B,m,w,z,g,o⟩ := d h y u
      by_cases j : i ∈ D
      · have t := s.restrict Subset.rfl m s.left g.nonempty
        exact ⟨L ∪ B,union_subset_union Subset.rfl m,_,.both (.refl _) z,
          Form.joined t l g,by rw [t.trace,l.single_levels,empty_union,o,insert_erase j]⟩
      exact ⟨B,m.trans subset_union_right,_,.right z,g,o.trans (erase_eq_of_notMem j)⟩
    rw [h.single_levels,union_empty] at u
    obtain ⟨A,m,w,z,g,o⟩ := b l y u
    by_cases j : i ∈ D
    · have t := s.restrict m Subset.rfl g.nonempty s.right
      exact ⟨A ∪ R,union_subset_union m Subset.rfl,_,.both z (.refl _),
        Form.joined t g h,by rw [t.trace,h.single_levels,union_empty,o,insert_erase j]⟩
    exact ⟨A,m.trans subset_union_left,_,.left z,g,o.trans (erase_eq_of_notMem j)⟩

#print axioms Form.count
#print axioms Form.lift_levels
end Bounds562.Step
