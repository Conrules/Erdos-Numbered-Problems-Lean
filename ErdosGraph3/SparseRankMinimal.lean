import ErdosGraph3.SparseRankAtoms

/-!
# Avoiding all small dense configurations at once

At order k=r+b the threshold is a+1 edges. After the strict
overloads have been removed we need only avoid minimal tight
configurations. Their sizes are at most a+1.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {V : Type*} {a b r k n m d s t : ℕ} {A B U S P Q : Finset (Finset V)}
  {e f g : Finset V}

lemma Tight.bound (p : Tight a b r A) (d : 0 < b) (s : order A ≤ r+b) : #A ≤ a+1 := by
  have t := Nat.mul_le_mul_left a s
  unfold Tight at p
  exact Nat.le_of_mul_le_mul_left (by linarith only [p,t] : b*#A ≤ b*(a+1)) d

lemma Mild.small_atoms (p : Mild a b r (3*(r+b)) U) (d : ¬a ∣ b) (t : 0 < b) :
    Sparse U (atoms a b r (r+b) U) (a+1) := by
  apply p.sparse d
  intro A h
  have g := (mem_atoms.mp h).2
  exact g.tight.bound t g.small

lemma Tight.minimal_subset (p : Tight a b r A) (h : 2 ≤ #A) (s : order A ≤ k) :
    ∃ B ⊆ A, Atom a b r k B := by
  let F := A.powerset.filter (fun B => 2 ≤ #B ∧ Tight a b r B)
  have g : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,p⟩
  obtain ⟨B,u,w⟩ := exists_min_image F card ⟨A,g⟩
  obtain ⟨b,d,t⟩ := mem_filter.mp u
  have m := mem_powerset.mp b
  refine ⟨B,m,d,(order_mono m).trans s,t,?_⟩
  intro C v c e
  exact eq_of_subset_of_card_le v (w _ (mem_filter.mpr
    ⟨mem_powerset.mpr (v.trans m),c,e⟩))

theorem Mild.strict (p : Mild a b r (3*k) U)
    (w : S ⊆ U) (q : Free (atoms a b r k U) S) : Strict a b r k S := by
  intro A u h d
  have l := p A (u.trans w) (card_pos.mp (by omega)) (d.trans (by omega))
  apply lt_of_le_of_ne l
  intro t
  obtain ⟨B,b,f⟩ := Tight.minimal_subset t h d
  exact q B (mem_atoms.mpr ⟨(b.trans u).trans w,f⟩) (b.trans u)

theorem Strict.excludes (p : Strict a b r (r+b) U) (hp : 0 < a) (s : A ⊆ U)
    (h : order A ≤ r+b) : #A ≤ a := by
  by_cases e : 2 ≤ #A
  · have l := p _ s e h
    have v := Nat.mul_le_mul_left a h
    have u : b*#A < b*(a+1) := by linarith only [l,v]
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left u (Nat.zero_le _))
  omega

#print axioms Tight.minimal_subset
#print axioms Mild.strict
#print axioms Strict.excludes
end Bounds766.Rank
