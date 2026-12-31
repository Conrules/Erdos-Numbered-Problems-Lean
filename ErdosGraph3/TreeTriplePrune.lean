import ErdosGraph3.TreeTripleJoin

/-!
# Two prunings whose heights add to at least the original height

Use both subtrees at the root colour, and keep the higher of
the two subtrees of the other colour. This argument still works
when the pair test depends on the complete splitting node.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i : I} {p q s t : ℕ}

lemma Slice.single (x : V) (e : V → V → I) (c : Finset V → Bool)
    (f : I → Bool) (z : Bool) : Slice e c {x} f z 0 := by
  refine ⟨_,Subset.rfl,.leaf x,?_⟩
  intro u i v j d
  exact (d ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)).elim

theorem Tree.prune (g : Tree e c h S) (f : I → Bool) :
    ∃ p q, p ≤ h ∧ q ≤ h ∧ h ≤ p+q ∧
      Slice e c S f false p ∧ Slice e c S f true q := by
  induction g with
  | leaf x => exact ⟨0,0,le_rfl,le_rfl,le_rfl,.single x e c f false,.single x e c f true⟩
  | @join h L R cut _ _ left right =>
    obtain ⟨i,l⟩ := cut.label
    obtain ⟨p,q,a,b,u,w,x⟩ := left
    obtain ⟨s,t,d,k,v,y,z⟩ := right
    cases r : f i
    · exact ⟨min p s+1,max q t,by omega,by omega,by omega,
        Slice.join cut l r w y,x.either z⟩
    · exact ⟨max p s,min q t+1,by omega,by omega,by omega,
        w.either y,Slice.join cut l r x z⟩

#print axioms Tree.prune
end Bounds564
