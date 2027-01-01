import ErdosGraph3.DegenerateComponent

/-!
# A clique without a two-neighbour extension

Thin means that every outside vertex has at most one
neighbour in each clique of the specified size. This
gives a common opposite neighbour in the clique to
any smaller set outside it. The idea is related to
Theorem 4 of Burr, Erdős, Faudree and Schelp (1989).
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


def Thin (C : SimpleGraph W) (S : Finset W) (n : ℕ) :=
  ∀ X ⊆ S, C.IsClique (X : Set W) → #X = n →
    ∀ v ∈ S \ X, End C X v

lemma Thin.restrict (h : Thin C S n) (u : T ⊆ S) : Thin C T n :=
  fun X j c w v t => h X (j.trans u) c w v
    (mem_sdiff.mpr ⟨u (mem_sdiff.mp t).1,(mem_sdiff.mp t).2⟩)

lemma common (h : ∀ v ∈ T, End C X v) (j : Disjoint T X) (b : #T < #X) :
    ∃ x ∈ X, ∀ v ∈ T, Cᶜ.Adj x v := by
  let Y := T.biUnion (near C X)
  have k : #Y ≤ #T := by
    apply card_biUnion_le.trans
    have a (v : W) (i : v ∈ T) : #(near C X v) ≤ 1 := by
      rw [card_le_one]
      intro y q z r
      obtain ⟨l,p⟩ := mem_near.mp q
      obtain ⟨m,s⟩ := mem_near.mp r
      exact h v i y l z m p s
    simpa using sum_le_sum (s := T) (g := fun _ => 1) a
  have u : ¬X ⊆ Y := fun m => b.not_ge ((card_le_card m).trans k)
  obtain ⟨x,i,q⟩ := not_subset.mp u
  refine ⟨x,i,fun v a => ⟨fun e => disjoint_left.mp j a (e ▸ i),?_⟩⟩
  intro e
  exact q (mem_biUnion.mpr ⟨v,a,mem_near.mpr ⟨i,e.symm⟩⟩)

lemma Thin.cross (h : Thin C S n) (i : X ⊆ S) (c : C.IsClique (X : Set W))
    (s : #X = n) (j : T ⊆ S \ X) (a : Y ⊆ X) (b : #T < #Y) :
    ∃ x ∈ Y, ∀ v ∈ T, Cᶜ.Adj x v :=
  common (fun v t => (h X i c s v (j t)).mono a)
    (sdiff_disjoint.mono j a) b

#print axioms Thin.restrict
#print axioms common
#print axioms Thin.cross
end Bounds545.Bridge
