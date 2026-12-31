import ErdosGraph3.HyperRamseySharp
import ErdosGraph3.GapLocalRed
import ErdosGraph3.GapRamseySubset

/-!
# Compatibility of the graph and hypergraph formulations

Identify the uniformity-two threshold in the language of coloured
subsets with the complete graph threshold used for Erdős 1029.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

open SimpleGraph

def graph {V : Type} (c : Finset V → Bool) : SimpleGraph V where
  Adj x y := x ≠ y ∧ c {x,y} = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [pair_comm];exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def tint {V : Type} (G : SimpleGraph V) (E : Finset V) : Bool := decide (G.IsClique (E : Set V))

lemma tint_pair {V : Type} [DecidableEq V] (G : SimpleGraph V) {x y : V} (d : x ≠ y) :
    tint G {x,y} = true ↔ G.Adj x y := by
  simp [tint,d]

theorem graph_upper (m : ℕ) : R 2 (m+1) ≤ RamseyGaps.diag (m+1) := by
  apply upper.mpr
  intro c
  have p := RamseyGaps.universal m m (graph c)
  rw [RamseyGaps.Avoid,RamseyGaps.limited_iff,RamseyGaps.limited_iff] at p
  rcases not_and_or.mp p with i|i
  · unfold CliqueFree at i
    push Not at i
    obtain ⟨S,h⟩ := i
    refine ⟨S,h.card_eq,true,?_⟩
    intro E a b
    obtain ⟨x,u,y,v,d,rfl⟩ := RamseyGaps.Local.pair_rep (mem_powersetCard.mpr ⟨a,b⟩)
    exact (h.isClique u v d).2
  unfold CliqueFree at i
  push Not at i
  obtain ⟨S,h⟩ := i
  refine ⟨S,h.card_eq,false,?_⟩
  intro E a b
  obtain ⟨x,u,y,v,d,rfl⟩ := RamseyGaps.Local.pair_rep (mem_powersetCard.mpr ⟨a,b⟩)
  exact Bool.eq_false_iff.mpr (fun j => (h.isClique u v d).2 ⟨d,j⟩)

theorem graph_lower (m : ℕ) : RamseyGaps.diag (m+1) ≤ R 2 (m+1) := by
  apply RamseyGaps.Forces.upper
  intro G h
  obtain ⟨S,i,z,c⟩ := realizes 2 (m+1) (tint G)
  have e : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → tint G {x,y} = z := by
    intro x u y v d
    exact c _ (insert_subset u (singleton_subset_iff.mpr v)) (by simp [d])
  suffices #S ≤ m by omega
  cases z
  · apply h.2 (subset_univ S)
    intro x u y v d
    exact ⟨d,fun f => Bool.false_ne_true ((e x u y v d).symm.trans ((tint_pair G d).mpr f))⟩
  apply h.1 (subset_univ S)
  intro x u y v d
  exact (tint_pair G d).mp (e x u y v d)

theorem graph_eq (k : ℕ) (p : 0 < k) : R 2 k = RamseyGaps.diag k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact le_antisymm (graph_upper m) (graph_lower m)

#print axioms graph_eq
end Bounds562
