import ErdosGraph3.ChromaTuttePairs

/-!
# Tutte cuts in even order

A violating cut leaves at least two more odd components
than removed vertices. Every universal vertex is therefore
removed by the cut.
-/

noncomputable section
namespace Bounds87.Separator
open Finset SimpleGraph Real
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

abbrev tail (G : SimpleGraph V) (u : Set V) :=
  ((⊤ : G.Subgraph).deleteVerts u).coe

variable [Fintype V] {u : Set V}

lemma cut_gap (e : Even (Nat.card V)) (h : G.IsTutteViolator u) :
    u.ncard + 2 ≤ (tail G u).oddComponents.ncard := by
  have g : Odd (tail G u).oddComponents.ncard ↔ Odd u.ncard := by
    rw [odd_ncard_oddComponents,Nat.card_coe_set_eq,Subgraph.deleteVerts_verts,
      show (⊤ : G.Subgraph).verts = Set.univ from rfl,show Set.univ \ u = uᶜ by ext; simp,Set.odd_ncard_compl_iff e]
  change u.ncard < (tail G u).oddComponents.ncard at h
  rw [Nat.odd_iff,Nat.odd_iff] at g
  omega

lemma cut_universal (e : Even (Nat.card V)) (h : G.IsTutteViolator u)
    (s : ∀ y, x ≠ y → G.Adj x y) : x ∈ u := by
  by_contra j
  let v : ((⊤ : G.Subgraph).deleteVerts u).verts := ⟨x,Set.mem_univ _,j⟩
  have r (c : (tail G u).ConnectedComponent) : (tail G u).connectedComponentMk v = c := by
    induction c using ConnectedComponent.ind with
    | _ w =>
      rcases eq_or_ne v w with l|l
      · rw [l]
      apply ConnectedComponent.connectedComponentMk_eq_of_adj
      exact Subgraph.deleteVerts_adj.mpr
        ⟨v.property.1,v.property.2,w.property.1,w.property.2,s _ (fun a => l (Subtype.ext a))⟩
  have b : (tail G u).oddComponents.ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr fun a _ b _ => (r a).symm.trans (r b)
  have := cut_gap e h
  omega

#print axioms cut_gap
#print axioms cut_universal
end Bounds87.Separator
