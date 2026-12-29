import ErdosGraph3.FanoBipartite
import ErdosGraph3.SevenRowsTransfer

/-!
# Finite bounds for the balanced bipartite Turán problem

Optimize over all graphs on two prescribed parts of size n.
Include the seven-layer graph and add isolated vertices on
both sides if the available order is larger.
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph Bounds766.Squares Bounds766.Missing
open Filter
open scoped Topology ENat
open scoped Classical

variable {n p : ℕ} {G : SimpleGraph (Bool × Fin n)}

def score (G : SimpleGraph (Bool × Fin n)) : ℕ :=
  if Parts G ∧ hole.Free G then G.edgeSet.ncard else 0

/-- The largest size of a K₃,₃ minus an edge free graph inside Kₙ,ₙ. -/
def zar (n : ℕ) : ℕ := sSup (Set.range (score (n := n)))

lemma le_zar (h : Parts G) (v : hole.Free G) : G.edgeSet.ncard ≤ zar n := by
  have e : G.edgeSet.ncard = score G := (if_pos ⟨h,v⟩).symm
  exact le_csSup (Set.finite_range _).bddAbove ⟨G,e.symm⟩

lemma zar_bound (n : ℕ) :
    7*(zar n)^2 ≤ 16*n^3+7*n*(zar n) := by
  obtain ⟨H,e⟩ := (Set.range_nonempty (score (n := n))).csSup_mem (Set.finite_range _)
  change score H = zar n at e
  rw [← e,score]
  split
  next t =>
    have w := Missing.balanced t.2 t.1 (n := n)
      (by rw [side_size,Fintype.card_fin]) (by rw [side_size,Fintype.card_fin])
      (by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin])
    omega
  simp

lemma hole_active (a : Fin 6) : ∃ b, hole.Adj a b := by
  refine ⟨(![3,3,3,0,0,0] : Fin 6 → Fin 6) a,?_⟩
  fin_cases a <;> simp [hole,edge_adj]

theorem embed_lift {F : Type*} [Field F] [Fintype F] (L : Layout F)
    (v : 7*(Fintype.card F)^2 ≤ n) : 28*(Fintype.card F)^3 ≤ zar n := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Pt F) ≤ Fintype.card (Fin n) by rwa [points,Fintype.card_fin])
  let j : Bool × Pt F ↪ Bool × Fin n := Function.Embedding.prodMap
    (Function.Embedding.refl _) i
  have hf : hole.Free ((lift L).map j) :=
    fun k => lift_free L (Seven.reflect_copy hole_active j k)
  have t : Parts ((lift L).map j) := by
    apply parts
    intro a b h
    obtain ⟨x,y,u,rfl,rfl⟩ := (map_adj j (lift L) _ _).mp h
    exact u.1
  have h := le_zar t hf
  rwa [edgeSet_map,Set.ncard_image_of_injective _ j.sym2Map.injective,lift_size] at h

theorem zar_lower (pr : p.Prime) (large : 1400 < p) (r : p % 840 = 839)
    (v : 7*p^2 ≤ n) : 28*p^3 ≤ zar n := by
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨L⟩ := instantiate large r
  have h := embed_lift L (n := n) (by rwa [ZMod.card])
  rwa [ZMod.card] at h

#print axioms zar_bound
#print axioms embed_lift
#print axioms zar_lower
end Bounds766.Fano
