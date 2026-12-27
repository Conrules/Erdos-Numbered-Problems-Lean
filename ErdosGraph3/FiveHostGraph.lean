import ErdosGraph3.FiveHostCount
import ErdosGraph3.FourGraph

/-!
# Extending five-vertex rainbow subgraphs in the graph formulation

The initial graph may be any subgraph of the chosen host, even on
fewer than five vertices. Further vertices can be isolated or have
a single earlier neighbour. The bound on their number is explicit.
-/

namespace Bounds811.Five.Host
open Finset SimpleGraph Filter
open scoped Classical

variable {V X : Type*} {m d den lo : ℕ} {c : V → V → C m}
  {k : Host} {G : SimpleGraph X} {B : Finset X} {D : Atlas 10}

/-- The induced graph on B embeds as a subgraph of k. -/
def Fits (k : Host) (G : SimpleGraph X) (B : Finset X) : Prop :=
  ∃ f : X → Pos, Set.InjOn f ↑B ∧
    ∀ i ∈ B, ∀ j ∈ B, G.Adj i j → k.Uses (f i) (f j)

def Contains (k : Host) (c : V → V → C m) : Prop :=
  ∃ u : Pos → V, Function.Injective u ∧ k.Rainbow c u

variable [Fintype V]

theorem from_count (h : Balanced c d) (ok : D.Checked lo k den) (hm : lo ≤ m)
    (mp : 0 < m) (loss : den * k.loss (Fintype.card V) < Fintype.card V ^ 5) :
    k.Contains c := by
  have a := Host.count (ok.works hm) mp h
  have p : 0 < #(k.witnesses c) := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,add_zero] at a
    exact (not_le_of_gt loss) a
  obtain ⟨v,hv⟩ := card_pos.mp p
  obtain ⟨σ,_,inj,w⟩ := (mem_filter.mp hv).2
  exact ⟨node v ∘ σ,inj,w⟩

theorem from_rigid (h : Balanced c d) (ok : D.Checked lo k den) (hm : lo ≤ m)
    (mp : 0 < m) (hk : k ≠ .split) (size : den < Fintype.card V ^ 4) : k.Contains c := by
  have pos : 0 < Fintype.card V := by
    by_contra! a
    rw [Nat.eq_zero_of_le_zero a] at size
    simp at size
  apply from_count h ok hm mp
  rw [loss,if_neg hk,pow_succ]
  exact Nat.mul_lt_mul_of_pos_right size pos

theorem from_large (h : Balanced c d) (ok : D.Checked lo k den) (hm : lo ≤ m)
    (mp : 0 < m) (size : 6*den < Fintype.card V) : k.Contains c := by
  have pos : 0 < Fintype.card V := by omega
  by_cases hk : k = .split
  · apply from_count h ok hm mp
    rw [loss,if_pos hk,← mul_assoc,mul_comm den,pow_succ' (Fintype.card V) 4]
    exact Nat.mul_lt_mul_of_pos_right size (by positivity)
  apply from_rigid h ok hm mp hk
  exact lt_of_lt_of_le (by omega : den < Fintype.card V)
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)

private theorem read_ordered (h : Balanced c d) (u : Pos → V) (x y : Pos) :
    c (u (ordered x y).1) (u (ordered x y).2) = c (u x) (u y) := by
  rcases le_total x y with l|l
  · rw [ordered,min_eq_left l,max_eq_right l]
  · rw [ordered,min_eq_right l,max_eq_left l]; exact h.symm _ _

theorem start (h : Balanced c d) (core : k.Contains c) (fit : k.Fits G B) :
    ∃ f, Placed G c B f := by
  obtain ⟨u,inj,nd⟩ := core
  obtain ⟨p,ip,hp⟩ := fit
  refine ⟨u ∘ p,fun i hi j hj e => ip hi hj (inj e),?_⟩
  intro i hi j hj ij x hx y hy xy eq
  have a := hp i hi j hj ij
  have b := hp x hx y hy xy
  have e : ordered (p i) (p j) = ordered (p x) (p y) := by
    apply List.inj_on_of_nodup_map nd a b
    rw [read_ordered h,read_ordered h]
    exact eq
  rw [ordered_eq] at e
  apply Sym2.eq_iff.mpr
  rcases e with e|e
  · exact Or.inl ⟨ip hi hx e.1,ip hj hy e.2⟩
  · exact Or.inr ⟨ip hi hy e.1,ip hj hx e.2⟩

variable [Fintype X] [NeZero m]

theorem extend (ok : D.Checked lo k den) (hm : lo ≤ m) (fit : k.Fits G B)
    (build : Grows G B univ) (edges : G.edgeSet.ncard ≤ m)
    {L : TopEdgeLabeling V (Fin m)}
    (h : ∀ i v, ((L.labelGraph i).neighborSet v).ncard = d)
    (size : 6*den < Fintype.card V) (large : Fintype.card X ≤ d) :
    ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  have hc := of_edge_labeling h
  have core := from_large hc ok hm (Nat.pos_of_ne_zero (NeZero.ne m)) size
  obtain ⟨_,p⟩ := build.embed (start hc core fit) hc (by simpa [C] using edges) large
  exact graph_copy p

theorem graph (ok : D.Checked lo k den) (hm : lo ≤ m) (fit : k.Fits G B)
    (build : Grows G B univ) (edges : G.edgeSet.ncard = m) :
    ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD G.edgeSet.ncard] →
      ∀ L : TopEdgeLabeling (Fin n) (Fin G.edgeSet.ncard),
        (∀ i v, ((L.labelGraph i).neighborSet v).ncard = (n-1)/G.edgeSet.ncard) →
        ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  rw [edges]
  filter_upwards [eventually_ge_atTop (max (6*den) (m*Fintype.card X) + 1)] with n hn
  intro _ L h
  exact extend ok hm fit build edges.le h (by rw [Fintype.card_fin]; omega)
    (by rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne m)),mul_comm]; omega)

#print axioms from_rigid
#print axioms graph
end Bounds811.Five.Host
