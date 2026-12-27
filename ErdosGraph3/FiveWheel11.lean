import ErdosGraph3.FiveWheel11Entries
import ErdosGraph3.FiveWheel11Patterns
import ErdosGraph3.FiveWheel12

/-!
# Erdős 811, rainbow wheels on five vertices from eleven colours

The separate eleven-colour certificate uses centred vectors.
Starting at twelve colours the uniform certificate gives the
stronger denominator 425. We count ordered tuples admitting some
ordering as a rainbow wheel, with no chosen hub in advance.
-/

namespace Bounds811.Five.Wheel11
open Finset Filter SimpleGraph
open scoped Classical

theorem certified : data.Works .wheel factor := data.fixed .wheel margins entries patterns

variable {V : Type*} [Fintype V] {m d : ℕ} {c : V → V → C m}

theorem count (hm : 11 ≤ m) (h : Balanced c d) :
    Fintype.card V ^ 5 ≤ 2480 * (Fintype.card V + #(Host.wheel.witnesses c)) := by
  rcases hm.eq_or_lt with eq|lt
  · subst m
    simpa only [Host.loss,factor,reduceCtorEq,if_false] using
      Host.count (den := factor) certified (by decide) h
  exact (Wheel12.count lt h).trans (Nat.mul_le_mul_right _ (by decide))

theorem fraction [Nonempty V] (hm : 11 ≤ m) (h : Balanced c d) (hd : 0 < d) :
    Fintype.card V ^ 5 ≤ 2817 * #(Host.wheel.witnesses c) := by
  have small : 12 ≤ Fintype.card V := (Nat.succ_le_succ hm).trans (initial_order h hd)
  have a := Nat.mul_le_mul_right (Fintype.card V) (Nat.pow_le_pow_left small 4)
  rw [← pow_succ,show 4+1 = 5 from rfl] at a
  have b := count hm h
  omega

theorem rainbow [Nonempty V] (hm : 11 ≤ m) (h : Balanced c d) (hd : 0 < d) :
    Host.wheel.Contains c := by
  have p := (show 0 < Fintype.card V ^ 5 by positivity).trans_le (fraction hm h hd)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_mul_pos_left p)
  obtain ⟨σ,_,inj,w⟩ := (mem_filter.mp hv).2
  exact ⟨node v ∘ σ,inj,w⟩

theorem graph {X : Type*} [Fintype X] {G : SimpleGraph X} {B : Finset X}
    (hm : 11 ≤ G.edgeSet.ncard) (fit : Host.wheel.Fits G B) (build : Grows G B univ) :
    ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD G.edgeSet.ncard] →
      ∀ L : TopEdgeLabeling (Fin n) (Fin G.edgeSet.ncard),
        (∀ i v, ((L.labelGraph i).neighborSet v).ncard = (n-1)/G.edgeSet.ncard) →
        ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  let m := G.edgeSet.ncard
  have hm' : 11 ≤ m := hm
  have mp : 0 < m := by omega
  have : NeZero G.edgeSet.ncard := ⟨by omega⟩
  filter_upwards [eventually_ge_atTop (m * (Fintype.card X + 1) + 1)] with n hn
  intro _ L h
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have sz : Fintype.card X + 1 ≤ (n-1)/m := by
    rw [Nat.le_div_iff_mul_le mp,mul_comm]
    omega
  have hc := of_edge_labeling h
  have core := rainbow hm hc (by change 0 < (n-1)/m; omega)
  obtain ⟨_,p⟩ := build.embed (Host.start hc core fit) hc (by simp [C])
    ((Nat.le_succ _).trans sz)
  exact graph_copy p

#print axioms count
#print axioms fraction
#print axioms rainbow
#print axioms graph
end Bounds811.Five.Wheel11
