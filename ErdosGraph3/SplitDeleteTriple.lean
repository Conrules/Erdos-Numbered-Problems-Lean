import ErdosGraph3.SplitDeleteHost

/-!
# Deleting any chosen subfamily of triple factors

Use the product of all graph factors not internal to the removed
triple as singleton masks. Only the caps of the remaining triples
are charged on the middle error. The secondary mask may see any
two vertices of a deleted triple.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable {U V R T : Finset (Finset I)} {G W : Finset I → (I → X) → ℝ}

variable [Fintype I] [Fintype X] {S : I → Law X}

theorem Triples.step (t : Triples S U T G W L D p η ε)
    (w : Bound f 1) (u : ∀ e ∈ U, Seen e 1 f 1)
    (s : V ⊆ T) (i : e ∈ V) (v : Seen e 1 f 1) (q : Seen e 2 g 1) :
    count S f g G W U V ≤ p * count S f g G W U (V.erase e) +
      cost U.card T.card L D p η ε (integral S f) := by
  have hs := (erase_subset e V).trans s
  have l := t.simple e (s i)
  have a := v.mul (outside (k := 1) t.graph.simple e)
  have b := q.mul (another (k := 2) (t.simple.mono hs) l.1 (notMem_erase e V))
  have r := (t.test e (s i)).lift (host_on t.graph.simple e) l.2.1 a b
  simp only [one_mul,assemble,put_back i] at r
  rw [add_assoc] at r
  exact r.trans (add_le_add le_rfl (t.control w u sdiff_subset hs))

theorem Triples.nonneg (t : Triples S U T G W L D p η ε)
    (w : Bound f 1) (h : Bound g 1) (s : R ⊆ T) :
    0 ≤ count S f g G W U R :=
  mean_nonneg _ fun x => mul_nonneg (mul_nonneg (mul_nonneg (w.2 x).1 (h.2 x).1)
    ((t.simple.mono s).nonneg x)) (t.graph.simple.nonneg x)

theorem Triples.remove (t : Triples S U T G W L D p η ε)
    (w : Bound f 1) (h : Bound g 1) (u : ∀ e ∈ U, Seen e 1 f 1)
    (s : R ⊆ T) (v : ∀ e ∈ T, e ∉ R → Seen e 1 f 1 ∧ Seen e 2 g 1) :
    count S f g G W U T ≤ budget p T.card (count S f g G W U R)
      (cost U.card T.card L D p η ε (integral S f)) := by
  apply iterate t.graph.mult (t.pos_cost w) (t.nonneg w h s) s
  exact fun _ _ b e i j => t.step w u b i (v e (b i) j).1 (v e (b i) j).2

#print axioms Triples.step
#print axioms Triples.remove
end Bounds562.Star.Delete
