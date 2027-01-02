import ErdosGraph3.SplitDeleteTriple

/-!
# Upper deletion with arbitrary retained pair and triple scopes

A fixed primary mask meets all graph edges and all deleted triples
in at most one coordinate. The secondary mask may meet a deleted
triple in two coordinates. Host pairs of retained triples are kept.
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

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem mix_bound (w : Bound f 1) (h : Bound g 1) (a : Simple R 3 W D) :
    Bound (mix f g W R) (exp (R.card*D)) := by
  refine ⟨(exp_pos _).le,fun x => ⟨mul_nonneg ((w.mul h).2 x).1 (a.nonneg x),?_⟩⟩
  have j := (w.mul h).2 x
  rw [one_mul] at j
  refine (mul_le_of_le_one_left (a.nonneg x) j.2).trans ?_
  rw [exp_nat_mul,← prod_const]
  exact prod_le_prod (fun b hb => ((a b hb).2.2.2 x).1) (fun b hb => ((a b hb).2.2.2 x).2)

omit [Fintype I] [Fintype X] in
theorem mix_seen (v : Seen e 1 f 1) (z : Seen e 1 g 1) (a : Simple R 3 W D)
    (j : e.card = 2) (u : ∀ b ∈ R, ¬ e ⊆ b) :
    Seen e 1 (mix f g W R) (exp (R.card*D)) := by
  have s := layers_seen (n := 1) (e := e) a (fun b hb => proper (u b hb) j)
  unfold mix
  simpa only [one_mul] using (v.mul z).mul s

theorem Triples.combined (t : Triples S U T G W L D p η ε)
    (w : Bound f 1) (h : Bound g 1) (u : ∀ e ∈ U, Seen e 1 f 1)
    (s : R ⊆ T) (v : ∀ e ∈ T, e ∉ R → Seen e 1 f 1 ∧ Seen e 2 g 1)
    (k : V ⊆ U) (j : ∀ e ∈ U, e ∉ V → Seen e 1 g 1 ∧ ∀ b ∈ R, ¬e ⊆ b) :
    count S f g G W U T ≤ budget p T.card
      (budget p U.card (count S f g G W V R) (exp (R.card*D)*exp (U.card*L)*ε))
      (cost U.card T.card L D p η ε (integral S f)) := by
  have a := t.simple.mono s
  have b := t.graph.remove k (mix_bound w h a) (fun e he q =>
    mix_seen (u e he) (j e he q).1 a (t.graph.simple e he).1 (j e he q).2)
  refine (t.remove w h u s v).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add b le_rfl)
    (pow_nonneg (zero_le_one.trans t.graph.mult) _)

#print axioms mix_seen
#print axioms Triples.combined
end Bounds562.Star.Delete
