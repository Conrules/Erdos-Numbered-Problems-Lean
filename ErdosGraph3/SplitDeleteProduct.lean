import ErdosGraph3.SplitDeleteMask

/-!
# Products over families of scopes

For a deleted pair or triple every different scope of the same
size meets it properly. A pair outside the host of a triple can
therefore be charged as a singleton mask, even at large cap.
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

def layers (G : Finset I → (I → X) → ℝ) (U : Finset (Finset I)) (x : I → X) :=
  ∏ b ∈ U, G b x

def Simple (U : Finset (Finset I)) (k : ℕ) (G : Finset I → (I → X) → ℝ) (L : ℝ) :=
  ∀ e ∈ U, e.card = k ∧ On e (G e) ∧ Bound (G e) (exp L)

def host (U : Finset (Finset I)) (e : Finset I) := U.filter (· ⊆ e)

omit [DecidableEq I] in
theorem Simple.mono (t : Simple U k G L) (v : V ⊆ U) : Simple V k G L :=
  fun e h => t e (v h)

omit [DecidableEq I] in
theorem Simple.nonneg (t : Simple U k G L) (x : I → X) : 0 ≤ layers G U x :=
  prod_nonneg (fun e h => ((t e h).2.2.2 x).1)

theorem host_on (t : Simple U k G L) (e : Finset I) :
    On e (layers G (host U e)) := by
  intro x y h
  apply prod_congr rfl
  intro b hb
  obtain ⟨m,n⟩ := mem_filter.mp hb
  exact (t b m).2.1 x y (fun i g => h i (n g))

theorem layers_seen (t : Simple U k G L) (h : ∀ b ∈ U, (b ∩ e).card ≤ n) :
    Seen e n (layers G U) (exp (U.card*L)) := by
  induction U using Finset.induction_on with
  | empty =>
    unfold layers
    simpa only [prod_empty,card_empty,Nat.cast_zero,zero_mul,exp_zero] using
      Seen.one (X := X) e n
  | @insert a U i ih =>
    have x := t a (mem_insert_self _ _)
    have g := x.2.1.seen x.2.2 (h a (mem_insert_self _ _))
    have j := ih (t.mono (subset_insert _ _)) (fun b v => h b (mem_insert_of_mem v))
    rw [card_insert_of_notMem i,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm _ L,exp_add]
    unfold layers
    simp only [prod_insert i]
    exact g.mul j

theorem proper (h : ¬ e ⊆ a) (n : e.card = k+1) : (a ∩ e).card ≤ k := by
  have j : a ∩ e ⊂ e := ⟨inter_subset_right,fun t => h (t.trans inter_subset_left)⟩
  have u := card_lt_card j
  omega

theorem another (t : Simple U (k+1) G L) (m : e.card = k+1)
    (n : e ∉ U) : Seen e k (layers G U) (exp (U.card*L)) := by
  apply layers_seen t
  intro b hb
  apply proper _ m
  intro s
  have z := eq_of_subset_of_card_le s ((t b hb).1.trans m.symm).le
  exact n (z.symm ▸ hb)

theorem outside (t : Simple U (k+1) G L) (e : Finset I) :
    Seen e k (layers G (U \ host U e)) (exp ((U \ host U e).card*L)) := by
  apply layers_seen (t.mono sdiff_subset)
  intro b hb
  rw [inter_comm]
  apply proper _ (t b (mem_sdiff.mp hb).1).1
  exact fun p => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,p⟩)

#print axioms host_on
#print axioms layers_seen
#print axioms another
#print axioms outside
end Bounds562.Star.Delete
