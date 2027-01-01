import ErdosGraph3.GraphStarAccumulate

/-!
# Graph extensions tested on arbitrary root events

Assume a one-position star estimate off an exceptional set for
each extra vertex. Integrating out the extra vertices gives a
two-sided estimate whose main term scales with the root mask.
-/

noncomputable section
namespace Bounds562.Star.Graph
open Finset Real Split
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  {S : I → Law X} {T : I → I → X → X → ℝ}
  {E : Finset I} {i : I}
  {L H R δ ε b a c d e A B : ℝ} {n : ℕ}

variable {M : (I → X) → ℝ}

variable {r : I → ℕ}

structure Local (S : I → Law X) (T : I → I → X → X → ℝ) (E : Finset I)
    (L a R : ℝ) : Prop where
  cap : ∀ i ∈ E, ∀ j x w, 0 ≤ T i j x w ∧ T i j x w ≤ exp L
  tail : ∀ i ∈ E, pr (productLaw S)
    (fun x => a < |z (S i) (kernel (T i)) x - 1|) ≤ exp (-R)

lemma Local.mono {D : Finset I} (u : Local S T E L a R) (h : D ⊆ E) : Local S T D L a R :=
  ⟨fun j p => u.cap j (h p),fun j p => u.tail j (h p)⟩

def fee (n : ℕ) (L R : ℝ) := exp (n*(n*L)+n*L-R)

theorem Local.increment (l : 0 ≤ L) (u : 0 ≤ a) (g : Fintype.card I = n)
    (j : i ∉ E) (p : ∀ k ∈ E, r k ≤ r i) (w : Ordered T (insert i E) r)
    (v : Local S T (insert i E) L a R) (d : Roots (insert i E) M)
    (h : ∀ x, 0 ≤ M x ∧ M x ≤ 1) :
    |integral S T (insert i E) M - integral S T E M| ≤
      a * integral S T E M + fee n L R := by
  have k := v.mono (subset_insert i E)
  have q : ∀ x, 0 ≤ M x * weight T E x ∧ M x * weight T E x ≤ exp (n*(n*L)) := by
    intro x
    have t := weight_max g l k.cap x
    exact ⟨mul_nonneg (h x).1 t.1,
      (mul_le_of_le_one_left t.1 (h x).2).trans t.2⟩
  have f : i ∈ insert i E := mem_insert_self _ _
  have c : ∀ x, 0 ≤ z (S i) (kernel (T i)) x ∧ z (S i) (kernel (T i)) x ≤ exp (n*L) :=
    fun x => ⟨mean_nonneg _ (fun t => (kernel_max g l (v.cap i f) x t).1),
      mean_le _ (fun t => (kernel_max g l (v.cap i f) x t).2)⟩
  rw [peel S j p w d,fee,sub_eq_add_neg _ R,exp_add,exp_add]
  exact step_bound _ u (one_le_exp (by positivity)) (exp_pos _).le q c (v.tail i f)

theorem masked (l : 0 ≤ L) (u : 0 ≤ a) (g : Fintype.card I = n)
    (w : Ordered T E r) (v : Local S T E L a R) (d : Roots E M)
    (h : ∀ x, 0 ≤ M x ∧ M x ≤ 1) :
    |integral S T E M - mean (productLaw S) M| ≤
      error E.card a (fee n L R) (mean (productLaw S) M) := by
  induction E using Finset.induction_on_max_value r with
  | empty => simp [integral,weight,error]
  | insert i E j p ih =>
    have q := subset_insert i E
    rw [card_insert_of_notMem j]
    exact accrue u (exp_pos _).le (ih (w.mono q) (v.mono q) (d.mono q))
      (v.increment l u g j p w d h)

#print axioms Local.increment
#print axioms masked
end Bounds562.Star.Graph
