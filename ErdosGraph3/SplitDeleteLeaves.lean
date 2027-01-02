import ErdosGraph3.SplitDeleteIndependent

/-!
# A masked test on an arbitrary list of independent leaves

A relation on the leaves only has to be tested after deleting all
factors meeting a leaf. Every factor may meet one leaf, and the centre
mask can be an arbitrary function of all the other positions. This
is the upper deletion used in estimate (2.15) of Hexagon 2612.02598v2.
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

variable {O Z : Finset I}

def Leaves (Z : Finset I) (U T : Finset (Finset I)) :=
  (∀ e ∈ U, (Z ∩ e).card ≤ 1) ∧ (∀ e ∈ T, (Z ∩ e).card ≤ 1)

omit [Fintype I] [Fintype X] in
theorem missed (s : Simple U (k+1) G L)
    (i : e ∈ U) (m : e ∉ host U O) : (O ∩ e).card ≤ k :=
  proper (fun h => m (mem_filter.mpr ⟨i,h⟩)) (s e i).1

omit [Fintype I] [Fintype X] in
theorem left_host (i : e ∈ U) (m : e ∉ host U O) (r : a ∈ host T O) : ¬e ⊆ a :=
  fun s => m (mem_filter.mpr ⟨i,s.trans (mem_filter.mp r).2⟩)

theorem Triples.leaves (t : Triples S U T G W L D p η ε) (z : Leaves Z U T)
    (u : On Z f) (w : Bound f 1) (v : On O g) (h : Bound g 1) (d : Disjoint Z O) :
    count S f g G W U T ≤
      (p^(U.card+T.card)*centre S g G W U T O + Delete.middle U.card T.card D p η)
        * integral S f + sharp U.card T.card L D p η ε := by
  have q := t.upper (R := host T O) (V := host U O) w h
    (fun e i => u.seen w (z.1 e i)) (filter_subset _ _)
    (fun e i m => ⟨u.seen w (z.2 e i),v.seen h (missed (k := 2) t.simple i m)⟩)
    (filter_subset _ _)
    (fun _ i m => ⟨v.seen h (missed (k := 1) t.graph.simple i m),
      fun _ r => left_host i m r⟩)
  rw [t.factor u v d] at q
  linarith only [q]

theorem Triples.mark (t : Triples S U T G W L D p η ε) (z : Leaves Z U T)
    (u : On Z f) (w : Bound f 1) (v : On O g) (h : Bound g 1)
    (m : ∀ e ∈ T, ¬e ⊆ O) :
    count S f g G W U T ≤
      p^(U.card+T.card)*density S (fun x => f x * g x) G (host U O) +
      Delete.middle U.card T.card D p η * integral S f + sharp U.card T.card L D p η ε := by
  have q := t.upper (R := ∅) (V := host U O) w h (fun e i => u.seen w (z.1 e i))
    (empty_subset _) (fun e i _ => ⟨u.seen w (z.2 e i),
      v.seen h (proper (k := 2) (m e i) (t.simple e i).1)⟩) (filter_subset _ _)
    (fun _ i n => ⟨v.seen h (missed (k := 1) t.graph.simple i n),by simp⟩)
  have eqn : mix f g W ∅ = fun x => f x * g x := by funext x; simp [mix,layers]
  rwa [count, count, eqn] at q

#print axioms Triples.leaves
#print axioms Triples.mark
end Bounds562.Star.Delete
