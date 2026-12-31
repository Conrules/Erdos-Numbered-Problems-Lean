import ErdosGraph3.SkewDensityThreshold

/-!
# The zero-density endpoint

A set has positive mass exactly when it is not a clique of the other
colour. At α = 0 the balanced colourings avoid monochromatic cliques.
-/

noncomputable section
namespace Bounds563.Inverse
open Finset SimpleGraph Real Filter RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S X Y : Finset V} {x y : V}
  {n m k l j : ℕ} {α β r c : ℝ}

lemma positive_mass (G : SimpleGraph V) (S : Finset V) :
    0 < mass G S ↔ ¬ Gᶜ.IsClique (S : Set V) := by
  constructor
  · intro w h
    have v : mass G S = 0 := by
      apply sum_eq_zero
      intro x i
      have e : near G x S = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro y j
        obtain ⟨l,q⟩ := mem_near.mp j
        exact (h i l q.ne).2 q
      simp [e]
    exact w.ne' v
  intro h
  by_contra! s
  apply h
  intro x i y j d
  refine ⟨d,fun a => ?_⟩
  have g : 0 < (#(near G x S):ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨y,mem_near.mpr ⟨j,a⟩⟩)
  have v : (#(near G x S):ℝ) ≤ mass G S :=
    single_le_sum (f := fun u => (#(near G u S):ℝ)) (fun _ _ => by positivity) i
  exact g.not_ge (v.trans s)

lemma zero_iff [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    balanced G (m+1) 0 ↔ Avoid G univ m m := by
  simp only [balanced,zero_mul,positive_mass,compl_compl]
  constructor
  · intro h
    constructor
    · intro S _ l
      exact le_of_not_gt fun g => (h S g).2 l
    intro S _ l
    exact le_of_not_gt fun g => (h S g).1 l
  intro h S i
  exact ⟨fun l => Nat.not_lt_of_le (h.2 (subset_univ _) l) i,
    fun l => Nat.not_lt_of_le (h.1 (subset_univ _) l) i⟩
#print axioms positive_mass
#print axioms zero_iff
end Bounds563.Inverse
