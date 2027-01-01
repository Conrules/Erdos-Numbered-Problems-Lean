import ErdosGraph3.GapPatternExistence
import ErdosGraph3.GapLocalRed

/-!
# Few exceptional pairs

A constraint fails when at most d variables have one of
the two colours. We count possible exceptions by insertion,
retaining the exact factor of two when d vanishes.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

def small (d : ℕ) (B : Finset V) :=
  B.powerset.filter fun T => #T ≤ d

lemma mem_small : T ∈ small d B ↔ T ⊆ B ∧ #T ≤ d := by
  simp only [small,mem_filter,mem_powerset]

lemma small_card (d : ℕ) (B : Finset V) : #(small d B) ≤ (#B+1)^d := by
  induction d with
  | zero =>
    have u : small 0 B ⊆ {∅} := by
      intro T i
      simpa using (mem_small.mp i).2
    simpa using card_le_card u
  | succ d h =>
    have u : small (d+1) B ⊆ small d B ∪
        B.biUnion (fun x => (small d B).image (insert x)) := by
      intro T i
      obtain ⟨j,r⟩ := mem_small.mp i
      rcases le_or_gt #T d with t|t
      · exact mem_union_left _ (mem_small.mpr ⟨j,t⟩)
      obtain ⟨x,a⟩ := card_pos.mp (Nat.zero_lt_of_lt t)
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,j a,mem_image.mpr
        ⟨T.erase x,mem_small.mpr ⟨(erase_subset _ _).trans j,by
          rw [card_erase_of_mem a];omega⟩,insert_erase a⟩⟩)
    refine (card_le_card u).trans ((card_union_le _ _).trans ?_)
    have t := card_biUnion_le (s := B) (t := fun x => (small d B).image (insert x))
    have g : ∑ x ∈ B, #((small d B).image (insert x)) ≤
        ∑ _x ∈ B, (#B+1)^d := sum_le_sum fun _ _ => card_image_le.trans h
    refine (Nat.add_le_add h (t.trans g)).trans ?_
    rw [sum_const,smul_eq_mul,pow_succ]
    exact le_of_eq (by ring)

def bad (d : ℕ) (B : Finset V) :=
  small d B ∪ (small d B).image (B \ ·)

theorem count_bad (d : ℕ) (B : Finset V) : #(bad d B) ≤ 2*(#B+1)^d := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (small_card d B)
    (card_image_le.trans (small_card d B)))

lemma both (v : T ∩ B ∉ bad d B) :
    d < #(T ∩ B) ∧ d < #(B \ T) := by
  constructor
  · exact lt_of_not_ge fun h => v
      (mem_union.mpr (.inl (mem_small.mpr ⟨inter_subset_right,h⟩)))
  apply lt_of_not_ge
  intro h
  exact v (mem_union.mpr (.inr (mem_image.mpr
    ⟨B \ T,mem_small.mpr ⟨sdiff_subset,h⟩,by rw [sdiff_sdiff_self_left,inter_comm]⟩)))

#print axioms small_card
#print axioms count_bad
#print axioms both
end Bounds87.Dense
