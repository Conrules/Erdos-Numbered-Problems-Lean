import ErdosGraph3.RainbowRestore
import ErdosGraph3.RainbowMoments

/-!
# Independent sets of unavailable middle vertices for every pole pair

The set U need not come from edge deletion. To realize a matching,
one may first make every forbidden column monochromatic. No column
of this kind occurs in a rainbow biclique.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] {c : V → V → A} {x y : V} {d : ℕ}

def Avoiding (c : V → V → A) (x y : V) (U : Finset V) : Prop :=
  x ≠ y ∧ ∃ Z : Finset V, #Z*2 = Fintype.card A ∧
    (∀ z ∈ Z, x ≠ z ∧ y ≠ z ∧ z ∉ U) ∧
    Function.Bijective (fun p : Z × Bool => leg c x y p.1 p.2)

def mute (c : V → V → A) (U : Finset V) (x z : V) : A :=
  if z ∈ U then c z z else c x z

def kept (c : V → V → A) (x y : V) (U : Finset V) (i j : A) : ℝ :=
  (∑ z ∈ Uᶜ, hit c x z i * hit c y z j)+hit c x y i * hit c x y j

omit [Fintype V] in
theorem avoiding_of_muted {U : Finset V} (h : RainbowAt (mute c U) x y) :
    Avoiding c x y U := by
  obtain ⟨ne,Z,sz,clean,inj,sur⟩ := h
  have dis : ∀ z ∈ Z, z ∉ U := by
    intro z hz ban
    have bad : (⟨z,hz⟩,true) = ((⟨z,hz⟩,false) : Z × Bool) :=
      inj (by simp [leg,mute,ban])
    simp at bad
  have e : (fun p : Z × Bool => leg c x y p.1 p.2) =
      (fun p : Z × Bool => leg (mute c U) x y p.1 p.2) := by
    funext p
    simp [leg,mute,dis _ p.1.2]
  exact ⟨ne,Z,sz,fun z hz => ⟨(clean z hz).1,(clean z hz).2,dis z hz⟩,
    by rw [e]; exact ⟨inj,sur⟩⟩

omit [Fintype A] in
theorem kept_support (c : V → V → A) (x y : V) (U : Finset V) :
    Supported (palette (mute c U) x y) (kept c x y U) := by
  intro i j ne h
  by_contra bad
  apply h
  have zero : ∀ z ∈ Uᶜ, hit c x z i * hit c y z j = 0 := by
    intro z hz
    by_cases a : x ≠ z ∧ c x z = i
    · by_cases b : y ≠ z ∧ c y z = j
      · exact (bad ⟨ne,z,a.1,b.1,by simp [mute,mem_compl.mp hz,a.2,b.2]⟩).elim
      · simp [hit,b]
    · simp [hit,a]
  have extra : hit c x y i * hit c x y j = 0 := by
    unfold hit
    split_ifs <;> simp_all
  rw [kept,sum_eq_zero zero,extra,zero_add]

omit [Fintype A] in
theorem kept_bounds (c : V → V → A) (x y : V) (U : Finset V) (i j : A) :
    0 ≤ kept c x y U i j ∧ kept c x y U i j ≤ complete c x y i j := by
  have p : ∀ a b z : V, 0 ≤ hit c a z i * hit c b z j := by
    intro a b z
    unfold hit
    split_ifs <;> norm_num
  exact ⟨add_nonneg (sum_nonneg fun z _ => p x y z) (p x x y),
    add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => p x y z)) _⟩

theorem missing_card (c : V → V → A) (x y : V) (U : Finset V) :
    missing (complete c x y) (kept c x y U) ≤ #U := by
  have e : ∀ i j, complete c x y i j - kept c x y U i j =
      ∑ z ∈ U, hit c x z i * hit c y z j := by
    intro i j
    unfold complete walks kept
    rw [← sum_add_sum_compl U (fun z => hit c x z i*hit c y z j)]
    ring
  unfold missing
  simp_rw [e]
  have a : ∀ i, ∑ j, ∑ z ∈ U, hit c x z i * hit c y z j =
      ∑ z ∈ U, hit c x z i * (if y = z then 0 else 1) := by
    intro i
    rw [sum_comm]
    simp_rw [← mul_sum,hit_sum]
  simp_rw [a]
  rw [sum_comm]
  simp_rw [← sum_mul,hit_sum]
  have b : ∑ z ∈ U, (if x = z then (0:ℝ) else 1)*(if y = z then 0 else 1)
      ≤ ∑ _z ∈ U, (1:ℝ) := by
    refine sum_le_sum fun z _ => ?_
    split_ifs <;> norm_num
  simpa using b

theorem banned_bound (h : Balanced c d) (he : Even (Fintype.card A))
    (hm : 2 < Fintype.card A) (ne : x ≠ y) {U : Finset V} (no : ¬ Avoiding c x y U) :
    2*(Fintype.card A:ℝ)*d^2 ≤
      ((Fintype.card A:ℝ)-2)*credit c x y + 4*d*T c x y +
        ((Fintype.card A:ℝ)-3)*T c x y^2 + 2*Fintype.card A*d*(#U:ℝ) := by
  have q := kept_bounds c x y U
  have p : ¬ ∃ P : (palette (mute c U) x y).Subgraph, P.IsPerfectMatching := by
    rintro ⟨P,hp⟩
    exact no (avoiding_of_muted (from_matching ne hp))
  have a := trace_missing he hm p (kept_support c x y U) (h.row x y) (h.col x y)
    (fun i j => (q i j).1) (fun i j => (q i j).2)
  rw [complete_trace c ne] at a
  have b := mul_le_mul_of_nonneg_right (completion_bound c ne)
    (sub_nonneg.mpr (show (2:ℝ) ≤ Fintype.card A by exact_mod_cast hm.le))
  have z := mul_le_mul_of_nonneg_left (missing_card c x y U)
    (show 0 ≤ 2*(Fintype.card A:ℝ)*d by positivity)
  unfold credit T
  linarith only [a,b,z]

#print axioms banned_bound
end Bounds811
