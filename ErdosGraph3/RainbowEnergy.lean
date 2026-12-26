import ErdosGraph3.RainbowRows

/-!
# Tutte's theorem with a quadratic obstruction

Let M have constant row and column sums D, with arbitrary signs.
Failure of a perfect matching in the off-diagonal support implies
energy(M) ≥ 2 D². Every diagonal shift preserves the obstruction.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {A : Type*} [Fintype A] {G : SimpleGraph A} {M : A → A → ℝ} {D : ℝ}

theorem sum_block_fees (h : Barrier G) (supp : Supported G M)
    (rows : ∀ i, ∑ j, M i j = D) :
    2*D^2 ≤ ∑ i ∈ h.cutᶜ, fees h.cut (M i) := by
  have a : ∑ _B ∈ h.parts, 2*D^2 ≤
      ∑ B ∈ h.parts, ((#h.cut:ℝ)+2)*∑ i ∈ B, fees h.cut (M i) :=
    sum_le_sum fun _ hb => block_fee h supp rows hb
  have b : ((#h.cut:ℝ)+2) ≤ #h.parts := by exact_mod_cast h.many
  have sub : h.parts.biUnion id ⊆ h.cutᶜ := by
    intro i hi
    obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
    exact mem_compl.mpr (Finset.disjoint_left.mp (h.off B hb) hi)
  have y : ∑ B ∈ h.parts, ∑ i ∈ B, fees h.cut (M i) ≤ ∑ i ∈ h.cutᶜ, fees h.cut (M i) := by
    change ∑ B ∈ h.parts, ∑ i ∈ id B, fees h.cut (M i) ≤ _
    rw [← sum_biUnion h.apart]
    exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ => fees_nonneg _ _
  rw [sum_const,nsmul_eq_mul,← mul_sum] at a
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < #h.cut+2)
  exact ((mul_le_mul_of_nonneg_right b (by positivity)).trans a).trans
    (mul_le_mul_of_nonneg_left y (by positivity))

theorem fees_upper (S : Finset A) (M : A → A → ℝ) :
    ∑ i ∈ Sᶜ, fees S (M i) ≤
      (∑ i ∈ Sᶜ, ∑ j, M i j ^ 2) + ∑ j ∈ S, ∑ i, M i j ^ 2 := by
  unfold fees
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  rw [sum_comm]
  exact sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem tutte_energy (he : Even (Fintype.card A))
    (no : ¬ ∃ P : G.Subgraph, P.IsPerfectMatching) (supp : Supported G M)
    (rows : ∀ i, ∑ j, M i j = D) (cols : ∀ j, ∑ i, M i j = D) :
    2*D^2 ≤ energy M := by
  obtain ⟨h⟩ := barrier_exists he no
  have tr : Supported G (fun i j => M j i) :=
    fun i j ne neq => (supp j i ne.symm neq).symm
  have a := (sum_block_fees h supp rows).trans (fees_upper h.cut M)
  have b := (sum_block_fees h tr cols).trans (fees_upper h.cut (fun i j => M j i))
  have l := sum_add_sum_compl h.cut (fun i => ∑ j, M i j ^ 2)
  have r := sum_add_sum_compl h.cut (fun j => ∑ i, M i j ^ 2)
  have c : ∑ j, ∑ i, M i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 := sum_comm
  rw [c] at r
  unfold energy
  linarith only [a,b,l,r]

def diagonal (M : A → A → ℝ) : ℝ := ∑ i, M i i
def shift (M : A → A → ℝ) (t : ℝ) (i j : A) : ℝ := M i j + if i = j then t else 0

theorem shift_energy (M : A → A → ℝ) (t : ℝ) :
    energy (shift M t) = energy M + 2*t*diagonal M + Fintype.card A*t^2 := by
  have eq : ∀ i j, shift M t i j ^ 2 =
      M i j ^ 2 + if i = j then 2*t*M i i+t^2 else 0 := by
    intro i j
    by_cases h : i = j
    · subst j; simp [shift]; ring
    · simp [shift,h]
  simp only [energy,eq,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,
    nsmul_eq_mul,card_univ,← mul_sum,diagonal,add_assoc]

theorem trace_barrier (he : Even (Fintype.card A)) (hm : 2 < Fintype.card A)
    (no : ¬ ∃ P : G.Subgraph, P.IsPerfectMatching) (supp : Supported G M)
    (rows : ∀ i, ∑ j, M i j = D) (cols : ∀ j, ∑ i, M i j = D) :
    2*D^2*((Fintype.card A:ℝ)-2) + (diagonal M-2*D)^2 ≤
      energy M*((Fintype.card A:ℝ)-2) := by
  let t := (2*D-diagonal M)/((Fintype.card A:ℝ)-2)
  have ps : 0 < (Fintype.card A:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hm)
  have e : t*((Fintype.card A:ℝ)-2) = 2*D-diagonal M := div_mul_cancel₀ _ ps.ne'
  have tr : Supported G (shift M t) := by
    intro i j ij ne
    exact supp i j ij (by simpa only [shift,if_neg ij,add_zero] using ne)
  have b := tutte_energy he no tr (D := D+t)
    (fun i => by simp [shift,sum_add_distrib,rows])
    (fun j => by simp [shift,sum_add_distrib,cols])
  rw [shift_energy] at b
  have z := mul_le_mul_of_nonneg_right b ps.le
  have hq := congrArg (fun v : ℝ => v^2) e
  have ht := congrArg (fun v : ℝ => v*(2*D-diagonal M)) e
  linarith only [z,hq,ht]

#print axioms trace_barrier
end Bounds811
