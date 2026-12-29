import ErdosGraph3.PowerFieldTwo
import ErdosGraph3.FanoLimit

/-!
# The two smallest Turán numbers for six vertices and eight edges

For large n the first two values come from K₃,₃ minus
an edge and K₂,₄ in that order. Every other pattern has
at least ⌊n²/4⌋ as its Turán number. We also compute the
leading term of the gap.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds766.Cut Bounds766.Missing Real Filter
open scoped Topology ENat

variable {n : ℕ} {H K : SimpleGraph (Fin 6)}

lemma hole_shape : Shape hole 3 := by
  refine ⟨{0,1,2},by decide,?_⟩
  simp [hole,across]

/-- A labelled K₂,₄. -/
def rectangle : SimpleGraph (Fin 6) := across {0,1}

lemma rectangle_shape : Shape rectangle 2 := ⟨{0,1},by decide,le_rfl⟩

lemma rectangle_size : rectangle.edgeSet.ncard = 8 := by
  rw [rectangle,across_size,card_compl,Fintype.card_fin]
  decide

theorem six_cut (e : H.edgeSet.ncard = 8) (p : ∃ A, H ≤ across A) :
    Nonempty (H ≃g hole) ∨ Nonempty (H ≃g rectangle) := by
  rcases even_cut (a := 3) rfl (by rw [e]) p with r|r
  · exact .inl (r.rigid hole_shape (e.trans hole_size.symm) (by rw [hole_size]))
  exact .inr (r.rigid rectangle_shape (e.trans rectangle_size.symm)
    (by rw [rectangle_size]; decide))

theorem rectangle_limit :
    Tendsto (fun n : ℕ => (extremalNumber n rectangle:ℝ)/(n*√(n:ℝ))) atTop (𝓝 (√3/2)) := by
  simpa using complete_limit (t := 3) (by decide) rfl rectangle_size rectangle_shape

lemma strict_coeff : 2/√7 < √3/2 := by
  have e : (√3/2)^2 = 3/4 := by rw [div_pow,sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (show Fano.lead^2 < (√3/2)^2 by rw [Fano.lead_sq,e]; norm_num)

theorem gap_limit : Tendsto
    (fun n : ℕ => ((extremalNumber n rectangle:ℝ)-extremalNumber n hole)/(n*√(n:ℝ)))
      atTop (𝓝 (√3/2 - 2/√7)) := by
  simpa only [sub_div] using rectangle_limit.sub Fano.hole_limit

theorem rectangle_small (u : 49 ≤ n) : extremalNumber n rectangle < n^2/4 := by
  refine (cheap_of_order (s := 1) (t := 3) (by omega) (by omega)).lt ?_
  exact cut_price n (A := {0,1}) (by decide) (by decide)
    (show 0 < rectangle.edgeSet.ncard by rw [rectangle_size]; decide)

theorem ordered : ∀ᶠ n : ℕ in atTop, extremalNumber n hole < extremalNumber n rectangle ∧
    extremalNumber n rectangle < n^2/4 := by
  obtain ⟨a,u,v⟩ := exists_between strict_coeff
  filter_upwards [eventually_ge_atTop (49:ℕ),(tendsto_order.1 Fano.hole_limit).2 a u,
    (tendsto_order.1 rectangle_limit).1 a v] with n hn w z
  refine ⟨?_,rectangle_small hn⟩
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := (div_lt_div_iff_of_pos_right (show 0 < n*√(n:ℝ) by positivity)).mp (w.trans z)
  exact_mod_cast h

theorem ranking : ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin 6),
    H.edgeSet.ncard = 8 →
    ((extremalNumber n H < extremalNumber n rectangle ↔ Nonempty (H ≃g hole)) ∧
     (extremalNumber n H = extremalNumber n rectangle ↔ Nonempty (H ≃g rectangle)) ∧
     (extremalNumber n rectangle < extremalNumber n H → n^2/4 ≤ extremalNumber n H)) := by
  filter_upwards [ordered] with n h
  intro H e
  have q (z : extremalNumber n H < n^2/4) := six_cut e (contained_in_cut z)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro lt
    rcases q (lt.trans h.2) with t|i
    · exact t
    obtain ⟨i⟩ := i
    exact (lt.ne (extremalNumber_congr_right i)).elim
  · rintro ⟨i⟩
    rw [extremalNumber_congr_right i]
    exact h.1
  · intro eq
    rcases q (eq.trans_lt h.2) with i|t
    · obtain ⟨i⟩ := i
      rw [extremalNumber_congr_right i] at eq
      exact (h.1.ne eq).elim
    exact t
  · rintro ⟨i⟩
    exact extremalNumber_congr_right i
  intro lt
  by_contra! u
  rcases q u with i|i
  · obtain ⟨i⟩ := i
    rw [extremalNumber_congr_right i] at lt
    exact h.1.not_ge lt.le
  obtain ⟨i⟩ := i
  exact lt.ne (extremalNumber_congr_right i).symm

#print axioms six_cut
#print axioms rectangle_limit
#print axioms gap_limit
#print axioms ordered
#print axioms ranking
end Bounds766.Powers
