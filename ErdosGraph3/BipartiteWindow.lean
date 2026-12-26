import ErdosGraph3.BipartiteNearDiagonal
import ErdosGraph3.BipartiteScale

/-!
# Applying the rectangular bound to the bordered graph

There are at least (k-1)l high rows, each with t neighbours
in the low class. Use all these rows in the integral estimate.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

def highs (H : Finset V) : Finset (Option V) := H.image some

theorem border_int (G : SimpleGraph V) [DecidableRel G.Adj] (m t b : ℕ) :
    Trace.integral (border G m t b) := by
  rintro (_|i) (_|j)
  · exact ⟨b,by simp [border]⟩
  · exact ⟨drop G m t j,by simp [border]⟩
  · exact ⟨drop G m t i,by simp [border]⟩
  by_cases u : G.Adj i j
  · exact ⟨1,by simp [border,u]⟩
  exact ⟨0,by simp [border,u]⟩

theorem Frame.count_high (h : Frame G m t b H) : m * #(lows H) ≤ #(highs H) := by
  rw [highs,card_image_of_injective _ (show Function.Injective (@some V) from
    fun _ _ e => Option.some.inj e),h.card]
  exact le_trans (Nat.mul_le_mul_left m (show #(lows H) ≤ top m t by
    have := h.count_low; omega)) (Nat.le_add_right _ _)

theorem Frame.hit_border (h : Frame G m t b H) (x : Option V) (hx : x ∈ highs H) :
    ∑ j ∈ lows H, border G m t b x j = (t:ℚ) := by
  obtain ⟨i,u,rfl⟩ := mem_image.mp hx
  have f : Hᶜ.filter (G.Adj i) = G.neighborFinset i ∩ Hᶜ := by ext; simp [and_comm]
  rw [lows,sum_image (Function.Injective.injOn (show Function.Injective (@some V) from
    fun _ _ e => Option.some.inj e))]
  simp only [border,Matrix.of_apply,adjMatrix_apply,← sum_filter,f,sum_const,nsmul_eq_mul,mul_one]
  exact congrArg Nat.cast (h.pre u).1

theorem Frame.window (h : Frame G m t b H) {x : ℕ} (xp : 1 ≤ x)
    (eq : t = (m+1)+1+x) (le : x ≤ m+1)
    (irr : ¬ IsSquare (t*m+1)) (fit : ((m+1)^2+x^2)^2 ≤ (m+1)^3*t) : False := by
  have e : t-b = (m+1)+(x-b)+1 := by have := h.extra; omega
  have r := h.low_rim
  rw [e] at r
  have c := h.count_low
  unfold top at c
  have f : #(lows H) = t*m+1+((m+1)+(x-b)+1) := by
    have := h.extra
    omega
  have z : (border G m t b).trace + (#(lows H):ℚ) = top m t := by
    rw [border_trace,add_comm,← Nat.cast_add,h.count_low]
  have su : ∀ i ∉ lows H, ∀ j, residue G m t i j = 0 := by
    rintro (_|i) n (_|j) <;> try rfl
    have a : i ∈ H := by simpa [lows] using n
    simp [residue,h.saturated a,h.drop_eq,a]
  have o : ∀ i ∈ highs H, i ∉ lows H := by
    intro i hi
    obtain ⟨j,g,rfl⟩ := mem_image.mp hi
    simpa [lows] using g
  have k : 3 ≤ m+1 := Nat.succ_le_succ h.large
  have d : (m+1)*t = t*m+t := by ring
  exact Trace.regular_wide (k := m+1) (u := x-b) h.regular r z f su
    (Nat.succ_pos _) irr (by ring) k eq (Nat.sub_le _ _) le fit
    (by have := h.extra; omega) (by omega) h.count_high (border_int _ _ _ _)
    o h.hit_border

#print axioms Frame.window
end Bounds558.Extremal
