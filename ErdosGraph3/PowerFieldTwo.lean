import ErdosGraph3.PowerFieldObstruction
import ErdosGraph3.CutDefectPenultimate

/-!
# The Turán number of K₂,ₜ₊₁

For any labelling on t+3 vertices, the upper bound by
counting stars and the lower bound from the field host
give the classical asymptotic coefficient √t/2. We phrase
the result using a cut so that it applies directly to
competing forbidden patterns in problem 766.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds766.Seven Bounds766.CosetGraph Filter Real
open scoped Topology ENat
variable {n p r t k : ℕ} {c a : ℝ}

open Bounds766.Cut
variable {H : SimpleGraph (Fin k)}

lemma full_pair (v : k = t+3) (e : H.edgeSet.ncard = 2*(t+1)) (s : Shape H 2) :
    ∃ A, #A = 2 ∧ #Aᶜ = t+1 ∧ H = across A := by
  obtain ⟨A,u,b⟩ := s
  have w : #Aᶜ = t+1 := by have := across_total A; omega
  exact ⟨A,u,w,no_loss b (by rw [across_size,u,w,e])⟩

lemma not_capped (v : k = t+3) (e : H.edgeSet.ncard = 2*(t+1)) (s : Shape H 2) :
    ¬PairCap H t := by
  obtain ⟨A,u,w,rfl⟩ := full_pair v e s
  obtain ⟨x,y,xy,f⟩ := card_eq_two.mp u
  intro b
  have sub : Aᶜ ⊆ joint (across A) x y := by
    intro z hz
    exact mem_joint.mpr ⟨.inl ⟨by simp [f],mem_compl.mp hz⟩,
      .inl ⟨by simp [f],mem_compl.mp hz⟩⟩
  have := (card_le_card sub).trans (b xy)
  omega

lemma toll_upper {m : ℕ} (w : Toll n 1 t m) :
    (m:ℝ) ≤ √(t:ℝ)/2*n*√(n:ℝ) + (n:ℝ)/2 := by
  have b : (2*m-n)^2 ≤ t*n^3 := by simpa only [mul_one] using Brown.power_price w
  have p : ((↑(2*m-n : ℕ):ℝ))^2 ≤ (√(t:ℝ)*n*√(n:ℝ))^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    have h : ((↑(2*m-n : ℕ):ℝ))^2 ≤ (t:ℝ)*n^3 := by exact_mod_cast b
    linarith only [h]
  have a := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 2 ≠ 0)).mp p
  have u : (2:ℝ)*m ≤ (↑(2*m-n : ℕ):ℝ) + n := by
    exact_mod_cast (show 2*m ≤ 2*m-n+n by omega)
  linarith only [a,u]

theorem complete_upper (n : ℕ) (v : k = t+3)
    (e : H.edgeSet.ncard = 2*(t+1)) (s : Shape H 2) :
    (extremalNumber n H:ℝ) ≤ √(t:ℝ)/2*n*√(n:ℝ) + (n:ℝ)/2 := by
  obtain ⟨A,u,w,rfl⟩ := full_pair v e s
  exact toll_upper (cut_price n u.le w.le (by omega))

theorem complete_limit (ht : 0 < t) (v : k = t+3)
    (e : H.edgeSet.ncard = 2*(t+1)) (s : Shape H 2) :
    Tendsto (fun n : ℕ => (extremalNumber n H:ℝ)/(n*√(n:ℝ))) atTop (𝓝 (√(t:ℝ)/2)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro c h
    obtain ⟨a,u,w⟩ := exists_between h
    filter_upwards [eventually_gt_atTop (0:ℕ),necessary ht w] with n hn test
    apply lt_of_lt_of_le u
    rw [le_div_iff₀ (by positivity),← mul_assoc]
    exact le_of_not_gt fun b => not_capped v e s (test k H b).2
  intro c h
  have lim : Tendsto (fun n : ℕ => (c-√(t:ℝ)/2)*√(n:ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr h)
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually (eventually_gt_atTop (1/2))]
    with n hn z
  rw [div_lt_iff₀ (by positivity)]
  linarith only [complete_upper n v e s,
    mul_lt_mul_of_pos_right z (show (0:ℝ) < n by positivity)]

#print axioms not_capped
#print axioms toll_upper
#print axioms complete_upper
#print axioms complete_limit
end Bounds766.Powers
