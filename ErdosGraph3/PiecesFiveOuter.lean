import ErdosGraph3.PiecesFiveMany
import ErdosGraph3.SizeGeneral

/-!
# A clique or a neighbourhood embedding

A small first core fits without any neighbourhood restriction.
For a larger core use the partner dichotomy. The two cases
respect the same host order, regardless of the maximum
target degree.
-/

noncomputable section
namespace Bounds568.Five
open Finset SimpleGraph Real Bounds567
open Bounds567.Packing Bounds567.Packing.Rare
open scoped Classical

variable {V : Type} {W : Type*} {R : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V}
  {N c m F D t d : ℕ} {β : ℝ}
variable [Fintype V] [Fintype W] [DecidableRel H.Adj]

omit [Fintype V] in
theorem few (count : #H.edgeFinset ≤ m) (sz : 16*#T ≤ F)
    (ay : A ⊆ Y) (fx : deg R A x = F) (fp : 0 < F) (bp : 0 < β)
    (small : (weight R Y x:ℝ) ≤ 8*β) (big : 72*m ≤ F^2)
    (price : 2048*(m:ℝ)*β ≤ (F:ℝ)^3) : Fits H R T A := by
  let _ : Nonempty V := ⟨x⟩
  obtain ⟨B,sub,b,D,cap,g⟩ := cut ((show near R A x ⊆ A from near_subset).trans ay)
    (fun _ hy => (mem_near.mp hy).2) fx fp bp small
  have z : (Nat.sqrt (2*#H.edgeFinset))^2 ≤ 2*m :=
    (Nat.le_sqrt'.mp le_rfl).trans (Nat.mul_le_mul_left _ count)
  have l := few_limit fp z big price cap
  exact (greedy ((sqrt_degeneracy H).restrict (subset_univ T)) g (by linarith only [l,sz,b, Nat.zero_le F])).mono
    (sub.trans near_subset)

omit [Fintype V] [Fintype W] [DecidableRel H.Adj] in
lemma first_price (vol : t*N ≤ 48*m*F) (pos : 0 < N)
    (order : N ≤ 8*#A) (cost : 2^15*c*m^2*F^2 ≤ N^3) :
    c*t^2 ≤ #A := by
  apply le_of_mul_le_mul_right _ (show 0 < 8*N^2 by positivity)
  linarith only [cost,Nat.mul_le_mul_left c (Nat.pow_le_pow_left vol 2),
    Nat.mul_le_mul_right (N^2) order,Nat.zero_le (c*m^2*F^2)]

theorem outer (q : Quadratic H5 c) (eq : Fintype.card V = N)
    (no : ¬H5 ⊑ R) (count : #H.edgeFinset ≤ m)
    (cp : 0 < c) (mp : 0 < m) (np : 0 < N)
    (scale : 2^80*c^4*m^9 ≤ N^8) (order : N ≤ 8*#A)
    (low : load R x ≤ 8*N) (fx : deg R A x = F)
    (choice : threshold c m N ≤ #(partners R A x) ∨
      ∃ Y, A ⊆ Y ∧ (weight R Y x:ℝ) ≤ 8*threshold c m N) :
    Fits H R (core H (N/4) F) A := by
  let _ : Nonempty V := ⟨x⟩
  let T := core H (N/4) F
  have edges := order_bound cp mp scale
  have vol : #T*N ≤ 48*m*F := by
    have u : N ≤ 8*(N/4) := by omega
    have v : #T*(N/4) ≤ 6*F*#H.edgeFinset := core_volume H (N/4) F
    linarith only [Nat.mul_le_mul_left (#T) u,v,Nat.mul_le_mul_left F count]
  rcases le_total (2^15*c*m^2*F^2) (N^3) with cheap|big
  · exact (q.supply no H univ).small (first_price vol np order cheap)
  have sz : 16*#T ≤ F := by
    apply le_of_mul_le_mul_right _ np
    linarith only [vol,Nat.mul_le_mul_right F edges,Nat.zero_le (m*F)]
  have w := wide cp np (sixth_power cp mp scale big)
  have fp : 0 < F := by by_contra! t; rw [Nat.eq_zero_of_le_zero t] at w; omega
  obtain ⟨f,g⟩ := partner_price cp mp np scale big rfl
  rcases choice with l|⟨Y,ay,small⟩
  · exact many q eq no count sz low fx fp l g
  exact few count sz ay fx fp (threshold_pos cp mp np) small w f

#print axioms few
#print axioms first_price
#print axioms outer
end Bounds568.Five
