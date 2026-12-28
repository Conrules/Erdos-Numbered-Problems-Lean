import ErdosGraph3.ClippedShift

/-!
# Only two simultaneous losses are expensive

On a red edge, one deletion and one survival give a nonpositive mixed
term. Two survivals contribute only the square of a small reweighting.
Two deletions occur on the edges induced by the chosen neighbourhood.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u v : V → ℝ} {P : Law B} {z i j : V}

def mixed (G : SimpleGraph V) (B : Finset V) (w u f g : V → ℝ) :=
  ∑ i ∈ B, ∑ j ∈ near G B i, (f i - w i) * (g j - u j)

lemma expand (G : SimpleGraph V) (B : Finset V) (w u f g : V → ℝ) :
    contact G B f g - contact G B w u =
      (contact G B f u - contact G B w u) + (contact G B w g - contact G B w u) +
        mixed G B w u f g := by
  simp only [contact_eq,mixed,sub_mul,mul_sub,sum_sub_distrib]
  ring

lemma Choice.mixed_edge (l : Choice P G n D M v)
    (bw : Bounded B w M) (bu : Bounded B u M) (hi : i ∈ B) (hj : j ∈ B) (z : V) :
    (P.row G w z i - w i) * (P.row G u z j - u j) ≤
      (if G.Adj z i ∧ G.Adj z j then M^2 else 0) + (4*D*M^2/n)^2 := by
  obtain ⟨a,b⟩ := bw _ hi
  obtain ⟨p,c⟩ := bu _ hj
  obtain ⟨d,e⟩ := l.raise bw hi
  obtain ⟨f,g⟩ := l.raise bu hj
  by_cases x : G.Adj z i <;> by_cases y : G.Adj z j <;> simp only [Law.row,x,y,
    and_self,false_and,and_false,↓reduceIte,zero_add,zero_sub,neg_mul_neg]
  · have r := mul_le_mul b c p (a.trans b)
    linarith only [r,sq_nonneg (4*D*M^2/n)]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) f) (sq_nonneg _)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos d (neg_nonpos.mpr p)) (sq_nonneg _)
  rw [sq]
  exact mul_le_mul e g f (d.trans e)

lemma both_cost (G : SimpleGraph V) (B : Finset V) (z : V) (M : ℝ) :
    ∑ i ∈ B, ∑ j ∈ near G B i, (if G.Adj z i ∧ G.Adj z j then M^2 else 0) =
      (∑ i ∈ near G B z, (deg G (near G B z) i:ℝ)) * M^2 := by
  rw [Finset.sum_mul]
  conv_rhs => unfold near
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases a : G.Adj z i
  · simp only [a,true_and,↓reduceIte,← sum_filter]
    have e : (near G B i).filter (G.Adj z) = near G (near G B z) i := by
      ext j
      simp [and_assoc,and_left_comm,and_comm]
    rw [e,sum_const,nsmul_eq_mul]
    rfl
  simp [a]

#print axioms expand
#print axioms Choice.mixed_edge
#print axioms both_cost
end Bounds567.Packing.Clipped
