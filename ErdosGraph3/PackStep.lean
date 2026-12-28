import ErdosGraph3.PackAdvance

/-!
# Choosing the next image

The weighted average of the new total cost over candidate images is no
larger than the previous total cost. Thus some actual image works for all
deferred vertices and all neighbourhood constraints simultaneously.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y : W} {f : W → V} {w : W → V → ℝ}

lemma State.next (s : State H G B n D J M a t T (insert x R) f w)
    (host : Host G B n D J) (q : Room n D J M a d t)
    (hx : x ∉ T) (nx : x ∉ R) (sz : #T ≤ t) (lo : ∀ y ∈ insert x R, deg H T y ≤ d) :
    ∃ f' w', State H G B n D J M a t (insert x T) R f' w' := by
  have here : x ∈ insert x R := mem_insert_self ..
  have inR (y : W) (hy : y ∈ R) : y ∈ insert x R := mem_insert_of_mem hy
  obtain ⟨P,light,part⟩ := sample host q (s.bound host q here (lo x here))
    (s.bal host q here (lo x here)) (T.image f) (card_image_le.trans sz)
  let bill (z : V) (y : W) :=
    price G B n D J M a (deg H (insert x T) y) (updateRows P H G w x z y)
  have bound : P.avg (fun z => ∑ y ∈ R, bill z y) ≤ (t:ℝ)*(n+1) := by
    rw [P.swap R bill]
    refine le_trans (b := ∑ y ∈ R, price G B n D J M a (deg H T y) (w y)) ?_ ?_
    · exact sum_le_sum fun y hy =>
        later_price s host q hx (inR y hy) (lo y (inR y hy)) light
    · have h := s.total
      rw [sum_insert nx] at h
      exact (le_add_of_nonneg_left (price_nonneg ..)).trans h
  obtain ⟨z,hz,pos,total⟩ := P.select bound
  obtain ⟨fresh,p⟩ := part z hz pos
  refine ⟨Function.update f x z,updateRows P H G w x z,?_,?_,total⟩
  · exact s.placed.more hx hz fresh ((s.live x here).valid z hz p)
  · intro y hy
    exact (s.live y (inR y hy)).advance hx light (light.safe host q) z

lemma State.start (H : SimpleGraph W) (host : Host G B n D J) (q : Room n D J M a d t)
    (f : W → V) (sz : #R ≤ t) :
    State H G B n D J M a t ∅ R f (fun _ _ => 1) := by
  constructor
  · constructor <;> simp
  · intro y _
    constructor
    · intro u _
      simp [deg,near]
    · simp
  · have np := host.pos
    calc
      _ ≤ ∑ _y ∈ R, (n+1) := by
        apply sum_le_sum
        intro y _
        rw [show deg H ∅ y = 0 by simp [deg,near]]
        exact initial_price host q
      _ = (#R:ℝ)*(n+1) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) (by positivity)

#print axioms State.start
#print axioms State.next
end Bounds567.Packing
