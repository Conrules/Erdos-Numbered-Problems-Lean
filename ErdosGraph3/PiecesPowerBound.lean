import ErdosGraph3.PiecesPowers

/-!
# An unrestricted conditional upper bound for Erdős 568

If P has a vertex cover of size i+2 and satisfies the quadratic
clique test, the exponent 2−(2/3)ⁱ suffices against every target
with no isolates. The final restriction is linear because the
remaining red degree is bounded. No tree hypothesis is used.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable [Fintype W] {K : ℕ}

lemma Supply.small [Nonempty V] (sup : Supply H R univ (fun B => c*(#B)^2))
    (h : c*(#S)^2 ≤ #Y) : Fits H R S Y := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => Classical.arbitrary V,by simp⟩
  exact sup _ (subset_univ _) ne _ h

lemma Limited.second [Nonempty V] [DecidableRel H.Adj] (l : Limited R Y a 1)
    (ap : 0 < a) (count : #H.edgeFinset ≤ m) (np : 0 < #Y)
    (base : 6*a*m ≤ #Y) (order : 2*#S ≤ #Y) : Fits H R S Y := by
  obtain ⟨x,hx,red⟩ := exists_max_image Y (deg R Y) (card_pos.mp np)
  apply extend_retained red order
  exact ((l.down hx).fit_zero (retained_fraction count base np S (deg R Y x)) ap H).mono
    near_subset

theorem Limited.power [Nonempty V] [DecidableRel H.Adj] (l : Limited R Y a (i+1))
    (ap : 0 < a) (count : #H.edgeFinset ≤ m)
    (sup : Supply H R univ (fun B => c*(#B)^2)) (kp : 0 < K)
    (base : 6*a*m ≤ K) (room : 12*m ≤ K) (price : 36*c*m^2 ≤ K^2)
    (sz : Scale K i (#Y)) (order : 2*#S ≤ #Y) : Fits H R S Y := by
  induction i generalizing Y S with
  | zero =>
    exact l.second ap count (kp.trans_le (sz.lower kp)) (base.trans (sz.lower kp)) order
  | succ i ih =>
    have yk := sz.lower kp
    have np := kp.trans_le yk
    obtain ⟨x,hx,red⟩ := exists_max_image Y (deg R Y) (card_pos.mp np)
    let d := deg R Y x
    apply extend_retained red order
    rcases le_total (36*c*m^2*d^2) ((#Y)^3) with small|big
    · exact sup.small (retained_clique count np small S)
    have z := sz.down kp (big.trans (Nat.mul_le_mul_right (d^2) price))
    have r : 6*2*m ≤ #Y := by linarith only [room,yk]
    exact (ih (l.down hx) z (retained_fraction count r np S d)).mono near_subset

variable [Fintype U] [Fintype V]

theorem erdos_568_power (P : SimpleGraph U) (H : SimpleGraph W) [DecidableRel H.Adj]
    (cv : Covers P C) (cc : #C = i+2) (ap : 0 < a) (out : #(univ \ C) ≤ a)
    (q : Quadratic P c) (mp : 0 < m) (count : #H.edgeFinset ≤ m)
    (active : ∀ x, ∃ y, H.Adj x y)
    (base : 6*a*m ≤ K) (room : 12*m ≤ K) (price : 36*c*m^2 ≤ K^2)
    (sz : K^(exponent i) ≤ (Fintype.card V)^(3^i))
    (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  have kp : 0 < K := by omega
  have t : Scale K i (Fintype.card V) := sz
  have yk := t.lower kp
  let _ := Fintype.card_pos_iff.mp (kp.trans_le yk)
  have l := limited_of_cover (j := i+1) cv cc out no univ
  apply Fits.copy (B := univ)
  apply l.power ap count (q.supply no H univ) kp base room price
  · rwa [card_univ]
  rw [card_univ,card_univ]
  have v := size_no_isolates H active
  omega

#print axioms Supply.small
#print axioms Limited.second
#print axioms Limited.power
#print axioms erdos_568_power
end Bounds568
