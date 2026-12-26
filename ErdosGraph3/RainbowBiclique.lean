import ErdosGraph3.RainbowMoments

/-!
# Agreement obstructions for balanced rainbow bicliques

Use m colours, with m even and at least four, and n = md+1 vertices.
T(x,y) is one plus the number of z for which xz and yz have the same
colour. On ordered distinct pairs its mean is d. If a rainbow K(2,m/2)
is absent, then
  (m-3) Var(T) >= (m-1) d (d-m+2),
  (m-3) max T >= (m-2) (2d-m+1).
These are necessary conditions for avoidance, not a classification.

For eight colours and d >= 24 the condition L(x,y) <= 2d everywhere
therefore suffices to force a rainbow K(2,4).
-/

noncomputable section
namespace Bounds811
open Finset
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] [Nonempty V] {c : V → V → A} {d : ℕ}

theorem agreement_variance (h : Balanced c d)
    (he : Even (Fintype.card A)) (hm : 2 < Fintype.card A)
    (no : ∀ x y, ¬ RainbowAt c x y) :
    ((Fintype.card A:ℝ)-1)*Fintype.card V*Fintype.card A*d^2*
        (d-(Fintype.card A:ℝ)+2) ≤
      ((Fintype.card A:ℝ)-3)*offsum (fun x y => (T c x y-d)^2) := by
  have a : offsum (fun x y => (T c x y-d)^2) =
      offsum (fun x y => T c x y ^ 2)-
      (2*(d:ℝ))*offsum (T c) + offsum (fun _ _ : V => (d:ℝ)^2) := by
    rw [← offsum_mul,← offsum_sub,← offsum_add]
    congr 1
    funext x y
    ring
  rw [a,h.off_T,h.off_const]
  linarith only [agreement_square h he hm no]

theorem agreement_max (h : Balanced c d) (hd : 0 < d)
    (he : Even (Fintype.card A)) (hm : 3 < Fintype.card A)
    (no : ∀ x y, ¬ RainbowAt c x y) :
    ∃ x y, x ≠ y ∧ (Fintype.card A-2)*(2*d+1) ≤
      (Fintype.card A-3)*(agreement c x y+1)+(Fintype.card A-2)*Fintype.card A := by
  by_contra! fail
  let m : ℝ := Fintype.card A
  have m3 : (3:ℝ) < Fintype.card A := by exact_mod_cast hm
  have m2 : 2 ≤ Fintype.card A := by omega
  have top : ∀ x y, x ≠ y → (m-3)*T c x y ≤ (m-2)*(2*d+1-m)-1 := by
    intro x y ne
    have b := Nat.cast_le (α := ℝ) |>.mpr
      (show (Fintype.card A-3)*(agreement c x y+1)+
        (Fintype.card A-2)*Fintype.card A+1 ≤ (Fintype.card A-2)*(2*d+1) from fail x y ne)
    push_cast [Nat.cast_sub hm.le,Nat.cast_sub m2] at b
    unfold T m
    linarith only [b]
  have small := offsum_mono (fun x y ne =>
    mul_le_mul_of_nonneg_right (top x y ne) (show 0 ≤ T c x y by unfold T; positivity))
  have eq : ∀ x y, (m-3)*T c x y*T c x y = (m-3)*T c x y ^ 2 := by
    intro x y; ring
  simp_rw [eq] at small
  rw [offsum_mul,offsum_mul,h.off_T] at small
  have pos : 0 < (Fintype.card V:ℝ)*Fintype.card A*d^2 := by positivity
  unfold m at small
  linarith only [pos,small,agreement_square h he (by omega) no]

theorem biclique_of_agreement (h : Balanced c d) (hd : 0 < d)
    (he : Even (Fintype.card A)) (hm : 3 < Fintype.card A)
    (small : ∀ x y, x ≠ y → (Fintype.card A-3)*(agreement c x y+1)+
      (Fintype.card A-2)*Fintype.card A < (Fintype.card A-2)*(2*d+1)) :
    ∃ x y, RainbowAt c x y := by
  by_contra! no
  obtain ⟨x,y,ne,big⟩ := agreement_max h hd he hm no
  exact big.not_gt (small x y ne)

/-- A sufficient condition for the eight-colour case of Erdős 811.
The copy is given by two poles and a four-element set. Its eight
incidences with the poles map bijectively to the palette. -/
theorem rainbow_K24 (h : Balanced c d) (m : Fintype.card A = 8)
    (hd : 24 ≤ d) (small : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) :
    ∃ x y : V, ∃ Z : Finset V, x ≠ y ∧ #Z = 4 ∧ (∀ z ∈ Z, x ≠ z ∧ y ≠ z) ∧
      Function.Bijective (fun p : Z × Bool => leg c x y p.1 p.2) := by
  have b : ∃ x y, RainbowAt c x y := by
    refine biclique_of_agreement h (by omega) (by rw [m]; decide) (by omega) ?_
    intro x y ne
    have a := small x y ne
    rw [m]
    omega
  obtain ⟨x,y,ne,Z,sz,clean,bij⟩ := b
  exact ⟨x,y,Z,ne,by omega,clean,bij⟩

#print axioms agreement_variance
#print axioms agreement_max
#print axioms rainbow_K24
end Bounds811
