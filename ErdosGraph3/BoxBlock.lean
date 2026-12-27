import ErdosGraph3.BoxZhu

/-!
# Comparing two splitting processes in blocks of unequal lengths

Compare B successive lengths on the smaller side with B+1
lengths on the larger side. The two-step offset makes the
last doubled side in the longer block correspond precisely
to the first doubled side in the shorter block.
-/

namespace Bounds609.Box
namespace Blocks

structure Pair (B M : ℕ) (X Y : ℕ → ℕ) : Prop where
  pos : ∀ u, 1 ≤ X u
  step : ∀ u, 0 < u → Y u = 1 ∨
    (u < M ∧ Y u ≤ Y (u+1) + B * Y (2*u+2) ∧
      X (u+1) + (B+1) * X (2*u+2) ≤ X u)

variable {B M W u : ℕ} {X Y : ℕ → ℕ}

theorem original (hb : 0 < B) (hs : (B+1)*M ≤ B*W) :
    Pair B M (fun u => Z W ((B+1)*u)) (fun u => Z M (B*(u+2))) := by
  refine ⟨fun _ => Z_pos _ _,?_⟩
  intro u hu
  rcases le_or_gt M (B*(u+2)) with he|he
  · exact Or.inl (Z_stop he)
  right
  have hm : u < M := lt_of_le_of_lt
    ((show u ≤ u+2 by omega).trans (Nat.le_mul_of_pos_left _ hb)) he
  have hw : (B+1)*u + (B+1) ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have ht := Nat.mul_le_mul_left (B+1) he.le
    nlinarith [ht]
  refine ⟨hm,?_,?_⟩
  · have ht := Z_upper M (show 0 < B*(u+2) by positivity) B
    rwa [show B*(u+2)+B = B*(u+1+2) by ring,
      show 2*(B*(u+2)) = B*(2*u+2+2) by ring] at ht
  · have ht := Z_lower (show 0 < (B+1)*u by positivity) (B+1) hw
    rwa [show (B+1)*u+(B+1) = (B+1)*(u+1) by ring,
      show 2*((B+1)*(u+1)) = (B+1)*(2*u+2) by ring] at ht

theorem Pair.base (h : Pair B M X Y) (hu : 0 < u) : Y u ≤ X u := by
  induction he : M-u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    rcases h.step u hu with e|⟨hm,hy,hx⟩
    · exact e.le.trans (h.pos u)
    have h1 := ih (M-(u+1)) (by omega) (show 0 < u+1 by omega) rfl
    have h2 := ih (M-(2*u+2)) (by omega) (show 0 < 2*u+2 by omega) rfl
    exact hy.trans ((Nat.add_le_add h1 (Nat.mul_le_mul (Nat.le_succ B) h2)).trans hx)

theorem Pair.gain (h : Pair B M X Y) (q C : ℕ)
    (hc : ∀ u, 0 < u → (B+q)*Y u ≤ B*X u + C) (hu : 0 < u) :
    (B+q+1)*Y u ≤ B*X u + (B+q+1 + (B+1)*C*(M-u)) := by
  induction he : M-u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    rcases h.step u hu with e|⟨hm,hy,hx⟩
    · rw [e,mul_one]
      omega
    have h1 := ih (M-(u+1)) (by omega) (show 0 < u+1 by omega) rfl
    have h2 := Nat.mul_le_mul_left (B+1) (hc (2*u+2) (by omega))
    have h3 := Nat.mul_le_mul_right (Y (2*u+2))
      (show (B+q+1)*B ≤ (B+1)*(B+q) by nlinarith)
    have h4 : k = M-(u+1)+1 := by omega
    rw [h4]
    linarith only [h1,h2,h3,Nat.mul_le_mul_left (B+q+1) hy,Nat.mul_le_mul_left B hx]

theorem gains (B q : ℕ) :
    ∃ C : ℕ, ∀ (M : ℕ) (X Y : ℕ → ℕ), 0 < M → Pair B M X Y →
      ∀ u, 0 < u → (B+q)*Y u ≤ B*X u + C*M^q := by
  induction q with
  | zero =>
    refine ⟨0,fun M X Y _ h u hu => ?_⟩
    simpa using Nat.mul_le_mul_left B (h.base hu)
  | succ q ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨B+q+1+(B+1)*C,fun M X Y hm h u hu => ?_⟩
    refine (h.gain q (C*M^q) (hC _ _ _ hm h) hu).trans (Nat.add_le_add_left ?_ _)
    rw [add_mul (B+q+1) ((B+1)*C)]
    apply Nat.add_le_add
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    · rw [pow_succ]
      simpa only [mul_assoc] using Nat.mul_le_mul_left ((B+1)*(C*M^q)) (Nat.sub_le M u)

#print axioms original
#print axioms gains
end Blocks
end Bounds609.Box
