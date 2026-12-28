import ErdosGraph3.CubeSoftChoice

/-!
# Collision bound for the real pressures of two ordered blocks

A right witness at the first pivot can be replaced by the
second pivot, and a left witness at the second by the first.
The cross-orbit argument transfers the product without any
independence assumption.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {f : Scores V}
namespace Block
variable {A B : Block I}

theorem soft_mass_fixed (h : Soft.Valid I f) (A B : Block I)
    (d : Disjoint A.support B.axes)
    (r : ∀ a ∈ B.axes, ∀ b ∈ B.axes, SameSide A.p a b)
    {L : Finset V} (z : L ⊆ A.axes) : Fixed B.axes (A.soft_mass f L) := by
  intro x y g
  refine sum_congr rfl ?_
  intro a ha
  have na := disjoint_left.mp d (A.covers (z ha))
  refine (g (fun w => Soft.hit f A.p a x = Soft.hit f A.p a w) ?_).mp rfl
  intro b hb c hc w nb nc
  have t := h.swap _ A.pin b (B.axis hb).1 c (B.axis hc).1 (r b hb c hc)
  have ab : a ≠ b := by rintro rfl; contradiction
  have ac : a ≠ c := by rintro rfl; contradiction
  have u := t (insert a w) (by simp [ab.symm,nb]) (by simp [ac.symm,nc])
  rw [insert_comm b a,insert_comm c a] at u
  simp only [Soft.hit,mem_insert,ab,ac,false_or,t w nb nc,u]

theorem soft_mass_pair (h : Soft.Valid I f) (s : A.Before B) (x : Finset V) :
    A.soft_mass f A.hi x * B.soft_mass f B.lo x ≤
      (A.hi.card : ℝ) * B.lo.card * (Soft.hit f A.p B.p x * Soft.hit f B.p A.p x) := by
  have z : 0 ≤ (A.hi.card : ℝ) * B.lo.card *
      (Soft.hit f A.p B.p x * Soft.hit f B.p A.p x) :=
    mul_nonneg (by positivity) (mul_nonneg (Soft.hit_nn _ _ _ _) (Soft.hit_nn _ _ _ _))
  by_cases u : A.p ∈ x
  · have a : A.soft_mass f A.hi x = 0 := sum_eq_zero fun _ _ => h.hit_zero A.pin u _
    rw [a,zero_mul]; exact z
  by_cases v : B.p ∈ x
  · have b : B.soft_mass f B.lo x = 0 := sum_eq_zero fun _ _ => h.hit_zero B.pin v _
    rw [b,mul_zero]; exact z
  have l := sum_le_sum (s := A.hi) fun i hi =>
    h.same A.pin (A.high i hi).1 B.pin (.inr ⟨(A.high i hi).2,s.lt⟩) v
  have r := sum_le_sum (s := B.lo) fun i hi =>
    h.same B.pin (B.low i hi).1 A.pin (.inl ⟨(B.low i hi).2,s.lt⟩) u
  rw [sum_const,nsmul_eq_mul] at l r
  rw [mul_mul_mul_comm]
  exact mul_le_mul l r (B.soft_mass_nn _ _ _) (mul_nonneg (by positivity) (Soft.hit_nn _ _ _ _))

variable [Fintype V]

theorem soft_press_fixed (h : Soft.Valid I f) (A B : Block I)
    (d : Disjoint A.support B.axes)
    (r : ∀ a ∈ B.axes, ∀ b ∈ B.axes, SameSide A.p a b) : Fixed B.axes (A.soft_press f) := by
  have e := disjoint_of_subset_left (show A.axes ⊆ A.support from fun _ => A.covers) d
  have l := orbit_cross e (soft_mass_fixed h A B d r (L := A.lo) subset_union_left)
  have t := orbit_cross e (soft_mass_fixed h A B d r (L := A.hi) subset_union_right)
  intro x y g
  rw [soft_press,soft_press,l _ _ g,t _ _ g]

theorem soft_press_pair (h : Soft.Valid I f) (s : A.Before B) :
    (uniform V).E (fun x => A.soft_press f x * B.soft_press f x) ≤
      (A.hi.card : ℝ) * B.lo.card * (uniform V).E (fun x => Soft.hit f A.p B.p x * Soft.hit f B.p A.p x) := by
  have d : Disjoint A.support B.axes :=
    disjoint_left.mpr fun a ha t => (s a ha a (B.covers t)).false
  have e : Disjoint B.support A.axes :=
    disjoint_left.mpr fun a ha t => (s a (A.covers t) a ha).false
  have l : ∀ a ∈ B.axes, ∀ b ∈ B.axes, SameSide A.p a b :=
    fun a ha b hb => .inr ⟨s _ A.center a (B.covers ha),s _ A.center b (B.covers hb)⟩
  have r : ∀ a ∈ A.axes, ∀ b ∈ A.axes, SameSide B.p a b :=
    fun a ha b hb => .inl ⟨s a (A.covers ha) _ B.center,s b (A.covers hb) _ B.center⟩
  have u := orbit_product (v := B.soft_mass f B.lo) (f := A.soft_press f) (B.soft_press_nn f)
    (A.soft_mass_nn f A.hi) (soft_press_fixed h B A e r) (soft_mass_fixed h A B d l subset_union_right)
    (fun _ => min_le_right _ _) (fun _ => min_le_left _ _)
  exact (u.trans ((uniform V).mono (soft_mass_pair h s))).trans_eq ((uniform V).left _ _)

theorem soft_pressure_pair (h : Soft.Valid I f) (s : A.Before B) {N : ℕ}
    (hp : 0 < N) (hr : A.hi.card = N^2) (hl : B.lo.card = N^2) :
    (uniform V).E (fun x => A.soft_pressure f N x * B.soft_pressure f N x) ≤ (uniform V).E (fun x => Soft.hit f A.p B.p x * Soft.hit f B.p A.p x) := by
  have t := soft_press_pair h s
  rw [hr,hl,Nat.cast_pow] at t
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (N : ℝ)^2 * (N : ℝ)^2)).mp
  rw [← (uniform V).left]
  refine le_trans (le_of_eq ((uniform V).congr ?_)) t
  intro x
  rw [soft_pressure,soft_pressure,div_mul_div_comm,mul_div_cancel₀ _ (by positivity)]

end Block

#print axioms Block.soft_mass_pair
#print axioms Block.soft_pressure_pair
end Bounds86
