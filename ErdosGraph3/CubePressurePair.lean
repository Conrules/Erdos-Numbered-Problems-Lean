import ErdosGraph3.CubePressure
import ErdosGraph3.CubeDefect

/-!
# Two pressures force a square in expectation

For separated blocks, use only the right hits of the earlier
pivot and the left hits of the later pivot. Their conditional
averages can each be removed from a product. Simultaneous hits
then give a square at the very same word.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {f : Rules V}

namespace Block
variable {A B : Block I}

def Before (A B : Block I) := ∀ a ∈ A.support, ∀ b ∈ B.support, a < b

theorem Before.lt (s : A.Before B) : A.p < B.p := s _ A.center _ B.center

theorem mass_fixed (h : SideSymmetric I f) (A B : Block I)
    (d : Disjoint A.support B.axes)
    (r : ∀ a ∈ B.axes, ∀ b ∈ B.axes, SameSide A.p a b)
    {L : Finset V} (z : L ⊆ A.axes) : Fixed B.axes (A.mass f L) := by
  intro x y g
  refine sum_congr rfl ?_
  intro a ha
  have na := disjoint_left.mp d (A.covers (z ha))
  have np := disjoint_left.mp d A.center
  apply congrArg ind
  apply propext
  exact ⟨fun ⟨i,j,u,v⟩ => ⟨mt (g.outside np).mpr i,mt (g.outside na).mpr j,
      stable_pair h B A.pin na r g u v⟩,
    fun ⟨i,j,u,v⟩ => ⟨mt (g.outside np).mp i,mt (g.outside na).mp j,
      stable_pair h B A.pin na r g.symm u v⟩⟩

theorem mass_square (h : SideSymmetric I f) (s : A.Before B) (x : Finset V) :
    A.mass f A.hi x * B.mass f B.lo x ≤
      (A.hi.card : ℝ) * B.lo.card * ind (full f A.p B.p x) := by
  by_cases w : full f A.p B.p x
  · rw [ind,if_pos w,mul_one]
    exact mul_le_mul (A.mass_le f _ _) (B.mass_le f _ _) (B.mass_nn f _ _) (by positivity)
  rw [ind,if_neg w,mul_zero]
  apply le_of_eq
  by_cases e : ∃ a ∈ A.hi, hitAt f A.p a x
  · obtain ⟨a,ha,na,ma,ua,va⟩ := e
    have t : B.mass f B.lo x = 0 := by
      apply sum_eq_zero
      intro b hb
      apply if_neg
      rintro ⟨nb,mb,ub,vb⟩
      have i := h _ A.pin a (A.high _ ha).1 _ B.pin
        (.inr ⟨(A.high _ ha).2,s.lt⟩) x ma nb
      have j := h _ B.pin b (B.low _ hb).1 _ A.pin
        (.inl ⟨(B.low _ hb).2,s.lt⟩) x mb na
      exact w ⟨s.lt,na,nb,ua,i.symm.trans va,ub,j.symm.trans vb⟩
    rw [t,mul_zero]
  · have t : A.mass f A.hi x = 0 :=
      sum_eq_zero fun a ha => if_neg (fun v => e ⟨a,ha,v⟩)
    rw [t,zero_mul]

variable [Fintype V]

theorem press_fixed (h : SideSymmetric I f) (A B : Block I)
    (d : Disjoint A.support B.axes)
    (r : ∀ a ∈ B.axes, ∀ b ∈ B.axes, SameSide A.p a b) : Fixed B.axes (A.press f) := by
  have e := disjoint_of_subset_left (show A.axes ⊆ A.support from fun _ => A.covers) d
  have l := orbit_cross e (mass_fixed h A B d r (L := A.lo) subset_union_left)
  have t := orbit_cross e (mass_fixed h A B d r (L := A.hi) subset_union_right)
  intro x y g
  rw [press,press,l _ _ g,t _ _ g]

theorem press_pair (h : SideSymmetric I f) (s : A.Before B) :
    (uniform V).E (fun x => A.press f x * B.press f x) ≤
      (A.hi.card : ℝ) * B.lo.card * sqRate f A.p B.p := by
  have d : Disjoint A.support B.axes :=
    disjoint_left.mpr fun a ha t => (s a ha a (B.covers t)).false
  have e : Disjoint B.support A.axes :=
    disjoint_left.mpr fun a ha t => (s a (A.covers t) a ha).false
  have l : ∀ a ∈ B.axes, ∀ b ∈ B.axes, SameSide A.p a b :=
    fun a ha b hb => .inr ⟨s _ A.center a (B.covers ha),s _ A.center b (B.covers hb)⟩
  have r : ∀ a ∈ A.axes, ∀ b ∈ A.axes, SameSide B.p a b :=
    fun a ha b hb => .inl ⟨s a (A.covers ha) _ B.center,s b (A.covers hb) _ B.center⟩
  have u := orbit_product (v := B.mass f B.lo) (f := A.press f) (B.press_nn f)
    (A.mass_nn f A.hi) (press_fixed h B A e r) (mass_fixed h A B d l subset_union_right)
    (fun _ => min_le_right _ _) (fun _ => min_le_left _ _)
  exact (u.trans ((uniform V).mono (mass_square h s))).trans_eq ((uniform V).left _ _)

theorem pressure_pair (h : SideSymmetric I f) (s : A.Before B) {N : ℕ}
    (hp : 0 < N) (hr : A.hi.card = N^2) (hl : B.lo.card = N^2) :
    (uniform V).E (fun x => A.pressure f N x * B.pressure f N x) ≤ sqRate f A.p B.p := by
  have t := press_pair h s
  rw [hr,hl,Nat.cast_pow] at t
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (N : ℝ)^2 * (N : ℝ)^2)).mp
  rw [← (uniform V).left]
  refine le_trans (le_of_eq ((uniform V).congr ?_)) t
  intro x
  rw [pressure,pressure,div_mul_div_comm,mul_div_cancel₀ _ (by positivity)]

end Block

#print axioms Block.mass_square
#print axioms Block.pressure_pair
end Bounds86
