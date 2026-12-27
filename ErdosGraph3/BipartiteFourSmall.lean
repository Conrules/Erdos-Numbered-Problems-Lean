import ErdosGraph3.BipartiteFourSigns

/-!
# Four blocks over smaller fields

Five kernels of size four suffice for all odd prime powers from
11 to 24. Combined with the signed second moment this gives
the 4p^b construction whenever p^(a+b) ≥ 11.
-/

namespace Bounds558.Signs

def signature {K : Type} [Field K] [Fintype K] [DecidableEq K] (a : Fin 4 → K)
    (i j : Fin 4) : ℤ := quadraticChar K (a i+a j)

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def labels11 : Fin 4 → ZMod 11 := ![1,2,3,7]

set_option maxHeartbeats 2000000 in
theorem pattern11 : Pattern (signature labels11) := by
  constructor <;> decide +kernel

theorem table11 : Design (ZMod 11) 4 := by
  have u := pattern11.design (a := labels11)
    (by rw [ZMod.ringChar_zmod_n]; decide) (fun _ _ => rfl)
  rwa [Fintype.card_fin] at u

def labels13 : Fin 4 → ZMod 13 := ![1,3,5,11]

set_option maxHeartbeats 2000000 in
theorem pattern13 : Pattern (signature labels13) := by
  constructor <;> decide +kernel

theorem table13 : Design (ZMod 13) 4 := by
  have u := pattern13.design (a := labels13)
    (by rw [ZMod.ringChar_zmod_n]; decide) (fun _ _ => rfl)
  rwa [Fintype.card_fin] at u

def labels17 : Fin 4 → ZMod 17 := ![1,2,5,7]

set_option maxHeartbeats 2000000 in
theorem pattern17 : Pattern (signature labels17) := by
  constructor <;> decide +kernel

theorem table17 : Design (ZMod 17) 4 := by
  have u := pattern17.design (a := labels17)
    (by rw [ZMod.ringChar_zmod_n]; decide) (fun _ _ => rfl)
  rwa [Fintype.card_fin] at u

def labels19 : Fin 4 → ZMod 19 := ![1,2,3,6]

set_option maxHeartbeats 2000000 in
theorem pattern19 : Pattern (signature labels19) := by
  constructor <;> decide +kernel

theorem table19 : Design (ZMod 19) 4 := by
  have u := pattern19.design (a := labels19)
    (by rw [ZMod.ringChar_zmod_n]; decide) (fun _ _ => rfl)
  rwa [Fintype.card_fin] at u

def labels23 : Fin 4 → ZMod 23 := ![1,2,3,6]

set_option maxHeartbeats 2000000 in
theorem pattern23 : Pattern (signature labels23) := by
  constructor <;> decide +kernel

theorem table23 : Design (ZMod 23) 4 := by
  have u := pattern23.design (a := labels23)
    (by rw [ZMod.ringChar_zmod_n]; decide) (fun _ _ => rfl)
  rwa [Fintype.card_fin] at u

theorem small_prime {p a : ℕ} (hp : p.Prime) (odd : 2 < p)
    (lo : 11 ≤ p^a) (hi : p^a < 25) :
    a = 1 ∧ (p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23) := by
  have h : a ≤ 2 := by
    by_contra! w
    have u := (Nat.pow_le_pow_left (show 3 ≤ p by omega) 3).trans
      (Nat.pow_le_pow_right hp.pos w)
    omega
  have e : a = 1 := by
    interval_cases a
    · simp at lo
    · rfl
    · have t : p ≤ 4 := by nlinarith
      interval_cases p
      · norm_num at lo
      · exact False.elim ((by decide : ¬Nat.Prime 4) hp)
  rw [e,pow_one] at lo hi
  refine ⟨e,?_⟩
  interval_cases p <;> first | omega | (revert hp; decide)

variable {p a b k t N : ℕ}
theorem all_four_lower (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (hk : k = p^a) (ht : t = 4*p^b) (big : 11 ≤ p^(a+b))
    (f : Forces k 2 (t+1) N) : t*k^2+1 ≤ N := by
  by_cases w : 25 ≤ p^(a+b)
  · exact four_lower hp odd ha hk ht w f
  obtain ⟨e,u⟩ := small_prime hp odd big (lt_of_not_ge w)
  rw [show b = 0 by omega,pow_zero,mul_one] at ht
  rw [show a = 1 by omega,pow_one] at hk
  subst k t
  rcases u with rfl|rfl|rfl|rfl|rfl
  · exact table11.bound (ZMod.card 11) f
  · exact table13.bound (ZMod.card 13) f
  · exact table17.bound (ZMod.card 17) f
  · exact table19.bound (ZMod.card 19) f
  · exact table23.bound (ZMod.card 23) f

theorem all_four_range (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (hk : k = p^a) (ht : t = 4*p^b) (big : 11 ≤ p^(a+b)) (small : t < k) :
    Bracket k (t+1) (t*k^2+1) (t*k^2+k) := by
  have u : 1 ≤ 4*p^b := Nat.succ_le_of_lt (by have := hp.pos; positivity)
  have v : 3 ≤ k := by rw [hk]; exact le_trans odd (Nat.le_self_pow ha p)
  exact bracket (all_four_lower hp odd ha hk ht big) (upper_all v (by omega) small)

theorem odd_five (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (hk : k = p^a) (big : 11 ≤ k) : Bracket k 5 (4*k^2+1) (4*k^2+k) :=
  all_four_range (b := 0) (t := 4) hp odd ha hk rfl (by simpa [hk] using big) (by omega)

theorem eleven : Bracket 11 5 485 495 :=
  odd_five (a := 1) (by decide : Nat.Prime 11) (by decide) (by decide) rfl (by decide)

theorem four_family (hp : p.Prime) (ha : a ≠ 0)
    (hk : k = p^a) (ht : t = 4*p^b) (big : 11 ≤ p^(a+b))
    (f : Forces k 2 (t+1) N) : t*k^2+1 ≤ N := by
  by_cases e : p = 2
  · subst p k
    exact same_bound (b := 2+b) hp ha (by rw [ht,pow_add]; rfl) f
  exact all_four_lower hp (by have := hp.two_le; omega) ha hk ht big f

theorem prime_power_five (hp : p.Prime) (ha : a ≠ 0)
    (hk : k = p^a) (big : 11 ≤ k) : Bracket k 5 (4*k^2+1) (4*k^2+k) :=
  bracket (four_family (t := 4) (b := 0) hp ha hk rfl (by simpa [hk] using big))
    (upper_all (k := k) (t := 4) (by omega) (by decide) (by omega))

#print axioms four_family
#print axioms prime_power_five
#print axioms all_four_lower
#print axioms all_four_range
#print axioms odd_five
#print axioms eleven
end Bounds558.Signs
