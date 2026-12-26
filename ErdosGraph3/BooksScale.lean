import ErdosGraph3.BooksRepair

/-!
# The n(n+1) normalization

The without-replacement correction in the duplication average can be
absorbed exactly by using m(m+1) instead of m². In particular, for r = 2
there is *no* loss, even for a small sample. For general r we retain only
a quadratic collision term.
-/

namespace Bounds600
variable {m t r : ℕ}

def loss (r : ℕ) := 36*(r-1).choose 2

private theorem one_id (ht : 1 ≤ t) :
    m*(m-1).choose (t-1) = t*m.choose t := by
  simpa [Nat.mul_comm] using (Nat.choose_mul (n := m) ht).symm

private theorem two_id (ht : 2 ≤ t) :
    m*(m-1)*(m-2).choose (t-2) = t*(t-1)*m.choose t := by
  rw [Nat.mul_assoc]
  have z := one_id (m := m-1) (t := t-1) (by omega)
  rw [show m-1-1 = m-2 by omega,show t-1-1 = t-2 by omega] at z
  rw [z, Nat.mul_left_comm m (t-1),one_id (by omega : 1 ≤ t)]
  ring

theorem gross_bound (ht : 2 ≤ t) :
    (m+t)*(m+t+1)*m.choose t ≤ m*(m+1)*gross m t := by
  let u := (m-1).choose (t-1)
  let v := (m-2).choose (t-2)
  have a : m*u = t*m.choose t := one_id (by omega)
  have b : m*(m-1)*v = t*(t-1)*m.choose t := two_id ht
  have c : m*(m-1)*v ≤ m*(m+1)*v := Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (by omega))
  have i := Nat.sub_add_cancel (show 1 ≤ t by omega)
  change _ ≤ m*(m+1)*(m.choose t+u+u+v)
  calc
    _ = m*(m+1)*m.choose t + 2*(m+1)*(t*m.choose t) + t*(t-1)*m.choose t := by
      have z : t*(t-1)*m.choose t+t*m.choose t = t*t*m.choose t := by
        conv_rhs => lhs; rhs; rw [← i]
        ring
      nlinarith only [z]
    _ ≤ m*(m+1)*m.choose t + 2*(m+1)*(m*u) + m*(m+1)*v := by
      rw [a,← b]
      exact Nat.add_le_add_left c _
    _ = _ := by ring

theorem penalty_bound (r : ℕ) (ht : 2 ≤ t) (le : t ≤ m) :
    m*(m+1)*penalty m t r ≤ loss r*t^2*m.choose t := by
  have w : m+1 ≤ 3*(m-1) := by omega
  calc
    _ = 12*(r-1).choose 2 * (m*(m+1)*(m-2).choose (t-2)) := by unfold penalty; ring
    _ ≤ 12*(r-1).choose 2 * (m*(3*(m-1))*(m-2).choose (t-2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w))
    _ = loss r*(m*(m-1)*(m-2).choose (t-2)) := by unfold loss; ring
    _ ≤ _ := by
      rw [two_id ht,Nat.mul_assoc (loss r),sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

private theorem scale_aux (r : ℕ) (ht : 2 ≤ t) (le : t ≤ m) :
    (m+t)*(m+t+1)*F m r ≤ loss r*t^2*F m r + m*(m+1)*F (m+t) (r+1) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos le)
  calc
    _ = (m+t)*(m+t+1)*m.choose t * F m r := by ring
    _ ≤ m*(m+1)*gross m t * F m r := Nat.mul_le_mul_right _ (gross_bound ht)
    _ = m*(m+1)*(gross m t * F m r) := by ring
    _ ≤ m*(m+1)*(penalty m t r * F m r + m.choose t * F (m+t) (r+1)) :=
      Nat.mul_le_mul_left _ (partial_copies r ht)
    _ = m*(m+1)*penalty m t r*F m r + m*(m+1)*m.choose t*F (m+t) (r+1) := by ring
    _ ≤ loss r*t^2*m.choose t*F m r + m*(m+1)*m.choose t*F (m+t) (r+1) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (penalty_bound r ht le)) _
    _ = _ := by ring

theorem scale_transfer (r : ℕ) (le : t ≤ m) :
    (m+t)*(m+t+1)*F m r ≤ loss r*t^2*F m r + m*(m+1)*F (m+t) (r+1) := by
  match t with
  | 0 =>
    exact (Nat.mul_le_mul_left (m*(m+1)) (F_mono m (Nat.le_succ r))).trans (Nat.le_add_left _ _)
  | 1 =>
    have h := Nat.mul_le_mul_left (m+1) (twin_clone m r)
    apply le_trans _ (Nat.le_add_left _ _)
    nlinarith
  | k+2 => exact scale_aux r (by omega) le

theorem scale_two (le : t ≤ m) :
    (m+t)*(m+t+1)*F m 2 ≤ m*(m+1)*F (m+t) 3 := by
  have z : loss 2 = 0 := by decide
  simpa [z] using scale_transfer 2 le

#print axioms scale_transfer
#print axioms scale_two
end Bounds600
