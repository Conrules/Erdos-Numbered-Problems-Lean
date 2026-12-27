import ErdosGraph3.BoxCheck

/-!
# Natural-number checker for the auxiliary coordinates

All actions on certificates are reduced by the kernel. This
natural-number expression agrees with the integer cap even
when the numerator is negative. Monotonicity lets us replace
a sum of r unit costs by r if the first cap already reaches n.
-/

namespace Bounds609.Box

def smallSide (m t r a i : ℕ) :=
  max 1 ((2*a*m+a-(t+1+3*(r-1-i)))/(a-1))

variable {a n m t r i : ℕ}

theorem smallSide_eq (ha : 2 ≤ a) (hi : i < r) :
    smallSide m t r a i = side m t r a i := by
  let p := 2*a*m+a
  let q := t+1+3*(r-1-i)
  have hq : (r:ℤ)-1-i = ((r-1-i:ℕ):ℤ) := by omega
  have he : 2*(a:ℤ)*m + a - t - 1 - 3*((r:ℤ)-1-i) = (p:ℤ)-q := by
    unfold p q
    rw [hq]
    push_cast
    ring
  unfold side
  rw [he]
  change max 1 ((p-q)/(a-1)) = _
  rcases le_or_gt q p with h|h
  · have he₁ : (a:ℤ)-1 = ((a-1:ℕ):ℤ) := by omega
    have he₂ : (p:ℤ)-q = ((p-q:ℕ):ℤ) := by omega
    rw [he₁,he₂,← Int.natCast_ediv]
    omega
  have h₁ : ((p:ℤ)-q)/((a:ℤ)-1) < 1 :=
    (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by omega)
  rw [Nat.sub_eq_zero_of_le h.le,Nat.zero_div]
  omega

theorem smallSide_mono (m t r a i : ℕ) :
    smallSide m t r a 0 ≤ smallSide m t r a i := by
  unfold smallSide
  apply max_le_max le_rfl
  exact Nat.div_le_div_right (by omega)

def auxCost (n m t r a : ℕ) (P : Plan) :=
  if n ≤ smallSide m t r a 0 then r else
    total (fun i => width n P (smallSide m t r a i)) r

theorem auxCost_eq (ha : 2 ≤ a) (n m t r : ℕ) (P : Plan) :
    auxCost n m t r a P = total (fun i => width n P (side m t r a i)) r := by
  unfold auxCost
  rw [total_eq,total_eq]
  split
  next h =>
    have he (i : Fin r) : width n P (side m t r a i.val) = 1 := by
      rw [← smallSide_eq ha i.isLt]
      have := h.trans (smallSide_mono m t r a i.val)
      unfold width
      rw [if_pos (by omega)]
      omega
    trans ∑ _i : Fin r, (1 : ℕ)
    · simp
    exact Finset.sum_congr rfl fun i _ => (he i).symm
  next =>
    exact Finset.sum_congr rfl fun i _ => by rw [smallSide_eq ha i.isLt]

#print axioms auxCost_eq
end Bounds609.Box
