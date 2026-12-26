import ErdosGraph3.SchutteGrowth
import ErdosGraph3.SchutteCross

/-!
# A finite step implying growth of common predecessor sets

The hypothesis Checked below can be evaluated on a fixed number of small
integers regardless of the order of the tournament. The combinatorial
count is the cross-level inequality with k equal to n.
-/

namespace Bounds902
namespace Product

def Checked (M d c b a : ℕ) : Prop :=
  b ≤ a ∧ 2*M*d ≤ a-b ∧ a ≤ 2*b+2*M*d ∧
  0 < 2^M * grid (a-b) d M ∧
  (c+1)*(2^M * grid (a-b) d M) ≤ c*grid a d M

instance (M d c b a : ℕ) : Decidable (Checked M d c b a) := by
  unfold Checked
  infer_instance

theorem ratio {M d c b a t q n v h : ℕ} (test : Checked M d c b a)
    (hd : 0 < d) (hc : 0 < c) (ht : 1 ≤ t)
    (cut : 2*M*c ≤ 2^q) (many : q*c ≤ t)
    (lo : M*(2*t) ≤ n) (hi : n < 2*M*(t+1))
    (hv : n ≤ v) (large : b*(t-1) ≤ d*h) (small : d*(v+h) ≤ a*(t-1)) :
    (n*2^n)*v.descFactorial n < (v+h).descFactorial n := by
  obtain ⟨hb, wide, upper, gb, margin⟩ := test
  have short : v ≤ h+M*(2*t) := by
    have x : d*(v+h) ≤ d*h+d*h+d*(M*(2*t)) := by
      calc
        _ ≤ a*(t-1) := small
        _ ≤ (2*b+2*M*d)*(t-1) := Nat.mul_le_mul_right _ upper
        _ = b*(t-1)+b*(t-1)+2*M*d*(t-1) := by ring
        _ ≤ d*h+d*h+2*M*d*t := Nat.add_le_add (Nat.add_le_add large large)
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.mul_add d v h] at x
    rw [Nat.mul_add]
    omega
  have pre := blocks hd ht hb wide (lo.trans hv) large small
  have both := with_tail lo hv short pre
  have high := surplus hc gb margin cut many hi
  let B := grid (a-b) d M
  let A := grid a d M
  let k := M*(2*t)
  apply Nat.lt_of_mul_lt_mul_left (a := B^(2*t))
  calc
    _ = (2^(n-k) * (n*(2^M*B)^(2*t)))*v.descFactorial n := by
      have ident : 2^(n-k) * (2^M)^(2*t) = 2^n := by
        rw [← pow_mul,← pow_add,Nat.sub_add_cancel lo]
      rw [mul_pow (2^M),← ident]
      ring
    _ < (2^(n-k)*A^(2*t))*v.descFactorial n := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left high (Nat.pow_pos (by decide : 0 < 2)))
      (Nat.descFactorial_pos.mpr hv)
    _ ≤ _ := both

end Product

open Finset Product

variable {V : Type*} [Fintype V] {G : V → V → Prop}
  {n s h M d c t q b a : ℕ}

/-- Specialization of the covering inequality in terms of falling factorials. -/
theorem Good.necessary (T : Good G n) (hn : 0 < n)
    (cap : Fintype.card V ≤ n*2^n) (next : Level G (s+1) h)
    (A : Finset V) (hs : A.card = s) :
    let m := (preds G A).card
    m.descFactorial n ≤ (n*2^n)*(m-h).descFactorial n := by
  classical
  let m := (preds G A).card
  have count := T.cross A hs hn next (T.one le_rfl)
  have sub : A ∪ preds G A ⊆ univ := subset_univ _
  have dis : Disjoint A (preds G A) := disjoint_left.mpr fun _ ha hp => T.outside hp ha
  have bd := card_le_card sub
  rw [card_union_of_disjoint dis,hs,card_univ] at bd
  change s+m ≤ Fintype.card V at bd
  have lower : m.choose n ≤ (n*2^n)*(m-h).choose n := by
    change m.choose n * 1 ≤ (Fintype.card V-s-m)*(m-h).choose n +
      m*(m-h-1).choose n at count
    rw [Nat.mul_one] at count
    apply count.trans
    calc
      _ ≤ (Fintype.card V-s-m)*(m-h).choose n + m*(m-h).choose n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left m
          (Nat.choose_le_choose n (Nat.sub_le _ _))) _
      _ = (Fintype.card V-s-m+m)*(m-h).choose n := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change m.descFactorial n ≤ (n*2^n)*(m-h).descFactorial n
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      mul_left_comm (n*2^n)]
  exact Nat.mul_le_mul_left _ lower

/-- A uniform scaled lower bound on a level. -/
def Scaled (G : V → V → Prop) (s d t a : ℕ) : Prop :=
  ∀ U : Finset V, U.card = s → a*(t-1) ≤ d*(preds G U).card

theorem Good.grow (T : Good G n) (hn : 0 < n) (cap : Fintype.card V ≤ n*2^n)
    (hs : s < n) (test : Checked M d c b a) (hd : 0 < d) (hc : 0 < c)
    (ht : 1 ≤ t) (cut : 2*M*c ≤ 2^q) (many : q*c ≤ t)
    (lo : M*(2*t) ≤ n) (hi : n < 2*M*(t+1)) (next : Scaled G (s+1) d t b) :
    Scaled G s d t a := by
  intro A hA
  let h := (b*(t-1)+d-1)/d
  have floor : Level G (s+1) h := by
    intro U hu
    have v := next U hu
    unfold h
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.mul_comm (preds G U).card]
    omega
  have big : b*(t-1) ≤ d*h := by
    have r := Nat.mod_lt (b*(t-1)+d-1) hd
    have z := Nat.div_add_mod (b*(t-1)+d-1) d
    unfold h
    omega
  let m := (preds G A).card
  have pre := T.necessary hn cap floor A hA
  have mp : 0 < m.descFactorial n := Nat.descFactorial_pos.mpr
    ((Nat.le_succ n).trans (T.szekeres_base hs A hA))
  have vp : n ≤ m-h := by
    by_contra! bad
    change m.descFactorial n ≤ (n*2^n)*(m-h).descFactorial n at pre
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr bad,Nat.mul_zero] at pre
    omega
  have eq : m-h+h = m := Nat.sub_add_cancel (by omega)
  by_contra! low
  change d*m < a*(t-1) at low
  have lt := ratio test hd hc ht cut many lo hi vp big
    (show d*(m-h+h) ≤ a*(t-1) by rw [eq]; exact low.le)
  rw [eq] at lt
  exact (Nat.not_lt.mpr pre) lt

end Bounds902
