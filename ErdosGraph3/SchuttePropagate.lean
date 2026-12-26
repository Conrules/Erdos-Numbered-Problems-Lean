import ErdosGraph3.SchutteMidpoint

/-!
# Propagating a lower bound for any sample size

If log n ≤ e n and 1 ≤ z n, a level with at least a n predecessors
gives at least (2a/(1+e) + (1-z)/2) n on the next level. The increase
by the midpoint term is useful until the repeated logarithmic loss
takes over, after which we revert to the exact doubling inequality.
-/

noncomputable section
namespace Bounds902.Sample
open Real Finset
variable {V : Type*} [Fintype V] {G : V → V → Prop} {k s n : ℕ} {a e z : ℝ}

theorem FloorAt.level (b : FloorAt G n k a) (len : s+k ≤ n) :
    Level G s ⌈a*n⌉₊ := by
  intro E he
  exact Nat.ceil_le.mpr (b ⟨E,by omega,rfl⟩)

theorem FloorAt.advance (base : FloorAt G n k a)
    (T : Good G n) (hn : 0 < n) (cap : Fintype.card V ≤ n*2^n)
    (ep : 0 ≤ e) (loss : log n ≤ e*n) (endpt : 1 ≤ z*n) :
    FloorAt G n (k+1) (2*a/(1+e)+(1-z)/2) := by
  rintro _ ⟨E, len, rfl⟩
  let h := ⌈a*n⌉₊
  let m := (preds G E).card
  have pre := T.necessary hn cap (base.level (s := E.card+1) (by omega)) E rfl
  change m.descFactorial n ≤ (n*2^n)*(m-h).descFactorial n at pre
  have mn : n+1 ≤ m := T.szekeres_base (by omega) E rfl
  have vn : n ≤ m-h := by
    by_contra! lt
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr lt,Nat.mul_zero] at pre
    exact (Nat.descFactorial_pos.mpr (show n ≤ m by omega)).not_ge pre
  have eq : m-h+h = m := Nat.sub_add_cancel (by omega)
  have p := Product.midpoint_log (h := h) hn vn (by rw [eq]; exact pre)
  rw [eq] at p
  have np : (0:ℝ) < n := by positivity
  have large : (n:ℝ)+1 ≤ m := by exact_mod_cast mn
  have pos : 0 ≤ (m:ℝ)-((n:ℝ)-1)/2 := by linarith only [large,np]
  have y := p.trans (mul_le_mul_of_nonneg_right loss pos)
  have d : 2*(h:ℝ) ≤ (1+e)*((m:ℝ)-((n:ℝ)-1)/2) := by
    apply le_of_mul_le_mul_right _ np
    linarith only [y]
  have he : 0 < 1+e := by positivity
  have t : 2*a/(1+e)*n ≤ (m:ℝ)-((n:ℝ)-1)/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ he]
    have low : a*n ≤ h := Nat.le_ceil _
    linarith only [d,low]
  change _ ≤ (m:ℝ)
  linarith only [t,endpt]

def grow (e z a : ℝ) : ℕ → ℝ
  | 0 => a
  | i+1 => 2 * grow e z a i / (1+e) + (1-z)/2

theorem FloorAt.propagate (base : FloorAt G n k a)
    (T : Good G n) (hn : 0 < n) (cap : Fintype.card V ≤ n*2^n)
    (ep : 0 ≤ e) (loss : log n ≤ e*n) (endpt : 1 ≤ z*n) (i : ℕ) :
    FloorAt G n (k+i) (grow e z a i) := by
  induction i with
  | zero => exact base
  | succ i ih => exact ih.advance T hn cap ep loss endpt

theorem FloorAt.finish (base : FloorAt G n k a) (T : Good G n) (small : k ≤ n)
    {u v : ℕ} (ok : (u:ℝ)*2^k ≤ v*a) : u*n*2^n ≤ v*Fintype.card V := by
  let s := n-k
  have eq : s+k = n := Nat.sub_add_cancel small
  have bound := T.iterate (show s ≤ n by omega) (base.level eq.le)
  rw [Nat.add_mul,one_mul] at bound
  have positive : 0 < 2^s := Nat.pow_pos (by decide)
  have y : ⌈a*n⌉₊*2^s ≤ Fintype.card V := by omega
  have h : u*n*2^k ≤ v*⌈a*n⌉₊ := by
    have w : (u:ℝ)*n*2^k ≤ v*(⌈a*n⌉₊:ℝ) := by
      calc
        _ = (u:ℝ)*2^k*n := by ring
        _ ≤ v*a*n := mul_le_mul_of_nonneg_right ok (Nat.cast_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
    exact_mod_cast w
  have pow : 2^n = 2^k*2^s := by rw [← pow_add, Nat.add_comm, eq]
  calc
    _ = u*n*2^k*2^s := by rw [pow,Nat.mul_assoc (u*n)]
    _ ≤ v*⌈a*n⌉₊*2^s := Nat.mul_le_mul_right _ h
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left v y

theorem propagate_bound {u v i : ℕ}
    (low : ∀ {V : Type} [Fintype V] {G : V → V → Prop}, Good G n →
      Fintype.card V ≤ n*2^n → FloorAt G n k a)
    (hn : 0 < n) (small : k+i ≤ n) (frac : u ≤ v)
    (ep : 0 ≤ e) (loss : log n ≤ e*n) (endpt : 1 ≤ z*n)
    (ok : (u:ℝ)*2^(k+i) ≤ v*grow e z a i) :
    u*n*2^n ≤ v*f n := by
  obtain ⟨G,T⟩ := realizes n
  by_cases cap : Fintype.card (Fin (f n)) ≤ n*2^n
  · have b := (low T cap).propagate T hn cap ep loss endpt i
    simpa only [Fintype.card_fin] using b.finish T small ok
  · rw [Fintype.card_fin] at cap
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul frac (le_of_not_ge cap)

#print axioms propagate_bound
end Bounds902.Sample
