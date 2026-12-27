import ErdosGraph3.BipartiteBand

/-!
# An unconditional interval just below 4k

Write m=k−1. If tm+1 is a square u², then (2m−u)² is 1
modulo m. This is impossible when 2 ≤ 2m−u ≤ √m.
-/

namespace Bounds558
variable {m h t k u : ℕ}

theorem root_upper (hm : 1 ≤ m) (hi : t+5 ≤ 4*m) (e : t*m+1 = u*u) :
    u+2 ≤ 2*m := by
  by_contra! h
  have a : 2*m-1 ≤ u := by omega
  have b : 2*m-1+1 = 2*m := by omega
  nlinarith [Nat.pow_le_pow_left a 2, Nat.mul_le_mul_right m hi,
    congrArg (fun x => x^2) b]

theorem nonsquare_band (hm : 1 ≤ m) (hh : h^2 ≤ m)
    (lo : 4*m+1 ≤ t+4*h) (hi : t+5 ≤ 4*m) : ¬ IsSquare (t*m+1) := by
  rintro ⟨u,e⟩
  have p := root_upper hm hi e
  let z := 2*m-u
  have eq : z+u = 2*m := by unfold z; omega
  have z2 : 2 ≤ z := by omega
  have zh : z ≤ h := by
    by_contra! q
    have hb : u+h ≤ 2*m := by omega
    have hr := Nat.mul_le_mul_right m lo
    have hs := Nat.pow_le_pow_left (show u ≤ 2*m-h by omega) 2
    nlinarith [congrArg (fun v => v^2) (show 2*m-h+h = 2*m by omega),
      congrArg (fun v => v*h) (show 2*m-h+h = 2*m by omega)]
  have rule : z^2 + 4*u*m = (4*m+t)*m + 1 := by
    nlinarith [congrArg (fun v => v^2) (show 2*m = z+u by omega),
      congrArg (fun v => v*u) eq]
  have h1 : 4*u < 4*m+t := by
    by_contra! a
    nlinarith [Nat.mul_le_mul_right m a,Nat.pow_le_pow_left z2 2]
  nlinarith [Nat.mul_le_mul_right m (show 4*u+1 ≤ 4*m+t by omega),Nat.pow_le_pow_left zh 2]

theorem upper_top (hk : 25 ≤ k) (hh : h^2 < k)
    (lo : 4*k ≤ t+4*h+3) (hi : t+9 ≤ 4*k) :
    Forces k 2 (t+1) (t*k^2+k) := by
  have h1 : h < k := by nlinarith
  apply upper_wide hk (by omega) hi
  exact nonsquare_band (h := h) (by omega) (by omega) (by omega) (by omega)

theorem endpoint_nine (hk : 25 ≤ k) (e : t+9 = 4*k) :
    Forces k 2 (t+1) (t*k^2+k) :=
  upper_top hk (h := 3) (by norm_num; omega) (by omega) e.le

theorem twentyfive_ninetytwo : Forces 25 2 92 56900 :=
  endpoint_nine (k := 25) (t := 91) (by decide) (by decide)

#print axioms upper_top
#print axioms endpoint_nine
#print axioms twentyfive_ninetytwo
end Bounds558
