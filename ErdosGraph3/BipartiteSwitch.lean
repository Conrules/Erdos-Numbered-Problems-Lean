import ErdosGraph3.BipartiteCandidates

/-!
# Completing the four labels by a signed norm bound

If no suitable pair c,d exists in the pool C of size m, then
changing signs by u(c)=χ(c+x) makes the entries on C equal
to a common sign, apart from at most one zero per row. There
are two further rows with signed sums of magnitude m. The
second moment then implies m²+1 ≤ q, contradicting q≥25.
-/

noncomputable section
namespace Bounds558.Signs
open Finset
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  {S : I → I → ℤ} {a : I → K}

local notation "χ" => quadraticChar K

variable {x y : K} {s : ℤ} {C : Finset K}
namespace Pool
variable (p : Pool x y s C)
include p

theorem left {c : K} (h : c ∈ C) : Signed (χ (c+x)) := by
  apply signed_of_ne
  intro e
  exact p.ab.neg.ne ((p.relation c h).symm.trans (by rw [e,quadraticChar_zero,zero_mul]))

theorem right {c : K} (h : c ∈ C) : χ (c+y) = -χ (x+y) * χ (c+x) := by
  rw [← p.relation c h,mul_comm _ (χ (c+y)),mul_assoc,← sq,(p.left h).squared,mul_one]

theorem apart : x ∉ C ∧ y ∉ C := by
  have a := p.ab.ne
  constructor
  · intro h
    have z := p.relation x h
    rw [p.ha,one_mul] at z
    omega
  · intro h
    have z := p.relation y h
    rw [p.hb,mul_one,add_comm y x] at z
    omega

theorem extremes :
    weighted C (fun z => χ (z+x)) x ^ 2 = (#C:ℤ)^2 ∧
    weighted C (fun z => χ (z+x)) y ^ 2 = (#C:ℤ)^2 := by
  have a (z : K) (hz : z ∈ C) : χ (z+x)*χ (x+z) = 1 := by
    rw [add_comm x z,← sq,(p.left hz).squared]
  have b (z : K) (hz : z ∈ C) : χ (z+x)*χ (y+z) = -χ (x+y) := by
    rw [add_comm y z,p.relation z hz]
  unfold weighted
  rw [sum_congr rfl a,sum_congr rfl b,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_pow,p.ab.neg.squared,mul_one]
  exact ⟨rfl,rfl⟩

theorem full_row (no : ∀ c ∈ C, ∀ d ∈ C, χ (c+d) ≠ -s*χ (c+x)*χ (d+x))
    (c : K) (hc : c ∈ C) :
    ((#C:ℤ)-1)^2 ≤ weighted C (fun z => χ (z+x)) c ^ 2 := by
  let t := s*χ (c+x)
  have st : Signed t := p.sign.mul (p.left hc)
  have z (d : K) (hd : d ∈ C) :
      χ (d+x)*χ (c+d) = t - if -c = d then t else 0 := by
    by_cases h : -c = d
    · subst d; simp
    rw [if_neg h,sub_zero]
    have r := signed_of_ne (show c+d ≠ 0 by
      intro e; exact h (neg_eq_iff_add_eq_zero.mpr e))
    have v := r.mul (p.left hd)
    have w : χ (c+d)*χ (d+x) ≠ -t := by
      intro e
      apply no c hc d hd
      have f := congrArg (· * χ (d+x)) e
      rw [mul_assoc,← sq,(p.left hd).squared,mul_one] at f
      unfold t at f
      rw [neg_mul]
      exact f
    rw [mul_comm]
    rcases st with h₁|h₁ <;> rcases v with h₂|h₂ <;> omega
  unfold weighted
  rw [sum_congr rfl z,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
  split
  · rw [← sub_one_mul,mul_pow,st.squared,mul_one]
  · rw [sub_zero,mul_pow,st.squared,mul_one]
    have k : 0 < #C := card_pos.mpr ⟨c,hc⟩
    have u : (1:ℤ) ≤ #C := by exact_mod_cast k
    nlinarith

theorem complete (odd : ringChar K ≠ 2) (large : 25 ≤ Fintype.card K) :
    ∃ c ∈ C, ∃ d ∈ C, χ (c+d) = -s*χ (c+x)*χ (d+x) := by
  by_contra! no
  let u (c : K) := χ (c+x)
  let W := weighted C u
  have e := exact_energy odd C u (fun z hz => (p.left hz).squared)
  have c : (∑ i, W i ^ 2) ≤ (#C:ℤ)*Fintype.card K :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans e.le
  have w := (sum_le_sum_of_subset_of_nonneg (f := fun z => W z ^ 2)
    (subset_univ (insert x (insert y C))) (fun _ _ _ => sq_nonneg _)).trans c
  have h₁ : x ∉ insert y C := by simp [p.ne,p.apart.1]
  rw [sum_insert h₁,sum_insert p.apart.2] at w
  have b := sum_le_sum (s := C) (fun z hz => p.full_row no z hz)
  rw [sum_const,nsmul_eq_mul] at b
  obtain ⟨f,g⟩ := p.extremes
  change W x ^ 2 = _ at f
  change W y ^ 2 = _ at g
  change _ ≤ ∑ i ∈ C, W i ^ 2 at b
  rw [f,g] at w
  have u₁ := p.size
  have m : (5:ℤ) ≤ #C := by omega
  have q : (Fintype.card K:ℤ) ≤ 4*#C+5 := by omega
  have l : (Fintype.card K:ℤ) < (#C:ℤ)^2+1 := by nlinarith only [m,q]
  linarith only [w,b,mul_lt_mul_of_pos_left l (show (0:ℤ) < #C by omega)]

end Pool
#print axioms Pool.complete
end Bounds558.Signs
