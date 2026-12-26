import ErdosGraph3.BipartiteRankBound

/-!
# Arithmetic obstruction from the exceptional block

B is the adjacency matrix restricted to the low class and
padded with zeros. M is the all-ones matrix on that class,
also padded with zeros. The obstruction works without any
bound comparing t^2 and s.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}
variable {s : ℕ} {d t l : ℚ} {D B W : Matrix V V ℚ}
variable {r : ℚ} {M : Matrix V V ℚ}

structure Rim (X E B M : Matrix V V ℚ) (l r : ℚ) : Prop where
  bs : Bᵀ = B
  ms : Mᵀ = M
  bt : B.trace = 0
  mt : M.trace = l
  bm : B*M = r • M
  mm : M*M = l • M
  norm : (B*B).trace = l*r
  localize : B*E = X*E
  annihilate : M*E = 0

theorem Regular.rank_upper (h : Regular X E s d t) (v : Rim X E B M l r)
    (p : Projector E P) (tr : (X*P).trace = -l)
    (gap : l = s + r) (pos : 0 < s) (lp : 0 < l) : P.trace < r := by
  let W := X*P
  have sym : Wᵀ = W := by
    unfold W
    rw [transpose_mul,p.symmetric,h.symm,← h.xp p]
  have bp : B*P = W := by
    obtain ⟨Y,y⟩ := p.through
    unfold W
    rw [y,← mul_assoc,v.localize,mul_assoc]
  have wp : P*W = W := by
    unfold W
    rw [← mul_assoc,← h.xp p,mul_assoc,p.proj]
  have bw : B*W = W*W := by
    calc
      _ = B*(P*W) := by rw [wp]
      _ = _ := by rw [← mul_assoc,bp]
  have wb : W*B = W*W := by
    have a := congrArg Matrix.transpose bw
    rwa [transpose_mul B W,transpose_mul W W,sym,v.bs] at a
  have mp : M*P = 0 := p.vanish v.annihilate
  have pm : P*M = 0 := by
    have a := congrArg Matrix.transpose mp
    rwa [transpose_mul,p.symmetric,v.ms,transpose_zero] at a
  have wm : W*M = 0 := by unfold W; rw [mul_assoc,pm,mul_zero]
  have q : r^2 < ((B-W)*(B-W)).trace := by
    refine strict_remainder (M := M) (l := l) ?_ v.ms lp v.mm ?_ ?_ v.mt ?_
    · rw [transpose_sub,v.bs,sym]
    · rw [sub_mul,v.bm,wm,sub_zero]
    · unfold W; rw [trace_sub,v.bt,tr,zero_sub,neg_neg]
    · have a : 0 < (s:ℚ) := by exact_mod_cast pos
      linarith
  have wt : (W*W).trace = (s:ℚ) * P.trace := h.norm p
  rw [sub_mul,mul_sub,mul_sub,bw,wb,sub_self,sub_zero,trace_sub,v.norm,wt,gap] at q
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℚ) s)
  linarith only [q]

theorem Regular.exclude [Nonempty V] (h : Regular X E s d t)
    {a : ℕ} (v : Rim X E B M l a)
    (loss : X.trace + l = d) (gap : l = s + (a:ℚ))
    (pos : 0 < s) (irr : ¬ IsSquare s)
    (bound : (s:ℚ)*((a:ℚ)-1)^2 < l^2) : False := by
  obtain ⟨P,p⟩ := project h.symmetric
  have lp : 0 < l := by rw [gap]; positivity
  have tr : (X*P).trace = -l := by rw [h.sum_trace p pos irr]; linarith
  have u := h.rank_upper v p tr gap pos lp
  have sy : (X*P)ᵀ = X*P := by rw [transpose_mul,p.symmetric,h.symm,h.xp p]
  have g : P*(X*P) = X*P := by rw [← mul_assoc,← h.xp p,mul_assoc,p.proj]
  have f : X*P*P = X*P := by rw [mul_assoc,p.proj]
  have le := rank_lower sy p g f tr lp (h.norm p)
  obtain ⟨k,hk⟩ := natural_rank p
  rw [hk] at u le
  have k1 : k+1 ≤ a := by exact Nat.succ_le_of_lt (by exact_mod_cast u)
  have g1 : (k:ℚ) ≤ (a:ℚ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast k1
  exact bound.not_ge (le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg k) g1 2) (Nat.cast_nonneg s)))

#print axioms Regular.exclude
end Bounds558.Trace
