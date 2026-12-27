import ErdosGraph3.BoxZhu
import ErdosGraph3.BoxCheck

/-!
# Advancing t lengths at once near the last doubling

Let r=n−2m. As soon as (t+3)r ≤ n and t ≥ 5, all t+r
side coordinates reach n in a single expansion. Only the
head continues. Multiplying the new cost by t gives at most
the old cost plus an error linear in n, uniformly from here
onwards.
-/

namespace Bounds609.Box
variable {m n t r d : ℕ}

theorem cap_terminal (ht : 5 ≤ t) (h : (t+3)*r ≤ n)
    (he : n = 2*m+r) (i : Fin r) : n ≤ cap m t t i := by
  have hp : 0 < (t:ℤ)-1 := by omega
  have hh : ((t:ℤ)+3)*r ≤ n := by exact_mod_cast h
  have hz : (n:ℤ) = 2*m+r := by exact_mod_cast he
  have hb : (n:ℤ) ≤ top m t t i / ((t:ℤ)-1) := by
    rw [Int.le_ediv_iff_mul_le hp]
    unfold top
    linarith [congrArg (fun u : ℤ => u*t) hz,Nat.cast_nonneg (α := ℤ) i.val]
  have := cap_cast m t t i
  omega

theorem advance (ht : 5 ≤ t) (hn : 0 < n) (h : (t+3)*r ≤ n)
    (he : n = 2*m+r) (hc : Lift n (m+t) d) : Lift n m (d+(t+r)) := by
  have hv : Valid t r t := ⟨by omega,le_rfl,by omega⟩
  have hh := rule hv hc (fun _ => 1) (fun _ => 1)
    (fun j => leaf hn (by omega)) (fun i => leaf hn (cap_terminal ht h he i))
  simpa using hh

theorem terminal (ht : 5 ≤ t) (hn : 2*t ≤ n) (hm : 0 < m)
    (h : (t+3)*(n-2*m) ≤ n) :
    ∃ k, Lift n m k ∧ t*k ≤ Z n m + t*(n+1) + 3*t*(n-m) := by
  induction hq : n-m using Nat.strong_induction_on generalizing m with
  | h q ih =>
    by_cases hl : n ≤ 2*m
    · refine ⟨n-m+1,endgame (by omega) hl,?_⟩
      have := Nat.mul_le_mul_left t (show n-m+1 ≤ n+1 by omega)
      omega
    let r := n-2*m
    have he : n = 2*m+r := by unfold r; omega
    have hm' : m+t ≤ n := by omega
    have hr : (t+3)*(n-2*(m+t)) ≤ n :=
      (Nat.mul_le_mul_left _ (show n-2*(m+t) ≤ n-2*m by omega)).trans h
    obtain ⟨d,hd,hcost⟩ := ih (n-(m+t)) (by omega) (by omega) hr rfl
    refine ⟨d+(t+r),advance ht (by omega) h he hd,?_⟩
    have hb := Z_lower hm t hm'
    have hc : r ≤ Z n (2*(m+t)) + 2*t := by
      have := Z_linear (n := n) (show 0 < 2*(m+t) by omega)
      omega
    have he' : q = (n-(m+t))+t := by omega
    rw [he']
    linarith only [hb,hcost,Nat.mul_le_mul_left t hc]

#print axioms advance
#print axioms terminal
end Bounds609.Box
