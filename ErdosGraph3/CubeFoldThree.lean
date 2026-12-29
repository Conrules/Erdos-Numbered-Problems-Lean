import ErdosGraph3.CubeFoldCount

/-!
# Three Hamming blocks and one remaining weight

On the effective cube of four bits, change the sign in both
states whose first three bits are (true,false,true). One
effective coordinate is free of this sign change. We keep
its weight m variable.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

variable {α : Type} {A : Action α} {C : Word → Bool}

abbrev Four := Bool × Bool × Bool × Bool
def three (p m : ℕ) := side p (side p (side p (axis m)))

def turn (x : Four) : ℤ := unit (x.1 && (!x.2.1) && x.2.2.1)

theorem turn_sign (x : Four) : IsSign (turn x) := unit_sign _

def gain (p m : ℕ) := (p-1)^3*m + 6*p^3 + 6*p

theorem evaluation (p m : ℕ) (h : 0 < p) (b : Bool) :
    reduce p (reduce p (reduce p (field (three p m) turn))) b = gain p m := by
  unfold gain
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h]
  simp [reduce,field,three,turn,unit,side,axis]
  ring

theorem total (n m : ℕ) (h : 0 < p) :
    Total n (gain p m) ((p+1)^3) 0 (three p m) turn := by
  intro c r
  unfold three at r
  have z := null_axis m
  have u := r.down ((z.side p).side p)
  have v := u.down (z.side p)
  push_cast
  rw [mul_zero,add_zero,show ((p:ℤ)+1)^3 = ((p:ℤ)+1)*(((p:ℤ)+1)*(p+1)) by ring,
    mul_assoc,mul_assoc,r.sum ((z.side p).side p),u.sum (z.side p),v.sum z]
  simp only [evaluation p m h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin]
  push_cast
  rfl

theorem append_block (h : Covers (m::List.replicate n 1) A) (k : Perfect p C) :
    Covers (m::List.replicate (n+p) 1) (side p A) := by
  simpa only [List.replicate_add,List.cons_append] using h.extend k

theorem unit_cover (h : Covers (m::List.replicate n 1) A) (t : 0 < n) :
    Covers (List.replicate (m^2+n) 1) A := by
  by_cases u : m = 0
  · subst m
    simpa using h.change strip
  have j : Positive (m::List.replicate n 1) := by
    refine positive_cons.mpr ⟨by omega,?_⟩
    intro b e
    rw [(List.mem_replicate.mp e).2]
    decide
  have k : Primitive (m::List.replicate n 1) :=
    fun d _ e => Nat.eq_one_of_dvd_one (e 1 (List.mem_cons_of_mem _
      (List.mem_replicate.mpr ⟨t.ne',rfl⟩)))
  simpa only [energy_cons,energy_one] using h.change (units j k).lifts

theorem ordinary_three (h : Perfect p C) (m : ℕ) (t : 0 < p) :
    Covers (List.replicate (m^2+3*p) 1) (three p m) := by
  have f : Covers (m::List.replicate 0 1) (axis m) := one m
  have z := append_block (append_block (append_block f h) h) h
  rw [show 0+p+p+p = 3*p by omega] at z
  exact unit_cover z (by positivity)

end Fold

#print axioms Fold.evaluation
#print axioms Fold.total
#print axioms Fold.unit_cover
#print axioms Fold.ordinary_three
end Bounds86
