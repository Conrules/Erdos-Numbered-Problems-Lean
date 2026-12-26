import ErdosGraph3.RadoPeel

/-!
# A one-dimensional estimate for the deletion process

The current order n is at least L. The cut budget is at most
C + 2(k+2)(n-L). When L is large enough, the extra budget allowed by
a surplus vertex costs at most one unit of the next shortfall. Thus
the next order is bounded below using only L and C. A known upper
bound on the current order controls the change in slope.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s : Finset V} {k p L C : ℕ}

theorem Budget.mono {C' : ℕ} (q : Budget G s k p C) (h : C ≤ C') : Budget G s k p C' :=
  fun R hr => (q R hr).trans (Nat.add_le_add_left h _)

structure State (G : V → V → Prop) (s : Finset V) (k p L C : ℕ) : Prop where
  limit : Limited G k s
  lower : L ≤ #s
  cut : Budget G s k p (C + 2*(k+2)*(#s-L))

theorem Limited.state (h : Limited G k s) : State G s k 0 (#s) 0 :=
  ⟨h,le_rfl,h.initial.mono (by omega)⟩

def gain (p L C : ℕ) := 2*p - C/L

private theorem gain_le {n a b : ℕ} (pos : 0 < L) (low : L ≤ n)
    (slope : a ≤ L ∨ n = L) (h : 2*p*n ≤ b*n + (C + a*(n-L))) :
    gain p L C ≤ b + (n-L) := by
  have e : a*(n-L) ≤ (n-L)*L := by
    rcases slope with h|rfl
    · rw [mul_comm a]; exact Nat.mul_le_mul_left _ h
    · simp
  have f : (2*p - b)*L ≤ C + (n-L)*L := by
    by_cases t : b ≤ 2*p
    · have s := Nat.mul_le_mul_left (2*p-b) low
      simp only [Nat.sub_mul] at s
      rw [Nat.sub_mul]
      have m := Nat.mul_le_mul_right n t
      omega
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge t),zero_mul]
      exact Nat.zero_le _
  have g := (Nat.le_div_iff_mul_le pos).mpr f
  rw [Nat.add_mul_div_right _ _ pos] at g
  unfold gain
  omega

theorem State.next {r : ℕ} (h : State G s (k+1) p L C)
    (size : 2*(k+1)+1 ≤ L) (slope : 2*(k+3) ≤ L ∨ #s = L)
    (upper : #s - L ≤ r) :
    ∃ t : Finset V, State G t k (p+1) (L + gain p L C - (2*(k+1)+1))
      (C + 2*r + 4*(k+1) + 2*(k+2)*gain p L C) := by
  have a := h.lower
  obtain ⟨b,t,_,num,price,cap,cut⟩ := h.cut.step h.limit (by omega)
  have bnd := gain_le (p := p) (C := C) (b := b) (by omega) a slope price
  refine ⟨t,cap,by omega,cut.mono ?_⟩
  have e : b + (#s-L) = gain p L C + (#t - (L + gain p L C - (2*(k+1)+1))) := by
    omega
  have f := congrArg (fun i => 2*(k+2)*i) e
  linarith only [f,upper]

#print axioms State.next
end Bounds112
