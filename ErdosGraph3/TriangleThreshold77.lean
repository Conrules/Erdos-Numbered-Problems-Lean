import ErdosGraph3.TriangleSevenMinimum
import ErdosGraph3.TriangleTrade

/-!
# Edge thresholds from the 77-vertex construction

We extend the graph of Exoo and Goedgebeur, verified in
TriangleSevenMinimum. The thresholds here are one more than
the number of edges attained by a triangle-free graph of the
specified chromatic number or higher.

For iterated Mycielski graphs the quantities v+1 and 2e+2v+1
are multiplied by 2 and 3, respectively. After two iterations the
two independent sets have sizes 2v+1 and v+1. This gives explicit
bounds, including the rounding, for every number of colours ≥ 9.
-/

namespace Bounds1011
variable {n m : ℕ}

theorem seven_77_linear (hn : 77 ≤ n) (hm : m ∈ thresholds 7 n) :
    646 + 35*(n-77) ≤ m := by
  have := Bounds1013.Example.seed.linear hn hm
  omega

theorem seven_77_balanced (hn : 97 ≤ n) (hm : m ∈ thresholds 7 n) :
    (n-28)^2/4 + 156 ≤ m := by
  have := Bounds1013.Example.seed.balanced (s := 28) rfl (by omega) (by omega) hm
  omega

theorem seed155 : Seed 7 155 2012 77 36 := Bounds1013.Example.seed.lift

theorem eight_155_linear (hn : 155 ≤ n) (hm : m ∈ thresholds 8 n) :
    2013 + 77*(n-155) ≤ m := by
  have := seed155.linear hn hm
  omega

theorem eight_155_balanced (hn : 195 ≤ n) (hm : m ∈ thresholds 8 n) :
    (n-42)^2/4 ≤ m + 759 := by
  have := seed155.balanced (s := 42) rfl (by omega) (by omega) hm
  omega

theorem eight_163_gain (hl : 163 ≤ n) (hu : n ≤ 890)
    (hm : m ∈ thresholds 8 n) :
    (if n < 202 then 2137 + 81*(n-163) else (n-41)^2/4 - 1184) < m := by
  have pos := eight_155_linear (by omega) hm
  split
  · omega
  have h := eight_155_balanced (by omega) hm
  obtain ⟨j,hj|hj⟩ : ∃ j, n = 42+2*j ∨ n = 42+(2*j+1) :=
    ⟨(n-42)/2,by omega⟩
  · rw [hj,Nat.add_sub_cancel_left] at h
    rw [show n-41 = 2*j+1 by omega]
    ring_nf at h ⊢
    omega
  · rw [hj,Nat.add_sub_cancel_left] at h
    rw [show n-41 = 2*j+2 by omega]
    ring_nf at h ⊢
    omega

theorem Seed.sequence {k v e p q : ℕ} (h : Seed k v e p q) (t : ℕ) :
    ∃ w l a b, Seed (k+t) w l a b ∧ w+1 = (v+1)*2^t ∧
      2*l+2*w+1 = (2*e+2*v+1)*3^t := by
  induction t with
  | zero => exact ⟨v,e,p,q,h,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨w,l,a,b,hw,hv,he⟩ := ih
    refine ⟨_,_,_,_,hw.lift,?_,?_⟩
    · rw [pow_succ, ← mul_assoc, ← hv]
      omega
    · rw [pow_succ, ← mul_assoc, ← he]
      omega

theorem family77 (t : ℕ) :
    ∃ w l, Seed (8+t) (4*w+3) (9*l+5*w+1) (2*w+1) (w+1) ∧
      w+1 = 78*2^t ∧ 2*l+2*w+1 = 1445*3^t := by
  obtain ⟨w,l,a,b,h,hw,hl⟩ := Bounds1013.Example.seed.sequence t
  refine ⟨w,l,?_,hw,hl⟩
  convert h.lift.lift using 1 <;> omega

theorem many_77_linear (t : ℕ) (hn : 4*(78*2^t) ≤ n+1)
    (hm : m ∈ thresholds (9+t) n) :
    13005*3^t + 3 + 2*(n+1-4*(78*2^t))*(2*(78*2^t)-1) ≤
      2*m + 8*(78*2^t) := by
  obtain ⟨w,l,h,hw,hl⟩ := family77 t
  have hu := h.linear (n := n) (m := m) (by omega) (by rw [show 8+t+1=9+t by omega]; exact hm)
  rw [← hw,show n+1-4*(w+1) = n-(4*w+3) by omega,show 2*(w+1)-1 = 2*w+1 by omega]
  rw [mul_assoc 2]
  omega

theorem many_77_balanced (t : ℕ) (hn : 5*(78*2^t) ≤ n+3)
    (hm : m ∈ thresholds (9+t) n) :
    2*((n-78*2^t)^2/4) + 13005*3^t + 3 ≤
      2*m + 4*(78*2^t)^2 + 6*(78*2^t) := by
  obtain ⟨w,l,h,hw,hl⟩ := family77 t
  have hu := h.balanced (s := w+1) (n := n) (m := m) (by omega) (by omega)
    (by omega) (by rw [show 8+t+1=9+t by omega]; exact hm)
  rw [← hw]
  have hp : 2*((2*w+1)*(w+1)) + 2*(w+1) = 4*(w+1)^2 := by ring
  omega

#print axioms eight_163_gain
#print axioms many_77_linear
#print axioms many_77_balanced
end Bounds1011
