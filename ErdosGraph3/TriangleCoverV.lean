import ErdosGraph3.ParityTrajectoryV

/-!
# Edge thresholds using the 132-vertex example

For eight colours the construction starts at 132 vertices and
already has 1824 edges. The larger family gives estimates from
order 244·2^t+10 at 9+t colours. At ten colours the two sides
leave 140 vertices, just as in the older 505-vertex construction.
The constant in the balanced bound improves by 1669.
-/

namespace Bounds1011
open Bounds1013.Parity
variable {n m : ℕ}

theorem eight_132_linear (hn : 132 ≤ n) (hm : m ∈ thresholds 8 n) :
    1825 + 53*(n-132) ≤ m := by
  have := V132.seed.linear hn hm
  omega

theorem eight_132_balanced (hn : 157 ≤ n) (hm : m ∈ thresholds 8 n) :
    (n-51)^2/4 + 341 ≤ m := by
  have := V132.seed.balanced (s := 51) rfl (by omega) (by omega) hm
  omega

theorem cover_v_linear (t : ℕ) (hn : 244*2^t+10 ≤ n)
    (hm : m ∈ thresholds (9+t) n) :
    11979*3^t + 101 + 2*((n-(244*2^t+10))*(122*2^t-8)) ≤ 2*m + 888*2^t := by
  obtain ⟨e,h,he⟩ := trajectoryV_seed t
  have hx := h.linear hn (m := m) (by rw [show 8+t+1=9+t by omega]; exact hm)
  omega

theorem cover_v_balanced (t : ℕ) (hn : 305*2^t+2 ≤ n)
    (hm : m ∈ thresholds (9+t) n) :
    2*((n-(61*2^t+18))^2/4) + 11979*3^t + 88*2^t + 101 ≤
      2*m + 14884*(2^t)^2 := by
  obtain ⟨e,h,he⟩ := trajectoryV_seed t
  have hp : 0 < (2:ℕ)^t := Nat.two_pow_pos _
  have hx := h.balanced (s := 61*2^t+18) (n := n) (m := m)
    (by omega) (by omega) (by omega) (by rw [show 8+t+1=9+t by omega]; exact hm)
  have hu : 2*((122*2^t-8)*(61*2^t)) + 976*2^t = 14884*(2^t)^2 := by
    have ha := congrArg (fun u : ℕ => 2*(u*(61*2^t))) (show 122*2^t-8+8=122*2^t by omega)
    ring_nf at ha ⊢
    omega
  omega

theorem seed254 : Seed 8 254 5595 114 61 := by
  obtain ⟨e,h,he⟩ := trajectoryV_seed 0
  have hx : e = 5595 := by simp at he; omega
  subst e
  exact h

theorem nine_254_linear (hn : 254 ≤ n) (hm : m ∈ thresholds 9 n) :
    5596 + 114*(n-254) ≤ m := by
  have := seed254.linear hn hm
  omega

theorem nine_254_balanced (hn : 307 ≤ n) (hm : m ∈ thresholds 9 n) :
    (n-79)^2/4 ≤ m + 1358 := by
  have := seed254.balanced (s := 79) rfl (by omega) (by omega) hm
  omega

theorem seed498 : Seed 9 498 17130 236 122 := by
  obtain ⟨e,h,he⟩ := trajectoryV_seed 1
  have hx : e = 17130 := by simp at he; omega
  subst e
  exact h

theorem ten_498_linear (hn : 498 ≤ n) (hm : m ∈ thresholds 10 n) :
    17131 + 236*(n-498) ≤ m := by
  have := seed498.linear hn hm
  omega

theorem ten_498_balanced (hn : 612 ≤ n) (hm : m ∈ thresholds 10 n) :
    (n-140)^2/4 ≤ m + 11661 := by
  have := seed498.balanced (s := 140) rfl (by omega) (by omega) hm
  omega

theorem seed986 : Seed 10 986 52179 480 244 := by
  obtain ⟨e,h,he⟩ := trajectoryV_seed 2
  have hx : e = 52179 := by simp at he; omega
  subst e
  exact h

theorem eleven_986_linear (hn : 986 ≤ n) (hm : m ∈ thresholds 11 n) :
    52180 + 480*(n-986) ≤ m := by
  have := seed986.linear hn hm
  omega

theorem eleven_986_balanced (hn : 1222 ≤ n) (hm : m ∈ thresholds 11 n) :
    (n-262)^2/4 ≤ m + 64940 := by
  have := seed986.balanced (s := 262) rfl (by omega) (by omega) hm
  omega

theorem seed1962 : Seed 11 1962 158214 968 488 := by
  obtain ⟨e,h,he⟩ := trajectoryV_seed 3
  have hx : e = 158214 := by simp at he; omega
  subst e
  exact h

theorem twelve_1962_linear (hn : 1962 ≤ n) (hm : m ∈ thresholds 12 n) :
    158215 + 968*(n-1962) ≤ m := by
  have := seed1962.linear hn hm
  omega

theorem twelve_1962_balanced (hn : 2442 ≤ n) (hm : m ∈ thresholds 12 n) :
    (n-506)^2/4 ≤ m + 314169 := by
  have := seed1962.balanced (s := 506) rfl (by omega) (by omega) hm
  omega

#print axioms eight_132_linear
#print axioms cover_v_linear
#print axioms cover_v_balanced
#print axioms ten_498_balanced
end Bounds1011
