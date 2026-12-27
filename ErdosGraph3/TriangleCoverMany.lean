import ErdosGraph3.ParityTrajectory
import ErdosGraph3.TriangleCoverSeven

/-!
# Explicit triangle thresholds from eight colours on

Starting from the graph on 71 vertices, the next three graphs
have 1805, 5464 and 16553 edges. We keep both the bound obtained
by enlarging a single side and the one obtained by balancing the
two sides, with its exact range of validity.
-/

namespace Bounds1011
open Bounds1013.Parity
variable {n m : ℕ}

theorem cover_many_linear (t : ℕ) (hn : 124*2^t+9 ≤ n)
    (hm : m ∈ thresholds (8+t) n) :
    3771*3^t + 65 + 2*((n-(124*2^t+9))*(62*2^t-7)) ≤ 2*m + 224*2^t := by
  obtain ⟨e,h,he⟩ := trajectory_seed t
  have hx := h.linear hn (m := m) (by rw [show 7+t+1=8+t by omega]; exact hm)
  omega

theorem cover_many_balanced (t : ℕ) (hn : 155*2^t+1 ≤ n)
    (hm : m ∈ thresholds (8+t) n) :
    2*((n-(31*2^t+16))^2/4) + 3771*3^t + 210*2^t + 65 ≤
      2*m + 3844*(2^t)^2 := by
  obtain ⟨e,h,he⟩ := trajectory_seed t
  have hp : 0 < (2:ℕ)^t := Nat.two_pow_pos _
  have hx := h.balanced (s := 31*2^t+16) (n := n) (m := m)
    (by omega) (by omega) (by omega) (by rw [show 7+t+1=8+t by omega]; exact hm)
  have hu : 2*((62*2^t-7)*(31*2^t)) + 434*2^t = 3844*(2^t)^2 := by
    have ha := congrArg (fun u : ℕ => 2*(u*(31*2^t))) (show 62*2^t-7+7=62*2^t by omega)
    ring_nf at ha ⊢
    omega
  omega

theorem seed133 : Seed 7 133 1805 55 31 := by
  obtain ⟨e,h,he⟩ := trajectory_seed 0
  have hx : e = 1805 := by simp at he; omega
  subst e
  exact h

theorem seed257 : Seed 8 257 5464 117 62 := by
  obtain ⟨e,h,he⟩ := trajectory_seed 1
  have hx : e = 5464 := by simp at he; omega
  subst e
  exact h

theorem seed505 : Seed 9 505 16553 241 124 := by
  obtain ⟨e,h,he⟩ := trajectory_seed 2
  have hx : e = 16553 := by simp at he; omega
  subst e
  exact h

theorem eight_133_linear (hn : 133 ≤ n) (hm : m ∈ thresholds 8 n) :
    1806 + 55*(n-133) ≤ m := by
  have := seed133.linear hn hm
  omega

theorem eight_133_balanced (hn : 156 ≤ n) (hm : m ∈ thresholds 8 n) :
    (n-47)^2/4 + 101 ≤ m := by
  have := seed133.balanced (s := 47) rfl (by omega) (by omega) hm
  omega

theorem nine_257_linear (hn : 257 ≤ n) (hm : m ∈ thresholds 9 n) :
    5465 + 117*(n-257) ≤ m := by
  have := seed257.linear hn hm
  omega

theorem nine_257_balanced (hn : 311 ≤ n) (hm : m ∈ thresholds 9 n) :
    (n-78)^2/4 ≤ m + 1789 := by
  have := seed257.balanced (s := 78) rfl (by omega) (by omega) hm
  omega

theorem ten_505_linear (hn : 505 ≤ n) (hm : m ∈ thresholds 10 n) :
    16554 + 241*(n-505) ≤ m := by
  have := seed505.linear hn hm
  omega

theorem ten_505_balanced (hn : 621 ≤ n) (hm : m ∈ thresholds 10 n) :
    (n-140)^2/4 ≤ m + 13330 := by
  have := seed505.balanced (s := 140) rfl (by omega) (by omega) hm
  omega

#print axioms cover_many_linear
#print axioms cover_many_balanced
#print axioms seed133
#print axioms seed257
#print axioms seed505
end Bounds1011
