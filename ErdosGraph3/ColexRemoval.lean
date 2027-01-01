import ErdosGraph3.ColexQuarter

/-!
# Removing two packings to recover a Ramsey colouring

First remove blocks of one colour and then blocks of
the other. The surviving order is strictly below the
ordinary, possibly off-diagonal Ramsey threshold.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

def loss (n z : ℕ) : ℝ := 1024*z + 2*2^((n:ℝ)/4)

lemma Packed.small (h : Packed C U k d z) (l : 0 < k) (b : 128*d ≤ k)
    (g : Avoid C U m m) (e : 16*m ≤ 17*n) : (#U:ℝ) ≤ loss n z := by
  unfold loss
  by_cases a : 1024*z ≤ #U
  · obtain ⟨T,t,y,u⟩ := h.quarter l b a
    have s : (#U:ℝ) ≤ 2*#T := by exact_mod_cast y
    linarith only [s,quarter_bound (g.restrict t) e u,Nat.cast_nonneg (α := ℝ) z]
  have s : (#U:ℝ) ≤ 1024*z := by exact_mod_cast (lt_of_not_ge a).le
  exact s.trans (le_add_of_nonneg_right (by positivity))

lemma Light.restrict (h : Light C S k d z) (i : T ⊆ S) : Light C T k d z :=
  fun _ u => h _ (u.trans i)

lemma Light.remove (h : Light C S (k+1) d z) (b : 128*d ≤ k+1)
    (g : Avoid C S m m) (e : 16*m ≤ 17*n) :
    ∃ T ⊆ S, Limited C T k ∧ (#S:ℝ) ≤ #T + loss n z := by
  obtain ⟨U,u,l,a⟩ := h.pack
  have t := a.small (by omega) b (g.restrict u) e
  have i : (#(S \ U):ℝ) + #U = #S := by exact_mod_cast card_sdiff_add_card_eq_card u
  exact ⟨S \ U,sdiff_subset,l,by linarith only [t,i]⟩

theorem two_blocks (h : Light C S (k+1) d a) (w : Light Cᶜ S (r+1) d b)
    (s : 128*d ≤ k+1) (t : 128*d ≤ r+1)
    (g : Avoid C S m m) (e : 16*m ≤ 17*n) :
    (#S:ℝ) < R (k+1) (r+1) + loss n a + loss n b := by
  obtain ⟨T,u,h',l⟩ := h.remove s g e
  obtain ⟨U,v,w',q⟩ := (w.restrict u).remove t (g.restrict u).flip e
  have j : Avoid C U k r := ⟨h'.restrict v,w'⟩
  linarith only [l,q,(Nat.cast_lt (α := ℝ)).mpr j.small]

#print axioms Packed.small
#print axioms Light.remove
#print axioms two_blocks
end Bounds545
