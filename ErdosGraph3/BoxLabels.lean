import ErdosGraph3.BoxLevel
import ErdosGraph3.BoxEnds

/-!
# The head, main and auxiliary coordinates

The input layer is s. There are t main bits b and r auxiliary
bits e. All main coordinates are shifted by twice the number
of auxiliary ones. Each auxiliary coordinate depends on both
the count and the prefix of e. When r = 1 and a = t ≥ 2 this
specializes to the expansion of Tejasvi Singh Tomar, Prop. 2.3,
https://aixiv.online/pdf/2612.07814 . For t = 1 and r = 0 the
two outputs specialize to Daniel Zhu's expansion, Prop. 2.6,
https://arxiv.org/abs/2402.10025 .
-/

namespace Bounds609.Box
variable {t r : ℕ}

def head (s : ℤ) (b : Bits t) := s + 2*count b
def main (s : ℤ) (b : Bits t) (e : Bits r) (j : Fin t) :=
  2*(s + 2*pre b j.val + count e) - val (b j)

def base (a : ℕ) (s : ℤ) (b : Bits t) (e : Bits r) :=
  (a:ℤ)*s + a - 2 - count b - 3*count e

def num (a : ℕ) (s : ℤ) (b : Bits t) (e : Bits r) (i : Fin r) :=
  base a s b e + 2*((a:ℤ)-1)*pre e i.val + 3*val (e i)

def top (m t a : ℕ) (i : Fin r) : ℤ :=
  2*(a:ℤ)*m + a - t - 1 - 3*((r:ℤ)-1-i.val)

def cap (m t a : ℕ) (i : Fin r) : ℕ :=
  (max 1 (top m t a i / ((a:ℤ)-1))).toNat

def clamp (c u : ℤ) := max 1 (min c u)

def aux (m a : ℕ) (s : ℤ) (b : Bits t) (e : Bits r) (i : Fin r) :=
  2*clamp (cap m t a i) (num a s b e i / ((a:ℤ)-1)) - val (e i)

theorem cap_cast (m t a : ℕ) (i : Fin r) :
    (cap m t a i : ℤ) = max 1 (top m t a i / ((a:ℤ)-1)) := by
  unfold cap
  rw [Int.toNat_of_nonneg (by omega)]

theorem cap_pos (m t a : ℕ) (i : Fin r) : 0 < cap m t a i := by
  have := cap_cast m t a i
  omega

theorem clamp_close {u v : ℤ} (c : ℤ) (h : u ≤ v ∧ v ≤ u+1) :
    clamp c u ≤ clamp c v ∧ clamp c v ≤ clamp c u + 1 := by
  unfold clamp
  omega

variable {s s' : ℤ} {b b' : Bits t} {e e' : Bits r} {a : ℕ}

theorem head_miss (h : ¬ Hit (head s b) (head s' b')) :
    ¬ Hit 0 (s'-s + 2*(count b' - count b)) := by
  unfold Hit head at *
  omega

theorem main_miss (h : ∀ j, ¬ Hit (main s b e j) (main s' b' e' j)) :
    Quiet b b' (s'-s + (count e' - count e)) := by
  intro i
  specialize h i
  unfold Hit main at *
  omega

theorem aux_hit (m a : ℕ) (i : Fin r) (h₁ : e i = false) (h₂ : e' i = true)
    (h : num a s b e i / ((a:ℤ)-1) ≤ num a s' b' e' i / ((a:ℤ)-1) ∧
      num a s' b' e' i / ((a:ℤ)-1) ≤ num a s b e i / ((a:ℤ)-1) + 1) :
    Hit (aux m a s b e i) (aux m a s' b' e' i) := by
  have hc := clamp_close (cap m t a i) h
  rw [aux,aux,h₁,h₂,show val true = 1 by rfl,show val false = 0 by rfl]
  unfold Hit
  omega

theorem aux_range (m a : ℕ) (s : ℤ) (b : Bits t) (e : Bits r) (i : Fin r) :
    1 ≤ aux m a s b e i ∧ aux m a s b e i ≤ 2*(cap m t a i:ℤ) := by
  have := cap_pos m t a i
  have := val_range (e i)
  unfold aux clamp
  omega

#print axioms aux_hit
end Bounds609.Box
