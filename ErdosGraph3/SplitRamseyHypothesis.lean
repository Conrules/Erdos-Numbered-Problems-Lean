import ErdosGraph3.SplitRamseyRefine

/-!
# An explicit dyadic fragment of the proposed splitting lemma

The splitting condition is an explicit hypothesis. Compare
Lemma 1.2 and equations (1.2)-(1.3) of Hexagon 2612.02598v2.
It suffices to take lists of distinct graphs and dyadic clique
sizes. A partition can be weakened to a cover. The weight family
must be common to all the splits for each fixed choice of global
parameters. The numerical exponent C is a positive integer.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

def cap (C t : ℕ) (D : ℝ) := (100+t+D)^C

def extra (C n t : ℕ) (d : ℝ) := (n:ℝ)^C * d + t^C

def changeCost (C t : ℕ) (D H R r : ℝ) :=
  r * (100+t+D+H+log (2+R))^C

def err (t : ℕ) : ℝ := ((100*t:ℝ)^100)⁻¹

def Splitting (C : ℕ) : Prop :=
  ∀ {N n : ℕ}, 3 ≤ n → n ≤ N → ∀ c : Finset (Fin N) → Bool,
    Step.Avoid c 3 n false →
    ∀ {q t : ℕ}, 1 ≤ q → (100*n*q)^10 ≤ t →
    ∀ {D H R : ℝ}, 1 ≤ D → 1 ≤ H → 1 ≤ R →
    ∃ F : Family (Fin N) (cap C t D),
      ∀ (i : ℕ), 2^(i+1) ≤ n →
      ∀ (σ : Law (Fin N)) (S : Finset (SimpleGraph (Fin N))), #S ≤ q →
      ∀ {d r : ℝ}, 1 ≤ d → d ≤ D → 1 ≤ r → r ≤ R →
      ∃ μ : Law (Fin N), Dom (changeCost C t D H R r) μ σ ∧
        ∀ E ∈ S, ∃ (A : SimpleGraph (Fin N)) (G : Fin n → SimpleGraph (Fin N)),
          Cut F c σ μ (changeCost C t D H R r) r (extra C n t d) H d (err t) (i+1) E A G

variable {p N n q t C : ℕ} {D H R : ℝ}

structure Schedule (C p n q t : ℕ) (D H R : ℝ) (P : Plan p (cap C t D)) : Prop where
  length : n = 2^(p+1)
  count : n^p ≤ q
  size : (100*n*q)^10 ≤ t
  maxCost : ∀ i ≤ p, P.depth i ≤ D
  maxRad : ∀ i ≤ p, P.radius i ≤ R
  height : P.H = H
  big : 1 ≤ H
  added : ∀ i < p, P.added i = extra C n t (P.depth i)
  shift : ∀ i < p, P.shift i = changeCost C t D H R (P.radius i)
  error : P.δ = err t
  small : (n+1:ℝ)^p * P.δ ≤ 1/4

variable {P : Plan p (cap C t D)}

theorem Schedule.cuts (x : Schedule C p n q t D H R P) (z : Splitting C)
    (np : 3 ≤ n) (m : n ≤ N) {c : Finset (Fin N) → Bool} (w : Step.Avoid c 3 n false) :
    ∃ F : Family (Fin N) (cap C t D), Provides F c P n q := by
  have j : 1 ≤ q := (one_le_pow₀ (show 1 ≤ n by omega)).trans x.count
  obtain ⟨F,l⟩ := z np m c w j x.size
    ((P.cost p le_rfl).trans (x.maxCost p le_rfl)) x.big
    ((P.laws p le_rfl).trans (x.maxRad p le_rfl))
  refine ⟨F,?_⟩
  intro i a σ S u
  rw [x.height,x.shift i a,x.added i a,x.error]
  exact l i (by rw [x.length]; exact Nat.pow_le_pow_right (by decide) (by omega))
    σ S u (P.cost i a.le) (x.maxCost i a.le) (P.laws i a.le) (x.maxRad i a.le)

theorem Schedule.forces (x : Schedule C p n q t D H R P) (z : Splitting C)
    (np : 3 ≤ n) (m : n ≤ N) (g : 2*exp R ≤ N) : Bounds562.R 3 n ≤ N := by
  rw [upper]
  intro c
  by_contra v
  have av : ∀ y, Step.Avoid c 3 n y := fun y S h w => v ⟨S,h,y,w⟩
  obtain ⟨F,l⟩ := x.cuts z np m (av false)
  exact contradiction_at l (by omega) x.count (x.length ▸ av true) x.small
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr (x.maxRad p le_rfl)) (by norm_num)).trans g)

#print axioms Schedule.cuts
#print axioms Schedule.forces
end Bounds562.Split
