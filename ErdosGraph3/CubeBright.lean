import ErdosGraph3.CubePanel

/-!
# Extracting a common region from a short spectral list

The score of a pivot may be restricted to any set of words.
When its unnormalized mean is at least 4/N, the cells selected
by a truncated projection have total score at least 1/N.
Throughout this region the full projection is at least 1/N.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {L T : Finset (Finset V)}
  {N K : ℕ} {u : Finset V → ℝ}

def bright (N : ℕ) (T : Finset (Finset V)) (u : Finset V → ℝ) (x : Finset V) :=
  2 < (N : ℝ) * proj T u x

def trim (N K : ℕ) (u : Finset V → ℝ) (L : Finset (Finset V)) :=
  L ∩ heavy (N*K) u

theorem proj_agree (u : Finset V → ℝ) {x y : Finset V} (h : Agree L x y) :
    proj L u x = proj L u y :=
  sum_congr rfl (fun S a => by rw [h _ a])

theorem bright_agree (s : T ⊆ L) (N : ℕ) (u : Finset V → ℝ)
    (x y : Finset V) (h : Agree L x y) :
    ind (bright N T u x) = ind (bright N T u y) := by
  have t : Agree T x y := fun _ a => h _ (s a)
  unfold bright
  rw [proj_agree u t]

theorem bright_value (p : 0 < K) (l : L.card ≤ K) {x : Finset V}
    (a : bright N (trim N K u L) u x) : 1 ≤ (N : ℝ) * proj L u x := by
  have t := (abs_le.mp (proj_trim p N l u x)).1
  unfold bright trim at a
  linarith only [t,a]

theorem bright_mass (p : 0 < K) (l : L.card ≤ K) (c : ClosedMasks L)
    (a : 4 ≤ (N : ℝ) * (uniform V).E u) :
    1 ≤ (N : ℝ) * (uniform V).E (fun x => ind (bright N (trim N K u L) u x) * u x) := by
  let D := bright N (trim N K u L) u
  have b (x : Finset V) : (N : ℝ) * proj L u x ≤
      3 + (N : ℝ) * (ind (D x) * proj L u x) := by
    by_cases h : D x
    · rw [ind,if_pos h,one_mul]
      exact le_add_of_nonneg_left (by norm_num)
    · rw [ind,if_neg h,zero_mul,mul_zero,add_zero]
      have t := (abs_le.mp (proj_trim p N l u x)).2
      unfold D bright trim at h
      linarith only [t,le_of_not_gt h]
  have m := (uniform V).mono b
  have s : trim N K u L ⊆ L := inter_subset_left
  rw [(uniform V).left,c.total,(uniform V).add,(uniform V).const,(uniform V).left,
    c.inner (bright_agree s N u)] at m
  linarith only [m,a]

def Avoids (L : Finset (Finset V)) (i : V) := ∀ S ∈ L, i ∉ S

def FlatAt (i : V) (X : Finset V → Prop) := ∀ x, X (toggle i x) ↔ X x

omit [Fintype V] in
theorem Avoids.agree {i : V} (e : Avoids L i) (x : Finset V) : Agree L (toggle i x) x :=
  fun _ h => walsh_out (e _ h) x

theorem Avoids.bright {i : V} (e : Avoids L i) (s : T ⊆ L) (N : ℕ) (u : Finset V → ℝ) :
    FlatAt i (Bounds86.bright N T u) := by
  intro x
  have t : Agree T (toggle i x) x := fun _ a => e.agree x _ (s a)
  unfold Bounds86.bright
  rw [proj_agree u t]

#print axioms bright_value
#print axioms bright_mass
#print axioms Avoids.bright
end Bounds86
