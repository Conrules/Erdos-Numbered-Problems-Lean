import ErdosGraph3.CubeStateFace
import ErdosGraph3.CubeDescent

/-!
# Ramsey thinning with a finite partition of state space

Each class gets one Boolean indicator per ordered coefficient.
The empty exterior subset uses just the partition diameter. Every
other summand is from a higher layer and transmits an old error.
This separation allows a nonzero tolerance at every descent step.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V M : Type*} [LinearOrder V] [AddCommMonoid M] {D : Gauge M}
  {I J : Finset V} {a : ArrayOf V M} {k c : ℕ} {r : ℝ}

abbrev Shades (k c : ℕ) := Fin c → Palette (k+2)

def mark (p : M → Fin c) (a : ArrayOf V M) (v : Fin c) : Rules V :=
  fun i s => if p (a i s) = v then 1 else 0

def shades (k : ℕ) (p : M → Fin c) (a : ArrayOf V M) (s : Finset V) : Shades k c :=
  fun v => color (k+2) (mark p a v) s

omit [AddCommMonoid M] in
theorem same_shade {p : M → Fin c} {z : Shades k c}
    (h : MonoOn (k+2) (shades k p a) J z)
    {i u v : V} (hi : i ∈ J) (hu : u ∈ J) (hv : v ∈ J) (g : SameSide i u v)
    {s : Finset V} (hs : s ⊆ J) (ni : i ∉ s) (nu : u ∉ s) (nv : v ∉ s)
    (l : s.card = k) : p (a i (insert u s)) = p (a i (insert v s)) := by
  let q := p (a i (insert u s))
  have b : MonoOn (k+2) (color (k+2) (mark p a q)) J (z q) :=
    fun t ht w => congrFun (h t ht w) q
  have e := top_swap b hi hu hv g hs ni nu nv l
  by_contra n
  simp [mark,q,Ne.symm n] at e

/-- Use a finite mesh for the new layer. The previous error r may
be replicated on at most 2^|I| summands. -/
theorem mesh_step {p : M → Fin c} {z : Shades k c} {b : ℝ}
    (small : ∀ x y, p x = p y → D.gap x y ≤ b)
    (u : J ⊆ I) (mono : MonoOn (k+2) (shades k p a) J z)
    (h : D.Layer (k+1) r I a) (hr : 0 ≤ r) (hb : 0 ≤ b) (x : Finset V) :
    D.Layer k (b + 2^I.card * r) J (stateFace I J x a) := by
  intro i hi d hd e he g s hs ni nd ne t
  let E := exterior I J x
  have w (y : Finset V) (hy : y ∈ E.powerset) :
      D.gap (a i (insert d s ∪ y)) (a i (insert e s ∪ y)) ≤
        (if y = ∅ then b else 0) + r := by
    have v := mem_powerset.mp hy
    have f := (exterior_disjoint I J x).mono_right v
    rw [insert_union,insert_union]
    by_cases m : k+1 ≤ (s ∪ y).card
    · have a' := h i (u hi) d (u hd) e (u he) g (s ∪ y)
        (union_subset (hs.trans u) (v.trans (exterior_sub I J x)))
        (by simp [ni,disjoint_left.mp f hi]) (by simp [nd,disjoint_left.mp f hd])
        (by simp [ne,disjoint_left.mp f he]) m
      exact a'.trans (le_add_of_nonneg_left (by split <;> simp [hb]))
    · have sy := card_union_of_disjoint (f.mono_left hs)
      have q : y = ∅ := card_eq_zero.mp (by omega)
      rw [q,union_empty,if_pos rfl]
      exact (small _ _ (same_shade mono hi hd he g hs ni nd ne (by omega))).trans
        (le_add_of_nonneg_right hr)
  unfold stateFace
  refine (D.sum_gap _ _ _).trans ((sum_le_sum w).trans ?_)
  rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,card_powerset,
    Nat.cast_pow,Nat.cast_ofNat,if_pos (mem_powerset.mpr (empty_subset _))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card (exterior_sub I J x))) hr)

#print axioms same_shade
#print axioms mesh_step
end Bounds86
