import ErdosGraph3.PackBalance

/-!
# Partial blue copies and their remaining rows

Only the deferred vertices carry rows. A positive entry is compatible
with every required edge to the current partial copy. Injectivity is
imposed separately at the moment of placement.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y : W} {f : W → V} {w : W → V → ℝ}

structure Placed (H : SimpleGraph W) (G : SimpleGraph V) (B : Finset V)
    (T : Finset W) (f : W → V) : Prop where
  inj : Set.InjOn f T
  inside : ∀ x ∈ T, f x ∈ B
  blue : ∀ x ∈ T, ∀ y ∈ T, H.Adj x y → ¬G.Adj (f x) (f y)

structure Live (H : SimpleGraph W) (G : SimpleGraph V) (B : Finset V) (n D : ℝ)
    (T : Finset W) (f : W → V) (y : W) (u : V → ℝ) : Prop where
  range : Bounded B u (exp (8*D/n*deg H T y))
  valid : ∀ z ∈ B, 0 < u z → ∀ x ∈ T, H.Adj x y → ¬ G.Adj (f x) z

structure State (H : SimpleGraph W) (G : SimpleGraph V) (B : Finset V)
    (n D J M a : ℝ) (t : ℕ) (T R : Finset W) (f : W → V) (w : W → V → ℝ) : Prop where
  placed : Placed H G B T f
  live : ∀ y ∈ R, Live H G B n D T f y (w y)
  total : ∑ y ∈ R, price G B n D J M a (deg H T y) (w y) ≤ (t:ℝ)*(n+1)

lemma State.bound (s : State H G B n D J M a t T R f w) (host : Host G B n D J)
    (q : Room n D J M a d t) (hy : y ∈ R) (lo : deg H T y ≤ d) : Bounded B (w y) M := by
  intro u hu
  obtain ⟨p,b⟩ := (s.live y hy).range u hu
  have dp := host.dp
  have np := host.pos
  exact ⟨p,b.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr lo) (by positivity))).trans q.point)⟩

lemma State.bal (s : State H G B n D J M a t T R f w) (host : Host G B n D J)
    (q : Room n D J M a d t) (hy : y ∈ R) (lo : deg H T y ≤ d) :
    Balanced G B n D (w y) := by
  apply balance host q lo
  exact le_trans (single_le_sum (f := fun u => price G B n D J M a (deg H T u) (w u))
    (fun _ _ => price_nonneg ..) hy) s.total

lemma Placed.more (h : Placed H G B T f) (hx : x ∉ T)
    {z : V} (hz : z ∈ B) (fresh : z ∉ T.image f)
    (ok : ∀ y ∈ T, H.Adj y x → ¬ G.Adj (f y) z) :
    Placed H G B (insert x T) (Function.update f x z) := by
  let p := Function.update f x z
  have px : p x = z := Function.update_self ..
  have py (y : W) (hy : y ∈ T) : p y = f y :=
    Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) ..
  have distinct (y : W) (hy : y ∈ T) : f y ≠ z :=
    fun e => fresh (mem_image.mpr ⟨y,hy,e⟩)
  change Placed H G B (insert x T) p
  constructor
  · intro y hy u hu eq
    rcases mem_insert.mp hy with rfl | sy <;> rcases mem_insert.mp hu with rfl | su
    · rfl
    · rw [px,py _ su] at eq
      exact (distinct _ su eq.symm).elim
    · rw [py _ sy,px] at eq
      exact (distinct _ sy eq).elim
    · rw [py _ sy,py _ su] at eq
      exact h.inj sy su eq
  · intro y hy
    rcases mem_insert.mp hy with rfl | sy
    · rwa [px]
    · rw [py _ sy]
      exact h.inside _ sy
  · intro y hy u hu e
    rcases mem_insert.mp hy with rfl | sy <;> rcases mem_insert.mp hu with rfl | su
    · exact (e.ne rfl).elim
    · rw [px,py _ su]
      exact fun g => ok _ su e.symm g.symm
    · rw [py _ sy,px]
      exact ok _ sy e
    · rw [py _ sy,py _ su]
      exact h.blue _ sy _ su e

#print axioms State.bal
#print axioms Placed.more
end Bounds567.Packing
