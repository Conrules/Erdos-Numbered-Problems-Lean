import ErdosGraph3.CubeCredit
import ErdosGraph3.CubeFlips

/-!
# Terminal bound for an approximately symmetric state rule

On a clean face every swap changes the state too little to change
the edge decision. On the other faces we bound the bias by one
and charge the failure to an exceptional word.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V M : Type*} [LinearOrder V] [AddCommMonoid M] {D : Gauge M}
  {I : Finset V} {a : ArrayOf V M} {f : Rules V} {bad : ArrayOf V Prop}
  {ρ r : ℝ} {B N : ℕ}

theorem Gauge.Stable.clean (s : D.Stable ρ I a f bad) (l : D.Layer 0 r I a)
    (hr : 0 ≤ r) (e : 2^I.card * r ≤ ρ) {x : Finset V}
    (g : ¬somewhere I (flags I bad) x) : SideSymmetric I (Bounds86.pin I f x) := by
  intro i hi u hu v hv z y nu nv
  have m : u ∉ paste I y x := by simp [hu,nu]
  have n : v ∉ paste I y x := by simp [hv,nv]
  have b : ¬ bad i (insert u (paste I y x)) := by
    rw [← paste_add_in hu]
    exact fun a => g ⟨insert u y,i,hi,a⟩
  have c : ¬ bad i (insert v (paste I y x)) := by
    rw [← paste_add_in hv]
    exact fun a => g ⟨insert v y,i,hi,a⟩
  dsimp only [Bounds86.pin]
  rw [paste_add_in hu,paste_add_in hv]
  exact s i hi u hu v hv z (paste I y x) m n b c
    ((l.base hr hi hu hv z m n).trans e)

variable [Fintype V]

theorem Gauge.Stable.terminal (s : D.Stable ρ I a f bad) (l : D.Layer 0 r I a)
    (hr : 0 ≤ r) (e : 2^B * r ≤ ρ) (pn : 0 < N) (u : N * limit 0 N ≤ B)
    (size : I.card = B) (h : Blind I f) (q : SquareFree I f) :
    (∑ i ∈ I, credit N B f bad i) ≤ 8 * I.card := by
  subst B
  have b (x : Finset V) :
      (N : ℝ) * (∑ i ∈ I, bias (Bounds86.pin I f x) i) ≤
        8 * I.card + (N : ℝ) * I.card * ind (somewhere I (flags I bad) x) := by
    by_cases t : somewhere I (flags I bad) x
    · rw [ind,if_pos t,mul_one]
      have z := sum_le_sum (s := I) (fun i _ => bias_le (Bounds86.pin I f x) i)
      rw [sum_const,nsmul_eq_mul,mul_one] at z
      exact (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg N)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [ind,if_neg t,mul_zero,add_zero]
      exact side_mass pn u (h.pin Subset.rfl x) (q.pin Subset.rfl x) (s.clean l hr e t)
  have z := (uniform V).mono b
  rw [(uniform V).left,pin_total,(uniform V).add,(uniform V).const,
    (uniform V).left] at z
  have t := (face_union I (flags I bad)).trans
    (mul_le_mul_of_nonneg_left (flags_union I bad) (by positivity))
  rw [credit_sum,sub_le_iff_le_add,penalty,mul_assoc ((N : ℝ)*I.card)]
  exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by positivity)))

#print axioms Gauge.Stable.clean
#print axioms Gauge.Stable.terminal
end Bounds86
