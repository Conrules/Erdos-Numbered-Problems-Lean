import ErdosGraph3.StarHalfStep
import ErdosGraph3.StarFixed

/-!
# A half-turn on the two-factor

If a nonidentity involution is a power of the rotation,
it preserves red edges. The unique red neighbour common
to a moved vertex and its mate is fixed. This puts the
fixed set in the setting of the preceding count.
-/

noncomputable section
namespace Bounds552.Two
open SimpleGraph Equiv Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p t : Perm V} {m : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem across (rot : Rotation (gap G) p) (cm : Commute t p)
    {x y : V} (a : t x ≠ x) (b : t y = y) : ¬ (gap G).Adj x y := by
  intro xy
  have e (v : V) : t (p v) = p (t v) := DFunLike.congr_fun cm.eq v
  apply a
  rcases (rot.1 x y).mp xy with f|f
  · rw [f,e] at b
    exact p.injective b
  · have v : p y = x := p.eq_symm_apply.mp f
    rw [← v,e,b]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem opposite (rot : Rotation (gap G) p) (cm : Commute t p)
    (inv : Function.Involutive t) (x : V) : ¬ (gap G).Adj x (t x) := by
  have e : t (p x) = p (t x) := DFunLike.congr_fun cm.eq x
  intro a
  apply rot.2 x
  rcases (rot.1 _ _).mp a with h|h
  · have v : p (t x) = x := by rw [← e,← h,inv]
    rw [← h]
    exact p.eq_symm_apply.mpr v
  · have v := p.eq_symm_apply.mp h
    have z : p x = t x := t.injective (by rw [inv,e,v])
    exact z.trans h

theorem preserve (inv : Function.Involutive t)
    (c : Commute (adj G) ((steps t).w 1)) {x y : V} (a : G.Adj x y) : G.Adj (t x) (t y) := by
  have t' : t⁻¹ = t := by
    ext v
    exact t.symm_apply_eq.mpr (inv v).symm
  have e := c.eq
  rw [w_pm,pow_one,t',mul_add,add_mul] at e
  have eq := twice_cancel e
  have b := congrArg (fun M : ZMat V => M x (t y)) eq
  change (adj G*pm t) x (t y) = (pm t*adj G) x (t y) at b
  rw [pm_right,pm_left,t.symm_apply_apply] at b
  by_contra no
  simp [adj,a,no] at b

theorem fixed_split (h : Near G m 2) (rot : Rotation (gap G) p)
    (cm : Commute t p) (inv : Function.Involutive t)
    (c : Commute (adj G) ((steps t).w 1)) :
    Split G (univ.filter fun v => t v = v) := by
  constructor
  · intro x hx y hy
    simp only [mem_filter,mem_univ,true_and] at hx hy
    exact across rot cm hx hy
  · intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx
    change t x ≠ x at hx
    have a := opposite rot cm inv x
    rw [gap_iff] at a
    push Not at a
    obtain ⟨z,xz,tz⟩ := a hx.symm
    have u := preserve inv c tz
    rw [inv] at u
    have zf := h.thin hx.symm u (preserve inv c xz) xz tz
    refine ⟨z,⟨by simp [zf],xz⟩,?_⟩
    rintro y ⟨hy,xy⟩
    have yf := (mem_filter.mp hy).2
    have b := preserve inv c xy
    rw [yf] at b
    exact h.thin hx.symm xy b xz tz

theorem even_period (h : Near G m 2) (rot : Rotation (gap G) p)
    (comm : Commute (adj G) ((steps p).w 1))
    {l : ℕ} (per : p^(l+l) = 1) (ne : p^l ≠ 1) : ∃ i : ℤ, i^2 = (m:ℤ)-2 := by
  rw [pow_add] at per
  have inv : Function.Involutive (p^l) := fun x => DFunLike.congr_fun per x
  have a := fixed_split h rot ((Commute.refl p).pow_left l) inv (power_comm comm l)
  apply a.square h
  by_contra! no
  apply ne
  ext x
  exact (mem_filter.mp (no x)).2

#print axioms even_period
end Bounds552.Two
