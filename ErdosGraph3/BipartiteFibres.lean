import ErdosGraph3.BipartiteParameter

/-!
# Controlling coincidences between two types of columns

For a nonsquare D, a square can equal D times another
square only when both squares vanish. Thus the function
on two copies of the field given by z^2 and D z^2
has fibres of size at most two.
-/

noncomputable section
namespace Bounds558
open Finset
variable {I J K : Type}

def Twice (f : I → K) := ∀ x y z, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z

theorem Twice.card [DecidableEq K] [Fintype I] {f : I → K} (a : Twice f) (b : K) :
    #(univ.filter fun x => f x = b) ≤ 2 := by
  by_contra! bad
  obtain ⟨x,y,z,hx,hy,hz,p,q,r⟩ := two_lt_card_iff.mp bad
  have g := a x y z ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  exact g.elim p (fun e => e.elim q r)

theorem Twice.pull {f : I → K} {g : J → K} (a : Twice g) (p : I → J)
    (inj : Function.Injective p) (e : ∀ x y, f x = f y → g (p x) = g (p y)) : Twice f := by
  intro x y z b c
  exact (a _ _ _ (e _ _ b) (e _ _ c)).imp (@inj _ _) (Or.imp (@inj _ _) (@inj _ _))

theorem two_sides {f : K ⊕ K → K}
    (l : ∀ x y, f (.inl x) = f (.inl y) → x = y)
    (r : ∀ x y, f (.inr x) = f (.inr y) → x = y) : Twice f := by
  rintro (x|x) (y|y) (z|z) a b
  all_goals first
    | exact Or.inl (congrArg Sum.inl (l _ _ a))
    | exact Or.inl (congrArg Sum.inr (r _ _ a))
    | exact Or.inr (Or.inl (congrArg Sum.inl (l _ _ b)))
    | exact Or.inr (Or.inl (congrArg Sum.inr (r _ _ b)))
    | exact Or.inr (Or.inr (congrArg Sum.inl (l _ _ (a.symm.trans b))))
    | exact Or.inr (Or.inr (congrArg Sum.inr (r _ _ (a.symm.trans b))))

variable [Field K] {d : K}

theorem separate_squares (ns : ∀ y : K, y^2 ≠ d) {x y : K} (e : x^2 = d*y^2) :
    x = 0 ∧ y = 0 := by
  have z : y = 0 := by
    by_contra ne
    apply ns (x/y)
    rw [div_pow,div_eq_iff (pow_ne_zero 2 ne),e]
  rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero] at e
  exact ⟨sq_eq_zero_iff.mp e,z⟩

theorem three_squares {x y z : K} (e : x^2 = y^2) (f : x^2 = z^2) :
    x = y ∨ x = z ∨ y = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
  · exact Or.inl a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp f with b|b
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (neg_injective (a.symm.trans b)))

def folded (d : K) : K ⊕ K → K := Sum.elim (fun x => x^2) (fun y => d*y^2)

theorem folded_twice (ns : ∀ y : K, y^2 ≠ d) : Twice (folded d) := by
  have ne : d ≠ 0 := fun h => ns 0 (by simp [h])
  rintro (x|x) (y|y) (z|z) e f <;> simp only [folded,Sum.elim_inl,Sum.elim_inr,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_or,or_false] at *
  · exact three_squares e f
  · exact (separate_squares ns f).1.trans (separate_squares ns (e.symm.trans f)).1.symm
  · exact (separate_squares ns e).1.trans (separate_squares ns (f.symm.trans e)).1.symm
  · exact (separate_squares ns e).2.trans (separate_squares ns f).2.symm
  · exact (separate_squares ns e.symm).1.trans (separate_squares ns f.symm).1.symm
  · exact (separate_squares ns e.symm).2.trans (separate_squares ns (e.symm.trans f)).2.symm
  · exact (separate_squares ns f.symm).2.trans (separate_squares ns (f.symm.trans e)).2.symm
  · exact three_squares (mul_left_cancel₀ ne e) (mul_left_cancel₀ ne f)

#print axioms folded_twice
end Bounds558
