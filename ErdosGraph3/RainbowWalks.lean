import ErdosGraph3.RainbowEnergy
import ErdosGraph3.RainbowPoles

/-!
# Two-edge walk counts and their completion

The row and column for the colour c(x,y) have sum d-1, due to
the missing loops. Adding one entry at their intersection restores
the common margin d without changing the off-diagonal support.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] {c : V → V → A} {x y : V} {d : ℕ}

def hit (c : V → V → A) (x z : V) (a : A) : ℝ :=
  if x ≠ z ∧ c x z = a then 1 else 0

def walks (c : V → V → A) (x y : V) (a b : A) : ℝ :=
  ∑ z, hit c x z a * hit c y z b

def complete (c : V → V → A) (x y : V) (a b : A) : ℝ :=
  walks c x y a b + hit c x y a * hit c x y b

def agreement (c : V → V → A) (x y : V) : ℕ :=
  #{z | x ≠ z ∧ y ≠ z ∧ c x z = c y z}

omit [Fintype A] in
theorem Balanced.flip (h : Balanced c d) (x y : V) (i : A) :
    hit c x y i = hit c y x i := by
  simp only [hit,h.symm x y,ne_comm (a := x)]

omit [Fintype V] in
theorem hit_sum (c : V → V → A) (x y : V) :
    ∑ a, hit c x y a = if x = y then 0 else 1 := by
  by_cases e : x = y
  · simp [hit,e]
  · simp [hit,e]

omit [Fintype A] in
theorem Balanced.count (h : Balanced c d) (x : V) (a : A) :
    ∑ z, hit c x z a = d := by
  simp only [hit,sum_boole,h.degree]

theorem Balanced.order (h : Balanced c d) (x : V) :
    Fintype.card V = Fintype.card A*d + 1 := by
  have e : ∑ z, ∑ a, hit c x z a = (Fintype.card A:ℝ)*d := by
    rw [sum_comm]; simp only [h.count,sum_const,nsmul_eq_mul,card_univ]
  have g : ∑ z, ∑ a, hit c x z a = (Fintype.card V:ℝ)-1 := by
    have a : ∀ z, ∑ i, hit c x z i = 1-(if x = z then 1 else 0) := by
      intro z; rw [hit_sum]; split <;> norm_num
    simp [a,sum_sub_distrib]
  exact_mod_cast (show (Fintype.card V:ℝ) = Fintype.card A*d+1 by linarith only [e,g])

theorem Balanced.row (h : Balanced c d) (x y : V) (a : A) :
    ∑ b, complete c x y a b = d := by
  unfold complete walks
  rw [sum_add_distrib,sum_comm,← mul_sum]
  simp_rw [← mul_sum,hit_sum]
  rw [show ∑ z, hit c x z a * (if y = z then (0:ℝ) else 1) =
      ∑ z, (hit c x z a - if y = z then hit c x z a else 0) from by
        refine sum_congr rfl fun z _ => ?_
        split <;> simp]
  rw [sum_sub_distrib,h.count,sum_ite_eq,if_pos (mem_univ y)]
  by_cases e : x = y
  · simp [e,hit]
  · simp [e]

theorem Balanced.col (h : Balanced c d) (x y : V) (b : A) :
    ∑ a, complete c x y a b = d := by
  rw [← h.row y x b]
  refine sum_congr rfl fun a _ => ?_
  unfold complete walks
  rw [h.flip x y a,h.flip x y b]
  congr 1
  · exact sum_congr rfl fun z _ => mul_comm _ _
  · ring

omit [Fintype A] in
theorem support (c : V → V → A) (x y : V) :
    Supported (palette c x y) (complete c x y) := by
  intro i j ne h
  by_contra bad
  apply h
  have zero : ∀ z, hit c x z i * hit c y z j = 0 := by
    intro z
    by_cases a : x ≠ z ∧ c x z = i
    · by_cases b : y ≠ z ∧ c y z = j
      · exact (bad ⟨ne,z,a.1,b.1,by rw [a.2,b.2]⟩).elim
      · simp [hit,b]
    · simp [hit,a]
  have extra : hit c x y i * hit c x y j = 0 := by
    unfold hit
    split_ifs <;> simp_all
  simp [complete,walks,zero,extra]

theorem walk_trace (c : V → V → A) (x y : V) :
    diagonal (walks c x y) = agreement c x y := by
  unfold diagonal walks
  rw [sum_comm]
  have a : ∀ z, ∑ i, hit c x z i * hit c y z i =
      if x ≠ z ∧ y ≠ z ∧ c x z = c y z then 1 else 0 := by
    intro z
    by_cases hx : x = z
    · simp [hit,hx]
    by_cases hy : y = z
    · simp [hit,hy]
    simp [hit,hx,hy,eq_comm]
  simp only [a,sum_boole,agreement]

theorem complete_trace (c : V → V → A) (ne : x ≠ y) :
    diagonal (complete c x y) = (agreement c x y:ℝ)+1 := by
  rw [← walk_trace]
  unfold diagonal complete
  rw [sum_add_distrib]
  simp [hit,ne]

theorem complete_energy (c : V → V → A) (ne : x ≠ y) :
    energy (complete c x y) =
      energy (walks c x y)+2*walks c x y (c x y) (c x y)+1 := by
  have e : ∀ i j, complete c x y i j ^ 2 = walks c x y i j ^ 2 +
      if c x y = i then (if c x y = j then 2*walks c x y i j+1 else 0) else 0 := by
    intro i j
    by_cases a : c x y = i
    · subst i
      by_cases b : c x y = j
      · subst j; simp [complete,hit,ne]; ring
      · simp [complete,hit,ne,b]
    · simp [complete,hit,ne,a]
  unfold energy
  simp only [e,sum_add_distrib]
  rw [sum_comm (s := univ) (t := univ)
    (f := fun i j => if c x y = i then if c x y = j then 2*walks c x y i j+1 else 0 else 0)]
  simp [add_assoc]

end Bounds811
