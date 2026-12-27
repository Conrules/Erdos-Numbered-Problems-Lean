import ErdosGraph3.RadoPart

/-!
# Two independent first-side choices with a common second side

Expand the common partition function and sum first over the second
side. Once this choice has been made, the two first-side choices
factor. With a suitable activity reduction, their combined partition
function costs at most the original partition function.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B I J K : Finset V} {D t v u : ℝ}

theorem switch_allowed (i : I ∈ family G A) (k : K ∈ family G B) :
    K ⊆ allowed G I B ↔ I ∈ family G (allowed G K A) := by
  constructor
  · intro r
    refine mem_family.mpr ⟨?_,(mem_family.mp i).2⟩
    intro x hx
    refine mem_allowed.mpr ⟨(mem_family.mp i).1 hx,?_⟩
    exact fun _ hy e => (mem_allowed.mp (r hy)).2 _ hx e.symm
  · intro r y hy
    refine mem_allowed.mpr ⟨(mem_family.mp k).1 hy,?_⟩
    exact fun _ hx e => (mem_allowed.mp ((mem_family.mp r).1 hx)).2 _ hy e.symm

theorem restrict_Z (G : V → V → Prop) (h : A ⊆ B) (t : ℝ) :
    Z G A t = ∑ I ∈ family G B, if I ∈ family G A then t^#I else 0 := by
  rw [← sum_filter, show (family G B).filter (· ∈ family G A) = family G A by
    ext I
    exact mem_filter.trans ⟨And.right,fun m => ⟨subfamily G h m,m⟩⟩]
  rfl

def twice (G : V → V → Prop) (t v : ℝ) (B : Finset V) (p : Finset V × Finset V) :=
  (t/v)^#p.1 * (t/v)^#p.2 * Z G (allowed G p.1 B ∩ allowed G p.2 B) t

def keepWeight (G : V → V → Prop) (r : ℝ) (A K I : Finset V) :=
  if I ∈ family G (allowed G K A) then r^#I else 0

theorem expand_twice (i : I ∈ family G A) (j : J ∈ family G A)
    (B : Finset V) (t v : ℝ) :
    twice G t v B (I,J) = ∑ K ∈ family G B,
      t^#K * (keepWeight G (t/v) A K I * keepWeight G (t/v) A K J) := by
  have f : allowed G I B ∩ allowed G J B ⊆ B :=
    inter_subset_left.trans (allowed_sub ..)
  unfold twice
  dsimp only
  rw [restrict_Z G f, mul_sum]
  refine sum_congr rfl fun K k => ?_
  have m : K ∈ family G (allowed G I B ∩ allowed G J B) ↔
      I ∈ family G (allowed G K A) ∧ J ∈ family G (allowed G K A) := by
    rw [mem_family, and_iff_left (mem_family.mp k).2, subset_inter_iff,
      switch_allowed i k, switch_allowed j k]
  simp only [keepWeight,m]
  by_cases h : I ∈ family G (allowed G K A) <;>
    by_cases g : J ∈ family G (allowed G K A) <;> simp [h,g,mul_comm (t^#K)]

theorem sum_twice (G : V → V → Prop) (A B : Finset V) (t v : ℝ) :
    ∑ p ∈ family G A ×ˢ family G A, twice G t v B p =
    ∑ K ∈ family G B, t^#K * (Z G (allowed G K A) (t/v))^2 := by
  trans ∑ p ∈ family G A ×ˢ family G A, ∑ K ∈ family G B,
      t^#K * (keepWeight G (t/v) A K p.1 * keepWeight G (t/v) A K p.2)
  · refine sum_congr rfl fun p hp => ?_
    exact expand_twice (mem_product.mp hp).1 (mem_product.mp hp).2 B t v
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [← mul_sum, sum_product, restrict_Z G (allowed_sub G K A), sq, sum_mul_sum]
  rfl

theorem Sparse.square_cost (a : Sparse G A D) (hd : 0 ≤ D) (ht : 0 < t)
    (hu : (1+D)*t = u) (hv : v = 2*(1+u)) :
    (Z G A (t/v))^2 ≤ Z G A t := by
  have up : 0 < u := hu ▸ (show 0 < (1+D)*t by positivity)
  have vp : 0 < v := by rw [hv]; positivity
  have z := Z_pos G A (div_pos ht vp)
  apply (log_le_log_iff (pow_pos z 2) (Z_pos G A ht)).mp
  rw [log_pow,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ (show 0 < 1+u by positivity)
  have m := mul_le_mul_of_nonneg_left (Z_upper G A (div_pos ht vp)) vp.le
  rw [mul_left_comm v (#A : ℝ),mul_div_cancel₀ _ vp.ne',hv] at m
  have l := a.lower hd ht
  rw [hu] at l
  rw [hv]
  linarith only [l,m]

theorem twice_le (a : Sparse G A D) (d : Disjoint A B) (hd : 0 ≤ D)
    (ht : 0 < t) (hu : (1+D)*t = u) (hv : v = 2*(1+u)) :
    ∑ p ∈ family G A ×ˢ family G A, twice G t v B p ≤ Z G (A ∪ B) t := by
  rw [sum_twice, union_comm A B, part_Z G d.symm]
  exact sum_le_sum fun K _ => mul_le_mul_of_nonneg_left
    ((a.sub (allowed_sub G K A)).square_cost hd ht hu hv) (pow_nonneg ht.le _)

#print axioms twice_le
end Bounds112.HardCore
