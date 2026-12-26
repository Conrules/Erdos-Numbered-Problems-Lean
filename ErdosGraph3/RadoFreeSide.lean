import ErdosGraph3.RadoActivity

/-!
# One free side

After fixing the chosen vertices on one side of a bipartite graph,
every subset of the other available side is allowed. If there are
b such vertices, the total weight on this second side is (1+t)^b,
and the mean number occupied is bt/(1+t).
-/

noncomputable section
namespace Bounds112.HardCore
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B I J S : Finset V} {t : ℝ}

theorem binomial (t : ℝ) (A : Finset V) :
    ∑ I ∈ A.powerset, t^#I = (1+t)^#A := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_powerset_insert hx,ih,card_insert_of_notMem hx,pow_succ]
    have e : (∑ I ∈ A.powerset, t^#(insert x I)) = (1+t)^#A * t := by
      rw [← ih,sum_mul]
      refine sum_congr rfl fun I hi => ?_
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hi) hx),pow_succ]
    rw [e]
    ring

theorem first_moment (t : ℝ) (A : Finset V) :
    (1+t) * (∑ I ∈ A.powerset, t^#I * (#I : ℝ)) = t * #A * (1+t)^#A := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_powerset_insert hx,card_insert_of_notMem hx,pow_succ,Nat.cast_add,Nat.cast_one]
    have e : (∑ I ∈ A.powerset, t^#(insert x I) * (#(insert x I) : ℝ)) =
        t*(∑ I ∈ A.powerset, t^#I * (#I : ℝ)) + t*(1+t)^#A := by
      rw [← binomial t A,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun I hi => ?_
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hi) hx),pow_succ,Nat.cast_add,
        Nat.cast_one]
      ring
    rw [e]
    linarith only [ih,congrArg (fun u => t*u) ih]

theorem subfamily (G : V → V → Prop) (h : A ⊆ B) : family G A ⊆ family G B := by
  intro I hi
  obtain ⟨i,j⟩ := mem_family.mp hi
  exact mem_family.mpr ⟨i.trans h,j⟩

theorem Z_side (h : Independent G A) (i : A ⊆ S) (ht : 0 ≤ t) :
    (1+t)^#A ≤ Z G S t := by
  rw [← binomial t A,← full h,Z]
  exact sum_le_sum_of_subset_of_nonneg (subfamily G i) (fun _ _ _ => by positivity)

theorem mass_add (G : V → V → Prop) (d : Disjoint A B) (t : ℝ) :
    mass G (A ∪ B) A t + mass G (A ∪ B) B t = Y G (A ∪ B) t := by
  unfold mass Y
  rw [← sum_add_distrib]
  refine sum_congr rfl fun I hi => ?_
  have q := (mem_family.mp hi).1
  have z : Disjoint (I ∩ A) (I ∩ B) := d.mono inter_subset_right inter_subset_right
  rw [← mul_add,← Nat.cast_add,← card_union_of_disjoint z,← inter_union_distrib_left,
    inter_eq_left.mpr q]

def wt (G : V → V → Prop) (t : ℝ) (B I : Finset V) : ℝ :=
  t^#I * (1+t)^#(allowed G I B)

theorem split_Z (a : Independent G A) (b : Independent G B) (d : Disjoint A B) (t : ℝ) :
    Z G (A ∪ B) t = ∑ I ∈ A.powerset, wt G t B I := by
  rw [Z,split_sum G d,full a]
  refine sum_congr rfl fun I hi => ?_
  rw [wt,full (restrict b (allowed_sub G I B)),← binomial,mul_sum]
  refine sum_congr rfl fun J hj => ?_
  rw [card_union_of_disjoint (d.mono (mem_powerset.mp hi)
    ((mem_powerset.mp hj).trans (allowed_sub ..))),pow_add]

theorem split_A (a : Independent G A) (b : Independent G B) (d : Disjoint A B) (t : ℝ) :
    mass G (A ∪ B) A t = ∑ I ∈ A.powerset, wt G t B I * #I := by
  rw [mass,split_sum G d,full a]
  refine sum_congr rfl fun I hi => ?_
  rw [wt,full (restrict b (allowed_sub G I B)),← binomial,mul_sum,sum_mul]
  refine sum_congr rfl fun J hj => ?_
  have u := mem_powerset.mp hi
  have v := (mem_powerset.mp hj).trans (allowed_sub ..)
  rw [card_union_of_disjoint (d.mono u v),pow_add,(recover d u v).1]

theorem split_B (a : Independent G A) (b : Independent G B) (d : Disjoint A B) (t : ℝ) :
    (1+t) * mass G (A ∪ B) B t =
    t * (∑ I ∈ A.powerset, wt G t B I * #(allowed G I B)) := by
  rw [mass,split_sum G d,full a,mul_sum,mul_sum]
  refine sum_congr rfl fun I hi => ?_
  let R := allowed G I B
  have e : (∑ J ∈ family G R, t^#(I ∪ J) * (#((I ∪ J) ∩ B) : ℝ)) =
      t^#I * (∑ J ∈ R.powerset, t^#J * (#J : ℝ)) := by
    rw [full (restrict b (allowed_sub G I B)),mul_sum]
    refine sum_congr rfl fun J hj => ?_
    have u := mem_powerset.mp hi
    have v := (mem_powerset.mp hj).trans (allowed_sub G I B)
    rw [card_union_of_disjoint (d.mono u v),pow_add,(recover d u v).2,mul_assoc]
  rw [e,← mul_assoc,mul_comm (1+t),mul_assoc,first_moment,wt]
  dsimp [R]
  ring

#print axioms split_B
end Bounds112.HardCore
