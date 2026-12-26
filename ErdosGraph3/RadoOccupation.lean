import ErdosGraph3.RadoStar

/-!
# From one allowed neighbourhood to an independent set

This is the finite weighted-sum form of the local occupancy
principle. For comparison see arXiv:2003.14361. We allow arbitrary
nonnegative coefficients a and b. An independent set of size at
most k scores at most k(a+2kb) across all roots.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {I S : Finset V} {k : ℕ} {x : V}
  {a b c t : ℝ}

theorem score_nonneg (ht : 0 < t) (hx : x ∈ S)
    (test : ∀ R ⊆ rim G x S, c*(t+Z G R t) ≤ a*t + b*Y G R t) :
    0 ≤ ∑ I ∈ family G S, t^#I * (score x (rim G x S) a b I - c) := by
  let T := leftOver G x S
  let N := rim G x S
  have n : ∀ y ∈ N, Touch G x y := fun _ hy => (in_rim.mp hy).2
  have e : T ∪ insert x N = S := by
    rw [union_comm,insert_union,rim_left,insert_erase hx]
  have d : Disjoint T (insert x N) := by
    rw [disjoint_insert_right]
    exact ⟨fun r => (mem_erase.mp (mem_sdiff.mp r).1).1 rfl,(rim_disjoint G x S).symm⟩
  have z := split_sum G d (fun I => t^#I * (score x N a b I - c))
  rw [e] at z
  rw [z]
  refine sum_nonneg fun J hj => ?_
  have j := (mem_family.mp hj).1
  apply centre_extension ht.le n (d.mono_left j) _ test
  intro y hy adj
  exact (mem_sdiff.mp (j hy)).2 (in_rim.mpr ⟨left_sub G x S (j hy),adj⟩)

theorem score_total (G : V → V → Prop) (a b : ℝ) (sub : I ⊆ S) :
    ∑ x ∈ S, score x (rim G x S) a b I =
      (#I : ℝ)*a + b * edges G I S := by
  unfold score
  rw [sum_add_distrib,← mul_sum]
  have e : (∑ x ∈ S, if x ∈ I then a else 0) = (#I : ℝ)*a := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have g : S.filter (· ∈ I) = I := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    rw [g]
  rw [e,edges_comm G I S,edges,Nat.cast_sum]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  have f : I ∩ rim G x S = rim G x I := by
    ext y
    simp only [mem_inter,in_rim]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  rw [f,degree]

theorem score_upper (h : Limited G k S) (hi : I ∈ family G S) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ x ∈ S, score x (rim G x S) a b I ≤ (k : ℝ) * (a+2*k*b) := by
  obtain ⟨sub,ind⟩ := mem_family.mp hi
  have cp : (#I : ℝ) ≤ k := by exact_mod_cast h.cap I sub ind
  have e : (edges G I S : ℝ) ≤ 2*k*(#I : ℝ) := by
    have f : edges G I S ≤ 2*k* #I := by
      simpa only [zero_mul,mul_zero,add_zero] using h.initial I sub
    exact_mod_cast f
  rw [score_total G a b sub]
  have z := mul_le_mul_of_nonneg_left cp (show 0 ≤ a+2*k*b by positivity)
  linarith only [z,mul_le_mul_of_nonneg_left e hb]

theorem local_to_global (h : Limited G k S) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (test : ∀ x ∈ S, ∀ R ⊆ rim G x S, c*(t+Z G R t) ≤ a*t + b*Y G R t) :
    c*(#S : ℝ) ≤ (k : ℝ) * (a+2*k*b) := by
  have e := sum_nonneg (s := S) fun x hx => score_nonneg ht hx (test x hx)
  rw [sum_comm] at e
  have w : 0 < Z G S t := Z_pos G S ht
  have m : 0 ≤ Z G S t * ((k : ℝ)*(a+2*k*b)-c* #S) := by
    apply le_trans e
    rw [Z,sum_mul]
    refine sum_le_sum fun I hi => ?_
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (#S : ℝ) c]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (score_upper h hi ha hb) le_rfl)
      (pow_nonneg ht.le _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right m w)

#print axioms local_to_global
end Bounds112.HardCore
