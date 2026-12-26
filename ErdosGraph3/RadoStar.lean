import ErdosGraph3.RadoActivity

/-!
# The view at a vertex

After conditioning outside a vertex and its neighbourhood, its
allowed closed neighbourhood consists of the centre and a subset R
of its neighbours. Independent sets there either consist of the
centre alone, or are independent subsets of R.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {N R I J S : Finset V} {x : V}

def score (x : V) (N : Finset V) (a b : ℝ) (I : Finset V) :=
  (if x ∈ I then a else 0) + b * (#(I ∩ N) : ℝ)

theorem centre (h : ∀ y ∈ R, Touch G x y) :
    family G (insert x R) = insert {x} (family G R) := by
  ext I
  rw [mem_insert,mem_family,mem_family]
  constructor
  · rintro ⟨sub,ind⟩
    by_cases c : x ∈ I
    · left
      apply Subset.antisymm _ (singleton_subset_iff.mpr c)
      intro y hy
      rcases mem_insert.mp (sub hy) with e|yr
      · exact mem_singleton.mpr e
      have v := h y yr
      rcases v.2 with a|a
      · exact (ind x c y hy v.1 a).elim
      · exact (ind y hy x c v.1.symm a).elim
    · exact Or.inr ⟨fun _ hy => (mem_insert.mp (sub hy)).resolve_left
        (fun e => c (e ▸ hy)),ind⟩
  · rintro (rfl|⟨q,i⟩)
    · exact ⟨singleton_subset_iff.mpr (mem_insert_self ..),by simp [Independent]⟩
    · exact ⟨q.trans (subset_insert ..),i⟩

theorem centre_test {a b c t : ℝ} (sub : R ⊆ N) (neigh : ∀ y ∈ N, Touch G x y)
    (test : c * (t+Z G R t) ≤ a*t + b*Y G R t) :
    0 ≤ ∑ I ∈ family G (insert x R), t^#I * (score x N a b I - c) := by
  have xn : x ∉ N := fun u => (neigh x u).1 rfl
  have out : ({x} : Finset V) ∉ family G R :=
    fun h => xn (sub ((mem_family.mp h).1 (mem_singleton_self _)))
  have single : score x N a b {x} = a := by
    have d : Disjoint ({x} : Finset V) N := disjoint_singleton_left.mpr xn
    simp [score,disjoint_iff_inter_eq_empty.mp d]
  rw [centre (fun _ hy => neigh _ (sub hy)),sum_insert out,single,card_singleton,pow_one]
  have e : (∑ I ∈ family G R, t^#I * (score x N a b I - c)) =
      b*Y G R t - c*Z G R t := by
    rw [Y,Z,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun I hi => ?_
    have i := (mem_family.mp hi).1.trans sub
    have z : x ∉ I := fun u => xn (i u)
    rw [score,if_neg z,inter_eq_left.mpr i]
    ring
  rw [e]
  linarith only [test]

theorem centre_extension {a b c t : ℝ} (ht : 0 ≤ t)
    (neigh : ∀ y ∈ N, Touch G x y) (d : Disjoint I (insert x N))
    (free : ∀ y ∈ I, ¬ Touch G x y)
    (test : ∀ R ⊆ N, c * (t+Z G R t) ≤ a*t + b*Y G R t) :
    0 ≤ ∑ J ∈ family G (allowed G I (insert x N)),
      t^#(I ∪ J) * (score x N a b (I ∪ J) - c) := by
  let R := allowed G I N
  have sub : R ⊆ N := allowed_sub ..
  have e : allowed G I (insert x N) = insert x R := by
    ext y
    by_cases m : y = x
    · subst y
      simpa using free
    · simp [m,R]
  have z : x ∉ I := fun u => disjoint_left.mp d u (mem_insert_self ..)
  have dn : Disjoint I N := d.mono_right (subset_insert ..)
  rw [e]
  have v : (∑ J ∈ family G (insert x R), t^#(I ∪ J) * (score x N a b (I ∪ J) - c)) =
      t^#I * ∑ J ∈ family G (insert x R), t^#J * (score x N a b J - c) := by
    rw [mul_sum]
    refine sum_congr rfl fun J hj => ?_
    have m := (mem_family.mp hj).1.trans (insert_subset_insert x sub)
    rw [card_union_of_disjoint (d.mono_right m),pow_add,score,score,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp dn,empty_union]
    simp only [mem_union,z,false_or,mul_assoc]
  rw [v]
  exact mul_nonneg (pow_nonneg ht _) (centre_test sub neigh (test R sub))

#print axioms centre_extension
end Bounds112.HardCore
