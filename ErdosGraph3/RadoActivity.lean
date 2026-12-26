import ErdosGraph3.RadoPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent sets with a positive activity

Use finite sums throughout. An independent set has weight t to the
power of its size. To condition on the first of two disjoint sets,
first choose its independent subset I, then keep just those vertices
of the second set that have no neighbour in I.

The definitions do not assume the graph is triangle-free. As elsewhere
in this development loops are ignored and both orientations count
as a single adjacency.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B I J S : Finset V} {x : V}

def family (G : V → V → Prop) (S : Finset V) := S.powerset.filter (Independent G)
def allowed (G : V → V → Prop) (I B : Finset V) :=
  B.filter fun x => ∀ y ∈ I, ¬ Touch G x y

def Z (G : V → V → Prop) (S : Finset V) (t : ℝ) :=
  ∑ I ∈ family G S, t^#I

def mass (G : V → V → Prop) (S A : Finset V) (t : ℝ) :=
  ∑ I ∈ family G S, t^#I * (#(I ∩ A) : ℝ)

def Y (G : V → V → Prop) (S : Finset V) (t : ℝ) :=
  ∑ I ∈ family G S, t^#I * (#I : ℝ)

@[simp] theorem mem_family : I ∈ family G S ↔ I ⊆ S ∧ Independent G I := by
  simp only [family,mem_filter,mem_powerset]

@[simp] theorem mem_allowed : x ∈ allowed G I B ↔ x ∈ B ∧ ∀ y ∈ I, ¬ Touch G x y :=
  mem_filter

theorem allowed_sub (G : V → V → Prop) (I B : Finset V) : allowed G I B ⊆ B :=
  filter_subset ..

theorem restrict (h : Independent G S) (i : I ⊆ S) : Independent G I :=
  fun _ hx _ hy => h _ (i hx) _ (i hy)

theorem full (h : Independent G S) : family G S = S.powerset := by
  ext I
  rw [mem_family,mem_powerset]
  exact ⟨And.left,fun i => ⟨i,restrict h i⟩⟩

theorem join (h : I ∈ family G A) (g : J ∈ family G (allowed G I B)) :
    I ∪ J ∈ family G (A ∪ B) := by
  obtain ⟨a,b⟩ := mem_family.mp h
  obtain ⟨c,d⟩ := mem_family.mp g
  refine mem_family.mpr ⟨union_subset_union a (c.trans (allowed_sub ..)),?_⟩
  exact independent_union b d (fun _ hx => (mem_allowed.mp (c hx)).2)

theorem separate (h : S ∈ family G (A ∪ B)) :
    S ∩ A ∈ family G A ∧ S ∩ B ∈ family G (allowed G (S ∩ A) B) := by
  have ind := (mem_family.mp h).2
  refine ⟨mem_family.mpr ⟨inter_subset_right,restrict ind inter_subset_left⟩,
    mem_family.mpr ⟨?_,restrict ind inter_subset_left⟩⟩
  intro x hx
  obtain ⟨xs,xb⟩ := mem_inter.mp hx
  refine mem_allowed.mpr ⟨xb,?_⟩
  intro y hy e
  have ys := (mem_inter.mp hy).1
  rcases e.2 with a|a
  · exact ind x xs y ys e.1 a
  · exact ind y ys x xs e.1.symm a

theorem recover (d : Disjoint A B) (ia : I ⊆ A) (jb : J ⊆ B) :
    (I ∪ J) ∩ A = I ∧ (I ∪ J) ∩ B = J := by
  constructor
  · rw [union_inter_distrib_right, inter_eq_left.mpr ia,
      disjoint_iff_inter_eq_empty.mp (d.symm.mono_left jb),union_empty]
  · rw [union_inter_distrib_right,inter_eq_left.mpr jb,
      disjoint_iff_inter_eq_empty.mp (d.mono_left ia),empty_union]

theorem split_sum (G : V → V → Prop) (d : Disjoint A B) (F : Finset V → ℝ) :
    ∑ S ∈ family G (A ∪ B), F S =
      ∑ I ∈ family G A, ∑ J ∈ family G (allowed G I B), F (I ∪ J) := by
  symm
  rw [sum_sigma']
  apply sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    exact join (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
  · rintro ⟨I,J⟩ p ⟨K,L⟩ q h
    obtain ⟨ia,jb⟩ := mem_sigma.mp p
    obtain ⟨ka,lb⟩ := mem_sigma.mp q
    obtain ⟨e,f⟩ := recover d (mem_family.mp ia).1 ((mem_family.mp jb).1.trans (allowed_sub ..))
    obtain ⟨g,h'⟩ := recover d (mem_family.mp ka).1 ((mem_family.mp lb).1.trans (allowed_sub ..))
    have eq : I ∪ J = K ∪ L := h
    have i : I = K := e.symm.trans ((congrArg (· ∩ A) eq).trans g)
    have j : J = L := f.symm.trans ((congrArg (· ∩ B) eq).trans h')
    rw [i,j]
  · intro S hs
    refine ⟨⟨S ∩ A,S ∩ B⟩,mem_sigma.mpr (separate hs),?_⟩
    exact (inter_union_distrib_left S A B).symm.trans (inter_eq_left.mpr (mem_family.mp hs).1)
  · intro p _
    rfl

theorem Z_pos (G : V → V → Prop) (S : Finset V) {t : ℝ} (ht : 0 < t) :
    0 < Z G S t := by
  have n : ∅ ∈ family G S := by simp [Independent]
  exact sum_pos (fun _ _ => pow_pos ht _) ⟨_,n⟩

theorem Y_nonneg (G : V → V → Prop) (S : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Y G S t := sum_nonneg fun _ _ => by positivity

#print axioms split_sum
end Bounds112.HardCore
