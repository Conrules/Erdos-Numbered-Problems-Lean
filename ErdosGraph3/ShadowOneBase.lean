import ErdosGraph3.ShadowAngleGeneral

/-!
# Uniformity loss one for every k

At each vertex x mark a largest family on at most k edges
which, together with x, spans at most h times its size
plus one vertices. Discard only those edges marked at
every incident vertex. This costs at most (k−1)n/r edges.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

def budget (h k : ℕ) (x : V) (B : Finset (Finset V)) :=
  #B ≤ k ∧ #(insert x (points B)) ≤ #B*h+1

structure Barrier (H : Finset (Finset V)) (h k : ℕ) (x : V)
    (B : Finset (Finset V)) : Prop where
  sub : B ⊆ H
  few : #B < k
  size : #(insert x (points B)) ≤ #B*h+1
  top : ∀ ⦃F⦄, F ⊆ H → budget h k x F → #F ≤ #B

lemma exists_barrier (a : Sparse H h k) (x : V) : ∃ B, Barrier H h k x B := by
  let Z := H.powerset.filter (budget h k x)
  have p : ∅ ∈ Z := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [budget,points]⟩
  obtain ⟨B,m,t⟩ := exists_max_image Z card ⟨_,p⟩
  obtain ⟨b,i,y⟩ := mem_filter.mp m
  have s := mem_powerset.mp b
  refine ⟨B,s,?_,y,fun F d u => t F (mem_filter.mpr ⟨mem_powerset.mpr d,u⟩)⟩
  by_contra! w
  have r := le_antisymm i w
  have j := (card_le_card (subset_insert x _)).trans y
  rw [r] at j
  exact (not_lt.mpr (j.trans (by omega))) (a.wide s r)

def Safe (H E : Finset (Finset V)) (h k : ℕ) :=
  ∀ ⦃e⦄, e ∈ E → ∃ x ∈ e, ∃ B, Barrier H h k x B ∧ e ∉ B

theorem clean [Fintype V] (a : Sparse H h k) :
    ∃ E ⊆ H, Safe H E h k ∧ (#H - #E)*(h+2) ≤ Fintype.card V * (k-1) := by
  obtain ⟨C,b⟩ := Classical.axiomOfChoice (exists_barrier a)
  let D := H.filter (fun e => ∀ x ∈ e, e ∈ C x)
  have s : D ⊆ H := filter_subset _ _
  refine ⟨H \ D,sdiff_subset,?_,?_⟩
  · intro e i
    obtain ⟨p,n⟩ := mem_sdiff.mp i
    have z : ¬ ∀ x ∈ e, e ∈ C x := fun q => n (mem_filter.mpr ⟨p,q⟩)
    push Not at z
    obtain ⟨x,t,w⟩ := z
    exact ⟨x,t,C x,b x,w⟩
  · have t : #H - #(H \ D) = #D := by
      have := card_sdiff_add_card_eq_card s
      omega
    rw [t]
    calc
      #D*(h+2) = ∑ e ∈ D, ∑ x : V, if x ∈ e then 1 else 0 := by
        simp only [← sum_filter,sum_const,smul_eq_mul,mul_one]
        simp only [filter_mem_eq_inter,univ_inter]
        rw [sum_congr rfl (g := fun _ => h+2) (fun e m => a.shape.size (s m))]
        simp
      _ ≤ ∑ _x : V, (k-1) := by
        rw [sum_comm]
        refine sum_le_sum fun x _ => ?_
        have u : D.filter (x ∈ ·) ⊆ C x := by
          intro e n
          obtain ⟨p,q⟩ := mem_filter.mp n
          exact (mem_filter.mp p).2 x q
        have y := card_le_card u
        have j := (b x).few
        simpa using (show #(D.filter (x ∈ ·)) ≤ k-1 by omega)
      _ = _ := by simp

#print axioms exists_barrier
#print axioms clean
end Bounds1178.Single
