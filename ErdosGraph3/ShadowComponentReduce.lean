import ErdosGraph3.ShadowComponentSplit

/-!
# Large components reduce the required edge count

If m ≤ k ≤ mt, one representative per component of
size at least t forms a linear system avoiding m edges
on mh+3 points. In particular, for t ≥ ⌈k/3⌉ one can use
the Ruzsa–Szemerédi case.
-/

noncomputable section
namespace Bounds1178.Components
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Single Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r m t : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}

def largePart (H : Finset (Finset V)) (t : ℕ) := H.filter (fun e => t ≤ #(component H e))

lemma weighted (a : Sparse H h k) (p : F ⊆ H) (w : Split H F) (q : #F ≤ k)
    (s : k ≤ ∑ e ∈ F, #(component H e)) : #F*h+3 < #(points F) := by
  by_contra! l
  have v := component_limit a p q l
  rw [w.count] at v
  omega

lemma lift (a : Sparse H h k) (p : E ⊆ largePart H t) (w : Split H E)
    (q : m ≤ k) (s : k ≤ m*t) : Sparse E h m where
  shape := a.shape.mono (p.trans (filter_subset _ _))
  wide := by
    intro F b c
    have i := b.trans p
    have r : m*t ≤ ∑ e ∈ F, #(component H e) := by
      have v := sum_le_sum (s := F) (f := fun _ => t) (g := fun e => #(component H e))
        (fun e j => (mem_filter.mp (i j)).2)
      simpa only [sum_const,smul_eq_mul,c] using v
    rw [← c]
    exact weighted a (i.trans (filter_subset _ _)) (w.mono b) (c.le.trans q) (s.trans r)

theorem large_reduction (a : Sparse H h k) (y : 1 ≤ k)
    (q : m ≤ k) (s : k ≤ m*t) :
    ∃ E ⊆ H, IsLinear E ∧ Sparse E h m ∧ #(largePart H t) ≤ #E*(k-1) := by
  have z : largePart H t ⊆ H := filter_subset _ _
  obtain ⟨E,b,w,c⟩ := representatives z
  have i := b.trans z
  refine ⟨E,i,w.linear i,lift a b w q s,Trim.cover_bound c ?_⟩
  intro e j
  have r := comp_size a y (i j)
  omega

theorem omit_large (a : Sparse H h k) (q : 3 ≤ k) (s : k ≤ 3*t) :
    ∃ E ⊆ H, IsLinear E ∧ Sparse E h 3 ∧ #(largePart H t) ≤ #E*(k-1) :=
  large_reduction a (by omega) q s

#print axioms weighted
#print axioms lift
#print axioms large_reduction
#print axioms omit_large
end Bounds1178.Components
