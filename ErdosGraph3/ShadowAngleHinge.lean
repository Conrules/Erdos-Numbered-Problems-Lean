import ErdosGraph3.ShadowAngleClosed

/-!
# Two groups through different points on one edge

For each intersecting pair across the two groups the
common point lies off the fixed edge. Linearity lets
us recover both members of the pair from this point.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def common (p : Finset V × Finset V) (z : V) :=
  if t : Meet p.1 p.2 then t.choose else z

lemma common_spec (p : Finset V × Finset V) (m : Meet p.1 p.2) (z : V) :
    common p z ∈ p.1 ∧ common p z ∈ p.2 := by
  rw [common,dif_pos m]
  exact m.choose_spec

def Hinge (g : Finset V) (x : V) (L : Finset (Finset V)) :=
  ∀ ⦃e⦄, e ∈ L → e ∩ g = {x}

lemma Hinge.at_point (p : Hinge g x L) (m : e ∈ L) : x ∈ e :=
  (mem_inter.mp (show x ∈ e ∩ g by rw [p m]; simp)).1

lemma Hinge.unique (p : Hinge g x L) (i : L ⊆ H) (a : Shape H h) (l : Linear H h)
    (u : e ∈ L) (v : f ∈ L) (t : z ∈ e) (w : z ∈ f) (s : z ∉ g) : e = f := by
  have r : x ∈ e ∩ g := by rw [p u]; simp
  have d : x ≠ z := fun m => s (m ▸ (mem_inter.mp r).2)
  exact l.unique a (i u) (i v) (p.at_point u) t (p.at_point v) w d

lemma Hinge.outside (p : Hinge g x L) (q : Hinge g y M) (d : x ≠ y)
    (u : e ∈ L) (v : f ∈ M) (t : z ∈ e) (w : z ∈ f) : z ∉ g := by
  intro m
  have r := mem_inter.mpr ⟨t,m⟩
  have s := mem_inter.mpr ⟨w,m⟩
  rw [p u,mem_singleton] at r
  rw [q v,mem_singleton] at s
  exact d (r.symm.trans s)

lemma cross_count (p : Hinge g x L) (q : Hinge g y M) (d : x ≠ y)
    (i : L ⊆ H) (j : M ⊆ H) (a : Shape H h) (l : Linear H h) :
    #(cells Meet L M) ≤ #((points L ∩ points M) \ g) := by
  have s (r : Finset V × Finset V) (m : r ∈ cells Meet L M) :
      r.1 ∈ L ∧ r.2 ∈ M ∧ common r x ∈ r.1 ∧ common r x ∈ r.2 ∧ common r x ∉ g := by
    obtain ⟨u,v,t⟩ := mem_cells.mp m
    obtain ⟨b,c⟩ := common_spec r t x
    exact ⟨u,v,b,c,p.outside q d u v b c⟩
  refine card_le_card_of_injOn (fun r => common r x) ?_ ?_
  · intro r m
    obtain ⟨u,v,b,c,t⟩ := s r m
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨Trim.in_union u b,Trim.in_union v c⟩,t⟩
  · intro r m r' m' w
    obtain ⟨u,v,b,c,t⟩ := s r m
    obtain ⟨u',v',b',c',_⟩ := s r' m'
    change common r x = common r' x at w
    rw [← w] at b' c'
    exact Prod.ext (p.unique i a l u u' b b' t) (q.unique j a l v v' c c' t)

#print axioms Hinge.unique
#print axioms Hinge.outside
#print axioms cross_count
end Bounds1178.Angles
