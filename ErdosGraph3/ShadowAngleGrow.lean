import ErdosGraph3.ShadowAngleOccurrences

/-!
# A closed set with a triangle deficit

Start at any surviving angle whose second edge lies
outside the core of the first. Keeping the inequality
T+6(m−1) ≤ 3P for m edges, P internal angles and
T ordered triangles, maximize m. The result is closed.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def Credit (A : Finset (Finset V × Finset V)) (S : Finset (Finset V)) :=
  triples A S + 6*((#S:ℝ)-1) ≤ 3*Energy.mass (inside A S)

lemma initial (v : Valid H A) (p : (e,f) ∈ A) : Credit A {e,f} := by
  have d := (v.legal p).2.2.1
  rw [Credit,base_pairs v p,base_triples d,card_pair d]
  norm_num

lemma progress (a : Sparse H h k) (l : Linear H h) (v : Valid H A)
    (c : Core H h k e B) (w : Fit H B S h k e) (r : Credit A S)
    (p : (f,j) ∈ inside A S) (m : g ∈ H) (n : g ∉ S) (t : Tri f j g) :
    Fit H B (insert g S) h k e ∧ Credit A (insert g S) := by
  obtain ⟨b,i,z⟩ := mem_inside.mp p
  obtain ⟨x,y,x1,y1,x2,y2,d⟩ := t.witness i z
  obtain ⟨u,s⟩ := w.add c a l m n x1 y1 x2 y2 d
  have o : 1 ≤ #(prior A g S) := card_pos.mpr ⟨j,mem_prior.mpr ⟨z,v.rev (v.rot b m t)⟩⟩
  have h1 := step_bound a.shape l v w.sub m n s d o u.loose
  refine ⟨u,?_⟩
  rw [Credit,add_triples v w.sub m n,add_pairs v n,card_insert_of_notMem n,
    Nat.cast_add,Nat.cast_one]
  unfold Credit at r
  linarith only [r,h1]

theorem find_closed (a : Sparse H h k) (l : Linear H h) (v : Valid H A)
    (c : Core H h k e B) (p : (e,f) ∈ A) (m : f ∉ B) :
    ∃ S, S ⊆ H ∧ (e,f) ∈ inside A S ∧ #S < k ∧ Closed H A S ∧ Credit A S := by
  let Z := H.powerset.filter (fun S => Fit H B S h k e ∧ f ∈ S ∧ Credit A S)
  obtain ⟨x,t⟩ := v.fork p
  have u := start c a l t m
  have b : ({e,f} : Finset (Finset V)) ∈ Z :=
    mem_filter.mpr ⟨mem_powerset.mpr u.sub,u,by simp,initial v p⟩
  obtain ⟨S,r,o⟩ := exists_max_image Z card ⟨_,b⟩
  obtain ⟨_,s,y,q⟩ := mem_filter.mp r
  refine ⟨S,s.sub,mem_inside.mpr ⟨p,s.hit,y⟩,s.small,?_,q⟩
  intro i j g h1 h2 t1
  by_contra n
  obtain ⟨d,z⟩ := progress a l v c s q h1 h2 n t1
  have h3 : insert g S ∈ Z :=
    mem_filter.mpr ⟨mem_powerset.mpr d.sub,d,mem_insert_of_mem y,z⟩
  have h4 := o _ h3
  rw [card_insert_of_notMem n] at h4
  omega

#print axioms initial
#print axioms progress
#print axioms find_closed
end Bounds1178.Angles
