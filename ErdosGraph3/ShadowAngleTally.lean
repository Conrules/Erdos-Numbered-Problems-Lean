import ErdosGraph3.ShadowAngleGrow

/-!
# Counting a triangle at each of its six angles

For each directed angle count its completing edges.
Inside a closed set this agrees with the ordered triple
count. A single angle has at most k−3 completions.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def completions (H : Finset (Finset V)) (e f : Finset V) := H.filter (Tri e f)

def tally (H : Finset (Finset V)) (A : Finset (Finset V × Finset V)) :=
  ∑ p ∈ A, Energy.mass (completions H p.1 p.2)

lemma completed (p : (e,f) ∈ inside A S) :
    ∑ g ∈ S, occurs A e f g = Energy.mass (completions S e f) := by
  simp [occurs,unitAt,step,(mem_inside.mp p).1,Energy.mass,completions]

lemma inside_tally (S : Finset (Finset V)) (A : Finset (Finset V × Finset V)) :
    tally S (inside A S) = triples A S := by
  rw [tally,product_sum A S (fun e f => Energy.mass (completions S e f)),triples]
  refine sum_congr rfl fun e p => sum_congr rfl fun f q => ?_
  by_cases m : (e,f) ∈ A
  · rw [if_pos m,completed (mem_inside.mpr ⟨m,p,q⟩)]
  · simp [m,occurs,unitAt,step]

lemma tally_split (c : Closed H A S) (s : S ⊆ H) :
    tally H (A \ inside A S) + triples A S = tally H A := by
  have u : tally H (inside A S) = tally S (inside A S) := by
    refine sum_congr rfl ?_
    rintro ⟨e,f⟩ i
    have y : completions H e f = completions S e f := by
      ext g
      simp only [completions,mem_filter]
      exact ⟨fun ⟨t,b⟩ => ⟨c i t b,b⟩,fun ⟨t,b⟩ => ⟨s t,b⟩⟩
    exact congrArg Energy.mass y
  rw [← inside_tally,← u]
  exact sum_sdiff (sub_angles A S)

lemma completions_limit (a : Sparse H h (κ+3)) (v : Valid H A) (m : (e,f) ∈ A) :
    #(completions H e f) ≤ κ := by
  by_contra! t
  obtain ⟨F,b,r⟩ := exists_subset_card_eq t
  obtain ⟨i,s⟩ := v.fork m
  have y (g : Finset V) (w : g ∈ F) : g ∈ H ∧ Tri e f g := mem_filter.mp (b w)
  have p : insert e (insert f F) ⊆ H :=
    insert_subset s.left (insert_subset s.right fun _ z => (y _ z).1)
  have d : e ∉ F := fun h => (y e h).2.rot.rot.ne rfl
  have l : f ∉ F := fun h => (y f h).2.rot.ne rfl
  have w : #(insert e (insert f F)) = κ+3 := by
    rw [card_insert_of_notMem (by simp [s.ne,d]), card_insert_of_notMem l,r]
  have z := a.wide p w
  have u : #(e ∪ f ∪ F.biUnion id) ≤ #(e ∪ f) + #F*h := by
    apply extend_many
    intro g j
    obtain ⟨i1,q⟩ := y g j
    obtain ⟨x,o,o'⟩ := q.thd
    obtain ⟨y,t,t'⟩ := q.snd
    exact grows a.shape i1 o t' (mem_union_left _ o') (mem_union_right _ t)
      (fun u => q.sep o' (u.symm ▸ t) o)
  rw [r] at u
  rw [biUnion_insert,biUnion_insert,id_eq,id_eq,← union_assoc] at z
  linarith only [z,u,s.size a.shape]

#print axioms inside_tally
#print axioms tally_split
#print axioms completions_limit
end Bounds1178.Angles
