import ErdosGraph3.ShadowAngleCount

/-!
# Change in the number of ordered triples

Rotating any ordered triangle with one prescribed
position gives both other positions.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def occurs (A : Finset (Finset V × Finset V)) (g e f : Finset V) : ℝ :=
  unitAt (step A g) e f

def triples (A : Finset (Finset V × Finset V)) (S : Finset (Finset V)) :=
  ∑ e ∈ S, ∑ f ∈ S, ∑ g ∈ S, occurs A e f g

lemma occ₁ (A : Finset (Finset V × Finset V)) (e f : Finset V) : occurs A e e f = 0 :=
  if_neg (fun t : step A e e f => t.2.ne rfl)

lemma occ₂ (A : Finset (Finset V × Finset V)) (e f : Finset V) : occurs A e f f = 0 :=
  if_neg (fun t : step A e f f => t.2.rot.ne rfl)

lemma occ₃ (A : Finset (Finset V × Finset V)) (e f : Finset V) : occurs A e f e = 0 :=
  if_neg (fun t : step A e f e => t.2.rot.rot.ne rfl)

lemma rotate (v : Valid H A) (p : e ∈ H) (q : f ∈ H) (t : g ∈ H) :
    occurs A e f g = occurs A f g e := by
  have b : step A e f g ↔ step A f g e :=
    ⟨step_turn v t,fun z => step_turn v q (step_turn v p z)⟩
  simp only [occurs,unitAt,b]

lemma add_triples (v : Valid H A) (s : S ⊆ H) (p : g ∈ H) (n : g ∉ S) :
    triples A (insert g S) = triples A S + 3 * weight (step A g) S S := by
  have i : (∑ e ∈ S, ∑ f ∈ S, occurs A e f g) =
      ∑ e ∈ S, ∑ f ∈ S, occurs A g e f :=
    sum_congr rfl (fun _ a => sum_congr rfl (fun _ b => (rotate v p (s a) (s b)).symm))
  have j : (∑ e ∈ S, ∑ f ∈ S, occurs A e g f) =
      ∑ e ∈ S, ∑ f ∈ S, occurs A g e f := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ a => sum_congr rfl (fun _ b => rotate v (s b) p (s a)))
  have w : weight (step A g) S S = ∑ e ∈ S, ∑ f ∈ S, occurs A g e f :=
    weight_sum _ _ _
  simp only [triples,sum_insert n,sum_add_distrib,occ₁,occ₂,occ₃,sum_const_zero,
    zero_add,i,j,w]
  ring

lemma base_triples (d : e ≠ f) (A : Finset (Finset V × Finset V)) :
    triples A {e,f} = 0 := by
  simp [triples,d,occ₁,occ₂,occ₃]

lemma base_pairs (v : Valid H A) (p : (e,f) ∈ A) :
    Energy.mass (inside A {e,f}) = 2 := by
  have d := (v.legal p).2.2.1
  have b : arc A e f = 1 := if_pos p
  have c : arc A f e = 1 := if_pos (v.rev p)
  norm_num [inside_sum,d,b,c,arc_zero v]

#print axioms base_pairs
#print axioms rotate
#print axioms add_triples
#print axioms base_triples
end Bounds1178.Angles
