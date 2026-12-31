import ErdosGraph3.ShadowAngleStep

/-!
# Change in the number of angles

Each eligible neighbour adds two ordered pairs with
the new edge. The sum is always over internal pairs.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def arc (A : Finset (Finset V × Finset V)) (e f : Finset V) : ℝ :=
  if (e,f) ∈ A then 1 else 0

lemma arc_swap (v : Valid H A) (e f : Finset V) : arc A e f = arc A f e := by
  have w : (e,f) ∈ A ↔ (f,e) ∈ A := ⟨fun t => v.rev t,fun t => v.rev t⟩
  simp only [arc,w]

lemma arc_zero (v : Valid H A) (e : Finset V) : arc A e e = 0 :=
  if_neg (fun p => (v.legal p).2.2.1 rfl)

lemma arc_sum (A : Finset (Finset V × Finset V)) (g : Finset V)
    (S : Finset (Finset V)) : ∑ e ∈ S, arc A g e = Energy.mass (prior A g S) := by
  simp [arc,Energy.mass,prior]

lemma product_sum (A : Finset (Finset V × Finset V)) (S : Finset (Finset V))
    (u : Finset V → Finset V → ℝ) :
    ∑ p ∈ inside A S, u p.1 p.2 =
    ∑ e ∈ S, ∑ f ∈ S, if (e,f) ∈ A then u e f else 0 := by
  have b : inside A S = (S ×ˢ S).filter (· ∈ A) := by
    ext ⟨e,f⟩
    simp only [mem_inside,mem_filter,mem_product]
    tauto
  rw [b,sum_filter,sum_product]

lemma inside_sum (A : Finset (Finset V × Finset V)) (S : Finset (Finset V)) :
    Energy.mass (inside A S) = ∑ e ∈ S, ∑ f ∈ S, arc A e f := by
  simpa only [Energy.mass,sum_const,nsmul_eq_mul,mul_one,arc] using
    product_sum A S (fun _ _ => 1)

lemma add_pairs (v : Valid H A) (n : g ∉ S) :
    Energy.mass (inside A (insert g S)) =
    Energy.mass (inside A S) + 2*Energy.mass (prior A g S) := by
  rw [inside_sum,inside_sum,sum_insert n]
  have y : (∑ e ∈ S, arc A e g) = ∑ e ∈ S, arc A g e :=
    sum_congr rfl (fun _ _ => arc_swap v _ _)
  simp only [sum_insert n,arc_zero v,sum_add_distrib,y]
  rw [← arc_sum]
  ring

#print axioms product_sum
#print axioms inside_sum
#print axioms add_pairs
end Bounds1178.Angles
