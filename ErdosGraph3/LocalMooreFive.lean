import ErdosGraph3.LocalMooreCodegree
import ErdosGraph3.LocalMooreCube

/-!
# Sharp range starting at five

Five edges per five vertices force the analogous cap 2n−5 up
to order seven. The extended cube gives a counterexample at
every larger order.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

theorem extend_cube (n : ℕ) (i : 8 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧
      Pair.Cap G 3 ∧ Square.NoTri G ∧ #(edges G univ) = 2*n-4 ∧ ∃ x y z, Toggle G x y z := by
  induction n, i using Nat.le_induction with
  | base =>
    exact ⟨Fin 8,inferInstance,Cube.graph,Fintype.card_fin _,Cube.pair_cap,
      Cube.triangle_free,Cube.size,_,_,_,Cube.turn⟩
  | succ n i ih =>
    obtain ⟨V,I,G,l,u,v,a,x,y,z,f⟩ := ih
    refine ⟨Option V,inferInstance,add G {x,y},?_,f.cap u,f.noTri v,?_,_,_,_,f.next⟩
    · simp [l]
    rw [add_size,a,card_pair f.xy]
    omega

lemma five_range (h : Limit G 5 5) (l : 5 ≤ n) (u : n ≤ 7) :
    Limit G n (2*n-5) := by
  have a : Limit G 6 7 := limit_next h (by decide) (by decide)
  obtain rfl|rfl|rfl : n = 5 ∨ n = 6 ∨ n = 7 := by omega
  · exact h
  · exact a
  exact limit_next a (by decide) (by decide)

theorem cube_obstruction (i : 8 ≤ n) :
    ∃ (V : Type) (G : SimpleGraph V), Limit G 5 5 ∧ ¬ Limit G n (2*n-5) := by
  obtain ⟨V,I,G,l,s,t,a,_⟩ := extend_cube n i
  refine ⟨V,G,Pair.five s t,fun h => ?_⟩
  have b := h univ (by rw [card_univ,l])
  omega

theorem exact_five (l : 5 ≤ n) :
    (∀ {V : Type} (G : SimpleGraph V), Limit G 5 5 → Limit G n (2*n-5)) ↔ n ≤ 7 := by
  refine ⟨fun h => ?_,fun u _ _ i => five_range i l u⟩
  by_contra! b
  obtain ⟨V,G,i,j⟩ := cube_obstruction b
  exact j (h G i)
#print axioms extend_cube
#print axioms five_range
#print axioms cube_obstruction
#print axioms exact_five
end Bounds667.Moore
