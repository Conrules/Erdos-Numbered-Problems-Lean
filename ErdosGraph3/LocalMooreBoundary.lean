import ErdosGraph3.LocalMoorePath

/-!
# The exact range of a finite comparison for Erdős 667

The four-vertex condition implies the cap 2n−5 exactly up to
order 14. This locates a limitation of one route to comparing
exponents. It leaves the asymptotic comparison open for n ≥ 15.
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

theorem obstruction (i : 15 ≤ n) :
    ∃ G : SimpleGraph (Fin n), Limit G 4 3 ∧ Thin G ∧ Square.NoTri G ∧
      #(edges G univ) = 2*n-4 := by
  obtain ⟨V,I,G,l,s,t,a,_⟩ := extend n i
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq l
  have v : Thin (G.comap e.symm) := by
    intro x y u v b f g j k
    exact e.symm.injective (s (e.symm.injective.ne b) f g j k)
  have w : Square.NoTri (G.comap e.symm) := by
    intro x y z f g j
    exact t f g j
  exact ⟨_,Square.local_cap v w,v,w,(relabel e G).trans a⟩

theorem exact_range (l : 4 ≤ n) :
    (∀ {V : Type} (G : SimpleGraph V), Limit G 4 3 → Limit G n (2*n-5)) ↔ n ≤ 14 := by
  refine ⟨fun h => ?_,fun _ _ _ i => range_cap i l (by assumption)⟩
  by_contra! b
  obtain ⟨G,i,_,_,v⟩ := obstruction b
  have a := h G i univ (by simp)
  omega

theorem minimum_cap_15 :
    (∀ {V : Type} (G : SimpleGraph V), Limit G 4 3 → Limit G 15 r) ↔ 26 ≤ r := by
  refine ⟨fun h => ?_,fun u _ _ i S j => (fifteen i S j).trans u⟩
  have a := h _ Order15.cap univ (by simp)
  rwa [Order15.size] at a
#print axioms obstruction
#print axioms exact_range
#print axioms minimum_cap_15
end Bounds667.Moore
