import ErdosGraph3.NormPairFree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exact row counts before and after removing loops

Each nonzero sum of first coordinates determines the second
coordinate uniquely. The raw count includes a loop just when
the diagonal satisfies the norm equation.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {K I : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {p q n r : ℕ}

def Full (σ : K →+* K) (a : I → K) : Prop :=
  ∀ i : I, ∀ z : K, z ≠ 0 → ∃ j, N σ z = a i * a j

variable [Fintype K] [Fintype I]

abbrev raw (σ : K →+* K) (a : I → K) (P : K × I) :=
  univ.filter (fun X => Joined σ a P X)

theorem raw_size (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (f : Full σ a) (P : K × I) : #(raw σ a P) = Fintype.card K - 1 := by
  let g (X : K × I) := P.1 + X.1
  have m : (raw σ a P).image g = univ.erase 0 := by
    ext x
    constructor
    · intro b
      obtain ⟨X,i,rfl⟩ := mem_image.mp b
      exact mem_erase.mpr ⟨((mem_filter.mp i).2).nonzero h,mem_univ _⟩
    · intro b
      obtain ⟨j,p⟩ := f P.2 x (mem_erase.mp b).1
      refine mem_image.mpr ⟨(x-P.1,j),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa only [Joined,add_sub_cancel] using p
      · exact add_sub_cancel ..
  have i : Set.InjOn g (raw σ a P) := by
    intro X l Y b e
    have u : Joined σ a P X := (mem_filter.mp l).2
    have v : Joined σ a P Y := (mem_filter.mp b).2
    exact u.swap.equal v.swap h w (add_left_cancel e)
  rw [← card_image_of_injOn i,m,card_erase_of_mem (mem_univ _),card_univ]

def loops (σ : K →+* K) (a : I → K) :=
  univ.filter (fun P => Joined σ a P P)

theorem accounting (h : ∀ k, a k ≠ 0) (w : Function.Injective a) (f : Full σ a) :
    2 * #(graph σ a).edgeFinset + #(loops σ a) =
      Fintype.card (K × I) * (Fintype.card K - 1) := by
  have b (P : K × I) : (graph σ a).neighborFinset P = (raw σ a P).erase P := by
    ext X
    rw [mem_neighborFinset,mem_erase,raw,mem_filter]
    change P ≠ X ∧ Joined σ a P X ↔ _
    simp only [mem_univ,true_and,ne_comm]
  have j (P : K × I) : (graph σ a).degree P +
      (if Joined σ a P P then 1 else 0) = Fintype.card K - 1 := by
    rw [← card_neighborFinset_eq_degree,b,← raw_size h w f P]
    by_cases t : Joined σ a P P
    · rw [if_pos t]
      exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _,t⟩)
    rw [if_neg t,add_zero,erase_eq_of_notMem (fun u => t (mem_filter.mp u).2)]
  rw [← sum_degrees_eq_twice_card_edges,loops,card_filter,← sum_add_distrib]
  exact (sum_congr rfl (fun P _ => j P)).trans (by rw [sum_const,card_univ,smul_eq_mul])

#print axioms raw_size
#print axioms accounting
end Bounds714.Norm
