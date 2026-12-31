import ErdosGraph3.ConfigCenters

/-!
# A matching lower bound from stars

A set of s edges needs more than a centers whenever
da+b < s. Together with the private vertices this
gives more than hs+a vertices.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

lemma ground_member {x : V} (m : x ∈ ground H) : ∃ e ∈ H, x ∈ e := mem_biUnion.mp m

variable (u' : Place m h t n) (C : Fin m → Fin t)

lemma petal_union (S : Finset (Fin m)) :
    ground (S.image (petal u' C)) = ((S ×ˢ univ).disjSum (S.image C)).map u' := by
  ext x
  constructor
  · intro p
    obtain ⟨e,i,b⟩ := ground_member p
    obtain ⟨j,w,rfl⟩ := mem_image.mp i
    obtain ⟨z,z1,rfl⟩ := mem_map.mp b
    apply mem_map_of_mem
    cases z with
    | inl y =>
      have r := (mem_product.mp (inl_mem_disjSum.mp z1)).1
      exact inl_mem_disjSum.mpr (mem_product.mpr ⟨mem_singleton.mp r ▸ w,mem_univ _⟩)
    | inr y =>
      exact inr_mem_disjSum.mpr (mem_image.mpr
        ⟨j,w,(mem_singleton.mp (inr_mem_disjSum.mp z1)).symm⟩)
  · intro p
    obtain ⟨z,m,rfl⟩ := mem_map.mp p
    cases z with
    | inl y =>
      have i := (mem_product.mp (inl_mem_disjSum.mp m)).1
      exact member (mem_image_of_mem _ i) (by simp [petal])
    | inr y =>
      obtain ⟨i,j,rfl⟩ := mem_image.mp (inr_mem_disjSum.mp m)
      exact member (mem_image_of_mem _ j) (by simp [petal])

lemma union_size (S : Finset (Fin m)) :
    #(ground (S.image (petal u' C))) = h * #S + #(S.image C) := by
  simp [petal_union,mul_comm]

lemma build (w : 0 < h) (i : h*m+t ≤ n) (p : 0 < t) (q : m ≤ d*t+b)
    (j : d*a+b < s) : m ≤ ex n (h+1) (h*s+a) s := by
  obtain ⟨U⟩ := place i
  obtain ⟨c,y⟩ := centers p q
  let H := univ.image (petal U c)
  have z : #H = m := by rw [card_image_of_injective _ (distinct_petals U c w)]; simp
  have r : Uniform H (h+1) := by
    intro e t1
    obtain ⟨l,_,rfl⟩ := mem_image.mp t1
    exact petal_size U c l
  refine z.ge.trans (le_ex r ?_)
  intro F v f
  obtain ⟨S,_,rfl⟩ := subset_image_iff.mp v
  rw [card_image_of_injective _ (distinct_petals U c w)] at f
  rw [union_size,f]
  have e : a < #(S.image c) := by
    by_contra! m1
    have := Nat.mul_le_mul_left d m1
    have := y S
    omega
  omega

#print axioms petal_union
#print axioms union_size
#print axioms build
end Bounds1157
