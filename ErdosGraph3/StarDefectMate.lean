import ErdosGraph3.StarTiny

/-!
# The involution in a graph of defect one

If the graph of missing pairs is a matching it determines
an involution. In the regular case the involution preserves
adjacency and mates are nonadjacent. This includes the
exceptional small orders in Parsons' square-plus-one bound.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x y z w a b : V}

structure Pairing (G : SimpleGraph V) where
  t : V → V
  thin : Thin G
  invol : Function.Involutive t
  gap : ∀ x, (Bounds552.gap G).Adj x (t x)
  loose : ∀ x, ¬ G.Adj x (t x)
  move : ∀ {x y}, G.Adj x y → G.Adj (t x) (t y)
  common : ∀ {x y}, x ≠ y → t x ≠ y → ∃ z, G.Adj x z ∧ G.Adj y z

section Matching
variable [Fintype V] [DecidableRel G.Adj] {m : ℕ}

lemma unique_mate (h : Near G m 1) (x : V) : ∃! y, (gap G).Adj x y := by
  have c : #((gap G).neighborFinset x) = 1 := by
    rw [card_neighborFinset_eq_degree,h.missing]
  obtain ⟨z,e⟩ := card_eq_one.mp c
  simp_rw [← mem_neighborFinset,e,mem_singleton]
  exact ⟨z,rfl,fun _ w => w⟩

lemma empty_unpaired (h : Near G m 1) (l : 0 < m) (x : V) :
    #(unpaired G x) = 0 := by
  obtain ⟨i,r⟩ := h.parity x
  by_cases k : m = 1
  · have := h.bound x
    omega
  obtain ⟨y,a,b⟩ := h.lighter (by omega) x
  obtain ⟨j,s⟩ := h.parity y
  have t := h.local_bound a b
  omega

lemma pairing (h : Near G m 1) (l : 0 < m) : Nonempty (Pairing G) := by
  choose t e r using fun x => show ∃ y, (gap G).Adj x y ∧ ∀ z,
    (gap G).Adj x z → z = y from unique_mate h x
  refine ⟨t,h.thin,fun x => (r _ _ (e x).symm).symm,e,?_,?_,?_⟩
  · intro x a
    have z := card_pos.mpr ⟨_,mem_unpaired.mpr ⟨a,e x⟩⟩
    rw [empty_unpaired h l] at z
    exact lt_irrefl _ z
  · intro x y a
    obtain ⟨z,i,j⟩ := h.switch a (e y)
    rw [← r x z i]
    exact j.symm
  · intro x y i j
    by_contra! f
    exact j (r x y (gap_iff.mpr ⟨i,f⟩)).symm

end Matching
#print axioms unique_mate
#print axioms empty_unpaired
#print axioms pairing
end Bounds552.Defect
