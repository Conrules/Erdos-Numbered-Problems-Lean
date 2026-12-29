import ErdosGraph3.WengerGraph

/-!
# The field-size parameters and isolated-vertex padding

For each row and each first column coordinate there is one
edge. Thus 2q³ vertices support q⁴ edges. Adding isolated
vertices preserves the two path conditions.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {F : Type*} [Field F]

def line (x : Point F) (a : F) : Point F := (a,x.1*a-x.2.1,x.1^2*a-x.2.2)

def pair (z : Point F × F) : Sym2 (Vertices F) := s(Sum.inl z.1,Sum.inr (line z.1 z.2))

lemma line_spec (x : Point F) (a : F) : Inc x (line x a) := by
  simp [line,Inc]

lemma pair_inj : Function.Injective (pair (F := F)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  simp [pair,line] at e
  exact Prod.ext e.1 e.2.1

lemma all_edges : (plane F).edgeSet = Set.range pair := by
  ext e
  refine Sym2.ind ?_ e
  rintro (x|x) (y|y)
  · simp [plane,cross,pair]
  · constructor
    · intro r
      exact ⟨(x,y.1),congrArg (fun z => s(Sum.inl x,Sum.inr z))
        (col_coord (line_spec x y.1) r rfl)⟩
    rintro ⟨⟨u,j⟩,h⟩
    simp [pair] at h
    obtain ⟨rfl,rfl⟩ := h
    exact line_spec u j
  · constructor
    · intro r
      refine ⟨(y,x.1),?_⟩
      change s(Sum.inl y,Sum.inr (line y x.1)) = _
      rw [col_coord (line_spec y x.1) (show Inc y x from r) rfl,Sym2.eq_swap]
    rintro ⟨⟨u,j⟩,h⟩
    simp [pair] at h
    obtain ⟨rfl,rfl⟩ := h
    exact line_spec u j
  simp [plane,cross,pair]

theorem plane_size [Fintype F] :
    (plane F).edgeSet.ncard = (Fintype.card F)^4 := by
  rw [all_edges,Set.ncard_range_of_injective pair_inj,Nat.card_eq_fintype_card]
  simp only [Point,Fintype.card_prod]
  ring

theorem prime_host {p n : ℕ} (hp : p.Prime) (h : 2*p^3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ Clear G ∧ G.edgeSet.ncard = p^4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Vertices (ZMod p)) ≤ Fintype.card (Fin n) by
      simp only [Vertices,Point,Fintype.card_sum,Fintype.card_prod,ZMod.card,Fintype.card_fin]
      exact le_trans (le_of_eq (by ring : p*(p*p)+p*(p*p) = 2*p^3)) h)
  exact ⟨_,Colorable.map i two_colours,clear_plane.push i,by
    rw [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective,plane_size,ZMod.card]⟩

#print axioms all_edges
#print axioms plane_size
#print axioms prime_host
end Bounds766.Wenger
