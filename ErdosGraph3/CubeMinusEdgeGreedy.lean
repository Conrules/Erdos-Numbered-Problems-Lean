import ErdosGraph3.CubeMinusEdgeLink

/-!
# A first walk bound without a disjointness requirement

Even if the two neighbourhoods overlap, a nonempty
subgraph of minimum degree seven on both sides contains a
path with six distinct vertices avoiding the two centres.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

lemma greedy (xy : x ≠ y) (s : A ⊆ ns G x) (t : B ⊆ ns G y)
    (l : ∀ u ∈ B, 6 < #(into G u A)) (r : ∀ a ∈ A, 6 < #(into G a B))
    (pos : B.Nonempty) : cutCube ⊑ G := by
  obtain ⟨k,hk⟩ := pos
  obtain ⟨a,pa,fa⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y} : Finset V) ≤ 6 from card_le_two.trans (by decide)).trans_lt (l k hk))
  obtain ⟨_,ha⟩ := mem_into.mp pa
  obtain ⟨u,pu,fu⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y,a} : Finset V) ≤ 6 from card_le_three.trans (by decide)).trans_lt (r a ha))
  obtain ⟨au,hu⟩ := mem_into.mp pu
  obtain ⟨b,pb,fb⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y,a,u} : Finset V) ≤ 6 from card_le_four.trans (by decide)).trans_lt (l u hu))
  obtain ⟨ub,hb⟩ := mem_into.mp pb
  obtain ⟨v,pv,fv⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y,a,u,b} : Finset V) ≤ 6 from card_le_five.trans (by decide)).trans_lt (r b hb))
  obtain ⟨bv,hv⟩ := mem_into.mp pv
  obtain ⟨c,pc,fc⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y,a,u,b,v} : Finset V) ≤ 6 from card_le_six).trans_lt (l v hv))
  obtain ⟨vc,hc⟩ := mem_into.mp pc
  obtain ⟨w,pw,fw⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y,a,u,b,v} : Finset V) ≤ 6 from card_le_six).trans_lt (r c hc))
  obtain ⟨cw,hw⟩ := mem_into.mp pw
  simp only [mem_insert,mem_singleton,not_or] at fa fu fb fv fc fw
  have xa := mem_ns.mp (s ha)
  have xb := mem_ns.mp (s hb)
  have xc := mem_ns.mp (s hc)
  have yu := mem_ns.mp (t hu)
  have yv := mem_ns.mp (t hv)
  have yw := mem_ns.mp (t hw)
  refine copy (x := x) (y := y) (a := a) (b := b) (c := c) (u := u) (v := v) (w := w)
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
    xa xb xc yu yv yw
    au ub.symm bv vc.symm cw <;> grind

lemma peel {u : V} (hu : u ∈ A) (w : #(into G u B) ≤ 6)
    (b : arcs G (A.erase u) B ≤ 6*(#(A.erase u)+#B)) : arcs G A B ≤ 6*(#A+#B) := by
  have t := arcs_erase G B hu
  rw [card_erase_of_mem hu] at b
  have := card_pos.mpr ⟨u,hu⟩
  omega

lemma crude_arcs (no : ¬cutCube ⊑ G) (xy : x ≠ y)
    (s : A ⊆ ns G x) (t : B ⊆ ns G y) : arcs G A B ≤ 6*(#A+#B) := by
  induction sz : #A+#B using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    rw [← sz]
    by_cases l : ∀ u ∈ B, 6 < #(into G u A)
    · by_cases r : ∀ a ∈ A, 6 < #(into G a B)
      · rcases B.eq_empty_or_nonempty with e|pos
        · simp [e,arcs,into]
        exact (no (greedy xy s t l r pos)).elim
      push Not at r
      obtain ⟨a,ha,h⟩ := r
      apply peel ha h
      apply ih _ _ ((erase_subset a A).trans s) t rfl
      rw [card_erase_of_mem ha]
      have := card_pos.mpr ⟨a,ha⟩
      omega
    push Not at l
    obtain ⟨u,hu,h⟩ := l
    rw [arcs_flip,add_comm #A]
    apply peel hu h
    rw [arcs_flip,add_comm]
    apply ih _ _ s ((erase_subset u B).trans t) rfl
    rw [card_erase_of_mem hu]
    have := card_pos.mpr ⟨u,hu⟩
    omega

theorem crude_link (no : ¬cutCube ⊑ G) (xy : x ≠ y) :
    link G x y ≤ 6*(D G x+D G y) := crude_arcs no xy (Subset.refl _) (Subset.refl _)

#print axioms greedy
#print axioms crude_link
end Bounds766.EdgeCube
