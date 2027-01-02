import ErdosGraph3.StarDefectAlternating

/-!
# Opposites in a six-vertex link

When only six neighbours are available, their two matchings
trace out a six-cycle. Opposite vertices are unique and the
operation (i,j) ↦ (p j,s i) creates a second opposite pair.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x y z w a b : V}

namespace Pairing
variable (h : Pairing G)

variable {i j k l : L G x}

def around (i : L G x) : Finset (L G x) :=
  {h.s (h.p i), h.p (h.s i), h.p i, h.s i, i}

lemma avoid (o : h.Opp i j) : j ∉ h.around i := by
  simp [around,o.sp.symm,o.ps.symm,o.pos.symm,o.neg.symm,o.ne.symm]

lemma six (o : h.Opp i j) :
    #(insert j (h.around i)) = 6 := by
  rw [card_insert_of_notMem (h.avoid o),around,h.five]

include h in
lemma minimum [Fintype (L G x)] (i : L G x) : 6 ≤ Fintype.card (L G x) :=
  (h.six (h.far i)).symm.trans_le (card_le_univ _)

lemma other (o : h.Opp i j) : h.Opp j i := by
  constructor
  · exact o.ne.symm
  · intro e
    exact o.pos ((congrArg h.p e.symm).trans (h.pp _))
  · intro e
    exact o.neg ((congrArg h.s e.symm).trans (h.ss _))
  · intro e
    apply o.ps
    rw [← e,h.ss,h.pp]
  · intro e
    apply o.sp
    rw [← e,h.pp,h.ss]

lemma opposite [Fintype (L G x)] (sz : Fintype.card (L G x) = 6)
    (o : h.Opp i j) (r : h.Opp i k) : j = k := by
  have e := eq_univ_of_card _ (h.six o |>.trans sz.symm)
  have f : k ∈ insert j (h.around i) := e.symm ▸ mem_univ k
  exact ((mem_insert.mp f).resolve_right (h.avoid r)).symm

lemma rotate [Fintype (L G x)] (sz : Fintype.card (L G x) = 6)
    (o : h.Opp i j) : h.Opp (h.p j) (h.s i) := by
  have e := h.opposite sz (h.far j) (h.other o)
  constructor
  · intro u
    exact o.ps ((congrArg h.p u.symm).trans (h.pp _))
  · rw [h.pp]
    exact o.neg.symm
  · exact h.si.ne (h.other o).pos
  · rw [h.pp]
    exact h.si.ne o.ne.symm
  · rw [e]
    exact (h.s_ne _).symm
end Pairing
#print axioms Pairing.minimum
#print axioms Pairing.opposite
#print axioms Pairing.rotate
end Bounds552.Defect
