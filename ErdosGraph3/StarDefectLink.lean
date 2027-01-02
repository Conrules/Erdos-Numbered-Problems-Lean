import ErdosGraph3.StarDefectMate

/-!
# Two matchings on a neighbourhood

For a neighbour i of x, let p i be the common neighbour
of x and i, and s i that of x and the mate of i. These
matchings are disjoint.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

abbrev L (G : SimpleGraph V) (x : V) := {a : V // G.Adj x a}

lemma size [Fintype V] [DecidableRel G.Adj] {m : ℕ} (u : Near G m 1) (x : V) :
    Fintype.card (L G x) = m+1 := by
  change Fintype.card (G.neighborSet x) = _
  rw [card_neighborSet_eq_degree,u.red]

variable {V : Type} {G : SimpleGraph V} {x y z w a b : V}

namespace Pairing
variable (h : Pairing G)

lemma sep (x : V) : x ≠ h.t x := (h.gap x).ne

lemma apart (i : G.Adj x z) (j : G.Adj (h.t x) z) : False :=
  (gap_iff.mp (h.gap x)).2 z i j

lemma swap (a : G.Adj x (h.t y)) : G.Adj (h.t x) y := by
  simpa only [h.invol y] using h.move a

include h in
lemma both (a : G.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z :=
  h.common a.ne (fun e => h.loose x (e.symm ▸ a))

lemma cross (a : G.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj (h.t y) z :=
  h.common (fun e => h.loose y (e ▸ a.symm)) (h.invol.injective.ne a.ne)

def p (i : L G x) : L G x :=
  ⟨(h.both i.2).choose,(h.both i.2).choose_spec.1⟩

def s (i : L G x) : L G x :=
  ⟨(h.cross i.2).choose,(h.cross i.2).choose_spec.1⟩

lemma positive (i : L G x) : G.Adj i.val (h.p i).val := (h.both i.2).choose_spec.2
lemma negative (i : L G x) : G.Adj (h.t i.val) (h.s i).val := (h.cross i.2).choose_spec.2

variable {i j k : L G x}

lemma pos_iff : G.Adj i.val j.val ↔ h.p i = j :=
  ⟨fun e => Subtype.ext (h.thin i.2.ne (h.p i).2 (h.positive i) j.2 e),
   fun e => e ▸ h.positive i⟩

lemma neg_iff : G.Adj (h.t i.val) j.val ↔ h.s i = j :=
  ⟨fun e => Subtype.ext (h.thin (fun w : x = h.t i.val => h.loose i.val (w ▸ i.2.symm))
     (h.s i).2 (h.negative i) j.2 e),fun e => e ▸ h.negative i⟩

lemma pp (i : L G x) : h.p (h.p i) = i := h.pos_iff.mp (h.positive i).symm

lemma ss (i : L G x) : h.s (h.s i) = i := h.neg_iff.mp (h.swap (h.negative i).symm)

lemma p_ne (i : L G x) : h.p i ≠ i := fun e => (h.positive i).ne (congrArg Subtype.val e.symm)
lemma s_ne (i : L G x) : h.s i ≠ i := fun e => h.loose i.val
  (by have u := (h.negative i).symm; rw [e] at u; exact u)
lemma ps_ne (i : L G x) : h.p i ≠ h.s i := fun e => h.apart (h.positive i)
  (by rw [e]; exact h.negative i)
end Pairing
#print axioms size
#print axioms Pairing.pp
#print axioms Pairing.ss
#print axioms Pairing.ps_ne
end Bounds552.Defect
