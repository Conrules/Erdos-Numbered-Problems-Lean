import ErdosGraph3.StarDefectLink

/-!
# Six distinct neighbours from the two matchings

A four-cycle alternating between the two matchings would
lift to a four-cycle in the original graph. Thus starting at
any vertex in a link, five more vertices are forced.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x y z w a b : V}

namespace Pairing
variable (h : Pairing G)

variable {i j k l : L G x}

lemma disjoint (i j : L G x) : i.val ≠ h.t j.val := by
  intro e
  exact h.apart (x := x) i.2 (by rw [e]; exact h.move j.2)

lemma pi : Function.Injective (h.p (x := x)) := Function.Involutive.injective h.pp
lemma si : Function.Injective (h.s (x := x)) := Function.Involutive.injective h.ss

lemma sp_ne (i : L G x) : h.s (h.p i) ≠ i :=
  fun e => h.ps_ne i ((h.ss _).symm.trans (congrArg h.s e))

lemma ps_far (i : L G x) : h.p (h.s i) ≠ i :=
  fun e => h.ps_ne i ((congrArg h.p e.symm).trans (h.pp _))

lemma no_square (i : L G x) : h.s (h.p i) ≠ h.p (h.s i) := by
  intro e
  have a := h.swap (h.negative (h.p i)).symm
  rw [e] at a
  exact h.disjoint (h.p i) (h.s i) (h.thin (h.disjoint i (h.p (h.s i)))
    (h.positive i) a (h.swap (h.negative i).symm).symm
    (h.move (h.positive (h.s i))).symm)

structure Opp (i j : L G x) : Prop where
  ne : i ≠ j
  pos : h.p i ≠ j
  neg : h.s i ≠ j
  sp : h.s (h.p i) ≠ j
  ps : h.p (h.s i) ≠ j

lemma far (i : L G x) : h.Opp i (h.p (h.s (h.p i))) := by
  constructor
  · intro e
    exact h.s_ne (h.p i) ((h.pp _).symm.trans (congrArg h.p e.symm))
  · exact h.pi.ne (h.sp_ne i).symm
  · intro e
    exact h.no_square i ((h.pp _).symm.trans (congrArg h.p e.symm))
  · exact (h.p_ne _).symm
  · exact h.pi.ne (h.si.ne (h.p_ne _).symm)

lemma five (i : L G x) :
    #({h.s (h.p i), h.p (h.s i), h.p i, h.s i, i} : Finset (L G x)) = 5 := by
  have a := h.si.ne (h.p_ne i)
  have b := h.pi.ne (h.s_ne i)
  simp [card_insert_of_notMem,h.no_square i,h.s_ne,h.p_ne,h.ps_ne i,
    a,b,h.ps_far i,h.sp_ne i]
end Pairing
#print axioms Pairing.no_square
#print axioms Pairing.far
#print axioms Pairing.five
end Bounds552.Defect
