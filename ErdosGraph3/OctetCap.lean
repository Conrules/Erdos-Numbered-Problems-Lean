import ErdosGraph3.OctetMasks

/-!
# Bounds on entries falling in a set of colours

Work on a common column set U. Each colour has at most d entries
in a row, and at most m entries are missing in total compared
with a full row of length 8d.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {d m : ℕ} {a b : V → I} {U : Finset V}

def cap (a : V → I) (U : Finset V) (d : ℕ) := ∀ t, #{z ∈ U | a z = t} ≤ d

def sectionOf (a : V → I) (U : Finset V) (S : Finset I) :=
  U.filter fun z => a z ∈ S

def ties (a b : V → I) (U : Finset V) := U.filter fun z => a z = b z

theorem cap.upper (h : cap a U d) (S : Finset I) :
    #(sectionOf a U S) ≤ #S*d := by
  have hs := sum_le_sum (s := S) (fun t _ => h t)
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul] at hs
  exact hs

theorem cap.lower (h : cap a U d) (hm : 8*d ≤ #U+m) (S : Finset I) :
    #S*d ≤ #(sectionOf a U S)+m := by
  have hs := h.upper Sᶜ
  have eq : #(sectionOf a U S) + #(sectionOf a U Sᶜ) = #U := by
    unfold sectionOf
    simp only [mem_compl]
    exact card_filter_add_card_filter_not _
  have hh := congrArg (· * d) (card_add_card_compl S)
  rw [Fintype.card_fin,add_mul] at hh
  omega

theorem cap.one (h : cap a U d) (hm : 8*d ≤ #U+m) (s : I) :
    d ≤ #{z ∈ U | a z = s}+m := by
  simpa [sectionOf] using h.lower hm {s}

theorem ties_swap (a b : V → I) (U : Finset V) :
    ties b a U = ties a b U := by
  ext x
  simp [ties,eq_comm]

#print axioms cap.upper
#print axioms cap.lower
#print axioms cap.one
end Bounds811.Octet
