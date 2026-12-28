import ErdosGraph3.CubeDenseFace

/-!
# An averaged identity for each pair of axes

The four products of adjacent edge indicators have the same
expectation. The full-square term is counted at every one of
the four possible roots, with a separate diagonal term.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {V : Type*} [LinearOrder V] {f : Rules V}
  {i j : V} {x : Finset V}

variable [Fintype V]

def present (f : Rules V) (i : V) := (uniform V).E (edge f i)

def adjacent (f : Rules V) (i j : V) :=
  (uniform V).E fun x => edge f i x * edge f j x

def whole (f : Rules V) (i j : V) := prob (both f i j)

def residue (f : Rules V) (i j : V) := (uniform V).E (gap f i j) / 4

theorem residue_nn (f : Rules V) (i j : V) : 0 ≤ residue f i j :=
  div_nonneg ((uniform V).nnE (gap_nn f i j)) (by norm_num)

theorem Tight.zero (t : Tight f) (i j : V) : residue f i j = 0 := by
  have e : gap f i j = fun _ => 0 := funext (t i j)
  simp only [residue,e,(uniform V).const,zero_div]

theorem edge_flip (b : Blind univ f) (i : V) (x : Finset V) :
    edge f i (toggle i x) = edge f i x := by rw [edge,b.toggle (mem_univ _),edge]

theorem adjacent_mean (b : Blind univ f) (i j : V) :
    (uniform V).E (fun x =>
      (edge f i x + edge f i (toggle j x)) * (edge f j x + edge f j (toggle i x))) =
      4*adjacent f i j := by
  have u := mean_toggle i (fun x => edge f i x * edge f j x)
  have v := mean_toggle j (fun x => edge f i x * edge f j x)
  have w := mean_toggle i (fun x => edge f i (toggle j x) * edge f j x)
  simp only [edge_flip b] at u v
  simp only [toggle_comm j i,edge_flip b] at w
  simp only [add_mul,mul_add,(uniform V).add,adjacent]
  linarith only [u,v,w]

theorem face_mean (b : Blind univ f) (i j : V) :
    whole f i j = 3 * adjacent f i j - present f i - present f j + residue f i j := by
  have w := (uniform V).congr (gap_eq f i j)
  rw [(uniform V).sub,(uniform V).add,(uniform V).left,(uniform V).left,
    (uniform V).add,(uniform V).add,(uniform V).add,mean_toggle j (edge f i),
    mean_toggle i (edge f j),(uniform V).left,adjacent_mean b] at w
  unfold whole prob present residue
  linarith only [w]

theorem whole_swap (f : Rules V) (i j : V) : whole f i j = whole f j i := by
  unfold whole prob
  apply (uniform V).congr
  intro x
  rw [both,both,and_comm]

theorem whole_self (b : Blind univ f) (i : V) : whole f i i = present f i := by
  unfold whole prob present
  apply (uniform V).congr
  intro x
  simp only [both,twin_iff,b.toggle (mem_univ _),and_self,edge]

theorem whole_eq (b : Blind univ f) (i j : V) :
    whole f i j = 4 * sqRate f i j + 4 * sqRate f j i +
      if i = j then present f i else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · have t : sqRate f j i = 0 := by simp [sqRate,full,h.not_gt,ind,(uniform V).const]
    rw [if_neg h.ne,t,mul_zero,add_zero,add_zero]
    exact both_rate b h
  · subst j
    simp [whole_self b]
  have t : sqRate f i j = 0 := by simp [sqRate,full,h.not_gt,ind,(uniform V).const]
  rw [whole_swap,if_neg h.ne',t,mul_zero,zero_add,add_zero]
  exact both_rate b h

end Dense

#print axioms Dense.adjacent_mean
#print axioms Dense.face_mean
#print axioms Dense.whole_eq
end Bounds86
