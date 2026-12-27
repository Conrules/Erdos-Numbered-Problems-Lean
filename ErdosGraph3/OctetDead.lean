import ErdosGraph3.OctetPool

/-!
# Why an extension test rules out a priority

Starting with four distinguished rows, the remaining four must
have mutually compatible stars. Keeping the current choice in
the candidate list also tests repetitions of a star on two rows.
-/

namespace Bounds811.Octet
open Finset

def dead (r : ℕ) (q : Quad) : ℕ → List Star → Bool
  | 0,_ => false
  | n+1,s => s.all fun u => dead r q n (s.filter (pairOK r q u))

def excluded (r : ℕ) := dead r (seed r) 4 (pool r (seed r))

variable {V : Type*} [Fintype V]

theorem Base.extend (b : Base V) {r : ℕ} (h : Floor b.F r)
    {n : ℕ} {P : List Star} (fail : dead r b.first n P)
    (W : Finset I) (hs : n ≤ #W) (hw : ∀ x ∈ W, b.Other x ∧ b.star x ∈ P) : False := by
  induction n generalizing P W with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #W by omega)
    obtain ⟨xo,xp⟩ := hw x hx
    rw [dead] at fail
    have hp := List.all_eq_true.mp fail _ xp
    refine ih hp (W.erase x) ?_ ?_
    · rw [card_erase_of_mem hx]
      omega
    intro y hy
    obtain ⟨ne,hY⟩ := mem_erase.mp hy
    obtain ⟨yo,yp⟩ := hw y hY
    exact ⟨yo,List.mem_filter.mpr ⟨yp,b.pair_ok h xo yo ne.symm⟩⟩

theorem no_frame (check : ∀ q, Occurs V q → Certified V q)
    (fail : ∀ r, 1 ≤ r ∧ r ≤ 69 → excluded r) (F : Frame V) : False := by
  obtain ⟨r,b,hr,hb,h⟩ := least check F
  have he := fail r hr
  unfold excluded at he
  rw [← hb] at he
  exact b.extend h he b.remaining b.rem fun _ hx =>
    ⟨b.is_other hx,b.mem_pool h (b.is_other hx)⟩

#print axioms Base.extend
#print axioms no_frame
end Bounds811.Octet
