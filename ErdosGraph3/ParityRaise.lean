import ErdosGraph3.ParityCochain

/-!
# Raising the obstruction by one

It suffices to show that a closed cochain in the top degree
becomes a coboundary on the old graph. The correction in the
next lower degree keeps the identity under change of signs.
-/

namespace Bounds1013.Parity
variable {V W : Type} {P : Word V → Prop} {Q : Word W → Prop}
  {n : ℕ} {f : Co (Signed V)}

def amend (f t : Co (Signed V)) : Co (Signed V) :=
  fun l => f l + (t l + t (turn l) + D t l)

theorem D_turn (t : Co (Signed V)) (l : Word V) :
    D (fun s => t (turn s)) l = D t (turn l) := D_map opp t l

theorem Coherent.amend (h : Coherent P f) (t : Co (Signed V)) :
    Coherent P (Parity.amend f t) := by
  intro l hl
  unfold Parity.amend
  rw [D_add,D_add,D_add,D_turn,D_twice,add_zero,h l hl,turn_turn]
  symm
  calc
    _ = (f l + f (turn l) + (D t l + D t (turn l))) +
        ((t l + t (turn l)) + (t l + t (turn l))) := by ac_rfl
    _ = _ := by rw [twice,add_zero]

theorem Height.step (h : Height P n)
    (hco : Coherent P f) (hz : ∀ l, P l → n < l.length → f l = 0)
    (t : Co (Signed V)) (ht : ∀ l, P l → l.length = n → D t l = f l) :
    f [] = 0 := by
  let w : Co (Signed V) := fun l => if l.length+1 = n then t l else 0
  have hf : ∀ l, P l → n ≤ l.length → amend f w l = 0 := by
    intro l hl hn
    have hw : w l = 0 := if_neg (by omega)
    have hu : w (turn l) = 0 := if_neg (by rw [turn_len]; omega)
    rw [amend,hw,hu,zero_add,zero_add]
    rcases hn.eq_or_lt with he|he
    · have hd : D w l = D t l := by
        apply D_congr
        intro r _ hr
        exact if_pos (hr.trans he.symm)
      rw [hd,ht l hl he.symm,twice]
    · have hd : D w l = 0 := by
        apply D_vanish
        intro r _ hr
        exact if_neg (by omega)
      rw [hd,hz l hl he,add_zero]
  simpa [amend] using h _ (hco.amend w) hf

theorem Height.raise (h : Height P n) (u : Signed V → Signed W)
    (hq : ∀ l, Q l → Q (turn l))
    (hu : ∀ l, P l → Q (l.map u))
    (he : ∀ l, turn (l.map u) = (turn l).map u)
    (hnull : ∀ g, (∀ l, Q l → l.length = n+1 → D g l = 0) →
      ∃ t, ∀ l, P l → l.length = n → D t l = g (l.map u)) :
    Height Q (n+1) := by
  intro g hco hz
  obtain ⟨t,ht⟩ := hnull g (by
    intro l hl hn
    rw [hco l hl,hz l hl hn.ge]
    rw [hz _ (hq l hl) (by rw [turn_len, hn]),add_zero])
  have hf : Coherent P (fun l => g (l.map u)) := by
    intro l hl
    rw [D_map,hco _ (hu l hl),he]
  exact h.step hf (fun l hl hn => hz _ (hu l hl) (by simpa using hn)) t ht

#print axioms Height.raise
end Bounds1013.Parity
