import ErdosGraph3.TriangleBase
import ErdosGraph3.TriangleCertificates

/-!
# No proper five-colouring of the 43-vertex witness

Rename the colour at 42 to 4. Vertices 22 to 41 cannot have
this colour. On vertices 0 to 21 we enlarge its support using
`initial_sound`. The remaining vertices below 42 would have to
be covered by the other four colours.
-/

namespace Bounds1011.Base
open Check

def fibre (c : V → Fin 5) (t : Fin 5) (i : ℕ) : Prop :=
  ∃ v : V, v.val = i ∧ c v = t

theorem safe_of_proper {c : V → Fin 5} (hc : Proper G c) (u : Fin 5) :
    Safe row 0 (fibre c u) := by
  refine ⟨fun i _ => by simp, ?_⟩
  rintro _ _ ⟨i,rfl,h⟩ ⟨j,rfl,h'⟩
  apply Bool.eq_false_iff.mpr
  intro e
  exact hc (x := i) (y := j) e (h.trans h'.symm)

theorem remaining {z : ℕ} (hz : z ∈ zeros) {i : ℕ}
    (hi : (full ^^^ z).testBit i) : i < 42 ∧ z.testBit i = false := by
  have hu : z < 2^22 := of_decide_eq_true (List.all_eq_true.mp small_zeros _ hz)
  have he : i < 42 := by
    by_contra! h
    have ha : full < 2^i := lt_of_lt_of_le (by decide : full < 2^42)
      (Nat.pow_le_pow_right (by decide) h)
    have hb := hu.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show 22 ≤ i by omega))
    simp [Nat.testBit_xor, Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb] at hi
  have hf : ∀ v : Fin 42, full.testBit v.val = true := by decide +kernel
  rw [Nat.testBit_xor,hf ⟨i,he⟩] at hi
  exact ⟨he,by simpa using hi⟩

theorem conflict {c : V → Fin 5} (hc : Proper G c) (h4 : c 42 = 4) : False := by
  have hs := safe_of_proper hc
  obtain ⟨z,hz,hp⟩ := initial_sound checked_zeros (hs 4)
  apply all_rows z hz
  refine ⟨_,_,_,_,hs 0,hs 1,hs 2,hs 3,?_⟩
  intro i hi
  obtain ⟨hlt,hf⟩ := remaining hz hi
  let v : V := ⟨i,by omega⟩
  have hne : c v ≠ 4 := by
    intro hu
    by_cases h : i < 22
    · have := hp i (Or.inr ⟨h,v,rfl,hu⟩)
      simp [hf] at this
    · exact hc (apex v ⟨Nat.le_of_not_lt h,hlt⟩) (h4.trans hu.symm)
  have h : c v = 0 ∨ c v = 1 ∨ c v = 2 ∨ c v = 3 := by omega
  rcases h with h|h|h|h
  · exact Or.inl ⟨v,rfl,h⟩
  · exact Or.inr (Or.inl ⟨v,rfl,h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v,rfl,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v,rfl,h⟩))

theorem six : Needs G 5 := by
  intro c hc
  let e := Equiv.swap (c 42) 4
  exact conflict (c := e ∘ c) (fun _ _ h eq => hc h (e.injective eq)) (by simp [e])

#print axioms six
end Bounds1011.Base
