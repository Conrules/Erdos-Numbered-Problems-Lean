import ErdosGraph3.TriangleBounds
import ErdosGraph3.TriangleInitial

/-!
# A general separation lemma for five colours

The last vertex prevents its colour from appearing on a terminal
interval. We can therefore eliminate that colour by checking
independent sets on an initial interval only.
-/

namespace Bounds1011.Cone
open Check SimpleGraph

variable {n k : ℕ} {G : SimpleGraph (Fin (n+1))} {row : ℕ → ℕ}
  {full : ℕ} {zeros : List ℕ}

def fibre (c : Fin (n+1) → Fin 5) (t : Fin 5) (i : ℕ) : Prop :=
  ∃ v : Fin (n+1), v.val = i ∧ c v = t

theorem safe_of_proper {c : Fin (n+1) → Fin 5}
    (hadj : ∀ i j : Fin (n+1), (row i.val).testBit j.val → G.Adj i j)
    (hc : Proper G c) (u : Fin 5) :
    Safe row 0 (fibre c u) := by
  refine ⟨fun i _ => by simp, ?_⟩
  rintro _ _ ⟨i,rfl,h⟩ ⟨j,rfl,h'⟩
  apply Bool.eq_false_iff.mpr
  intro e
  exact hc (hadj i j e) (h.trans h'.symm)

theorem remaining (hsize : full < 2^n)
    (hf : ∀ v : Fin n, full.testBit v.val = true)
    (hs : (zeros.all fun z => z ≤ full) = true) {z : ℕ} (hz : z ∈ zeros) {i : ℕ}
    (hi : (full ^^^ z).testBit i) : i < n ∧ z.testBit i = false := by
  have hu : z ≤ full := of_decide_eq_true (List.all_eq_true.mp hs _ hz)
  have he : i < n := by
    by_contra! h
    have ha : full < 2^i := hsize.trans_le (Nat.pow_le_pow_right (by decide) h)
    simp [Nat.testBit_xor, Nat.testBit_eq_false_of_lt ha,
      Nat.testBit_eq_false_of_lt (hu.trans_lt ha)] at hi
  rw [Nat.testBit_xor,hf ⟨i,he⟩] at hi
  exact ⟨he,by simpa using hi⟩

theorem obstruction
    (hadj : ∀ i j : Fin (n+1), (row i.val).testBit j.val → G.Adj i j)
    (apex : ∀ v : Fin (n+1), k ≤ v.val → v.val < n → G.Adj (Fin.last n) v)
    (hsize : full < 2^n) (hf : ∀ v : Fin n, full.testBit v.val = true)
    (hs : (zeros.all fun z => z ≤ full) = true)
    (h0 : initial row zeros k 0 0 = true)
    (hrows : Good row full zeros) : Needs G 5 := by
  intro d hd
  let e := Equiv.swap (d (Fin.last n)) 4
  let c := e ∘ d
  have hc : Proper G c := fun _ _ h eq => hd h (e.injective eq)
  have h4 : c (Fin.last n) = 4 := by simp [c,e]
  have ht := safe_of_proper hadj hc
  obtain ⟨z,hz,hp⟩ := initial_sound h0 (ht 4)
  apply hrows z hz
  refine ⟨_,_,_,_,ht 0,ht 1,ht 2,ht 3,?_⟩
  intro i hi
  obtain ⟨hlt,hz'⟩ := remaining hsize hf hs hz hi
  let v : Fin (n+1) := ⟨i,by omega⟩
  have hne : c v ≠ 4 := by
    intro hu
    by_cases h : i < k
    · have := hp i (Or.inr ⟨h,v,rfl,hu⟩)
      simp [hz'] at this
    · exact hc (apex v (Nat.le_of_not_lt h) hlt) (h4.trans hu.symm)
  have h : c v = 0 ∨ c v = 1 ∨ c v = 2 ∨ c v = 3 := by omega
  rcases h with h|h|h|h
  · exact Or.inl ⟨v,rfl,h⟩
  · exact Or.inr (Or.inl ⟨v,rfl,h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v,rfl,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v,rfl,h⟩))

#print axioms obstruction
end Bounds1011.Cone
