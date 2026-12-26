import ErdosGraph3.TriangleOrder

/-!
# Separating the colour of the apex

For the special colour it suffices to find a superset of its
support among the first n vertices. Enlarging it can only shrink
the set that must be covered by the four ordinary colours.
-/

namespace Bounds1011.Check

def initial (g : ℕ → ℕ) (zs : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ b => zs.any fun z => b &&& z == b)
    (fun i next a b => next a b &&
      (a.testBit i || next (a ||| g i) (b ||| (1 <<< i))))

theorem initial_sound {g : ℕ → ℕ} {zs : List ℕ} {a b n : ℕ} {P : ℕ → Prop}
    (h : initial g zs n a b = true) (hP : Safe g a P) :
    ∃ z ∈ zs, ∀ i, b.testBit i ∨ (i < n ∧ P i) → z.testBit i = true := by
  induction n generalizing a b with
  | zero =>
    change (zs.any fun z => b &&& z == b) = true at h
    obtain ⟨z,hz,he⟩ := List.any_eq_true.mp h
    have ht : b &&& z = b := beq_iff_eq.mp he
    refine ⟨z,hz,fun i hi => ?_⟩
    have hb : b.testBit i = true := by simpa using hi
    have hh := congrArg (fun u : ℕ => u.testBit i) ht
    simpa [Nat.testBit_and, hb] using hh
  | succ n ih =>
    change (initial g zs n a b && (a.testBit n ||
      initial g zs n (a ||| g n) (b ||| (1 <<< n)))) = true at h
    rw [Bool.and_eq_true] at h
    by_cases hj : P n
    · have hu : Safe g (a ||| g n) P := by
        refine ⟨?_,hP.2⟩
        intro i hi
        simp [Nat.testBit_or,hP.1 _ hi,hP.2 _ _ hj hi]
      have hs := h.2
      rw [hP.1 _ hj,Bool.false_or] at hs
      obtain ⟨z,hz,ht⟩ := ih hs hu
      refine ⟨z,hz,fun i hi => ht i ?_⟩
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases hi with hi|⟨hi,hc⟩
      · exact Or.inl (Or.inl hi)
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|eq
      · exact Or.inr ⟨lt,hc⟩
      · subst i
        exact Or.inl (Or.inr (by simp [Nat.testBit_shiftLeft]))
    · obtain ⟨z,hz,ht⟩ := ih h.1 hP
      refine ⟨z,hz,fun i hi => ht i ?_⟩
      rcases hi with hi|⟨hi,hc⟩
      · exact Or.inl hi
      refine Or.inr ⟨?_,hc⟩
      have hne : i ≠ n := fun he => hj (he ▸ hc)
      omega

def Good (g : ℕ → ℕ) (m : ℕ) (zs : List ℕ) : Prop :=
  ∀ z ∈ zs, ¬ Four g (m ^^^ z) 0 0 0 0

theorem Good.append {g : ℕ → ℕ} {m : ℕ} {s t : List ℕ}
    (a : Good g m s) (b : Good g m t) : Good g m (s ++ t) := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact a z h
  · exact b z h

theorem check_list {g : ℕ → ℕ} {m : ℕ} {items : List (ℕ × ℕ)}
    (h : (items.all fun p => rejects g (m ^^^ p.1) p.2) = true) :
    Good g m (items.map Prod.fst) := by
  intro z hz
  obtain ⟨⟨x,c⟩,hc,rfl⟩ := List.mem_map.mp hz
  exact rejects_sound (t := c) (List.all_eq_true.mp h _ hc)

#print axioms initial_sound
end Bounds1011.Check
