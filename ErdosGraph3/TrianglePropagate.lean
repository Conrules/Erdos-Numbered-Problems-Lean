import ErdosGraph3.TriangleReduce77

/-!
# Two implications from a five-colouring

If an exceptional vertex sees all four ordinary colours in the
reduced colouring, it must originally have had colour 5. Its
neighbours have not been recoloured. These neighbours forbid their
colours on adjacent shadows. A shadow next to both final vertices
cannot lose all four ordinary choices in this way.

This uses an implication towards a smaller search. We never need
to enumerate the six-colour assignments on 77 vertices.
-/

namespace Bounds1013.Example
open Check

variable {c : Paint} {a b d e z : ℕ}

theorem gate_ne (h : Normal c) (s : Fin 5) (j : Fin 20) (k : Fin 6)
    (hz : trace row z (fibre c k)) (hi : z.testBit (40 + (20*s.val + j.val))) :
    c (old s.val) ≠ k := by
  obtain ⟨i,⟨_,hu,he⟩,hw⟩ := hz _ hi
  obtain ⟨ho,hc⟩ := gate s j i hu hw
  unfold reduced at he
  split at he
  · exact fun ht => h.valid hc (ht.trans he.symm)
  · exact fun ht => h.valid ho (ht.trans he.symm)

theorem forced (h : Normal c) (s : Fin 5) (j : Fin 20)
    (ha : trace row a (fibre c 0)) (hb : trace row b (fibre c 1))
    (hd : trace row d (fibre c 2)) (he : trace row e (fibre c 3))
    (hi : (a &&& b &&& d &&& e).testBit (40 + (20*s.val + j.val))) :
    c (old s.val) = 5 := by
  simp only [Nat.testBit_and, Bool.and_eq_true] at hi
  have h0 := gate_ne h s j 0 ha hi.1.1.1
  have h1 := gate_ne h s j 1 hb hi.1.1.2
  have h2 := gate_ne h s j 2 hd hi.1.2
  have h3 := gate_ne h s j 3 he hi.2
  have h4 := h.miss s
  omega

theorem across_bit {w : ℕ} (j : Fin 20) (h : (across w z).testBit j.val) :
    ∃ s : Fin 5, w.testBit (40 + (20*s.val + j.val)) ∧
      z.testBit (140 + (20*s.val + j.val)) := by
  let u := (w >>> 40) &&& (z >>> 140)
  have hx : ∃ s : Fin 5, u.testBit (20*s.val + j.val) := by
    change (foldFive u).testBit j.val = true at h
    simp only [foldFive,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with (((h|h)|h)|h)|h
    · exact ⟨0,by simpa⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  obtain ⟨s,hs⟩ := hx
  refine ⟨s,?_⟩
  simpa only [u,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] using hs

theorem forbidden (h : Normal c) (j : Fin 20) (k : Fin 6)
    (ha : trace row a (fibre c 0)) (hb : trace row b (fibre c 1))
    (hd : trace row d (fibre c 2)) (he : trace row e (fibre c 3))
    (hz : trace row z (fibre c k))
    (hi : (across (a &&& b &&& d &&& e) z).testBit j.val) :
    c 75 = 4 ∧ c (copy (5+j.val)) ≠ k := by
  obtain ⟨s,hs,hz'⟩ := across_bit j hi
  have hw := forced h s j ha hb hd he hs
  obtain ⟨i,⟨_,hu,eq⟩,hh⟩ := hz _ hz'
  obtain ⟨hl,hr⟩ := relay s j i hu hh
  have hne : c (old i) ≠ 5 := fun hi => h.valid hl (hw.trans hi.symm)
  rw [reduced,if_neg hne] at eq
  refine ⟨h.alpha.resolve_right (fun ht => h.valid (exceptional s) (hw.trans ht.symm)),?_⟩
  exact fun hc => h.valid hr (hc.trans eq.symm)

theorem consistent (h : Normal c) :
    Consistent row (fibre c 0) (fibre c 1) (fibre c 2) (fibre c 3) := by
  intro a b d e ha hb hd he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hlt : i < 20
  · let j : Fin 20 := ⟨i,hlt⟩
    rw [Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro hi
    simp only [stop,Nat.testBit_and,Bool.and_eq_true] at hi
    obtain ⟨h75,h0⟩ := forbidden h j 0 ha hb hd he ha hi.1.1.1.1
    have h1 := (forbidden h j 1 ha hb hd he hb hi.1.1.1.2).2
    have h2 := (forbidden h j 2 ha hb hd he hd hi.1.1.2).2
    have h3 := (forbidden h j 3 ha hb hd he he hi.1.2).2
    have h4 : c (copy (5+j.val)) ≠ 4 := fun eq => h.valid (copy_alpha j) (eq.trans h75.symm)
    have h5 : c (copy (5+j.val)) ≠ 5 := fun eq =>
      h.valid (copy_beta _ (by omega : 5 ≤ 5+j.val) (by omega)) (eq.trans h.beta.symm)
    omega
  · have hu : 1048575 < 2^i :=
      lt_of_lt_of_le (by decide : 1048575 < 2^20) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [stop,Nat.testBit_and,Nat.testBit_eq_false_of_lt hu]

#print axioms consistent
end Bounds1013.Example
