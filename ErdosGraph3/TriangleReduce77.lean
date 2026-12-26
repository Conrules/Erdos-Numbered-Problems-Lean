import ErdosGraph3.TriangleExoo

/-!
# Reducing a putative six-colouring on 77 vertices to five colours

Rename the colour on vertex 76 to 5. When the two final vertices
have different colours we name the colour of 75 by 4. When they
agree we can still choose a colour 4 missed by the five exceptional
vertices, using their common neighbour 70.

On old vertices 5 to 39 replace colour 5 by that of the shadow.
This produces a proper colouring from 0 to 4 on that interval.
-/

namespace Bounds1013.Example
open Bounds1011 Check

abbrev Paint := V → Fin 6

structure Normal (c : Paint) : Prop where
  valid : Proper G c
  beta : c 76 = 5
  alpha : c 75 = 4 ∨ c 75 = 5
  miss : ∀ s : Fin 5, c (old s.val) ≠ 4

theorem normalize {f : Paint} (hf : Proper G f) : ∃ c : Paint, Normal c := by
  let e := Equiv.swap (f 76) 5
  let d := e ∘ f
  have hd : Proper G d := fun _ _ he eq => hf he (e.injective eq)
  have hb : d 76 = 5 := by simp [d,e]
  by_cases h : d 75 = 5
  · let p := Equiv.swap (d 70) 4
    have he : d 70 ≠ 5 := fun eq => hd distinct (eq.trans hb.symm)
    have hfix : p 5 = 5 := Equiv.swap_apply_of_ne_of_ne he.symm (by decide)
    have h70 : p (d 70) = 4 := Equiv.swap_apply_left _ _
    refine ⟨p ∘ d, fun _ _ ha eq => hd ha (p.injective eq), ?_, Or.inr ?_, ?_⟩
    · exact (congrArg p hb).trans hfix
    · exact (congrArg p h).trans hfix
    · intro s eq
      exact hd (common s) (p.injective (eq.trans h70.symm))
  · let p := Equiv.swap (d 75) 4
    have hfix : p 5 = 5 := Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (by decide)
    have h75 : p (d 75) = 4 := Equiv.swap_apply_left _ _
    refine ⟨p ∘ d, fun _ _ ha eq => hd ha (p.injective eq),
      (congrArg p hb).trans hfix, Or.inl h75, ?_⟩
    intro s eq
    exact hd (exceptional s) (p.injective (eq.trans h75.symm))

def reduced (c : Paint) (i : ℕ) :=
  if c (old i) = 5 then c (copy i) else c (old i)

def fibre (c : Paint) (k : Fin 6) (i : ℕ) : Prop := 5 ≤ i ∧ i < 40 ∧ reduced c i = k

variable {c : Paint}

theorem Normal.range (h : Normal c) (i : ℕ) (hl : 5 ≤ i) (hu : i < 40) :
    reduced c i ≠ 5 := by
  unfold reduced
  split
  · exact fun he => h.valid (copy_beta i hl hu) (he.trans h.beta.symm)
  · assumption

theorem Normal.safe (h : Normal c) (k : Fin 6) :
    Bounds1011.Check.Safe row 0 (fibre c k) := by
  refine ⟨fun _ _ => by simp,?_⟩
  rintro i j ⟨hi,hi',hci⟩ ⟨hj,hj',hcj⟩
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨h1,h2,h3⟩ := old_edges i j hi hi' hj hj' he
  have ha := h.valid h1
  have hb := h.valid h2
  have hc := h.valid h3
  unfold reduced at hci hcj
  split_ifs at hci hcj <;> grind

theorem Normal.guard (h : Normal c) (k : Fin 6) : Guard row 0 (fibre c k) :=
  ⟨h.safe k,fun _ hz => by simp at hz⟩

#print axioms normalize
#print axioms Normal.safe
end Bounds1013.Example
