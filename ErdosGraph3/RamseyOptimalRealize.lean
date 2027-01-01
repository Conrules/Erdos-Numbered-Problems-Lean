import ErdosGraph3.RamseyOptimalCuts

/-!
# Soundness of the numerical deletion test

Each success produces a minor with exactly h fewer leaves and
the advertised numerical data. Only realizability of the selected
cuts is needed.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

lemma View.select (v : View t d p q) (a : Minor x p) (b : Minor y q)
    (l : i ≤ d) (h : 2 ≤ mass x) (g : mass x ≤ mass y) :
    ∃ u, Minor u t ∧ View u i x y := by
  rcases v.sides with w|w
  · obtain ⟨u,e,f⟩ := w.select (.both a b) l
    exact ⟨_,e,h,g,.inl f⟩
  obtain ⟨u,e,f⟩ := w.select (.both b a) l
  exact ⟨_,e,h,g,.inr f⟩

lemma View.prune {b : Bool} (v : View t d p q) (l : Legal (record d p q) i j k b) :
    ∃ w x y, Minor w t ∧ View w (d-i) x y ∧ record (d-i) x y = (record d p q).prune i j k b := by
  obtain ⟨m,e,g,a⟩ := l
  change j+2 ≤ mass p at e
  change mass p-j ≤ mass q-k at g
  obtain ⟨x,h,o⟩ := trim (by omega : 0 < mass p-j) (Nat.sub_le _ _)
  have w : ∃ y, Minor y q ∧ mass y = mass q-k ∧
      grade y = if b then 0 else min (grade q) (cap (mass q-k)) := by
    cases b
    · exact keep_grade (by omega : 0 < mass q-k) (Nat.sub_le _ _)
    obtain ⟨r,s⟩ := a rfl
    exact lose_grade r (by omega : 0 < mass q-k) (by omega)
  obtain ⟨y,z,j',k'⟩ := w
  obtain ⟨u,r,f⟩ := v.select h z (Nat.sub_le d i) (by omega) (by omega)
  exact ⟨_,x,y,r,f,by simp only [record,Tag.prune,o,j',k']⟩

theorem View.choose {P : Tag → Bool} (v : View t d p q) (a : Find (record d p q) h P) :
    ∃ w i x y, Minor w t ∧ View w i x y ∧ mass w + h = mass t ∧ P (record i x y) := by
  obtain ⟨i,j,k,b,rfl,l,g⟩ := found.mp a
  obtain ⟨w,x,y,r,f,e⟩ := v.prune l
  exact ⟨_,_,_,_,r,f,by rw [v.size,f.size,e,l.total],e.symm ▸ g⟩

#print axioms View.choose
end Bounds562.Step.Optimal
