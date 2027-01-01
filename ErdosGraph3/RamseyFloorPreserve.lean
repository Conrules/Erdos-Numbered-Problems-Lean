import ErdosGraph3.RamseyFloorCore

/-!
# Independent choices of the core and the number of singletons

Select any minor of the core and keep any prescribed number
of initial singleton splits. A core of gap at least two can be
shortened down to six leaves without losing that property.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

lemma Extend.minor (h : Extend t d u) : Minor t u := by
  induction h with
  | zero => exact .refl _
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

lemma Extend.select (h : Extend t d u) (p : Minor v t) (q : m ≤ d) :
    ∃ w, Minor w u ∧ Extend v m w := by
  induction h generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact ⟨_,p,.zero _⟩
  | left a ih =>
    cases m with
    | zero => exact ⟨_,.right (p.trans a.minor),.zero _⟩
    | succ m =>
      obtain ⟨w,i,g⟩ := ih (m := m) (by omega)
      exact ⟨_,.both (.refl _) i,.left g⟩
  | right a ih =>
    cases m with
    | zero => exact ⟨_,.left (p.trans a.minor),.zero _⟩
    | succ m =>
      obtain ⟨w,i,g⟩ := ih (m := m) (by omega)
      exact ⟨_,.both i (.refl _),.right g⟩

lemma split_trim (a : 0 < d) (i : d ≤ mass p) (j : d ≤ mass q)
    (l : 2*d ≤ m) (h : m ≤ mass p + mass q) :
    ∃ x y, Minor x p ∧ Minor y q ∧ d ≤ mass x ∧ d ≤ mass y ∧ mass x + mass y = m := by
  let k := min (mass p) (m-d)
  have t : d ≤ k := by unfold k; omega
  obtain ⟨x,b,e⟩ := trim (a.trans_le t) (min_le_left _ _)
  obtain ⟨y,c,f⟩ := trim (show 0 < m-k by unfold k; omega) (show m-k ≤ mass q by unfold k; omega)
  exact ⟨x,y,b,c,by omega,by unfold k at *; omega,by unfold k at *; omega⟩

lemma Broad.trimmed (v : Broad t) (a : 4 ≤ m) (b : m ≤ mass t) :
    ∃ u, Minor u t ∧ Broad u ∧ mass u = m := by
  obtain ⟨p,q,i,j,rfl⟩ := v
  rw [mass] at b
  obtain ⟨x,y,s,f,l,h,w⟩ := split_trim (by decide) i j a b
  exact ⟨_,.both s f,⟨x,y,l,h,rfl⟩,w⟩

lemma Broad.retain (v : Broad t) (w : 2 ≤ gap t) (a : 6 ≤ m) (b : m ≤ mass t) :
    ∃ u, Minor u t ∧ Broad u ∧ mass u = m ∧ 2 ≤ gap u := by
  obtain ⟨p,q,i,j,rfl⟩ := v
  rw [mass] at b
  rw [gap_join] at w
  by_cases l : mass p = 2
  · obtain ⟨u,s,g,e⟩ := trim_gap (show 2*1+2 ≤ m-2 by omega)
      (show m-2 ≤ mass q by omega) (by omega)
    exact ⟨_,.both (.refl p) s,⟨p,u,i,by omega,rfl⟩,by rw [mass]; omega,
      by rw [gap_join]; omega⟩
  by_cases h : mass q = 2
  · obtain ⟨u,s,g,e⟩ := trim_gap (show 2*1+2 ≤ m-2 by omega)
      (show m-2 ≤ mass p by omega) (by omega)
    exact ⟨_,.both s (.refl q),⟨u,q,by omega,j,rfl⟩,by rw [mass]; omega,
      by rw [gap_join]; omega⟩
  obtain ⟨x,y,s,f,l,h,g⟩ := split_trim (by decide : 0 < 3)
    (by omega : 3 ≤ mass p) (by omega : 3 ≤ mass q) a b
  exact ⟨_,.both s f,⟨x,y,by omega,by omega,rfl⟩,g,by rw [gap_join]; omega⟩

#print axioms Extend.select
#print axioms Broad.retain
end Bounds562.Step.Low
