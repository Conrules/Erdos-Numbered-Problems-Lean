import ErdosGraph3.RamseyOptimalChecklist

/-!
# From bounded records back to arbitrary sizes

The edge size only determines the two tables through its
residue modulo four. An ordinary test depends on the prefix
only while that prefix and the smaller side sum to at most four.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

variable {M : Masks}

variable {w₀ : Tag} {D : ℕ}

lemma Similar.shift (e : Similar s s') (a : h ≤ 2) (n : ℕ) :
    masks (n+s.total-h) = masks (n+s'.total-h) := by
  have q := e.residue
  have x := e.valid.lower
  have y := e.valid'.lower
  apply periodic
  omega

def Verified := ∀ l < 10, row l = true

lemma Verified.small (rows : Verified) (v : s.ok) (p : 1 ≤ h) (q : h ≤ 2) :
    ∃ w, Similar s w ∧ (s.total = w.total ∨ Saturated w) ∧ trial w h := by
  obtain ⟨w,b,e,k⟩ := compress v
  exact ⟨w,e,k,row_case e.valid' b (rows _ b.1) p q⟩

theorem Verified.direct (rows : Verified) (v : s.ok) (p : 1 ≤ h) (q : h ≤ 2)
    (a : Eligible (s.total-h)) (g : h ≤ s.grade) (b : h+2 < s.l+s.p ∨ s.b = 0) :
    directTest (masks (s.total-h)) (opposite h) h s := by
  obtain ⟨w,e,t,u⟩ := rows.small v p q
  have x : Eligible (w.total-h) ∨ Saturated w :=
    t.elim (fun j => .inl (by rw [←j]; exact a)) Or.inr
  have y : h+2 < w.l+w.p ∨ w.b = 0 := by
    have l := e.len
    have r := e.lo
    have f := e.field
    unfold Agree at l r
    omega
  have z := (Bool.and_eq_true _ _).mp u |>.1
  simp only [directPass,if_pos (And.intro x (And.intro (g.trans_eq e.same.grade) y))] at z
  have m : masks (s.total-h) = masks (w.total-h) := by
    simpa only [zero_add] using e.shift q 0
  rw [m]
  exact e.direct q z

theorem Verified.inside (rows : Verified) (v : s.ok) (p : 1 ≤ h) (q : h ≤ 2)
    (a : Eligible (i+j+s.total-h)) (b : 2 ≤ j) (c : i+j ≤ h+2) :
    insideTest (masks (i+j+s.total-h)) (opposite h) h i j s := by
  obtain ⟨w,e,t,u⟩ := rows.small v p q
  have x : Eligible (i+j+w.total-h) ∨ Saturated w := t.elim (fun j => .inl (by rw [←j]; exact a)) Or.inr
  have z := trial_inside u b c
  simp only [insidePass,if_pos x] at z
  rw [e.shift q]
  exact e.inside q b c z

#print axioms Verified.direct
#print axioms Verified.inside
end Bounds562.Step.Optimal
