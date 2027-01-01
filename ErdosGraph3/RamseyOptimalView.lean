import ErdosGraph3.RamseyOptimalGrade

/-!
# Numerical data at the first split with two leaves on each side

Sort the two sizes p ≤ q, allowing either orientation of the
underlying split. Retain the grade of the larger side. The rules
will only use this extra field when the sizes differ.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

structure Tag where
  l : ℕ
  p : ℕ
  q : ℕ
  b : ℕ
  deriving DecidableEq, Repr

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

def record (d : ℕ) (p q : Shape) : Tag := ⟨d,mass p,mass q,grade q⟩

def Tag.total (s : Tag) := s.l + s.p + s.q

def Tag.ok (s : Tag) := 2 ≤ s.p ∧ s.p ≤ s.q ∧ s.b ≤ cap s.q

def Tag.grade (s : Tag) := if s.p = 2 ∧ s.b = 0 then 1 else 2

def Tag.add (s : Tag) (i : ℕ) : Tag := {s with l := s.l+i}

structure View (t : Shape) (d : ℕ) (p q : Shape) : Prop where
  low : 2 ≤ mass p
  order : mass p ≤ mass q
  sides : Extend (join p q) d t ∨ Extend (join q p) d t

lemma View.high (v : View t d p q) : 2 ≤ mass q := v.low.trans v.order

theorem view (h : 0 < gap t) : ∃ l p q, View t l p q := by
  obtain ⟨u,d,⟨p,q,x,y,rfl⟩,a⟩ := decompose h
  rcases le_total (mass p) (mass q) with i|i
  · exact ⟨d,p,q,x,i,.inl a⟩
  exact ⟨d,q,p,y,i,.inr a⟩

lemma View.valid (v : View t d p q) : (record d p q).ok :=
  ⟨v.low,v.order,limited q⟩

lemma View.size (v : View t d p q) : mass t = (record d p q).total := by
  simp only [Tag.total,record]
  rcases v.sides with f|f <;> rw [f.size,mass] <;> omega

lemma View.grade_eq (v : View t d p q) : grade t = (record d p q).grade := by
  have := v.low
  have := v.order
  have b : mass q = 2 → gap q = 0 := by
    intro h
    by_contra! x
    have := four (show 0 < gap q by omega)
    omega
  unfold Tag.grade
  split <;> rename_i h <;> simp only [record,grade] at h ⊢ <;>
    rcases v.sides with f|f <;> rw [f.defect,gap_join] <;> omega

lemma View.positive (v : View t d p q) : 0 < gap t := by
  have := v.grade_eq
  unfold grade Tag.grade at this
  split at this <;> omega

#print axioms view
#print axioms View.grade_eq
end Bounds562.Step.Optimal
