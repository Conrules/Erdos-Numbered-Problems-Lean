import ErdosGraph3.RamseyOptimalMasks

/-!
# The rule is independent of tie breaking

When the two sides have the same size, either order gives the
same colour. In particular a two by two split cannot initiate a
second lookup because both sides are caterpillars.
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

lemma grade_pair (e : mass t = 2) : grade t = 0 := by
  have v := limited t
  rw [e] at v
  exact Nat.eq_zero_of_le_zero (by simpa [cap] using v)

lemma tie (h : mass p = mass q) (d : ℕ) : (record d p q).grade = (record d q p).grade := by
  by_cases i : mass p = 2
  · have j := h.symm.trans i
    simp [record,Tag.grade,i,j,grade_pair i,grade_pair j]
  simp [record,Tag.grade,←h,i]

lemma View.child (v : View t d p q) (M : Masks) :
    childBit M t = secondBit M (record d p q) := by
  apply v.inspect_eq
  intro h
  dsimp only [secondBit]
  rw [tie h]
  simp [record,h]

lemma choose_tie (h : mass p = mass q) (d : ℕ) (M : Masks) :
    chooseBit M d p q = chooseBit M d q p := by
  have i : (record d p q).cherry = (record d q p).cherry := by simp [Tag.cherry,record,h]
  unfold chooseBit
  rw [i]
  split
  next j =>
    have e : mass q = 2 := (of_decide_eq_true j).2
    simp [grade_pair e,grade_pair (h.trans e)]
  unfold directBit
  rw [tie h]
  simp [record,h]

lemma View.colour_eq (v : View t d p q) (M : Masks) :
    colour M t = chooseBit M d p q :=
  v.inspect_eq _ fun h => choose_tie h _ _

lemma View.simple (v : View t d p q) (a : simple M z (record d p q)) :
    colour M t = z := by
  rw [v.colour_eq,chooseBit]
  unfold Optimal.simple at a
  split
  next i =>
    rw [if_pos i] at a
    obtain ⟨y,rfl⟩ := of_decide_eq_true a
    exact if_pos y
  next i =>
    rw [if_neg i] at a
    simpa using a

lemma View.nested (v : View t 0 p q) (e : mass p = 2) (w : View q l x y)
    (h : inner M z (record l x y)) : colour M t = z := by
  have f : grade q ≠ 0 := by
    have := w.positive
    unfold grade
    omega
  have j : (record 0 p q).cherry = true := by simp [Tag.cherry,record,e]
  rw [v.colour_eq,chooseBit,if_pos j,if_neg f,w.child]
  simpa [inner] using h

#print axioms View.colour_eq
#print axioms View.simple
#print axioms View.nested
end Bounds562.Step.Optimal
