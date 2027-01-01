import ErdosGraph3.RamseyOptimalObserve

/-!
# Finding a prescribed opposite colour

With a short initial string of singleton splits and a split
near its end, there are three additional tests. Retain a pair,
a singleton, or no vertex on the smaller side. Use the remaining
deletions inside the larger side.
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

def Reach (M : Masks) (z : Bool) (t : Shape) (h : ℕ) :=
  ∃ u, Minor u t ∧ mass u + h = mass t ∧ 0 < gap u ∧ colour M u = z

def directTest (M : Masks) (z : Bool) (h : ℕ) (s : Tag) := Find s h (simple M z)

def promoteTest (M : Masks) (z : Bool) (h i : ℕ) (s : Tag) :=
  Find s h (fun w => simple M z (w.add i))

def insideTest (M : Masks) (z : Bool) (h i j : ℕ) (s : Tag) :=
  directTest M z h (s.raised i j) ||
    Find s (h+2-i-j) (inner M z) ||
    (decide (j ≤ h+1) && promoteTest M z (h+1-j) (i+1) s) ||
    (decide (j ≤ h) && promoteTest M z (h-j) i s)

lemma View.direct_test (v : View t d p q) (a : directTest M z h (record d p q)) :
    Reach M z t h := by
  obtain ⟨w,i,x,y,l,g,u,b⟩ := v.choose a
  exact ⟨_,l,u,g.positive,g.simple b⟩

lemma View.take_two (v : View t d p q) (u : View q l x y)
    (g : d+mass p ≤ h+2) (a : Find (record l x y) (h+2-d-mass p) (inner M z)) :
    Reach M z t h := by
  obtain ⟨Q,i,X,Y,s,f,r,b⟩ := u.choose a
  have m : 2 ≤ mass Q := by have := four f.positive; omega
  obtain ⟨W,P,e,j,o⟩ := v.pair s m
  refine ⟨W,e,?_,j.positive,j.nested o f b⟩
  rw [v.size,j.size]
  simp only [Tag.total,record]
  omega

lemma View.take_one (v : View t d p q) (u : View q l x y) (g : mass p ≤ h+1)
    (a : promoteTest M z (h+1-mass p) (d+1) (record l x y)) :
    Reach M z t h := by
  obtain ⟨Q,i,X,Y,s,f,r,b⟩ := u.choose a
  obtain ⟨W,e,j⟩ := v.retain s
  have w := f.more j
  refine ⟨W,e,?_,w.positive,w.simple b⟩
  rw [v.size,j.size]
  simp only [Tag.total,record]
  omega

lemma View.take_none (v : View t d p q) (u : View q l x y) (g : mass p ≤ h)
    (a : promoteTest M z (h-mass p) d (record l x y)) :
    Reach M z t h := by
  obtain ⟨Q,i,X,Y,s,f,r,b⟩ := u.choose a
  obtain ⟨W,e,j⟩ := v.discard s
  have w := f.more j
  refine ⟨W,e,?_,w.positive,w.simple b⟩
  rw [v.size,j.size]
  simp only [Tag.total,record]
  omega

theorem View.inside_test (v : View t d p q) (u : View q l x y)
    (g : d+mass p ≤ h+2) (a : insideTest M z h d (mass p) (record l x y)) :
    Reach M z t h := by
  simp only [insideTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
  rcases a with ((a|a)|⟨b,a⟩)|⟨b,a⟩
  · apply v.direct_test
    have e : (record l x y).raised d (mass p) = record d p q := by
      rw [Tag.raised,←u.size,←u.grade_eq]; rfl
    rwa [e] at a
  · exact v.take_two u g a
  · exact v.take_one u b a
  exact v.take_none u b a

#print axioms View.direct_test
#print axioms View.inside_test
end Bounds562.Step.Optimal
