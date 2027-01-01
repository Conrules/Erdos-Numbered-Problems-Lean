import ErdosGraph3.RamseyObstructionInput

/-!
# Allowing the shape rule to depend on the input

A step via shapes copies the input on caterpillars and uses
an arbitrary Boolean function of the ordered tree otherwise.
The function may be chosen after seeing the input. In the
range of the trimming lemma this extra freedom is immaterial.
A single test input forces both finite certificates, giving
one rule that works on every input.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

variable {D E : Finset (Fin n)} {S T : Finset (Word n)}

def Both (f : Shape → Bool) (c : Finset (Fin n) → Bool) (r k d e : ℕ) :=
  Avoid (route (by_shape f) c) (r+1) (k+d) true ∧
  Avoid (route (by_shape f) c) (r+1) (k+e) false

def ViaShapes (r k d e : ℕ) := ∀ n, ∀ c : Finset (Fin n) → Bool,
  Avoid c r k true → Avoid c r k false → ∃ f, Both f c r k d e

def Fixed (f : Shape → Bool) (r k d e : ℕ) := ∀ n, ∀ c : Finset (Fin n) → Bool,
  Avoid c r k true → Avoid c r k false → Both f c r k d e

def Pair (f : Shape → Bool) (r k d e : ℕ) :=
  Cert (by_shape f) r (k+d) d true ∧ Cert (by_shape f) r (k+e) e false

theorem ViaShapes.pair (h : ViaShapes r k d e) (p : 1 ≤ r) (q : r ≤ k) :
    ∃ f, Pair f r k d e := by
  obtain ⟨c,a,b,w⟩ := blocks p q rfl
  obtain ⟨f,i,j⟩ := h _ c a b
  obtain ⟨A,x,s⟩ := w true
  obtain ⟨B,y,t⟩ := w false
  exact ⟨f,needed x s i,needed y t j⟩

theorem Pair.fixed (h : Pair f r k d e) (x : d+2 ≤ k) (y : e+2 ≤ k) :
    Fixed f r k d e := by
  intro n c a b
  exact ⟨h.1.step (free _) (by omega) le_rfl a,h.2.step (free _) (by omega) le_rfl b⟩

theorem Fixed.via (h : Fixed f r k d e) : ViaShapes r k d e :=
  fun n c a b => ⟨f,h n c a b⟩

theorem equivalence (p : 1 ≤ r) (q : r ≤ k) (x : d+2 ≤ k) (y : e+2 ≤ k) :
    ViaShapes r k d e ↔ ∃ f, Fixed f r k d e := by
  constructor
  · intro a
    obtain ⟨g,w⟩ := a.pair p q
    exact ⟨g,w.fixed x y⟩
  rintro ⟨g,w⟩
  exact w.via

theorem enlarge (a : Cert (by_shape f) r i d b) (x : 2*d+2 ≤ i) (y : i ≤ j) :
    Cert (by_shape f) r j d b := by
  intro t e w v
  obtain ⟨u,h,q,g⟩ := trim_gap x (y.trans_eq e.symm) w
  exact a u q g (v.sub h)

lemma Pair.grow (h : Pair f r k d e) (x : d+2 ≤ k) (y : e+2 ≤ k) (a : k ≤ m) :
    Pair f r m d e :=
  ⟨enlarge h.1 (by omega) (by omega),enlarge h.2 (by omega) (by omega)⟩

#print axioms ViaShapes.pair
#print axioms equivalence
#print axioms Pair.grow
end Bounds562.Step.Barrier
