import ErdosGraph3.RamseyShapeRoute

/-!
# Finite certificates for additive stepping-up bounds

It suffices to exclude monochromatic shapes of one fixed size m
and gap at least d. Trimming then excludes that gap at every size
at least m. The increment d can depend on the target colour.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L R A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

variable {C V : Type} {c : Finset (Fin n) → C} {z₀ : C} {F : Shape → Option C}

def Free (F : Shape → Option C) : Prop := ∀ t, Comb t → F t = none

def Cert (F : Shape → Option C) (r m d : ℕ) (a : C) : Prop :=
  ∀ t, mass t = m → d ≤ gap t → ¬Compatible F r a t

lemma Compatible.sub (h : Compatible F r z₀ t) (i : Minor u t) :
    Compatible F r z₀ u :=
  fun _ j => h _ (j.trans i)

theorem span_bound (h : Avoid c r k z₀) (p : Free F)
    (f : Form S t) (g : MonoOn (r+1) (route F c) S z₀) :
    span t ≤ k := by
  obtain ⟨u,i,j,o⟩ := caterpillar t
  rw [←o]
  exact short h f g i j (fun _ v _ => p _ (v.comb_of j))

theorem Cert.step {d : ℕ} (h : Cert F r m d z₀) (p : Free F)
    (i : 2*d+2 ≤ m) (j : m ≤ k+d) (a : Avoid c r k z₀) :
    Avoid (route F c) (r+1) (k+d) z₀ := by
  intro S l g
  obtain ⟨t,f⟩ := formed (card_pos.mp (show 0 < #S by omega))
  have w := span_bound a p f g
  have y := f.size
  have z : d ≤ gap t := by unfold gap; omega
  obtain ⟨u,b,v,e⟩ := trim_gap i (by omega : m ≤ mass t) z
  exact h u v e ((compatible f g).sub b)

def by_shape (f : Shape → C) (t : Shape) : Option C :=
  if gap t = 0 then none else some (f t)

lemma free (f : Shape → C) : Free (by_shape f) := by
  intro t h
  simp [by_shape,no_gap.mpr h]

lemma forced {f : Shape → C} (h : Compatible (by_shape f) r z₀ t)
    (i : Minor u t) (j : mass u = r+1) (g : 0 < gap u) : f u = z₀ :=
  h _ i j _ (by simp [by_shape,g.ne'])

#print axioms span_bound
#print axioms Cert.step
end Bounds562.Step
