import ErdosGraph3.LineMoment

/-!
# A centre and two independent neighbours

The two tips of this random star have the two-step joint law.
The lemmas hold for any reversible finite transition density.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

namespace Law

theorem cross (a b : Law V) (f : V → V → V → ℝ) :
    a.E (fun x => b.J (f x)) = b.J (fun y z => a.E (fun x => f x y z)) := by
  unfold J
  rw [a.commute b]
  exact b.congr fun y => a.commute b (fun x z => f x y z)

theorem cross4 (a b : Law V) (f : V → V → V → V → ℝ) :
    a.J (fun x y => b.J (f x y)) =
      b.J (fun z u => a.J (fun x y => f x y z u)) := by
  change a.E (fun x => a.E (fun y => b.J (f x y))) = _
  simp_rw [a.cross b]
  rfl

end Law

namespace Chain
variable (C : Chain V)

def star (f : V → V → V → ℝ) := C.a.E fun x => (C.step x).J (f x)

theorem star_mono {f g : V → V → V → ℝ} (h : ∀ x u v, f x u v ≤ g x u v) :
    C.star f ≤ C.star g :=
  C.a.mono fun x => (C.step x).jmono (h x)

theorem star_eq {f g : V → V → V → ℝ} (h : ∀ x u v, f x u v = g x u v) :
    C.star f = C.star g :=
  C.a.congr fun x => (C.step x).jcongr (h x)

theorem star_add (f g : V → V → V → ℝ) :
    C.star (fun x u v => f x u v + g x u v) = C.star f + C.star g := by
  simp only [star,Law.jadd,Law.add]

theorem star_sub (f g : V → V → V → ℝ) :
    C.star (fun x u v => f x u v - g x u v) = C.star f - C.star g := by
  simp only [star,Law.jsub,Law.sub]

theorem star_left (t : ℝ) (f : V → V → V → ℝ) :
    C.star (fun x u v => t*f x u v) = t*C.star f := by
  simp only [star,Law.jleft,Law.left]

theorem star_const (t : ℝ) : C.star (fun _ _ _ => t) = t := by
  simp only [star,Law.jconst,Law.const]

theorem star_root (f : V → ℝ) : C.star (fun x _ _ => f x) = C.a.E f := by
  simp only [star,Law.jconst]

theorem star_first (f : V → V → ℝ) :
    C.star (fun x u _ => f x u) = C.a.E (fun x => (C.step x).E (f x)) := by
  simp only [star,Law.jrow]

theorem star_last (f : V → V → ℝ) :
    C.star (fun x _ v => f x v) = C.a.E (fun x => (C.step x).E (f x)) := by
  simp only [star,Law.jcol]

theorem star_tips (f : V → V → ℝ) :
    C.star (fun _ u v => f u v) = C.a.J (fun u v => C.K u v*f u v) := by
  unfold star Law.J
  rw [C.edge_reverse (fun x u => (C.step x).E (f u))]
  exact C.a.congr fun u => C.twice u (f u)

theorem star_cross (f : V → V → V → V → V → ℝ) :
    C.star (fun x u v => C.a.J (f x u v)) =
      C.a.J (fun y z => C.star fun x u v => f x u v y z) := by
  unfold star
  simp_rw [Law.cross4 _ C.a]
  rw [C.a.cross C.a]

end Chain

#print axioms Chain.star_tips
#print axioms Chain.star_cross
end Bounds934
