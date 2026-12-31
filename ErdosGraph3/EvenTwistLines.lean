import ErdosGraph3.EvenTwistBracket

/-!
# Lines above the twisted cubic

The first four coordinates follow a twisted cubic direction.
The fifth changes at a rate depending on the starting point.
This rate stays constant on a line. We label finite lines by
their intercept at X=0 and also take the vertical direction.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {a b c d e i j k : Option F} {r s t u v : F}

abbrev Point (F : Type) := F × F × F × F × F
abbrev Index (F : Type) := F × F × F × F

abbrev X (p : Point F) := p.1
abbrev Y (p : Point F) := p.2.1
abbrev Z (p : Point F) := p.2.2.1
abbrev U (p : Point F) := p.2.2.2.1
abbrev H (p : Point F) := p.2.2.2.2

def slope (p : Point F) (d : Option F) :=
  -Y p*lo d*hi d^2 + 2*Z p*lo d^2*hi d - U p*lo d^3

def label (p : Point F) : Option F → Index F
  | none => (X p,Y p,Z p,H p)
  | some d => (Y p-X p*d,Z p-X p*d^2,U p-X p*d^3,H p-X p*slope p (some d))

structure Move (x y : Point F) (a : Option F) (t : F) : Prop where
  ne : t ≠ 0
  first : X y = X x + t*lo a^3
  second : Y y = Y x + t*lo a^2*hi a
  third : Z y = Z x + t*lo a*hi a^2
  fourth : U y = U x + t*hi a^3
  last : H y = H x + t*slope x a

variable {x y z w p : Point F}

omit [Field F] in
lemma point_ext (a : X x = X y) (b : Y x = Y y) (c : Z x = Z y) (d : U x = U y)
    (e : H x = H y) : x = y := Prod.ext a (Prod.ext b (Prod.ext c (Prod.ext d e)))

lemma at_infinity (h : Step label x y none) : ∃ t : F, Move x y none t := by
  have k := h.stay
  simp only [label,Prod.mk.injEq] at k
  obtain ⟨a,b,c,d⟩ := k
  refine ⟨U y - U x,sub_ne_zero.mpr (fun w => h.ne (point_ext a b c w.symm d)),?_,?_,?_,?_,?_⟩
    <;> simp [lo,hi,slope,a,b,c,d]

#print axioms point_ext
#print axioms at_infinity
end Bounds572.Twist
