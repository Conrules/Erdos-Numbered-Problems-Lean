import ErdosGraph3.BipartiteCubicCross
import ErdosGraph3.BipartiteCubicRamsey

/-!
# A finite recursive bound for three-by-three Ramsey numbers

Adapt the projective norm graph method of Alon, Rónyai and
Szabó, https://www.tau.ac.il/~nogaa/PDFS/norm7.pdf .
Use the projective line over the quadratic extension, including
the infinite class. For q = r+1 the number of vertices is
(q²+1)r, with r colours between classes.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds714.Norm Bounds714.Norm.Project
variable {F K : Type} [Field F] [Field K] [Algebra F K] {σ : K →+* K}
  {q k p m r n s : ℕ}

theorem by_extension [Fintype F] [Fintype K] (e : Nat.card K = Nat.card F ^ 2)
    (g : ∀ z, σ z = z ^ Nat.card F) (y : Nat.card F = r+1) (h : Admits r s) :
    Admits (((r+1)^2+1)*r) (r+s) := by
  have b : Fintype.card Fˣ = r := by
    rw [Fintype.card_units,Fintype.card_eq_nat_card,y,Nat.add_sub_cancel]
  have c : Fintype.card K = (r+1)^2 := by rw [Fintype.card_eq_nat_card,e,y]
  have d := (tone_cross (all_labels e g)).step (s:=s) (by rwa [b])
  rwa [Fintype.card_option,c,b] at d

theorem by_field (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (y : Nat.card F = r+1) (h : Admits r s) :
    Admits (((r+1)^2+1)*r) (r+s) := by
  let K := FiniteField.Extension F p 2
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  let σ : K →+* K := (FiniteField.Extension.frob F p 2).toRingEquiv.toRingHom
  exact by_extension (σ := σ) (FiniteField.natCard_extension F p 2)
    (fun z => FiniteField.Extension.frob_apply F p 2) y h

theorem grow (w : IsPrimePow (r+1)) (h : Admits r s) :
    Admits (((r+1)^2+1)*r) (r+s) := by
  obtain ⟨p,m,e,b,z⟩ := (isPrimePow_nat_iff (r+1)).mp w
  let : Fact p.Prime := ⟨e⟩
  exact by_field (GaloisField p m) p ((GaloisField.card p m b.ne').trans z) h

theorem finite_lower (w : IsPrimePow (r+1)) (h : Admits r s) (b : r+s ≤ k) :
    ((r+1)^2+1)*r < Moment.R k 3 3 := by
  have e := w.one_lt
  exact ((grow w h).shrink le_rfl b).lower (by omega)

#print axioms by_extension
#print axioms by_field
#print axioms grow
#print axioms finite_lower
end Bounds558.Cubic
