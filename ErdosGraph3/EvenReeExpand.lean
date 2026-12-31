import ErdosGraph3.EvenReeIncidence

/-!
# Expansion from q⁴ to q⁵ vertices

For q = 3^(2n+1) the same crossing palette simultaneously
avoids monochromatic cycles of lengths four, six, eight and
ten. To avoid any chosen length in the full colouring, use
an auxiliary palette within the first-coordinate classes.
-/

noncomputable section
namespace Bounds555.Ree
open Function Bounds572 Bounds572.Twist
open scoped Classical

variable {F : Type} [Field F] {σ : F →+* F} {x y : Point F}
  {q n k d : ℕ}

variable [NeZero d]

theorem across [CharP F 3] (z : 2 ≤ d) (u : d ≤ 5) (s : ∀ t, σ (σ t) = t^3) :
    Across d Prod.fst (shade σ) :=
  pack_across z (incidence_flat (f := label) z
    (fun m _ a b => reduced m a (b.trans u)))
    (row σ) (col σ) (row_inj σ) (col_inj σ)
    (fun _ _ e => symmetric e) (fun _ _ _ e v => incident s e v)

theorem step [Fintype F] [CharP F 3] (z : 2 ≤ d) (u : d ≤ 5)
    (s : ∀ t, σ (σ t) = t^3) (e : Fintype.card F = q) (w : Admits d (q^4) k) :
    Admits d (q^5) (q^4+k) := by
  have j : Fintype.card (Index F) = q^4 := by simp [Index,e]; ring
  have l : Fintype.card (Colour F) = q^4 := by simp [Colour,e]; ring
  have b := (across z u s).product (k := k) (by rwa [j])
  rwa [j,e,l,show q*q^4=q^5 by ring] at b

theorem expand (z : 2 ≤ d) (u : d ≤ 5) (n : ℕ) : Expand d 4 (3^(2*n+1)) := by
  let F := GaloisField 3 (2*n+1)
  let : Fintype F := Fintype.ofFinite _
  have v : Fintype.card F = 3^(2*n+1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card _ _ (by omega)
  intro k h
  exact step z u (root_frob v) v h
#print axioms across
#print axioms step
#print axioms expand
end Bounds555.Ree
