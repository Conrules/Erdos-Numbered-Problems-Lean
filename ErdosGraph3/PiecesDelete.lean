import ErdosGraph3.PiecesWeights

/-!
# Interpolating from a smaller red graph

Assume the quadratic clique test for P. A Ramsey bound L for
P[J] against H, with i deleted vertices, gives an upper bound
whose 3ⁱ-th power is L^(2ⁱ) B^(3ⁱ−2ⁱ), rounded up at the end.
One can take B=36cm² and L at least 12m.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable [Fintype W] {I J : Finset U} {L D : ℕ}

theorem red_descent [Nonempty V] [DecidableRel H.Adj]
    (count : #H.edgeFinset ≤ m) (sup : Supply H R univ (fun T => c*(#T)^2))
    (p : 0 < m) (first : 12*m ≤ L) (second : 12*m ≤ D) (price : 36*c*m^2 ≤ D)
    (endgame : Arrow (P.induce (J : Set U)) H L)
    (sub : J ⊆ I) (left : #(I \ J) = i) (absent : ¬ Fits P Rᶜ I Y)
    (sz : Room L D i (#Y)) (order : 2*#S ≤ #Y) : Fits H R S Y := by
  induction i generalizing I Y S with
  | zero =>
    have v := card_sdiff_add_card_eq_card sub
    have w : J = I := eq_of_subset_of_card_le sub (by omega)
    subst I
    exact trim ((red_or_blue endgame (Room.base.mp sz)).resolve_left absent) (subset_univ _)
  | succ i ih =>
    have base := sz.lower first second
    have np : 0 < #Y := by omega
    obtain ⟨y,hy,red⟩ := exists_max_image Y (deg R Y) (card_pos.mp np)
    let d := deg R Y y
    apply extend_retained red order
    rcases le_total (36*c*m^2*d^2) ((#Y)^3) with small|big
    · exact sup.small (retained_clique count np small S)
    have z := sz.down (by omega) (big.trans (Nat.mul_le_mul_right _ price))
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #(I \ J))
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    have q : J ⊆ I.erase x := by
      intro a ha
      exact mem_erase.mpr ⟨fun e => v (e ▸ ha),sub ha⟩
    have w : #(I.erase x \ J) = i := by
      have r := card_sdiff_add_card_eq_card q
      have l := card_sdiff_add_card_eq_card sub
      have g := card_erase_add_one u
      omega
    have a : ¬ Fits P Rᶜ (I.erase x) (near R Y y) := fun f => absent (restore_red hy f)
    exact (ih q w a z (retained_fraction count (by omega : 6*2*m ≤ #Y) np S d)).mono
      near_subset

variable [Fintype U] [Fintype V]

theorem erdos_568_delete (P : SimpleGraph U) (H : SimpleGraph W) [DecidableRel H.Adj]
    (q : Quadratic P c) (p : 0 < m) (count : #H.edgeFinset ≤ m)
    (active : ∀ x, ∃ y, H.Adj x y)
    (first : 12*m ≤ L) (second : 12*m ≤ D) (price : 36*c*m^2 ≤ D)
    (endgame : Arrow (P.induce (J : Set U)) H L)
    (deleted : #(univ \ J) = i)
    (bound : L^(2^i)*D^(3^i-2^i) ≤ (Fintype.card V)^(3^i))
    (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  have sz : Room L D i (Fintype.card V) := bound
  have n := sz.lower first second
  let _ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have a : ¬ Fits P Rᶜ univ univ := fun t => no (by simpa using t.copy)
  apply Fits.copy (B := univ)
  apply red_descent count (q.supply no H univ) p first second price endgame
    (subset_univ J) deleted a
  · rwa [card_univ]
  rw [card_univ,card_univ]
  have l := size_no_isolates H active
  omega

#print axioms red_descent
#print axioms erdos_568_delete
end Bounds568
