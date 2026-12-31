import ErdosGraph3.EvenCliquePass

/-!
# The next selected position in cyclic order

List the selected positions increasingly. Between consecutive
entries the value propagates by a single local rule.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

variable [NeZero n] [NeZero m] {S : Finset (Fin n)} {C : Fin n → Prop}

theorem gap (h : #S = m) (i : Fin m)
    (u : C (S.orderEmbOfFin h i+1))
    (d : ∀ a : Fin n, a ∉ S → C a → C (a+1)) : C (S.orderEmbOfFin h (i+1)) := by
  let e := S.orderEmbOfFin h
  have r (a) (b : a ∈ S) : ∃ j, e j = a := by
    change a ∈ Set.range (S.orderEmbOfFin h)
    rw [range_orderEmbOfFin]
    exact b
  by_cases l : i.val+1 < m
  · have z := inc_lt l
    apply forward (e.strictMono (show i < i+1 by omega)) u
    intro a v w
    apply d a
    intro b
    obtain ⟨j,rfl⟩ := r a b
    have f := e.lt_iff_lt.mp v
    have g := e.lt_iff_lt.mp w
    omega
  apply across u
  intro a v
  apply d a
  intro b
  obtain ⟨j,rfl⟩ := r a b
  have z := wrap (show i.val+1 = m by omega)
  rcases v with v|v
  · have := e.lt_iff_lt.mp v
    omega
  have w := e.lt_iff_lt.mp v
  rw [z] at w
  exact (Fin.zero_le _).not_gt w

theorem all_positions (i : Fin n) (u : C i) (d : ∀ i, C i → C (i+1)) : ∀ j, C j :=
  fun _ => across (d i u) (fun a _ => d a)

#print axioms gap
#print axioms all_positions
end Bounds572.Clique
