import ErdosGraph3.Schutte
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Common predecessor sets for Schütte's problem

We formalize the Szekeres--Szekeres argument on every intermediate level.
A bound at level s is a lower bound on the number of common predecessors
of every s-element subset of the tournament.
-/

namespace Bounds902
open Finset
variable {V : Type*} [Fintype V] {G : V → V → Prop} {n s h : ℕ}

structure Good (G : V → V → Prop) [Fintype V] (n : ℕ) : Prop extends Tournament G where
  size : n ≤ Fintype.card V
  wins : HasPropertyS G n

theorem realizes (n : ℕ) : ∃ G : Fin (f n) → Fin (f n) → Prop, Good G n := by
  obtain ⟨hle, G, ht, hs⟩ := f_spec n
  exact ⟨G, ht, by simpa using hle, hs⟩

noncomputable def preds (G : V → V → Prop) (E : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x => ∀ y ∈ E, G x y)

@[simp] theorem mem_preds {E : Finset V} {x : V} :
    x ∈ preds G E ↔ ∀ y ∈ E, G x y := by
  classical
  simp [preds]

theorem Tournament.outside (T : Tournament G) {E : Finset V} {x : V}
    (hx : x ∈ preds G E) : x ∉ E :=
  fun h => T.irrefl x (mem_preds.mp hx x h)

theorem preds_insert [DecidableEq V] [∀ x y, Decidable (G x y)]
    (E : Finset V) (x : V) :
    preds G (insert x E) = (preds G E).bipartiteBelow G x := by
  ext y
  simp [and_comm]

def Level (G : V → V → Prop) (s h : ℕ) : Prop :=
  ∀ E : Finset V, E.card = s → h ≤ (preds G E).card

theorem Level.zero (b : Level G 0 h) : h ≤ Fintype.card V := by
  simpa [preds] using b ∅ rfl

theorem Good.one (T : Good G n) (hs : s ≤ n) : Level G s 1 := by
  intro E he
  obtain ⟨x, _, hx⟩ := extend T.size T.wins (he.le.trans hs)
  exact card_pos.mpr ⟨x, mem_preds.mpr hx⟩

/-- A small common predecessor set could itself be beaten by one vertex. -/
theorem Good.szekeres_base (T : Good G n) (hs : s < n) : Level G s (n+1) := by
  classical
  intro E he
  by_contra! h
  obtain ⟨x, _, hx⟩ := extend T.size T.wins (show (preds G E).card ≤ n by omega)
  have hcard : (insert x E).card ≤ n := (card_insert_le x E).trans (by omega)
  obtain ⟨y, _, hy⟩ := extend T.size T.wins hcard
  have hxy := hx y (mem_preds.mpr fun z hz => hy z (mem_insert_of_mem hz))
  exact T.asymm hxy (hy x (mem_insert_self x E))

omit [Fintype V] in
theorem Tournament.degrees (T : Tournament G) [∀ x y, Decidable (G x y)]
    {R : Finset V} {x : V} (hx : x ∈ R) :
    (R.bipartiteBelow G x).card + (R.bipartiteAbove G x).card + 1 = R.card := by
  classical
  have he : R.bipartiteBelow G x ∪ R.bipartiteAbove G x = R.erase x := by
    ext y
    simp only [mem_union, mem_bipartiteBelow, mem_bipartiteAbove, mem_erase]
    constructor
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
      · exact ⟨fun e => T.irrefl x (e ▸ h), hy⟩
      · exact ⟨fun e => T.irrefl x (e ▸ h), hy⟩
    · rintro ⟨hne, hy⟩
      exact (T.total hne).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩)
  have hd : Disjoint (R.bipartiteBelow G x) (R.bipartiteAbove G x) := by
    refine disjoint_left.mpr ?_
    intro y ha hb
    simp only [mem_bipartiteBelow, mem_bipartiteAbove] at ha hb
    exact T.asymm ha.2 hb.2
  rw [← card_union_of_disjoint hd, he, card_erase_add_one hx]

theorem Good.double (T : Good G n) (hs : s ≤ n) (b : Level G (s+1) h) :
    Level G s (2*h+1) := by
  classical
  intro E he
  let R := preds G E
  have pos : 0 < R.card := T.one hs E he
  have lo : ∀ x ∈ R, h ≤ (R.bipartiteBelow G x).card := by
    intro x hx
    dsimp only [R]
    have hh := b (insert x E) (by rw [card_insert_of_notMem (T.outside hx), he])
    rw [preds_insert (G := G) E x] at hh
    exact hh
  have hi : ∀ x ∈ R, (R.bipartiteAbove G x).card ≤ R.card-h-1 := by
    intro x hx
    have de := T.degrees hx
    have hx' := lo x hx
    omega
  have le := Nat.le_of_mul_le_mul_left (card_mul_le_card_mul' G lo hi) pos
  change 2*h+1 ≤ R.card
  obtain ⟨x, hx⟩ := card_pos.mp pos
  have de := T.degrees hx
  have hx' := lo x hx
  omega

/-- Iterated doubling, with the endpoint included. -/
theorem Good.iterate (T : Good G n) (hs : s ≤ n) (b : Level G s h) :
    (h+1)*2^s ≤ Fintype.card V+1 := by
  induction s generalizing h with
  | zero =>
    simpa using Nat.succ_le_succ b.zero
  | succ s ih =>
    have claim := ih (by omega) (T.double (by omega) b)
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, show (h+1)*2 = 2*h+1+1 by omega]
    exact claim

/-- Szekeres and Szekeres (1965), in a form without natural subtraction. -/
theorem szekeres (n : ℕ) : (n+3)*2^n ≤ f (n+1)+1 := by
  obtain ⟨G, T⟩ := realizes (n+1)
  simpa using T.iterate (Nat.le_succ n) (T.szekeres_base (Nat.lt_succ_self n))

#print axioms szekeres
end Bounds902
