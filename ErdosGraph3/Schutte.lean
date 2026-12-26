import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice.Nat

/-!
# Erdős problem 902. Schütte's tournament function

The property, nonvacuity condition and infimum follow the convention of
google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/902.lean.
Here a graph is represented directly by its adjacency relation.
A finite construction is included so that every lower bound applies to
the actual infimum, with no separate existence hypothesis.
-/

namespace Bounds902

variable {V : Type*}

structure Tournament (G : V → V → Prop) : Prop where
  irrefl : ∀ x, ¬ G x x
  asymm : ∀ ⦃x y⦄, G x y → ¬ G y x
  total : ∀ ⦃x y⦄, x ≠ y → G x y ∨ G y x

def HasPropertyS (G : V → V → Prop) (n : ℕ) : Prop :=
  ∀ E : Finset V, E.card = n → ∃ x ∉ E, ∀ y ∈ E, G x y

def Admits (n N : ℕ) : Prop :=
  n ≤ N ∧ ∃ G : Fin N → Fin N → Prop, Tournament G ∧ HasPropertyS G n

noncomputable def f (n : ℕ) : ℕ := sInf {N | Admits n N}

/-- Require the arc x → y if the list at x contains the label at y
and the list at y omits the label at x. Break ties in index order. -/
private def complete {N : ℕ} (B : Fin N → Fin N → Prop) (x y : Fin N) : Prop :=
  B x y ∧ ¬ B y x ∨ ((B x y ↔ B y x) ∧ x < y)

private theorem complete_tournament {N : ℕ} (B : Fin N → Fin N → Prop) :
    Tournament (complete B) := by
  classical
  constructor
  · intro x
    simp [complete]
  · intro x y h k
    rcases h with ⟨h, nh⟩ | ⟨e, l⟩ <;> rcases k with ⟨k, nk⟩ | ⟨f, m⟩
    · exact nh k
    · exact nh (f.mpr h)
    · exact nk (e.mpr k)
    · exact (not_lt_of_gt l) m
  · intro x y h
    by_cases b : B x y <;> by_cases c : B y x <;>
      simp [complete, b, c, lt_or_gt_of_ne h]

/-- The finite label construction. Use n²+1 labels and a list of n labels
at each vertex. A fresh label always exists outside n prescribed lists. -/
theorem labels (n : ℕ) : Admits n ((n*n+1)^(n+1)) := by
  classical
  let m := n*n+1
  let N := m^(n+1)
  let W := Fin m × (Fin n → Fin m)
  have hc : Fintype.card W = N := by
    simp only [W, N, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    rw [pow_succ, Nat.mul_comm]
  let e : Fin N ≃ W := (Fintype.equivFinOfCardEq hc).symm
  let B : Fin N → Fin N → Prop := fun x y => ∃ i, (e x).2 i = (e y).1
  refine ⟨?_, complete B, complete_tournament B, ?_⟩
  · have hn : n ≤ n*n+1 := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ k =>
        rw [Nat.mul_succ]
        omega
    have hp : 0 < m^n := Nat.pow_pos (show 0 < m by simp [m])
    change n ≤ m^(n+1)
    rw [pow_succ]
    exact hn.trans (Nat.le_mul_of_pos_left m hp)
  · intro E hE
    let a : Fin n ≃ E := (Finset.equivFinOfCardEq hE).symm
    let entries : Fin n × Fin n → Fin m := fun u => (e (a u.1).val).2 u.2
    have miss : ∃ c : Fin m, ∀ u, entries u ≠ c := by
      by_contra! bad
      have impossible := Fintype.card_le_of_surjective entries bad
      simp [m] at impossible
      omega
    obtain ⟨c, fresh⟩ := miss
    let x : Fin N := e.symm (c, fun i => (e (a i).val).1)
    have win : ∀ y ∈ E, complete B x y := by
      intro y hy
      obtain ⟨i, hi⟩ := a.surjective ⟨y, hy⟩
      left
      constructor
      · exact ⟨i, by simp [x, hi]⟩
      · rintro ⟨j, hj⟩
        apply fresh (i, j)
        simpa [entries, hi, x] using hj
    exact ⟨x, fun hx => (complete_tournament B).irrefl x (win x hx), win⟩

theorem f_upper_labels (n : ℕ) : f n ≤ (n*n+1)^(n+1) :=
  Nat.sInf_le (s := {N | Admits n N}) (labels n)

theorem f_spec (n : ℕ) : Admits n (f n) :=
  Nat.sInf_mem (s := {N | Admits n N}) ⟨_, labels n⟩

theorem extend {G : V → V → Prop} [Fintype V] {n : ℕ}
    (hn : n ≤ Fintype.card V) (hG : HasPropertyS G n)
    {E : Finset V} (le : E.card ≤ n) : ∃ x ∉ E, ∀ y ∈ E, G x y := by
  obtain ⟨T, hs, ht⟩ := Finset.exists_superset_card_eq le hn
  obtain ⟨x, hx, hw⟩ := hG T ht
  exact ⟨x, fun h => hx (hs h), fun y hy => hw y (hs hy)⟩

end Bounds902
