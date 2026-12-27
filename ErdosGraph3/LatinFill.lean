import ErdosGraph3.LatinRobust

/-!
# Putting the missing star on the diagonal

Omit a vertex p and temporarily give each x the diagonal colour
of xp. Every colour has exactly d positions in every remaining
row. The two axes now use the same pools.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical

variable {V : Type*} {c : V → V → I} {d : ℕ} {U : I → Finset V} {p : V}

def fill (c : V → V → I) (p x y : V) := if x = y then c x p else c x y

def entries (b : V → V → I) (U : I → Finset V) : Counts :=
  fun i j a => ∑ x ∈ U i, ∑ y ∈ U j, if b x y = a then 1 else 0

def diff (b : V → V → I) (x y : V) (a : I) : ℕ := if b x y = a then 0 else 1

theorem cell_cost (u : Groups U d) (b : V → V → I) (L : I → I → I) (i j : I) :
    gap (d^2) (entries b U) L i j =
      ∑ x ∈ U i, ∑ y ∈ U j, diff b x y (L i j) := by
  have a (x y : V) (k : I) : (if b x y = k then 1 else 0) + diff b x y k = 1 := by
    unfold diff; split <;> rfl
  have e : entries b U i j (L i j) + (∑ x ∈ U i, ∑ y ∈ U j, diff b x y (L i j)) = d^2 := by
    simp only [entries,← sum_add_distrib,a,sum_const,smul_eq_mul,mul_one,u.size,sq]
  unfold gap
  omega

variable [Fintype V]

structure Around (U : I → Finset V) (p : V) (d : ℕ) : Prop extends Groups U d where
  cover : univ.biUnion U = univ.erase p

theorem Around.avoid (u : Around U p d) {i : I} {x : V} (hx : x ∈ U i) : x ≠ p := by
  have a : x ∈ univ.biUnion U := mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  rw [u.cover] at a
  exact (mem_erase.mp a).1

theorem Around.sum (u : Around U p d) (F : V → ℕ) :
    (∑ i, ∑ x ∈ U i, F x) = ∑ x ∈ univ.erase p, F x := by
  rw [← sum_biUnion u.separate,u.cover]

theorem fill_symm (h : Balanced c d) (p x y : V) : fill c p x y = fill c p y x := by
  by_cases e : x = y
  · subst y; rfl
  simp [fill,e,Ne.symm e,h.symm x y]

private theorem fill_degree (h : Balanced c d) {x : V} (ne : x ≠ p) (a : I) :
    (∑ y ∈ univ.erase p, if fill c p x y = a then (1:ℕ) else 0) = d := by
  let f := fun y => if x ≠ y ∧ c x y = a then (1:ℕ) else 0
  have eq (y) : (if fill c p x y = a then (1:ℕ) else 0) =
      f y + if x = y then f p else 0 := by
    by_cases e : x = y
    · subst y; simp [fill,f,ne]
    simp [fill,f,e]
  simp only [eq,sum_add_distrib,sum_ite_eq,if_pos (mem_erase.mpr ⟨ne,mem_univ _⟩)]
  rw [sum_erase_add _ _ (mem_univ p)]
  unfold f
  rw [sum_boole,Nat.cast_id]
  convert h.degree x a using 3

theorem fill_margins (h : Balanced c d) (u : Around U p d) :
    Margins (d^2) 0 (entries (fill c p) U) := by
  have row (i a : I) : ∑ j, entries (fill c p) U i j a = d^2 := by
    unfold entries
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ U i, d := sum_congr rfl fun x hx => by
        rw [u.sum]
        exact fill_degree h (u.avoid hx) a
      _ = d^2 := by rw [sum_const,smul_eq_mul,u.size,sq]
  have flip (i j a) : entries (fill c p) U i j a = entries (fill c p) U j i a := by
    unfold entries
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [fill_symm h p y x]
  constructor
  · intro i a; simp only [row,add_zero,le_refl,and_self]
  intro j a
  simp only [flip _ j,row,add_zero,le_refl,and_self]

#print axioms fill_margins
end Bounds811.Latin
