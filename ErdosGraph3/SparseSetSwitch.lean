import ErdosGraph3.SparseSetInsert

/-!
# One representative per incident edge

For each edge through v choose a second vertex u. Average the
insertion factor at the two states obtained by toggling u.
This makes every factor at least 1/4 when v is absent. Sparsity
makes the averaged factors insensitive to the other toggles.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

def site (v : X) (A : Finset X) : X :=
  if h : ∃ u ∈ A, u ≠ v then h.choose else v

lemma Sparse.site_ok (p : Sparse U H R) (h : A ∈ link H v) :
    site v A ∈ A ∧ site v A ≠ v := by
  have z : ∃ u ∈ A, u ≠ v := by
    by_contra! bad
    have t : A ⊆ {v} := fun u hu => mem_singleton.mpr (bad u hu)
    have j := card_le_card t
    rw [card_singleton] at j
    have := (p.small (mem_link.mp h).1).1
    omega
  rw [site,dif_pos z]
  exact z.choose_spec

lemma Sparse.outside (p : Sparse U H R) (h : A ∈ link H v) (g : B ∈ link H v)
    (ne : A ≠ B) : site v B ∉ A := by
  obtain ⟨a,b⟩ := p.site_ok h
  obtain ⟨c,d⟩ := p.site_ok g
  exact p.separate h g ne a b c d (mem_link.mp h).1 a

def avg (δ : ℝ) (H : Finset (Finset X)) (v : X) (A I : Finset X) :=
  let u := site v A
  let J := I.erase u
  let r := rate δ H u J
  (factor δ A J + r * factor δ A (insert u J)) / (1+r)

lemma avg_pair (δ : ℝ) (H : Finset (Finset X)) (v : X) (A I : Finset X) :
    avg δ H v A (insert (site v A) I) = avg δ H v A I := by
  simp [avg]

lemma Sparse.avg_far (p : Sparse U H R) (h : A ∈ link H v) (g : B ∈ link H v)
    (ne : A ≠ B) (δ : ℝ) (I : Finset X) :
    avg δ H v A (insert (site v B) I) = avg δ H v A I := by
  obtain ⟨a,b⟩ := p.site_ok h
  obtain ⟨c,d⟩ := p.site_ok g
  have m := p.outside h g ne
  have l : site v A ≠ site v B := ne_of_mem_of_not_mem a m
  have w : ∀ S ∈ H, site v A ∈ S → site v B ∉ S :=
    fun _ e => p.separate h g ne a b c d e
  simp only [avg,erase_insert_of_ne l.symm,rate_far w,factor_far m]
  rw [insert_comm (site v A) (site v B),factor_far m]

lemma Sparse.avg_bounds (p : Sparse U H R) (h : A ∈ link H v) (i : v ∉ I)
    (a : 0 ≤ δ) (b : δ ≤ 1/2) :
    1/4 ≤ avg δ H v A I ∧ avg δ H v A I ≤ 1 := by
  obtain ⟨u,n⟩ := p.site_ok h
  let J := I.erase (site v A)
  have card : 2 ≤ #(A \ J) := by
    have q : ({site v A,v} : Finset X) ⊆ A \ J := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff]
      exact ⟨⟨u,notMem_erase _ _⟩,(mem_link.mp h).2,fun m => i (mem_of_mem_erase m)⟩
    exact (card_pair n).symm.le.trans (card_le_card q)
  have k : δ ≤ 1 := by linarith
  have r := rate_nonneg δ H (site v A) J
  have f := rate_le_one a k H (site v A) J
  have z : 0 < 1 + rate δ H (site v A) J := by linarith
  dsimp only [avg]
  rw [le_div_iff₀ z,div_le_iff₀ z]
  constructor
  · linarith only [f,factor_high a b card,mul_nonneg r
      (factor_nonneg δ A (insert (site v A) J))]
  linarith only [factor_le_one a k A J,
    mul_le_mul_of_nonneg_left (factor_le_one a k A (insert (site v A) J)) r]

#print axioms Sparse.site_ok
#print axioms Sparse.avg_far
#print axioms Sparse.avg_bounds
end Bounds766.Occupancy
