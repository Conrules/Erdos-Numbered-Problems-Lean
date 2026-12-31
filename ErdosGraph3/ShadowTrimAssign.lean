import ErdosGraph3.ShadowTrimTicket

/-!
# At most d vertices per edge suffice

For each ticket remove its common point from the
assigned endpoint. At most one point survives in
each pairwise intersection.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

variable [Fintype V]

lemma allocation (a : ∀ e ∈ H, load H e ≤ 2*d) :
    ∃ f : Ticket H → Finset V × ℕ, Function.Injective f ∧
    ∀ t, (f t).1 ∈ ends t ∧ (f t).2 < d := by
  refine allocate ends_size ?_
  intro S e
  by_cases p : e ∈ H
  · exact (incidence_bound S e).trans (a e p)
  · have w : S.filter (fun t => e ∈ ends t) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t q
      obtain ⟨g,i,j,k,_,u,_⟩ := t.property
      have b := (mem_filter.mp q).2
      rw [ends,u,mem_insert,mem_singleton] at b
      exact p (b.elim (fun l => l.symm ▸ i) (fun l => l.symm ▸ k))
    simp [w]

def cut (R : Ticket H → Finset V × ℕ) (e : Finset V) :=
  (univ.filter (fun t => (R t).1 = e)).image (fun t => t.val.2)

lemma cut_size {R : Ticket H → Finset V × ℕ} (p : Function.Injective R)
    (q : ∀ t, (R t).1 ∈ ends t ∧ (R t).2 < d) (e : Finset V) : #(cut R e) ≤ d := by
  have u : #(univ.filter (fun t => (R t).1 = e)) ≤ #(range d) := by
    refine card_le_card_of_injOn (fun t => (R t).2) (fun t _ => mem_range.mpr (q t).2) ?_
    intro t m s l h
    exact p (Prod.ext ((mem_filter.mp m).2.trans (mem_filter.mp l).2.symm) h)
  rw [card_range] at u
  exact card_image_le.trans u

lemma cut_linear {R : Ticket H → Finset V × ℕ}
    (q : ∀ t, (R t).1 ∈ ends t ∧ (R t).2 < d) (m : e ∈ H) (i : f ∈ H) (w : e ≠ f) :
    #((e \ cut R e) ∩ (f \ cut R f)) ≤ 1 := by
  have y : (e \ cut R e) ∩ (f \ cut R f) ⊆ (e ∩ f) \ strip (e ∩ f) := by
    intro x l
    obtain ⟨g,j⟩ := mem_inter.mp l
    obtain ⟨a,b⟩ := mem_sdiff.mp g
    obtain ⟨u,v⟩ := mem_sdiff.mp j
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,u⟩,fun h => ?_⟩
    let t : Ticket H := ⟨({e,f},x),e,m,f,i,w,rfl,h⟩
    have z : (R t).1 ∈ ({e,f} : Finset (Finset V)) := (q t).1
    have c : x ∈ cut R (R t).1 :=
      mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    rw [mem_insert,mem_singleton] at z
    rcases z with z|z
    · exact b (z ▸ c)
    · exact v (z ▸ c)
  refine (card_le_card y).trans ?_
  have l := card_sdiff_add_card_eq_card (strip_sub (e ∩ f))
  rw [strip_card] at l
  omega

#print axioms allocation
#print axioms cut_size
#print axioms cut_linear
end Bounds1178.Trim
