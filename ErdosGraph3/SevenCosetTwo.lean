import ErdosGraph3.SevenCosetPrime
import ErdosGraph3.SevenDoubleWindow

/-!
# In characteristic two only one column per kernel element can lose a loop

A loop requires f(i²)=0. Squaring is injective, so there
are at most |ker f| choices for i. For a kernel of order two
this costs at most the order of the field in the degree sum.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {F R : Type*} [Field F] [AddCommGroup R] (f : F →+ R)
  {x y a b c d u v w : F × R}

lemma square_inj [CharP F 2] : Function.Injective (fun x : F => x*x) := by
  intro a b e
  change a*a = b*b at e
  rw [← sq,← sq] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact h
  rwa [CharTwo.neg_eq] at h

variable [Fintype F] [Fintype R] {q : ℕ}

lemma loops [CharP F 2] (e : Nat.card f.ker = 2) :
    #((univ : Finset (F × R)).filter (fun x => x.1*x.1 ∈ f.ker)) ≤
      2*Fintype.card R := by
  let S := (univ : Finset (F × R)).filter (fun x => x.1*x.1 ∈ f.ker)
  let g : S → f.ker × R := fun x =>
    (⟨x.val.1*x.val.1,(mem_filter.mp x.property).2⟩,x.val.2)
  have inj : Function.Injective g := by
    intro x y h
    have t : x.val.1*x.val.1 = y.val.1*y.val.1 := congrArg (fun z => z.1.val) h
    have u : x.val.2 = y.val.2 := congrArg (fun z : f.ker × R => z.2) h
    exact Subtype.ext (Prod.ext (square_inj t) u)
  have h := Fintype.card_le_of_injective g inj
  rwa [Fintype.card_coe,Fintype.card_prod,← Nat.card_eq_fintype_card (α := f.ker),e] at h

theorem two_size [CharP F 2] (e : Nat.card f.ker = 2)
    (b : ∀ a : R, a+a = 0) (v : Fintype.card F = 2*q) (w : Fintype.card R = q) :
    2*q^3 ≤ (polar f).edgeSet.ncard + q := by
  let S := (univ : Finset (F × R)).filter (fun x => x.1*x.1 ∈ f.ker)
  have h (x : F × R) (j : F) :
      (polar f).Adj x (reach f x j) ∨ (x ∈ S ∧ reach f x j = x) := by
    by_cases t : reach f x j = x
    · have p := potential f x j
      rw [t] at p
      exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,AddMonoidHom.mem_ker.mpr
        (Eq.trans p (b _))⟩,t⟩
    exact Or.inl ⟨Ne.symm t,potential f x j⟩
  have t := supply S (reach f) (reach_inj f) h
  have l : #S ≤ 2*Fintype.card R := loops f e
  rw [Fintype.card_prod,v,w] at t
  rw [w] at l
  linarith only [t,l]

theorem sparse_power [CharP F 2] (v : Fintype.card F = 2*q) :
    ∃ G : SimpleGraph (Fin (2*q^2)), FieldGraph.Sparse G ∧ 2*q^3 ≤ G.edgeSet.ncard+q := by
  let i := reduce 2 F
  have b (a : F ⧸ line 2 F) : a+a = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (line 2 F) a
    rw [← map_add,CharTwo.add_self_eq_zero,map_zero]
  have w := quotient_card 2 F v
  have t := two_size i (reduce_ker 2 F) b v w
  have s : FieldGraph.Sparse (polar i) := reduce_cap 2 F
  obtain ⟨G,h,u⟩ := s.extend (n := 2*q^2)
    (by rw [Fintype.card_prod,v,w,sq,mul_assoc])
  exact ⟨G,h,by rwa [u]⟩

#print axioms loops
#print axioms two_size
#print axioms sparse_power
end Bounds766.CosetGraph
