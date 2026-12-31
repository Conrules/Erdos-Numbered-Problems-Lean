import ErdosGraph3.SkewChoiceHalves

/-!
# Counting admissible samples for a fixed vertex

Taking t−w non-neighbours and w additional vertices ensures
that at most w edges join the chosen vertex to the sample.
-/

noncomputable section
namespace Bounds563.Select
open Finset SimpleGraph Real Bounds563
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

def samples (G : SimpleGraph V) (S : Finset V) (t w : ℕ) (x : V) :=
  (S.powersetCard t).filter fun T => x ∉ T ∧ #(near G x T) ≤ w

lemma recover (h : Disjoint P Q) (u : A ⊆ P) (v : B ⊆ Q) :
    (A ∪ B) ∩ P = A := by
  ext y
  rw [mem_inter,mem_union]
  exact ⟨fun i => i.1.elim id (fun l => (Finset.disjoint_left.mp h i.2 (v l)).elim),
    fun i => ⟨Or.inl i,u i⟩⟩

lemma union_inj (h : Disjoint P Q) (a b : ℕ) :
    Set.InjOn (fun r : Finset V × Finset V => r.1 ∪ r.2)
      ↑(P.powersetCard a ×ˢ Q.powersetCard b) := by
  rintro ⟨A,B⟩ i ⟨U,W⟩ j e
  change A ∪ B = U ∪ W at e
  obtain ⟨p,q⟩ := mem_product.mp i
  obtain ⟨u,v⟩ := mem_product.mp j
  have a := (mem_powersetCard.mp p).1
  have b := (mem_powersetCard.mp q).1
  have c := (mem_powersetCard.mp u).1
  have d := (mem_powersetCard.mp v).1
  apply Prod.ext
  · exact (recover h a b).symm.trans (by rw [e,recover h c d])
  exact (recover h.symm b a).symm.trans (by rw [union_comm B A,e,union_comm U W,recover h.symm d c])

theorem supply (i : x ∈ eligible G S) (p : w ≤ t) :
    (half #S).choose (t-w) * (half #S).choose w ≤ #(samples G S t w x) := by
  obtain ⟨P,Q,a,b,h,l,r,f⟩ := halves i
  have e : #(P.powersetCard (t-w) ×ˢ Q.powersetCard w) =
      (half #S).choose (t-w) * (half #S).choose w := by
    rw [card_product,card_powersetCard,card_powersetCard,l,r]
  rw [←e]
  refine card_le_card_of_injOn _ ?_ (union_inj h _ _)
  rintro ⟨A,B⟩ v
  obtain ⟨u,j⟩ := mem_product.mp v
  obtain ⟨g,c⟩ := mem_powersetCard.mp u
  obtain ⟨k,d⟩ := mem_powersetCard.mp j
  have m := union_subset (g.trans a) (k.trans b)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨m.trans (erase_subset _ _),?_⟩,?_,?_⟩
  · rw [card_union_of_disjoint (h.mono g k),c,d,Nat.sub_add_cancel p]
  · exact fun w => (mem_erase.mp (m w)).1 rfl
  refine (card_le_card (t := B) ?_).trans_eq d
  intro y l
  obtain ⟨z,o⟩ := mem_near.mp l
  exact (mem_union.mp z).resolve_left (fun i => f _ (g i) o)
#print axioms union_inj
#print axioms supply
end Bounds563.Select
