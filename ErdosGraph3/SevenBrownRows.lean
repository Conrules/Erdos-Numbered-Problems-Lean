import ErdosGraph3.SevenBrownGraph

/-!
# A general density condition forcing K₃,₃ in a bipartite pattern

Every triple on one side has total degree at most twice the
opposite order plus two. Averaging gives 6e ≤ (k+1)², including
the small-side exceptions. For the averaging step it suffices
to select two highest-degree vertices and any third vertex.
-/

noncomputable section
namespace Bounds766.Brown
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {A B : Finset V} {a b c : V} {n k m p l : ℕ}

omit [Fintype V] in
lemma three_at_max (f : V → ℕ) (h : 3 ≤ #A)
    (u : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, Apart a b c → f a+f b+f c ≤ m) :
    3*(∑ x ∈ A, f x) ≤ #A*m := by
  obtain ⟨a,ha,r⟩ := exists_max_image A f (card_pos.mp (by omega))
  have ca := card_erase_of_mem ha
  obtain ⟨b,hb,s⟩ := exists_max_image (A.erase a) f (card_pos.mp (by omega))
  have cb := card_erase_of_mem hb
  let T := (A.erase a).erase b
  have ht : 0 < #T := by unfold T; omega
  obtain ⟨c,hc⟩ := card_pos.mp ht
  have t (x : V) (hx : x ∈ T.erase c) : 3*f x ≤ m := by
    obtain ⟨xb,tx⟩ := mem_erase.mp (mem_erase.mp hx).2
    obtain ⟨xa,xA⟩ := mem_erase.mp tx
    obtain ⟨ba,bA⟩ := mem_erase.mp hb
    have := u a ha b bA x xA ⟨ba.symm,xa.symm,xb.symm⟩
    have := r x xA
    have := s x tx
    omega
  have w := sum_le_sum t
  rw [← Finset.mul_sum,sum_const,smul_eq_mul,card_erase_of_mem hc] at w
  have p : f a+f b+f c ≤ m := by
    obtain ⟨bc,t⟩ := mem_erase.mp hc
    obtain ⟨ac,cA⟩ := mem_erase.mp t
    obtain ⟨ba,bA⟩ := mem_erase.mp hb
    exact u a ha b bA c cA ⟨ba.symm,ac.symm,bc.symm⟩
  have q : #A = (#T-1)+3 := by unfold T; omega
  have d : (∑ x ∈ A, f x) = (∑ x ∈ T.erase c, f x) + f c + f b + f a := by
    rw [sum_erase_add _ _ hc]
    unfold T
    rw [sum_erase_add _ _ hb,sum_erase_add _ _ ha]
  rw [q,Nat.add_mul,d]
  omega

lemma three_row (s : No33 G) (u : ns G a ⊆ B) (v : ns G b ⊆ B)
    (w : ns G c ⊆ B) (q : Apart a b c) :
    D G a+D G b+D G c ≤ 2*(#B+1) := by
  have i := card_le_card (union_subset u v)
  have j := card_le_card (union_subset (inter_subset_left.trans u) w :
    (ns G a ∩ ns G b) ∪ ns G c ⊆ B)
  have h := s q
  unfold D
  unfold triple joint at h
  have t := card_union_add_card_inter (ns G a) (ns G b)
  have r := card_union_add_card_inter (ns G a ∩ ns G b) (ns G c)
  omega

lemma bip_count (p : G.IsBipartiteWith A B) : ∑ x ∈ A, D G x = G.edgeSet.ncard := by
  simp_rw [degree_eq,isBipartiteWith_sum_degrees_eq_card_edges p]
  rw [← Set.ncard_coe_finset,coe_edgeFinset]

theorem No33.side (s : No33 G) (p : G.IsBipartiteWith A B) :
    6*G.edgeSet.ncard ≤ (#A+#B+1)^2 := by
  have fit : ∀ x ∈ A, ns G x ⊆ B := fun _ hx _ hy =>
    isBipartiteWith_neighborSet_subset p hx (mem_ns.mp hy)
  rw [← bip_count p]
  by_cases n : 3 ≤ #A
  · have t := three_at_max (D G) n fun _ ha _ hb _ hc =>
      three_row s (fit _ ha) (fit _ hb) (fit _ hc)
    rcases le_total #A (#B+1) with h|h <;> nlinarith
  have b := sum_le_sum (s := A) fun x hx => card_le_card (fit x hx)
  rw [sum_const,smul_eq_mul] at b
  unfold D
  rcases (show #A = 0 ∨ #A = 1 ∨ #A = 2 by omega) with h|h|h
  · rw [h] at b ⊢
    nlinarith
  · rw [h] at b ⊢
    rcases le_total #B 1 with r|r <;> nlinarith
  rw [h] at b ⊢
  rcases le_total #B 3 with r|r <;> nlinarith

theorem No33.total (s : No33 G) (p : G.IsBipartite) :
    6*G.edgeSet.ncard ≤ (Fintype.card V+1)^2 := by
  obtain ⟨S,w⟩ := bipartition p
  have u := s.side w
  rwa [card_add_card_compl] at u

#print axioms three_at_max
#print axioms three_row
#print axioms No33.side
#print axioms No33.total
end Bounds766.Brown
