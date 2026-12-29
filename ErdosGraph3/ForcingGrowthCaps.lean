import ErdosGraph3.SevenCosetPadding

/-!
# Two thresholds for bipartite patterns

Average the pair or triple degree inequalities separately in
both colour classes. Adding them gives e ≤ k(k+2)/8 without
a four-cycle and e ≤ k(k+2)/6 without K₃,₃, for k at least
four and six respectively.
-/

noncomputable section
namespace Bounds766.Growth
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {A B : Finset V} {n k m l p t : ℕ}

lemma side_small (w : G.IsBipartiteWith A B) : G.edgeSet.ncard ≤ #A*#B := by
  have fit : ∀ x ∈ A, ns G x ⊆ B := fun _ hx _ hy =>
    isBipartiteWith_neighborSet_subset w hx (mem_ns.mp hy)
  rw [← bip_count w]
  exact (sum_le_sum (fun a ha => card_le_card (fit a ha))).trans_eq
    (by rw [sum_const,smul_eq_mul])

omit [Fintype V] in
lemma two_at_max (f : V → ℕ) (h : 2 ≤ #A)
    (u : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → f a+f b ≤ m) :
    2*(∑ x ∈ A, f x) ≤ #A*m := by
  obtain ⟨a,ha,r⟩ := exists_max_image A f (card_pos.mp (by omega))
  have ca := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(A.erase a) by omega)
  have cb := card_erase_of_mem hb
  have t (x : V) (hx : x ∈ (A.erase a).erase b) : 2*f x ≤ m := by
    obtain ⟨xa,xA⟩ := mem_erase.mp (mem_erase.mp hx).2
    have := u a ha x xA xa.symm
    have := r x xA
    omega
  have w := sum_le_sum t
  rw [← Finset.mul_sum,sum_const,smul_eq_mul] at w
  have p := u a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
  have q : #A = #((A.erase a).erase b)+2 := by omega
  have d : (∑ x ∈ A, f x) = (∑ x ∈ (A.erase a).erase b, f x) + f b + f a := by
    rw [sum_erase_add _ _ hb,sum_erase_add _ _ ha]
  rw [q,Nat.add_mul,d]
  omega

lemma side_two (s : PairCap G 1) (w : G.IsBipartiteWith A B) (p : 2 ≤ #A) :
    2*G.edgeSet.ncard ≤ #A*(#B+1) := by
  have fit : ∀ x ∈ A, ns G x ⊆ B := fun _ hx _ hy =>
    isBipartiteWith_neighborSet_subset w hx (mem_ns.mp hy)
  rw [← bip_count w]
  apply two_at_max _ p
  intro a ha b hb ab
  exact (bounds_pair (fit a ha) (fit b hb)).trans (Nat.add_le_add_left (s ab) _)

lemma side_three (s : No33 G) (w : G.IsBipartiteWith A B) (p : 3 ≤ #A) :
    3*G.edgeSet.ncard ≤ #A*(2*(#B+1)) := by
  have fit : ∀ x ∈ A, ns G x ⊆ B := fun _ hx _ hy =>
    isBipartiteWith_neighborSet_subset w hx (mem_ns.mp hy)
  rw [← bip_count w]
  exact three_at_max _ p fun _ ha _ hb _ hc =>
    three_row s (fit _ ha) (fit _ hb) (fit _ hc)

lemma square_bound (s : PairCap G 1) (w : G.IsBipartiteWith A B)
    (p : #A ≤ #B) (h : 4 ≤ #A+#B) :
    8*G.edgeSet.ncard ≤ (#A+#B)^2 + 2*(#A+#B) := by
  by_cases a : 2 ≤ #A
  · have r := side_two s w a
    have t := side_two s w.symm (a.trans p)
    nlinarith
  have t := side_small w
  rcases (show #A = 0 ∨ #A = 1 by omega) with v|v <;>
    rw [v] at t h ⊢ <;> nlinarith

lemma cube_bound (s : No33 G) (w : G.IsBipartiteWith A B)
    (p : #A ≤ #B) (h : 6 ≤ #A+#B) :
    6*G.edgeSet.ncard ≤ (#A+#B)^2 + 2*(#A+#B) := by
  by_cases a : 3 ≤ #A
  · have r := side_three s w a
    have t := side_three s w.symm (a.trans p)
    nlinarith
  have t := side_small w
  rcases (show #A = 0 ∨ #A = 1 ∨ #A = 2 by omega) with v|v|v <;>
    rw [v] at t h ⊢ <;> nlinarith

theorem bipartite_pair (s : PairCap G 1) (p : G.IsBipartite) (h : 4 ≤ Fintype.card V) :
    8*G.edgeSet.ncard ≤ (Fintype.card V)^2+2*Fintype.card V := by
  obtain ⟨A,w⟩ := bipartition p
  have e := card_add_card_compl A
  rcases le_total #A #(Aᶜ) with u|u
  · rw [← e]
    exact square_bound s w u (by omega)
  rw [← e,add_comm #A]
  exact square_bound s w.symm u (by omega)

theorem bipartite_triple (s : No33 G) (p : G.IsBipartite) (h : 6 ≤ Fintype.card V) :
    6*G.edgeSet.ncard ≤ (Fintype.card V)^2+2*Fintype.card V := by
  obtain ⟨A,w⟩ := bipartition p
  have e := card_add_card_compl A
  rcases le_total #A #(Aᶜ) with u|u
  · rw [← e]
    exact cube_bound s w u (by omega)
  rw [← e,add_comm #A]
  exact cube_bound s w.symm u (by omega)

#print axioms two_at_max
#print axioms bipartite_pair
#print axioms bipartite_triple
end Bounds766.Growth
