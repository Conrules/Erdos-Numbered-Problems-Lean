import ErdosGraph3.BipartiteCompletion

/-!
# A multicolour upper bound for Erdős 558

For k >= 3 and 1 <= t < k we prove

    R_k(K(2,t+1)) <= t k^2 + k.

The extremal statement is stronger. For n=k(tk+1), every graph on n
vertices with twice its number of edges at least (n-1)(tk+1)
contains K(2,t+1). The argument combines an integral second
moment on a subset, the degree-class analysis, and the
completion and trace obstruction of BipartiteCompletion.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}

theorem biclique (G : SimpleGraph V) [DecidableRel G.Adj] (ne : x ≠ y)
    (h : t+1 ≤ co G x y) : completeBipartiteGraph (Fin 2) (Fin (t+1)) ⊑ G := by
  let S := G.neighborFinset x ∩ G.neighborFinset y
  have q : Fintype.card (Fin (t+1)) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le q
  let l (i : Fin 2) := if i = 0 then x else y
  have a (i : Fin 2) (j : Fin (t+1)) : G.Adj (l i) (e j).val := by
    have b := mem_inter.mp (e j).property
    unfold l
    split
    · exact (G.mem_neighborFinset _ _).mp b.1
    · exact (G.mem_neighborFinset _ _).mp b.2
  let f : Fin 2 ⊕ Fin (t+1) → V := Sum.elim l (fun j => (e j).val)
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) z
    · fin_cases i <;> fin_cases j <;> simp [f,l,ne,ne.symm] at z ⊢
    · exact ((a i j).ne z).elim
    · exact ((a j i).ne z.symm).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext z))
  have hom : ∀ ⦃i j⦄, (completeBipartiteGraph (Fin 2) (Fin (t+1))).Adj i j →
      G.Adj (f i) (f j) := by
    rintro (i|i) (j|j) g
    · simp [completeBipartiteGraph] at g
    · exact a i j
    · exact (a j i).symm
    · simp [completeBipartiteGraph] at g
  exact ⟨⟨⟨f,fun u => hom u⟩,inj⟩⟩

theorem force_edges (large : 2 ≤ m) (pos : 0 < t) (range : t ≤ m) (spread : t < t*m)
    (n : Fintype.card V = size m t)
    (deg : size m t * top m t ≤ (∑ x, G.degree x) + top m t) :
    completeBipartiteGraph (Fin 2) (Fin (t+1)) ⊑ G := by
  by_contra no
  have h : Dense G m t := ⟨large,pos,spread,n,deg,
    fun x y ne => Nat.le_of_not_lt fun v => no (biclique G ne v)⟩
  exact h.impossible range

theorem sharp55 (G : SimpleGraph (Fin 55)) [DecidableRel G.Adj]
    (e : 297 ≤ #G.edgeFinset) : completeBipartiteGraph (Fin 2) (Fin 3) ⊑ G := by
  apply force_edges (m := 4) (t := 2) (by decide) (by decide) (by decide) (by decide)
    (by rw [Fintype.card_fin]; decide)
  rw [G.sum_degrees_eq_twice_card_edges]
  change 55*11 ≤ 2*#G.edgeFinset + 11
  omega

variable {k N : ℕ}

theorem labels_at (C : TopEdgeLabeling (Fin N) (Fin k)) (x : Fin N) :
    (∑ i, (C.labelGraph i).degree x) + 1 = N := by
  have e (y : Fin N) : (∑ i, if (C.labelGraph i).Adj x y then 1 else 0) +
      (if x = y then 1 else 0) = (1:ℕ) := by
    by_cases u : x = y
    · subst y
      simp
    · simp only [TopEdgeLabeling.labelGraph_adj,exists_prop_of_true u,if_neg u,add_zero]
      simp
  have f (i : Fin k) : (C.labelGraph i).degree x =
      ∑ y, if (C.labelGraph i).Adj x y then 1 else 0 := by
    rw [← hit_sum]
    simp [hit]
  have a := sum_congr (s₁ := univ) rfl (fun y _ => e y)
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at a
  simp_rw [f]
  rw [sum_comm]
  exact a

theorem labels_total (C : TopEdgeLabeling (Fin N) (Fin k)) :
    (∑ i, ∑ x, (C.labelGraph i).degree x) + N = N*N := by
  have a := sum_congr (s₁ := univ) rfl (fun x _ => labels_at C x)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    smul_eq_mul,mul_one] at a
  rw [sum_comm]
  exact a

theorem multicolour (large : 2 ≤ m) (pos : 0 < t) (range : t ≤ m) (spread : t < t*m) :
    Forces (m+1) 2 (t+1) (size m t) := by
  intro C
  by_contra no
  have l (i : Fin (m+1)) (_ : i ∈ univ) :
      (∑ x, (C.labelGraph i).degree x) + top m t < size m t * top m t :=
    lt_of_not_ge fun d => no ⟨i,force_edges large pos range spread (Fintype.card_fin _) d⟩
  have a := sum_lt_sum_of_nonempty univ_nonempty l
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at a
  have e := labels_total C
  unfold size at *
  linarith only [a,e]

end Bounds558.Extremal

namespace Bounds558
open Extremal
variable {k t : ℕ}

theorem upper_all (hk : 3 ≤ k) (ht : 1 ≤ t) (r : t < k) :
    Forces k 2 (t+1) (t*k^2+k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have large : 2 ≤ m := by omega
  have spread : t < t*m := by nlinarith
  rw [show t*(m+1)^2+(m+1) = size m t by unfold size top; ring]
  exact multicolour large (by omega) (by omega) spread

theorem upper (hk : 4 ≤ k) (ht : 2 ≤ t) (r : t < k) :
    Forces k 2 (t+1) (t*k^2+k) :=
  upper_all (by omega) (by omega) r

theorem three_upper : Forces 3 2 3 21 :=
  upper_all (k := 3) (t := 2) (by decide) (by decide) (by decide)

theorem c4_upper (hk : 3 ≤ k) : Forces k 2 2 (k^2+k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show (m+1)^2+(m+1) = size m 1 by unfold size top; ring]
  exact multicolour (m := m) (t := 1) (by omega) (by decide) (by omega) (by omega)

theorem erdos558_five_upper : Forces 5 2 3 55 :=
  upper (k := 5) (t := 2) (by decide) (by decide) (by decide)

#print axioms Extremal.sharp55
#print axioms upper_all
#print axioms upper
#print axioms three_upper
#print axioms c4_upper
#print axioms erdos558_five_upper
end Bounds558
