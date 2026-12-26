import ErdosGraph3.StarGap

/-!
# Transfer of finite lower-bound examples to Erdős 552 and 85

A four-cycle-free graph of order N and minimum degree d
gives a lower bound of N+1 against a star with N-d leaves.
The transfer works on any nonempty finite vertex type. The
proof also checks nonemptiness in the two definitions by infima.
-/

noncomputable section
namespace Bounds552
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n N d : ℕ}

theorem star_degree (h : completeBipartiteGraph (Fin 1) (Fin n) ⊑ G) :
    ∃ x, n ≤ G.degree x := by
  obtain ⟨f⟩ := h
  let x := f (.inl 0)
  let g : Fin n → G.neighborSet x := fun i =>
    ⟨f (.inr i),f.toHom.map_rel' (show (completeBipartiteGraph (Fin 1) (Fin n)).Adj
      (.inl 0) (.inr i) by simp [completeBipartiteGraph])⟩
  have inj : Function.Injective g := fun i j e => Sum.inr.inj (f.injective (congrArg Subtype.val e))
  refine ⟨x,?_⟩
  simpa only [Fintype.card_fin,card_neighborSet_eq_degree] using Fintype.card_le_of_injective g inj

theorem ramsey_attained (n : ℕ) (G : SimpleGraph (Fin (ramsey n))) :
    cycleGraph 4 ⊑ G ∨ completeBipartiteGraph (Fin 1) (Fin n) ⊑ Gᶜ := by
  let S : Set ℕ := {k | ∀ H : SimpleGraph (Fin k),
    cycleGraph 4 ⊑ H ∨ completeBipartiteGraph (Fin 1) (Fin n) ⊑ Hᶜ}
  have ne : S.Nonempty := by
    refine ⟨n+(n+3),?_⟩
    intro H
    by_contra h
    obtain ⟨no,sm⟩ := not_or.mp h
    let x : Fin (n+(n+3)) := ⟨0, by omega⟩
    have dg := degree_of_no_star (G := H) (d := n+3) (Fintype.card_fin _) sm
    have a : H.degree x * (n+2) ≤ #(reach H x) := by
      rw [(thin_of_no_cycle no).sum_paths,← card_neighborFinset_eq_degree H x,
        ← smul_eq_mul,← sum_const]
      exact sum_le_sum fun y _ => by have := dg y; omega
    have b := partition H x
    rw [Fintype.card_fin] at b
    nlinarith [Nat.mul_le_mul_right (n+2) (dg x)]
  exact Nat.sInf_mem ne G

theorem ramsey_lower (sz : Fintype.card V = n+d) (thin : Thin G)
    (deg : ∀ x, d ≤ G.degree x) : n+d+1 ≤ ramsey n := by
  by_contra! small
  have k : Fintype.card (Fin (ramsey n)) ≤ Fintype.card V := by
    rw [Fintype.card_fin,sz]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le k
  let H := G.comap f
  rcases ramsey_attained n H with h|h
  · have sub : H ⊑ G := ⟨⟨⟨f,fun a => a⟩,f.injective⟩⟩
    exact thin.no_cycle (h.trans sub)
  · have sub : Hᶜ ⊑ Gᶜ := by
      refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
      intro x y p
      exact ⟨f.injective.ne p.1,p.2⟩
    obtain ⟨x,hx⟩ := star_degree (h.trans sub)
    have a := G.degree_compl x
    have b := deg x
    have pos := G.degree_lt_card_verts x
    omega

theorem force4_lower (sz : Fintype.card V = N) (pos : 0 < N)
    (thin : Thin G) (deg : ∀ x, d ≤ G.degree x) : d+1 ≤ force4 N := by
  have : Nonempty (Fin N) := ⟨⟨0,pos⟩⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (sz.symm ▸ pos)
  let S : Set ℕ := {k | ∀ H : SimpleGraph (Fin N), H.minDegree ≥ k → cycleGraph 4 ⊑ H}
  have ne : S.Nonempty := by
    refine ⟨N,?_⟩
    intro H h
    have a := H.minDegree_lt_card
    rw [Fintype.card_fin] at a
    exact False.elim (not_le.mpr a h)
  let e := (Fintype.equivFinOfCardEq sz).symm
  let H := G.comap e
  let i : H ≃g G := ⟨e,Iff.rfl⟩
  have hb (K : SimpleGraph (Fin N)) (j : K ≃g G) : d ≤ K.minDegree := by
    rw [j.minDegree_eq]
    exact G.le_minDegree_of_forall_le_degree d deg
  by_contra! small
  have t : force4 N ≤ d := by omega
  exact thin.no_cycle ((Nat.sInf_mem ne H (t.trans (hb H i))).trans ⟨i.toEmbedding.toCopy⟩)

#print axioms ramsey_lower
#print axioms force4_lower
end Bounds552
