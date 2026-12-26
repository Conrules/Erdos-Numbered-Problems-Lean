import ErdosGraph3.Books

/-!
# The extremal function and the two consecutive thresholds in problem 600
-/

noncomputable section
namespace Bounds600
open SimpleGraph Finset
variable {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {r s n m : ℕ}

theorem edge_cap (G : SimpleGraph V) :
    #(edges G) ≤ (Fintype.card V).choose 2 := by
  classical
  rw [edges_eq]
  exact card_edgeFinset_le_card_choose_two

theorem Valid.mono (v : Valid G r) (le : r ≤ s) : Valid G s :=
  fun e h => ⟨(v e h).1, (v e h).2.trans_le le⟩

theorem Valid.relabel (v : Valid G r) (f : W ≃ V) : Valid (G.comap f) r := by
  refine valid_iff.mpr ?_
  intro x y adj
  have eq : #(common (G.comap f) x y) = #(common G (f x) (f y)) := by
    apply card_equiv f
    intro z
    rw [common_mem,common_mem]
    rfl
  rw [eq]
  exact valid_iff.mp v adj

def F (n r : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => ∃ G : SimpleGraph (Fin n), Valid G r ∧ #(edges G) = m)
    (n.choose 2)

theorem extremizer (n r : ℕ) : ∃ G : SimpleGraph (Fin n), Valid G r ∧ #(edges G) = F n r := by
  classical
  have v : Valid (⊥ : SimpleGraph (Fin n)) r := by simp [valid_iff]
  have sz : #(edges (⊥ : SimpleGraph (Fin n))) = 0 := by rw [edges_eq]; simp
  exact @Nat.findGreatest_spec _
    (fun m => ∃ G : SimpleGraph (Fin n), Valid G r ∧ #(edges G) = m)
    _ _ (Nat.zero_le _) ⟨⊥,v,sz⟩

theorem Valid.bound_fin {G : SimpleGraph (Fin n)} (v : Valid G r) : #(edges G) ≤ F n r := by
  classical
  unfold F
  exact Nat.le_findGreatest (by simpa using edge_cap G) ⟨G,v,rfl⟩

theorem Valid.bound (v : Valid G r) : #(edges G) ≤ F (Fintype.card V) r := by
  classical
  let f := (Fintype.equivFin V).symm
  let e : G.comap f ≃g G := ⟨f,Iff.rfl⟩
  have eq : #(edges (G.comap f)) = #(edges G) := by
    rw [edges_eq,edges_eq]
    exact e.card_edgeFinset_eq
  rw [← eq]
  exact (v.relabel f).bound_fin

theorem F_mono (n : ℕ) : Monotone (F n) := by
  intro r s le
  obtain ⟨G,v,sz⟩ := extremizer n r
  exact sz.ge.trans (v.mono le).bound_fin

theorem F_cap (n r : ℕ) : F n r ≤ n.choose 2 := by
  obtain ⟨G,_,sz⟩ := extremizer n r
  rw [← sz]
  simpa using edge_cap G

def Forces (n m r : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), m ≤ #(edges G) →
    (∀ e ∈ edges G, (pages G e).Nonempty) → ∃ e ∈ edges G, r ≤ #(pages G e)

def threshold (n r : ℕ) : ℕ := sInf {m | Forces n m r}

theorem forces_iff : Forces n m r ↔ F n r < m := by
  constructor
  · intro h
    obtain ⟨G,v,sz⟩ := extremizer n r
    by_contra! b
    obtain ⟨e,he,large⟩ := h G (b.trans_eq sz.symm) (fun e he => card_pos.mp (v e he).1)
    exact (v e he).2.not_ge large
  · intro h G ge allP
    by_contra! missing
    have v : Valid G r := fun e he => ⟨card_pos.mpr (allP e he),missing e he⟩
    exact h.not_ge (ge.trans v.bound_fin)

theorem threshold_eq (n r : ℕ) : threshold n r = F n r + 1 := by
  unfold threshold
  have h : F n r + 1 ∈ {m | Forces n m r} := forces_iff.mpr (Nat.lt_succ_self _)
  exact le_antisymm (Nat.sInf_le h) (forces_iff.mp (Nat.sInf_mem ⟨_,h⟩))

def gap (n r : ℕ) := threshold n (r+1) - threshold n r

theorem gap_eq (n r : ℕ) : gap n r = F n (r+1) - F n r := by
  simp [gap,threshold_eq]

theorem add_gap (n r : ℕ) : F n r + gap n r = F n (r+1) := by
  rw [gap_eq,Nat.add_sub_of_le (F_mono n (Nat.le_succ _))]

#print axioms threshold_eq
end Bounds600
