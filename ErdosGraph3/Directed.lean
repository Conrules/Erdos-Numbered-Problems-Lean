import ErdosGraph3.Independent
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Union

namespace Bounds112

variable {V : Type} (G : V → V → Prop)

def Independent (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G x y

def Triangle : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G x y ∧ G y z ∧ G x z

/-- The threshold predicate for the m=3 slice. Loops and opposite arcs are allowed. -/
def Forces (k N : ℕ) : Prop :=
  ∀ G : Fin N → Fin N → Prop,
    (∃ s : Finset (Fin N), k ≤ s.card ∧ Independent G s) ∨ Triangle G

theorem independent_limit (nt : ¬ Triangle G) (k : ℕ) (s : Finset V)
    (hi : ∀ t ⊆ s, Independent G t → t.card ≤ k) : s.card ≤ k*k + 2*k := by
  classical
  induction k generalizing s with
  | zero =>
    by_contra! h
    have hn : 0 < s.card := by omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hn
    have he := hi {x} (Finset.singleton_subset_iff.mpr hx) (by simp [Independent])
    simp at he
  | succ k ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x,hx⟩ := hne
      let o := (s.erase x).filter (fun y => G x y)
      let i := (s.erase x).filter (fun y => G y x)
      let c := (s.erase x).filter (fun y => ¬G x y ∧ ¬G y x)
      have ho : o.card ≤ k+1 := by
        apply hi o ((Finset.filter_subset ..).trans (Finset.erase_subset ..))
        intro y hy z hz hyz h
        obtain ⟨he,hxy⟩ := Finset.mem_filter.mp hy
        obtain ⟨hf,hxz⟩ := Finset.mem_filter.mp hz
        exact nt ⟨x,y,z,(Finset.mem_erase.mp he).1.symm,hyz,(Finset.mem_erase.mp hf).1.symm,hxy,h,hxz⟩
      have hi' : i.card ≤ k+1 := by
        apply hi i ((Finset.filter_subset ..).trans (Finset.erase_subset ..))
        intro y hy z hz hyz h
        obtain ⟨he,hyx⟩ := Finset.mem_filter.mp hy
        obtain ⟨hf,hzx⟩ := Finset.mem_filter.mp hz
        exact nt ⟨y,z,x,hyz,(Finset.mem_erase.mp hf).1,(Finset.mem_erase.mp he).1,h,hzx,hyx⟩
      have hc : c.card ≤ k*k+2*k := by
        apply ih
        intro t ht hti
        have htn : x ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (ht h)).1).1 rfl
        have hs : insert x t ⊆ s :=
          Finset.insert_subset hx (ht.trans ((Finset.filter_subset ..).trans (Finset.erase_subset ..)))
        have ht' : Independent G (insert x t) := by
          intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl|hu' <;> rcases Finset.mem_insert.mp hv with rfl|hv'
          · exact (huv rfl).elim
          · exact (Finset.mem_filter.mp (ht hv')).2.1
          · exact (Finset.mem_filter.mp (ht hu')).2.2
          · exact hti u hu' v hv' huv
        have he := hi _ hs ht'
        rwa [Finset.card_insert_of_notMem htn, Nat.add_le_add_iff_right] at he
      have hsub : s.erase x ⊆ o ∪ i ∪ c := by
        intro y hy
        simp only [o,i,c,Finset.mem_union,Finset.mem_filter,hy,true_and]
        by_cases hxy : G x y
        · exact Or.inl (Or.inl hxy)
        by_cases hyx : G y x
        · exact Or.inl (Or.inr hyx)
        exact Or.inr ⟨hxy,hyx⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (o ∪ i) c
      have h3 := Finset.card_union_le o i
      have h4 := Finset.card_erase_add_one hx
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    · have := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [this]

theorem exists_forcing (k : ℕ) : ∃ N, Forces k N := by
  refine ⟨k*k+2*k+1, ?_⟩
  intro G
  by_cases ht : Triangle G
  · exact Or.inr ht
  left
  by_contra h
  have hm := independent_limit G ht k Finset.univ (by
    intro s _ hs
    by_contra! he
    exact h ⟨s,he.le,hs⟩)
  simp at hm
  omega

noncomputable def dirRamsey3 (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_forcing k)

theorem threshold (k : ℕ) : Forces k (dirRamsey3 k) := by
  classical
  exact Nat.find_spec (exists_forcing k)

theorem least_threshold {k N : ℕ} (h : Forces k N) : dirRamsey3 k ≤ N := by
  classical
  exact Nat.find_min' (exists_forcing k) h

end Bounds112
