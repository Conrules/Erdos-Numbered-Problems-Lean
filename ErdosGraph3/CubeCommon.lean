import ErdosGraph3.CubeRefine
import ErdosGraph3.CubeDiscard

/-!
# Finding a common small projection for many neighbors

If each neighbor uses at most r parity queries, its completed
mask space has at most 2^r elements. Repeatedly selecting
one shared new mask costs at most a factor N⁴+1 per query.
The final approximation is in squared mean.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V W : Type*} [LinearOrder V] [Fintype V] {u : Finset V → ℝ}
  {J : Finset W} {P : Finset (Finset V)} {K N m : ℕ}

theorem common_space (A : W → Finset (Finset V)) (b : ∀ x, u x^2 ≤ 1)
    (p : ClosedMasks P) (h : ∀ j ∈ J, ClosedMasks (A j) ∧ P ⊆ A j ∧ (A j).card ≤ K)
    (r : ℕ) (cap : K ≤ 2^r*P.card) (g : (N^4+1)^r*m < J.card) :
    ∃ U ⊆ J, m < U.card ∧ ∃ R, ClosedMasks R ∧
      ∀ j ∈ U, R ⊆ A j ∧ (N : ℝ)^4 * tailEnergy u R (A j) ≤ 1 := by
  induction r generalizing J P with
  | zero =>
    simp only [pow_zero,one_mul] at cap g
    refine ⟨J,Subset.rfl,g,P,p,?_⟩
    intro j hj
    obtain ⟨_,s,d⟩ := h j hj
    refine ⟨s,?_⟩
    have e := eq_of_subset_of_card_le s (d.trans cap)
    simp [e,tailEnergy]
  | succ r ih =>
    rw [pow_succ',mul_assoc] at g
    rcases energy_step J A P b g with l|⟨S,a,t⟩
    · have v : 1 ≤ (N^4+1)^r := one_le_pow₀ (Nat.le_add_left _ _)
      have w : m ≤ (N^4+1)^r*m := by simpa using Nat.mul_le_mul_right m v
      refine ⟨_,filter_subset _ _,w.trans_lt l,P,p,?_⟩
      intro j hj
      exact ⟨(h _ (mem_filter.mp hj).1).2.1,(mem_filter.mp hj).2⟩
    · have d : K ≤ 2^r * (extend P S).card := by
        rw [p.extend_card a,← mul_assoc,← pow_succ]
        exact cap
      have e (j : W) (hj : j ∈ J.filter fun j => S ∈ A j) :
          ClosedMasks (A j) ∧ extend P S ⊆ A j ∧ (A j).card ≤ K := by
        obtain ⟨z,c⟩ := mem_filter.mp hj
        obtain ⟨l,y,w⟩ := h _ z
        exact ⟨l,l.contains y c,w⟩
      obtain ⟨U,v,y,z⟩ := ih (p.extend S) e d t
      exact ⟨U,v.trans (filter_subset _ _),y,z⟩

theorem common_panel {r : ℕ} (A : W → Finset (Finset V)) (b : ∀ x, u x^2 ≤ 1)
    (h : ∀ j ∈ J, ClosedMasks (A j) ∧ (A j).card ≤ 2^r)
    (g : (N^4+1)^r*m < J.card) :
    ∃ U ⊆ J, m < U.card ∧ ∃ R, ClosedMasks R ∧
      ∀ j ∈ U, R ⊆ A j ∧ (N : ℝ)^4 * tailEnergy u R (A j) ≤ 1 := by
  apply common_space (K := 2^r) A b (masks_unit V) _ r (by simp) g
  exact fun j hj => ⟨(h _ hj).1,singleton_subset_iff.mpr (h _ hj).1.unit,(h _ hj).2⟩

theorem common_cut {r : ℕ} {I : Finset V} {i : V} {f : Rules V}
    (big : (N^4+1)^r*m < I.card)
    (pairs : ∀ j ∈ I, ∃ L, LowCross N (2^r) f i j L) (X : Finset V → Prop) :
    ∃ U ⊆ I, m < U.card ∧ ∃ R, ClosedMasks R ∧
      ∀ j ∈ U, ∃ L, LowCross N (2^r) f i j L ∧ R ⊆ L ∧
        (N : ℝ)^4 * tailEnergy (restricted X f i) R L ≤ 1 := by
  let A (j : V) := if a : j ∈ I then Classical.choose (pairs j a) else ∅
  have p (j : V) (hj : j ∈ I) : LowCross N (2^r) f i j (A j) := by
    dsimp only [A]
    rw [dif_pos hj]
    exact Classical.choose_spec (pairs j hj)
  obtain ⟨U,u,w,R,c,z⟩ := common_panel A (restricted_sq X f i)
    (fun j hj => ⟨(p j hj).closed,(p j hj).size⟩) big
  exact ⟨U,u,w,R,c,fun j hj => ⟨_,p j (u hj),z j hj⟩⟩

#print axioms common_space
#print axioms common_cut
end Bounds86
