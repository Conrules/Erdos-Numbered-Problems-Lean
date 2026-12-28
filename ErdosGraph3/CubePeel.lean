import ErdosGraph3.CubeEnergyCut
import ErdosGraph3.CubeThinning

/-!
# A bound for sets of directions with small conditional overlaps

At a pivot choose a large class of neighbors sharing one removal.
Every survivor ignores its own bit in the new domain, retains at
least the old potential, and can still use its tests with the
other survivors. Each step removes an absolute mass of at least 2/N, so
the argument terminates without a Ramsey bound.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {I J : Finset V}
  {X : Finset V → Prop} {N K : ℕ} {f : Rules V}

def Separated (N K : ℕ) (I : Finset V) (f : Rules V) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → ∃ L, LowCross N (2^K) f i j L

theorem Separated.sub (h : Separated N K I f) (u : J ⊆ I) : Separated N K J f :=
  fun i hi j hj => h i (u hi) j (u hj)

theorem peel (n : 0 < N) (m : ℕ)
    (h : Separated N K I f) (s : ∀ i ∈ I, FlatAt i X)
    (a : ∀ i ∈ I, 4 ≤ surplus N X f i) (t : (N : ℝ)*prob X ≤ 2*m) :
    I.card ≤ ((N^4+1)^K + 1)^m := by
  induction m generalizing I X with
  | zero =>
    by_contra! g
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) g)
    have u := a i hi
    unfold surplus at u
    have v := mul_le_mul_of_nonneg_left ((uniform V).mono (restricted_le X f i))
      (Nat.cast_nonneg N)
    change _ ≤ (N : ℝ) * prob X at v
    rw [Nat.cast_zero,mul_zero] at t
    linarith only [v,u,t,prob_nn X]
  | succ m ih =>
    by_contra! g
    let r := ((N^4+1)^K + 1)^m
    have p : 0 < r := by unfold r; positivity
    rw [pow_succ',add_mul,one_mul] at g
    change (N^4+1)^K * r + r < I.card at g
    have ne := card_pos.mp (show 0 < I.card by omega)
    let i := I.min' ne
    have hi : i ∈ I := min'_mem _ _
    have b : (N^4+1)^K * r < (I.erase i).card := by
      rw [card_erase_of_mem hi]
      omega
    have e (j : V) (hj : j ∈ I.erase i) : ∃ L, LowCross N (2^K) f i j L :=
      h i hi j (mem_erase.mp hj).2 (lt_of_le_of_ne (min'_le I _ (mem_erase.mp hj).2)
        (mem_erase.mp hj).1.symm)
    obtain ⟨U,u,w,P,c,z⟩ := common_cut b e X
    let D := bright N P (restricted X f i)
    have l := u.trans (erase_subset i I)
    have v (j : V) (hj : j ∈ U) : FlatAt j (keep X D) := by
      obtain ⟨L,o,t',_⟩ := z j hj
      have y : FlatAt j D := o.right.bright t' N _
      intro x
      exact and_congr (s j (l hj) x) (not_congr (y x))
    have y (j : V) (hj : j ∈ U) : 4 ≤ surplus N (keep X D) f j := by
      obtain ⟨L,o,t',en⟩ := z j hj
      exact (a j (l hj)).trans (o.energy_keep n c t' (s i hi) (s j (l hj)) (a i hi) en)
    have q : (N : ℝ)*prob (keep X D) ≤ 2*m := by
      rw [prob_keep]
      rw [Nat.cast_succ] at t
      have mass : 2 ≤ (N : ℝ)*removedMass X D := common_mass c (a i hi)
      linarith only [t,mass]
    exact w.not_ge (ih (h.sub l) v y q)

def peelLimit (N K : ℕ) := ((N^4+1)^K+1)^((N+1)/2)

theorem Separated.high (h : Separated N K I f) (n : 0 < N) :
    (I.filter fun i => 5 < (N : ℝ) * bias f i).card ≤ peelLimit N K := by
  let X : Finset V → Prop := fun _ => True
  have hx : prob X = 1 := by simp [X,prob,ind,(uniform V).const]
  have s (i : V) : surplus N X f i = (N : ℝ) * bias f i - 1 := by
    rw [surplus,hx]
    have e : restricted X f i = fun x => sign (f i x) := by
      funext x
      simp [restricted,X,ind]
    rw [e,bias]
  have p : (N : ℝ) ≤ 2*(((N+1)/2 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 2*((N+1)/2) by omega)
  apply peel n ((N+1)/2) (h.sub (filter_subset _ _)) (X := X)
    (fun _ _ _ => Iff.rfl) _ (by rw [hx,mul_one]; exact p)
  intro i hi
  rw [s]
  linarith only [(mem_filter.mp hi).2]

theorem Separated.bound (h : Separated N K I f) (n : 0 < N)
    (m : N * (peelLimit N K+1) ≤ I.card) :
    (N : ℝ) * (∑ i ∈ I, bias f i) ≤ 6 * I.card := by
  by_contra! v
  rw [mul_sum,show (6 : ℝ) = 5 + 1 by norm_num] at v
  have top (i : V) (_ : i ∈ I) : (N : ℝ) * bias f i ≤ N :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (bias_le f i)
  exact Nat.not_succ_le_self _ ((many_large top (by norm_num) m v).trans (h.high n))

#print axioms peel
#print axioms Separated.high
#print axioms Separated.bound
end Bounds86
