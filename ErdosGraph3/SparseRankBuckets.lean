import ErdosGraph3.SparseRankPayoff

/-!
# Counting by the size of the vertex set

There are at most n^s ways to specify the s vertices of a
configuration. On a given set of at most 3k vertices a single
constant bounds the number of families, independently of n.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {V : Type*} {a b r k n m d s t : ℕ} {A B U S P Q : Finset (Finset V)}
  {e f g : Finset V}

variable {δ L p c : ℝ}

def cap (r k : ℕ) := (3*k).choose r + 1
def count (r k : ℕ) := (3*k+1)*2^cap r k
def base (r : ℕ) := 2^r*r.factorial

lemma cap_pos (r k : ℕ) : 0 < cap r k := Nat.succ_pos _

lemma count_pos (r k : ℕ) : 0 < count r k := by unfold count; positivity

lemma base_pos (r : ℕ) : 0 < base r := Nat.mul_pos (by positivity) (Nat.factorial_pos _)

lemma Uniform.cap (h : Uniform r A) (w : order A ≤ 3*k) : #A ≤ Rank.cap r k :=
  h.size.trans ((Nat.choose_le_choose _ w).trans (Nat.le_succ _))

variable [Fintype V] {H : Finset (Finset (Finset V))} {z : ℝ}

lemma bucket_card (h : ∀ A ∈ H, Uniform r A) (w : s ≤ 3*k) :
    #(H.filter (fun A => order A = s)) ≤ (Fintype.card V)^s*2^cap r k := by
  let T := (univ : Finset V).powersetCard s
  let F (P : Finset V) := (P.powersetCard r).powerset
  have sub : H.filter (fun A => order A = s) ⊆ T.biUnion F := by
    intro A ha
    obtain ⟨m,e⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨verts A,mem_powersetCard.mpr ⟨subset_univ _,e⟩,
      mem_powerset.mpr (h A m).pack⟩
  have bound (P : Finset V) (m : P ∈ T) : #(F P) ≤ 2^cap r k := by
    unfold F
    rw [card_powerset,card_powersetCard,(mem_powersetCard.mp m).2]
    exact Nat.pow_le_pow_right (by decide) ((Nat.choose_le_choose _ w).trans (Nat.le_succ _))
  have t := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum bound))
  unfold T at t
  rw [sum_const,smul_eq_mul,card_powersetCard,card_univ] at t
  exact t.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

lemma bucket_sum (p : 0 < Fintype.card V) (h : ∀ A ∈ H, Uniform r A) (w : s ≤ 3*k)
    (f : Finset (Finset V) → ℝ) (u : 0 ≤ z)
    (c : ∀ A ∈ H, (Fintype.card V:ℝ)^(order A)*f A ≤ z) :
    (∑ A ∈ H with order A = s, f A) ≤ ((2^cap r k:ℕ):ℝ)*z := by
  let T := H.filter (fun A => order A = s)
  have m (A : Finset (Finset V)) (a : A ∈ T) : (Fintype.card V:ℝ)^s*f A ≤ z := by
    obtain ⟨e,q⟩ := mem_filter.mp a
    rw [← q]
    exact c _ e
  have b := sum_le_sum m
  rw [← Finset.mul_sum,sum_const,nsmul_eq_mul] at b
  have v : (#T:ℝ) ≤ (Fintype.card V:ℝ)^s*((2^cap r k:ℕ):ℝ) := by
    exact_mod_cast bucket_card h w
  exact (mul_le_mul_iff_right₀ (show 0 < (Fintype.card V:ℝ)^s by positivity)).mp
    (b.trans ((mul_le_mul_of_nonneg_right v u).trans_eq (mul_assoc ..)))

theorem family_sum (p : 0 < Fintype.card V) (h : ∀ A ∈ H, Uniform r A)
    (w : ∀ A ∈ H, order A ≤ 3*k) (f : Finset (Finset V) → ℝ) (u : 0 ≤ z)
    (c : ∀ A ∈ H, (Fintype.card V:ℝ)^(order A)*f A ≤ z) :
    (∑ A ∈ H, f A) ≤ (count r k:ℝ)*z := by
  have e : ∀ A ∈ H, order A ∈ range (3*k+1) :=
    fun A m => mem_range.mpr (Nat.lt_succ_iff.mpr (w A m))
  rw [← sum_fiberwise_of_maps_to e]
  have t := sum_le_sum (s := range (3*k+1))
    fun i hi => bucket_sum p h (Nat.le_of_lt_succ (mem_range.mp hi)) f u c
  rw [sum_const,nsmul_eq_mul,card_range,← mul_assoc,← Nat.cast_mul] at t
  exact t

#print axioms bucket_card
#print axioms bucket_sum
#print axioms family_sum
end Bounds766.Rank
