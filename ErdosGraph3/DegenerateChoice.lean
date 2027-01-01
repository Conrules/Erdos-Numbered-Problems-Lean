import ErdosGraph3.DegenerateLists

/-!
# A simultaneous extension in the absence of sparse pairs

For each candidate list of size at least z, fewer than z
vertices fail the required individual test. Discard their
union together with the previously used vertices. A list of
size at least (t+1)z always contains another usable vertex.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}

def Stable (C : SimpleGraph W) (S : Finset W) (r z : ℕ) :=
  ∀ B ⊆ S, z ≤ #B → #(S.filter fun v => r * deg C B v < #B) < z

def quota (t r z d a : ℕ) := (t+1)*z*r^(d-a)

structure Good (G : SimpleGraph V) (A D : Finset V) (C : SimpleGraph W)
    (S : Finset W) (r z d : ℕ) (e : V → W) : Prop extends Places G D C S e where
  many : ∀ x ∈ A, x ∉ D → deg G D x ≤ d →
    quota #A r z d (deg G D x) ≤ #(pool G D C S e x)

lemma quota_le (p : 0 < r) (t z d a : ℕ) : (t+1)*z ≤ quota t r z d a :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma quota_step (i : a < d) (t r z : ℕ) :
    quota t r z d a = r * quota t r z d (a+1) := by
  unfold quota
  rw [show d-a = d-(a+1)+1 by omega,pow_succ]
  ring

lemma choose (h : Stable C S r z) (p : 0 < z)
    (F : V → Finset W) (q : ∀ y ∈ A, F y ⊆ S)
    (i : D ⊆ A) (e : V → W) (l : (#A+1)*z ≤ #(F x)) (t : x ∈ A) :
    ∃ v ∈ F x, v ∉ D.image e ∧
      ∀ y ∈ A, z ≤ #(F y) → #(F y) ≤ r * deg C (F y) v := by
  let E (y : V) := S.filter fun v => r * deg C (F y) v < #(F y)
  let I := A.filter fun y => z ≤ #(F y)
  have b : #(I.biUnion E) ≤ #A*(z-1) := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => z-1) ?_).trans ?_)
    · intro y j
      obtain ⟨u,v⟩ := mem_filter.mp j
      have k := h (F y) (q y u) v
      exact Nat.le_sub_one_of_lt k
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  have j := card_image_le (f := e) (s := D) |>.trans (card_le_card i)
  have v : ¬ F x ⊆ D.image e ∪ I.biUnion E := by
    intro s
    have m := (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add j b))
    rw [add_mul,one_mul] at l
    have w := Nat.mul_sub_left_distrib #A z 1
    rw [mul_one] at w
    have := Nat.le_mul_of_pos_right (#A) p
    omega
  obtain ⟨w,a,g⟩ := not_subset.mp v
  refine ⟨w,a,fun k => g (mem_union_left _ k),fun y u m => le_of_not_gt fun d => ?_⟩
  exact g (mem_union_right _ (mem_biUnion.mpr
    ⟨y,mem_filter.mpr ⟨u,m⟩,mem_filter.mpr ⟨q x t a,d⟩⟩))

#print axioms quota_le
#print axioms quota_step
#print axioms choose
end Bounds545.Sparse
