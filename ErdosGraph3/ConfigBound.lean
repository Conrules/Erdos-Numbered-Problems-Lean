import ErdosGraph3.ConfigPartition

/-!
# An exact upper bound in the linear range of Erdős 1157

Induct on the excess a over hs vertices. Remove a
largest flexible family of t edges when s−t fits into
(d+1)(a−1). In the complementary case t ≤ d and the
partition bound alone gives the required inequality.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

lemma short_case (b : s ≤ (d+1)*(a+1)) (y : (d+1)*a < s-t)
    (j : s ≤ m) (w : (h*t+1)*m ≤ t*n) :
    (h*d+1)*m + d*(a+1) < d*n+s := by
  rw [Nat.mul_add,mul_one] at b
  have i : t ≤ d := by omega
  have u : t*(a+1) < s := by
    rw [Nat.mul_add,mul_one]
    have l := Nat.mul_le_mul_right a (show t ≤ d+1 by omega)
    omega
  have z : h*m+(a+1) < n := by
    by_contra! q
    linarith only [Nat.mul_le_mul_left t q,w,j,u]
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le i
  linarith only [w,u,Nat.mul_le_mul_left c z.le]

lemma avoid_rest (w : Largest H S h) (p : Avoid H (h*s+(a+1)) s) (t : #S < s) :
    Avoid (H \ S) (h*(s-#S)+a) (s-#S) := by
  intro F b c
  have d : Disjoint S F := disjoint_of_subset_right b disjoint_sdiff_self_left.symm
  have y := p (union_subset w.sub (b.trans sdiff_subset))
    (show #(S ∪ F) = s by rw [card_union_of_disjoint d,c]; omega)
  rw [ground_union] at y
  have u := w.flex.full
  have l := card_union_le (ground S) (ground F)
  have i : s = #S+(s-#S) := by omega
  have j := congrArg (fun n => h*n) i
  linarith only [j,u,l,y]

lemma upper_bound (u : Uniform H (h+1)) (p : Avoid H (h*s+a) s)
    (y : 0 < s) (b : s ≤ (d+1)*a) (j : s ≤ #H) :
    (h*d+1)* #H + d*a < d* #(ground H)+s := by
  induction a generalizing H s with
  | zero => simp at b; omega
  | succ a ih =>
    obtain ⟨S,w⟩ := largest u (card_pos.mp (y.trans_le j))
    have t : #S < s := by
      by_contra! v
      obtain ⟨F,l,i,e⟩ := w.flex s v
      have r := p (l.trans w.sub) i
      omega
    by_cases q : s-#S ≤ (d+1)*a
    · have z := card_sdiff_add_card_eq_card w.sub
      have r := ih (u.sub sdiff_subset) (avoid_rest w p t) (by omega) q (by omega)
      obtain ⟨e,m⟩ := card_pos.mp (show 0 < #(H \ S) by omega)
      rw [w.partition u,(w.boundary u m).2]
      have i : s-#S + #S = s := by omega
      linarith only [r,i,congrArg (fun x => (h*d+1)*x) z]
    · exact short_case b (lt_of_not_ge q) j (w.estimate u (t.trans_le j))

#print axioms short_case
#print axioms avoid_rest
#print axioms upper_bound
end Bounds1157
