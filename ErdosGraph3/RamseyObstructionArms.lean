import ErdosGraph3.RamseyObstructionSmall

/-!
# Two uniformly oriented caterpillars at a split

All minors of a one-direction caterpillar retain its direction.
Consequently the non-caterpillar minors of two such arms joined
at a root are determined by the two surviving arm sizes.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

lemma back_size (i : ℕ) : mass (back i) = i+1 ∧ span (back i) = i+1 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [back,mass,span,mass,span,ih.1,ih.2]
    omega

lemma back_comb (i : ℕ) : Comb (back i) :=
  (back_size i).2.trans (back_size i).1.symm

lemma back_minor (v : Minor u (back i)) : ∃ j ≤ i, u = back j := by
  induction i generalizing u with
  | zero =>
    have h := v.le
    rw [(back_size 0).1] at h
    exact ⟨0,le_rfl,single.mp (by have := positive u; omega)⟩
  | succ i ih =>
    rw [back] at v
    rcases divide v rfl with a|a|⟨x,y,g,b,rfl⟩
    · obtain ⟨j,l,rfl⟩ := ih a
      exact ⟨j,by omega,rfl⟩
    · have := a.le
      rw [mass] at this
      exact ⟨0,by omega,single.mp (by have := positive u; omega)⟩
    obtain ⟨j,l,rfl⟩ := ih g
    have := b.le
    rw [mass] at this
    have o := single.mp (show mass y = 1 by have := positive y; omega)
    exact ⟨j+1,by omega,by simp only [o,back]⟩

def arms (i j : ℕ) := join (back i) (back j)

lemma arms_stats (i j : ℕ) :
    mass (arms i j) = i+j+2 ∧ gap (arms i j) = min i j := by
  simp only [arms,gap,mass,span,(back_size _).1,(back_size _).2]
  omega

lemma arms_minor (y : Minor u (arms i j)) (z : 0 < gap u) :
    ∃ l m, 1 ≤ l ∧ l ≤ i ∧ 1 ≤ m ∧ m ≤ j ∧ u = arms l m := by
  rcases divide y rfl with a|a|⟨x,w,v,b,rfl⟩
  · exact False.elim (z.ne' (no_gap.mpr (a.comb_of (back_comb _))))
  · exact False.elim (z.ne' (no_gap.mpr (a.comb_of (back_comb _))))
  obtain ⟨l,g,rfl⟩ := back_minor v
  obtain ⟨m,h,rfl⟩ := back_minor b
  change 0 < gap (arms l m) at z
  rw [(arms_stats _ _).2] at z
  exact ⟨l,m,by omega,g,by omega,h,rfl⟩

theorem must (a : Cert (by_shape f) r k d b) (e : i+j+2 = k)
    (v : d ≤ i) (w : d ≤ j) :
    ∃ l m, 1 ≤ l ∧ l ≤ i ∧ 1 ≤ m ∧ m ≤ j ∧ l+m+2 = r+1 ∧ f (arms l m) ≠ b := by
  by_contra h
  apply a (arms i j) ((arms_stats _ _).1.trans e)
    ((le_min v w).trans_eq (arms_stats _ _).2.symm)
  intro u p q z g
  unfold by_shape at g
  split at g
  · contradiction
  rename_i x
  obtain rfl := Option.some.inj g
  obtain ⟨l,m,y,t,o,s,rfl⟩ := arms_minor p (Nat.pos_of_ne_zero x)
  exact by_contra fun a => h ⟨l,m,y,t,o,s,((arms_stats _ _).1.symm.trans q),a⟩

#print axioms arms_minor
#print axioms must
end Bounds562.Step.Barrier
