import ErdosGraph3.DegenerateTrim

/-!
# Recursive off-diagonal bound for a degenerate graph

If the red pattern is absent, find a blue clique of half
the required size on the first side of a sparse pair. Repeat
on the common blue neighbourhood in the other side.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


def price (t d : ℕ) : ℕ → ℕ
  | 0 => 2
  | s+1 => (t+1)*(2*price t d s)*(4*2^s)^d

lemma price_lead (t d s : ℕ) : 2*2^s ≤ price t d s := by
  induction s with
  | zero => simp [price]
  | succ s ih =>
    rw [price,pow_succ]
    have a := Nat.le_mul_of_pos_left (2*price t d s) (by omega : 0 < t+1)
    have b := Nat.le_mul_of_pos_right ((t+1)*(2*price t d s))
      (by positivity : 0 < (4*2^s)^d)
    omega

theorem double (g : Degenerate G A d) (u : #A ≤ t) (v : ¬Lands G A C S)
    (suff : price t d s ≤ #S) : ∃ T ⊆ S, Cᶜ.IsClique (T : Set W) ∧ #T = 2^s := by
  induction s generalizing S with
  | zero =>
    rw [price] at suff
    obtain ⟨x,i⟩ := card_pos.mp (show 0 < #S by omega)
    exact ⟨{x},singleton_subset_iff.mpr i,by simp,by simp⟩
  | succ s ih =>
    have a := price_lead t d s
    have b : 0 < 2^s := by positivity
    rw [price] at suff
    have c := (Nat.mul_le_mul_right ((4*2^s)^d)
      (Nat.mul_le_mul_right (2*price t d s) (Nat.add_le_add_right u 1))).trans suff
    obtain ⟨T,i,l,U,j,k,q⟩ := pair g (by omega) (by omega) c v
    obtain ⟨X,p,e,r⟩ := ih (S := T) (fun z => v (z.mono Subset.rfl i)) (by omega)
    obtain ⟨J,f,w,d,h⟩ := trim (T := X) (by omega) (by omega) (by omega)
      (fun x m => q x (p m))
    obtain ⟨Y,o,y,m⟩ := ih (S := J) (fun z => v (z.mono Subset.rfl (f.trans j))) (by omega)
    refine ⟨X ∪ Y,union_subset (p.trans i) (o.trans (f.trans j)),
      unite e y (fun x z t l => h x z t (o l)),?_⟩
    rw [card_union_of_disjoint (d.mono_right o),r,m,pow_succ,mul_two]

theorem force (g : Degenerate G A d) (u : #A ≤ t) (v : Limited Cᶜ S m)
    (l : m < 2^s) (a : price t d s ≤ #S) : Lands G A C S := by
  by_contra h
  obtain ⟨T,i,p,e⟩ := double g u h a
  have b := v i p
  omega

#print axioms price_lead
#print axioms double
#print axioms force
end Bounds545.Sparse
