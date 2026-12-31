import ErdosGraph3.EvenCircuitBase

/-!
# Even and odd positions in a cycle

Represent a copy by an injective cyclic sequence. The vertices
at even positions are indexed by a cycle of half the length.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

def Wheel (G : SimpleGraph A) {n : ℕ} [NeZero n] (v : Fin n → A) :=
  ∀ i, G.Adj (v i) (v (i+1))

lemma successor [NeZero n] (u : 2 ≤ n) (i : Fin n) : (cycleGraph n).Adj i (i+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' u
  exact cycleGraph_adj.mpr (.inr (add_sub_cancel_left i 1))

lemma wheel [NeZero n] {G : SimpleGraph A} (u : 2 ≤ n) (h : cycleGraph n ⊑ G) :
    ∃ v : Fin n → A, Injective v ∧ Wheel G v := by
  obtain ⟨f⟩ := h
  exact ⟨_,f.injective,fun i => f.toHom.map_rel' (successor u i)⟩

def even (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩

lemma even_inj : Injective (even (k := k)) := by
  intro i j e
  exact Fin.ext (Nat.mul_left_cancel (by decide : 0 < 2) (congrArg Fin.val e))

lemma plus_one [NeZero n] (h : 1 < n) (j : Fin n) : (j+1).val = (j.val+1)%n := by
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt h]

lemma even_add [NeZero k] (i : Fin k) : even (i+1) = even i+1+1 := by
  have z := Nat.pos_of_ne_zero (NeZero.ne k)
  apply Fin.ext
  rw [plus_one (by omega),inc_lt (show (even i).val + 1 < 2*k by
    change 2*i.val + 1 < 2*k
    omega)]
  change 2*(i+1).val = (2*i.val+1+1)%(2*k)
  by_cases e : i.val+1 < k
  · rw [inc_lt e,Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have b : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
  rw [b,inc_last,Fin.val_zero,Fin.val_last,show 2*m+1+1=2*(m+1) by omega,Nat.mod_self,mul_zero]

#print axioms successor
#print axioms wheel
#print axioms even_inj
#print axioms even_add
end Bounds572
