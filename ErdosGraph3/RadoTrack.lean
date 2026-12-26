import ErdosGraph3.RadoPeel
import ErdosGraph3.RadoCredit

/-! # Applying the polynomial estimate to successive neighbourhood deletions -/

noncomputable section
namespace Bounds112.Potential
open Finset
variable {V : Type} {G : V → V → Prop} {K p : ℕ} {s : Finset V}

def AtMost (G : V → V → Prop) (k : ℕ) : Prop :=
  ∀ t : Finset V, Limited G k t → 20*(#t:ℤ) ≤ target k

theorem track (hK : 200 ≤ K) (hp : 2*p ≤ K)
    (sm : ∀ k < K, AtMost G k)
    (init : Limited G K s) (orig : 20*(#s:ℤ) ≥ target K) :
    ∃ (k : ℕ) (t : Finset V) (C : ℕ),
      k+p = K ∧ Limited G k t ∧ Budget G t k p C ∧
      credit K p ≤ saved K p #s #t ∧ saved K p #s #t ≤ room K p ∧
      scale K * C ≤ fees K p + 2*((K:ℤ)-p+2)*saved K p #s #t := by
  induction p with
  | zero =>
    refine ⟨K,s,0,rfl,init,init.initial,?_⟩
    simp [saved_zero,credit,room,fees]
  | succ p ih =>
    obtain ⟨k,t,C,eq,ht,hq,lo,r,c⟩ := ih (by omega)
    cases k with
    | zero => omega
    | succ k =>
      have large : 200 ≤ (K:ℤ) := by omega
      have stage : 2*(p:ℤ) ≤ K := by omega
      have pos : 0 ≤ (p:ℤ) := by positivity
      have size := order_lower large pos stage orig lo
      obtain ⟨b,u,_,ord,deficit,cap,cut⟩ := hq.step ht (by omega)
      have left : (K:ℤ) - p = (k:ℤ) + 1 := by omega
      have e : (#u:ℤ) + 2*((K:ℤ)-p) + 1 = (#t:ℤ) + b := by omega
      have price : 2*(p:ℤ)*(#t:ℤ) ≤ (b:ℤ)* #t + C := by exact_mod_cast deficit
      refine ⟨k,u,C+4*(k+1)+2*(k+2)*b,by omega,cap,cut,?_,?_,?_⟩
      · rw [Nat.cast_add,Nat.cast_one,saved_step e]
        exact pay large pos stage orig c lo price
      · apply within_room orig
        rw [show (K:ℤ)-↑(p+1) = (k:ℤ) by omega]
        exact sm k (by omega) u cap
      · rw [Nat.cast_add p,Nat.cast_one]
        apply reset_fee c r e
        push_cast
        rw [left]
        ring

theorem large_case (hK : 200 ≤ K) (sm : ∀ k < K, AtMost G k) :
    AtMost G K := by
  intro s h
  by_contra! large
  obtain ⟨_,_,_,_,_,_,lo,hi,_⟩ := track hK (p := K/2) (by omega) sm h large.le
  have p : 100 ≤ ((K/2:ℕ):ℤ) := by omega
  exact (not_lt_of_ge (lo.trans hi)) (overshoot p (by omega))

#print axioms large_case
end Bounds112.Potential
