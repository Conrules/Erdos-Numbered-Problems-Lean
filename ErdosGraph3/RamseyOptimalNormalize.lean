import ErdosGraph3.RamseyOptimalTransfer

/-!
# A finite domain for both tables

Replace large initial lengths and imbalances by representatives
modulo four, and large smaller-side sizes by representatives
modulo two. A changed record has total at least ten on both
sides of the coupling, and carries a visible large parameter.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

variable {M : Masks}

variable {w₀ : Tag} {D : ℕ}

def Box (s : Tag) := s.l < 10 ∧ s.p < 10 ∧ s.q-s.p < 10

def Saturated (s : Tag) := 6 ≤ s.l ∨ 8 ≤ s.p ∨ 6 ≤ s.q-s.p

instance (s : Tag) : Decidable (Saturated s) := by
  unfold Saturated
  infer_instance

private lemma reduce4 (a : ℕ) :
    ∃ b < 10, a%4 = b%4 ∧ (a = b ∨ 6 ≤ a ∧ 6 ≤ b) := by
  by_cases e : a < 6
  · exact ⟨a,by omega,rfl,.inl rfl⟩
  exact ⟨6+(a-6)%4,by omega,by omega,.inr ⟨by omega,by omega⟩⟩

private lemma reduce2 (a : ℕ) :
    ∃ b < 10, a%2 = b%2 ∧ (a = b ∨ 8 ≤ a ∧ 8 ≤ b) := by
  by_cases e : a < 8
  · exact ⟨a,by omega,rfl,.inl rfl⟩
  exact ⟨8+(a-8)%2,by omega,by omega,.inr ⟨by omega,by omega⟩⟩

set_option maxHeartbeats 1600000 in
theorem compress (v : s.ok) :
    ∃ s', Box s' ∧ Similar s s' ∧ (s.total = s'.total ∨ Saturated s') := by
  obtain ⟨a,b,c⟩ := v
  obtain ⟨l,ll,le,lg⟩ := reduce4 s.l
  obtain ⟨p,pl,pe,pg⟩ := reduce2 s.p
  obtain ⟨d,dl,de,dg⟩ := reduce4 (s.q-s.p)
  have u : Agree 8 s.q (p+d) := by unfold Agree; omega
  have f : s.b ≤ cap (p+d) := c.trans_eq (u.down (by decide : 6 ≤ 8)).capacity
  refine ⟨⟨l,p,p+d,s.b⟩,⟨ll,pl,?_⟩,
    ⟨?_,?_,u,rfl,⟨a,b,c⟩,⟨?_,Nat.le_add_right _ _,f⟩,?_,?_,?_⟩,?_⟩ <;>
    simp only [Tag.total,Saturated,Agree] <;> omega

#print axioms compress
end Bounds562.Step.Optimal
