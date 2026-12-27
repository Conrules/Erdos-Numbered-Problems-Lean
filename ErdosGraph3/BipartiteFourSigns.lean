import ErdosGraph3.BipartiteSwitch
import Mathlib.Data.Fin.VecNotation

/-!
# Order four over every odd field of size at least 25

The first two labels and the two completing labels give
a four-by-four Hadamard matrix of signs of pair sums. The
construction works over non-prime fields as well, so projection
gives examples with t=4p^b and k=p^a.
-/

noncomputable section
namespace Bounds558.Signs
open Finset
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  {S : I → I → ℤ} {a : I → K}

local notation "χ" => quadraticChar K

def four (v s u w : ℤ) : Fin 4 → Fin 4 → ℤ :=
  ![![1,v,u,w],
    ![v,1,-v*u,-v*w],
    ![u,-v*u,s,-s*u*w],
    ![w,-v*w,-s*u*w,s]]

set_option maxHeartbeats 2000000 in
theorem pattern_four {v s u w : ℤ}
    (hv : Signed v) (hs : Signed s) (hu : Signed u) (hw : Signed w) :
    Pattern (four v s u w) := by
  rcases hv with rfl|rfl <;> rcases hs with rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;>
    constructor <;> decide +kernel

theorem four_design (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (odd : ringChar K ≠ 2) (large : 25 ≤ Fintype.card K) : Design K 4 := by
  obtain ⟨x,y,s,C,p⟩ := find_pool odd large
  obtain ⟨c,hc,d,hd,r⟩ := p.complete odd large
  have h := pattern_four p.ab p.sign (p.left hc) (p.left hd)
  let a : Fin 4 → K := ![x,y,c,d]
  have u : ∀ i j, quadraticChar K (a i+a j) =
      four (quadraticChar K (x+y)) s (quadraticChar K (c+x)) (quadraticChar K (d+x)) i j := by
    intro i j
    have xc := add_comm x c
    have yc := add_comm y c
    have xd := add_comm x d
    have yd := add_comm y d
    have yx := add_comm y x
    have dc := add_comm d c
    fin_cases i <;> fin_cases j <;>
      simp [a,four,xc,yc,xd,yd,yx,dc,p.ha,p.hb,p.diag c hc,p.diag d hd,p.right hc,p.right hd,r]
  have v := h.design odd u
  rwa [Fintype.card_fin] at v

variable {p a₀ b t k N : ℕ}

theorem four_lower (hp : p.Prime) (odd : 2 < p) (ha : a₀ ≠ 0)
    (hk : k = p^a₀) (ht : t = 4*p^b) (big : 25 ≤ p^(a₀+b))
    (f : Forces k 2 (t+1) N) : t*k^2+1 ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p (a₀+b)
  let : Fintype L := Fintype.ofFinite L
  have n : Fintype.card L = p^(a₀+b) := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p _ (by omega : a₀+b ≠ 0)]
  have hc : ringChar L ≠ 2 := by rw [ringChar.eq L p]; omega
  have v := (four_design L hc (n.symm ▸ big)).project (split p a₀ b ha)
  rw [vec_size,← ht] at v
  exact v.bound ((vec_size p a₀).trans hk.symm) f

theorem four_range (hp : p.Prime) (odd : 2 < p) (ha : a₀ ≠ 0)
    (hk : k = p^a₀) (ht : t = 4*p^b) (big : 25 ≤ p^(a₀+b)) (small : t < k) :
    Bracket k (t+1) (t*k^2+1) (t*k^2+k) := by
  have u : 1 ≤ 4*p^b := Nat.succ_le_of_lt (by have := hp.pos; positivity)
  have v : 3 ≤ k := by rw [hk]; exact le_trans odd (Nat.le_self_pow ha p)
  exact bracket (four_lower hp odd ha hk ht big) (upper_all v (by omega) small)

theorem twentyfive : Bracket 25 5 2501 2525 :=
  four_range (a₀ := 2) (b := 0) (by decide : Nat.Prime 5) (by decide)
    (by decide) rfl rfl (by decide) (by decide)

theorem twentyseven : Bracket 27 5 2917 2943 :=
  four_range (a₀ := 3) (b := 0) (by decide : Nat.Prime 3) (by decide)
    (by decide) rfl rfl (by decide) (by decide)

#print axioms four_design
#print axioms four_lower
#print axioms four_range
#print axioms twentyfive
#print axioms twentyseven
end Bounds558.Signs
