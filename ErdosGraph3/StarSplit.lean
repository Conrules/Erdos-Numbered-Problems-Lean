import ErdosGraph3.StarPairs

/-!
# A count across the fixed and moved sets

The counting argument for an even defect cycle follows Yi Yu,
Zenodo 24764746. We first isolate its graph-theoretic part.
There are no defect edges between S and its complement,
and each outside vertex has exactly one neighbour in S.
-/

noncomputable section
namespace Bounds552.Two
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {S : Finset V}

structure Split (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  sep : ∀ x ∉ S, ∀ y ∈ S, ¬ (gap G).Adj x y
  one : ∀ x ∉ S, ∃! y, y ∈ S ∧ G.Adj x y

theorem Split.cross (a : Split G S) {x : V} (hx : x ∉ S) : hit G S x = 1 := by
  obtain ⟨y,hy,uni⟩ := a.one x hx
  have e : S ∩ G.neighborFinset x = {y} := by
    ext z
    rw [mem_inter,mem_neighborFinset,mem_singleton]
    exact ⟨uni z,by rintro rfl; exact hy⟩
  rw [hit_card,e,card_singleton,Nat.cast_one]

theorem Split.cover (a : Split G S) (h : Near G m 2) {x : V} (hx : x ∉ S) :
    ∑ y ∈ G.neighborFinset x, hit G S y = (#S : ℝ) := by
  have u (z : V) (hz : z ∈ S) : hit G (G.neighborFinset x) z = 1 := by
    have e := h.thin.common (show x ≠ z from fun eq => hx (eq.symm ▸ hz))
    have t : M (gap G) x z = 0 := by simp [M,a.sep x hx z hz]
    rw [t,add_zero,counts] at e
    rw [hit_card]
    exact e
  rw [hit_comm,sum_congr rfl u,sum_const,nsmul_eq_mul,mul_one]

theorem Split.touching (a : Split G S) (h : Near G m 2) {y : V} (hy : y ∈ S)
    (touch : ∃ x ∉ S, G.Adj y x) :
    hit G S y + m = (#S : ℝ) := by
  obtain ⟨x,hx,xy⟩ := touch
  have mem := (G.mem_neighborFinset _ _).mpr xy.symm
  have b (z : V) (hz : z ∈ (G.neighborFinset x).erase y) : hit G S z = 1 := by
    obtain ⟨ne,xz⟩ := mem_erase.mp hz
    apply a.cross
    intro zs
    exact ne ((a.one x hx).unique ⟨zs,(G.mem_neighborFinset _ _).mp xz⟩ ⟨hy,xy.symm⟩)
  have e := a.cover h hx
  rw [← sum_erase_add _ _ mem,sum_congr rfl b,sum_const,nsmul_eq_mul,mul_one,
    card_erase_of_mem mem,card_neighborFinset_eq_degree,h.red,Nat.add_sub_cancel,add_comm] at e
  exact e

def active (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) := S.filter fun y => ∃ x ∉ S, G.Adj y x

theorem Split.each (a : Split G S) (h : Near G m 2) {y : V} (hy : y ∈ S) :
    hit G Sᶜ y = if ∃ x ∉ S, G.Adj y x then 2*(m:ℝ)+1-#S else 0 := by
  split
  · rename_i t
    have b := a.touching h hy t
    have c := sum_compl_add_sum S (fun x => M G y x)
    change hit G Sᶜ y + hit G S y = hit G univ y at c
    rw [hit_card G univ,univ_inter,card_neighborFinset_eq_degree,h.red] at c
    push_cast at c
    linarith only [b,c]
  · rename_i nt
    push Not at nt
    exact sum_eq_zero fun x hx => by simp [M,nt x (mem_compl.mp hx)]

theorem Split.balance (a : Split G S) (h : Near G m 2) :
    (#(active G S) : ℝ) * (2*(m:ℝ)+1-#S) = (Fintype.card V:ℝ) - #S := by
  have b := hit_comm G S Sᶜ
  have c (x : V) (hx : x ∈ Sᶜ) : hit G S x = 1 := a.cross (mem_compl.mp hx)
  rw [sum_congr rfl (fun x hx => a.each h hx),← sum_filter,sum_const,nsmul_eq_mul,
    sum_congr rfl c,sum_const,nsmul_eq_mul,mul_one,card_compl,Nat.cast_sub S.card_le_univ] at b
  exact b

#print axioms Split.balance
end Bounds552.Two
