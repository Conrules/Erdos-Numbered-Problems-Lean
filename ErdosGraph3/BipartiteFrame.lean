import ErdosGraph3.BipartiteFocus

/-!
# The full-degree vertices

Choose H to be S together with the possible single vertex of
degree d outside S. If b is the number added then every vertex
hits H between tm+b and tm+1 times. The number of low-degree
vertices is d-b, and the sum of the degree deficits is at most d.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}

variable {H : Finset V} {b : ℕ}

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (m t b : ℕ) (H : Finset V)
    : Prop extends Dense G m t where
  extra : b ≤ 1
  card : #H = width m t + b
  high : ∀ ⦃x⦄, x ∈ H → G.degree x = top m t
  low : ∀ ⦃x⦄, x ∉ H → G.degree x < top m t
  lower : ∀ x, t*m+b ≤ hit G H x
  upper : ∀ x, hit G H x ≤ t*m+1
  full : ∀ ⦃x y⦄, x ∈ H → y ∈ H → x ≠ y → co G x y = t

theorem Dense.frame (h : Dense G m t) : ∃ H b, Frame G m t b H := by
  obtain ⟨S,n,e⟩ := h.select
  have a := h.slice n e
  by_cases w : ∃ x ∉ S, top m t ≤ G.degree x
  · obtain ⟨x,hx,hb⟩ := w
    let H := insert x S
    have c : #H = width m t + 1 := by unfold H; rw [card_insert_of_notMem hx,n]
    have p (y : V) : hit G H y = t*m+1 := a.extend hx hb y
    have r (y : V) : ∑ z ∈ H, co G y z = G.degree y * (t*m+1) := by
      rw [co_sum]
      simp only [p,sum_const,smul_eq_mul,card_neighborFinset_eq_degree]
    have d (y : V) (hy : y ∈ H) : G.degree y = top m t := by
      rcases mem_insert.mp hy with rfl|i
      · exact (a.outside hx hb).1
      · exact a.degree i
    refine ⟨H,1,h,le_rfl,c,fun _ => d _,?_,fun y => (p y).ge,fun y => (p y).le,?_⟩
    · intro y hy
      have u := sum_le_sum (s := H) fun z hz => h.cap (show y ≠ z by rintro rfl; contradiction)
      rw [r,sum_const,smul_eq_mul,c] at u
      by_contra! v
      have f := Nat.mul_le_mul_right (t*m+1) v
      unfold width top at *
      linarith only [u,f,Nat.zero_le (t*m)]
    · intro i j hi hj ne
      apply h.row_eq hi _ hj ne
      rw [r,d _ hi,c]
      unfold width top
      ring
  · push Not at w
    refine ⟨S,0,h,by decide,n,fun _ => a.degree,fun x => w x,?_,?_,a.full⟩
    · intro x
      rcases a.narrow x with p|p <;> omega
    · intro x
      rcases a.narrow x with p|p <;> omega

theorem Frame.card_low (h : Frame G m t b H) : #Hᶜ + b = top m t := by
  rw [Finset.card_compl,h.order,h.card]
  unfold size width
  rw [add_mul,one_mul]
  have := h.extra
  unfold top
  omega

theorem Frame.plenty (h : Frame G m t b H) : top m t < #H := by
  rw [h.card]
  have p : 0 < top m t := Nat.succ_pos _
  unfold width
  nlinarith [h.large]

theorem Frame.maxdeg (h : Frame G m t b H) (x : V) : G.degree x ≤ top m t := by
  by_cases g : x ∈ H
  · exact (h.high g).le
  · exact (h.low g).le

def drop (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (x : V) : ℕ :=
  top m t - G.degree x

theorem Frame.deg_drop (h : Frame G m t b H) (x : V) :
    G.degree x + drop G m t x = top m t :=
  Nat.add_sub_of_le (h.maxdeg x)

theorem Frame.total_drop (h : Frame G m t b H) :
    ∑ x, drop G m t x ≤ top m t := by
  have u := sum_congr (s₁ := univ) rfl fun x _ => h.deg_drop x
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,h.order] at u
  have := h.edges
  omega

theorem Frame.around (h : Frame G m t b H) (hx : x ∈ H) :
    ∑ y ∈ G.neighborFinset x, drop G m t y ≤ t+1 := by
  let N := G.neighborFinset x
  have n : #(N ∩ Hᶜ) + hit G H x = top m t :=
    (add_comm _ _).trans ((hit_compl G H x).trans (h.high hx))
  have a : #(Hᶜ \ N) ≤ ∑ y ∈ Nᶜ, drop G m t y := by
    calc
      _ = ∑ _ ∈ Hᶜ \ N, 1 := by simp
      _ ≤ ∑ y ∈ Hᶜ \ N, drop G m t y := by
        refine sum_le_sum fun y hy => ?_
        have l := h.low (mem_compl.mp (mem_sdiff.mp hy).1)
        unfold drop
        omega
      _ ≤ _ := sum_le_sum_of_subset fun y hy => mem_compl.mpr (mem_sdiff.mp hy).2
  have c := card_inter_add_card_sdiff Hᶜ N
  rw [inter_comm] at c
  have p := h.total_drop
  rw [← sum_add_sum_compl N] at p
  have g := h.card_low
  have v := h.lower x
  change ∑ y ∈ N, drop G m t y ≤ _
  unfold top at *
  omega

#print axioms Dense.frame
#print axioms Frame.around
end Bounds558.Extremal
