import ErdosGraph3.BipartiteFrame

/-!
# Counting the missing common neighbours

Use the diagonal shortfall d - degree and the off-diagonal
shortfall t - codegree. The row sum at a full-degree vertex
is at most one. Over all full-degree vertices the sum is at
most d. Also compare the two ways of counting three-step walks.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

def lack (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (x y : V) :=
  if x = y then drop G m t x else t - co G x y

def loss (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (x : V) :=
  ∑ y, lack G m t x y

def trouble (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (H : Finset V) :=
  H.filter (fun x => loss G m t x ≠ 0)

theorem Frame.entry (h : Frame G m t b H) (x y : V) :
    co G x y + lack G m t x y = t + (if x = y then t*m+1 else 0) := by
  by_cases e : x = y
  · subst y
    simp only [lack,co_self,if_true,h.deg_drop,top]
    omega
  simp only [lack,e,if_false,add_zero,Nat.add_sub_of_le (h.cap e)]

theorem Frame.sum_row (h : Frame G m t b H) (x : V) :
    loss G m t x + t = top m t * drop G m t x + ∑ z ∈ G.neighborFinset x, drop G m t z := by
  have a := sum_congr (s₁ := univ) rfl fun y _ => h.entry x y
  rw [sum_add_distrib,sum_add_distrib,co_total,sum_const,smul_eq_mul,card_univ,h.order,
    sum_ite_eq,if_pos (mem_univ _)] at a
  have c := sum_congr (s₁ := G.neighborFinset x) rfl fun z _ => h.deg_drop z
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at c
  have f := congrArg (fun r => r * top m t) (h.deg_drop x)
  unfold loss size top at *
  linarith only [a,c,f]

theorem Frame.high_row (h : Frame G m t b H) (hx : x ∈ H) :
    loss G m t x + t = ∑ z ∈ G.neighborFinset x, drop G m t z := by
  rw [h.sum_row]
  have z : drop G m t x = 0 := by simp [drop,h.high hx]
  rw [z,mul_zero,zero_add]

theorem Frame.unit (h : Frame G m t b H) (hx : x ∈ H) :
    loss G m t x ≤ 1 := by
  have := h.high_row hx
  have := h.around hx
  omega

def unused (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (H : Finset V) (y : V) :=
  (t*m+1-hit G H y) * drop G m t y

theorem Frame.trouble_bound (h : Frame G m t b H) :
    #(trouble G m t H) + (∑ y, unused G m t H y) + b*t ≤ top m t := by
  have e := sum_congr (s₁ := H) rfl fun x hx => h.high_row hx
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.card] at e
  have sw : ∑ x ∈ H, ∑ y ∈ G.neighborFinset x, drop G m t y =
      ∑ y, hit G H y * drop G m t y := by
    have f (x : V) : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
    simp only [f,sum_filter,hit_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
      simp [G.adj_comm x y]
  rw [sw] at e
  have a : (∑ y, hit G H y * drop G m t y) + (∑ y, unused G m t H y) ≤
      (t*m+1)*top m t := by
    have r (y : V) (_ : y ∈ univ) :
        hit G H y * drop G m t y + unused G m t H y = (t*m+1)*drop G m t y := by
      unfold unused
      rw [← add_mul,Nat.add_sub_of_le (h.upper y)]
    rw [← sum_add_distrib,sum_congr rfl r,← mul_sum]
    exact Nat.mul_le_mul_left _ h.total_drop
  have p : #(trouble G m t H) ≤ ∑ x ∈ H, loss G m t x := by
    rw [trouble,card_filter]
    apply sum_le_sum
    intro x _
    split <;> omega
  unfold width top at *
  linarith only [a,e,p]

theorem Frame.small_trouble (h : Frame G m t b H) :
    #(trouble G m t H) ≤ top m t := by
  have := h.trouble_bound
  omega

theorem Frame.low_slack (h : Frame G m t b H) (hy : y ∉ H) :
    t*m+1 ≤ hit G H y + unused G m t H y := by
  have a : 1 ≤ drop G m t y := Nat.sub_pos_of_lt (h.low hy)
  have e := Nat.mul_le_mul_left (t*m+1-hit G H y) a
  rw [mul_one] at e
  unfold unused
  omega

theorem Frame.two_columns (h : Frame G m t b H) (hy : y ∉ H) (hz : z ∉ H) (ne : y ≠ z) :
    #(trouble G m t H) + 2*(t*m+1) ≤ top m t + hit G H y + hit G H z := by
  have a := sum_le_sum_of_subset (f := unused G m t H) (subset_univ ({y,z} : Finset V))
  rw [sum_insert (by simpa only [mem_singleton] using ne),sum_singleton] at a
  have := h.trouble_bound
  have := h.low_slack hy
  have := h.low_slack hz
  omega

theorem Frame.walk (h : Frame G m t b H) (x y : V) :
    (∑ z ∈ G.neighborFinset x, co G y z) + (∑ z ∈ G.neighborFinset x, lack G m t y z) =
      G.degree x * t + (if G.Adj x y then t*m+1 else 0) := by
  have a := sum_congr (s₁ := G.neighborFinset x) rfl fun z _ => h.entry y z
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,card_neighborFinset_eq_degree,
    sum_ite_eq,mem_neighborFinset] using a

theorem Frame.exchange (h : Frame G m t b H) (hx : x ∈ H) (hy : y ∈ H) :
    ∑ z ∈ G.neighborFinset x, lack G m t y z =
      ∑ z ∈ G.neighborFinset y, lack G m t x z := by
  have a := h.walk x y
  have c := h.walk y x
  rw [three_steps,h.high hx] at a
  simp only [G.adj_comm x y] at a
  rw [h.high hy] at c
  exact Nat.add_left_cancel (a.trans c.symm)

#print axioms Frame.small_trouble
#print axioms Frame.exchange
end Bounds558.Extremal
