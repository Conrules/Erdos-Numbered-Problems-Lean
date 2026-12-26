import ErdosGraph3.BipartiteSlice

/-!
# The vertices with the smaller hit count

Let P be the set of vertices hitting S exactly tm times.
It has d elements and every vertex in S has degree d.
Outside S a vertex of degree at least d must have P as
its entire neighbourhood. In that case adjoining it to S
makes every hit count equal to tm+1.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}

def small (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (S : Finset V) :=
  univ.filter (fun x => hit G S x = t*m)

@[simp] theorem mem_small : x ∈ small G m t S ↔ hit G S x = t*m := by simp [small]

theorem Slice.card_compl (h : Slice G m t S) : #Sᶜ = top m t := by
  rw [Finset.card_compl,h.order,h.card]
  unfold size width
  rw [add_mul,one_mul,Nat.add_sub_cancel_left]

theorem Slice.mark (h : Slice G m t S) (x : V) :
    hit G S x + (if x ∈ small G m t S then 1 else 0) = t*m+1 := by
  rcases h.narrow x with a|a <;> simp [mem_small,a]

theorem Slice.card_small (h : Slice G m t S) : #(small G m t S) = top m t := by
  have e := sum_congr (s₁ := univ) rfl (fun x _ => h.mark x)
  have f : univ.filter (fun x => x ∈ small G m t S) = small G m t S := by ext; simp
  rw [sum_add_distrib,hit_total,h.total,← sum_filter,f,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,card_univ,h.order] at e
  unfold width size top at *
  linarith only [e]

theorem Slice.eq_walk (h : Slice G m t S) (x : V) :
    (∑ y ∈ S, co G x y) + hit G (small G m t S) x = G.degree x * (t*m+1) := by
  have e := sum_congr (s₁ := G.neighborFinset x) rfl (fun z _ => h.mark z)
  have f : (G.neighborFinset x).filter (fun z => z ∈ small G m t S) =
      G.neighborFinset x ∩ small G m t S := by ext; simp
  rw [sum_add_distrib,← sum_filter,f,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,card_neighborFinset_eq_degree] at e
  rw [co_sum]
  exact e

theorem Slice.row (h : Slice G m t S) (hx : x ∈ S) :
    (∑ y ∈ S, co G x y) + t = G.degree x + t * width m t := by
  have e := sum_erase_add S (co G x) hx
  have a : ∑ y ∈ S.erase x, co G x y = ∑ _ ∈ S.erase x, t :=
    sum_congr rfl fun y hy => h.full hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  rw [a,sum_const,smul_eq_mul,co_self] at e
  have b := congrArg (fun w => w*t) (card_erase_add_one hx)
  rw [← h.card]
  linarith

theorem Slice.degree (h : Slice G m t S) (hx : x ∈ S) : G.degree x = top m t := by
  have b (y : V) (hy : y ∈ S) : top m t ≤ G.degree y := by
    by_contra! u
    have l := Nat.mul_le_mul_right (t*m) (show G.degree y ≤ t*m+t by unfold top at u; omega)
    have e := h.eq_walk y
    have f := h.row hy
    unfold width top at f
    linarith only [l,e,f,h.spread,Nat.zero_le (hit G (small G m t S) y)]
  refine (sum_eq_sum_iff_of_le b).mp ?_ x hx |>.symm
  rw [sum_const,smul_eq_mul,h.card,h.total]

theorem Slice.out_bound (h : Slice G m t S) (hx : x ∉ S) :
    ∑ y ∈ S, co G x y ≤ width m t * t := by
  have a := sum_le_sum (s := S) (fun y hy => h.cap (show x ≠ y by rintro rfl; contradiction))
  rwa [sum_const,smul_eq_mul,h.card] at a

theorem Slice.outside (h : Slice G m t S) (hx : x ∉ S) (b : top m t ≤ G.degree x) :
    G.degree x = top m t ∧ G.neighborFinset x = small G m t S := by
  have a := h.eq_walk x
  have e := h.out_bound hx
  have f := hit_le G (small G m t S) x
  rw [h.card_small] at f
  have u : G.degree x ≤ top m t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (t*m))
    unfold width top at *
    linarith only [a,e,f]
  have w := le_antisymm u b
  have i : hit G (small G m t S) x = top m t := by
    rw [w] at a
    unfold width top at *
    linarith only [a,e,f]
  have j : G.neighborFinset x ∩ small G m t S = G.neighborFinset x :=
    eq_of_subset_of_card_le inter_subset_left (by rw [card_neighborFinset_eq_degree,w]; exact i.ge)
  exact ⟨w, j.symm.trans (eq_of_subset_of_card_le inter_subset_right
    (by rw [h.card_small]; exact i.ge))⟩

theorem Slice.extend (h : Slice G m t S) (hx : x ∉ S) (b : top m t ≤ G.degree x) (y : V) :
    hit G (insert x S) y = t*m+1 := by
  rw [hit_insert hx,add_comm]
  have e : G.Adj y x ↔ y ∈ small G m t S := by
    rw [← (h.outside hx b).2,mem_neighborFinset,G.adj_comm]
  simp only [e]
  exact h.mark y

#print axioms Slice.degree
#print axioms Slice.extend
end Bounds558.Extremal
