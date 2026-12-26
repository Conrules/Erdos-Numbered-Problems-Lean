import ErdosGraph3.BipartiteCount

/-!
# An integral second moment at one less than the design order

Write k = m+1, d = tk+1 and n = kd. Suppose a K(2,t+1)-free
graph has total degree at least (n-1)d. A set S of md vertices
can be chosen with average degree at least d. Each hit count
b satisfies (b-tm)(b-tm-1) >= 0. Summing and using at most
t common neighbours per pair in S forces equality throughout.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}

abbrev top (m t : ℕ) := t*m+t+1
abbrev width (m t : ℕ) := m*top m t
abbrev size (m t : ℕ) := (m+1)*top m t

structure Dense (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) : Prop where
  large : 3 ≤ m
  pos : 0 < t
  spread : 2*t+1 < t*m
  order : Fintype.card V = size m t
  edges : size m t * top m t ≤ (∑ x, G.degree x) + top m t
  cap : ∀ ⦃x y⦄, x ≠ y → co G x y ≤ t

structure Slice (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (S : Finset V)
    : Prop extends Dense G m t where
  card : #S = width m t
  total : ∑ x ∈ S, G.degree x = width m t * top m t
  narrow : ∀ x, hit G S x = t*m ∨ hit G S x = t*m+1
  full : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → co G x y = t

theorem Dense.select (h : Dense G m t) :
    ∃ S : Finset V, #S = width m t ∧ width m t * top m t ≤ ∑ x ∈ S, G.degree x := by
  let T := univ.filter fun x => top m t ≤ G.degree x
  by_cases b : width m t ≤ #T
  · obtain ⟨S,u,v⟩ := exists_subset_card_eq b
    refine ⟨S,v,?_⟩
    rw [← v,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.mp (u hx)).2
  have a : size m t = width m t + top m t := by unfold size width; ring
  obtain ⟨S,u,_,v⟩ := exists_subsuperset_card_eq (subset_univ T) (le_of_not_ge b)
    (by rw [card_univ,h.order,a]; omega)
  refine ⟨S,v,?_⟩
  have e : #Sᶜ = top m t := by rw [card_compl,h.order,a,v]; omega
  have l : ∑ x ∈ Sᶜ, G.degree x ≤ ∑ _ ∈ Sᶜ, (t*m+t) := by
    apply sum_le_sum
    intro x hx
    have z : ¬ top m t ≤ G.degree x := fun g =>
      mem_compl.mp hx (u (mem_filter.mpr ⟨mem_univ _,g⟩))
    unfold top at z
    omega
  rw [sum_const,smul_eq_mul,e] at l
  have d := h.edges
  rw [a,← sum_add_sum_compl S] at d
  unfold top at *
  nlinarith only [d,l]

theorem nearest (a b : ℕ) :
    (2*a+1)*b ≤ b^2+a*(a+1) := by
  rcases le_or_gt b a with h|h
  · nlinarith
  · nlinarith

theorem nearest_eq (a b : ℕ) (e : (2*a+1)*b = b^2+a*(a+1)) :
    b = a ∨ b = a+1 := by
  by_contra f
  have h : b+1 ≤ a ∨ a+2 ≤ b := by omega
  rcases h with h|h <;> nlinarith

theorem Dense.row_bound (h : Dense G m t) (xS : x ∈ S) :
    (∑ y ∈ S, co G x y) + t ≤ G.degree x + t * #S := by
  have u := sum_le_sum (s := S.erase x) (fun y hy => h.cap (mem_erase.mp hy).1.symm)
  rw [sum_const,smul_eq_mul] at u
  have a := sum_erase_add S (co G x) xS
  rw [co_self] at a
  have b := congrArg (fun w => w*t) (card_erase_add_one xS)
  linarith

theorem Dense.row_eq (h : Dense G m t) (xS : x ∈ S)
    (e : (∑ y ∈ S, co G x y) + t = G.degree x + t * #S)
    (yS : y ∈ S) (ne : x ≠ y) : co G x y = t := by
  refine (sum_eq_sum_iff_of_le (s := S.erase x) (fun y hy =>
    h.cap (mem_erase.mp hy).1.symm)).mp ?_ y (mem_erase.mpr ⟨ne.symm,yS⟩)
  have a := sum_erase_add S (co G x) xS
  rw [co_self] at a
  rw [sum_const,smul_eq_mul]
  have b := congrArg (fun w => w*t) (card_erase_add_one xS)
  linarith

theorem Dense.slice (h : Dense G m t) (c : #S = width m t)
    (b : width m t * top m t ≤ ∑ x ∈ S, G.degree x) : Slice G m t S := by
  have low (x : V) (_ : x ∈ univ) := nearest (t*m) (hit G S x)
  have high (x : V) (hx : x ∈ S) := h.row_bound hx
  have l := sum_le_sum low
  have u := sum_le_sum high
  simp only [← mul_sum,hit_total,sum_add_distrib,second,sum_const,smul_eq_mul,
    card_univ,h.order,c] at l u
  have tot : ∑ x ∈ S, G.degree x = width m t * top m t := by
    refine le_antisymm ?_ b
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(t*m) by have := h.spread; omega)
    unfold width size top at *
    linarith only [l,u]
  have p := (sum_eq_sum_iff_of_le low).mp
  have q := (sum_eq_sum_iff_of_le high).mp
  have e : ∀ x ∈ univ, (2*(t*m)+1)*hit G S x =
      (hit G S x)^2+t*m*(t*m+1) := by
    apply p
    simp only [← mul_sum,hit_total,sum_add_distrib,second,sum_const,smul_eq_mul,
      card_univ,h.order,tot]
    rw [tot] at l u
    unfold width size top at *
    linarith only [l,u,tot]
  have f : ∀ x ∈ S, (∑ y ∈ S, co G x y) + t = G.degree x + t * #S := by
    apply q
    simp only [sum_add_distrib,sum_const,smul_eq_mul,c,tot]
    rw [tot] at l u
    unfold width size top at *
    linarith only [l,u,tot]
  exact ⟨h,c,tot,fun x => nearest_eq _ _ (e x (mem_univ _)),
    fun _ _ i j n => h.row_eq i (f _ i) j n⟩

#print axioms Dense.slice
end Bounds558.Extremal
