import ErdosGraph3.JoinThetaPairs

/-!
# An unbalanced count of light paths

Fix the middle edge, oriented from A to B. Each endpoint
loses at most 2t choices. The two outside vertices land in
B and A respectively, so the overlap cost in the general
graph estimate vanishes.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

variable [Fintype V]

def good (G : SimpleGraph V) (t : ℕ) (u v : V) :=
  (ns G u).filter (fun x => ¬Heavy G t v x)

lemma good_size (f : ¬theta t ⊑ G) (h : G.Adj u v) :
    D G u - 2*t ≤ #(good G t u v) := by
  have k := heavy_budget f h.ne.symm
  have w := card_filter_add_card_filter_not (s := ns G u) (Heavy G t v)
  unfold D good
  omega

def mark (G : SimpleGraph V) (t : ℕ) (p q : V × V) : ℕ :=
  if Light G t q.1 q.2 p.1 p.2 then 1 else 0

lemma good_pairs (f : ¬theta t ⊑ G) (s : Parts G A B)
    {p : V × V} (h : p ∈ box G A B) :
    (D G p.1 - 2*t)*(D G p.2 - 2*t) ≤ ∑ q ∈ B ×ˢ A, mark G t p q := by
  obtain ⟨a,b,e⟩ := mem_box.mp h
  apply (Nat.mul_le_mul (good_size f e) (good_size f e.symm)).trans
  simp only [mark,← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [← card_product]
  apply card_le_card
  intro q hq
  obtain ⟨u,v⟩ := mem_product.mp hq
  obtain ⟨x,g⟩ := mem_filter.mp u
  obtain ⟨y,k⟩ := mem_filter.mp v
  have i := mem_ns.mp x
  have j := mem_ns.mp y
  have r : q.1 ∈ B := s.mem_of_mem_adj a i
  have w : q.2 ∈ A := s.symm.mem_of_mem_adj b j
  refine mem_filter.mpr ⟨mem_product.mpr ⟨r,w⟩,⟨i.symm,e,j.symm⟩,?_,?_,?_⟩
  · rwa [heavy_comm]
  · rwa [heavy_comm]
  intro l
  exact Set.disjoint_left.mp s.disjoint (s.symm.mem_of_mem_adj r l) b

lemma mark_sum (f : ¬theta t ⊑ G) (A B : Finset V) (q : V × V) :
    ∑ p ∈ box G A B, mark G t p q ≤ (t-1)*t := by
  have g : box G A B ⊆ (univ : Finset V) ×ˢ (univ : Finset V) :=
    fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩
  apply (sum_le_sum_of_subset g).trans
  rw [sum_product]
  exact light_bound f q.1 q.2

theorem good_total (f : ¬theta t ⊑ G) (s : Parts G A B) :
    ∑ p ∈ box G A B, (D G p.1 - 2*t)*(D G p.2 - 2*t) ≤ (t-1)*t*#A*#B := by
  apply (sum_le_sum fun _ h => good_pairs f s h).trans
  rw [sum_comm]
  apply (sum_le_sum fun q _ => mark_sum f A B q).trans_eq
  rw [sum_const,smul_eq_mul,card_product]
  ring

#print axioms good_pairs
#print axioms good_total
end Bounds766.Join
