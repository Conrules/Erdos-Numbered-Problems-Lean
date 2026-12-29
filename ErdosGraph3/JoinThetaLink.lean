import ErdosGraph3.JoinThetaFrame

/-!
# The local inequality in a graph avoiding a bipartite join

Prune the link only for the purpose of finding the theta.
The original link supplies any leaves needed at the root.
Charge the pruning cost to the two parts instead of the
entire vertex set. When k=0 no pruning is needed.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

variable [Fintype V]

lemma Frame.extend (h : Frame G J x y A B) (f : Vert t ↪ V) (r : Routes J f)
    (a : aligns A B f) (w : needed t k ≤ D J (f (.inl false))) :
    cone t k ⊑ G := by
  obtain ⟨g,j,d⟩ := choose_leaves f w
  have l (z) (u : z ∈ A) : G.Adj x z := mem_ns.mp (mem_erase.mp (h.left u)).2
  have m (z) (u : z ∈ B) : G.Adj y z := mem_ns.mp (mem_erase.mp (h.right u)).2
  have b (i : Fin k) : g i ∈ B := h.sides.mem_of_mem_adj a.1 (j i)
  refine build_cone h.edge f g ?_ (fun i => h.avoid (.inr (b i))) d ?_
    (fun i => h.sub (j i)) ?_ (fun i => m _ (b i))
  · rintro ((_ | _) | ⟨i,_ | _⟩)
    · exact h.avoid (.inl a.1)
    · exact h.avoid (.inr a.2.1)
    · exact h.avoid (.inr (a.2.2 i).1)
    exact h.avoid (.inl (a.2.2 i).2)
  · exact fun i => ⟨h.sub (r i).1,h.sub (r i).2.1,h.sub (r i).2.2⟩
  rintro ((_ | _) | ⟨i,_ | _⟩)
  · exact l _ a.1
  · exact m _ a.2.1
  · exact m _ (a.2.2 i).1
  exact l _ (a.2.2 i).2

theorem Frame.clean (h : Frame G J x y A B) (ht : 0 < t) (free : ¬cone t k ⊑ G) :
    ¬theta t ⊑ Leaf.kept J (needed t k) := by
  intro e
  obtain ⟨f,q⟩ := isContained_iff_exists_le_comap.mp e
  have r := routes_of_theta q
  have g : Routes J f := fun i => ⟨(r i).1.1,(r i).2.1.1,(r i).2.2.1⟩
  let i : Fin t := ⟨0,ht⟩
  have w := (r i).1.2.1
  apply free
  rcases h.sides.mem_of_adj (g i).1 with p|p
  · exact h.extend f g (oriented ht h.sides g p.1) w
  exact h.flip.extend f g (oriented ht h.sides.symm g p.1) w

omit [Fintype V] in
lemma count_box (G : SimpleGraph V) (A B : Finset V) :
    ∑ x ∈ A, ∑ y ∈ B, Leaf.indicator G x y = #(box G A B) := by
  have e := box_rows G A B (fun _ _ => (1 : ℕ))
  rw [sum_const,smul_eq_mul,mul_one] at e
  exact e.symm

lemma lost_part (J : SimpleGraph V) (A B : Finset V) (s : ℕ) :
    ∑ x ∈ A, ∑ y ∈ B, Leaf.lost J s x y ≤ #A * (s-1) := by
  calc
    _ ≤ ∑ _ ∈ A, (s-1) := by
      apply sum_le_sum
      intro x _
      exact (sum_le_sum_of_subset (subset_univ _)).trans (Leaf.lost_row J s x)
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem clean_cost (p : Parts J A B) (s : ℕ) :
    J.edgeSet.ncard ≤ (Leaf.kept J s).edgeSet.ncard + (s-1)*(#A+#B) := by
  have b : Parts (Leaf.kept J s) A B := ⟨p.disjoint,fun _ _ h => p.mem_of_adj h.1⟩
  have v := sum_le_sum (s := A) fun x _ =>
    sum_le_sum (s := B) fun y _ => Leaf.lost_charge J s x y
  simp only [sum_add_distrib,count_box,box_size p,box_size b] at v
  rw [sum_comm (f := fun x y => Leaf.lost J s y x)] at v
  exact v.trans ((Nat.add_le_add (Nat.add_le_add le_rfl (lost_part J A B s))
    (lost_part J B A s)).trans_eq (by ring))

def fee (t k : ℕ) := (needed t k-1)+2*t

theorem Frame.cubic (h : Frame G J x y A B) (ht : 0 < t) (free : ¬cone t k ⊑ G) :
    (J.edgeSet.ncard - fee t k * (#A+#B))^3 ≤ (t-1)*t*#A^2*#B^2 := by
  have p : Parts (Leaf.kept J (needed t k)) A B :=
    ⟨h.sides.disjoint,fun _ _ w => h.sides.mem_of_adj w.1⟩
  apply le_trans _ (unbalanced_theta (h.clean ht free) p)
  apply Nat.pow_le_pow_left
  have z := clean_cost h.sides (needed t k)
  rw [fee,add_mul]
  omega

theorem link_cubic (e : G.Adj x y) (ht : 0 < t) (free : ¬cone t k ⊑ G)
    (u : A ⊆ (ns G x).erase y) (v : B ⊆ (ns G y).erase x) (d : Disjoint A B) :
    (#(box G A B) - fee t k * (#A+#B))^3 ≤ (t-1)*t*#A^2*#B^2 := by
  let J := G.between (A : Set V) (B : Set V)
  have p : Parts J A B := between_isBipartiteWith (by simpa using d)
  have f : Frame G J x y A B := ⟨e,u,v,p,between_le⟩
  have q : box G A B = box J A B := by
    ext z
    simp only [mem_box,J,between_adj,mem_coe]
    tauto
  rw [q,box_size p]
  exact f.cubic ht free

#print axioms Frame.extend
#print axioms Frame.clean
#print axioms clean_cost
#print axioms link_cubic
end Bounds766.Join
