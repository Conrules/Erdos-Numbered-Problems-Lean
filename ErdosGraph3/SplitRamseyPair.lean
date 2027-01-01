import ErdosGraph3.SplitRamseyRare

/-!
# At the last level every edge is a red pair

Only the unit weights are needed for this conversion. At the
complete graph the same statistic is the probability of two
distinct independent samples, bounded below by the largest
permitted point mass subtracted from one.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {V : Type} [Fintype V] {σ μ ν : Law V}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

variable {F : Family V L} {c : Finset V → Bool} {E G A : SimpleGraph V}
  {D B δ : ℝ}

def pairs (μ : Law V) (E : SimpleGraph V) :=
  pr (μ.prod μ) (fun x => E.Adj x.1 x.2)

omit [Fintype V] in
lemma pair_clique (c : Finset V → Bool) {x y : V} (g : E.Adj x y) :
    clique c E 1 (x,y) := by
  have e : (univ : Finset (idx 1)).image (entry 1 (V := V) (x,y)) = {x,y} := by
    ext z
    simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨a,rfl⟩
      change idx 0 ⊕ idx 0 at a
      cases a with
      | inl a => exact .inl rfl
      | inr a => exact .inr rfl
    rintro (rfl|rfl)
    · exact ⟨Sum.inl (α := idx 0) (β := idx 0) (),rfl⟩
    exact ⟨Sum.inr (α := idx 0) (β := idx 0) (),rfl⟩
  unfold clique
  rw [e]
  have o : #({x,y} : Finset V) = 2 := by simp [g.ne]
  refine ⟨o,?_,?_⟩
  · intro u i v j l
    simp only [mem_insert,mem_singleton] at i j
    rcases i with rfl|rfl <;> rcases j with rfl|rfl <;>
      first | contradiction | exact g | exact g.symm
  intro S a b
  have := card_le_card a
  omega

lemma Rare.pair (z : Rare F c μ r d 1 E) (u : Dom r ν μ) (v : 1 ≤ d) :
    pairs ν E ≤ exp (-d) := by
  have a : Fits r μ 0 ν := fun _ => u
  have h := z _ (a.join a) _ (Bundle.one F v _ _)
  exact (avg_mono (ν.prod ν) (w := fun _ => 1) (fun _ => zero_le_one)
    (P := fun x => E.Adj x.1 x.2) (Q := clique c E 1)
    (fun _ g => pair_clique c g)).trans h

lemma distinct (μ : Law V) : pairs μ ⊤ + ∑ x, μ x * μ x = 1 := by
  unfold pairs pr avg
  rw [Fintype.sum_prod_type,←sum_add_distrib,←μ.total]
  apply sum_congr rfl
  intro x _
  have e : ∑ y, (if x = y then μ x * μ y else 0) = μ x * μ x := by simp
  rw [←e,←sum_add_distrib]
  calc
    _ = ∑ y, μ x * μ y := by
      apply sum_congr rfl
      intro y _
      by_cases h : x = y <;> simp [SimpleGraph.top_adj,h,Law.prod,μ.total]
    _ = μ x := by rw [←Finset.mul_sum,μ.total,mul_one]

theorem spread (μ : Law V) (h : ∀ x, μ x ≤ a) : 1-a ≤ pairs μ ⊤ := by
  have g : ∑ x, μ x * μ x ≤ a := by
    refine le_trans (b := ∑ x, μ x * a)
      (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.pos x)) ?_
    rw [←Finset.sum_mul,μ.total,one_mul]
  linarith only [distinct μ,g]

#print axioms Rare.pair
#print axioms spread
end Bounds562.Split
