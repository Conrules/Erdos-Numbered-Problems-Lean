import ErdosGraph3.SplitRamseyCover

/-!
# A finite set of numerical inequalities for the refinement

Index by remaining rounds. Round zero evaluates the final
pairs. There is one common family of admissible pair weights.
The cuts may depend on all previously chosen classes at a level.
Only the sizes 2,4,...,2^p occur as child targets.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {V : Type} [Fintype V] {σ μ ν : Law V}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

variable {F : Family V L} {c : Finset V → Bool} {E G A : SimpleGraph V}
  {D B δ : ℝ}

structure Plan (p : ℕ) (L : ℝ) where
  radius : ℕ → ℝ
  depth : ℕ → ℝ
  added : ℕ → ℝ
  shift : ℕ → ℝ
  H : ℝ
  δ : ℝ
  cap : 0 ≤ L
  nonneg : 0 ≤ δ
  start : exp (-depth 0) ≤ δ
  cost : ∀ i ≤ p, 1 ≤ depth i
  laws : ∀ i ≤ p, 1 ≤ radius i
  pos : ∀ i < p, 0 ≤ added i
  law_step : ∀ i < p, radius i + shift i ≤ radius (i+1)
  weight_step : ∀ i < p, depth i + added i + log 2 ≤ depth (i+1)
  error_step : ∀ i < p, depth i + ((2:ℝ)^(i+1))^2 * L + log 2 ≤ H

def Provides (F : Family V L) (c : Finset V → Bool) (P : Plan p L) (n q : ℕ) : Prop :=
  ∀ i < p, ∀ (σ : Law V) (S : Finset (SimpleGraph V)), #S ≤ q →
    ∃ μ : Law V, Dom (P.shift i) μ σ ∧
      ∀ E ∈ S, ∃ (A : SimpleGraph V) (H : Fin n → SimpleGraph V),
        Cut F c σ μ (P.shift i) (P.radius i) (P.added i) P.H (P.depth i) P.δ (i+1) E A H

variable {P : Plan p L} {S : Finset (SimpleGraph V)}

theorem next_level (z : Provides F c P n q) (v : i < p) (m : #S ≤ q)
    (u : ∀ E ∈ S, Rare F c σ (P.radius (i+1)) (P.depth (i+1)) (i+1+1) E) :
    ∃ (μ : Law V) (T : Finset (SimpleGraph V)), Dom (P.shift i) μ σ ∧ #T ≤ #S*n ∧
      (∀ G ∈ T, Rare F c μ (P.radius i) (P.depth i) (i+1) G) ∧
      ∀ ν, Dom (P.radius i) ν μ → ∀ a : ℝ, (∀ G ∈ T, pairs ν G ≤ a) →
        ∀ E ∈ S, pairs ν E ≤ P.δ+n*a := by
  obtain ⟨μ,j,w⟩ := z i v σ S m
  choose A H t using (fun e : S => w e e.2)
  let T := S.attach.biUnion (fun e => univ.image (H e))
  refine ⟨μ,T,j,?_,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _e ∈ S.attach, n := by
        apply sum_le_sum
        intro e _
        exact card_image_le.trans (by simp)
      _ = _ := by simp
  · intro G h
    obtain ⟨e,_,y⟩ := mem_biUnion.mp h
    obtain ⟨k,_,rfl⟩ := mem_image.mp y
    exact (t e).small (u e e.2) j P.cap (zero_le_one.trans (P.laws i v.le))
      (P.law_step i v) (zero_le_one.trans (P.cost i v.le)) (P.pos i v)
      (P.weight_step i v) (P.error_step i v) k
  intro ν h a l E e
  apply (t ⟨E,e⟩).total h
  intro k
  exact l _ (mem_biUnion.mpr ⟨⟨E,e⟩,mem_attach _ _,mem_image_of_mem _ (mem_univ k)⟩)

#print axioms next_level
end Bounds562.Split
