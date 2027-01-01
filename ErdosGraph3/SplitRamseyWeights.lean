import ErdosGraph3.SplitRamseyCross

/-!
# Products on the old, new and combined lists

The added factors use all cross pairs and the internal pairs
of the new half. The product on the old half therefore embeds
without a duplicate factor. The square of the list length is
a convenient upper bound for the number of factors.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {V : Type} [Fintype V] {σ μ ν : Law V}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

variable {X Y : Laws V i} {F : Family V L}
  {w u : Block V i → ℝ} {K : Block V (i+1) → ℝ}

def Bundle (F : Family V L) (d : ℝ) :
    (i : ℕ) → Laws V i → (Block V i → ℝ) → Prop
  | 0, _, w => ∀ x, w x = 1
  | i+1, X, w => ∃ l u k, Bundle F d i (Prod.fst X) l ∧ Bundle F d i (Prod.snd X) u ∧
    Across F d i (Prod.fst X) (Prod.snd X) k ∧
    ∀ x y, w (x,y) = l x * (u y * k (x,y))

def Fresh (F : Family V L) (d : ℝ) (i : ℕ) (X Y : Laws V i)
    (K : Block V (i+1) → ℝ) : Prop :=
  ∃ u k, Bundle F d i Y u ∧ Across F d i X Y k ∧ ∀ x y, K (x,y) = u y * k (x,y)

lemma Bundle.one (F : Family V L) (h : 1 ≤ d) (i : ℕ) (X : Laws V i) :
    Bundle F d i X (fun _ => 1) := by
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    exact ⟨_,_,_,ih (Prod.fst X),ih (Prod.snd X),
      Across.one F h (Prod.fst X) (Prod.snd X),fun _ _ => by norm_num⟩

lemma Bundle.mono (z : Bundle F d i X w) (h : d ≤ b) : Bundle F b i X w := by
  induction i with
  | zero => exact z
  | succ i ih =>
    obtain ⟨l,u,k,v,j,e,g⟩ := z
    exact ⟨l,u,k,ih v,ih j,e.mono h,g⟩

lemma Fresh.append (z : Bundle F d i X w) (v : Fresh F b i X Y K)
    (j : d ≤ h) (e : b ≤ h) :
    Bundle F h (i+1) (X,Y) (fun s => w (Prod.fst s) * K s) := by
  obtain ⟨u,k,x,y,g⟩ := v
  exact ⟨w,u,k,z.mono j,x.mono e,y.mono e,fun s t => congrArg (w s * ·) (g s t)⟩

lemma Bundle.bounds (z : Bundle F d i X w) (l : 0 ≤ L) (s : Block V i) :
    0 ≤ w s ∧ w s ≤ exp (((2:ℝ)^i)^2*L) := by
  induction i with
  | zero =>
    rw [show w s = 1 from z s]
    exact ⟨zero_le_one,one_le_exp (by positivity)⟩
  | succ i ih =>
    obtain ⟨a,u,k,v,j,e,g⟩ := z
    change Block V i × Block V i at s
    obtain ⟨x,y⟩ := s
    rw [g x y]
    obtain ⟨v₀,v₁⟩ := ih v x
    obtain ⟨j₀,j₁⟩ := ih j y
    obtain ⟨e₀,e₁⟩ := e.bounds x y
    refine ⟨mul_nonneg v₀ (mul_nonneg j₀ e₀),?_⟩
    refine (mul_le_mul v₁ (mul_le_mul j₁ e₁ e₀ (exp_pos _).le)
      (mul_nonneg j₀ e₀) (exp_pos _).le).trans ?_
    rw [←exp_add,←exp_add,exp_le_exp,pow_succ (2:ℝ) i]
    linarith only [show 0 ≤ ((2:ℝ)^i)^2*L by positivity]

lemma Fresh.pos (z : Fresh F d i X Y K) (l : 0 ≤ L) (s : Block V (i+1)) : 0 ≤ K s := by
  obtain ⟨u,k,v,e,g⟩ := z
  change Block V i × Block V i at s
  obtain ⟨x,y⟩ := s
  rw [g x y]
  exact mul_nonneg (v.bounds l y).1 (e.bounds x y).1

#print axioms Bundle.one
#print axioms Fresh.append
#print axioms Bundle.bounds
#print axioms Fresh.pos
end Bounds562.Split
