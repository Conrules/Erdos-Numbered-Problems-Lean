import ErdosGraph3.SplitRamseyIntegrate

/-!
# Independent experiments of dyadic length

A block of level i contains 2^i ordered positions. Splitting
the positions into halves makes appending fresh samples and
checking the density domination of every coordinate explicit.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

def Block (V : Type) : ℕ → Type
  | 0 => V
  | i+1 => Block V i × Block V i

instance blockFinite {V : Type} [Fintype V] : (i : ℕ) → Fintype (Block V i)
  | 0 => inferInstanceAs (Fintype V)
  | i+1 =>
    letI := blockFinite (V := V) i
    inferInstanceAs (Fintype (Block V i × Block V i))

def idx : ℕ → Type
  | 0 => Unit
  | i+1 => idx i ⊕ idx i

instance idxFinite : (i : ℕ) → Fintype (idx i)
  | 0 => inferInstanceAs (Fintype Unit)
  | i+1 =>
    letI := idxFinite i
    inferInstanceAs (Fintype (idx i ⊕ idx i))

lemma idx_size (i : ℕ) : Fintype.card (idx i) = 2^i := by
  induction i with
  | zero => exact Fintype.card_unit
  | succ i ih =>
    change Fintype.card (idx i ⊕ idx i) = _
    rw [Fintype.card_sum,ih,pow_succ]
    omega

variable {V : Type} [Fintype V] {σ μ ν : Law V}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

abbrev Laws (V : Type) [Fintype V] (i : ℕ) := Block (Law V) i

def entry {V : Type} : (i : ℕ) → Block V i → idx i → V
  | 0, x, _ => x
  | i+1, x, j => Sum.elim (entry i (Prod.fst x)) (entry i (Prod.snd x)) j

def draw : (i : ℕ) → Laws V i → Law (Block V i)
  | 0, σ => σ
  | i+1, σ => (draw i (Prod.fst σ)).prod (draw i (Prod.snd σ))

def Fits (r : ℝ) (μ : Law V) (i : ℕ) (X : Laws V i) : Prop :=
  ∀ j, Dom r (entry i X j) μ

variable {X Y : Laws V i}

lemma Fits.weaken (u : Fits r μ i X) (l : r ≤ R) : Fits R μ i X :=
  fun j => (u j).mono l

lemma Fits.lift (u : Fits r μ i X) (v : Dom a μ σ) (l : r+a ≤ R) : Fits R σ i X :=
  fun j => (u j).comp v l

lemma Fits.join (u : Fits r μ i X) (v : Fits r μ i Y) :
    Fits r μ (i+1) (X,Y) := by
  intro j
  change idx i ⊕ idx i at j
  cases j with
  | inl j => exact u j
  | inr j => exact v j

def clique (c : Finset V → Bool) (E : SimpleGraph V) (i : ℕ) (x : Block V i) : Prop :=
  let S := univ.image (entry i x)
  #S = 2^i ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → E.Adj u v) ∧ MonoOn 3 c S true

#print axioms idx_size
#print axioms Fits.lift
#print axioms Fits.join
end Bounds562.Split
