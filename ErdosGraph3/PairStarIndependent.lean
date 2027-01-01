import ErdosGraph3.PairStarDyadic

/-!
# Independent sampling on sublists of a dyadic block

Compute products of arbitrary one-variable probes. In particular
the identity holds for indicators of specified outcomes. It will
justify adding dummy leaves without changing the event probability.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

def productLaw (S : I → Law X) : Law (I → X) where
  prob x := ∏ i, S i (x i)
  pos x := prod_nonneg (fun i _ => (S i).pos (x i))
  total := by
    rw [←Fintype.prod_sum (κ := fun _ => X) (fun i y => S i y)]
    simp only [Law.total,prod_const_one]

def pack {U : Type} : (m : ℕ) → (idx m → U) → Block U m
  | 0, f => f ()
  | m+1, f => (pack m (fun i => f (Sum.inl i)),pack m (fun i => f (Sum.inr i)))

lemma unpack {U : Type} (m : ℕ) (f : idx m → U) (i : idx m) :
    entry m (pack m f) i = f i := by
  induction m with
  | zero =>
    change Unit at i
    cases i
    rfl
  | succ m ih =>
    change idx m ⊕ idx m at i
    cases i with
    | inl j => exact ih (fun u => f (Sum.inl u)) j
    | inr j => exact ih (fun u => f (Sum.inr u)) j

lemma probe (m : ℕ) (S : Laws X m) (f : idx m → X → ℝ) :
    mean (draw m S) (fun x => ∏ j, f j (entry m x j)) =
      ∏ j, mean (entry m S j) (f j) := by
  induction m with
  | zero =>
    change mean (show Law X from S) (fun x => ∏ j : Unit, f j x) =
      ∏ j : Unit, mean (show Law X from S) (f j)
    simp
  | succ m ih =>
    let g := fun j : idx m => f (Sum.inl j)
    let h := fun j : idx m => f (Sum.inr j)
    change mean ((draw m (Prod.fst S)).prod (draw m (Prod.snd S)))
      (fun x => ∏ j : idx m ⊕ idx m, f j (entry (m+1) x j)) =
        ∏ j : idx m ⊕ idx m, mean (entry (m+1) S j) (f j)
    simp only [Fintype.prod_sum_type]
    change mean ((draw m (Prod.fst S)).prod (draw m (Prod.snd S)))
      (fun x => (∏ j, g j (entry m x.1 j)) * ∏ j, h j (entry m x.2 j)) =
      (∏ j, mean (entry m (Prod.fst S) j) (g j)) *
        ∏ j, mean (entry m (Prod.snd S) j) (h j)
    rw [←ih _ g,←ih _ h,split]
    simp only [left,right]

omit [DecidableEq I] in
lemma subprobe (S : Laws X m) (e : I ↪ idx m) (f : I → X → ℝ) :
    mean (draw m S) (fun x => ∏ i, f i (entry m x (e i))) =
      ∏ i, mean (entry m S (e i)) (f i) := by
  let g := Function.extend e f (fun _ _ => (1:ℝ))
  have w : ∀ j, j ∉ Set.range e → g j = (fun _ => 1) :=
    fun j h => Function.extend_apply' _ _ _ h
  have h : ∀ i, g (e i) = f i := e.injective.extend_apply _ _
  refine (mean_eq _ (g := fun x => ∏ j, g j (entry m x j)) ?_).trans ?_
  · intro x
    exact Fintype.prod_of_injective e e.injective _ _
      (fun j v => by rw [w j v]) (fun i => by rw [h])
  rw [probe]
  exact (Fintype.prod_of_injective e e.injective _ _
    (fun j v => by rw [w j v,mean_const]) (fun i => by rw [h])).symm

#print axioms probe
#print axioms subprobe
end Bounds562.Star
