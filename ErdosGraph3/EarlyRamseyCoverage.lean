import ErdosGraph3.EarlyRamseyStop

/-!
# Loss of pair coverage in a partial refinement

Keep track of the probability of the union of the labels, under
every permitted law. To refine only a prefix of the tree, charge
the active pairs at each visited level without enumerating the
final cliques.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

variable {σ : Law V} {L H R D δ : ℝ} {F : Family V L}
  {Γ' : Finset (SimpleGraph V)} {s t C : ℕ}

def Covered (μ : Law V) (Γ : Finset (SimpleGraph V)) (r h : ℝ) : Prop :=
  ∀ ν : Law V, Dom r ν μ → h ≤ pr (ν.prod ν) (fun e => Seen Γ e.1 e.2)

theorem start {N : ℕ} (w : 4 * exp R ≤ N) (h : 0 < N) :
    Covered (Law.uniform h) {⊤} R (3/4) := by
  intro ν a
  have t : ∀ v, ν v ≤ 1/4 := by
    intro v
    refine (a v).trans ?_
    change exp R * (N:ℝ)⁻¹ ≤ _
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [w]
  have e : (3:ℝ)/4 ≤ pairs ν ⊤ := by linarith only [spread ν t]
  exact e.trans (avg_mono _ (fun _ => zero_le_one) (fun _ y => ⟨⊤,mem_singleton_self _,y⟩))

lemma lost (ν : Law V) (A : Γ → SimpleGraph V)
    (f : ∀ E ∈ Γ, ∀ x y, E.Adj x y →
      Seen Γ' x y ∨ ∃ e : Γ, (A e).Adj x y)
    (g : ∀ e, pairs ν (A e) ≤ δ) :
    pr (ν.prod ν) (fun x => Seen Γ x.1 x.2) ≤
      pr (ν.prod ν) (fun x => Seen Γ' x.1 x.2) + #Γ * δ := by
  let u : Fin #Γ ≃ Γ := (Fintype.equivFinOfCardEq (Fintype.card_coe Γ)).symm
  refine unionCost (ν.prod ν) _ _ (fun j x => (A (u j)).Adj x.1 x.2) ?_ le_rfl
    (fun j => g (u j))
  rintro ⟨x,y⟩ ⟨E,l,k⟩
  rcases f E l x y k with h|⟨e,h⟩
  · exact .inl h
  exact .inr ⟨u.symm e,by simpa using h⟩

theorem refine_coverage (a : Covered σ Γ R h) (z : #Γ ≤ q) (p : 0 ≤ δ)
    (m : Dom b μ σ) (l : r+b ≤ R) (A : Γ → SimpleGraph V)
    (f : ∀ E ∈ Γ, ∀ x y, E.Adj x y →
      Seen Γ' x y ∨ ∃ e : Γ, (A e).Adj x y)
    (g : ∀ ν, Dom r ν μ → ∀ e, pairs ν (A e) ≤ δ) :
    Covered μ Γ' r (h-q*δ) := by
  intro ν j
  apply sub_le_iff_le_add.mpr
  exact (a ν (j.comp m l)).trans ((lost ν A f (g ν j)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z) p)))

#print axioms start
#print axioms lost
#print axioms refine_coverage
end Bounds562.Early
