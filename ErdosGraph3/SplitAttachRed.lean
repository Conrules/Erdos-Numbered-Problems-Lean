import ErdosGraph3.SplitAttachSingle

/-!
# Red admission by a single future

For a red clique the marked restrictions check every pair against
the same future vertex. Distinctness is explicit. The statement
does not require any condition on pairs of different futures.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies Trial

variable {X V J : Type} [Fintype X] [Fintype V] [Fintype J]
  {A : Request X} {σ : Law X} {E : SimpleGraph X} {t : Receiver A σ E}
  {T : Laws X A.k} {U : Block X A.k → Prop} {W : Block X A.k → ℝ}
  {a : ℝ}

variable {b L δ H R : ℝ} {D : X → X → X → Prop}

variable {m : ℕ}

open Bounds86

variable {k : ℕ} {S : Finset X} {y : X} {c : Finset X → Bool}

def obstruction (c : Finset X → Bool) (x z y : X) :=
  y = x ∨ y = z ∨ c {y,x,z} ≠ true

def admits (c : Finset X → Bool) (S : Finset X) (y : X) :=
  y ∉ S ∧ MonoOn 3 c (insert y S) true

omit [Fintype X] in
theorem enlarge (h : 2 ≤ S.card) (red : MonoOn 3 c S true)
    (pair : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → ¬ obstruction c x z y) : admits c S y := by
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.erase y).card by
      rw [card_erase_of_mem hy]; omega)
    obtain ⟨ne,l⟩ := mem_erase.mp hx
    exact pair y hy x l ne.symm (Or.inl rfl)
  intro T ht n
  by_cases m : y ∈ T
  · have t : (T.erase y).card = 2 := by rw [card_erase_of_mem m,n]
    obtain ⟨x,z,ne,g⟩ := card_eq_two.mp t
    have sub : T.erase y ⊆ S := by
      intro a ha
      obtain ⟨q,k⟩ := mem_erase.mp ha
      exact (mem_insert.mp (ht k)).resolve_left q
    rw [g] at sub
    have f := pair x (sub (by simp)) z (sub (by simp)) ne
    rw [← insert_erase m,g]
    exact not_not.mp fun u => f (Or.inr (Or.inr u))
  apply red _ _ n
  intro v hv
  exact (mem_insert.mp (ht hv)).resolve_left fun k => m (k ▸ hv)

omit [Fintype X] in
theorem admission {x : Block X k} (p : 1 ≤ k) (g : clique c E k x)
    (v : safe (flag k (obstruction c)) x y) :
    admits c (univ.image (entry k x)) y := by
  have d : (univ.image (entry k x)).card = 2^k := g.1
  refine enlarge (by rw [d]; exact (Nat.pow_le_pow_right (n := 2) (by decide) p))
    g.2.2 ?_
  intro a ha b hb ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact v ⟨(i,j),fun h => ne (congrArg (entry k x) h)⟩

#print axioms enlarge
#print axioms admission
end Bounds562.Star.Attach
