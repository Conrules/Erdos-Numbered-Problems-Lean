import ErdosGraph3.BipartiteCubicPaste
import ErdosGraph3.NormPairProjectInterval

/-!
# Projective norm colours as row permutations

On each colour permute rows of the projective incidence
matrix from the three-by-three case of Erdős 714. The
infinite points participate in every colour.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds714.Norm Bounds714.Norm.Project
variable {F K : Type} [Field F] [Field K] [Algebra F K] {σ : K →+* K}
  {q k p m r n s : ℕ}

/-- At infinity the scaling is reversed. -/
def shift (i : Fˣ) : Option K × Fˣ → V K Fˣ Fˣ
  | (some x,a) => .inl (x,i*a)
  | (none,a) => .inr (a/i)

omit [Field K] [Algebra F K] in
lemma shift_inj (i : Fˣ) : Function.Injective (shift (K:=K) i) := by
  rintro ⟨(_|x),a⟩ ⟨(_|y),b⟩ h <;> simp [shift] at h ⊢
  all_goals exact h

def Tone (σ : K →+* K) (i : Fˣ) (P Q : Option K × Fˣ) :=
  Link σ (label F K) (Function.Embedding.refl _) (shift i P) (shift 1 Q)

theorem tone_free (σ : K →+* K) (i : Fˣ) (f g : Fin 3 → Option K × Fˣ)
    (a : Function.Injective f) (b : Function.Injective g)
    (z : ∀ j l, Tone σ i (f j) (g l)) : False := by
  let h := Project.graph σ (nz (F:=F) (K:=K)) (Function.Embedding.refl _)
  have e : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ h :=
    Moment.contain ⟨shift i ∘ f,(shift_inj i).comp a⟩ ⟨shift 1 ∘ g,(shift_inj 1).comp b⟩ z
  exact Project.free σ (nz (F:=F) (K:=K)) (inj F K) (Function.Embedding.refl _) e

lemma label_mul (i j : Fˣ) : label F K (i*j) = label F K i * label F K j := by
  rw [label,label,label,Units.val_mul,map_mul]

lemma finite_iff (x y : K) (i a b : Fˣ) : Tone σ i (some x,a) (some y,b) ↔
    N σ (-x+y) = label F K i * label F K (a*b) := by
  change N σ (-x+y) = label F K (i*a) * label F K (1*b) ↔ _
  rw [one_mul,label_mul,label_mul a b,mul_assoc]

#print axioms shift_inj
#print axioms tone_free
#print axioms finite_iff
end Bounds558.Cubic
