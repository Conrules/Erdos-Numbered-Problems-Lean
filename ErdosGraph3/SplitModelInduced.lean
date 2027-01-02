import ErdosGraph3.SplitModelTests

/-!
# Inducing an expansion on a subset of its positions

Removing positions keeps the host of each surviving triple intact.
The local tests carry over without any change of parameters and the
three numerical coefficients can only decrease.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable {U V R T : Finset (Finset I)} {G W : Finset I → (I → X) → ℝ}

variable [Fintype I] [Fintype X] {S : I → Law X}

variable {O Z : Finset I}

omit [Fintype I] [Fintype X] in
theorem host_id (U : Finset (Finset I)) (h : e ⊆ O) :
    host (host U O) e = host U e := by
  ext b
  simp only [host,mem_filter]
  exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,v.2.trans h⟩,v.2⟩⟩

theorem induced (t : Triples S U T G W L D p η ε) (O : Finset I) :
    Triples S (host U O) (host T O) G W L D p η ε := by
  refine ⟨t.graph.mono (filter_subset _ _), t.pos,t.middle,t.simple.mono (filter_subset _ _),?_⟩
  intro e h
  obtain ⟨m,n⟩ := mem_filter.mp h
  rw [host_id U n]
  exact t.test e m

theorem mult_mono {a b c d : ℕ} (h : 1 ≤ p) (j : a ≤ c) (k : b ≤ d) :
    p^(a+b) ≤ p^(c+d) := pow_le_pow_right₀ h (Nat.add_le_add j k)

theorem mid_mono {a b c d : ℕ} (h : 1 ≤ p) (v : 0 ≤ η) (u : 0 ≤ D) (j : a ≤ c)
    (k : b ≤ d) : middle a b D p η ≤ middle c d D p η := by
  have z := zero_le_one.trans h
  unfold middle
  gcongr

theorem fine_mono {a b c d : ℕ} (h : 1 ≤ p) (v : 0 ≤ η) (w : 0 ≤ ε) (l : 0 ≤ L)
    (u : 0 ≤ D) (j : a ≤ c) (k : b ≤ d) : Delete.sharp a b L D p η ε ≤ Delete.sharp c d L D p η ε := by
  have z := zero_le_one.trans h
  unfold Delete.sharp
  gcongr

#print axioms induced
#print axioms mid_mono
#print axioms fine_mono
end Bounds562.Star.Model
