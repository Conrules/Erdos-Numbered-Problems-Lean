import ErdosGraph3.SizeBase
import ErdosGraph3.RadoDelete

/-!
# A local independent set inequality

Apply the weighted counting lemmas of RadoSparse to an undirected graph.
If the maximum degree is D and every neighbourhood has maximum degree
at most E, use activity 1/(1+E). The test parameter y remains free.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

open Bounds112 Bounds112.HardCore Real

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {k D E : ℕ} {y : ℝ}

def Cap (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∀ I ⊆ S, Independent G.Adj I → #I ≤ k

lemma Cap.restrict {T : Finset V} (h : Cap G S k) (sub : T ⊆ S) : Cap G T k :=
  fun I i => h I (i.trans sub)

lemma cap_of_no_clique (no : ¬ (⊤ : SimpleGraph (Fin (k+1))) ⊑ Gᶜ) : Cap G S k := by
  intro I _ hI
  by_contra! bad
  apply no
  have sz : Fintype.card (Fin (k+1)) ≤ Fintype.card I := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact bad
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le sz
  let f (i : Fin (k+1)) : V := e i
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  exact ⟨⟨⟨f,fun {i j} a =>
    ⟨inj.ne a.ne,hI _ (e i).property _ (e j).property (inj.ne a.ne)⟩⟩,inj⟩⟩

lemma rim_eq (G : SimpleGraph V) (x : V) (S : Finset V) : rim G.Adj x S = near G S x := by
  ext y
  simp only [in_rim, mem_near, Touch]
  exact and_congr_right fun _ => ⟨fun h => h.2.elim id (fun a => a.symm),
    fun h => ⟨h.ne,.inl h⟩⟩

lemma sparse_of_max (h : ∀ x ∈ S, deg G S x ≤ D) : Sparse G.Adj S D := by
  intro x hx
  rw [Bounds112.degree,rim_eq]
  exact Nat.cast_le.mpr (h x hx)

lemma occupancy_test (h : Sparse G.Adj S E) (hy : 0 < y) :
    (1 + log y) * ((1 + E : ℝ)⁻¹ + Z G.Adj S (1 + E : ℝ)⁻¹) ≤
      (1 + log y + y * (1 + E)) * (1 + E : ℝ)⁻¹ + 2 * Y G.Adj S (1 + E : ℝ)⁻¹ := by
  have p : 0 < (1 + E : ℝ) := by positivity
  have ht := inv_pos.mpr p
  have sm : 1 + (1 + E : ℝ) * (1 + E : ℝ)⁻¹ ≤ 2 := by
    rw [mul_inv_cancel₀ p.ne']
    norm_num
  have m := (h.moment ht).trans (mul_le_mul_of_nonneg_right sm (Y_nonneg _ _ ht.le))
  have u := Z_pos G.Adj S ht
  have r := mul_le_mul_of_nonneg_left (Z_upper G.Adj S ht) u.le
  have j := tangent u hy
  linarith only [m,r,j,show y * (1 + E) * (1 + E : ℝ)⁻¹ = y by
    rw [mul_assoc,mul_inv_cancel₀ p.ne',mul_one]]

theorem local_order (cap : Cap G S k) (red : ∀ x ∈ S, deg G S x ≤ D)
    (loc : ∀ x ∈ S, ∀ z ∈ near G S x, deg G (near G S x) z ≤ E)
    (hy : 1 ≤ y) : (1 + log y) * (#S : ℝ) ≤ k * (1 + log y + y * (1 + E) + D * 2) := by
  have p : 0 < (1 + E : ℝ) := by positivity
  have yp : 0 < y := by linarith
  have l := log_nonneg hy
  apply (sparse_of_max red).order (inv_pos.mpr p) (by norm_num) (by positivity)
    cap
  intro x hx R s
  rw [rim_eq] at s
  exact occupancy_test ((sparse_of_max (loc x hx)).sub s) yp

#print axioms cap_of_no_clique
#print axioms local_order
end Bounds567
