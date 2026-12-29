import ErdosGraph3.FanoFree
import ErdosGraph3.MinusEdgeBipartite

/-!
# The balanced seven-layer construction

Use the same symmetric relation between two copies of the
point set. A loop now becomes an ordinary edge, so each of
the 7p² points in each part has degree exactly 4p.
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph Bounds766.Squares Bounds766.Missing
open Filter
open scoped Topology ENat
open scoped Classical

variable {W : Type*} [Fintype W] {F : Type*} [Field F]
  {n p : ℕ} {c C : ℝ}

def side (W : Type*) [Fintype W] (b : Bool) := ({b}:Finset Bool) ×ˢ (univ : Finset W)

lemma side_size (b : Bool) : #(side W b) = Fintype.card W := by simp [side]

def Parts (G : SimpleGraph (Bool × W)) :=
  G.IsBipartiteWith (side W false) (side W true)

lemma parts {G : SimpleGraph (Bool × W)} (h : ∀ ⦃a b⦄, G.Adj a b → a.1 ≠ b.1) :
    Parts G := by
  constructor
  · rw [Set.disjoint_left]
    simp [side]
  intro a b t
  have ne := h t
  simp [side]
  cases a with | mk i a =>
    cases b with | mk j b =>
      cases i <;> cases j <;> simp_all

def lift (L : Layout F) : SimpleGraph (Bool × Pt F) where
  Adj a b := a.1 ≠ b.1 ∧ Link L a.2 b.2
  symm := ⟨fun _ _ t => ⟨t.1.symm,t.2.symm⟩⟩
  loopless := ⟨fun _ t => t.1 rfl⟩

omit [Field F] in
lemma apart {a b : Bool × Pt F} {i : Bool} (ab : a ≠ b)
    (u : a.1 ≠ i) (v : b.1 ≠ i) : a.2 ≠ b.2 := by
  intro e
  apply ab
  exact Prod.ext (by cases i <;> simp_all) e

theorem lift_free (L : Layout F) : hole.Free (lift L) := by
  apply Avoid.free
  intro a b c x y z ab ac bc xy xz yz ax ay az bx by' bz cx cy
  exact (impossible (apart ab ax.1 bx.1) (apart ac ax.1 cx.1) (apart bc bx.1 cx.1)
    (apart xy ax.1.symm ay.1.symm) (apart xz ax.1.symm az.1.symm)
    (apart yz ay.1.symm az.1.symm)
    ax.2 ay.2 az.2 bx.2 by'.2 bz.2 cx.2 cy.2).elim

variable [Fintype F]

lemma regular (L : Layout F) (a : Bool × Pt F) : D (lift L) a = 4*Fintype.card F := by
  let f : Pt F → Bool × Pt F := fun b => (!a.1,b)
  have v : ns (lift L) a = (pool L a.2).image f := by
    ext b
    rw [mem_ns,mem_image]
    constructor
    · intro t
      have d : (!a.1) = b.1 := by
        have := t.1
        cases h : a.1 <;> simp_all
      exact ⟨b.2,in_pool.mpr t.2,Prod.ext d rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨by simp [f],in_pool.mp hx⟩
  rw [D,v,card_image_of_injective _ (show Function.Injective f from
    fun x y e => (congrArg Prod.snd e : (f x).2 = (f y).2)),pool_size]

theorem lift_size (L : Layout F) :
    (lift L).edgeSet.ncard = 28*(Fintype.card F)^3 := by
  have h := total_degree (lift L)
  simp_rw [regular] at h
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_bool,points] at h
  linarith only [h]

#print axioms lift_free
#print axioms regular
#print axioms lift_size
end Bounds766.Fano
