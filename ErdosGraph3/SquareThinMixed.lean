import ErdosGraph3.SquareThinTag

/-!
# Both colours occur in each original triangle

Every choice of bits yields a triangle-free graph meeting the
four-vertex edge cap. The edges that were removed are triangle-free
as well. This second fact will control the number of assignments.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

variable [Fintype V] {σ τ : Finset (Finset V)}

lemma mixed (h : Thin G) (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj x z)
    (σ : Finset (Finset V)) (P : Prop)
    (u : keep G σ {x,y} ↔ P) (v : keep G σ {y,z} ↔ P) (w : keep G σ {x,z} ↔ P) :
    False := by
  have e : tag G {y,z} = {x,y,z} := by
    rw [same_tag h b c.symm a.symm];ext; simp;tauto
  have f : tag G {x,z} = {x,y,z} := by
    rw [same_tag h c b.symm a];ext; simp;tauto
  have t : ({x,y,z} : Finset V).Nonempty := ⟨x,by simp⟩
  rw [keep,same_tag h a b c,is_marked t] at u
  rw [keep,e,is_marked t] at v
  rw [keep,f,is_marked t] at w
  have r := t.choose_spec
  simp only [mem_insert,mem_singleton] at r
  rcases r with r|r|r <;> simp only [r,mem_insert,mem_singleton,a.ne,b.ne,c.ne,
    a.ne.symm,b.ne.symm,c.ne.symm,or_true,true_or,false_or] at u v w <;> tauto

theorem no_triangle (h : Thin G) (σ : Finset (Finset V)) : NoTri (switch G σ) :=
  fun _ _ _ a b c => mixed h a.1 b.1 c.1 σ True
    (iff_true_intro a.2) (iff_true_intro b.2) (iff_true_intro c.2)

theorem meets (h : Thin G) (σ : Finset (Finset V)) : Limit (switch G σ) 4 3 :=
  local_cap (thin_switch h σ) (no_triangle h σ)
#print axioms mixed
#print axioms no_triangle
#print axioms meets
end Bounds667.Square
