import ErdosGraph3.ThetaPathHall
import ErdosGraph3.ThetaPathHigh

/-!
# The contribution from a bipartite graph of maximum degree t

Discard heavy codegrees on either side. Also discard second
vertices adjacent to the initial endpoint, so that a bipartite
matching supplies genuinely distinct internal vertices.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b u v : V}
  {t n k l m : ℕ} {S T : Finset (V × V)} {p q : V × V}

variable [Fintype V]

def Walk3 (G : SimpleGraph V) (x y a b : V) := G.Adj x a ∧ G.Adj a b ∧ G.Adj y b

def Light (G : SimpleGraph V) (t : ℕ) (x y a b : V) :=
  Walk3 G x y a b ∧ ¬ Heavy G t x b ∧ ¬ Heavy G t y a ∧ ¬ G.Adj x b

lemma Light.route (h : Light G t x y a b) : Route G x y (a,b) :=
  ⟨h.1.1,h.1.2.1,h.1.2.2,fun e => h.2.2.1 (Or.inl e.symm),
    fun e => h.2.1 (Or.inl e.symm)⟩

lemma low {A : Finset V} (sub : A ⊆ joint G x b) (w : ∀ a ∈ A, ¬ Heavy G t x b) :
    #A ≤ t := by
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp
  exact (card_le_card sub).trans (le_of_not_gt fun l => w a ha (Or.inr l))

lemma light_row (G : SimpleGraph V) (t : ℕ) (x y a : V) :
    #(univ.filter (Light G t x y a)) ≤ t := by
  refine low (G := G) (x := y) (b := a) ?_ (fun _ h => (mem_filter.mp h).2.2.2.1)
  intro b h
  have w := (mem_filter.mp h).2.1
  exact mem_joint.mpr ⟨w.2.2,w.2.1⟩

lemma light_col (G : SimpleGraph V) (t : ℕ) (x y b : V) :
    #(univ.filter (fun a => b ∈ univ.filter (Light G t x y a))) ≤ t := by
  refine low (G := G) (x := x) (b := b) ?_
    (fun _ h => (mem_filter.mp (mem_filter.mp h).2).2.2.1)
  intro a h
  have w := (mem_filter.mp (mem_filter.mp h).2).2.1
  exact mem_joint.mpr ⟨w.1,w.2.1.symm⟩

theorem light_bound (no : ¬theta t ⊑ G) (x y : V) :
    (∑ a, ∑ b, if Light G t x y a b then (1 : ℕ) else 0) ≤ (t-1)*t := by
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one]
  by_contra! r
  obtain ⟨f,g,s⟩ := many_entries (L := fun a => univ.filter (Light G t x y a))
    (light_row G t x y) (light_col G t x y) r
  have m (i : Fin t) := (mem_filter.mp (s i)).2
  have h : 0 < t := by
    by_contra! ht
    have u := sum_le_sum (s := univ) (fun a _ => light_row G t x y a)
    have v := r.trans_le u
    simp [Nat.eq_zero_of_le_zero ht] at v
  have xy : x ≠ y := by
    intro e
    exact (m ⟨0,h⟩).2.2.2 (e.symm ▸ (m ⟨0,h⟩).1.2.2)
  have d (i j : Fin t) : f i ≠ g j := fun e => (m j).2.2.2 (e ▸ (m i).1.1)
  exact no (routes_copy xy (fun i => (f i,g i)) (fun i => (m i).route)
    fun i j ne => ⟨f.injective.ne ne,d i j,(d j i).symm,g.injective.ne ne⟩)

#print axioms light_row
#print axioms light_col
#print axioms light_bound
end Bounds766.Theta
