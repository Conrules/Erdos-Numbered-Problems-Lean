import ErdosGraph3.ChromaTutteParity
import Mathlib.Data.Finset.Sum

/-!
# Enlarging a complementary graph with universal vertices

If the resulting graph on 2k vertices has a perfect
matching, its k edges colour the original graph. Otherwise
all the extra vertices belong to any violating Tutte cut.
-/

noncomputable section
namespace Bounds87.Separator
open Finset SimpleGraph Real
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

def incl (V : Type) (d : ℕ) : V ↪ V ⊕ Fin d := ⟨Sum.inl,Sum.inl_injective⟩

def pad (G : SimpleGraph V) (d : ℕ) := (G.map (incl V d))ᶜ

lemma old_pair {x y : V} :
    (pad G d).Adj (.inl x) (.inl y) ↔ Gᶜ.Adj x y := by
  refine ⟨fun e => ⟨fun l => e.1 (congrArg Sum.inl l),fun l => e.2
    (map_adj_apply (f := incl V d) |>.mpr l)⟩,fun e => ?_⟩
  exact ⟨(incl V d).injective.ne e.1,fun h =>
    e.2 (map_adj_apply (f := incl V d) |>.mp h)⟩

lemma join_all (i : Fin d) (y : V ⊕ Fin d) (l : Sum.inr i ≠ y) :
    (pad G d).Adj (.inr i) y := by
  refine ⟨l,fun h => ?_⟩
  obtain ⟨a,b,_,e,_⟩ := (map_adj (incl V d) G _ _).mp h
  cases e

variable [Fintype V] {u : Set (V ⊕ Fin d)}

theorem cut (p : ¬ G.Colorable k) (w : Fintype.card V + d = 2*k) :
    ∃ u : Set (V ⊕ Fin d), (pad G d).IsTutteViolator u := by
  by_contra! h
  obtain ⟨M,g⟩ := (tutte (G := pad G d)).mpr h
  exact p (palette g (by simpa) (incl V d) fun {_ _} t l => l.2 (map_adj_apply.mpr t))

lemma even (w : Fintype.card V + d = 2*k) : Even (Nat.card (V ⊕ Fin d)) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,w]
  exact even_two_mul _

lemma all_right (w : Fintype.card V + d = 2*k)
    (h : (pad G d).IsTutteViolator u) (i : Fin d) :
    Sum.inr i ∈ u :=
  cut_universal (even w) h (join_all i)

lemma cut_size (w : Fintype.card V + d = 2*k)
    (h : (pad G d).IsTutteViolator u) :
    #u.toFinset.toLeft + d = u.ncard := by
  have v : u.toFinset.toRight = univ := by
    ext i
    simp [all_right w h i]
  have t := u.toFinset.card_toLeft_add_card_toRight
  rwa [v,card_univ,Fintype.card_fin,←Set.ncard_eq_toFinset_card'] at t

#print axioms old_pair
#print axioms cut
#print axioms all_right
#print axioms cut_size
end Bounds87.Separator
