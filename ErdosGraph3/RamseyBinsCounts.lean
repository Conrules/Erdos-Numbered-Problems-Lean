import ErdosGraph3.RamseyShapeRoute
import Mathlib.Algebra.BigOperators.Fin

/-!
# Occupancy vectors for uniform hypergraph colourings

For a partition into labelled bins, deleting a vertex decreases
the corresponding nonzero count by one. Conversely every such
decrement can be realized by deleting a vertex.
-/

noncomputable section
namespace Bounds562.Step.Bins
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I] {f : V → I}
  {S : Finset V} {i : I} {x : V} {l : List I} {u t : List ℕ} {m r n b : ℕ}

def load (f : V → I) (S : Finset V) (i : I) := #{x ∈ S | f x = i}

def counts (f : V → I) (S : Finset V) (l : List I) := l.map (load f S)

def drops : List ℕ → List (List ℕ)
  | [] => []
  | a::u => (if a = 0 then [] else [(a-1)::u]) ++ (drops u).map (a::·)

lemma same (h : f x ≠ i) : load f (S.erase x) i = load f S i := by
  unfold load
  congr 1
  ext y
  simp only [mem_filter,mem_erase]
  exact ⟨fun a => ⟨a.1.2,a.2⟩, fun a => ⟨⟨fun e => h (e ▸ a.2),a.1⟩,a.2⟩⟩

lemma lower (g : x ∈ S) (h : f x = i) :
    load f (S.erase x) i = load f S i - 1 := by
  have p : (S.erase x).filter (fun y => f y = i) = (S.filter (fun y => f y = i)).erase x := by
    ext
    simp [and_assoc]
  unfold load
  rw [p,card_erase_of_mem (mem_filter.mpr ⟨g,h⟩)]

lemma outside (h : f x ∉ l) : counts f (S.erase x) l = counts f S l := by
  apply List.map_congr_left
  exact fun i u => same (fun e => h (e.symm ▸ u))

theorem realize (h : l.Nodup) (g : u ∈ drops (counts f S l)) :
    ∃ x ∈ S, f x ∈ l ∧ counts f (S.erase x) l = u := by
  induction l generalizing u with
  | nil => simp [counts,drops] at g
  | cons a l ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp h
    simp only [counts,List.map_cons,drops,List.mem_append] at g
    rcases g with w|w
    · split at w
      · simp at w
      rename_i z
      obtain rfl := List.mem_singleton.mp w
      obtain ⟨x,i⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
      obtain ⟨j,e⟩ := mem_filter.mp i
      refine ⟨x,j,List.mem_cons.mpr (.inl e),?_⟩
      change load f (S.erase x) a :: counts f (S.erase x) l = _
      rw [lower j e,outside (by rwa [e])]
      rfl
    obtain ⟨v,i,rfl⟩ := List.mem_map.mp w
    obtain ⟨x,j,e,y⟩ := ih q i
    refine ⟨x,j,List.mem_cons_of_mem _ e,?_⟩
    change load f (S.erase x) a :: counts f (S.erase x) l = _
    rw [y,same (show f x ≠ a from fun d => p (d ▸ e))]

#print axioms realize
end Bounds562.Step.Bins
