import ErdosGraph3.TreeBushPath
import ErdosGraph3.TreePriceHeight

/-!
# A Ramsey bound on every genuine path

If a path has R₂(k) side branches, find a monochromatic k-set
for the pair colouring defined by its terminal leaf. Appending
that leaf produces k+1 vertices monochromatic on triples.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

open Profile

lemma Reaches.advance (v : Reaches e c d R) (w : Fork e c L R) (l : L.Nonempty) :
    Reaches e c (d+1) (L ∪ R) := by
  obtain ⟨p,i,X,u,n,g⟩ := v
  obtain ⟨x,h⟩ := l
  have a : x ∉ X := fun j => disjoint_left.mp w.sep h (u j)
  exact ⟨p,mem_union_right _ i,insert x X,
    insert_subset (mem_union_left _ h) (u.trans subset_union_right),
    by rw [card_insert_of_notMem a,n],g.step w h i u⟩

lemma Path.complete (g : Path e c p X) (s : Y ⊆ X)
    (v : MonoOn 2 (fun Q => c (insert p Q)) Y z) : MonoOn 3 c (insert p Y) z := by
  intro E i q
  by_cases h : p ∈ E
  · have u : E.erase p ⊆ Y := fun _ j =>
      (mem_insert.mp (i (mem_erase.mp j).2)).resolve_left (mem_erase.mp j).1
    have t := v _ u (by rw [card_erase_of_mem h,q])
    simpa only [insert_erase h] using t
  have u : E ⊆ Y := fun _ j => (mem_insert.mp (i j)).resolve_left (fun a => h (a ▸ j))
  obtain ⟨Q,t,w,a⟩ := g.project E (u.trans s) q
  exact a.trans (v _ (t.trans u) w)

theorem Reaches.long (v : Reaches e c d S) (a : Bounds562.R 2 k ≤ d) :
    Has c S (k+1) := by
  obtain ⟨p,i,X,u,n,g⟩ := v
  obtain ⟨Y,s,w,z,j⟩ := Bounds562.extract X (a.trans_eq n.symm) (fun Q => c (insert p Q))
  have h : p ∉ Y := fun b => g.outside (s b)
  exact ⟨insert p Y,insert_subset i (s.trans u),by rw [card_insert_of_notMem h,w],
    z,g.complete s j⟩

#print axioms Reaches.advance
#print axioms Path.complete
#print axioms Reaches.long
end Bounds564
