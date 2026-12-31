import ErdosGraph3.EvenSplitReuse
import ErdosGraph3.EvenCircuitDual

/-!
# Using a symmetric subgraph of a bipartite incidence system

Map every vertex into both sides. If a monochromatic edge
gives an incidence in both orientations, an even cycle would
produce a polygon on distinct points with distinct lines.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

variable {P L : Type} {R : P → L → Prop} {a : V → A} {f : V → V → C}

theorem folded (z : 2 ≤ d) (h : Flat R d)
    {x : V → P} {y : V → L} (u : Injective x) (w : Injective y)
    {p : Fin (2*d) → V} (j : Injective p)
    (e : ∀ i, R (x (p i)) (y (p (i+1))))
    (g : ∀ i, R (x (p (i+1))) (y (p i))) : False := by
  let l : Fin d → L := fun i => y (p (even i+1))
  have b : Polygon R (x ∘ p ∘ even) l := by
    intro i
    refine ⟨e (even i),?_⟩
    simp only [comp_apply,l,even_add]
    exact g (even i+1)
  have c : Injective l := fun _ _ t => even_inj (add_right_cancel (j (w t)))
  exact c.ne (next_ne z 0) (h b (u.comp (j.comp even_inj)) 0 (0+1))

theorem pack_across (z : 2 ≤ d) (h : Flat R d)
    (x : C → V → P) (y : C → V → L)
    (u : ∀ c, Injective (x c)) (w : ∀ c, Injective (y c))
    (e : ∀ i j, a i ≠ a j → f i j = f j i)
    (b : ∀ i j c, a i ≠ a j → f i j = c → R (x c i) (y c j)) :
    Across d a f := by
  refine ⟨fun _ _ => e _ _,?_⟩
  intro p j g c q
  exact folded z h (u c) (w c) j (fun i => b _ _ c (g i) (q i))
    (fun i => b _ _ c (Ne.symm (g i)) ((e _ _ (g i)).symm.trans (q i)))

theorem incidence_flat {f : P → D → A} [AddGroup A] (z : 2 ≤ d)
    (h : ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ d → Reduced f m) :
    Flat (fun x (l : D × A) => f x l.1 = l.2) d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' z
  simpa only [tint,sub_eq_zero] using
    (flat_range j (fun m _ a b => (h m a b).short 0))

#print axioms folded
#print axioms pack_across
#print axioms incidence_flat
end Bounds555
