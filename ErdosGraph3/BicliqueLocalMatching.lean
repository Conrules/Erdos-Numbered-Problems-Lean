import ErdosGraph3.BicliqueLocalOrder
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Recording the opposite edges of four-cycles

After ordering the two tails independently, match vertices of
equal index. Each matched edge is opposite xy on a four-cycle.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

lemma list_inj (h : #P = k+1) (a : x ∈ P) (p : Order k) :
    Function.Injective (listTail h a p) := by
  let e := equivFinOfCardEq (show #(P.erase x) = k by rw [card_erase_of_mem a,h];omega)
  exact Subtype.val_injective.comp (e.symm.injective.comp p.injective)

variable [Fintype V]

def corners (G : SimpleGraph V) (x y : V) :=
  (univ : Finset (V × V)).filter fun p =>
    p.1 ≠ x ∧ p.2 ≠ y ∧ G.Adj p.1 y ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2

lemma corner {p : V × V} : p ∈ corners G x y ↔
    p.1 ≠ x ∧ p.2 ≠ y ∧ G.Adj p.1 y ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2 := by
  simp only [corners,mem_filter,mem_univ,true_and]

abbrev Input (G : SimpleGraph V) (k : ℕ) (x y : V) :=
  ↥(rooted G (k+1) x y) × Order k × Order k

lemma data_root (s : Input G k x y) :
    #s.1.val.1 = k+1 ∧ #s.1.val.2 = k+1 ∧ joined G s.1.val.1 s.1.val.2 ∧
      x ∈ s.1.val.1 ∧ y ∈ s.1.val.2 := mem_root.mp s.1.property

def encode (s : Input G k x y) : Fin k ↪ ↥(corners G x y) :=
  let h := data_root s
  let f := listTail h.1 h.2.2.2.1 s.2.1
  let g := listTail h.2.1 h.2.2.2.2 s.2.2
  ⟨fun i => ⟨(f i,g i),by
    obtain ⟨a,b⟩ := in_tail h.1 h.2.2.2.1 s.2.1 i
    obtain ⟨c,d⟩ := in_tail h.2.1 h.2.2.2.2 s.2.2 i
    exact corner.mpr ⟨a,c,h.2.2.1 _ b _ h.2.2.2.2,h.2.2.1 _ h.2.2.2.1 _ d,
      h.2.2.1 _ b _ d⟩⟩,fun _ _ e =>
        list_inj h.1 h.2.2.2.1 s.2.1 (congrArg (fun p => p.val.1) e)⟩
#print axioms list_inj
#print axioms corner
#print axioms encode
end Bounds560.Local
