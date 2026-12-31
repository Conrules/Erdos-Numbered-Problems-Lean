import ErdosGraph3.BicliqueLocalMatching

/-!
# A factorial lower cost per rooted copy

Both permutations and the original copy are recovered, so
(k!)² different lists are charged per copy when n = k+1.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

variable [Fintype V]

lemma encode_inj (G : SimpleGraph V) (x y : V) (k : ℕ) :
    Function.Injective (encode (G := G) (x := x) (y := y) (k := k)) := by
  intro s t w
  have a := data_root s
  have b := data_root t
  have l := recover_pair (p := s.2.1) (q := t.2.1)
    a.1 a.2.2.2.1 b.1 b.2.2.2.1 (fun i =>
      congrArg (fun e : ↥(corners G x y) => e.val.1) (DFunLike.congr_fun w i))
  have r := recover_pair (p := s.2.2) (q := t.2.2)
    a.2.1 a.2.2.2.2 b.2.1 b.2.2.2.2 (fun i =>
      congrArg (fun e : ↥(corners G x y) => e.val.2) (DFunLike.congr_fun w i))
  exact Prod.ext (Subtype.ext (Prod.ext l.1 r.1)) (Prod.ext l.2 r.2)

theorem factorial_cost (G : SimpleGraph V) (x y : V) (k : ℕ) :
    #(rooted G (k+1) x y) * (k !)^2 ≤ (#(corners G x y)).descFactorial k := by
  have h := Fintype.card_le_of_injective _ (encode_inj G x y k)
  simpa only [Input,Order,Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,
    Fintype.card_embedding_eq,Fintype.card_fin,sq] using h

theorem matching_bound (G : SimpleGraph V) (x y : V) (k : ℕ) :
    #(rooted G (k+1) x y) * (k !)^2 ≤ #(corners G x y)^k :=
  (factorial_cost G x y k).trans (Nat.descFactorial_le_pow _ _)
#print axioms encode_inj
#print axioms factorial_cost
#print axioms matching_bound
end Bounds560.Local
