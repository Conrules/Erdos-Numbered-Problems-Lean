import ErdosGraph3.LocalMooreAttach

/-!
# The exact edge count after adding one vertex

Lifting the old induced graph preserves all degrees. Delete the
new vertex and count its edges separately.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma copy (G : SimpleGraph V) (T S : Finset V) (x : V) :
    near (add G T) (S.image some) (some x) = (near G S x).image some := by
  ext y
  cases y with
  | none => simp [mem_near]
  | some z =>
    simp only [mem_near,mem_image,Option.some.injEq,exists_eq_right]
    rfl

lemma old_size (G : SimpleGraph V) (T S : Finset V) :
    #(edges (add G T) (S.image some)) = #(edges G S) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← handshake,← handshake,sum_image (Option.some_injective _).injOn]
  refine sum_congr rfl fun x _ => ?_
  rw [deg,copy,card_image_of_injective _ (Option.some_injective _),deg]

lemma none_adj [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    near (add G T) univ none = T.image some := by
  ext x
  cases x with
  | none =>
    simp only [mem_near,mem_univ,true_and,mem_image,reduceCtorEq,and_false,exists_false]
    exact iff_of_false (fun h => h) id
  | some z =>
    simp only [mem_near,mem_univ,true_and,mem_image,Option.some.injEq,exists_eq_right]
    rfl

theorem add_size [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    #(edges (add G T) univ) = #T + #(edges G univ) := by
  rw [← remove _ (mem_univ none),deg,none_adj,card_image_of_injective _ (Option.some_injective _)]
  congr 1
  convert old_size G T univ using 3
  ext x
  cases x <;> simp
#print axioms old_size
#print axioms add_size
end Bounds667.Moore
