import ErdosGraph3.PowerFieldDegree
import ErdosGraph3.SevenCosetPadding

/-!
# Putting the field graph on n vertices

If t divides p−1, use (p−1)/t columns and pad by
isolated vertices. The inequality is kept integral,
so it also applies when p = 2 or t = 1.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds766.Seven Bounds766.CosetGraph
variable {n p r t k : ℕ}

theorem field_host (F : Type*) [Field F] [Fintype F] (ht : 0 < t)
    (h : t*r = Fintype.card F - 1) (w : Fintype.card F*r ≤ n) :
    ∃ J : SimpleGraph (Fin n), PairCap J t ∧
      Fintype.card F*r*(t*r-1) ≤ 2*J.edgeSet.ncard := by
  have q := Fintype.card_pos (α := F)
  obtain ⟨u⟩ := labels_exist (F := F) ht (r := r) (by omega)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r × F) ≤ Fintype.card (Fin n) by
      rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm r])
  have b : PairCap (graph u) t := fun _ _ xy => common u ht xy
  refine ⟨(graph u).map i,pair_push b i,?_⟩
  rw [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective]
  exact size u ht ⟨r,h.symm⟩

theorem prime_host (pr : p.Prime) (ht : 0 < t) (h : p ≡ 1 [MOD t])
    (w : p*(p-1) ≤ t*n) :
    ∃ J : SimpleGraph (Fin n), PairCap J t ∧
      p*(p-1)*(p-2) ≤ 2*t*J.edgeSet.ncard := by
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨r,f⟩ := (Nat.modEq_iff_dvd' pr.pos).mp h.symm
  have z : p*r ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rwa [mul_left_comm,← f]
  obtain ⟨J,b,v⟩ := field_host (ZMod p) ht (r := r) (n := n)
    (by rw [ZMod.card,← f]) (by rwa [ZMod.card])
  rw [ZMod.card,← f,Nat.sub_sub] at v
  refine ⟨J,b,?_⟩
  calc
    _ = t*(p*r*(p-2)) := by rw [f]; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ v).trans_eq (by ring)

lemma prime_size (pr : p.Prime) (ht : 0 < t) (h : p ≡ 1 [MOD t]) (w : p^2 ≤ t*n) :
    ∃ J : SimpleGraph (Fin n), PairCap J t ∧
      p^3 ≤ 2*t*J.edgeSet.ncard + 3*t*n := by
  obtain ⟨J,b,u⟩ := prime_host pr ht h
    ((Nat.mul_le_mul_left p (Nat.sub_le p 1)).trans (by rwa [← sq]))
  refine ⟨J,b,?_⟩
  have z : p^3+2*p = p*(p-1)*(p-2)+3*p^2 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le pr.two_le
    rw [show 2+m-1 = m+1 by omega, show 2+m-2 = m by omega]
    ring
  linarith only [z,w,u,Nat.zero_le p]

#print axioms field_host
#print axioms prime_host
#print axioms prime_size
end Bounds766.Powers
