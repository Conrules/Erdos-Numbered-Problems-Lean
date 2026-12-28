import ErdosGraph3.CubeGateDegree

/-!
# Weighted bias is an exact count of two kinds of pairs

A gated pair of two present edges pays +1. A gated pair of two
absent edges pays -1. Pairs with one of each cancel. The identity
applies to any directional rule, whether or not it respects the
tournament.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {i j : V}
namespace Tournament
variable (T : Tournament V) (f : Rules V)

def excess (i j : V) (x : Finset V) :=
  gate (T.out i) i j x ∧ f i x = 1 ∧ f i (toggle j x) = 1

def hole (i j : V) (x : Finset V) :=
  gate (T.out i) i j x ∧ f i x ≠ 1 ∧ f i (toggle j x) ≠ 1

def doubles (i : V) :=
  ∑ j ∈ univ.erase i, (uniform V).E (fun x => ind (T.excess f i j x))

def holes (i : V) :=
  ∑ j ∈ univ.erase i, (uniform V).E (fun x => ind (T.hole f i j x))

theorem degree_pair (ne : j ≠ i) :
    (uniform V).E (fun x => ind (gate (T.out i) i j x) * sign (f i x)) =
      (uniform V).E (fun x => ind (T.excess f i j x)) -
      (uniform V).E (fun x => ind (T.hole f i j x)) := by
  let d (x : Finset V) := ind (gate (T.out i) i j x) * sign (f i x)
  have t (x : Finset V) : d x + d (toggle j x) =
      2*(ind (T.excess f i j x) - ind (T.hole f i j x)) := by
    simp only [d,gate_toggle ne,excess,hole]
    by_cases g : gate (T.out i) i j x
    · by_cases a : f i x = 1 <;> by_cases b : f i (toggle j x) = 1 <;>
        norm_num [g,a,b,ind,sign]
    · simp [ind,g]
  have z := (uniform V).congr t
  rw [(uniform V).add,mean_toggle,(uniform V).left,(uniform V).sub] at z
  change (uniform V).E d = _
  linarith only [z]

theorem weighted (i : V) :
    (uniform V).E (fun x => T.deg i x * sign (f i x)) =
    T.doubles f i - T.holes f i := by
  simp only [degree_sum,sum_mul,doubles,holes]
  rw [mean_sum (univ.erase i) (fun j x => ind (gate (T.out i) i j x) * sign (f i x)),
    ← sum_sub_distrib]
  exact sum_congr rfl (fun _ hj => T.degree_pair f (mem_erase.mp hj).1)

theorem holes_nn (i : V) : 0 ≤ T.holes f i :=
  sum_nonneg fun _ _ => (uniform V).nnE fun _ => ind_nn _

theorem no_doubles {f : Rules V} (u : T.Respects f) (i : V) : T.doubles f i = 0 := by
  apply sum_eq_zero
  intro j hj
  have w (x : Finset V) : ¬T.excess f i j x :=
    fun ⟨v,a,b⟩ => u i j (mem_erase.mp hj).1 x v a b
  simp [ind,w,(uniform V).const]

theorem tight (i : V) : T.holes T.optimal i = 0 := by
  apply sum_eq_zero
  intro j hj
  have w (x : Finset V) : ¬T.hole T.optimal i j x :=
    fun ⟨v,a,b⟩ => b ((T.optimal_flip (mem_erase.mp hj).1 v).mpr a)
  simp [ind,w,(uniform V).const]

theorem centered (i : V) : (uniform V).E (fun x => T.deg i x * sign (T.optimal i x)) = 0 := by
  rw [weighted,T.no_doubles T.optimal_respects,tight,sub_zero]

end Tournament

#print axioms Tournament.weighted
#print axioms Tournament.centered
end Bounds86
