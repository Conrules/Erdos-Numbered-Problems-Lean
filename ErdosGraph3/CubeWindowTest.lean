import ErdosGraph3.CubeWindow

/-!
# Testing a conditional pair against an observable event

A direction i can be tested against any event invariant under
separate rearrangements on the two sides of i within J. For a
partner outside J the positive part of the conditional pair,
on the event, costs no more than actual doubles on that event.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

variable {V : Type*} [LinearOrder V] {J B : Finset V} {i j : V} {p : Finset V → Prop}

def Observed (J : Finset V) (i : V) (p : Finset V → Prop) :=
  Invariant (pre J i) p ∧ Invariant (post J i) p

theorem neg (h : Observed J i p) : Observed J i (fun x => ¬p x) :=
  ⟨fun a u b v x s t => not_congr (h.1 a u b v x s t),
    fun a u b v x s t => not_congr (h.2 a u b v x s t)⟩

theorem hit_sign (f : Rules V) (i j : V) (ne : i ≠ j) (x : Finset V) :
    Soft.hit (lower f) i j x = ind (hitAt f i j x) := by
  by_cases a : j ∈ x
  · simp [Soft.hit,hitAt,ind,a]
  by_cases b : i ∈ x
  · simp [Soft.hit,lower,hitAt,ind,b]
  by_cases u : f i x = 1 <;> by_cases v : f i (insert j x) = 1 <;>
    norm_num [Soft.hit,hitAt,lower,ind,sign,ne,a,b,u,v]

def test (v : Scores V) (i j : V) (p : Finset V → Prop) (x : Finset V) :=
  p x ∧ 0 < Soft.hit v i j x

theorem test_inv {v : Scores V} (a : Fixed B (v i)) (r : j ∉ B) (s : Invariant B p) :
    Invariant B (test v i j p) := by
  intro c hc d hd x u w
  have jc := Ne.symm (ne_of_mem_of_not_mem hc r)
  have jd := Ne.symm (ne_of_mem_of_not_mem hd r)
  have t := a _ _ (Orbit.swap hc hd (x := insert j x)
    (by simp [Ne.symm jc,u]) (by simp [Ne.symm jd,w]))
  rw [insert_comm c j,insert_comm d j] at t
  simp only [test,s c hc d hd x u w,Soft.hit,mem_insert,jc,jd,false_or,
    a _ _ (Orbit.swap hc hd u w),t]

theorem vote_fixed (r : j ∉ B) (s : Invariant B p) : Fixed B (vote p j) := by
  intro x y h
  apply congrArg ind
  apply propext
  apply h (fun z => p (z.erase j))
  intro a ha b hb z u v
  have aj := ne_of_mem_of_not_mem ha r
  have bj := ne_of_mem_of_not_mem hb r
  dsimp
  rw [erase_insert_of_ne aj,erase_insert_of_ne bj]
  exact s a ha b hb _ (by simp [u]) (by simp [v])

variable [Fintype V]

theorem test_eq (v : Scores V) (i j : V) (p : Finset V → Prop) :
    (uniform V).E (fun x => v i x * vote (test v i j p) j x) =
      2 * (uniform V).E (fun x => Soft.hit v i j x * ind (p x)) := by
  rw [Layer.fold j,← (uniform V).left]
  apply (uniform V).congr
  intro x
  by_cases u : j ∈ x
  · simp [u,Soft.hit]
  simp only [if_neg u,vote,toggle,erase_insert u,erase_eq_of_notMem u,test,Soft.hit]
  by_cases a : p x
  · by_cases b : 0 < (v i x + v i (insert j x))/2
    · rw [max_eq_right b.le]
      simp only [a,b,and_self,ind,if_true,mul_one]
      ring
    · rw [max_eq_left (le_of_not_gt b)]
      simp [ind]
  · simp [ind,a]

def misses (f : Rules V) (i j : V) (p : Finset V → Prop) :=
  (uniform V).E (fun x => ind (hitAt f i j x ∧ p x))

theorem observable (f : Rules V) (s : Observed J i p) (u : i ∈ J) (d : j ∉ J) :
    (uniform V).E (fun x => Soft.hit (score J f) i j x * ind (p x)) ≤ misses f i j p := by
  have l : j ∉ pre J i := by simp [d]
  have r : j ∉ post J i := by simp [d]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  rw [← test_eq,inner J f i
    (vote_fixed l (test_inv (left J f i) l s.1))
    (vote_fixed r (test_inv (right J f i) r s.2))]
  simp only [mul_comm (lower f i _)]
  exact selected f (Ne.symm (ne_of_mem_of_not_mem u d)) _ _
    (fun _ a b c e g => ⟨⟨c,a,e,g⟩,b.1⟩)

end Window

#print axioms Window.test_eq
#print axioms Window.observable
end Bounds86
