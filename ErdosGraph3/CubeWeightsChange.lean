import ErdosGraph3.CubeWeightsRange

/-!
# Changing the leading weight by one

Altering one coefficient by a unit shifts every signed degree
by one of the two signs. A zero coefficient may be removed by
restricting its bit to zero.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

def NextTo (a b : ℕ) := a+1 = b ∨ b+1 = a
def Band (r : ℕ) (x : ℤ) := x = r-1 ∨ x = r+1

theorem energy_mul (t : ℕ) (w : List ℕ) : energy (w.map (t*·)) = t^2*energy w := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons,energy_cons,ih,mul_add,mul_pow]

theorem positive_mul (p : 0 < t) (h : Positive w) : Positive (w.map (t*·)) := by
  intro a g
  obtain ⟨b,e,rfl⟩ := List.mem_map.mp g
  exact Nat.mul_pos p (h b e)

theorem NextTo.primitive (e : NextTo (t*a) b) (s : 2^k ∈ w) :
    Primitive (b::w.map (t*·)) := by
  intro d o h
  have g : d ∣ t*2^k := h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,s,rfl⟩))
  have co : Nat.Coprime d (2^k) := (Nat.coprime_two_right.mpr o).pow_right k
  have u : d ∣ t := co.dvd_of_dvd_mul_right g
  have v := dvd_mul_of_dvd_left u a
  have z := h b List.mem_cons_self
  apply Nat.eq_one_of_dvd_one
  rcases e with e|e
  · rw [← e] at z; simpa using Nat.dvd_sub z v
  rw [← e] at v
  simpa using Nat.dvd_sub v z

theorem change_field (h : Field (a::w) (fun v => v = r)) (e : NextTo a b) :
    Field (b::w) (Band r) := by
  obtain ⟨f,s,g⟩ := h
  refine ⟨f,s,fun x => ?_⟩
  obtain ⟨i,x,rfl⟩ := decompose x
  have u := g (push i x)
  have v := (s (push i x)).mul (s (push (!i) x))
  have d : ((b:ℤ)-a) = -1 ∨ ((b:ℤ)-a) = 1 := by unfold NextTo at e; omega
  rw [op_push] at u
  rw [op_push]
  have m : IsSign ((b:ℤ)-a) := d.symm
  rcases m.mul v with q|q
  · exact Or.inr (by linarith only [u,q])
  exact Or.inl (by linarith only [u,q])

theorem strip : Lifts (0::w) w := by
  refine ⟨fun _ => 1,push false,fun _ => Or.inl rfl,fun f x => ?_⟩
  rw [op_push,show liftBy (fun _ => 1) (push false) f = fun y => f (push false y)
    by ext; simp [liftBy]]
  simp [unit]

theorem release (p : Positive w) (g : Primitive (b::w)) (h : Field (b::w) P) :
    Field (List.replicate (energy (b::w)) 1) P := by
  by_cases e : 0 < b
  · exact (units (positive_cons.mpr ⟨e,p⟩) g).lifts.field h
  have t : b = 0 := by omega
  subst b
  have a : Primitive w := by
    intro d o u
    apply g d o
    intro i hi
    rcases List.mem_cons.mp hi with rfl|l
    · exact dvd_zero _
    exact u i l
  rw [energy_cons,show 0^2+energy w = energy w by simp]
  exact (units p a).lifts.field (strip.field h)

end Weights

#print axioms Weights.energy_mul
#print axioms Weights.NextTo.primitive
#print axioms Weights.change_field
#print axioms Weights.strip
#print axioms Weights.release
end Bounds86
