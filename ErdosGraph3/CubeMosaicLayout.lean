import ErdosGraph3.CubeEnvelopeLimit

/-!
# A four-way partition with varying block sizes

The four component rules can live in different dimensions.
The outer direction selects a sign for its entire component,
independent of every bit in that component.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Mosaic

abbrev Layout (n : ℕ) (m : Fin 4 → ℕ) := Fin n ≃ Σ a, Fin (m a)
abbrev Parts (m : Fin 4 → ℕ) := (a : Fin 4) → Rules (Fin (m a))

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {m : Fin 4 → ℕ} {n : ℕ} {e : Layout n m} {f : Parts m}
  {a c : Fin 4} {x : Finset (Fin n)} {b u v : ℝ}

def layout (h : n = ∑ a, m a) : Layout n m :=
  Fintype.equivOfCardEq (by simp [h])

def word (e : Layout n m) (a : Fin 4) (x : Finset (Fin n)) : Finset (Fin (m a)) :=
  univ.filter fun i => e.symm ⟨a,i⟩ ∈ x

def color (e : Layout n m) (x : Finset (Fin n)) :=
  ∑ i ∈ x, Dense.step (e i).1

def assemble (e : Layout n m) (f : Parts m) : Rules (Fin n) :=
  fun i x => pick (f (e i).1) (e i).1 (label (color e x)) (e i).2 (word e (e i).1 x)

@[simp] theorem mem_word {i : Fin (m a)} : i ∈ word e a x ↔ e.symm ⟨a,i⟩ ∈ x := by simp [word]

theorem inside (e : Layout n m) (a : Fin 4) (i : Fin (m a)) (x : Finset (Fin n)) :
    word e a (toggle (e.symm ⟨a,i⟩) x) = toggle i (word e a x) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  have t : e.symm ⟨a,j⟩ ≠ e.symm ⟨a,i⟩ := by simp [h]
  rw [mem_word,toggle_other t,toggle_other h,mem_word]

theorem outside (e : Layout n m) (h : a ≠ c) (i : Fin (m c)) (x : Finset (Fin n)) :
    word e a (toggle (e.symm ⟨c,i⟩) x) = word e a x := by
  ext j
  rw [mem_word,toggle_other (show e.symm ⟨a,j⟩ ≠ e.symm ⟨c,i⟩ by simp [h]),mem_word]

theorem color_move (e : Layout n m) (a : Fin 4) (i : Fin (m a)) (x : Finset (Fin n)) :
    color e (toggle (e.symm ⟨a,i⟩) x) = color e x + Dense.step a := by
  have w (j : Fin n) : color e (toggle j x) = color e x + Dense.step (e j).1 := by
    by_cases h : j ∈ x
    · rw [toggle,if_pos h]
      have z : color e (x.erase j) + Dense.step (e j).1 = color e x :=
        sum_erase_add _ (fun k => Dense.step (e k).1) h
      rw [← z,add_assoc,Dense.double,add_zero]
    rw [toggle,if_neg h,color,sum_insert h,add_comm]
    rfl
  rw [w,e.apply_symm_apply]

theorem output (e : Layout n m) (f : Parts m) (a : Fin 4) (i : Fin (m a)) (x : Finset (Fin n)) :
    assemble e f (e.symm ⟨a,i⟩) x =
      pick (f a) a (label (color e x)) i (word e a x) := by
  exact congrArg (fun z : Σ a, Fin (m a) => pick (f z.1) z.1 (label (color e x)) z.2 (word e z.1 x))
    (e.apply_symm_apply ⟨a,i⟩)

theorem blind (h : ∀ a, Blind univ (f a)) (e : Layout n m) : Blind univ (assemble e f) := by
  intro z _ x
  obtain ⟨⟨a,i⟩,rfl⟩ := e.symm.surjective z
  by_cases w : e.symm ⟨a,i⟩ ∈ x
  · rw [insert_eq_of_mem w]
  rw [← show toggle (e.symm ⟨a,i⟩) x = insert (e.symm ⟨a,i⟩) x from if_neg w,
    output,output,color_move,inside,pick_move,(pick_blind (h a) _ _).toggle (mem_univ i)]

end Mosaic

#print axioms Mosaic.inside
#print axioms Mosaic.outside
#print axioms Mosaic.color_move
#print axioms Mosaic.output
#print axioms Mosaic.blind
end Bounds86
