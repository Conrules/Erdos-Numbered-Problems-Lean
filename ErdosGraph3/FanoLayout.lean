import ErdosGraph3.FanoTable
import ErdosGraph3.FanoPrimes
import ErdosGraph3.FourLayerPartition

/-!
# Realizing the seven-layer parameters over prime fields

Reduce the seven labels modulo a prime p > 1400 in
the class -1 mod 840. Every product from the table reduces
to a negative nonzero square.
-/

noncomputable section
namespace Bounds766.Fano
open Finset
open scoped Classical

variable {F : Type*} [Field F] {i j k l : Fin 7}

structure Layout (F : Type*) [Field F] where
  t : Fin 7 → F
  one : Function.Injective t
  two : (2:F) ≠ 0
  den : ∀ {i j}, allow i j → t i + t j ≠ 0
  sep : ∀ {i j}, i ≠ j →
    ¬ IsSquare ((t i+t (left i j))*(t j+t (left i j))*
      ((t i+t (right i j))*(t j+t (right i j))))

lemma Layout.separated (L : Layout F) (h : i ≠ j) :
    ∃ k l, (∀ s, allow i s → allow j s → s = k ∨ s = l) ∧
      ¬ IsSquare ((L.t i+L.t k)*(L.t j+L.t k)*((L.t i+L.t l)*(L.t j+L.t l))) :=
  ⟨left i j,right i j,fun s => incidence _ _ s h,L.sep h⟩

lemma signed_nonsquare {z : F} (neg : ¬ IsSquare (-1:F)) (nz : z ≠ 0) (sq : IsSquare z) :
    ¬ IsSquare (-z) := by
  obtain ⟨u,rfl⟩ := sq
  have h : u ≠ 0 := by rintro rfl; simp at nz
  simpa only [pow_two] using Layers.neg_sq neg h

variable {p : ℕ} [Fact p.Prime]

lemma small_cast {z : ℤ} (h : z.natAbs < p) (ne : z ≠ 0) : (z:ZMod p) ≠ 0 := by
  intro e
  exact ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e) (by simpa using h))

lemma residues {x : ℕ} (r : p % 840 = 839) (hx : x ∈ values) : IsSquare (x:ZMod p) := by
  obtain ⟨_,a,b,c,d⟩ := squares r
  simp only [values,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b
  · convert! ((a.mul a).mul a) using 1
    norm_num
  · convert! (b.mul c) using 1
    norm_num
  · convert! (((a.mul a).mul a).mul b) using 1
    norm_num
  · convert! (((a.mul a).mul b).mul b) using 1
    norm_num
  · convert! ((((a.mul a).mul a).mul b).mul c) using 1
    norm_num
  · convert! ((((a.mul a).mul a).mul b).mul d) using 1
    norm_num
  · convert! ((((a.mul a).mul b).mul b).mul c) using 1
    norm_num
  · convert! (((((a.mul a).mul a).mul b).mul b).mul c) using 1
    norm_num
  · convert! (((((a.mul a).mul a).mul c).mul c).mul d) using 1
    norm_num

theorem instantiate (large : 1400 < p) (r : p % 840 = 839) :
    Nonempty (Layout (ZMod p)) := by
  have two : (2:ZMod p) ≠ 0 := by
    simpa using small_cast (p := p) (z := 2) (by omega) (by decide)
  refine ⟨⟨fun i => ↑(label i),?_,two,?_,?_⟩⟩
  · intro i j e
    by_contra ne
    have v := range_label i
    have w := range_label j
    exact small_cast (p := p) (z := label i - label j) (by omega)
      (sub_ne_zero.mpr (distinct _ _ ne)) (by rw [Int.cast_sub]; exact sub_eq_zero.mpr e)
  · intro i j h
    have v := range_label i
    have w := range_label j
    rw [← Int.cast_add]
    exact small_cast (by omega) (no_zero i j h)
  intro i j ne
  obtain ⟨s,t⟩ := signs i j ne
  have b := residues r t
  have u : (signed i j).natAbs ≤ 1400 := by
    simp only [values,mem_insert,mem_singleton] at t
    omega
  have nz : (↑(-signed i j):ZMod p) ≠ 0 := small_cast (by omega) (by omega)
  have g : ((signed i j).natAbs:ℤ) = -signed i j := by omega
  have h : IsSquare (↑(-signed i j):ZMod p) := by rw [← g,Int.cast_natCast]; exact b
  have e := signed_nonsquare (squares r).1 nz h
  rw [Int.cast_neg,neg_neg] at e
  simpa only [signed,Int.cast_mul,Int.cast_add] using e

#print axioms Layout.separated
#print axioms residues
#print axioms instantiate
end Bounds766.Fano
