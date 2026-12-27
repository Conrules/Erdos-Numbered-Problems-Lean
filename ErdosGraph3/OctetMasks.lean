import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Three-colour cuts on a palette of size eight

Each subset is encoded by the bits at positions 0 through 7.
The list below contains every three-element subset. The tests
need only natural numbers and kernel reduction.
-/

namespace Bounds811.Octet
open Finset

abbrev I := Fin 8
abbrev Perm := Equiv.Perm I

def cuts : List ℕ :=
  [7,11,13,14,19,21,22,25,26,28,35,37,38,41,
   42,44,49,50,52,56,67,69,70,73,74,76,81,82,
   84,88,97,98,100,104,112,131,133,134,137,138,140,145,
   146,148,152,161,162,164,168,176,193,194,196,200,208,224]

def side (s : ℕ) (i : I) : Bool := s.testBit i.val

def pack (f : I → Bool) : ℕ :=
  (f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat +
    16*(f 4).toNat + 32*(f 5).toNat + 64*(f 6).toNat + 128*(f 7).toNat

def count (f : I → Bool) : ℕ :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat +
    (f 4).toNat + (f 5).toNat + (f 6).toNat + (f 7).toNat

theorem expand (f : I → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

theorem count_eq (f : I → Bool) :
    count f = ∑ i, (f i).toNat := (expand (fun i => (f i).toNat)).symm

private theorem pack_check (a b c d e f g h : Bool) :
    let v : I → Bool := ![a,b,c,d,e,f,g,h]
    (∀ i, side (pack v) i = v i) ∧ (count v = 3 → (cuts.contains (pack v)) = true) := by
  revert a b c d e f g h
  decide +kernel

theorem pack_spec (f : I → Bool) :
    (∀ i, side (pack f) i = f i) ∧ (count f = 3 → pack f ∈ cuts) := by
  have he : (![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] : I → Bool) = f := by
    funext i
    fin_cases i <;> rfl
  have h := pack_check (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
  dsimp only at h
  rw [he] at h
  exact ⟨h.1,fun hn => List.contains_iff_mem.mp (h.2 hn)⟩

theorem cut_spec {s : ℕ} (hs : s ∈ cuts) : count (side s) = 3 ∧ pack (side s) = s := by
  have h : cuts.all (fun z => decide (count (side z) = 3 ∧ pack (side z) = z)) := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

def rename (p : I → I) (s : ℕ) := pack (side s ∘ p)

theorem side_rename (p : I → I) (s : ℕ) (i : I) :
    side (rename p s) i = side s (p i) := (pack_spec _).1 i

theorem cut_rename (p : Perm) {s : ℕ} (h : s ∈ cuts) : rename p s ∈ cuts := by
  apply (pack_spec _).2
  rw [count_eq,← (cut_spec h).1,count_eq]
  exact Equiv.sum_comp p (fun i => (side s i).toNat)

theorem pack_set (S : Finset I) (hs : #S = 3) :
    ∃ s ∈ cuts, ∀ i, side s i = true ↔ i ∈ S := by
  let f := fun i => decide (i ∈ S)
  have hh : count f = 3 := by
    rw [count_eq]
    have hz (i : I) : (f i).toNat = if i ∈ S then 1 else 0 := by
      by_cases hi : i ∈ S <;> simp [f,hi]
    simp_rw [hz]
    rw [← sum_filter]
    simpa using hs
  exact ⟨pack f,(pack_spec f).2 hh,fun i => by rw [(pack_spec f).1]; simp [f]⟩

#print axioms cut_rename
#print axioms pack_set
end Bounds811.Octet
