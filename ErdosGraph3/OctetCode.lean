import ErdosGraph3.OctetQuad

/-!
# Invariants of an ordered list of cuts

Reading a column of the incidence matrix from top to bottom
gives a binary signature. The key records the multiplicities of
the signatures in hexadecimal digits. It is invariant under every
permutation of the colours. We can sort by the full signature
without changing any of these keys.
-/

namespace Bounds811.Octet
open Finset

def sig3 (a b c : ℕ) (i : I) :=
  4*(side a i).toNat + 2*(side b i).toNat + (side c i).toNat

def Quad.sig (q : Quad) (i : I) := 8*sig3 q.a q.b q.c i + sig3 q.d q.e q.f i

def key (g : I → ℕ) :=
  (1 <<< (4*g 0)) + (1 <<< (4*g 1)) + (1 <<< (4*g 2)) + (1 <<< (4*g 3)) +
    (1 <<< (4*g 4)) + (1 <<< (4*g 5)) + (1 <<< (4*g 6)) + (1 <<< (4*g 7))

def key3 (a b c : ℕ) := key (sig3 a b c)
def Quad.key (q : Quad) := Octet.key q.sig

theorem key_relabel {g f : I → ℕ} (p : Perm) (e : ∀ i, f i = g (p i)) :
    key f = key g := by
  have eq (z : I → ℕ) : key z = ∑ i, 1 <<< (4*z i) :=
    (expand (fun i => 1 <<< (4*z i))).symm
  rw [eq,eq,← Equiv.sum_comp p (fun i => 1 <<< (4*g i))]
  exact sum_congr rfl (fun i _ => by rw [e])

theorem key3_relabel (a b c : ℕ) (p : Perm) :
    key3 (rename p a) (rename p b) (rename p c) = key3 a b c := by
  apply key_relabel p
  intro i
  simp only [sig3,side_rename]

theorem Quad.sig_map (q : Quad) (p : I → I) (i : I) :
    (q.map p).sig i = q.sig (p i) := by
  simp only [map,sig,sig3,side_rename]

theorem Quad.key_map (q : Quad) (p : Perm) : (q.map p).key = q.key :=
  key_relabel p (q.sig_map p)

theorem Quad.normalize (q : Quad) : ∃ p : Perm, Antitone (q.map p).sig := by
  let g : I → ℕᵒᵈ := fun i => OrderDual.toDual (q.sig i)
  let p := Tuple.sort g
  refine ⟨p,fun i j h => ?_⟩
  rw [sig_map,sig_map]
  exact Tuple.monotone_sort g h

def diff (s : ℕ) := s ^^^ (s >>> 1)

def step (u s : ℕ) := ((((s >>> 1) &&& 127) ||| s ||| u) == (s ||| u))

theorem step_of {u s : ℕ}
    (h : ∀ i : ℕ, i < 7 → u.testBit i = false → s.testBit (i+1) → s.testBit i) :
    step u s := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  have h₀ : (127:ℕ).testBit i = decide (i < 7) := by
    rw [show 127 = (2:ℕ)^7-1 by decide,Nat.testBit_two_pow_sub_one]
  simp only [Nat.testBit_or,Nat.testBit_and,h₀,Nat.testBit_shiftRight,add_comm 1 i]
  by_cases hi : i < 7
  · cases hu : u.testBit i <;> cases hs : s.testBit (i+1) <;> simp [hi]
    exact h i hi hu hs
  simp [hi]

#print axioms Quad.normalize
#print axioms Quad.key_map
#print axioms step_of
end Bounds811.Octet
