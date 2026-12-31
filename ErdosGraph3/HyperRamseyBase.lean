import ErdosGraph3.CubeRamsey
import Mathlib.Data.Finset.Preimage
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.EquivFin

/-!
# Two-colour uniform Ramsey numbers for Erdős 562 and 564

The minimum agrees by definition with Combinatorics.hypergraphRamsey in
Formal Conjectures. A finite witness from the cube argument avoids any
assumptions about the existence of this minimum.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

variable {V : Type*} {r k m n b : ℕ}

def forces (r k n : ℕ) : Prop :=
  ∀ c : Finset (Fin n) → Bool, ∃ S : Finset (Fin n), #S = k ∧ ∃ z, MonoOn r c S z

def R (r k : ℕ) : ℕ := sInf {n | forces r k n}

theorem realizes (r k : ℕ) : forces r k (R r k) := by
  apply Nat.sInf_mem (s := {n | forces r k n})
  let N := cost (Fintype.card Bool) r k
  refine ⟨N,?_⟩
  intro c
  obtain ⟨T,_,s,z,h⟩ := finite_ramsey r k (univ : Finset (Fin N))
    (by rw [card_univ,Fintype.card_fin]) c
  obtain ⟨S,i,g⟩ := exists_subset_card_eq s
  exact ⟨S,g,z,fun E j => h E (j.trans i)⟩

theorem size_le (r k : ℕ) : k ≤ R r k := by
  obtain ⟨S,s,_⟩ := realizes r k (fun _ => false)
  simpa [s] using card_le_univ S

theorem extract (P : Finset V) (w : R r k ≤ #P) (c : Finset V → Bool) :
    ∃ S ⊆ P, #S = k ∧ ∃ z, MonoOn r c S z := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (R r k)) ≤ Fintype.card P by simpa using w)
  let f : Fin (R r k) ↪ V := g.trans (Function.Embedding.subtype _)
  obtain ⟨S,i,z,t⟩ := realizes r k (fun E => c (E.map f))
  refine ⟨S.map f,?_,by rw [card_map,i],z,?_⟩
  · intro v j
    obtain ⟨x,_,rfl⟩ := mem_map.mp j
    exact (g x).property
  intro E j h
  obtain ⟨D,d,rfl⟩ := subset_map_iff.mp j
  rw [card_map] at h
  exact t D d h

theorem upper : R r k ≤ n ↔ forces r k n := by
  refine ⟨fun h c => ?_,fun h => Nat.sInf_le (s := {n | forces r k n}) h⟩
  obtain ⟨S,_,q,u⟩ := extract univ (by simpa using h : R r k ≤ #(univ : Finset (Fin n))) c
  exact ⟨S,q,u⟩

theorem target_mono (i : m ≤ k) : R r m ≤ R r k := by
  apply upper.mpr
  intro c
  obtain ⟨S,g,z,t⟩ := realizes r k c
  obtain ⟨T,j,a⟩ := exists_subset_card_eq (show m ≤ #S by omega)
  exact ⟨T,a,z,fun E h => t E (h.trans j)⟩

#print axioms realizes
#print axioms extract
#print axioms upper
#print axioms target_mono
end Bounds562
