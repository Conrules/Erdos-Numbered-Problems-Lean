import ErdosGraph3.LocalSphereJoin

/-!
# A short predecessor and several further contacts

Build a vertex set joining all the contacts to a common
centre, without the vertex whose degree will be tested.
One short path saves exactly one vertex in the estimate.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

theorem many (s : x ∈ S) (v : B ⊆ disk G S x (i+1)) (n : z ∉ B)
    (b : z ∉ disk G S x i) (a : Enough G A) (u : x ∈ A) (l : z ∉ A) (m : A ⊆ S) :
    ∃ T, A ⊆ T ∧ T ⊆ S ∧ B ⊆ T ∧ z ∉ T ∧ Enough G T ∧ #T ≤ #A + #B*(i+1) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨A,Subset.rfl,m,empty_subset _,l,a,by simp⟩
  | @insert y B w ih =>
    obtain ⟨T,r,t,d,e,f,g⟩ := ih (fun _ j => v (mem_insert_of_mem j))
      (fun j => n (mem_insert_of_mem j))
    have h : y ≠ z := by rintro rfl;exact n (mem_insert_self _ _)
    obtain ⟨U,r₁,t₁,d₁,e₁,f₁,g₁⟩ :=
      avoid (v (mem_insert_self _ _)) h b f (r u) e
    refine ⟨U,r.trans r₁,t₁.trans (union_subset t (within s)),
      insert_subset d₁ (d.trans r₁),e₁,f₁,?_⟩
    rw [card_insert_of_notMem w,Nat.add_mul,one_mul]
    omega

theorem predecessor (s : x ∈ S) (b : z ∉ disk G S x i) (j : w ∈ disk G S x i) :
    ∃ A, A ⊆ S ∧ x ∈ A ∧ w ∈ A ∧ z ∉ A ∧ Enough G A ∧ #A ≤ i+1 := by
  obtain ⟨A,r,t,d,e,f⟩ := join j (single G x) (mem_singleton_self _)
  have c := t.trans (union_subset (singleton_subset_iff.mpr (root G S x i)) Subset.rfl)
  exact ⟨A,c.trans (within s),r (mem_singleton_self _),d,fun w => b (c w),e,
    by rw [card_singleton] at f;omega⟩

theorem fan (s : x ∈ S) (b : z ∉ disk G S x i) (j : w ∈ disk G S x i)
    (v : B ⊆ disk G S x (i+1)) (n : z ∉ B) :
    ∃ T, T ⊆ S ∧ w ∈ T ∧ B ⊆ T ∧ z ∉ T ∧ Enough G T ∧ #T ≤ (#B+1)*(i+1) := by
  obtain ⟨A,r,t,d,e,f,g⟩ := predecessor s b j
  obtain ⟨T,a,c,u,l,p,q⟩ := many s v n b f t e r
  exact ⟨T,c,a d,u,l,p,by rw [Nat.add_mul,one_mul];omega⟩

#print axioms many
#print axioms predecessor
#print axioms fan
end Bounds667.Sphere
