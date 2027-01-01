import ErdosGraph3.RamseyShapeCertificate

/-!
# A kernel-checkable catalogue of ordered split trees

Index the table by the number of internal vertices. Each tree is
obtained by combining two smaller entries. The proof of coverage
does not rely on any external enumeration.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

def catalogue : ℕ → List Shape
  | 0 => [tip]
  | m+1 => (List.range (m+1)).attach.flatMap fun i =>
      (catalogue i.val).flatMap fun p =>
        (catalogue (m-i.val)).map fun q => join p q
termination_by n => n
decreasing_by
  · omega
  · exact List.mem_range.mp i.property

theorem listed (h : mass t = m+1) : t ∈ catalogue m := by
  induction t generalizing m with
  | tip =>
    rw [mass] at h
    have : m = 0 := by omega
    simp [this,catalogue]
  | join p q a b =>
    rw [mass] at h
    have := positive p
    have := positive q
    cases m with
    | zero => omega
    | succ m =>
      rw [catalogue]
      let i : {i // i ∈ List.range (m+1)} := ⟨mass p-1,List.mem_range.mpr (by omega)⟩
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_attach _ _,List.mem_flatMap.mpr ⟨p,a ?_,List.mem_map.mpr ⟨q,b ?_,rfl⟩⟩⟩
      · dsimp [i]; omega
      dsimp [i]; omega

def peel : Shape → List Shape
  | tip => []
  | join p q =>
    (if p = tip then [q] else (peel p).map fun u => join u q) ++
    (if q = tip then [p] else (peel q).map fun v => join p v)

lemma peeled (h : u ∈ peel t) : Minor u t ∧ mass u + 1 = mass t := by
  induction t generalizing u with
  | tip => simp [peel] at h
  | join p q l r =>
    rw [peel] at h
    rcases List.mem_append.mp h with e|e
    · cases p with
      | tip =>
        obtain rfl := List.mem_singleton.mp e
        exact ⟨.right (.refl _),by simp [mass,add_comm]⟩
      | join a b =>
        obtain ⟨x,v,rfl⟩ := List.mem_map.mp e
        obtain ⟨i,j⟩ := l v
        exact ⟨.both i (.refl _),by rw [mass,mass]; omega⟩
    cases q with
    | tip =>
      obtain rfl := List.mem_singleton.mp e
      exact ⟨.left (.refl _),rfl⟩
    | join a b =>
      obtain ⟨x,v,rfl⟩ := List.mem_map.mp e
      obtain ⟨i,j⟩ := r v
      exact ⟨.both (.refl _) i,by rw [mass,mass]; omega⟩

#print axioms listed
#print axioms peeled
end Bounds562.Step
