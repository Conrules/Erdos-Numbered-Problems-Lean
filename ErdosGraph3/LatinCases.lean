import ErdosGraph3.LatinTest
import ErdosGraph3.LatinNormal

/-!
# The two exceptional cycle types

In the normal form, all even cycles can be matched at once
by the even positions. Otherwise a cyclic change of the starting
index brings the permutation to one of our two explicit rows.
-/

namespace Bounds811.Latin

def rotation (k : I) : Perm where
  toFun i := ⟨(i.val+k.val)%8,by omega⟩
  invFun j := ⟨(j.val+8-k.val)%8,by omega⟩
  left_inv i := by apply Fin.ext; dsimp; omega
  right_inv i := by apply Fin.ext; dsimp; omega

def narrow : Test := fun i j => j != i && j ≤ i+1

def evenPos (i : Fin 4) : I := ⟨2*i.val,by omega⟩

def rotateCheck (a b : Row) (k : I) : Bool :=
  decide (∀ i : I, read b (rotation k i) = (read a i + k.val) % 8)

def casesOK (a : Row) : Bool :=
  decide (∀ i : Fin 4, read a (evenPos i) = 2*i.val+1) ||
  decide (∃ k : I, rotateCheck a short k = true ∨ rotateCheck a long k = true)

set_option maxRecDepth 5000 in
private theorem cases_checked :
    (pool narrow (fun _ => true)).all casesOK = true := by decide +kernel

def Shows (a : Row) (p : Perm) : Prop := ∀ i : I, read a i = (p i).val

private theorem rotated {a b : Row} {p : Perm} {k : I} (ha : Records a p)
    (h : rotateCheck a b k = true) : Shows b (rename (rotation k) p) := by
  unfold rotateCheck at h
  rw [decide_eq_true_eq] at h
  intro i
  obtain ⟨j,rfl⟩ := (rotation k).surjective i
  rw [h j,ha.fwd,rename_apply,Equiv.symm_apply_apply]
  rfl

theorem split_cases (p : Perm) (free : ∀ i, p i ≠ i) :
    ∃ u : Perm, (∀ i : Fin 4, (rename u p (evenPos i)).val = 2*i.val+1) ∨
      Shows short (rename u p) ∨ Shows long (rename u p) := by
  obtain ⟨u,hu⟩ := normal p
  have a : ∀ i : I, narrow i (rename u p i) = true := by
    intro i
    have ne : (rename u p i).val ≠ i.val := by
      intro he
      have e := Fin.ext he
      apply free (u.symm i)
      apply u.injective
      rw [Equiv.apply_symm_apply]
      exact e
    simp [narrow,ne,hu]
  obtain ⟨w,hw,ha⟩ := complete (rename u p) a (fun _ _ => rfl)
  have h := List.all_eq_true.mp cases_checked w hw
  rw [casesOK,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  rcases h with e|⟨k,h|h⟩
  · exact ⟨u,Or.inl fun i => (ha.fwd (evenPos i)).symm.trans (e i)⟩
  · exact ⟨u.trans (rotation k),Or.inr (Or.inl (rotated ha h))⟩
  · exact ⟨u.trans (rotation k),Or.inr (Or.inr (rotated ha h))⟩

#print axioms split_cases
end Bounds811.Latin
