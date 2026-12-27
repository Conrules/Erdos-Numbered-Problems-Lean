import ErdosGraph3.LatinTest

/-!
# Completeness of the row extension search

After the first two rows have been normalized, a surviving Latin
square supplies an element of every successive filtered list.
-/

namespace Bounds811.Latin

def Third (p : Perm) := ∃ i, p (p (p i)) = i

def Separated (P : I → Perm) : Prop :=
  ∀ i j, i ≠ j → ∀ x, P i x ≠ P j x

def Cyclic (P : I → Perm) : Prop :=
  ∀ i j, i ≠ j → Third ((P i).symm.trans (P j))

variable {p q : Perm} {a b : Row}

theorem triangle_eq (ha : Records a p) (hb : Records b q)
    (h : Third (p.symm.trans q)) : triangle a b = true := by
  obtain ⟨i,t⟩ := h
  refine List.any_eq_true.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
  have e (j : I) : step a b j = ((p.symm.trans q) j).val := by
    rw [step,ha.rev,hb.fwd]; rfl
  rw [third,e,e,e,t,beq_self_eq_true]

theorem compatible_eq (ha : Records a p) (hb : Records b q)
    (ne : ∀ i, p i ≠ q i) (h : Third (p.symm.trans q)) : compatible a b = true := by
  rw [compatible,Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_,triangle_eq ha hb h⟩
  intro i hi
  let j : I := ⟨i,List.mem_range.mp hi⟩
  change (read a j != read b j) = true
  rw [ha.fwd,hb.fwd]
  simp [Fin.val_inj,ne]

theorem reject {P : I → Perm} (sep : Separated P) (cy : Cyclic P)
    (first : ∀ i, P i 0 = i) {n k : ℕ} (len : k+n = 8)
    {s : List Row} (hit : ∀ i : I, k ≤ i.val → ∃ b ∈ s, Records b (P i))
    (stop : dead n k s = true) : False := by
  induction n generalizing k s with
  | zero => contradiction
  | succ n ih =>
    let i : I := ⟨k,by omega⟩
    obtain ⟨a,ma,ha⟩ := hit i le_rfl
    rw [dead] at stop
    have t := List.all_eq_true.mp stop a ma
    have e : read a 0 = k := (ha.fwd 0).trans (congrArg Fin.val (first i))
    simp only [e,beq_self_eq_true,if_true] at t
    refine ih (k := k+1) (by omega) ?_ t
    intro j hj
    obtain ⟨b,mb,hb⟩ := hit j (by omega)
    have ne : i ≠ j := Fin.ne_of_val_ne (show k ≠ j.val by omega)
    have g : read b 0 = j.val := (hb.fwd 0).trans (congrArg Fin.val (first j))
    refine ⟨b,List.mem_filter.mpr ⟨mb,?_⟩,hb⟩
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,compatible_eq ha hb (sep i j ne) (cy i j ne)⟩

#print axioms reject
end Bounds811.Latin
