import ErdosGraph3.LatinObstruction

/-!
# Sorting the remaining six rows

Changing the column order and applying the same bijection to the
colours conjugates every relative permutation. The new first
column indexes the rows. We need no symmetry of the Latin square.
-/

namespace Bounds811.Latin
variable {P : I → Perm}

theorem Separated.free (sep : Separated P) (i j : I) (ne : i ≠ j) (x : I) :
    ((P i).symm.trans (P j)) x ≠ x := by
  intro e
  exact sep i j ne ((P i).symm x) (((P i).apply_symm_apply x).trans e.symm)

theorem sort_rows (sep : Separated P) (cy : Cyclic P)
    (u : Perm) (a : Row) (kind : Exceptional a)
    (m : Shows a (rename u ((P 0).symm.trans (P 1)))) :
    ∃ Q : I → Perm, Separated Q ∧ Cyclic Q ∧ (∀ i, Q i 0 = i) ∧
      Q 0 = Equiv.refl I ∧ Records a (Q 1) := by
  let R (i : I) := rename u ((P 0).symm.trans (P i))
  have sep' : Separated R := by
    intro i j ne x e
    exact sep i j ne _ (u.injective e)
  have cy' : Cyclic R := by
    intro i j ne
    have e : (R i).symm.trans (R j) = rename u ((P i).symm.trans (P j)) := by
      ext x
      simp [R,rename]
    rw [e]
    exact (cy i j ne).rename_by u
  let col := fun i => R i 0
  have inj : Function.Injective col := by
    intro i j e
    by_contra ne
    exact sep' i j ne 0 e
  let w : Perm := Equiv.ofBijective col (Finite.injective_iff_bijective.mp inj)
  let Q := fun i => R (w.symm i)
  have first : ∀ i, Q i 0 = i := fun i => w.apply_symm_apply i
  have e : R 0 = Equiv.refl I := by ext x; simp [R,rename]
  have e0 : w.symm 0 = 0 := by
    rw [Equiv.symm_apply_eq]
    change (0:I) = R 0 0
    rw [e]; rfl
  have e1 : w.symm 1 = 1 := by
    rw [Equiv.symm_apply_eq]
    change (1:I) = R 1 0
    apply Fin.ext
    have h : read a 0 = 1 := by rcases kind with rfl|rfl <;> decide
    exact h.symm.trans (m 0)
  refine ⟨Q,fun i j ne => sep' _ _ (w.symm.injective.ne ne),
    fun i j ne => cy' _ _ (w.symm.injective.ne ne),first,?_,?_⟩
  · change R (w.symm 0) = _
    rw [e0,e]
  · change Records a (R (w.symm 1))
    rw [e1]
    exact m.records kind

theorem reduce_to_search (s₁ s₂ : List Row) (c₁ : Covers short s₁) (c₂ : Covers long s₂)
    (sep : Separated P)
    (no : ∀ i j, i ≠ j → ¬ Alternates ((P i).symm.trans (P j))) :
    dead 6 2 s₁ ≠ true ∨ dead 6 2 s₂ ≠ true := by
  have cy : Cyclic P := by
    intro i j ne
    obtain ⟨u,a,kind,h⟩ := exceptional (sep.free i j ne) (no i j ne)
    exact Third.pull (h.third kind)
  obtain ⟨u,a,kind,m⟩ := exceptional (sep.free 0 1 (by decide)) (no 0 1 (by decide))
  obtain ⟨Q,s,c,first,r,ha⟩ := sort_rows sep cy u a kind m
  rcases kind with rfl|rfl
  · exact Or.inl fun stop => reject s c first rfl (seed_mem c₁ s c r ha) stop
  · exact Or.inr fun stop => reject s c first rfl (seed_mem c₂ s c r ha) stop

#print axioms reduce_to_search
end Bounds811.Latin
