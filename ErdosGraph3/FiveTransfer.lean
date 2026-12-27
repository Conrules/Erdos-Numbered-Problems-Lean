import ErdosGraph3.FiveFresh

/-!
# From ten reference labels to every palette above the threshold

The three checks use six, nine and ten positions respectively.
For vectors indexed by colour there is no change in the scalar
product. Prices can increase, which has the correct sign after
averaging. The final ten-position check is independent of the size.
-/

namespace Bounds811.Five.Atlas
variable {m lo : ℕ} {k : Host} {den : ℤ} {D : Atlas 10}

private theorem canonical_price (ok : D.Checked lo k den) (hm : lo ≤ m)
    {a b c d e f : C m} (grow : GrowsAt 0 [a,b,c,d,e,f]) :
    0 ≤ ∑ t, (D.resize m).price a b c d e f t := by
  have va : (a : C m).val < 6 := by simpa using grow.bound (x := a) (by simp)
  have vb : (b : C m).val < 6 := by simpa using grow.bound (x := b) (by simp)
  have vc : (c : C m).val < 6 := by simpa using grow.bound (x := c) (by simp)
  have vd : (d : C m).val < 6 := by simpa using grow.bound (x := d) (by simp)
  have ve : (e : C m).val < 6 := by simpa using grow.bound (x := e) (by simp)
  have vf : (f : C m).val < 6 := by simpa using grow.bound (x := f) (by simp)
  apply ok.price_prefix hm (min_le_left m 6)
  exact ⟨(min_le_right m 6).trans (by decide),lt_min a.isLt va,lt_min b.isLt vb,
    lt_min c.isLt vc,lt_min d.isLt vd,lt_min e.isLt ve,lt_min f.isLt vf⟩

private theorem canonical_entry (ok : D.Checked lo k den)
    {a b c d e f g h i : C m} (grow : GrowsAt 0 [a,b,c,d,e,f,g,h,i]) :
    (D.resize m).entry a b c d e f g h i = (D.resize m).cost k a b c d e f g h i := by
  have va : (a : C m).val < 9 := by simpa using grow.bound (x := a) (by simp)
  have vb : (b : C m).val < 9 := by simpa using grow.bound (x := b) (by simp)
  have vc : (c : C m).val < 9 := by simpa using grow.bound (x := c) (by simp)
  have vd : (d : C m).val < 9 := by simpa using grow.bound (x := d) (by simp)
  have ve : (e : C m).val < 9 := by simpa using grow.bound (x := e) (by simp)
  have vf : (f : C m).val < 9 := by simpa using grow.bound (x := f) (by simp)
  have vg : (g : C m).val < 9 := by simpa using grow.bound (x := g) (by simp)
  have vh : (h : C m).val < 9 := by simpa using grow.bound (x := h) (by simp)
  have vi : (i : C m).val < 9 := by simpa using grow.bound (x := i) (by simp)
  have p : Prefix (min m 9) a b c d e f :=
    ⟨min_le_right _ _,lt_min a.isLt va,lt_min b.isLt vb,lt_min c.isLt vc,
      lt_min d.isLt vd,lt_min e.isLt ve,lt_min f.isLt vf⟩
  have q : Prefix (min m 9) a b c g h i :=
    ⟨min_le_right _ _,lt_min a.isLt va,lt_min b.isLt vb,lt_min c.isLt vc,
      lt_min g.isLt vg,lt_min h.isLt vh,lt_min i.isLt vi⟩
  have mark : k.mark (recode a) (recode b) (recode c) (recode d) (recode e) (recode f) (recode g) (recode h) (recode i) =
      k.mark a b c d e f g h i := by
    rw [← k.mark_map Fin.val Fin.val_injective, ← k.mark_map Fin.val Fin.val_injective
      a b c d e f g h i]
    simp only [recode_val (Nat.lt_succ_of_lt va),
      recode_val (Nat.lt_succ_of_lt vb),
      recode_val (Nat.lt_succ_of_lt vc),
      recode_val (Nat.lt_succ_of_lt vd),
      recode_val (Nat.lt_succ_of_lt ve),
      recode_val (Nat.lt_succ_of_lt vf),
      recode_val (Nat.lt_succ_of_lt vg),
      recode_val (Nat.lt_succ_of_lt vh),
      recode_val (Nat.lt_succ_of_lt vi)]
  rw [recode_entry D (Nat.lt_succ_of_lt va)
    (Nat.lt_succ_of_lt vb)
    (Nat.lt_succ_of_lt vc)
    (Nat.lt_succ_of_lt vd)
    (Nat.lt_succ_of_lt ve)
    (Nat.lt_succ_of_lt vf)
    (Nat.lt_succ_of_lt vg)
    (Nat.lt_succ_of_lt vh)
    (Nat.lt_succ_of_lt vi), ok.value, cost, cost, ok.pair_prefix (min_le_left m 9) p q, mark]
  simp only [price,resize,p.same g (recode g) (recode_val (Nat.lt_succ_of_lt vg)).symm,
    q.same d (recode d) (recode_val (Nat.lt_succ_of_lt vd)).symm]

set_option maxHeartbeats 1000000 in
private theorem canonical_ten (ok : D.Checked lo k den)
    {a b c d e f g h i j : C m} (grow : GrowsAt 0 [a,b,c,d,e,f,g,h,i,j]) :
    den * (D.resize m).ten a b c d e f g h i j ≤ -(20 * scale) := by
  have va : (a : C m).val < 10 := by simpa using grow.bound (x := a) (by simp)
  have vb : (b : C m).val < 10 := by simpa using grow.bound (x := b) (by simp)
  have vc : (c : C m).val < 10 := by simpa using grow.bound (x := c) (by simp)
  have vd : (d : C m).val < 10 := by simpa using grow.bound (x := d) (by simp)
  have ve : (e : C m).val < 10 := by simpa using grow.bound (x := e) (by simp)
  have vf : (f : C m).val < 10 := by simpa using grow.bound (x := f) (by simp)
  have vg : (g : C m).val < 10 := by simpa using grow.bound (x := g) (by simp)
  have vh : (h : C m).val < 10 := by simpa using grow.bound (x := h) (by simp)
  have vi : (i : C m).val < 10 := by simpa using grow.bound (x := i) (by simp)
  have vj : (j : C m).val < 10 := by simpa using grow.bound (x := j) (by simp)
  rw [ten,
    recode_entry D vf vj vi vd vb vg ve vc vh,
    recode_entry D ve vh vj va vd vg vc vf vi,
    recode_entry D vg vj vd vh va ve vi vb vf,
    recode_entry D vh vi vc vg va vb vj ve vf,
    recode_entry D vb vi vg vc va vh vf vd vj,
    recode_entry D va vg vh vb vc vi vd ve vj,
    recode_entry D vc vf ve vb va vd vi vh vj,
    recode_entry D vb vd vf va vc ve vg vi vj,
    recode_entry D vd ve va vf vb vc vj vg vh,
    recode_entry D va vc vb ve vd vf vh vg vi]
  exact ok.all _ _ _ _ _ _ _ _ _ _

theorem Checked.works (ok : D.Checked lo k den) (hm : lo ≤ m) :
    (D.resize m).Works k den := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d e f
    obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f] 0
    simp only [List.map_cons,List.map_nil] at grow
    have w := canonical_price ok hm grow
    rw [← addAll_eq,(D.resize m).price_sum_perm,addAll_eq] at w
    exact w
  · intro a b c d e f g h i
    obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f,g,h,i] 0
    simp only [List.map_cons,List.map_nil] at grow
    have w := canonical_entry ok grow
    rw [entry_perm,cost_perm] at w
    exact w
  · intro a b c d e f g h i j
    obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f,g,h,i,j] 0
    simp only [List.map_cons,List.map_nil] at grow
    have w := canonical_ten ok grow
    rw [ten_perm] at w
    exact w

#print axioms Checked.works
end Bounds811.Five.Atlas
