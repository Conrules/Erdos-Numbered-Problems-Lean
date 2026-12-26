import ErdosGraph3.RadoCut

/-!
# Keeping the previous cuts during a sequence of deletions

After p choices, at independence bound k, retain a single number C
which controls the sum of internal degrees on every remaining subset.
Delete a minimum-degree vertex and its neighbours. The two sides of
the neighbourhood have combined shortfall b = 2k - degree. Each
side gives a new cut on *every* subset of the survivors.

The old inequality can therefore be added to both cuts. Its slack
increases by 4k + 2(k+1)b while the term 2p increases by 2. This
is what permits a gain after several choices, including in graphs
which are far from regular.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s R : Finset V} {k p C : ℕ} {x : V}

def leftOver (G : V → V → Prop) (x : V) (s : Finset V) := s.erase x \ rim G x s

theorem left_sub (G : V → V → Prop) (x : V) (s : Finset V) :
    leftOver G x s ⊆ s := (sdiff_subset ..).trans (erase_subset ..)

theorem rim_left (G : V → V → Prop) (x : V) (s : Finset V) :
    rim G x s ∪ leftOver G x s = s.erase x := by
  have h : rim G x s ⊆ s.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(in_rim.mp hy).2.1.symm,(in_rim.mp hy).1⟩
  exact union_sdiff_of_subset h

theorem rim_disjoint (G : V → V → Prop) (x : V) (s : Finset V) :
    Disjoint (rim G x s) (leftOver G x s) :=
  disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 h

theorem left_card (G : V → V → Prop) (hx : x ∈ s) :
    degree G x s + #(leftOver G x s) + 1 = #s := by
  rw [degree, ← card_union_of_disjoint (rim_disjoint G x s),rim_left,card_erase_add_one hx]

theorem Limited.left (h : Limited G (k+1) s) (hx : x ∈ s) :
    Limited G k (leftOver G x s) := by
  refine ⟨h.free, ?_⟩
  intro t ht it
  have ts := ht.trans (left_sub G x s)
  have xn : x ∉ t := fun z => (mem_erase.mp (mem_sdiff.mp (ht z)).1).1 rfl
  have no : ∀ y ∈ t, ∀ u ∈ ({x} : Finset V), ¬ Touch G y u := by
    intro y hy u hu e
    obtain rfl := mem_singleton.mp hu
    exact (mem_sdiff.mp (ht hy)).2 (in_rim.mpr ⟨ts hy,e.symm⟩)
  have b := h.enlarge (singleton_subset_iff.mpr hx) ts
    (disjoint_singleton_left.mpr xn) (by simp [Independent]) it no
  rw [card_singleton] at b
  omega

theorem Limited.two_cuts (h : Limited G k s) (x : V) (sub : R ⊆ leftOver G x s)
    {b : ℕ} (short : degree G x s + b = 2*k) :
    4 * #R ≤ edges G R (rim G x s) + 4*k + 2*(k+1)*b := by
  obtain ⟨A,B,e,t,ai,bi⟩ := split_neighbours (s := rim G x s) h.free x
    (fun _ hy => (in_rim.mp hy).2)
  have z : A ∪ B ⊆ s := e ▸ rim_sub G x s
  obtain ⟨as',bs⟩ := union_subset_iff.mp z
  have rs := sub.trans (left_sub G x s)
  have dis : Disjoint (A ∪ B) R := e ▸ (rim_disjoint G x s).mono_right sub
  obtain ⟨da,db⟩ := disjoint_union_left.mp dis
  have f := h.cut as' ai rs da
  have g := h.cut bs bi rs db
  rw [degree, ← e,card_union_of_disjoint t] at short
  have eq : k - #A + (k - #B) = b := by
    have qa := h.cap _ as' ai
    have := h.cap _ bs bi
    omega
  rw [← e, edges_union G t R,← eq,mul_add]
  omega

def Budget (G : V → V → Prop) (s : Finset V) (k p C : ℕ) : Prop :=
  ∀ R ⊆ s, edges G R s + 2*p* #R ≤ 2*k* #R + C

theorem Limited.initial (h : Limited G k s) : Budget G s k 0 0 := by
  intro R _
  have b := sum_le_sum (s := R) (fun y _ => h.degree_le y)
  simpa only [edges,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm #R,mul_zero,zero_mul,add_zero] using b

theorem Budget.next (h : Limited G (k+1) s) (q : Budget G s (k+1) p C)
    (x : V) {b : ℕ} (short : degree G x s + b = 2*(k+1)) :
    Budget G (leftOver G x s) k (p+1) (C + 4*(k+1) + 2*(k+2)*b) := by
  intro R rs
  have cut := h.two_cuts x rs short
  have old := q R (rs.trans (left_sub G x s))
  have mono : edges G R (rim G x s) + edges G R (leftOver G x s) ≤ edges G R s := by
    rw [← edges_union G (rim_disjoint G x s),rim_left]
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (erase_subset ..))
  linarith only [cut,old,mono]

theorem Budget.step (h : Limited G (k+1) s) (q : Budget G s (k+1) p C)
    (hs : 0 < #s) :
    ∃ (b : ℕ) (t : Finset V), b ≤ 2*(k+1) ∧
      #t + 2*(k+1) + 1 = #s + b ∧ 2*p* #s ≤ b* #s + C ∧
      Limited G k t ∧ Budget G t k (p+1) (C + 4*(k+1) + 2*(k+2)*b) := by
  obtain ⟨x,hx,lo⟩ := exists_min_image s (fun y => degree G y s) (card_pos.mp hs)
  let b := 2*(k+1) - degree G x s
  have short : degree G x s + b = 2*(k+1) := by
    unfold b
    have := h.degree_le x
    omega
  refine ⟨b,leftOver G x s,by omega,?_,?_,h.left hx,q.next h x short⟩
  · have := left_card G hx
    omega
  · have a : #s * degree G x s ≤ edges G s s := by
      simpa only [edges,sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := s) lo
    have r := q s (Subset.refl _)
    have u := congrArg (fun i => i * #s) short
    linarith only [a,r,u]

#print axioms Budget.step
end Bounds112
