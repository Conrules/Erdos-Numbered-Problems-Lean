import ErdosGraph3.RadoChain

/-!
# Erdős 112, retaining the total degree deficit

For independence bound k and u vertices, let H = 2ku - sum of degrees.
Remove a minimum-degree vertex of degree d = 2k-b and all d neighbours,
leaving v = u-d-1 vertices with corresponding deficit J at bound k-1.
The removed set accounts for at most b(d+1) of the deficit. The old
deficit on the survivors is J + 2v minus the size of the cut. In
particular the cut estimate gives

    H + 2u + b^2 <= J + (4k+1)b + 8k + 2.

The argument can keep the earlier subset inequalities at the same time.
No hypotheses on the order or degree sequence other than nonemptiness
are required.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s : Finset V} {k p C : ℕ}

def deficit (G : V → V → Prop) (k : ℕ) (s : Finset V) :=
  2*k* #s - edges G s s

theorem Limited.deficit_sum (h : Limited G k s) :
    deficit G k s + edges G s s = 2*k* #s := by
  apply Nat.sub_add_cancel
  simpa only [mul_zero, zero_mul,add_zero] using h.initial s (Subset.refl _)

/-- The purely numerical constraints across one deletion. H is the
total old deficit, z is the old deficit on the survivors. -/
structure Transition (k u v b H J p C : ℕ) : Prop where
  short : b ≤ 2*k
  size : v + 2*k + 1 = u + b
  min_degree : H ≤ b*u
  old : 2*p*u ≤ H+C
  keep : ∃ z : ℕ, H + b*b ≤ z + b*(2*k+1) ∧ 2*p*v ≤ z+C ∧
    z ≤ J + 2*v ∧ z + 2*v ≤ J + 4*k + 2*(k+1)*b

theorem Transition.loss {u v b H J : ℕ} (h : Transition k u v b H J p C) :
    H + 2*u + b^2 ≤ J + (4*k+1)*b + 8*k + 2 := by
  obtain ⟨_,r,_,_,q⟩ := h.keep
  linarith only [r,q,h.size]

theorem Limited.transition (h : Limited G (k+1) s) (hs : 0 < #s) (q : Budget G s (k+1) p C) :
    ∃ (b : ℕ) (t : Finset V), Limited G k t ∧
      Budget G t k (p+1) (C + 4*(k+1) + 2*(k+2)*b) ∧
      Transition (k+1) #s #t b (deficit G (k+1) s) (deficit G k t) p C := by
  obtain ⟨x,hx,lo⟩ := exists_min_image s (fun y => degree G y s) (card_pos.mp hs)
  let b := 2*(k+1) - degree G x s
  let t := leftOver G x s
  have short : degree G x s + b = 2*(k+1) := by
    unfold b
    have := h.degree_le x
    omega
  have size : degree G x s + #t + 1 = #s := left_card G hx
  have ts : t ⊆ s := left_sub G x s
  have cap : Limited G k t := h.left hx
  have ds := h.deficit_sum
  refine ⟨b,t,cap,q.next h x short,by omega,by omega,?_,?_,?_⟩
  · have a : #s * degree G x s ≤ edges G s s := by
      simpa only [edges,sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := s) lo
    linarith only [a,ds,congrArg (fun i => i * #s) short]
  · linarith only [ds,q s (Subset.refl _)]
  let z := 2*(k+1)* #t - edges G t s
  have zsum : z + edges G t s = 2*(k+1)* #t := by
    apply Nat.sub_add_cancel
    simpa only [mul_zero,zero_mul,add_zero] using h.initial t ts
  have mono : edges G t (rim G x s) + edges G t t ≤ edges G t s := by
    dsimp only [t]
    rw [← edges_union G (rim_disjoint G x s),rim_left]
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (erase_subset ..))
  refine ⟨z,?_,?_,?_,?_⟩
  · have c : #(s \ t) = degree G x s + 1 := by
      rw [card_sdiff_of_subset ts]
      omega
    have a : #(s \ t) * degree G x s ≤ edges G (s \ t) s := by
      simpa only [edges,sum_const,nsmul_eq_mul,Nat.cast_id] using
        sum_le_sum (s := s \ t) fun y hy => lo y (mem_sdiff.mp hy).1
    have f : edges G (s \ t) s + edges G t s = edges G s s :=
      sum_sdiff ts
    rw [c] at a
    have g := congrArg (fun i => 2*(k+1)*i) size
    have r := congrArg (fun i => i * (degree G x s+1)) short
    have l := congrArg (fun i => i * b) short
    linarith only [ds,zsum,a,f,g,r,l]
  · linarith only [zsum,q t ts]
  · linarith only [zsum,mono,cap.deficit_sum,Nat.zero_le (edges G t (rim G x s))]
  · have cut := h.two_cuts x (show t ⊆ leftOver G x s from Subset.refl _) short
    linarith only [zsum,mono,cap.deficit_sum,cut]

#print axioms Limited.transition
#print axioms Transition.loss
end Bounds112
