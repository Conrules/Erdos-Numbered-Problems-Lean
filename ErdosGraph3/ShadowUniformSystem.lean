import ErdosGraph3.ShadowUniformFork

/-!
# Verifying the hypotheses of the link energy argument

A cross-pair in one direction rules out every cross-pair
in the reverse direction. There is at most one term in
each directed count.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

lemma Fork.one (s : Fork H i e f) (a : Free H h) (k : Linear H h)
    (p : x ∈ e) (q : z ∈ f) (dx : i ≠ x) (dz : i ≠ z) :
    Energy.joined (graph H) (block H) i x z ≤ 1 := by
  let T := (block H i z).filter ((graph H).Adj x)
  have b : #T ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y py v pv
    obtain ⟨r,m⟩ := mem_filter.mp py
    obtain ⟨t,n⟩ := mem_filter.mp pv
    have dy := (mem_block.mp r).2.1
    have dv := (mem_block.mp t).2.1
    rw [block_eq a.shape k s.right s.snd q dz] at r t
    exact s.unique_end a k p p (mem_sdiff.mp r).1 (mem_sdiff.mp t).1 dx dx dy dv m n
  unfold Energy.joined unitAt
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast b

lemma Fork.empty (s : Fork H i e f) (a : Free H h) (k : Linear H h)
    (p : x ∈ e) (q : z ∈ f) (dx : i ≠ x) (dz : i ≠ z)
    (t : y ∈ block H i z) (d : (graph H).Adj x y) :
    Energy.joined (graph H) (block H) i z x = 0 := by
  obtain ⟨_,dy,zy,_⟩ := mem_block.mp t
  rw [block_eq a.shape k s.right s.snd q dz] at t
  refine sum_eq_zero fun u r => ?_
  have du := (mem_block.mp r).2.1
  rw [block_eq a.shape k s.left s.fst p dx] at r
  refine if_neg fun c => zy ?_
  exact s.unique_end a k (mem_sdiff.mp r).1 p q (mem_sdiff.mp t).1 du dx dz dy c.symm d

theorem system (a : Free H h) (k : Linear H h) :
    Energy.System (graph H) (block H) h where
  degree := block_size a.shape k
  swap := swap H
  rotate := rotate H
  cross := by
    rintro i x z ⟨dx,e,b,ei,p⟩ ⟨dz,f,c,fi,q⟩ d m
    have t : e ≠ f := by
      rintro rfl
      exact m (mem_block.mpr ⟨dx,dz,d.symm,e,b,ei,p,q⟩)
    have s : Fork H i e f := ⟨b,c,ei,fi,t⟩
    rw [Nat.cast_one]
    by_cases l : ∃ y ∈ block H i z, (graph H).Adj x y
    · obtain ⟨y,r,w⟩ := l
      rw [s.empty a k p q dx dz r w,add_zero]
      exact s.one a k p q dx dz
    have zero : Energy.joined (graph H) (block H) i x z = 0 :=
      sum_eq_zero fun y r => if_neg (fun w => l ⟨y,r,w⟩)
    rw [zero,zero_add]
    exact s.rev.one a k q p dz dx

#print axioms Fork.one
#print axioms Fork.empty
#print axioms system
end Bounds1178.Blocks
