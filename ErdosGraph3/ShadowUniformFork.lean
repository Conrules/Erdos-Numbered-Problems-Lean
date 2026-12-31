import ErdosGraph3.ShadowUniformGraph

/-!
# Only one pair can be covered between two link blocks

Two different cross-pairs would require two additional
edges. Each adds at most h vertices to the union of the
first two, giving at most 4h+3 vertices altogether.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

structure Fork (H : Finset (Finset V)) (i : V) (e f : Finset V) : Prop where
  left : e ∈ H
  right : f ∈ H
  fst : i ∈ e
  snd : i ∈ f
  ne : e ≠ f

lemma Fork.rev (s : Fork H i e f) : Fork H i f e :=
  ⟨s.right,s.left,s.snd,s.fst,s.ne.symm⟩

lemma Fork.outside (s : Fork H i e f) (a : Shape H h) (k : Linear H h)
    (p : x ∈ e) (d : i ≠ x) : x ∉ f :=
  fun v => s.ne (k.unique a s.left s.right s.fst p s.snd v d)

lemma Fork.size (s : Fork H i e f) (a : Shape H h) : #(e ∪ f) ≤ 2*h+3 := by
  have m : 0 < #(e ∩ f) := card_pos.mpr ⟨i,mem_inter.mpr ⟨s.fst,s.snd⟩⟩
  have v := card_union_add_card_inter e f
  rw [a.size s.left,a.size s.right] at v
  omega

lemma grows (a : Shape H h) (p : g ∈ H) (s : x ∈ g) (t : y ∈ g)
    (u : x ∈ D) (v : y ∈ D) (d : x ≠ y) : #(D ∪ g) ≤ #D + h := by
  have l : 1 < #(D ∩ g) := one_lt_card_iff.mpr
    ⟨x,y,mem_inter.mpr ⟨u,s⟩,mem_inter.mpr ⟨v,t⟩,d⟩
  have m := card_union_add_card_inter D g
  rw [a.size p] at m
  omega

lemma Fork.unique_end (s : Fork H i e f) (a : Free H h) (k : Linear H h)
    (p : x ∈ e) (q : u ∈ e) (r : y ∈ f) (t : v ∈ f)
    (dx : i ≠ x) (du : i ≠ u) (dy : i ≠ y) (dv : i ≠ v)
    (c : (graph H).Adj x y) (d : (graph H).Adj u v) : y = v := by
  by_contra l
  obtain ⟨xy,g,b,ax,ay⟩ := c
  obtain ⟨uv,j,m,au,av⟩ := d
  have eg : e ≠ g := fun n => s.rev.outside a.shape k r dy (n.symm ▸ ay)
  have ej : e ≠ j := fun n => s.rev.outside a.shape k t dv (n.symm ▸ av)
  have fg : f ≠ g := fun n => s.outside a.shape k p dx (n.symm ▸ ax)
  have fj : f ≠ j := fun n => s.outside a.shape k q du (n.symm ▸ au)
  have gj : g ≠ j := fun n => fg (k.unique a.shape s.right b r t ay (n.symm ▸ av) l)
  have w := a.wide s.left s.right b m ⟨s.ne,eg,ej,fg,fj,gj⟩
  rw [← union_assoc] at w
  have d1 := s.size a.shape
  have d2 := grows a.shape b ax ay (mem_union_left f p) (mem_union_right e r) xy
  have d3 := grows a.shape m au av (mem_union_left g (mem_union_left f q))
    (mem_union_left g (mem_union_right e t)) uv
  omega

#print axioms Fork.outside
#print axioms Fork.size
#print axioms Fork.unique_end
end Bounds1178.Blocks
