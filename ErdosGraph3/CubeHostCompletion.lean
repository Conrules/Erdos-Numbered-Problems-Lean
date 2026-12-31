import ErdosGraph3.CubeHostBlock

/-!
# Completing a block to a full three-cube

An outside common neighbour of each triple provides the
last row and last column. No condition on adjacency between
the two outside vertices is needed.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

omit [Fintype V] in
lemma four_inj {a b c d : V}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Function.Injective (![a,b,c,d] : Fin 4 → V) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

set_option maxHeartbeats 540000 in
omit [Fintype V] in
lemma complete_six {u v : V} (dis : Disjoint A B)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ay : G.Adj a y) (az : G.Adj a z) (bx : G.Adj b x)
    (bz : G.Adj b z) (cx : G.Adj c x) (cy : G.Adj c y)
    (hu : ∀ x ∈ B, G.Adj u x) (hv : ∀ x ∈ A, G.Adj v x)
    (ua : u ∉ A) (vb : v ∉ B) (uv : u ≠ v) : Q3 ⊑ G := by
  have f := four_inj ab ac (ne_of_mem_of_not_mem ha ua) bc
    (ne_of_mem_of_not_mem hb ua) (ne_of_mem_of_not_mem hc ua)
  have g := four_inj xy xz (ne_of_mem_of_not_mem hx vb) yz
    (ne_of_mem_of_not_mem hy vb) (ne_of_mem_of_not_mem hz vb)
  have sep {p q : V} (e : p ∈ A) (w : q ∈ B) : p ≠ q :=
    fun j => disjoint_left.mp dis e (j.symm ▸ w)
  have ax := sep ha hx
  have by' := sep hb hy
  have cz := sep hc hz
  have av := (hv a ha).symm
  have bv := (hv b hb).symm
  have cv := (hv c hc).symm
  have ux := hu x hx
  have uy := hu y hy
  have uz := hu z hz
  have off (i j : Fin 4) (e : i ≠ j) : G.Adj (![a,b,c,u] i) (![x,y,z,v] j) := by
    fin_cases i <;> fin_cases j <;> first | exact (e rfl).elim | assumption
  refine cube_of_arrays _ _ f g (fun i j => ?_) off
  rcases eq_or_ne i j with rfl|w
  · fin_cases i <;> assumption
  exact (off i j w).ne

lemma complete_block {u v : V} (dis : Disjoint A B)
    (r : #A = 3) (s : #B = 3) (h : 8 ≤ arcs G A B)
    (hu : ∀ x ∈ B, G.Adj u x) (hv : ∀ x ∈ A, G.Adj v x)
    (ua : u ∉ A) (vb : v ∉ B) (uv : u ≠ v) : Q3 ⊑ G := by
  obtain ⟨a,ha,x,hx,t⟩ := focus r s h
  obtain ⟨b,hb,c,hc,ab,ac,bc⟩ := triple r ha
  obtain ⟨y,hy,z,hz,xy,xz,yz⟩ := triple s hx
  have ay : G.Adj a y := by by_contra e; exact xy (t _ ha _ hy e).2.symm
  have az : G.Adj a z := by by_contra e; exact xz (t _ ha _ hz e).2.symm
  have bx : G.Adj b x := by by_contra e; exact ab (t _ hb _ hx e).1.symm
  have bz : G.Adj b z := by by_contra e; exact ab (t _ hb _ hz e).1.symm
  have cx : G.Adj c x := by by_contra e; exact ac (t _ hc _ hx e).1.symm
  have cy : G.Adj c y := by by_contra e; exact ac (t _ hc _ hy e).1.symm
  exact complete_six dis ha hb hc ab ac bc hx hy hz xy xz yz ay az bx bz cx cy hu hv ua vb uv

#print axioms four_inj
#print axioms complete_six
#print axioms complete_block
end Bounds576.Host
