import ErdosGraph3.ShadowAngleExtend

/-!
# Angles and Berge triangles

An angle is an ordered pair of distinct intersecting
hyperedges. A triangle uses three pairwise intersecting
edges with no common vertex. We process sets of angles
closed under reversal and rotation around any triangle.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def Meet (e f : Finset V) := ∃ x ∈ e, x ∈ f

lemma Meet.rev (p : Meet e f) : Meet f e := by
  obtain ⟨x,s,t⟩ := p
  exact ⟨x,t,s⟩

structure Tri (e f g : Finset V) : Prop where
  fst : Meet e f
  snd : Meet f g
  thd : Meet g e
  sep : ∀ ⦃x⦄, x ∈ e → x ∈ f → x ∈ g → False

lemma Tri.rot (t : Tri e f g) : Tri f g e :=
  ⟨t.snd,t.thd,t.fst,fun _ p q r => t.sep r p q⟩

lemma Tri.flip (t : Tri e f g) : Tri f e g :=
  ⟨t.fst.rev,t.thd.rev,t.snd.rev,fun _ p q r => t.sep q p r⟩

lemma Tri.ne (t : Tri e f g) : e ≠ f := by
  intro w
  obtain ⟨x,p,q⟩ := t.snd
  exact t.sep (w.symm ▸ p) p q

lemma Tri.distinct (t : Tri e f g) : e ≠ f ∧ f ≠ g ∧ g ≠ e :=
  ⟨t.ne,t.rot.ne,t.rot.rot.ne⟩

lemma Tri.witness (t : Tri e f g) (p : e ∈ S) (q : f ∈ S) :
    ∃ x y, x ∈ points S ∧ y ∈ points S ∧ x ∈ g ∧ y ∈ g ∧ x ≠ y := by
  obtain ⟨x,r,s⟩ := t.thd
  obtain ⟨y,i,j⟩ := t.snd
  exact ⟨x,y,Trim.in_union p s,Trim.in_union q i,r,j,fun w => t.sep s (w.symm ▸ i) r⟩

structure Valid (H : Finset (Finset V)) (A : Finset (Finset V × Finset V)) : Prop where
  legal : ∀ ⦃e f⦄, (e,f) ∈ A → e ∈ H ∧ f ∈ H ∧ e ≠ f ∧ Meet e f
  rev : ∀ ⦃e f⦄, (e,f) ∈ A → (f,e) ∈ A
  rot : ∀ ⦃e f g⦄, (e,f) ∈ A → g ∈ H → Tri e f g → (f,g) ∈ A

lemma Valid.fork (a : Valid H A) (p : (e,f) ∈ A) : ∃ i, Fork H i e f := by
  obtain ⟨m,n,d,i,j,r⟩ := a.legal p
  exact ⟨i,m,n,j,r,d⟩

def angles (H : Finset (Finset V)) :=
  (H ×ˢ H).filter (fun p => p.1 ≠ p.2 ∧ Meet p.1 p.2)

lemma mem_angles : (e,f) ∈ angles H ↔ e ∈ H ∧ f ∈ H ∧ e ≠ f ∧ Meet e f := by
  simp [angles,and_assoc]

lemma valid (H : Finset (Finset V)) : Valid H (angles H) where
  legal _ _ p := mem_angles.mp p
  rev _ _ p := by
    obtain ⟨m,n,d,q⟩ := mem_angles.mp p
    exact mem_angles.mpr ⟨n,m,d.symm,q.rev⟩
  rot _ _ _ p q t := mem_angles.mpr ⟨(mem_angles.mp p).2.1,q,t.rot.ne,t.snd⟩

#print axioms Tri.ne
#print axioms Tri.witness
#print axioms Valid.fork
#print axioms valid
end Bounds1178.Angles
