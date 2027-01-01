import ErdosGraph3.RamseyOptimalParity

/-!
# Coupling cuts of size at most two

Long parameters can be changed by even amounts. In addition,
keep the difference between the two sides when it is small.
Then each allowed cut still gives the same lookup data.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

variable {M : Masks}

variable {w₀ : Tag} {D : ℕ}

structure Similar (s s' : Tag) : Prop where
  len : Agree 6 s.l s'.l
  lo : Agree 8 s.p s'.p
  hi : Agree 8 s.q s'.q
  field : s.b = s'.b
  valid : s.ok
  valid' : s'.ok
  dist : s.q-s.p = s'.q-s'.p ∨ (6 ≤ s.q-s.p ∧ 6 ≤ s'.q-s'.p)
  residue : s.total%4 = s'.total%4
  large : s.total = s'.total ∨ (10 ≤ s.total ∧ 10 ≤ s'.total)

lemma Agree.capacity (v : Agree 6 a b) : cap a = cap b := by
  unfold Agree at v
  unfold cap
  split_ifs <;> omega

lemma Similar.sides (e : Similar s s') (a : j+k ≤ 2) :
    (s.p-j ≤ s.q-k ↔ s'.p-j ≤ s'.q-k) ∧
    (s.p-j = s.q-k ↔ s'.p-j = s'.q-k) := by
  have ⟨p,q,_⟩ := e.valid
  have ⟨p',q',_⟩ := e.valid'
  have := e.dist
  omega

lemma Similar.same (e : Similar s s') : Same s s' :=
  ⟨e.len.down (by decide),e.lo.down (by decide),e.hi.down (by decide),
    (e.sides (j := 0) (k := 0) (by decide)).2,e.field⟩

lemma Similar.legal (e : Similar s s') (a : i+j+k ≤ 2) :
    Legal s' i j k z → Legal s i j k z := by
  have l := e.len
  have p := e.lo
  unfold Agree at l p
  rintro ⟨x,y,w,u⟩
  refine ⟨by omega,by omega,(e.sides (by omega : j+k ≤ 2)).1.mpr w,?_⟩
  rwa [e.field]

lemma Similar.prune (e : Similar s s') (a : i+j+k ≤ 2) (z : Bool) :
    Same (s.prune i j k z) (s'.prune i j k z) := by
  have q := e.hi.minus (by omega : 6+k ≤ 8)
  refine ⟨e.len.minus (by omega : 4+i ≤ 6),e.lo.minus (by omega : 6+j ≤ 8),
    q,(e.sides (by omega : j+k ≤ 2)).2,?_⟩
  simp only [Tag.prune,e.field,q.capacity]

lemma Similar.find (e : Similar s s') (a : h ≤ 2) {P : Tag → Bool}
    (v : ∀ {u v : Tag}, Same u v → P u = P v) :
    Find s' h P → Find s h P := by
  rw [found,found]
  rintro ⟨i,j,k,b,l,p,q⟩
  have o : i+j+k ≤ 2 := by omega
  exact ⟨i,j,k,b,l,e.legal o p,(v (e.prune o b)).trans q⟩

#print axioms Similar.find
end Bounds562.Step.Optimal
