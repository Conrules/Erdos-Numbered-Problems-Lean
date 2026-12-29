import ErdosGraph3.CubeWeightsDescent

/-!
# Exposing a prescribed coordinate

The list of weights can be refined to put a requested
coordinate first. We keep a power of two available elsewhere,
so that a subsequent perturbation will have no odd common
divisor. Either the half-sum or the half-difference can be
moved to the front after a pair substitution.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

def Expose (w : List ℕ) (a : ℕ) :=
  ∃ v, Refines w (a::v) ∧ ∃ j : ℕ, 2^j ∈ v

theorem Expose.before (p : Expose v a) (e : Refines w v) : Expose w a := by
  obtain ⟨z,u,h⟩ := p
  exact ⟨z,e.trans u,h⟩

theorem Expose.append (p : Expose w a) (z : List ℕ) : Expose (w++z) a := by
  obtain ⟨v,s,j,e⟩ := p
  exact ⟨v++z,s.append z,j,List.mem_append_left z e⟩

theorem Expose.prepend (p : Expose w a) (z : List ℕ) : Expose (z++w) a :=
  (p.append z).before (permute List.perm_append_comm)

theorem Expose.keep (p : Expose w a) (c : ℕ) : Expose (c::w) a := p.prepend [c]

theorem Expose.average (p : Expose w b) (m : 2*a = c+b) (l : a < c) :
    Expose (c::w) a := by
  obtain ⟨v,s,j,e⟩ := p
  let d := c-a
  have t : c = b+d+d := by unfold d; omega
  have u : b+d = a := by unfold d; omega
  have f := (s.cons c).trans ((pair t (show 0 < d by omega)).append v)
  rw [u] at f
  exact ⟨a::d::d::v,f,j,by simp [e]⟩

theorem Expose.difference (p : Expose w b) (m : c = b+a+a) (l : 0 < a) :
    Expose (c::w) a := by
  obtain ⟨v,s,j,e⟩ := p
  have f := (s.cons c).trans ((pair m l).append v)
  have g : Refines ((b+a)::(b+a)::a::a::v) (a::(b+a)::(b+a)::a::v) :=
    ((swap a (b+a) (a::v)).cons (b+a)).trans (swap a (b+a) ((b+a)::a::v))
  exact ⟨_,f.trans g,j,by simp [e]⟩

theorem exposed (a k : ℕ) (w : List ℕ) : Expose (a::2^k::w) a :=
  ⟨_,.refl _,k,List.mem_cons_self⟩

end Weights

#print axioms Weights.Expose.before
#print axioms Weights.Expose.prepend
#print axioms Weights.Expose.average
#print axioms Weights.Expose.difference
end Bounds86
