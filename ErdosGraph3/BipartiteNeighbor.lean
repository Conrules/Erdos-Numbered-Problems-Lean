import ErdosGraph3.BipartiteSlopes

/-!
# A symmetric generalized Hadamard table of type GH(q,q−1)

Let e be an isomorphism from the additive group of a field F
to the nonzero elements of a field K of order q. Use q blocks,
labelled by F and one extra symbol ∞, with nonzero coordinates
x,y from K. A finite block is xy e(ab). The block ∞,b has
entry x e(b) and the block ∞,∞ is zero. The table is symmetric.
For a nonzero difference of two finite row labels, exactly one
slope vanishes because multiplication by that difference permutes F.
-/

noncomputable section
namespace Bounds558.Neighbor
open Finset
open scoped Classical
open Multiplicative

variable {K F I : Type} [Field K] [Field F]

variable (e : Multiplicative F ≃* Kˣ)

def array : Option F × Kˣ → Option F × Kˣ → K
  | (none,_),(none,_) => 0
  | (none,x),(some b,_) => (x:K)*value e b
  | (some a,_),(none,y) => (y:K)*value e a
  | (some a,x),(some b,y) => (x:K)*value e (a*b)*y

theorem symmetric (u v : Option F × Kˣ) : array e u v = array e v u := by
  rcases u with ⟨_|a,x⟩ <;> rcases v with ⟨_|b,y⟩ <;> try rfl
  simp only [array,mul_comm a b]
  ring

variable [Fintype F] [Fintype K] [DecidableEq K]
  (card : Fintype.card (Option F) = Fintype.card K)
include card

theorem finite_rows (a b : F) (x z : Kˣ)
    (ne : (some a,x) ≠ (some b,z)) (w : K) :
    #(univ.filter fun u => array e (some a,x) u - array e (some b,z) u = w)
      ≤ Fintype.card Kˣ := by
  let d : Option F → K
    | none => value e a - value e b
    | some j => (x:K)*value e (a*j) - (z:K)*value e (b*j)
  apply homogeneous card w d
  · rintro (_|j) y <;> simp only [array,d] <;> ring
  by_cases h : a = b
  · subst b
    have u : (x:K) ≠ z := fun f => ne (Prod.ext rfl (Units.ext f))
    refine ⟨none,?_⟩
    rintro (_|j)
    · simp [d]
    simp [d,← sub_mul,sub_ne_zero.mpr u,nonzero]
  obtain ⟨i,r⟩ := ratio e h x z
  refine ⟨some i,?_⟩
  rintro (_|j)
  · simp [d,sub_ne_zero.mpr ((inject e).ne h)]
  simp only [d,r,Option.some.injEq]

omit card in
theorem infinite_rows (x z : Kˣ) (ne : x ≠ z) (w : K) :
    #(univ.filter fun u => array e (none,x) u - array e (none,z) u = w)
      ≤ Fintype.card Kˣ := by
  have v : (x:K) ≠ z := fun h => ne (Units.ext h)
  have u : Function.Injective (extend e) := by
    rintro (_|j) (_|k) h
    · rfl
    · exact False.elim (nonzero e k (Eq.symm h))
    · exact False.elim (nonzero e j h)
    exact congrArg some (inject e h)
  have r (p : Option F × Kˣ) : array e (none,x) p - array e (none,z) p =
      ((x:K)-z)*extend e p.1 := by
    rcases p with ⟨_|j,y⟩ <;> simp [array,extend,sub_mul]
  rw [← card_univ]
  apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
  intro i hi j hj t
  have f := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  rw [r,r] at f
  exact Prod.ext (u (mul_left_cancel₀ (sub_ne_zero.mpr v) f)) t

theorem between (a : F) (x z : Kˣ) (w : K) :
    #(univ.filter fun u => array e (none,x) u - array e (some a,z) u = w)
      ≤ Fintype.card Kˣ := by
  let d : Option F → K
    | none => -value e a
    | some j => -((z:K)*value e (a*j))
  apply affine card w (fun j => (x:K)*extend e j) d
  · rintro (_|j) y <;> simp only [array,extend,d] <;> ring
  · intro v
    obtain ⟨j,h⟩ := onto e (v/(x:K))
    exact ⟨j,by simp only [h,mul_div_cancel₀ _ x.ne_zero]⟩
  · rintro (_|j) <;> simp [d,nonzero]

theorem table : Table (array e) (Fintype.card Kˣ) := by
  refine ⟨symmetric e,?_⟩
  rintro ⟨_|a,x⟩ ⟨_|b,z⟩ ne w
  · exact infinite_rows e x z (fun t => ne (Prod.ext rfl t)) w
  · exact between e card b x z w
  · have h := between e card a z x (-w)
    convert h using 3
    constructor <;> intro u <;> linear_combination -u
  · exact finite_rows e card a b x z ne w

#print axioms table
end Bounds558.Neighbor
