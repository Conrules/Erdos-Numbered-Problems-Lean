import ErdosGraph3.RamseyOrbitAlign

/-!
# One-sided or size-ordered lists of trees

When only singleton splits may be reversed, restrict the right
child to have size at least two except at a two-leaf root.
When all splits can be reversed, keep a smaller child on the
left. In both cases every tree has a representative.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

def width (a : Bool) (n : ℕ) := if a then n/2+1 else max 1 n

lemma narrow (a : Bool) (n : ℕ) : width a n ≤ n+1 := by
  unfold width
  split <;> omega

def trees (a : Bool) : ℕ → List Shape
  | 0 => [tip]
  | n+1 => (List.range (width a n)).attach.flatMap fun i =>
      (trees a i.val).flatMap fun p =>
        (trees a (n-i.val)).map fun q => join p q
termination_by n => n
decreasing_by
  · omega
  exact (List.mem_range.mp i.property).trans_le (narrow _ _)

lemma make_tree (l : p ∈ trees a i) (r : q ∈ trees a j)
    (h : i+j = n) (w : i < width a n) : join p q ∈ trees a (n+1) := by
  rw [trees]
  let u : {u // u ∈ List.range (width a n)} := ⟨i,List.mem_range.mpr w⟩
  have g : n-u.val = j := by dsimp [u]; omega
  exact List.mem_flatMap.mpr ⟨u,List.mem_attach _ _,List.mem_flatMap.mpr
    ⟨_,l,List.mem_map.mpr ⟨q,by rwa [g],rfl⟩⟩⟩

theorem represent (a : Bool) (h : mass t = n+1) :
    ∃ u ∈ trees a n, Align a u t := by
  induction t generalizing n with
  | tip =>
    have : n = 0 := by rw [mass] at h; omega
    exact ⟨tip,by simp [trees,this],.leaf⟩
  | join p q i j =>
    rw [mass] at h
    have := positive p
    have := positive q
    obtain ⟨x,l,c⟩ := i (show mass p = mass p-1+1 by omega)
    obtain ⟨y,r,d⟩ := j (show mass q = mass q-1+1 by omega)
    cases n with
    | zero => omega
    | succ n =>
      by_cases w : mass p-1 < width a n
      · exact ⟨_,make_tree l r (by omega) w,.same c d⟩
      have g : mass q-1 < width a n := by
        unfold width at *
        split_ifs at * <;> omega
      refine ⟨_,make_tree r l (by omega) g,.flip ?_ d c⟩
      by_cases e : a = true
      · exact .inl e
      rw [width,if_neg e] at w
      exact .inr (.inl (d.sizes.1.trans (by omega)))

#print axioms represent
end Bounds562.Step.Orbit
