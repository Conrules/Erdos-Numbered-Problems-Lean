import ErdosGraph3.BridgeSplit
import ErdosGraph3.SizeCap

/-!
# Gluing two partial blue copies

All cross-edges go to the complement, whether or not they are needed by
the target. The thinner part T may even be empty.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}

lemma glue (u : U ⊆ S) (b : B ⊆ S)
    (cross : ∀ v ∈ B, ∀ i ∈ U, ¬clash G v i)
    (s : Fits H G T U) (l : Fits H G (A \ T) B) : Fits H G A S := by
  obtain ⟨f,fi,fm,fb⟩ := s
  obtain ⟨g,gi,gm,gb⟩ := l
  let h (x : W) := if x ∈ T then f x else g x
  have diff (x : W) (hx : x ∈ A \ T) (y : W) (hy : y ∈ T) : g x ≠ f y :=
    fun e => cross _ (gm x hx) _ (fm y hy) (.inl e)
  have ok (x : W) (hx : x ∈ A \ T) (y : W) (hy : y ∈ T) : ¬G.Adj (g x) (f y) :=
    fun e => cross _ (gm x hx) _ (fm y hy) (.inr e)
  refine ⟨h,?_,?_,?_⟩
  · intro x hx y hy eq
    unfold h at eq
    split_ifs at eq with px py py
    · exact fi px py eq
    · exact (diff y (mem_sdiff.mpr ⟨hy,py⟩) x px eq.symm).elim
    · exact (diff x (mem_sdiff.mpr ⟨hx,px⟩) y py eq).elim
    · exact gi (mem_sdiff.mpr ⟨hx,px⟩) (mem_sdiff.mpr ⟨hy,py⟩) eq
  · intro x hx
    unfold h
    split
    · exact u (fm x ‹_›)
    · exact b (gm x (mem_sdiff.mpr ⟨hx,‹_›⟩))
  · intro x hx y hy e
    unfold h
    split_ifs with px py py
    · exact fb x px y py e
    · exact fun a => ok y (mem_sdiff.mpr ⟨hy,py⟩) x px a.symm
    · exact ok x (mem_sdiff.mpr ⟨hx,px⟩) y py
    · exact gb x (mem_sdiff.mpr ⟨hx,px⟩) y (mem_sdiff.mpr ⟨hy,py⟩) e

lemma glue_independent (u : U ⊆ S) (b : B ⊆ S)
    (cross : ∀ v ∈ B, ∀ i ∈ U, ¬clash G v i)
    (ind : Bounds112.Independent G.Adj U) (size : #T ≤ #U)
    (l : Fits H G (A \ T) B) : Fits H G A S := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · have e : T = ∅ := card_eq_zero.mp (by simpa using size)
    rw [e,sdiff_empty] at l
    exact l.mono b
  exact glue u b cross (fits_independent H ne Subset.rfl ind size) l

#print axioms glue
#print axioms glue_independent
end Bounds567.Packing
