import ErdosGraph3.BoxPad
import ErdosGraph3.BoxOddWalk

/-!
# From an iterated expansion to the lower bound in Erdős 609

Use both endpoints of the initial side, and put a distinguished
zero word next to every boundary word. In each coordinate the
allowed differences give the edges of a (2n+1)-cycle.
-/

namespace Bounds609.Box
variable {n d k : ℕ}

abbrev Points (k : ℕ) := Option (Bool × Bits (k-1))

theorem points_card (hk : 0 < k) : Fintype.card (Points k) = 2^k+1 := by
  unfold Points
  rw [Fintype.card_option,Fintype.card_prod,bits_card,Fintype.card_bool,
    mul_comm,← pow_succ,Nat.sub_add_cancel hk]

theorem root {x : ℤ} (h : End n x) : Neighbours n x 0 := by
  rcases h with rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩

theorem Lift.code (h : Lift n 1 k) :
    ∃ L : Fin (2^k+1) → Fin k → ℤ, Code n k L := by
  obtain ⟨hk,F,hF⟩ := h
  let A : Points k → Fin k → ℤ
    | none => fun _ => 0
    | some (b,q) => F (start b) q
  have hc : Code n k A := by
    rintro (_|⟨b,q⟩) (_|⟨c,w⟩) hn
    · exact (hn rfl).elim
    · obtain ⟨i,hi⟩ := hF.ends _ (start_end c) w
      exact ⟨i,(root hi).symm⟩
    · obtain ⟨i,hi⟩ := hF.ends _ (start_end b) q
      exact ⟨i,root hi⟩
    · have hb := start_range b
      have hw := start_range c
      have hl : -1 ≤ start c - start b ∧ start c - start b ≤ 1 := by
        unfold Inside at *
        omega
      have he : start b ≠ start c ∨ q ≠ w := by
        by_contra! he
        exact hn (congrArg some (Prod.ext (start_inj he.1) he.2))
      obtain ⟨i,hi⟩ := hF.near _ _ _ _ hb hw hl.1 hl.2 he
      exact ⟨i,hi.wrap n⟩
  let e := Fintype.equivOfCardEq ((Fintype.card_fin _).trans (points_card hk).symm)
  exact ⟨A ∘ e,fun x y hn => hc _ _ (fun he => hn (e.injective he))⟩

theorem Lift.colours (h : Lift n 1 d) (hn : 0 < n) (hk : d ≤ k) :
    ∃ c : Sym2 (Fin (2^k+1)) → Fin k, ∀ (i : Fin k) x,
      ∀ w : (colourPart c i).Walk x x, Odd w.length → 2*n+1 ≤ w.length := by
  obtain ⟨_,hc⟩ := (h.pad hn hk).code
  exact hc.colouring (h.1.trans_le hk)

theorem Lift.lower (h : Lift n 1 d) (hn : 0 < n) (hk : d ≤ k) :
    2*n+1 ≤ f k := by
  obtain ⟨c,hc⟩ := h.colours hn hk
  have hg : guarantees k (f k) := Nat.sInf_mem (s := {m | guarantees k m})
    ⟨_,guarantees_short (h.1.trans_le hk)⟩
  obtain ⟨i,x,w,_,ho,hl⟩ := hg c
  exact (hc i x w ho).trans hl

#print axioms Lift.code
#print axioms Lift.colours
#print axioms Lift.lower
end Bounds609.Box
