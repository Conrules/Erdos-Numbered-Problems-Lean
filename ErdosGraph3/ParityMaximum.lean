import ErdosGraph3.TriangleMinimum

/-!
# Finite lower bounds in Erdős problem 1104

The extremal function is the one in Formal Conjectures.
A witness on a positive number of vertices can be pulled back
along a retraction. This does not change its chromatic number.
https://www.erdosproblems.com/1104
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1104.lean
-/

namespace Bounds1104
open SimpleGraph Bounds1011 Bounds1013

noncomputable def triangleFreeMaxChromatic (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

variable {k m n : ℕ}

theorem lower (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (hc : G.chromaticNumber = k) : k ≤ triangleFreeMaxChromatic n := by
  apply le_csSup _ (show k ∈ {r : ℕ | ∃ H : SimpleGraph (Fin n),
    H.CliqueFree 3 ∧ H.chromaticNumber = r} from ⟨G,ht,hc⟩)
  refine ⟨n,?_⟩
  rintro j ⟨H,_,he⟩
  have h : H.Colorable n := ⟨⟨id,fun {x y} e => e.ne⟩⟩
  have hu := h.chromaticNumber_le
  rw [he] at hu
  exact_mod_cast hu

theorem extend (h : Realized k m) (hp : 0 < m) (hn : m ≤ n) :
    k+1 ≤ triangleFreeMaxChromatic n := by
  obtain ⟨V,ft,G,hv,ht,hc,d,hd⟩ := h
  let e := Fintype.equivFinOfCardEq hv
  let r (i : Fin n) : V := e.symm ⟨i.val % m, Nat.mod_lt _ hp⟩
  let s (x : V) : Fin n := (e x).castLE hn
  have hs (x : V) : r (s x) = x := by
    simp [s,r,Nat.mod_eq_of_lt (e x).isLt]
  let H := G.comap r
  have hcl : H.CliqueFree 3 := by
    intro u hu
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hu
    exact ht (r a) (r b) (r c) hab hac hbc
  have hm : G →g H := ⟨s,by
    intro i j hij
    change G.Adj (r (s i)) (r (s j))
    rwa [hs,hs]⟩
  have hg : H.Colorable (k+1) := ⟨⟨d ∘ r,fun {u v} h => hd (x := r u) (y := r v) h⟩⟩
  exact lower H hcl (le_antisymm hg.chromaticNumber_le
    (hc.chromatic.trans (chromaticNumber_mono_of_hom hm)))

#print axioms extend
end Bounds1104
