import ErdosGraph3.GapBiasedColour
import ErdosGraph3.GapLocalRed
import ErdosGraph3.GapRamseySubset

/-!
# A finite criterion for off-diagonal Ramsey numbers

Apply the weighted counting lemma to red s-cliques
and blue k-cliques. Both degree terms retain the exact
numbers of complete subgraphs through one edge.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

lemma difference {P Q : Finset V} {u : V} (a : u ∈ P) (b : u ∉ Q) :
    u ∈ P \ Q := mem_sdiff.mpr ⟨a,b⟩

theorem graph [Fintype V] (T : Finset (Finset V))
    (g : T ∈ valid (cliques univ (m+1)) (cliques univ (n+1)) (univ.powersetCard 2)) :
    Avoid (red T) univ m n := by
  obtain ⟨_,r,b⟩ := mem_valid.mp g
  rw [Avoid,limited_iff,limited_iff]
  constructor
  · intro Q q
    apply r (Q.powersetCard 2) (mem_image.mpr
      ⟨Q,mem_powersetCard.mpr ⟨subset_univ _,q.card_eq⟩,rfl⟩)
    intro E i
    obtain ⟨x,a,y,j,c,rfl⟩ := pair_rep i
    exact (q.isClique a j c).2
  intro Q q
  apply b (Q.powersetCard 2) (mem_image.mpr
    ⟨Q,mem_powersetCard.mpr ⟨subset_univ _,q.card_eq⟩,rfl⟩)
  intro E i
  refine difference (mem_powersetCard.mpr
    ⟨subset_univ _,(mem_powersetCard.mp i).2⟩) ?_
  obtain ⟨x,a,y,j,c,rfl⟩ := pair_rep i
  exact fun t => (q.isClique a j c).2 ⟨c,t⟩

theorem off_diagonal {N : ℕ} (p : 2 ≤ s) (q : 2 ≤ k) (a : 0 ≤ w)
    (u : 4*((N-2).choose (s-2):ℝ) ≤ (w+1/2)^(s.choose 2-1))
    (v : 4*((N-2).choose (k-2):ℝ)*w^(k.choose 2) ≤ (w+1/2)^(k.choose 2-1)) :
    N < R s k := by
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.choose_pos p).ne'
  obtain ⟨c,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.choose_pos q).ne'
  rw [e,Nat.succ_sub_one] at u
  rw [h,Nat.succ_sub_one] at v
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let P : Finset (Fin N) := univ
  have j := system_of_cliques P e
  have l := system_of_cliques P h
  have z : #P = N := by simp [P]
  rw [z] at j l
  obtain ⟨T,i⟩ := colourable j l a u v (P.powersetCard 2)
  simpa only [card_univ,Fintype.card_fin] using (graph T i).small
#print axioms graph
#print axioms off_diagonal
end RamseyGaps.Biased
