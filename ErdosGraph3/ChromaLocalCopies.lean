import ErdosGraph3.ChromaLocalPatterns
import ErdosGraph3.ChromaRamseyLog

/-!
# The pairs required by any copy

An injective homomorphism forces a distinct host pair for
every edge of the target. The conclusion allows isolated
vertices and leaves the remaining pairs unrestricted.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma injective : Function.Injective (Sym2.toFinset (α := V)) := by
  intro u v e
  exact Sym2.ext fun i => by rw [← Sym2.mem_toFinset,e,Sym2.mem_toFinset]

variable [Fintype V]

lemma trace (w : G ⊑ H) (T : Finset (Finset W))
    (c : ∀ x y, H.Adj x y → {x,y} ∈ T) :
    ∃ Q : Finset W, #Q = Fintype.card V ∧ #G.edgeFinset ≤ #(T ∩ Q.powersetCard 2) := by
  obtain ⟨f⟩ := w
  let g (z : Sym2 V) := z.toFinset.image f.toHom
  have i : Function.Injective g := (image_injective f.injective).comp injective
  refine ⟨univ.image f.toHom,by rw [card_image_of_injective _ f.injective,card_univ],?_⟩
  rw [← card_image_of_injective G.edgeFinset i]
  apply card_le_card
  intro e h
  obtain ⟨z,j,rfl⟩ := mem_image.mp h
  induction z using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset,mem_edgeSet] at j
    have t := f.toHom.map_rel' j
    simp only [g,Sym2.toFinset_mk_eq,image_insert,image_singleton]
    exact mem_inter.mpr ⟨c _ _ t,mem_powersetCard.mpr
      ⟨insert_subset (mem_image_of_mem _ (mem_univ x))
        (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ y))),card_pair t.ne⟩⟩

lemma fails (e : Fintype.card V = n) (u : n.choose 2 ≤ #G.edgeFinset + d)
    (T : Finset (Finset W)) (c : ∀ x y, H.Adj x y → {x,y} ∈ T)
    (v : ∀ Q : Finset W, #Q = n → d < #(Q.powersetCard 2 \ T)) : G.Free H := by
  intro w
  obtain ⟨Q,q,i⟩ := trace w T c
  have r := v Q (q.trans e)
  have s := card_sdiff_add_card_inter (Q.powersetCard 2) T
  rw [inter_comm,card_powersetCard,q,e] at s
  omega

variable [Fintype W]

theorem avoids (e : Fintype.card V = n) (u : n.choose 2 ≤ #G.edgeFinset + d)
    {T : Finset (Finset W)}
    (g : T ∈ Pattern.good (bad d) (Local.cliques univ n) (univ.powersetCard 2)) :
    Fintype.card W < diagonalGraphRamsey G := by
  have a (Q : Finset W) (q : #Q = n) :
      d < #(T ∩ Q.powersetCard 2) ∧ d < #(Q.powersetCard 2 \ T) := by
    have hh := both (T := T) (d := d) (B := Q.powersetCard 2) (by
      refine (Pattern.mem_good.mp g).2 _ (mem_image.mpr
        ⟨Q,mem_powersetCard.mpr ⟨subset_univ _,q⟩,rfl⟩) ?_
      intro E i
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp i).2⟩)
    have o : (fun u v : Finset W => Classical.propDecidable (u = v)) =
        (@Finset.decidableEq W (fun u v => Classical.propDecidable (u = v))) := Subsingleton.elim _ _
    rwa [o] at hh
  refine avoid_lower (Local.red T)
    (fails e u T (fun _ _ i => i.2) fun Q q => (a Q q).2) ?_
  apply fails e u (univ \ T)
  · exact fun _ _ i => mem_sdiff.mpr ⟨mem_univ _,fun j => i.2 ⟨i.1,j⟩⟩
  intro Q q
  have h : Q.powersetCard 2 \ (univ \ T) = T ∩ Q.powersetCard 2 := by
    ext y
    simp [and_comm]
  rw [h]
  exact (a Q q).1

#print axioms trace
#print axioms fails
#print axioms avoids
end Bounds87.Dense
