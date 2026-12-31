import ErdosGraph3.ConfigPartiteColours

/-!
# The ordered partite cover

Replace every edge by all its assignments to labelled copies
of the host. Distinct assignments give distinct transversals.
The construction keeps at least r! edges per original edge.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

def tagged (z : Fin r → V) := univ.image (fun i => (i,z i))

theorem tagged_inj : Function.Injective (tagged (r := r) (V := V)) := by
  intro z b e
  funext i
  have m : (i,z i) ∈ tagged b := e ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,s⟩ := mem_image.mp m
  obtain ⟨rfl,j⟩ := Prod.mk.inj s
  exact j.symm

lemma untag (z : Fin r → V) : (tagged z).image Prod.snd = univ.image z := by
  rw [tagged,image_image]
  rfl

variable [Fintype V]

def orders (H : Finset (Finset V)) (r : ℕ) :=
  univ.filter (fun z : Fin r → V => univ.image z ∈ H)

def copied (H : Finset (Finset V)) (r : ℕ) := (orders H r).image tagged

lemma order_count (h : #e = r) :
    r.factorial ≤ #(univ.filter (fun z : Fin r → V => univ.image z = e)) := by
  let g (a : Fin r ≃ ↥e) (i : Fin r) := (a i : V)
  have inj : Function.Injective g := by
    intro a b w
    exact Equiv.ext fun i => Subtype.ext (congrFun w i)
  have s : (univ.image g) ⊆ univ.filter (fun z => univ.image z = e) := by
    intro z k
    obtain ⟨a,_,rfl⟩ := mem_image.mp k
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext x
    constructor
    · rintro i
      obtain ⟨j,_,rfl⟩ := mem_image.mp i
      exact (a j).property
    · intro m
      obtain ⟨j,t⟩ := a.surjective ⟨x,m⟩
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val t⟩
  have j := card_le_card s
  rw [card_image_of_injective _ inj,card_univ,
    Fintype.card_equiv (Fintype.equivFinOfCardEq (show Fintype.card ↥e = r by simpa using h)).symm,
    Fintype.card_fin] at j
  exact j

theorem copied_card (h : Uniform H r) : #H * r.factorial ≤ #(copied H r) := by
  have b := sum_le_sum (s := H) (fun e m => order_count (h m))
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at b
  rwa [copied,card_image_of_injective _ tagged_inj]

#print axioms tagged_inj
#print axioms untag
#print axioms order_count
#print axioms copied_card
end Bounds1157.Partite
