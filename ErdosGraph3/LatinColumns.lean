import ErdosGraph3.LatinRectangle
import ErdosGraph3.RainbowMultiplicity

/-!
# Lifting a rainbow rectangle to independent choices of vertices

No disjointness is needed for the prescribed column pools.
Once the first edge colour is specified, the vertex determines
its column. This also prevents overcounting unordered middle sets.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {x y : V}
    {L : I → I → I} {i j : I} {f : J → I}

theorem copy_iff {A : Type*} [Fintype A] {C : V → V → A} {Z : Finset V} :
    Z ∈ copiesAt C x y ↔ x ≠ y ∧ #Z*2 = Fintype.card A ∧
      (∀ z ∈ Z, x ≠ z ∧ y ≠ z) ∧
      Function.Bijective (fun p : Z × Bool => leg C x y p.1 p.2) := by
  unfold copiesAt
  rw [mem_filter,and_iff_right (mem_univ Z)]

def slice (c : V → V → I) (x y : V) (row : I → I) (f : J → I) : Finset (Finset V) :=
  (copiesAt c x y).filter (fun Z => ∀ z ∈ Z, ∃ k, c x z = row (f k))

theorem lift_count (rect : Rectangle L i j f) (A : J → Finset V)
    (ok : ∀ k, ∀ z ∈ A k, x ≠ z ∧ y ≠ z ∧ c x z = L i (f k) ∧ c y z = L j (f k)) :
    (∏ k, #(A k)) ≤ #(slice c x y (L i) f) := by
  let T := (k : J) → ↥(A k)
  let v (g : T) (k : J) := (g k : V)
  let S := fun g : T => univ.image (v g)
  have e (g : T) (k : J) (b : Bool) :
      leg c x y (v g k) b = paint L i j f (k,b) := by
    obtain ⟨_,_,l,r⟩ := ok k (g k) (g k).property
    cases b
    · exact r
    · exact l
  have sep (g h : T) (k l : J) (eq : v g k = v h l) : k = l := by
    have pr : (k,true) = (l,true) := rect (by rw [← e g,← e h,eq])
    exact congrArg Prod.fst pr
  have inj : Function.Injective S := by
    intro g h eq
    funext k
    have a : v g k ∈ S h := eq ▸ mem_image_of_mem (v g) (mem_univ k)
    obtain ⟨l,_,b⟩ := mem_image.mp a
    have kl := sep h g l k b
    subst l
    exact Subtype.ext b.symm
  have maps (g : T) : S g ∈ copiesAt c x y := by
    have cnt : #(S g)*2 = Fintype.card I := by
      have a : Function.Injective (v g) := fun k l => sep g g k l
      unfold S
      rw [card_image_of_injective _ a,card_univ]
      decide
    refine copy_iff.mpr ⟨?_,cnt,?_,?_⟩
    · intro xy
      have eq : ((0:J),true) = (0,false) := rect (by
        rw [← e g,← e g]; simp [leg,xy])
      contradiction
    · intro z hz
      obtain ⟨k,_,rfl⟩ := mem_image.mp hz
      exact ⟨(ok k _ (g k).property).1,(ok k _ (g k).property).2.1⟩
    · apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_,by simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,cnt]⟩
      rintro ⟨⟨z,hz⟩,b⟩ ⟨⟨w,hw⟩,d⟩ h
      obtain ⟨k,_,rfl⟩ := mem_image.mp hz
      obtain ⟨l,_,rfl⟩ := mem_image.mp hw
      change leg c x y (v g k) b = leg c x y (v g l) d at h
      rw [e,e] at h
      have u : (k,b) = (l,d) := rect h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      rfl
  have b := card_le_card_of_injOn (s := univ) (t := slice c x y (L i) f)
    S (fun g _ => mem_filter.mpr ⟨maps g,by
      intro z hz
      obtain ⟨k,_,rfl⟩ := mem_image.mp hz
      exact ⟨k,(ok k _ (g k).property).2.2.1⟩⟩) inj.injOn
  simpa only [T,card_univ,Fintype.card_pi,Fintype.card_coe] using b

theorem add_slices (c : V → V → I) (x y : V) (h : Square L)
    {g : J → I} (sep : ∀ r s, f r ≠ g s) :
    #(slice c x y (L i) f) + #(slice c x y (L i) g) ≤ #(copiesAt c x y) := by
  have dis : Disjoint (slice c x y (L i) f) (slice c x y (L i) g) := by
    rw [disjoint_left]
    intro Z hz hw
    obtain ⟨a,b⟩ := mem_filter.mp hz
    have sz := (copy_iff.mp a).2.1
    rw [Fintype.card_fin] at sz
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #Z by omega)
    obtain ⟨r,er⟩ := b z hz
    obtain ⟨s,es⟩ := (mem_filter.mp hw).2 z hz
    exact sep r s (h.1 i (er.symm.trans es))
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

#print axioms lift_count
end Bounds811.Latin
