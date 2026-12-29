import ErdosGraph3.FourLayerDegree

/-!
# Exact size after deleting the loops

In each admissible layer there is one potential neighbor
for each horizontal coordinate. Exactly the points with
vertical coordinate zero give loops.
-/

noncomputable section
namespace Bounds766.Layers
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {F : Type*} [Field F] {L : Layout F}
  {a b c u v w : Pt F}

def fill (L : Layout F) (a : Pt F) (s : Fin 4 × F) : Pt F :=
  (s.1, s.2, (a.2.1-s.2)^2 / (L.t a.1+L.t s.1) - a.2.2)

lemma fill_inj (L : Layout F) (a : Pt F) : Function.Injective (fill L a) := by
  intro s t h
  exact congrArg (fun u : Pt F => (u.1,u.2.1)) h

lemma hit (L : Layout F) (a : Pt F) (s : Fin 4 × F) (v : allow a.1 s.1) :
    Link L a (fill L a s) := by
  refine ⟨v,?_⟩
  simp only [fill,add_sub_cancel,div_mul_cancel₀ _ (L.den v)]

lemma loop (L : Layout F) (a : Pt F) : Link L a a ↔ a.2.2 = 0 := by
  constructor
  · intro h
    have t := h.law
    rw [← two_mul,sub_self,zero_pow (by decide : 2 ≠ 0)] at t
    exact (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (L.den h.good))).resolve_left L.two
  intro h
  exact ⟨Or.inl rfl,by simp [h]⟩

variable [Fintype F]

def pool (L : Layout F) (a : Pt F) :=
  ((layers a.1) ×ˢ (univ : Finset F)).image (fill L a)

lemma in_pool : b ∈ pool L a ↔ Link L a b := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact hit L a s (mem_filter.mp (mem_product.mp hs).1).2
  intro h
  have p : allow a.1 (b.1,b.2.1).1 := h.good
  exact mem_image.mpr ⟨(b.1,b.2.1),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h.good⟩,mem_univ _⟩,identify (hit L a _ p) h rfl rfl⟩

lemma valence (L : Layout F) (a : Pt F) :
    D (graph L) a + (if a.2.2 = 0 then 1 else 0) = 3 * Fintype.card F := by
  have rm : ns (graph L) a = (pool L a).erase a := by
    ext b
    rw [mem_ns,mem_erase,in_pool]
    exact and_congr ne_comm Iff.rfl
  have k : #(pool L a) = 3 * Fintype.card F := by
    rw [pool,card_image_of_injective _ (fill_inj L a),card_product,size_layers,card_univ]
  rw [D,rm,← k,← loop L,← in_pool]
  by_cases h : a ∈ pool L a
  · rw [if_pos h,card_erase_add_one h]
  rw [if_neg h,erase_eq_of_notMem h,add_zero]

lemma points (F : Type*) [Fintype F] : Fintype.card (Pt F) = 4*(Fintype.card F)^2 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,sq]

theorem edges_exact (L : Layout F) :
    (graph L).edgeSet.ncard + 2*Fintype.card F = 6*(Fintype.card F)^3 := by
  have h : (∑ a : Pt F, (D (graph L) a + (if a.2.2 = 0 then 1 else 0))) =
      ∑ _ : Pt F, 3 * Fintype.card F := sum_congr rfl (fun a _ => valence L a)
  have s : ∑ a : Pt F, (if a.2.2 = 0 then 1 else 0 : ℕ) = 4*Fintype.card F := by
    simp only [Pt,Fintype.sum_prod_type]
    simp
  rw [sum_add_distrib,total_degree,s,sum_const,card_univ,points,smul_eq_mul] at h
  linarith only [h]

#print axioms valence
#print axioms edges_exact
end Bounds766.Layers
