import ErdosGraph3.FanoRoots
import ErdosGraph3.MinusEdgePattern

/-!
# Counting edges on the seven layers

At order 7p², each point has 4p potential neighbors.
Only four layers allow loops and each of these contains
p points with a loop. Thus the simple graph has 14p³-2p edges.
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph Bounds766.Squares Bounds766.Missing
open scoped Classical

variable {F : Type*} [Field F] {L : Layout F}
  {a b c u v w : Pt F}

def fill (L : Layout F) (a : Pt F) (s : Fin 7 × F) : Pt F :=
  (s.1, s.2, (a.2.1-s.2)^2 / (L.t a.1+L.t s.1) - a.2.2)

lemma fill_inj (L : Layout F) (a : Pt F) : Function.Injective (fill L a) := by
  intro s t h
  exact congrArg (fun u : Pt F => (u.1,u.2.1)) h

lemma hit (L : Layout F) (a : Pt F) (s : Fin 7 × F) (v : allow a.1 s.1) :
    Link L a (fill L a s) := by
  refine ⟨v,?_⟩
  simp only [fill,add_sub_cancel,div_mul_cancel₀ _ (L.den v)]

lemma loop (L : Layout F) (a : Pt F) : Link L a a ↔ allow a.1 a.1 ∧ a.2.2 = 0 := by
  constructor
  · intro h
    have t := h.law
    rw [← two_mul,sub_self,zero_pow (by decide : 2 ≠ 0)] at t
    exact ⟨h.good,(mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (L.den h.good))).resolve_left L.two⟩
  intro h
  exact ⟨h.1,by simp [h.2]⟩

variable [Fintype F]

def pool (L : Layout F) (a : Pt F) :=
  ((layers a.1) ×ˢ (univ : Finset F)).image (fill L a)

lemma in_pool : b ∈ pool L a ↔ Link L a b := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact hit L a s (mem_product.mp hs).1
  intro h
  have p : allow a.1 (b.1,b.2.1).1 := h.good
  exact mem_image.mpr ⟨(b.1,b.2.1),mem_product.mpr
    ⟨h.good,mem_univ _⟩,identify (hit L a _ p) h rfl rfl⟩

lemma pool_size (L : Layout F) (a : Pt F) : #(pool L a) = 4 * Fintype.card F := by
  rw [pool,card_image_of_injective _ (fill_inj L a),card_product,layer_count,card_univ]

lemma valence (L : Layout F) (a : Pt F) :
    D (graph L) a + (if allow a.1 a.1 ∧ a.2.2 = 0 then 1 else 0) = 4 * Fintype.card F := by
  have rm : ns (graph L) a = (pool L a).erase a := by
    ext b
    rw [mem_ns,mem_erase,in_pool]
    exact and_congr ne_comm Iff.rfl
  have k := pool_size L a
  rw [D,rm,← k]
  have e : a ∈ pool L a ↔ allow a.1 a.1 ∧ a.2.2 = 0 := in_pool.trans (loop L a)
  by_cases h : a ∈ pool L a
  · rw [if_pos (e.mp h),card_erase_add_one h]
  rw [if_neg (mt e.mpr h),erase_eq_of_notMem h,add_zero]

lemma points (F : Type*) [Fintype F] : Fintype.card (Pt F) = 7*(Fintype.card F)^2 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,sq]

lemma loops (F : Type*) [Field F] [Fintype F] :
    ∑ a : Pt F, (if allow a.1 a.1 ∧ a.2.2 = 0 then 1 else 0 : ℕ) = 4*Fintype.card F := by
  have h (i : Fin 7) :
      ∑ _ : F, ∑ y : F, (if allow i i ∧ y = 0 then 1 else 0 : ℕ) =
        (if allow i i then 1 else 0) * Fintype.card F := by
    by_cases r : allow i i <;> simp [r]
  simp only [Pt,Fintype.sum_prod_type,h,← sum_mul]
  simp [diag_count]

theorem edges_exact (L : Layout F) :
    (graph L).edgeSet.ncard + 2*Fintype.card F = 14*(Fintype.card F)^3 := by
  have h : (∑ a : Pt F, (D (graph L) a + (if allow a.1 a.1 ∧ a.2.2 = 0 then 1 else 0))) =
      ∑ _ : Pt F, 4 * Fintype.card F := sum_congr rfl (fun a _ => valence L a)
  rw [sum_add_distrib,total_degree,loops,sum_const,card_univ,points,smul_eq_mul] at h
  linarith only [h]

#print axioms pool_size
#print axioms valence
#print axioms edges_exact
end Bounds766.Fano
