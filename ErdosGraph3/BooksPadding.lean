import ErdosGraph3.BooksDensity

/-!
# Padding with isolated vertices
-/

noncomputable section
namespace Bounds600
open Finset SimpleGraph
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {m n r : ℕ}

theorem common_map (f : V ↪ W) (G : SimpleGraph V) (x y : V) :
    common (G.map f) (f x) (f y) = (common G x y).map f := by
  ext z
  rw [common_mem,mem_map]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨u,w,_,_,rfl⟩ := (map_adj f G _ _).mp a
    exact ⟨w,common_mem.mpr ⟨map_adj_apply.mp a,map_adj_apply.mp b⟩,rfl⟩
  · rintro ⟨w,h,rfl⟩
    exact ⟨map_adj_apply.mpr (common_mem.mp h).1,map_adj_apply.mpr (common_mem.mp h).2⟩

theorem Valid.map (v : Valid G r) (f : V ↪ W) : Valid (G.map f) r := by
  refine valid_iff.mpr ?_
  intro x y h
  obtain ⟨a,b,ab,rfl,rfl⟩ := (map_adj f G _ _).mp h
  rw [common_map,card_map]
  exact valid_iff.mp v ab

theorem edges_map (f : V ↪ W) (G : SimpleGraph V) : #(edges (G.map f)) = #(edges G) := by
  classical
  rw [edges_eq,edges_eq]
  exact card_edgeFinset_map f G

theorem pad (le : m ≤ n) (r : ℕ) : F m r ≤ F n r := by
  classical
  obtain ⟨G,h,sz⟩ := extremizer m r
  have b := (h.map (Fin.castLEEmb le)).bound_fin
  rw [edges_map,sz] at b
  exact b

theorem pad_density (pm : 0 < m) (le : m ≤ n) (r : ℕ) :
    (1-2*((n:ℝ)-m)/n)*density m r ≤ density n r := by
  have pn := pm.trans_le le
  have l : (m:ℝ) ≤ n := by exact_mod_cast le
  have c : (0:ℝ) < n := by positivity
  have w : (1-2*((n:ℝ)-m)/n)*den n ≤ den m := by
    unfold den
    rw [sub_mul,one_mul,← mul_assoc,div_mul_cancel₀ _ c.ne']
    nlinarith [sq_nonneg ((n:ℝ)-m)]
  apply le_of_mul_le_mul_left _ (den_pos pn)
  rw [den_density r pn,← mul_assoc,mul_comm (den n)]
  exact (mul_le_mul_of_nonneg_right w (density_nonneg m r)).trans
    (by rw [den_density r pm]; exact Nat.cast_le.mpr (pad le r))

end Bounds600
