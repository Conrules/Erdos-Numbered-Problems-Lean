import ErdosGraph3.OverlapLocal

/-!
# Erdős 567(iii) with near-linear two-step counts

Let d ≤ p². The point bound now needs only 288 p⁵ ≤ N log r, where
N may be a constant times the number of target edges and r may be a
small power of N. The length-two condition is needed only on the core.
This is a sufficient condition for the linear Ramsey bound.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} [Fintype V] [Fintype W]
  {N d : ℕ} {p r K L : ℝ}

lemma core_ratio (H : SimpleGraph W) [DecidableRel H.Adj] (pos : 0 < N)
    (edges : 9216 * #H.edgeFinset ≤ N) (F : ℕ) : 1536 * #(core H N F) ≤ F := by
  apply le_of_mul_le_mul_right _ pos
  linarith only [core_volume H N F,Nat.mul_le_mul_left F edges]

theorem erdos_567_h5_core (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (order : 6 * Fintype.card W ≤ N)
    (edges : 9216 * #H.edgeFinset ≤ N) (scale : LocalScale N p r K d)
    (low : Degenerate H univ d)
    (thin : ∀ F, N < 3*d*F → LightOrder H (core H N F) d K) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  have pos : 0 < N := by exact_mod_cast scale.xp
  let _ : Nonempty V := Fintype.card_pos_iff.mp (eq.symm ▸ pos)
  obtain ⟨S,hs,x,_,lx,high⟩ := first_prune eq pos no
  let F := deg G S x
  by_cases easy : 3*d*F ≤ N
  · have room : #(@univ W _) + d * F ≤ #S := by rw [card_univ]; nlinarith
    exact (greedy low high room).copy
  have red : N < 3*d*F := lt_of_not_ge easy
  have fp : 0 < F := Nat.pos_of_ne_zero fun e => by simp [e] at red
  obtain ⟨B,sub,sz,k,moment,g⟩ := second_prune eq lx (near G S x)
    (fun _ hy => (mem_near.mp hy).2) (show #(near G S x) = F from rfl) fp
  have f : (0:ℝ) < F := by exact_mod_cast fp
  have b : (F:ℝ) ≤ 2*(#B:ℝ) := by exact_mod_cast sz
  have h : (N:ℝ) ≤ 3*d*F := by exact_mod_cast red.le
  have lim := scale.local_degree f h (L := k) (by exact_mod_cast moment)
  have small : 768*#(core H N F) ≤ #B := by have := core_ratio H pos edges F; omega
  apply core_extend hs order high
  apply Fits.mono (B := B) _ (sub.trans near_subset)
  apply scale.local_pack no (x := x) (fun _ hz => (mem_near.mp (sub hz)).2)
    rfl (scale.local_size f.le h b) _ (by linarith)
    (fun v hv => (Nat.cast_le.mpr (g v hv)).trans lim) (by exact_mod_cast small) (thin F red)
  exact_mod_cast (card_le_univ B).trans_eq eq

theorem erdos_567_h5_visits (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 9216 * #H.edgeFinset ≤ N) (scale : LocalScale N p r K d)
    (low : Degenerate H univ d) (few : LightOrder H univ d K) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  have sz := size_no_isolates H active
  apply erdos_567_h5_core G H eq (by omega) edges scale low
  exact fun _ _ S _ => few S (subset_univ _)

theorem erdos_567_h5_degree (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 9216 * #H.edgeFinset ≤ N) (scale : LocalScale N p r ((d:ℝ)*L) d)
    (low : Degenerate H univ d) (lp : 0 ≤ L)
    (cap : ∀ x, (deg H univ x:ℝ) ≤ L) : H5 ⊑ G ∨ H ⊑ Gᶜ :=
  erdos_567_h5_visits G H eq active edges scale low
    ((few_of_degree lp (fun x _ => cap x) d).order low)

#print axioms erdos_567_h5_core
#print axioms erdos_567_h5_visits
#print axioms erdos_567_h5_degree
end Bounds567.Packing
