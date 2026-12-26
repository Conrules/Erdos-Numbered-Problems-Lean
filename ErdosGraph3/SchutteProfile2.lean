import ErdosGraph3.SchutteProfile

/-!
# Finite profile at depth two
-/

noncomputable section
namespace Bounds902.Sample
open Real Finset

private theorem edgeLeft : Endpoint 0.58254162338 (0.22121111433) (((200000000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 200000000 100000000 1 1 1 1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem edgeRight : Endpoint 0.58254162338 (0.22121111433) (((256218337:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256218337 100000000 2 1 44543458723 19837184557 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def lastRate := Price.ofCert 64012971793 100000000000 44608443892 102201164006
  (by decide) (by decide +kernel) (by decide +kernel)

theorem profile2 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 100000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    Profile G n 2 2.56218337 4.4 := by
  classical
  intro R hR
  by_contra! hi
  have ln := loss_nonneg hn
  have lo := (floor_one T).double T hR
  have e := sharp_points edgeLeft edgeRight hn (R := R)
    (by norm_num; linarith only [lo]) (by norm_num; linarith only [hi,ln])
  let F := selector T (by omega)
  let C := single V 0 lastRate.rate
  obtain ⟨us,path,h⟩ := F.finite_constraints (k := 1) T hn cap hR [C]
    (by simp [C,single]) (by simp)
  obtain ⟨u,us,rfl,mem,_⟩ := F.uncons path
  have k := h C List.mem_cons_self (F.plain lastRate mem).first
  have low := floor_one T (F.step hR u)
  norm_num at k
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  linarith only [e,k,low,hi,pn,ln]

#print axioms profile2
end Bounds902.Sample
