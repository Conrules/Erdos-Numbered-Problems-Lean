import ErdosGraph3.SchutteInputs

/-!
# The second level of the simultaneous bound

The one-step inequality is obtained by comparing a uniform sample
with a constant Bernoulli rate on the part that is removed.
-/

noncomputable section
namespace Bounds902.Sample
open Real Finset

private theorem x2Left : Endpoint 0.58254162342 (0.2212111112) (((200000000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 200000000 100000000 1 1 1 1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.58254162342 (0.2212111112) (((256218337:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256218337 100000000 2 1 44543458723 19837184557 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def lastPrice := Price.ofCert 64012972 100000000 44608443568 102201164582
  (by decide) (by decide +kernel) (by decide +kernel)

theorem depth2 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 1000000000000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    FloorAt G n 2 2.56218337 := by
  classical
  intro R hR
  by_contra! hi
  have lo := (floor_one T).double T hR
  have e := chord x2Left x2Right (by norm_num) hn
    (m := R.card) (by norm_num; linarith only [lo]) (by norm_num; linarith only [hi])
  let F := selector T (by omega)
  let C := single V 0 lastPrice.rate
  obtain ⟨us,path,h⟩ := F.path_constraints (k := 1) T hn cap hR [C]
    (by simp [C,single]) (by simp)
  obtain _ | ⟨u,_ | ⟨v,us⟩⟩ := us
  · exact path.elim
  · have mem : u ∈ R.powersetCard n := path.1
    have k := h C (List.mem_cons_self) (F.plain lastPrice mem).first
    have low := floor_one T (hR.down (F.pick u))
    unfold size Selector.next at k
    norm_num at k
    have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith only [e,k,low,hi,pn]
  · simp [Selector.Paths] at path

#print axioms depth2
end Bounds902.Sample
