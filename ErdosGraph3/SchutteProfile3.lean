import ErdosGraph3.SchutteProfile2

/-!
# Simultaneous sampling with logarithmic losses at depth 3

For each j, the earlier rounds i > j mark the vertices beating the chosen
predecessor from round j. Comparison (j,k) then tests round j on the
residual pool, using the predecessor from round k as a further mark.
The bottom comparison has no further mark. Independent comparisons
bound the sizes of intermediate pools before the chords are applied.
-/

noncomputable section
namespace Bounds902.Sample
open Real Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private theorem x2Left : Endpoint 0.49386956941 (0.44840466333) (((256165537:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256165537 100000000 2 1 44564068271 19823989542 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49386956941 (0.44840466333) (((256998170:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256998170 100000000 2 1 44239558288 20031236556 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.20526915793 (1.47749718173) (((512331074:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 512331074 100000000 3 1 44564068271 47600273993 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.20526915793 (1.47749718173) (((566426140:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566426140 100000000 3 1 34526503524 49890016791 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32317699011 100000000000 112955514885 39034547322
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63823687333 100000000000 44904578975 101676562756
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18886378732 100000000000 166672922578 20931928254
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16637115242 100000000000 179353412850 18196700257
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30976111022 100000000000 117195389079 37071752425
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33616175730 100000000000 109016281434 40971676959
  (by decide) (by decide +kernel) (by decide +kernel)

theorem profile3 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 100000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    Profile G n 3 5.6642613 21.3 := by
  classical
  intro r3 s3
  by_contra! hi3
  let F := selector T (by omega)
  let c3 := single V 0 cap3.rate
  let rates2 := [(mark32.rate,rest32.rate)]
  let c21 := bottom G rates2 lastRate.rate
  let c32 := F.paired [] 0 cut32.rate free32.rate
  obtain ⟨us,path,all⟩ := F.finite_constraints (k := 2) T hn cap s3
    [c3, c21, c32]
    (by simp [c3, c21, c32, single, bottom, Selector.paired, rates2]) (by simp)
  obtain ⟨u3,us,rfl,m3,path⟩ := F.uncons path
  let r2 := F.next r3 u3
  have s2 : Pool G n 2 r2 := F.step s3 u3
  obtain ⟨u2,us,rfl,m2,path⟩ := F.uncons path
  let r1 := F.next r2 u2
  have s1 : Pool G n 1 r1 := F.step s2 u2
  have lp := loss_nonneg hn
  have ln := loss_ceiling hn
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lo3 := (profile2 T hn cap).double T s3
  have lo2 := profile2 T hn cap s2
  have lo1 := floor_one T s1
  have L3 := sharp_points (R := r3) x3Left x3Right hn
    (by norm_num; linarith only [lo3,ln]) (by norm_num; linarith only [hi3,lp])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 0) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5699817*n - 5.22*log n := by
    linarith only [L3,hi3,h3,pn,lp]
  have L2 := sharp_points (R := r2) x2Left x2Right hn
    (by norm_num; linarith only [lo2,ln]) (by norm_num; linarith only [hi2,lp])
  have z32 := profile2 T hn cap (F.step s3 u2)
  have b32 := F.box m3 u2
  have h21 := all c21 (by simp)
    ((F.observe mark32 rest32 u2 m3).first.mul
      (F.plain lastRate m2))
  have h32 := all c32 (by simp)
    (F.exclude cut32 free32 u2 m3).first
  norm_num [fee] at h21 h32
  linarith only [pn, lp, ln, hi2, hi3, L2, L3, h21, h32, lo1, lo2, lo3, z32, b32.1, b32.2]

#print axioms profile3
end Bounds902.Sample
