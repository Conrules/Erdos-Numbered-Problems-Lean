import ErdosGraph3.SchutteProfile3

/-!
# Simultaneous sampling with logarithmic losses at depth 4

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

private theorem x2Left : Endpoint 0.49360359299 (0.44908600326) (((256165537:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256165537 100000000 2 1 44564068271 19823989542 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49360359299 (0.44908600326) (((257212350:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 257212350 100000000 2 1 44156253880 20084261151 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.19421473523 (1.54011211533) (((566170530:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566170530 100000000 3 1 34571640511 49880336939 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.19421473523 (1.54011211533) (((566852490:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566852490 100000000 3 1 34451261653 49906140996 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Left : Endpoint 0.090284122 (2.35903134324) (((1132341060:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1132341060 100000000 4 1 34571640511 60068905338 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Right : Endpoint 0.090284122 (2.35903134324) (((1184807170:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1184807170 100000000 4 1 30042359365 60496939266 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32295554446 100000000000 113024059850 39001834275
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap4 := Price.ofCert 16182416484 100000000000 182124493546 17652737337
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63804788498 100000000000 44934194364 101624335487
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18887332469 100000000000 166667872838 20933104064
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16627077570 100000000000 179413764065 18184660046
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30977675275 100000000000 117190339337 37074018700
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33586982853 100000000000 109103160919 40927710736
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark42 := Price.ofCert 8616929012 100000000000 245144142791 9010994365
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest42 := Price.ofCert 8278301310 100000000000 249153239445 8641120780
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut42 := Price.ofCert 15734142929 100000000000 184933712605 17119341999
  (by decide) (by decide +kernel) (by decide +kernel)

private def free42 := Price.ofCert 16620559568 100000000000 179452972879 18176842463
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark43 := Price.ofCert 8602374715 100000000000 245313189121 8995068945
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest43 := Price.ofCert 8291632785 100000000000 248992327787 8655656537
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut43 := Price.ofCert 15733419460 100000000000 184938310794 17118483447
  (by decide) (by decide +kernel) (by decide +kernel)

private def free43 := Price.ofCert 16619821311 100000000000 179457414808 18175957048
  (by decide) (by decide +kernel) (by decide +kernel)

theorem profile4 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 100000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    Profile G n 4 11.8480717 74.8 := by
  classical
  intro r4 s4
  by_contra! hi4
  let F := selector T (by omega)
  let c4 := single V 0 cap4.rate
  let c3 := single V 1 cap3.rate
  let rates2 := [(mark32.rate,rest32.rate), (mark42.rate,rest42.rate)]
  let c21 := bottom G rates2 lastRate.rate
  let rates3 := [(mark43.rate,rest43.rate)]
  let c32 := F.paired rates3 0 cut32.rate free32.rate
  let c42 := F.paired [] 1 cut42.rate free42.rate
  let c43 := F.paired [] 0 cut43.rate free43.rate
  obtain ⟨us,path,all⟩ := F.finite_constraints (k := 3) T hn cap s4
    [c4, c3, c21, c32, c42, c43]
    (by simp [c4, c3, c21, c32, c42, c43, single, bottom, Selector.paired, rates2, rates3]) (by simp)
  obtain ⟨u4,us,rfl,m4,path⟩ := F.uncons path
  let r3 := F.next r4 u4
  have s3 : Pool G n 3 r3 := F.step s4 u4
  obtain ⟨u3,us,rfl,m3,path⟩ := F.uncons path
  let r2 := F.next r3 u3
  have s2 : Pool G n 2 r2 := F.step s3 u3
  obtain ⟨u2,us,rfl,m2,path⟩ := F.uncons path
  let r1 := F.next r2 u2
  have s1 : Pool G n 1 r1 := F.step s2 u2
  have lp := loss_nonneg hn
  have ln := loss_ceiling hn
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lo4 := (profile3 T hn cap).double T s4
  have lo3 := profile3 T hn cap s3
  have lo2 := profile2 T hn cap s2
  have lo1 := floor_one T s1
  have L4 := sharp_points (R := r4) x4Left x4Right hn
    (by norm_num; linarith only [lo4,ln]) (by norm_num; linarith only [hi4,lp])
  have h4 := all c4 (by simp)
    (Charge.pad (i := 0) (F.plain cap4 m4))
  norm_num at h4
  have hi3 : (r3.card:ℝ) ≤ 5.6685249*n - 25.77*log n := by
    linarith only [L4,hi4,h4,pn,lp]
  have L3 := sharp_points (R := r3) x3Left x3Right hn
    (by norm_num; linarith only [lo3,ln]) (by norm_num; linarith only [hi3,lp])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 1) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5721235*n - 8.05*log n := by
    linarith only [L3,hi3,h3,pn,lp]
  have L2 := sharp_points (R := r2) x2Left x2Right hn
    (by norm_num; linarith only [lo2,ln]) (by norm_num; linarith only [hi2,lp])
  have z32 := profile2 T hn cap (F.step s3 u2)
  have b32 := F.box m3 u2
  have z42 := profile3 T hn cap (F.step s4 u2)
  have b42 := F.box m4 u2
  have z43 := profile3 T hn cap (F.step s4 u3)
  have b43 := F.box m4 u3
  have h21 := all c21 (by simp)
    (((F.observe mark42 rest42 u2 m4).first.mul
      (F.observe mark32 rest32 u2 m3)).mul
      (F.plain lastRate m2))
  have h32 := all c32 (by simp)
    ((F.observe mark43 rest43 u3 m4).first.mul
      (F.exclude cut32 free32 u2 m3))
  have h42 := all c42 (by simp)
    (F.exclude cut42 free42 u2 m4).first
  have h43 := all c43 (by simp)
    (F.exclude cut43 free43 u3 m4).first
  norm_num [fee] at h21 h32 h42 h43
  linarith only [pn, lp, ln, hi2, hi3, hi4, L2, L3, L4, h21, h32, h42, h43, lo1, lo2, lo3, lo4, z32,
      b32.1, b32.2, z42, b42.1, b42.2, z43, b43.1, b43.2]

#print axioms profile4
end Bounds902.Sample
