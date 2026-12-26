import ErdosGraph3.SchutteProfile4

/-!
# Simultaneous sampling with logarithmic losses at depth 5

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

private theorem x2Left : Endpoint 0.49353741389 (0.44925553131) (((256165537:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256165537 100000000 2 1 44564068271 19823989542 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49353741389 (0.44925553131) (((257265690:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 257265690 100000000 2 1 44135518302 20097448449 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.1941946596 (1.54022577763) (((566170530:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566170530 100000000 3 1 34571640511 49880336939 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.1941946596 (1.54022577763) (((566958670:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566958670 100000000 3 1 34432531903 49910152460 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Left : Endpoint 0.08820446895 (2.38367114753) (((1183909570:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1183909570 100000000 4 1 30118147240 60489950075 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Right : Endpoint 0.08820446895 (2.38367114753) (((1185019320:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1185019320 100000000 4 1 30024455101 60498589561 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Left : Endpoint 0.04266688557 (3.13285955793) (((2367819140:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2367819140 100000000 5 1 30118147240 64999648158 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Right : Endpoint 0.04266688557 (3.13285955793) (((2420565800:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2420565800 100000000 5 1 27914949533 65095690134 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32290044159 100000000000 113041123366 38993695868
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap4 := Price.ofCert 16179641917 100000000000 182141640583 17649427147
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap5 := Price.ofCert 8093584630 100000000000 251409845913 8439935092
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63802944580 100000000000 44937084343 101619241247
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18886498082 100000000000 166672290643 20932075393
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16626634884 100000000000 179416426541 18184129076
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30976306773 100000000000 117194757139 37072036025
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33584747496 100000000000 109109816567 40924344951
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark42 := Price.ofCert 8617073022 100000000000 245142471560 9011151954
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest42 := Price.ofCert 8277324338 100000000000 249165041741 8640055637
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut42 := Price.ofCert 15734405885 100000000000 184932041375 17119654055
  (by decide) (by decide +kernel) (by decide +kernel)

private def free42 := Price.ofCert 16618028057 100000000000 179468205241 18173806376
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark43 := Price.ofCert 8602390404 100000000000 245313006741 8995086110
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest43 := Price.ofCert 8290771980 100000000000 249002709936 8654717909
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut43 := Price.ofCert 15733678266 100000000000 184936665863 17118790575
  (by decide) (by decide +kernel) (by decide +kernel)

private def free43 := Price.ofCert 16617285711 100000000000 179472672453 18172916084
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark52 := Price.ofCert 4159536037 100000000000 317976664752 4248521063
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest52 := Price.ofCert 4104157274 100000000000 319316975674 4190755515
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut52 := Price.ofCert 7969597711 100000000000 252953616988 8305120388
  (by decide) (by decide +kernel) (by decide +kernel)

private def free52 := Price.ofCert 8215821379 100000000000 249910845424 8573024941
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark53 := Price.ofCert 4159536037 100000000000 317976664752 4248521063
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest53 := Price.ofCert 4104157274 100000000000 319316975674 4190755515
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut53 := Price.ofCert 7969597711 100000000000 252953616988 8305120388
  (by decide) (by decide +kernel) (by decide +kernel)

private def free53 := Price.ofCert 8215821379 100000000000 249910845424 8573024941
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark54 := Price.ofCert 4158212847 100000000000 318008480812 4247140455
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest54 := Price.ofCert 4105425907 100000000000 319286069525 4192078452
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut54 := Price.ofCert 7969559313 100000000000 252954098795 8305078665
  (by decide) (by decide +kernel) (by decide +kernel)

private def free54 := Price.ofCert 8215782570 100000000000 249911317794 8572982658
  (by decide) (by decide +kernel) (by decide +kernel)

theorem profile5 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 100000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    Profile G n 5 24.205658 228.7 := by
  classical
  intro r5 s5
  by_contra! hi5
  let F := selector T (by omega)
  let c5 := single V 0 cap5.rate
  let c4 := single V 1 cap4.rate
  let c3 := single V 2 cap3.rate
  let rates2 := [(mark32.rate,rest32.rate), (mark42.rate,rest42.rate), (mark52.rate,rest52.rate)]
  let c21 := bottom G rates2 lastRate.rate
  let rates3 := [(mark43.rate,rest43.rate), (mark53.rate,rest53.rate)]
  let c32 := F.paired rates3 0 cut32.rate free32.rate
  let rates4 := [(mark54.rate,rest54.rate)]
  let c42 := F.paired rates4 1 cut42.rate free42.rate
  let c43 := F.paired rates4 0 cut43.rate free43.rate
  let c52 := F.paired [] 2 cut52.rate free52.rate
  let c53 := F.paired [] 1 cut53.rate free53.rate
  let c54 := F.paired [] 0 cut54.rate free54.rate
  obtain ⟨us,path,all⟩ := F.finite_constraints (k := 4) T hn cap s5
    [c5, c4, c3, c21, c32, c42, c43, c52, c53, c54]
    (by simp [c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, single, bottom, Selector.paired, rates2,
      rates3, rates4]) (by simp)
  obtain ⟨u5,us,rfl,m5,path⟩ := F.uncons path
  let r4 := F.next r5 u5
  have s4 : Pool G n 4 r4 := F.step s5 u5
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
  have lo5 := (profile4 T hn cap).double T s5
  have lo4 := profile4 T hn cap s4
  have lo3 := profile3 T hn cap s3
  have lo2 := profile2 T hn cap s2
  have lo1 := floor_one T s1
  have L5 := sharp_points (R := r5) x5Left x5Right hn
    (by norm_num; linarith only [lo5,ln]) (by norm_num; linarith only [hi5,lp])
  have h5 := all c5 (by simp)
    (Charge.pad (i := 0) (F.plain cap5 m5))
  norm_num at h5
  have hi4 : (r4.card:ℝ) ≤ 11.8501932*n - 90.56*log n := by
    linarith only [L5,hi5,h5,pn,lp]
  have L4 := sharp_points (R := r4) x4Left x4Right hn
    (by norm_num; linarith only [lo4,ln]) (by norm_num; linarith only [hi4,lp])
  have h4 := all c4 (by simp)
    (Charge.pad (i := 1) (F.plain cap4 m4))
  norm_num at h4
  have hi3 : (r3.card:ℝ) ≤ 5.6695867*n - 34.52*log n := by
    linarith only [L4,hi4,h4,pn,lp]
  have L3 := sharp_points (R := r3) x3Left x3Right hn
    (by norm_num; linarith only [lo3,ln]) (by norm_num; linarith only [hi3,lp])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 2) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5726569*n - 12.44*log n := by
    linarith only [L3,hi3,h3,pn,lp]
  have L2 := sharp_points (R := r2) x2Left x2Right hn
    (by norm_num; linarith only [lo2,ln]) (by norm_num; linarith only [hi2,lp])
  have z32 := profile2 T hn cap (F.step s3 u2)
  have b32 := F.box m3 u2
  have z42 := profile3 T hn cap (F.step s4 u2)
  have b42 := F.box m4 u2
  have z43 := profile3 T hn cap (F.step s4 u3)
  have b43 := F.box m4 u3
  have z52 := profile4 T hn cap (F.step s5 u2)
  have b52 := F.box m5 u2
  have z53 := profile4 T hn cap (F.step s5 u3)
  have b53 := F.box m5 u3
  have z54 := profile4 T hn cap (F.step s5 u4)
  have b54 := F.box m5 u4
  have h21 := all c21 (by simp)
    ((((F.observe mark52 rest52 u2 m5).first.mul
      (F.observe mark42 rest42 u2 m4)).mul
      (F.observe mark32 rest32 u2 m3)).mul
      (F.plain lastRate m2))
  have h32 := all c32 (by simp)
    (((F.observe mark53 rest53 u3 m5).first.mul
      (F.observe mark43 rest43 u3 m4)).mul
      (F.exclude cut32 free32 u2 m3))
  have h42 := all c42 (by simp)
    ((F.observe mark54 rest54 u4 m5).first.mul
      (F.exclude cut42 free42 u2 m4))
  have h43 := all c43 (by simp)
    ((F.observe mark54 rest54 u4 m5).first.mul
      (F.exclude cut43 free43 u3 m4))
  have h52 := all c52 (by simp)
    (F.exclude cut52 free52 u2 m5).first
  have h53 := all c53 (by simp)
    (F.exclude cut53 free53 u3 m5).first
  have h54 := all c54 (by simp)
    (F.exclude cut54 free54 u4 m5).first
  norm_num [fee] at h21 h32 h42 h43 h52 h53 h54
  linarith only [pn, lp, ln, hi2, hi3, hi4, hi5, L2, L3, L4, L5, h21, h32, h42, h43, h52, h53, h54, lo1,
      lo2, lo3, lo4, lo5, z32, b32.1, b32.2, z42, b42.1, b42.2, z43, b43.1, b43.2, z52, b52.1, b52.2,
      z53, b53.1, b53.2, z54, b54.1, b54.2]

#print axioms profile5
end Bounds902.Sample
