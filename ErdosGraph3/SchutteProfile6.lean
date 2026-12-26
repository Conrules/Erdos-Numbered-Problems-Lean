import ErdosGraph3.SchutteProfile5

/-!
# Simultaneous sampling with logarithmic losses at depth 6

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

private theorem x2Left : Endpoint 0.49352111401 (0.44929728598) (((256165537:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256165537 100000000 2 1 44564068271 19823989542 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49352111401 (0.44929728598) (((257278830:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 257278830 100000000 2 1 44130410872 20100695958 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.19418971484 (1.5402537734) (((566170530:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566170530 100000000 3 1 34571640511 49880336939 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.19418971484 (1.5402537734) (((566984820:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566984820 100000000 3 1 34427919680 49911140148 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Left : Endpoint 0.08820243518 (2.38369522553) (((1183909570:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1183909570 100000000 4 1 30118147240 60489950075 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Right : Endpoint 0.08820243518 (2.38369522553) (((1185071570:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1185071570 100000000 4 1 30020045987 60498995914 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Left : Endpoint 0.04221379848 (3.14382680359) (((2417821400:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2417821400 100000000 5 1 28028392305 65090798658 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Right : Endpoint 0.04221379848 (3.14382680359) (((2420670260:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2420670260 100000000 5 1 27910634106 65095876094 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x6Left : Endpoint 0.02077536538 (3.86356479053) (((4835642800:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 4835642800 100000000 6 1 28028392305 67225058569 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x6Right : Endpoint 0.02077536538 (3.86356479053) (((4891598340:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 4891598340 100000000 6 1 26877888140 67249211003 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32288687733 100000000000 113045324210 38991692600
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap4 := Price.ofCert 16178958698 100000000000 182145863380 17648612051
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap5 := Price.ofCert 8093242637 100000000000 251414071484 8439562982
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap6 := Price.ofCert 4047062349 100000000000 320717891400 4131234754
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63802709354 100000000000 44937453019 101618591401
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18886394488 100000000000 166672839153 20931947678
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16626575105 100000000000 179416786079 18184057376
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30976136865 100000000000 117195305650 37071789866
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33584453710 100000000000 109110691331 40923902605
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark42 := Price.ofCert 8617009653 100000000000 245143206952 9011082610
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest42 := Price.ofCert 8277263061 100000000000 249165782044 8639988830
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut42 := Price.ofCert 15734290176 100000000000 184932776766 17119516740
  (by decide) (by decide +kernel) (by decide +kernel)

private def free42 := Price.ofCert 16617809980 100000000000 179469517541 18173544836
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark43 := Price.ofCert 8602310688 100000000000 245313933418 8994998891
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest43 := Price.ofCert 8290725481 100000000000 249003270790 8654667206
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut43 := Price.ofCert 15733561823 100000000000 184937405954 17118652391
  (by decide) (by decide +kernel) (by decide +kernel)

private def free43 := Price.ofCert 16617066902 100000000000 179473989217 18172653669
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark52 := Price.ofCert 4159543120 100000000000 317976494468 4248528454
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest52 := Price.ofCert 4104069516 100000000000 319319113968 4190664001
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut52 := Price.ofCert 7969611281 100000000000 252953446716 8305135133
  (by decide) (by decide +kernel) (by decide +kernel)

private def free52 := Price.ofCert 8215601966 100000000000 249913516075 8572785888
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark53 := Price.ofCert 4159543120 100000000000 317976494468 4248528454
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest53 := Price.ofCert 4104069516 100000000000 319319113968 4190664001
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut53 := Price.ofCert 7969611281 100000000000 252953446716 8305135133
  (by decide) (by decide +kernel) (by decide +kernel)

private def free53 := Price.ofCert 8215601966 100000000000 249913516075 8572785888
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark54 := Price.ofCert 4158201421 100000000000 318008755594 4247128534
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest54 := Price.ofCert 4105355868 100000000000 319287775550 4192005414
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut54 := Price.ofCert 7969572382 100000000000 252953934809 8305092866
  (by decide) (by decide +kernel) (by decide +kernel)

private def free54 := Price.ofCert 8215562652 100000000000 249913994605 8572743055
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark62 := Price.ofCert 2049463003 100000000000 388759237692 2070755927
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest62 := Price.ofCert 2039281011 100000000000 389257288586 2060361433
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut62 := Price.ofCert 4014424769 100000000000 321527611935 4097226384
  (by decide) (by decide +kernel) (by decide +kernel)

private def free62 := Price.ofCert 4079437782 100000000000 319921100561 4164981398
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark63 := Price.ofCert 2049463003 100000000000 388759237692 2070755927
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest63 := Price.ofCert 2039281011 100000000000 389257288586 2060361433
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut63 := Price.ofCert 4014424769 100000000000 321527611935 4097226384
  (by decide) (by decide +kernel) (by decide +kernel)

private def free63 := Price.ofCert 4079437782 100000000000 319921100561 4164981398
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark64 := Price.ofCert 2049463003 100000000000 388759237692 2070755927
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest64 := Price.ofCert 2039281011 100000000000 389257288586 2060361433
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut64 := Price.ofCert 4014424769 100000000000 321527611935 4097226384
  (by decide) (by decide +kernel) (by decide +kernel)

private def free64 := Price.ofCert 4079437782 100000000000 319921100561 4164981398
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark65 := Price.ofCert 2049342211 100000000000 388765131703 2070632608
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest65 := Price.ofCert 2039399335 100000000000 389251486513 2060482220
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut65 := Price.ofCert 4014422873 100000000000 321527659165 4097224408
  (by decide) (by decide +kernel) (by decide +kernel)

private def free65 := Price.ofCert 4079435876 100000000000 319921147283 4164979411
  (by decide) (by decide +kernel) (by decide +kernel)

theorem profile6 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 100000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    Profile G n 6 48.9159834 645.4 := by
  classical
  intro r6 s6
  by_contra! hi6
  let F := selector T (by omega)
  let c6 := single V 0 cap6.rate
  let c5 := single V 1 cap5.rate
  let c4 := single V 2 cap4.rate
  let c3 := single V 3 cap3.rate
  let rates2 := [(mark32.rate,rest32.rate), (mark42.rate,rest42.rate), (mark52.rate,rest52.rate),
      (mark62.rate,rest62.rate)]
  let c21 := bottom G rates2 lastRate.rate
  let rates3 := [(mark43.rate,rest43.rate), (mark53.rate,rest53.rate), (mark63.rate,rest63.rate)]
  let c32 := F.paired rates3 0 cut32.rate free32.rate
  let rates4 := [(mark54.rate,rest54.rate), (mark64.rate,rest64.rate)]
  let c42 := F.paired rates4 1 cut42.rate free42.rate
  let c43 := F.paired rates4 0 cut43.rate free43.rate
  let rates5 := [(mark65.rate,rest65.rate)]
  let c52 := F.paired rates5 2 cut52.rate free52.rate
  let c53 := F.paired rates5 1 cut53.rate free53.rate
  let c54 := F.paired rates5 0 cut54.rate free54.rate
  let c62 := F.paired [] 3 cut62.rate free62.rate
  let c63 := F.paired [] 2 cut63.rate free63.rate
  let c64 := F.paired [] 1 cut64.rate free64.rate
  let c65 := F.paired [] 0 cut65.rate free65.rate
  obtain ⟨us,path,all⟩ := F.finite_constraints (k := 5) T hn cap s6
    [c6, c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, c62, c63, c64, c65]
    (by simp [c6, c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, c62, c63, c64, c65, single, bottom,
      Selector.paired, rates2, rates3, rates4, rates5]) (by simp)
  obtain ⟨u6,us,rfl,m6,path⟩ := F.uncons path
  let r5 := F.next r6 u6
  have s5 : Pool G n 5 r5 := F.step s6 u6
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
  have lo6 := (profile5 T hn cap).double T s6
  have lo5 := profile5 T hn cap s5
  have lo4 := profile4 T hn cap s4
  have lo3 := profile3 T hn cap s3
  have lo2 := profile2 T hn cap s2
  have lo1 := floor_one T s1
  have L6 := sharp_points (R := r6) x6Left x6Right hn
    (by norm_num; linarith only [lo6,ln]) (by norm_num; linarith only [hi6,lp])
  have h6 := all c6 (by simp)
    (Charge.pad (i := 0) (F.plain cap6 m6))
  norm_num at h6
  have hi5 : (r5.card:ℝ) ≤ 24.2067026*n - 274.83*log n := by
    linarith only [L6,hi6,h6,pn,lp]
  have L5 := sharp_points (R := r5) x5Left x5Right hn
    (by norm_num; linarith only [lo5,ln]) (by norm_num; linarith only [hi5,lp])
  have h5 := all c5 (by simp)
    (Charge.pad (i := 1) (F.plain cap5 m5))
  norm_num at h5
  have hi4 : (r4.card:ℝ) ≤ 11.8507157*n - 114.83*log n := by
    linarith only [L5,hi5,h5,pn,lp]
  have L4 := sharp_points (R := r4) x4Left x4Right hn
    (by norm_num; linarith only [lo4,ln]) (by norm_num; linarith only [hi4,lp])
  have h4 := all c4 (by simp)
    (Charge.pad (i := 2) (F.plain cap4 m4))
  norm_num at h4
  have hi3 : (r3.card:ℝ) ≤ 5.6698482*n - 46.66*log n := by
    linarith only [L4,hi4,h4,pn,lp]
  have L3 := sharp_points (R := r3) x3Left x3Right hn
    (by norm_num; linarith only [lo3,ln]) (by norm_num; linarith only [hi3,lp])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 3) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5727883*n - 18.53*log n := by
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
  have z62 := profile5 T hn cap (F.step s6 u2)
  have b62 := F.box m6 u2
  have z63 := profile5 T hn cap (F.step s6 u3)
  have b63 := F.box m6 u3
  have z64 := profile5 T hn cap (F.step s6 u4)
  have b64 := F.box m6 u4
  have z65 := profile5 T hn cap (F.step s6 u5)
  have b65 := F.box m6 u5
  have h21 := all c21 (by simp)
    (((((F.observe mark62 rest62 u2 m6).first.mul
      (F.observe mark52 rest52 u2 m5)).mul
      (F.observe mark42 rest42 u2 m4)).mul
      (F.observe mark32 rest32 u2 m3)).mul
      (F.plain lastRate m2))
  have h32 := all c32 (by simp)
    ((((F.observe mark63 rest63 u3 m6).first.mul
      (F.observe mark53 rest53 u3 m5)).mul
      (F.observe mark43 rest43 u3 m4)).mul
      (F.exclude cut32 free32 u2 m3))
  have h42 := all c42 (by simp)
    (((F.observe mark64 rest64 u4 m6).first.mul
      (F.observe mark54 rest54 u4 m5)).mul
      (F.exclude cut42 free42 u2 m4))
  have h43 := all c43 (by simp)
    (((F.observe mark64 rest64 u4 m6).first.mul
      (F.observe mark54 rest54 u4 m5)).mul
      (F.exclude cut43 free43 u3 m4))
  have h52 := all c52 (by simp)
    ((F.observe mark65 rest65 u5 m6).first.mul
      (F.exclude cut52 free52 u2 m5))
  have h53 := all c53 (by simp)
    ((F.observe mark65 rest65 u5 m6).first.mul
      (F.exclude cut53 free53 u3 m5))
  have h54 := all c54 (by simp)
    ((F.observe mark65 rest65 u5 m6).first.mul
      (F.exclude cut54 free54 u4 m5))
  have h62 := all c62 (by simp)
    (F.exclude cut62 free62 u2 m6).first
  have h63 := all c63 (by simp)
    (F.exclude cut63 free63 u3 m6).first
  have h64 := all c64 (by simp)
    (F.exclude cut64 free64 u4 m6).first
  have h65 := all c65 (by simp)
    (F.exclude cut65 free65 u5 m6).first
  norm_num [fee] at h21 h32 h42 h43 h52 h53 h54 h62 h63 h64 h65
  linarith only [pn, lp, ln, hi2, hi3, hi4, hi5, hi6, L2, L3, L4, L5, L6, h21, h32, h42, h43, h52, h53,
      h54, h62, h63, h64, h65, lo1, lo2, lo3, lo4, lo5, lo6, z32, b32.1, b32.2, z42, b42.1, b42.2, z43,
      b43.1, b43.2, z52, b52.1, b52.2, z53, b53.1, b53.2, z54, b54.1, b54.2, z62, b62.1, b62.2, z63,
      b63.1, b63.2, z64, b64.1, b64.2, z65, b65.1, b65.2]

#print axioms profile6
end Bounds902.Sample
