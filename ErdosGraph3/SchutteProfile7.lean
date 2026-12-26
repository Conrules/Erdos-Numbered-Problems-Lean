import ErdosGraph3.SchutteProfile6

/-!
# Simultaneous sampling with logarithmic losses at depth 7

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

private theorem x2Left : Endpoint 0.49351731895 (0.44930700762) (((256165537:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256165537 100000000 2 1 44564068271 19823989542 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49351731895 (0.44930700762) (((257281890:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 257281890 100000000 2 1 44129221508 20101452164 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.19418856548 (1.54026028074) (((566170530:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566170530 100000000 3 1 34571640511 49880336939 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.19418856548 (1.54026028074) (((566990910:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566990910 100000000 3 1 34426845583 49911370153 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Left : Endpoint 0.08820196218 (2.38370082542) (((1183909570:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1183909570 100000000 4 1 30118147240 60489950075 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Right : Endpoint 0.08820196218 (2.38370082542) (((1185083730:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1185083730 100000000 4 1 30019019894 60499090478 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Left : Endpoint 0.04221358224 (3.14383203189) (((2417821400:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2417821400 100000000 5 1 28028392305 65090798658 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Right : Endpoint 0.04221358224 (3.14383203189) (((2420694590:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2420694590 100000000 5 1 27909629017 65095919404 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x6Left : Endpoint 0.02067150535 (3.86864519784) (((4883853540:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 4883853540 100000000 6 1 27036342230 67245901412 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x6Right : Endpoint 0.02067150535 (3.86864519784) (((4891647010:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 4891647010 100000000 6 1 26876893174 67249231768 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x7Left : Endpoint 0.01025594455 (4.57475975115) (((9767707080:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 9767707080 100000000 7 1 27036342230 68285659642 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x7Right : Endpoint 0.01025594455 (4.57475975115) (((9833420960:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 9833420960 100000000 7 1 26365828512 68292571806 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32288371840 100000000000 113046302555 38991226072
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap4 := Price.ofCert 16178799812 100000000000 182146845438 17648422497
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap5 := Price.ofCert 8093162923 100000000000 251415056434 8439476249
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap6 := Price.ofCert 4047022484 100000000000 320718876440 4131193208
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap7 := Price.ofCert 2023564837 100000000000 390030945918 2044319377
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63802673947 100000000000 44937508514 101618493584
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18886380225 100000000000 166672914673 20931930094
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16626565051 100000000000 179416846549 18184045317
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30976113470 100000000000 117195381176 37071755972
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33584407442 100000000000 109110829097 40923832941
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark42 := Price.ofCert 8617000410 100000000000 245143314217 9011072495
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest42 := Price.ofCert 8277253544 100000000000 249165897021 8639978455
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut42 := Price.ofCert 15734273298 100000000000 184932884035 17119496710
  (by decide) (by decide +kernel) (by decide +kernel)

private def free42 := Price.ofCert 16617776478 100000000000 179469719145 18173504658
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark43 := Price.ofCert 8602298985 100000000000 245314069463 8994986087
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest43 := Price.ofCert 8290718188 100000000000 249003358756 8654659254
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut43 := Price.ofCert 15733544836 100000000000 184937513920 17118632232
  (by decide) (by decide +kernel) (by decide +kernel)

private def free43 := Price.ofCert 16617033291 100000000000 179474191486 18172613360
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark52 := Price.ofCert 4159537123 100000000000 317976638643 4248522196
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest52 := Price.ofCert 4104062582 100000000000 319319282923 4190656770
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut52 := Price.ofCert 7969599792 100000000000 252953590877 8305122649
  (by decide) (by decide +kernel) (by decide +kernel)

private def free52 := Price.ofCert 8215580533 100000000000 249913776957 8572762536
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark53 := Price.ofCert 4159537123 100000000000 317976638643 4248522196
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest53 := Price.ofCert 4104062582 100000000000 319319282923 4190656770
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut53 := Price.ofCert 7969599792 100000000000 252953590877 8305122649
  (by decide) (by decide +kernel) (by decide +kernel)

private def free53 := Price.ofCert 8215580533 100000000000 249913776957 8572762536
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark54 := Price.ofCert 4158192644 100000000000 318008966671 4247119376
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest54 := Price.ofCert 4105351597 100000000000 319287879585 4192000960
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut54 := Price.ofCert 7969560814 100000000000 252954079961 8305080296
  (by decide) (by decide +kernel) (by decide +kernel)

private def free54 := Price.ofCert 8215541139 100000000000 249914256462 8572719616
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark62 := Price.ofCert 2049463025 100000000000 388759236619 2070755949
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest62 := Price.ofCert 2039272856 100000000000 389257688483 2060353108
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut62 := Price.ofCert 4014424813 100000000000 321527610839 4097226429
  (by decide) (by decide +kernel) (by decide +kernel)

private def free62 := Price.ofCert 4079417806 100000000000 319921590238 4164960572
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark63 := Price.ofCert 2049463025 100000000000 388759236619 2070755949
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest63 := Price.ofCert 2039272856 100000000000 389257688483 2060353108
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut63 := Price.ofCert 4014424813 100000000000 321527610839 4097226429
  (by decide) (by decide +kernel) (by decide +kernel)

private def free63 := Price.ofCert 4079417806 100000000000 319921590238 4164960572
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark64 := Price.ofCert 2049463025 100000000000 388759236619 2070755949
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest64 := Price.ofCert 2039272856 100000000000 389257688483 2060353108
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut64 := Price.ofCert 4014424813 100000000000 321527610839 4097226429
  (by decide) (by decide +kernel) (by decide +kernel)

private def free64 := Price.ofCert 4079417806 100000000000 319921590238 4164960572
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark65 := Price.ofCert 2049339988 100000000000 388765240177 2070630338
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest65 := Price.ofCert 2039393380 100000000000 389251778511 2060476141
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut65 := Price.ofCert 4014422883 100000000000 321527658916 4097224419
  (by decide) (by decide +kernel) (by decide +kernel)

private def free65 := Price.ofCert 4079415865 100000000000 319921637818 4164958549
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark72 := Price.ofCert 1017949751 100000000000 458737962960 1023166292
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest72 := Price.ofCert 1015936579 100000000000 458935926104 1021132437
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut72 := Price.ofCert 2015109567 100000000000 390449661640 2035689847
  (by decide) (by decide +kernel) (by decide +kernel)

private def free72 := Price.ofCert 2031976848 100000000000 389616105005 2052905495
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark73 := Price.ofCert 1017949751 100000000000 458737962960 1023166292
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest73 := Price.ofCert 1015936579 100000000000 458935926104 1021132437
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut73 := Price.ofCert 2015109567 100000000000 390449661640 2035689847
  (by decide) (by decide +kernel) (by decide +kernel)

private def free73 := Price.ofCert 2031976848 100000000000 389616105005 2052905495
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark74 := Price.ofCert 1017949751 100000000000 458737962960 1023166292
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest74 := Price.ofCert 1015936579 100000000000 458935926104 1021132437
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut74 := Price.ofCert 2015109567 100000000000 390449661640 2035689847
  (by decide) (by decide +kernel) (by decide +kernel)

private def free74 := Price.ofCert 2031976848 100000000000 389616105005 2052905495
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark75 := Price.ofCert 1017949751 100000000000 458737962960 1023166292
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest75 := Price.ofCert 1015936579 100000000000 458935926104 1021132437
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut75 := Price.ofCert 2015109567 100000000000 390449661640 2035689847
  (by decide) (by decide +kernel) (by decide +kernel)

private def free75 := Price.ofCert 2031976848 100000000000 389616105005 2052905495
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark76 := Price.ofCert 1017937672 100000000000 458739149568 1023154089
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest76 := Price.ofCert 1015948535 100000000000 458934749266 1021144516
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut76 := Price.ofCert 2015109468 100000000000 390449666553 2035689746
  (by decide) (by decide +kernel) (by decide +kernel)

private def free76 := Price.ofCert 2031976749 100000000000 389616109877 2052905393
  (by decide) (by decide +kernel) (by decide +kernel)

theorem profile7 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 100000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    Profile G n 7 98.3342096 1730.6 := by
  classical
  intro r7 s7
  by_contra! hi7
  let F := selector T (by omega)
  let c7 := single V 0 cap7.rate
  let c6 := single V 1 cap6.rate
  let c5 := single V 2 cap5.rate
  let c4 := single V 3 cap4.rate
  let c3 := single V 4 cap3.rate
  let rates2 := [(mark32.rate,rest32.rate), (mark42.rate,rest42.rate), (mark52.rate,rest52.rate),
      (mark62.rate,rest62.rate), (mark72.rate,rest72.rate)]
  let c21 := bottom G rates2 lastRate.rate
  let rates3 := [(mark43.rate,rest43.rate), (mark53.rate,rest53.rate), (mark63.rate,rest63.rate),
      (mark73.rate,rest73.rate)]
  let c32 := F.paired rates3 0 cut32.rate free32.rate
  let rates4 := [(mark54.rate,rest54.rate), (mark64.rate,rest64.rate), (mark74.rate,rest74.rate)]
  let c42 := F.paired rates4 1 cut42.rate free42.rate
  let c43 := F.paired rates4 0 cut43.rate free43.rate
  let rates5 := [(mark65.rate,rest65.rate), (mark75.rate,rest75.rate)]
  let c52 := F.paired rates5 2 cut52.rate free52.rate
  let c53 := F.paired rates5 1 cut53.rate free53.rate
  let c54 := F.paired rates5 0 cut54.rate free54.rate
  let rates6 := [(mark76.rate,rest76.rate)]
  let c62 := F.paired rates6 3 cut62.rate free62.rate
  let c63 := F.paired rates6 2 cut63.rate free63.rate
  let c64 := F.paired rates6 1 cut64.rate free64.rate
  let c65 := F.paired rates6 0 cut65.rate free65.rate
  let c72 := F.paired [] 4 cut72.rate free72.rate
  let c73 := F.paired [] 3 cut73.rate free73.rate
  let c74 := F.paired [] 2 cut74.rate free74.rate
  let c75 := F.paired [] 1 cut75.rate free75.rate
  let c76 := F.paired [] 0 cut76.rate free76.rate
  obtain ⟨us,path,all⟩ := F.finite_constraints (k := 6) T hn cap s7
    [c7, c6, c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, c62, c63, c64, c65, c72, c73, c74, c75, c76]
    (by simp [c7, c6, c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, c62, c63, c64, c65, c72, c73, c74,
      c75, c76, single, bottom, Selector.paired, rates2, rates3, rates4, rates5, rates6]) (by simp)
  obtain ⟨u7,us,rfl,m7,path⟩ := F.uncons path
  let r6 := F.next r7 u7
  have s6 : Pool G n 6 r6 := F.step s7 u7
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
  have lo7 := (profile6 T hn cap).double T s7
  have lo6 := profile6 T hn cap s6
  have lo5 := profile5 T hn cap s5
  have lo4 := profile4 T hn cap s4
  have lo3 := profile3 T hn cap s3
  have lo2 := profile2 T hn cap s2
  have lo1 := floor_one T s1
  have L7 := sharp_points (R := r7) x7Left x7Right hn
    (by norm_num; linarith only [lo7,ln]) (by norm_num; linarith only [hi7,lp])
  have h7 := all c7 (by simp)
    (Charge.pad (i := 0) (F.plain cap7 m7))
  norm_num at h7
  have hi6 : (r6.card:ℝ) ≤ 48.9164701*n - 769.44*log n := by
    linarith only [L7,hi7,h7,pn,lp]
  have L6 := sharp_points (R := r6) x6Left x6Right hn
    (by norm_num; linarith only [lo6,ln]) (by norm_num; linarith only [hi6,lp])
  have h6 := all c6 (by simp)
    (Charge.pad (i := 1) (F.plain cap6 m6))
  norm_num at h6
  have hi5 : (r5.card:ℝ) ≤ 24.2069459*n - 338.42*log n := by
    linarith only [L6,hi6,h6,pn,lp]
  have L5 := sharp_points (R := r5) x5Left x5Right hn
    (by norm_num; linarith only [lo5,ln]) (by norm_num; linarith only [hi5,lp])
  have h5 := all c5 (by simp)
    (Charge.pad (i := 2) (F.plain cap5 m5))
  norm_num at h5
  have hi4 : (r4.card:ℝ) ≤ 11.8508373*n - 146.62*log n := by
    linarith only [L5,hi5,h5,pn,lp]
  have L4 := sharp_points (R := r4) x4Left x4Right hn
    (by norm_num; linarith only [lo4,ln]) (by norm_num; linarith only [hi4,lp])
  have h4 := all c4 (by simp)
    (Charge.pad (i := 3) (F.plain cap4 m4))
  norm_num at h4
  have hi3 : (r3.card:ℝ) ≤ 5.6699091*n - 62.56*log n := by
    linarith only [L4,hi4,h4,pn,lp]
  have L3 := sharp_points (R := r3) x3Left x3Right hn
    (by norm_num; linarith only [lo3,ln]) (by norm_num; linarith only [hi3,lp])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 4) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5728189*n - 26.52*log n := by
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
  have z72 := profile6 T hn cap (F.step s7 u2)
  have b72 := F.box m7 u2
  have z73 := profile6 T hn cap (F.step s7 u3)
  have b73 := F.box m7 u3
  have z74 := profile6 T hn cap (F.step s7 u4)
  have b74 := F.box m7 u4
  have z75 := profile6 T hn cap (F.step s7 u5)
  have b75 := F.box m7 u5
  have z76 := profile6 T hn cap (F.step s7 u6)
  have b76 := F.box m7 u6
  have h21 := all c21 (by simp)
    ((((((F.observe mark72 rest72 u2 m7).first.mul
      (F.observe mark62 rest62 u2 m6)).mul
      (F.observe mark52 rest52 u2 m5)).mul
      (F.observe mark42 rest42 u2 m4)).mul
      (F.observe mark32 rest32 u2 m3)).mul
      (F.plain lastRate m2))
  have h32 := all c32 (by simp)
    (((((F.observe mark73 rest73 u3 m7).first.mul
      (F.observe mark63 rest63 u3 m6)).mul
      (F.observe mark53 rest53 u3 m5)).mul
      (F.observe mark43 rest43 u3 m4)).mul
      (F.exclude cut32 free32 u2 m3))
  have h42 := all c42 (by simp)
    ((((F.observe mark74 rest74 u4 m7).first.mul
      (F.observe mark64 rest64 u4 m6)).mul
      (F.observe mark54 rest54 u4 m5)).mul
      (F.exclude cut42 free42 u2 m4))
  have h43 := all c43 (by simp)
    ((((F.observe mark74 rest74 u4 m7).first.mul
      (F.observe mark64 rest64 u4 m6)).mul
      (F.observe mark54 rest54 u4 m5)).mul
      (F.exclude cut43 free43 u3 m4))
  have h52 := all c52 (by simp)
    (((F.observe mark75 rest75 u5 m7).first.mul
      (F.observe mark65 rest65 u5 m6)).mul
      (F.exclude cut52 free52 u2 m5))
  have h53 := all c53 (by simp)
    (((F.observe mark75 rest75 u5 m7).first.mul
      (F.observe mark65 rest65 u5 m6)).mul
      (F.exclude cut53 free53 u3 m5))
  have h54 := all c54 (by simp)
    (((F.observe mark75 rest75 u5 m7).first.mul
      (F.observe mark65 rest65 u5 m6)).mul
      (F.exclude cut54 free54 u4 m5))
  have h62 := all c62 (by simp)
    ((F.observe mark76 rest76 u6 m7).first.mul
      (F.exclude cut62 free62 u2 m6))
  have h63 := all c63 (by simp)
    ((F.observe mark76 rest76 u6 m7).first.mul
      (F.exclude cut63 free63 u3 m6))
  have h64 := all c64 (by simp)
    ((F.observe mark76 rest76 u6 m7).first.mul
      (F.exclude cut64 free64 u4 m6))
  have h65 := all c65 (by simp)
    ((F.observe mark76 rest76 u6 m7).first.mul
      (F.exclude cut65 free65 u5 m6))
  have h72 := all c72 (by simp)
    (F.exclude cut72 free72 u2 m7).first
  have h73 := all c73 (by simp)
    (F.exclude cut73 free73 u3 m7).first
  have h74 := all c74 (by simp)
    (F.exclude cut74 free74 u4 m7).first
  have h75 := all c75 (by simp)
    (F.exclude cut75 free75 u5 m7).first
  have h76 := all c76 (by simp)
    (F.exclude cut76 free76 u6 m7).first
  norm_num [fee] at h21 h32 h42 h43 h52 h53 h54 h62 h63 h64 h65 h72 h73 h74 h75 h76
  linarith only [pn, lp, ln, hi2, hi3, hi4, hi5, hi6, hi7, L2, L3, L4, L5, L6, L7, h21, h32, h42, h43,
      h52, h53, h54, h62, h63, h64, h65, h72, h73, h74, h75, h76, lo1, lo2, lo3, lo4, lo5, lo6, lo7, z32,
      b32.1, b32.2, z42, b42.1, b42.2, z43, b43.1, b43.2, z52, b52.1, b52.2, z53, b53.1, b53.2, z54,
      b54.1, b54.2, z62, b62.1, b62.2, z63, b63.1, b63.2, z64, b64.1, b64.2, z65, b65.1, b65.2, z72,
      b72.1, b72.2, z73, b73.1, b73.2, z74, b74.1, b74.2, z75, b75.1, b75.2, z76, b76.1, b76.2]

#print axioms profile7
end Bounds902.Sample
