import ErdosGraph3.SchutteRead
import ErdosGraph3.SchutteDepth5

/-!
# Simultaneous sampling at depth 6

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

private theorem x2Left : Endpoint 0.49345534816 (0.44946648627) (((256218337:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256218337 100000000 2 1 44543458723 19837184557 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49345534816 (0.44946648627) (((257278860:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 257278860 100000000 2 1 44130399211 20100703372 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.19414135331 (1.54052797391) (((566426140:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566426140 100000000 3 1 34526503524 49890016791 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.19414135331 (1.54052797391) (((566984870:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566984870 100000000 3 1 34427910861 49911142036 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Left : Endpoint 0.08816751877 (2.38410900617) (((1184807400:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1184807400 100000000 4 1 30042339953 60496941056 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Right : Endpoint 0.08816751877 (2.38410900617) (((1185071670:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1185071670 100000000 4 1 30020037549 60498996691 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Left : Endpoint 0.04218939245 (3.14441758578) (((2420566000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2420566000 100000000 5 1 27914941270 65095690490 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Right : Endpoint 0.04218939245 (3.14441758578) (((2420670510:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2420670510 100000000 5 1 27910623778 65095876539 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x6Left : Endpoint 0.02076348 (3.86414616065) (((4841132000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 4841132000 100000000 6 1 27914941270 67227452866 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x6Right : Endpoint 0.02076348 (3.86414616065) (((4891599000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 4891599000 100000000 6 1 26877874648 67249211285 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32288686 100000000 113045329577 38991690040
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap4 := Price.ofCert 16178957 100000000 182145873875 17648610025
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap5 := Price.ofCert 8093242 100000000 251414079355 8439562289
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap6 := Price.ofCert 4047062 100000000 320717900024 4131234390
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63802628 100000000 44937580528 101618366649
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18886439 100000000 166672603470 20932002554
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16626511 100000000 179417171637 18183980487
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30976209 100000000 117195072777 37071894373
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33584312 100000000 109111113283 40923689237
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark42 := Price.ofCert 8617052 100000000 245142715518 9011128950
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest42 := Price.ofCert 8277211 100000000 249166411010 8639932071
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut42 := Price.ofCert 15734368 100000000 184932282153 17119609095
  (by decide) (by decide +kernel) (by decide +kernel)

private def free42 := Price.ofCert 16617707 100000000 179470137240 18173421333
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark43 := Price.ofCert 8602348 100000000 245313499675 8995039715
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest43 := Price.ofCert 8290679 100000000 249003831430 8654616523
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut43 := Price.ofCert 15733639 100000000 184936915430 17118743978
  (by decide) (by decide +kernel) (by decide +kernel)

private def free43 := Price.ofCert 16616964 100000000 179474608474 18172530260
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark52 := Price.ofCert 4159566 100000000 317975944410 4248552327
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest52 := Price.ofCert 4104042 100000000 319319784427 4190635307
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut52 := Price.ofCert 7969654 100000000 252952910694 8305181552
  (by decide) (by decide +kernel) (by decide +kernel)

private def free52 := Price.ofCert 8215548 100000000 249914172950 8572727091
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark53 := Price.ofCert 4159566 100000000 317975944410 4248552327
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest53 := Price.ofCert 4104042 100000000 319319784427 4190635307
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut53 := Price.ofCert 7969654 100000000 252952910694 8305181552
  (by decide) (by decide +kernel) (by decide +kernel)

private def free53 := Price.ofCert 8215548 100000000 249914172950 8572727091
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark54 := Price.ofCert 4158221 100000000 318008284743 4247148962
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest54 := Price.ofCert 4105331 100000000 319288381298 4191979481
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut54 := Price.ofCert 7969615 100000000 252953400052 8305139174
  (by decide) (by decide +kernel) (by decide +kernel)

private def free54 := Price.ofCert 8215509 100000000 249914647660 8572684600
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark62 := Price.ofCert 2049473 100000000 388758749907 2070766133
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest62 := Price.ofCert 2039269 100000000 389257877570 2060349172
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut62 := Price.ofCert 4014444 100000000 321527132889 4097246419
  (by decide) (by decide +kernel) (by decide +kernel)

private def free62 := Price.ofCert 4079413 100000000 319921708049 4164955562
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark63 := Price.ofCert 2049473 100000000 388758749907 2070766133
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest63 := Price.ofCert 2039269 100000000 389257877570 2060349172
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut63 := Price.ofCert 4014444 100000000 321527132889 4097246419
  (by decide) (by decide +kernel) (by decide +kernel)

private def free63 := Price.ofCert 4079413 100000000 319921708049 4164955562
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark64 := Price.ofCert 2049473 100000000 388758749907 2070766133
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest64 := Price.ofCert 2039269 100000000 389257877570 2060349172
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut64 := Price.ofCert 4014444 100000000 321527132889 4097246419
  (by decide) (by decide +kernel) (by decide +kernel)

private def free64 := Price.ofCert 4079413 100000000 319921708049 4164955562
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark65 := Price.ofCert 2049351 100000000 388764702834 2070641580
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest65 := Price.ofCert 2039388 100000000 389252042316 2060470649
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut65 := Price.ofCert 4014442 100000000 321527182709 4097244335
  (by decide) (by decide +kernel) (by decide +kernel)

private def free65 := Price.ofCert 4079411 100000000 319921757075 4164953477
  (by decide) (by decide +kernel) (by decide +kernel)

theorem depth6 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 1000000000000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    FloorAt G n 6 48.91599 := by
  classical
  intro r6 s6
  by_contra! hi6
  let F := selector T (by omega)
  let c6 := single V 0 cap6.rate
  let c5 := single V 1 cap5.rate
  let c4 := single V 2 cap4.rate
  let c3 := single V 3 cap3.rate
  let rates2 := [(mark32.rate,rest32.rate), (mark42.rate,rest42.rate), (mark52.rate,rest52.rate), (mark62.rate,rest62.rate)]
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
  obtain ⟨us,path,all⟩ := F.path_constraints (k := 5) T hn cap s6
    [c6, c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, c62, c63, c64, c65]
    (by simp [c6, c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, c62, c63, c64, c65, single, bottom, Selector.paired, rates2, rates3, rates4, rates5]) (by simp)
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
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lo6 := (depth5 T hn cap).double T s6
  have lo5 := depth5 T hn cap s5
  have lo4 := depth4 T hn cap s4
  have lo3 := depth3 T hn cap s3
  have lo2 := depth2 T hn cap s2
  have lo1 := floor_one T s1
  have L6 := points (R := r6) x6Left x6Right (by norm_num) hn
    (by norm_num; linarith only [lo6]) (by norm_num; linarith only [hi6])
  have h6 := all c6 (by simp)
    (Charge.pad (i := 0) (F.plain cap6 m6))
  norm_num at h6
  have hi5 : (r5.card:ℝ) ≤ 24.2067051*n := by
    linarith only [L6,hi6,h6,pn]
  have L5 := points (R := r5) x5Left x5Right (by norm_num) hn
    (by norm_num; linarith only [lo5]) (by norm_num; linarith only [hi5])
  have h5 := all c5 (by simp)
    (Charge.pad (i := 1) (F.plain cap5 m5))
  norm_num at h5
  have hi4 : (r4.card:ℝ) ≤ 11.8507167*n := by
    linarith only [L5,hi5,h5,pn]
  have L4 := points (R := r4) x4Left x4Right (by norm_num) hn
    (by norm_num; linarith only [lo4]) (by norm_num; linarith only [hi4])
  have h4 := all c4 (by simp)
    (Charge.pad (i := 2) (F.plain cap4 m4))
  norm_num at h4
  have hi3 : (r3.card:ℝ) ≤ 5.6698487*n := by
    linarith only [L4,hi4,h4,pn]
  have L3 := points (R := r3) x3Left x3Right (by norm_num) hn
    (by norm_num; linarith only [lo3]) (by norm_num; linarith only [hi3])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 3) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5727886*n := by
    linarith only [L3,hi3,h3,pn]
  have L2 := points (R := r2) x2Left x2Right (by norm_num) hn
    (by norm_num; linarith only [lo2]) (by norm_num; linarith only [hi2])
  have z32 := depth2 T hn cap (F.step s3 u2)
  have b32 := F.box m3 u2
  have z42 := depth3 T hn cap (F.step s4 u2)
  have b42 := F.box m4 u2
  have z43 := depth3 T hn cap (F.step s4 u3)
  have b43 := F.box m4 u3
  have z52 := depth4 T hn cap (F.step s5 u2)
  have b52 := F.box m5 u2
  have z53 := depth4 T hn cap (F.step s5 u3)
  have b53 := F.box m5 u3
  have z54 := depth4 T hn cap (F.step s5 u4)
  have b54 := F.box m5 u4
  have z62 := depth5 T hn cap (F.step s6 u2)
  have b62 := F.box m6 u2
  have z63 := depth5 T hn cap (F.step s6 u3)
  have b63 := F.box m6 u3
  have z64 := depth5 T hn cap (F.step s6 u4)
  have b64 := F.box m6 u4
  have z65 := depth5 T hn cap (F.step s6 u5)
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
  linarith only [pn, hi6, L2, L3, L4, L5, L6, h21, h32, h42, h43, h52, h53, h54, h62, h63, h64, h65, lo1, lo2, lo3, lo4, lo5, z32, b32.1, b32.2, z42, b42.1, b42.2, z43, b43.1, b43.2, z52, b52.1, b52.2, z53, b53.1, b53.2, z54, b54.1, b54.2, z62, b62.1, b62.2, z63, b63.1, b63.2, z64, b64.1, b64.2, z65, b65.1, b65.2]

#print axioms depth6
end Bounds902.Sample
