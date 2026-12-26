import ErdosGraph3.SchutteRead
import ErdosGraph3.SchutteDepth4

/-!
# Simultaneous sampling at depth 5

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

private theorem x2Left : Endpoint 0.49347165673 (0.44942469861) (((256218337:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256218337 100000000 2 1 44543458723 19837184557 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49347165673 (0.44942469861) (((257265710:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 257265710 100000000 2 1 44135510527 20097453393 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.19414629185 (1.54049999601) (((566426140:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566426140 100000000 3 1 34526503524 49890016791 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.19414629185 (1.54049999601) (((566958710:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566958710 100000000 3 1 34432524848 49910153971 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Left : Endpoint 0.08816952348 (2.38408524407) (((1184807400:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1184807400 100000000 4 1 30042339953 60496941056 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Right : Endpoint 0.08816952348 (2.38408524407) (((1185019410:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1185019410 100000000 4 1 30024447506 60498590261 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Left : Endpoint 0.04265042183 (3.1332580441) (((2369614800:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2369614800 100000000 5 1 30042339953 65002989575 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Right : Endpoint 0.04265042183 (3.1332580441) (((2420566000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2420566000 100000000 5 1 27914941270 65095690490 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32290042 100000000 113041130052 38993692680
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap4 := Price.ofCert 16179641 100000000 182141646251 17649426053
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap5 := Price.ofCert 8093584 100000000 251409853697 8439934406
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63802868 100000000 44937204368 101619029683
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18886545 100000000 166672042222 20932133235
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16626571 100000000 179416810769 18184052452
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30976384 100000000 117194507829 37072147909
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33584609 100000000 109110228945 40924136421
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark42 := Price.ofCert 8617117 100000000 245141961203 9011200079
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest42 := Price.ofCert 8277273 100000000 249165661968 8639999666
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut42 := Price.ofCert 15734486 100000000 184931532205 17119749129
  (by decide) (by decide +kernel) (by decide +kernel)

private def free42 := Price.ofCert 16617928 100000000 179468807342 18173686378
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark43 := Price.ofCert 8602429 100000000 245312558076 8995128339
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest43 := Price.ofCert 8290725 100000000 249003276592 8654666682
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut43 := Price.ofCert 15733758 100000000 184936159092 17118885197
  (by decide) (by decide +kernel) (by decide +kernel)

private def free43 := Price.ofCert 16617185 100000000 179473278517 18172795303
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark52 := Price.ofCert 4159559 100000000 317976112696 4248545023
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest52 := Price.ofCert 4104130 100000000 319317640222 4190727073
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut52 := Price.ofCert 7969641 100000000 252953073813 8305167426
  (by decide) (by decide +kernel) (by decide +kernel)

private def free52 := Price.ofCert 8215770 100000000 249911470793 8572968963
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark53 := Price.ofCert 4159559 100000000 317976112696 4248545023
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest53 := Price.ofCert 4104130 100000000 319317640222 4190727073
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut53 := Price.ofCert 7969641 100000000 252953073813 8305167426
  (by decide) (by decide +kernel) (by decide +kernel)

private def free53 := Price.ofCert 8215770 100000000 249911470793 8572968963
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark54 := Price.ofCert 4158233 100000000 318007996158 4247161483
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest54 := Price.ofCert 4105402 100000000 319286651854 4192053521
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut54 := Price.ofCert 7969603 100000000 252953550624 8305126135
  (by decide) (by decide +kernel) (by decide +kernel)

private def free54 := Price.ofCert 8215731 100000000 249911945491 8572926472
  (by decide) (by decide +kernel) (by decide +kernel)

theorem depth5 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 1000000000000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    FloorAt G n 5 24.20566 := by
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
  obtain ⟨us,path,all⟩ := F.path_constraints (k := 4) T hn cap s5
    [c5, c4, c3, c21, c32, c42, c43, c52, c53, c54]
    (by simp [c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, single, bottom, Selector.paired, rates2, rates3, rates4]) (by simp)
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
  have lo5 := (depth4 T hn cap).double T s5
  have lo4 := depth4 T hn cap s4
  have lo3 := depth3 T hn cap s3
  have lo2 := depth2 T hn cap s2
  have lo1 := floor_one T s1
  have L5 := points (R := r5) x5Left x5Right (by norm_num) hn
    (by norm_num; linarith only [lo5]) (by norm_num; linarith only [hi5])
  have h5 := all c5 (by simp)
    (Charge.pad (i := 0) (F.plain cap5 m5))
  norm_num at h5
  have hi4 : (r4.card:ℝ) ≤ 11.8501941*n := by
    linarith only [L5,hi5,h5,pn]
  have L4 := points (R := r4) x4Left x4Right (by norm_num) hn
    (by norm_num; linarith only [lo4]) (by norm_num; linarith only [hi4])
  have h4 := all c4 (by simp)
    (Charge.pad (i := 1) (F.plain cap4 m4))
  norm_num at h4
  have hi3 : (r3.card:ℝ) ≤ 5.6695871*n := by
    linarith only [L4,hi4,h4,pn]
  have L3 := points (R := r3) x3Left x3Right (by norm_num) hn
    (by norm_num; linarith only [lo3]) (by norm_num; linarith only [hi3])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 2) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5726571*n := by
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
  linarith only [pn, hi5, L2, L3, L4, L5, h21, h32, h42, h43, h52, h53, h54, lo1, lo2, lo3, lo4, z32, b32.1, b32.2, z42, b42.1, b42.2, z43, b43.1, b43.2, z52, b52.1, b52.2, z53, b53.1, b53.2, z54, b54.1, b54.2]

#print axioms depth5
end Bounds902.Sample
