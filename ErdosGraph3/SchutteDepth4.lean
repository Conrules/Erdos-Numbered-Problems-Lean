import ErdosGraph3.SchutteRead
import ErdosGraph3.SchutteDepth3

/-!
# Simultaneous sampling at depth 4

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

private theorem x2Left : Endpoint 0.49353777439 (0.44925529304) (((256218337:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256218337 100000000 2 1 44543458723 19837184557 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49353777439 (0.44925529304) (((257212410:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 257212410 100000000 2 1 44156230553 20084275989 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.19416634846 (1.54038639013) (((566426140:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566426140 100000000 3 1 34526503524 49890016791 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.19416634846 (1.54038639013) (((566852600:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566852600 100000000 3 1 34451242248 49906145153 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Left : Endpoint 0.09026293621 (2.35928233513) (((1132852280:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1132852280 100000000 4 1 34526503524 60073276550 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Right : Endpoint 0.09026293621 (2.35928233513) (((1184807400:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1184807400 100000000 4 1 30042339953 60496941056 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32295549 100000000 113024076713 39001826231
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap4 := Price.ofCert 16182413 100000000 182124515076 17652733180
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63804725 100000000 44934293883 101624160055
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18887385 100000000 166667594711 20933168827
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16627017 100000000 179414128351 18184587396
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30977761 100000000 117190062606 37074142899
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33586857 100000000 109103535627 40927521236
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark42 := Price.ofCert 8616975 100000000 245143609099 9011044689
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest42 := Price.ofCert 8278253 100000000 249153823021 8641068109
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut42 := Price.ofCert 15734227 100000000 184933178285 17119441768
  (by decide) (by decide +kernel) (by decide +kernel)

private def free42 := Price.ofCert 16620468 100000000 179453523813 18176732642
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark43 := Price.ofCert 8602417 100000000 245312697572 8995115209
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest43 := Price.ofCert 8291588 100000000 248992867911 8655607703
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut43 := Price.ofCert 15733504 100000000 184937773468 17118583772
  (by decide) (by decide +kernel) (by decide +kernel)

private def free43 := Price.ofCert 16619729 100000000 179457970236 18175846338
  (by decide) (by decide +kernel) (by decide +kernel)

theorem depth4 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 1000000000000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    FloorAt G n 4 11.848074 := by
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
  obtain ⟨us,path,all⟩ := F.path_constraints (k := 3) T hn cap s4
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
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lo4 := (depth3 T hn cap).double T s4
  have lo3 := depth3 T hn cap s3
  have lo2 := depth2 T hn cap s2
  have lo1 := floor_one T s1
  have L4 := points (R := r4) x4Left x4Right (by norm_num) hn
    (by norm_num; linarith only [lo4]) (by norm_num; linarith only [hi4])
  have h4 := all c4 (by simp)
    (Charge.pad (i := 0) (F.plain cap4 m4))
  norm_num at h4
  have hi3 : (r3.card:ℝ) ≤ 5.668526*n := by
    linarith only [L4,hi4,h4,pn]
  have L3 := points (R := r3) x3Left x3Right (by norm_num) hn
    (by norm_num; linarith only [lo3]) (by norm_num; linarith only [hi3])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 1) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5721241*n := by
    linarith only [L3,hi3,h3,pn]
  have L2 := points (R := r2) x2Left x2Right (by norm_num) hn
    (by norm_num; linarith only [lo2]) (by norm_num; linarith only [hi2])
  have z32 := depth2 T hn cap (F.step s3 u2)
  have b32 := F.box m3 u2
  have z42 := depth3 T hn cap (F.step s4 u2)
  have b42 := F.box m4 u2
  have z43 := depth3 T hn cap (F.step s4 u3)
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
  linarith only [pn, hi4, L2, L3, L4, h21, h32, h42, h43, lo1, lo2, lo3, z32, b32.1, b32.2, z42, b42.1, b42.2, z43, b43.1, b43.2]

#print axioms depth4
end Bounds902.Sample
