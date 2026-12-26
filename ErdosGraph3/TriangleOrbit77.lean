import ErdosGraph3.TriangleChoose77

/-!
# From 445 candidates to 50 representatives

Only preservation of edges, the two final vertices and the
recolouring rule is required. All the maps used in the reduction
are tested against the graph. Each representative is a mask.
-/

namespace Bounds1013.Example
open Bounds1011

set_option maxRecDepth 20000
set_option maxHeartbeats 140000000

def perm (p : Fin 10) (i : V) : V :=
  Fin.ofNat 77 ((0x264b8f224ca8d01f3c7afe2c1890a1ae60b57b16ad99b464ddd3876e542954ad6244a993a33a6cc9a3888f213e8058d1430712264088f285ca982c143071024001040c24c971e546912624185161bd7d01e3f6ee1db974d5a326ccd73160b57a854a562b489d1a54c84f1f4480d1b3a64e142a60b172444793202c70d14302870c244000404203992e4c68f2a4428b061c47cf1fc07ae5bb874ed9b66ac9a305eb58ae52a15aa58991a44e94fa23c8109b3270e9a2c50a9730409921e4468c14385860a20389020018209325c6931e44a78f5f3f810614389157ae60c56b268d59b670e5dba6ea942c52ad1a64895399346ce1d3c7d021443058d1c2879124409952c60b940e144861008004020e64b932a4468efde407cf61c585062305ac572f66c9a366ae5db770e94ab50b15264e951a43864e9b348111f3c8468a1c2c6101e449922c60a152e18405121c083001014c971a44a931e1c289062bf7af1f4070edd3772c99b668d57ad5cc18aa58a15a946953a64880fa13c88e1a326ce95305ca161e40991243050b1a383890a203020800181992e447931a54187162427901ebf7ce9cb776e1a3266d5b2d5cc57b056a56285495226469cf204484f993a68e1b2e58a182a44790244c50b1c306880c24287060420005325ca8f1a4c87cfdec0790a24587058af5cb583666c9ab476ddd3970b152b50a53a4469929b3868e993e851203c3860b14349901e48898285cb15121c4050c10103000664b911a54792f603f78fa243831612d62bd82e68d5b3266e9c396eed5ac52a9425469d2263474e19368501e447c50e1834591244c7902e54b1430204860e14184020804c972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 >>> (7*(77*p.val+i.val))) % 128)

def rep (j : Fin 50) : ℕ :=
  (0x7188814000f008984018003498a0007008894000e20818600804349280080524928000f1089040006048094000e248086018083418a018043498800050288900090c34028008820818a008e008982008a008d020080c34128008152492000aa208502018883018a008e20818200a0c30128018443498000a8a0050a0085524900008f0089800180c341880188a1018a018c2101820185424980018e000982018d0209800580814082018e20018201aa20010201a8a1010a01c700088005aa20000201c5424880018f0009800588a1008205c0c1408005d1404000058e20008205c5404080058f00008005b0c100000f8f0000000f8e2000000 >>> (40*j.val)) % (2^40)

def code (z : Fin 445) : ℕ :=
  (0x2529625195291a6255a5694a6657a5c33094c341428318670c866090c20a4c7411020c4372cce3396150d8630c021300b2388e485020304620d423180c50d0223110309cc90e612098c80e213424b73a4e78650785e39b8633ba108418b63a0e686216b9636b92378cae98e1012c0e138211402108d6e2b9e308c63424d732154314cf348dc388c0011812249720044748a223c8527088450882511f524571108111c874445887970110c10010905c07544189150f4491c4891e401415104955d470455841c4081141410073251741111461483514553d525716257d0965d84926579465801e51361877459837d9e21e11261c7612118604985e0975dd17609e3c1ea17dc8951c573dd2771e277a7054a6293e45972487525f07c9e7c22a5a1599902d5c61b0802b0b02b664e466da06b1ad7c44563d92671a2622146219487c4583e1c84a2287a30479b09a91f365ad96ce43c5203acec3a22b265db2b620290b15b099291ed6a1198906016c6c1b53196de07b1eb7ac481500503c1c048220787023c4514862170480505f87e5e0c0ea265644b4717a06096e590926d3c4ac96d204b12b4ae5916e248822c8ae2b5651b581645b14a668561985314d5a028130285345826028d3968d334d9699a532688a24e1a64dd689a16398d66998d3565d39e5539cef358a6259e6735956759579da77bd8d2549d29e1589caf25926459665341557427054275bc0d1545d19c5549d2f1c1aa0c02d2a02d0b9b16c4ee394e56a4a93c42e0a5a9096650 >>> (10*z.val)) % 1024

def action (z : Fin 445) : Fin 10 := Fin.ofNat 10 (code z % 16)
def target (z : Fin 445) : Fin 50 := Fin.ofNat 50 (code z / 16)

theorem edge : ∀ p, ∀ i j, G.Adj i j → G.Adj (perm p i) (perm p j) := by decide +kernel

theorem fixed : ∀ p, perm p 75 = 75 ∧ perm p 76 = 76 := by decide +kernel

theorem small : ∀ p, ∀ s : Fin 5, ∃ t : Fin 5, perm p (old s.val) = old t.val := by
  decide +kernel

theorem reindex : ∀ p, ∀ i : Fin 40, 5 ≤ i.val →
    let v := (perm p (old i.val)).val
    5 ≤ v ∧ v < 40 ∧ perm p (old i.val) = old v ∧ perm p (copy i.val) = copy v := by
  decide +kernel

theorem coord : ∀ z, ∀ i : Fin 40, 5 ≤ i.val →
    (choices (perm (action z) (old i.val)).val).testBit z.val →
      (rep (target z)).testBit i.val = true := by decide +kernel

theorem rep_small : ∀ j, (rep j &&& Check.core) = rep j := by decide +kernel

theorem Normal.compose {c : Paint} (hc : Normal c) (p : Fin 10) : Normal (c ∘ perm p) := by
  refine ⟨fun i j h => hc.valid (edge p i j h), ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply,(fixed p).2] using hc.beta
  · simpa only [Function.comp_apply,(fixed p).1] using hc.alpha
  · intro s
    obtain ⟨t,ht⟩ := small p s
    simpa only [Function.comp_apply,ht] using hc.miss t

theorem representatives {c : Paint} (hc : Normal c) :
    ∃ (d : Paint) (j : Fin 50), Normal d ∧
      ∀ i, fibre d 4 i → (rep j).testBit i = true := by
  obtain ⟨z,hz⟩ := chosen hc
  let p := action z
  refine ⟨c ∘ perm p,target z,hc.compose p,?_⟩
  rintro i ⟨hi,hu,he⟩
  obtain ⟨h1,h2,h3,h4⟩ := reindex p ⟨i,hu⟩ hi
  refine coord z ⟨i,hu⟩ hi (hz _ h2 ⟨h1,h2,?_⟩)
  simp only [reduced, Function.comp_apply] at he
  change perm p (old i) = old (perm p (old i)).val at h3
  change perm p (copy i) = copy (perm p (old i)).val at h4
  let w := (perm p (old i)).val
  change perm p (old i) = old w at h3
  change perm p (copy i) = copy w at h4
  change reduced c w = 4
  rw [h4, h3] at he
  exact he

#print axioms representatives
end Bounds1013.Example
