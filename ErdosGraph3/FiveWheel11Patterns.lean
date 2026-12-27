import ErdosGraph3.FiveWheel11Table
import ErdosGraph3.FiveElevenSplit

/-!
# Pointwise certificate for Wheel11 on all ten edges

Each declaration checks all continuations of its prefix using only
kernel reduction. The final theorem combines the entire list.
-/

namespace Bounds811.Five.Wheel11
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

private theorem p000000 : data.part6 factor 0 0 0 0 0 0 = true := by decide +kernel
private theorem p000001 : data.part6 factor 0 0 0 0 0 1 = true := by decide +kernel
private theorem p000010 : data.part6 factor 0 0 0 0 1 0 = true := by decide +kernel
private theorem p000011 : data.part6 factor 0 0 0 0 1 1 = true := by decide +kernel
private theorem p000012 : data.part6 factor 0 0 0 0 1 2 = true := by decide +kernel
private theorem p000100 : data.part6 factor 0 0 0 1 0 0 = true := by decide +kernel
private theorem p000101 : data.part6 factor 0 0 0 1 0 1 = true := by decide +kernel
private theorem p000102 : data.part6 factor 0 0 0 1 0 2 = true := by decide +kernel
private theorem p000110 : data.part6 factor 0 0 0 1 1 0 = true := by decide +kernel
private theorem p000111 : data.part6 factor 0 0 0 1 1 1 = true := by decide +kernel
private theorem p000112 : data.part6 factor 0 0 0 1 1 2 = true := by decide +kernel
private theorem p000120 : data.part6 factor 0 0 0 1 2 0 = true := by decide +kernel
private theorem p000121 : data.part6 factor 0 0 0 1 2 1 = true := by decide +kernel
private theorem p000122 : data.part6 factor 0 0 0 1 2 2 = true := by decide +kernel
private theorem p000123 : data.part6 factor 0 0 0 1 2 3 = true := by decide +kernel
private theorem p001000 : data.part6 factor 0 0 1 0 0 0 = true := by decide +kernel
private theorem p001001 : data.part6 factor 0 0 1 0 0 1 = true := by decide +kernel
private theorem p001002 : data.part6 factor 0 0 1 0 0 2 = true := by decide +kernel
private theorem p001010 : data.part6 factor 0 0 1 0 1 0 = true := by decide +kernel
private theorem p001011 : data.part6 factor 0 0 1 0 1 1 = true := by decide +kernel
private theorem p001012 : data.part6 factor 0 0 1 0 1 2 = true := by decide +kernel
private theorem p001020 : data.part6 factor 0 0 1 0 2 0 = true := by decide +kernel
private theorem p001021 : data.part6 factor 0 0 1 0 2 1 = true := by decide +kernel
private theorem p001022 : data.part6 factor 0 0 1 0 2 2 = true := by decide +kernel
private theorem p001023 : data.part6 factor 0 0 1 0 2 3 = true := by decide +kernel
private theorem p001100 : data.part6 factor 0 0 1 1 0 0 = true := by decide +kernel
private theorem p001101 : data.part6 factor 0 0 1 1 0 1 = true := by decide +kernel
private theorem p001102 : data.part6 factor 0 0 1 1 0 2 = true := by decide +kernel
private theorem p001110 : data.part6 factor 0 0 1 1 1 0 = true := by decide +kernel
private theorem p001111 : data.part6 factor 0 0 1 1 1 1 = true := by decide +kernel
private theorem p001112 : data.part6 factor 0 0 1 1 1 2 = true := by decide +kernel
private theorem p001120 : data.part6 factor 0 0 1 1 2 0 = true := by decide +kernel
private theorem p001121 : data.part6 factor 0 0 1 1 2 1 = true := by decide +kernel
private theorem p001122 : data.part6 factor 0 0 1 1 2 2 = true := by decide +kernel
private theorem p001123 : data.part6 factor 0 0 1 1 2 3 = true := by decide +kernel
private theorem p001200 : data.part6 factor 0 0 1 2 0 0 = true := by decide +kernel
private theorem p001201 : data.part6 factor 0 0 1 2 0 1 = true := by decide +kernel
private theorem p001202 : data.part6 factor 0 0 1 2 0 2 = true := by decide +kernel
private theorem p001203 : data.part6 factor 0 0 1 2 0 3 = true := by decide +kernel
private theorem p001210 : data.part6 factor 0 0 1 2 1 0 = true := by decide +kernel
private theorem p001211 : data.part6 factor 0 0 1 2 1 1 = true := by decide +kernel
private theorem p001212 : data.part6 factor 0 0 1 2 1 2 = true := by decide +kernel
private theorem p001213 : data.part6 factor 0 0 1 2 1 3 = true := by decide +kernel
private theorem p001220 : data.part6 factor 0 0 1 2 2 0 = true := by decide +kernel
private theorem p001221 : data.part6 factor 0 0 1 2 2 1 = true := by decide +kernel
private theorem p001222 : data.part6 factor 0 0 1 2 2 2 = true := by decide +kernel
private theorem p001223 : data.part6 factor 0 0 1 2 2 3 = true := by decide +kernel
private theorem p001230 : data.part6 factor 0 0 1 2 3 0 = true := by decide +kernel
private theorem p001231 : data.part6 factor 0 0 1 2 3 1 = true := by decide +kernel
private theorem p001232 : data.part6 factor 0 0 1 2 3 2 = true := by decide +kernel
private theorem p001233 : data.part6 factor 0 0 1 2 3 3 = true := by decide +kernel
private theorem p001234 : data.part6 factor 0 0 1 2 3 4 = true := by decide +kernel
private theorem p010000 : data.part6 factor 0 1 0 0 0 0 = true := by decide +kernel
private theorem p010001 : data.part6 factor 0 1 0 0 0 1 = true := by decide +kernel
private theorem p010002 : data.part6 factor 0 1 0 0 0 2 = true := by decide +kernel
private theorem p010010 : data.part6 factor 0 1 0 0 1 0 = true := by decide +kernel
private theorem p010011 : data.part6 factor 0 1 0 0 1 1 = true := by decide +kernel
private theorem p010012 : data.part6 factor 0 1 0 0 1 2 = true := by decide +kernel
private theorem p010020 : data.part6 factor 0 1 0 0 2 0 = true := by decide +kernel
private theorem p010021 : data.part6 factor 0 1 0 0 2 1 = true := by decide +kernel
private theorem p010022 : data.part6 factor 0 1 0 0 2 2 = true := by decide +kernel
private theorem p010023 : data.part6 factor 0 1 0 0 2 3 = true := by decide +kernel
private theorem p010100 : data.part6 factor 0 1 0 1 0 0 = true := by decide +kernel
private theorem p010101 : data.part6 factor 0 1 0 1 0 1 = true := by decide +kernel
private theorem p010102 : data.part6 factor 0 1 0 1 0 2 = true := by decide +kernel
private theorem p010110 : data.part6 factor 0 1 0 1 1 0 = true := by decide +kernel
private theorem p010111 : data.part6 factor 0 1 0 1 1 1 = true := by decide +kernel
private theorem p010112 : data.part6 factor 0 1 0 1 1 2 = true := by decide +kernel
private theorem p010120 : data.part6 factor 0 1 0 1 2 0 = true := by decide +kernel
private theorem p010121 : data.part6 factor 0 1 0 1 2 1 = true := by decide +kernel
private theorem p010122 : data.part6 factor 0 1 0 1 2 2 = true := by decide +kernel
private theorem p010123 : data.part6 factor 0 1 0 1 2 3 = true := by decide +kernel
private theorem p010200 : data.part6 factor 0 1 0 2 0 0 = true := by decide +kernel
private theorem p010201 : data.part6 factor 0 1 0 2 0 1 = true := by decide +kernel
private theorem p010202 : data.part6 factor 0 1 0 2 0 2 = true := by decide +kernel
private theorem p010203 : data.part6 factor 0 1 0 2 0 3 = true := by decide +kernel
private theorem p010210 : data.part6 factor 0 1 0 2 1 0 = true := by decide +kernel
private theorem p010211 : data.part6 factor 0 1 0 2 1 1 = true := by decide +kernel
private theorem p010212 : data.part6 factor 0 1 0 2 1 2 = true := by decide +kernel
private theorem p010213 : data.part6 factor 0 1 0 2 1 3 = true := by decide +kernel
private theorem p010220 : data.part6 factor 0 1 0 2 2 0 = true := by decide +kernel
private theorem p010221 : data.part6 factor 0 1 0 2 2 1 = true := by decide +kernel
private theorem p010222 : data.part6 factor 0 1 0 2 2 2 = true := by decide +kernel
private theorem p010223 : data.part6 factor 0 1 0 2 2 3 = true := by decide +kernel
private theorem p010230 : data.part6 factor 0 1 0 2 3 0 = true := by decide +kernel
private theorem p010231 : data.part6 factor 0 1 0 2 3 1 = true := by decide +kernel
private theorem p010232 : data.part6 factor 0 1 0 2 3 2 = true := by decide +kernel
private theorem p010233 : data.part6 factor 0 1 0 2 3 3 = true := by decide +kernel
private theorem p010234 : data.part6 factor 0 1 0 2 3 4 = true := by decide +kernel
private theorem p011000 : data.part6 factor 0 1 1 0 0 0 = true := by decide +kernel
private theorem p011001 : data.part6 factor 0 1 1 0 0 1 = true := by decide +kernel
private theorem p011002 : data.part6 factor 0 1 1 0 0 2 = true := by decide +kernel
private theorem p011010 : data.part6 factor 0 1 1 0 1 0 = true := by decide +kernel
private theorem p011011 : data.part6 factor 0 1 1 0 1 1 = true := by decide +kernel
private theorem p011012 : data.part6 factor 0 1 1 0 1 2 = true := by decide +kernel
private theorem p011020 : data.part6 factor 0 1 1 0 2 0 = true := by decide +kernel
private theorem p011021 : data.part6 factor 0 1 1 0 2 1 = true := by decide +kernel
private theorem p011022 : data.part6 factor 0 1 1 0 2 2 = true := by decide +kernel
private theorem p011023 : data.part6 factor 0 1 1 0 2 3 = true := by decide +kernel
private theorem p011100 : data.part6 factor 0 1 1 1 0 0 = true := by decide +kernel
private theorem p011101 : data.part6 factor 0 1 1 1 0 1 = true := by decide +kernel
private theorem p011102 : data.part6 factor 0 1 1 1 0 2 = true := by decide +kernel
private theorem p011110 : data.part6 factor 0 1 1 1 1 0 = true := by decide +kernel
private theorem p011111 : data.part6 factor 0 1 1 1 1 1 = true := by decide +kernel
private theorem p011112 : data.part6 factor 0 1 1 1 1 2 = true := by decide +kernel
private theorem p011120 : data.part6 factor 0 1 1 1 2 0 = true := by decide +kernel
private theorem p011121 : data.part6 factor 0 1 1 1 2 1 = true := by decide +kernel
private theorem p011122 : data.part6 factor 0 1 1 1 2 2 = true := by decide +kernel
private theorem p011123 : data.part6 factor 0 1 1 1 2 3 = true := by decide +kernel
private theorem p011200 : data.part6 factor 0 1 1 2 0 0 = true := by decide +kernel
private theorem p011201 : data.part6 factor 0 1 1 2 0 1 = true := by decide +kernel
private theorem p011202 : data.part6 factor 0 1 1 2 0 2 = true := by decide +kernel
private theorem p011203 : data.part6 factor 0 1 1 2 0 3 = true := by decide +kernel
private theorem p011210 : data.part6 factor 0 1 1 2 1 0 = true := by decide +kernel
private theorem p011211 : data.part6 factor 0 1 1 2 1 1 = true := by decide +kernel
private theorem p011212 : data.part6 factor 0 1 1 2 1 2 = true := by decide +kernel
private theorem p011213 : data.part6 factor 0 1 1 2 1 3 = true := by decide +kernel
private theorem p011220 : data.part6 factor 0 1 1 2 2 0 = true := by decide +kernel
private theorem p011221 : data.part6 factor 0 1 1 2 2 1 = true := by decide +kernel
private theorem p011222 : data.part6 factor 0 1 1 2 2 2 = true := by decide +kernel
private theorem p011223 : data.part6 factor 0 1 1 2 2 3 = true := by decide +kernel
private theorem p011230 : data.part6 factor 0 1 1 2 3 0 = true := by decide +kernel
private theorem p011231 : data.part6 factor 0 1 1 2 3 1 = true := by decide +kernel
private theorem p011232 : data.part6 factor 0 1 1 2 3 2 = true := by decide +kernel
private theorem p011233 : data.part6 factor 0 1 1 2 3 3 = true := by decide +kernel
private theorem p011234 : data.part6 factor 0 1 1 2 3 4 = true := by decide +kernel
private theorem p012000 : data.part6 factor 0 1 2 0 0 0 = true := by decide +kernel
private theorem p012001 : data.part6 factor 0 1 2 0 0 1 = true := by decide +kernel
private theorem p012002 : data.part6 factor 0 1 2 0 0 2 = true := by decide +kernel
private theorem p012003 : data.part6 factor 0 1 2 0 0 3 = true := by decide +kernel
private theorem p012010 : data.part6 factor 0 1 2 0 1 0 = true := by decide +kernel
private theorem p012011 : data.part6 factor 0 1 2 0 1 1 = true := by decide +kernel
private theorem p012012 : data.part6 factor 0 1 2 0 1 2 = true := by decide +kernel
private theorem p012013 : data.part6 factor 0 1 2 0 1 3 = true := by decide +kernel
private theorem p012020 : data.part6 factor 0 1 2 0 2 0 = true := by decide +kernel
private theorem p012021 : data.part6 factor 0 1 2 0 2 1 = true := by decide +kernel
private theorem p012022 : data.part6 factor 0 1 2 0 2 2 = true := by decide +kernel
private theorem p012023 : data.part6 factor 0 1 2 0 2 3 = true := by decide +kernel
private theorem p012030 : data.part6 factor 0 1 2 0 3 0 = true := by decide +kernel
private theorem p012031 : data.part6 factor 0 1 2 0 3 1 = true := by decide +kernel
private theorem p012032 : data.part6 factor 0 1 2 0 3 2 = true := by decide +kernel
private theorem p012033 : data.part6 factor 0 1 2 0 3 3 = true := by decide +kernel
private theorem p012034 : data.part6 factor 0 1 2 0 3 4 = true := by decide +kernel
private theorem p012100 : data.part6 factor 0 1 2 1 0 0 = true := by decide +kernel
private theorem p012101 : data.part6 factor 0 1 2 1 0 1 = true := by decide +kernel
private theorem p012102 : data.part6 factor 0 1 2 1 0 2 = true := by decide +kernel
private theorem p012103 : data.part6 factor 0 1 2 1 0 3 = true := by decide +kernel
private theorem p012110 : data.part6 factor 0 1 2 1 1 0 = true := by decide +kernel
private theorem p012111 : data.part6 factor 0 1 2 1 1 1 = true := by decide +kernel
private theorem p012112 : data.part6 factor 0 1 2 1 1 2 = true := by decide +kernel
private theorem p012113 : data.part6 factor 0 1 2 1 1 3 = true := by decide +kernel
private theorem p012120 : data.part6 factor 0 1 2 1 2 0 = true := by decide +kernel
private theorem p012121 : data.part6 factor 0 1 2 1 2 1 = true := by decide +kernel
private theorem p012122 : data.part6 factor 0 1 2 1 2 2 = true := by decide +kernel
private theorem p012123 : data.part6 factor 0 1 2 1 2 3 = true := by decide +kernel
private theorem p012130 : data.part6 factor 0 1 2 1 3 0 = true := by decide +kernel
private theorem p012131 : data.part6 factor 0 1 2 1 3 1 = true := by decide +kernel
private theorem p012132 : data.part6 factor 0 1 2 1 3 2 = true := by decide +kernel
private theorem p012133 : data.part6 factor 0 1 2 1 3 3 = true := by decide +kernel
private theorem p012134 : data.part6 factor 0 1 2 1 3 4 = true := by decide +kernel
private theorem p012200 : data.part6 factor 0 1 2 2 0 0 = true := by decide +kernel
private theorem p012201 : data.part6 factor 0 1 2 2 0 1 = true := by decide +kernel
private theorem p012202 : data.part6 factor 0 1 2 2 0 2 = true := by decide +kernel
private theorem p012203 : data.part6 factor 0 1 2 2 0 3 = true := by decide +kernel
private theorem p012210 : data.part6 factor 0 1 2 2 1 0 = true := by decide +kernel
private theorem p012211 : data.part6 factor 0 1 2 2 1 1 = true := by decide +kernel
private theorem p012212 : data.part6 factor 0 1 2 2 1 2 = true := by decide +kernel
private theorem p012213 : data.part6 factor 0 1 2 2 1 3 = true := by decide +kernel
private theorem p012220 : data.part6 factor 0 1 2 2 2 0 = true := by decide +kernel
private theorem p012221 : data.part6 factor 0 1 2 2 2 1 = true := by decide +kernel
private theorem p012222 : data.part6 factor 0 1 2 2 2 2 = true := by decide +kernel
private theorem p012223 : data.part6 factor 0 1 2 2 2 3 = true := by decide +kernel
private theorem p012230 : data.part6 factor 0 1 2 2 3 0 = true := by decide +kernel
private theorem p012231 : data.part6 factor 0 1 2 2 3 1 = true := by decide +kernel
private theorem p012232 : data.part6 factor 0 1 2 2 3 2 = true := by decide +kernel
private theorem p012233 : data.part6 factor 0 1 2 2 3 3 = true := by decide +kernel
private theorem p012234 : data.part6 factor 0 1 2 2 3 4 = true := by decide +kernel
private theorem p012300 : data.part6 factor 0 1 2 3 0 0 = true := by decide +kernel
private theorem p012301 : data.part6 factor 0 1 2 3 0 1 = true := by decide +kernel
private theorem p012302 : data.part6 factor 0 1 2 3 0 2 = true := by decide +kernel
private theorem p012303 : data.part6 factor 0 1 2 3 0 3 = true := by decide +kernel
private theorem p012304 : data.part6 factor 0 1 2 3 0 4 = true := by decide +kernel
private theorem p012310 : data.part6 factor 0 1 2 3 1 0 = true := by decide +kernel
private theorem p012311 : data.part6 factor 0 1 2 3 1 1 = true := by decide +kernel
private theorem p012312 : data.part6 factor 0 1 2 3 1 2 = true := by decide +kernel
private theorem p012313 : data.part6 factor 0 1 2 3 1 3 = true := by decide +kernel
private theorem p012314 : data.part6 factor 0 1 2 3 1 4 = true := by decide +kernel
private theorem p012320 : data.part6 factor 0 1 2 3 2 0 = true := by decide +kernel
private theorem p012321 : data.part6 factor 0 1 2 3 2 1 = true := by decide +kernel
private theorem p012322 : data.part6 factor 0 1 2 3 2 2 = true := by decide +kernel
private theorem p012323 : data.part6 factor 0 1 2 3 2 3 = true := by decide +kernel
private theorem p012324 : data.part6 factor 0 1 2 3 2 4 = true := by decide +kernel
private theorem p012330 : data.part6 factor 0 1 2 3 3 0 = true := by decide +kernel
private theorem p012331 : data.part6 factor 0 1 2 3 3 1 = true := by decide +kernel
private theorem p012332 : data.part6 factor 0 1 2 3 3 2 = true := by decide +kernel
private theorem p012333 : data.part6 factor 0 1 2 3 3 3 = true := by decide +kernel
private theorem p012334 : data.part6 factor 0 1 2 3 3 4 = true := by decide +kernel
private theorem p012340 : data.part6 factor 0 1 2 3 4 0 = true := by decide +kernel
private theorem p012341 : data.part6 factor 0 1 2 3 4 1 = true := by decide +kernel
private theorem p012342 : data.part6 factor 0 1 2 3 4 2 = true := by decide +kernel
private theorem p012343 : data.part6 factor 0 1 2 3 4 3 = true := by decide +kernel
private theorem p012344 : data.part6 factor 0 1 2 3 4 4 = true := by decide +kernel
private theorem p012345 : data.part6 factor 0 1 2 3 4 5 = true := by decide +kernel

theorem patterns : Atlas.batch6 (data.part6 factor) = true :=
  Eleven.cover6 (data.part6 factor)
    p000000 p000001 p000010 p000011 p000012 p000100 p000101 p000102
    p000110 p000111 p000112 p000120 p000121 p000122 p000123 p001000
    p001001 p001002 p001010 p001011 p001012 p001020 p001021 p001022
    p001023 p001100 p001101 p001102 p001110 p001111 p001112 p001120
    p001121 p001122 p001123 p001200 p001201 p001202 p001203 p001210
    p001211 p001212 p001213 p001220 p001221 p001222 p001223 p001230
    p001231 p001232 p001233 p001234 p010000 p010001 p010002 p010010
    p010011 p010012 p010020 p010021 p010022 p010023 p010100 p010101
    p010102 p010110 p010111 p010112 p010120 p010121 p010122 p010123
    p010200 p010201 p010202 p010203 p010210 p010211 p010212 p010213
    p010220 p010221 p010222 p010223 p010230 p010231 p010232 p010233
    p010234 p011000 p011001 p011002 p011010 p011011 p011012 p011020
    p011021 p011022 p011023 p011100 p011101 p011102 p011110 p011111
    p011112 p011120 p011121 p011122 p011123 p011200 p011201 p011202
    p011203 p011210 p011211 p011212 p011213 p011220 p011221 p011222
    p011223 p011230 p011231 p011232 p011233 p011234 p012000 p012001
    p012002 p012003 p012010 p012011 p012012 p012013 p012020 p012021
    p012022 p012023 p012030 p012031 p012032 p012033 p012034 p012100
    p012101 p012102 p012103 p012110 p012111 p012112 p012113 p012120
    p012121 p012122 p012123 p012130 p012131 p012132 p012133 p012134
    p012200 p012201 p012202 p012203 p012210 p012211 p012212 p012213
    p012220 p012221 p012222 p012223 p012230 p012231 p012232 p012233
    p012234 p012300 p012301 p012302 p012303 p012304 p012310 p012311
    p012312 p012313 p012314 p012320 p012321 p012322 p012323 p012324
    p012330 p012331 p012332 p012333 p012334 p012340 p012341 p012342
    p012343 p012344 p012345

#print axioms patterns
end Bounds811.Five.Wheel11
