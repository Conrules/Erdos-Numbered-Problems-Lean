import ErdosGraph3.TrianglePicker

/-!
# Covering all exceptional colour classes

The upper levels of the verified search are explicit here.
This bounds memory for each individual kernel calculation.
-/

namespace Bounds1013.Example
open Check

set_option exponentiation.threshold 512
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option Elab.async false

private theorem region18 : search 22 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true := by decide +kernel

private theorem region19 : search 22 0x881520d21f 0x180002cc1000000000000214480033feefc0000000000000198060000000000020000000070603bb0f00e7e03c00079800c00ef007f18884 = true := by decide +kernel

private theorem region17 : search 23 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region18 region19

private theorem region20 : search 23 0x180c34189f 0x14180008200010001812040000b3a800000000000018037c0620000800007fc0040953e03c0300100007c04000267980f6ffc000092928 = true := by decide +kernel

private theorem region16 : search 24 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region17 region20

private theorem region21 : search 24 0x500a51283f 0x880000000000f085015100000000000000000000001fffc000180ff0014e3d0037fe01c0380000000000000003f847bb3fe000000c0222 = true := by decide +kernel

private theorem region15 : search 25 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region16 region21

private theorem region22 : search 25 0x9241800000924180000000000fffff00000fffff041524831f 0x1005dffbe00000010000003c7b3ffff8f7c00000000000003e1fe00000000000000000000001f3ff7f9ec7ec400007b8000000222761ccc0 = true := by decide +kernel

private theorem region14 : search 26 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region15 region22

private theorem region23 : search 26 0x6500365003000000000000000ffffffffff00000000000000000a2ca007f 0x2e000000007ff2e7927ac0000000000000000ffffffe3c000601ebff7ffa9001ffbf2ac000000000000000003fc00047609000000000000 = true := by decide +kernel

private theorem region13 : search 27 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region14 region23

private theorem region24 : search 27 0xc440a00000c440a0000000000fffff00000fffff0000000000007188815f 0xd0201f3f007800e72e00002a0f40800ffc000ff009fe00003f9c7f007fe318000000000000000ff0fb4f0002438018044000033e0000000 = true := by decide +kernel

private theorem region12 : search 28 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region13 region24

private theorem region25 : search 28 0x2980500000298050000000000fffff00000fffff00000020a5300bf 0x1800000ff87ee00407598000000000003fff007f001fc74000000ff000007fdcfffee1f8f000000000000000c3c006002f5100000e0033 = true := by decide +kernel

private theorem region11 : search 29 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region12 region25

private theorem region26 : search 29 0x1a8141a814000000000000000ffffffffff010c35029f 0x1de000ff000d0001002390701f7fe003e350000001c3f780020000000007f00040001f2bc7f00700007894002607000301f00044fff3c = true := by decide +kernel

private theorem region10 : search 30 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region11 region26

private theorem region28 : search 29 0x1a340000001a340000000000fffff00000fffff00000030803469f 0xdc000ff808e000074340040100ff003fff00bf601fc0400000000000007c00f80001fec1fc008000061f93c300000000180c07cff03f = true := by decide +kernel

private theorem region29 : search 29 0x1a34000001ba341a81400000fffff00000ffffffffff030c37469f 0xdc000ff000c000000200040100fe003e350000001c00400000000000007c00000001f2807c00000006090002000000001800044ff03c = true := by decide +kernel

private theorem region27 : search 30 0x1a340000001a340000000000fffff00000fffff00000030803469f 0xdc000ff808e000074340040100ff003fff00bf601fc0400000000000007c00f80001fec1fc008000061f93c300000000180c07cff03f = true :=
  use_split (by decide +kernel) (by decide +kernel) region28 region29

private theorem region9 : search 31 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region10 region27

private theorem region32 : search 29 0x293802938000000000000000ffffffffff050405271f 0x1fff00a700010000000395bffffe00037c10000001c3fc000000000000000000000000001ffcefaff8d0f4003f8000000000bb60fffc0 = true := by decide +kernel

private theorem region33 : search 29 0x1a93c1a93c000000000000000ffffffffff050c35279f 0x1de000a700010000000390301f7e00036010000001c3f40000000000000000000000000007f00700005094002600000000000040fff00 = true := by decide +kernel

private theorem region31 : search 30 0x293802938000000000000000ffffffffff050405271f 0x1fff00a700010000000395bffffe00037c10000001c3fc000000000000000000000000001ffcefaff8d0f4003f8000000000bb60fffc0 = true :=
  use_split (by decide +kernel) (by decide +kernel) region32 region33

private theorem region34 : search 30 0x1a340000003b3c0293800000fffff00000ffffffffff070c07679f 0xdc000a70000000000000000100e00037c10000001c004000000000000000000000000001fc008000040f0003000000000008060ff000 = true := by decide +kernel

private theorem region30 : search 31 0x293802938000000000000000ffffffffff050405271f 0x1fff00a700010000000395bffffe00037c10000001c3fc000000000000000000000000001ffcefaff8d0f4003f8000000000bb60fffc0 = true :=
  use_split (by decide +kernel) (by decide +kernel) region31 region34

private theorem region8 : search 32 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region9 region30

private theorem region40 : search 27 0x44c300000044c30000000000fffff00000fffff000000000000e008987f 0xca00003f007f60e73a8240000000000ffc000f84087c00007ffdff3eff83d80ff0383fe00000000000000000420078160cf800000000000 = true := by decide +kernel

private theorem region41 : search 27 0xc44cb00000c44cb0000000000fffff00000fffff000000000000f188997f 0xc000003f007800e72a0000000000000ffc000f80087c00003f9c7f007f83180000000000000000000000000042001804000000000000000 = true := by decide +kernel

private theorem region39 : search 28 0x44c300000044c30000000000fffff00000fffff000000000000e008987f 0xca00003f007f60e73a8240000000000ffc000f84087c00007ffdff3eff83d80ff0383fe00000000000000000420078160cf800000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region40 region41

private theorem region42 : search 28 0x44c329805044c32980500000ffffffffffffffffffff0000002ea5b98ff 0x76000000000000000000000000004000000000000003e0000000dc0382e0000000000000000000000000000f000000000000 = true := by decide +kernel

private theorem region38 : search 29 0x44c300000044c30000000000fffff00000fffff000000000000e008987f 0xca00003f007f60e73a8240000000000ffc000f84087c00007ffdff3eff83d80ff0383fe00000000000000000420078160cf800000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region39 region42

private theorem region37 : search 30 0x44c300000044c30000000000fffff00000fffff000000000000e008987f 0xca00003f007f60e73a8240000000000ffc000f84087c00007ffdff3eff83d80ff0383fe00000000000000000420078160cf800000000000 = true :=
  use_skip (by decide +kernel) region38

private theorem region36 : search 31 0x44c300000044c30000000000fffff00000fffff000000000000e008987f 0xca00003f007f60e73a8240000000000ffc000f84087c00007ffdff3eff83d80ff0383fe00000000000000000420078160cf800000000000 = true :=
  use_skip (by decide +kernel) region37

private theorem region35 : search 32 0x44c300000044c30000000000fffff00000fffff000000000000e008987f 0xca00003f007f60e73a8240000000000ffc000f84087c00007ffdff3eff83d80ff0383fe00000000000000000420078160cf800000000000 = true :=
  use_skip (by decide +kernel) region36

private theorem region7 : search 33 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region8 region35

private theorem region49 : search 27 0x254a000000254a0000000000fffff00000fffff045004a95f 0x110703f3e007000d80c0003ce3fefc00f0c00080001e8038be1fdfc008d47f8000000000000003f87ffe000040003561fc00000300000000 = true := by decide +kernel

private theorem region50 : search 27 0xc440a00000c654a000000254afffff00000fffff00000fffff04718ca95f 0x10201f3e007000c00c00000a0f40800f0c00080001e80000219c7c000d4318000000000000000f80fb40000000001004400000300000000 = true := by decide +kernel

private theorem region48 : search 28 0x254a000000254a0000000000fffff00000fffff045004a95f 0x110703f3e007000d80c0003ce3fefc00f0c00080001e8038be1fdfc008d47f8000000000000003f87ffe000040003561fc00000300000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region49 region50

private theorem region47 : search 29 0x254a000000254a0000000000fffff00000fffff045004a95f 0x110703f3e007000d80c0003ce3fefc00f0c00080001e8038be1fdfc008d47f8000000000000003f87ffe000040003561fc00000300000000 = true :=
  use_skip (by decide +kernel) region48

private theorem region51 : search 29 0x254a1a8141ad5e0000000000fffffffffffffff055c35abdf 0x1020000000000000000380300f40000000000000000383800000000000000000000000000030070000000400020600000000000000000 = true := by decide +kernel

private theorem region46 : search 30 0x254a000000254a0000000000fffff00000fffff045004a95f 0x110703f3e007000d80c0003ce3fefc00f0c00080001e8038be1fdfc008d47f8000000000000003f87ffe000040003561fc00000300000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region47 region51

private theorem region45 : search 31 0x254a000000254a0000000000fffff00000fffff045004a95f 0x110703f3e007000d80c0003ce3fefc00f0c00080001e8038be1fdfc008d47f8000000000000003f87ffe000040003561fc00000300000000 = true :=
  use_skip (by decide +kernel) region46

private theorem region52 : search 31 0x254a0293802d7a0000000000fffffffffffffff055405af5f 0x103f0000000000000003843fefc000000000000000038800000000000000000000000000003c87afe0000400030000000000300000000 = true := by decide +kernel

private theorem region44 : search 32 0x254a000000254a0000000000fffff00000fffff045004a95f 0x110703f3e007000d80c0003ce3fefc00f0c00080001e8038be1fdfc008d47f8000000000000003f87ffe000040003561fc00000300000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region45 region52

private theorem region53 : search 32 0x44c300000065cb000000254afffff00000fffff00000fffff04f00cb97f 0x3e007000c0080000000000000f0c0008000068000061fdfc008d03d80000000000000000000000000000005016000000000000000 = true := by decide +kernel

private theorem region43 : search 33 0x254a000000254a0000000000fffff00000fffff045004a95f 0x110703f3e007000d80c0003ce3fefc00f0c00080001e8038be1fdfc008d47f8000000000000003f87ffe000040003561fc00000300000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region44 region53

private theorem region6 : search 34 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region7 region43

private theorem region60 : search 28 0x528505285000000000000000ffffffffff00000000000000002820a50bf 0x25800040580fee27807b9800000000708083e7ffbe0030001e0003f8700006bfffb62fd7fe20000000000003eb00000008c1d8000000000 = true := by decide +kernel

private theorem region61 : search 28 0x52852da85000002980500000ffffffffff00000fffff00000028a5b50bf 0x18000005807ee0000719800000000000083e007b0003000000000f8000006bdcfb62e178e000000000000000800000000c110000000000 = true := by decide +kernel

private theorem region59 : search 29 0x528505285000000000000000ffffffffff00000000000000002820a50bf 0x25800040580fee27807b9800000000708083e7ffbe0030001e0003f8700006bfffb62fd7fe20000000000003eb00000008c1d8000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region60 region61

private theorem region62 : search 29 0x528505285000001a8141a814ffffffffff00000ffffffffff038e3f52bf 0x58000c000000000000000060008340000000000000000000000006b0000000172a00000000000000000000000001d0000000000 = true := by decide +kernel

private theorem region58 : search 30 0x528505285000000000000000ffffffffff00000000000000002820a50bf 0x25800040580fee27807b9800000000708083e7ffbe0030001e0003f8700006bfffb62fd7fe20000000000003eb00000008c1d8000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region59 region62

private theorem region63 : search 30 0x528505ab50000001a3400000ffffffffff00000fffff00000038a0b56bf 0x58008e0000701000000000700083e00bb600300000000000000006800f800017ec0000000000000128000000000180000000000 = true := by decide +kernel

private theorem region57 : search 31 0x528505285000000000000000ffffffffff00000000000000002820a50bf 0x25800040580fee27807b9800000000708083e7ffbe0030001e0003f8700006bfffb62fd7fe20000000000003eb00000008c1d8000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region58 region63

private theorem region56 : search 32 0x528505285000000000000000ffffffffff00000000000000002820a50bf 0x25800040580fee27807b9800000000708083e7ffbe0030001e0003f8700006bfffb62fd7fe20000000000003eb00000008c1d8000000000 = true :=
  use_skip (by decide +kernel) region57

private theorem region64 : search 32 0x56c705285044c30000000000fffffffffffffff000000000002e20ad8ff 0xf6027000200000000000080000784080000001e0003387000000ff0302fc000000000000000004200000008c000000000000 = true := by decide +kernel

private theorem region55 : search 33 0x528505285000000000000000ffffffffff00000000000000002820a50bf 0x25800040580fee27807b9800000000708083e7ffbe0030001e0003f8700006bfffb62fd7fe20000000000003eb00000008c1d8000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region56 region64

private theorem region54 : search 34 0x528505285000000000000000ffffffffff00000000000000002820a50bf 0x25800040580fee27807b9800000000708083e7ffbe0030001e0003f8700006bfffb62fd7fe20000000000003eb00000008c1d8000000000 = true :=
  use_skip (by decide +kernel) region55

private theorem region5 : search 35 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region6 region54

private theorem region73 : search 27 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true := by decide +kernel

private theorem region74 : search 27 0xe5d2a6192ae5d2a6192a6192afffffffffffffffffffffffff0071cba55f 0x23e00480006000000200f00800100000f6001f000000000420006600000000000000000044003000000008000044000003e0000000 = true := by decide +kernel

private theorem region72 : search 28 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region73 region74

private theorem region75 : search 28 0x6192a6992f6192a6992f6192afffffffffffffffffffffffff020ad325ff 0x78070e00400000000000000003fc0007c0007c40000000ff000000000000000000000000000000000c3c0060000000000000000 = true := by decide +kernel

private theorem region71 : search 29 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region72 region75

private theorem region76 : search 29 0x6192a6192a6192a7b93e7b93efffffffffffffffffffffffff010cf727df 0x1c400078000c00000002902014400003e00000000043400000000000000000000000000007c0040000000000240000000000000000000 = true := by decide +kernel

private theorem region70 : search 30 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region71 region76

private theorem region77 : search 30 0x6192a61b3e6192a61b3e6192afffffffffffffffffffffffff0308c367df 0xc400078000e00000004000010000003fc000bc0007c00000000000000000000000000001fc008000000003c300000000000c00000000 = true := by decide +kernel

private theorem region69 : search 31 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region70 region77

private theorem region78 : search 31 0x6192a6192a6192a6393a6393afffffffffffffffffffffffff0504c7275f 0x1e420020000000000002912f94c000037c000000004340000000000000000000000000001fc44c07908000003d8000000000bb0000000 = true := by decide +kernel

private theorem region68 : search 32 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region69 region78

private theorem region79 : search 32 0x65deb6192a65deb6192a6192afffffffffffffffffffffffff00e0cbbd7f 0x3e004f0006100000000000000100000f04007000000001423e0600000000000000000000000000000000000006000000000000000 = true := by decide +kernel

private theorem region67 : search 33 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region68 region79

private theorem region80 : search 33 0x6192a6192a63d6a6192a63d6afffffffffffffffffffffffff0450c7ad5f 0x10023e00400008000002802f84c0010000080001e00300000140000440000000000000000004040780000000010007c00000300000000 = true := by decide +kernel

private theorem region66 : search 34 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region67 region80

private theorem region81 : search 34 0x65baf65baf6192a6192a6192afffffffffffffffffffffffff0282cb75ff 0x580f0e0680000000000000000080076f80003000000002f80000000000000000000000000000000028000000000000000000000 = true := by decide +kernel

private theorem region65 : search 35 0x6192a6192a6192a6192a6192afffffffffffffffffffffffff0000c3255f 0x1e423e784f1e0ed00006b12f94c00103fc0f6fc1f07f40000142ff0678000000000000001fc44c079080003cfd8067f00000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region66 region81

private theorem region4 : search 36 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region5 region65

private theorem region91 : search 27 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true := by decide +kernel

private theorem region92 : search 27 0xc563ac5238c563ac5238c5238fffffffffffffffffffffffff00718ac75f 0x82b00780000000000280a00800be8000ff009fe000000000000000000000000000000000e60c00f0002438000000000033e0000000 = true := by decide +kernel

private theorem region90 : search 28 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region91 region92

private theorem region93 : search 28 0xc5238eda3dc5238eda3dc5238fffffffffffffffffffffffff020bdb47bf 0x7d87e000000000000000000003dbf007f000000000000000000000000000000000000000000000000c000000000000000000000 = true := by decide +kernel

private theorem region89 : search 29 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region90 region93

private theorem region94 : search 29 0xc5238c5238c5238dfa3cdfa3cfffffffffffffffffffffffff010dbf479f 0x1820007d000000000003804014056003c3500000000000000000000000000000000000000680000000009000000000000000004400000 = true := by decide +kernel

private theorem region88 : search 30 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region89 region94

private theorem region95 : search 30 0xc5238c5a3cc5238c5a3cc5238fffffffffffffffffffffffff03098b479f 0x800007d808000000004004010057003dbf00bf6000000000000000000000000000000001e8000000001f93c000000000000c07c00000 = true := by decide +kernel

private theorem region87 : search 31 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region88 region95

private theorem region96 : search 31 0xc5238c5238c5238c7b38c7b38fffffffffffffffffffffffff05058f671f 0x1a280025000000000003800a1484000358100000000000000000000000000000000000001e8c60800800f000000000000000bb6000000 = true := by decide +kernel

private theorem region86 : search 32 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region87 region96

private theorem region97 : search 32 0xc56fbc5238c56fbc5238c5238fffffffffffffffffffffffff00e18adf7f 0x2b007f6000000000000000000be8000f84087c0000000000000000000000000000000000000000000042000000000000000000000 = true := by decide +kernel

private theorem region85 : search 33 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region86 region97

private theorem region98 : search 33 0xc5238c5238c777ac5238c777afffffffffffffffffffffffff04518eef5f 0x10282a00700000000003880a04800b0800080001e8000000000000000000000000000000000e00c000000000000000000000300000000 = true := by decide +kernel

private theorem region84 : search 34 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region85 region98

private theorem region99 : search 34 0xc52bdc52bdc5238c5238c5238fffffffffffffffffffffffff02838a57bf 0x40580fe00000000000000000708083e7ffbe0000000000000000000000000000000000000000000003eb000000000000000000000 = true := by decide +kernel

private theorem region83 : search 35 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region84 region99

private theorem region104 : search 31 0xe5b3ae5b3ae5b3ae5b3ae5b3afffffffffffffffffffffffff0001cb675f 0x1a002a784f1000000006a00a14800103d80f6fc1f00000000000000000000000000000001e8440000000003cc00000000000ff8000000 = true := by decide +kernel

private theorem region105 : search 31 0xe5b3ae5b3ae5b3ae7b3ae7b3afffffffffffffffffffffffff0505cf675f 0x1a000020000000000002800a1480000358000000000000000000000000000000000000001e84400000000000000000000000bb0000000 = true := by decide +kernel

private theorem region103 : search 32 0xe5b3ae5b3ae5b3ae5b3ae5b3afffffffffffffffffffffffff0001cb675f 0x1a002a784f1000000006a00a14800103d80f6fc1f00000000000000000000000000000001e8440000000003cc00000000000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region104 region105

private theorem region106 : search 32 0xe5ffbe5b3ae5ffbe5b3ae5b3afffffffffffffffffffffffff00e1cbff7f 0x2a004f0000000000000000000100000f0400700000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region102 : search 33 0xe5b3ae5b3ae5b3ae5b3ae5b3afffffffffffffffffffffffff0001cb675f 0x1a002a784f1000000006a00a14800103d80f6fc1f00000000000000000000000000000001e8440000000003cc00000000000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region103 region106

private theorem region107 : search 33 0xe5b3ae5b3ae7f7ae5b3ae7f7afffffffffffffffffffffffff0451cfef5f 0x10002a00400000000002800a0480010000080001e00000000000000000000000000000000004000000000000000000000000300000000 = true := by decide +kernel

private theorem region101 : search 34 0xe5b3ae5b3ae5b3ae5b3ae5b3afffffffffffffffffffffffff0001cb675f 0x1a002a784f1000000006a00a14800103d80f6fc1f00000000000000000000000000000001e8440000000003cc00000000000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region102 region107

private theorem region108 : search 34 0xe5bbfe5bbfe5b3ae5b3ae5b3afffffffffffffffffffffffff0283cb77ff 0x580f000000000000000000000080076f80000000000000000000000000000000000000000000000028000000000000000000000 = true := by decide +kernel

private theorem region100 : search 35 0xe5b3ae5b3ae5b3ae5b3ae5b3afffffffffffffffffffffffff0001cb675f 0x1a002a784f1000000006a00a14800103d80f6fc1f00000000000000000000000000000001e8440000000003cc00000000000ff8000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region101 region108

private theorem region82 : search 36 0xc5238c5238c5238c5238c5238fffffffffffffffffffffffff00018a471f 0x1a28eb7dfff000000007a84a14857bebdbfffffffe0000000000000000000000000000001e8e60c00f01fbffc00000000003ffff00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region83 region100

private theorem region3 : search 37 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region4 region82

private theorem region118 : search 28 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true := by decide +kernel

private theorem region119 : search 28 0x1a4c53bcc51a4c53bcc51a4c5fffffffffffffffffffffffff020a7798bf 0x8600ca0040700000000000000182000500014064000000140000073d80000c1803000000000000000000000002f510000000000 = true := by decide +kernel

private theorem region117 : search 29 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region118 region119

private theorem region120 : search 29 0x1a4c51a4c51a4c51acd51acd5fffffffffffffffffffffffff010c359abf 0x1e0008600090001002000001f7fc0018200000001426780020000000007300000001803c0000000000004000207000301f0000000000 = true := by decide +kernel

private theorem region116 : search 30 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region117 region120

private theorem region121 : search 30 0x1a4c51bef51a4c51bef51a4c5fffffffffffffffffffffffff030837debf 0x1c00086008a000070200000100fc00182000100014004000000000000070000000018000000000000000000000000000180000000000 = true := by decide +kernel

private theorem region115 : search 31 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region116 region121

private theorem region122 : search 31 0x1a4c51a4c51a4c51adfd1adfdfffffffffffffffffffffffff050435bfbf 0x1ff008600010000000000001ffe000100000000014264000000000000000000000000000000000000000400020000000000000000000 = true := by decide +kernel

private theorem region114 : search 32 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region115 region122

private theorem region123 : search 32 0x1e4c71a4c51e4c71a4c51a4c5fffffffffffffffffffffffff00e03c98ff 0x10001040e52080400000000003c0000c040800000075e1fc14c000000da0001da00000000000000000000078100cf800000000000 = true := by decide +kernel

private theorem region113 : search 33 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region114 region123

private theorem region124 : search 33 0x1a4c51a4c51a5cf1a4c51a5cffffffffffffffffffffffffff045034b9ff 0x3f10001000c800000000000fc0030000080000000203e1e1fc008000000000000000000000000000000400025618000000000000000 = true := by decide +kernel

private theorem region112 : search 34 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region113 region124

private theorem region125 : search 34 0x1f6c51f6c51a4c51a4c51a4c5fffffffffffffffffffffffff02823ed8bf 0x400000ca2500700000000000408082040508000000140000104000063da0000d9002000000000000000000000008c1d8000000000 = true := by decide +kernel

private theorem region111 : search 35 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region112 region125

private theorem region126 : search 35 0x7bdef7bdef7bdef7bdef7bdeffffffffffffffffffffffffff0000f7bdff 0x421000000a0c400000000014c00101800c0500004240000140140000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region110 : search 36 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region111 region126

private theorem region127 : search 36 0xdf6fddf6fddf6fddf6fddf6fdfffffffffffffffffffffffff0001bedfbf 0x28c00410c0000000000000148543c1820c0508000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region109 : search 37 0x1a4c51a4c51a4c51a4c51a4c5fffffffffffffffffffffffff00003498bf 0x1ffd08610cbed61f06000001fffc3c1820c0508014267f5e3fc14c000073da0001db803c000000000000400027f980ffffc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region110 region127

private theorem region2 : search 38 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region3 region109

private theorem region139 : search 27 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true := by decide +kernel

private theorem region140 : search 27 0xd469e94694d469e9469494694fffffffffffffffffffffffff0071a8d3df 0x1c20007000e0000000200000800ff0000e40080000003e000000000000000000000000000ff00000000243001800000003000000000 = true := by decide +kernel

private theorem region138 : search 28 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region139 region140

private theorem region141 : search 28 0x94694bde9594694bde9594694fffffffffffffffffffffffff020b7bd2bf 0xb702e000006008000000000001838005a0000000000000000000042dc8000001800000000000000000000000000110000000000 = true := by decide +kernel

private theorem region137 : search 29 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region138 region141

private theorem region142 : search 29 0x9469494694946949ee949ee94fffffffffffffffffffffffff010d3dd29f 0x12000b700000001000300001e2de001830000000000030000000000000420000000012004200000007800000001000001f0004400000 = true := by decide +kernel

private theorem region136 : search 30 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region137 region142

private theorem region143 : search 30 0x9469495eb49469495eb494694fffffffffffffffffffffffff03092bd69f 0x10000b70080000060040000100de001838009a4000000000000000000040008000001e01400000000600100000000000180007c00000 = true := by decide +kernel

private theorem region135 : search 31 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region136 region143

private theorem region144 : search 31 0x94694946949469496fbc96fbcfffffffffffffffffffffffff05052df79f 0x13c00a700000000000300801eac00010000000000000000000000000000000000000000142ce00000500000000000000000006000000 = true := by decide +kernel

private theorem region134 : search 32 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region135 region144

private theorem region145 : search 32 0x946d794694946d79469494694fffffffffffffffffffffffff00e128daff 0x20007260e0008000000000000ff0000e04080000007e0000000000000ff00000000000000000000000420078000c0000000000000 = true := by decide +kernel

private theorem region133 : search 33 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region134 region145

private theorem region146 : search 33 0x9469494694967de94694967defffffffffffffffffffffffff04512cfbdf 0x3c20007000c000000340000e800f000008000000000360000000000000000000000000002f800000000000005000000000000000000 = true := by decide +kernel

private theorem region132 : search 34 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region133 region146

private theorem region149 : search 32 0x9569595695946949469494694fffffffffffffffffffffffff02832ad2bf 0x401002e02000680800000000608083864dac0000001e0000000000042ff8000001f020000000000003c30000000801d8000000000 = true := by decide +kernel

private theorem region150 : search 32 0x956d795695946d79469494694fffffffffffffffffffffffff02e32adaff 0x26020000000000000000080000604080000001e0000000000000ff0000000000000000000000042000000080000000000000 = true := by decide +kernel

private theorem region148 : search 33 0x9569595695946949469494694fffffffffffffffffffffffff02832ad2bf 0x401002e02000680800000000608083864dac0000001e0000000000042ff8000001f020000000000003c30000000801d8000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region149 region150

private theorem region147 : search 34 0x9569595695946949469494694fffffffffffffffffffffffff02832ad2bf 0x401002e02000680800000000608083864dac0000001e0000000000042ff8000001f020000000000003c30000000801d8000000000 = true :=
  use_skip (by decide +kernel) region148

private theorem region131 : search 35 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region132 region147

private theorem region151 : search 35 0xf5fbef5fbef5fbef5fbef5fbefffffffffffffffffffffffff0001ebf7df 0x2030420000000006200014800101800e4d80000000000000000000000000000000001404400000000000000000000000000000000 = true := by decide +kernel

private theorem region130 : search 36 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region131 region151

private theorem region157 : search 31 0xd56bcd56bcd56bcd56bcd56bcfffffffffffffffffffffffff0001aad79f 0x28e03572e000000007200014856be1838e4dac00000000000000000000000000000000140e6000000003c3000000000003007f00000 = true := by decide +kernel

private theorem region158 : search 31 0xd56bcd56bcd56bcd7fbcd7fbcfffffffffffffffffffffffff0505aff79f 0x2800250000000000030000148400010000000000000000000000000000000000000000140c600000000000000000000000006000000 = true := by decide +kernel

private theorem region156 : search 32 0xd56bcd56bcd56bcd56bcd56bcfffffffffffffffffffffffff0001aad79f 0x28e03572e000000007200014856be1838e4dac00000000000000000000000000000000140e6000000003c3000000000003007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region157 region158

private theorem region159 : search 32 0xd56ffd56bcd56ffd56bcd56bcfffffffffffffffffffffffff00e1aadfff 0x2000726000000000000000000be0000e0408000000000000000000000000000000000000000000000042000000000000000000000 = true := by decide +kernel

private theorem region155 : search 33 0xd56bcd56bcd56bcd56bcd56bcfffffffffffffffffffffffff0001aad79f 0x28e03572e000000007200014856be1838e4dac00000000000000000000000000000000140e6000000003c3000000000003007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region156 region159

private theorem region160 : search 33 0xd56bcd56bcd77fed56bcd77fefffffffffffffffffffffffff0451aeffdf 0x282000700000000003000004800b000008000000000000000000000000000000000000000e000000000000000000000000000000000 = true := by decide +kernel

private theorem region154 : search 34 0xd56bcd56bcd56bcd56bcd56bcfffffffffffffffffffffffff0001aad79f 0x28e03572e000000007200014856be1838e4dac00000000000000000000000000000000140e6000000003c3000000000003007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region155 region160

private theorem region161 : search 34 0xd56bdd56bdd56bcd56bcd56bcfffffffffffffffffffffffff0283aad7bf 0x401002e00000000000000000608083864dac0000000000000000000000000000000000000000000003c3000000000000000000000 = true := by decide +kernel

private theorem region153 : search 35 0xd56bcd56bcd56bcd56bcd56bcfffffffffffffffffffffffff0001aad79f 0x28e03572e000000007200014856be1838e4dac00000000000000000000000000000000140e6000000003c3000000000003007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region154 region161

private theorem region162 : search 35 0xf5fbef5fbef5fbef5fbef5fbefffffffffffffffffffffffff0001ebf7df 0x2030420000000006200014800101800e4d80000000000000000000000000000000001404400000000000000000000000000000000 = true := by decide +kernel

private theorem region152 : search 36 0xd56bcd56bcd56bcd56bcd56bcfffffffffffffffffffffffff0001aad79f 0x28e03572e000000007200014856be1838e4dac00000000000000000000000000000000140e6000000003c3000000000003007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region153 region162

private theorem region129 : search 37 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region130 region152

private theorem region168 : search 32 0x9e6d59e6d59e6d59e6d59e6d5fffffffffffffffffffffffff00013cdabf 0x13cc08610c0e001e00000001eadc3c1820c0508000003740000000000042da00000000000000000000000000079800c01fc000000000 = true := by decide +kernel

private theorem region169 : search 32 0x9e6d79e6d59e6d79e6d59e6d5fffffffffffffffffffffffff00e13cdaff 0x1040e00080000000000003c0000c0408000000740000000000000da00000000000000000000000000078000c0000000000000 = true := by decide +kernel

private theorem region167 : search 33 0x9e6d59e6d59e6d59e6d59e6d5fffffffffffffffffffffffff00013cdabf 0x13cc08610c0e001e00000001eadc3c1820c0508000003740000000000042da00000000000000000000000000079800c01fc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region168 region169

private theorem region170 : search 33 0x9e6d59e6d59e7df9e6d59e7dffffffffffffffffffffffffff04513cfbff 0x3c00001000c000000000000e80030000080000000003600000000000000000000000000000000000000000005000000000000000000 = true := by decide +kernel

private theorem region166 : search 34 0x9e6d59e6d59e6d59e6d59e6d5fffffffffffffffffffffffff00013cdabf 0x13cc08610c0e001e00000001eadc3c1820c0508000003740000000000042da00000000000000000000000000079800c01fc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region167 region170

private theorem region171 : search 34 0x9f6d59f6d59e6d59e6d59e6d5fffffffffffffffffffffffff02833edabf 0x400000c02000600000000000408082040508000000140000000000042da00000000000000000000000000000000801d8000000000 = true := by decide +kernel

private theorem region165 : search 35 0x9e6d59e6d59e6d59e6d59e6d5fffffffffffffffffffffffff00013cdabf 0x13cc08610c0e001e00000001eadc3c1820c0508000003740000000000042da00000000000000000000000000079800c01fc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region166 region171

private theorem region172 : search 35 0xffffffffffffffffffffffffffffffffffffffffffffffffff0001ffffff 0x14800101800c0500000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region164 : search 36 0x9e6d59e6d59e6d59e6d59e6d5fffffffffffffffffffffffff00013cdabf 0x13cc08610c0e001e00000001eadc3c1820c0508000003740000000000042da00000000000000000000000000079800c01fc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region165 region172

private theorem region173 : search 36 0xdf6fddf6fddf6fddf6fddf6fdfffffffffffffffffffffffff0001bedfbf 0x28c00410c0000000000000148543c1820c0508000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region163 : search 37 0x9e6d59e6d59e6d59e6d59e6d5fffffffffffffffffffffffff00013cdabf 0x13cc08610c0e001e00000001eadc3c1820c0508000003740000000000042da00000000000000000000000000079800c01fc000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region164 region173

private theorem region128 : search 38 0x9469494694946949469494694fffffffffffffffffffffffff000128d29f 0x13ce0b772e0e001e80f60801eadeff1838e4dac0000037e0000000000042ff8000001f0342ff000007e03c30079800c01ff007f00000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region129 region163

private theorem region1 : search 39 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region2 region128

private theorem region185 : search 28 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true := by decide +kernel

private theorem region186 : search 28 0x2a9432b9472a9432b9472a943fffffffffffffffffffffffff020a5728ff 0xc0040e004055000000000000039000074001e870000000b6000007f9026dc0000000000000000000003c006002f400000000000 = true := by decide +kernel

private theorem region184 : search 29 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region185 region186

private theorem region187 : search 29 0x2a9432a9432a9433a9573a957fffffffffffffffffffffffff010c752aff 0x1dc000c0000c0001000000301c4000038000000001c3f200000000000007f000400000000000000000000400260600030000000000000 = true := by decide +kernel

private theorem region183 : search 30 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region184 region187

private theorem region188 : search 30 0x2a9432bb772a9432bb772a943fffffffffffffffffffffffff0308576eff 0xdc000c0000e000054000000100000039000034001e80000000000000007c002000000000000000000000000300000000000000000000 = true := by decide +kernel

private theorem region182 : search 31 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region183 region188

private theorem region189 : search 31 0x2a9432a9432a9432a97b2a97bfffffffffffffffffffffffff0504552f7f 0x1fd30080000000000000003ffcc000031000000001c3f80000000000000000000000000000000000000004003f8000000000000000000 = true := by decide +kernel

private theorem region181 : search 32 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region182 region189

private theorem region190 : search 32 0x2edc32a9432edc32a9432a943fffffffffffffffffffffffff00e05db87f 0x1c000c00a7008000000000000100000c04004000006151f0360003c0090028000000000000000000000000001600f800000000000 = true := by decide +kernel

private theorem region180 : search 33 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region181 region190

private theorem region192 : search 32 0x2a9432a9432ad4b2a9432ad4bfffffffffffffffffffffffff045055a97f 0x10131c00000098040000003fecc001000008000140038a6151f0000007e0000000000000000000000000040003061fc00000000000000 = true := by decide +kernel

private theorem region193 : search 32 0x2edc32a9432edcb2a9432ad4bfffffffffffffffffffffffff04f05db97f 0x1c00000080000000000000000100000800004000006151f0000003c00000000000000000000000000000000016000000000000000 = true := by decide +kernel

private theorem region191 : search 33 0x2a9432a9432ad4b2a9432ad4bfffffffffffffffffffffffff045055a97f 0x10131c00000098040000003fecc001000008000140038a6151f0000007e0000000000000000000000000040003061fc00000000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region192 region193

private theorem region179 : search 34 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region180 region191

private theorem region194 : search 34 0x2fbc72fbc72a9432a9432a943fffffffffffffffffffffffff02825f78ff 0x400c0e2700510000000000000080040700002000000000b0000006b90224000000000000000000000000000000c000000000000 = true := by decide +kernel

private theorem region178 : search 35 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region179 region194

private theorem region199 : search 31 0x6b96b6b96b6b96b6b96b6b96bfffffffffffffffffffffffff0000d72d7f 0x1e421c400c1e0e400000002f94c00103900c0741406b40000140b600000000000000000000000000000000003d8067f00000000000000 = true := by decide +kernel

private theorem region200 : search 31 0x6b96b6b96b6b96b6b97b6b97bfffffffffffffffffffffffff0504d72f7f 0x1e420000000000000000002f94c00003100000000043400000000000000000000000000000000000000000003d8000000000000000000 = true := by decide +kernel

private theorem region198 : search 32 0x6b96b6b96b6b96b6b96b6b96bfffffffffffffffffffffffff0000d72d7f 0x1e421c400c1e0e400000002f94c00103900c0741406b40000140b600000000000000000000000000000000003d8067f00000000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region199 region200

private theorem region201 : search 32 0x6fdeb6b96b6fdeb6b96b6b96bfffffffffffffffffffffffff00e0dfbd7f 0x1c000c0006000000000000000100000c0400400000000140360000000000000000000000000000000000000006000000000000000 = true := by decide +kernel

private theorem region197 : search 33 0x6b96b6b96b6b96b6b96b6b96bfffffffffffffffffffffffff0000d72d7f 0x1e421c400c1e0e400000002f94c00103900c0741406b40000140b600000000000000000000000000000000003d8067f00000000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region198 region201

private theorem region202 : search 33 0x6b96b6b96b6bd6b6b96b6bd6bfffffffffffffffffffffffff0450d7ad7f 0x10021c00000008000000002f84c0010000080001400300000140000000000000000000000000000000000000010007c00000000000000 = true := by decide +kernel

private theorem region196 : search 34 0x6b96b6b96b6b96b6b96b6b96bfffffffffffffffffffffffff0000d72d7f 0x1e421c400c1e0e400000002f94c00103900c0741406b40000140b600000000000000000000000000000000003d8067f00000000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region197 region202

private theorem region203 : search 34 0x6fbef6fbef6b96b6b96b6b96bfffffffffffffffffffffffff0282df7dff 0x400c0e0600000000000000000080040700002000000000b00000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region195 : search 35 0x6b96b6b96b6b96b6b96b6b96bfffffffffffffffffffffffff0000d72d7f 0x1e421c400c1e0e400000002f94c00103900c0741406b40000140b600000000000000000000000000000000003d8067f00000000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region196 region203

private theorem region177 : search 36 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region178 region195

private theorem region204 : search 36 0xefb7befb7befb7befb7befb7bfffffffffffffffffffffffff0001df6f7f 0x1a0008400c1000000000000a14800103900c0741400000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region176 : search 37 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region177 region204

private theorem region210 : search 32 0x3adc73adc73adc73adc73adc7fffffffffffffffffffffffff000075b8ff 0x1d31080000aad41d00000001cc00101800c05000142626141f014000007390000000000000000000000040002061803fe00000000000 = true := by decide +kernel

private theorem region211 : search 32 0x3edc73adc73edc73adc73adc7fffffffffffffffffffffffff00e07db8ff 0x10000000a5008000000000000100000c04000000006141f014000000090000000000000000000000000000001000f800000000000 = true := by decide +kernel

private theorem region209 : search 33 0x3adc73adc73adc73adc73adc7fffffffffffffffffffffffff000075b8ff 0x1d31080000aad41d00000001cc00101800c05000142626141f014000007390000000000000000000000040002061803fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region210 region211

private theorem region212 : search 33 0x3adc73adc73adcf3adc73adcffffffffffffffffffffffffff045075b9ff 0x13100000008800000000000cc00100000800000002026141f0000000000000000000000000000000000400020618000000000000000 = true := by decide +kernel

private theorem region208 : search 34 0x3adc73adc73adc73adc73adc7fffffffffffffffffffffffff000075b8ff 0x1d31080000aad41d00000001cc00101800c05000142626141f014000007390000000000000000000000040002061803fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region209 region212

private theorem region213 : search 34 0x3ffc73ffc73adc73adc73adc7fffffffffffffffffffffffff02827ff8ff 0xa250050000000000000008004050000000000000010000006390000000000000000000000000000000000c000000000000 = true := by decide +kernel

private theorem region207 : search 35 0x3adc73adc73adc73adc73adc7fffffffffffffffffffffffff000075b8ff 0x1d31080000aad41d00000001cc00101800c05000142626141f014000007390000000000000000000000040002061803fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region208 region213

private theorem region214 : search 35 0x7bdef7bdef7bdef7bdef7bdeffffffffffffffffffffffffff0000f7bdff 0x421000000a0c400000000014c00101800c0500004240000140140000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region206 : search 36 0x3adc73adc73adc73adc73adc7fffffffffffffffffffffffff000075b8ff 0x1d31080000aad41d00000001cc00101800c05000142626141f014000007390000000000000000000000040002061803fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region207 region214

private theorem region215 : search 36 0xffffffffffffffffffffffffffffffffffffffffffffffffff0001ffffff 0x14800101800c0500000000000000000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region205 : search 37 0x3adc73adc73adc73adc73adc7fffffffffffffffffffffffff000075b8ff 0x1d31080000aad41d00000001cc00101800c05000142626141f014000007390000000000000000000000040002061803fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region206 region215

private theorem region175 : search 38 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region176 region205

private theorem region217 : search 37 0xbefd7befd7befd7befd7befd7fffffffffffffffffffffffff00017dfaff 0x11000800000a001c00000001c800101800c0500000002600000000000042900000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region218 : search 37 0xbefd7befd7befd7befd7befd7fffffffffffffffffffffffff00017dfaff 0x11000800000a001c00000001c800101800c0500000002600000000000042900000000000000000000000000000000000000000000000 = true := by decide +kernel

private theorem region216 : search 38 0xbefd7befd7befd7befd7befd7fffffffffffffffffffffffff00017dfaff 0x11000800000a001c00000001c800101800c0500000002600000000000042900000000000000000000000000000000000000000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region217 region218

private theorem region174 : search 39 0x2a9432a9432a9432a9432a943fffffffffffffffffffffffff000055287f 0x1fd31cc00c1ebf45d500003ffcc00103900c074141ebfa6151f0b60007e7f9026dc0000000000000000004003f867ff3fe00000000000 = true :=
  use_split (by decide +kernel) (by decide +kernel) region175 region216

private theorem region0 : search 40 0x1f 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = true :=
  use_split (by decide +kernel) (by decide +kernel) region1 region174

theorem exhaustive : search 40 31 (2^445-1) = true := region0

theorem chosen {c : Paint} (hc : Normal c) :
    ∃ j : Fin 445, ∀ i < 40, fibre c 4 i → (choices i).testBit j.val = true := by
  have hp : Bounds1011.Check.Safe row 31 (fibre c 4) := by
    refine ⟨?_,(hc.safe 4).2⟩
    intro i h
    exact Nat.testBit_eq_false_of_lt
      ((by decide : 31 < 2^5).trans_le (Nat.pow_le_pow_right (by decide) h.1))
  obtain ⟨j,hj,t⟩ := select_candidate exhaustive hp
  have hl : j < 445 := by
    by_contra! hle
    have h : 2^445-1 < 2^j :=
      (by decide : 2^445-1 < 2^445).trans_le (Nat.pow_le_pow_right (by decide) hle)
    exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt h).symm.trans hj)
  exact ⟨⟨j,hl⟩,t⟩

#print axioms chosen
end Bounds1013.Example
