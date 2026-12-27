import ErdosGraph3.TwelveTrap

/-!
# Extra rows with π(11)=11 and π(0)=1

Each decision vector is indexed by the colour at the column being
queried. A closing leaf lists the three columns, then three rows.
-/

namespace Bounds811.Twelve
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private noncomputable def ask1_0 : Tree := .ask 8 ![
  .twice 1 8, .twice 0 8, .twice 5 8,
  .close 8 1 0 1 3 9, .twice 6 8, .close 8 4 0 2 3 4,
  .close 8 6 0 3 8 9, .close 8 1 0 1 3 7, .close 8 11 4 0 1 2,
  .close 8 4 0 0 5 11, .twice 4 8, .twice 11 8]

private noncomputable def ask1_1 : Tree := .ask 6 ![
  .twice 1 6, .twice 0 6, .twice 5 6,
  .close 6 4 0 4 10 11, ask1_0, .close 6 1 0 1 5 10,
  .close 6 4 1 1 5 7, .close 6 4 1 4 10 11, .close 6 4 1 1 10 11,
  .close 6 1 0 1 5 7, .twice 4 6, .twice 11 6]

private noncomputable def ask1_2 : Tree := .ask 4 ![
  .twice 1 4, .twice 0 4, .twice 5 4,
  .close 4 5 0 0 1 11, .close 4 11 1 5 7 9, .close 4 5 1 4 6 9,
  .close 4 5 0 1 4 11, .close 4 5 0 1 5 11, .close 4 5 0 2 4 10,
  .close 4 5 1 0 5 11, ask1_1, .twice 11 4]

private noncomputable def ask1_3 : Tree := .ask 3 ![
  .twice 1 3, .twice 0 3, .close 3 11 2 1 8 10,
  .twice 5 3, .twice 2 3, .twice 9 3,
  .close 3 9 0 3 4 11, .close 3 5 1 1 7 9, .close 3 5 1 3 7 9,
  .close 3 2 1 3 7 10, .close 3 9 5 8 9 10, .twice 11 3]

private noncomputable def ask1_4 : Tree := .ask 2 ![
  .twice 1 2, .twice 0 2, .close 2 5 1 5 6 9,
  .twice 5 2, ask1_3, .twice 9 2,
  .close 2 5 1 5 6 11, .close 2 9 5 0 5 7, .close 2 1 0 0 9 10,
  .close 2 9 0 0 4 7, .close 2 11 1 3 4 7, .twice 11 2]

private noncomputable def ask1_5 : Tree := .ask 10 ![
  .twice 1 10, .twice 0 10, .close 10 9 1 1 4 8,
  .twice 5 10, .twice 2 10, .close 10 9 1 0 1 8,
  .close 10 2 0 1 9 10, .close 10 1 0 0 3 7, .twice 9 10,
  .close 10 2 1 9 10 11, .close 10 11 0 5 7 9, .twice 11 10]

private noncomputable def ask1_6 : Tree := .ask 2 ![
  .twice 1 2, .twice 0 2, .close 2 5 1 5 6 9,
  .twice 5 2, ask1_5, .close 2 1 0 0 4 7,
  .close 2 5 1 5 6 11, .close 2 11 9 0 5 6, .twice 9 2,
  .close 2 9 0 0 1 8, .close 2 9 1 8 9 11, .twice 11 2]

private noncomputable def ask1_7 : Tree := .ask 9 ![
  .twice 1 9, .twice 0 9, .close 9 1 0 1 8 10,
  .twice 5 9, .close 9 11 5 1 2 7, ask1_4,
  .close 9 1 0 0 8 10, .close 9 5 0 0 2 10, ask1_6,
  .close 9 5 1 0 3 5, .close 9 1 0 8 9 10, .twice 11 9]

private noncomputable def ask1_8 : Tree := .ask 3 ![
  .twice 1 3, .twice 0 3, .close 3 9 0 1 3 11,
  .close 3 5 1 5 7 9, .close 3 9 0 0 1 11, .twice 5 3,
  .close 3 9 1 0 3 11, .twice 9 3, .close 3 9 0 1 9 11,
  .close 3 9 5 4 9 10, .close 3 5 1 4 5 9, .twice 11 3]

private noncomputable def ask1_9 : Tree := .ask 9 ![
  .twice 1 9, .twice 0 9, .close 9 1 0 1 8 10,
  .close 9 1 0 3 4 9, .close 9 5 0 0 4 10, .twice 5 9,
  .close 9 1 0 0 8 10, ask1_8, .close 9 5 1 4 8 9,
  .close 9 5 1 0 5 6, .close 9 1 0 8 9 10, .twice 11 9]

private noncomputable def ask1_10 : Tree := .ask 9 ![
  .twice 1 9, .twice 0 9, .twice 2 9,
  .close 9 1 0 3 4 9, .close 9 2 1 5 6 9, .close 9 5 2 1 5 6,
  .close 9 1 0 0 8 10, .twice 5 9, .close 9 5 0 0 2 7,
  .close 9 2 0 2 4 7, .close 9 1 0 8 9 10, .twice 11 9]

private noncomputable def ask1_11 : Tree := .ask 10 ![
  .twice 1 10, .twice 0 10, .close 10 5 2 0 5 9,
  .twice 2 10, .close 10 1 0 1 4 9, .close 10 5 1 0 1 8,
  .close 10 5 1 1 7 11, .twice 5 10, .close 10 2 0 0 4 11,
  .close 10 2 0 2 5 9, .close 10 11 0 5 7 9, .twice 11 10]

private noncomputable def ask1_12 : Tree := .ask 2 ![
  .twice 1 2, .twice 0 2, ask1_10,
  ask1_11, .close 2 5 0 5 7 11, .close 2 1 0 0 4 7,
  .close 2 5 0 2 7 11, .twice 5 2, .close 2 1 0 0 9 10,
  .close 2 5 0 0 1 8, .close 2 5 0 0 7 11, .twice 11 2]

private noncomputable def ask1_13 : Tree := .ask 2 ![
  .twice 1 2, .twice 0 2, .close 2 8 5 0 2 10,
  .close 2 8 5 0 5 10, .close 2 8 5 4 5 9, .close 2 1 0 0 4 7,
  .close 2 5 1 3 5 8, .close 2 5 0 0 1 8, .twice 8 2,
  .twice 5 2, .close 2 8 5 0 8 10, .twice 11 2]

private noncomputable def ask1_14 : Tree := .ask 8 ![
  .twice 1 8, .twice 0 8, .close 8 5 0 0 1 4,
  .close 8 1 0 1 3 9, .close 8 11 1 5 9 10, .close 8 5 0 1 4 5,
  .close 8 5 0 1 4 8, .close 8 1 0 1 3 7, ask1_13,
  .twice 5 8, .close 8 11 0 3 4 5, .twice 11 8]

private noncomputable def ask1_15 : Tree := .ask 5 ![
  .twice 1 5, .twice 0 5, ask1_2,
  ask1_7, .close 5 1 0 0 3 7, ask1_9,
  .close 5 1 0 1 4 8, ask1_12, .close 5 1 0 0 4 8,
  ask1_14, .close 5 1 0 4 5 8, .twice 11 5]

private noncomputable def ask1_16 : Tree := .ask 3 ![
  .twice 10 3, .twice 0 3, .twice 1 3,
  .close 3 4 0 0 8 9, .close 3 8 0 4 7 8, .close 3 8 1 6 8 10,
  .twice 4 3, .close 3 4 0 1 3 11, .twice 8 3,
  .close 3 8 1 1 6 10, .close 3 4 1 1 6 11, .twice 11 3]

private noncomputable def ask1_17 : Tree := .ask 8 ![
  .twice 10 8, .twice 0 8, .twice 1 8,
  .close 8 4 1 0 4 11, .close 8 4 1 4 6 10, .close 8 11 10 1 6 9,
  .twice 4 8, .close 8 10 1 1 3 11, ask1_16,
  .close 8 4 1 6 8 10, .close 8 10 0 0 7 9, .twice 11 8]

private noncomputable def ask1_18 : Tree := .ask 4 ![
  .twice 10 4, .twice 0 4, .twice 1 4,
  .close 4 10 0 2 9 10, .close 4 10 0 1 3 4, .close 4 11 10 3 7 9,
  ask1_17, .close 4 1 0 1 5 8, .close 4 1 0 0 2 10,
  .close 4 1 0 0 5 8, .close 4 1 0 4 5 8, .twice 11 4]

private noncomputable def ask1_19 : Tree := .ask 6 ![
  .close 6 3 1 0 1 9, .twice 0 6, .twice 1 6,
  .close 6 11 3 0 5 10, .close 6 10 0 1 3 10, .twice 10 6,
  .twice 4 6, .close 6 3 1 0 3 9, .close 6 4 3 3 5 7,
  .twice 3 6, .close 6 3 1 3 5 11, .twice 11 6]

private noncomputable def ask1_20 : Tree := .ask 3 ![
  .close 3 4 1 0 1 11, .twice 0 3, .twice 1 3,
  .close 3 4 0 0 8 9, .close 3 10 1 0 2 10, .twice 10 3,
  .twice 4 3, .close 3 4 0 1 3 11, .close 3 4 0 1 4 11,
  ask1_19, .close 3 4 1 1 6 11, .twice 11 3]

private noncomputable def ask1_21 : Tree := .ask 4 ![
  .close 4 11 10 3 7 9, .twice 0 4, .twice 1 4,
  .close 4 10 0 0 3 11, .close 4 10 0 0 5 9, .twice 10 4,
  ask1_20, .close 4 1 0 1 5 8, .close 4 1 0 0 2 10,
  .close 4 1 0 0 5 8, .close 4 1 0 4 5 8, .twice 11 4]

private noncomputable def ask1_22 : Tree := .ask 4 ![
  .close 4 9 1 6 9 11, .twice 0 4, .twice 1 4,
  .close 4 10 9 0 7 9, .close 4 10 9 0 5 9, .twice 9 4,
  .twice 10 4, .close 4 1 0 1 5 8, .close 4 1 0 0 2 10,
  .close 4 1 0 0 5 8, .close 4 1 0 4 5 8, .twice 11 4]

private noncomputable def ask1_23 : Tree := .ask 5 ![
  .close 5 2 1 5 6 9, .twice 0 5, .twice 1 5,
  .twice 2 5, .close 5 1 0 0 3 10, .close 5 1 0 2 4 5,
  .twice 10 5, .close 5 9 2 0 7 9, .close 5 2 1 2 6 9,
  .close 5 2 1 0 1 3, .twice 9 5, .twice 11 5]

private noncomputable def ask1_24 : Tree := .ask 2 ![
  .close 2 10 9 0 8 9, .twice 0 2, .twice 1 2,
  ask1_23, .close 2 10 0 1 9 10, .close 2 1 0 2 5 10,
  .twice 10 2, .close 2 10 0 0 1 9, .close 2 1 0 1 4 8,
  .close 2 9 1 1 3 10, .twice 9 2, .twice 11 2]

private noncomputable def ask1_25 : Tree := .ask 9 ![
  .close 9 1 0 1 8 10, .twice 0 9, .twice 1 9,
  .close 9 10 0 2 9 11, .close 9 10 1 2 10 11, ask1_22,
  .twice 10 9, .close 9 1 0 1 2 10, .close 9 10 0 0 4 7,
  .close 9 10 0 4 7 9, ask1_24, .twice 11 9]

private noncomputable def ask1_26 : Tree := .ask 2 ![
  .twice 4 2, .twice 0 2, .twice 1 2,
  .close 2 5 4 2 7 11, .close 2 5 0 5 7 11, .close 2 1 0 2 5 10,
  .close 2 5 0 2 7 11, .twice 5 2, .twice 10 2,
  .close 2 5 0 0 1 8, .close 2 5 0 0 7 11, .twice 11 2]

private noncomputable def ask1_27 : Tree := .ask 5 ![
  .twice 4 5, .twice 0 5, .twice 1 5,
  .close 5 4 1 0 1 11, .close 5 1 0 0 3 10, .close 5 1 0 2 4 5,
  .close 5 11 0 4 8 10, ask1_26, .twice 10 5,
  .close 5 4 1 0 5 11, .close 5 10 4 3 4 7, .twice 11 5]

private noncomputable def ask1_28 : Tree := .ask 7 ![
  .close 7 10 4 0 3 4, .twice 0 7, .twice 1 7,
  .close 7 4 1 4 6 9, .twice 4 7, .close 7 2 0 1 7 10,
  .twice 2 7, .close 7 10 4 3 4 5, .twice 10 7,
  .close 7 2 1 2 3 10, .close 7 2 0 7 9 10, .twice 11 7]

private noncomputable def ask1_29 : Tree := .ask 2 ![
  .close 2 10 1 0 3 10, .twice 0 2, .twice 1 2,
  .close 2 10 0 0 4 11, .twice 4 2, .close 2 1 0 2 5 10,
  ask1_28, .close 2 10 1 0 1 3, .twice 10 2,
  .close 2 10 4 3 5 10, .close 2 10 1 2 4 8, .twice 11 2]

private noncomputable def ask1_30 : Tree := .ask 4 ![
  ask1_27, .twice 0 4, .twice 1 4,
  .close 4 10 1 2 4 11, ask1_29, .close 4 10 1 1 2 11,
  .close 4 10 1 0 8 10, .close 4 1 0 1 5 8, .twice 10 4,
  .close 4 1 0 0 5 8, .close 4 1 0 4 5 8, .twice 11 4]

private noncomputable def ask1_31 : Tree := .ask 10 ![
  ask1_18, .twice 0 10, .twice 1 10,
  .close 10 1 0 0 2 3, .close 10 1 0 1 4 5, ask1_21,
  ask1_25, .close 10 11 1 0 3 8, ask1_30,
  .close 10 1 0 1 2 3, .close 10 1 0 2 3 10, .twice 11 10]

private noncomputable def ask1_32 : Tree := .ask 2 ![
  .twice 4 2, .twice 0 2, .twice 6 2,
  .twice 1 2, .close 2 10 1 2 4 11, .close 2 4 1 0 4 7,
  .close 2 6 0 1 2 7, .close 2 6 4 2 5 7, .twice 10 2,
  .close 2 6 4 0 4 9, .close 2 11 6 1 4 9, .twice 11 2]

private noncomputable def ask1_33 : Tree := .ask 6 ![
  .twice 4 6, .twice 0 6, ask1_32,
  .twice 1 6, .close 6 10 1 0 3 6, .close 6 4 0 2 4 9,
  .close 6 11 1 0 4 7, .close 6 10 0 7 10 11, .twice 10 6,
  .close 6 10 1 3 6 8, .close 6 4 0 4 5 10, .twice 11 6]

private noncomputable def ask1_34 : Tree := .ask 8 ![
  .twice 4 8, .twice 0 8, .close 8 10 4 2 10 11,
  .twice 1 8, .close 8 1 0 0 4 5, .close 8 1 0 1 4 5,
  .close 8 2 1 1 3 5, .twice 2 8, .close 8 4 0 0 1 5,
  .twice 10 8, .close 8 1 0 4 5 8, .twice 11 8]

private noncomputable def ask1_35 : Tree := .ask 2 ![
  .twice 4 2, .twice 0 2, .close 2 11 10 3 5 7,
  .twice 1 2, .close 2 10 1 2 9 11, .close 2 4 1 0 4 7,
  .close 2 10 0 1 2 9, ask1_34, .close 2 4 1 0 3 4,
  .twice 10 2, .close 2 10 1 2 3 7, .twice 11 2]

private noncomputable def ask1_36 : Tree := .ask 10 ![
  .twice 4 10, .twice 0 10, .close 10 1 0 0 2 3,
  .twice 1 10, .close 10 4 0 1 3 4, .close 10 1 0 0 2 9,
  .close 10 4 1 4 6 11, .close 10 4 1 4 7 9, ask1_33,
  ask1_35, .close 10 11 0 5 7 9, .twice 11 10]

private noncomputable def ask1_37 : Tree := .ask 7 ![
  .close 7 5 0 3 7 8, .twice 0 7, .twice 4 7,
  .twice 1 7, .twice 5 7, .close 7 11 5 3 8 9,
  .close 7 5 0 1 7 11, .twice 8 7, .close 7 5 1 3 7 9,
  .close 7 5 0 0 1 11, .close 7 4 1 4 6 8, .twice 11 7]

private noncomputable def ask1_38 : Tree := .ask 5 ![
  .close 5 4 1 0 1 11, .twice 0 5, .twice 4 5,
  .twice 1 5, ask1_37, .close 5 8 4 4 6 7,
  .close 5 4 0 1 4 11, .twice 8 5, .close 5 4 0 2 4 10,
  .close 5 8 0 2 5 11, .close 5 8 4 4 7 11, .twice 11 5]

private noncomputable def ask1_39 : Tree := .ask 7 ![
  .close 7 3 0 0 1 10, .twice 0 7, .twice 4 7,
  .twice 1 7, .close 7 4 1 4 6 9, .close 7 3 1 2 7 8,
  .close 7 8 1 1 4 6, .twice 3 7, .twice 8 7,
  .close 7 11 3 0 1 10, .close 7 3 0 0 8 9, .twice 11 7]

private noncomputable def ask1_40 : Tree := .ask 9 ![
  .close 9 1 0 3 4 9, .twice 0 9, .twice 4 9,
  .twice 1 9, .close 9 3 1 1 5 7, .close 9 3 1 5 7 9,
  .close 9 3 1 3 5 7, .close 9 3 1 0 2 9, .twice 8 9,
  .twice 3 9, .close 9 11 8 3 5 7, .twice 11 9]

private noncomputable def ask1_41 : Tree := .ask 3 ![
  .close 3 8 0 7 8 9, .twice 0 3, .twice 4 3,
  .twice 1 3, .close 3 4 1 0 1 2, .close 3 8 4 2 8 9,
  .close 3 4 0 0 1 11, ask1_39, .twice 8 3,
  ask1_40, .close 3 4 0 0 10 11, .twice 11 3]

private noncomputable def ask1_42 : Tree := .ask 3 ![
  .close 3 8 0 0 7 9, .twice 0 3, .twice 4 3,
  .twice 1 3, .twice 10 3, .close 3 10 8 5 10 11,
  .close 3 4 0 0 1 11, .close 3 10 8 4 10 11, .close 3 10 0 4 10 11,
  .twice 8 3, .close 3 4 0 0 10 11, .twice 11 3]

private noncomputable def ask1_43 : Tree := .ask 10 ![
  .close 10 8 4 2 10 11, .twice 0 10, .twice 4 10,
  .twice 1 10, ask1_42, .close 10 1 0 0 2 9,
  .close 10 11 4 5 7 9, .close 10 4 1 4 8 9, .close 10 4 1 2 4 11,
  .twice 8 10, .close 10 11 0 5 7 9, .twice 11 10]

private noncomputable def ask1_44 : Tree := .ask 8 ![
  .close 8 1 0 1 3 9, .twice 0 8, .twice 4 8,
  .twice 1 8, .close 8 1 0 0 4 5, .close 8 1 0 1 4 5,
  .close 8 4 1 0 4 11, ask1_38, ask1_41,
  ask1_43, .close 8 1 0 4 5 8, .twice 11 8]

private noncomputable def ask1_45 : Tree := .ask 6 ![
  .close 6 7 0 1 2 7, .twice 0 6, .close 6 7 3 2 7 9,
  .twice 1 6, .twice 4 6, .close 6 7 4 1 4 9,
  .twice 7 6, .twice 3 6, .close 6 7 4 1 7 9,
  .close 6 7 3 4 7 9, .close 6 4 1 2 6 7, .twice 11 6]

private noncomputable def ask1_46 : Tree := .ask 7 ![
  .close 7 3 0 0 1 10, .twice 0 7, .close 7 3 1 2 3 8,
  .twice 1 7, .twice 4 7, .close 7 3 1 2 7 8,
  ask1_45, .twice 3 7, .close 7 3 0 7 8 9,
  .close 7 4 0 0 3 8, .close 7 3 0 0 8 9, .twice 11 7]

private noncomputable def ask1_47 : Tree := .ask 6 ![
  .close 6 5 0 4 5 8, .twice 0 6, .close 6 5 1 0 3 5,
  .twice 1 6, .twice 4 6, .close 6 5 4 0 4 8,
  .close 6 4 1 0 3 4, .close 6 11 0 3 5 10, .twice 3 6,
  .twice 5 6, .close 6 4 1 2 6 7, .twice 11 6]

private noncomputable def ask1_48 : Tree := .ask 5 ![
  .close 5 3 1 3 7 9, .twice 0 5, .close 5 4 3 5 7 10,
  .twice 1 5, .twice 4 5, .close 5 4 3 2 5 8,
  .close 5 3 1 2 3 8, .close 5 4 0 1 5 8, .twice 3 5,
  ask1_47, .close 5 4 0 3 5 10, .twice 11 5]

private noncomputable def ask1_49 : Tree := .ask 3 ![
  .close 3 4 0 1 3 5, .twice 0 3, .close 3 4 1 0 1 2,
  .twice 1 3, .twice 4 3, .close 3 4 1 0 2 4,
  .close 3 4 1 1 6 7, ask1_46, ask1_48,
  .close 3 4 1 0 2 3, .close 3 4 0 3 5 8, .twice 11 3]

private noncomputable def ask1_50 : Tree := .ask 5 ![
  .twice 3 5, .twice 0 5, .close 5 2 1 0 1 3,
  .twice 1 5, .close 5 4 0 1 4 8, .close 5 3 1 5 7 9,
  .twice 4 5, .close 5 2 0 0 1 8, .close 5 2 0 2 4 11,
  .twice 2 5, .close 5 3 2 0 3 11, .twice 11 5]

private noncomputable def ask1_51 : Tree := .ask 2 ![
  .twice 3 2, .twice 0 2, .close 2 3 0 0 5 8,
  .twice 1 2, .close 2 3 1 3 4 5, .close 2 4 1 0 1 7,
  .twice 4 2, .close 2 3 1 0 3 4, .close 2 4 1 0 1 3,
  ask1_50, .close 2 3 0 0 4 8, .twice 11 2]

private noncomputable def ask1_52 : Tree := .ask 8 ![
  .close 8 1 0 1 3 9, .twice 0 8, .close 8 4 1 0 4 11,
  .twice 1 8, .twice 7 8, .twice 3 8,
  .twice 4 8, .close 8 7 4 4 5 6, .close 8 7 1 4 6 7,
  .close 8 7 3 4 7 11, .close 8 1 0 4 5 8, .twice 11 8]

private noncomputable def ask1_53 : Tree := .ask 7 ![
  .close 7 4 0 0 3 10, .twice 0 7, .close 7 3 0 3 10 11,
  .twice 1 7, ask1_52, .twice 3 7,
  .twice 4 7, .close 7 3 1 2 7 8, .close 7 3 0 5 7 9,
  .close 7 4 3 0 4 9, .close 7 3 0 0 5 9, .twice 11 7]

private noncomputable def ask1_54 : Tree := .ask 7 ![
  .close 7 4 0 0 3 10, .twice 0 7, .close 7 4 3 6 7 11,
  .twice 1 7, .close 7 6 1 2 7 11, .close 7 4 3 0 4 9,
  .twice 4 7, .close 7 6 3 0 6 10, .close 7 4 0 0 9 10,
  .twice 3 7, .twice 6 7, .twice 11 7]

private noncomputable def ask1_55 : Tree := .ask 6 ![
  .close 6 4 3 4 5 7, .twice 0 6, .close 6 3 0 3 5 7,
  .twice 1 6, .close 6 4 1 0 3 4, .close 6 4 3 0 3 9,
  .twice 4 6, .close 6 4 1 4 7 8, .close 6 4 1 1 7 8,
  .twice 3 6, ask1_54, .twice 11 6]

private noncomputable def ask1_56 : Tree := .ask 3 ![
  ask1_51, .twice 0 3, .close 3 4 0 0 1 11,
  .twice 1 3, .close 3 4 1 1 6 7, ask1_53,
  .twice 4 3, .close 3 4 0 1 3 11, .close 3 4 0 1 4 11,
  ask1_55, .close 3 11 1 2 5 9, .twice 11 3]

private noncomputable def ask1_57 : Tree := .ask 4 ![
  ask1_36, .twice 0 4, ask1_44,
  .twice 1 4, ask1_49, .close 4 11 1 7 8 9,
  ask1_56, .close 4 1 0 1 2 3, .close 4 1 0 4 8 9,
  .close 4 1 0 0 2 3, .close 4 1 0 2 3 4, .twice 11 4]

private noncomputable def ask1_58 : Tree := .ask 3 ![
  .close 3 2 1 3 7 10, .twice 0 3, .close 3 11 5 1 6 7,
  .twice 5 3, .twice 1 3, .close 3 2 0 0 5 11,
  .close 3 2 1 1 5 11, .close 3 6 1 3 4 11, .close 3 6 1 1 2 10,
  .twice 2 3, .twice 6 3, .twice 11 3]

private noncomputable def ask1_59 : Tree := .ask 2 ![
  .close 2 6 0 2 4 9, .twice 0 2, .close 2 11 6 1 4 9,
  .twice 5 2, .twice 1 2, .close 2 1 0 1 4 7,
  .close 2 5 1 2 3 7, .close 2 5 1 2 7 9, .close 2 1 0 1 9 10,
  ask1_58, .twice 6 2, .twice 11 2]

private noncomputable def ask1_60 : Tree := .ask 6 ![
  .close 6 5 1 0 1 7, .twice 0 6, .close 6 5 1 1 2 11,
  .twice 5 6, .twice 1 6, .close 6 5 0 1 5 10,
  .close 6 1 0 1 3 10, .close 6 11 0 3 5 10, .close 6 11 1 0 7 9,
  .close 6 1 0 1 3 9, ask1_59, .twice 11 6]

private noncomputable def ask1_61 : Tree := .ask 3 ![
  .twice 6 3, .twice 0 3, .close 3 7 5 0 3 9,
  .close 3 6 5 0 5 8, .twice 1 3, .twice 5 3,
  .close 3 5 1 2 4 5, .close 3 7 6 0 7 10, .close 3 7 5 3 4 10,
  .twice 7 3, .close 3 6 1 1 4 11, .twice 11 3]

private noncomputable def ask1_62 : Tree := .ask 7 ![
  .twice 6 7, .twice 0 7, .close 7 5 0 0 3 10,
  .close 7 11 6 1 5 8, .twice 1 7, .twice 5 7,
  .close 7 6 0 1 2 7, .close 7 5 0 0 1 10, .close 7 6 0 1 5 7,
  ask1_61, .close 7 6 5 0 1 5, .twice 11 7]

private noncomputable def ask1_63 : Tree := .ask 6 ![
  ask1_62, .twice 0 6, .close 6 5 1 1 2 9,
  .close 6 5 0 1 5 10, .twice 1 6, .twice 5 6,
  .close 6 1 0 1 3 10, .close 6 11 0 3 5 10, .close 6 11 1 0 7 9,
  .close 6 1 0 1 3 9, .close 6 5 0 4 5 10, .twice 11 6]

private noncomputable def ask1_64 : Tree := .ask 9 ![
  .close 9 2 1 5 6 9, .twice 0 9, .twice 2 9,
  .close 9 2 0 1 2 10, .twice 1 9, .close 9 2 1 1 5 6,
  .close 9 2 1 2 5 6, .twice 5 9, .close 9 5 0 0 2 7,
  .close 9 2 0 2 4 7, .close 9 5 2 1 6 9, .twice 11 9]

private noncomputable def ask1_65 : Tree := .ask 2 ![
  .close 2 5 1 4 5 11, .twice 0 2, ask1_64,
  .close 2 5 1 2 7 9, .twice 1 2, .close 2 1 0 1 4 7,
  .close 2 5 0 2 7 11, .twice 5 2, .close 2 1 0 1 9 10,
  .close 2 5 0 0 1 8, .close 2 5 0 0 7 11, .twice 11 2]

private noncomputable def ask1_66 : Tree := .ask 8 ![
  .close 8 11 1 5 9 10, .twice 0 8, .close 8 5 0 0 1 4,
  .close 8 1 0 0 4 5, .twice 1 8, .close 8 5 0 1 4 5,
  .close 8 5 0 1 4 8, .close 8 5 0 2 5 11, .close 8 1 0 0 4 7,
  .twice 5 8, .close 8 11 0 3 4 5, .twice 11 8]

private noncomputable def ask1_67 : Tree := .ask 8 ![
  .close 8 11 1 5 9 10, .twice 0 8, .close 8 6 1 3 6 11,
  .twice 6 8, .twice 1 8, .close 8 5 1 4 5 9,
  .close 8 5 1 3 5 10, .close 8 6 0 3 5 8, .close 8 1 0 0 4 7,
  .close 8 6 0 4 5 8, .twice 5 8, .twice 11 8]

private noncomputable def ask1_68 : Tree := .ask 6 ![
  .close 6 5 1 1 7 9, .twice 0 6, .close 6 5 0 3 5 7,
  ask1_67, .twice 1 6, .close 6 5 0 4 5 10,
  .close 6 1 0 1 3 10, .close 6 11 0 3 5 10, .close 6 11 1 0 7 9,
  .close 6 1 0 1 3 9, .twice 5 6, .twice 11 6]

private noncomputable def ask1_69 : Tree := .ask 5 ![
  .close 5 1 0 0 3 7, .twice 0 5, .close 5 1 0 0 3 10,
  ask1_60, .twice 1 5, ask1_63,
  .close 5 11 0 4 8 10, ask1_65, .close 5 11 1 2 3 9,
  ask1_66, ask1_68, .twice 11 5]

private noncomputable def ask1_70 : Tree := .ask 5 ![
  .close 5 8 0 1 7 8, .twice 0 5, .close 5 1 0 2 4 5,
  .twice 2 5, .twice 6 5, .twice 1 5,
  .close 5 11 0 4 8 10, .twice 8 5, .close 5 6 2 2 3 11,
  .close 5 6 1 0 1 10, .close 5 8 1 1 7 10, .twice 11 5]

private noncomputable def ask1_71 : Tree := .ask 8 ![
  .close 8 6 2 6 7 10, .twice 0 8, .close 8 6 1 2 6 11,
  .twice 2 8, .twice 6 8, .twice 1 8,
  .close 8 2 1 1 6 11, ask1_70, .close 8 1 0 1 4 7,
  .close 8 6 0 8 9 11, .close 8 11 0 3 4 5, .twice 11 8]

private noncomputable def ask1_72 : Tree := .ask 3 ![
  .twice 8 3, .twice 0 3, .close 3 2 0 0 1 10,
  .twice 2 3, .close 3 2 1 2 4 5, .twice 1 3,
  .twice 6 3, .close 3 2 1 0 2 4, .close 3 8 0 7 8 9,
  .close 3 2 0 0 1 4, .close 3 8 1 5 8 10, .twice 11 3]

private noncomputable def ask1_73 : Tree := .ask 8 ![
  ask1_72, .twice 0 8, .close 8 6 0 2 4 8,
  .twice 2 8, .close 8 6 0 3 8 9, .twice 1 8,
  .twice 6 8, .close 8 6 1 4 8 10, .close 8 1 0 1 4 7,
  .close 8 11 2 1 5 7, .close 8 6 1 1 4 10, .twice 11 8]

private noncomputable def ask1_74 : Tree := .ask 9 ![
  .close 9 10 1 0 8 10, .twice 0 9, .close 9 2 0 1 2 10,
  .twice 2 9, .close 9 2 0 1 9 10, .twice 1 9,
  .twice 10 9, .close 9 10 1 7 10 11, .close 9 2 0 2 4 11,
  .close 9 10 0 4 7 9, .twice 6 9, .twice 11 9]

private noncomputable def ask1_75 : Tree := .ask 10 ![
  .close 10 6 2 0 4 10, .twice 0 10, .close 10 6 2 2 3 7,
  .twice 2 10, .close 10 2 0 5 9 10, .twice 1 10,
  ask1_74, .close 10 1 0 0 5 7, .close 10 2 0 0 4 11,
  .close 10 1 0 1 2 9, .twice 6 10, .twice 11 10]

private noncomputable def ask1_76 : Tree := .ask 6 ![
  .close 6 1 0 1 5 10, .twice 0 6, .close 6 2 1 0 1 4,
  .twice 2 6, ask1_71, .twice 1 6,
  ask1_73, .close 6 2 1 2 5 11, .close 6 1 0 1 2 9,
  .close 6 2 1 1 5 11, ask1_75, .twice 11 6]

private noncomputable def ask1_77 : Tree := .ask 6 ![
  .close 6 1 0 1 5 10, .twice 0 6, .twice 8 6,
  .twice 5 6, .close 6 8 1 2 6 11, .twice 1 6,
  .twice 2 6, .close 6 8 0 2 8 11, .close 6 1 0 1 2 9,
  .close 6 5 0 3 5 8, .close 6 8 1 1 2 11, .twice 11 6]

private noncomputable def ask1_78 : Tree := .ask 5 ![
  .close 5 8 0 0 2 3, .twice 0 5, .twice 8 5,
  ask1_77, .close 5 11 2 8 9 10, .twice 1 5,
  .twice 2 5, .close 5 1 0 2 5 7, .close 5 2 0 2 8 10,
  .close 5 8 0 0 1 4, .close 5 8 1 1 4 9, .twice 11 5]

private noncomputable def ask1_79 : Tree := .ask 10 ![
  .close 10 8 2 0 8 11, .twice 0 10, .close 10 8 0 0 7 11,
  .close 10 1 0 0 2 9, .close 10 2 0 1 9 10, .twice 1 10,
  .twice 2 10, .twice 8 10, .close 10 8 0 0 1 5,
  .close 10 1 0 1 2 9, .close 10 1 0 2 9 10, .twice 11 10]

private noncomputable def ask1_80 : Tree := .ask 8 ![
  .close 8 2 1 6 8 11, .twice 0 8, ask1_78,
  .close 8 1 0 1 4 5, .close 8 2 1 2 6 11, .twice 1 8,
  .twice 2 8, ask1_79, .close 8 1 0 1 4 7,
  .close 8 2 1 1 5 10, .close 8 11 0 3 4 5, .twice 11 8]

private noncomputable def ask1_81 : Tree := .ask 5 ![
  .close 5 4 1 4 6 9, .twice 0 5, .twice 4 5,
  .close 5 4 0 0 1 11, .close 5 2 0 5 7 11, .twice 1 5,
  .twice 7 5, .twice 2 5, .close 5 4 0 2 4 10,
  .close 5 2 0 0 1 8, .close 5 2 0 0 7 11, .twice 11 5]

private noncomputable def ask1_82 : Tree := .ask 6 ![
  .close 6 1 0 1 5 10, .twice 0 6, .close 6 4 2 2 7 8,
  .close 6 2 1 2 5 11, .twice 4 6, .twice 1 6,
  .twice 7 6, .twice 2 6, .close 6 1 0 1 2 9,
  .close 6 4 2 3 4 9, .close 6 2 0 2 7 11, .twice 11 6]

private noncomputable def ask1_83 : Tree := .ask 4 ![
  .close 4 2 1 4 5 11, .twice 0 4, ask1_81,
  .close 4 11 1 7 8 9, ask1_82, .twice 1 4,
  .twice 7 4, .twice 2 4, .close 4 7 0 0 9 10,
  .close 4 2 1 2 5 11, .close 4 2 1 4 7 8, .twice 11 4]

private noncomputable def ask1_84 : Tree := .ask 6 ![
  .close 6 1 0 1 5 10, .twice 0 6, .close 6 7 0 2 7 11,
  .close 6 2 1 2 5 11, .close 6 7 1 1 4 9, .twice 1 6,
  .close 6 9 0 3 8 9, .twice 2 6, .close 6 1 0 1 2 9,
  .twice 9 6, .twice 7 6, .twice 11 6]

private noncomputable def ask1_85 : Tree := .ask 9 ![
  .close 9 7 0 0 8 10, .twice 0 9, .close 9 7 0 7 8 10,
  .close 9 7 0 8 9 10, .close 9 11 7 0 5 8, .twice 1 9,
  .close 9 7 0 0 2 11, .twice 2 9, .close 9 11 2 0 5 6,
  ask1_84, .twice 7 9, .twice 11 9]

private noncomputable def ask1_86 : Tree := .ask 7 ![
  .close 7 2 1 0 4 7, .twice 0 7, .close 7 2 1 0 2 4,
  .close 7 2 0 2 5 9, .close 7 2 0 5 7 9, .twice 1 7,
  ask1_83, .twice 2 7, .close 7 2 0 0 5 9,
  .close 7 2 0 1 2 8, ask1_85, .twice 11 7]

private noncomputable def ask1_87 : Tree := .ask 3 ![
  .twice 5 3, .twice 0 3, .close 3 10 0 0 1 5,
  .close 3 5 1 5 7 9, .twice 10 3, .twice 1 3,
  .close 3 5 2 5 8 9, .close 3 11 1 2 8 10, .twice 2 3,
  .close 3 5 2 4 5 9, .close 3 5 1 4 5 9, .twice 11 3]

private noncomputable def ask1_88 : Tree := .ask 10 ![
  .twice 5 10, .twice 0 10, .close 10 2 0 0 1 4,
  .close 10 1 0 0 2 9, ask1_87, .twice 1 10,
  .close 10 11 5 2 4 9, .close 10 1 0 0 5 7, .twice 2 10,
  .close 10 1 0 1 2 9, .close 10 1 0 2 9 10, .twice 11 10]

private noncomputable def ask1_89 : Tree := .ask 8 ![
  .close 8 5 2 0 3 5, .twice 0 8, .twice 6 8,
  .twice 5 8, .close 8 6 1 2 6 11, .twice 1 8,
  .close 8 6 0 2 4 8, .close 8 6 0 2 8 11, .twice 2 8,
  .close 8 5 2 0 5 10, .close 8 6 1 1 2 11, .twice 11 8]

private noncomputable def ask1_90 : Tree := .ask 6 ![
  .close 6 1 0 1 5 10, .twice 0 6, ask1_89,
  .twice 5 6, .close 6 5 2 2 3 11, .twice 1 6,
  .close 6 2 0 1 2 9, .close 6 2 0 2 8 11, .twice 2 6,
  .close 6 2 1 1 8 11, .close 6 5 2 3 6 11, .twice 11 6]

private noncomputable def ask1_91 : Tree := .ask 5 ![
  ask1_88, .twice 0 5, .close 5 1 0 2 4 5,
  ask1_90, .close 5 2 0 5 8 10, .twice 1 5,
  .close 5 2 0 2 8 10, .close 5 1 0 2 5 7, .twice 2 5,
  .close 5 2 0 2 4 11, .close 5 2 0 0 8 10, .twice 11 5]

private noncomputable def ask1_92 : Tree := .ask 4 ![
  .twice 10 4, .twice 0 4, .close 4 3 0 0 10 11,
  .close 4 2 1 0 2 7, .close 4 3 0 3 5 8, .twice 1 4,
  .close 4 3 1 4 6 11, .close 4 2 1 2 5 11, .close 4 3 0 4 10 11,
  .twice 2 4, .twice 3 4, .twice 11 4]

private noncomputable def ask1_93 : Tree := .ask 3 ![
  .twice 10 3, .twice 0 3, .close 3 2 1 0 2 10,
  .close 3 2 0 0 1 4, .close 3 2 1 2 7 10, .twice 1 3,
  .close 3 10 0 0 4 7, .close 3 10 0 1 9 10, .close 3 10 0 4 7 10,
  .twice 2 3, ask1_92, .twice 11 3]

private noncomputable def ask1_94 : Tree := .ask 5 ![
  .twice 3 5, .twice 0 5, .close 5 1 0 2 4 5,
  .close 5 3 1 5 7 9, .twice 10 5, .twice 1 5,
  .close 5 11 0 4 8 10, .close 5 1 0 2 5 7, .close 5 2 0 2 4 11,
  .twice 2 5, .close 5 3 1 4 5 9, .twice 11 5]

private noncomputable def ask1_95 : Tree := .ask 4 ![
  .close 4 10 0 1 3 4, .twice 0 4, .close 4 3 0 0 10 11,
  .close 4 2 1 0 2 7, .twice 10 4, .twice 1 4,
  .close 4 3 1 4 6 11, .close 4 2 1 2 5 11, .close 4 3 0 4 10 11,
  .twice 2 4, .twice 3 4, .twice 11 4]

private noncomputable def ask1_96 : Tree := .ask 3 ![
  ask1_94, .twice 0 3, .close 3 2 1 0 2 10,
  .close 3 2 0 0 1 4, .twice 10 3, .twice 1 3,
  .close 3 10 0 0 4 11, .close 3 11 1 2 8 10, .close 3 10 0 4 10 11,
  .twice 2 3, ask1_95, .twice 11 3]

private noncomputable def ask1_97 : Tree := .ask 4 ![
  .close 4 3 1 0 4 11, .twice 0 4, .close 4 3 0 0 1 11,
  .close 4 2 1 0 2 7, .close 4 10 2 3 5 10, .twice 1 4,
  .twice 3 4, .close 4 2 1 2 5 11, .twice 10 4,
  .twice 2 4, .close 4 3 1 4 6 11, .twice 11 4]

private noncomputable def ask1_98 : Tree := .ask 3 ![
  .close 3 10 0 4 7 10, .twice 0 3, .close 3 2 1 0 2 10,
  .close 3 2 0 0 1 4, .close 3 2 1 2 7 10, .twice 1 3,
  ask1_97, .close 3 11 1 2 8 10, .twice 10 3,
  .twice 2 3, .close 3 10 1 6 8 10, .twice 11 3]

private noncomputable def ask1_99 : Tree := .ask 10 ![
  ask1_93, .twice 0 10, .close 10 11 2 3 5 7,
  .close 10 1 0 0 2 9, ask1_96, .twice 1 10,
  .close 10 2 0 1 2 9, .close 10 1 0 0 5 7, ask1_98,
  .twice 2 10, .close 10 1 0 2 9 10, .twice 11 10]

private noncomputable def ask1_100 : Tree := .ask 2 ![
  .close 2 1 0 0 4 7, .twice 0 2, .close 2 1 0 2 5 10,
  ask1_76, .close 2 1 0 1 4 7, .twice 1 2,
  ask1_80, ask1_86, ask1_91,
  ask1_99, .close 2 1 0 2 4 7, .twice 11 2]

private noncomputable def ask1_101 : Tree := .ask 5 ![
  .twice 6 5, .twice 0 5, .close 5 6 0 1 5 7,
  .close 5 2 1 2 6 11, .twice 7 5, .close 5 11 7 3 8 9,
  .twice 1 5, .close 5 1 0 1 8 10, .twice 2 5,
  .close 5 2 0 2 4 11, .close 5 2 0 0 8 10, .twice 11 5]

private noncomputable def ask1_102 : Tree := .ask 2 ![
  .twice 6 2, .twice 0 2, .close 2 6 0 2 4 8,
  .close 2 6 1 0 6 7, .twice 7 2, .close 2 7 0 5 7 11,
  .twice 1 2, .close 2 7 0 5 7 9, ask1_101,
  .close 2 11 1 0 3 7, .close 2 6 0 2 4 9, .twice 11 2]

private noncomputable def ask1_103 : Tree := .ask 9 ![
  .twice 6 9, .twice 0 9, .close 9 2 1 2 5 6,
  .close 9 2 0 1 9 10, .twice 2 9, .close 9 11 7 0 4 8,
  .twice 1 9, .close 9 1 0 0 2 10, .close 9 6 0 1 2 9,
  .twice 7 9, .close 9 2 1 2 10 11, .twice 11 9]

private noncomputable def ask1_104 : Tree := .ask 2 ![
  .twice 6 2, .twice 0 2, .close 2 6 0 2 4 8,
  .close 2 6 1 0 6 7, ask1_103, .close 2 7 1 0 2 11,
  .twice 1 2, .close 2 7 0 1 2 8, .close 2 7 1 1 3 10,
  .twice 7 2, .close 2 6 0 2 4 9, .twice 11 2]

private noncomputable def ask1_105 : Tree := .ask 7 ![
  .twice 6 7, .twice 0 7, .close 7 6 1 0 5 6,
  .close 7 11 6 1 5 8, ask1_102, .close 7 6 1 0 1 5,
  .twice 1 7, .close 7 6 1 0 5 7, .close 7 6 0 1 5 7,
  ask1_104, .close 7 6 1 4 6 10, .twice 11 7]

private noncomputable def ask1_106 : Tree := .ask 5 ![
  .close 5 1 0 1 4 8, .twice 0 5, .twice 6 5,
  .close 5 2 1 2 3 7, .twice 2 5, .close 5 6 2 2 3 4,
  .twice 1 5, .close 5 1 0 1 8 10, .close 5 2 0 5 8 10,
  .close 5 2 1 5 10 11, .close 5 6 0 3 5 7, .twice 11 5]

private noncomputable def ask1_107 : Tree := .ask 7 ![
  .close 7 6 1 0 5 6, .twice 0 7, .twice 6 7,
  .close 7 2 0 2 5 11, .close 7 2 0 5 7 11, .twice 2 7,
  .twice 1 7, .close 7 6 0 3 5 7, .close 7 2 0 0 5 11,
  .close 7 2 1 0 2 11, .close 7 6 0 2 7 11, .twice 11 7]

private noncomputable def ask1_108 : Tree := .ask 3 ![
  .close 3 2 1 3 7 8, .twice 0 3, .twice 6 3,
  .close 3 6 0 3 5 8, .close 3 7 6 2 3 11, .twice 7 3,
  .twice 1 3, .twice 2 3, .close 3 7 0 5 7 9,
  .close 3 2 1 0 1 11, .close 3 7 0 0 5 9, .twice 11 3]

private noncomputable def ask1_109 : Tree := .ask 7 ![
  .close 7 6 1 0 5 6, .twice 0 7, .twice 6 7,
  .close 7 2 0 2 5 9, .close 7 2 0 5 7 9, ask1_108,
  .twice 1 7, .twice 2 7, .close 7 2 0 0 5 9,
  .close 7 2 0 1 2 8, .close 7 6 0 2 7 11, .twice 11 7]

private noncomputable def ask1_110 : Tree := .ask 2 ![
  .close 2 6 0 2 4 8, .twice 0 2, .twice 6 2,
  .close 2 6 1 3 5 6, ask1_106, ask1_107,
  .twice 1 2, ask1_109, .close 2 6 1 3 6 8,
  .close 2 11 1 0 3 7, .close 2 11 6 1 4 9, .twice 11 2]

private noncomputable def ask1_111 : Tree := .ask 3 ![
  .twice 10 3, .twice 0 3, .close 3 10 9 1 8 9,
  .close 3 10 9 0 2 3, .close 3 11 9 2 6 8, .twice 6 3,
  .twice 1 3, .close 3 9 6 0 3 11, .close 3 10 0 4 7 10,
  .close 3 9 6 5 6 10, .twice 9 3, .twice 11 3]

private noncomputable def ask1_112 : Tree := .ask 9 ![
  .twice 10 9, .twice 0 9, .close 9 10 0 1 2 10,
  .close 9 10 0 0 3 4, .close 9 6 0 4 9 11, .twice 6 9,
  .twice 1 9, .close 9 1 0 0 2 10, .close 9 10 0 0 1 2,
  .close 9 6 0 1 3 9, ask1_111, .twice 11 9]

private noncomputable def ask1_113 : Tree := .ask 9 ![
  .close 9 1 0 0 8 10, .twice 0 9, .close 9 10 6 3 8 9,
  .close 9 10 6 3 8 10, .close 9 6 0 4 9 11, .twice 6 9,
  .twice 1 9, .close 9 1 0 0 2 10, .close 9 10 6 3 6 8,
  .twice 10 9, .close 9 10 6 1 5 10, .twice 11 9]

private noncomputable def ask1_114 : Tree := .ask 10 ![
  ask1_112, .twice 0 10, .close 10 6 1 0 1 5,
  .close 10 6 1 0 5 6, .close 10 6 0 1 3 10, .twice 6 10,
  .twice 1 10, .close 10 6 1 0 5 10, .close 10 6 0 1 5 10,
  ask1_113, .close 10 11 0 5 7 9, .twice 11 10]

private noncomputable def ask1_115 : Tree := .ask 3 ![
  .twice 2 3, .twice 0 3, .twice 9 3,
  .close 3 8 6 1 6 10, .close 3 8 0 4 7 8, .close 3 8 6 6 9 10,
  .twice 1 3, .close 3 2 1 3 7 8, .twice 8 3,
  .twice 6 3, .close 3 2 0 0 4 8, .twice 11 3]

private noncomputable def ask1_116 : Tree := .ask 8 ![
  .twice 2 8, .twice 0 8, .twice 9 8,
  .close 8 6 0 4 5 8, .close 8 6 0 8 9 11, .close 8 2 1 6 8 11,
  .twice 1 8, .close 8 2 1 3 5 8, ask1_115,
  .twice 6 8, .close 8 9 0 3 7 8, .twice 11 8]

private noncomputable def ask1_117 : Tree := .ask 3 ![
  .close 3 2 0 0 4 8, .twice 0 3, .twice 9 3,
  .close 3 11 6 0 5 10, .close 3 9 2 2 6 10, .close 3 2 0 0 10 11,
  .twice 1 3, .close 3 6 2 3 4 9, .close 3 6 2 3 9 10,
  .twice 6 3, .twice 2 3, .twice 11 3]

private noncomputable def ask1_118 : Tree := .ask 2 ![
  ask1_116, .twice 0 2, .twice 9 2,
  .close 2 6 1 0 1 7, .close 2 9 1 2 5 6, .close 2 11 6 3 4 10,
  .twice 1 2, .close 2 9 6 3 4 9, .close 2 9 6 1 5 9,
  .twice 6 2, ask1_117, .twice 11 2]

private noncomputable def ask1_119 : Tree := .ask 2 ![
  .close 2 9 7 2 5 8, .twice 0 2, .twice 7 2,
  .close 2 6 1 0 1 7, .twice 9 2, .close 2 9 7 5 7 8,
  .twice 1 2, .close 2 9 7 4 6 7, .close 2 9 7 5 8 9,
  .twice 6 2, .close 2 9 1 2 10 11, .twice 11 2]

private noncomputable def ask1_120 : Tree := .ask 7 ![
  .close 7 9 6 1 4 6, .twice 0 7, ask1_119,
  .close 7 9 6 1 4 7, .twice 9 7, .close 7 9 6 1 4 9,
  .twice 1 7, .close 7 11 1 2 3 4, .close 7 9 1 4 6 7,
  .twice 6 7, .close 7 9 1 5 6 7, .twice 11 7]

private noncomputable def ask1_121 : Tree := .ask 9 ![
  .close 9 1 0 0 8 10, .twice 0 9, ask1_118,
  .close 9 11 1 4 5 7, ask1_120, .close 9 6 0 1 3 9,
  .twice 1 9, .close 9 1 0 0 2 10, .close 9 6 1 0 3 6,
  .twice 6 9, .close 9 6 1 5 6 7, .twice 11 9]

private noncomputable def ask1_122 : Tree := .ask 4 ![
  .close 4 6 0 4 5 10, .twice 0 4, .close 4 9 6 1 6 7,
  .close 4 6 0 4 10 11, .twice 9 4, .close 4 9 1 4 6 7,
  .twice 1 4, .close 4 9 1 4 7 10, .close 4 11 6 0 2 5,
  .close 4 11 1 7 8 10, .twice 6 4, .twice 11 4]

private noncomputable def ask1_123 : Tree := .ask 4 ![
  .close 4 6 0 4 5 10, .twice 0 4, .close 4 9 1 4 5 8,
  .close 4 6 0 4 10 11, .twice 2 4, .twice 9 4,
  .twice 1 4, .close 4 2 1 1 3 5, .close 4 11 6 0 2 5,
  .close 4 11 1 7 8 10, .twice 6 4, .twice 11 4]

private noncomputable def ask1_124 : Tree := .ask 2 ![
  .close 2 6 0 2 4 9, .twice 0 2, .close 2 11 6 1 4 9,
  .close 2 9 0 0 1 10, ask1_123, .twice 9 2,
  .twice 1 2, .close 2 6 0 2 7 11, .close 2 9 6 0 1 6,
  .close 2 9 0 0 4 7, .twice 6 2, .twice 11 2]

private noncomputable def ask1_125 : Tree := .ask 9 ![
  .close 9 1 0 0 8 10, .twice 0 9, .close 9 6 1 2 5 6,
  .close 9 11 1 4 5 7, ask1_122, ask1_124,
  .twice 1 9, .close 9 1 0 0 2 10, .close 9 11 6 1 2 3,
  .close 9 6 1 5 6 7, .twice 6 9, .twice 11 9]

private noncomputable def ask1_126 : Tree := .ask 6 ![
  ask1_105, .twice 0 6, ask1_110,
  .close 6 11 1 0 4 7, .close 6 1 0 1 3 10, ask1_114,
  .twice 1 6, .close 6 11 0 3 5 10, .close 6 1 0 1 2 7,
  ask1_121, ask1_125, .twice 11 6]

private noncomputable def ask1_127 : Tree := .ask 10 ![
  .close 10 4 0 1 3 4, .twice 0 10, .close 10 2 1 0 2 3,
  .twice 2 10, .twice 4 10, .close 10 4 0 0 5 9,
  .close 10 5 1 6 10 11, .close 10 2 0 0 5 9, .twice 1 10,
  .twice 5 10, .close 10 5 1 3 8 10, .twice 11 10]

private noncomputable def ask1_128 : Tree := .ask 5 ![
  .close 5 1 0 0 4 8, .twice 0 5, .close 5 2 1 2 6 9,
  .twice 2 5, .twice 4 5, .close 5 4 2 1 2 3,
  .close 5 2 1 2 6 11, .close 5 1 0 0 8 10, .twice 1 5,
  ask1_127, .close 5 4 0 3 5 10, .twice 11 5]

private noncomputable def ask1_129 : Tree := .ask 5 ![
  .twice 9 5, .twice 0 5, .close 5 2 1 2 6 9,
  .twice 2 5, .close 5 4 2 1 2 3, .twice 4 5,
  .close 5 2 1 2 6 11, .close 5 1 0 0 8 10, .twice 1 5,
  .close 5 9 4 0 6 9, .close 5 9 4 1 3 5, .twice 11 5]

private noncomputable def ask1_130 : Tree := .ask 9 ![
  ask1_129, .twice 0 9, .close 9 2 0 1 2 10,
  .twice 2 9, .close 9 2 0 1 9 10, .twice 4 9,
  .close 9 11 0 2 7 10, .close 9 4 2 4 7 11, .twice 1 9,
  .close 9 1 0 1 7 8, .close 9 11 4 1 3 8, .twice 11 9]

private noncomputable def ask1_131 : Tree := .ask 6 ![
  .close 6 4 0 4 5 10, .twice 0 6, .close 6 5 1 2 6 9,
  .twice 2 6, .close 6 11 1 0 7 9, .twice 5 6,
  .close 6 1 0 1 2 7, .close 6 11 0 3 5 10, .twice 1 6,
  .close 6 5 1 0 6 10, .twice 4 6, .twice 11 6]

private noncomputable def ask1_132 : Tree := .ask 5 ![
  .close 5 1 0 0 4 8, .twice 0 5, .close 5 2 1 2 6 9,
  .twice 2 5, .close 5 4 0 3 5 10, ask1_131,
  .close 5 2 1 2 6 11, .close 5 1 0 0 8 10, .twice 1 5,
  .close 5 4 0 3 5 11, .twice 4 5, .twice 11 5]

private noncomputable def ask1_133 : Tree := .ask 4 ![
  .close 4 2 1 0 3 4, .twice 0 4, .close 4 1 0 0 2 10,
  .twice 2 4, ask1_128, ask1_130,
  .close 4 2 1 0 1 3, .close 4 2 1 1 9 11, .twice 1 4,
  .close 4 2 1 0 2 3, ask1_132, .twice 11 4]

private noncomputable def ask1_134 : Tree := .ask 4 ![
  .twice 7 4, .twice 0 4, .close 4 1 0 0 2 10,
  .close 4 1 0 4 8 9, .close 4 3 2 3 5 6, .twice 2 4,
  .twice 3 4, .close 4 3 0 1 3 11, .twice 1 4,
  .close 4 7 2 0 2 3, .close 4 3 2 0 3 8, .twice 11 4]

private noncomputable def ask1_135 : Tree := .ask 3 ![
  .twice 7 3, .twice 0 3, .close 3 7 1 3 8 11,
  .close 3 11 7 2 5 10, .close 3 7 0 0 1 5, .twice 2 3,
  ask1_134, .close 3 7 0 0 1 10, .twice 1 3,
  .close 3 2 0 0 5 11, .close 3 2 0 0 10 11, .twice 11 3]

private noncomputable def ask1_136 : Tree := .ask 7 ![
  ask1_135, .twice 0 7, .close 7 11 1 0 4 6,
  .close 7 2 0 2 5 11, .close 7 2 0 5 7 11, .twice 2 7,
  .close 7 2 0 1 7 10, .close 7 2 1 0 1 4, .twice 1 7,
  .close 7 11 2 1 8 10, .close 7 2 1 1 4 10, .twice 11 7]

private noncomputable def ask1_137 : Tree := .ask 6 ![
  .close 6 5 0 1 5 7, .twice 0 6, .twice 5 6,
  .close 6 5 1 2 6 11, .close 6 5 2 1 2 9, .close 6 1 0 1 2 9,
  .twice 2 6, .close 6 11 0 3 5 10, .twice 1 6,
  .close 6 5 2 1 5 9, .close 6 5 0 3 5 7, .twice 11 6]

private noncomputable def ask1_138 : Tree := .ask 10 ![
  .close 10 5 2 2 7 8, .twice 0 10, .close 10 4 1 2 10 11,
  .close 10 4 0 3 4 11, .close 10 2 0 1 9 10, .twice 5 10,
  .twice 2 10, .close 10 2 0 0 1 9, .twice 1 10,
  .twice 4 10, .close 10 4 1 2 7 10, .twice 11 10]

private noncomputable def ask1_139 : Tree := .ask 4 ![
  .close 4 5 2 3 5 6, .twice 0 4, .close 4 1 0 0 2 10,
  .close 4 1 0 4 8 9, .close 4 5 2 1 3 5, .twice 5 4,
  .twice 2 4, .close 4 5 1 4 8 9, .twice 1 4,
  ask1_138, .close 4 2 1 1 10 11, .twice 11 4]

private noncomputable def ask1_140 : Tree := .ask 9 ![
  .close 9 6 2 2 5 10, .twice 0 9, .close 9 5 2 6 9 10,
  .twice 6 9, .close 9 5 2 7 8 9, .close 9 5 0 0 3 7,
  .twice 2 9, .close 9 6 5 5 10 11, .twice 1 9,
  .close 9 1 0 1 7 8, .twice 5 9, .twice 11 9]

private noncomputable def ask1_141 : Tree := .ask 6 ![
  .close 6 5 1 6 7 9, .twice 0 6, .close 6 2 0 1 2 7,
  ask1_140, .close 6 11 1 0 7 9, .close 6 1 0 1 2 9,
  .twice 2 6, .close 6 11 0 3 5 10, .twice 1 6,
  .close 6 5 1 6 10 11, .twice 5 6, .twice 11 6]

private noncomputable def ask1_142 : Tree := .ask 5 ![
  .close 5 1 0 0 4 8, .twice 0 5, ask1_137,
  .close 5 2 1 2 6 11, .close 5 11 1 2 3 9, ask1_139,
  .twice 2 5, .close 5 1 0 0 8 10, .twice 1 5,
  .close 5 2 1 2 3 8, ask1_141, .twice 11 5]

private noncomputable def ask1_143 : Tree := .ask 7 ![
  .close 7 5 2 2 4 6, .twice 0 7, .twice 5 7,
  .close 7 2 0 2 5 9, .close 7 2 0 5 7 9, .close 7 2 1 0 1 4,
  .close 7 5 0 2 7 11, .twice 2 7, .twice 1 7,
  .close 7 2 0 1 2 8, .close 7 5 2 0 7 9, .twice 11 7]

private noncomputable def ask1_144 : Tree := .ask 6 ![
  .close 6 5 1 0 6 7, .twice 0 6, .close 6 2 1 0 2 9,
  .twice 5 6, .close 6 11 1 0 7 9, .close 6 1 0 1 2 9,
  .close 6 1 0 1 2 7, .twice 2 6, .twice 1 6,
  .close 6 5 0 3 5 8, .close 6 2 0 2 7 11, .twice 11 6]

private noncomputable def ask1_145 : Tree := .ask 9 ![
  .close 9 5 1 4 8 9, .twice 0 9, .close 9 5 2 1 5 6,
  .close 9 1 0 2 4 9, .close 9 5 0 0 4 10, .twice 5 9,
  .close 9 11 0 2 7 10, .twice 2 9, .twice 1 9,
  .close 9 1 0 1 7 8, .close 9 5 0 0 3 7, .twice 11 9]

private noncomputable def ask1_146 : Tree := .ask 5 ![
  .close 5 1 0 0 4 8, .twice 0 5, ask1_143,
  ask1_144, .close 5 2 0 5 7 11, ask1_145,
  .close 5 2 0 2 7 11, .twice 2 5, .twice 1 5,
  .close 5 2 0 0 1 8, .close 5 2 0 0 7 11, .twice 11 5]

private noncomputable def ask1_147 : Tree := .ask 7 ![
  .twice 6 7, .twice 0 7, .close 7 5 0 0 3 10,
  .close 7 11 6 1 5 8, .close 7 11 5 3 8 9, .twice 5 7,
  .close 7 2 1 1 3 10, .close 7 2 0 1 2 8, .twice 1 7,
  .twice 2 7, .close 7 2 0 2 8 11, .twice 11 7]

private noncomputable def ask1_148 : Tree := .ask 5 ![
  .twice 6 5, .twice 0 5, .close 5 6 0 1 5 7,
  .close 5 6 1 0 6 7, .close 5 11 1 2 3 9, ask1_147,
  .close 5 2 1 2 3 8, .close 5 1 0 0 8 10, .twice 1 5,
  .twice 2 5, .close 5 6 1 6 7 9, .twice 11 5]

private noncomputable def ask1_149 : Tree := .ask 7 ![
  .close 7 11 6 1 5 8, .twice 0 7, .close 7 11 1 0 4 6,
  .twice 6 7, .close 7 6 2 3 7 11, .close 7 11 2 1 8 10,
  .close 7 2 1 1 3 10, .close 7 2 0 1 2 8, .twice 1 7,
  .twice 2 7, .close 7 2 0 2 8 11, .twice 11 7]

private noncomputable def ask1_150 : Tree := .ask 3 ![
  .close 3 5 1 3 7 9, .twice 0 3, .close 3 6 1 1 2 9,
  .twice 5 3, .close 3 6 1 1 2 10, .close 3 2 0 0 5 11,
  .close 3 5 1 2 3 8, .close 3 6 2 3 4 9, .twice 1 3,
  .twice 2 3, .twice 6 3, .twice 11 3]

private noncomputable def ask1_151 : Tree := .ask 5 ![
  .close 5 1 0 0 4 8, .twice 0 5, .close 5 6 0 3 5 7,
  ask1_150, .close 5 11 1 2 3 9, .close 5 6 0 4 5 10,
  .close 5 2 1 2 3 8, .close 5 1 0 0 8 10, .twice 1 5,
  .twice 2 5, .twice 6 5, .twice 11 5]

private noncomputable def ask1_152 : Tree := .ask 6 ![
  ask1_148, .twice 0 6, .close 6 2 1 0 1 9,
  ask1_149, .close 6 11 1 0 7 9, .close 6 1 0 1 2 9,
  .close 6 1 0 1 2 7, .close 6 11 0 3 5 10, .twice 1 6,
  .twice 2 6, ask1_151, .twice 11 6]

private noncomputable def ask1_153 : Tree := .ask 2 ![
  .close 2 1 0 0 9 10, .twice 0 2, .close 2 1 0 1 4 8,
  ask1_133, .close 2 1 0 1 9 10, ask1_136,
  ask1_142, ask1_146, .twice 1 2,
  ask1_152, .close 2 1 0 2 9 10, .twice 11 2]

private noncomputable def ask1_154 : Tree := .ask 5 ![
  .twice 9 5, .twice 0 5, .twice 8 5,
  .close 5 9 1 0 3 5, .twice 10 5, .close 5 8 1 1 2 9,
  .close 5 9 8 6 9 11, .close 5 8 1 0 1 10, .close 5 10 8 0 2 10,
  .twice 1 5, .close 5 11 8 0 1 3, .twice 11 5]

private noncomputable def ask1_155 : Tree := .ask 10 ![
  .twice 9 10, .twice 0 10, .twice 8 10,
  .close 10 9 0 0 3 4, ask1_154, .close 10 1 0 1 2 9,
  .close 10 8 0 0 2 11, .close 10 8 0 0 7 11, .close 10 9 0 0 1 2,
  .twice 1 10, .close 10 9 8 2 3 10, .twice 11 10]

private noncomputable def ask1_156 : Tree := .ask 10 ![
  .twice 9 10, .twice 0 10, .close 10 1 0 1 2 3,
  .twice 8 10, .twice 4 10, .close 10 1 0 1 2 9,
  .close 10 8 4 0 6 8, .close 10 4 0 5 9 10, .close 10 9 0 0 1 2,
  .twice 1 10, .close 10 11 0 5 7 9, .twice 11 10]

private noncomputable def ask1_157 : Tree := .ask 2 ![
  .twice 9 2, .twice 0 2, .close 2 9 1 5 8 9,
  .twice 8 2, .close 2 4 1 2 7 10, .close 2 11 4 0 3 6,
  .close 2 11 1 0 3 7, .close 2 9 4 2 3 6, .close 2 4 1 2 10 11,
  .twice 1 2, .twice 4 2, .twice 11 2]

private noncomputable def ask1_158 : Tree := .ask 4 ![
  .twice 9 4, .twice 0 4, .close 4 1 0 0 5 8,
  .twice 8 4, ask1_156, .close 4 8 1 6 7 8,
  .close 4 9 8 3 9 10, .close 4 9 1 3 5 9, .close 4 8 1 0 7 8,
  .twice 1 4, ask1_157, .twice 11 4]

private noncomputable def ask1_159 : Tree := .ask 8 ![
  .twice 9 8, .twice 0 8, ask1_155,
  ask1_158, .close 8 9 1 0 9 10, .close 8 9 1 1 5 6,
  .close 8 9 1 0 8 10, .close 8 1 0 0 2 5, .close 8 1 0 0 2 9,
  .twice 1 8, .close 8 11 0 3 4 5, .twice 11 8]

private noncomputable def ask1_160 : Tree := .ask 5 ![
  .close 5 2 1 5 8 9, .twice 0 5, .twice 9 5,
  .close 5 2 1 0 1 11, .close 5 2 0 5 7 11, .close 5 9 2 1 5 6,
  .close 5 2 0 2 7 11, .twice 2 5, .close 5 2 1 2 8 9,
  .twice 1 5, .close 5 2 0 0 7 11, .twice 11 5]

private noncomputable def ask1_161 : Tree := .ask 7 ![
  .close 7 11 9 3 5 8, .twice 0 7, .twice 9 7,
  .close 7 11 2 1 6 10, .close 7 9 2 5 8 9, .close 7 2 0 0 5 11,
  .close 7 2 1 1 3 10, .close 7 2 0 0 5 9, .twice 2 7,
  .twice 1 7, .close 7 9 0 7 8 10, .twice 11 7]

private noncomputable def ask1_162 : Tree := .ask 2 ![
  .close 2 9 1 5 8 9, .twice 0 2, .twice 9 2,
  .close 2 9 0 1 2 10, .close 2 11 9 5 6 7, .close 2 9 1 1 5 8,
  .close 2 9 1 2 5 8, ask1_160, ask1_161,
  .twice 1 2, .close 2 9 1 1 3 10, .twice 11 2]

private noncomputable def ask1_163 : Tree := .ask 3 ![
  .close 3 8 5 0 2 3, .twice 0 3, .twice 5 3,
  .twice 9 3, .twice 8 3, .close 3 8 0 3 4 7,
  .close 3 9 1 3 5 7, .close 3 9 1 0 2 9, .close 3 8 0 4 7 8,
  .twice 1 3, .close 3 8 0 5 8 11, .twice 11 3]

private noncomputable def ask1_164 : Tree := .ask 8 ![
  .close 8 5 0 0 2 3, .twice 0 8, .twice 5 8,
  .twice 9 8, ask1_163, .close 8 5 1 1 2 9,
  .close 8 9 0 0 3 4, .close 8 1 0 0 2 5, .close 8 1 0 0 2 9,
  .twice 1 8, .close 8 11 0 3 4 5, .twice 11 8]

private noncomputable def ask1_165 : Tree := .ask 8 ![
  .close 8 5 0 2 3 5, .twice 0 8, .close 8 5 1 1 2 9,
  .twice 9 8, .close 8 5 1 2 5 9, .twice 5 8,
  .close 8 5 1 5 6 10, .close 8 1 0 0 2 5, .close 8 1 0 0 2 9,
  .twice 1 8, .close 8 11 0 3 4 5, .twice 11 8]

private noncomputable def ask1_166 : Tree := .ask 5 ![
  .close 5 9 1 0 3 5, .twice 0 5, ask1_164,
  .twice 9 5, .close 5 11 9 1 2 7, ask1_165,
  .close 5 9 1 2 5 8, .close 5 9 0 0 2 10, .close 5 9 1 2 8 9,
  .twice 1 5, .close 5 9 0 0 3 11, .twice 11 5]

private noncomputable def ask1_167 : Tree := .ask 4 ![
  .twice 3 4, .twice 0 4, .close 4 1 0 0 5 8,
  .close 4 1 0 0 2 3, .twice 8 4, .twice 9 4,
  .close 4 3 1 0 3 11, .twice 2 4, .close 4 11 3 2 5 9,
  .twice 1 4, .close 4 8 3 0 2 3, .twice 11 4]

private noncomputable def ask1_168 : Tree := .ask 2 ![
  .twice 3 2, .twice 0 2, .close 2 3 0 0 5 8,
  .close 2 9 0 0 1 10, .twice 8 2, .twice 9 2,
  .close 2 11 1 0 3 7, ask1_167, .close 2 9 3 3 4 8,
  .twice 1 2, .close 2 3 0 0 4 8, .twice 11 2]

private noncomputable def ask1_169 : Tree := .ask 3 ![
  ask1_168, .twice 0 3, .close 3 9 8 6 8 10,
  .close 3 9 1 5 7 9, .twice 8 3, .twice 9 3,
  .close 3 9 0 3 4 11, .close 3 9 0 7 9 10, .close 3 8 0 4 7 8,
  .twice 1 3, .close 3 8 0 5 8 11, .twice 11 3]

private noncomputable def ask1_170 : Tree := .ask 2 ![
  .twice 3 2, .twice 0 2, .close 2 3 0 0 5 8,
  .close 2 8 3 0 3 5, .close 2 3 1 3 7 10, .twice 9 2,
  .twice 8 2, .close 2 8 1 0 2 11, .close 2 9 3 3 4 8,
  .twice 1 2, .close 2 3 0 0 4 8, .twice 11 2]

private noncomputable def ask1_171 : Tree := .ask 3 ![
  ask1_170, .twice 0 3, .close 3 8 1 1 6 11,
  .close 3 8 0 1 3 4, .close 3 11 1 2 5 10, .twice 9 3,
  .twice 8 3, .close 3 9 0 7 9 10, .close 3 9 8 3 5 6,
  .twice 1 3, .close 3 8 0 8 9 11, .twice 11 3]

private noncomputable def ask1_172 : Tree := .ask 8 ![
  .close 8 9 1 1 5 6, .twice 0 8, .close 8 11 9 3 7 10,
  .close 8 9 0 1 9 11, ask1_169, .twice 9 8,
  ask1_171, .close 8 1 0 0 2 5, .close 8 1 0 0 2 9,
  .twice 1 8, .close 8 9 0 3 7 9, .twice 11 8]

private noncomputable def ask1_173 : Tree := .ask 4 ![
  .close 4 9 3 1 3 5, .twice 0 4, .twice 6 4,
  .close 4 1 0 0 2 3, .close 4 9 6 1 6 7, .close 4 11 9 1 3 8,
  .close 4 3 0 1 4 11, .close 4 9 6 6 7 11, .twice 3 4,
  .twice 1 4, .twice 9 4, .twice 11 4]

private noncomputable def ask1_174 : Tree := .ask 3 ![
  .close 3 6 1 0 1 9, .twice 0 3, .twice 6 3,
  .close 3 6 0 3 5 8, .close 3 11 1 2 5 10, .close 3 6 1 0 6 9,
  .close 3 11 6 0 7 9, .close 3 6 1 0 3 9, ask1_173,
  .twice 1 3, .twice 9 3, .twice 11 3]

private noncomputable def ask1_175 : Tree := .ask 5 ![
  .close 5 6 1 1 8 9, .twice 0 5, .close 5 9 1 3 9 10,
  .close 5 6 0 1 5 10, .close 5 6 1 0 1 10, .twice 6 5,
  .close 5 11 0 4 8 10, .close 5 6 1 0 5 10, .close 5 6 1 0 6 10,
  .twice 1 5, .twice 9 5, .twice 11 5]

private noncomputable def ask1_176 : Tree := .ask 6 ![
  .close 6 1 0 1 5 7, .twice 0 6, ask1_174,
  .close 6 9 1 1 5 7, .close 6 1 0 1 3 9, ask1_175,
  .close 6 9 1 5 6 7, .close 6 9 1 5 7 9, .close 6 11 9 1 2 3,
  .twice 1 6, .twice 9 6, .twice 11 6]

private noncomputable def ask1_177 : Tree := .ask 9 ![
  ask1_159, .twice 0 9, ask1_162,
  ask1_166, .close 9 11 1 0 5 6, ask1_172,
  .close 9 11 0 2 7 10, .close 9 1 0 1 3 7, .close 9 1 0 1 7 8,
  .twice 1 9, ask1_176, .twice 11 9]

private noncomputable def ask1_178 : Tree := .ask 5 ![
  .close 5 1 0 4 5 8, .twice 0 5, .twice 2 5,
  .close 5 2 1 1 6 9, .close 5 2 1 1 3 4, .twice 9 5,
  .close 5 9 1 5 6 7, .close 5 1 0 5 8 10, .close 5 9 1 6 7 9,
  .close 5 9 1 8 9 10, .twice 1 5, .twice 11 5]

private noncomputable def ask1_179 : Tree := .ask 9 ![
  .close 9 1 0 8 9 10, .twice 0 9, .twice 2 9,
  .close 9 2 0 1 2 10, .close 9 11 2 5 6 7, ask1_178,
  .close 9 11 0 2 7 10, .close 9 1 0 2 9 10, .close 9 2 1 1 3 6,
  .close 9 2 0 2 4 7, .twice 1 9, .twice 11 9]

private noncomputable def ask1_180 : Tree := .ask 10 ![
  .close 10 9 0 1 2 9, .twice 0 10, .close 10 1 0 2 3 10,
  .twice 2 10, .close 10 2 0 5 9 10, .close 10 1 0 2 9 10,
  .close 10 9 0 4 7 9, .close 10 2 0 0 5 9, .close 10 2 0 0 4 11,
  .twice 9 10, .twice 1 10, .twice 11 10]

private noncomputable def ask1_181 : Tree := .ask 9 ![
  .close 9 1 0 8 9 10, .twice 0 9, .close 9 2 0 1 2 10,
  .twice 2 9, .close 9 2 0 1 9 10, .close 9 2 0 0 1 10,
  .close 9 11 0 2 7 10, .close 9 1 0 2 9 10, .close 9 2 0 2 4 11,
  ask1_180, .twice 1 9, .twice 11 9]

private noncomputable def ask1_182 : Tree := .ask 10 ![
  .close 10 9 0 0 1 2, .twice 0 10, .close 10 1 0 2 3 10,
  .close 10 2 0 5 9 10, .twice 2 10, .close 10 1 0 2 9 10,
  .close 10 2 0 1 9 10, .close 10 11 2 5 6 8, .twice 9 10,
  .close 10 11 1 2 3 8, .twice 1 10, .twice 11 10]

private noncomputable def ask1_183 : Tree := .ask 9 ![
  .close 9 1 0 8 9 10, .twice 0 9, .close 9 11 2 5 6 7,
  .close 9 2 0 1 9 10, .twice 2 9, .close 9 2 1 1 10 11,
  .close 9 2 1 2 10 11, .close 9 1 0 2 9 10, ask1_182,
  .close 9 2 0 4 7 9, .twice 1 9, .twice 11 9]

private noncomputable def ask1_184 : Tree := .ask 9 ![
  .close 9 1 0 8 9 10, .twice 0 9, .twice 5 9,
  .close 9 5 2 2 3 7, .close 9 2 1 2 10 11, .close 9 5 2 5 6 10,
  .twice 2 9, .close 9 1 0 2 9 10, .close 9 2 1 2 8 11,
  .close 9 5 1 3 9 10, .twice 1 9, .twice 11 9]

private noncomputable def ask1_185 : Tree := .ask 8 ![
  .close 8 5 0 2 3 5, .twice 0 8, .close 8 5 1 1 4 9,
  .close 8 1 0 4 5 8, .close 8 5 1 4 5 9, .twice 5 8,
  .twice 2 8, .close 8 5 1 1 7 10, .close 8 1 0 4 7 8,
  .close 8 5 0 1 4 5, .twice 1 8, .twice 11 8]

private noncomputable def ask1_186 : Tree := .ask 5 ![
  .close 5 1 0 4 5 8, .twice 0 5, ask1_184,
  .close 5 2 1 1 6 11, .close 5 11 2 8 9 10, ask1_185,
  .twice 2 5, .close 5 1 0 5 8 10, .close 5 2 0 2 8 10,
  .close 5 2 1 1 3 8, .twice 1 5, .twice 11 5]

private noncomputable def ask1_187 : Tree := .ask 7 ![
  .twice 10 7, .twice 0 7, .twice 3 7,
  .close 7 2 0 2 5 9, .close 7 2 0 5 7 9, .close 7 3 0 3 10 11,
  .close 7 3 2 0 3 6, .twice 2 7, .close 7 2 0 0 5 9,
  .close 7 2 0 1 2 8, .twice 1 7, .twice 11 7]

private noncomputable def ask1_188 : Tree := .ask 6 ![
  .twice 10 6, .twice 0 6, .close 6 11 4 1 5 8,
  .close 6 3 0 1 3 10, .twice 3 6, .close 6 3 1 4 6 11,
  .twice 4 6, .twice 2 6, .close 6 2 0 2 8 11,
  .close 6 3 2 3 7 11, .twice 1 6, .twice 11 6]

private noncomputable def ask1_189 : Tree := .ask 4 ![
  .twice 10 4, .twice 0 4, .close 4 1 0 4 5 8,
  .close 4 1 0 2 3 4, .twice 3 4, .close 4 2 1 4 7 8,
  ask1_188, .twice 2 4, .close 4 2 1 3 4 8,
  .close 4 3 1 2 3 5, .twice 1 4, .twice 11 4]

private noncomputable def ask1_190 : Tree := .ask 3 ![
  .twice 10 3, .twice 0 3, ask1_187,
  .close 3 11 1 2 5 9, ask1_189, .close 3 10 2 0 3 11,
  .close 3 10 0 0 4 7, .twice 2 3, .close 3 10 0 4 7 10,
  .close 3 10 0 3 4 7, .twice 1 3, .twice 11 3]

private noncomputable def ask1_191 : Tree := .ask 5 ![
  .close 5 1 0 4 5 8, .twice 0 5, .twice 3 5,
  .close 5 11 3 1 6 7, .close 5 2 0 5 7 11, .close 5 10 2 0 5 8,
  .close 5 2 0 2 7 11, .twice 2 5, .twice 10 5,
  .close 5 2 0 0 1 8, .twice 1 5, .twice 11 5]

private noncomputable def ask1_192 : Tree := .ask 3 ![
  .close 3 10 0 4 7 10, .twice 0 3, ask1_191,
  .close 3 10 1 3 6 8, .close 3 10 0 4 10 11, .close 3 10 1 6 8 10,
  .close 3 10 1 1 6 8, .twice 2 3, .twice 10 3,
  .close 3 11 10 1 6 7, .twice 1 3, .twice 11 3]

private noncomputable def ask1_193 : Tree := .ask 10 ![
  ask1_190, .twice 0 10, .close 10 1 0 2 3 10,
  .close 10 2 0 0 5 9, .close 10 11 2 5 6 8, .close 10 1 0 2 9 10,
  .close 10 2 0 0 1 9, .twice 2 10, ask1_192,
  .close 10 2 1 1 3 7, .twice 1 10, .twice 11 10]

private noncomputable def ask1_194 : Tree := .ask 5 ![
  .close 5 1 0 4 5 8, .twice 0 5, .close 5 9 2 1 2 3,
  .twice 9 5, .close 5 11 9 1 2 7, .close 5 9 2 0 5 10,
  .close 5 2 1 1 3 8, .close 5 1 0 5 8 10, .close 5 2 0 2 4 11,
  .twice 2 5, .twice 1 5, .twice 11 5]

private noncomputable def ask1_195 : Tree := .ask 9 ![
  .close 9 1 0 8 9 10, .twice 0 9, .close 9 2 0 2 4 7,
  ask1_194, .close 9 2 0 4 7 9, .close 9 2 0 0 4 7,
  .close 9 11 0 2 7 10, .close 9 1 0 2 9 10, .close 9 2 0 0 1 8,
  .twice 2 9, .twice 1 9, .twice 11 9]

private noncomputable def ask1_196 : Tree := .ask 2 ![
  .close 2 11 1 3 4 7, .twice 0 2, ask1_179,
  ask1_181, ask1_183, .close 2 1 0 2 4 7,
  ask1_186, ask1_193, .close 2 1 0 2 9 10,
  ask1_195, .twice 1 2, .twice 11 2]

private noncomputable def ask1_197 : Tree := .ask 1 ![
  ask1_15, .twice 0 1, ask1_31,
  ask1_57, ask1_69, ask1_100,
  ask1_126, .close 1 11 0 2 5 10, ask1_153,
  ask1_177, ask1_196, .twice 11 1]

private theorem checked : ask1_197.check (start 1) := by
  rw [ask1_197,Tree.check,decide_eq_true_eq]
  intro j
  fin_cases j <;> decide +kernel

theorem found1 {π : I → I} (hp : Function.Injective π) (hx : π 11 = 11) (hy : π 0 = 1) :
    Found π := Tree.sound checked (starting hx hy) hp

#print axioms found1
end Bounds811.Twelve
