import ErdosGraph3.TwelveTrap

/-!
# Extra rows with π(11)=11 and π(0)=2

Each decision vector is indexed by the colour at the column being
queried. A closing leaf lists the three columns, then three rows.
-/

namespace Bounds811.Twelve
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private noncomputable def ask2_0 : Tree := .ask 8 ![
  .twice 10 8, .twice 1 8, .twice 0 8,
  .close 8 11 1 4 5 6, .twice 2 8, .close 8 2 1 2 6 7,
  .close 8 10 2 6 8 9, .close 8 10 0 1 3 8, .close 8 2 0 4 6 8,
  .close 8 2 1 2 5 9, .close 8 2 0 3 4 8, .twice 11 8]

private noncomputable def ask2_1 : Tree := .ask 4 ![
  .twice 10 4, .twice 1 4, .twice 0 4,
  .twice 6 4, .close 4 11 6 2 7 8, .close 4 2 0 0 1 7,
  .twice 2 4, .close 4 1 0 1 5 8, .close 4 1 0 0 2 10,
  .close 4 1 0 0 5 8, .close 4 1 0 4 5 8, .twice 11 4]

private noncomputable def ask2_2 : Tree := .ask 6 ![
  .twice 10 6, .twice 1 6, .twice 0 6,
  ask2_1, .close 6 2 0 1 6 7, .close 6 2 1 2 5 10,
  .twice 2 6, .close 6 2 0 2 3 8, .close 6 11 2 0 9 10,
  .close 6 2 0 0 1 7, .close 6 10 2 0 9 10, .twice 11 6]

private noncomputable def ask2_3 : Tree := .ask 3 ![
  .twice 10 3, .twice 1 3, .twice 0 3,
  .close 3 2 1 0 1 4, .close 3 11 0 6 7 8, .close 3 10 2 0 3 11,
  .close 3 2 1 1 7 8, .twice 2 3, .close 3 10 0 1 2 10,
  .close 3 10 0 1 2 3, .close 3 11 2 1 4 8, .twice 11 3]

private noncomputable def ask2_4 : Tree := .ask 2 ![
  .twice 10 2, .twice 1 2, .twice 0 2,
  .close 2 11 1 0 7 9, ask2_0, .close 2 1 0 2 5 10,
  ask2_2, ask2_3, .close 2 1 0 1 4 8,
  .close 2 11 0 1 4 8, .close 2 10 1 4 7 10, .twice 11 2]

private noncomputable def ask2_5 : Tree := .ask 4 ![
  .twice 2 4, .twice 1 4, .twice 0 4,
  .close 4 3 0 0 2 8, .close 4 3 1 4 6 10, .twice 10 4,
  .close 4 3 1 3 5 8, .close 4 1 0 1 5 8, .close 4 1 0 0 2 10,
  .close 4 1 0 0 5 8, .twice 3 4, .twice 11 4]

private noncomputable def ask2_6 : Tree := .ask 3 ![
  .twice 2 3, .twice 1 3, .twice 0 3,
  .close 3 11 10 6 7 8, .close 3 2 0 3 5 8, .twice 10 3,
  .close 3 10 0 0 2 11, .close 3 10 2 0 3 11, .close 3 2 0 2 5 8,
  .close 3 10 0 2 3 11, ask2_5, .twice 11 3]

private noncomputable def ask2_7 : Tree := .ask 5 ![
  .close 5 10 1 0 1 6, .twice 1 5, .twice 0 5,
  .close 5 10 1 0 5 6, .close 5 1 0 0 3 10, .twice 10 5,
  .twice 2 5, .close 5 10 2 5 7 8, .close 5 10 1 0 6 10,
  .close 5 11 1 0 3 8, .close 5 10 2 7 8 10, .twice 11 5]

private noncomputable def ask2_8 : Tree := .ask 2 ![
  ask2_6, .twice 1 2, .twice 0 2,
  .close 2 11 1 0 7 9, .close 2 10 0 1 3 10, .twice 10 2,
  ask2_7, .close 2 10 0 0 1 3, .close 2 1 0 1 4 8,
  .close 2 10 0 1 2 3, .close 2 11 10 1 6 7, .twice 11 2]

private noncomputable def ask2_9 : Tree := .ask 2 ![
  .twice 8 2, .twice 1 2, .twice 0 2,
  .close 2 10 8 0 10 11, .close 2 10 8 6 8 9, .close 2 1 0 2 5 10,
  .twice 10 2, .close 2 8 0 0 6 7, .close 2 1 0 1 4 8,
  .close 2 8 1 5 8 9, .close 2 8 0 0 7 10, .twice 11 2]

private noncomputable def ask2_10 : Tree := .ask 5 ![
  .close 5 11 10 2 4 9, .twice 1 5, .twice 0 5,
  .close 5 10 2 5 6 9, .twice 8 5, .close 5 1 0 2 4 5,
  .twice 10 5, .twice 2 5, .close 5 11 8 0 2 9,
  .close 5 11 1 0 3 8, .close 5 10 1 4 5 6, .twice 11 5]

private noncomputable def ask2_11 : Tree := .ask 2 ![
  .close 2 10 8 6 8 9, .twice 1 2, .twice 0 2,
  .close 2 11 1 0 7 9, .twice 8 2, .close 2 1 0 2 5 10,
  .twice 10 2, ask2_10, .close 2 1 0 1 4 8,
  .close 2 8 1 2 5 9, .close 2 8 0 3 4 8, .twice 11 2]

private noncomputable def ask2_12 : Tree := .ask 8 ![
  ask2_9, .twice 1 8, .twice 0 8,
  .close 8 11 1 4 5 6, ask2_11, .close 8 10 0 2 10 11,
  .twice 10 8, .close 8 10 1 0 1 5, .close 8 10 0 1 4 10,
  .close 8 10 0 2 8 11, .close 8 11 10 1 5 9, .twice 11 8]

private noncomputable def ask2_13 : Tree := .ask 5 ![
  .close 5 8 2 2 3 11, .twice 1 5, .twice 0 5,
  .close 5 10 2 5 6 9, .twice 8 5, .close 5 1 0 2 4 5,
  .twice 2 5, .twice 10 5, .close 5 11 8 0 2 9,
  .close 5 8 2 2 10 11, .close 5 11 10 0 4 8, .twice 11 5]

private noncomputable def ask2_14 : Tree := .ask 2 ![
  .close 2 11 8 3 5 7, .twice 1 2, .twice 0 2,
  .close 2 11 1 0 7 9, .twice 8 2, .close 2 1 0 2 5 10,
  ask2_13, .twice 10 2, .close 2 1 0 1 4 8,
  .close 2 8 1 2 5 9, .close 2 8 0 3 4 8, .twice 11 2]

private noncomputable def ask2_15 : Tree := .ask 8 ![
  .close 8 10 0 1 3 8, .twice 1 8, .twice 0 8,
  .close 8 11 1 4 5 6, ask2_14, .close 8 10 0 7 10 11,
  .close 8 10 1 0 1 5, .twice 10 8, .close 8 11 10 0 1 6,
  .close 8 10 0 7 8 11, .close 8 10 1 1 3 5, .twice 11 8]

private noncomputable def ask2_16 : Tree := .ask 10 ![
  ask2_4, .twice 1 10, .twice 0 10,
  .close 10 1 0 0 2 3, .close 10 1 0 1 4 5, ask2_8,
  ask2_12, ask2_15, .close 10 11 1 0 3 7,
  .close 10 1 0 1 2 3, .close 10 1 0 2 3 10, .twice 11 10]

private noncomputable def ask2_17 : Tree := .ask 4 ![
  .close 4 6 0 1 5 6, .close 4 11 5 3 6 10, .twice 0 4,
  .twice 1 4, .close 4 6 5 0 4 8, .twice 6 4,
  .twice 2 4, .close 4 6 2 3 5 6, .close 4 2 1 0 1 3,
  .twice 5 4, .close 4 2 0 0 6 8, .twice 11 4]

private noncomputable def ask2_18 : Tree := .ask 5 ![
  .close 5 2 1 5 6 11, .close 5 6 2 1 6 8, .twice 0 5,
  .twice 1 5, .close 5 2 1 2 3 7, .twice 6 5,
  .twice 2 5, .close 5 11 6 0 2 4, .close 5 2 1 2 6 11,
  ask2_17, .close 5 2 1 1 6 11, .twice 11 5]

private noncomputable def ask2_19 : Tree := .ask 5 ![
  .close 5 2 1 5 6 11, .twice 4 5, .twice 0 5,
  .twice 1 5, .close 5 2 1 2 3 7, .close 5 4 1 0 1 8,
  .twice 2 5, .close 5 4 0 1 5 11, .close 5 2 1 2 6 11,
  .close 5 6 0 4 6 11, .twice 6 5, .twice 11 5]

private noncomputable def ask2_20 : Tree := .ask 4 ![
  .close 4 6 0 2 4 7, ask2_19, .twice 0 4,
  .twice 1 4, .close 4 6 1 2 6 7, .close 4 1 0 1 2 6,
  .twice 2 4, .close 4 6 1 3 4 11, .close 4 2 1 0 1 3,
  .close 4 6 0 4 7 11, .twice 6 4, .twice 11 4]

private noncomputable def ask2_21 : Tree := .ask 6 ![
  .close 6 2 1 0 6 7, .close 6 2 0 1 2 7, .twice 0 6,
  .twice 1 6, .close 6 2 0 1 6 7, ask2_18,
  .twice 2 6, .close 6 2 0 2 3 8, .close 6 11 2 0 9 10,
  .close 6 2 0 0 1 7, ask2_20, .twice 11 6]

private noncomputable def ask2_22 : Tree := .ask 5 ![
  .close 5 3 1 3 7 9, .close 5 11 4 3 6 10, .twice 0 5,
  .twice 1 5, .close 5 2 1 2 7 9, .close 5 3 0 5 6 7,
  .close 5 3 1 2 3 8, .twice 2 5, .twice 3 5,
  .twice 4 5, .close 5 11 2 0 8 9, .twice 11 5]

private noncomputable def ask2_23 : Tree := .ask 4 ![
  .close 4 11 3 2 5 9, .close 4 3 2 4 8 9, .twice 0 4,
  .twice 1 4, .close 4 2 1 1 7 9, .close 4 1 0 1 2 6,
  .close 4 1 0 1 6 8, .twice 2 4, .twice 3 4,
  ask2_22, .close 4 2 0 2 6 8, .twice 11 4]

private noncomputable def ask2_24 : Tree := .ask 3 ![
  .close 3 2 1 0 3 4, .close 3 2 1 0 1 4, .twice 0 3,
  .twice 1 3, .close 3 11 0 6 7 8, .close 3 2 1 0 2 4,
  .close 3 1 0 0 6 8, .twice 2 3, ask2_23,
  .close 3 1 0 1 2 5, .close 3 11 1 2 5 9, .twice 11 3]

private noncomputable def ask2_25 : Tree := .ask 4 ![
  .close 4 2 1 0 3 4, .twice 3 4, .twice 0 4,
  .twice 1 4, .close 4 3 2 1 4 5, .close 4 1 0 1 2 6,
  .close 4 1 0 1 6 8, .close 4 2 1 1 9 11, .twice 2 4,
  .close 4 2 1 0 2 3, .close 4 3 0 0 10 11, .twice 11 4]

private noncomputable def ask2_26 : Tree := .ask 9 ![
  .close 9 2 0 2 4 6, .close 9 11 3 4 6 8, .twice 0 9,
  .twice 1 9, .close 9 11 0 5 7 10, .twice 3 9,
  .close 9 11 1 4 5 7, .close 9 1 0 1 3 11, .twice 2 9,
  .close 9 3 0 3 5 7, .close 9 3 0 3 5 11, .twice 11 9]

private noncomputable def ask2_27 : Tree := .ask 9 ![
  .close 9 2 0 2 4 6, .close 9 3 0 1 3 11, .twice 0 9,
  .twice 1 9, .close 9 3 2 2 4 6, .close 9 3 2 3 4 6,
  .close 9 11 1 4 5 7, .twice 3 9, .twice 2 9,
  .close 9 3 0 1 3 6, .close 9 3 2 1 3 11, .twice 11 9]

private noncomputable def ask2_28 : Tree := .ask 3 ![
  .close 3 2 0 2 5 8, ask2_25, .twice 0 3,
  .twice 1 3, .close 3 11 0 6 7 8, ask2_26,
  .close 3 1 0 0 6 8, ask2_27, .twice 2 3,
  .close 3 1 0 1 2 5, .close 3 11 1 2 5 9, .twice 11 3]

private noncomputable def ask2_29 : Tree := .ask 2 ![
  .close 2 1 0 0 3 4, .close 2 11 1 0 7 9, .twice 0 2,
  .twice 1 2, .close 2 1 0 1 3 4, .close 2 1 0 2 5 6,
  ask2_21, ask2_24, ask2_28,
  .close 2 11 0 1 4 8, .close 2 1 0 2 3 4, .twice 11 2]

private noncomputable def ask2_30 : Tree := .ask 7 ![
  .twice 5 7, .close 7 6 0 3 5 7, .twice 0 7,
  .close 7 5 0 3 5 6, .twice 1 7, .close 7 1 0 0 5 11,
  .close 7 5 0 3 6 7, .twice 6 7, .close 7 5 1 0 7 11,
  .close 7 5 0 0 3 6, .close 7 6 1 4 7 9, .twice 11 7]

private noncomputable def ask2_31 : Tree := .ask 6 ![
  .twice 5 6, .close 6 5 0 1 5 7, .twice 0 6,
  .close 6 5 1 0 1 7, .twice 1 6, .close 6 5 0 0 2 4,
  .close 6 5 0 1 6 7, ask2_30, .close 6 11 1 0 7 9,
  .close 6 11 0 1 3 5, .close 6 5 1 1 7 9, .twice 11 6]

private noncomputable def ask2_32 : Tree := .ask 2 ![
  .twice 3 2, .close 2 3 0 0 5 8, .twice 0 2,
  .twice 5 2, .twice 1 2, .close 2 3 0 2 7 10,
  .close 2 1 0 1 3 10, .close 2 5 1 2 7 9, .close 2 3 0 2 5 8,
  .close 2 3 1 3 7 10, .twice 7 2, .twice 11 2]

private noncomputable def ask2_33 : Tree := .ask 3 ![
  ask2_32, .close 3 7 5 1 5 10, .twice 0 3,
  .twice 5 3, .twice 1 3, .close 3 1 0 0 6 10,
  .close 3 7 5 1 5 9, .close 3 7 0 0 6 10, .close 3 1 0 1 6 10,
  .close 3 1 0 1 5 11, .twice 7 3, .twice 11 3]

private noncomputable def ask2_34 : Tree := .ask 7 ![
  .close 7 1 0 0 5 6, .close 7 5 0 2 5 11, .twice 0 7,
  .twice 5 7, .twice 1 7, .close 7 1 0 0 5 11,
  .close 7 5 1 2 7 11, .close 7 11 5 2 6 9, .close 7 5 1 3 7 9,
  .close 7 5 1 1 3 9, ask2_33, .twice 11 7]

private noncomputable def ask2_35 : Tree := .ask 3 ![
  .close 3 2 0 0 5 8, .twice 2 3, .twice 0 3,
  .close 3 2 0 0 1 10, .twice 1 3, .close 3 1 0 0 6 10,
  .close 3 5 1 1 2 4, .twice 5 3, .close 3 1 0 1 6 10,
  .close 3 1 0 1 5 11, .close 3 1 0 3 6 10, .twice 11 3]

private noncomputable def ask2_36 : Tree := .ask 3 ![
  .close 3 2 0 2 7 10, .close 3 5 1 1 7 10, .twice 0 3,
  .close 3 2 0 0 5 6, .twice 1 3, .twice 2 3,
  .close 3 5 1 1 2 4, .twice 5 3, .close 3 1 0 1 6 10,
  .close 3 1 0 1 5 11, .close 3 1 0 3 6 10, .twice 11 3]

private noncomputable def ask2_37 : Tree := .ask 2 ![
  .close 2 5 1 4 5 11, ask2_35, .twice 0 2,
  .close 2 1 0 1 3 4, .twice 1 2, ask2_36,
  .close 2 1 0 1 3 10, .twice 5 2, .close 2 5 1 2 4 11,
  .close 2 11 0 1 4 8, .close 2 5 1 1 4 11, .twice 11 2]

private noncomputable def ask2_38 : Tree := .ask 2 ![
  .twice 3 2, .close 2 3 0 0 5 8, .twice 0 2,
  .close 2 1 0 1 3 4, .twice 1 2, .close 2 3 0 2 7 10,
  .close 2 1 0 1 3 10, .close 2 5 3 0 2 11, .close 2 3 0 2 5 8,
  .twice 5 2, .close 2 5 3 0 3 11, .twice 11 2]

private noncomputable def ask2_39 : Tree := .ask 2 ![
  .close 2 3 0 0 5 8, .twice 3 2, .twice 0 2,
  .close 2 1 0 1 3 4, .twice 1 2, .close 2 8 0 2 3 4,
  .close 2 1 0 1 3 10, .close 2 8 1 2 3 7, .close 2 8 3 4 8 9,
  .twice 5 2, .twice 8 2, .twice 11 2]

private noncomputable def ask2_40 : Tree := .ask 8 ![
  .close 8 11 1 5 9 10, .twice 3 8, .twice 0 8,
  .close 8 5 3 0 5 6, .twice 1 8, .close 8 5 1 2 5 9,
  .close 8 5 3 5 6 11, .close 8 5 1 0 5 10, .close 8 5 0 0 4 6,
  .twice 5 8, ask2_39, .twice 11 8]

private noncomputable def ask2_41 : Tree := .ask 3 ![
  ask2_38, ask2_40, .twice 0 3,
  .close 3 5 0 1 5 6, .twice 1 3, .close 3 1 0 0 6 10,
  .close 3 5 0 2 3 11, .close 3 5 0 0 2 11, .close 3 1 0 1 6 10,
  .twice 5 3, .close 3 1 0 3 6 10, .twice 11 3]

private noncomputable def ask2_42 : Tree := .ask 5 ![
  ask2_31, .close 5 1 0 0 3 10, .twice 0 5,
  ask2_34, .twice 1 5, .close 5 11 0 3 6 10,
  .close 5 1 0 1 4 11, ask2_37, .close 5 1 0 0 4 11,
  ask2_41, .close 5 1 0 4 5 11, .twice 11 5]

private noncomputable def ask2_43 : Tree := .ask 9 ![
  .twice 5 9, .twice 3 9, .twice 0 9,
  .close 9 5 4 0 9 11, .close 9 11 0 5 7 10, .twice 1 9,
  .close 9 3 0 3 7 8, .close 9 3 0 1 3 11, .twice 4 9,
  .close 9 3 1 0 6 9, .close 9 5 3 0 3 11, .twice 11 9]

private noncomputable def ask2_44 : Tree := .ask 4 ![
  .twice 5 4, .twice 3 4, .twice 0 4,
  .close 4 1 0 1 2 6, .close 4 5 1 0 5 7, .twice 1 4,
  .close 4 3 0 0 1 11, .close 4 1 0 1 5 11, ask2_43,
  .close 4 1 0 0 5 11, .close 4 1 0 4 5 11, .twice 11 4]

private noncomputable def ask2_45 : Tree := .ask 10 ![
  .twice 5 10, .close 10 5 1 0 1 6, .twice 0 10,
  .close 10 11 1 0 6 8, .close 10 5 3 3 8 11, .twice 1 10,
  .close 10 11 5 2 4 9, .close 10 5 1 0 1 8, .twice 3 10,
  .close 10 3 1 2 7 10, .close 10 3 1 6 8 10, .twice 11 10]

private noncomputable def ask2_46 : Tree := .ask 7 ![
  .twice 5 7, .close 7 2 1 1 5 10, .twice 0 7,
  .close 7 5 0 3 5 6, .close 7 1 0 0 5 11, .twice 1 7,
  .twice 2 7, .close 7 3 1 2 7 10, .close 7 3 1 7 9 11,
  .twice 3 7, .close 7 3 2 2 9 11, .twice 11 7]

private noncomputable def ask2_47 : Tree := .ask 2 ![
  .twice 5 2, .close 2 1 0 2 5 10, .twice 0 2,
  .close 2 1 0 2 5 6, .close 2 3 1 2 7 10, .twice 1 2,
  ask2_46, .close 2 5 3 0 2 11, .close 2 5 3 4 5 9,
  .twice 3 2, .close 2 5 3 0 3 11, .twice 11 2]

private noncomputable def ask2_48 : Tree := .ask 3 ![
  .twice 5 3, ask2_44, .twice 0 3,
  .close 3 5 1 5 7 9, .close 3 1 0 0 6 10, .twice 1 3,
  .close 3 11 5 1 4 7, .close 3 1 0 0 2 10, ask2_45,
  ask2_47, .close 3 5 1 4 5 9, .twice 11 3]

private noncomputable def ask2_49 : Tree := .ask 7 ![
  .close 7 3 1 5 7 10, .twice 3 7, .twice 0 7,
  .twice 5 7, .close 7 1 0 0 5 11, .twice 1 7,
  .close 7 1 0 0 2 4, .close 7 5 3 1 7 10, .close 7 5 3 3 6 8,
  .close 7 5 3 1 3 10, .close 7 5 3 1 5 10, .twice 11 7]

private noncomputable def ask2_50 : Tree := .ask 2 ![
  .close 2 3 0 2 5 8, .close 2 1 0 2 5 10, .twice 0 2,
  .twice 5 2, .close 2 4 3 1 3 5, .twice 1 2,
  .twice 4 2, .close 2 4 1 1 5 11, .twice 3 2,
  .close 2 11 0 1 4 8, .close 2 4 0 0 6 8, .twice 11 2]

private noncomputable def ask2_51 : Tree := .ask 4 ![
  .close 4 11 3 2 5 9, .close 4 5 0 0 1 11, .twice 0 4,
  .twice 5 4, .close 4 5 3 3 7 10, .twice 1 4,
  ask2_50, .close 4 1 0 1 5 11, .twice 3 4,
  .close 4 1 0 0 5 11, .close 4 1 0 4 5 11, .twice 11 4]

private noncomputable def ask2_52 : Tree := .ask 7 ![
  .twice 4 7, .close 7 5 0 2 5 11, .twice 0 7,
  .twice 5 7, .close 7 1 0 0 5 11, .twice 1 7,
  .close 7 1 0 0 2 4, .close 7 3 0 0 6 10, .close 7 4 3 4 5 10,
  .close 7 4 3 0 4 10, .twice 3 7, .twice 11 7]

private noncomputable def ask2_53 : Tree := .ask 7 ![
  .close 7 4 3 4 5 10, .close 7 4 1 0 1 8, .twice 0 7,
  .twice 5 7, .close 7 1 0 0 5 11, .twice 1 7,
  .close 7 1 0 0 2 4, .close 7 3 0 0 6 10, .twice 4 7,
  .close 7 4 1 0 7 8, .twice 3 7, .twice 11 7]

private noncomputable def ask2_54 : Tree := .ask 4 ![
  ask2_52, .close 4 3 0 0 10 11, .twice 0 4,
  .twice 5 4, .close 4 3 1 2 4 5, .twice 1 4,
  .close 4 3 1 4 6 11, .close 4 1 0 1 5 11, ask2_53,
  .close 4 1 0 0 5 11, .twice 3 4, .twice 11 4]

private noncomputable def ask2_55 : Tree := .ask 3 ![
  .close 3 5 1 5 7 9, ask2_49, .twice 0 3,
  .twice 5 3, .close 3 1 0 0 6 10, .twice 1 3,
  .close 3 5 1 2 5 8, .close 3 1 0 0 2 10, ask2_51,
  .close 3 5 0 1 5 6, ask2_54, .twice 11 3]

private noncomputable def ask2_56 : Tree := .ask 6 ![
  .close 6 5 0 0 1 7, .twice 4 6, .twice 0 6,
  .close 6 3 0 5 6 8, .twice 5 6, .twice 1 6,
  .close 6 4 3 1 3 9, .close 6 5 4 2 4 10, .twice 3 6,
  .close 6 3 0 5 6 7, .close 6 4 3 1 3 11, .twice 11 6]

private noncomputable def ask2_57 : Tree := .ask 10 ![
  .close 10 3 0 1 2 3, .twice 4 10, .twice 0 10,
  .close 10 11 1 0 6 8, .twice 5 10, .twice 1 10,
  .close 10 4 3 4 5 9, .close 10 4 3 6 10 11, .close 10 3 1 2 7 10,
  .twice 3 10, .close 10 5 4 1 3 10, .twice 11 10]

private noncomputable def ask2_58 : Tree := .ask 3 ![
  .close 3 4 1 4 5 9, .twice 4 3, .twice 0 3,
  .close 3 4 1 4 6 9, .twice 5 3, .twice 1 3,
  .close 3 4 0 0 1 11, .close 3 1 0 0 2 10, ask2_56,
  ask2_57, .close 3 4 0 0 10 11, .twice 11 3]

private noncomputable def ask2_59 : Tree := .ask 6 ![
  .close 6 3 0 0 5 7, .close 6 3 0 3 5 7, .twice 0 6,
  .close 6 4 0 0 2 8, .twice 5 6, .twice 1 6,
  .close 6 4 3 3 5 7, .close 6 4 3 3 7 11, .twice 4 6,
  .twice 3 6, .close 6 5 0 0 3 7, .twice 11 6]

private noncomputable def ask2_60 : Tree := .ask 7 ![
  .close 7 4 3 4 5 10, .close 7 4 1 0 1 8, .twice 0 7,
  .close 7 4 1 1 9 11, .twice 5 7, .twice 1 7,
  .close 7 1 0 0 2 4, .close 7 3 0 0 6 10, .twice 4 7,
  .close 7 4 1 0 7 8, .twice 3 7, .twice 11 7]

private noncomputable def ask2_61 : Tree := .ask 3 ![
  .close 3 11 4 2 5 9, .close 3 5 1 5 7 10, .twice 0 3,
  .close 3 5 4 3 7 10, .twice 5 3, .twice 1 3,
  .close 3 5 1 2 4 5, .close 3 1 0 0 2 10, .twice 4 3,
  ask2_59, ask2_60, .twice 11 3]

private noncomputable def ask2_62 : Tree := .ask 4 ![
  .close 4 5 1 0 5 7, ask2_58, .twice 0 4,
  .close 4 1 0 1 2 6, .twice 5 4, .twice 1 4,
  .close 4 11 5 1 3 10, .close 4 1 0 1 5 11, ask2_61,
  .close 4 1 0 0 5 11, .close 4 1 0 4 5 11, .twice 11 4]

private noncomputable def ask2_63 : Tree := .ask 2 ![
  .twice 3 2, .twice 6 2, .twice 0 2,
  .close 2 1 0 2 5 6, .close 2 3 0 3 5 8, .twice 1 2,
  .close 2 6 0 1 2 7, .close 2 5 3 0 2 11, .close 2 3 0 2 5 8,
  .twice 5 2, .close 2 5 3 0 3 11, .twice 11 2]

private noncomputable def ask2_64 : Tree := .ask 3 ![
  ask2_63, .twice 6 3, .twice 0 3,
  .close 3 5 0 1 5 6, .close 3 1 0 0 6 10, .twice 1 3,
  .close 3 5 0 2 3 11, .close 3 1 0 0 2 10, .close 3 5 0 2 5 11,
  .twice 5 3, .close 3 6 1 4 6 9, .twice 11 3]

private noncomputable def ask2_65 : Tree := .ask 2 ![
  .twice 8 2, .close 2 1 0 2 5 10, .twice 0 2,
  .close 2 1 0 2 5 6, .close 2 6 0 1 6 7, .twice 1 2,
  .twice 6 2, .close 2 6 0 2 3 8, .close 2 6 1 0 2 10,
  .twice 5 2, .close 2 8 0 0 7 10, .twice 11 2]

private noncomputable def ask2_66 : Tree := .ask 8 ![
  ask2_65, .close 8 5 0 0 1 4, .twice 0 8,
  .close 8 6 0 0 1 3, .close 8 5 1 2 5 9, .twice 1 8,
  .twice 6 8, .close 8 6 1 4 8 10, .close 8 5 0 0 4 6,
  .twice 5 8, .close 8 6 0 0 2 4, .twice 11 8]

private noncomputable def ask2_67 : Tree := .ask 6 ![
  .close 6 5 1 1 8 9, ask2_64, .twice 0 6,
  .close 6 5 0 1 6 11, .close 6 5 1 0 1 10, .twice 1 6,
  ask2_66, .close 6 5 1 0 5 10, .close 6 5 1 0 6 10,
  .twice 5 6, .close 6 5 0 4 6 11, .twice 11 6]

private noncomputable def ask2_68 : Tree := .ask 5 ![
  ask2_48, .close 5 1 0 2 4 5, .twice 0 5,
  ask2_55, ask2_62, .twice 1 5,
  .close 5 1 0 1 6 10, .close 5 11 1 8 9 10, .close 5 1 0 0 6 10,
  ask2_67, .close 5 1 0 5 6 10, .twice 11 5]

private noncomputable def ask2_69 : Tree := .ask 7 ![
  .close 7 2 1 0 6 7, .twice 2 7, .twice 0 7,
  .close 7 6 1 1 3 4, .twice 6 7, .close 7 1 0 0 2 4,
  .twice 1 7, .close 7 6 1 0 2 7, .close 7 2 1 0 1 6,
  .close 7 1 0 0 2 6, .close 7 6 2 2 9 11, .twice 11 7]

private noncomputable def ask2_70 : Tree := .ask 3 ![
  .close 3 2 0 0 5 8, .twice 2 3, .twice 0 3,
  .close 3 1 0 0 6 8, .close 3 11 0 6 7 8, .close 3 6 2 5 6 11,
  .twice 1 3, .close 3 1 0 0 8 11, .twice 6 3,
  .close 3 6 0 5 6 7, .close 3 6 2 6 9 10, .twice 11 3]

private noncomputable def ask2_71 : Tree := .ask 7 ![
  .close 7 2 1 0 6 7, .twice 2 7, .twice 0 7,
  .close 7 6 0 2 6 11, .close 7 6 2 2 9 11, .close 7 1 0 0 2 4,
  .twice 1 7, .close 7 11 1 2 3 4, .close 7 2 1 0 1 6,
  .close 7 1 0 0 2 6, .twice 6 7, .twice 11 7]

private noncomputable def ask2_72 : Tree := .ask 6 ![
  .close 6 2 0 2 4 8, .twice 2 6, .twice 0 6,
  .close 6 11 1 0 4 7, ask2_69, .close 6 2 1 2 5 10,
  .twice 1 6, .close 6 2 1 2 7 8, ask2_70,
  .close 6 2 1 1 7 8, ask2_71, .twice 11 6]

private noncomputable def ask2_73 : Tree := .ask 4 ![
  .twice 3 4, .twice 6 4, .twice 0 4,
  .twice 2 4, .close 4 3 0 0 7 10, .close 4 2 1 0 1 7,
  .twice 1 4, .close 4 6 1 4 8 10, .close 4 1 0 0 10 11,
  .close 4 3 1 0 3 11, .close 4 6 1 1 3 5, .twice 11 4]

private noncomputable def ask2_74 : Tree := .ask 7 ![
  .twice 3 7, .close 7 6 0 2 7 11, .twice 0 7,
  .twice 2 7, .close 7 6 2 1 4 6, .close 7 1 0 0 2 4,
  .twice 1 7, .close 7 3 0 2 7 8, .close 7 11 2 1 6 10,
  .close 7 1 0 0 2 6, .twice 6 7, .twice 11 7]

private noncomputable def ask2_75 : Tree := .ask 6 ![
  .twice 3 6, ask2_73, .twice 0 6,
  .twice 2 6, .close 6 3 2 2 7 10, .close 6 3 2 2 4 5,
  .twice 1 6, .close 6 2 1 0 2 7, .close 6 11 3 1 9 10,
  .close 6 2 1 0 1 7, ask2_74, .twice 11 6]

private noncomputable def ask2_76 : Tree := .ask 8 ![
  .close 8 7 3 1 8 11, .twice 7 8, .twice 0 8,
  .twice 2 8, .close 8 3 1 2 3 5, .close 8 2 1 1 6 11,
  .twice 1 8, .close 8 2 1 1 3 5, .close 8 2 0 0 4 6,
  .close 8 3 1 1 2 5, .twice 3 8, .twice 11 8]

private noncomputable def ask2_77 : Tree := .ask 7 ![
  .close 7 11 0 3 4 5, ask2_76, .twice 0 7,
  .twice 2 7, .close 7 3 0 0 5 6, .close 7 1 0 0 2 4,
  .twice 1 7, .close 7 3 0 0 6 10, .close 7 11 2 1 6 10,
  .close 7 1 0 0 2 6, .twice 3 7, .twice 11 7]

private noncomputable def ask2_78 : Tree := .ask 3 ![
  ask2_75, .close 3 2 0 0 1 10, .twice 0 3,
  .twice 2 3, .close 3 2 0 1 3 10, .close 3 2 0 0 5 6,
  .twice 1 3, .close 3 1 0 0 8 11, .close 3 2 0 1 2 10,
  .close 3 11 2 1 4 7, ask2_77, .twice 11 3]

private noncomputable def ask2_79 : Tree := .ask 8 ![
  .close 8 2 1 6 8 11, .twice 4 8, .twice 0 8,
  .close 8 2 1 1 6 11, .close 8 2 1 2 6 11, .twice 2 8,
  .twice 1 8, .close 8 11 1 4 5 10, .close 8 2 0 2 4 6,
  .close 8 2 1 1 5 10, .close 8 2 0 2 3 4, .twice 11 8]

private noncomputable def ask2_80 : Tree := .ask 4 ![
  .close 4 2 0 0 5 6, ask2_79, .twice 0 4,
  .close 4 1 0 1 6 8, .close 4 2 0 1 4 7, .twice 2 4,
  .twice 1 4, .close 4 2 0 1 2 7, .close 4 1 0 0 10 11,
  .close 4 11 1 7 8 10, .close 4 11 2 0 3 6, .twice 11 4]

private noncomputable def ask2_81 : Tree := .ask 4 ![
  .close 4 11 3 2 5 9, .close 4 3 2 4 8 9, .twice 0 4,
  .close 4 1 0 1 6 8, .close 4 2 1 1 3 5, .close 4 2 0 1 2 7,
  .twice 1 4, .twice 2 4, .twice 3 4,
  .close 4 11 1 7 8 10, .close 4 2 0 2 6 8, .twice 11 4]

private noncomputable def ask2_82 : Tree := .ask 3 ![
  .close 3 2 1 3 7 8, .close 3 2 1 1 7 8, .twice 0 3,
  .close 3 1 0 0 6 8, .close 3 11 0 6 7 8, .close 3 2 1 2 7 8,
  .twice 1 3, .twice 2 3, ask2_81,
  .close 3 2 1 0 1 11, .close 3 11 2 1 4 8, .twice 11 3]

private noncomputable def ask2_83 : Tree := .ask 2 ![
  .close 2 1 0 0 3 10, ask2_72, .twice 0 2,
  ask2_78, .close 2 1 0 1 3 10, ask2_80,
  .twice 1 2, ask2_82, .close 2 1 0 1 6 8,
  .close 2 11 0 1 4 8, .close 2 1 0 2 3 10, .twice 11 2]

private noncomputable def ask2_84 : Tree := .ask 10 ![
  .twice 3 10, .close 10 2 1 1 4 7, .twice 0 10,
  .close 10 1 0 0 5 8, .close 10 1 0 3 10 11, .close 10 11 2 1 6 7,
  .close 10 3 0 0 1 2, .twice 1 10, .close 10 3 0 1 2 10,
  .close 10 1 0 1 5 8, .twice 2 10, .twice 11 10]

private noncomputable def ask2_85 : Tree := .ask 2 ![
  .twice 3 2, .close 2 3 0 0 5 8, .twice 0 2,
  .close 2 3 1 0 3 4, .close 2 3 0 3 5 8, .close 2 3 0 2 7 10,
  .close 2 3 1 3 7 8, .twice 1 2, .close 2 3 0 2 5 8,
  .close 2 11 0 1 4 8, ask2_84, .twice 11 2]

private noncomputable def ask2_86 : Tree := .ask 2 ![
  .twice 4 2, .twice 3 2, .twice 0 2,
  .twice 7 2, .close 2 4 1 3 4 5, .close 2 4 0 0 5 6,
  .close 2 3 1 1 7 8, .twice 1 2, .twice 9 2,
  .close 2 7 3 1 7 10, .close 2 4 0 2 7 10, .twice 11 2]

private noncomputable def ask2_87 : Tree := .ask 4 ![
  ask2_86, .twice 3 4, .twice 0 4,
  .twice 7 4, .close 4 7 1 2 3 4, .close 4 1 0 1 5 11,
  .close 4 3 0 0 1 11, .twice 1 4, .twice 9 4,
  .close 4 9 0 2 4 7, .close 4 3 0 0 10 11, .twice 11 4]

private noncomputable def ask2_88 : Tree := .ask 7 ![
  .close 7 3 1 0 1 8, .twice 3 7, .twice 0 7,
  ask2_87, .close 7 3 0 3 8 11, .close 7 3 0 3 10 11,
  .close 7 11 1 2 3 4, .twice 1 7, .twice 9 7,
  .close 7 3 1 0 1 9, .close 7 9 3 1 9 11, .twice 11 7]

private noncomputable def ask2_89 : Tree := .ask 10 ![
  .close 10 7 0 3 4 10, .twice 3 10, .twice 0 10,
  .twice 7 10, .close 10 1 0 3 10 11, .close 10 3 0 0 5 7,
  .close 10 9 0 7 8 10, .twice 1 10, .close 10 7 0 8 10 11,
  .close 10 1 0 1 5 8, .twice 9 10, .twice 11 10]

private noncomputable def ask2_90 : Tree := .ask 7 ![
  .close 7 3 1 0 1 8, .twice 3 7, .twice 0 7,
  ask2_89, .close 7 3 0 3 8 11, .close 7 3 0 3 10 11,
  .close 7 11 1 2 3 4, .twice 1 7, .close 7 9 3 1 9 11,
  .close 7 3 1 0 1 9, .twice 9 7, .twice 11 7]

private noncomputable def ask2_91 : Tree := .ask 9 ![
  .close 9 3 1 3 4 10, .twice 3 9, .twice 0 9,
  .close 9 1 0 1 3 11, .close 9 11 0 5 7 10, .close 9 11 3 4 6 8,
  .close 9 3 0 3 7 8, .twice 1 9, ask2_88,
  .close 9 3 1 3 7 10, ask2_90, .twice 11 9]

private noncomputable def ask2_92 : Tree := .ask 7 ![
  .close 7 11 0 3 4 5, .close 7 11 4 0 2 10, .twice 0 7,
  .twice 3 7, .close 7 3 0 3 5 6, .close 7 3 1 2 7 8,
  .twice 2 7, .twice 1 7, .close 7 3 1 3 4 9,
  .twice 4 7, .close 7 3 1 1 2 8, .twice 11 7]

private noncomputable def ask2_93 : Tree := .ask 4 ![
  .close 4 3 0 0 1 2, .close 4 1 0 1 5 8, .twice 0 4,
  .twice 3 4, .close 4 2 1 1 3 5, .close 4 1 0 1 5 11,
  .twice 2 4, .twice 1 4, .close 4 11 2 0 3 9,
  ask2_92, .close 4 2 0 0 6 8, .twice 11 4]

private noncomputable def ask2_94 : Tree := .ask 6 ![
  .close 6 3 0 0 5 8, .close 6 3 0 3 5 8, .twice 0 6,
  .twice 3 6, .close 6 3 2 1 2 4, .close 6 3 2 0 6 10,
  .close 6 3 0 1 2 3, .twice 1 6, .close 6 3 0 5 6 8,
  .close 6 11 0 1 3 5, .twice 2 6, .twice 11 6]

private noncomputable def ask2_95 : Tree := .ask 2 ![
  .close 2 3 1 0 3 4, .close 2 3 0 0 1 10, .twice 0 2,
  .twice 3 2, .close 2 3 0 1 3 10, .close 2 3 0 0 5 6,
  ask2_93, .twice 1 2, .close 2 3 0 1 2 10,
  .close 2 3 1 2 7 9, ask2_94, .twice 11 2]

private noncomputable def ask2_96 : Tree := .ask 7 ![
  .close 7 11 0 3 4 5, .twice 10 7, .twice 0 7,
  .close 7 10 1 3 5 7, .close 7 10 1 1 3 5, .close 7 3 1 2 7 10,
  .close 7 11 1 2 3 4, .twice 1 7, .close 7 10 3 6 10 11,
  .twice 3 7, .close 7 3 1 1 2 10, .twice 11 7]

private noncomputable def ask2_97 : Tree := .ask 8 ![
  .close 8 3 1 1 7 11, .close 8 10 0 0 2 11, .twice 0 8,
  .close 8 10 1 0 5 8, .close 8 10 1 0 5 10, .close 8 10 0 2 10 11,
  .twice 10 8, .twice 1 8, .close 8 3 1 1 2 7,
  .twice 3 8, .close 8 11 10 1 5 9, .twice 11 8]

private noncomputable def ask2_98 : Tree := .ask 10 ![
  .close 10 3 0 1 2 3, ask2_96, .twice 0 10,
  .close 10 1 0 0 5 8, .close 10 1 0 3 10 11, .close 10 3 0 2 3 11,
  ask2_97, .twice 1 10, .close 10 11 3 1 6 7,
  .twice 3 10, .close 10 1 0 5 8 10, .twice 11 10]

private noncomputable def ask2_99 : Tree := .ask 3 ![
  ask2_85, ask2_91, .twice 0 3,
  ask2_95, .close 3 11 0 6 7 8, .close 3 1 0 0 2 10,
  .close 3 1 0 0 8 11, .twice 1 3, .close 3 1 0 1 2 10,
  ask2_98, .close 3 1 0 2 3 10, .twice 11 3]

private noncomputable def ask2_100 : Tree := .ask 10 ![
  .twice 9 10, .close 10 9 0 1 2 10, .twice 0 10,
  .close 10 2 1 2 4 11, .twice 2 10, .close 10 2 0 1 3 10,
  .close 10 9 2 8 9 11, .close 10 2 1 1 4 11, .twice 1 10,
  .close 10 11 9 4 6 8, .close 10 2 1 1 3 6, .twice 11 10]

private noncomputable def ask2_101 : Tree := .ask 6 ![
  .twice 9 6, .close 6 4 0 2 4 8, .twice 0 6,
  .twice 4 6, .close 6 9 4 0 2 4, .twice 2 6,
  .close 6 2 1 0 2 10, .close 6 2 1 2 8 11, .twice 1 6,
  .close 6 2 1 1 8 11, .close 6 4 1 1 3 11, .twice 11 6]

private noncomputable def ask2_102 : Tree := .ask 4 ![
  .twice 9 4, .close 4 1 0 0 2 10, .twice 0 4,
  ask2_101, .close 4 2 0 1 4 7, .twice 2 4,
  .close 4 1 0 0 10 11, .close 4 2 0 1 2 7, .twice 1 4,
  .close 4 9 0 2 4 6, .close 4 11 2 0 3 6, .twice 11 4]

private noncomputable def ask2_103 : Tree := .ask 4 ![
  .twice 9 4, .close 4 1 0 0 2 10, .twice 0 4,
  .close 4 2 1 1 9 11, .close 4 9 0 4 5 10, .close 4 2 0 1 2 7,
  .close 4 1 0 0 10 11, .twice 2 4, .twice 1 4,
  .close 4 9 0 2 4 6, .close 4 2 0 2 6 8, .twice 11 4]

private noncomputable def ask2_104 : Tree := .ask 2 ![
  .twice 9 2, .close 2 1 0 1 4 8, .twice 0 2,
  .close 2 9 0 2 5 10, ask2_100, ask2_102,
  .close 2 1 0 1 6 8, ask2_103, .twice 1 2,
  .close 2 11 0 1 4 8, .close 2 9 1 8 9 11, .twice 11 2]

private noncomputable def ask2_105 : Tree := .ask 6 ![
  .close 6 9 3 0 8 9, .twice 7 6, .twice 0 6,
  .close 6 3 0 1 2 3, .close 6 9 0 4 6 11, .twice 9 6,
  .twice 3 6, .close 6 3 0 2 3 7, .twice 1 6,
  .close 6 9 0 1 3 6, .close 6 7 0 2 7 11, .twice 11 6]

private noncomputable def ask2_106 : Tree := .ask 3 ![
  .close 3 9 7 0 3 8, .twice 7 3, .twice 0 3,
  .close 3 7 1 6 7 8, .close 3 1 0 1 6 10, .twice 9 3,
  ask2_105, .close 3 1 0 1 2 10, .twice 1 3,
  .close 3 7 1 6 7 10, .close 3 9 0 3 5 11, .twice 11 3]

private noncomputable def ask2_107 : Tree := .ask 5 ![
  .close 5 3 1 3 7 9, .close 5 7 3 1 5 10, .twice 0 5,
  .twice 3 5, .close 5 1 0 0 4 11, .twice 9 5,
  .close 5 3 1 2 3 8, .close 5 9 3 0 7 9, .twice 1 5,
  .close 5 3 0 1 5 6, .twice 7 5, .twice 11 5]

private noncomputable def ask2_108 : Tree := .ask 3 ![
  .close 3 7 1 1 8 11, .close 3 9 1 4 6 9, .twice 0 3,
  ask2_107, .close 3 1 0 1 6 10, .twice 9 3,
  .close 3 9 7 0 5 9, .close 3 1 0 1 2 10, .twice 1 3,
  .close 3 7 1 1 9 11, .twice 7 3, .twice 11 3]

private noncomputable def ask2_109 : Tree := .ask 7 ![
  .close 7 1 0 0 4 8, ask2_106, .twice 0 7,
  .close 7 9 1 4 7 8, .close 7 9 1 0 9 11, .twice 9 7,
  .close 7 9 0 4 7 10, .close 7 9 0 3 5 7, .twice 1 7,
  .close 7 1 0 0 8 11, ask2_108, .twice 11 7]

private noncomputable def ask2_110 : Tree := .ask 6 ![
  .twice 3 6, .twice 7 6, .twice 0 6,
  .close 6 3 0 0 5 8, .close 6 9 1 0 2 6, .close 6 9 3 0 8 9,
  .twice 9 6, .close 6 7 0 3 5 7, .twice 1 6,
  .close 6 3 0 0 5 7, .close 6 7 0 2 7 11, .twice 11 6]

private noncomputable def ask2_111 : Tree := .ask 3 ![
  ask2_110, .twice 7 3, .twice 0 3,
  .close 3 7 1 6 7 8, .close 3 1 0 1 6 10, .close 3 7 0 3 10 11,
  .twice 9 3, .close 3 1 0 1 2 10, .twice 1 3,
  .close 3 7 1 6 7 10, .close 3 9 0 3 6 8, .twice 11 3]

private noncomputable def ask2_112 : Tree := .ask 6 ![
  .close 6 3 0 0 5 8, .close 6 3 0 3 5 8, .twice 0 6,
  .twice 3 6, .close 6 9 1 0 2 6, .close 6 7 0 0 2 11,
  .twice 9 6, .close 6 7 3 2 6 10, .twice 1 6,
  .close 6 9 0 3 6 8, .twice 7 6, .twice 11 6]

private noncomputable def ask2_113 : Tree := .ask 3 ![
  .close 3 7 1 1 8 11, .close 3 9 0 3 7 8, .twice 0 3,
  ask2_112, .close 3 1 0 1 6 10, .close 3 9 7 0 5 9,
  .twice 9 3, .close 3 1 0 1 2 10, .twice 1 3,
  .close 3 7 1 1 9 11, .twice 7 3, .twice 11 3]

private noncomputable def ask2_114 : Tree := .ask 7 ![
  .close 7 1 0 0 4 8, ask2_111, .twice 0 7,
  .close 7 9 1 3 7 11, .close 7 9 1 4 6 7, .close 7 9 0 4 7 10,
  .twice 9 7, .close 7 11 9 0 5 10, .twice 1 7,
  .close 7 1 0 0 8 11, ask2_113, .twice 11 7]

private noncomputable def ask2_115 : Tree := .ask 7 ![
  .twice 3 7, .twice 5 7, .twice 0 7,
  .close 7 5 0 2 5 11, .close 7 9 5 0 2 7, .close 7 3 0 2 5 7,
  .close 7 5 0 2 7 11, .twice 9 7, .twice 1 7,
  .close 7 1 0 0 8 11, .close 7 3 1 1 8 11, .twice 11 7]

private noncomputable def ask2_116 : Tree := .ask 5 ![
  .twice 3 5, ask2_115, .twice 0 5,
  .close 5 3 1 3 7 9, .close 5 1 0 0 4 11, .close 5 1 0 0 6 10,
  .close 5 11 3 1 4 7, .twice 9 5, .twice 1 5,
  .close 5 9 3 1 4 9, .close 5 3 1 3 4 9, .twice 11 5]

private noncomputable def ask2_117 : Tree := .ask 2 ![
  .close 2 4 0 0 5 6, .close 2 1 0 1 4 8, .twice 0 2,
  .close 2 9 4 4 7 11, .close 2 4 0 1 4 7, .twice 4 2,
  .close 2 1 0 1 6 8, .twice 9 2, .twice 1 2,
  .close 2 9 0 2 5 7, .twice 3 2, .twice 11 2]

private noncomputable def ask2_118 : Tree := .ask 4 ![
  .close 4 11 9 1 3 10, .close 4 1 0 0 2 10, .twice 0 4,
  .close 4 3 0 0 2 8, .close 4 11 3 2 5 8, ask2_117,
  .close 4 1 0 0 10 11, .twice 9 4, .twice 1 4,
  .close 4 9 3 2 3 6, .twice 3 4, .twice 11 4]

private noncomputable def ask2_119 : Tree := .ask 3 ![
  ask2_116, .close 3 9 0 1 3 11, .twice 0 3,
  .close 3 9 1 2 4 9, .close 3 1 0 1 6 10, .close 3 9 1 7 9 11,
  .close 3 9 1 3 7 11, .twice 9 3, .twice 1 3,
  .close 3 9 0 1 3 6, ask2_118, .twice 11 3]

private noncomputable def ask2_120 : Tree := .ask 4 ![
  .twice 3 4, .close 4 1 0 0 2 10, .twice 0 4,
  .twice 2 4, .close 4 3 0 0 7 10, .close 4 11 9 1 3 8,
  .close 4 1 0 0 10 11, .close 4 2 1 1 9 11, .twice 1 4,
  .close 4 2 1 0 2 3, .twice 9 4, .twice 11 4]

private noncomputable def ask2_121 : Tree := .ask 3 ![
  ask2_120, .close 3 2 0 0 1 10, .twice 0 3,
  .twice 2 3, .close 3 1 0 1 6 10, .close 3 2 0 0 5 6,
  .close 3 9 0 3 6 8, .close 3 1 0 1 2 10, .twice 1 3,
  .close 3 11 2 1 4 7, .twice 9 3, .twice 11 3]

private noncomputable def ask2_122 : Tree := .ask 4 ![
  .close 4 11 2 3 6 10, .close 4 1 0 0 2 10, .twice 0 4,
  .close 4 10 9 3 8 10, .twice 2 4, .close 4 2 0 1 4 7,
  .close 4 1 0 0 10 11, .close 4 10 9 3 5 10, .twice 1 4,
  .twice 10 4, .twice 9 4, .twice 11 4]

private noncomputable def ask2_123 : Tree := .ask 10 ![
  .close 10 2 1 4 10 11, .close 10 11 1 0 3 7, .twice 0 10,
  .close 10 2 1 2 4 11, .twice 2 10, .close 10 2 0 1 3 10,
  .close 10 9 0 7 8 10, .close 10 2 1 1 4 11, .twice 1 10,
  ask2_122, .twice 9 10, .twice 11 10]

private noncomputable def ask2_124 : Tree := .ask 6 ![
  .close 6 2 0 5 6 7, .close 6 10 9 1 7 10, .twice 0 6,
  .close 6 10 1 3 6 8, .close 6 9 1 6 7 11, .close 6 2 1 2 8 11,
  .close 6 2 0 2 3 8, .twice 2 6, .twice 1 6,
  .twice 10 6, .twice 9 6, .twice 11 6]

private noncomputable def ask2_125 : Tree := .ask 10 ![
  .close 10 9 2 3 6 9, .close 10 9 2 0 1 9, .twice 0 10,
  .close 10 9 0 2 5 10, .close 10 2 1 1 4 11, .close 10 2 0 0 1 3,
  .close 10 9 0 7 8 10, .twice 2 10, .twice 1 10,
  ask2_124, .twice 9 10, .twice 11 10]

private noncomputable def ask2_126 : Tree := .ask 2 ![
  .close 2 9 1 8 9 11, .close 2 1 0 1 4 8, .twice 0 2,
  ask2_121, ask2_123, .close 2 9 1 1 8 11,
  .close 2 1 0 1 6 8, ask2_125, .twice 1 2,
  .close 2 11 0 1 4 8, .twice 9 2, .twice 11 2]

private noncomputable def ask2_127 : Tree := .ask 9 ![
  ask2_104, .close 9 11 1 2 4 6, .twice 0 9,
  .close 9 1 0 1 8 11, .close 9 11 0 5 7 10, ask2_109,
  ask2_114, ask2_119, .twice 1 9,
  .close 9 1 0 1 2 6, ask2_126, .twice 11 9]

private noncomputable def ask2_128 : Tree := .ask 10 ![
  .twice 4 10, .close 10 1 0 1 2 3, .twice 0 10,
  .twice 7 10, .close 10 7 5 5 8 11, .close 10 7 1 7 9 11,
  .close 10 4 1 6 10 11, .close 10 1 0 1 5 8, .twice 5 10,
  .twice 1 10, .close 10 5 1 3 8 10, .twice 11 10]

private noncomputable def ask2_129 : Tree := .ask 5 ![
  .twice 4 5, .close 5 7 0 2 5 11, .twice 0 5,
  .twice 7 5, .close 5 4 1 3 5 9, .close 5 11 0 3 6 10,
  .close 5 7 4 3 6 7, .close 5 11 7 2 6 9, ask2_128,
  .twice 1 5, .close 5 7 1 1 6 9, .twice 11 5]

private noncomputable def ask2_130 : Tree := .ask 5 ![
  .close 5 7 0 3 5 6, .close 5 4 0 2 4 10, .twice 0 5,
  .twice 7 5, .close 5 7 1 1 3 9, .close 5 11 0 3 6 10,
  .close 5 7 4 3 7 10, .close 5 11 7 2 6 9, .twice 4 5,
  .twice 1 5, .close 5 4 0 0 7 11, .twice 11 5]

private noncomputable def ask2_131 : Tree := .ask 4 ![
  ask2_129, .close 4 1 0 0 5 8, .twice 0 4,
  .twice 7 4, .close 4 7 1 6 7 9, .close 4 1 0 0 5 11,
  .close 4 11 1 7 8 10, .close 4 11 7 1 8 10, ask2_130,
  .twice 1 4, .close 4 7 1 6 7 8, .twice 11 4]

private noncomputable def ask2_132 : Tree := .ask 2 ![
  .close 2 5 1 5 8 9, .close 2 11 10 5 6 7, .twice 0 2,
  .twice 10 2, .twice 7 2, .close 2 7 5 1 4 5,
  .close 2 10 5 5 6 9, .twice 5 2, .close 2 5 1 2 8 9,
  .twice 1 2, .close 2 5 1 1 8 9, .twice 11 2]

private noncomputable def ask2_133 : Tree := .ask 5 ![
  .close 5 7 1 0 1 11, .close 5 11 1 0 3 8, .twice 0 5,
  .twice 10 5, .twice 7 5, .close 5 10 7 2 5 8,
  .close 5 10 1 5 6 11, ask2_132, .close 5 10 7 5 8 11,
  .twice 1 5, .close 5 10 1 3 5 8, .twice 11 5]

private noncomputable def ask2_134 : Tree := .ask 4 ![
  .close 4 10 1 6 10 11, .close 4 1 0 0 5 8, .twice 0 4,
  .close 4 7 1 6 7 9, .twice 7 4, .close 4 1 0 0 5 11,
  .twice 10 4, .twice 3 4, .close 4 10 3 4 8 11,
  .twice 1 4, .close 4 10 1 6 8 10, .twice 11 4]

private noncomputable def ask2_135 : Tree := .ask 3 ![
  .close 3 10 0 0 1 2, .close 3 7 0 3 8 11, .twice 0 3,
  .close 3 1 0 1 2 5, .twice 7 3, .close 3 10 0 0 2 11,
  .twice 10 3, ask2_134, .close 3 7 0 5 6 7,
  .twice 1 3, .close 3 7 0 0 5 6, .twice 11 3]

private noncomputable def ask2_136 : Tree := .ask 10 ![
  .close 10 7 0 0 3 4, .close 10 1 0 1 2 3, .twice 0 10,
  ask2_133, .twice 7 10, .close 10 7 1 1 9 11,
  ask2_135, .close 10 1 0 1 5 8, .close 10 7 0 0 8 11,
  .twice 1 10, .close 10 11 1 2 3 8, .twice 11 10]

private noncomputable def ask2_137 : Tree := .ask 9 ![
  .close 9 1 0 1 3 6, .close 9 3 0 3 7 8, .twice 0 9,
  .close 9 3 1 3 5 7, .close 9 7 3 0 5 7, .twice 7 9,
  .twice 3 9, .close 9 7 0 3 5 7, .close 9 1 0 1 2 6,
  .twice 1 9, .close 9 3 0 3 6 8, .twice 11 9]

private noncomputable def ask2_138 : Tree := .ask 5 ![
  .close 5 7 0 2 4 5, .close 5 7 0 0 3 10, .twice 0 5,
  .twice 9 5, .close 5 11 7 3 8 9, .twice 7 5,
  .close 5 9 1 2 5 8, .close 5 9 0 2 5 10, .close 5 7 3 4 5 10,
  .twice 1 5, .twice 3 5, .twice 11 5]

private noncomputable def ask2_139 : Tree := .ask 9 ![
  .close 9 1 0 1 3 6, .close 9 7 3 0 8 9, .twice 0 9,
  ask2_138, .close 9 11 0 5 7 10, .twice 7 9,
  .close 9 3 0 3 6 8, .close 9 7 0 3 5 7, .close 9 1 0 1 2 6,
  .twice 1 9, .twice 3 9, .twice 11 9]

private noncomputable def ask2_140 : Tree := .ask 3 ![
  .close 3 7 0 2 5 7, .close 3 7 0 3 10 11, .twice 0 3,
  .close 3 1 0 1 2 5, .close 3 1 0 1 5 11, .twice 7 3,
  ask2_137, .close 3 7 1 2 7 10, .close 3 7 1 7 9 11,
  .twice 1 3, ask2_139, .twice 11 3]

private noncomputable def ask2_141 : Tree := .ask 4 ![
  .close 4 3 1 0 3 11, .close 4 1 0 0 5 8, .twice 0 4,
  .close 4 11 7 1 8 10, .close 4 3 0 0 7 8, .close 4 1 0 0 5 11,
  .twice 3 4, .twice 7 4, .close 4 7 1 7 9 10,
  .twice 1 4, .close 4 3 1 3 6 11, .twice 11 4]

private noncomputable def ask2_142 : Tree := .ask 3 ![
  .close 3 7 0 2 7 8, .close 3 7 1 0 1 9, .twice 0 3,
  .close 3 1 0 1 2 5, .close 3 1 0 1 5 11, .close 3 7 1 2 7 10,
  ask2_141, .twice 7 3, .close 3 7 0 6 7 10,
  .twice 1 3, .close 3 7 0 0 6 10, .twice 11 3]

private noncomputable def ask2_143 : Tree := .ask 5 ![
  .twice 4 5, .close 5 11 1 0 3 8, .twice 0 5,
  .close 5 3 0 2 3 10, .close 5 4 1 3 5 9, .twice 3 5,
  .close 5 3 0 3 6 7, .close 5 3 0 0 6 7, .close 5 3 0 5 6 7,
  .twice 1 5, .twice 7 5, .twice 11 5]

private noncomputable def ask2_144 : Tree := .ask 3 ![
  .twice 4 3, .close 3 4 1 3 5 9, .twice 0 3,
  .close 3 1 0 1 2 5, .close 3 1 0 1 5 11, ask2_143,
  .close 3 4 1 0 3 11, .close 3 7 0 0 6 10, .close 3 7 1 1 9 11,
  .twice 1 3, .twice 7 3, .twice 11 3]

private noncomputable def ask2_145 : Tree := .ask 2 ![
  .close 2 3 0 0 5 8, .twice 3 2, .twice 0 2,
  .close 2 3 0 0 1 10, .close 2 3 1 1 7 10, .close 2 7 1 2 8 11,
  .close 2 11 1 0 3 7, .close 2 4 3 4 8 9, .twice 4 2,
  .twice 1 2, .twice 7 2, .twice 11 2]

private noncomputable def ask2_146 : Tree := .ask 3 ![
  .close 3 7 4 4 5 10, ask2_145, .twice 0 3,
  .close 3 1 0 1 2 5, .close 3 1 0 1 5 11, .close 3 7 4 4 8 11,
  .close 3 11 7 0 4 5, .close 3 7 0 0 6 10, .twice 4 3,
  .twice 1 3, .twice 7 3, .twice 11 3]

private noncomputable def ask2_147 : Tree := .ask 4 ![
  ask2_144, .close 4 1 0 0 5 8, .twice 0 4,
  .close 4 7 1 6 7 8, .close 4 11 7 0 1 6, .close 4 1 0 0 5 11,
  .close 4 11 1 7 8 10, .close 4 7 1 2 7 10, ask2_146,
  .twice 1 4, .twice 7 4, .twice 11 4]

private noncomputable def ask2_148 : Tree := .ask 7 ![
  .close 7 11 0 3 4 5, .close 7 11 1 2 6 10, .twice 0 7,
  ask2_131, ask2_136, ask2_140,
  .close 7 1 0 0 2 6, ask2_142, .close 7 1 0 0 8 11,
  .twice 1 7, ask2_147, .twice 11 7]

private noncomputable def ask2_149 : Tree := .ask 5 ![
  .close 5 3 2 0 5 11, .twice 2 5, .twice 0 5,
  .close 5 3 0 1 5 6, .close 5 1 0 4 5 11, .close 5 1 0 5 6 10,
  .twice 10 5, .close 5 3 0 0 2 11, .close 5 3 0 2 5 11,
  .twice 3 5, .twice 1 5, .twice 11 5]

private noncomputable def ask2_150 : Tree := .ask 3 ![
  .close 3 2 0 0 5 8, .twice 2 3, .twice 0 3,
  .close 3 2 0 0 1 10, .close 3 1 0 3 6 10, .close 3 10 0 0 2 11,
  .twice 10 3, .close 3 1 0 2 3 10, .close 3 10 1 1 6 8,
  ask2_149, .twice 1 3, .twice 11 3]

private noncomputable def ask2_151 : Tree := .ask 10 ![
  .close 10 2 1 4 7 10, .twice 2 10, .twice 0 10,
  .close 10 2 1 2 4 7, .close 10 2 1 1 6 9, .close 10 2 0 5 7 10,
  ask2_150, .close 10 1 0 5 8 10, .close 10 2 0 0 1 4,
  .close 10 11 1 2 3 8, .twice 1 10, .twice 11 10]

private noncomputable def ask2_152 : Tree := .ask 3 ![
  .close 3 2 0 3 5 8, .close 3 6 1 4 6 9, .twice 0 3,
  .close 3 2 0 1 3 10, .twice 2 3, .twice 6 3,
  .close 3 7 2 3 6 11, .twice 4 3, .twice 7 3,
  .close 3 7 1 1 9 11, .twice 1 3, .twice 11 3]

private noncomputable def ask2_153 : Tree := .ask 7 ![
  .close 7 11 0 3 4 5, .close 7 4 1 1 2 10, .twice 0 7,
  .close 7 6 2 2 3 11, .twice 2 7, .twice 6 7,
  .close 7 6 4 3 4 5, .twice 4 7, ask2_152,
  .close 7 4 1 2 7 10, .twice 1 7, .twice 11 7]

private noncomputable def ask2_154 : Tree := .ask 6 ![
  .close 6 2 0 4 6 8, .close 6 11 4 2 5 8, .twice 0 6,
  .close 6 4 0 2 6 8, .twice 2 6, ask2_153,
  .close 6 2 0 1 6 7, .twice 4 6, .close 6 4 2 2 3 9,
  .close 6 4 0 5 6 8, .twice 1 6, .twice 11 6]

private noncomputable def ask2_155 : Tree := .ask 5 ![
  .close 5 6 0 0 2 4, .close 5 4 0 2 4 10, .twice 0 5,
  .close 5 6 0 0 2 3, .twice 2 5, .twice 6 5,
  .close 5 11 2 8 9 10, .close 5 2 1 1 4 11, .twice 4 5,
  .close 5 6 4 0 5 8, .twice 1 5, .twice 11 5]

private noncomputable def ask2_156 : Tree := .ask 6 ![
  .close 6 2 0 4 6 8, .close 6 4 2 2 8 10, .twice 0 6,
  .close 6 4 0 0 2 8, .twice 2 6, ask2_155,
  .close 6 2 0 1 6 7, .close 6 4 2 2 3 9, .twice 4 6,
  .close 6 4 0 0 5 8, .twice 1 6, .twice 11 6]

private noncomputable def ask2_157 : Tree := .ask 4 ![
  .close 4 2 1 4 7 10, .close 4 1 0 4 5 8, .twice 0 4,
  .close 4 2 1 2 3 6, .twice 2 4, .close 4 1 0 4 5 11,
  .close 4 2 1 1 7 10, ask2_154, ask2_156,
  .close 4 2 1 2 7 10, .twice 1 4, .twice 11 4]

private noncomputable def ask2_158 : Tree := .ask 3 ![
  .twice 10 3, .close 3 10 2 0 10 11, .twice 0 3,
  .close 3 2 0 0 5 6, .close 3 1 0 3 6 10, .twice 2 3,
  .close 3 10 0 0 1 2, .close 3 1 0 2 3 10, .twice 4 3,
  .close 3 10 0 1 2 3, .twice 1 3, .twice 11 3]

private noncomputable def ask2_159 : Tree := .ask 6 ![
  .close 6 3 1 1 4 9, .twice 3 6, .twice 0 6,
  .close 6 3 0 3 5 8, .close 6 10 4 1 8 10, .twice 2 6,
  .twice 10 6, .close 6 3 1 3 4 9, .twice 4 6,
  .close 6 3 0 3 5 7, .twice 1 6, .twice 11 6]

private noncomputable def ask2_160 : Tree := .ask 3 ![
  .close 3 2 0 2 7 10, ask2_159, .twice 0 3,
  .close 3 2 0 0 5 6, .close 3 1 0 3 6 10, .twice 2 3,
  .twice 10 3, .close 3 1 0 2 3 10, .twice 4 3,
  .close 3 10 4 4 5 7, .twice 1 3, .twice 11 3]

private noncomputable def ask2_161 : Tree := .ask 10 ![
  ask2_158, .close 10 1 0 2 3 10, .twice 0 10,
  .close 10 4 1 2 4 7, .close 10 2 0 1 3 10, .twice 2 10,
  ask2_160, .close 10 1 0 5 8 10, .twice 4 10,
  .close 10 2 0 1 2 3, .twice 1 10, .twice 11 10]

private noncomputable def ask2_162 : Tree := .ask 3 ![
  .close 3 2 0 2 7 10, .close 3 9 0 1 3 11, .twice 0 3,
  .close 3 2 0 0 5 6, .close 3 1 0 3 6 10, .twice 2 3,
  .close 3 4 1 3 6 11, .twice 9 3, .close 3 9 2 3 4 6,
  .twice 4 3, .twice 1 3, .twice 11 3]

private noncomputable def ask2_163 : Tree := .ask 9 ![
  .close 9 4 0 2 4 6, .close 9 11 2 0 6 10, .twice 0 9,
  .close 9 4 2 0 4 7, .close 9 2 1 1 10 11, .twice 2 9,
  .close 9 11 4 3 7 10, ask2_162, .close 9 2 1 1 8 11,
  .twice 4 9, .twice 1 9, .twice 11 9]

private noncomputable def ask2_164 : Tree := .ask 4 ![
  .close 4 2 0 0 5 6, .close 4 1 0 4 5 8, .twice 0 4,
  .close 4 2 1 2 6 11, .close 4 2 0 1 4 7, .twice 2 4,
  .close 4 2 0 0 1 7, .close 4 2 0 1 2 7, ask2_161,
  ask2_163, .twice 1 4, .twice 11 4]

private noncomputable def ask2_165 : Tree := .ask 10 ![
  .close 10 6 2 4 6 8, .twice 8 10, .twice 0 10,
  .close 10 6 0 0 4 11, .twice 6 10, .close 10 2 0 0 1 3,
  .close 10 8 0 0 2 11, .twice 2 10, .close 10 2 0 0 5 8,
  .close 10 2 1 1 3 7, .twice 1 10, .twice 11 10]

private noncomputable def ask2_166 : Tree := .ask 6 ![
  .close 6 2 0 5 6 7, .twice 8 6, .twice 0 6,
  .close 6 8 1 1 4 7, ask2_165, .close 6 8 2 2 4 5,
  .close 6 2 0 2 3 8, .twice 2 6, .close 6 8 1 1 2 7,
  .close 6 11 0 1 3 5, .twice 1 6, .twice 11 6]

private noncomputable def ask2_167 : Tree := .ask 9 ![
  .close 9 5 1 1 8 11, .close 9 5 1 1 3 7, .twice 0 9,
  .twice 5 9, .close 9 5 2 1 5 11, .close 9 5 2 0 5 7,
  .close 9 5 1 3 5 7, .twice 2 9, .close 9 2 0 1 2 6,
  .twice 8 9, .twice 1 9, .twice 11 9]

private noncomputable def ask2_168 : Tree := .ask 3 ![
  .close 3 5 1 5 8 11, .close 3 5 1 1 4 6, .twice 0 3,
  .close 3 11 1 2 5 9, .close 3 1 0 3 6 10, .close 3 5 0 3 6 7,
  .twice 5 3, .twice 2 3, .close 3 5 2 2 6 11,
  .twice 8 3, .twice 1 3, .twice 11 3]

private noncomputable def ask2_169 : Tree := .ask 5 ![
  .close 5 11 1 3 8 9, .close 5 8 0 0 1 4, .twice 0 5,
  ask2_167, .close 5 1 0 4 5 11, .close 5 1 0 5 6 10,
  ask2_168, .twice 2 5, .close 5 8 0 0 4 6,
  .twice 8 5, .twice 1 5, .twice 11 5]

private noncomputable def ask2_170 : Tree := .ask 8 ![
  .close 8 2 0 0 6 7, ask2_166, .twice 0 8,
  .close 8 2 1 1 3 7, .close 8 2 1 2 3 7, .close 8 2 1 4 8 11,
  .close 8 2 0 1 3 8, .twice 2 8, .close 8 11 2 3 4 5,
  ask2_169, .twice 1 8, .twice 11 8]

private noncomputable def ask2_171 : Tree := .ask 10 ![
  .twice 6 10, .close 10 1 0 2 3 10, .twice 0 10,
  .twice 4 10, .close 10 2 0 5 8 10, .close 10 6 4 0 6 11,
  .close 10 4 1 4 6 8, .close 10 1 0 5 8 10, .twice 2 10,
  .close 10 2 0 2 5 8, .twice 1 10, .twice 11 10]

private noncomputable def ask2_172 : Tree := .ask 6 ![
  ask2_171, .close 6 4 0 2 4 8, .twice 0 6,
  .twice 4 6, .close 6 4 1 2 6 7, .close 6 4 0 1 6 11,
  .close 6 11 2 0 9 10, .close 6 4 0 2 6 8, .twice 2 6,
  .close 6 4 1 3 6 11, .twice 1 6, .twice 11 6]

private noncomputable def ask2_173 : Tree := .ask 3 ![
  .close 3 2 0 2 5 8, .close 3 4 1 4 6 10, .twice 0 3,
  .close 3 2 0 1 2 10, .twice 4 3, .close 3 4 1 2 4 5,
  .close 3 4 0 0 7 8, .close 3 1 0 2 3 10, .twice 2 3,
  .close 3 4 1 2 3 5, .twice 1 3, .twice 11 3]

private noncomputable def ask2_174 : Tree := .ask 4 ![
  .close 4 2 1 4 10 11, .close 4 1 0 4 5 8, .twice 0 4,
  ask2_172, ask2_173, .close 4 1 0 4 5 11,
  .close 4 2 1 1 10 11, .close 4 2 1 3 4 8, .twice 2 4,
  .close 4 2 1 2 10 11, .twice 1 4, .twice 11 4]

private noncomputable def ask2_175 : Tree := .ask 2 ![
  .close 2 11 1 3 4 7, ask2_151, .twice 0 2,
  .close 2 1 0 2 3 4, ask2_157, ask2_164,
  .close 2 1 0 2 3 10, ask2_170, ask2_174,
  .close 2 11 0 1 4 8, .twice 1 2, .twice 11 2]

private noncomputable def ask2_176 : Tree := .ask 1 ![
  .close 1 11 0 6 8 10, ask2_16, .twice 0 1,
  ask2_29, ask2_42, ask2_68,
  ask2_83, ask2_99, ask2_127,
  ask2_148, ask2_175, .twice 11 1]

private theorem checked : ask2_176.check (start 2) := by
  rw [ask2_176,Tree.check,decide_eq_true_eq]
  intro j
  fin_cases j <;> decide +kernel

theorem found2 {π : I → I} (hp : Function.Injective π) (hx : π 11 = 11) (hy : π 0 = 2) :
    Found π := Tree.sound checked (starting hx hy) hp

#print axioms found2
end Bounds811.Twelve
