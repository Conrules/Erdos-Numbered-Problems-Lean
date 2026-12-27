import ErdosGraph3.LatinBlocks

/-!
# The short case of the Latin square search

Each of the 64 prefix checks proves that the list includes every
possible next row with those two initial entries. Each front check
rules out a completion when the next row begins with 2. The other
rows are relevant only in subsequent positions.
-/

namespace Bounds811.Latin.Short

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def front : List Row := [
    (0x54876213, 0x65487132), (0x45876213, 0x65478132), (0x54786213, 0x56487132),
    (0x45786213, 0x56478132), (0x65847213, 0x64875132), (0x56847213, 0x64785132),
    (0x64587213, 0x54867132), (0x46587213, 0x54768132), (0x65748213, 0x46875132),
    (0x56748213, 0x46785132), (0x64578213, 0x45867132), (0x46578213, 0x45768132),
    (0x51286743, 0x53482167), (0x15286743, 0x53472168), (0x51276843, 0x35482167),
    (0x15276843, 0x35472168), (0x61842753, 0x63825147), (0x16842753, 0x63725148),
    (0x61742853, 0x36825147), (0x16742853, 0x36725148), (0x41528763, 0x43268157),
    (0x14528763, 0x43267158), (0x41527863, 0x34268157), (0x14527863, 0x34267158),
    (0x62581473, 0x52863174), (0x26581473, 0x52763184), (0x42816573, 0x62438175),
    (0x24816573, 0x62437185), (0x52148673, 0x42385176), (0x25148673, 0x42375186),
    (0x21546873, 0x32465187), (0x12546873, 0x32465178), (0x62571483, 0x25863174),
    (0x26571483, 0x25763184), (0x42716583, 0x26438175), (0x24716583, 0x26437185),
    (0x52147683, 0x24385176), (0x25147683, 0x24375186), (0x21546783, 0x23465187),
    (0x12546783, 0x23465178)]

def rest : List Row := [
    (0x63582714, 0x53861742), (0x36582714, 0x53761842), (0x63572814, 0x35861742),
    (0x36572814, 0x35761842), (0x32871654, 0x65321874), (0x23781654, 0x56321784),
    (0x12873654, 0x65321478), (0x21783654, 0x56321487), (0x32817654, 0x64321875),
    (0x31827654, 0x64321857), (0x31287654, 0x54321867), (0x21387654, 0x54321687),
    (0x23718654, 0x46321785), (0x13728654, 0x46321758), (0x13278654, 0x45321768),
    (0x12378654, 0x45321678), (0x53186274, 0x52481736), (0x35186274, 0x52471836),
    (0x65321874, 0x32871654), (0x56213874, 0x32781465), (0x53176284, 0x25481736),
    (0x35176284, 0x25471836), (0x56321784, 0x23781654), (0x65213784, 0x23871465),
    (0x43826715, 0x63418752), (0x34826715, 0x63417852), (0x43726815, 0x36418752),
    (0x34726815, 0x36417852), (0x31872465, 0x65213847), (0x13782465, 0x56213748),
    (0x21873465, 0x65213487), (0x12783465, 0x56213478), (0x23817465, 0x64213785),
    (0x21837465, 0x64213587), (0x23187465, 0x54213786), (0x13287465, 0x54213768),
    (0x32718465, 0x46213875), (0x12738465, 0x46213578), (0x32178465, 0x45213876),
    (0x31278465, 0x45213867), (0x63841275, 0x62815734), (0x36841275, 0x62715834),
    (0x64132875, 0x32817546), (0x46213875, 0x32718465), (0x63741285, 0x26815734),
    (0x36741285, 0x26715834), (0x46132785, 0x23718546), (0x64213785, 0x23817465),
    (0x53248716, 0x43185762), (0x35248716, 0x43175862), (0x53247816, 0x34185762),
    (0x35247816, 0x34175862), (0x23871546, 0x65132784), (0x32781546, 0x56132874),
    (0x13872546, 0x65132748), (0x31782546, 0x56132847), (0x13827546, 0x64132758),
    (0x12837546, 0x64132578), (0x32187546, 0x54132876), (0x12387546, 0x54132678),
    (0x31728546, 0x46132857), (0x21738546, 0x46132587), (0x23178546, 0x45132786),
    (0x21378546, 0x45132687), (0x43518276, 0x42168735), (0x34518276, 0x42167835),
    (0x45321876, 0x32178654), (0x54132876, 0x32187546), (0x43517286, 0x24168735),
    (0x34517286, 0x24167835), (0x54321786, 0x23187654), (0x45132786, 0x23178546),
    (0x52386417, 0x51483672), (0x25386417, 0x51473682), (0x62843517, 0x61835472),
    (0x26843517, 0x61735482), (0x42538617, 0x41368572), (0x24538617, 0x41367582),
    (0x32546817, 0x31465872), (0x23546817, 0x31465782), (0x61583247, 0x51862437),
    (0x16583247, 0x51762438), (0x65321847, 0x31872654), (0x56132847, 0x31782546),
    (0x41836257, 0x61428537), (0x14836257, 0x61427538), (0x64321857, 0x31827654),
    (0x46213857, 0x31728465), (0x51348267, 0x41285637), (0x15348267, 0x41275638),
    (0x54132867, 0x31287546), (0x45213867, 0x31278465), (0x31546287, 0x21465837),
    (0x13546287, 0x21465738), (0x56132487, 0x21783546), (0x65213487, 0x21873465),
    (0x64321587, 0x21837654), (0x46132587, 0x21738546), (0x54321687, 0x21387654),
    (0x45213687, 0x21378465), (0x52376418, 0x15483672), (0x25376418, 0x15473682),
    (0x62743518, 0x16835472), (0x26743518, 0x16735482), (0x42537618, 0x14368572),
    (0x24537618, 0x14367582), (0x32546718, 0x13465872), (0x23546718, 0x13465782),
    (0x61573248, 0x15862437), (0x16573248, 0x15762438), (0x56321748, 0x13782654),
    (0x65132748, 0x13872546), (0x41736258, 0x16428537), (0x14736258, 0x16427538),
    (0x46321758, 0x13728654), (0x64213758, 0x13827465), (0x51347268, 0x14285637),
    (0x15347268, 0x14275638), (0x45132768, 0x13278546), (0x54213768, 0x13287465),
    (0x31546278, 0x12465837), (0x13546278, 0x12465738), (0x65132478, 0x12873546),
    (0x56213478, 0x12783465), (0x46321578, 0x12738654), (0x64132578, 0x12837546),
    (0x45321678, 0x12378654), (0x54213678, 0x12387465)]

def candidates := front ++ rest

private theorem b00 : check short candidates 0 0 = true := by decide +kernel
private theorem b01 : check short candidates 0 1 = true := by decide +kernel
private theorem b02 : check short candidates 0 2 = true := by decide +kernel
private theorem b03 : check short candidates 0 3 = true := by decide +kernel
private theorem b04 : check short candidates 0 4 = true := by decide +kernel
private theorem b05 : check short candidates 0 5 = true := by decide +kernel
private theorem b06 : check short candidates 0 6 = true := by decide +kernel
private theorem b07 : check short candidates 0 7 = true := by decide +kernel
private theorem b10 : check short candidates 1 0 = true := by decide +kernel
private theorem b11 : check short candidates 1 1 = true := by decide +kernel
private theorem b12 : check short candidates 1 2 = true := by decide +kernel
private theorem b13 : check short candidates 1 3 = true := by decide +kernel
private theorem b14 : check short candidates 1 4 = true := by decide +kernel
private theorem b15 : check short candidates 1 5 = true := by decide +kernel
private theorem b16 : check short candidates 1 6 = true := by decide +kernel
private theorem b17 : check short candidates 1 7 = true := by decide +kernel
private theorem b20 : check short candidates 2 0 = true := by decide +kernel
private theorem b21 : check short candidates 2 1 = true := by decide +kernel
private theorem b22 : check short candidates 2 2 = true := by decide +kernel
private theorem b23 : check short candidates 2 3 = true := by decide +kernel
private theorem b24 : check short candidates 2 4 = true := by decide +kernel
private theorem b25 : check short candidates 2 5 = true := by decide +kernel
private theorem b26 : check short candidates 2 6 = true := by decide +kernel
private theorem b27 : check short candidates 2 7 = true := by decide +kernel
private theorem b30 : check short candidates 3 0 = true := by decide +kernel
private theorem b31 : check short candidates 3 1 = true := by decide +kernel
private theorem b32 : check short candidates 3 2 = true := by decide +kernel
private theorem b33 : check short candidates 3 3 = true := by decide +kernel
private theorem b34 : check short candidates 3 4 = true := by decide +kernel
private theorem b35 : check short candidates 3 5 = true := by decide +kernel
private theorem b36 : check short candidates 3 6 = true := by decide +kernel
private theorem b37 : check short candidates 3 7 = true := by decide +kernel
private theorem b40 : check short candidates 4 0 = true := by decide +kernel
private theorem b41 : check short candidates 4 1 = true := by decide +kernel
private theorem b42 : check short candidates 4 2 = true := by decide +kernel
private theorem b43 : check short candidates 4 3 = true := by decide +kernel
private theorem b44 : check short candidates 4 4 = true := by decide +kernel
private theorem b45 : check short candidates 4 5 = true := by decide +kernel
private theorem b46 : check short candidates 4 6 = true := by decide +kernel
private theorem b47 : check short candidates 4 7 = true := by decide +kernel
private theorem b50 : check short candidates 5 0 = true := by decide +kernel
private theorem b51 : check short candidates 5 1 = true := by decide +kernel
private theorem b52 : check short candidates 5 2 = true := by decide +kernel
private theorem b53 : check short candidates 5 3 = true := by decide +kernel
private theorem b54 : check short candidates 5 4 = true := by decide +kernel
private theorem b55 : check short candidates 5 5 = true := by decide +kernel
private theorem b56 : check short candidates 5 6 = true := by decide +kernel
private theorem b57 : check short candidates 5 7 = true := by decide +kernel
private theorem b60 : check short candidates 6 0 = true := by decide +kernel
private theorem b61 : check short candidates 6 1 = true := by decide +kernel
private theorem b62 : check short candidates 6 2 = true := by decide +kernel
private theorem b63 : check short candidates 6 3 = true := by decide +kernel
private theorem b64 : check short candidates 6 4 = true := by decide +kernel
private theorem b65 : check short candidates 6 5 = true := by decide +kernel
private theorem b66 : check short candidates 6 6 = true := by decide +kernel
private theorem b67 : check short candidates 6 7 = true := by decide +kernel
private theorem b70 : check short candidates 7 0 = true := by decide +kernel
private theorem b71 : check short candidates 7 1 = true := by decide +kernel
private theorem b72 : check short candidates 7 2 = true := by decide +kernel
private theorem b73 : check short candidates 7 3 = true := by decide +kernel
private theorem b74 : check short candidates 7 4 = true := by decide +kernel
private theorem b75 : check short candidates 7 5 = true := by decide +kernel
private theorem b76 : check short candidates 7 6 = true := by decide +kernel
private theorem b77 : check short candidates 7 7 = true := by decide +kernel

theorem all_rows : Covers short candidates :=
  eight (fun x => ∀ y, check short candidates x y = true)
    (eight (check short candidates 0 · = true) b00 b01 b02 b03 b04 b05 b06 b07)
    (eight (check short candidates 1 · = true) b10 b11 b12 b13 b14 b15 b16 b17)
    (eight (check short candidates 2 · = true) b20 b21 b22 b23 b24 b25 b26 b27)
    (eight (check short candidates 3 · = true) b30 b31 b32 b33 b34 b35 b36 b37)
    (eight (check short candidates 4 · = true) b40 b41 b42 b43 b44 b45 b46 b47)
    (eight (check short candidates 5 · = true) b50 b51 b52 b53 b54 b55 b56 b57)
    (eight (check short candidates 6 · = true) b60 b61 b62 b63 b64 b65 b66 b67)
    (eight (check short candidates 7 · = true) b70 b71 b72 b73 b74 b75 b76 b77)

private theorem t0 : nextFails candidates (0x54876213, 0x65487132) = true := by decide +kernel
private theorem t1 : nextFails candidates (0x45876213, 0x65478132) = true := by decide +kernel
private theorem t2 : nextFails candidates (0x54786213, 0x56487132) = true := by decide +kernel
private theorem t3 : nextFails candidates (0x45786213, 0x56478132) = true := by decide +kernel
private theorem t4 : nextFails candidates (0x65847213, 0x64875132) = true := by decide +kernel
private theorem t5 : nextFails candidates (0x56847213, 0x64785132) = true := by decide +kernel
private theorem t6 : nextFails candidates (0x64587213, 0x54867132) = true := by decide +kernel
private theorem t7 : nextFails candidates (0x46587213, 0x54768132) = true := by decide +kernel
private theorem t8 : nextFails candidates (0x65748213, 0x46875132) = true := by decide +kernel
private theorem t9 : nextFails candidates (0x56748213, 0x46785132) = true := by decide +kernel
private theorem t10 : nextFails candidates (0x64578213, 0x45867132) = true := by decide +kernel
private theorem t11 : nextFails candidates (0x46578213, 0x45768132) = true := by decide +kernel
private theorem t12 : nextFails candidates (0x51286743, 0x53482167) = true := by decide +kernel
private theorem t13 : nextFails candidates (0x15286743, 0x53472168) = true := by decide +kernel
private theorem t14 : nextFails candidates (0x51276843, 0x35482167) = true := by decide +kernel
private theorem t15 : nextFails candidates (0x15276843, 0x35472168) = true := by decide +kernel
private theorem t16 : nextFails candidates (0x61842753, 0x63825147) = true := by decide +kernel
private theorem t17 : nextFails candidates (0x16842753, 0x63725148) = true := by decide +kernel
private theorem t18 : nextFails candidates (0x61742853, 0x36825147) = true := by decide +kernel
private theorem t19 : nextFails candidates (0x16742853, 0x36725148) = true := by decide +kernel
private theorem t20 : nextFails candidates (0x41528763, 0x43268157) = true := by decide +kernel
private theorem t21 : nextFails candidates (0x14528763, 0x43267158) = true := by decide +kernel
private theorem t22 : nextFails candidates (0x41527863, 0x34268157) = true := by decide +kernel
private theorem t23 : nextFails candidates (0x14527863, 0x34267158) = true := by decide +kernel
private theorem t24 : nextFails candidates (0x62581473, 0x52863174) = true := by decide +kernel
private theorem t25 : nextFails candidates (0x26581473, 0x52763184) = true := by decide +kernel
private theorem t26 : nextFails candidates (0x42816573, 0x62438175) = true := by decide +kernel
private theorem t27 : nextFails candidates (0x24816573, 0x62437185) = true := by decide +kernel
private theorem t28 : nextFails candidates (0x52148673, 0x42385176) = true := by decide +kernel
private theorem t29 : nextFails candidates (0x25148673, 0x42375186) = true := by decide +kernel
private theorem t30 : nextFails candidates (0x21546873, 0x32465187) = true := by decide +kernel
private theorem t31 : nextFails candidates (0x12546873, 0x32465178) = true := by decide +kernel
private theorem t32 : nextFails candidates (0x62571483, 0x25863174) = true := by decide +kernel
private theorem t33 : nextFails candidates (0x26571483, 0x25763184) = true := by decide +kernel
private theorem t34 : nextFails candidates (0x42716583, 0x26438175) = true := by decide +kernel
private theorem t35 : nextFails candidates (0x24716583, 0x26437185) = true := by decide +kernel
private theorem t36 : nextFails candidates (0x52147683, 0x24385176) = true := by decide +kernel
private theorem t37 : nextFails candidates (0x25147683, 0x24375186) = true := by decide +kernel
private theorem t38 : nextFails candidates (0x21546783, 0x23465187) = true := by decide +kernel
private theorem t39 : nextFails candidates (0x12546783, 0x23465178) = true := by decide +kernel

theorem no_extension : dead 6 2 candidates = true := by
  apply sealed front rest
  · change front.all (nextFails candidates) = true
    simp only [front,List.all_cons,List.all_nil,Bool.and_self,
    t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11,
    t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23,
    t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35,
    t36, t37, t38, t39]
  · decide +kernel

#print axioms all_rows
#print axioms no_extension
end Bounds811.Latin.Short
