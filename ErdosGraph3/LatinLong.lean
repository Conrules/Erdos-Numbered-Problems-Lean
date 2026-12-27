import ErdosGraph3.LatinBlocks

/-!
# The long case of the Latin square search

Each of the 64 prefix checks proves that the list includes every
possible next row with those two initial entries. Each front check
rules out a completion when the next row begins with 2. The other
rows are relevant only in subsequent positions.
-/

namespace Bounds811.Latin.Long

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def front : List Row := [
    (0x75846213, 0x68475132), (0x54876213, 0x65487132), (0x75486213, 0x58476132),
    (0x74586213, 0x58467132), (0x65847213, 0x64875132), (0x56847213, 0x64785132),
    (0x65487213, 0x54876132), (0x56487213, 0x54786132), (0x64587213, 0x54867132),
    (0x76548213, 0x48765132), (0x65478213, 0x45876132), (0x56478213, 0x45786132),
    (0x64578213, 0x45867132), (0x75286413, 0x58473162), (0x62478513, 0x45836172),
    (0x25847613, 0x64375182), (0x64582713, 0x53867142), (0x56427813, 0x34786152),
    (0x75186243, 0x58472136), (0x72816543, 0x68432175), (0x26817543, 0x64732185),
    (0x62187543, 0x54832176), (0x26178543, 0x45732186), (0x25187643, 0x54372186),
    (0x52178643, 0x45382176), (0x25178643, 0x45372186), (0x21578643, 0x45362187),
    (0x62581743, 0x53862174), (0x51826743, 0x63482157), (0x15286743, 0x53472168),
    (0x21586743, 0x53462187), (0x26518743, 0x43762185), (0x26571843, 0x35762184),
    (0x12576843, 0x35462178), (0x61478253, 0x45826137), (0x26871453, 0x65723184),
    (0x76812453, 0x68723145), (0x71842653, 0x68325147), (0x74182653, 0x58327146),
    (0x21487653, 0x54326187), (0x24178653, 0x45327186), (0x61842753, 0x63825147),
    (0x16842753, 0x63725148), (0x61482753, 0x53826147), (0x21846753, 0x63425187),
    (0x62471853, 0x35826174), (0x76142853, 0x38725146), (0x16472853, 0x35726148),
    (0x14276853, 0x35427168), (0x26417853, 0x34726185), (0x15847263, 0x64275138),
    (0x75821463, 0x68273154), (0x52871463, 0x65283174), (0x75182463, 0x58273146),
    (0x25817463, 0x64273185), (0x71528463, 0x48263157), (0x74812563, 0x68237145),
    (0x74128563, 0x48237156), (0x51842763, 0x63285147), (0x15482763, 0x53276148),
    (0x51428763, 0x43286157), (0x14528763, 0x43267158), (0x74521863, 0x38267154),
    (0x14572863, 0x35267148), (0x15427863, 0x34276158), (0x14527863, 0x34267158),
    (0x64581273, 0x52867134), (0x56821473, 0x62783154), (0x65281473, 0x52873164),
    (0x56281473, 0x52783164), (0x56218473, 0x42783165), (0x64182573, 0x52837146),
    (0x24816573, 0x62437185), (0x64218573, 0x42837165), (0x61428573, 0x42836157),
    (0x16248573, 0x42735168), (0x54128673, 0x42387156), (0x51248673, 0x42385167),
    (0x65421873, 0x32876154), (0x56241873, 0x32785164), (0x14526873, 0x32467158),
    (0x15246873, 0x32475168), (0x56417283, 0x24786135), (0x56271483, 0x25783164),
    (0x62571483, 0x25863174), (0x72516483, 0x28463175), (0x65217483, 0x24873165),
    (0x74216583, 0x28437165), (0x72416583, 0x28436175), (0x72146583, 0x28435176),
    (0x62417583, 0x24836175), (0x72541683, 0x28365174), (0x54172683, 0x25387146),
    (0x51427683, 0x24386157), (0x52147683, 0x24385176), (0x15247683, 0x24375168),
    (0x51246783, 0x23485167), (0x12546783, 0x23465178)]

def rest : List Row := [
    (0x75386214, 0x58471632), (0x36872514, 0x65731842), (0x76823514, 0x68731452),
    (0x75832614, 0x68371542), (0x53872614, 0x65381742), (0x75283614, 0x58371462),
    (0x35827614, 0x64371852), (0x72538614, 0x48361572), (0x56832714, 0x63781542),
    (0x65382714, 0x53871642), (0x56382714, 0x53781642), (0x56328714, 0x43781652),
    (0x56372814, 0x35781642), (0x63572814, 0x35861742), (0x73526814, 0x38461752),
    (0x65327814, 0x34871652), (0x71836254, 0x68421537), (0x16837254, 0x64721538),
    (0x61387254, 0x54821637), (0x16378254, 0x45721638), (0x31287654, 0x54321867),
    (0x21387654, 0x54321687), (0x32178654, 0x45321876), (0x13278654, 0x45321768),
    (0x73216854, 0x38421765), (0x72136854, 0x38421576), (0x62317854, 0x34821675),
    (0x61327854, 0x34821657), (0x15387264, 0x54271638), (0x51378264, 0x45281637),
    (0x15378264, 0x45271638), (0x13578264, 0x45261738), (0x32187564, 0x54231876),
    (0x12378564, 0x45231678), (0x61583274, 0x52861437), (0x53816274, 0x62481735),
    (0x35186274, 0x52471836), (0x13586274, 0x52461738), (0x16538274, 0x42761538),
    (0x65321874, 0x32871654), (0x56132874, 0x32781546), (0x56213874, 0x32781465),
    (0x65123874, 0x32871456), (0x16573284, 0x25761438), (0x31576284, 0x25461837),
    (0x72316584, 0x28431675), (0x61327584, 0x24831657), (0x56312784, 0x23781645),
    (0x65213784, 0x23871465), (0x63478215, 0x45816732), (0x73826415, 0x68413752),
    (0x36827415, 0x64713852), (0x63287415, 0x54813762), (0x36278415, 0x45713862),
    (0x74823615, 0x68317452), (0x74238615, 0x48317562), (0x64283715, 0x53817462),
    (0x34826715, 0x63417852), (0x64328715, 0x43817652), (0x62438715, 0x43816572),
    (0x26348715, 0x43715682), (0x74326815, 0x38417652), (0x73426815, 0x38416752),
    (0x73246815, 0x38415762), (0x63427815, 0x34816752), (0x76831245, 0x68712534),
    (0x16873245, 0x65712438), (0x13287645, 0x54312768), (0x23178645, 0x45312786),
    (0x73126845, 0x38412756), (0x62137845, 0x34812576), (0x73841265, 0x68215734),
    (0x74381265, 0x58217634), (0x13487265, 0x54216738), (0x14378265, 0x45217638),
    (0x23187465, 0x54213786), (0x13287465, 0x54213768), (0x32178465, 0x45213876),
    (0x21378465, 0x45213687), (0x32841765, 0x63215874), (0x13482765, 0x53216748),
    (0x21843765, 0x63215487), (0x12483765, 0x53216478), (0x63841275, 0x62815734),
    (0x36841275, 0x62715834), (0x63481275, 0x52816734), (0x13846275, 0x62415738),
    (0x23841675, 0x62315784), (0x21483675, 0x52316487), (0x76341285, 0x28715634),
    (0x36471285, 0x25716834), (0x61473285, 0x25816437), (0x34176285, 0x25417836),
    (0x16437285, 0x24716538), (0x71326485, 0x28413657), (0x72136485, 0x28413576),
    (0x63217485, 0x24813765), (0x61237485, 0x24813567), (0x35847216, 0x64175832),
    (0x35287416, 0x54173862), (0x53278416, 0x45183762), (0x35278416, 0x45173862),
    (0x32578416, 0x45163872), (0x72843516, 0x68135472), (0x74283516, 0x58137462),
    (0x32487516, 0x54136872), (0x34278516, 0x45137862), (0x54238716, 0x43187562),
    (0x52348716, 0x43185672), (0x73542816, 0x38165742), (0x54273816, 0x35187462),
    (0x52437816, 0x34186572), (0x53247816, 0x34185762), (0x25347816, 0x34175682),
    (0x75381246, 0x58172634), (0x75813246, 0x68172435), (0x51873246, 0x65182437),
    (0x15837246, 0x64172538), (0x73518246, 0x48162735), (0x32187546, 0x54132876),
    (0x12387546, 0x54132678), (0x13278546, 0x45132768), (0x21378546, 0x45132687),
    (0x74831256, 0x68127534), (0x74318256, 0x48127635), (0x21387456, 0x54123687),
    (0x31278456, 0x45123867), (0x32481756, 0x53126874), (0x31842756, 0x63125847),
    (0x53841276, 0x62185734), (0x35481276, 0x52176834), (0x53418276, 0x42186735),
    (0x34518276, 0x42167835), (0x32481576, 0x52136874), (0x13842576, 0x62135748),
    (0x31482576, 0x52136847), (0x21843576, 0x62135487), (0x35421876, 0x32176854),
    (0x25431876, 0x32176584), (0x14532876, 0x32167548), (0x24513876, 0x32167485),
    (0x34571286, 0x25167834), (0x74513286, 0x28167435), (0x35417286, 0x24176835),
    (0x34517286, 0x24167835), (0x34512786, 0x23167845), (0x15432786, 0x23176548),
    (0x64583217, 0x51867432), (0x63582417, 0x51863742), (0x52836417, 0x61483572),
    (0x25386417, 0x51473682), (0x32586417, 0x51463872), (0x36528417, 0x41763852),
    (0x62843517, 0x61835472), (0x26843517, 0x61735482), (0x62483517, 0x51836472),
    (0x32846517, 0x61435872), (0x52843617, 0x61385472), (0x25483617, 0x51376482),
    (0x52438617, 0x41386572), (0x24538617, 0x41367582), (0x52346817, 0x31485672),
    (0x23546817, 0x31465782), (0x56813247, 0x61782435), (0x65183247, 0x51872436),
    (0x56183247, 0x51782436), (0x56138247, 0x41782536), (0x65321847, 0x31872654),
    (0x56123847, 0x31782456), (0x64381257, 0x51827634), (0x14836257, 0x61427538),
    (0x63418257, 0x41826735), (0x64138257, 0x41827536), (0x36148257, 0x41725836),
    (0x32841657, 0x61325874), (0x23481657, 0x51326784), (0x13842657, 0x61325748),
    (0x21483657, 0x51326487), (0x54318267, 0x41287635), (0x53148267, 0x41285736),
    (0x13482567, 0x51236748), (0x12843567, 0x61235478), (0x25413867, 0x31276485),
    (0x14523867, 0x31267458), (0x65413287, 0x21876435), (0x56143287, 0x21785436),
    (0x34516287, 0x21467835), (0x35146287, 0x21475836), (0x56321487, 0x21783654),
    (0x65312487, 0x21873645), (0x56132487, 0x21783546), (0x65213487, 0x21873465),
    (0x34521687, 0x21367854), (0x14532687, 0x21367548), (0x25413687, 0x21376485),
    (0x15423687, 0x21376458), (0x56437218, 0x14786532), (0x36572418, 0x15763842),
    (0x23576418, 0x15463782), (0x63472518, 0x15836742), (0x76243518, 0x18735462),
    (0x26473518, 0x15736482), (0x24376518, 0x15437682), (0x36427518, 0x14736852),
    (0x74532618, 0x18367542), (0x24573618, 0x15367482), (0x25437618, 0x14376582),
    (0x24537618, 0x14367582), (0x65432718, 0x13876542), (0x56342718, 0x13785642),
    (0x24536718, 0x13467582), (0x25346718, 0x13475682), (0x56173248, 0x15782436),
    (0x61573248, 0x15862437), (0x71536248, 0x18462537), (0x65137248, 0x14872536),
    (0x73216548, 0x18432765), (0x71326548, 0x18432657), (0x63127548, 0x14832756),
    (0x62137548, 0x14832576), (0x56321748, 0x13782654), (0x65231748, 0x13872564),
    (0x65132748, 0x13872546), (0x56213748, 0x13782465), (0x74136258, 0x18427536),
    (0x71436258, 0x18426537), (0x71346258, 0x18425637), (0x61437258, 0x14826537),
    (0x71236458, 0x18423567), (0x63217458, 0x14823765), (0x54371268, 0x15287634),
    (0x71543268, 0x18265437), (0x53417268, 0x14286735), (0x35147268, 0x14275836),
    (0x51347268, 0x14285637), (0x34521768, 0x13267854), (0x35412768, 0x13276845),
    (0x15432768, 0x13276548), (0x24513768, 0x13267485), (0x53146278, 0x12485736),
    (0x31546278, 0x12465837), (0x56231478, 0x12783564), (0x65132478, 0x12873546),
    (0x35421678, 0x12376854), (0x24531678, 0x12367584)]

def candidates := front ++ rest

private theorem b00 : check long candidates 0 0 = true := by decide +kernel
private theorem b01 : check long candidates 0 1 = true := by decide +kernel
private theorem b02 : check long candidates 0 2 = true := by decide +kernel
private theorem b03 : check long candidates 0 3 = true := by decide +kernel
private theorem b04 : check long candidates 0 4 = true := by decide +kernel
private theorem b05 : check long candidates 0 5 = true := by decide +kernel
private theorem b06 : check long candidates 0 6 = true := by decide +kernel
private theorem b07 : check long candidates 0 7 = true := by decide +kernel
private theorem b10 : check long candidates 1 0 = true := by decide +kernel
private theorem b11 : check long candidates 1 1 = true := by decide +kernel
private theorem b12 : check long candidates 1 2 = true := by decide +kernel
private theorem b13 : check long candidates 1 3 = true := by decide +kernel
private theorem b14 : check long candidates 1 4 = true := by decide +kernel
private theorem b15 : check long candidates 1 5 = true := by decide +kernel
private theorem b16 : check long candidates 1 6 = true := by decide +kernel
private theorem b17 : check long candidates 1 7 = true := by decide +kernel
private theorem b20 : check long candidates 2 0 = true := by decide +kernel
private theorem b21 : check long candidates 2 1 = true := by decide +kernel
private theorem b22 : check long candidates 2 2 = true := by decide +kernel
private theorem b23 : check long candidates 2 3 = true := by decide +kernel
private theorem b24 : check long candidates 2 4 = true := by decide +kernel
private theorem b25 : check long candidates 2 5 = true := by decide +kernel
private theorem b26 : check long candidates 2 6 = true := by decide +kernel
private theorem b27 : check long candidates 2 7 = true := by decide +kernel
private theorem b30 : check long candidates 3 0 = true := by decide +kernel
private theorem b31 : check long candidates 3 1 = true := by decide +kernel
private theorem b32 : check long candidates 3 2 = true := by decide +kernel
private theorem b33 : check long candidates 3 3 = true := by decide +kernel
private theorem b34 : check long candidates 3 4 = true := by decide +kernel
private theorem b35 : check long candidates 3 5 = true := by decide +kernel
private theorem b36 : check long candidates 3 6 = true := by decide +kernel
private theorem b37 : check long candidates 3 7 = true := by decide +kernel
private theorem b40 : check long candidates 4 0 = true := by decide +kernel
private theorem b41 : check long candidates 4 1 = true := by decide +kernel
private theorem b42 : check long candidates 4 2 = true := by decide +kernel
private theorem b43 : check long candidates 4 3 = true := by decide +kernel
private theorem b44 : check long candidates 4 4 = true := by decide +kernel
private theorem b45 : check long candidates 4 5 = true := by decide +kernel
private theorem b46 : check long candidates 4 6 = true := by decide +kernel
private theorem b47 : check long candidates 4 7 = true := by decide +kernel
private theorem b50 : check long candidates 5 0 = true := by decide +kernel
private theorem b51 : check long candidates 5 1 = true := by decide +kernel
private theorem b52 : check long candidates 5 2 = true := by decide +kernel
private theorem b53 : check long candidates 5 3 = true := by decide +kernel
private theorem b54 : check long candidates 5 4 = true := by decide +kernel
private theorem b55 : check long candidates 5 5 = true := by decide +kernel
private theorem b56 : check long candidates 5 6 = true := by decide +kernel
private theorem b57 : check long candidates 5 7 = true := by decide +kernel
private theorem b60 : check long candidates 6 0 = true := by decide +kernel
private theorem b61 : check long candidates 6 1 = true := by decide +kernel
private theorem b62 : check long candidates 6 2 = true := by decide +kernel
private theorem b63 : check long candidates 6 3 = true := by decide +kernel
private theorem b64 : check long candidates 6 4 = true := by decide +kernel
private theorem b65 : check long candidates 6 5 = true := by decide +kernel
private theorem b66 : check long candidates 6 6 = true := by decide +kernel
private theorem b67 : check long candidates 6 7 = true := by decide +kernel
private theorem b70 : check long candidates 7 0 = true := by decide +kernel
private theorem b71 : check long candidates 7 1 = true := by decide +kernel
private theorem b72 : check long candidates 7 2 = true := by decide +kernel
private theorem b73 : check long candidates 7 3 = true := by decide +kernel
private theorem b74 : check long candidates 7 4 = true := by decide +kernel
private theorem b75 : check long candidates 7 5 = true := by decide +kernel
private theorem b76 : check long candidates 7 6 = true := by decide +kernel
private theorem b77 : check long candidates 7 7 = true := by decide +kernel

theorem all_rows : Covers long candidates :=
  eight (fun x => ∀ y, check long candidates x y = true)
    (eight (check long candidates 0 · = true) b00 b01 b02 b03 b04 b05 b06 b07)
    (eight (check long candidates 1 · = true) b10 b11 b12 b13 b14 b15 b16 b17)
    (eight (check long candidates 2 · = true) b20 b21 b22 b23 b24 b25 b26 b27)
    (eight (check long candidates 3 · = true) b30 b31 b32 b33 b34 b35 b36 b37)
    (eight (check long candidates 4 · = true) b40 b41 b42 b43 b44 b45 b46 b47)
    (eight (check long candidates 5 · = true) b50 b51 b52 b53 b54 b55 b56 b57)
    (eight (check long candidates 6 · = true) b60 b61 b62 b63 b64 b65 b66 b67)
    (eight (check long candidates 7 · = true) b70 b71 b72 b73 b74 b75 b76 b77)

private theorem t0 : nextFails candidates (0x75846213, 0x68475132) = true := by decide +kernel
private theorem t1 : nextFails candidates (0x54876213, 0x65487132) = true := by decide +kernel
private theorem t2 : nextFails candidates (0x75486213, 0x58476132) = true := by decide +kernel
private theorem t3 : nextFails candidates (0x74586213, 0x58467132) = true := by decide +kernel
private theorem t4 : nextFails candidates (0x65847213, 0x64875132) = true := by decide +kernel
private theorem t5 : nextFails candidates (0x56847213, 0x64785132) = true := by decide +kernel
private theorem t6 : nextFails candidates (0x65487213, 0x54876132) = true := by decide +kernel
private theorem t7 : nextFails candidates (0x56487213, 0x54786132) = true := by decide +kernel
private theorem t8 : nextFails candidates (0x64587213, 0x54867132) = true := by decide +kernel
private theorem t9 : nextFails candidates (0x76548213, 0x48765132) = true := by decide +kernel
private theorem t10 : nextFails candidates (0x65478213, 0x45876132) = true := by decide +kernel
private theorem t11 : nextFails candidates (0x56478213, 0x45786132) = true := by decide +kernel
private theorem t12 : nextFails candidates (0x64578213, 0x45867132) = true := by decide +kernel
private theorem t13 : nextFails candidates (0x75286413, 0x58473162) = true := by decide +kernel
private theorem t14 : nextFails candidates (0x62478513, 0x45836172) = true := by decide +kernel
private theorem t15 : nextFails candidates (0x25847613, 0x64375182) = true := by decide +kernel
private theorem t16 : nextFails candidates (0x64582713, 0x53867142) = true := by decide +kernel
private theorem t17 : nextFails candidates (0x56427813, 0x34786152) = true := by decide +kernel
private theorem t18 : nextFails candidates (0x75186243, 0x58472136) = true := by decide +kernel
private theorem t19 : nextFails candidates (0x72816543, 0x68432175) = true := by decide +kernel
private theorem t20 : nextFails candidates (0x26817543, 0x64732185) = true := by decide +kernel
private theorem t21 : nextFails candidates (0x62187543, 0x54832176) = true := by decide +kernel
private theorem t22 : nextFails candidates (0x26178543, 0x45732186) = true := by decide +kernel
private theorem t23 : nextFails candidates (0x25187643, 0x54372186) = true := by decide +kernel
private theorem t24 : nextFails candidates (0x52178643, 0x45382176) = true := by decide +kernel
private theorem t25 : nextFails candidates (0x25178643, 0x45372186) = true := by decide +kernel
private theorem t26 : nextFails candidates (0x21578643, 0x45362187) = true := by decide +kernel
private theorem t27 : nextFails candidates (0x62581743, 0x53862174) = true := by decide +kernel
private theorem t28 : nextFails candidates (0x51826743, 0x63482157) = true := by decide +kernel
private theorem t29 : nextFails candidates (0x15286743, 0x53472168) = true := by decide +kernel
private theorem t30 : nextFails candidates (0x21586743, 0x53462187) = true := by decide +kernel
private theorem t31 : nextFails candidates (0x26518743, 0x43762185) = true := by decide +kernel
private theorem t32 : nextFails candidates (0x26571843, 0x35762184) = true := by decide +kernel
private theorem t33 : nextFails candidates (0x12576843, 0x35462178) = true := by decide +kernel
private theorem t34 : nextFails candidates (0x61478253, 0x45826137) = true := by decide +kernel
private theorem t35 : nextFails candidates (0x26871453, 0x65723184) = true := by decide +kernel
private theorem t36 : nextFails candidates (0x76812453, 0x68723145) = true := by decide +kernel
private theorem t37 : nextFails candidates (0x71842653, 0x68325147) = true := by decide +kernel
private theorem t38 : nextFails candidates (0x74182653, 0x58327146) = true := by decide +kernel
private theorem t39 : nextFails candidates (0x21487653, 0x54326187) = true := by decide +kernel
private theorem t40 : nextFails candidates (0x24178653, 0x45327186) = true := by decide +kernel
private theorem t41 : nextFails candidates (0x61842753, 0x63825147) = true := by decide +kernel
private theorem t42 : nextFails candidates (0x16842753, 0x63725148) = true := by decide +kernel
private theorem t43 : nextFails candidates (0x61482753, 0x53826147) = true := by decide +kernel
private theorem t44 : nextFails candidates (0x21846753, 0x63425187) = true := by decide +kernel
private theorem t45 : nextFails candidates (0x62471853, 0x35826174) = true := by decide +kernel
private theorem t46 : nextFails candidates (0x76142853, 0x38725146) = true := by decide +kernel
private theorem t47 : nextFails candidates (0x16472853, 0x35726148) = true := by decide +kernel
private theorem t48 : nextFails candidates (0x14276853, 0x35427168) = true := by decide +kernel
private theorem t49 : nextFails candidates (0x26417853, 0x34726185) = true := by decide +kernel
private theorem t50 : nextFails candidates (0x15847263, 0x64275138) = true := by decide +kernel
private theorem t51 : nextFails candidates (0x75821463, 0x68273154) = true := by decide +kernel
private theorem t52 : nextFails candidates (0x52871463, 0x65283174) = true := by decide +kernel
private theorem t53 : nextFails candidates (0x75182463, 0x58273146) = true := by decide +kernel
private theorem t54 : nextFails candidates (0x25817463, 0x64273185) = true := by decide +kernel
private theorem t55 : nextFails candidates (0x71528463, 0x48263157) = true := by decide +kernel
private theorem t56 : nextFails candidates (0x74812563, 0x68237145) = true := by decide +kernel
private theorem t57 : nextFails candidates (0x74128563, 0x48237156) = true := by decide +kernel
private theorem t58 : nextFails candidates (0x51842763, 0x63285147) = true := by decide +kernel
private theorem t59 : nextFails candidates (0x15482763, 0x53276148) = true := by decide +kernel
private theorem t60 : nextFails candidates (0x51428763, 0x43286157) = true := by decide +kernel
private theorem t61 : nextFails candidates (0x14528763, 0x43267158) = true := by decide +kernel
private theorem t62 : nextFails candidates (0x74521863, 0x38267154) = true := by decide +kernel
private theorem t63 : nextFails candidates (0x14572863, 0x35267148) = true := by decide +kernel
private theorem t64 : nextFails candidates (0x15427863, 0x34276158) = true := by decide +kernel
private theorem t65 : nextFails candidates (0x14527863, 0x34267158) = true := by decide +kernel
private theorem t66 : nextFails candidates (0x64581273, 0x52867134) = true := by decide +kernel
private theorem t67 : nextFails candidates (0x56821473, 0x62783154) = true := by decide +kernel
private theorem t68 : nextFails candidates (0x65281473, 0x52873164) = true := by decide +kernel
private theorem t69 : nextFails candidates (0x56281473, 0x52783164) = true := by decide +kernel
private theorem t70 : nextFails candidates (0x56218473, 0x42783165) = true := by decide +kernel
private theorem t71 : nextFails candidates (0x64182573, 0x52837146) = true := by decide +kernel
private theorem t72 : nextFails candidates (0x24816573, 0x62437185) = true := by decide +kernel
private theorem t73 : nextFails candidates (0x64218573, 0x42837165) = true := by decide +kernel
private theorem t74 : nextFails candidates (0x61428573, 0x42836157) = true := by decide +kernel
private theorem t75 : nextFails candidates (0x16248573, 0x42735168) = true := by decide +kernel
private theorem t76 : nextFails candidates (0x54128673, 0x42387156) = true := by decide +kernel
private theorem t77 : nextFails candidates (0x51248673, 0x42385167) = true := by decide +kernel
private theorem t78 : nextFails candidates (0x65421873, 0x32876154) = true := by decide +kernel
private theorem t79 : nextFails candidates (0x56241873, 0x32785164) = true := by decide +kernel
private theorem t80 : nextFails candidates (0x14526873, 0x32467158) = true := by decide +kernel
private theorem t81 : nextFails candidates (0x15246873, 0x32475168) = true := by decide +kernel
private theorem t82 : nextFails candidates (0x56417283, 0x24786135) = true := by decide +kernel
private theorem t83 : nextFails candidates (0x56271483, 0x25783164) = true := by decide +kernel
private theorem t84 : nextFails candidates (0x62571483, 0x25863174) = true := by decide +kernel
private theorem t85 : nextFails candidates (0x72516483, 0x28463175) = true := by decide +kernel
private theorem t86 : nextFails candidates (0x65217483, 0x24873165) = true := by decide +kernel
private theorem t87 : nextFails candidates (0x74216583, 0x28437165) = true := by decide +kernel
private theorem t88 : nextFails candidates (0x72416583, 0x28436175) = true := by decide +kernel
private theorem t89 : nextFails candidates (0x72146583, 0x28435176) = true := by decide +kernel
private theorem t90 : nextFails candidates (0x62417583, 0x24836175) = true := by decide +kernel
private theorem t91 : nextFails candidates (0x72541683, 0x28365174) = true := by decide +kernel
private theorem t92 : nextFails candidates (0x54172683, 0x25387146) = true := by decide +kernel
private theorem t93 : nextFails candidates (0x51427683, 0x24386157) = true := by decide +kernel
private theorem t94 : nextFails candidates (0x52147683, 0x24385176) = true := by decide +kernel
private theorem t95 : nextFails candidates (0x15247683, 0x24375168) = true := by decide +kernel
private theorem t96 : nextFails candidates (0x51246783, 0x23485167) = true := by decide +kernel
private theorem t97 : nextFails candidates (0x12546783, 0x23465178) = true := by decide +kernel

theorem no_extension : dead 6 2 candidates = true := by
  apply sealed front rest
  · change front.all (nextFails candidates) = true
    simp only [front,List.all_cons,List.all_nil,Bool.and_self,
    t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11,
    t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23,
    t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35,
    t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47,
    t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59,
    t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71,
    t72, t73, t74, t75, t76, t77, t78, t79, t80, t81, t82, t83,
    t84, t85, t86, t87, t88, t89, t90, t91, t92, t93, t94, t95,
    t96, t97]
  · decide +kernel

#print axioms all_rows
#print axioms no_extension
end Bounds811.Latin.Long
