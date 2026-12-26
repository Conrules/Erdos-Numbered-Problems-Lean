import ErdosGraph3.SchutteRead
import ErdosGraph3.SchutteDepth8

/-!
# Simultaneous sampling at depth 9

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

private theorem x2Left : Endpoint 0.49344917277 (0.44948230968) (((256218337:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 256218337 100000000 2 1 44543458723 19837184557 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x2Right : Endpoint 0.49344917277 (0.44948230968) (((257283840:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 257283840 100000000 2 1 44128463587 20101934048 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Left : Endpoint 0.19413947221 (1.54053863094) (((566426140:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566426140 100000000 3 1 34526503524 49890016791 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x3Right : Endpoint 0.19413947221 (1.54053863094) (((566994780:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 566994780 100000000 3 1 34426163035 49911516312 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Left : Endpoint 0.08816673804 (2.38411826018) (((1184807400:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1184807400 100000000 4 1 30042339953 60496941056 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x4Right : Endpoint 0.08816673804 (2.38411826018) (((1185091460:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 1185091460 100000000 4 1 30018367622 60499150590 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Left : Endpoint 0.04218909464 (3.1444248018) (((2420566000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2420566000 100000000 5 1 27914941270 65095690490 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x5Right : Endpoint 0.04218909464 (3.1444248018) (((2420710030:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 2420710030 100000000 5 1 27908991186 65095946888 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x6Left : Endpoint 0.02065512657 (3.86944638996) (((4891599000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 4891599000 100000000 6 1 26877874648 67249211285 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x6Right : Endpoint 0.02065512657 (3.86944638996) (((4891677880:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 4891677880 100000000 6 1 26876262100 67249244938 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x7Left : Endpoint 0.01022130521 (4.57816598381) (((9833428000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 9833428000 100000000 7 1 26365756919 68292572541 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x7Right : Endpoint 0.01022130521 (4.57816598381) (((9833482690:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 9833482690 100000000 7 1 26365200756 68292578255 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x8Left : Endpoint 0.00508738404 (5.27844660556) (((19717006000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 19717006000 100000000 8 1 26111083941 68806251159 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x8Right : Endpoint 0.00508738404 (5.27844660556) (((19717026240:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 19717026240 100000000 8 1 26110981289 68806251682 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x9Left : Endpoint 0.00253749267 (5.97530960199) (((39434012000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 39434012000 100000000 9 1 26111083941 69060807781 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem x9Right : Endpoint 0.00253749267 (5.97530960199) (((39484074000:ℕ):ℝ) / ((100000000:ℕ):ℝ)) := by
  exact endpoint_cert 39484074000 100000000 9 1 25984213133 69061130123 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num)

private def cap3 := Price.ofCert 32288171674 100000000000 113046922489 38990930457
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap4 := Price.ofCert 16178698776 100000000000 182147469936 17648301960
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap5 := Price.ofCert 8093112424 100000000000 251415680407 8439421303
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap6 := Price.ofCert 4046997212 100000000000 320719500901 4131166870
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap7 := Price.ofCert 2023552201 100000000000 390031570362 2044306480
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap8 := Price.ofCert 1011782864 100000000000 459345619942 1016936178
  (by decide) (by decide +kernel) (by decide +kernel)

private def cap9 := Price.ofCert 505892439 100000000000 528660138944 507176408
  (by decide) (by decide +kernel) (by decide +kernel)

private def lastRate := Price.ofCert 63802584076 100000000000 44937649371 101618245303
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark32 := Price.ofCert 18886423046 100000000000 166672687943 20931982886
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest32 := Price.ofCert 16626497113 100000000000 179417255161 18183963831
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut32 := Price.ofCert 30976183703 100000000000 117195154443 37071857724
  (by decide) (by decide +kernel) (by decide +kernel)

private def free32 := Price.ofCert 33584251314 100000000000 109111293981 40923597864
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark42 := Price.ofCert 8617041731 100000000000 245142834689 9011117713
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest42 := Price.ofCert 8277198469 100000000000 249166562401 8639918409
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut42 := Price.ofCert 15734348519 100000000000 184932405965 17119585977
  (by decide) (by decide +kernel) (by decide +kernel)

private def free42 := Price.ofCert 16617664156 100000000000 179470395062 18173369950
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark43 := Price.ofCert 8602334018 100000000000 245313662212 8995024417
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest43 := Price.ofCert 8290668844 100000000000 249003953929 8654605449
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut43 := Price.ofCert 15733619897 100000000000 184937036845 17118721308
  (by decide) (by decide +kernel) (by decide +kernel)

private def free43 := Price.ofCert 16616920811 100000000000 179474868384 18172478464
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark52 := Price.ofCert 4159558937 100000000000 317976114211 4248544957
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest52 := Price.ofCert 4104032790 100000000000 319320008840 4190625703
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut52 := Price.ofCert 7969640298 100000000000 252953082621 8305166663
  (by decide) (by decide +kernel) (by decide +kernel)

private def free52 := Price.ofCert 8215521635 100000000000 249914493866 8572698366
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark53 := Price.ofCert 4159558937 100000000000 317976114211 4248544957
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest53 := Price.ofCert 4104032790 100000000000 319320008840 4190625703
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut53 := Price.ofCert 7969640298 100000000000 252953082621 8305166663
  (by decide) (by decide +kernel) (by decide +kernel)

private def free53 := Price.ofCert 8215521635 100000000000 249914493866 8572698366
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark54 := Price.ofCert 4158210372 100000000000 318008540333 4247137873
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest54 := Price.ofCert 4105325719 100000000000 319288509935 4191973974
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut54 := Price.ofCert 7969601217 100000000000 252953572996 8305124198
  (by decide) (by decide +kernel) (by decide +kernel)

private def free54 := Price.ofCert 8215482138 100000000000 249914974628 8572655334
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark62 := Price.ofCert 2049472224 100000000000 388758787771 2070765341
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest62 := Price.ofCert 2039259210 100000000000 389258357645 2060339178
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut62 := Price.ofCert 4014443261 100000000000 321527151298 4097245649
  (by decide) (by decide +kernel) (by decide +kernel)

private def free62 := Price.ofCert 4079389622 100000000000 319922281123 4164931190
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark63 := Price.ofCert 2049472224 100000000000 388758787771 2070765341
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest63 := Price.ofCert 2039259210 100000000000 389258357645 2060339178
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut63 := Price.ofCert 4014443261 100000000000 321527151298 4097245649
  (by decide) (by decide +kernel) (by decide +kernel)

private def free63 := Price.ofCert 4079389622 100000000000 319922281123 4164931190
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark64 := Price.ofCert 2049472224 100000000000 388758787771 2070765341
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest64 := Price.ofCert 2039259210 100000000000 389258357645 2060339178
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut64 := Price.ofCert 4014443261 100000000000 321527151298 4097245649
  (by decide) (by decide +kernel) (by decide +kernel)

private def free64 := Price.ofCert 4079389622 100000000000 319922281123 4164931190
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark65 := Price.ofCert 2049347420 100000000000 388764877524 2070637926
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest65 := Price.ofCert 2039381464 100000000000 389252362804 2060463977
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut65 := Price.ofCert 4014441304 100000000000 321527200047 4097243610
  (by decide) (by decide +kernel) (by decide +kernel)

private def free65 := Price.ofCert 4079387655 100000000000 319922329341 4164929139
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark72 := Price.ofCert 1017953650 100000000000 458737579936 1023170231
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest72 := Price.ofCert 1015930265 100000000000 458936547601 1021126058
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut72 := Price.ofCert 2015117182 100000000000 390449283746 2035697619
  (by decide) (by decide +kernel) (by decide +kernel)

private def free72 := Price.ofCert 2031964036 100000000000 389616735526 2052892417
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark73 := Price.ofCert 1017953650 100000000000 458737579936 1023170231
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest73 := Price.ofCert 1015930265 100000000000 458936547601 1021126058
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut73 := Price.ofCert 2015117182 100000000000 390449283746 2035697619
  (by decide) (by decide +kernel) (by decide +kernel)

private def free73 := Price.ofCert 2031964036 100000000000 389616735526 2052892417
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark74 := Price.ofCert 1017953650 100000000000 458737579936 1023170231
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest74 := Price.ofCert 1015930265 100000000000 458936547601 1021126058
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut74 := Price.ofCert 2015117182 100000000000 390449283746 2035697619
  (by decide) (by decide +kernel) (by decide +kernel)

private def free74 := Price.ofCert 2031964036 100000000000 389616735526 2052892417
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark75 := Price.ofCert 1017953650 100000000000 458737579936 1023170231
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest75 := Price.ofCert 1015930265 100000000000 458936547601 1021126058
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut75 := Price.ofCert 2015117182 100000000000 390449283746 2035697619
  (by decide) (by decide +kernel) (by decide +kernel)

private def free75 := Price.ofCert 2031964036 100000000000 389616735526 2052892417
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark76 := Price.ofCert 1017940549 100000000000 458738866938 1023156996
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest76 := Price.ofCert 1015943233 100000000000 458935271144 1021139159
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut76 := Price.ofCert 2015117074 100000000000 390449289105 2035697509
  (by decide) (by decide +kernel) (by decide +kernel)

private def free76 := Price.ofCert 2031963928 100000000000 389616740841 2052892307
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark82 := Price.ofCert 507386749 100000000000 528365193365 508678328
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest82 := Price.ofCert 506966637 100000000000 528448026829 508256074
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut82 := Price.ofCert 1009616290 100000000000 459559983823 1014747483
  (by decide) (by decide +kernel) (by decide +kernel)

private def free82 := Price.ofCert 1013945653 100000000000 459132087892 1019121097
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark83 := Price.ofCert 507386749 100000000000 528365193365 508678328
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest83 := Price.ofCert 506966637 100000000000 528448026829 508256074
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut83 := Price.ofCert 1009616290 100000000000 459559983823 1014747483
  (by decide) (by decide +kernel) (by decide +kernel)

private def free83 := Price.ofCert 1013945653 100000000000 459132087892 1019121097
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark84 := Price.ofCert 507386749 100000000000 528365193365 508678328
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest84 := Price.ofCert 506966637 100000000000 528448026829 508256074
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut84 := Price.ofCert 1009616290 100000000000 459559983823 1014747483
  (by decide) (by decide +kernel) (by decide +kernel)

private def free84 := Price.ofCert 1013945653 100000000000 459132087892 1019121097
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark85 := Price.ofCert 507386749 100000000000 528365193365 508678328
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest85 := Price.ofCert 506966637 100000000000 528448026829 508256074
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut85 := Price.ofCert 1009616290 100000000000 459559983823 1014747483
  (by decide) (by decide +kernel) (by decide +kernel)

private def free85 := Price.ofCert 1013945653 100000000000 459132087892 1019121097
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark86 := Price.ofCert 507386749 100000000000 528365193365 508678328
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest86 := Price.ofCert 506966637 100000000000 528448026829 508256074
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut86 := Price.ofCert 1009616290 100000000000 459559983823 1014747483
  (by decide) (by decide +kernel) (by decide +kernel)

private def free86 := Price.ofCert 1013945653 100000000000 459132087892 1019121097
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark87 := Price.ofCert 507384710 100000000000 528365595229 508676278
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest87 := Price.ofCert 506968666 100000000000 528447626607 508258114
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut87 := Price.ofCert 1009616282 100000000000 459559984615 1014747475
  (by decide) (by decide +kernel) (by decide +kernel)

private def free87 := Price.ofCert 1013945645 100000000000 459132088681 1019121089
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark92 := Price.ofCert 253311730 100000000000 597830460032 253633109
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest92 := Price.ofCert 253221576 100000000000 597866056508 253542726
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut92 := Price.ofCert 505338139 100000000000 528769767760 506619292
  (by decide) (by decide +kernel) (by decide +kernel)

private def free92 := Price.ofCert 506445575 100000000000 528550860018 507732359
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark93 := Price.ofCert 253311730 100000000000 597830460032 253633109
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest93 := Price.ofCert 253221576 100000000000 597866056508 253542726
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut93 := Price.ofCert 505338139 100000000000 528769767760 506619292
  (by decide) (by decide +kernel) (by decide +kernel)

private def free93 := Price.ofCert 506445575 100000000000 528550860018 507732359
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark94 := Price.ofCert 253311730 100000000000 597830460032 253633109
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest94 := Price.ofCert 253221576 100000000000 597866056508 253542726
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut94 := Price.ofCert 505338139 100000000000 528769767760 506619292
  (by decide) (by decide +kernel) (by decide +kernel)

private def free94 := Price.ofCert 506445575 100000000000 528550860018 507732359
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark95 := Price.ofCert 253311730 100000000000 597830460032 253633109
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest95 := Price.ofCert 253221576 100000000000 597866056508 253542726
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut95 := Price.ofCert 505338139 100000000000 528769767760 506619292
  (by decide) (by decide +kernel) (by decide +kernel)

private def free95 := Price.ofCert 506445575 100000000000 528550860018 507732359
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark96 := Price.ofCert 253311730 100000000000 597830460032 253633109
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest96 := Price.ofCert 253221576 100000000000 597866056508 253542726
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut96 := Price.ofCert 505338139 100000000000 528769767760 506619292
  (by decide) (by decide +kernel) (by decide +kernel)

private def free96 := Price.ofCert 506445575 100000000000 528550860018 507732359
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark97 := Price.ofCert 253311730 100000000000 597830460032 253633109
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest97 := Price.ofCert 253221576 100000000000 597866056508 253542726
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut97 := Price.ofCert 505338139 100000000000 528769767760 506619292
  (by decide) (by decide +kernel) (by decide +kernel)

private def free97 := Price.ofCert 506445575 100000000000 528550860018 507732359
  (by decide) (by decide +kernel) (by decide +kernel)

private def mark98 := Price.ofCert 253311091 100000000000 597830712291 253632468
  (by decide) (by decide +kernel) (by decide +kernel)

private def rest98 := Price.ofCert 253222214 100000000000 597865804555 253543365
  (by decide) (by decide +kernel) (by decide +kernel)

private def cut98 := Price.ofCert 505338137 100000000000 528769768156 506619290
  (by decide) (by decide +kernel) (by decide +kernel)

private def free98 := Price.ofCert 506445574 100000000000 528550860215 507732358
  (by decide) (by decide +kernel) (by decide +kernel)

theorem depth9 {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ}
    (T : Good G n) (hn : 1000000000000 ≤ n) (cap : Fintype.card V ≤ n*2^n) :
    FloorAt G n 9 394.84074 := by
  classical
  intro r9 s9
  by_contra! hi9
  let F := selector T (by omega)
  let c9 := single V 0 cap9.rate
  let c8 := single V 1 cap8.rate
  let c7 := single V 2 cap7.rate
  let c6 := single V 3 cap6.rate
  let c5 := single V 4 cap5.rate
  let c4 := single V 5 cap4.rate
  let c3 := single V 6 cap3.rate
  let rates2 := [(mark32.rate,rest32.rate), (mark42.rate,rest42.rate), (mark52.rate,rest52.rate),
      (mark62.rate,rest62.rate), (mark72.rate,rest72.rate), (mark82.rate,rest82.rate),
      (mark92.rate,rest92.rate)]
  let c21 := bottom G rates2 lastRate.rate
  let rates3 := [(mark43.rate,rest43.rate), (mark53.rate,rest53.rate), (mark63.rate,rest63.rate),
      (mark73.rate,rest73.rate), (mark83.rate,rest83.rate), (mark93.rate,rest93.rate)]
  let c32 := F.paired rates3 0 cut32.rate free32.rate
  let rates4 := [(mark54.rate,rest54.rate), (mark64.rate,rest64.rate), (mark74.rate,rest74.rate),
      (mark84.rate,rest84.rate), (mark94.rate,rest94.rate)]
  let c42 := F.paired rates4 1 cut42.rate free42.rate
  let c43 := F.paired rates4 0 cut43.rate free43.rate
  let rates5 := [(mark65.rate,rest65.rate), (mark75.rate,rest75.rate), (mark85.rate,rest85.rate),
      (mark95.rate,rest95.rate)]
  let c52 := F.paired rates5 2 cut52.rate free52.rate
  let c53 := F.paired rates5 1 cut53.rate free53.rate
  let c54 := F.paired rates5 0 cut54.rate free54.rate
  let rates6 := [(mark76.rate,rest76.rate), (mark86.rate,rest86.rate), (mark96.rate,rest96.rate)]
  let c62 := F.paired rates6 3 cut62.rate free62.rate
  let c63 := F.paired rates6 2 cut63.rate free63.rate
  let c64 := F.paired rates6 1 cut64.rate free64.rate
  let c65 := F.paired rates6 0 cut65.rate free65.rate
  let rates7 := [(mark87.rate,rest87.rate), (mark97.rate,rest97.rate)]
  let c72 := F.paired rates7 4 cut72.rate free72.rate
  let c73 := F.paired rates7 3 cut73.rate free73.rate
  let c74 := F.paired rates7 2 cut74.rate free74.rate
  let c75 := F.paired rates7 1 cut75.rate free75.rate
  let c76 := F.paired rates7 0 cut76.rate free76.rate
  let rates8 := [(mark98.rate,rest98.rate)]
  let c82 := F.paired rates8 5 cut82.rate free82.rate
  let c83 := F.paired rates8 4 cut83.rate free83.rate
  let c84 := F.paired rates8 3 cut84.rate free84.rate
  let c85 := F.paired rates8 2 cut85.rate free85.rate
  let c86 := F.paired rates8 1 cut86.rate free86.rate
  let c87 := F.paired rates8 0 cut87.rate free87.rate
  let c92 := F.paired [] 6 cut92.rate free92.rate
  let c93 := F.paired [] 5 cut93.rate free93.rate
  let c94 := F.paired [] 4 cut94.rate free94.rate
  let c95 := F.paired [] 3 cut95.rate free95.rate
  let c96 := F.paired [] 2 cut96.rate free96.rate
  let c97 := F.paired [] 1 cut97.rate free97.rate
  let c98 := F.paired [] 0 cut98.rate free98.rate
  obtain ⟨us,path,all⟩ := F.path_constraints (k := 8) T hn cap s9
    [c9, c8, c7, c6, c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, c62, c63, c64, c65, c72, c73, c74,
      c75, c76, c82, c83, c84, c85, c86, c87, c92, c93, c94, c95, c96, c97, c98]
    (by simp [c9, c8, c7, c6, c5, c4, c3, c21, c32, c42, c43, c52, c53, c54, c62, c63, c64, c65, c72,
      c73, c74, c75, c76, c82, c83, c84, c85, c86, c87, c92, c93, c94, c95, c96, c97, c98, single,
      bottom, Selector.paired, rates2, rates3, rates4, rates5, rates6, rates7, rates8]) (by simp)
  obtain ⟨u9,us,rfl,m9,path⟩ := F.uncons path
  let r8 := F.next r9 u9
  have s8 : Pool G n 8 r8 := F.step s9 u9
  obtain ⟨u8,us,rfl,m8,path⟩ := F.uncons path
  let r7 := F.next r8 u8
  have s7 : Pool G n 7 r7 := F.step s8 u8
  obtain ⟨u7,us,rfl,m7,path⟩ := F.uncons path
  let r6 := F.next r7 u7
  have s6 : Pool G n 6 r6 := F.step s7 u7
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
  have lo9 := (depth8 T hn cap).double T s9
  have lo8 := depth8 T hn cap s8
  have lo7 := depth7 T hn cap s7
  have lo6 := depth6 T hn cap s6
  have lo5 := depth5 T hn cap s5
  have lo4 := depth4 T hn cap s4
  have lo3 := depth3 T hn cap s3
  have lo2 := depth2 T hn cap s2
  have lo1 := floor_one T s1
  have L9 := points (R := r9) x9Left x9Right (by norm_num) hn
    (by norm_num; linarith only [lo9]) (by norm_num; linarith only [hi9])
  have h9 := all c9 (by simp)
    (Charge.pad (i := 0) (F.plain cap9 m9))
  norm_num at h9
  have hi8 : (r8.card:ℝ) ≤ 197.1702624*n := by
    linarith only [L9,hi9,h9,pn]
  have L8 := points (R := r8) x8Left x8Right (by norm_num) hn
    (by norm_num; linarith only [lo8]) (by norm_num; linarith only [hi8])
  have h8 := all c8 (by simp)
    (Charge.pad (i := 1) (F.plain cap8 m8))
  norm_num at h8
  have hi7 : (r7.card:ℝ) ≤ 98.3348269*n := by
    linarith only [L8,hi8,h8,pn]
  have L7 := points (R := r7) x7Left x7Right (by norm_num) hn
    (by norm_num; linarith only [lo7]) (by norm_num; linarith only [hi7])
  have h7 := all c7 (by simp)
    (Charge.pad (i := 2) (F.plain cap7 m7))
  norm_num at h7
  have hi6 : (r6.card:ℝ) ≤ 48.9167788*n := by
    linarith only [L7,hi7,h7,pn]
  have L6 := points (R := r6) x6Left x6Right (by norm_num) hn
    (by norm_num; linarith only [lo6]) (by norm_num; linarith only [hi6])
  have h6 := all c6 (by simp)
    (Charge.pad (i := 3) (F.plain cap6 m6))
  norm_num at h6
  have hi5 : (r5.card:ℝ) ≤ 24.2071003*n := by
    linarith only [L6,hi6,h6,pn]
  have L5 := points (R := r5) x5Left x5Right (by norm_num) hn
    (by norm_num; linarith only [lo5]) (by norm_num; linarith only [hi5])
  have h5 := all c5 (by simp)
    (Charge.pad (i := 4) (F.plain cap5 m5))
  norm_num at h5
  have hi4 : (r4.card:ℝ) ≤ 11.8509146*n := by
    linarith only [L5,hi5,h5,pn]
  have L4 := points (R := r4) x4Left x4Right (by norm_num) hn
    (by norm_num; linarith only [lo4]) (by norm_num; linarith only [hi4])
  have h4 := all c4 (by simp)
    (Charge.pad (i := 5) (F.plain cap4 m4))
  norm_num at h4
  have hi3 : (r3.card:ℝ) ≤ 5.6699478*n := by
    linarith only [L4,hi4,h4,pn]
  have L3 := points (R := r3) x3Left x3Right (by norm_num) hn
    (by norm_num; linarith only [lo3]) (by norm_num; linarith only [hi3])
  have h3 := all c3 (by simp)
    (Charge.pad (i := 6) (F.plain cap3 m3))
  norm_num at h3
  have hi2 : (r2.card:ℝ) ≤ 2.5728384*n := by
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
  have z72 := depth6 T hn cap (F.step s7 u2)
  have b72 := F.box m7 u2
  have z73 := depth6 T hn cap (F.step s7 u3)
  have b73 := F.box m7 u3
  have z74 := depth6 T hn cap (F.step s7 u4)
  have b74 := F.box m7 u4
  have z75 := depth6 T hn cap (F.step s7 u5)
  have b75 := F.box m7 u5
  have z76 := depth6 T hn cap (F.step s7 u6)
  have b76 := F.box m7 u6
  have z82 := depth7 T hn cap (F.step s8 u2)
  have b82 := F.box m8 u2
  have z83 := depth7 T hn cap (F.step s8 u3)
  have b83 := F.box m8 u3
  have z84 := depth7 T hn cap (F.step s8 u4)
  have b84 := F.box m8 u4
  have z85 := depth7 T hn cap (F.step s8 u5)
  have b85 := F.box m8 u5
  have z86 := depth7 T hn cap (F.step s8 u6)
  have b86 := F.box m8 u6
  have z87 := depth7 T hn cap (F.step s8 u7)
  have b87 := F.box m8 u7
  have z92 := depth8 T hn cap (F.step s9 u2)
  have b92 := F.box m9 u2
  have z93 := depth8 T hn cap (F.step s9 u3)
  have b93 := F.box m9 u3
  have z94 := depth8 T hn cap (F.step s9 u4)
  have b94 := F.box m9 u4
  have z95 := depth8 T hn cap (F.step s9 u5)
  have b95 := F.box m9 u5
  have z96 := depth8 T hn cap (F.step s9 u6)
  have b96 := F.box m9 u6
  have z97 := depth8 T hn cap (F.step s9 u7)
  have b97 := F.box m9 u7
  have z98 := depth8 T hn cap (F.step s9 u8)
  have b98 := F.box m9 u8
  have h21 := all c21 (by simp)
    ((((((((F.observe mark92 rest92 u2 m9).first.mul
      (F.observe mark82 rest82 u2 m8)).mul
      (F.observe mark72 rest72 u2 m7)).mul
      (F.observe mark62 rest62 u2 m6)).mul
      (F.observe mark52 rest52 u2 m5)).mul
      (F.observe mark42 rest42 u2 m4)).mul
      (F.observe mark32 rest32 u2 m3)).mul
      (F.plain lastRate m2))
  have h32 := all c32 (by simp)
    (((((((F.observe mark93 rest93 u3 m9).first.mul
      (F.observe mark83 rest83 u3 m8)).mul
      (F.observe mark73 rest73 u3 m7)).mul
      (F.observe mark63 rest63 u3 m6)).mul
      (F.observe mark53 rest53 u3 m5)).mul
      (F.observe mark43 rest43 u3 m4)).mul
      (F.exclude cut32 free32 u2 m3))
  have h42 := all c42 (by simp)
    ((((((F.observe mark94 rest94 u4 m9).first.mul
      (F.observe mark84 rest84 u4 m8)).mul
      (F.observe mark74 rest74 u4 m7)).mul
      (F.observe mark64 rest64 u4 m6)).mul
      (F.observe mark54 rest54 u4 m5)).mul
      (F.exclude cut42 free42 u2 m4))
  have h43 := all c43 (by simp)
    ((((((F.observe mark94 rest94 u4 m9).first.mul
      (F.observe mark84 rest84 u4 m8)).mul
      (F.observe mark74 rest74 u4 m7)).mul
      (F.observe mark64 rest64 u4 m6)).mul
      (F.observe mark54 rest54 u4 m5)).mul
      (F.exclude cut43 free43 u3 m4))
  have h52 := all c52 (by simp)
    (((((F.observe mark95 rest95 u5 m9).first.mul
      (F.observe mark85 rest85 u5 m8)).mul
      (F.observe mark75 rest75 u5 m7)).mul
      (F.observe mark65 rest65 u5 m6)).mul
      (F.exclude cut52 free52 u2 m5))
  have h53 := all c53 (by simp)
    (((((F.observe mark95 rest95 u5 m9).first.mul
      (F.observe mark85 rest85 u5 m8)).mul
      (F.observe mark75 rest75 u5 m7)).mul
      (F.observe mark65 rest65 u5 m6)).mul
      (F.exclude cut53 free53 u3 m5))
  have h54 := all c54 (by simp)
    (((((F.observe mark95 rest95 u5 m9).first.mul
      (F.observe mark85 rest85 u5 m8)).mul
      (F.observe mark75 rest75 u5 m7)).mul
      (F.observe mark65 rest65 u5 m6)).mul
      (F.exclude cut54 free54 u4 m5))
  have h62 := all c62 (by simp)
    ((((F.observe mark96 rest96 u6 m9).first.mul
      (F.observe mark86 rest86 u6 m8)).mul
      (F.observe mark76 rest76 u6 m7)).mul
      (F.exclude cut62 free62 u2 m6))
  have h63 := all c63 (by simp)
    ((((F.observe mark96 rest96 u6 m9).first.mul
      (F.observe mark86 rest86 u6 m8)).mul
      (F.observe mark76 rest76 u6 m7)).mul
      (F.exclude cut63 free63 u3 m6))
  have h64 := all c64 (by simp)
    ((((F.observe mark96 rest96 u6 m9).first.mul
      (F.observe mark86 rest86 u6 m8)).mul
      (F.observe mark76 rest76 u6 m7)).mul
      (F.exclude cut64 free64 u4 m6))
  have h65 := all c65 (by simp)
    ((((F.observe mark96 rest96 u6 m9).first.mul
      (F.observe mark86 rest86 u6 m8)).mul
      (F.observe mark76 rest76 u6 m7)).mul
      (F.exclude cut65 free65 u5 m6))
  have h72 := all c72 (by simp)
    (((F.observe mark97 rest97 u7 m9).first.mul
      (F.observe mark87 rest87 u7 m8)).mul
      (F.exclude cut72 free72 u2 m7))
  have h73 := all c73 (by simp)
    (((F.observe mark97 rest97 u7 m9).first.mul
      (F.observe mark87 rest87 u7 m8)).mul
      (F.exclude cut73 free73 u3 m7))
  have h74 := all c74 (by simp)
    (((F.observe mark97 rest97 u7 m9).first.mul
      (F.observe mark87 rest87 u7 m8)).mul
      (F.exclude cut74 free74 u4 m7))
  have h75 := all c75 (by simp)
    (((F.observe mark97 rest97 u7 m9).first.mul
      (F.observe mark87 rest87 u7 m8)).mul
      (F.exclude cut75 free75 u5 m7))
  have h76 := all c76 (by simp)
    (((F.observe mark97 rest97 u7 m9).first.mul
      (F.observe mark87 rest87 u7 m8)).mul
      (F.exclude cut76 free76 u6 m7))
  have h82 := all c82 (by simp)
    ((F.observe mark98 rest98 u8 m9).first.mul
      (F.exclude cut82 free82 u2 m8))
  have h83 := all c83 (by simp)
    ((F.observe mark98 rest98 u8 m9).first.mul
      (F.exclude cut83 free83 u3 m8))
  have h84 := all c84 (by simp)
    ((F.observe mark98 rest98 u8 m9).first.mul
      (F.exclude cut84 free84 u4 m8))
  have h85 := all c85 (by simp)
    ((F.observe mark98 rest98 u8 m9).first.mul
      (F.exclude cut85 free85 u5 m8))
  have h86 := all c86 (by simp)
    ((F.observe mark98 rest98 u8 m9).first.mul
      (F.exclude cut86 free86 u6 m8))
  have h87 := all c87 (by simp)
    ((F.observe mark98 rest98 u8 m9).first.mul
      (F.exclude cut87 free87 u7 m8))
  have h92 := all c92 (by simp)
    (F.exclude cut92 free92 u2 m9).first
  have h93 := all c93 (by simp)
    (F.exclude cut93 free93 u3 m9).first
  have h94 := all c94 (by simp)
    (F.exclude cut94 free94 u4 m9).first
  have h95 := all c95 (by simp)
    (F.exclude cut95 free95 u5 m9).first
  have h96 := all c96 (by simp)
    (F.exclude cut96 free96 u6 m9).first
  have h97 := all c97 (by simp)
    (F.exclude cut97 free97 u7 m9).first
  have h98 := all c98 (by simp)
    (F.exclude cut98 free98 u8 m9).first
  norm_num [fee] at h21 h32 h42 h43 h52 h53 h54 h62 h63 h64 h65 h72 h73 h74 h75 h76 h82 h83 h84 h85 h86 h87 h92 h93 h94 h95 h96 h97 h98
  linarith only [pn, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, L2, L3, L4, L5, L6, L7, L8, L9, h21, h32,
      h42, h43, h52, h53, h54, h62, h63, h64, h65, h72, h73, h74, h75, h76, h82, h83, h84, h85, h86, h87,
      h92, h93, h94, h95, h96, h97, h98, lo1, lo2, lo3, lo4, lo5, lo6, lo7, lo8, lo9, z32, b32.1, b32.2,
      z42, b42.1, b42.2, z43, b43.1, b43.2, z52, b52.1, b52.2, z53, b53.1, b53.2, z54, b54.1, b54.2, z62,
      b62.1, b62.2, z63, b63.1, b63.2, z64, b64.1, b64.2, z65, b65.1, b65.2, z72, b72.1, b72.2, z73,
      b73.1, b73.2, z74, b74.1, b74.2, z75, b75.1, b75.2, z76, b76.1, b76.2, z82, b82.1, b82.2, z83,
      b83.1, b83.2, z84, b84.1, b84.2, z85, b85.1, b85.2, z86, b86.1, b86.2, z87, b87.1, b87.2, z92,
      b92.1, b92.2, z93, b93.1, b93.2, z94, b94.1, b94.2, z95, b95.1, b95.2, z96, b96.1, b96.2, z97,
      b97.1, b97.2, z98, b98.1, b98.2]

#print axioms depth9
end Bounds902.Sample
