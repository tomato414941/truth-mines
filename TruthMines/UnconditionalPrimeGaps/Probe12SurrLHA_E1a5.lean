import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_e1l2c5_fst_p0 : List (List Int) := [
  [
    Int.negSucc 492407347, Int.negSucc 2607491534, Int.ofNat 2628701443, Int.negSucc 2408310111, Int.ofNat 1676029331, Int.negSucc 303599329, Int.negSucc 1478826681, Int.ofNat 2996515409,
    Int.negSucc 3410115517, Int.ofNat 2427688804, Int.negSucc 951973631, Int.ofNat 764300427, Int.negSucc 2978509517, Int.ofNat 6380085901, Int.negSucc 7612041840, Int.ofNat 4065442471,
    Int.ofNat 3241143384, Int.negSucc 10832046141, Int.ofNat 15962377264, Int.negSucc 16390179901, Int.ofNat 9881475471, Int.ofNat 2005949957, Int.negSucc 13823619699, Int.ofNat 21883767206,
    Int.negSucc 22311032637, Int.ofNat 7699319920, Int.ofNat 18301873064, Int.negSucc 31448501123, Int.ofNat 14820016356, Int.ofNat 13118968340, Int.negSucc 21648324315, Int.ofNat 8005549569,
    Int.ofNat 6351175968, Int.negSucc 8176039009, Int.ofNat 2587269118, Int.ofNat 1543243814, Int.negSucc 1953936249, Int.ofNat 743915349, Int.ofNat 189902753, Int.negSucc 393282721,
    Int.ofNat 205402661, Int.negSucc 12067791, Int.negSucc 57023392, Int.ofNat 46938272, Int.negSucc 20599760, Int.ofNat 3863703, Int.ofNat 2023804, Int.negSucc 2461587,
    Int.ofNat 1502583, Int.negSucc 696040, Int.ofNat 269242, Int.negSucc 90232, Int.ofNat 25635, Int.negSucc 5007, Int.negSucc 103, Int.ofNat 165
],
  [
    Int.ofNat 1693725187, Int.negSucc 893272996, Int.ofNat 940332483, Int.negSucc 937549370, Int.ofNat 806118140, Int.negSucc 497845058, Int.ofNat 29650725, Int.ofNat 503576018,
    Int.negSucc 1014606551, Int.ofNat 1555895624, Int.negSucc 2330671868, Int.ofNat 3583684541, Int.negSucc 5280297572, Int.ofNat 6592601833, Int.negSucc 6062099039, Int.ofNat 2650924710,
    Int.ofNat 3583124731, Int.negSucc 11095165270, Int.ofNat 16426882959, Int.negSucc 15953878410, Int.ofNat 8739860295, Int.ofNat 3658320541, Int.negSucc 17203771460, Int.ofNat 23007369594,
    Int.negSucc 13137915838, Int.negSucc 6107067012, Int.ofNat 16838079256, Int.negSucc 11085946284, Int.negSucc 559699979, Int.ofNat 5482689181, Int.negSucc 3327144178, Int.ofNat 473028135,
    Int.ofNat 197540070, Int.ofNat 84053286, Int.negSucc 61673388, Int.negSucc 229664801, Int.ofNat 389367476, Int.negSucc 291896659, Int.ofNat 78252334, Int.ofNat 70827394,
    Int.negSucc 100301651, Int.ofNat 63981188, Int.negSucc 23348531, Int.ofNat 1245216, Int.ofNat 5272821, Int.negSucc 4713816, Int.ofNat 2678211, Int.negSucc 1195270,
    Int.ofNat 447870, Int.negSucc 145342, Int.ofNat 41821, Int.negSucc 10947, Int.ofNat 2523, Int.negSucc 49, Int.negSucc 747, Int.ofNat 653
],
  [
    Int.ofNat 2951063587, Int.ofNat 5117933767, Int.negSucc 5133271916, Int.ofNat 4610525605, Int.negSucc 2954873831, Int.negSucc 139612572, Int.ofNat 4189735541, Int.negSucc 7662650178,
    Int.ofNat 8466296622, Int.negSucc 5382767904, Int.negSucc 341827680, Int.ofNat 4917968044, Int.negSucc 4536680545, Int.negSucc 928095672, Int.ofNat 7003379775, Int.negSucc 8616756560,
    Int.ofNat 4497128241, Int.ofNat 3712260407, Int.negSucc 13928180341, Int.ofNat 21743873894, Int.negSucc 20254069029, Int.ofNat 6464276466, Int.ofNat 15499640213, Int.negSucc 35958249031,
    Int.ofNat 38028755269, Int.negSucc 7991552507, Int.negSucc 36281218536, Int.ofNat 49006489510, Int.negSucc 13580692066, Int.negSucc 28620256203, Int.ofNat 32526851275, Int.negSucc 5655865297,
    Int.negSucc 14314987715, Int.ofNat 12126110506, Int.negSucc 1238346847, Int.negSucc 4187483429, Int.ofNat 3082316449, Int.negSucc 397328463, Int.negSucc 895530181, Int.ofNat 775056904,
    Int.negSucc 224449990, Int.negSucc 113615882, Int.ofNat 164542240, Int.negSucc 94330452, Int.ofNat 27656823, Int.ofNat 3479944, Int.negSucc 10038349, Int.ofNat 7424020,
    Int.negSucc 3868072, Int.ofNat 1640505, Int.negSucc 597398, Int.ofNat 191371, Int.negSucc 53105, Int.ofNat 11030, Int.negSucc 519, Int.negSucc 139
],
  [
    Int.negSucc 6147496401, Int.ofNat 2160439192, Int.negSucc 2092500581, Int.ofNat 1746568519, Int.negSucc 902322517, Int.negSucc 490284805, Int.ofNat 2127387418, Int.negSucc 3363705077,
    Int.ofNat 3583764831, Int.negSucc 2844934837, Int.ofNat 2360716903, Int.negSucc 4043316817, Int.ofNat 8679776309, Int.negSucc 14047225794, Int.ofNat 15347681947, Int.negSucc 8344303324,
    Int.negSucc 7094719373, Int.ofNat 25532373924, Int.negSucc 37894310786, Int.ofNat 36054816067, Int.negSucc 17165988605, Int.negSucc 13463345793, Int.ofNat 40953697105, Int.negSucc 46550732062,
    Int.ofNat 23564946920, Int.ofNat 11902745918, Int.negSucc 33363786912, Int.ofNat 28351429836, Int.negSucc 6889374875, Int.negSucc 11850815117, Int.ofNat 16457033997, Int.negSucc 8969369588,
    Int.negSucc 913377232, Int.ofNat 5537631209, Int.negSucc 4325864469, Int.ofNat 1168402142, Int.ofNat 771511564, Int.negSucc 1029980438, Int.ofNat 539982220, Int.negSucc 87183659,
    Int.negSucc 97790539, Int.ofNat 98736472, Int.negSucc 46342822, Int.ofNat 7976429, Int.ofNat 6553548, Int.negSucc 7753781, Int.ofNat 5002197, Int.negSucc 2462648,
    Int.ofNat 1011687, Int.negSucc 359110, Int.ofNat 110570, Int.negSucc 29922, Int.ofNat 8537, Int.negSucc 4084, Int.ofNat 2793, Int.negSucc 1283
],
  [
    Int.negSucc 13371206042, Int.negSucc 3222337897, Int.ofNat 3375740864, Int.negSucc 3310487277, Int.ofNat 2651706104, Int.negSucc 1137598703, Int.negSucc 1065227838, Int.ofNat 3089874560,
    Int.negSucc 3495591852, Int.ofNat 1033482245, Int.ofNat 4203171584, Int.negSucc 10099294553, Int.ofNat 13338044027, Int.negSucc 11598460438, Int.ofNat 5161975352, Int.ofNat 3724476705,
    Int.negSucc 12458251366, Int.ofNat 18261749738, Int.negSucc 17971491291, Int.ofNat 10519961347, Int.ofNat 336969861, Int.negSucc 8568671009, Int.ofNat 10596022168, Int.negSucc 6357906176,
    Int.ofNat 190612990, Int.negSucc 235534438, Int.ofNat 7738349805, Int.negSucc 10081759314, Int.negSucc 1840460375, Int.ofNat 15678251227, Int.negSucc 13764941294, Int.negSucc 725099139,
    Int.ofNat 10251166319, Int.negSucc 7683159063, Int.ofNat 599834364, Int.ofNat 3010509163, Int.negSucc 2483174501, Int.ofNat 729172183, Int.ofNat 336788137, Int.negSucc 502468215,
    Int.ofNat 262823060, Int.negSucc 39755203, Int.negSucc 44400881, Int.ofNat 42492118, Int.negSucc 20313594, Int.ofNat 5056816, Int.ofNat 794679, Int.negSucc 1656887,
    Int.ofNat 1088712, Int.negSucc 516913, Int.ofNat 201180, Int.negSucc 66735, Int.ofNat 18344, Int.negSucc 3395, Int.ofNat 174, Int.negSucc 514
],
  [
    Int.negSucc 8449212515, Int.negSucc 5451936310, Int.ofNat 5568482523, Int.negSucc 5215724550, Int.ofNat 3811444937, Int.negSucc 1056865241, Int.negSucc 2587099600, Int.ofNat 5644703722,
    Int.negSucc 6142755334, Int.ofNat 3050219681, Int.ofNat 2216812922, Int.negSucc 5741419523, Int.ofNat 3652073508, Int.ofNat 3917924311, Int.negSucc 11772366293, Int.ofNat 13764624081,
    Int.negSucc 7491398733, Int.negSucc 5147633500, Int.ofNat 19208617058, Int.negSucc 27372891647, Int.ofNat 22742779195, Int.negSucc 3769881222, Int.negSucc 22677884026, Int.ofNat 41246605468,
    Int.negSucc 34284419381, Int.negSucc 613737309, Int.ofNat 37270626167, Int.negSucc 40952015398, Int.ofNat 9195760239, Int.ofNat 22804998440, Int.negSucc 25335583493, Int.ofNat 6088810911,
    Int.ofNat 8919569746, Int.negSucc 8959676606, Int.ofNat 2169763339, Int.ofNat 1969267625, Int.negSucc 1941965218, Int.ofNat 514618333, Int.ofNat 328192931, Int.negSucc 372641170,
    Int.ofNat 121814883, Int.ofNat 50634731, Int.negSucc 80633107, Int.ofNat 46661306, Int.negSucc 13188548, Int.negSucc 2412001, Int.ofNat 5498535, Int.negSucc 3965737,
    Int.ofNat 2039503, Int.negSucc 856986, Int.ofNat 310372, Int.negSucc 99286, Int.ofNat 27251, Int.negSucc 4917, Int.negSucc 691, Int.ofNat 676
],
  [
    Int.ofNat 12442120406, Int.ofNat 1644456131, Int.negSucc 1808862859, Int.ofNat 1870098640, Int.negSucc 1498763150, Int.ofNat 334413414, Int.ofNat 1735985701, Int.negSucc 4168406337,
    Int.ofNat 5475496872, Int.negSucc 3545806021, Int.negSucc 3156407574, Int.ofNat 13980094750, Int.negSucc 25167831672, Int.ofNat 30778615788, Int.negSucc 25526712727, Int.ofNat 7714282443,
    Int.ofNat 19149418127, Int.negSucc 45541537813, Int.ofNat 58007478401, Int.negSucc 47084309229, Int.ofNat 14842533148, Int.ofNat 25767364344, Int.negSucc 55244009256, Int.ofNat 54558862272,
    Int.negSucc 22333553865, Int.negSucc 15584816167, Int.ofNat 30650460276, Int.negSucc 22634820308, Int.ofNat 10024144777, Int.negSucc 707958473, Int.negSucc 8039376198, Int.ofNat 13037541634,
    Int.negSucc 8761789870, Int.negSucc 579424446, Int.ofNat 5873529289, Int.negSucc 4668473995, Int.ofNat 1122829353, Int.ofNat 1017443596, Int.negSucc 1239302135, Int.ofNat 618173297,
    Int.negSucc 62303396, Int.negSucc 149696918, Int.ofNat 131971732, Int.negSucc 57863161, Int.ofNat 8806637, Int.ofNat 8461425, Int.negSucc 9261907, Int.ofNat 5676377,
    Int.negSucc 2671090, Int.ofNat 1050880, Int.negSucc 357269, Int.ofNat 107087, Int.negSucc 29456, Int.ofNat 8797, Int.negSucc 3843, Int.ofNat 1967
],
  [
    Int.ofNat 18862068855, Int.ofNat 5468506480, Int.negSucc 5456314999, Int.ofNat 4813009801, Int.negSucc 2873265644, Int.negSucc 658342528, Int.ofNat 5063872160, Int.negSucc 8226665431,
    Int.ofNat 7163493424, Int.ofNat 185881666, Int.negSucc 12594866549, Int.ofNat 24578135271, Int.negSucc 28823560554, Int.ofNat 21168367052, Int.negSucc 3753640099, Int.negSucc 16544444792,
    Int.ofNat 31882415236, Int.negSucc 35926751840, Int.ofNat 25915015566, Int.negSucc 5711942224, Int.negSucc 13668691239, Int.ofNat 20143881296, Int.negSucc 10341768031, Int.negSucc 5226319907,
    Int.ofNat 8800440608, Int.ofNat 6617967677, Int.negSucc 24526328714, Int.ofNat 20046008247, Int.ofNat 7334220672, Int.negSucc 28840121264, Int.ofNat 22193804139, Int.ofNat 1455554732,
    Int.negSucc 15994791641, Int.ofNat 12446866526, Int.negSucc 1765133271, Int.negSucc 4324222096, Int.ofNat 4070339384, Int.negSucc 1474238788, Int.negSucc 317873431, Int.ofNat 730071930,
    Int.negSucc 447366045, Int.ofNat 120195324, Int.ofNat 30401519, Int.negSucc 50855753, Int.ofNat 29412754, Int.negSucc 10109898, Int.ofNat 1268510, Int.ofNat 1003600,
    Int.negSucc 930241, Int.ofNat 491214, Int.negSucc 202327, Int.ofNat 69634, Int.negSucc 19086, Int.ofNat 2876, Int.ofNat 466, Int.ofNat 488
]
]

private def st_LHA_e1l2c5_fst_p1 : List (List Int) := [
  [
    Int.ofNat 2981408060, Int.ofNat 1534725074, Int.negSucc 1224020159, Int.ofNat 530734997, Int.ofNat 597712019, Int.negSucc 1856762610, Int.ofNat 2432372115, Int.negSucc 1224160192,
    Int.negSucc 2391687792, Int.ofNat 7484041398, Int.negSucc 11048361475, Int.ofNat 9196845566, Int.negSucc 129045007, Int.negSucc 13149242025, Int.ofNat 23295092399, Int.negSucc 22869242951,
    Int.ofNat 9288866923, Int.ofNat 12759531269, Int.negSucc 32374921790, Int.ofNat 37346409302, Int.negSucc 21572510516, Int.negSucc 9747929700, Int.ofNat 40110062353, Int.negSucc 48205983092,
    Int.ofNat 23813147594, Int.ofNat 17039107940, Int.negSucc 41776578131, Int.ofNat 33376776704, Int.negSucc 5626176560, Int.negSucc 16311761641, Int.ofNat 20498560076, Int.negSucc 11494298127,
    Int.negSucc 79501001, Int.ofNat 6413595916, Int.negSucc 6061185379, Int.ofNat 2523964702, Int.ofNat 309434110, Int.negSucc 1189343908, Int.ofNat 881878891, Int.negSucc 356542399,
    Int.ofNat 34239121, Int.ofNat 67441481, Int.negSucc 58581528, Int.ofNat 27691861, Int.negSucc 7838957, Int.ofNat 127152, Int.ofNat 1440872, Int.negSucc 1073773,
    Int.ofNat 532394, Int.negSucc 212145, Int.ofNat 70225, Int.negSucc 19737, Int.ofNat 6174, Int.negSucc 3755, Int.ofNat 3013, Int.negSucc 1504
],
  [
    Int.negSucc 21233452177, Int.negSucc 6402358258, Int.ofNat 6941987967, Int.negSucc 7148124688, Int.ofNat 6065825650, Int.negSucc 2737620373, Int.negSucc 3081041729, Int.ofNat 10014806276,
    Int.negSucc 14718124917, Int.ofNat 12919395251, Int.negSucc 2006138800, Int.negSucc 16017694213, Int.ofNat 33832786870, Int.negSucc 42111897267, Int.ofNat 34504119111, Int.negSucc 10561402032,
    Int.negSucc 23339707119, Int.ofNat 54130763982, Int.negSucc 66107321904, Int.ofNat 50084993945, Int.negSucc 11309537372, Int.negSucc 31175913630, Int.ofNat 54344442698, Int.negSucc 46237905574,
    Int.ofNat 17167614335, Int.ofNat 8071401253, Int.negSucc 15802831740, Int.ofNat 14794770356, Int.negSucc 15651726171, Int.ofNat 12981957908, Int.negSucc 153289427, Int.negSucc 13297559327,
    Int.ofNat 14079895734, Int.negSucc 4150464802, Int.negSucc 4404258030, Int.ofNat 5566209825, Int.negSucc 2455735296, Int.negSucc 268639086, Int.ofNat 1085114484, Int.negSucc 730130812,
    Int.ofNat 198590267, Int.ofNat 72464417, Int.negSucc 106970235, Int.ofNat 57370000, Int.negSucc 14408587, Int.negSucc 3787864, Int.ofNat 6679779, Int.negSucc 4533103,
    Int.ofNat 2236109, Int.negSucc 905925, Int.ofNat 315074, Int.negSucc 95652, Int.ofNat 25477, Int.negSucc 6451, Int.ofNat 2478, Int.negSucc 1892
],
  [
    Int.negSucc 21544181095, Int.negSucc 5922907703, Int.ofNat 5874133138, Int.negSucc 5106716994, Int.ofNat 2910168975, Int.ofNat 998759315, Int.negSucc 5769041443, Int.ofNat 8998303740,
    Int.negSucc 7386194210, Int.negSucc 1251707464, Int.ofNat 15448313963, Int.negSucc 28999453468, Int.ofNat 33568263767, Int.negSucc 24309160614, Int.ofNat 3503912561, Int.ofNat 20886305093,
    Int.negSucc 38889979773, Int.ofNat 42284087846, Int.negSucc 28910121768, Int.ofNat 4856424673, Int.ofNat 17425813929, Int.negSucc 24084711717, Int.ofNat 10507201003, Int.ofNat 8301510817,
    Int.negSucc 8807762977, Int.negSucc 11341821638, Int.ofNat 26603419659, Int.negSucc 15733234527, Int.negSucc 10958637992, Int.ofNat 26088962156, Int.negSucc 17839353904, Int.negSucc 1155862985,
    Int.ofNat 12449238773, Int.negSucc 10464361804, Int.ofNat 2559129466, Int.ofNat 2740189052, Int.negSucc 3279229634, Int.ofNat 1547623287, Int.negSucc 64670214, Int.negSucc 450592417,
    Int.ofNat 367120117, Int.negSucc 153518681, Int.ofNat 20171572, Int.ofNat 21813858, Int.negSucc 20831571, Int.ofNat 11118336, Int.negSucc 4322143, Int.ofNat 1265372,
    Int.negSucc 259014, Int.ofNat 16600, Int.ofNat 16669, Int.negSucc 10039, Int.ofNat 2419, Int.ofNat 927, Int.negSucc 1130, Int.negSucc 243
],
  [
    Int.negSucc 450012130, Int.ofNat 1976185753, Int.negSucc 2510217860, Int.ofNat 3178036038, Int.negSucc 3502909153, Int.ofNat 2697256897, Int.ofNat 106402336, Int.negSucc 5224223462,
    Int.ofNat 11586603681, Int.negSucc 16346602071, Int.ofNat 15705803894, Int.negSucc 7150410675, Int.negSucc 8002839080, Int.ofNat 23872896598, Int.negSucc 32286214681, Int.ofNat 26823712111,
    Int.negSucc 6683913829, Int.negSucc 20792199049, Int.ofNat 41496467021, Int.negSucc 42171827013, Int.ofNat 19502710441, Int.ofNat 16756722841, Int.negSucc 46516981220, Int.ofNat 48391150904,
    Int.negSucc 18181869281, Int.negSucc 20449576319, Int.ofNat 37150320547, Int.negSucc 26681241805, Int.ofNat 6997388993, Int.ofNat 7585447568, Int.negSucc 14844639454, Int.ofNat 14322933694,
    Int.negSucc 6143614801, Int.negSucc 3565042519, Int.ofNat 7430675449, Int.negSucc 4925047911, Int.ofNat 808565318, Int.ofNat 1383213699, Int.negSucc 1476934796, Int.ofNat 738932789,
    Int.negSucc 114965529, Int.negSucc 134644853, Int.ofNat 136866998, Int.negSucc 69984568, Int.ofNat 20395808, Int.ofNat 389529, Int.negSucc 4698860, Int.ofNat 3487391,
    Int.negSucc 1756956, Int.ofNat 714309, Int.negSucc 246881, Int.ofNat 74579, Int.negSucc 21009, Int.ofNat 7020, Int.negSucc 3601, Int.ofNat 1851
],
  [
    Int.ofNat 18581678007, Int.ofNat 7056038819, Int.negSucc 7401012772, Int.ofNat 7135297440, Int.negSucc 5181130251, Int.ofNat 630494483, Int.ofNat 6380666576, Int.negSucc 13756569832,
    Int.ofNat 17363743306, Int.negSucc 12676929933, Int.negSucc 2017190676, Int.ofNat 22747738695, Int.negSucc 40277194294, Int.ofNat 44816618699, Int.negSucc 31569877501, Int.ofNat 3032809369,
    Int.ofNat 31476745926, Int.negSucc 57825613774, Int.ofNat 62566736240, Int.negSucc 41118100189, Int.ofNat 2693637518, Int.ofNat 32613541716, Int.negSucc 45638274163, Int.ofNat 33510453099,
    Int.negSucc 12633758040, Int.ofNat 404320721, Int.ofNat 3586726727, Int.negSucc 10287979978, Int.ofNat 19546357451, Int.negSucc 18908250731, Int.ofNat 4201373208, Int.ofNat 11762991853,
    Int.negSucc 15230943885, Int.ofNat 7053247273, Int.ofNat 2087230498, Int.negSucc 5226344293, Int.ofNat 3428787042, Int.negSucc 729981164, Int.negSucc 640798192, Int.ofNat 736711979,
    Int.negSucc 371415677, Int.ofNat 77438475, Int.ofNat 34007674, Int.negSucc 40021364, Int.ofNat 19680525, Int.negSucc 5144945, Int.negSucc 368039, Int.ofNat 1244041,
    Int.negSucc 818972, Int.ofNat 376190, Int.negSucc 140613, Int.ofNat 44469, Int.negSucc 11416, Int.ofNat 2326, Int.negSucc 1039, Int.ofNat 1592
],
  [
    Int.ofNat 11350913999, Int.ofNat 1669825313, Int.negSucc 1055240650, Int.negSucc 284594099, Int.ofNat 2498135358, Int.negSucc 5179719716, Int.ofNat 7003098746, Int.negSucc 5821993471,
    Int.negSucc 346256805, Int.ofNat 11528521681, Int.negSucc 24284870490, Int.ofNat 32231907894, Int.negSucc 29359247340, Int.ofNat 14301747485, Int.ofNat 7940359311, Int.negSucc 28386842814,
    Int.ofNat 38457679482, Int.negSucc 33797740387, Int.ofNat 16795124803, Int.ofNat 3554455649, Int.negSucc 15991413964, Int.ofNat 13820486992, Int.negSucc 583985829, Int.negSucc 9920116613,
    Int.ofNat 4442472726, Int.ofNat 13953120287, Int.negSucc 25693142577, Int.ofNat 16251344188, Int.ofNat 6447420391, Int.negSucc 21606716771, Int.ofNat 18324755080, Int.negSucc 3798464816,
    Int.negSucc 7859354795, Int.ofNat 9615406608, Int.negSucc 4602563836, Int.negSucc 537026078, Int.ofNat 2406447740, Int.negSucc 1747147407, Int.ofNat 546256315, Int.ofNat 132911595,
    Int.negSucc 263591340, Int.ofNat 162920584, Int.negSucc 54262482, Int.ofNat 1532810, Int.ofNat 10759222, Int.negSucc 8220740, Int.ofNat 4008622, Int.negSucc 1502701,
    Int.ofNat 456307, Int.negSucc 112740, Int.ofNat 20719, Int.negSucc 1901, Int.ofNat 640, Int.negSucc 1632, Int.ofNat 1414, Int.negSucc 74
],
  [
    Int.negSucc 3158213727, Int.negSucc 5642063382, Int.ofNat 6482766023, Int.negSucc 7291244307, Int.ofNat 7076035587, Int.negSucc 4529591681, Int.negSucc 1377522766, Int.ofNat 10357452567,
    Int.negSucc 19877139632, Int.ofNat 25333654546, Int.negSucc 22026268848, Int.ofNat 8345312089, Int.ofNat 11984341616, Int.negSucc 30845136452, Int.ofNat 39401329891, Int.negSucc 31718440316,
    Int.ofNat 7733882606, Int.ofNat 23615760950, Int.negSucc 45684614439, Int.ofNat 44118872615, Int.negSucc 17346174150, Int.negSucc 21775530793, Int.ofNat 49982557343, Int.negSucc 45101151789,
    Int.ofNat 9054524590, Int.ofNat 25604067690, Int.negSucc 30899431477, Int.ofNat 15975047556, Int.negSucc 5065692810, Int.ofNat 704661352, Int.ofNat 7262132245, Int.negSucc 14925202658,
    Int.ofNat 11426996132, Int.ofNat 256833399, Int.negSucc 7841471531, Int.ofNat 6720994793, Int.negSucc 1876829958, Int.negSucc 1346238418, Int.ofNat 1858746874, Int.negSucc 1030675464,
    Int.ofNat 193562903, Int.ofNat 175110713, Int.negSucc 192407036, Int.ofNat 100570726, Int.negSucc 28746937, Int.negSucc 1916906, Int.ofNat 8074587, Int.negSucc 5889246,
    Int.ofNat 2980795, Int.negSucc 1224847, Int.ofNat 430460, Int.negSucc 132578, Int.ofNat 36855, Int.negSucc 10468, Int.ofNat 4061, Int.negSucc 2045
],
  [
    Int.negSucc 15457624198, Int.negSucc 7838041858, Int.ofNat 8242063746, Int.negSucc 7937242853, Int.ofNat 5680006217, Int.negSucc 386009989, Int.negSucc 7878060734, Int.ofNat 16838023027,
    Int.negSucc 21887200391, Int.ofNat 17659166723, Int.negSucc 1473153269, Int.negSucc 22733700760, Int.ofNat 44189661629, Int.negSucc 50863559238, Int.ofNat 36132394722, Int.negSucc 2786776735,
    Int.negSucc 35779298840, Int.ofNat 61321642562, Int.negSucc 61535594403, Int.ofNat 34812705436, Int.ofNat 7201922435, Int.negSucc 37118488021, Int.ofNat 33749168733, Int.negSucc 14078221845,
    Int.ofNat 11185750683, Int.negSucc 19668661759, Int.ofNat 7947500671, Int.ofNat 20741307646, Int.negSucc 31480717341, Int.ofNat 14753060999, Int.ofNat 5316004823, Int.negSucc 11488292451,
    Int.ofNat 8147384144, Int.negSucc 3553536671, Int.ofNat 107347655, Int.ofNat 1822176171, Int.negSucc 2010297667, Int.ofNat 1212810630, Int.negSucc 401777022, Int.negSucc 80018894,
    Int.ofNat 260758645, Int.negSucc 236014098, Int.ofNat 131128406, Int.negSucc 43066749, Int.negSucc 972470, Int.ofNat 13418922, Int.negSucc 11693521, Int.ofNat 6857224,
    Int.negSucc 3227723, Int.ofNat 1293469, Int.negSucc 451108, Int.ofNat 140428, Int.negSucc 40513, Int.ofNat 10949, Int.negSucc 2187, Int.negSucc 831
]
]

private def st_LHA_e1l2c5_fst_p2 : List (List Int) := [
  [
    Int.ofNat 17915052, Int.ofNat 1577760989, Int.negSucc 2764479640, Int.ofNat 4797049352, Int.negSucc 7457397193, Int.ofNat 9806769023, Int.negSucc 9954846769, Int.ofNat 5547799739,
    Int.ofNat 4893752145, Int.negSucc 19799636341, Int.ofNat 33163117634, Int.negSucc 37026965064, Int.ofNat 26820242305, Int.negSucc 4918958727, Int.negSucc 19339646428, Int.ofNat 34544737245,
    Int.negSucc 35314057134, Int.ofNat 23638546519, Int.negSucc 5122368455, Int.negSucc 8953601265, Int.ofNat 7766871899, Int.ofNat 986758641, Int.negSucc 857924698, Int.negSucc 3583243248,
    Int.ofNat 596693887, Int.negSucc 2468219991, Int.ofNat 18999368948, Int.negSucc 25136368297, Int.ofNat 1072594689, Int.ofNat 26980053097, Int.negSucc 25497682221, Int.ofNat 1995268481,
    Int.ofNat 13892277693, Int.negSucc 11592941985, Int.ofNat 2051035436, Int.ofNat 3528955975, Int.negSucc 3392219504, Int.ofNat 1015928945, Int.ofNat 581091761, Int.negSucc 754936609,
    Int.ofNat 298039241, Int.ofNat 51557538, Int.negSucc 134255661, Int.ofNat 84873646, Int.negSucc 25559166, Int.negSucc 4179872, Int.ofNat 10424277, Int.negSucc 7605646,
    Int.ofNat 3930828, Int.negSucc 1645780, Int.ofNat 587530, Int.negSucc 184382, Int.ofNat 50902, Int.negSucc 11554, Int.ofNat 1639, Int.negSucc 351
],
  [
    Int.ofNat 13019246617, Int.ofNat 10159502363, Int.negSucc 11211305898, Int.ofNat 11897270420, Int.negSucc 10572427888, Int.ofNat 5407632585, Int.ofNat 4466730261, Int.negSucc 17440704694,
    Int.ofNat 28490741981, Int.negSucc 30744813537, Int.ofNat 19852657534, Int.ofNat 2129599718, Int.negSucc 26514230308, Int.ofNat 42177929821, Int.negSucc 42131576905, Int.ofNat 25818062246,
    Int.ofNat 3184034122, Int.negSucc 34583916990, Int.ofNat 51170593582, Int.negSucc 43675741958, Int.ofNat 17893085334, Int.ofNat 17709731964, Int.negSucc 49029560497, Int.ofNat 49212162730,
    Int.negSucc 13742689816, Int.negSucc 17813964998, Int.ofNat 18032045097, Int.negSucc 11629082962, Int.ofNat 20224747372, Int.negSucc 20790976567, Int.negSucc 4110588746, Int.ofNat 28073638839,
    Int.negSucc 23366766205, Int.ofNat 657430295, Int.ofNat 13648137264, Int.negSucc 11576892981, Int.ofNat 2835004639, Int.ofNat 2879959606, Int.negSucc 3541853454, Int.ofNat 1734077977,
    Int.negSucc 90663233, Int.negSucc 513165013, Int.ofNat 431601620, Int.negSucc 191853230, Int.ofNat 34727418, Int.ofNat 21804931, Int.negSucc 26027390, Int.ofNat 16095089,
    Int.negSucc 7545604, Int.ofNat 2941219, Int.negSucc 990211, Int.ofNat 294476, Int.negSucc 78654, Int.ofNat 20040, Int.negSucc 5766, Int.ofNat 2333
],
  [
    Int.negSucc 2691622473, Int.negSucc 906865011, Int.ofNat 1415373260, Int.negSucc 2343384714, Int.ofNat 3595203288, Int.negSucc 4790522887, Int.ofNat 5196417202, Int.negSucc 3839986260,
    Int.ofNat 180807995, Int.ofNat 5194256002, Int.negSucc 10735043173, Int.ofNat 14433795788, Int.negSucc 14633346060, Int.ofNat 11147683504, Int.negSucc 4553830354, Int.negSucc 4681552608,
    Int.ofNat 14130087810, Int.negSucc 20031776618, Int.ofNat 20920492254, Int.negSucc 15193672406, Int.ofNat 1322155120, Int.ofNat 12769850301, Int.negSucc 15200062695, Int.ofNat 8454544769,
    Int.negSucc 3149272419, Int.ofNat 499471547, Int.ofNat 122864223, Int.ofNat 4781600890, Int.negSucc 7827594005, Int.negSucc 3019891815, Int.ofNat 18295588559, Int.negSucc 16632192037,
    Int.negSucc 1369773800, Int.ofNat 14737738242, Int.negSucc 12363367493, Int.ofNat 2194950906, Int.ofNat 4600418945, Int.negSucc 5109625158, Int.ofNat 2439519434, Int.ofNat 1117211,
    Int.negSucc 943452273, Int.ofNat 800588928, Int.negSucc 368953290, Int.ofNat 72135839, Int.ofNat 41305945, Int.negSucc 53219180, Int.ofNat 34397620, Int.negSucc 16699848,
    Int.ofNat 6726594, Int.negSucc 2334325, Int.ofNat 711409, Int.negSucc 194483, Int.ofNat 49712, Int.negSucc 13312, Int.ofNat 3503, Int.ofNat 231
],
  [
    Int.ofNat 13306783518, Int.ofNat 5287723772, Int.negSucc 5536021278, Int.ofNat 5323512575, Int.negSucc 3892429574, Int.ofNat 616437724, Int.ofNat 4378065523, Int.negSucc 9667897080,
    Int.ofNat 12478030512, Int.negSucc 9308587643, Int.negSucc 1883150268, Int.ofNat 18307061437, Int.negSucc 31729605374, Int.ofNat 32762337452, Int.negSucc 16645971777, Int.negSucc 12038373171,
    Int.ofNat 38593921175, Int.negSucc 47116292057, Int.ofNat 32099351299, Int.ofNat 652901928, Int.negSucc 34276564845, Int.ofNat 39877693255, Int.negSucc 5235900720, Int.negSucc 30088964178,
    Int.ofNat 16654559937, Int.ofNat 23988189704, Int.negSucc 26077075930, Int.negSucc 12882305636, Int.ofNat 30150948016, Int.negSucc 2935066582, Int.negSucc 23485281360, Int.ofNat 15386833826,
    Int.ofNat 7597448605, Int.negSucc 15595507929, Int.ofNat 6971500079, Int.ofNat 3265405107, Int.negSucc 6367323963, Int.ofNat 3824843132, Int.negSucc 351676844, Int.negSucc 1325382533,
    Int.ofNat 1240481534, Int.negSucc 561514246, Int.ofNat 73186169, Int.ofNat 99312677, Int.negSucc 100245382, Int.ofNat 57236605, Int.negSucc 23844608, Int.ofNat 7652820,
    Int.negSucc 1822623, Int.ofNat 230216, Int.ofNat 49597, Int.negSucc 45652, Int.ofNat 17904, Int.negSucc 3846, Int.ofNat 333, Int.negSucc 597
],
  [
    Int.negSucc 24980160248, Int.negSucc 14223042128, Int.ofNat 16446089042, Int.negSucc 18823499681, Int.ofNat 19324749969, Int.negSucc 15206139631, Int.ofNat 4080777492, Int.ofNat 14077720842,
    Int.negSucc 35177929933, Int.ofNat 50190874542, Int.negSucc 47644568460, Int.ofNat 22099184935, Int.ofNat 18492397608, Int.negSucc 55650370049, Int.ofNat 68852877801, Int.negSucc 46424995667,
    Int.negSucc 1847511794, Int.ofNat 48880075968, Int.negSucc 69553880609, Int.ofNat 46391376700, Int.ofNat 17674174046, Int.negSucc 70365698477, Int.ofNat 52074308737, Int.ofNat 8793509945,
    Int.negSucc 28688502807, Int.ofNat 4630546474, Int.negSucc 4296394718, Int.ofNat 31135918534, Int.negSucc 24935383367, Int.negSucc 18578766548, Int.ofNat 40586078574, Int.negSucc 17679962124,
    Int.negSucc 13955772620, Int.ofNat 21275089800, Int.negSucc 8644393981, Int.negSucc 4204136680, Int.ofNat 7549873184, Int.negSucc 4058369637, Int.negSucc 78376112, Int.ofNat 1693543080,
    Int.negSucc 1284554320, Int.ofNat 433818336, Int.ofNat 49942781, Int.negSucc 160752869, Int.ofNat 114320654, Int.negSucc 51649780, Int.ofNat 15759662, Int.negSucc 2418536,
    Int.negSucc 700904, Int.ofNat 770501, Int.negSucc 388301, Int.ofNat 147002, Int.negSucc 44571, Int.ofNat 8869, Int.ofNat 171, Int.negSucc 193
],
  [
    Int.ofNat 15425815905, Int.ofNat 1205686738, Int.negSucc 2690151740, Int.ofNat 5458076050, Int.negSucc 9719420565, Int.ofNat 14856950104, Int.negSucc 18763520594, Int.ofNat 17959612902,
    Int.negSucc 8551642081, Int.negSucc 10579382415, Int.ofNat 33535977601, Int.negSucc 48838563178, Int.ofNat 46683346340, Int.negSucc 24822069086, Int.negSucc 7788303565, Int.ofNat 34261344046,
    Int.negSucc 43978420630, Int.ofNat 37037319252, Int.negSucc 16711669646, Int.negSucc 2559919536, Int.negSucc 546504088, Int.ofNat 13864876902, Int.negSucc 293302161, Int.negSucc 31831396971,
    Int.ofNat 37544341984, Int.negSucc 17403263190, Int.ofNat 6021080856, Int.ofNat 903933056, Int.negSucc 23857462048, Int.ofNat 40465078879, Int.negSucc 20637619622, Int.negSucc 16685045044,
    Int.ofNat 31474847885, Int.negSucc 16822824548, Int.negSucc 3963912731, Int.ofNat 12363683923, Int.negSucc 8505605794, Int.ofNat 1433211368, Int.ofNat 2443177691, Int.negSucc 2532770026,
    Int.ofNat 1150783717, Int.negSucc 98814817, Int.negSucc 256221868, Int.ofNat 227908319, Int.negSucc 115167773, Int.ofNat 37776030, Int.negSucc 5688685, Int.negSucc 2284609,
    Int.ofNat 2395607, Int.negSucc 1253069, Int.ofNat 494480, Int.negSucc 162939, Int.ofNat 44760, Int.negSucc 9284, Int.ofNat 1634, Int.negSucc 1941
],
  [
    Int.ofNat 1862338210, Int.ofNat 9833028778, Int.negSucc 10969626572, Int.ofNat 11875133899, Int.negSucc 10855833685, Int.ofNat 5868606992, Int.ofNat 4334569651, Int.negSucc 18777970209,
    Int.ofNat 32786471560, Int.negSucc 38464835936, Int.ofNat 29451131028, Int.negSucc 6502810884, Int.negSucc 21314266156, Int.ofNat 40418992262, Int.negSucc 40954906320, Int.ofNat 23706523839,
    Int.ofNat 2712004237, Int.negSucc 26420237049, Int.ofNat 32875733104, Int.negSucc 16522987638, Int.negSucc 7424650995, Int.ofNat 20313360883, Int.negSucc 21018738086, Int.ofNat 16080218349,
    Int.negSucc 7427396605, Int.negSucc 3148983897, Int.ofNat 15011721772, Int.negSucc 27598624465, Int.ofNat 28732213580, Int.negSucc 6205076689, Int.negSucc 24705361811, Int.ofNat 33294541295,
    Int.negSucc 13867068355, Int.negSucc 9746829526, Int.ofNat 17101552149, Int.negSucc 9762203044, Int.ofNat 83713792, Int.ofNat 4309336724, Int.negSucc 3665846229, Int.ofNat 1403779190,
    Int.ofNat 117193668, Int.negSucc 526312850, Int.ofNat 382582387, Int.negSucc 166137109, Int.ofNat 39781739, Int.ofNat 4707460, Int.negSucc 10724604, Int.ofNat 6754353,
    Int.negSucc 3038262, Int.ofNat 1106122, Int.negSucc 341310, Int.ofNat 92797, Int.negSucc 22929, Int.ofNat 6939, Int.negSucc 3537, Int.ofNat 1871
],
  [
    Int.negSucc 6130464971, Int.negSucc 1644314558, Int.ofNat 2337314409, Int.negSucc 3548556268, Int.ofNat 5167635152, Int.negSucc 6672381121, Int.ofNat 7092584716, Int.negSucc 5048137003,
    Int.negSucc 602921166, Int.ofNat 8929544251, Int.negSucc 16202431508, Int.ofNat 18229758862, Int.negSucc 13330127223, Int.ofNat 4000971458, Int.ofNat 3819129401, Int.negSucc 6338326441,
    Int.ofNat 6025333826, Int.negSucc 6377725147, Int.ofNat 8691957596, Int.negSucc 16033156837, Int.ofNat 25232231479, Int.negSucc 18182315615, Int.negSucc 11926362743, Int.ofNat 35557645058,
    Int.negSucc 25039881092, Int.ofNat 1103137864, Int.ofNat 1555344259, Int.ofNat 7781130850, Int.ofNat 1386389079, Int.negSucc 23151796837, Int.ofNat 25659635601, Int.negSucc 3370248728,
    Int.negSucc 17693583693, Int.ofNat 18541334686, Int.negSucc 5741694452, Int.negSucc 5014291012, Int.ofNat 7091508453, Int.negSucc 3741948149, Int.ofNat 206579765, Int.ofNat 1221031140,
    Int.negSucc 1033302608, Int.ofNat 431803899, Int.negSucc 51214418, Int.negSucc 64837752, Int.ofNat 58003213, Int.negSucc 28025989, Int.ofNat 8691107, Int.negSucc 1240334,
    Int.negSucc 467236, Int.ofNat 473300, Int.negSucc 237406, Int.ofNat 88335, Int.negSucc 25691, Int.ofNat 4309, Int.ofNat 291, Int.ofNat 859
]
]

private def st_LHA_e1l2c5_fst_p3 : List (List Int) := [
  [
    Int.ofNat 1448688343, Int.ofNat 1018631569, Int.negSucc 963204286, Int.ofNat 703651117, Int.negSucc 139464088, Int.negSucc 812268166, Int.ofNat 2011444527, Int.negSucc 3040874803,
    Int.ofNat 3591585499, Int.negSucc 3134340262, Int.ofNat 492210958, Int.ofNat 4642438091, Int.negSucc 10545623380, Int.ofNat 14287066064, Int.negSucc 11877956444, Int.ofNat 1138618786,
    Int.ofNat 12671168303, Int.negSucc 21207351333, Int.ofNat 21087533457, Int.negSucc 8947944811, Int.negSucc 14983559687, Int.ofNat 29280328924, Int.negSucc 11847008038, Int.negSucc 16711197491,
    Int.ofNat 18100085234, Int.ofNat 1303677364, Int.negSucc 7750726396, Int.ofNat 825948692, Int.negSucc 2208142569, Int.ofNat 8797935520, Int.negSucc 3787167899, Int.negSucc 8407019317,
    Int.ofNat 11320871374, Int.negSucc 3254334477, Int.negSucc 4723750138, Int.ofNat 5986899004, Int.negSucc 2729891501, Int.negSucc 523207308, Int.ofNat 1679584332, Int.negSucc 1199999170,
    Int.ofNat 356226818, Int.ofNat 114091999, Int.negSucc 193620746, Int.ofNat 118559312, Int.negSucc 42522300, Int.ofNat 4282622, Int.ofNat 6255729, Int.negSucc 5590013,
    Int.ofNat 3031410, Int.negSucc 1296217, Int.ofNat 463403, Int.negSucc 143052, Int.ofNat 39040, Int.negSucc 8991, Int.ofNat 1693, Int.negSucc 600
],
  [
    Int.negSucc 18301702521, Int.negSucc 7386234181, Int.ofNat 8777526698, Int.negSucc 10528247624, Int.ofNat 11741867081, Int.negSucc 11000359212, Int.ofNat 6810545599, Int.ofNat 1311678819,
    Int.negSucc 12134124601, Int.ofNat 22439467217, Int.negSucc 27361542619, Int.ofNat 23026603152, Int.negSucc 9600856632, Int.negSucc 8976930448, Int.ofNat 25938168076, Int.negSucc 32632993950,
    Int.ofNat 24335006254, Int.negSucc 4873326564, Int.negSucc 16658823720, Int.ofNat 28173802410, Int.negSucc 18420151267, Int.negSucc 7296507856, Int.ofNat 24044418929, Int.negSucc 15844574365,
    Int.negSucc 4462657689, Int.ofNat 15004719257, Int.negSucc 10352529244, Int.ofNat 549376790, Int.ofNat 3899303961, Int.negSucc 1747398003, Int.negSucc 733604452, Int.negSucc 479395934,
    Int.ofNat 2571958920, Int.negSucc 2053427708, Int.negSucc 83732748, Int.ofNat 1290179197, Int.negSucc 1100955031, Int.ofNat 445535790, Int.ofNat 39741692, Int.negSucc 226707153,
    Int.ofNat 192558468, Int.negSucc 84617833, Int.ofNat 10580142, Int.ofNat 13600899, Int.negSucc 13631764, Int.ofNat 8105069, Int.negSucc 3522081, Int.ofNat 1156050,
    Int.negSucc 300450, Int.ofNat 51773, Int.ofNat 5105, Int.negSucc 6451, Int.ofNat 1980, Int.negSucc 594, Int.ofNat 310, Int.negSucc 316
],
  [
    Int.ofNat 10928782497, Int.negSucc 2933667594, Int.ofNat 2876158788, Int.negSucc 2321718983, Int.ofNat 588941442, Int.ofNat 2927898916, Int.negSucc 8169416291, Int.ofNat 14012638364,
    Int.negSucc 18085999796, Int.ofNat 17037944366, Int.negSucc 8396005958, Int.negSucc 6634802040, Int.ofNat 22489247775, Int.negSucc 31440961831, Int.ofNat 27185995667, Int.negSucc 9506647224,
    Int.negSucc 13443590160, Int.ofNat 30124780883, Int.negSucc 32063811169, Int.ofNat 15690404596, Int.ofNat 11918185314, Int.negSucc 28692087741, Int.ofNat 18805685248, Int.ofNat 1328947218,
    Int.negSucc 4838155812, Int.negSucc 3177559557, Int.negSucc 781733053, Int.ofNat 13375677587, Int.negSucc 12219001361, Int.negSucc 2421947648, Int.ofNat 10175589574, Int.negSucc 4752415727,
    Int.negSucc 2196858101, Int.ofNat 2902382607, Int.negSucc 359149286, Int.negSucc 1055595060, Int.ofNat 761433583, Int.ofNat 33014446, Int.negSucc 457279971, Int.ofNat 371038122,
    Int.negSucc 89917900, Int.negSucc 82718224, Int.ofNat 100499864, Int.negSucc 55650021, Int.ofNat 16219927, Int.ofNat 2193591, Int.negSucc 6188586, Int.ofNat 4580503,
    Int.negSucc 2376724, Int.ofNat 1006933, Int.negSucc 364557, Int.ofNat 114061, Int.negSucc 31649, Int.ofNat 7441, Int.negSucc 796, Int.negSucc 449
],
  [
    Int.ofNat 6952405426, Int.ofNat 1392740258, Int.negSucc 2217231421, Int.ofNat 3727324795, Int.negSucc 5858019224, Int.ofNat 8059772296, Int.negSucc 9173375808, Int.ofNat 7576212416,
    Int.negSucc 1762730370, Int.negSucc 8262401596, Int.ofNat 19586729099, Int.negSucc 26991127598, Int.ofNat 25617997796, Int.negSucc 13892158408, Int.negSucc 4471981945, Int.ofNat 21574759215,
    Int.negSucc 30203145375, Int.ofNat 27040742236, Int.negSucc 13103774079, Int.negSucc 3806180750, Int.ofNat 11883442707, Int.negSucc 8350568443, Int.ofNat 2579891676, Int.negSucc 1764147187,
    Int.ofNat 4712527476, Int.negSucc 8702101107, Int.ofNat 9318544587, Int.negSucc 839377178, Int.negSucc 11862838037, Int.ofNat 14340280109, Int.negSucc 3350003903, Int.negSucc 7688477780,
    Int.ofNat 8111917464, Int.negSucc 1693461838, Int.negSucc 2908781867, Int.ofNat 2919457642, Int.negSucc 826621301, Int.negSucc 676518620, Int.ofNat 874599874, Int.negSucc 394438950,
    Int.negSucc 30791394, Int.ofNat 162193333, Int.negSucc 117092367, Int.ofNat 44557869, Int.negSucc 2595260, Int.negSucc 10150015, Int.ofNat 9128812, Int.negSucc 5173185,
    Int.ofNat 2301348, Int.negSucc 864243, Int.ofNat 280996, Int.negSucc 80354, Int.ofNat 21252, Int.negSucc 5327, Int.ofNat 1192, Int.negSucc 480
],
  [
    Int.ofNat 21819805493, Int.ofNat 12671326115, Int.negSucc 14499255617, Int.ofNat 16367470798, Int.negSucc 16464939103, Int.ofNat 12508437849, Int.negSucc 2707885291, Int.negSucc 12541129282,
    Int.ofNat 29219135068, Int.negSucc 39856291622, Int.ofNat 36563825035, Int.negSucc 16857111595, Int.negSucc 12392259588, Int.ofNat 38016229604, Int.negSucc 47542886139, Int.ofNat 34930771605,
    Int.negSucc 4895066220, Int.negSucc 27493074478, Int.ofNat 44250986109, Int.negSucc 32841911286, Int.negSucc 3705459907, Int.ofNat 38118521824, Int.negSucc 38402895578, Int.ofNat 8450802982,
    Int.ofNat 14667175849, Int.negSucc 13604714279, Int.ofNat 8659465128, Int.negSucc 14361659102, Int.ofNat 15363030579, Int.ofNat 1164158000, Int.negSucc 19918094562, Int.ofNat 19956040736,
    Int.negSucc 3597234155, Int.negSucc 10288923816, Int.ofNat 10991460224, Int.negSucc 3603437519, Int.negSucc 2403688896, Int.ofNat 3503230349, Int.negSucc 1796145411, Int.ofNat 108696566,
    Int.ofNat 533907343, Int.negSucc 455160891, Int.ofNat 200356274, Int.negSucc 32565003, Int.negSucc 25958924, Int.ofNat 28676999, Int.negSucc 17139688, Int.ofNat 7725957,
    Int.negSucc 2870447, Int.ofNat 917198, Int.negSucc 255409, Int.ofNat 62536, Int.negSucc 15242, Int.ofNat 5316, Int.negSucc 2758, Int.ofNat 994
],
  [
    Int.negSucc 22975439037, Int.negSucc 2707646385, Int.ofNat 3843892124, Int.negSucc 5798095973, Int.ofNat 8478697513, Int.negSucc 11355754616, Int.ofNat 13171715310, Int.negSucc 12135984354,
    Int.ofNat 6621196226, Int.ofNat 3601080068, Int.negSucc 15815482728, Int.ofNat 24719332822, Int.negSucc 25470579743, Int.ofNat 16436704221, Int.negSucc 525752433, Int.negSucc 15067597162,
    Int.ofNat 23009218806, Int.negSucc 20369560818, Int.ofNat 9151705350, Int.ofNat 3092767971, Int.negSucc 6003762712, Int.negSucc 1005976408, Int.ofNat 4556299649, Int.ofNat 4471795027,
    Int.negSucc 16930215357, Int.ofNat 18036650733, Int.negSucc 6016879355, Int.negSucc 8153236963, Int.ofNat 14644907747, Int.negSucc 12759914284, Int.ofNat 6299193924, Int.ofNat 1947115390,
    Int.negSucc 8475277310, Int.ofNat 8881860783, Int.negSucc 3380814743, Int.negSucc 2408852076, Int.ofNat 4131696406, Int.negSucc 2502150446, Int.ofNat 387193016, Int.ofNat 662580955,
    Int.negSucc 728909895, Int.ofNat 409864183, Int.negSucc 120790685, Int.negSucc 18529887, Int.ofNat 49842715, Int.negSucc 38526728, Int.ofNat 21229006, Int.negSucc 9532174,
    Int.ofNat 3697557, Int.negSucc 1273893, Int.ofNat 390886, Int.negSucc 109233, Int.ofNat 29787, Int.negSucc 8347, Int.ofNat 2173, Int.ofNat 445
],
  [
    Int.negSucc 7234082884, Int.negSucc 5354744013, Int.ofNat 6329594336, Int.negSucc 7505103576, Int.ofNat 8149228508, Int.negSucc 7133353165, Int.ofNat 3310084060, Int.ofNat 3722763482,
    Int.negSucc 12822744216, Int.ofNat 20648180189, Int.negSucc 22502617910, Int.ofNat 15638819905, Int.negSucc 2001827355, Int.negSucc 12454535947, Int.ofNat 20583978641, Int.negSucc 18362421007,
    Int.ofNat 8456824207, Int.ofNat 2657851242, Int.negSucc 9270673295, Int.ofNat 5943502169, Int.ofNat 6575530789, Int.negSucc 13000975497, Int.ofNat 2101825805, Int.ofNat 9511074902,
    Int.negSucc 3009046432, Int.negSucc 6144810400, Int.negSucc 3725558634, Int.ofNat 17538781138, Int.negSucc 10125523782, Int.negSucc 9175548345, Int.ofNat 15003744769, Int.negSucc 5494396849,
    Int.negSucc 3428847490, Int.ofNat 4397767495, Int.negSucc 1686396283, Int.negSucc 148471609, Int.ofNat 412304200, Int.negSucc 37372438, Int.negSucc 178747137, Int.ofNat 57453043,
    Int.ofNat 133065099, Int.negSucc 178119974, Int.ofNat 107480666, Int.negSucc 26670795, Int.negSucc 16189319, Int.ofNat 25148805, Int.negSucc 18763581, Int.ofNat 10375012,
    Int.negSucc 4726182, Int.ofNat 1841182, Int.negSucc 625040, Int.ofNat 189938, Int.negSucc 52168, Int.ofNat 12336, Int.negSucc 2156, Int.ofNat 41
],
  [
    Int.negSucc 6901679172, Int.negSucc 5655162526, Int.ofNat 6147735804, Int.negSucc 6421645895, Int.ofNat 5536181442, Int.negSucc 2524203195, Int.negSucc 2945596344, Int.ofNat 9828595159,
    Int.negSucc 15154913839, Int.ofNat 15214541734, Int.negSucc 8476497713, Int.negSucc 2916718730, Int.ofNat 14039474841, Int.negSucc 19607563408, Int.ofNat 17761776044, Int.negSucc 10112040230,
    Int.negSucc 2148644931, Int.ofNat 15287108173, Int.negSucc 20768967304, Int.ofNat 16860398786, Int.negSucc 9498559694, Int.negSucc 3610112427, Int.ofNat 22234983508, Int.negSucc 25393601509,
    Int.ofNat 4354192689, Int.ofNat 11486650346, Int.negSucc 4047083683, Int.negSucc 1298353214, Int.negSucc 11234047341, Int.ofNat 16933266704, Int.negSucc 53337566, Int.negSucc 17370495219,
    Int.ofNat 14365134622, Int.ofNat 418967786, Int.negSucc 8918033388, Int.ofNat 6863247491, Int.negSucc 1055494751, Int.negSucc 2394934205, Int.ofNat 2427601993, Int.negSucc 956648719,
    Int.negSucc 180375969, Int.ofNat 489345730, Int.negSucc 334593816, Int.ofNat 119939546, Int.ofNat 325314, Int.negSucc 34273072, Int.ofNat 29016499, Int.negSucc 16329099,
    Int.ofNat 7326089, Int.negSucc 2776295, Int.ofNat 916603, Int.negSucc 270060, Int.ofNat 71491, Int.negSucc 17382, Int.ofNat 4147, Int.negSucc 1188
]
]

private def st_LHA_e1l2c5_fst_p4 : List (List Int) := [
  [
    Int.ofNat 18712548909, Int.ofNat 5806084088, Int.negSucc 6857531571, Int.ofNat 8279234449, Int.negSucc 9313846437, Int.ofNat 8853171512, Int.negSucc 5831910689, Int.negSucc 188401352,
    Int.ofNat 8083108911, Int.negSucc 14734833181, Int.ofNat 16447220544, Int.negSucc 11391082878, Int.ofNat 1319235297, Int.ofNat 8735930111, Int.negSucc 13628309192, Int.ofNat 11228326983,
    Int.negSucc 2720012857, Int.negSucc 6965071858, Int.ofNat 10329718046, Int.negSucc 4263958883, Int.negSucc 6540320833, Int.ofNat 14154074390, Int.negSucc 10860084726, Int.negSucc 3552786716,
    Int.ofNat 13771560001, Int.negSucc 7386017520, Int.negSucc 1442938821, Int.negSucc 4358929777, Int.ofNat 10904186842, Int.ofNat 1454502392, Int.negSucc 19208905790, Int.ofNat 17054638181,
    Int.ofNat 1810933521, Int.negSucc 14474967848, Int.ofNat 11307352973, Int.negSucc 1313236099, Int.negSucc 4847376277, Int.ofNat 4842100118, Int.negSucc 1975576349, Int.negSucc 352980522,
    Int.ofNat 1067011752, Int.negSucc 774304941, Int.ofNat 303964723, Int.negSucc 21443511, Int.negSucc 69064566, Int.ofNat 64856005, Int.negSucc 38210067, Int.ofNat 17686575,
    Int.negSucc 6893658, Int.ofNat 2326021, Int.negSucc 694670, Int.ofNat 187395, Int.negSucc 46931, Int.ofNat 12620, Int.negSucc 3658, Int.ofNat 17
],
  [
    Int.negSucc 4857207200, Int.negSucc 1167526885, Int.ofNat 1351205056, Int.negSucc 1575463668, Int.ofNat 1737829301, Int.negSucc 1621034111, Int.ofNat 996335673, Int.ofNat 314551706,
    Int.negSucc 2436745330, Int.ofNat 4596063259, Int.negSucc 4489223352, Int.ofNat 323972902, Int.ofNat 6689970692, Int.negSucc 12572992409, Int.ofNat 11836109231, Int.negSucc 1409295389,
    Int.negSucc 13038160006, Int.ofNat 21074186205, Int.negSucc 18142768158, Int.ofNat 2852692853, Int.ofNat 22369551615, Int.negSucc 34459968921, Int.ofNat 9116703894, Int.ofNat 27960100949,
    Int.negSucc 25962054610, Int.negSucc 6193127150, Int.ofNat 13793592988, Int.ofNat 6986027274, Int.negSucc 9757794185, Int.negSucc 13189960900, Int.ofNat 22332818597, Int.negSucc 2934283314,
    Int.negSucc 17267329664, Int.ofNat 16442063200, Int.negSucc 2652743800, Int.negSucc 7232438154, Int.ofNat 7648146260, Int.negSucc 3087598360, Int.negSucc 818741949, Int.ofNat 1985638071,
    Int.negSucc 1353880076, Int.ofNat 447012263, Int.ofNat 48930524, Int.negSucc 168776632, Int.ofNat 127550341, Int.negSucc 64265227, Int.ofNat 24586881, Int.negSucc 7333637,
    Int.ofNat 1571017, Int.negSucc 132576, Int.negSucc 71076, Int.ofNat 47774, Int.negSucc 17128, Int.ofNat 2916, Int.negSucc 41, Int.ofNat 1136
],
  [
    Int.ofNat 10344705727, Int.ofNat 3713064679, Int.negSucc 4472942271, Int.ofNat 5392225512, Int.negSucc 6097359679, Int.ofNat 5912195386, Int.negSucc 3950180840, Int.negSucc 268232075,
    Int.ofNat 6582600262, Int.negSucc 13464300675, Int.ofNat 16824033241, Int.negSucc 12551579007, Int.ofNat 913666813, Int.ofNat 13582527441, Int.negSucc 23188078348, Int.ofNat 19510402865,
    Int.negSucc 3751296225, Int.negSucc 13039855183, Int.ofNat 23410523300, Int.negSucc 19906935978, Int.negSucc 5605297712, Int.ofNat 31386340766, Int.negSucc 18894382326, Int.negSucc 16746470630,
    Int.ofNat 21223853525, Int.ofNat 3146004948, Int.negSucc 7496660395, Int.negSucc 8036531340, Int.ofNat 4495872512, Int.ofNat 14604262931, Int.negSucc 14679417198, Int.negSucc 4887976338,
    Int.ofNat 16028845672, Int.negSucc 8758478156, Int.negSucc 3246407341, Int.ofNat 7770129296, Int.negSucc 4874058535, Int.ofNat 275159608, Int.ofNat 2061989296, Int.negSucc 1863287707,
    Int.ofNat 752212524, Int.ofNat 25361049, Int.negSucc 256558158, Int.ofNat 204175470, Int.negSucc 99253939, Int.ofNat 31233645, Int.negSucc 3897790, Int.negSucc 2577876,
    Int.ofNat 2402665, Int.negSucc 1232795, Int.ofNat 485171, Int.negSucc 163008, Int.ofNat 46698, Int.negSucc 10648, Int.ofNat 2122, Int.negSucc 1051
],
  [
    Int.negSucc 2724214640, Int.ofNat 3599247100, Int.negSucc 3596071041, Int.ofNat 3193894572, Int.negSucc 1697684711, Int.negSucc 1538476050, Int.ofNat 6370796338, Int.negSucc 11513923445,
    Int.ofNat 14406136580, Int.negSucc 11800785449, Int.ofNat 2548280282, Int.ofNat 10161906445, Int.negSucc 20352199936, Int.ofNat 22140862089, Int.negSucc 13241482479, Int.negSucc 1859273637,
    Int.ofNat 15527370324, Int.negSucc 22205566886, Int.ofNat 17254089358, Int.negSucc 1511051062, Int.negSucc 12180219894, Int.ofNat 13265292367, Int.negSucc 7584230970, Int.ofNat 3302886327,
    Int.negSucc 123156938, Int.negSucc 1251400060, Int.ofNat 847446264, Int.negSucc 5108097739, Int.ofNat 12200398051, Int.negSucc 8759817051, Int.negSucc 6001966381, Int.ofNat 14947972475,
    Int.negSucc 8696706167, Int.negSucc 2992140616, Int.ofNat 7948445135, Int.negSucc 5102049941, Int.ofNat 288241321, Int.ofNat 2192988932, Int.negSucc 2003243181, Int.ofNat 796420402,
    Int.ofNat 76711071, Int.negSucc 328370174, Int.ofNat 246898056, Int.negSucc 111014187, Int.ofNat 27051621, Int.ofNat 3728183, Int.negSucc 8145062, Int.ofNat 5370397,
    Int.negSucc 2537098, Int.ofNat 962165, Int.negSucc 314436, Int.ofNat 92345, Int.negSucc 23873, Int.ofNat 6473, Int.negSucc 2409, Int.ofNat 922
],
  [
    Int.negSucc 32319982204, Int.negSucc 13089900788, Int.ofNat 15141621020, Int.negSucc 17524596034, Int.ofNat 18563355638, Int.negSucc 15892952998, Int.ofNat 7473621156, Int.ofNat 6751974987,
    Int.negSucc 23617036704, Int.ofNat 36337519377, Int.negSucc 36766240451, Int.ofNat 21397349989, Int.ofNat 4461138644, Int.negSucc 29326260716, Int.ofNat 41019631039, Int.negSucc 32459313282,
    Int.ofNat 7591129183, Int.ofNat 20033064073, Int.negSucc 35323243267, Int.ofNat 26399395555, Int.ofNat 5826452141, Int.negSucc 34719682379, Int.ofNat 28995341296, Int.ofNat 2296112183,
    Int.negSucc 18760164836, Int.ofNat 9483579886, Int.negSucc 2797239379, Int.ofNat 11104866486, Int.negSucc 12677436958, Int.negSucc 4365570355, Int.ofNat 20347956483, Int.negSucc 16099491428,
    Int.negSucc 984446009, Int.ofNat 11781696231, Int.negSucc 9500076851, Int.ofNat 1531526352, Int.ofNat 3471302835, Int.negSucc 3529648953, Int.ofNat 1401742336, Int.ofNat 219196714,
    Int.negSucc 660191989, Int.ofNat 456154367, Int.negSucc 170802037, Int.ofNat 13067627, Int.ofNat 31534146, Int.negSucc 27170648, Int.ofNat 14407879, Int.negSucc 5906497,
    Int.ofNat 1955642, Int.negSucc 529951, Int.ofNat 122216, Int.negSucc 22468, Int.ofNat 3226, Int.negSucc 2264, Int.ofNat 1881, Int.negSucc 314
],
  [
    Int.ofNat 36905370912, Int.ofNat 7936732260, Int.negSucc 9691334452, Int.ofNat 12129923064, Int.negSucc 14498827598, Int.ofNat 15463775826, Int.negSucc 13293662489, Int.ofNat 6854986062,
    Int.ofNat 3495709670, Int.negSucc 15199031027, Int.ofNat 23203740065, Int.negSucc 22666297623, Int.ofNat 12992061144, Int.ofNat 2032511370, Int.negSucc 15851419268, Int.ofNat 20800087669,
    Int.negSucc 14058705015, Int.ofNat 643064493, Int.ofNat 12095219181, Int.negSucc 15598456536, Int.ofNat 2646740700, Int.ofNat 15978131806, Int.negSucc 15492929752, Int.negSucc 4858235459,
    Int.ofNat 16817399530, Int.negSucc 8792956989, Int.negSucc 362975076, Int.negSucc 304371427, Int.negSucc 305476367, Int.ofNat 7722552457, Int.negSucc 11219918127, Int.ofNat 3970937358,
    Int.ofNat 6164915454, Int.negSucc 8976315538, Int.ofNat 4085238175, Int.ofNat 1754889868, Int.negSucc 3716891941, Int.ofNat 2306634606, Int.negSucc 307459604, Int.negSucc 661586889,
    Int.ofNat 664227069, Int.negSucc 333118582, Int.ofNat 72007922, Int.ofNat 35589604, Int.negSucc 48418762, Int.ofNat 31402060, Int.negSucc 15131639, Int.ofNat 5930704,
    Int.negSucc 1951285, Int.ofNat 562942, Int.negSucc 145815, Int.ofNat 31830, Int.negSucc 6802, Int.ofNat 2483, Int.negSucc 840, Int.negSucc 453
],
  [
    Int.negSucc 18695927075, Int.negSucc 2983424699, Int.ofNat 3643351712, Int.negSucc 4521455798, Int.ofNat 5348925529, Int.negSucc 5755187400, Int.ofNat 5232909328, Int.negSucc 3514950309,
    Int.ofNat 889380017, Int.ofNat 1984594641, Int.negSucc 4041036181, Int.ofNat 4129398798, Int.negSucc 2214463354, Int.negSucc 748774688, Int.ofNat 3607929240, Int.negSucc 4257868217,
    Int.ofNat 1058096216, Int.ofNat 4102027985, Int.negSucc 8049875911, Int.ofNat 8873856276, Int.negSucc 3821004581, Int.negSucc 6225544579, Int.ofNat 10820613212, Int.negSucc 3007125566,
    Int.negSucc 6473169619, Int.ofNat 4639095278, Int.ofNat 3063761891, Int.negSucc 4023249385, Int.negSucc 676148529, Int.ofNat 1825989029, Int.ofNat 1226378317, Int.negSucc 2178208222,
    Int.negSucc 471727370, Int.ofNat 2572118295, Int.negSucc 1738260170, Int.negSucc 320206784, Int.ofNat 1356468463, Int.negSucc 1041198588, Int.ofNat 261679138, Int.ofNat 247123038,
    Int.negSucc 340416946, Int.ofNat 212365160, Int.negSucc 67950546, Int.negSucc 10129223, Int.ofNat 30410955, Int.negSucc 24705701, Int.ofNat 14157113, Int.negSucc 6548983,
    Int.ofNat 2601465, Int.negSucc 919093, Int.ofNat 285709, Int.negSucc 77581, Int.ofNat 20013, Int.negSucc 5217, Int.ofNat 1106, Int.ofNat 145
],
  [
    Int.ofNat 23684730863, Int.ofNat 7249901671, Int.negSucc 8472616005, Int.ofNat 9952325760, Int.negSucc 10739852906, Int.ofNat 9626893924, Int.negSucc 5535219888, Int.negSucc 1622436462,
    Int.ofNat 10026192066, Int.negSucc 16235633629, Int.ofNat 16746072396, Int.negSucc 10100216164, Int.negSucc 1344310871, Int.ofNat 12409565166, Int.negSucc 18325722455, Int.ofNat 15942880232,
    Int.negSucc 4804133288, Int.negSucc 9677649701, Int.ofNat 18668152532, Int.negSucc 17163912181, Int.ofNat 4995393634, Int.ofNat 12401403437, Int.negSucc 20445210737, Int.ofNat 9271225783,
    Int.ofNat 7145163649, Int.negSucc 8639635562, Int.ofNat 708267512, Int.negSucc 1411735089, Int.ofNat 7726442951, Int.negSucc 4186602029, Int.negSucc 7098108938, Int.ofNat 10836300126,
    Int.negSucc 3487019279, Int.negSucc 4657353475, Int.ofNat 5954690024, Int.negSucc 2287960479, Int.negSucc 1172144759, Int.ofNat 2066148878, Int.negSucc 1180599995, Int.ofNat 104365538,
    Int.ofNat 376172054, Int.negSucc 349093993, Int.ofNat 164086495, Int.negSucc 27865612, Int.negSucc 25294745, Int.ofNat 29733467, Int.negSucc 19178004, Int.ofNat 9446636,
    Int.negSucc 3890187, Int.ofNat 1380954, Int.negSucc 426130, Int.ofNat 118327, Int.negSucc 31067, Int.ofNat 7837, Int.negSucc 1945, Int.ofNat 347
]
]

private def st_LHA_e1l2c5_fst_p5 : List (List Int) := [
  [
    Int.negSucc 28115710909, Int.negSucc 5924623233, Int.ofNat 7227352068, Int.negSucc 9129725444, Int.ofNat 10981941249, Int.negSucc 11743183801, Int.ofNat 10150614617, Int.negSucc 5276483379,
    Int.negSucc 2530435671, Int.ofNat 11078515880, Int.negSucc 16765912672, Int.ofNat 16344839173, Int.negSucc 9394687271, Int.negSucc 1096109515, Int.ofNat 10470844661, Int.negSucc 14000490810,
    Int.ofNat 9405743355, Int.ofNat 112436636, Int.negSucc 8123112420, Int.ofNat 9485549294, Int.negSucc 1601888976, Int.negSucc 10582156609, Int.ofNat 12566180875, Int.ofNat 997619620,
    Int.negSucc 12832556770, Int.ofNat 8428961999, Int.ofNat 406955206, Int.ofNat 694588412, Int.negSucc 3263743459, Int.negSucc 3888044161, Int.ofNat 11839667784, Int.negSucc 7871777549,
    Int.negSucc 3454288177, Int.ofNat 9203828762, Int.negSucc 5872319799, Int.negSucc 280007904, Int.ofNat 3381611183, Int.negSucc 2790841831, Int.ofNat 864908459, Int.ofNat 432876431,
    Int.negSucc 702675072, Int.ofNat 442608507, Int.negSucc 145437372, Int.negSucc 11631473, Int.ofNat 52121989, Int.negSucc 42017075, Int.ofNat 23330995, Int.negSucc 10434493,
    Int.ofNat 3968564, Int.negSucc 1307780, Int.ofNat 380942, Int.negSucc 102441, Int.ofNat 26195, Int.negSucc 6981, Int.ofNat 1865, Int.ofNat 250
],
  [
    Int.ofNat 3917731611, Int.negSucc 2726777304, Int.ofNat 2929560021, Int.negSucc 2892926739, Int.ofNat 2129245324, Int.negSucc 126038050, Int.negSucc 3302154836, Int.ofNat 7510627177,
    Int.negSucc 10810594362, Int.ofNat 11103966607, Int.negSucc 7372408643, Int.ofNat 743575335, Int.ofNat 6031135941, Int.negSucc 10130820813, Int.ofNat 10380473037, Int.negSucc 7767589362,
    Int.ofNat 3555184185, Int.ofNat 1462412556, Int.negSucc 5056192138, Int.ofNat 5688064898, Int.negSucc 5566401730, Int.ofNat 4495371261, Int.ofNat 2329246163, Int.negSucc 11426710051,
    Int.ofNat 10493653001, Int.ofNat 299098137, Int.negSucc 6439522497, Int.ofNat 3984233771, Int.negSucc 3351332100, Int.ofNat 6775093091, Int.negSucc 5000490649, Int.negSucc 3573603414,
    Int.ofNat 9274023693, Int.negSucc 6422592175, Int.negSucc 289941575, Int.ofNat 4169052733, Int.negSucc 3668314785, Int.ofNat 1256836332, Int.ofNat 546801112, Int.negSucc 1008618970,
    Int.ofNat 673027597, Int.negSucc 233551986, Int.negSucc 12684481, Int.ofNat 80657001, Int.negSucc 66926386, Int.ofNat 37540446, Int.negSucc 16731310, Int.ofNat 6287238,
    Int.negSucc 2034761, Int.ofNat 572832, Int.negSucc 146714, Int.ofNat 35624, Int.negSucc 7874, Int.ofNat 2053, Int.negSucc 370, Int.negSucc 748
],
  [
    Int.ofNat 17704675449, Int.ofNat 5671116566, Int.negSucc 6725812197, Int.ofNat 8085488555, Int.negSucc 9035512675, Int.ofNat 8552173694, Int.negSucc 5627671942, Int.negSucc 44890078,
    Int.ofNat 7296496247, Int.negSucc 13449876551, Int.ofNat 15606932570, Int.negSucc 12431712737, Int.ofNat 5077773137, Int.ofNat 3355776711, Int.negSucc 9730265338, Int.ofNat 12291886222,
    Int.negSucc 10224261973, Int.ofNat 4211598313, Int.ofNat 2050579642, Int.negSucc 4961825646, Int.ofNat 4788846134, Int.negSucc 2387482487, Int.negSucc 2400114307, Int.ofNat 5697402899,
    Int.negSucc 2643755050, Int.negSucc 3240502985, Int.ofNat 4966225464, Int.negSucc 3469640759, Int.ofNat 3080774225, Int.negSucc 2070211976, Int.negSucc 2302644814, Int.ofNat 6345830949,
    Int.negSucc 5248593496, Int.ofNat 410074421, Int.ofNat 3214776971, Int.negSucc 3351070541, Int.ofNat 1416460260, Int.ofNat 346714837, Int.negSucc 957681362, Int.ofNat 713706363,
    Int.negSucc 271615195, Int.negSucc 4241220, Int.ofNat 88222116, Int.negSucc 76023138, Int.ofNat 42813481, Int.negSucc 18591444, Int.ofNat 6581135, Int.negSucc 1925280,
    Int.ofNat 453048, Int.negSucc 84756, Int.ofNat 12692, Int.ofNat 1017, Int.negSucc 1581, Int.ofNat 93, Int.negSucc 153, Int.ofNat 368
],
  [
    Int.negSucc 17705441968, Int.negSucc 3932003310, Int.ofNat 4691556329, Int.negSucc 5727486472, Int.ofNat 6595119664, Int.negSucc 6640288197, Int.ofNat 5198296461, Int.negSucc 1988472897,
    Int.negSucc 2424373350, Int.ofNat 6465959368, Int.negSucc 8172038785, Int.ofNat 6498619463, Int.negSucc 2214938466, Int.negSucc 2490090889, Int.ofNat 5220821099, Int.negSucc 4636269567,
    Int.ofNat 1324789114, Int.ofNat 2453755846, Int.negSucc 4200676471, Int.ofNat 2480960422, Int.ofNat 1903742299, Int.negSucc 4859823272, Int.ofNat 2282321808, Int.ofNat 3012995077,
    Int.negSucc 3435851694, Int.negSucc 1037723407, Int.ofNat 2010324676, Int.ofNat 2456670918, Int.negSucc 4273966339, Int.negSucc 200235130, Int.ofNat 4583228053, Int.negSucc 3711257565,
    Int.ofNat 117170678, Int.ofNat 1957562029, Int.negSucc 1769815834, Int.ofNat 688135968, Int.ofNat 188515307, Int.negSucc 491566896, Int.ofNat 360778408, Int.negSucc 131993284,
    Int.ofNat 709008, Int.ofNat 35456689, Int.negSucc 32518581, Int.ofNat 21212320, Int.negSucc 11827991, Int.ofNat 6214492, Int.negSucc 3135255, Int.ofNat 1461769,
    Int.negSucc 627915, Int.ofNat 248904, Int.negSucc 85243, Int.ofNat 23893, Int.negSucc 6868, Int.ofNat 2201, Int.negSucc 368, Int.ofNat 112
],
  [
    Int.ofNat 23450367159, Int.ofNat 7511603040, Int.negSucc 8687467468, Int.ofNat 10057036461, Int.negSucc 10664155749, Int.ofNat 9257596076, Int.negSucc 4802853657, Int.negSucc 2615558890,
    Int.ofNat 11097004327, Int.negSucc 17057651429, Int.ofNat 16627329092, Int.negSucc 8460652498, Int.negSucc 4294803343, Int.ofNat 15672011376, Int.negSucc 20039782330, Int.ofNat 14235671082,
    Int.negSucc 342979384, Int.negSucc 13940057264, Int.ofNat 20690920245, Int.negSucc 15414611403, Int.negSucc 1345955852, Int.ofNat 17674433878, Int.negSucc 16359409814, Int.ofNat 211768813,
    Int.ofNat 7624039281, Int.negSucc 535097680, Int.negSucc 2593129351, Int.negSucc 5837746051, Int.ofNat 9919741115, Int.negSucc 1384524663, Int.negSucc 7692727692, Int.ofNat 7165539668,
    Int.negSucc 1216983757, Int.negSucc 2636345241, Int.ofNat 2711772447, Int.negSucc 1081108924, Int.negSucc 280997763, Int.ofNat 656847139, Int.negSucc 383589029, Int.ofNat 68381609,
    Int.ofNat 49610965, Int.negSucc 46324492, Int.ofNat 20912583, Int.negSucc 6200617, Int.ofNat 2089431, Int.negSucc 1922250, Int.ofNat 1784145, Int.negSucc 1224068,
    Int.ofNat 668991, Int.negSucc 298595, Int.ofNat 109942, Int.negSucc 36035, Int.ofNat 11616, Int.negSucc 2811, Int.ofNat 215, Int.negSucc 2
],
  [
    Int.negSucc 45367007137, Int.negSucc 13614032906, Int.ofNat 15994481277, Int.negSucc 18979149699, Int.ofNat 20898296564, Int.negSucc 19426008196, Int.ofNat 12344858245, Int.ofNat 825575401,
    Int.negSucc 17299807240, Int.ofNat 30981777103, Int.negSucc 34593557758, Int.ofNat 24247112239, Int.negSucc 3423025888, Int.negSucc 18794105089, Int.ofNat 32750368772, Int.negSucc 31243902504,
    Int.ofNat 13660598486, Int.ofNat 10657313263, Int.negSucc 27989352301, Int.ofNat 27672782653, Int.negSucc 6595875444, Int.negSucc 20983710325, Int.ofNat 27746030679, Int.negSucc 7859920691,
    Int.negSucc 10812037776, Int.ofNat 9257705864, Int.negSucc 3031654254, Int.ofNat 7208561143, Int.negSucc 10386710185, Int.ofNat 748113973, Int.ofNat 11739590458, Int.negSucc 12717353008,
    Int.ofNat 3412609002, Int.ofNat 5094737314, Int.negSucc 6470769474, Int.ofNat 2874955978, Int.ofNat 691962798, Int.negSucc 1796536241, Int.ofNat 1144460080, Int.negSucc 253585905,
    Int.negSucc 174562936, Int.ofNat 210972476, Int.negSucc 114049506, Int.ofNat 33164250, Int.ofNat 1504188, Int.negSucc 8163047, Int.ofNat 5752560, Int.negSucc 2733833,
    Int.ofNat 1026977, Int.negSucc 325939, Int.ofNat 89478, Int.negSucc 19807, Int.ofNat 2779, Int.negSucc 1091, Int.ofNat 982, Int.negSucc 357
],
  [
    Int.ofNat 52565050533, Int.ofNat 11598264361, Int.negSucc 14015646245, Int.ofNat 17414043552, Int.negSucc 20541096271, Int.ofNat 21433625824, Int.negSucc 17817629922, Int.ofNat 8333012357,
    Int.ofNat 5912657651, Int.negSucc 20740777988, Int.ofNat 29940471332, Int.negSucc 28451710692, Int.ofNat 16230027954, Int.ofNat 1614931576, Int.negSucc 17946951585, Int.ofNat 25427061073,
    Int.negSucc 19560327891, Int.ofNat 3673948110, Int.ofNat 12515569577, Int.negSucc 19018439347, Int.ofNat 9829686503, Int.ofNat 9270070988, Int.negSucc 18708056960, Int.ofNat 7109552522,
    Int.ofNat 10241926267, Int.negSucc 13153134343, Int.ofNat 5168434266, Int.negSucc 1327452393, Int.ofNat 1754412671, Int.ofNat 2745346993, Int.negSucc 10108995493, Int.ofNat 9876908655,
    Int.negSucc 881484933, Int.negSucc 7074448263, Int.ofNat 7109435382, Int.negSucc 2060992932, Int.negSucc 1949110822, Int.ofNat 2595908841, Int.negSucc 1330472041, Int.ofNat 83129225,
    Int.ofNat 420012258, Int.negSucc 376822225, Int.ofNat 178283605, Int.negSucc 36792859, Int.negSucc 18093694, Int.ofNat 24403349, Int.negSucc 15940180, Int.ofNat 7792916,
    Int.negSucc 3161128, Int.ofNat 1106963, Int.negSucc 340490, Int.ofNat 92539, Int.negSucc 23202, Int.ofNat 6875, Int.negSucc 1925, Int.negSucc 32
],
  [
    Int.negSucc 24168801106, Int.negSucc 712082137, Int.ofNat 1330627704, Int.negSucc 2606499734, Int.ofNat 4706649001, Int.negSucc 7581322874, Int.ofNat 10676229305, Int.negSucc 12757445087,
    Int.ofNat 12240510403, Int.negSucc 7940578592, Int.ofNat 94233783, Int.ofNat 8933798124, Int.negSucc 15547292945, Int.ofNat 16863012270, Int.negSucc 11939208931, Int.ofNat 2620858423,
    Int.ofNat 6544139016, Int.negSucc 11149882777, Int.ofNat 9681543359, Int.negSucc 3424886639, Int.negSucc 3505894273, Int.ofNat 5512053879, Int.negSucc 2248635249, Int.ofNat 868955719,
    Int.negSucc 4867804825, Int.ofNat 6853645691, Int.negSucc 865115473, Int.negSucc 6678654766, Int.ofNat 7724019300, Int.negSucc 4454849061, Int.ofNat 1968332022, Int.ofNat 450007615,
    Int.negSucc 3917473092, Int.ofNat 5272537327, Int.negSucc 2629564674, Int.negSucc 1108460510, Int.ofNat 2631593526, Int.negSucc 1848187417, Int.ofNat 460165836, Int.ofNat 377621008,
    Int.negSucc 530868092, Int.ofNat 337630332, Int.negSucc 117601658, Int.negSucc 3273123, Int.ofNat 37808020, Int.negSucc 32719213, Int.ofNat 19191187, Int.negSucc 9042742,
    Int.ofNat 3630670, Int.negSucc 1273938, Int.ofNat 397956, Int.negSucc 112049, Int.ofNat 30039, Int.negSucc 8220, Int.ofNat 1400, Int.ofNat 376
]
]

private def st_LHA_e1l2c5_fst_p6 : List (List Int) := [
  [
    Int.negSucc 19384020629, Int.negSucc 9553123405, Int.ofNat 11035734573, Int.negSucc 12677685707, Int.ofNat 13167414418, Int.negSucc 10793986098, Int.ofNat 4122952808, Int.ofNat 6721578491,
    Int.negSucc 19004361704, Int.ofNat 27654333074, Int.negSucc 27393394396, Int.ofNat 16352182098, Int.ofNat 1617401933, Int.negSucc 18937421616, Int.ofNat 28363191123, Int.negSucc 25611807372,
    Int.ofNat 11644955677, Int.ofNat 6411100699, Int.negSucc 18943889167, Int.ofNat 18766692895, Int.negSucc 5238554948, Int.negSucc 11322405739, Int.ofNat 15811434516, Int.negSucc 6834933108,
    Int.negSucc 1567723834, Int.ofNat 2608330257, Int.negSucc 4153775871, Int.ofNat 9356419368, Int.negSucc 10003610877, Int.ofNat 2536488005, Int.ofNat 5928752283, Int.negSucc 8671462179,
    Int.ofNat 5779112382, Int.negSucc 819512888, Int.negSucc 2775831161, Int.ofNat 3386648785, Int.negSucc 1870200459, Int.ofNat 180125658, Int.ofNat 617419009, Int.negSucc 642011105,
    Int.ofNat 373642260, Int.negSucc 124996898, Int.negSucc 7432763, Int.ofNat 46062602, Int.negSucc 40978506, Int.ofNat 25547658, Int.negSucc 13024872, Int.ofNat 5722527,
    Int.negSucc 2217519, Int.ofNat 771514, Int.negSucc 243212, Int.ofNat 69181, Int.negSucc 19585, Int.ofNat 5158, Int.negSucc 481, Int.negSucc 353
],
  [
    Int.ofNat 44656899660, Int.ofNat 12018632772, Int.negSucc 14304083058, Int.ofNat 17350660331, Int.negSucc 19737863997, Int.ofNat 19386791103, Int.negSucc 14139168166, Int.ofNat 3114024089,
    Int.ofNat 11779657902, Int.negSucc 25534263714, Int.ofNat 31754601864, Int.negSucc 26363433791, Int.ofNat 10973969661, Int.ofNat 7911844892, Int.negSucc 22658151279, Int.ofNat 26945291442,
    Int.negSucc 18388219567, Int.ofNat 1623920400, Int.ofNat 13684687295, Int.negSucc 18385783124, Int.ofNat 8658744001, Int.ofNat 8022736272, Int.negSucc 15246569254, Int.ofNat 6661523412,
    Int.ofNat 4800118115, Int.negSucc 7119906973, Int.ofNat 5074497288, Int.negSucc 5968723921, Int.ofNat 5817732038, Int.ofNat 470825122, Int.negSucc 8135165081, Int.ofNat 9392853252,
    Int.negSucc 3784957076, Int.negSucc 2657410281, Int.ofNat 4933140440, Int.negSucc 3138668870, Int.ofNat 395036370, Int.ofNat 1030520083, Int.negSucc 1035363636, Int.ofNat 508488202,
    Int.negSucc 90372975, Int.negSucc 76695059, Int.ofNat 88935086, Int.negSucc 54924529, Int.ofNat 25490985, Int.negSucc 9827932, Int.ofNat 3340698, Int.negSucc 1050490,
    Int.ofNat 326931, Int.negSucc 109410, Int.ofNat 34117, Int.negSucc 10349, Int.ofNat 5050, Int.negSucc 776, Int.negSucc 643, Int.ofNat 57
],
  [
    Int.negSucc 40769663961, Int.negSucc 7822873390, Int.ofNat 9514472248, Int.negSucc 11997103468, Int.ofNat 14476918662, Int.negSucc 15650904030, Int.ofNat 13959122643, Int.negSucc 8320402715,
    Int.negSucc 822849997, Int.ofNat 10975642882, Int.negSucc 18207695447, Int.ofNat 19114024392, Int.negSucc 13163849044, Int.ofNat 2988970218, Int.ofNat 7352675226, Int.negSucc 13519096501,
    Int.ofNat 12392669630, Int.negSucc 4869300356, Int.negSucc 4201297852, Int.ofNat 9129787531, Int.negSucc 6197362597, Int.negSucc 2345598237, Int.ofNat 7379292938, Int.negSucc 3117913492,
    Int.negSucc 4190892474, Int.ofNat 5712884379, Int.negSucc 2635964925, Int.ofNat 982760082, Int.negSucc 654384659, Int.negSucc 1914845173, Int.ofNat 5376876557, Int.negSucc 5096638821,
    Int.ofNat 682099862, Int.ofNat 3359691262, Int.negSucc 3696845670, Int.ofNat 1410240467, Int.ofNat 658103044, Int.negSucc 1214087729, Int.ofNat 760539122, Int.negSucc 180825246,
    Int.negSucc 114443080, Int.ofNat 152645861, Int.negSucc 91505381, Int.ofNat 33694468, Int.negSucc 5059445, Int.negSucc 3246377, Int.ofNat 3406689, Int.negSucc 1919047,
    Int.ofNat 812986, Int.negSucc 286898, Int.ofNat 92182, Int.negSucc 24255, Int.ofNat 5259, Int.negSucc 2652, Int.ofNat 442, Int.ofNat 476
],
  [
    Int.ofNat 20817630467, Int.ofNat 2166607143, Int.negSucc 2787923203, Int.ofNat 3846217809, Int.negSucc 5230282125, Int.ofNat 6626938043, Int.negSucc 7500163145, Int.ofNat 7187557790,
    Int.negSucc 5213567274, Int.ofNat 1668191076, Int.ofNat 2587121060, Int.negSucc 6116445745, Int.ofNat 7648361988, Int.negSucc 6721862246, Int.ofNat 3722981779, Int.ofNat 81723601,
    Int.negSucc 2807252476, Int.ofNat 3246381277, Int.negSucc 1676061923, Int.negSucc 637287148, Int.ofNat 1897074502, Int.negSucc 989758857, Int.negSucc 548244447, Int.ofNat 52050947,
    Int.ofNat 1947770269, Int.negSucc 2189842022, Int.negSucc 37463099, Int.ofNat 1939518055, Int.negSucc 1976862514, Int.ofNat 1567402726, Int.negSucc 1513186340, Int.ofNat 657980488,
    Int.ofNat 1160756187, Int.negSucc 2166407172, Int.ofNat 1371485851, Int.ofNat 119861300, Int.negSucc 897625991, Int.ofNat 753040938, Int.negSucc 269364967, Int.negSucc 73294289,
    Int.ofNat 169259970, Int.negSucc 122342659, Int.ofNat 50740924, Int.negSucc 7024282, Int.negSucc 7978834, Int.ofNat 8580341, Int.negSucc 5336417, Int.ofNat 2550434,
    Int.negSucc 1016067, Int.ofNat 360629, Int.negSucc 114913, Int.ofNat 29885, Int.negSucc 8507, Int.ofNat 2849, Int.ofNat 388, Int.negSucc 245
],
  [
    Int.negSucc 2178154774, Int.ofNat 1378390639, Int.negSucc 1518443143, Int.ofNat 1598727846, Int.negSucc 1370868418, Int.ofNat 551785487, Int.ofNat 1034853644, Int.negSucc 3236531806,
    Int.ofNat 5409984896, Int.negSucc 6540221103, Int.ofNat 5711228257, Int.negSucc 2781671377, Int.negSucc 1292676949, Int.ofNat 4937181350, Int.negSucc 6742103693, Int.ofNat 5999614506,
    Int.negSucc 3099508495, Int.negSucc 500216728, Int.ofNat 3011260839, Int.negSucc 3155410073, Int.ofNat 977279834, Int.ofNat 1603605278, Int.negSucc 2293682852, Int.ofNat 1175078849,
    Int.negSucc 173159706, Int.negSucc 274148435, Int.ofNat 1235480862, Int.negSucc 2351318877, Int.ofNat 2125004425, Int.negSucc 606395390, Int.negSucc 838781002, Int.ofNat 1506703246,
    Int.negSucc 1431763085, Int.ofNat 717077958, Int.ofNat 227804418, Int.negSucc 746984500, Int.ofNat 633144158, Int.negSucc 236491105, Int.negSucc 63792580, Int.ofNat 160843628,
    Int.negSucc 127224799, Int.ofNat 59624383, Int.negSucc 11402427, Int.negSucc 8526530, Int.ofNat 11194978, Int.negSucc 7858468, Int.ofNat 4207941, Int.negSucc 1871856,
    Int.ofNat 734118, Int.negSucc 263188, Int.ofNat 79132, Int.negSucc 19777, Int.ofNat 6923, Int.negSucc 1579, Int.negSucc 341, Int.negSucc 298
],
  [
    Int.negSucc 7357859696, Int.negSucc 2361373872, Int.ofNat 2773276728, Int.negSucc 3327477016, Int.ofNat 3727442781, Int.negSucc 3546149133, Int.ofNat 2368118513, Int.negSucc 52008323,
    Int.negSucc 2975758121, Int.ofNat 5669760915, Int.negSucc 6743524731, Int.ofNat 5429641104, Int.negSucc 2116566491, Int.negSucc 1846878402, Int.ofNat 4911366498, Int.negSucc 5846183352,
    Int.ofNat 4226641110, Int.negSucc 941190739, Int.negSucc 2170356044, Int.ofNat 3325340924, Int.negSucc 1800248505, Int.negSucc 1020440947, Int.ofNat 2324236744, Int.negSucc 1144227382,
    Int.negSucc 500445891, Int.ofNat 1009455358, Int.negSucc 1147981753, Int.ofNat 1539650972, Int.negSucc 1278671051, Int.negSucc 56039691, Int.ofNat 1404807683, Int.negSucc 1697033189,
    Int.ofNat 939825783, Int.ofNat 121776515, Int.negSucc 742369186, Int.ofNat 692451530, Int.negSucc 287967698, Int.negSucc 51085167, Int.ofNat 167850787, Int.negSucc 135220019,
    Int.ofNat 64618815, Int.negSucc 13751945, Int.negSucc 8114632, Int.ofNat 11754885, Int.negSucc 8680133, Int.ofNat 4936620, Int.negSucc 2361143, Int.ofNat 996654,
    Int.negSucc 389661, Int.ofNat 133328, Int.negSucc 34729, Int.ofNat 11129, Int.negSucc 5243, Int.ofNat 93, Int.ofNat 243, Int.ofNat 498
],
  [
    Int.ofNat 8490136360, Int.ofNat 1873461827, Int.negSucc 2239858965, Int.ofNat 2768684015, Int.negSucc 3258409525, Int.ofNat 3387444891, Int.negSucc 2803856868, Int.ofNat 1313256794,
    Int.ofNat 890856702, Int.negSucc 3138537843, Int.ofNat 4491525985, Int.negSucc 4254242562, Int.ofNat 2481078639, Int.ofNat 55936997, Int.negSucc 2344193616, Int.ofNat 3451325587,
    Int.negSucc 2850245224, Int.ofNat 909658944, Int.ofNat 1203309741, Int.negSucc 2210405108, Int.ofNat 1417034834, Int.ofNat 467612372, Int.negSucc 1505201606, Int.ofNat 766895541,
    Int.ofNat 441001795, Int.negSucc 772132144, Int.ofNat 634456394, Int.negSucc 702258007, Int.ofNat 555675048, Int.ofNat 216653290, Int.negSucc 1033460941, Int.ofNat 1110483407,
    Int.negSucc 440371205, Int.negSucc 324567445, Int.ofNat 617784255, Int.negSucc 418343282, Int.ofNat 77794437, Int.ofNat 118838177, Int.negSucc 137979586, Int.ofNat 78580879,
    Int.negSucc 22562723, Int.negSucc 4986853, Int.ofNat 11171456, Int.negSucc 8668841, Int.ofNat 4963190, Int.negSucc 2390769, Int.ofNat 1021785, Int.negSucc 411205,
    Int.ofNat 154199, Int.negSucc 43449, Int.ofNat 11310, Int.negSucc 7897, Int.ofNat 2278, Int.ofNat 1113, Int.ofNat 315, Int.negSucc 413
],
  [
    Int.negSucc 6738077371, Int.negSucc 1250257933, Int.ofNat 1521693191, Int.negSucc 1910747363, Int.ofNat 2297000758, Int.negSucc 2478111170, Int.ofNat 2211326736, Int.negSucc 1339059190,
    Int.negSucc 54765867, Int.ofNat 1574749585, Int.negSucc 2626431911, Int.ofNat 2727094496, Int.negSucc 1840571113, Int.ofNat 389347941, Int.ofNat 1027503225, Int.negSucc 1819271643,
    Int.ofNat 1592460544, Int.negSucc 497519262, Int.negSucc 775216270, Int.ofNat 1420239437, Int.negSucc 954764857, Int.negSucc 248530694, Int.ofNat 978336413, Int.negSucc 558090188,
    Int.negSucc 237603276, Int.ofNat 468909057, Int.negSucc 320428268, Int.ofNat 304248986, Int.negSucc 249317817, Int.negSucc 160854625, Int.ofNat 639485559, Int.negSucc 664747681,
    Int.ofNat 203373970, Int.ofNat 284719656, Int.negSucc 416456407, Int.ofNat 230511792, Int.ofNat 1186829, Int.negSucc 105114876, Int.ofNat 91438206, Int.negSucc 40475407,
    Int.ofNat 3993817, Int.ofNat 9097459, Int.negSucc 8902065, Int.ofNat 5274197, Int.negSucc 2426893, Int.ofNat 937678, Int.negSucc 327687, Int.ofNat 113900,
    Int.negSucc 31243, Int.ofNat 4522, Int.negSucc 6467, Int.ofNat 4771, Int.ofNat 1474, Int.negSucc 951, Int.negSucc 1051, Int.ofNat 26
]
]

def st_LHA_e1l2c5_fst_M : List (List Int) := st_LHA_e1l2c5_fst_p0 ++ st_LHA_e1l2c5_fst_p1 ++ st_LHA_e1l2c5_fst_p2 ++ st_LHA_e1l2c5_fst_p3 ++ st_LHA_e1l2c5_fst_p4 ++ st_LHA_e1l2c5_fst_p5 ++ st_LHA_e1l2c5_fst_p6
def st_LHA_e1l2c5_fst : List (List Int) × Nat := (st_LHA_e1l2c5_fst_M, 161866474393768)

def st_LHA_e1l2c5_snd : List Int × Nat := (
[
  Int.negSucc 1778443018, Int.ofNat 1259692780, Int.ofNat 5477356127, Int.negSucc 5069375518, Int.negSucc 14939499982, Int.negSucc 11125385082, Int.ofNat 13227078152, Int.ofNat 21563999109,
  Int.ofNat 3788833200, Int.negSucc 24309813894, Int.negSucc 24475358725, Int.ofNat 440724772, Int.ofNat 22008868603, Int.ofNat 12267958724, Int.negSucc 5812222629, Int.negSucc 19258035822,
  Int.ofNat 615120038, Int.ofNat 17874084991, Int.negSucc 3068392884, Int.ofNat 15874860897, Int.negSucc 31654429769, Int.ofNat 15795393541, Int.ofNat 6546364246, Int.negSucc 6840754994,
  Int.ofNat 1953105930, Int.negSucc 21732902997, Int.ofNat 9473716378, Int.ofNat 7521614977, Int.ofNat 27794190793, Int.negSucc 24145993940, Int.negSucc 9725525985, Int.negSucc 9626168603,
  Int.ofNat 21430231084, Int.negSucc 5403672087, Int.ofNat 12050899684, Int.negSucc 940669485, Int.negSucc 38471089861, Int.ofNat 40554751500, Int.negSucc 20066022145, Int.ofNat 27083206499,
  Int.negSucc 30854238597, Int.ofNat 2608394338, Int.ofNat 20347384254, Int.negSucc 19535864113, Int.ofNat 26983052644, Int.negSucc 51733553587, Int.ofNat 57937271349, Int.negSucc 24438316395,
  Int.negSucc 23874537402, Int.ofNat 50254605421, Int.negSucc 44389453889, Int.ofNat 21801461827, Int.negSucc 1518595566, Int.negSucc 8466297844, Int.ofNat 9363676393, Int.negSucc 7315054968
],
  52887137167513
)

def st_LHA_e1l2c5 : (List (List Int) × Nat) × (List Int × Nat) := (st_LHA_e1l2c5_fst, st_LHA_e1l2c5_snd)
private def e1a_LHA_5_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 30991241295705549, Int.ofNat 13362308805063222, Int.negSucc 14819427884486948, Int.ofNat 16009241654231317, Int.negSucc 15264644617965288, Int.ofNat 10830236911695097, Int.negSucc 1856642243585734, Int.negSucc 10247758347966415,
    Int.ofNat 21325991614352804, Int.negSucc 25683114033475343, Int.ofNat 19025895248675718, Int.negSucc 2830611032050972, Int.negSucc 14296729906934615, Int.ofNat 22658086221501083, Int.negSucc 18016676652290044, Int.ofNat 2610657497537350,
    Int.ofNat 14139067604206688, Int.negSucc 19543852147359091, Int.ofNat 9543440194932491, Int.ofNat 10338829679783843, Int.negSucc 30401764043241097, Int.ofNat 28751429445630697, Int.ofNat 11635015711168896, Int.negSucc 54270045829465300,
    Int.ofNat 35530303133596295, Int.ofNat 31450034765688055, Int.negSucc 57448776674526385, Int.ofNat 9915942254921665, Int.ofNat 40812664946439175, Int.negSucc 33210115382473541, Int.negSucc 7355957622640093, Int.ofNat 26197071554083611,
    Int.negSucc 13065721306085536, Int.negSucc 5675924154279259, Int.ofNat 10867199751293798, Int.negSucc 4993288378221130, Int.negSucc 1506159497035570, Int.ofNat 3383010492346812, Int.negSucc 1917407120538155, Int.ofNat 125930529881293,
    Int.ofNat 606981479349523, Int.negSucc 521083438131057, Int.ofNat 223992498387928, Int.negSucc 26406990255541, Int.negSucc 40827759734599, Int.ofNat 40468921380511, Int.negSucc 23674413260550, Int.ofNat 10648456325689,
    Int.negSucc 3966756816115, Int.ofNat 1263576546563, Int.negSucc 350289622455, Int.ofNat 85208806210, Int.negSucc 18416943650, Int.ofNat 3216593116, Int.ofNat 675188815, Int.negSucc 1271201835
],
  [
    Int.negSucc 64133026424326812, Int.negSucc 26371461932697084, Int.ofNat 29323527790480614, Int.negSucc 31807545845193521, Int.ofNat 30515329079595019, Int.negSucc 21915206900985731, Int.ofNat 4217742046747237, Int.ofNat 19890460380562883,
    Int.negSucc 42158407906723378, Int.ofNat 51059713748180162, Int.negSucc 37619234866345991, Int.ofNat 4317471962636235, Int.ofNat 31700908300266060, Int.negSucc 50207175886452066, Int.ofNat 41162131298569234, Int.negSucc 7699164547859234,
    Int.negSucc 31329212175189824, Int.ofNat 48514848105702785, Int.negSucc 32210766519132816, Int.negSucc 9540830737528947, Int.ofNat 57756150195676042, Int.negSucc 65734615017933750, Int.negSucc 6663658670167830, Int.ofNat 93343599169276632,
    Int.negSucc 68165529460779918, Int.negSucc 51695747026222880, Int.ofNat 99925369811674774, Int.negSucc 13484887606608037, Int.negSucc 76860952772407945, Int.ofNat 57967273513883444, Int.ofNat 19190419594058770, Int.negSucc 51590387868431639,
    Int.ofNat 23309420983581174, Int.ofNat 13201234241605295, Int.negSucc 22005549219777160, Int.ofNat 9519217214079913, Int.ofNat 3418494766427136, Int.negSucc 6890153234865164, Int.ofNat 3802791965969668, Int.negSucc 206206239751800,
    Int.negSucc 1227215773596512, Int.ofNat 1034997852208947, Int.negSucc 438370372547340, Int.ofNat 47629583007799, Int.ofNat 83025843539246, Int.negSucc 80705163072379, Int.ofNat 46860869456768, Int.negSucc 20973063115120,
    Int.ofNat 7780518806648, Int.negSucc 2468338119376, Int.ofNat 681151423316, Int.negSucc 164991076274, Int.ofNat 36100956202, Int.negSucc 7269053608, Int.negSucc 245392146, Int.ofNat 1957778331
],
  [
    Int.ofNat 68774680033454185, Int.ofNat 25311293188609022, Int.negSucc 28367701537896328, Int.ofNat 31150644965411288, Int.negSucc 30435565395635839, Int.ofNat 22637465655270813, Int.negSucc 5696839773480464, Int.negSucc 18117099386032897,
    Int.ofNat 40818646129101741, Int.negSucc 50591131932783542, Int.ofNat 37392840575903801, Int.negSucc 2244273940754737, Int.negSucc 38225674385292671, Int.ofNat 61867214551692244, Int.negSucc 54532595101630934, Int.ofNat 15499501967994273,
    Int.ofNat 36937606776110612, Int.negSucc 70610003410089749, Int.ofNat 64817930730522262, Int.negSucc 19419633129378021, Int.negSucc 48434257039124838, Int.ofNat 85343388919219148, Int.negSucc 35596931895914180, Int.negSucc 53578477213259132,
    Int.ofNat 60233704420514192, Int.ofNat 22247086513555291, Int.negSucc 60489425342032584, Int.negSucc 2703544743085530, Int.ofNat 63463199663147713, Int.negSucc 35370403026150126, Int.negSucc 30495136628393178, Int.ofNat 48709722726376885,
    Int.negSucc 15497761010493249, Int.negSucc 17945156525802721, Int.ofNat 22393168183643914, Int.negSucc 8062490756374733, Int.negSucc 4536208456582884, Int.ofNat 7165659900372895, Int.negSucc 3659040638992080, Int.ofNat 55738117184743,
    Int.ofNat 1268175031554442, Int.negSucc 1013051268355450, Int.ofNat 409716281464209, Int.negSucc 32515581617066, Int.negSucc 86845274040723, Int.ofNat 79901045819198, Int.negSucc 45384918028344, Int.ofNat 20014542785230,
    Int.negSucc 7333578664264, Int.ofNat 2298501941777, Int.negSucc 625672993916, Int.ofNat 149584740312, Int.negSucc 33833375911, Int.ofNat 9283514248, Int.negSucc 2541058800, Int.negSucc 476618095
],
  [
    Int.negSucc 71770857040310179, Int.negSucc 23551289892092776, Int.ofNat 26750074402347880, Int.negSucc 29982122176822456, Int.ofNat 30180736207246361, Int.negSucc 23705941654541023, Int.ofNat 8068932333010678, Int.ofNat 15214739093770748,
    Int.negSucc 38809109819897991, Int.ofNat 50767940310217949, Int.negSucc 39606544271341809, Int.ofNat 3867193467649589, Int.ofNat 41504180185874323, Int.negSucc 72791229641774112, Int.ofNat 70756978742614206, Int.negSucc 28897844213340916,
    Int.negSucc 36948873013634119, Int.ofNat 90406088312809674, Int.negSucc 100105504945601846, Int.ofNat 54813748238106353, Int.ofNat 32803602657128632, Int.negSucc 103865803239387821, Int.ofNat 84540059840947642, Int.ofNat 4041700232524681,
    Int.negSucc 49186225547889706, Int.ofNat 14742089887915769, Int.ofNat 10633019407783950, Int.ofNat 21572459159410408, Int.negSucc 43962390656047776, Int.ofNat 5831876205034449, Int.ofNat 43250445304298928, Int.negSucc 42741956025937561,
    Int.ofNat 4509294048498383, Int.ofNat 23511968984236216, Int.negSucc 21874583252912542, Int.ofNat 5547616537636480, Int.ofNat 6072671920025541, Int.negSucc 7342941188203423, Int.ofNat 3293271401300988, Int.ofNat 223355394614965,
    Int.negSucc 1334334679911561, Int.ofNat 973404938184323, Int.negSucc 362296635828323, Int.ofNat 8731087143091, Int.ofNat 92273515586672, Int.negSucc 78230390329519, Int.ofNat 42896072361199, Int.negSucc 18463540837145,
    Int.ofNat 6627886217005, Int.negSucc 2036070391060, Int.ofNat 541950453197, Int.negSucc 126711809369, Int.ofNat 29972192768, Int.negSucc 11267397085, Int.ofNat 5666932079, Int.negSucc 1208752506
],
  [
    Int.ofNat 69581340588281310, Int.ofNat 21125691316125434, Int.negSucc 24459020132855785, Int.ofNat 28214228722139973, Int.negSucc 29580716021439389, Int.ofNat 24919769871953913, Int.negSucc 11222117249382105, Int.negSucc 11084777816233955,
    Int.ofNat 35868661156703728, Int.negSucc 51604085605326830, Int.ofNat 45472136950323141, Int.negSucc 12721203400435556, Int.negSucc 35146672227767484, Int.ofNat 74791718760397319, Int.negSucc 82898115026364586, Int.ofNat 46359988939705593,
    Int.ofNat 24380777446428186, Int.negSucc 92774061873796742, Int.ofNat 119768475386951326, Int.negSucc 83230618948968955, Int.negSucc 12065537763587725, Int.ofNat 108243162883357377, Int.negSucc 118896564212170597, Int.ofNat 38125577109611161,
    Int.ofNat 37293516256559085, Int.negSucc 46532830339234158, Int.ofNat 33042009314577502, Int.negSucc 35092308354009485, Int.ofNat 22045110888335768, Int.ofNat 21772242974741968, Int.negSucc 51361453283801264, Int.ofNat 33066143973145372,
    Int.ofNat 7117996971699617, Int.negSucc 27431693566051634, Int.ofNat 19449390864887594, Int.negSucc 2102411937130168, Int.negSucc 7585273406098262, Int.ofNat 7127630753614678, Int.negSucc 2612185949280686, Int.negSucc 627542880311934,
    Int.ofNat 1407196641982384, Int.negSucc 908122826420991, Int.ofNat 296262155959951, Int.ofNat 21662039431137, Int.negSucc 97998533508502, Int.ofNat 75273605942818, Int.negSucc 39383365190432, Int.ofNat 16396199903103,
    Int.negSucc 5720387795360, Int.ofNat 1709197137240, Int.negSucc 441166106374, Int.ofNat 99824398613, Int.negSucc 24609933022, Int.ofNat 11920800996, Int.negSucc 7665775398, Int.ofNat 2345924752
],
  [
    Int.negSucc 61703005107476236, Int.negSucc 18124542386878983, Int.ofNat 21524253089525678, Int.negSucc 25768276639577887, Int.ofNat 28421504387130877, Int.negSucc 25979055671656759, Int.ofNat 14950155280996468, Int.ofNat 5542877176359990,
    Int.negSucc 31152153450971394, Int.ofNat 51623491503997706, Int.negSucc 53488704463598333, Int.ofNat 28468140047571093, Int.ofNat 17099115016315468, Int.negSucc 63130646148101399, Int.ofNat 84953694119722199, Int.negSucc 63586484476357819,
    Int.ofNat 1334564315873999, Int.ofNat 70966750868917840, Int.negSucc 112929577130325683, Int.ofNat 94749680326035534, Int.negSucc 10626856070726249, Int.negSucc 91750270559108609, Int.ofNat 124809331281219236, Int.negSucc 60628730725051159,
    Int.negSucc 26341227712734579, Int.ofNat 63437758759721048, Int.negSucc 58063032347257828, Int.ofNat 38033647124382364, Int.negSucc 1765336264755616, Int.negSucc 40126130279753628, Int.ofNat 50766558610989108, Int.negSucc 20292988083324006,
    Int.negSucc 16766112037603964, Int.ofNat 27844540206329238, Int.negSucc 14772157947140960, Int.negSucc 1793482725075942, Int.ofNat 8578806034222277, Int.negSucc 6313824254560029, Int.ofNat 1620120517267084, Int.ofNat 1096141779337692,
    Int.negSucc 1446978037416803, Int.ofNat 805389500769671, Int.negSucc 212726684662316, Int.negSucc 55549802444125, Int.ofNat 102321747177846, Int.negSucc 70582244336874, Int.ofNat 34890687825589, Int.negSucc 13929888282880,
    Int.ofNat 4685930500354, Int.negSucc 1351459187291, Int.ofNat 335668761830, Int.negSucc 72644010207, Int.ofNat 18218880284, Int.negSucc 10526946033, Int.ofNat 7620453817, Int.negSucc 2467937994
],
  [
    Int.ofNat 50929869409414830, Int.ofNat 14715007456748399, Int.negSucc 18050119345318451, Int.ofNat 22618887865507503, Int.negSucc 26482217035698234, Int.ofNat 26469982470797978, Int.negSucc 18816136710139907, Int.ofNat 1359811762814553,
    Int.ofNat 23726967640458030, Int.negSucc 48370159661950667, Int.ofNat 59622048152860538, Int.negSucc 46317423234443070, Int.ofNat 8764407468006322, Int.ofNat 38895256521816971, Int.negSucc 74166003776343227, Int.ofNat 74526987898321063,
    Int.negSucc 33076170914362296, Int.negSucc 30225808542677670, Int.ofNat 80823371716394186, Int.negSucc 86521868269777148, Int.ofNat 30603513181383284, Int.ofNat 57311030945561485, Int.negSucc 101270262071990318, Int.ofNat 60313206624321359,
    Int.ofNat 17204823421882948, Int.negSucc 62195639380832019, Int.ofNat 60376025276140369, Int.negSucc 30025110937714210, Int.negSucc 13427292588717051, Int.ofNat 45820831024148496, Int.negSucc 41081269442663500, Int.ofNat 6445675879776986,
    Int.ofNat 22442440241808422, Int.negSucc 24210359408558038, Int.ofNat 8446405012748427, Int.ofNat 5354310792314838, Int.negSucc 8654516487232163, Int.ofNat 4887839105382123, Int.negSucc 453260390078720, Int.negSucc 1514704917061571,
    Int.ofNat 1403676369726524, Int.negSucc 656483808328988, Int.ofNat 116233715872663, Int.ofNat 88419295420010, Int.negSucc 103327401699725, Int.ofNat 63815221455373, Int.negSucc 29560925697754, Int.ofNat 11225447682291,
    Int.negSucc 3611711213608, Int.ofNat 997814958336, Int.negSucc 236801505794, Int.ofNat 48302451965, Int.negSucc 11588489302, Int.ofNat 7276207579, Int.negSucc 5565376007, Int.ofNat 1600731166
],
  [
    Int.negSucc 41394121803569607, Int.negSucc 11149014603242186, Int.ofNat 14240527458251828, Int.negSucc 18846213453733502, Int.ofNat 23609285826752216, Int.negSucc 25916905292280517, Int.ofNat 22076079110999623, Int.negSucc 8957515249693814,
    Int.negSucc 13458181040737541, Int.ofNat 39931853557735045, Int.negSucc 59388023543750964, Int.ofNat 59274040900859925, Int.negSucc 34379127860522016, Int.negSucc 8500988322079536, Int.ofNat 52205604915257556, Int.negSucc 74100636756013352,
    Int.ofNat 59501420604606154, Int.negSucc 15266213091461019, Int.negSucc 35199231724420146, Int.ofNat 63011774361718019, Int.negSucc 43264777274405496, Int.negSucc 15679498551974046, Int.ofNat 59028597623644573, Int.negSucc 42882174353610798,
    Int.negSucc 9961117815538627, Int.ofNat 46318683174969564, Int.negSucc 44569870434927399, Int.ofNat 15138437160348421, Int.ofNat 21567243954543995, Int.negSucc 39949866811486579, Int.ofNat 25444317193660974, Int.ofNat 5684219823811675,
    Int.negSucc 23326156641655137, Int.ofNat 17434422664771319, Int.negSucc 1824842117773484, Int.negSucc 7749496536475067, Int.ofNat 7662113545574714, Int.negSucc 3055650915660480, Int.negSucc 655215073820350, Int.ofNat 1755776829691862,
    Int.negSucc 1241613914642188, Int.ofNat 465375618325143, Int.negSucc 16850895445073, Int.negSucc 114545803003194, Int.ofNat 99271499860705, Int.negSucc 54916294104212, Int.ofNat 23675438054492, Int.negSucc 8482865038961,
    Int.ofNat 2587964150193, Int.negSucc 679305227495, Int.ofNat 153087857634, Int.negSucc 28901867784, Int.ofNat 5683795662, Int.negSucc 3146040758, Int.ofNat 2357050351, Int.negSucc 183778920
]
]

private def e1a_LHA_5_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 35894439978188509, Int.ofNat 7736850073273362, Int.negSucc 10396051805361685, Int.ofNat 14676720836875017, Int.negSucc 19819061328282584, Int.ofNat 23939443725483598, Int.negSucc 23814525095818966, Int.ofNat 15893674317955597,
    Int.ofNat 1613237758956496, Int.negSucc 26447049868009648, Int.ofNat 50509369657432205, Int.negSucc 61807657847836147, Int.ofNat 51448697394657562, Int.negSucc 19288037873200448, Int.negSucc 24608296844235513, Int.ofNat 60995190705260743,
    Int.negSucc 71000088536179187, Int.ofNat 49871266697735616, Int.negSucc 8081522072072794, Int.negSucc 33201020516196558, Int.ofNat 46004827994876731, Int.negSucc 20100704495913999, Int.negSucc 14303637747765061, Int.ofNat 18841970192873060,
    Int.ofNat 4330523229936780, Int.negSucc 23636203626344949, Int.ofNat 20488840613571317, Int.ofNat 504456918653253, Int.negSucc 22628868441819818, Int.ofNat 26934153086794170, Int.negSucc 8828032517865616, Int.negSucc 13665001880531911,
    Int.ofNat 19946701004755387, Int.negSucc 9401941599438844, Int.negSucc 3564578337983329, Int.ofNat 8448976888660463, Int.negSucc 5778735969778830, Int.ofNat 1177441221913992, Int.ofNat 1463931560024689, Int.negSucc 1736335374771197,
    Int.ofNat 963145625724018, Int.negSucc 254008419793384, Int.negSucc 70548645781946, Int.ofNat 128273792832703, Int.negSucc 89219813085905, Int.ofNat 44289972842677, Int.negSucc 17661314822394, Int.ofNat 5920500308493,
    Int.negSucc 1695758037028, Int.ofNat 419030484661, Int.negSucc 89239966760, Int.ofNat 15193444040, Int.negSucc 1267091363, Int.negSucc 619066275, Int.ofNat 789286020, Int.negSucc 1167406764
],
  [
    Int.negSucc 34377794386483593, Int.negSucc 4790237000448950, Int.ofNat 6869694969819384, Int.negSucc 10478521964159040, Int.ofNat 15377416648549186, Int.negSucc 20465307381692873, Int.ofNat 23305088248024243, Int.negSucc 20543129790896244,
    Int.ofNat 9368172898015083, Int.ofNat 10496098631689979, Int.negSucc 34408851163752438, Int.ofNat 52699421037813355, Int.negSucc 55327629723735097, Int.ofNat 37203690249018732, Int.negSucc 1398765091975426, Int.negSucc 38702838822657682,
    Int.ofNat 64484384256706646, Int.negSucc 63930786294457351, Int.ofNat 36451554784846493, Int.ofNat 6420175790655724, Int.negSucc 39366048986467425, Int.ofNat 40694528956550523, Int.negSucc 18907429630209733, Int.ofNat 1784642015328056,
    Int.negSucc 94230348123341, Int.ofNat 2520188785096621, Int.ofNat 1674087579995836, Int.negSucc 11664807028072873, Int.ofNat 18346006929076180, Int.negSucc 12318146116861434, Int.negSucc 4206468651984825, Int.ofNat 16417319623379769,
    Int.negSucc 13906309540887285, Int.ofNat 2175574747511081, Int.ofNat 6655572492940859, Int.negSucc 7458148298848389, Int.ofNat 3459693335356336, Int.ofNat 365197595508010, Int.negSucc 1821354457480204, Int.ofNat 1459130911340669,
    Int.negSucc 615420431763869, Int.ofNat 57847569057136, Int.ofNat 130756295078085, Int.negSucc 126174325618962, Int.ofNat 73680766391859, Int.negSucc 32863285562698, Int.ofNat 12041855178105, Int.negSucc 3739625594915,
    Int.ofNat 992692139906, Int.negSucc 228214632405, Int.ofNat 45839809695, Int.negSucc 6775156872, Int.negSucc 1300515705, Int.ofNat 3050956995, Int.negSucc 2891082330, Int.ofNat 1977307670
],
  [
    Int.ofNat 34417237319988621, Int.ofNat 2540016883571605, Int.negSucc 3981298571355660, Int.ofNat 6687814256195416, Int.negSucc 10786271590595583, Int.ofNat 15866386121152789, Int.negSucc 20409740747136590, Int.ofNat 21755616879254809,
    Int.negSucc 16915564955503777, Int.ofNat 3971496773249920, Int.ofNat 15600331322631678, Int.negSucc 35459386129926056, Int.ofNat 46770555272792293, Int.negSucc 42264026370811877, Int.ofNat 19729209610755743, Int.ofNat 14044871515588045,
    Int.negSucc 44370192403647040, Int.ofNat 57247621703073205, Int.negSucc 45277939365283897, Int.ofNat 11154045981289405, Int.ofNat 26751163449262038, Int.negSucc 43853963893945858, Int.ofNat 34034044043913455, Int.negSucc 13294509479614088,
    Int.negSucc 2763871511814393, Int.ofNat 11345971409621896, Int.negSucc 15347754027317417, Int.ofNat 15969561849032256, Int.negSucc 11449137037125064, Int.ofNat 604834775063873, Int.ofNat 11198756010217746, Int.negSucc 14554377913142525,
    Int.ofNat 7249053377638771, Int.ofNat 2767363195486267, Int.negSucc 7224751105736521, Int.ofNat 5308752622078186, Int.negSucc 1269404428754805, Int.negSucc 1310438544156107, Int.ofNat 1723555659498967, Int.negSucc 1013693731542098,
    Int.ofNat 273794738487456, Int.ofNat 87547439535623, Int.negSucc 154585852129066, Int.ofNat 108939806907703, Int.negSucc 54797592562668, Int.ofNat 21928763139493, Int.negSucc 7319272057534, Int.ofNat 2077436041875,
    Int.negSucc 501286556701, Int.ofNat 105527301492, Int.negSucc 20110843571, Int.ofNat 2403945408, Int.ofNat 2197683222, Int.negSucc 3835631106, Int.ofNat 3553317097, Int.negSucc 2073563227
],
  [
    Int.negSucc 33086216037241161, Int.negSucc 1070236030557900, Int.ofNat 1922125817214140, Int.negSucc 3679603031376985, Int.ofNat 6646618720379025, Int.negSucc 10895973382753841, Int.ofNat 15745929453715631, Int.negSucc 19463627305909856,
    Int.ofNat 19562991072751594, Int.negSucc 13525207195943188, Int.ofNat 577808551922269, Int.ofNat 16286150066731524, Int.negSucc 30886813231063261, Int.ofNat 36312333213343209, Int.negSucc 27605709909893235, Int.ofNat 5965385399577346,
    Int.ofNat 19628441418891582, Int.negSucc 37446300726266705, Int.ofNat 38017097338310370, Int.negSucc 17970515244235679, Int.negSucc 12865604038426485, Int.ofNat 33950926189338534, Int.negSucc 32716995851030013, Int.ofNat 15274570804659720,
    Int.ofNat 4194311650073933, Int.negSucc 16375181723032722, Int.ofNat 19074579605995453, Int.negSucc 14192234907267946, Int.ofNat 4642651851591155, Int.ofNat 6009994626693592, Int.negSucc 12262058568682951, Int.ofNat 9947135693290707,
    Int.negSucc 1739014526640773, Int.negSucc 4945485268363039, Int.ofNat 5862310711234652, Int.negSucc 2813502762393423, Int.negSucc 331631612998525, Int.ofNat 1601682694901380, Int.negSucc 1304613222960402, Int.ofNat 536253441095818,
    Int.negSucc 10073785081479, Int.negSucc 161793722348884, Int.ofNat 143375425981904, Int.negSucc 81660380645823, Int.ofNat 35791911438899, Int.negSucc 12763588189649, Int.ofNat 3827780936016, Int.negSucc 971721039329,
    Int.ofNat 205721107446, Int.negSucc 38624209270, Int.ofNat 7147881660, Int.negSucc 586211416, Int.negSucc 1941863937, Int.ofNat 3276870690, Int.negSucc 3006178372, Int.ofNat 1610603617
],
  [
    Int.ofNat 28791103304865201, Int.ofNat 296118808443794, Int.negSucc 695556378164121, Int.ofNat 1641097841912435, Int.negSucc 3447327364815860, Int.ofNat 6420384452010660, Int.negSucc 10473391347486287, Int.ofNat 14749520014024011,
    Int.negSucc 17609898915800766, Int.ofNat 16796497601213535, Int.negSucc 10456115778117389, Int.negSucc 966011735927490, Int.ofNat 14235848557992196, Int.negSucc 24378179983191831, Int.ofNat 26097499969982061, Int.negSucc 17097487106996299,
    Int.ofNat 943642744642064, Int.ofNat 14998586902786677, Int.negSucc 22762711824319040, Int.ofNat 16378546224105603, Int.ofNat 1759297039843073, Int.negSucc 18647457952980269, Int.ofNat 21835645259193145, Int.negSucc 11019117183864197,
    Int.negSucc 4307535437942143, Int.ofNat 14473795615626057, Int.negSucc 15477197649048566, Int.ofNat 9080414185266923, Int.ofNat 244072395334814, Int.negSucc 7703372901670228, Int.ofNat 9382363305451434, Int.negSucc 4814280259125965,
    Int.negSucc 1655039024702606, Int.ofNat 4820312631612605, Int.negSucc 3603125345022388, Int.ofNat 721923179112360, Int.ofNat 1141811552618371, Int.negSucc 1381489063634771, Int.ofNat 768742604622724, Int.negSucc 151036549366084,
    Int.negSucc 136833750745977, Int.ofNat 167906484357981, Int.negSucc 108607391088419, Int.ofNat 51972116651566, Int.negSucc 19807315919927, Int.ofNat 6188023518175, Int.negSucc 1627443431682, Int.ofNat 353862999503,
    Int.negSucc 60152584061, Int.ofNat 9601825700, Int.negSucc 1823161623, Int.ofNat 20224760, Int.ofNat 1187416113, Int.negSucc 2054610379, Int.ofNat 1844628623, Int.negSucc 904906213
],
  [
    Int.negSucc 21940037734919835, Int.negSucc 12004626613541, Int.ofNat 131985802898466, Int.negSucc 517389118149325, Int.ofNat 1391050309739266, Int.negSucc 3081038796455607, Int.ofNat 5801447549487654, Int.negSucc 9319006145118611,
    Int.ofNat 12832649597412172, Int.negSucc 14816048731733751, Int.ofNat 13348103119836382, Int.negSucc 7489595351415916, Int.negSucc 1837980187967281, Int.ofNat 12003105552860999, Int.negSucc 18951761053038693, Int.ofNat 19148309306068331,
    Int.negSucc 12435019851771950, Int.ofNat 1884684977359569, Int.ofNat 7677098685814088, Int.negSucc 10568768504704522, Int.ofNat 4534798056398813, Int.ofNat 4943839280425763, Int.negSucc 9131677020262549, Int.ofNat 4864002930284387,
    Int.ofNat 3477624430458663, Int.negSucc 9203218324286727, Int.ofNat 8845962295835357, Int.negSucc 3643085842893020, Int.negSucc 2612172706539095, Int.ofNat 6173762589469301, Int.negSucc 5132170083572944, Int.ofNat 839308384719956,
    Int.ofNat 2885817781632375, Int.negSucc 3392223728772022, Int.ofNat 1445719528639136, Int.ofNat 545199762766556, Int.negSucc 1246591191833093, Int.ofNat 905007857668581, Int.negSucc 302227768115015, Int.negSucc 75906196818522,
    Int.ofNat 172273099037416, Int.negSucc 128859436035741, Int.ofNat 66610997691380, Int.negSucc 26945546340512, Int.ofNat 8736034518865, Int.negSucc 2297604713982, Int.ofNat 504626629253, Int.negSucc 82997153223,
    Int.ofNat 7130953054, Int.negSucc 761221795, Int.ofNat 9780913, Int.ofNat 107560982, Int.negSucc 430813697, Int.ofNat 820921136, Int.negSucc 681101211, Int.ofNat 273019183
],
  [
    Int.ofNat 14294432052847384, Int.negSucc 20841868997528, Int.ofNat 27113319458964, Int.ofNat 63386886034792, Int.negSucc 355273240686835, Int.ofNat 1077421503156772, Int.negSucc 2503762152106820, Int.ofNat 4713802357254175,
    Int.negSucc 7496378489723315, Int.ofNat 10113667113173743, Int.negSucc 11171732254778833, Int.ofNat 9390563227344994, Int.negSucc 4413853664101606, Int.negSucc 2984160452961496, Int.ofNat 10523218629589366, Int.negSucc 15078909202206860,
    Int.ofNat 14824233806413125, Int.negSucc 9946414111833216, Int.ofNat 2259496315614453, Int.ofNat 4423910579910261, Int.negSucc 6221993296936315, Int.ofNat 3364872461415530, Int.negSucc 147515459699193, Int.negSucc 9156730839903,
    Int.negSucc 2247124004694076, Int.ofNat 3851453291953676, Int.negSucc 2831560061273231, Int.negSucc 151602375742999, Int.ofNat 2902441704000736, Int.negSucc 3480702086310019, Int.ofNat 1522302364205345, Int.ofNat 1284070001431293,
    Int.negSucc 2579740697703770, Int.ofNat 1692087687019186, Int.ofNat 358182423413, Int.negSucc 969582757106553, Int.ofNat 922108746680290, Int.negSucc 422632392617293, Int.ofNat 9106959768310, Int.ofNat 149226460688379,
    Int.negSucc 135150021802150, Int.ofNat 75104198946752, Int.negSucc 31418509367087, Int.ofNat 10446989599251, Int.negSucc 2685126902934, Int.ofNat 530812722688, Int.negSucc 85928892451, Int.ofNat 2584719767,
    Int.ofNat 3403702224, Int.negSucc 394292970, Int.ofNat 550452268, Int.negSucc 126284017, Int.negSucc 57303470, Int.ofNat 7450281, Int.negSucc 100498031, Int.ofNat 115628584
],
  [
    Int.negSucc 7729510769610161, Int.negSucc 15390222970763, Int.negSucc 20678860813899, Int.ofNat 29531430470712, Int.ofNat 4081071084460, Int.negSucc 182928183153706, Int.ofNat 709094128911734, Int.negSucc 1730740782386252,
    Int.ofNat 3313388424424184, Int.negSucc 5286354919329499, Int.ofNat 6924825293444574, Int.negSucc 7235240364145491, Int.ofNat 5508153209429748, Int.negSucc 1516902261299943, Int.negSucc 3947855371391417, Int.ofNat 8907076240649013,
    Int.negSucc 11434980034401147, Int.ofNat 10513131183289309, Int.negSucc 6059336808560206, Int.negSucc 218054770749836, Int.ofNat 4967932897516276, Int.negSucc 6031387358987707, Int.ofNat 4361606921897807, Int.negSucc 2332771431532709,
    Int.ofNat 1116097455202030, Int.negSucc 283195597840822, Int.negSucc 759209112853220, Int.ofNat 1784065890004219, Int.negSucc 2064413528506559, Int.ofNat 1150073965110734, Int.ofNat 541289033090268, Int.negSucc 1773048951459721,
    Int.ofNat 1598257544443116, Int.negSucc 408018580465501, Int.negSucc 611002452493721, Int.ofNat 821413426695880, Int.negSucc 480052983723257, Int.ofNat 90486696948617, Int.ofNat 103800558213301, Int.negSucc 122907093249714,
    Int.ofNat 74012220495303, Int.negSucc 30783846491735, Int.ofNat 9823510926871, Int.negSucc 2384010882879, Int.ofNat 338260808201, Int.negSucc 17547993706, Int.ofNat 1136017865, Int.ofNat 6308447369,
    Int.negSucc 1926443931, Int.ofNat 116165626, Int.negSucc 781823928, Int.ofNat 104416272, Int.ofNat 246957274, Int.negSucc 356250306, Int.ofNat 424107472, Int.negSucc 243021829
]
]

private def e1a_LHA_5_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 3285135441189739, Int.ofNat 33608180943605, Int.negSucc 5510066515320, Int.negSucc 6840693431523, Int.ofNat 28051508266846, Int.negSucc 47060096053810, Int.negSucc 38996063309384, Int.ofNat 326180479886804,
    Int.negSucc 919370052911712, Int.ofNat 1912537936993215, Int.negSucc 3087014424436293, Int.ofNat 3913482372346871, Int.negSucc 3860703145117399, Int.ofNat 2452884407673901, Int.ofNat 364343591403024, Int.negSucc 3721314739054537,
    Int.ofNat 6337250196408723, Int.negSucc 7182231436927859, Int.ofNat 5513360848851407, Int.negSucc 1563070751030224, Int.negSucc 2738401572161219, Int.ofNat 5035253675222028, Int.negSucc 4606092546840106, Int.ofNat 2559412543206533,
    Int.negSucc 367210485321426, Int.negSucc 1187548239897764, Int.ofNat 1908370313413465, Int.negSucc 1802569464248986, Int.ofNat 1003084861563395, Int.ofNat 170253062711988, Int.negSucc 1149383126695440, Int.ofNat 1325953684846600,
    Int.negSucc 642001893465530, Int.negSucc 232598738338790, Int.ofNat 613935567264189, Int.negSucc 455709459169615, Int.ofNat 138488609708574, Int.ofNat 56085332447448, Int.negSucc 96373694944736, Int.ofNat 62686564934568,
    Int.negSucc 24668173798760, Int.ofNat 6096492096978, Int.negSucc 938956378162, Int.negSucc 26407975857, Int.ofNat 99851998390, Int.negSucc 8945782302, Int.negSucc 5528392123, Int.negSucc 4169758557,
    Int.ofNat 288476088, Int.negSucc 41202636, Int.ofNat 759695878, Int.negSucc 14673307, Int.negSucc 225150902, Int.ofNat 350767363, Int.negSucc 413611557, Int.ofNat 202383360
],
  [
    Int.negSucc 960542694528377, Int.negSucc 26207295993206, Int.ofNat 6884702433561, Int.negSucc 9299042175286, Int.ofNat 8444249745421, Int.ofNat 25509554236963, Int.negSucc 57108044850243, Int.ofNat 56106640050670,
    Int.ofNat 16391357179446, Int.negSucc 289233084707999, Int.ofNat 792235922522650, Int.negSucc 1348132844402723, Int.ofNat 1733805242266345, Int.negSucc 1632553837072672, Int.ofNat 736273093165666, Int.ofNat 778299187555667,
    Int.negSucc 2327640598988170, Int.ofNat 3347148762580840, Int.negSucc 3235156343629377, Int.ofNat 1604934863940472, Int.ofNat 909119183811955, Int.negSucc 2797764817598883, Int.ofNat 3002563105553849, Int.negSucc 1741751168261764,
    Int.ofNat 27435712915224, Int.ofNat 1217791362520615, Int.negSucc 1573495646537339, Int.ofNat 1118369256643926, Int.negSucc 249338209962909, Int.negSucc 557961252824579, Int.ofNat 906509111350855, Int.negSucc 646125854390569,
    Int.ofNat 55820561550452, Int.ofNat 354271682523460, Int.negSucc 354881954256268, Int.ofNat 138965670999721, Int.ofNat 27342138442637, Int.negSucc 69434032093819, Int.ofNat 45239361294852, Int.negSucc 14789046468181,
    Int.ofNat 351106908500, Int.ofNat 1583882662661, Int.negSucc 470358328341, Int.ofNat 67915888512, Int.negSucc 7530338541, Int.negSucc 24021447122, Int.ofNat 3437768043, Int.ofNat 4916132576,
    Int.ofNat 691423623, Int.ofNat 59956232, Int.negSucc 590233552, Int.negSucc 85136375, Int.ofNat 108305173, Int.negSucc 205408829, Int.ofNat 270065007, Int.negSucc 102786906
],
  [
    Int.ofNat 103568124124804, Int.ofNat 15554596033041, Int.ofNat 2984653071309, Int.ofNat 124389700990, Int.negSucc 16930579699705, Int.ofNat 12970076834526, Int.ofNat 3022381027387, Int.negSucc 29539004919749,
    Int.ofNat 92088098369524, Int.negSucc 127295842755345, Int.ofNat 53140882092393, Int.ofNat 111803706113518, Int.negSucc 347448982401422, Int.ofNat 573554869222133, Int.negSucc 558691570047713, Int.ofNat 214186851046323,
    Int.ofNat 298939802516548, Int.negSucc 829719878717465, Int.ofNat 1166105597400332, Int.negSucc 924993650204749, Int.ofNat 27176672527794, Int.ofNat 952799927284055, Int.negSucc 1289729340139530, Int.ofNat 813093585814640,
    Int.ofNat 41317745332395, Int.negSucc 688520908624993, Int.ofNat 800781734573672, Int.negSucc 439674834385060, Int.negSucc 78032756726898, Int.ofNat 427241182799003, Int.negSucc 433795920829539, Int.ofNat 153745179249250,
    Int.ofNat 144952064850653, Int.negSucc 222308069587208, Int.ofNat 103537755051696, Int.ofNat 21802577860670, Int.negSucc 54230817690656, Int.ofNat 29666636874809, Int.negSucc 4045687161915, Int.negSucc 5358107903784,
    Int.ofNat 4073201375544, Int.negSucc 818509043770, Int.negSucc 311046224205, Int.ofNat 138331139761, Int.negSucc 17466203406, Int.ofNat 11164697002, Int.ofNat 6918044255, Int.negSucc 4290427334,
    Int.negSucc 1748309823, Int.negSucc 188891897, Int.ofNat 346941868, Int.ofNat 171727108, Int.ofNat 8846621, Int.ofNat 68593657, Int.negSucc 128624293, Int.ofNat 19470340
],
  [
    Int.ofNat 43427389722035, Int.negSucc 14320039775839, Int.negSucc 4335703998535, Int.ofNat 11162386088308, Int.ofNat 2157854792609, Int.negSucc 10443598611519, Int.ofNat 17385434793799, Int.negSucc 30558282934114,
    Int.ofNat 5523576366481, Int.ofNat 59272341477646, Int.negSucc 113044027626566, Int.ofNat 149992594442347, Int.negSucc 136716304534456, Int.ofNat 16659745884664, Int.ofNat 131552179993452, Int.negSucc 203392707049135,
    Int.ofNat 215162520075974, Int.negSucc 146160177780151, Int.negSucc 64245026625861, Int.ofNat 274386010136671, Int.negSucc 236944316668158, Int.negSucc 34776358826353, Int.ofNat 256462716539185, Int.negSucc 220511010028302,
    Int.negSucc 7494132499781, Int.ofNat 206255869086312, Int.negSucc 216770939181615, Int.ofNat 61286256201130, Int.ofNat 113304394136565, Int.negSucc 175453465607520, Int.ofNat 92362141174714, Int.ofNat 51832431376283,
    Int.negSucc 118437291148189, Int.ofNat 61575390296907, Int.ofNat 25345288209702, Int.negSucc 49329265290687, Int.ofNat 21448759773759, Int.ofNat 4452538002922, Int.negSucc 9869392660022, Int.ofNat 5253224394039,
    Int.negSucc 589809800572, Int.negSucc 1013310504538, Int.ofNat 536649421257, Int.negSucc 2696095181, Int.negSucc 41169193377, Int.ofNat 5581512264, Int.negSucc 8805229202, Int.ofNat 453442375,
    Int.ofNat 2456994977, Int.ofNat 511095770, Int.negSucc 143867328, Int.negSucc 186443364, Int.negSucc 92755168, Int.negSucc 7315808, Int.ofNat 52832541, Int.ofNat 22729536
],
  [
    Int.ofNat 3391141495106, Int.ofNat 16423986052678, Int.negSucc 4070191681396, Int.negSucc 9574571916107, Int.ofNat 7335671098748, Int.negSucc 5033149488874, Int.ofNat 2562504130239, Int.ofNat 22840772258964,
    Int.negSucc 44224026881125, Int.ofNat 34002200148626, Int.negSucc 9956986506696, Int.negSucc 39084466915138, Int.ofNat 109691441918756, Int.negSucc 127517477866669, Int.ofNat 76085869622896, Int.negSucc 6460461779948,
    Int.negSucc 89821595261682, Int.ofNat 201260293330475, Int.negSucc 206485140929208, Int.ofNat 53031238446733, Int.ofNat 121354167574997, Int.negSucc 166800383927730, Int.ofNat 94143921589783, Int.negSucc 10135086347989,
    Int.negSucc 22362442672049, Int.ofNat 21173745622876, Int.negSucc 27329484800603, Int.ofNat 44428596049116, Int.negSucc 44880016928046, Int.ofNat 12280907723906, Int.ofNat 38720261967887, Int.negSucc 64952485015980,
    Int.ofNat 33838147489186, Int.ofNat 23468856047022, Int.negSucc 43926569365633, Int.ofNat 18574641812302, Int.ofNat 8924724593939, Int.negSucc 13160460667622, Int.ofNat 5192219041336, Int.ofNat 658616804842,
    Int.negSucc 1955212265538, Int.ofNat 1025674665292, Int.negSucc 13111425588, Int.negSucc 197225597489, Int.ofNat 44431643754, Int.ofNat 4849716962, Int.ofNat 2711182261, Int.ofNat 3011174368,
    Int.negSucc 1707614202, Int.negSucc 1019427695, Int.negSucc 69734494, Int.ofNat 164842015, Int.ofNat 123596861, Int.ofNat 11440515, Int.negSucc 24432925, Int.negSucc 36172604
],
  [
    Int.negSucc 28289759658547, Int.negSucc 10176613956412, Int.ofNat 10607912788624, Int.ofNat 614011210951, Int.negSucc 3439895922438, Int.ofNat 6126282729993, Int.negSucc 17329923174422, Int.ofNat 10162939854126,
    Int.ofNat 14028979595212, Int.negSucc 31291950883031, Int.ofNat 49542161871051, Int.negSucc 54604184518791, Int.ofNat 14601855670241, Int.ofNat 36600573774148, Int.negSucc 60718058363246, Int.ofNat 75491396636438,
    Int.negSucc 65176887345395, Int.negSucc 12002065071618, Int.ofNat 102631231797969, Int.negSucc 102637506860338, Int.ofNat 10691833179935, Int.ofNat 75525285123174, Int.negSucc 86840073282469, Int.ofNat 37292604347099,
    Int.ofNat 20646821889997, Int.negSucc 51312380289998, Int.ofNat 49375142204277, Int.negSucc 24475979940475, Int.negSucc 8295123258226, Int.ofNat 32775727117720, Int.negSucc 37683773747339, Int.ofNat 17552213276685,
    Int.ofNat 16536611067607, Int.negSucc 32771100957500, Int.ofNat 15528995903989, Int.ofNat 9797480822087, Int.negSucc 15102189005239, Int.ofNat 5078293195206, Int.ofNat 2544583781045, Int.negSucc 3182073299972,
    Int.ofNat 1316207331437, Int.ofNat 72985210007, Int.negSucc 424928856912, Int.ofNat 165953916275, Int.ofNat 28708089827, Int.negSucc 19951321928, Int.negSucc 722790980, Int.negSucc 3002906072,
    Int.ofNat 37674722, Int.ofNat 1138469036, Int.ofNat 338722769, Int.negSucc 82725204, Int.negSucc 129251822, Int.negSucc 39839352, Int.ofNat 18187889, Int.ofNat 34462229
],
  [
    Int.ofNat 7881302222595, Int.negSucc 5116409666531, Int.negSucc 8164160266191, Int.ofNat 4151284992248, Int.negSucc 2815862043782, Int.ofNat 4214115791227, Int.ofNat 9193590572069, Int.negSucc 20169659962532,
    Int.ofNat 15542238658700, Int.negSucc 8697065008096, Int.negSucc 9993847130069, Int.ofNat 42497053440695, Int.negSucc 51851392525474, Int.ofNat 33285510591720, Int.negSucc 12335019214642, Int.negSucc 22017344265912,
    Int.ofNat 70898858747544, Int.negSucc 79641154061641, Int.ofNat 23825929843314, Int.ofNat 38629395608320, Int.negSucc 49530774094086, Int.ofNat 19073128864759, Int.ofNat 8011026394290, Int.negSucc 9400035440837,
    Int.negSucc 4334218806211, Int.ofNat 13184105533774, Int.negSucc 7879029133982, Int.negSucc 6717305498997, Int.ofNat 17843305532376, Int.negSucc 16503349116701, Int.ofNat 3901174416275, Int.ofNat 12588687978705,
    Int.negSucc 20737025177683, Int.ofNat 10455771015788, Int.ofNat 8619782428651, Int.negSucc 14925491721592, Int.ofNat 5417328494630, Int.ofNat 3971991396118, Int.negSucc 4612651745332, Int.ofNat 1407602774324,
    Int.ofNat 479747441999, Int.negSucc 717796437841, Int.ofNat 318056988002, Int.ofNat 38224088124, Int.negSucc 83297316471, Int.ofNat 9081489951, Int.ofNat 5484909425, Int.ofNat 1650609911,
    Int.ofNat 1154531237, Int.negSucc 745843448, Int.negSucc 545145574, Int.negSucc 40600510, Int.ofNat 102343926, Int.ofNat 69044550, Int.negSucc 8188053, Int.negSucc 33477611
],
  [
    Int.ofNat 21535541127462, Int.ofNat 20828984324541, Int.ofNat 449557579826, Int.negSucc 2059387108411, Int.ofNat 1821117360696, Int.negSucc 9742943943376, Int.ofNat 6131910808561, Int.ofNat 6280976247584,
    Int.negSucc 12816163701021, Int.ofNat 21591581678828, Int.negSucc 25476348078062, Int.ofNat 6127095595424, Int.ofNat 17749307180029, Int.negSucc 27421823689328, Int.ofNat 35109191142581, Int.negSucc 32867639775035,
    Int.negSucc 2940369226002, Int.ofNat 48390181100739, Int.negSucc 53620955134225, Int.ofNat 15797403206829, Int.ofNat 23630549242480, Int.negSucc 35437021547477, Int.ofNat 23846056951572, Int.negSucc 6405592690771,
    Int.negSucc 6053604410526, Int.ofNat 12116704128478, Int.negSucc 13873775232199, Int.ofNat 11919453929184, Int.negSucc 5183463604873, Int.negSucc 4457171877563, Int.ofNat 11754310633867, Int.negSucc 12654235608244,
    Int.ofNat 5297201990728, Int.ofNat 6807038762286, Int.negSucc 12316664910857, Int.ofNat 5356498895469, Int.ofNat 4255869213971, Int.negSucc 5773339400241, Int.ofNat 1587494507367, Int.ofNat 1183168093156,
    Int.negSucc 1170520702905, Int.ofNat 403900386333, Int.ofNat 74243123006, Int.negSucc 168749015583, Int.ofNat 51834015031, Int.ofNat 20466016902, Int.negSucc 7634777071, Int.negSucc 1816034996,
    Int.negSucc 1331077433, Int.ofNat 8595538, Int.ofNat 581528800, Int.ofNat 190107384, Int.negSucc 57467266, Int.negSucc 75638814, Int.negSucc 8419936, Int.ofNat 29075773
]
]

private def e1a_LHA_5_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 33366916390568, Int.negSucc 27115219057704, Int.ofNat 4508363849733, Int.negSucc 904364602394, Int.ofNat 3901353303116, Int.ofNat 4466713007766, Int.negSucc 10536292387203, Int.ofNat 6918577268163,
    Int.negSucc 4216261122253, Int.negSucc 4328269672028, Int.ofNat 21101384560956, Int.negSucc 25106651821735, Int.ofNat 14915646200382, Int.negSucc 5804544544573, Int.negSucc 9122090223575, Int.ofNat 32495402826902,
    Int.negSucc 36804549306433, Int.ofNat 9340211124628, Int.ofNat 20941797399455, Int.negSucc 24845147682479, Int.ofNat 7061705505350, Int.ofNat 9948847323485, Int.negSucc 13135428732456, Int.ofNat 4910438101128,
    Int.ofNat 5422788978171, Int.negSucc 10541629124201, Int.ofNat 8742143006937, Int.negSucc 2354667743665, Int.negSucc 4911893152978, Int.ofNat 8848920940572, Int.negSucc 7147877362994, Int.ofNat 1279612402551,
    Int.ofNat 5472899507178, Int.negSucc 8519675360992, Int.ofNat 4104026235508, Int.ofNat 3714330107534, Int.negSucc 6066419336166, Int.ofNat 1951370012099, Int.ofNat 1797401415826, Int.negSucc 1813352444184,
    Int.ofNat 438998638238, Int.ofNat 239909906706, Int.negSucc 273979103646, Int.ofNat 106281188229, Int.ofNat 28294222812, Int.negSucc 34924276841, Int.negSucc 101888965, Int.ofNat 3361360232,
    Int.ofNat 1131410485, Int.ofNat 501760605, Int.negSucc 337969006, Int.negSucc 300322671, Int.negSucc 17556662, Int.ofNat 69523204, Int.ofNat 23646113, Int.negSucc 24807507
],
  [
    Int.ofNat 27468062097904, Int.ofNat 23457675015866, Int.negSucc 4007733742619, Int.negSucc 341456794716, Int.negSucc 6311506739564, Int.ofNat 3907492966084, Int.ofNat 3660436951354, Int.negSucc 6000575481577,
    Int.ofNat 10216700637913, Int.negSucc 12611043070670, Int.ofNat 1780858931941, Int.ofNat 10883798973857, Int.negSucc 14645304702196, Int.ofNat 17869675331145, Int.negSucc 17218735410051, Int.negSucc 932309281562,
    Int.ofNat 25026270988219, Int.negSucc 28991420381976, Int.ofNat 10863756816269, Int.ofNat 8443690892624, Int.negSucc 14358257760909, Int.ofNat 9473605109447, Int.negSucc 3049112606240, Int.ofNat 287213925401,
    Int.negSucc 314161109783, Int.negSucc 6674090180, Int.ofNat 1928127858103, Int.negSucc 4241192698885, Int.ofNat 4923180220471, Int.negSucc 2647609629978, Int.negSucc 1569606574708, Int.ofNat 4916715113905,
    Int.negSucc 5357343311630, Int.ofNat 2156699773938, Int.ofNat 3048575611140, Int.negSucc 5306492475292, Int.ofNat 2156481557980, Int.ofNat 1964503007795, Int.negSucc 2433330414914, Int.ofNat 547648668667,
    Int.ofNat 551034440517, Int.negSucc 456785431563, Int.ofNat 130904170048, Int.ofNat 44029626649, Int.negSucc 69842296292, Int.ofNat 15895908896, Int.ofNat 12037716892, Int.negSucc 2581366440,
    Int.negSucc 1513332045, Int.negSucc 684336273, Int.ofNat 21935667, Int.ofNat 288938127, Int.ofNat 98411608, Int.negSucc 39457896, Int.negSucc 35620087, Int.ofNat 15790354
],
  [
    Int.negSucc 15214583465627, Int.negSucc 15047950565716, Int.ofNat 1802535430907, Int.ofNat 4039592398030, Int.ofNat 2524060369890, Int.negSucc 6374267461958, Int.ofNat 3250167390946, Int.negSucc 2052482711470,
    Int.negSucc 2050762801576, Int.ofNat 11419813129726, Int.negSucc 13049756385995, Int.ofNat 6481091844466, Int.negSucc 1774028337682, Int.negSucc 5134177151328, Int.ofNat 16995534530039, Int.negSucc 18988736100269,
    Int.ofNat 3632465379720, Int.ofNat 13461547723948, Int.negSucc 15944248776504, Int.ofNat 5738648967334, Int.ofNat 5168625890752, Int.negSucc 9207884930487, Int.ofNat 6724550724807, Int.negSucc 1755657278904,
    Int.negSucc 2427971456942, Int.ofNat 4650034133107, Int.negSucc 4814605543440, Int.ofNat 3189870408274, Int.negSucc 367247264404, Int.negSucc 2632899136964, Int.ofNat 4197302558990, Int.negSucc 3273808671407,
    Int.ofNat 499609579758, Int.ofNat 2597438845189, Int.negSucc 3918490910016, Int.ofNat 1818151347258, Int.ofNat 1740556045737, Int.negSucc 2700119198147, Int.ofNat 765838412782, Int.ofNat 853111584592,
    Int.negSucc 757402722358, Int.ofNat 136427051695, Int.ofNat 117858325261, Int.negSucc 109627185409, Int.ofNat 36889750768, Int.ofNat 17027989808, Int.negSucc 14871766843, Int.negSucc 1919914277,
    Int.ofNat 1705762923, Int.ofNat 811890182, Int.ofNat 254960184, Int.negSucc 177962543, Int.negSucc 148273073, Int.ofNat 347816, Int.ofNat 32773184, Int.negSucc 6432184
],
  [
    Int.ofNat 5659228593525, Int.ofNat 6637685394264, Int.negSucc 1877879206889, Int.negSucc 5057249319326, Int.ofNat 2900981954076, Int.ofNat 2492731458320, Int.negSucc 3104381018502, Int.ofNat 5155652826052,
    Int.negSucc 6818282914506, Int.ofNat 308633735533, Int.ofNat 7027041228908, Int.negSucc 8287627746355, Int.ofNat 9370354452759, Int.negSucc 9258421864955, Int.negSucc 340583228494, Int.ofNat 13628226942733,
    Int.negSucc 15905000682281, Int.ofNat 5829096490327, Int.ofNat 4755076473559, Int.negSucc 7411636746418, Int.ofNat 3673780156624, Int.ofNat 676730433423, Int.negSucc 2005938170111, Int.ofNat 528036955507,
    Int.ofNat 1548291119326, Int.negSucc 2380552948189, Int.ofNat 1474091309577, Int.ofNat 451671911465, Int.negSucc 2188363824073, Int.ofNat 2718675929591, Int.negSucc 1576103504145, Int.negSucc 589218186611,
    Int.ofNat 2316645282391, Int.negSucc 2572047440386, Int.ofNat 1027189662751, Int.ofNat 1455845857759, Int.negSucc 2474381478438, Int.ofNat 933377656521, Int.ofNat 964664878685, Int.negSucc 1089444554311,
    Int.ofNat 187431534360, Int.ofNat 267662343085, Int.negSucc 185897437839, Int.ofNat 42189403750, Int.ofNat 24053316376, Int.negSucc 30237542471, Int.ofNat 4407655812, Int.ofNat 6608178973,
    Int.negSucc 662662668, Int.negSucc 936558065, Int.negSucc 406416290, Int.negSucc 238482, Int.ofNat 144981420, Int.ofNat 41247578, Int.negSucc 23573071, Int.negSucc 32213
],
  [
    Int.ofNat 245106296278, Int.ofNat 1276761882878, Int.ofNat 3725444607138, Int.ofNat 1641364775768, Int.negSucc 4533387259391, Int.ofNat 1647159260041, Int.negSucc 1044960823233, Int.negSucc 887604632981,
    Int.ofNat 6573689383958, Int.negSucc 7267882920786, Int.ofNat 2714201900138, Int.negSucc 9650295113, Int.negSucc 3261047821908, Int.ofNat 9661961877821, Int.negSucc 10784367483510, Int.ofNat 1787013796076,
    Int.ofNat 8496288810157, Int.negSucc 10327894412481, Int.ofNat 4550240077810, Int.ofNat 1917147730764, Int.negSucc 4633654365446, Int.ofNat 3843902720381, Int.negSucc 1901917975205, Int.ofNat 451810293811,
    Int.ofNat 347180927527, Int.negSucc 965141020077, Int.ofNat 1573194686675, Int.negSucc 1841652754124, Int.ofNat 1395562313311, Int.negSucc 228810068174, Int.negSucc 1199908169307, Int.ofNat 2013856411299,
    Int.negSucc 1603133600461, Int.ofNat 241053812734, Int.ofNat 1293426518399, Int.negSucc 1921719991498, Int.ofNat 852295063476, Int.ofNat 877301373559, Int.negSucc 1277748990811, Int.ofNat 307537838675,
    Int.ofNat 427067212576, Int.negSucc 329923791224, Int.ofNat 36641018896, Int.ofNat 58939744381, Int.negSucc 45696417449, Int.ofNat 13042161954, Int.ofNat 9793117109, Int.negSucc 6517389945,
    Int.negSucc 1773697473, Int.ofNat 825586458, Int.ofNat 511086744, Int.ofNat 141612576, Int.negSucc 76166895, Int.negSucc 65678910, Int.ofNat 3642130, Int.ofNat 3893533
],
  [
    Int.negSucc 7281662183433, Int.negSucc 10446554494895, Int.negSucc 3516122291357, Int.ofNat 2933801659290, Int.ofNat 2002946595289, Int.negSucc 1825840990844, Int.ofNat 2728538216465, Int.negSucc 4083198226274,
    Int.negSucc 60394811808, Int.ofNat 4662875112749, Int.negSucc 4852851387518, Int.ofNat 4944907437159, Int.negSucc 5025713587961, Int.negSucc 254473159371, Int.ofNat 7957019859261, Int.negSucc 9231109023283,
    Int.ofNat 3019621278027, Int.ofNat 3527045095267, Int.negSucc 5071433719033, Int.ofNat 2388154589380, Int.ofNat 921603579428, Int.negSucc 2386772947823, Int.ofNat 1827433163396, Int.negSucc 342260259280,
    Int.negSucc 1000825648111, Int.ofNat 1666874869210, Int.negSucc 1536921111889, Int.ofNat 740766619165, Int.ofNat 353324462594, Int.negSucc 1245017977394, Int.ofNat 1490291651729, Int.negSucc 873761072583,
    Int.negSucc 269289939837, Int.ofNat 1184758515495, Int.negSucc 1324472279642, Int.ofNat 521187114314, Int.ofNat 743258831621, Int.negSucc 1223294711841, Int.ofNat 418847724915, Int.ofNat 500904624153,
    Int.negSucc 509373897810, Int.ofNat 56407191983, Int.ofNat 135460759221, Int.negSucc 77649745642, Int.ofNat 12553135972, Int.ofNat 13003230274, Int.negSucc 13652183604, Int.ofNat 650841409,
    Int.ofNat 3616937114, Int.ofNat 54351323, Int.negSucc 554750765, Int.negSucc 251406240, Int.negSucc 9991439, Int.ofNat 54997941, Int.ofNat 12655050, Int.negSucc 153768
],
  [
    Int.ofNat 16124969458344, Int.ofNat 18458894969083, Int.negSucc 218038503413, Int.negSucc 4454264725993, Int.ofNat 890471027421, Int.negSucc 508191352481, Int.negSucc 257527201566, Int.ofNat 4041503274119,
    Int.negSucc 4381552228000, Int.ofNat 1065968238184, Int.ofNat 609714564539, Int.negSucc 2115889373564, Int.ofNat 5738202568285, Int.negSucc 6509253524533, Int.ofNat 1086672076388, Int.ofNat 5312263641231,
    Int.negSucc 6559649625759, Int.ofNat 3041580012316, Int.ofNat 908233171082, Int.negSucc 2445527429152, Int.ofNat 1776052239534, Int.negSucc 548697325052, Int.negSucc 47562698048, Int.negSucc 75568808303,
    Int.ofNat 383768907730, Int.negSucc 395858475837, Int.negSucc 1440867687, Int.ofNat 576926169034, Int.negSucc 941362241446, Int.ofNat 823439776077, Int.negSucc 229212641637, Int.negSucc 556668320675,
    Int.ofNat 1030667348310, Int.negSucc 845598047298, Int.ofNat 135586880498, Int.ofNat 673601490812, Int.negSucc 989625348197, Int.ofNat 412918125602, Int.ofNat 469565952822, Int.negSucc 632626160419,
    Int.ofNat 120227538302, Int.ofNat 223914620591, Int.negSucc 147745589170, Int.ofNat 4520658508, Int.ofNat 29909742182, Int.negSucc 19515350024, Int.ofNat 4466713898, Int.ofNat 5522932541,
    Int.negSucc 2777364876, Int.negSucc 1288849841, Int.ofNat 312401066, Int.ofNat 313530825, Int.ofNat 97955408, Int.negSucc 21558241, Int.negSucc 17770516, Int.negSucc 2576066
],
  [
    Int.negSucc 22663293058163, Int.negSucc 21162446051473, Int.ofNat 4784519252106, Int.ofNat 2430316297434, Int.negSucc 1174713676897, Int.ofNat 1490343611533, Int.negSucc 2736204233508, Int.negSucc 84460594981,
    Int.ofNat 3206396989138, Int.negSucc 2962387098712, Int.ofNat 2612646220982, Int.negSucc 2751259216128, Int.negSucc 251298381316, Int.ofNat 4957601111131, Int.negSucc 5751192543346, Int.ofNat 1732742603545,
    Int.ofNat 2597055584812, Int.negSucc 3697916475846, Int.ofNat 1956539143652, Int.ofNat 320815077656, Int.negSucc 1508747746138, Int.ofNat 1457443671871, Int.negSucc 818759375815, Int.ofNat 162517484387,
    Int.ofNat 322258171939, Int.negSucc 645030581160, Int.ofNat 798155138787, Int.negSucc 710893856303, Int.ofNat 342634055141, Int.ofNat 195756851453, Int.negSucc 662581756661, Int.ofNat 803106609599,
    Int.negSucc 479637909666, Int.negSucc 136331569567, Int.ofNat 636230624980, Int.negSucc 712077231416, Int.ofNat 271038795032, Int.ofNat 403428791274, Int.negSucc 633152644781, Int.ofNat 190173602350,
    Int.ofNat 272722394493, Int.negSucc 246020078124, Int.ofNat 9631598778, Int.ofNat 70665128585, Int.negSucc 32634835731, Int.ofNat 2928596529, Int.ofNat 6892884608, Int.negSucc 6390743162,
    Int.negSucc 341170763, Int.ofNat 1936647584, Int.ofNat 234134316, Int.negSucc 276719858, Int.negSucc 157554150, Int.negSucc 31849182, Int.ofNat 8568951, Int.ofNat 5048284
]
]

private def e1a_LHA_5_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 19923578375586, Int.ofNat 15117942021677, Int.negSucc 6128724406214, Int.ofNat 229830634964, Int.negSucc 295265728721, Int.ofNat 91730530788, Int.ofNat 2659949002573, Int.negSucc 2880292641867,
    Int.ofNat 367189161381, Int.ofNat 758608360288, Int.negSucc 1370328688150, Int.ofNat 3481489332006, Int.negSucc 4072143876260, Int.ofNat 707072567051, Int.ofNat 3420969851130, Int.negSucc 4247931560714,
    Int.ofNat 1915799185407, Int.ofNat 710312745998, Int.negSucc 1668979511715, Int.ofNat 1063048124131, Int.negSucc 38323703123, Int.negSucc 511579364917, Int.ofNat 425804724817, Int.negSucc 6489522180,
    Int.negSucc 390712731296, Int.ofNat 549898455848, Int.negSucc 417553201458, Int.ofNat 69524505617, Int.ofNat 325730903935, Int.negSucc 562438127458, Int.ofNat 506061341763, Int.negSucc 168381044720,
    Int.negSucc 283698964747, Int.ofNat 562517440069, Int.negSucc 470557900077, Int.ofNat 79156675753, Int.ofNat 367921251188, Int.negSucc 531104208989, Int.ofNat 203974535126, Int.ofNat 263963635363,
    Int.negSucc 324352889621, Int.ofNat 42300160440, Int.ofNat 121915382354, Int.negSucc 67109958389, Int.negSucc 4389933095, Int.ofNat 15278499073, Int.negSucc 8600472317, Int.ofNat 1449823883,
    Int.ofNat 3210407893, Int.negSucc 1182265653, Int.negSucc 880213428, Int.ofNat 84547936, Int.ofNat 175462913, Int.ofNat 75349573, Int.ofNat 18630098, Int.ofNat 1286312
],
  [
    Int.negSucc 7186549849478, Int.negSucc 2987711685176, Int.ofNat 3244580317543, Int.negSucc 959810084779, Int.ofNat 922271688572, Int.negSucc 1984739933837, Int.negSucc 8820588458, Int.ofNat 2306178942744,
    Int.negSucc 1916967917645, Int.ofNat 1367163157986, Int.negSucc 1521207774741, Int.negSucc 213386644979, Int.ofNat 3229400657393, Int.negSucc 3794467568058, Int.ofNat 1124482180623, Int.ofNat 1837383316122,
    Int.negSucc 2646469187229, Int.ofNat 1502805176329, Int.ofNat 30374639793, Int.negSucc 832092099921, Int.ofNat 813806592055, Int.negSucc 459956843245, Int.ofNat 183291712890, Int.negSucc 78607265845,
    Int.ofNat 38902972500, Int.ofNat 52311792205, Int.negSucc 211876458857, Int.ofNat 358299905475, Int.negSucc 379097103841, Int.ofNat 215325535790, Int.ofNat 76817708447, Int.negSucc 350531695697,
    Int.ofNat 445417711820, Int.negSucc 273195226143, Int.negSucc 71139985307, Int.ofNat 354298416135, Int.negSucc 395710935161, Int.ofNat 142645814715, Int.ofNat 230387894866, Int.negSucc 339674339505,
    Int.ofNat 85007886978, Int.ofNat 154399327462, Int.negSucc 121481847516, Int.negSucc 5549990112, Int.ofNat 37698961069, Int.negSucc 13509846854, Int.negSucc 45742762, Int.ofNat 3755614435,
    Int.negSucc 3055932303, Int.negSucc 602817364, Int.ofNat 1034968189, Int.ofNat 277459199, Int.negSucc 123046914, Int.negSucc 102652220, Int.negSucc 45583403, Int.negSucc 17215558
],
  [
    Int.negSucc 8025514830634, Int.negSucc 8383438196220, Int.ofNat 892743348509, Int.ofNat 88347208299, Int.ofNat 235321079594, Int.ofNat 1831918778459, Int.negSucc 2102921257106, Int.ofNat 74723205378,
    Int.ofNat 758432583691, Int.negSucc 885886176692, Int.ofNat 2137565941168, Int.negSucc 2619045005533, Int.ofNat 465319735615, Int.ofNat 2307137807727, Int.negSucc 2876877528319, Int.ofNat 1247717965158,
    Int.ofNat 615293981266, Int.negSucc 1303526745649, Int.ofNat 849890340813, Int.negSucc 50475379960, Int.negSucc 449414128368, Int.ofNat 507121565614, Int.negSucc 296883524091, Int.ofNat 23512241308,
    Int.ofNat 198744214966, Int.negSucc 327295325582, Int.ofNat 341849639687, Int.negSucc 234668233634, Int.ofNat 30683682272, Int.ofNat 194589219316, Int.negSucc 332132721902, Int.ofNat 302816495577,
    Int.negSucc 108057342700, Int.negSucc 156164033526, Int.ofNat 321055621693, Int.negSucc 270922349674, Int.ofNat 45515517005, Int.ofNat 210301020152, Int.negSucc 295105265356, Int.ofNat 101437256247,
    Int.ofNat 154249217814, Int.negSucc 170707493626, Int.ofNat 10450485592, Int.ofNat 68246111043, Int.negSucc 30302620887, Int.negSucc 5796389892, Int.ofNat 7729020307, Int.negSucc 3735671709,
    Int.ofNat 368075741, Int.ofNat 1833607663, Int.negSucc 434336335, Int.negSucc 570172350, Int.negSucc 38590949, Int.ofNat 95494727, Int.ofNat 69760647, Int.ofNat 36879020
],
  [
    Int.ofNat 17102563490946, Int.ofNat 14104099724487, Int.negSucc 3031268259125, Int.ofNat 260139405011, Int.negSucc 1630046881274, Int.ofNat 153018865266, Int.ofNat 1799673408357, Int.negSucc 1338278687026,
    Int.ofNat 690904072475, Int.negSucc 852804515083, Int.negSucc 153305353203, Int.ofNat 2166709345387, Int.negSucc 2603687718319, Int.ofNat 785006578723, Int.ofNat 1296630534094, Int.negSucc 1887840799787,
    Int.ofNat 1086861043494, Int.negSucc 3337333985, Int.negSucc 543208796626, Int.ofNat 482499191773, Int.negSucc 180808273567, Int.negSucc 30433827057, Int.ofNat 53073762688, Int.ofNat 39691764245,
    Int.negSucc 131956957247, Int.ofNat 145166403419, Int.negSucc 62165663961, Int.negSucc 77919145900, Int.ofNat 202203888088, Int.negSucc 237086808569, Int.ofNat 149237651265, Int.ofNat 24971119278,
    Int.negSucc 194397558431, Int.ofNat 258346481955, Int.negSucc 162019316252, Int.negSucc 38339785454, Int.ofNat 204268580204, Int.negSucc 226502191544, Int.ofNat 75486683564, Int.ofNat 137031167507,
    Int.negSucc 187543353334, Int.ofNat 36129137391, Int.ofNat 90133233558, Int.negSucc 60742502286, Int.negSucc 8948642712, Int.ofNat 20206543849, Int.negSucc 5235556889, Int.negSucc 591702603,
    Int.ofNat 1986566712, Int.negSucc 1538933090, Int.negSucc 527200528, Int.ofNat 546503781, Int.ofNat 244141925, Int.negSucc 29332889, Int.negSucc 74147041, Int.negSucc 58694198
],
  [
    Int.negSucc 15821105593987, Int.negSucc 12849041945668, Int.ofNat 2443733604575, Int.ofNat 763482417438, Int.ofNat 1425559314052, Int.negSucc 1749147529234, Int.negSucc 66514939938, Int.ofNat 705111305750,
    Int.negSucc 578118291733, Int.ofNat 1331632285774, Int.negSucc 1731515693648, Int.ofNat 313947640510, Int.ofNat 1620173960922, Int.negSucc 2040075182040, Int.ofNat 870565377519, Int.ofNat 499091668252,
    Int.negSucc 1025650162317, Int.ofNat 707433938261, Int.negSucc 117693450924, Int.negSucc 269244969983, Int.ofNat 348513420280, Int.negSucc 251197634348, Int.ofNat 123852927228, Int.negSucc 27885217806,
    Int.negSucc 42725286964, Int.ofNat 107020701467, Int.negSucc 161655927597, Int.ofNat 179404517889, Int.negSucc 133322414200, Int.ofNat 23888067872, Int.ofNat 107675432882, Int.negSucc 193723317751,
    Int.ofNat 181542898526, Int.negSucc 67854565402, Int.negSucc 89941313747, Int.ofNat 189196958731, Int.negSucc 159788611891, Int.ofNat 25242393377, Int.ofNat 125170459991, Int.negSucc 168816660432,
    Int.ofNat 49972880635, Int.ofNat 93169217283, Int.negSucc 91671950816, Int.negSucc 1716604166, Int.ofNat 38954652720, Int.negSucc 13372875683, Int.negSucc 4797274348, Int.ofNat 3877185626,
    Int.negSucc 1722454924, Int.ofNat 24113790, Int.ofNat 1115701630, Int.negSucc 123803786, Int.negSucc 375250531, Int.negSucc 83217392, Int.ofNat 47650270, Int.ofNat 67827204
],
  [
    Int.ofNat 8774134886476, Int.ofNat 8145177459953, Int.negSucc 1098974277534, Int.negSucc 1908582484402, Int.ofNat 188172118026, Int.ofNat 1504217115532, Int.negSucc 988788439665, Int.ofNat 334950791446,
    Int.negSucc 479021426204, Int.negSucc 93748796915, Int.ofNat 1477921099124, Int.negSucc 1838436466696, Int.ofNat 570708543454, Int.ofNat 937591905097, Int.negSucc 1377930885262, Int.ofNat 785440671907,
    Int.ofNat 25606910104, Int.negSucc 431830337568, Int.ofNat 367209530711, Int.negSucc 104264748766, Int.negSucc 97742865581, Int.ofNat 148606370748, Int.negSucc 86445579004, Int.negSucc 15481076886,
    Int.ofNat 100831254272, Int.negSucc 139878551102, Int.ofNat 121809711790, Int.negSucc 52079832532, Int.negSucc 44354859834, Int.ofNat 126639294143, Int.negSucc 151858236623, Int.ofNat 99981385998,
    Int.ofNat 7224764623, Int.negSucc 113606448798, Int.ofNat 155537993733, Int.negSucc 98723009976, Int.negSucc 21915321275, Int.ofNat 121672641169, Int.negSucc 133011139925, Int.ofNat 39698109767,
    Int.ofNat 84324013011, Int.negSucc 105811344345, Int.ofNat 13345707257, Int.ofNat 53931430611, Int.negSucc 30481794348, Int.negSucc 8382044808, Int.ofNat 10968031751, Int.negSucc 1751226350,
    Int.negSucc 613220223, Int.ofNat 1103441953, Int.negSucc 779890720, Int.negSucc 438578710, Int.ofNat 288134959, Int.ofNat 208594762, Int.ofNat 11396984, Int.negSucc 60563876
],
  [
    Int.negSucc 2016989782789, Int.negSucc 2859539577141, Int.ofNat 753293303669, Int.ofNat 1534115290794, Int.negSucc 1502692190887, Int.negSucc 95571639637, Int.ofNat 657176034119, Int.negSucc 407743929257,
    Int.ofNat 826819396259, Int.negSucc 1173892168631, Int.ofNat 229944503379, Int.ofNat 1171018472340, Int.negSucc 1502614555622, Int.ofNat 644068116428, Int.ofNat 388561580993, Int.negSucc 798030921166,
    Int.ofNat 566735320666, Int.negSucc 125062680520, Int.negSucc 162952185293, Int.ofNat 215706028162, Int.negSucc 139847193243, Int.ofNat 57988579386, Int.negSucc 23026357894, Int.ofNat 24875677984,
    Int.negSucc 29553511446, Int.ofNat 12311786011, Int.ofNat 29934559417, Int.negSucc 78804100331, Int.ofNat 105624243388, Int.negSucc 87867732833, Int.ofNat 24248505292, Int.ofNat 58131021331,
    Int.negSucc 115246838252, Int.ofNat 111632108709, Int.negSucc 43384613134, Int.negSucc 53358208194, Int.ofNat 114392569106, Int.negSucc 96210848307, Int.ofNat 13400807008, Int.ofNat 76994160041,
    Int.negSucc 98710487568, Int.ofNat 23817409135, Int.ofNat 57670326748, Int.negSucc 49833930758, Int.negSucc 5675686008, Int.ofNat 22564551567, Int.negSucc 5377281597, Int.negSucc 3575441666,
    Int.ofNat 1822387324, Int.negSucc 748661057, Int.negSucc 63859767, Int.ofNat 673423123, Int.ofNat 15119555, Int.negSucc 251042811, Int.negSucc 100426294, Int.ofNat 28699103
],
  [
    Int.negSucc 2394019739868, Int.negSucc 2217338431807, Int.negSucc 926817575471, Int.ofNat 315506353433, Int.ofNat 1279918420578, Int.negSucc 891338487302, Int.ofNat 125527956087, Int.negSucc 237057328288,
    Int.negSucc 35368362262, Int.ofNat 1022713022763, Int.negSucc 1336822296821, Int.ofNat 424825724368, Int.ofNat 703657445064, Int.negSucc 1040557892096, Int.ofNat 586503163420, Int.ofNat 44149612212,
    Int.negSucc 365058361437, Int.ofNat 315828929536, Int.negSucc 103020914228, Int.negSucc 71040064135, Int.ofNat 133769292397, Int.negSucc 111718016232, Int.ofNat 56163781739, Int.negSucc 354375754,
    Int.negSucc 44593478391, Int.ofNat 75703162821, Int.negSucc 88212889441, Int.ofNat 74683611445, Int.negSucc 33006704020, Int.negSucc 26042271383, Int.ofNat 78322867235, Int.negSucc 96119272639,
    Int.ofNat 65419278570, Int.ofNat 1480547031, Int.negSucc 69022200618, Int.ofNat 96269513067, Int.negSucc 61385912874, Int.negSucc 13445998596, Int.ofNat 74695798821, Int.negSucc 79862464149,
    Int.ofNat 20615075629, Int.ofNat 53229560113, Int.negSucc 60745514406, Int.ofNat 3079692480, Int.ofNat 32778889882, Int.negSucc 15006657777, Int.negSucc 6666768421, Int.ofNat 5764733882,
    Int.negSucc 306363295, Int.negSucc 362698332, Int.ofNat 590732798, Int.negSucc 428507912, Int.negSucc 328441309, Int.ofNat 149877210, Int.ofNat 170496658, Int.ofNat 30098035
]
]

private def e1a_LHA_5_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 5301891715626, Int.ofNat 6333997504611, Int.ofNat 310932402984, Int.negSucc 1875382305838, Int.negSucc 7272013473, Int.ofNat 720002535643, Int.negSucc 294156802824, Int.ofNat 506428991078,
    Int.negSucc 835186978932, Int.ofNat 182335210333, Int.ofNat 870489621041, Int.negSucc 1139075258907, Int.ofNat 493774345189, Int.ofNat 301933028758, Int.negSucc 623967067342, Int.ofNat 446157700174,
    Int.negSucc 100999901395, Int.negSucc 122319460327, Int.ofNat 155189546365, Int.negSucc 82231385622, Int.ofNat 5499905132, Int.ofNat 25841949442, Int.negSucc 13922332679, Int.negSucc 16675989706,
    Int.ofNat 42073277857, Int.negSucc 47377203119, Int.ofNat 28900841103, Int.ofNat 7407230998, Int.negSucc 46436622500, Int.ofNat 69091416462, Int.negSucc 60892068949, Int.ofNat 21087855803,
    Int.ofNat 32503649940, Int.negSucc 70984707600, Int.ofNat 70637918301, Int.negSucc 28275968211, Int.negSucc 32719583766, Int.ofNat 70962735766, Int.negSucc 59043607628, Int.ofNat 6692220768,
    Int.ofNat 48778855159, Int.negSucc 58911202841, Int.ofNat 10536818361, Int.ofNat 36421943223, Int.negSucc 27277713622, Int.negSucc 6069514013, Int.ofNat 13097936064, Int.negSucc 1844705687,
    Int.negSucc 2378786948, Int.ofNat 812836505, Int.negSucc 379956840, Int.negSucc 63648068, Int.ofNat 433966715, Int.ofNat 55420758, Int.negSucc 173738412, Int.negSucc 94485122
],
  [
    Int.negSucc 8523779060767, Int.negSucc 9023700347039, Int.ofNat 1448699608854, Int.ofNat 1777985829074, Int.negSucc 868668283739, Int.negSucc 55847412949, Int.negSucc 125226230442, Int.ofNat 9682728849,
    Int.ofNat 729703693627, Int.negSucc 997565098462, Int.ofNat 325929910577, Int.ofNat 541368297403, Int.negSucc 811401900534, Int.ofNat 457603877925, Int.ofNat 45155493038, Int.negSucc 306976090852,
    Int.ofNat 272759656302, Int.negSucc 103938119012, Int.negSucc 36923942085, Int.ofNat 90871276252, Int.negSucc 80502379910, Int.ofNat 49408371301, Int.negSucc 23810575087, Int.ofNat 8051413581,
    Int.ofNat 4770580405, Int.negSucc 20602787804, Int.ofNat 38228844927, Int.negSucc 50251629175, Int.ofNat 46793470474, Int.negSucc 23753473083, Int.negSucc 13136468919, Int.ofNat 47794418143,
    Int.negSucc 61007515620, Int.ofNat 42864435129, Int.negSucc 410530944, Int.negSucc 43201233332, Int.ofNat 60852717983, Int.negSucc 38624407990, Int.negSucc 8908093356, Int.ofNat 47197854170,
    Int.negSucc 48860155058, Int.ofNat 10175752654, Int.ofNat 34418999635, Int.negSucc 35333425546, Int.negSucc 1213831300, Int.ofNat 20266728853, Int.negSucc 7253945226, Int.negSucc 4972535828,
    Int.ofNat 3056601275, Int.ofNat 200618373, Int.negSucc 211765547, Int.ofNat 339701342, Int.negSucc 247909946, Int.negSucc 248951697, Int.ofNat 85596594, Int.ofNat 139563832
],
  [
    Int.ofNat 9611434707873, Int.ofNat 8073997895103, Int.negSucc 2866613062529, Int.negSucc 359406321262, Int.ofNat 703871690327, Int.negSucc 201085712010, Int.ofNat 330222139850, Int.negSucc 605693767620,
    Int.ofNat 155686967586, Int.ofNat 649990770882, Int.negSucc 884195696453, Int.ofNat 392260093769, Int.ofNat 238798683841, Int.negSucc 499040558066, Int.ofNat 356225409580, Int.negSucc 75100191074,
    Int.negSucc 107719239732, Int.ofNat 132682122247, Int.negSucc 66784752482, Int.negSucc 5403854730, Int.ofNat 41339793759, Int.negSucc 40206703501, Int.ofNat 18545886671, Int.ofNat 7545353102,
    Int.negSucc 28692778246, Int.ofNat 39814088508, Int.negSucc 38083595632, Int.ofNat 22829360912, Int.ofNat 2745095051, Int.negSucc 29635155270, Int.ofNat 45989792049, Int.negSucc 41739106620,
    Int.ofNat 16238655481, Int.ofNat 19032542974, Int.negSucc 45094133119, Int.ofNat 45628864725, Int.negSucc 18557729192, Int.negSucc 20662624327, Int.ofNat 45024528506, Int.negSucc 36740478062,
    Int.ofNat 2819720793, Int.ofNat 31587954694, Int.negSucc 35591521015, Int.ofNat 3823730402, Int.ofNat 23447827157, Int.negSucc 14904629537, Int.negSucc 5456654960, Int.ofNat 7676021028,
    Int.negSucc 196781729, Int.negSucc 1583337734, Int.ofNat 282764924, Int.negSucc 186219284, Int.negSucc 47155957, Int.ofNat 285567405, Int.ofNat 65082575, Int.negSucc 128855962
],
  [
    Int.negSucc 5549971346931, Int.negSucc 2957953266331, Int.ofNat 2255694944274, Int.negSucc 903817651345, Int.negSucc 22914185564, Int.negSucc 2193851868, Int.ofNat 13798400137, Int.ofNat 506590155030,
    Int.negSucc 764932160336, Int.ofNat 267073489294, Int.ofNat 427536824297, Int.negSucc 652327626349, Int.ofNat 368637884460, Int.ofNat 41075549394, Int.negSucc 257282854466, Int.ofNat 231087280455,
    Int.negSucc 93495300267, Int.negSucc 21003292162, Int.ofNat 62700177310, Int.negSucc 51153203070, Int.ofNat 24722736729, Int.negSucc 7611163901, Int.ofNat 4738949177, Int.negSucc 9243088581,
    Int.ofNat 12418558003, Int.negSucc 8401739892, Int.negSucc 3525111958, Int.ofNat 19182178992, Int.negSucc 31307470697, Int.ofNat 32177583397, Int.negSucc 18589161281, Int.negSucc 5683238798,
    Int.ofNat 29437720878, Int.negSucc 39478424860, Int.ofNat 28551109672, Int.negSucc 1044780508, Int.negSucc 27540970024, Int.ofNat 39185239654, Int.negSucc 24598218145, Int.negSucc 6232454767,
    Int.ofNat 30375659539, Int.negSucc 30285209544, Int.ofNat 4631619815, Int.ofNat 22625958518, Int.negSucc 20628720847, Int.negSucc 2834726427, Int.ofNat 12555635145, Int.negSucc 3134880601,
    Int.negSucc 3547492057, Int.ofNat 1466528331, Int.ofNat 354763036, Int.negSucc 68693850, Int.ofNat 185692304, Int.negSucc 154938411, Int.negSucc 181110592, Int.ofNat 52721945
],
  [
    Int.negSucc 2124288484997, Int.negSucc 3334143938662, Int.ofNat 57298599805, Int.ofNat 987949281949, Int.negSucc 328419172246, Int.ofNat 145847603419, Int.negSucc 440199387388, Int.ofNat 160961754612,
    Int.ofNat 501468532385, Int.negSucc 709674559662, Int.ofNat 315136885119, Int.ofNat 197625560152, Int.negSucc 409603906604, Int.ofNat 290939074545, Int.negSucc 56315895050, Int.negSucc 97747380302,
    Int.ofNat 119669114869, Int.negSucc 63813267641, Int.ofNat 913799756, Int.ofNat 33361788793, Int.negSucc 38164839713, Int.ofNat 27159613431, Int.negSucc 12576406577, Int.negSucc 617909829,
    Int.ofNat 11477467022, Int.negSucc 20433572503, Int.ofNat 25812239370, Int.negSucc 25019125633, Int.ofNat 15972475289, Int.ofNat 483141033, Int.negSucc 18585685629, Int.ofNat 30370592988,
    Int.negSucc 28432378052, Int.ofNat 11922018534, Int.ofNat 11572244447, Int.negSucc 29335385828, Int.ofNat 30097139416, Int.negSucc 12319764300, Int.negSucc 13445273263, Int.ofNat 29133550166,
    Int.negSucc 23263967041, Int.ofNat 864415977, Int.ofNat 20857762945, Int.negSucc 21744695502, Int.ofNat 609667443, Int.ofNat 15137134746, Int.negSucc 8008130745, Int.negSucc 4306802506,
    Int.ofNat 4390914793, Int.ofNat 393290731, Int.negSucc 957470454, Int.ofNat 35081485, Int.negSucc 118528572, Int.negSucc 19113196, Int.ofNat 195623297, Int.ofNat 50670246
],
  [
    Int.ofNat 9051348229668, Int.ofNat 7585680308411, Int.negSucc 2261870447676, Int.negSucc 303624320577, Int.ofNat 138411360756, Int.ofNat 96002362147, Int.ofNat 377220970118, Int.negSucc 628879731129,
    Int.ofNat 219458136504, Int.ofNat 348751202621, Int.negSucc 535272871717, Int.ofNat 304743976203, Int.ofNat 35265848255, Int.negSucc 217042125496, Int.ofNat 195859531391, Int.negSucc 79988848076,
    Int.negSucc 16831673382, Int.ofNat 50845241181, Int.negSucc 38167515132, Int.ofNat 11870984898, Int.ofNat 5826206820, Int.negSucc 9358673340, Int.ofNat 2962016558, Int.ofNat 6648807617,
    Int.negSucc 14001127240, Int.ofNat 16082719271, Int.negSucc 11432884597, Int.ofNat 1321857337, Int.ofNat 11296674424, Int.negSucc 21106927699, Int.ofNat 22870489567, Int.negSucc 14370244254,
    Int.negSucc 2181529592, Int.ofNat 18677989545, Int.negSucc 26164893327, Int.ofNat 19421798567, Int.negSucc 1064317603, Int.negSucc 18026437388, Int.ofNat 25718130058, Int.negSucc 15925634883,
    Int.negSucc 4550987155, Int.ofNat 20067391537, Int.negSucc 19053597525, Int.ofNat 1714417445, Int.ofNat 15063647636, Int.negSucc 12169117751, Int.negSucc 2991350191, Int.ofNat 7857597315,
    Int.negSucc 1217140745, Int.negSucc 2451632654, Int.ofNat 676080132, Int.ofNat 328125813, Int.ofNat 7117414, Int.ofNat 110240963, Int.negSucc 111329377, Int.negSucc 130123473
],
  [
    Int.negSucc 9907229213377, Int.negSucc 7106466388215, Int.ofNat 2650185264651, Int.negSucc 185758820252, Int.ofNat 65346557768, Int.negSucc 403688467396, Int.ofNat 142765556021, Int.ofNat 401726127659,
    Int.negSucc 577891001682, Int.ofNat 264479740515, Int.ofNat 162550459965, Int.negSucc 345858344697, Int.ofNat 246792333518, Int.negSucc 45742272783, Int.negSucc 88039542580, Int.ofNat 108522324755,
    Int.negSucc 61142618096, Int.ofNat 6871102510, Int.ofNat 22881071478, Int.negSucc 27615405625, Int.ofNat 20080853448, Int.negSucc 11314669829, Int.ofNat 5842084615, Int.negSucc 2884898596,
    Int.negSucc 19441991, Int.ofNat 4527332411, Int.negSucc 10458537966, Int.ofNat 15466110326, Int.negSucc 16720232583, Int.ofNat 11769014613, Int.negSucc 1156470331, Int.negSucc 11433741888,
    Int.ofNat 20106769561, Int.negSucc 19359143594, Int.ofNat 8631212572, Int.ofNat 7343444592, Int.negSucc 19524951821, Int.ofNat 20063984993, Int.negSucc 8187744788, Int.negSucc 9102148332,
    Int.ofNat 19326871911, Int.negSucc 14832929199, Int.negSucc 250429430, Int.ofNat 14036823991, Int.negSucc 13467149050, Int.negSucc 837843796, Int.ofNat 10020229590, Int.negSucc 4256862666,
    Int.negSucc 3362977407, Int.ofNat 2544617051, Int.ofNat 590006943, Int.negSucc 586623116, Int.negSucc 67682456, Int.negSucc 81621978, Int.negSucc 3269571, Int.ofNat 139183625
],
  [
    Int.ofNat 4185332626980, Int.ofNat 2614035338906, Int.negSucc 1128638444751, Int.ofNat 133705415955, Int.ofNat 51755714747, Int.ofNat 285319536670, Int.negSucc 500506787479, Int.ofNat 204282585384,
    Int.ofNat 276514618666, Int.negSucc 453244121582, Int.ofNat 261561030020, Int.ofNat 30942531605, Int.negSucc 187720769511, Int.ofNat 168892559657, Int.negSucc 67418883740, Int.negSucc 17376087206,
    Int.ofNat 46739710352, Int.negSucc 34315765510, Int.ofNat 9282972324, Int.ofNat 8655969241, Int.negSucc 14450773537, Int.ofNat 11251872032, Int.negSucc 4248017213, Int.negSucc 3160605452,
    Int.ofNat 9122421191, Int.negSucc 12631252974, Int.ofNat 12932355070, Int.negSucc 9191888070, Int.ofNat 1959193481, Int.ofNat 7099836223, Int.negSucc 14362195926, Int.ofNat 16162597140,
    Int.negSucc 10659594751, Int.negSucc 635508947, Int.ofNat 12162807590, Int.negSucc 17660124197, Int.ofNat 13241780506, Int.negSucc 873278096, Int.negSucc 12033705533, Int.ofNat 17151964604,
    Int.negSucc 10252623204, Int.negSucc 3498646852, Int.ofNat 13408995305, Int.negSucc 12067616153, Int.ofNat 143572396, Int.ofNat 10260002263, Int.negSucc 7089276182, Int.negSucc 2857452043,
    Int.ofNat 4917124050, Int.negSucc 177803176, Int.negSucc 1685839504, Int.ofNat 227338609, Int.ofNat 277713004, Int.ofNat 46962177, Int.ofNat 60002453, Int.negSucc 82313725
]
]

private def e1a_LHA_5_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 2718877369394, Int.ofNat 2039433463638, Int.negSucc 706981494917, Int.ofNat 87692971999, Int.negSucc 240682807752, Int.ofNat 172669522430, Int.ofNat 295205691108, Int.negSucc 501042441031,
    Int.ofNat 233493539249, Int.ofNat 142129244794, Int.negSucc 299299015575, Int.ofNat 211777944655, Int.negSucc 37362722608, Int.negSucc 79041422489, Int.ofNat 96790691928, Int.negSucc 55526897779,
    Int.ofNat 8533110188, Int.ofNat 16575201333, Int.negSucc 19693700217, Int.ofNat 12262580632, Int.negSucc 4565115602, Int.ofNat 1199351843, Int.negSucc 1586288712, Int.ofNat 3681693273,
    Int.negSucc 4796117001, Int.ofNat 3727965786, Int.negSucc 73853376, Int.negSucc 5205258606, Int.ofNat 9880723916, Int.negSucc 11889367028, Int.ofNat 9075605693, Int.negSucc 1959280886,
    Int.negSucc 6955191362, Int.ofNat 13444505330, Int.negSucc 13331725582, Int.ofNat 6237579506, Int.ofNat 4682332308, Int.negSucc 13125542924, Int.ofNat 13529632992, Int.negSucc 5408574274,
    Int.negSucc 6260071087, Int.ofNat 12883841376, Int.negSucc 9519289559, Int.negSucc 755332056, Int.ofNat 9559967585, Int.negSucc 8243165224, Int.negSucc 1460384292, Int.ofNat 6535472652,
    Int.negSucc 2049652993, Int.negSucc 2484539218, Int.ofNat 1376244457, Int.ofNat 585513953, Int.negSucc 325423778, Int.negSucc 112081688, Int.negSucc 60489088, Int.ofNat 14063596
],
  [
    Int.negSucc 6437266878981, Int.negSucc 4634561006686, Int.ofNat 1546486185565, Int.ofNat 17805397304, Int.ofNat 148014846153, Int.negSucc 471927178559, Int.ofNat 198125383094, Int.ofNat 247542260456,
    Int.negSucc 391207009880, Int.ofNat 221582149114, Int.ofNat 29677754951, Int.negSucc 164702611556, Int.ofNat 147419383135, Int.negSucc 57836088749, Int.negSucc 17418628099, Int.ofNat 44022026250,
    Int.negSucc 33176899631, Int.ofNat 10730773000, Int.ofNat 6108086530, Int.negSucc 12504528929, Int.ofNat 11486794155, Int.negSucc 7499969360, Int.ofNat 3262902848, Int.ofNat 285113295,
    Int.negSucc 3515488935, Int.ofNat 6288764009, Int.negSucc 8503840992, Int.ofNat 8933027185, Int.negSucc 6854082674, Int.ofNat 2111657656, Int.ofNat 4338632499, Int.negSucc 9624370460,
    Int.ofNat 11423037472, Int.negSucc 7856919838, Int.ofNat 41620633, Int.ofNat 7996638410, Int.negSucc 12139617239, Int.ofNat 9212908457, Int.negSucc 680398958, Int.negSucc 8097385492,
    Int.ofNat 11572924240, Int.negSucc 6758649255, Int.negSucc 2649841706, Int.ofNat 9066888090, Int.negSucc 7647269989, Int.negSucc 526952390, Int.ofNat 6884658194, Int.negSucc 4086104196,
    Int.negSucc 2323725487, Int.ofNat 3024840557, Int.ofNat 224046886, Int.negSucc 1107161012, Int.ofNat 10625279, Int.ofNat 206428780, Int.ofNat 68837582, Int.ofNat 30155683
],
  [
    Int.ofNat 5581028679899, Int.ofNat 4378636807989, Int.negSucc 1276573232354, Int.negSucc 341607357794, Int.ofNat 235859740668, Int.ofNat 293334135018, Int.negSucc 440605354885, Int.ofNat 197471455975,
    Int.ofNat 122329746962, Int.negSucc 262988657668, Int.ofNat 188430672004, Int.negSucc 32466692634, Int.negSucc 71898237039, Int.ofNat 87948787913, Int.negSucc 50754128859, Int.ofNat 7943160755,
    Int.ofNat 14752999785, Int.negSucc 16833749853, Int.ofNat 8895547203, Int.negSucc 714543667, Int.negSucc 3320312061, Int.ofNat 3095167476, Int.negSucc 466917481, Int.negSucc 2714217799,
    Int.ofNat 5094263964, Int.negSucc 5798060873, Int.ofNat 4586551301, Int.negSucc 1373793704, Int.negSucc 2839384224, Int.ofNat 6817732220, Int.negSucc 8673947034, Int.ofNat 7031291797,
    Int.negSucc 2169846137, Int.negSucc 4396149930, Int.ofNat 9146579820, Int.negSucc 9404460784, Int.ofNat 4651400457, Int.ofNat 3122643836, Int.negSucc 8972742298, Int.ofNat 9294963868,
    Int.negSucc 3737387264, Int.negSucc 4432950116, Int.ofNat 8806893329, Int.negSucc 6171491105, Int.negSucc 855521478, Int.ofNat 6536422970, Int.negSucc 5184927595, Int.negSucc 1458120563,
    Int.ofNat 4349228925, Int.negSucc 955691158, Int.negSucc 1806911664, Int.ofNat 738196916, Int.ofNat 495245385, Int.negSucc 170216090, Int.negSucc 112967634, Int.negSucc 49841725
],
  [
    Int.negSucc 1722068101242, Int.negSucc 1782459920483, Int.ofNat 448504653008, Int.ofNat 343114599375, Int.negSucc 465179070428, Int.ofNat 178248903572, Int.ofNat 202912799388, Int.negSucc 351225301480,
    Int.ofNat 206735009981, Int.ofNat 26806927366, Int.negSucc 152060934212, Int.ofNat 134916804745, Int.negSucc 51552545916, Int.negSucc 18138784269, Int.ofNat 42579950400, Int.negSucc 32312680154,
    Int.ofNat 11446676196, Int.ofNat 3810006867, Int.negSucc 9402275475, Int.ofNat 8525797235, Int.negSucc 5480634405, Int.ofNat 3049589641, Int.negSucc 1780586197, Int.ofNat 1158127757,
    Int.negSucc 354330819, Int.negSucc 1184316832, Int.ofNat 3236292796, Int.negSucc 5321629999, Int.ofNat 6247013745, Int.negSucc 5289849347, Int.ofNat 2098854016, Int.ofNat 2491247457,
    Int.negSucc 6544502171, Int.ofNat 8119187493, Int.negSucc 5747938991, Int.ofNat 343002366, Int.ofNat 5504057379, Int.negSucc 8523681906, Int.ofNat 6436442418, Int.negSucc 537604067,
    Int.negSucc 5683559081, Int.ofNat 8054684527, Int.negSucc 4418517169, Int.negSucc 2066465873, Int.ofNat 6246802551, Int.negSucc 5015234111, Int.negSucc 796012408, Int.ofNat 4839465397,
    Int.negSucc 2362566650, Int.negSucc 1924706403, Int.ofNat 1892272301, Int.ofNat 390585525, Int.negSucc 733979317, Int.negSucc 81143915, Int.ofNat 150835762, Int.ofNat 69918838
],
  [
    Int.negSucc 1449213524103, Int.negSucc 849401980990, Int.ofNat 245200065081, Int.ofNat 67088188541, Int.ofNat 185443644974, Int.negSucc 411105139984, Int.ofNat 215141200272, Int.ofNat 110732911613,
    Int.negSucc 246131900311, Int.ofNat 172135769403, Int.negSucc 27563160352, Int.negSucc 67332749509, Int.ofNat 80958926226, Int.negSucc 45664743237, Int.ofNat 6231410771, Int.ofNat 14275940878,
    Int.negSucc 15746032649, Int.ofNat 8081229838, Int.negSucc 70161733, Int.negSucc 4310894290, Int.ofNat 4912855907, Int.negSucc 3408558508, Int.ofNat 979160116, Int.ofNat 1283416309,
    Int.negSucc 3240637750, Int.ofNat 4484652005, Int.negSucc 4732116928, Int.ofNat 3832837184, Int.negSucc 1447274075, Int.negSucc 1632781323, Int.ofNat 4726946459, Int.negSucc 6303666425,
    Int.ofNat 5305088831, Int.negSucc 1913385612, Int.negSucc 2864997069, Int.ofNat 6386269948, Int.negSucc 6691765338, Int.ofNat 3341356760, Int.ofNat 2163155918, Int.negSucc 6289816317,
    Int.ofNat 6486545086, Int.negSucc 2424298998, Int.negSucc 3279473002, Int.ofNat 6072082953, Int.negSucc 4047009258, Int.negSucc 940411598, Int.ofNat 4680849046, Int.negSucc 3192820825,
    Int.negSucc 1480409924, Int.ofNat 2896481509, Int.negSucc 279098081, Int.negSucc 1311336693, Int.ofNat 351762636, Int.ofNat 403031233, Int.negSucc 82712025, Int.negSucc 106944608
],
  [
    Int.ofNat 2834062951348, Int.ofNat 2494944466197, Int.negSucc 629690215089, Int.negSucc 437731494295, Int.ofNat 310572323541, Int.ofNat 180921843993, Int.negSucc 342927104871, Int.ofNat 187462089521,
    Int.ofNat 26145574690, Int.negSucc 138113524944, Int.ofNat 122571415120, Int.negSucc 46836284528, Int.negSucc 16799836916, Int.ofNat 39427020129, Int.negSucc 30553571364, Int.ofNat 11763380331,
    Int.ofNat 2016326746, Int.negSucc 7169361060, Int.ofNat 6123914636, Int.negSucc 3211118980, Int.ofNat 1011685732, Int.negSucc 267663689, Int.ofNat 730192309, Int.negSucc 1412695128,
    Int.ofNat 1924681542, Int.negSucc 1480010157, Int.ofNat 319367910, Int.ofNat 1557408225, Int.negSucc 3472042779, Int.ofNat 4464961995, Int.negSucc 4174531415, Int.ofNat 1895521167,
    Int.ofNat 1366644292, Int.negSucc 4419488305, Int.ofNat 5803328114, Int.negSucc 4129688400, Int.ofNat 377699269, Int.ofNat 3793206619, Int.negSucc 6018574889, Int.ofNat 4462446430,
    Int.negSucc 284322098, Int.negSucc 4022914589, Int.ofNat 5556881220, Int.negSucc 2854703575, Int.negSucc 1682567962, Int.ofNat 4377826281, Int.negSucc 3145508502, Int.negSucc 976472127,
    Int.ofNat 3309083157, Int.negSucc 1213584437, Int.negSucc 1508181916, Int.ofNat 1118907744, Int.ofNat 422138197, Int.negSucc 470535936, Int.negSucc 119873293, Int.ofNat 114131536
],
  [
    Int.negSucc 3259474142826, Int.negSucc 3075841528438, Int.ofNat 868900376157, Int.ofNat 368964140211, Int.negSucc 487944898674, Int.ofNat 183446211253, Int.ofNat 105303090223, Int.negSucc 219053120922,
    Int.ofNat 158048561863, Int.negSucc 26517083892, Int.negSucc 62112710971, Int.ofNat 74921318069, Int.negSucc 42844780688, Int.ofNat 5717414621, Int.ofNat 14256605854, Int.negSucc 15948144591,
    Int.ofNat 8699803591, Int.negSucc 833406823, Int.negSucc 3633554249, Int.ofNat 4692704701, Int.negSucc 3758250485, Int.ofNat 2313000432, Int.negSucc 916075480, Int.negSucc 205487215,
    Int.ofNat 1216159709, Int.negSucc 2263266842, Int.ofNat 3011003605, Int.negSucc 3456126925, Int.ofNat 2879266433, Int.negSucc 1410436371, Int.negSucc 826845887, Int.ofNat 3235753329,
    Int.negSucc 4414421525, Int.ofNat 4018394149, Int.negSucc 1575391198, Int.negSucc 1895476314, Int.ofNat 4360695464, Int.negSucc 4815428956, Int.ofNat 2413722956, Int.ofNat 1549674828,
    Int.negSucc 4317565782, Int.ofNat 4492043815, Int.negSucc 1625605254, Int.negSucc 2430492005, Int.ofNat 4169982514, Int.negSucc 2537024620, Int.negSucc 879012331, Int.ofNat 3196554984,
    Int.negSucc 1903246412, Int.negSucc 1242467364, Int.ofNat 1871407387, Int.ofNat 33710179, Int.negSucc 911556462, Int.ofNat 134421422, Int.ofNat 310384577, Int.negSucc 31573165
],
  [
    Int.ofNat 2115526419990, Int.ofNat 1737226312660, Int.negSucc 717234202096, Int.ofNat 95956550955, Int.ofNat 190839429003, Int.negSucc 293783080783, Int.ofNat 181060212874, Int.ofNat 20281764956,
    Int.negSucc 132310594152, Int.ofNat 116623868432, Int.negSucc 42623453620, Int.negSucc 17753146113, Int.ofNat 38657243564, Int.negSucc 29347480601, Int.ofNat 10742632034, Int.ofNat 2385109601,
    Int.negSucc 6645734658, Int.ofNat 5111736948, Int.negSucc 1804843201, Int.negSucc 624378760, Int.ofNat 1414279781, Int.negSucc 995511780, Int.negSucc 96470038, Int.ofNat 1163824744,
    Int.negSucc 1981494510, Int.ofNat 2230957108, Int.negSucc 1825278486, Int.ofNat 809346182, Int.ofNat 782322946, Int.negSucc 2285566959, Int.ofNat 3359178596, Int.negSucc 3225778107,
    Int.ofNat 1711360907, Int.ofNat 611784871, Int.negSucc 3082449232, Int.ofNat 4087880330, Int.negSucc 3076767779, Int.ofNat 496846964, Int.ofNat 2690632629, Int.negSucc 4200730240,
    Int.ofNat 3131040483, Int.negSucc 316489009, Int.negSucc 2873231380, Int.ofNat 3894406975, Int.negSucc 1805572991, Int.negSucc 1236313004, Int.ofNat 2955791401, Int.negSucc 2063571211,
    Int.negSucc 827260043, Int.ofNat 2290270363, Int.negSucc 628092852, Int.negSucc 1141323957, Int.ofNat 655647891, Int.ofNat 374812565, Int.negSucc 296101231, Int.negSucc 118410202
]
]

private def e1a_LHA_5_r0_e0_M : List (List Int) := e1a_LHA_5_r0_e0_p0 ++ e1a_LHA_5_r0_e0_p1 ++ e1a_LHA_5_r0_e0_p2 ++ e1a_LHA_5_r0_e0_p3 ++ e1a_LHA_5_r0_e0_p4 ++ e1a_LHA_5_r0_e0_p5 ++ e1a_LHA_5_r0_e0_p6
private def e1a_LHA_5_r0_e0 : List (List Int) × Nat := (e1a_LHA_5_r0_e0_M, 369758759758342254)
private def e1a_LHA_5_r0 : List (List (List Int) × Nat) := [e1a_LHA_5_r0_e0]

private def e1a_LHA_5_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 20021949552471153, Int.negSucc 8074555491985308, Int.ofNat 8926959803033861, Int.negSucc 9701257549062200, Int.ofNat 9378567593100258, Int.negSucc 6872775197116193, Int.ofNat 1752731618826200, Int.ofNat 4991617296964627,
    Int.negSucc 10676177992370534, Int.ofNat 12347580234117763, Int.negSucc 9399406505964894, Int.ofNat 4046793612033062, Int.ofNat 750999949557458, Int.negSucc 3459217589831105, Int.ofNat 5429037564020127, Int.negSucc 7997905887659521,
    Int.ofNat 7350934844263633, Int.negSucc 816750117766239, Int.negSucc 5151839367504220, Int.ofNat 6627826159652110, Int.negSucc 6509928666333937, Int.negSucc 2157263540596825, Int.ofNat 20654037011739884, Int.negSucc 17869556341291686,
    Int.negSucc 20190904452304195, Int.ofNat 41149821675137302, Int.negSucc 4270843008383576, Int.negSucc 39365419558921775, Int.ofNat 26359561899321196, Int.ofNat 17481936849677119, Int.negSucc 28868347221202212, Int.ofNat 3980092219192545,
    Int.ofNat 15781406952583362, Int.negSucc 11898041288422278, Int.negSucc 739159671861488, Int.ofNat 6462335090760095, Int.negSucc 4320955021769312, Int.ofNat 290527737175279, Int.ofNat 1678322839598566, Int.negSucc 1420291740849788,
    Int.ofNat 446548954872437, Int.ofNat 162011422499016, Int.negSucc 272968983025867, Int.ofNat 165479697329285, Int.negSucc 53338808030253, Int.negSucc 2100833989468, Int.ofNat 15289997514667, Int.negSucc 11902511246111,
    Int.ofNat 6310926495777, Int.negSucc 2690256466097, Int.ofNat 977241089261, Int.negSucc 311160016560, Int.ofNat 87190149451, Int.negSucc 21126061558, Int.ofNat 4402277745, Int.negSucc 1395265690
],
  [
    Int.ofNat 41454711964740772, Int.ofNat 15919465743843254, Int.negSucc 17649838957522778, Int.ofNat 19263163344545829, Int.negSucc 18737247215827592, Int.ofNat 13886169248101494, Int.negSucc 3788934850787796, Int.negSucc 9657921011423841,
    Int.ofNat 21115444064596418, Int.negSucc 24544735664754904, Int.ofNat 18446613682742677, Int.negSucc 7039340900070284, Int.negSucc 3599917555136402, Int.ofNat 9793618851884266, Int.negSucc 13503644573330404, Int.ofNat 17139203608581670,
    Int.negSucc 13547431975594233, Int.negSucc 1872436335150246, Int.ofNat 15580374191231434, Int.negSucc 18981449958762303, Int.ofNat 17353242274525818, Int.ofNat 2909166860191782, Int.negSucc 43904854513863176, Int.ofNat 42864617618218269,
    Int.ofNat 30927933571216275, Int.negSucc 76664783885934679, Int.ofNat 11804658701755836, Int.ofNat 69262476447828649, Int.negSucc 45557007419886367, Int.negSucc 34745434021082214, Int.ofNat 52853700724854426, Int.negSucc 4001930077040526,
    Int.negSucc 32223127151504535, Int.ofNat 22494201490927057, Int.ofNat 2723296507694642, Int.negSucc 13341817389128158, Int.ofNat 8508263540352845, Int.negSucc 359631234375807, Int.negSucc 3458249377238904, Int.ofNat 2841057593733927,
    Int.negSucc 867542387885449, Int.negSucc 337445320796404, Int.ofNat 546049472263103, Int.negSucc 326749589106862, Int.ofNat 103462138997381, Int.ofNat 5521921325731, Int.negSucc 30790418648146, Int.ofNat 23664684301395,
    Int.negSucc 12471181151440, Int.ofNat 5293431738067, Int.negSucc 1915785034082, Int.ofNat 607863656247, Int.negSucc 169776306347, Int.ofNat 41130897507, Int.negSucc 8703731203, Int.ofNat 2827001418
],
  [
    Int.negSucc 44478248361423490, Int.negSucc 15235843462009537, Int.ofNat 17035670042708531, Int.negSucc 18832962903884419, Int.ofNat 18656085819699151, Int.negSucc 14283901736551044, Int.ofNat 4621313070595075, Int.ofNat 8701502420128109,
    Int.negSucc 20482936689718281, Int.ofNat 24365104432205821, Int.negSucc 18046176272666211, Int.ofNat 5062477032558396, Int.ofNat 8232647273017448, Int.negSucc 16642370887355025, Int.ofNat 20155959582140883, Int.negSucc 20398471595381537,
    Int.ofNat 11375537592530591, Int.ofNat 9733601197883036, Int.negSucc 27963327577520008, Int.ofNat 32880819526724973, Int.negSucc 28325263103897873, Int.ofNat 1353921641487415, Int.ofNat 49331740430849676, Int.negSucc 60207670587931063,
    Int.negSucc 6551323147363247, Int.ofNat 61514100543865302, Int.negSucc 20091634897280350, Int.negSucc 44323825220130793, Int.ofNat 26872344879901201, Int.ofNat 33593644897756724, Int.negSucc 39531550992617850, Int.negSucc 6307258524164416,
    Int.ofNat 33466103865188872, Int.negSucc 18683881281657285, Int.negSucc 6052670453684979, Int.ofNat 14287619918232368, Int.negSucc 8001731410206488, Int.negSucc 289228989594246, Int.ofNat 3720185195349695, Int.negSucc 2814598407268502,
    Int.ofNat 780577171321494, Int.ofNat 379621904141138, Int.negSucc 546308241264601, Int.ofNat 314116032356125, Int.negSucc 93994850125846, Int.negSucc 9319784120644, Int.ofNat 31342382114223, Int.negSucc 23221867529649,
    Int.ofNat 12019576629041, Int.negSucc 5036860652729, Int.ofNat 1803087574806, Int.negSucc 566113127002, Int.ofNat 156568281764, Int.negSucc 37916326508, Int.ofNat 8371020925, Int.negSucc 2886533202
],
  [
    Int.ofNat 46352997000514479, Int.ofNat 14114769075686200, Int.negSucc 16008603080798659, Int.ofNat 18079038369816925, Int.negSucc 18451242494654435, Int.ofNat 14868147143822825, Int.negSucc 5959495321740229, Int.negSucc 7123790293556838,
    Int.ofNat 19544967825248933, Int.negSucc 24646297593397912, Int.ofNat 18979815033707865, Int.negSucc 4854083643136623, Int.negSucc 11459556357863509, Int.ofNat 23103802915714511, Int.negSucc 27520936206822844, Int.ofNat 25107352470858133,
    Int.negSucc 11063703045199950, Int.negSucc 15691989895707668, Int.ofNat 39145657706889109, Int.negSucc 46903943541960339, Int.ofNat 40801675790886466, Int.negSucc 8349513330995970, Int.negSucc 51969111999639366, Int.ofNat 77826163032303808,
    Int.negSucc 22707021895176352, Int.negSucc 41358227988836257, Int.ofNat 29595623690405163, Int.ofNat 12782841976068023, Int.negSucc 3770998321557541, Int.negSucc 30398547846588500, Int.ofNat 21309379780393380, Int.ofNat 18952213469963383,
    Int.negSucc 33511771414980415, Int.ofNat 12725327483179507, Int.ofNat 10381081424261431, Int.negSucc 14997396230519786, Int.ofNat 6891119299171032, Int.ofNat 1298449423894404, Int.negSucc 4023815263911633, Int.ofNat 2692123709679482,
    Int.negSucc 610645422722255, Int.negSucc 452175415092328, Int.ofNat 545154752689317, Int.negSucc 292718548539281, Int.ofNat 78740792726642, Int.ofNat 15131444279380, Int.negSucc 32011412020000, Int.ofNat 22418857846362,
    Int.negSucc 11271677594723, Int.ofNat 4624975348925, Int.negSucc 1625882264063, Int.ofNat 501703450756, Int.negSucc 136537487913, Int.ofNat 33031760579, Int.negSucc 7746553502, Int.ofNat 2846141424
],
  [
    Int.negSucc 44732639910290254, Int.negSucc 12594464955293497, Int.ofNat 14575126767236028, Int.negSucc 16957269730041051, Int.ofNat 18024769053067905, Int.negSucc 15520403154455098, Int.ofNat 7741818317382386, Int.ofNat 4850407948847723,
    Int.negSucc 18127288228691609, Int.ofNat 25411481316196290, Int.negSucc 22049324999849292, Int.ofNat 8607677947413237, Int.ofNat 9536502464247514, Int.negSucc 24598515260857897, Int.ofNat 31731710688057058, Int.negSucc 29861152471865776,
    Int.ofNat 14804652162831298, Int.ofNat 13913911202807400, Int.negSucc 40823250830228763, Int.ofNat 52557403256689360, Int.negSucc 48912293411432604, Int.ofNat 17228063259468737, Int.ofNat 46445225348962623, Int.negSucc 85117242456805838,
    Int.ofNat 45463594721231635, Int.ofNat 21598793041633721, Int.negSucc 35949775888467974, Int.ofNat 14915603135030723, Int.negSucc 15554991180027029, Int.ofNat 24323334490709221, Int.negSucc 2778293861723464, Int.negSucc 29183788009117192,
    Int.ofNat 30589624467073881, Int.negSucc 5384748546631351, Int.negSucc 14296882045492482, Int.ofNat 14628418128531759, Int.negSucc 5021222432055617, Int.negSucc 2509205835611394, Int.ofNat 4205767615768124, Int.negSucc 2400725202125992,
    Int.ofNat 347043101578788, Int.ofNat 547576559915380, Int.negSucc 537067146223072, Int.ofNat 261431257778960, Int.negSucc 58389405521778, Int.negSucc 22231758443895, Int.ofNat 32463693322486, Int.negSucc 21180298984320,
    Int.ofNat 10241569104597, Int.negSucc 4082319279123, Int.ofNat 1399513618822, Int.negSucc 421606166070, Int.ofNat 112206403863, Int.negSucc 27090829694, Int.ofNat 6781725792, Int.negSucc 2579707834
],
  [
    Int.ofNat 39320533956520761, Int.ofNat 10743520291596519, Int.negSucc 12765597625875610, Int.ofNat 15429465694254378, Int.negSucc 17252898256086595, Int.ofNat 16062113228229319, Int.negSucc 9847328171418984, Int.negSucc 1759497026490525,
    Int.ofNat 15709217109956830, Int.negSucc 25800509647416782, Int.ofNat 26463665563952101, Int.negSucc 16254470297034299, Int.negSucc 1293302551384681, Int.ofNat 18779537351326142, Int.negSucc 30039257939176337, Int.ofNat 32628515384055796,
    Int.negSucc 22196729341479725, Int.negSucc 2747447953516696, Int.ofNat 29460038957562439, Int.negSucc 45329582356009516, Int.ofNat 48661983824218717, Int.negSucc 26123040597458367, Int.negSucc 31032944050735055, Int.ofNat 76221438837478868,
    Int.negSucc 54025391232992818, Int.negSucc 6483240947952578, Int.ofNat 36154995129834939, Int.negSucc 30985598540982956, Int.ofNat 25315702505746070, Int.negSucc 15610922066525062, Int.negSucc 11869849178294417, Int.ofNat 33454583894290086,
    Int.negSucc 24007218797787706, Int.negSucc 2137397910206680, Int.ofNat 16525095339147551, Int.negSucc 12681436561871664, Int.ofNat 2499744414590059, Int.ofNat 3660767521474114, Int.negSucc 4108928119371887, Int.ofNat 1907171847255373,
    Int.negSucc 10556408346218, Int.negSucc 643331747013046, Int.ofNat 512160321008984, Int.negSucc 218808631663678, Int.ofNat 34063525720325, Int.ofNat 29632401674436, Int.negSucc 32297997390161, Int.ofNat 19439692913314,
    Int.negSucc 8961839046876, Int.ofNat 3444043161112, Int.negSucc 1143447884589, Int.ofNat 334141466423, Int.negSucc 86463876015, Int.ofNat 20793236963, Int.negSucc 5502232646, Int.ofNat 2031953840
],
  [
    Int.negSucc 32042915547348573, Int.negSucc 8672991635511243, Int.ofNat 10651932552885721, Int.negSucc 13488297780308149, Int.ofNat 16008871795990742, Int.negSucc 16247612065530798, Int.ofNat 12015257120932083, Int.negSucc 2125247020044885,
    Int.negSucc 11720733699407337, Int.ofNat 24368178932585512, Int.negSucc 29936905146448634, Int.ofNat 25139030379063238, Int.negSucc 11021203600841136, Int.negSucc 6749834250908280, Int.ofNat 22010353434938990, Int.negSucc 31447376461816431,
    Int.ofNat 30069676391503251, Int.negSucc 14124475488188796, Int.negSucc 8199487356870202, Int.ofNat 26818012633173968, Int.negSucc 39537328023078085, Int.ofNat 32527044588481880, Int.ofNat 8924092316246008, Int.negSucc 52700098140598845,
    Int.ofNat 47244211733537263, Int.negSucc 2171295423597431, Int.negSucc 29774155552338719, Int.ofNat 32976517044926523, Int.negSucc 24193697236150149, Int.ofNat 5775567261657589, Int.ofNat 20058650053176326, Int.negSucc 30697756815380633,
    Int.ofNat 14641453775924243, Int.ofNat 8422886808747606, Int.negSucc 16343196369210916, Int.ofNat 9258176993529370, Int.ofNat 254629123664392, Int.negSucc 4445649362228658, Int.ofNat 3642187827888067, Int.negSucc 1246952140887423,
    Int.negSucc 341511365260617, Int.ofNat 705655278342568, Int.negSucc 459887816787023, Int.ofNat 164837796764858, Int.negSucc 7784690474991, Int.negSucc 36076795190471, Int.ofNat 31107812201699, Int.negSucc 17170862776558,
    Int.ofNat 7490275180411, Int.negSucc 2755233036643, Int.ofNat 879867851970, Int.negSucc 247819580148, Int.ofNat 61982004735, Int.negSucc 14800897047, Int.ofNat 4021972431, Int.negSucc 1258268024
],
  [
    Int.ofNat 25716701143532226, Int.ofNat 6535462188664571, Int.negSucc 8360362355671084, Int.ofNat 11188316687162702, Int.negSucc 14208153006993307, Int.ofNat 15797936003007856, Int.negSucc 13803463309692397, Int.ofNat 6411960011500773,
    Int.ofNat 6066009988106838, Int.negSucc 19980357705573293, Int.ofNat 29908003038697781, Int.negSucc 31358304984819619, Int.ofNat 22876411892791116, Int.negSucc 7538965008647423, Int.negSucc 9698219082198721, Int.ofNat 25434962499322047,
    Int.negSucc 34195239823985714, Int.ofNat 29733226753049271, Int.negSucc 14995172838250840, Int.negSucc 3592448378413265, Int.ofNat 24438573293441760, Int.negSucc 34268812453849424, Int.ofNat 13279806071499171, Int.ofNat 22297897078654033,
    Int.negSucc 30040555155840828, Int.ofNat 5028741498963359, Int.ofNat 18895023500586161, Int.negSucc 23848012648271793, Int.ofNat 15170743944235518, Int.ofNat 2959541491534302, Int.negSucc 21391461850725449, Int.ofNat 22444189595563457,
    Int.negSucc 4604268309195867, Int.negSucc 12263704759521395, Int.ofNat 13799665523505467, Int.negSucc 5036660665870575, Int.negSucc 2643644538399025, Int.ofNat 4619572108975946, Int.negSucc 2825865043332720, Int.ofNat 523418183748966,
    Int.ofNat 631383836644259, Int.negSucc 702702204976379, Int.ofNat 375572352074694, Int.negSucc 103019695949084, Int.negSucc 17242976091537, Int.ofNat 40164368934290, Int.negSucc 28582981130196, Int.ofNat 14424630386639,
    Int.negSucc 5915664867498, Int.ofNat 2068053199881, Int.negSucc 630704730250, Int.ofNat 170123449209, Int.negSucc 40895505665, Int.ofNat 9641627287, Int.negSucc 2532898744, Int.ofNat 412468515
]
]

private def e1a_LHA_5_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 22242340586041571, Int.negSucc 4513256699215611, Int.ofNat 6070115011595584, Int.negSucc 8669341741091058, Int.ofNat 11869666605390397, Int.negSucc 14496401348401755, Int.ofNat 14673360043397416, Int.negSucc 10300398535483949,
    Int.ofNat 522344636244846, Int.ofNat 12697094599623915, Int.negSucc 25086856765170799, Int.ofNat 31896336338499290, Int.negSucc 29823523219525405, Int.ofNat 19272585880324308, Int.negSucc 3276174866218629, Int.negSucc 15477626278520053,
    Int.ofNat 31744615485289935, Int.negSucc 37661518474256063, Int.ofNat 31628505367527708, Int.negSucc 16303369736345533, Int.negSucc 8136841209215160, Int.ofNat 30557762295980525, Int.negSucc 28852052977473440, Int.ofNat 5171951982915531,
    Int.ofNat 10281091682506354, Int.negSucc 4272673752418103, Int.negSucc 7002965017477028, Int.ofNat 9771495528212340, Int.negSucc 3500552527900138, Int.negSucc 8648564175979166, Int.ofNat 17418990251220336, Int.negSucc 11861419674673964,
    Int.negSucc 3699275539664198, Int.ofNat 13103761019892827, Int.negSucc 9652551474758500, Int.ofNat 988274026292450, Int.ofNat 4133568852381636, Int.negSucc 4111033006629791, Int.ofNat 1797816447498305, Int.ofNat 125119954452419,
    Int.negSucc 791072831864628, Int.ofNat 620495673530197, Int.negSucc 265688212905100, Int.ofNat 41036245073947, Int.ofNat 37067820861988, Int.negSucc 40708608518071, Int.ofNat 24652791088432, Int.negSucc 11358354665891,
    Int.ofNat 4353946692232, Int.negSucc 1436006750663, Int.ofNat 415085051453, Int.negSucc 106492133365, Int.ofNat 24436867977, Int.negSucc 5627997252, Int.ofNat 1236373940, Int.ofNat 318251027
],
  [
    Int.ofNat 21566154326768034, Int.ofNat 2782768368357706, Int.negSucc 3987110904810455, Int.ofNat 6153071110137350, Int.negSucc 9161160691912372, Int.ofNat 12314054578083505, Int.negSucc 14205950311503528, Int.ofNat 12836321920596252,
    Int.negSucc 6622853338337014, Int.negSucc 3997070934677094, Int.ofNat 16304814231717400, Int.negSucc 26222201112326918, Int.ofNat 29668052234511557, Int.negSucc 25005866796271724, Int.ofNat 13277048615711811, Int.ofNat 4066092475803622,
    Int.negSucc 22904642229362915, Int.ofNat 35289698019810427, Int.negSucc 36790304324934091, Int.ofNat 27133622314581520, Int.negSucc 4859401942545641, Int.negSucc 22453620539280903, Int.ofNat 34058929399397039, Int.negSucc 22371464249476820,
    Int.ofNat 5066419357761380, Int.ofNat 2296410507919660, Int.negSucc 2588192100871795, Int.ofNat 2977311987501936, Int.negSucc 5919906900680914, Int.ofNat 10463826898949440, Int.negSucc 10784921170815580, Int.ofNat 2283508537246924,
    Int.ofNat 8593901624006930, Int.negSucc 11252561301759759, Int.ofNat 5055614982106640, Int.ofNat 2016641450769229, Int.negSucc 4479940141350242, Int.ofNat 3065212833112250, Int.negSucc 769960748074386, Int.negSucc 576659568213639,
    Int.ofNat 791297121525834, Int.negSucc 471982769768466, Int.ofNat 147850566036286, Int.ofNat 11128243425238, Int.negSucc 48256279132546, Int.ofNat 37239190631392, Int.negSucc 19602987293445, Int.ofNat 8236223492686,
    Int.negSucc 2933998980036, Int.ofNat 905313197279, Int.negSucc 245764379616, Int.ofNat 59513067051, Int.negSucc 12934606960, Int.ofNat 2840738492, Int.negSucc 285650924, Int.negSucc 784623667
],
  [
    Int.negSucc 22004811963278310, Int.negSucc 1472109530271408, Int.ofNat 2294800390776187, Int.negSucc 3897876999296893, Int.ofNat 6388000465651367, Int.negSucc 9486484018058660, Int.ofNat 12336280710200660, Int.negSucc 13352069115830125,
    Int.ofNat 10740315340742673, Int.negSucc 3854041035453566, Int.negSucc 6136247468609010, Int.ofNat 16442422558964236, Int.negSucc 23279674121683277, Int.ofNat 23987298212374584, Int.negSucc 18091862342490376, Int.ofNat 5735005741136530,
    Int.ofNat 10703665782010160, Int.negSucc 24674723456505250, Int.ofNat 30918734284935854, Int.negSucc 27584451602261276, Int.ofNat 11983325412790280, Int.ofNat 12447482729697597, Int.negSucc 29470441903784297, Int.ofNat 27086095202983112,
    Int.negSucc 12545361762869608, Int.negSucc 726179361477831, Int.ofNat 7974746881248127, Int.negSucc 10471304747213598, Int.ofNat 10443871548576510, Int.negSucc 8945506685567882, Int.ofNat 4151346141067372, Int.ofNat 4049827072893388,
    Int.negSucc 9722324534692735, Int.ofNat 7741290779916808, Int.negSucc 1125990387826550, Int.negSucc 3526052102074838, Int.ofNat 3815333600444792, Int.negSucc 1790616564981103, Int.negSucc 49599010247118, Int.ofNat 771335176950369,
    Int.negSucc 653667020634833, Int.ofNat 293225309989238, Int.negSucc 44570086428793, Int.negSucc 45036436244180, Int.ofNat 49408507427772, Int.negSucc 30361063332723, Int.ofNat 14075154871616, Int.negSucc 5379777037804,
    Int.ofNat 1768577282303, Int.negSucc 504886284390, Int.ofNat 127282610015, Int.negSucc 28829995828, Int.ofNat 5840361339, Int.negSucc 1144654422, Int.negSucc 269937421, Int.ofNat 937049294
],
  [
    Int.ofNat 21516451165058712, Int.ofNat 621123056744401, Int.negSucc 1098766266818632, Int.ofNat 2122055166758701, Int.negSucc 3908608516336613, Int.ofNat 6470997250074170, Int.negSucc 9446930287858458, Int.ofNat 11822408182480451,
    Int.negSucc 12029804797365004, Int.ofNat 8902838906485035, Int.negSucc 2424135188373139, Int.negSucc 6055616688863837, Int.ofNat 13776668128271752, Int.negSucc 18041374823312443, Int.ofNat 17600127453492701, Int.negSucc 11627106647026004,
    Int.ofNat 699846040016137, Int.ofNat 10895741590141584, Int.negSucc 18650462800929764, Int.ofNat 20442758917295715, Int.negSucc 13167678530518510, Int.negSucc 3375867660976702, Int.ofNat 19033191614959150, Int.negSucc 22027817693384872,
    Int.ofNat 12638258360217036, Int.ofNat 118482375481647, Int.negSucc 9076269412911148, Int.ofNat 11983903211401420, Int.negSucc 10118646427105256, Int.ofNat 5590117500634239, Int.ofNat 656801967136838, Int.negSucc 6544862057533209,
    Int.ofNat 7972120506582552, Int.negSucc 3887966878382092, Int.negSucc 1424711596278805, Int.ofNat 3612713945746020, Int.negSucc 2563191833238609, Int.ofNat 632572426161189, Int.ofNat 533197807893974, Int.negSucc 730023223068156,
    Int.ofNat 439807073743948, Int.negSucc 128281427684719, Int.negSucc 26119064532279, Int.ofNat 57503929707541, Int.negSucc 41976259899061, Int.ofNat 21672157442805, Int.negSucc 8890656392619, Int.ofNat 3074480175655,
    Int.negSucc 923642873534, Int.ofNat 239697811772, Int.negSucc 55199136103, Int.ofNat 11545246200, Int.negSucc 2099542306, Int.ofNat 277545170, Int.ofNat 477575180, Int.negSucc 823319662
],
  [
    Int.negSucc 18963171300089467, Int.negSucc 174387291125985, Int.ofNat 394004436704998, Int.negSucc 929546374495206, Int.ofNat 2008423242333673, Int.negSucc 3783525779303555, Int.ofNat 6235508231358677, Int.negSucc 8898407862678965,
    Int.ofNat 10678719540003458, Int.negSucc 10394484564438237, Int.ofNat 7381045997134675, Int.negSucc 1826332683675152, Int.negSucc 4762611431642469, Int.ofNat 10301615992830042, Int.negSucc 13450748802101932, Int.ofNat 12974312214078130,
    Int.negSucc 8106257130332164, Int.ofNat 822550612799515, Int.ofNat 5888102616468287, Int.negSucc 10477754922695023, Int.ofNat 10259778376798084, Int.negSucc 2732691476117180, Int.negSucc 7751348476683851, Int.ofNat 12488359304037455,
    Int.negSucc 8357643937797992, Int.negSucc 241661756865135, Int.ofNat 7206801773510551, Int.negSucc 9260582913897836, Int.ofNat 6833478191085984, Int.negSucc 2077712816511898, Int.negSucc 3005348847732824, Int.ofNat 6016293391200679,
    Int.negSucc 4883942247428705, Int.ofNat 792177405781761, Int.ofNat 2452485437518005, Int.negSucc 2751532019710429, Int.ofNat 1235640538720789, Int.ofNat 161067413542679, Int.negSucc 672272963389381, Int.ofNat 537805790497744,
    Int.negSucc 223644111884266, Int.ofNat 10949672309656, Int.ofNat 57923999541359, Int.negSucc 51908229105591, Int.ofNat 29747951810984, Int.negSucc 13185498677924, Int.ofNat 4761337843884, Int.negSucc 1473799307671,
    Int.ofNat 398019816890, Int.negSucc 90624992870, Int.ofNat 18686839601, Int.negSucc 3532238532, Int.ofNat 472396475, Int.ofNat 65759050, Int.negSucc 454342687, Int.ofNat 564339617
],
  [
    Int.ofNat 14581000138636075, Int.ofNat 7381158726704, Int.negSucc 75410848346514, Int.ofNat 280505058540866, Int.negSucc 798461129582696, Int.ofNat 1797886109546429, Int.negSucc 3419593693584248, Int.ofNat 5592060617294557,
    Int.negSucc 7731454695120656, Int.ofNat 8951578281907042, Int.negSucc 8449846420854177, Int.ofNat 5748913733935871, Int.negSucc 1304100418714513, Int.negSucc 3629390315371333, Int.ofNat 8043157316177972, Int.negSucc 10806581434813517,
    Int.ofNat 10525163637519777, Int.negSucc 7445935411555081, Int.ofNat 3044048657740366, Int.ofNat 1955789774810501, Int.negSucc 5807296188464943, Int.ofNat 5290963964814018, Int.negSucc 596097442099050, Int.negSucc 3477785695661075,
    Int.ofNat 3167848700756078, Int.ofNat 590904408780912, Int.negSucc 4186504977936334, Int.ofNat 4973271667815151, Int.negSucc 2921700987806459, Int.negSucc 418418863787323, Int.ofNat 3278370319079638, Int.negSucc 3956217180158398,
    Int.ofNat 1916705890653283, Int.ofNat 1000901767218859, Int.negSucc 2298567259052370, Int.ofNat 1559487361301630, Int.negSucc 226361174498087, Int.negSucc 515744831637901, Int.ofNat 561762832294326, Int.negSucc 302547082453223,
    Int.ofNat 61662186139230, Int.ofNat 47010256344187, Int.negSucc 57522597194017, Int.ofNat 36287257229091, Int.negSucc 17201956382686, Int.ofNat 6535589546793, Int.negSucc 2032301689853, Int.ofNat 552891422492,
    Int.negSucc 130002988771, Int.ofNat 23508101884, Int.negSucc 4335460234, Int.ofNat 636162290, Int.ofNat 60953220, Int.negSucc 134314409, Int.ofNat 325702025, Int.negSucc 282345847
],
  [
    Int.negSucc 9556242098310558, Int.ofNat 18644510801291, Int.negSucc 11344084759451, Int.negSucc 24479473317850, Int.ofNat 196381356488121, Int.negSucc 620473846823070, Int.ofNat 1450104151006744, Int.negSucc 2810693123712922,
    Int.ofNat 4508432571812588, Int.negSucc 6040349454108137, Int.ofNat 6792986243626534, Int.negSucc 6110476065672803, Int.ofNat 3812901820682164, Int.negSucc 450406294598123, Int.negSucc 3412922446694835, Int.ofNat 7044137386432436,
    Int.negSucc 9072059874501516, Int.ofNat 8831313944230409, Int.negSucc 6749294913980478, Int.ofNat 2926664923232031, Int.ofNat 1902421674275996, Int.negSucc 5034741818373113, Int.ofNat 4597730943322142, Int.negSucc 2160535510085968,
    Int.ofNat 589236482180700, Int.negSucc 792832770772805, Int.ofNat 1503542304333804, Int.negSucc 1300467953684933, Int.ofNat 31256578965037, Int.ofNat 1525792542610246, Int.negSucc 2381758733578282, Int.ofNat 1757104202688539,
    Int.ofNat 62148315116699, Int.negSucc 1542838323709794, Int.ofNat 1540074365458073, Int.negSucc 538498572898360, Int.negSucc 304206109064276, Int.ofNat 518663066660184, Int.negSucc 343290997598987, Int.ofNat 110715177523010,
    Int.ofNat 24356643600807, Int.negSucc 55933796627522, Int.ofNat 39588091444121, Int.negSucc 19417133002761, Int.ofNat 7660707298090, Int.negSucc 2410750870408, Int.ofNat 606352643669, Int.negSucc 142802169098,
    Int.ofNat 26364166217, Int.negSucc 1780379076, Int.ofNat 675798032, Int.ofNat 79780888, Int.negSucc 160893045, Int.ofNat 98247160, Int.negSucc 190383085, Int.ofNat 69859561
],
  [
    Int.ofNat 5179618988414708, Int.negSucc 7882906488101, Int.ofNat 6043659175048, Int.negSucc 22979777670723, Int.ofNat 3720199651662, Int.ofNat 104742607219343, Int.negSucc 391441106052797, Int.ofNat 1016751863978720,
    Int.negSucc 1999587203909853, Int.ofNat 3142595911305216, Int.negSucc 4126414792350485, Int.ofNat 4433549689767337, Int.negSucc 3657419242521812, Int.ofNat 1917140464653879, Int.ofNat 563656754845910, Int.negSucc 3483838812475068,
    Int.ofNat 5875770914164815, Int.negSucc 6855125689793074, Int.ofNat 6349907444397873, Int.negSucc 4204646138032885, Int.ofNat 429028719406763, Int.ofNat 3358998627606475, Int.negSucc 4965425484513901, Int.ofNat 4065754829479882,
    Int.negSucc 2197741366612260, Int.ofNat 744838425785497, Int.ofNat 118404203495212, Int.negSucc 764518294645966, Int.ofNat 1295633650683942, Int.negSucc 1533096972724901, Int.ofNat 1215276583689296, Int.negSucc 236349674979040,
    Int.negSucc 889941055685625, Int.ofNat 1272803393935190, Int.negSucc 714206923246364, Int.negSucc 67358421718707, Int.ofNat 417608151848851, Int.negSucc 340618565924726, Int.ofNat 140199791517837, Int.negSucc 1482349332698,
    Int.negSucc 45911040125709, Int.ofNat 38384610677683, Int.negSucc 19037336354550, Int.ofNat 7196442887393, Int.negSucc 2274073757089, Int.ofNat 510594101330, Int.negSucc 79122630258, Int.ofNat 21302080407,
    Int.negSucc 563888652, Int.negSucc 1633789588, Int.negSucc 450797114, Int.negSucc 250952173, Int.ofNat 126674153, Int.negSucc 39623781, Int.ofNat 96722613, Int.ofNat 47805873
]
]

private def e1a_LHA_5_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 2189681755505681, Int.ofNat 7275568050771, Int.ofNat 7807242286741, Int.ofNat 5910016063944, Int.negSucc 20442975641655, Int.ofNat 21344737860628, Int.ofNat 7539716855158, Int.negSucc 175115802960289,
    Int.ofNat 563891061526783, Int.negSucc 1140436759957078, Int.ofNat 1820893015150500, Int.negSucc 2334782715803145, Int.ofNat 2313968396542784, Int.negSucc 1700726072775605, Int.ofNat 553820853615555, Int.ofNat 1118663430194495,
    Int.negSucc 2830801409889887, Int.ofNat 3873137260105620, Int.negSucc 4057275866773992, Int.ofNat 3262406996531695, Int.negSucc 1194415992318182, Int.negSucc 1557345278846146, Int.ofNat 3435853029573091, Int.negSucc 3476662938125097,
    Int.ofNat 2151814905632259, Int.negSucc 538192381343681, Int.negSucc 683358420777197, Int.ofNat 1318565080322208, Int.negSucc 1385213457370501, Int.ofNat 1011258780792655, Int.negSucc 340599271567863, Int.negSucc 430933561951016,
    Int.ofNat 892029262106412, Int.negSucc 713784531341370, Int.ofNat 140375755318552, Int.ofNat 267413143065811, Int.negSucc 296052573026699, Int.ofNat 142675097428128, Int.negSucc 16777607870105, Int.negSucc 32371127396204,
    Int.ofNat 32205526617257, Int.negSucc 16265692648763, Int.ofNat 5021777008683, Int.negSucc 1209127188749, Int.ofNat 254899032867, Int.ofNat 23810479670, Int.negSucc 13067925241, Int.negSucc 8018604611,
    Int.negSucc 2504669223, Int.ofNat 975922472, Int.ofNat 609568339, Int.ofNat 327013344, Int.negSucc 44395917, Int.negSucc 1294959, Int.negSucc 52606571, Int.negSucc 82880736
],
  [
    Int.ofNat 615777805683843, Int.negSucc 18493706165774, Int.negSucc 6284280769239, Int.ofNat 5812039671758, Int.ofNat 355733176777, Int.negSucc 5611122570059, Int.ofNat 36445952368735, Int.negSucc 50911487224369,
    Int.negSucc 17263636078720, Int.ofNat 179268446584418, Int.negSucc 465157676799522, Int.ofNat 810107278567124, Int.negSucc 984099338883176, Int.ofNat 902658563260178, Int.negSucc 593902678570990, Int.negSucc 44705330587470,
    Int.ofNat 888289753046617, Int.negSucc 1512305515322835, Int.ofNat 1770774647258446, Int.negSucc 1683459894284283, Int.ofNat 987356101019630, Int.ofNat 354693467183282, Int.negSucc 1626913752279073, Int.ofNat 1998404736930241,
    Int.negSucc 1374985434445734, Int.ofNat 310376827376768, Int.ofNat 595787542893524, Int.negSucc 1010193506694458, Int.ofNat 898979044100666, Int.negSucc 454476386540553, Int.negSucc 82257380059449, Int.ofNat 487203195079438,
    Int.negSucc 541931050952081, Int.ofNat 238553708957594, Int.ofNat 110299713785258, Int.negSucc 217593004968206, Int.ofNat 122970322404003, Int.negSucc 15956228154122, Int.negSucc 24641174565248, Int.ofNat 23604647975313,
    Int.negSucc 11445162873650, Int.ofNat 2104166388717, Int.ofNat 625625748414, Int.negSucc 249194167304, Int.ofNat 25094079652, Int.negSucc 37764746963, Int.negSucc 7010552577, Int.ofNat 8549564535,
    Int.ofNat 3957547162, Int.negSucc 54952581, Int.negSucc 581447164, Int.negSucc 401507720, Int.negSucc 49481183, Int.ofNat 14052119, Int.ofNat 41859975, Int.ofNat 77730235
],
  [
    Int.negSucc 33071026253668, Int.ofNat 27300482388058, Int.negSucc 1831358370780, Int.negSucc 2787497119424, Int.ofNat 2698457614140, Int.negSucc 14224250088877, Int.ofNat 3895150375959, Int.ofNat 29977597135950,
    Int.negSucc 53992886658240, Int.ofNat 70254723158239, Int.negSucc 36106244669528, Int.negSucc 90718353071122, Int.ofNat 207089462710209, Int.negSucc 250507546809697, Int.ofNat 270314702762139, Int.negSucc 182896444144755,
    Int.negSucc 68782414515465, Int.ofNat 291870466829989, Int.negSucc 392093334317617, Int.ofNat 483190139365526, Int.negSucc 475979734466704, Int.ofNat 136964832273011, Int.ofNat 414411746877926, Int.negSucc 740828716634430,
    Int.ofNat 600360615457501, Int.negSucc 145406106377318, Int.negSucc 300670449040462, Int.ofNat 491160448601984, Int.negSucc 381428341366698, Int.ofNat 105745512758242, Int.ofNat 163550982174970, Int.negSucc 288451629548085,
    Int.ofNat 198157681882071, Int.ofNat 10932193569113, Int.negSucc 131517947061145, Int.ofNat 92257198679122, Int.negSucc 6887697934020, Int.negSucc 26256742925876, Int.ofNat 17874081651234, Int.negSucc 5396986819360,
    Int.negSucc 868439406222, Int.ofNat 2232103018308, Int.negSucc 904836610331, Int.negSucc 101431843650, Int.ofNat 88132394967, Int.ofNat 7654274617, Int.ofNat 13451579220, Int.negSucc 1889251395,
    Int.negSucc 5053612200, Int.negSucc 954567404, Int.ofNat 354546334, Int.ofNat 396762991, Int.ofNat 146915521, Int.ofNat 4124514, Int.negSucc 41332492, Int.negSucc 61686192
],
  [
    Int.negSucc 65042417026427, Int.negSucc 25565702511609, Int.ofNat 4846118560315, Int.negSucc 1321378119888, Int.ofNat 5975735636842, Int.ofNat 7349934273549, Int.negSucc 18785810389364, Int.ofNat 11626603562110,
    Int.negSucc 1333173486954, Int.negSucc 31838715422113, Int.ofNat 78497928833044, Int.negSucc 73486984759360, Int.ofNat 43350554516251, Int.negSucc 33511637911458, Int.negSucc 16575225272619, Int.ofNat 88540609183904,
    Int.negSucc 82888576852419, Int.ofNat 55808200425276, Int.negSucc 83656555294910, Int.ofNat 56705763052506, Int.ofNat 83278864309360, Int.negSucc 169274718395182, Int.ofNat 75594905031948, Int.ofNat 85646154369261,
    Int.negSucc 140915088569847, Int.ofNat 56396703819275, Int.ofNat 70760338717219, Int.negSucc 125566576456541, Int.ofNat 75738536779589, Int.ofNat 22369027221970, Int.negSucc 95601999759178, Int.ofNat 91956669055080,
    Int.negSucc 9543461384990, Int.negSucc 69368068316600, Int.ofNat 62294137305422, Int.negSucc 949641890487, Int.negSucc 30257281415642, Int.ofNat 17527946948370, Int.negSucc 263697997661, Int.negSucc 4179816831441,
    Int.ofNat 2952861915477, Int.negSucc 1105090102261, Int.negSucc 259459788314, Int.ofNat 398487361153, Int.negSucc 40406688059, Int.negSucc 31550026366, Int.negSucc 6482609338, Int.negSucc 4055603102,
    Int.ofNat 3680984567, Int.ofNat 2064115167, Int.ofNat 10312848, Int.negSucc 343475800, Int.negSucc 204585463, Int.negSucc 43478017, Int.ofNat 36396501, Int.ofNat 53589685
],
  [
    Int.ofNat 28027484093850, Int.ofNat 17575814394331, Int.negSucc 2418765228952, Int.negSucc 1264148301454, Int.negSucc 8993932884285, Int.ofNat 6380046240062, Int.ofNat 5791900659392, Int.negSucc 11421624813830,
    Int.ofNat 24147267563873, Int.negSucc 25315244205140, Int.negSucc 7758112631262, Int.ofNat 29398099228595, Int.negSucc 31918552521193, Int.ofNat 56270315707834, Int.negSucc 59183102904232, Int.ofNat 8094673715306,
    Int.ofNat 24162262676224, Int.negSucc 29001692628368, Int.ofNat 77907536126262, Int.negSucc 127799551174265, Int.ofNat 72681839001970, Int.ofNat 52447335740997, Int.negSucc 119138290920269, Int.ofNat 87620482790318,
    Int.negSucc 20926791415682, Int.negSucc 18257282099374, Int.ofNat 22283914914989, Int.negSucc 18668572991398, Int.ofNat 22851405797638, Int.negSucc 26921810009120, Int.ofNat 19925205518981, Int.ofNat 5691940061421,
    Int.negSucc 37888445855723, Int.ofNat 38759690339287, Int.negSucc 966837876076, Int.negSucc 28111822714040, Int.ofNat 19051574025111, Int.ofNat 1925495459040, Int.negSucc 7741767891662, Int.ofNat 3474951887719,
    Int.negSucc 343376175989, Int.negSucc 606408168991, Int.ofNat 673665306686, Int.negSucc 187218028947, Int.negSucc 107559121963, Int.ofNat 40948308618, Int.ofNat 9346641885, Int.ofNat 4521074722,
    Int.negSucc 643772514, Int.negSucc 2381388540, Int.negSucc 610891852, Int.ofNat 202823904, Int.ofNat 234757971, Int.ofNat 88880477, Int.negSucc 18590282, Int.negSucc 51803182
],
  [
    Int.negSucc 579946103173, Int.negSucc 9466309211562, Int.ofNat 715116261133, Int.ofNat 6079705502604, Int.ofNat 2787733277196, Int.negSucc 9060378937700, Int.ofNat 5762441996091, Int.negSucc 5967594305285,
    Int.negSucc 5784681021575, Int.ofNat 26699676734196, Int.negSucc 23046518509050, Int.ofNat 13244583332657, Int.negSucc 17495447692713, Int.negSucc 1059023016062, Int.ofNat 31571782173860, Int.negSucc 25455949978064,
    Int.ofNat 13707156501900, Int.negSucc 30328636585285, Int.ofNat 22027795617092, Int.ofNat 34052685180937, Int.negSucc 65654674125883, Int.ofNat 28342410746618, Int.ofNat 29924682288739, Int.negSucc 50706937372668,
    Int.ofNat 29523229635034, Int.ofNat 3659560780425, Int.negSucc 24617966980228, Int.ofNat 28273892042663, Int.negSucc 18403319008424, Int.ofNat 2265664120944, Int.ofNat 11823387627062, Int.negSucc 21182055282921,
    Int.ofNat 20177567614976, Int.negSucc 1254207560651, Int.negSucc 19901765913140, Int.ofNat 17565765779999, Int.ofNat 1394709426407, Int.negSucc 10163673395854, Int.ofNat 4725352481683, Int.ofNat 865294520669,
    Int.negSucc 1520629354605, Int.ofNat 778195735316, Int.negSucc 236179841989, Int.negSucc 150279543599, Int.ofNat 150287651449, Int.ofNat 1820606718, Int.negSucc 18196562843, Int.negSucc 4350475559,
    Int.negSucc 1356943114, Int.ofNat 1618910306, Int.ofNat 1069063558, Int.ofNat 51830613, Int.negSucc 203791953, Int.negSucc 128079865, Int.negSucc 7538562, Int.ofNat 49059750
],
  [
    Int.negSucc 484448145020, Int.ofNat 3472833252437, Int.negSucc 2907139022130, Int.negSucc 6304805567187, Int.ofNat 4281822207711, Int.ofNat 2568431697005, Int.negSucc 3488256776528, Int.ofNat 10915778677249,
    Int.negSucc 13434778812733, Int.negSucc 2577778064474, Int.ofNat 10545307201596, Int.negSucc 9302857847641, Int.ofNat 22794819379942, Int.negSucc 26556715310026, Int.ofNat 4575473740028, Int.ofNat 5295812856863,
    Int.negSucc 2070724860616, Int.ofNat 23756867215587, Int.negSucc 50478529465233, Int.ofNat 33540746495870, Int.ofNat 12316361821031, Int.negSucc 35809165831113, Int.ofNat 24721457562454, Int.negSucc 4474696038673,
    Int.negSucc 4426521477910, Int.ofNat 1891280742430, Int.ofNat 2925129116442, Int.negSucc 3194927657721, Int.negSucc 2285744959623, Int.ofNat 8389020347370, Int.negSucc 9586494320705, Int.ofNat 6094948972559,
    Int.ofNat 1841896463481, Int.negSucc 11944928191584, Int.ofNat 12540366105586, Int.ofNat 172160437135, Int.negSucc 10039791323430, Int.ofNat 6224073831051, Int.ofNat 1409381718419, Int.negSucc 2928771044292,
    Int.ofNat 983832568734, Int.ofNat 49707692180, Int.negSucc 235702581891, Int.ofNat 231951728530, Int.negSucc 50522691753, Int.negSucc 53492505923, Int.ofNat 13519402150, Int.ofNat 7064291784,
    Int.ofNat 2222554736, Int.negSucc 420299874, Int.negSucc 1183800018, Int.negSucc 348630177, Int.ofNat 120708945, Int.ofNat 145536637, Int.ofNat 38719493, Int.negSucc 41191649
],
  [
    Int.negSucc 1134945197239, Int.ofNat 3970261722491, Int.ofNat 5774128773702, Int.ofNat 1364726033716, Int.negSucc 5387792748341, Int.ofNat 2349657766494, Int.negSucc 3936069137577, Int.negSucc 1646442352260,
    Int.ofNat 13177415928218, Int.negSucc 9996823651340, Int.ofNat 4517343559818, Int.negSucc 8207585520884, Int.negSucc 903636373632, Int.ofNat 16490367660726, Int.negSucc 12264117499335, Int.ofNat 5490951382663,
    Int.negSucc 13872615398605, Int.ofNat 9865020721334, Int.ofNat 17924784983284, Int.negSucc 34302078455627, Int.ofNat 17980725416704, Int.ofNat 9562227886715, Int.negSucc 22423401568043, Int.ofNat 17804426131661,
    Int.negSucc 6406234824743, Int.negSucc 2957118047801, Int.ofNat 7459004079533, Int.negSucc 8334350128002, Int.ofNat 7418112845692, Int.negSucc 4328359204667, Int.negSucc 627482559496, Int.ofNat 4818831349368,
    Int.negSucc 7379505231041, Int.ofNat 6826773169944, Int.negSucc 50375780543, Int.negSucc 7691928933326, Int.ofNat 6519704283117, Int.ofNat 943881192840, Int.negSucc 4066269933142, Int.ofNat 1602666759819,
    Int.ofNat 532638321008, Int.negSucc 576502967373, Int.ofNat 238116265574, Int.negSucc 69134405249, Int.negSucc 65984080121, Int.ofNat 57998359601, Int.ofNat 7367344465, Int.negSucc 8688106953,
    Int.negSucc 3071626364, Int.negSucc 619149437, Int.ofNat 806827763, Int.ofNat 593687286, Int.ofNat 29482380, Int.negSucc 133774991, Int.negSucc 65262437, Int.ofNat 24029871
]
]

private def e1a_LHA_5_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 7229143332797, Int.negSucc 13906151403673, Int.negSucc 4768802363565, Int.ofNat 3600526487203, Int.ofNat 1877597861608, Int.negSucc 990904361469, Int.ofNat 5453913316439, Int.negSucc 7471856933326,
    Int.negSucc 2117654199451, Int.ofNat 5911442033344, Int.negSucc 3853228150701, Int.ofNat 11068640647544, Int.negSucc 13224070986362, Int.ofNat 1239747681334, Int.ofNat 3307007992673, Int.ofNat 228360996423,
    Int.ofNat 9264588884647, Int.negSucc 22455288380018, Int.ofNat 14846621545247, Int.ofNat 6288597561000, Int.negSucc 16087475136280, Int.ofNat 9257062104637, Int.ofNat 1452369023272, Int.negSucc 5902641562051,
    Int.ofNat 3490193790022, Int.ofNat 1419863504475, Int.negSucc 4543074863037, Int.ofNat 4437239928429, Int.negSucc 1958668252007, Int.negSucc 1671351551690, Int.ofNat 4395897971933, Int.negSucc 4432158599377,
    Int.ofNat 2480150278456, Int.ofNat 909907708227, Int.negSucc 4949586689044, Int.ofNat 5087388453149, Int.ofNat 220605088587, Int.negSucc 4200155035280, Int.ofNat 2407142271788, Int.ofNat 764328188217,
    Int.negSucc 1197755010101, Int.ofNat 303301176325, Int.ofNat 58290696276, Int.negSucc 86346592285, Int.ofNat 86868879321, Int.negSucc 14444366250, Int.negSucc 25929295465, Int.ofNat 3928110888,
    Int.ofNat 4314418507, Int.ofNat 1292883063, Int.negSucc 232528997, Int.negSucc 606194021, Int.negSucc 197191250, Int.ofNat 80534794, Int.ofNat 81489778, Int.negSucc 5124824
],
  [
    Int.ofNat 20798373528946, Int.ofNat 22864487523330, Int.negSucc 216730852803, Int.negSucc 4509793795134, Int.ofNat 728536088611, Int.negSucc 2605481795804, Int.negSucc 315002144786, Int.ofNat 7531448071353,
    Int.negSucc 4846232155179, Int.ofNat 1011509069629, Int.negSucc 3649444987118, Int.negSucc 1131777616706, Int.ofNat 9862367092270, Int.negSucc 6938534851620, Int.ofNat 2321154303870, Int.negSucc 6688288466447,
    Int.ofNat 5068019824636, Int.ofNat 9496027910010, Int.negSucc 18832907159472, Int.ofNat 11425878382704, Int.ofNat 2298736480270, Int.negSucc 9462966746085, Int.ofNat 8485798989509, Int.negSucc 4271795830961,
    Int.ofNat 930226732347, Int.ofNat 481011288485, Int.negSucc 1008729945491, Int.ofNat 1619940199971, Int.negSucc 2366303010371, Int.ofNat 2793462903138, Int.negSucc 1980669122661, Int.negSucc 85286670176,
    Int.ofNat 2011765569452, Int.negSucc 3172764410886, Int.ofNat 2918281299342, Int.ofNat 47103686219, Int.negSucc 3381595208441, Int.ofNat 2754425766941, Int.ofNat 540389958924, Int.negSucc 1769942570380,
    Int.ofNat 587803459631, Int.ofNat 287191165774, Int.negSucc 223938179448, Int.ofNat 75014189649, Int.negSucc 23961362539, Int.negSucc 29752273143, Int.ofNat 23748888254, Int.ofNat 6114557468,
    Int.negSucc 4010704558, Int.negSucc 2053318178, Int.negSucc 328316218, Int.ofNat 436975152, Int.ofNat 311545700, Int.ofNat 3730196, Int.negSucc 78550643, Int.negSucc 15606825
],
  [
    Int.negSucc 28296641772421, Int.negSucc 25099894247475, Int.ofNat 5122536556451, Int.ofNat 2235449050192, Int.ofNat 46595913495, Int.ofNat 2977358637723, Int.negSucc 4723780281749, Int.negSucc 1694292313758,
    Int.ofNat 3781548453994, Int.negSucc 1600698469513, Int.ofNat 5563566986581, Int.negSucc 6888484628022, Int.negSucc 323113119143, Int.ofNat 2932597860092, Int.negSucc 4079104989, Int.ofNat 4116827200436,
    Int.negSucc 10884663432209, Int.ofNat 6716974813457, Int.ofNat 4767866325884, Int.negSucc 9963790895279, Int.ofNat 5659870887492, Int.ofNat 1313947586866, Int.negSucc 5006243512707, Int.ofNat 4417647853818,
    Int.negSucc 1601323391605, Int.negSucc 1093329463517, Int.ofNat 2562585855974, Int.negSucc 2724214764754, Int.ofNat 1936414381663, Int.negSucc 616301776425, Int.negSucc 991737698850, Int.ofNat 2170380465376,
    Int.negSucc 2133580213371, Int.ofNat 1170092506766, Int.ofNat 443276047853, Int.negSucc 2301699229236, Int.ofNat 2310287830987, Int.ofNat 161233983354, Int.negSucc 1916664360056, Int.ofNat 1005173127638,
    Int.ofNat 413403723794, Int.negSucc 515706745037, Int.ofNat 88481863380, Int.ofNat 36621310959, Int.negSucc 31479064201, Int.ofNat 35295993487, Int.negSucc 3783332308, Int.negSucc 12857028525,
    Int.ofNat 654575470, Int.ofNat 2426958317, Int.ofNat 860435592, Int.negSucc 115337847, Int.negSucc 327540469, Int.negSucc 95683242, Int.ofNat 52492467, Int.ofNat 28113708
],
  [
    Int.ofNat 23218587147279, Int.ofNat 18091414852758, Int.negSucc 6057784646226, Int.negSucc 313728531772, Int.negSucc 1957554267721, Int.ofNat 277687245880, Int.ofNat 4819147323571, Int.negSucc 2647778347945,
    Int.negSucc 276465935643, Int.negSucc 1693968646757, Int.negSucc 827786395002, Int.ofNat 6102100433704, Int.negSucc 4104667844939, Int.ofNat 772406977015, Int.negSucc 3220830632117, Int.ofNat 2922350034670,
    Int.ofNat 4855505783371, Int.negSucc 10208074600642, Int.ofNat 6416868006808, Int.ofNat 897583048707, Int.negSucc 4528167584942, Int.ofNat 3624265921814, Int.negSucc 1172050613599, Int.negSucc 292583408826,
    Int.ofNat 240817086595, Int.ofNat 458732166109, Int.negSucc 846956239515, Int.ofNat 539042902886, Int.ofNat 242223960481, Int.negSucc 1039462435755, Int.ofNat 1478079154884, Int.negSucc 1146622661387,
    Int.ofNat 108074877414, Int.ofNat 906350017093, Int.negSucc 1528563135080, Int.ofNat 1408582294224, Int.ofNat 37382256215, Int.negSucc 1609775551661, Int.ofNat 1248783135578, Int.ofNat 316213665190,
    Int.negSucc 818284516480, Int.ofNat 217940489142, Int.ofNat 154875557000, Int.negSucc 88200926367, Int.ofNat 23047530748, Int.negSucc 9687723353, Int.negSucc 14162816461, Int.ofNat 10241313494,
    Int.ofNat 4077810589, Int.negSucc 1768228199, Int.negSucc 1246248209, Int.negSucc 223741200, Int.ofNat 219518222, Int.ofNat 156606359, Int.negSucc 9378958, Int.negSucc 31635683
],
  [
    Int.negSucc 9303847766635, Int.negSucc 5961582312127, Int.ofNat 3427359495961, Int.ofNat 602908104537, Int.ofNat 1813138299049, Int.negSucc 3413296154105, Int.negSucc 1291865098557, Int.ofNat 2643178099327,
    Int.negSucc 570353451241, Int.ofNat 2838003215211, Int.negSucc 3816951009407, Int.negSucc 788871415016, Int.ofNat 2525369384159, Int.negSucc 271227103878, Int.ofNat 2023360668319, Int.negSucc 5819808314182,
    Int.ofNat 3498203436191, Int.ofNat 3265307972911, Int.negSucc 6532084542560, Int.ofNat 4131532624873, Int.ofNat 127744782366, Int.negSucc 2719808691283, Int.ofNat 2928451378013, Int.negSucc 1802515211467,
    Int.ofNat 543100815667, Int.ofNat 317856090313, Int.negSucc 800768210620, Int.ofNat 1054703107870, Int.negSucc 1083234965716, Int.ofNat 832666123384, Int.negSucc 307564697208, Int.negSucc 442665804334,
    Int.ofNat 1046361241434, Int.negSucc 1068554251111, Int.ofNat 604780359250, Int.ofNat 216561161114, Int.negSucc 1146448130429, Int.ofNat 1118543782521, Int.ofNat 117697809440, Int.negSucc 932601346831,
    Int.ofNat 436826115081, Int.ofNat 231264182116, Int.negSucc 230737162982, Int.ofNat 19090205893, Int.ofNat 20172333042, Int.negSucc 11242741825, Int.ofNat 15644070187, Int.negSucc 593575617,
    Int.negSucc 6650599047, Int.negSucc 288372904, Int.ofNat 1343108619, Int.ofNat 542433821, Int.negSucc 47924816, Int.negSucc 157924408, Int.negSucc 37118011, Int.ofNat 22840700
],
  [
    Int.negSucc 5634010793711, Int.negSucc 5799548003749, Int.negSucc 386935973732, Int.negSucc 1546734583015, Int.ofNat 641551595430, Int.ofNat 3425409901480, Int.negSucc 1704768374695, Int.negSucc 724735015981,
    Int.negSucc 835918162392, Int.negSucc 438402886766, Int.ofNat 3858221883848, Int.negSucc 2495924237196, Int.negSucc 13982569488, Int.negSucc 1408288832081, Int.ofNat 1698482361394, Int.ofNat 2568343523202,
    Int.negSucc 5707040351929, Int.ofNat 3478818195780, Int.ofNat 891577085230, Int.negSucc 2962684855876, Int.ofNat 2105103520890, Int.negSucc 201556285017, Int.negSucc 1005510650631, Int.ofNat 1012077082049,
    Int.negSucc 293122361855, Int.negSucc 459846573694, Int.ofNat 844400854070, Int.negSucc 794118999170, Int.ofNat 409713080747, Int.ofNat 116193025347, Int.negSucc 579906642323, Int.ofNat 823766867731,
    Int.negSucc 653863766624, Int.ofNat 107331573444, Int.ofNat 443488892522, Int.negSucc 791514076436, Int.ofNat 726656835166, Int.ofNat 31148499534, Int.negSucc 815628524382, Int.ofNat 592966696028,
    Int.ofNat 192286491213, Int.negSucc 396271634528, Int.ofNat 76662127544, Int.ofNat 84816589511, Int.negSucc 34243547352, Int.ofNat 6447766377, Int.negSucc 4513822718, Int.negSucc 7265725911,
    Int.ofNat 4517427052, Int.ofNat 2651126127, Int.negSucc 698587826, Int.negSucc 760743758, Int.negSucc 165011281, Int.ofNat 98782064, Int.ofNat 63945601, Int.negSucc 4932040
],
  [
    Int.ofNat 14314396138900, Int.ofNat 12792793505014, Int.negSucc 680872896681, Int.ofNat 936197111187, Int.negSucc 2877244746974, Int.negSucc 948983466825, Int.ofNat 2053823193316, Int.negSucc 93026168094,
    Int.ofNat 1452498362117, Int.negSucc 2299484611049, Int.negSucc 782516598702, Int.ofNat 2050958999080, Int.negSucc 328155080804, Int.ofNat 993690649744, Int.negSucc 3314845814818, Int.ofNat 2087619467914,
    Int.ofNat 2019330092435, Int.negSucc 4144921699224, Int.ofNat 2780501048337, Int.negSucc 209797434707, Int.negSucc 1353376486429, Int.ofNat 1476278000523, Int.negSucc 877253206138, Int.ofNat 339182882183,
    Int.negSucc 131389306361, Int.ofNat 101465096514, Int.negSucc 35952828707, Int.negSucc 139077934171, Int.ofNat 365535212446, Int.negSucc 509164285147, Int.ofNat 468601474068, Int.negSucc 225699832882,
    Int.negSucc 178702762028, Int.ofNat 524977302261, Int.negSucc 566831407813, Int.ofNat 334650193624, Int.ofNat 109567550710, Int.negSucc 602468580215, Int.ofNat 566148320990, Int.ofNat 86846576214,
    Int.negSucc 477033935766, Int.ofNat 192905133105, Int.ofNat 133490677978, Int.negSucc 105769752626, Int.negSucc 1918765955, Int.ofNat 10361868664, Int.negSucc 3715995200, Int.ofNat 7430192273,
    Int.ofNat 321140669, Int.negSucc 3450491199, Int.negSucc 510138855, Int.ofNat 674587213, Int.ofNat 347547243, Int.ofNat 7963625, Int.negSucc 59279571, Int.negSucc 10181090
],
  [
    Int.negSucc 16339453698675, Int.negSucc 15475573155864, Int.ofNat 384561880455, Int.ofNat 1389672547783, Int.ofNat 2817187032875, Int.negSucc 1321508731685, Int.negSucc 896813221295, Int.negSucc 445396434619,
    Int.negSucc 136020339491, Int.ofNat 2515851266756, Int.negSucc 1585907794629, Int.negSucc 362184842470, Int.negSucc 475911757756, Int.ofNat 977131094528, Int.ofNat 1447932783809, Int.negSucc 3398727090034,
    Int.ofNat 2013253749921, Int.ofNat 811752844962, Int.negSucc 2188749029431, Int.ofNat 1603340461273, Int.negSucc 236616574288, Int.negSucc 748344597635, Int.ofNat 962323181439, Int.negSucc 643589065324,
    Int.ofNat 177432911290, Int.ofNat 203853948456, Int.negSucc 425594292404, Int.ofNat 486779387907, Int.negSucc 407107452633, Int.ofNat 206211277795, Int.ofNat 60934466221, Int.negSucc 309852079041,
    Int.ofNat 451413529234, Int.negSucc 369279847996, Int.ofNat 77158426451, Int.ofNat 229645775461, Int.negSucc 430271122109, Int.ofNat 390590934289, Int.ofNat 28261840480, Int.negSucc 434815624506,
    Int.ofNat 290579578965, Int.ofNat 120518860220, Int.negSucc 198896523325, Int.ofNat 22416288235, Int.ofNat 47002974000, Int.negSucc 12329264640, Int.ofNat 1375514720, Int.negSucc 2522571058,
    Int.negSucc 3942392694, Int.ofNat 2074094091, Int.ofNat 1652698550, Int.negSucc 228182119, Int.negSucc 429346356, Int.negSucc 127339175, Int.ofNat 19100166, Int.ofNat 16390391
]
]

private def e1a_LHA_5_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 15031309894155, Int.ofNat 15327772987463, Int.negSucc 851926407201, Int.negSucc 3350815590233, Int.negSucc 806452613384, Int.ofNat 1782191343627, Int.ofNat 144607791668, Int.ofNat 728188387998,
    Int.negSucc 1513226934972, Int.negSucc 629614885859, Int.ofNat 1613678030011, Int.negSucc 284389466594, Int.ofNat 424433845554, Int.negSucc 1931973566279, Int.ofNat 1330124500538, Int.ofNat 1225808780242,
    Int.negSucc 2623024710822, Int.ofNat 1765694426686, Int.negSucc 103268855498, Int.negSucc 868820695527, Int.ofNat 843691394909, Int.negSucc 334536813493, Int.negSucc 72284398600, Int.ofNat 148745131181,
    Int.ofNat 2415796387, Int.negSucc 180448180049, Int.ofNat 247676298510, Int.negSucc 174402886044, Int.ofNat 8145468862, Int.ofNat 175307545315, Int.negSucc 292797291666, Int.ofNat 290298633116,
    Int.negSucc 158512802765, Int.negSucc 74244332950, Int.ofNat 279182080677, Int.negSucc 316264949488, Int.ofNat 192963389512, Int.ofNat 59648078729, Int.negSucc 331542994172, Int.ofNat 296344367696,
    Int.ofNat 63938634633, Int.negSucc 253927819105, Int.ofNat 84550413014, Int.ofNat 78989390115, Int.negSucc 48889739768, Int.negSucc 6720947947, Int.ofNat 4847741264, Int.negSucc 1085781362,
    Int.ofNat 3899555187, Int.ofNat 571726557, Int.negSucc 1875213433, Int.negSucc 502863034, Int.ofNat 324173060, Int.ofNat 221843667, Int.ofNat 44489014, Int.negSucc 1612722
],
  [
    Int.negSucc 12476048995713, Int.negSucc 12404456484491, Int.ofNat 2528449663927, Int.ofNat 3043698918061, Int.negSucc 1131461607325, Int.negSucc 952292841842, Int.negSucc 234847475865, Int.ofNat 52416302427,
    Int.ofNat 1693726589596, Int.negSucc 1073792775208, Int.negSucc 472013506573, Int.negSucc 17799370535, Int.ofNat 570735448716, Int.ofNat 846087708057, Int.negSucc 2141569222512, Int.ofNat 1279920488962,
    Int.ofNat 610690638173, Int.negSucc 1581916859930, Int.ofNat 1220256124328, Int.negSucc 298667914529, Int.negSucc 390758002998, Int.ofNat 584748581868, Int.negSucc 451579293052, Int.ofNat 245140732897,
    Int.negSucc 89815091363, Int.negSucc 13668748512, Int.ofNat 100042001763, Int.negSucc 177380786187, Int.ofNat 223976235270, Int.negSucc 212260002918, Int.ofNat 126397819301, Int.ofNat 13848983598,
    Int.negSucc 159739003473, Int.ofNat 250950580269, Int.negSucc 213624686685, Int.ofNat 52760300832, Int.ofNat 124019013403, Int.negSucc 242964340316, Int.ofNat 216332683500, Int.ofNat 25107064250,
    Int.negSucc 241554794506, Int.ofNat 145098723447, Int.ofNat 77240304381, Int.negSucc 102413299830, Int.ofNat 2333405676, Int.ofNat 26212659758, Int.negSucc 3607345490, Int.ofNat 32032823,
    Int.negSucc 1448143068, Int.negSucc 2287621097, Int.ofNat 878275456, Int.ofNat 1044985336, Int.ofNat 10344481, Int.negSucc 235015977, Int.negSucc 109554541, Int.negSucc 29268565
],
  [
    Int.ofNat 8273892148775, Int.ofNat 6371873596811, Int.negSucc 3872039640001, Int.negSucc 823479203664, Int.ofNat 1620786575600, Int.ofNat 204632600753, Int.ofNat 318269649654, Int.negSucc 1078444779512,
    Int.negSucc 451206962746, Int.ofNat 1271400250377, Int.negSucc 229830462266, Int.ofNat 100680590619, Int.negSucc 1122706807113, Int.ofNat 870734194610, Int.ofNat 766869188151, Int.negSucc 1715471429103,
    Int.ofNat 1138425539260, Int.ofNat 15372228451, Int.negSucc 688395856192, Int.ofNat 636387868817, Int.negSucc 212694639775, Int.negSucc 154293476514, Int.ofNat 275356154908, Int.negSucc 192817284961,
    Int.ofNat 29722606441, Int.ofNat 114879800969, Int.negSucc 192164570759, Int.ofNat 189977817203, Int.negSucc 121131514761, Int.ofNat 13186562942, Int.ofNat 98953264765, Int.negSucc 173163617343,
    Int.ofNat 178076143413, Int.negSucc 104095510070, Int.negSucc 32764326960, Int.ofNat 155759304830, Int.negSucc 183149241590, Int.ofNat 114034849907, Int.ofNat 35511271604, Int.negSucc 189853959873,
    Int.ofNat 159062594827, Int.ofNat 46690001652, Int.negSucc 139368436357, Int.ofNat 35589345155, Int.ofNat 47546995943, Int.negSucc 22327764636, Int.negSucc 6603596962, Int.ofNat 1988058653,
    Int.negSucc 109621931, Int.ofNat 2156930801, Int.ofNat 524758350, Int.negSucc 1002866723, Int.negSucc 417767849, Int.ofNat 120702625, Int.ofNat 147342451, Int.ofNat 69399807
],
  [
    Int.ofNat 86464798068, Int.ofNat 2998673884504, Int.ofNat 2883233703187, Int.negSucc 1463445688800, Int.negSucc 966985924796, Int.negSucc 34848979846, Int.ofNat 207188284274, Int.ofNat 1183858770204,
    Int.negSucc 802928884026, Int.negSucc 474161585856, Int.ofNat 197102571101, Int.ofNat 351309627005, Int.ofNat 488566599576, Int.negSucc 1399366255952, Int.ofNat 870668148513, Int.ofNat 422452973383,
    Int.negSucc 1117631170082, Int.ofNat 880532548895, Int.negSucc 242248171152, Int.negSucc 227865098813, Int.ofNat 340630905311, Int.negSucc 228743773762, Int.ofNat 92800511820, Int.negSucc 32878035587,
    Int.ofNat 39223357069, Int.negSucc 57832419292, Int.ofNat 46901516701, Int.ofNat 1727730777, Int.negSucc 66960691258, Int.ofNat 117862425891, Int.negSucc 128932539228, Int.ofNat 88182608703,
    Int.negSucc 7016665415, Int.negSucc 84141534969, Int.ofNat 144586292034, Int.negSucc 127673384249, Int.ofNat 35662964255, Int.ofNat 69844751645, Int.negSucc 141954260280, Int.ofNat 122684936303,
    Int.ofNat 21288129128, Int.negSucc 138736377323, Int.ofNat 73103904281, Int.ofNat 50242422263, Int.negSucc 53617653922, Int.negSucc 4283206879, Int.ofNat 14514699443, Int.negSucc 148203802,
    Int.negSucc 92452485, Int.negSucc 970909794, Int.negSucc 1429714389, Int.ofNat 365300884, Int.ofNat 669917184, Int.ofNat 104191286, Int.negSucc 121476178, Int.negSucc 103349831
],
  [
    Int.negSucc 10551713073524, Int.negSucc 11937475078721, Int.ofNat 319233578601, Int.ofNat 2228851235367, Int.ofNat 214719479499, Int.negSucc 18208741712, Int.negSucc 867304945677, Int.negSucc 295432535940,
    Int.ofNat 1028619530945, Int.negSucc 183145964414, Int.negSucc 78188145766, Int.negSucc 644675069590, Int.ofNat 584958100944, Int.ofNat 497971284650, Int.negSucc 1171764912141, Int.ofNat 774937265145,
    Int.ofNat 57844374973, Int.negSucc 556589907266, Int.ofNat 522888810494, Int.negSucc 203857217064, Int.negSucc 88590215890, Int.ofNat 213051864929, Int.negSucc 195278327781, Int.ofNat 115983572455,
    Int.negSucc 31857191970, Int.negSucc 36505794843, Int.ofNat 85318249922, Int.negSucc 110974802909, Int.ofNat 107023706799, Int.negSucc 71827192670, Int.ofNat 12838387635, Int.ofNat 53149915390,
    Int.negSucc 100986995819, Int.ofNat 108779057865, Int.negSucc 67117573617, Int.negSucc 14862925631, Int.ofNat 90138113738, Int.negSucc 109142977043, Int.ofNat 68413103154, Int.ofNat 22964921698,
    Int.negSucc 112474297722, Int.ofNat 86962008899, Int.ofNat 33974268975, Int.negSucc 78379292598, Int.ofNat 13421486450, Int.ofNat 28878075419, Int.negSucc 9767036470, Int.negSucc 5040971876,
    Int.ofNat 533824889, Int.ofNat 49482959, Int.ofNat 1300209141, Int.ofNat 482820766, Int.negSucc 551132132, Int.negSucc 343123143, Int.ofNat 17414648, Int.ofNat 106039651
],
  [
    Int.ofNat 17802603168335, Int.ofNat 16134964564721, Int.negSucc 3459929034591, Int.negSucc 1550702695320, Int.ofNat 55978835647, Int.ofNat 359782054973, Int.ofNat 898200608845, Int.negSucc 642266149913,
    Int.negSucc 440384123304, Int.ofNat 282933188317, Int.ofNat 232438897667, Int.ofNat 265044585936, Int.negSucc 932065510874, Int.ofNat 613944988749, Int.ofNat 289900702265, Int.negSucc 795754092731,
    Int.ofNat 626708785592, Int.negSucc 158767235894, Int.negSucc 181726440411, Int.ofNat 247128322210, Int.negSucc 136319692189, Int.ofNat 7654104292, Int.ofNat 51314729973, Int.negSucc 37737894139,
    Int.negSucc 11102439597, Int.ofNat 55927992346, Int.negSucc 73383240017, Int.ofNat 57646217443, Int.negSucc 16602087431, Int.negSucc 32392149100, Int.ofNat 70621918091, Int.negSucc 82736476172,
    Int.ofNat 61068644470, Int.negSucc 11876946986, Int.negSucc 46264458805, Int.ofNat 86322333940, Int.negSucc 78386913185, Int.ofNat 23786804735, Int.ofNat 41012221994, Int.negSucc 85488460743,
    Int.ofNat 70854227688, Int.ofNat 17508319664, Int.negSucc 81797031346, Int.ofNat 36591018361, Int.ofNat 32998817709, Int.negSucc 28333870536, Int.negSucc 5604203363, Int.ofNat 8045049132,
    Int.ofNat 924965190, Int.negSucc 34396874, Int.negSucc 602638795, Int.negSucc 925249348, Int.ofNat 98844413, Int.ofNat 439229269, Int.ofNat 140942688, Int.negSucc 63812985
],
  [
    Int.negSucc 17014448557788, Int.negSucc 13369403998781, Int.ofNat 4416775875330, Int.ofNat 546165287123, Int.negSucc 133873648361, Int.negSucc 762690494848, Int.negSucc 209759970787, Int.ofNat 846458280236,
    Int.negSucc 154895826513, Int.negSucc 166118226054, Int.negSucc 354661383934, Int.ofNat 403722175649, Int.ofNat 327544364986, Int.negSucc 827562757479, Int.ofNat 556086695869, Int.ofNat 57055451579,
    Int.negSucc 435896417727, Int.ofNat 417496364491, Int.negSucc 181593183887, Int.negSucc 36976697167, Int.ofNat 131153235938, Int.negSucc 123767043198, Int.ofNat 80507104597, Int.negSucc 44508932565,
    Int.ofNat 24230752118, Int.negSucc 8945314730, Int.negSucc 10926040409, Int.ofNat 35606690674, Int.negSucc 56254574453, Int.ofNat 61969169508, Int.negSucc 47237632226, Int.ofNat 14134135066,
    Int.ofNat 26842765574, Int.negSucc 59280921349, Int.ofNat 67578988164, Int.negSucc 43657431236, Int.negSucc 6632456616, Int.ofNat 53691687790, Int.negSucc 66697943030, Int.ofNat 41553959693,
    Int.ofNat 15823032261, Int.negSucc 68403335026, Int.ofNat 48038450282, Int.ofNat 24531177841, Int.negSucc 44880148799, Int.ofNat 3565106049, Int.ofNat 17750990402, Int.negSucc 3783593679,
    Int.negSucc 3644303046, Int.negSucc 150475931, Int.ofNat 107907205, Int.ofNat 823501863, Int.ofNat 391120560, Int.negSucc 302517034, Int.negSucc 277447442, Int.negSucc 30073255
],
  [
    Int.ofNat 7587435593640, Int.ofNat 4738888168643, Int.negSucc 2701195574565, Int.ofNat 88256105771, Int.ofNat 373268638685, Int.ofNat 676175563080, Int.negSucc 551162468392, Int.negSucc 371635241860,
    Int.ofNat 323444410458, Int.ofNat 156040971275, Int.ofNat 118539599569, Int.negSucc 625912601068, Int.ofNat 444098251452, Int.ofNat 203231349169, Int.negSucc 582407292541, Int.ofNat 457254593991,
    Int.negSucc 99258939999, Int.negSucc 163248959075, Int.ofNat 210622516224, Int.negSucc 115221781043, Int.ofNat 6383310, Int.ofNat 64041570438, Int.negSucc 70032261940, Int.ofNat 41547642480,
    Int.negSucc 3315274750, Int.negSucc 29743067815, Int.ofNat 49929511418, Int.negSucc 53718617090, Int.ofNat 40416070586, Int.negSucc 13857607211, Int.negSucc 17504995379, Int.ofNat 43088550269,
    Int.negSucc 52936482509, Int.ofNat 41386041354, Int.negSucc 11017673728, Int.negSucc 26479575646, Int.ofNat 53024695476, Int.negSucc 49262256624, Int.ofNat 15698182790, Int.ofNat 25152419671,
    Int.negSucc 52824282315, Int.ofNat 41562272950, Int.ofNat 13916820388, Int.negSucc 49291211390, Int.ofNat 17878294396, Int.ofNat 21830117026, Int.negSucc 14820158264, Int.negSucc 5144717228,
    Int.ofNat 4252095360, Int.ofNat 1189853514, Int.ofNat 135157843, Int.negSucc 412527966, Int.negSucc 645468021, Int.negSucc 10421952, Int.ofNat 300258625, Int.ofNat 145041036
]
]

private def e1a_LHA_5_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 4275441857544, Int.ofNat 4512627912707, Int.negSucc 97671391369, Int.negSucc 356099445073, Int.negSucc 611187270301, Int.negSucc 50378934532, Int.ofNat 727786874763, Int.negSucc 169329504392,
    Int.negSucc 214764712724, Int.negSucc 175169651356, Int.ofNat 294893181286, Int.ofNat 212555444512, Int.negSucc 600729546103, Int.ofNat 415157237617, Int.ofNat 45374965499, Int.negSucc 337528833575,
    Int.ofNat 325414732542, Int.negSucc 143964518655, Int.negSucc 23034974149, Int.ofNat 89969018161, Int.negSucc 75758698691, Int.ofNat 35901361454, Int.negSucc 9305068089, Int.ofNat 5239566531,
    Int.negSucc 14014498080, Int.ofNat 22134594169, Int.negSucc 20197073947, Int.ofNat 6825207152, Int.ofNat 13288032376, Int.negSucc 31482629185, Int.ofNat 39473258272, Int.negSucc 33127279987,
    Int.ofNat 13293530814, Int.ofNat 13300061794, Int.negSucc 35705708168, Int.ofNat 42946579075, Int.negSucc 28834360497, Int.negSucc 2905666565, Int.ofNat 32965639088, Int.negSucc 41669015656,
    Int.ofNat 25546570464, Int.ofNat 11379903135, Int.negSucc 42662837976, Int.ofNat 26632176403, Int.ofNat 17658691217, Int.negSucc 25954449234, Int.negSucc 478097748, Int.ofNat 10818713291,
    Int.negSucc 1072942335, Int.negSucc 2382529168, Int.negSucc 411043780, Int.ofNat 26521967, Int.ofNat 548974236, Int.ofNat 324870671, Int.negSucc 172681280, Int.negSucc 224033385
],
  [
    Int.negSucc 12245639798370, Int.negSucc 10386596320013, Int.ofNat 2117947337929, Int.ofNat 654259052367, Int.ofNat 490316060464, Int.negSucc 588255097253, Int.negSucc 336173087880, Int.ofNat 351624681614,
    Int.ofNat 122100263865, Int.ofNat 22969418111, Int.negSucc 428142845232, Int.ofNat 330432700788, Int.ofNat 146275141609, Int.negSucc 439666936997, Int.ofNat 346018318260, Int.negSucc 65588299624,
    Int.negSucc 143386310442, Int.ofNat 182497820454, Int.negSucc 106181339637, Int.ofNat 11646593120, Int.ofNat 44442920089, Int.negSucc 56777303811, Int.ofNat 44605656342, Int.negSucc 25784316014,
    Int.ofNat 8455710322, Int.ofNat 6557554678, Int.negSucc 19823957417, Int.ofNat 29495118151, Int.negSucc 32609821139, Int.ofNat 26154558962, Int.negSucc 10992572580, Int.negSucc 8583262172,
    Int.ofNat 25938570095, Int.negSucc 33772910630, Int.ofNat 27853655229, Int.negSucc 8895444347, Int.negSucc 15683728314, Int.ofNat 33335277811, Int.negSucc 31443409277, Int.ofNat 10264481296,
    Int.ofNat 16116168645, Int.negSucc 33459434999, Int.ofNat 24529315303, Int.ofNat 10921823704, Int.negSucc 30180087242, Int.ofNat 8332413232, Int.ofNat 14490483725, Int.negSucc 7733636053,
    Int.negSucc 4111988107, Int.ofNat 2238076629, Int.ofNat 1051520376, Int.ofNat 191235332, Int.negSucc 263205691, Int.negSucc 460631037, Int.negSucc 54596755, Int.ofNat 217032929
],
  [
    Int.ofNat 13216173143678, Int.ofNat 11017545876723, Int.negSucc 2681222171346, Int.negSucc 947586919162, Int.ofNat 65316435225, Int.ofNat 731317705634, Int.negSucc 149641440778, Int.negSucc 245169305765,
    Int.negSucc 74875496223, Int.ofNat 224753311938, Int.ofNat 134187642120, Int.negSucc 441523561398, Int.ofNat 316638036701, Int.ofNat 34370366065, Int.negSucc 263475778471, Int.ofNat 253890013997,
    Int.negSucc 108567791509, Int.negSucc 24878780178, Int.ofNat 75920210634, Int.negSucc 58581915616, Int.ofNat 18738207639, Int.ofNat 9843745536, Int.negSucc 17340154601, Int.ofNat 8980060363,
    Int.ofNat 5314422955, Int.negSucc 17680184779, Int.ofNat 23188647633, Int.negSucc 19987404132, Int.ofNat 9193727387, Int.ofNat 5763181507, Int.negSucc 19168719330, Int.ofNat 26081923415,
    Int.negSucc 23236287597, Int.ofNat 10962605375, Int.ofNat 6492504076, Int.negSucc 22129601432, Int.ofNat 27823288311, Int.negSucc 19203018524, Int.negSucc 1175071970, Int.ofNat 20814031576,
    Int.negSucc 26552339587, Int.ofNat 15703092018, Int.ofNat 8393244226, Int.negSucc 27036191611, Int.ofNat 14707666163, Int.ofNat 12724208987, Int.negSucc 15184016642, Int.negSucc 2018560186,
    Int.ofNat 6695829924, Int.ofNat 162035135, Int.negSucc 1577065309, Int.negSucc 488065826, Int.negSucc 6811585, Int.ofNat 381164563, Int.ofNat 260345922, Int.negSucc 105003933
],
  [
    Int.negSucc 8095007550080, Int.negSucc 6868219286841, Int.ofNat 1989347120570, Int.ofNat 784281679343, Int.negSucc 598884056291, Int.negSucc 330268575488, Int.ofNat 345342781971, Int.ofNat 85631757703,
    Int.negSucc 33044469540, Int.negSucc 287429249036, Int.ofNat 250353474081, Int.ofNat 104069384574, Int.negSucc 338509494424, Int.ofNat 270266653980, Int.negSucc 47692312442, Int.negSucc 121545857224,
    Int.ofNat 154306435826, Int.negSucc 93024007407, Int.ofNat 16620501407, Int.ofNat 28112128315, Int.negSucc 37356577235, Int.ofNat 28350329459, Int.negSucc 17166048898, Int.ofNat 10809558621,
    Int.negSucc 8116626250, Int.ofNat 5458088746, Int.negSucc 65547722, Int.negSucc 7968402931, Int.ofNat 15881102329, Int.negSucc 20191848132, Int.ofNat 17958685269, Int.negSucc 9233245579,
    Int.negSucc 3473723755, Int.ofNat 15517380616, Int.negSucc 21821897645, Int.ofNat 18928416386, Int.negSucc 6828021572, Int.negSucc 9426440495, Int.ofNat 21398564148, Int.negSucc 20414887137,
    Int.ofNat 6608908978, Int.ofNat 10609027410, Int.negSucc 21532062044, Int.ofNat 14595294406, Int.ofNat 8461661344, Int.negSucc 18709936229, Int.ofNat 3333402258, Int.ofNat 9654398797,
    Int.negSucc 3760795707, Int.negSucc 3132875435, Int.ofNat 1022785912, Int.ofNat 861550415, Int.ofNat 239993856, Int.negSucc 176981482, Int.negSucc 339965049, Int.negSucc 62668554
],
  [
    Int.ofNat 1289422046891, Int.ofNat 1070535580750, Int.negSucc 798339484964, Int.negSucc 116685201307, Int.ofNat 620662896701, Int.negSucc 178674956459, Int.negSucc 229306590265, Int.ofNat 13418572530,
    Int.ofNat 173071663509, Int.ofNat 71646804067, Int.negSucc 328660381813, Int.ofNat 248430942653, Int.ofNat 26501702275, Int.negSucc 210946923477, Int.ofNat 202894615603, Int.negSucc 82834552031,
    Int.negSucc 28033264792, Int.ofNat 70190261130, Int.negSucc 53997923198, Int.ofNat 17710559006, Int.ofNat 10295302558, Int.negSucc 21252212926, Int.ofNat 18871071324, Int.negSucc 10327248331,
    Int.ofNat 266409519, Int.ofNat 8436892106, Int.negSucc 14698480143, Int.ofNat 17025020580, Int.negSucc 14536798539, Int.ofNat 7512492001, Int.ofNat 2502954245, Int.negSucc 11793241320,
    Int.ofNat 17221221767, Int.negSucc 16194613808, Int.ofNat 8502800992, Int.ofNat 3113998494, Int.negSucc 14023861256, Int.ofNat 18410578113, Int.negSucc 12973308969, Int.negSucc 469777955,
    Int.ofNat 13438219633, Int.negSucc 17242919596, Int.ofNat 9799454434, Int.ofNat 6301355089, Int.negSucc 17406591929, Int.ofNat 7940581180, Int.ofNat 9056777925, Int.negSucc 8775158581,
    Int.negSucc 2267743382, Int.ofNat 4012261690, Int.ofNat 597625676, Int.negSucc 953849550, Int.negSucc 461174718, Int.negSucc 45305110, Int.ofNat 274620539, Int.ofNat 203766785
],
  [
    Int.ofNat 4541495891433, Int.ofNat 4279005143214, Int.negSucc 436412212988, Int.negSucc 662771488725, Int.negSucc 172155264282, Int.ofNat 398823889504, Int.ofNat 44150464589, Int.negSucc 88718410260,
    Int.negSucc 196278860439, Int.ofNat 203296865136, Int.ofNat 74226585681, Int.negSucc 268592896169, Int.ofNat 217412577238, Int.negSucc 36395850629, Int.negSucc 102696354765, Int.ofNat 129362511788,
    Int.negSucc 77923348224, Int.ofNat 14109286585, Int.ofNat 21964547487, Int.negSucc 27243585117, Int.ofNat 16845636508, Int.negSucc 5723447952, Int.ofNat 708083284, Int.negSucc 1670786833,
    Int.ofNat 5351873046, Int.negSucc 8110329843, Int.ofNat 7944738810, Int.negSucc 3933676827, Int.negSucc 2466237462, Int.ofNat 9173711442, Int.negSucc 13334011870, Int.ofNat 12779032852,
    Int.negSucc 7623584745, Int.negSucc 971495256, Int.ofNat 9449220105, Int.negSucc 14331271565, Int.ofNat 13087746133, Int.negSucc 5098433081, Int.negSucc 5877316671, Int.ofNat 13991795222,
    Int.negSucc 13507640032, Int.ofNat 4272218348, Int.ofNat 7299573106, Int.negSucc 14128322833, Int.ofNat 8654448225, Int.ofNat 6420971630, Int.negSucc 11696292138, Int.ofNat 1011174049,
    Int.ofNat 6401201262, Int.negSucc 1769827748, Int.negSucc 2258822331, Int.ofNat 420247589, Int.ofNat 642842961, Int.ofNat 235440631, Int.negSucc 117510223, Int.negSucc 256512818
],
  [
    Int.negSucc 7937860712927, Int.negSucc 7306410446995, Int.ofNat 1529484514979, Int.ofNat 961199834434, Int.negSucc 337546713761, Int.negSucc 309831317373, Int.ofNat 66372492005, Int.ofNat 161645311413,
    Int.ofNat 33304499338, Int.negSucc 253625970693, Int.ofNat 198259499876, Int.ofNat 21021113312, Int.negSucc 172552364227, Int.ofNat 166161781377, Int.negSucc 65327828758, Int.negSucc 28395913833,
    Int.ofNat 64262233082, Int.negSucc 50425286337, Int.ofNat 19053687757, Int.ofNat 5505453927, Int.negSucc 15935494606, Int.ofNat 15987274323, Int.negSucc 11688303879, Int.ofNat 6965470524,
    Int.negSucc 2797514698, Int.negSucc 1185041961, Int.ofNat 5223594346, Int.negSucc 8940778531, Int.ofNat 10881596112, Int.negSucc 10055418186, Int.ofNat 5848460672, Int.ofNat 609566428,
    Int.negSucc 7121101150, Int.ofNat 11384442762, Int.negSucc 11158522721, Int.ofNat 6442794073, Int.ofNat 1450439851, Int.negSucc 9153267799, Int.ofNat 12280112141, Int.negSucc 8846295859,
    Int.negSucc 207521680, Int.ofNat 9023135265, Int.negSucc 11350797122, Int.ofNat 6035790189, Int.ofNat 4747901907, Int.negSucc 11389496769, Int.ofNat 4227613333, Int.ofNat 6533245784,
    Int.negSucc 5152453689, Int.negSucc 2125770497, Int.ofNat 2455279372, Int.ofNat 712115402, Int.negSucc 583247748, Int.negSucc 397773850, Int.negSucc 58687363, Int.ofNat 203010718
],
  [
    Int.ofNat 7590418254261, Int.ofNat 6534706572976, Int.negSucc 1930077309044, Int.negSucc 534191917685, Int.ofNat 496249949025, Int.ofNat 86513554751, Int.negSucc 115342506405, Int.negSucc 140648568000,
    Int.ofNat 164200168607, Int.ofNat 50212273815, Int.negSucc 212324599752, Int.ofNat 177344084230, Int.negSucc 29847289099, Int.negSucc 86440049312, Int.ofNat 108794524707, Int.negSucc 64538361320,
    Int.ofNat 9787934854, Int.ofNat 20817965434, Int.negSucc 24123587909, Int.ofNat 13217680437, Int.negSucc 1416907135, Int.negSucc 4982601803, Int.ofNat 5383667128, Int.negSucc 2178111969,
    Int.negSucc 2246740909, Int.ofNat 6018241729, Int.negSucc 7888524717, Int.ofNat 7383211246, Int.negSucc 4222863596, Int.negSucc 543389677, Int.ofNat 5606138907, Int.negSucc 8958134748,
    Int.ofNat 9136011108, Int.negSucc 5950502964, Int.ofNat 166662134, Int.ofNat 5815791493, Int.negSucc 9605047747, Int.ofNat 9032411145, Int.negSucc 3746346805, Int.negSucc 3715903764,
    Int.ofNat 9384276407, Int.negSucc 8965627840, Int.ofNat 2630210271, Int.ofNat 5073069333, Int.negSucc 9396632313, Int.ofNat 5115267628, Int.ofNat 4981152957, Int.negSucc 7382649629,
    Int.negSucc 245951027, Int.ofNat 4288943385, Int.negSucc 624406822, Int.negSucc 1623138408, Int.ofNat 76093991, Int.ofNat 472741166, Int.ofNat 214569495, Int.negSucc 81963284
]
]

private def e1a_LHA_5_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 4246929871648, Int.negSucc 3089988228539, Int.ofNat 1355689377516, Int.negSucc 136903891212, Int.negSucc 250088235908, Int.ofNat 82358507518, Int.ofNat 112412123083, Int.negSucc 1125132928,
    Int.negSucc 186220261548, Int.ofNat 163167525469, Int.ofNat 13150999816, Int.negSucc 142914533739, Int.ofNat 139185583986, Int.negSucc 53780139896, Int.negSucc 26808902139, Int.ofNat 57836980761,
    Int.negSucc 45782285951, Int.ofNat 18458012470, Int.ofNat 2587320797, Int.negSucc 11167043525, Int.ofNat 10795928378, Int.negSucc 7247342843, Int.ofNat 4516013391, Int.negSucc 3259120582,
    Int.ofNat 3067099010, Int.negSucc 2424534497, Int.ofNat 792926668, Int.ofNat 1894021482, Int.negSucc 5001924598, Int.ofNat 6983317957, Int.negSucc 7173756293, Int.ofNat 4693675728,
    Int.negSucc 418953267, Int.negSucc 4171399991, Int.ofNat 7537021030, Int.negSucc 7758434640, Int.ofNat 4803728735, Int.ofNat 552542536, Int.negSucc 6011275069, Int.ofNat 8329203030,
    Int.negSucc 6032342113, Int.negSucc 142350210, Int.ofNat 6067162288, Int.negSucc 7559123504, Int.ofNat 3733947256, Int.ofNat 3666212081, Int.negSucc 7462548220, Int.ofNat 1981927879,
    Int.ofNat 4639460066, Int.negSucc 2854570783, Int.negSucc 1780026847, Int.ofNat 1412278546, Int.ofNat 667615551, Int.negSucc 326135218, Int.negSucc 326066818, Int.negSucc 57269017
],
  [
    Int.negSucc 964095786049, Int.negSucc 1484488184995, Int.negSucc 49525693401, Int.ofNat 520501512559, Int.negSucc 82025871605, Int.negSucc 142526722842, Int.negSucc 58520182539, Int.ofNat 145080849286,
    Int.ofNat 24795509548, Int.negSucc 173665697436, Int.ofNat 149165108225, Int.negSucc 23665745577, Int.negSucc 75610570701, Int.ofNat 93573128046, Int.negSucc 54063354634, Int.ofNat 5668388345,
    Int.ofNat 21257878242, Int.negSucc 23472990335, Int.ofNat 13047306740, Int.negSucc 1528697991, Int.negSucc 5262625112, Int.ofNat 6988531038, Int.negSucc 5596305071, Int.ofNat 2851848773,
    Int.ofNat 6291100, Int.negSucc 2766616579, Int.ofNat 4776007150, Int.negSucc 5953601554, Int.ofNat 5562638331, Int.negSucc 3515813675, Int.ofNat 302499833, Int.ofNat 3466861468,
    Int.negSucc 5952294479, Int.ofNat 6533799594, Int.negSucc 4602730242, Int.ofNat 583038876, Int.ofNat 3557906348, Int.negSucc 6536977420, Int.ofNat 6382542691, Int.negSucc 2714151831,
    Int.negSucc 2367161935, Int.ofNat 6324987150, Int.negSucc 6096990887, Int.ofNat 1650040489, Int.ofNat 3631355790, Int.negSucc 6259661330, Int.ofNat 2937422011, Int.ofNat 3684287551,
    Int.negSucc 4590991971, Int.negSucc 657423832, Int.ofNat 2796565615, Int.negSucc 98139470, Int.negSucc 1112491301, Int.negSucc 78746884, Int.ofNat 334230692, Int.ofNat 182929711
],
  [
    Int.ofNat 5794020022479, Int.ofNat 5093161117099, Int.negSucc 1339222665081, Int.negSucc 465516371874, Int.ofNat 256344732392, Int.ofNat 149184493944, Int.negSucc 44009616428, Int.negSucc 159628625161,
    Int.ofNat 141021472234, Int.ofNat 12659226760, Int.negSucc 122905773873, Int.ofNat 119129975152, Int.negSucc 44233119294, Int.negSucc 25718385261, Int.ofNat 51921052753, Int.negSucc 40598690654,
    Int.ofNat 16078698584, Int.ofNat 2344095737, Int.negSucc 9185791389, Int.ofNat 7863760117, Int.negSucc 3891922392, Int.ofNat 891420113, Int.negSucc 36387670, Int.ofNat 784593957,
    Int.negSucc 2132996033, Int.ofNat 3145681550, Int.negSucc 3087051751, Int.ofNat 1920657996, Int.ofNat 362035811, Int.negSucc 2839477274, Int.ofNat 4766146883, Int.negSucc 5245909707,
    Int.ofNat 3736999994, Int.negSucc 950023216, Int.negSucc 2527835656, Int.ofNat 5035997261, Int.negSucc 5460154759, Int.ofNat 3705128140, Int.ofNat 193425295, Int.negSucc 4027944197,
    Int.ofNat 5687327637, Int.negSucc 4290337523, Int.negSucc 119493972, Int.ofNat 4262402256, Int.negSucc 5062247782, Int.ofNat 2309110045, Int.ofNat 2705628476, Int.negSucc 4970800893,
    Int.ofNat 915864313, Int.ofNat 3303913614, Int.negSucc 1615119056, Int.negSucc 1410312283, Int.ofNat 814420945, Int.ofNat 560798652, Int.negSucc 173958469, Int.negSucc 255840777
],
  [
    Int.negSucc 6771324721350, Int.negSucc 5255537876704, Int.ofNat 1806768943746, Int.ofNat 112373504310, Int.negSucc 241370318028, Int.negSucc 88439320308, Int.ofNat 137915898759, Int.ofNat 24755197666,
    Int.negSucc 145275496233, Int.ofNat 125147247295, Int.negSucc 19829072676, Int.negSucc 66540051844, Int.ofNat 82135188906, Int.negSucc 46515937337, Int.ofNat 3223769291, Int.ofNat 20816528894,
    Int.negSucc 22789412802, Int.ofNat 13203591691, Int.negSucc 2683480668, Int.negSucc 3612912260, Int.ofNat 5562036198, Int.negSucc 4926692696, Int.ofNat 3553333973, Int.negSucc 2215031765,
    Int.ofNat 1032276500, Int.ofNat 173930532, Int.negSucc 1624875516, Int.ofNat 2980753576, Int.negSucc 4014329185, Int.ofNat 4018132609, Int.negSucc 2857522741, Int.ofNat 632838261,
    Int.ofNat 2035665203, Int.negSucc 4013936020, Int.ofNat 4691534031, Int.negSucc 3435831874, Int.ofNat 766884893, Int.ofNat 2295491484, Int.negSucc 4581800405, Int.ofNat 4465486068,
    Int.negSucc 2042694667, Int.negSucc 1583855030, Int.ofNat 4495363327, Int.negSucc 4128525473, Int.ofNat 978818447, Int.ofNat 2572312919, Int.negSucc 4323887786, Int.ofNat 1745558898,
    Int.ofNat 2859085227, Int.negSucc 2951508643, Int.negSucc 842823057, Int.ofNat 1867091750, Int.ofNat 167554677, Int.negSucc 763509557, Int.negSucc 139800281, Int.ofNat 232256486
],
  [
    Int.ofNat 3661596094984, Int.ofNat 2509367208743, Int.negSucc 1039812661451, Int.ofNat 163517929612, Int.ofNat 94922811896, Int.negSucc 35557411196, Int.negSucc 110302930064, Int.ofNat 119939398604,
    Int.ofNat 1434782107, Int.negSucc 103436179251, Int.ofNat 105112902520, Int.negSucc 39471346148, Int.negSucc 23241849558, Int.ofNat 47040788389, Int.negSucc 36484018641, Int.ofNat 13964129523,
    Int.ofNat 2954203845, Int.negSucc 8989299731, Int.ofNat 7290662101, Int.negSucc 2951930660, Int.negSucc 553669720, Int.ofNat 1951770860, Int.negSucc 1762711334, Int.ofNat 473136705,
    Int.ofNat 945480940, Int.negSucc 2238026611, Int.ofNat 2967965357, Int.negSucc 2829212266, Int.ofNat 1972123516, Int.negSucc 184040293, Int.negSucc 1686102266, Int.ofNat 3275235396,
    Int.negSucc 3836273182, Int.ofNat 2898623747, Int.negSucc 1011008938, Int.negSucc 1518795792, Int.ofNat 3435106098, Int.negSucc 3899906006, Int.ofNat 2728771392, Int.ofNat 16430846,
    Int.negSucc 2757176955, Int.ofNat 4028530839, Int.negSucc 2960144089, Int.negSucc 210130544, Int.ofNat 2977064194, Int.negSucc 3486453427, Int.ofNat 1437623242, Int.ofNat 2193006620,
    Int.negSucc 3367972925, Int.ofNat 167791572, Int.ofNat 2386217304, Int.negSucc 798624711, Int.negSucc 1098995327, Int.ofNat 430959732, Int.ofNat 447008033, Int.negSucc 85558384
],
  [
    Int.ofNat 1028529217542, Int.ofNat 1011350053023, Int.negSucc 240774800656, Int.negSucc 185367689712, Int.ofNat 58566191198, Int.ofNat 121195323214, Int.negSucc 26049830368, Int.negSucc 120390357147,
    Int.ofNat 117383906048, Int.negSucc 20105283078, Int.negSucc 59885297722, Int.ofNat 73797851118, Int.negSucc 41355614886, Int.ofNat 1786128655, Int.ofNat 20248557842, Int.negSucc 21831330448,
    Int.ofNat 12710424276, Int.negSucc 3123097691, Int.negSucc 2594476531, Int.ofNat 4049644952, Int.negSucc 3316816116, Int.ofNat 2164536231, Int.negSucc 1378121524, Int.ofNat 1241170269,
    Int.negSucc 1149601800, Int.ofNat 1088498620, Int.negSucc 427980217, Int.negSucc 508668851, Int.ofNat 1677016623, Int.negSucc 2706278076, Int.ofNat 2854958751, Int.negSucc 2349660322,
    Int.ofNat 736889843, Int.ofNat 1156757252, Int.negSucc 2626584778, Int.ofNat 3387169733, Int.negSucc 2519491908, Int.ofNat 709985377, Int.ofNat 1442350809, Int.negSucc 3232059906,
    Int.ofNat 3156338731, Int.negSucc 1423811443, Int.negSucc 1108024606, Int.ofNat 3139105856, Int.negSucc 2824526667, Int.ofNat 547315209, Int.ofNat 1962316569, Int.negSucc 2950603607,
    Int.ofNat 841401734, Int.ofNat 2163515940, Int.negSucc 1766431676, Int.negSucc 832454216, Int.ofNat 1185293610, Int.ofNat 267536816, Int.negSucc 506272434, Int.negSucc 149902038
],
  [
    Int.negSucc 4776330066193, Int.negSucc 3728318250144, Int.ofNat 1211976148843, Int.ofNat 119370519646, Int.negSucc 148380706081, Int.negSucc 108166490140, Int.ofNat 127989737083, Int.ofNat 2312615810,
    Int.negSucc 93629878935, Int.ofNat 92098447475, Int.negSucc 33143982345, Int.negSucc 22667007618, Int.ofNat 42631718906, Int.negSucc 32412170725, Int.ofNat 11514360256, Int.ofNat 4041587429,
    Int.negSucc 9175501697, Int.ofNat 7298833568, Int.negSucc 2993185264, Int.negSucc 494096783, Int.ofNat 2200501409, Int.negSucc 2374703418, Int.ofNat 1804856470, Int.negSucc 870125008,
    Int.negSucc 86407420, Int.ofNat 956841796, Int.negSucc 1798966445, Int.ofNat 2175550470, Int.negSucc 2280150012, Int.ofNat 1603139775, Int.negSucc 438719285, Int.negSucc 916112060,
    Int.ofNat 2289006497, Int.negSucc 2655220057, Int.ofNat 2273653201, Int.negSucc 964374575, Int.negSucc 964088913, Int.ofNat 2228085667, Int.negSucc 2815745849, Int.ofNat 2064321406,
    Int.ofNat 22535869, Int.negSucc 1833422957, Int.ofNat 2780158652, Int.negSucc 2120953037, Int.negSucc 241137662, Int.ofNat 2148067325, Int.negSucc 2310340757, Int.ofNat 801697552,
    Int.ofNat 1623939402, Int.negSucc 2191995861, Int.negSucc 132261269, Int.ofNat 1652324036, Int.negSucc 354188323, Int.negSucc 810179067, Int.ofNat 208022302, Int.ofNat 340073661
],
  [
    Int.ofNat 5019592371177, Int.ofNat 3809455660202, Int.negSucc 1310649726828, Int.negSucc 41298873904, Int.ofNat 175229614925, Int.ofNat 10032050613, Int.negSucc 108478852588, Int.ofNat 92621318738,
    Int.negSucc 15477036358, Int.negSucc 52601765490, Int.ofNat 65901735813, Int.negSucc 35765726765, Int.ofNat 117539278, Int.ofNat 19155299240, Int.negSucc 20244077430, Int.ofNat 11632571188,
    Int.negSucc 2736414678, Int.negSucc 2197633025, Int.ofNat 3321746666, Int.negSucc 2315927858, Int.ofNat 949319198, Int.negSucc 168995437, Int.ofNat 20770652, Int.negSucc 421559307,
    Int.ofNat 884531336, Int.negSucc 1258781530, Int.ofNat 1267872408, Int.negSucc 823122647, Int.ofNat 80889247, Int.ofNat 982887091, Int.negSucc 1759397557, Int.ofNat 2179488379,
    Int.negSucc 1861155231, Int.ofNat 756737571, Int.ofNat 494897084, Int.negSucc 1834005056, Int.ofNat 2371338640, Int.negSucc 1864025897, Int.ofNat 777715075, Int.ofNat 1002346498,
    Int.negSucc 2253855906, Int.ofNat 2159001091, Int.negSucc 1165557968, Int.negSucc 766274383, Int.ofNat 2299871589, Int.negSucc 1852081593, Int.ofNat 288360202, Int.ofNat 1322606604,
    Int.negSucc 2029389980, Int.ofNat 478020807, Int.ofNat 1615529300, Int.negSucc 1097068681, Int.negSucc 728883469, Int.ofNat 750713322, Int.ofNat 276575935, Int.negSucc 329237705
]
]

private def e1a_LHA_5_r1_e0_M : List (List Int) := e1a_LHA_5_r1_e0_p0 ++ e1a_LHA_5_r1_e0_p1 ++ e1a_LHA_5_r1_e0_p2 ++ e1a_LHA_5_r1_e0_p3 ++ e1a_LHA_5_r1_e0_p4 ++ e1a_LHA_5_r1_e0_p5 ++ e1a_LHA_5_r1_e0_p6
private def e1a_LHA_5_r1_e0 : List (List Int) × Nat := (e1a_LHA_5_r1_e0_M, 185105739499134961)
private def e1a_LHA_5_r1 : List (List (List Int) × Nat) := [e1a_LHA_5_r1_e0]

private def e1a_LHA_5_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 14640033621645527, Int.ofNat 5323282105817250, Int.negSucc 5959641702833785, Int.ofNat 6599077653167856, Int.negSucc 6657345899260402, Int.ofNat 5467136684845388, Int.negSucc 2616296774421021, Int.negSucc 1590723191577489,
    Int.ofNat 5911346481705383, Int.negSucc 8457445253973893, Int.ofNat 7834901181814557, Int.negSucc 4638249679373840, Int.ofNat 1189140532357223, Int.ofNat 700668039554949, Int.negSucc 1348212768842629, Int.ofNat 2823496944203364,
    Int.negSucc 5659897165891628, Int.ofNat 6094279504942239, Int.negSucc 2166020903323155, Int.negSucc 1180666021664637, Int.ofNat 2562236355704978, Int.negSucc 5885056337719127, Int.ofNat 3741674235747051, Int.ofNat 10191246118441613,
    Int.negSucc 14147099974454135, Int.negSucc 8086027139006881, Int.ofNat 24902141334825553, Int.negSucc 6222748187117993, Int.negSucc 19829378149754798, Int.ofNat 15362386000981351, Int.ofNat 6367379258534815, Int.negSucc 12866738586855501,
    Int.ofNat 2826915010254213, Int.ofNat 5578965134070192, Int.negSucc 5262161163136695, Int.ofNat 1140775400730900, Int.ofNat 1799496781681034, Int.negSucc 2248643391305443, Int.ofNat 1130151475834310, Int.ofNat 56436516165633,
    Int.negSucc 532519863208938, Int.ofNat 445802767965413, Int.negSucc 205885700378870, Int.ofNat 35158682034007, Int.ofNat 33238317601605, Int.negSucc 39814742230087, Int.ofNat 26339546651299, Int.negSucc 13376861767530,
    Int.ofNat 5673296513054, Int.negSucc 2080557645839, Int.ofNat 672879005171, Int.negSucc 194348118895, Int.ofNat 51688118000, Int.negSucc 12809735300, Int.ofNat 1882748529, Int.ofNat 552733706
],
  [
    Int.negSucc 30443726315797455, Int.negSucc 10502298340328041, Int.ofNat 11786079729743059, Int.negSucc 13098258845907139, Int.ofNat 13281079739691189, Int.negSucc 10995875768283498, Int.ofNat 5390846449671721, Int.ofNat 2967277375362500,
    Int.negSucc 11616100527461321, Int.ofNat 16733543442834729, Int.negSucc 15389274425924653, Int.ofNat 8602062292455485, Int.negSucc 1006562110295214, Int.negSucc 3461377663647123, Int.ofNat 4891226700272421, Int.negSucc 7021477555556577,
    Int.ofNat 11070670084026104, Int.negSucc 10171402718619885, Int.ofNat 995857347302799, Int.ofNat 6298089045005567, Int.negSucc 8687203641316816, Int.ofNat 13928921968018996, Int.negSucc 7749025366867432, Int.negSucc 22177623394814038,
    Int.ofNat 32570425888882819, Int.ofNat 10088731790408714, Int.negSucc 45284111742889779, Int.ofNat 13086167510815198, Int.ofNat 34495629292673936, Int.negSucc 25603042469923911, Int.negSucc 14335805642256681, Int.ofNat 24270126456035460,
    Int.negSucc 3566281091253112, Int.negSucc 12304625791920179, Int.ofNat 10666479781694663, Int.negSucc 1989667826452262, Int.negSucc 3869519257732719, Int.ofNat 4604738007765269, Int.negSucc 2261168312226982, Int.negSucc 132997596196110,
    Int.ofNat 1070462880438626, Int.negSucc 885169682154400, Int.ofNat 403773813386423, Int.negSucc 65550723431955, Int.negSucc 68072370749470, Int.ofNat 79629031274953, Int.negSucc 52272330743979, Int.ofNat 26420338885869,
    Int.negSucc 11163055719282, Int.ofNat 4080241715042, Int.negSucc 1315764165011, Int.ofNat 379362259344, Int.negSucc 101258249746, Int.ofNat 25660947614, Int.negSucc 4170398429, Int.negSucc 1042115196
],
  [
    Int.ofNat 32951501037660286, Int.ofNat 10070343950536809, Int.negSucc 11384281460398236, Int.ofNat 12791245939140937, Int.negSucc 13167600768411121, Int.ofNat 11165564631206621, Int.negSucc 5851066091979643, Int.negSucc 2345487948444942,
    Int.ofNat 11057871848950021, Int.negSucc 16372283537238466, Int.ofNat 14974941520968346, Int.negSucc 7368313921386056, Int.negSucc 1939984257597497, Int.ofNat 8273845509512934, Int.negSucc 10297789367598226, Int.ofNat 10629011625552084,
    Int.negSucc 10807862587739531, Int.ofNat 5642239987552622, Int.ofNat 6736654783524410, Int.negSucc 15601372617344275, Int.ofNat 17280502574238336, Int.negSucc 19311194203514043, Int.ofNat 8806560574950593, Int.ofNat 25902111804017196,
    Int.negSucc 42680794288273169, Int.ofNat 5303129667286928, Int.ofNat 33386689864972868, Int.negSucc 14608222182358970, Int.negSucc 21012550490110998, Int.ofNat 12382456806720507, Int.ofNat 18072714402379230, Int.negSucc 20034401614641069,
    Int.negSucc 1960530197154707, Int.ofNat 15085321043646165, Int.negSucc 10776335245897612, Int.ofNat 1078960043497454, Int.ofNat 4597631409912818, Int.negSucc 4841329352041998, Int.ofNat 2214495773534191, Int.ofNat 212699644653031,
    Int.negSucc 1092084069207008, Int.ofNat 867082447178897, Int.negSucc 380313027855244, Int.ofNat 51680371768819, Int.ofNat 72583056404932, Int.negSucc 79509454218517, Int.ofNat 51025594049392, Int.negSucc 25426276556899,
    Int.ofNat 10623057300853, Int.negSucc 3844529535413, Int.ofNat 1228830578773, Int.negSucc 352306677198, Int.ofNat 94918779488, Int.negSucc 25469072981, Int.ofNat 5125786701, Int.ofNat 876389550
],
  [
    Int.negSucc 34560006009527330, Int.negSucc 9357006848049402, Int.ofNat 10710014189821608, Int.negSucc 12257440209914774, Int.ofNat 12938190108162058, Int.negSucc 11400185512969502, Int.ofNat 6578813076697741, Int.ofNat 1343509843475355,
    Int.negSucc 10235546763201463, Int.ofNat 16164043034752774, Int.negSucc 15314311653462497, Int.ofNat 7339692953220913, Int.ofNat 3727310876079935, Int.negSucc 12530344329505447, Int.ofNat 15970864274134078, Int.negSucc 15064502134376770,
    Int.ofNat 11533223265500183, Int.negSucc 2136946856037329, Int.negSucc 13455510691971347, Int.ofNat 24230156705561586, Int.negSucc 25784296141284386, Int.ofNat 25158310740911618, Int.negSucc 11144291809794859, Int.negSucc 27642033613031518,
    Int.ofNat 52010789241975753, Int.negSucc 22891584483438248, Int.negSucc 18319470137128275, Int.ofNat 16006641233711164, Int.ofNat 4304055137261612, Int.ofNat 3538314505876726, Int.negSucc 21359433625450568, Int.ofNat 13547493502925435,
    Int.ofNat 9002514404587765, Int.negSucc 17855958856671438, Int.ofNat 10118561845942061, Int.ofNat 482567392835355, Int.negSucc 5545842833051608, Int.ofNat 4989044397557471, Int.negSucc 2005390398233644, Int.negSucc 391256104905433,
    Int.ofNat 1137794629544431, Int.negSucc 838154682094066, Int.ofNat 342161704342473, Int.negSucc 29774982435879, Int.negSucc 79249472652558, Int.ofNat 78944862371406, Int.negSucc 48872264151555, Int.ofNat 23794412914717,
    Int.negSucc 9758260942371, Int.ofNat 3473749523557, Int.negSucc 1093980886944, Int.ofNat 310383090864, Int.negSucc 84475867700, Int.ofNat 24332629320, Int.negSucc 6006515313, Int.negSucc 685587278
],
  [
    Int.ofNat 33362382468958194, Int.ofNat 8380107218148101, Int.negSucc 9765196585831828, Int.ofNat 11471701903771876, Int.negSucc 12537288101893143, Int.ofNat 11629766342783561, Int.negSucc 7529055957856526, Int.ofNat 60030943827475,
    Int.ofNat 9076882197904410, Int.negSucc 16141229484264532, Int.ofNat 16885157577716664, Int.negSucc 9873225631047032, Int.negSucc 1869722652069124, Int.ofNat 12894025513076326, Int.negSucc 18658878692290024, Int.ofNat 18455395052923154,
    Int.negSucc 13770680163970459, Int.ofNat 2810198531187754, Int.ofNat 13965938895201668, Int.negSucc 26142739886530937, Int.ofNat 28867669470493055, Int.negSucc 28353206712842778, Int.ofNat 14833769244616293, Int.ofNat 23757766403902970,
    Int.negSucc 53759394152458804, Int.ofNat 34876506457244542, Int.ofNat 4913607944537229, Int.negSucc 16159455865421799, Int.ofNat 9740349210187575, Int.negSucc 16054486711443612, Int.ofNat 21563195536807744, Int.negSucc 5789573697514282,
    Int.negSucc 15179381245663846, Int.ofNat 18812996418142644, Int.negSucc 8047835051771389, Int.negSucc 2566806006138682, Int.ofNat 6369325958795889, Int.negSucc 4799045173822214, Int.ofNat 1532798547032048, Int.ofNat 685255456692444,
    Int.negSucc 1200721283092233, Int.ofNat 793349981000548, Int.negSucc 288984677914713, Int.ofNat 1227533663439, Int.ofNat 86947833066214, Int.negSucc 77467716306581, Int.ofNat 45735463223914, Int.negSucc 21572647044691,
    Int.ofNat 8622250261170, Int.negSucc 2999484363192, Int.ofNat 924943286968, Int.negSucc 258058072826, Int.ofNat 70534068484, Int.negSucc 21590130420, Int.ofNat 6157377274, Int.ofNat 536927836
],
  [
    Int.negSucc 29122196348514686, Int.negSucc 7179369256481666, Int.ofNat 8568313262190619, Int.negSucc 10414256774796736, Int.ofNat 11896059549875730, Int.negSucc 11751097804785976, Int.ofNat 8624569279398072, Int.negSucc 1918972527231762,
    Int.negSucc 7292651285731074, Int.ofNat 15771836882617905, Int.negSucc 19106635683670626, Int.ofNat 14741147592529627, Int.negSucc 4183289996819648, Int.negSucc 7907932897380567, Int.ofNat 16389560551695642, Int.negSucc 19101807876466222,
    Int.ofNat 16828896215429930, Int.negSucc 8283494261033883, Int.negSucc 6457876739336763, Int.ofNat 18749871457861978, Int.negSucc 23835538252811203, Int.ofNat 26855308176932639, Int.negSucc 19060803734991061, Int.negSucc 13280229161047840,
    Int.ofNat 44656600428076548, Int.negSucc 36474753043955650, Int.ofNat 3417122902890913, Int.ofNat 14369196107409204, Int.negSucc 16931967918095456, Int.ofNat 21071349485893111, Int.negSucc 17473589645858578, Int.negSucc 1849426173799159,
    Int.ofNat 18532165304932239, Int.negSucc 16877977758210874, Int.ofNat 4493510805135217, Int.ofNat 4784610097610333, Int.negSucc 6707253119998348, Int.ofNat 4112030993657195, Int.negSucc 788857004658188, Int.negSucc 1053239941593525,
    Int.ofNat 1248671414353478, Int.negSucc 720280067104443, Int.ofNat 219665906302756, Int.ofNat 32042131921105, Int.negSucc 94210531580567, Int.ofNat 74535052499702, Int.negSucc 41567019935264, Int.ofNat 18845878011486,
    Int.negSucc 7289526130040, Int.ofNat 2461974747512, Int.negSucc 738669454588, Int.ofNat 200998551974, Int.negSucc 54348874357, Int.ofNat 17131814544, Int.negSucc 5255128128, Int.negSucc 469775277
],
  [
    Int.ofNat 23413471999416313, Int.ofNat 5823219627669024, Int.negSucc 7166133835439218, Int.ofNat 9086247371123686, Int.negSucc 10945391528748815, Int.ofNat 11622477618643447, Int.negSucc 9706397509133051, Int.ofNat 4199978480112087,
    Int.ofNat 4568649891703019, Int.negSucc 14173158741036713, Int.ofNat 20456381215613142, Int.negSucc 19995373440995925, Int.ofNat 12549839230952533, Int.negSucc 1184827335078222, Int.negSucc 9386495164668387, Int.ofNat 16151571277298308,
    Int.negSucc 18944212365882478, Int.ofNat 16140716259272381, Int.negSucc 6429412167819036, Int.negSucc 4284805088020143, Int.ofNat 11939193158234006, Int.negSucc 20571692503428404, Int.ofNat 22253293837771436, Int.negSucc 1290179307022676,
    Int.negSucc 26614535055035867, Int.ofNat 27833531408418486, Int.negSucc 5826554866486490, Int.negSucc 10696769040708179, Int.ofNat 16280369918128917, Int.negSucc 18033186189609714, Int.ofNat 9940143493256718, Int.ofNat 7869807793562609,
    Int.negSucc 18190276547765231, Int.ofNat 12195311018886985, Int.negSucc 120353370626790, Int.negSucc 6551369101795555, Int.ofNat 6306786332569351, Int.negSucc 2944063104045655, Int.negSucc 109051851889871, Int.ofNat 1395137215392317,
    Int.negSucc 1232298871055814, Int.ofNat 605529121023123, Int.negSucc 135161087108512, Int.negSucc 66806133452115, Int.ofNat 99185781859915, Int.negSucc 69611404773542, Int.ofNat 36392491559944, Int.negSucc 15745190792386,
    Int.ofNat 5853312830439, Int.negSucc 1906769270303, Int.ofNat 552909137364, Int.negSucc 145179622744, Int.ofNat 37816523223, Int.negSucc 11542552164, Int.ofNat 3457455433, Int.ofNat 460121942
],
  [
    Int.negSucc 18539131765246327, Int.negSucc 4411366085867499, Int.ofNat 5642018275926570, Int.negSucc 7528198340310335, Int.ofNat 9642752247946700, Int.negSucc 11082987603408646, Int.ofNat 10506841425680134, Int.negSucc 6642973698908685,
    Int.negSucc 900958925713657, Int.ofNat 10709214658835004, Int.negSucc 19330567527231677, Int.ofNat 22985346275628983, Int.negSucc 19885263649813910, Int.ofNat 11114851069262656, Int.negSucc 105864557556303, Int.negSucc 10020345273894860,
    Int.ofNat 18270283375339587, Int.negSucc 22340399510982512, Int.ofNat 19172574972885467, Int.negSucc 11562901520918304, Int.ofNat 2454139111681710, Int.ofNat 11289057000711686, Int.negSucc 22801810703563405, Int.ofNat 15207897463947999,
    Int.ofNat 5549136107162490, Int.negSucc 13347801775563347, Int.ofNat 3851901417645704, Int.ofNat 5937096520498120, Int.negSucc 9894598850949542, Int.ofNat 9640602548593248, Int.negSucc 1378696258720259, Int.negSucc 11140090318172912,
    Int.ofNat 14574307039568401, Int.negSucc 6021412365501030, Int.negSucc 3931746272602789, Int.ofNat 7313350861638576, Int.negSucc 5133632889421742, Int.ofNat 1497179465266867, Int.ofNat 954050432840203, Int.negSucc 1591377608791907,
    Int.ofNat 1110156795785240, Int.negSucc 446001250970386, Int.ofNat 42070382404078, Int.ofNat 97973156945520, Int.negSucc 99796618095717, Int.ofNat 62320285539835, Int.negSucc 30366598187421, Int.ofNat 12454984969921,
    Int.negSucc 4419380452618, Int.ofNat 1379213710674, Int.negSucc 383899237399, Int.ofNat 95952206768, Int.negSucc 22975041415, Int.ofNat 5919173309, Int.negSucc 1318462964, Int.negSucc 459676128
]
]

private def e1a_LHA_5_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 16050643481799024, Int.ofNat 3064417961953572, Int.negSucc 4114509569971087, Int.ofNat 5834317828572694, Int.negSucc 8009299879088210, Int.ofNat 10010979776130071, Int.negSucc 10702842128151244, Int.ofNat 8740389620239561,
    Int.negSucc 3189199667153757, Int.negSucc 5551452129237573, Int.ofNat 15073661476357459, Int.negSucc 21862525326898097, Int.ofNat 23175133171228188, Int.negSucc 18284385752074082, Int.ofNat 8934568559360479, Int.ofNat 2305518254889847,
    Int.negSucc 14051490306362867, Int.ofNat 23563704850021193, Int.negSucc 26448225080108235, Int.ofNat 22755288331106266, Int.negSucc 14196527216225746, Int.negSucc 1778480764491324, Int.ofNat 19938741071593730, Int.negSucc 23913177641193380,
    Int.ofNat 11734748952764933, Int.negSucc 947807808068343, Int.negSucc 200675201664940, Int.negSucc 1267260507331056, Int.ofNat 1549679501237378, Int.negSucc 132515092935960, Int.negSucc 5488390127037347, Int.ofNat 11319977928982690,
    Int.negSucc 9090454334865131, Int.ofNat 109782270298131, Int.ofNat 6572925658181926, Int.negSucc 6810670727137425, Int.ofNat 3409020469041336, Int.negSucc 87201727682563, Int.negSucc 1535560420395198, Int.ofNat 1560339905330374,
    Int.negSucc 875469982322380, Int.ofNat 257277982014101, Int.ofNat 46376033460414, Int.negSucc 119303002234165, Int.ofNat 94321981610581, Int.negSucc 52678847596044, Int.ofNat 23822887533569, Int.negSucc 9206717256175,
    Int.ofNat 3095692406287, Int.negSucc 919054805016, Int.ofNat 243794133975, Int.negSucc 56953461731, Int.ofNat 11467777093, Int.negSucc 1373833553, Int.negSucc 515555929, Int.ofNat 411322546
],
  [
    Int.negSucc 15895775250756765, Int.negSucc 1902376140737044, Int.ofNat 2720066426429157, Int.negSucc 4149853318329577, Int.ofNat 6158246734016358, Int.negSucc 8402272265311414, Int.ofNat 10052673178187476, Int.negSucc 9906159082264093,
    Int.ofNat 6769072735443957, Int.negSucc 222576461533469, Int.negSucc 8478577035222142, Int.ofNat 16611995242145473, Int.negSucc 21254125940554517, Int.ofNat 20486204167542084, Int.negSucc 14470330110452696, Int.ofNat 4832915823391596,
    Int.ofNat 7181428259153349, Int.negSucc 18999530911664872, Int.ofNat 25820431852189016, Int.negSucc 25860806159714258, Int.ofNat 19805825808006507, Int.negSucc 5425478714615779, Int.negSucc 14216326518050352, Int.ofNat 25207513954491936,
    Int.negSucc 20728002216657833, Int.ofNat 10314261984420270, Int.negSucc 2707012104912651, Int.negSucc 2245718145502633, Int.ofNat 5199479220016044, Int.negSucc 6811957547517979, Int.ofNat 8904618563408525, Int.negSucc 8984075300021848,
    Int.ofNat 3491334739871209, Int.ofNat 4060541109886395, Int.negSucc 7252405353758956, Int.ofNat 5217226233063876, Int.negSucc 1539317816102849, Int.negSucc 979409703644928, Int.ofNat 1729691763797934, Int.negSucc 1300359053834577,
    Int.ofNat 566625241529358, Int.negSucc 71796466126542, Int.negSucc 113916610717217, Int.ofNat 125613155750600, Int.negSucc 82264385575264, Int.ofNat 41306768989884, Int.negSucc 17277063323938, Int.ofNat 6253337186507,
    Int.negSucc 1976080897841, Int.ofNat 553705901933, Int.negSucc 138985934581, Int.ofNat 29600030024, Int.negSucc 3995667848, Int.negSucc 1403088497, Int.ofNat 1584683529, Int.negSucc 300106734
],
  [
    Int.ofNat 16673607479099752, Int.ofNat 1013750452803295, Int.negSucc 1580948242297668, Int.ofNat 2642605186000944, Int.negSucc 4287680075839619, Int.ofNat 6417819078639669, Int.negSucc 8542768328454542, Int.ofNat 9758948485756701,
    Int.negSucc 8910506178502370, Int.ofNat 5098010170552346, Int.ofNat 1430189449329246, Int.negSucc 9010231295440210, Int.ofNat 15215929077800233, Int.negSucc 17736058264053056, Int.ofNat 15636208657431971, Int.negSucc 9555016844672602,
    Int.ofNat 216814352299080, Int.ofNat 10561951460488913, Int.negSucc 18571365676654861, Int.ofNat 21283112871744838, Int.negSucc 18750355552811124, Int.ofNat 8972686127966453, Int.ofNat 7282409295257140, Int.negSucc 20009407688396450,
    Int.ofNat 20817017398994088, Int.negSucc 13058235097782965, Int.ofNat 3683029438133981, Int.ofNat 4038683871762573, Int.negSucc 8399729842469947, Int.ofNat 9478143738890667, Int.negSucc 8701134278462161, Int.ofNat 5357844825325275,
    Int.ofNat 796197519374704, Int.negSucc 5829759061073747, Int.ofNat 6153693267039846, Int.negSucc 3069681215039000, Int.negSucc 39024598859771, Int.ofNat 1522229543368693, Int.negSucc 1547413045756572, Int.ofNat 891783289854175,
    Int.negSucc 253282610718016, Int.negSucc 73722881813525, Int.ofNat 148118394989308, Int.negSucc 115391481735566, Int.ofNat 64974421238952, Int.negSucc 29430333049162, Int.ofNat 11341645947909, Int.negSucc 3817428640234,
    Int.ofNat 1121479467939, Int.negSucc 294039473506, Int.ofNat 69363886563, Int.negSucc 12961954150, Int.ofNat 261321475, Int.ofNat 2374718755, Int.negSucc 1801254315, Int.ofNat 142766432
],
  [
    Int.negSucc 16676659806775358, Int.negSucc 430322144969414, Int.ofNat 768921135025585, Int.negSucc 1453916890120970, Int.ofNat 2627247594275963, Int.negSucc 4354993848041545, Int.ofNat 6441446470041280, Int.negSucc 8340683000405109,
    Int.ofNat 9155032460046919, Int.negSucc 7868461260692680, Int.ofNat 4057490578119727, Int.ofNat 1623202166829140, Int.negSucc 7620069062549655, Int.ofNat 11912237520408768, Int.negSucc 13093263818202608, Int.ofNat 11049529947211766,
    Int.negSucc 5890349951825187, Int.negSucc 1607691916583517, Int.ofNat 8493027097693400, Int.negSucc 12386972728792770, Int.ofNat 13114436155502104, Int.negSucc 8987609198719630, Int.negSucc 1099591194745559, Int.ofNat 11477189886044084,
    Int.negSucc 14759416466992611, Int.ofNat 10483603512422473, Int.negSucc 2875835236977826, Int.negSucc 4181640422204769, Int.ofNat 8049768025665076, Int.negSucc 8307186618339533, Int.ofNat 6058609944378980, Int.negSucc 1796584256760665,
    Int.negSucc 3097408310172633, Int.ofNat 5458342942352489, Int.negSucc 4025751444116958, Int.ofNat 1025349613385024, Int.ofNat 1026238877343044, Int.negSucc 1543166748449678, Int.ofNat 1118504879027319, Int.negSucc 458778607051043,
    Int.ofNat 5574230565833, Int.ofNat 154656295366792, Int.negSucc 146434206095881, Int.ofNat 92065629183256, Int.negSucc 45479628393580, Int.ofNat 18570857828402, Int.negSucc 6557113613519, Int.ofNat 2032230138018,
    Int.negSucc 545676244825, Int.ofNat 132634997697, Int.negSucc 29301849674, Int.ofNat 4550256077, Int.ofNat 809270726, Int.negSucc 2042109503, Int.ofNat 1384806086, Int.ofNat 11295689
],
  [
    Int.ofNat 14932806787526132, Int.ofNat 119464807308313, Int.negSucc 283517327965483, Int.ofNat 651204753889584, Int.negSucc 1357951425519409, Int.ofNat 2542592948969748, Int.negSucc 4207139813962132, Int.ofNat 6119518305835129,
    Int.negSucc 7731840341680012, Int.ofNat 8191765668651611, Int.negSucc 6795103892428439, Int.ofNat 3476785277753469, Int.ofNat 1100967685699361, Int.negSucc 5584972254681886, Int.ofNat 8626491203498905, Int.negSucc 9721679078082498,
    Int.ofNat 8530036068928594, Int.negSucc 4895617183777656, Int.ofNat 350476284622629, Int.ofNat 3367363760714042, Int.negSucc 6123107598052828, Int.ofNat 6691245200761095, Int.negSucc 2922752210926410, Int.negSucc 3222820115579283,
    Int.ofNat 6723098828710254, Int.negSucc 5489976687150741, Int.ofNat 1220567079869409, Int.ofNat 3224527574717315, Int.negSucc 5508510962475266, Int.ofNat 5075104739567557, Int.negSucc 2696269637331947, Int.negSucc 725042578520861,
    Int.ofNat 3538994554761972, Int.negSucc 3819701293617862, Int.ofNat 1784432743136662, Int.ofNat 414044552565118, Int.negSucc 1355902360809383, Int.ofNat 1200481145813071, Int.negSucc 624739908652175, Int.ofNat 113653589673538,
    Int.ofNat 135793251274922, Int.negSucc 168915720781949, Int.ofNat 117525939361051, Int.negSucc 62849191896007, Int.ofNat 27420926369823, Int.negSucc 10018358410955, Int.ofNat 3212369799446, Int.negSucc 901300833320,
    Int.ofNat 214040596199, Int.negSucc 48252807070, Int.ofNat 10038687948, Int.negSucc 1225715186, Int.negSucc 495342564, Int.ofNat 1130482321, Int.negSucc 720749354, Int.negSucc 122140180
],
  [
    Int.negSucc 11607589642545856, Int.negSucc 1641039907148, Int.ofNat 57862903936710, Int.negSucc 208744923925625, Int.ofNat 548006503846260, Int.negSucc 1213062175348007, Int.ofNat 2295575342113804, Int.negSucc 3769300106031061,
    Int.ofNat 5402953800159107, Int.negSucc 6642868493763565, Int.ofNat 6821188669921848, Int.negSucc 5529487885639739, Int.ofNat 2781921571517407, Int.ofNat 780945586919549, Int.negSucc 4168864397516735, Int.ofNat 6813763143110632,
    Int.negSucc 8209110571613642, Int.ofNat 7642348015676069, Int.negSucc 5494635445667976, Int.ofNat 2776128499229465, Int.ofNat 502856308330829, Int.negSucc 3661279213690221, Int.ofNat 4412859688244085, Int.negSucc 2296861337993741,
    Int.negSucc 183745324293729, Int.ofNat 852239889415713, Int.ofNat 293864133599652, Int.negSucc 1880922816252281, Int.ofNat 2488434923152658, Int.negSucc 1718655822643507, Int.ofNat 17741738527160, Int.ofNat 1874222989908518,
    Int.negSucc 2778654842928776, Int.ofNat 1910370628297098, Int.negSucc 118245702217058, Int.negSucc 1068996244655597, Int.ofNat 1179773733162446, Int.negSucc 721214573675508, Int.ofNat 220739983925411, Int.ofNat 85837018900130,
    Int.negSucc 172297679151458, Int.ofNat 135603692515813, Int.negSucc 76924008746036, Int.ofNat 35660777838856, Int.negSucc 13625002323796, Int.ofNat 4364883941233, Int.negSucc 1255321023694, Int.ofNat 307135759986,
    Int.negSucc 59204459901, Int.ofNat 13331401374, Int.negSucc 2619852504, Int.ofNat 362057297, Int.negSucc 149906285, Int.negSucc 260712554, Int.ofNat 129864341, Int.ofNat 168281965
],
  [
    Int.ofNat 7666866439878272, Int.negSucc 15077002244239, Int.ofNat 8528016583258, Int.ofNat 28703391092280, Int.negSucc 141195030561100, Int.ofNat 424972155838193, Int.negSucc 978733467255249, Int.ofNat 1863919103051673,
    Int.negSucc 3057019835577590, Int.ofNat 4297139273125299, Int.negSucc 5121469245345843, Int.ofNat 5092113923452687, Int.negSucc 3911548962357211, Int.ofNat 1690978072018886, Int.ofNat 1001410142022775, Int.negSucc 3724436766009719,
    Int.ofNat 6049802810037621, Int.negSucc 7137783716187058, Int.ofNat 6690922595849970, Int.negSucc 5159809247055135, Int.ofNat 2483199881946922, Int.ofNat 1142427095013663, Int.negSucc 3949606899065342, Int.ofNat 4449100297146473,
    Int.negSucc 3259970223746011, Int.ofNat 1895446310133492, Int.negSucc 1115896120660246, Int.ofNat 723754663685663, Int.negSucc 222375856424252, Int.negSucc 531709517255569, Int.ofNat 1357884896770893, Int.negSucc 1895113071603252,
    Int.ofNat 1603133877383593, Int.negSucc 442097796006102, Int.negSucc 713505526851804, Int.ofNat 1073944388311528, Int.negSucc 761823589261341, Int.ofNat 301346463477774, Int.ofNat 17806267950612, Int.negSucc 146681258056795,
    Int.ofNat 138546163817796, Int.negSucc 83612994065969, Int.ofNat 39739555188461, Int.negSucc 15904775111058, Int.ofNat 5124787787873, Int.negSucc 1370189782202, Int.ofNat 352902101779, Int.negSucc 65412858607,
    Int.ofNat 6359894351, Int.negSucc 3334333044, Int.ofNat 378882379, Int.negSucc 258121924, Int.ofNat 573331199, Int.negSucc 252433794, Int.ofNat 210123422, Int.negSucc 159229298
],
  [
    Int.negSucc 4182932101458659, Int.ofNat 1966766280065, Int.negSucc 8571604432234, Int.ofNat 9631099179370, Int.ofNat 2235590969202, Int.negSucc 75526903035210, Int.ofNat 276078532501835, Int.negSucc 667715835169445,
    Int.ofNat 1313987992658709, Int.negSucc 2154860591110888, Int.ofNat 2954482892973682, Int.negSucc 3414988471326702, Int.ofNat 3205795816385867, Int.negSucc 2167022819577058, Int.ofNat 536655437612033, Int.ofNat 1417180533579933,
    Int.negSucc 3458080276254756, Int.ofNat 4924469330615043, Int.negSucc 5285714121467762, Int.ofNat 4672669647458230, Int.negSucc 3047307520677723, Int.ofNat 301842213025553, Int.ofNat 2564664764747344, Int.negSucc 4072465253877985,
    Int.ofNat 3849570417723936, Int.negSucc 2624907862650010, Int.ofNat 1219851250259509, Int.negSucc 25102506801169, Int.negSucc 864126548210893, Int.ofNat 1397667069700822, Int.negSucc 1563138135063549, Int.ofNat 1321460137426256,
    Int.negSucc 599441053575280, Int.negSucc 323574427612981, Int.ofNat 841334358851733, Int.negSucc 733195176898078, Int.ofNat 347509952264947, Int.negSucc 42137073180745, Int.negSucc 99440465277159, Int.ofNat 119432306285286,
    Int.negSucc 79777228364805, Int.ofNat 37701902071377, Int.negSucc 14764322418526, Int.ofNat 4918140373953, Int.negSucc 1149851767618, Int.ofNat 220048632998, Int.negSucc 63192273228, Int.negSucc 823444885,
    Int.ofNat 2831596045, Int.ofNat 1907691099, Int.ofNat 382041258, Int.ofNat 269417399, Int.negSucc 651578656, Int.ofNat 376578350, Int.negSucc 308606046, Int.ofNat 120345650
]
]

private def e1a_LHA_5_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 1785666834975564, Int.ofNat 6635621069568, Int.negSucc 774750116054, Int.negSucc 1747951603038, Int.ofNat 12098154803949, Int.negSucc 15432306805291, Int.negSucc 18530158144887, Int.ofNat 119799470655732,
    Int.negSucc 353547713908270, Int.ofNat 751441642463718, Int.negSucc 1236538894698029, Int.ofNat 1678350780184621, Int.negSucc 1860034051368263, Int.ofNat 1561924500369554, Int.negSucc 832676226775561, Int.negSucc 187918507984081,
    Int.ofNat 1439450492677974, Int.negSucc 2552725486076545, Int.ofNat 3049671931182130, Int.negSucc 2926387544519606, Int.ofNat 2223875208692829, Int.negSucc 741930749538803, Int.negSucc 1182165465063285, Int.ofNat 2578593409989318,
    Int.negSucc 2820996353211759, Int.ofNat 2077640941201553, Int.negSucc 899001195095698, Int.negSucc 228823865559447, Int.ofNat 996532732799587, Int.negSucc 1275110399973690, Int.ofNat 1123580125429105, Int.negSucc 659592237838659,
    Int.ofNat 18270222847557, Int.ofNat 497283346857510, Int.negSucc 590463883832450, Int.ofNat 343518861934100, Int.negSucc 75967475282909, Int.negSucc 55762897255655, Int.ofNat 84180976129281, Int.negSucc 63365361584085,
    Int.ofNat 30329565111433, Int.negSucc 9884761366711, Int.ofNat 2908132557274, Int.negSucc 680535287693, Int.negSucc 41736050898, Int.ofNat 9656035809, Int.ofNat 18098574488, Int.ofNat 9619570054,
    Int.negSucc 891065425, Int.negSucc 1749700229, Int.negSucc 807279583, Int.negSucc 269703132, Int.ofNat 499050967, Int.negSucc 268212257, Int.ofNat 253764564, Int.negSucc 75990612
],
  [
    Int.negSucc 520597735379111, Int.negSucc 6228362367945, Int.ofNat 1324052406002, Int.negSucc 4687902245504, Int.ofNat 1331288326840, Int.ofNat 9626685580860, Int.negSucc 17636409601431, Int.ofNat 23863524963677,
    Int.ofNat 3514367787847, Int.negSucc 110306573786844, Int.ofNat 290595017251253, Int.negSucc 524610825919496, Int.ofNat 732086678195980, Int.negSucc 746520421712609, Int.ofNat 540735880009990, Int.negSucc 192307749745066,
    Int.negSucc 330643517178290, Int.ofNat 911971391977387, Int.negSucc 1236926207634969, Int.ofNat 1260062306800496, Int.negSucc 1090520476582138, Int.ofNat 587715961290081, Int.ofNat 290267028315806, Int.negSucc 1127056256513241,
    Int.ofNat 1444320821069155, Int.negSucc 1150111631781758, Int.ofNat 487724801988134, Int.ofNat 209282216860591, Int.negSucc 665298559891495, Int.ofNat 761600228404193, Int.negSucc 561772142037780, Int.ofNat 198537076701428,
    Int.ofNat 174037649026698, Int.negSucc 356727936419291, Int.ofNat 270433887677195, Int.negSucc 78383298350314, Int.negSucc 33901445743801, Int.ofNat 52793986184202, Int.negSucc 38775785366793, Int.ofNat 18911955743927,
    Int.negSucc 3836203384564, Int.negSucc 621484932313, Int.ofNat 170110855652, Int.negSucc 86048271405, Int.ofNat 115417679579, Int.ofNat 24733186648, Int.negSucc 15454349606, Int.negSucc 10791814628,
    Int.negSucc 1631549412, Int.ofNat 1127420923, Int.ofNat 1054390340, Int.ofNat 335214980, Int.negSucc 273653508, Int.ofNat 90166328, Int.negSucc 161434215, Int.ofNat 43879456
],
  [
    Int.ofNat 53703144977007, Int.ofNat 4981206632786, Int.ofNat 2437744925404, Int.ofNat 1614503355587, Int.negSucc 5279478279331, Int.ofNat 3199021613544, Int.negSucc 2024447831443, Int.negSucc 11509134756360,
    Int.ofNat 36134963796732, Int.negSucc 43687564454684, Int.ofNat 29208396820549, Int.ofNat 25341779303644, Int.negSucc 129766983214644, Int.ofNat 197083823871669, Int.negSucc 184403720528075, Int.ofNat 149454286464656,
    Int.negSucc 50370536971699, Int.negSucc 142348993661189, Int.ofNat 271487055303258, Int.negSucc 278632324644574, Int.ofNat 287170383784388, Int.negSucc 267077487129067, Int.ofNat 68506328002275, Int.ofNat 250471434041553,
    Int.negSucc 458940264499540, Int.ofNat 422675621762891, Int.negSucc 187149922585733, Int.negSucc 101326829185885, Int.ofNat 286806707320431, Int.negSucc 297085535312325, Int.ofNat 171570892597640, Int.ofNat 7706404888996,
    Int.negSucc 145968065080589, Int.ofNat 154434204694771, Int.negSucc 54366687619910, Int.negSucc 29731384650377, Int.ofNat 38781617552513, Int.negSucc 18122717180370, Int.ofNat 5417500321762, Int.ofNat 1085151536749,
    Int.negSucc 3327069480750, Int.ofNat 1336897259873, Int.ofNat 177118061359, Int.negSucc 48717985073, Int.negSucc 29150134642, Int.negSucc 45491150484, Int.ofNat 534931359, Int.ofNat 11271231003,
    Int.ofNat 3636407408, Int.negSucc 205808211, Int.negSucc 958353197, Int.negSucc 440123369, Int.ofNat 59216313, Int.ofNat 31244149, Int.ofNat 92383882, Int.negSucc 22388582
],
  [
    Int.ofNat 24558802888273, Int.negSucc 7240221789872, Int.negSucc 3155886830103, Int.ofNat 2732319053536, Int.ofNat 965173786372, Int.negSucc 1553963172289, Int.ofNat 8281239619674, Int.negSucc 11785640731983,
    Int.negSucc 34909443109, Int.ofNat 15923391930392, Int.negSucc 40556464883025, Int.ofNat 64615017284454, Int.negSucc 46835245790347, Int.ofNat 14079214079974, Int.negSucc 6075085269307, Int.negSucc 24982457873441,
    Int.ofNat 69493003452935, Int.negSucc 53112295829215, Int.ofNat 26399600273342, Int.negSucc 53530726365032, Int.ofNat 49452230832164, Int.ofNat 35543458718251, Int.negSucc 98591679455680, Int.ofNat 63760236260573,
    Int.ofNat 16657795147901, Int.negSucc 60699556504809, Int.ofNat 39851268893985, Int.ofNat 17660043818813, Int.negSucc 56515704180333, Int.ofNat 47059822775882, Int.negSucc 3891859044561, Int.negSucc 43826039042297,
    Int.ofNat 60035888970292, Int.negSucc 22621959009532, Int.negSucc 28175072640176, Int.ofNat 35157301144258, Int.negSucc 9482024556460, Int.negSucc 5579996856093, Int.ofNat 5172909431322, Int.negSucc 3350460512896,
    Int.ofNat 1658027975439, Int.ofNat 380923903421, Int.negSucc 594277986347, Int.ofNat 8051428253, Int.ofNat 30522244653, Int.ofNat 29529231975, Int.ofNat 14852646894, Int.negSucc 7149742259,
    Int.negSucc 5345634355, Int.negSucc 824358459, Int.ofNat 649554128, Int.ofNat 510345441, Int.ofNat 98839639, Int.negSucc 72233217, Int.negSucc 64136201, Int.ofNat 11128125
],
  [
    Int.ofNat 3262885225635, Int.ofNat 10913057210039, Int.ofNat 93471873862, Int.negSucc 2869680855394, Int.ofNat 1475238654667, Int.negSucc 3985002967243, Int.ofNat 311209177768, Int.ofNat 9325132174036,
    Int.negSucc 12830289680633, Int.ofNat 15710146770836, Int.negSucc 8951254435407, Int.negSucc 18525505234664, Int.ofNat 32109776183254, Int.negSucc 26846188643155, Int.ofNat 37399688923149, Int.negSucc 33177288294273,
    Int.negSucc 9536851755526, Int.ofNat 30790698484123, Int.negSucc 24470616764162, Int.ofNat 49845871188149, Int.negSucc 80421523177584, Int.ofNat 47182091465873, Int.ofNat 27219839429454, Int.negSucc 72065608899619,
    Int.ofNat 66101366060290, Int.negSucc 33477734847196, Int.ofNat 2974401640357, Int.ofNat 12770307453785, Int.negSucc 19474892384447, Int.ofNat 23181887661611, Int.negSucc 23054235046808, Int.ofNat 18298754366020,
    Int.negSucc 2968847123579, Int.negSucc 20970411455898, Int.ofNat 27989211260055, Int.negSucc 8166478230465, Int.negSucc 10090445483724, Int.ofNat 8836928210334, Int.negSucc 1999787356688, Int.ofNat 2323167019,
    Int.ofNat 591971462960, Int.negSucc 981276567522, Int.ofNat 276179376217, Int.ofNat 185036580365, Int.negSucc 34648645609, Int.negSucc 19344710313, Int.negSucc 18177366198, Int.negSucc 548047664,
    Int.ofNat 5328887033, Int.ofNat 1985005749, Int.negSucc 135293654, Int.negSucc 489697134, Int.negSucc 210925447, Int.ofNat 39730302, Int.ofNat 59747809, Int.ofNat 1037265
],
  [
    Int.negSucc 19693333643910, Int.negSucc 11222774177620, Int.ofNat 2784325344384, Int.ofNat 590718984166, Int.ofNat 504125948766, Int.ofNat 3647801424586, Int.negSucc 6503343663073, Int.ofNat 2063279943618,
    Int.ofNat 1615363992821, Int.negSucc 10679123373834, Int.ofNat 22483696647119, Int.negSucc 15165556351192, Int.ofNat 4128590439375, Int.negSucc 6515805575600, Int.negSucc 5907085485834, Int.ofNat 25718805859818,
    Int.negSucc 15815411860617, Int.ofNat 3306495400233, Int.negSucc 16733432971628, Int.ofNat 16069274301582, Int.ofNat 16289334611187, Int.negSucc 35846166001217, Int.ofNat 19145608346155, Int.ofNat 9193365656312,
    Int.negSucc 23407832237056, Int.ofNat 18715138938059, Int.negSucc 3961491870856, Int.negSucc 9526923009098, Int.ofNat 15920172819676, Int.negSucc 13609630504859, Int.ofNat 5305925099648, Int.ofNat 3456788159103,
    Int.negSucc 11648635319235, Int.ofNat 15276509885997, Int.negSucc 5592782195218, Int.negSucc 9165907107029, Int.ofNat 10597809948106, Int.negSucc 1656241248853, Int.negSucc 2648563000128, Int.ofNat 1487918397806,
    Int.negSucc 734339459636, Int.ofNat 404916053645, Int.ofNat 218081372791, Int.negSucc 233198065208, Int.negSucc 24043091801, Int.ofNat 20456850044, Int.ofNat 14811436938, Int.ofNat 6487118661,
    Int.negSucc 3031350630, Int.negSucc 2713967503, Int.negSucc 479076620, Int.ofNat 329982669, Int.ofNat 257455883, Int.ofNat 20467496, Int.negSucc 53410956, Int.negSucc 10648408
],
  [
    Int.ofNat 12446555853898, Int.ofNat 7195944636126, Int.negSucc 2819697839333, Int.ofNat 247605622855, Int.negSucc 2731040126076, Int.ofNat 952386635131, Int.ofNat 4110279521896, Int.negSucc 5006543910656,
    Int.ofNat 7470471667096, Int.negSucc 5947729933810, Int.negSucc 7016560841398, Int.ofNat 12119032361372, Int.negSucc 8592640052816, Int.ofNat 15883591664491, Int.negSucc 16281120579984, Int.negSucc 2082605191762,
    Int.ofNat 8599133292561, Int.negSucc 2984762368340, Int.ofNat 15514401111333, Int.negSucc 32761532811488, Int.ofNat 23102174852920, Int.ofNat 3500547155174, Int.negSucc 19717198313068, Int.ofNat 19412132240664,
    Int.negSucc 11308336380584, Int.ofNat 3868081889066, Int.negSucc 407223543785, Int.negSucc 360222045108, Int.ofNat 1089404804607, Int.negSucc 3535956367794, Int.ofNat 6130189543584, Int.negSucc 6389685578645,
    Int.ofNat 4986196460269, Int.negSucc 842225754689, Int.negSucc 6649402321510, Int.ofNat 9173240573566, Int.negSucc 2238079270293, Int.negSucc 4083283143667, Int.ofNat 3031593716015, Int.negSucc 303952611916,
    Int.negSucc 144188562545, Int.ofNat 185669275880, Int.negSucc 349969787374, Int.ofNat 80403713146, Int.ofNat 92382357146, Int.negSucc 8874472341, Int.negSucc 12694125438, Int.negSucc 8631881897,
    Int.negSucc 419321241, Int.ofNat 2579132175, Int.ofNat 1088773681, Int.negSucc 66741543, Int.negSucc 247786269, Int.negSucc 79019530, Int.ofNat 39337301, Int.ofNat 20672996
],
  [
    Int.negSucc 328403651143, Int.negSucc 1367509694425, Int.ofNat 1192456786129, Int.ofNat 1001973666439, Int.ofNat 1848262360294, Int.negSucc 3666492164601, Int.ofNat 874315225941, Int.ofNat 84842983060,
    Int.negSucc 4273840269715, Int.ofNat 10793481710792, Int.negSucc 6364156279932, Int.ofNat 580298208442, Int.negSucc 2927121161714, Int.negSucc 3229886510560, Int.ofNat 13451085135426, Int.negSucc 7678972955074,
    Int.ofNat 656771527878, Int.negSucc 6815564736484, Int.ofNat 5773958230547, Int.ofNat 10315025025719, Int.negSucc 19578350208517, Int.ofNat 11431175120657, Int.ofNat 2750488619167, Int.negSucc 11482629681771,
    Int.ofNat 12032700211608, Int.negSucc 7069979595853, Int.ofNat 796417405744, Int.ofNat 3813491825218, Int.negSucc 5961258287209, Int.ofNat 6122740737321, Int.negSucc 4189997128275, Int.ofNat 778141155361,
    Int.ofNat 2130367785617, Int.negSucc 4510480964690, Int.ofNat 5583723004085, Int.negSucc 1943864121352, Int.negSucc 3682119117282, Int.ofNat 4058216856354, Int.negSucc 390153649663, Int.negSucc 1148730557333,
    Int.ofNat 477889864877, Int.negSucc 204661330185, Int.ofNat 150298036273, Int.ofNat 95692593616, Int.negSucc 93177844425, Int.negSucc 21136649974, Int.ofNat 9838784925, Int.ofNat 8336816516,
    Int.ofNat 3264568670, Int.negSucc 1328332621, Int.negSucc 1435437715, Int.negSucc 293780803, Int.ofNat 160711635, Int.ofNat 112799919, Int.negSucc 10776162, Int.negSucc 24453597
]
]

private def e1a_LHA_5_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 5531490744444, Int.negSucc 3381687595626, Int.negSucc 289679754227, Int.negSucc 1980908379422, Int.ofNat 925032774413, Int.ofNat 2326877503430, Int.negSucc 2104223462948, Int.ofNat 3612031748496,
    Int.negSucc 3299353907507, Int.negSucc 4072027422503, Int.ofNat 6398250513704, Int.negSucc 3573030677270, Int.ofNat 7586528149650, Int.negSucc 8110755898703, Int.negSucc 1610307120008, Int.ofNat 4432551129072,
    Int.negSucc 292643447761, Int.ofNat 5716753524980, Int.negSucc 14230768017612, Int.ofNat 10173930572080, Int.ofNat 1433496017157, Int.negSucc 7812807809768, Int.ofNat 6734714848104, Int.negSucc 2667863053827,
    Int.negSucc 424409348842, Int.ofNat 968048097962, Int.ofNat 310426757378, Int.negSucc 1640116468735, Int.ofNat 1888509698790, Int.negSucc 945645595894, Int.negSucc 936848339187, Int.ofNat 2605410351332,
    Int.negSucc 2850379906023, Int.ofNat 2155610494226, Int.negSucc 406280868981, Int.negSucc 2674096340687, Int.ofNat 3721418090458, Int.negSucc 811855703244, Int.negSucc 1760587901925, Int.ofNat 1166411057272,
    Int.negSucc 11549341909, Int.negSucc 65673689586, Int.ofNat 48269918501, Int.negSucc 139643130805, Int.ofNat 25376067408, Int.ofNat 45473312127, Int.negSucc 291930215, Int.negSucc 7294031487,
    Int.negSucc 4586685547, Int.negSucc 357343281, Int.ofNat 1249288854, Int.ofNat 606173733, Int.negSucc 7551369, Int.negSucc 105067747, Int.negSucc 12582463, Int.ofNat 22588214
],
  [
    Int.ofNat 6211567366026, Int.ofNat 6285543649106, Int.ofNat 777929769472, Int.ofNat 996779313124, Int.negSucc 2467658795645, Int.ofNat 226123176961, Int.negSucc 182700500755, Int.negSucc 1862158965958,
    Int.ofNat 5838297939663, Int.negSucc 2829769804873, Int.negSucc 837986548308, Int.negSucc 960315891214, Int.negSucc 2174322377352, Int.ofNat 7886040556361, Int.negSucc 4366443836570, Int.negSucc 45551396238,
    Int.negSucc 3031675741136, Int.ofNat 2539454294918, Int.ofNat 6041030864142, Int.negSucc 11340584306048, Int.ofNat 7656146859357, Int.negSucc 423481172449, Int.negSucc 4739042050276, Int.ofNat 6219096183761,
    Int.negSucc 4854461878328, Int.ofNat 2467840393529, Int.negSucc 443388185319, Int.negSucc 922767496820, Int.ofNat 1781477149890, Int.negSucc 2240653734887, Int.ofNat 2329940019707, Int.negSucc 1667747896630,
    Int.ofNat 282478525533, Int.ofNat 966415186971, Int.negSucc 1982729018598, Int.ofNat 2431979149081, Int.negSucc 827835461136, Int.negSucc 1626120963071, Int.ofNat 1721854214186, Int.negSucc 82881991383,
    Int.negSucc 507453905861, Int.ofNat 149039621227, Int.negSucc 60706409075, Int.ofNat 66576224045, Int.ofNat 44639700565, Int.negSucc 39558958821, Int.negSucc 14374362211, Int.ofNat 4239746650,
    Int.ofNat 4832786013, Int.ofNat 1836937894, Int.negSucc 594303066, Int.negSucc 756843821, Int.negSucc 182564035, Int.ofNat 59028967, Int.ofNat 28711545, Int.negSucc 17427539
],
  [
    Int.negSucc 6968985624966, Int.negSucc 8619653523347, Int.negSucc 1106926378585, Int.ofNat 1125633369163, Int.ofNat 1686954554165, Int.negSucc 913207204005, Int.ofNat 1858026999313, Int.negSucc 2065332218465,
    Int.negSucc 2570146019384, Int.ofNat 3763543832064, Int.negSucc 1420296117888, Int.ofNat 3611090545922, Int.negSucc 4081196045772, Int.negSucc 1576097570637, Int.ofNat 3098004627485, Int.negSucc 96907097439,
    Int.ofNat 2266575224544, Int.negSucc 6490140899601, Int.ofNat 4208674863892, Int.ofNat 1936764493558, Int.negSucc 5000067955699, Int.ofNat 3709543463432, Int.negSucc 584623524164, Int.negSucc 1871529770598,
    Int.ofNat 2425443372208, Int.negSucc 1398897951819, Int.negSucc 107426748452, Int.ofNat 1259966368533, Int.negSucc 1692938985462, Int.ofNat 1416038898061, Int.negSucc 658088204498, Int.negSucc 405682026103,
    Int.ofNat 1284854682977, Int.negSucc 1441995647396, Int.ofNat 1102325330692, Int.negSucc 250100345247, Int.negSucc 1199312774888, Int.ofNat 1674913464769, Int.negSucc 325815797205, Int.negSucc 806947815178,
    Int.ofNat 470481356618, Int.ofNat 41526177046, Int.negSucc 23826840089, Int.ofNat 8869349834, Int.negSucc 61876575541, Int.ofNat 7601826266, Int.ofNat 23078266483, Int.ofNat 2000793603,
    Int.negSucc 3900935350, Int.negSucc 2674607312, Int.negSucc 343830284, Int.ofNat 617030902, Int.ofNat 347241644, Int.ofNat 30819528, Int.negSucc 20995424, Int.ofNat 11114954
],
  [
    Int.ofNat 9178814777862, Int.ofNat 10312330588040, Int.ofNat 45450101128, Int.negSucc 2281089104614, Int.negSucc 135379721416, Int.negSucc 226717941248, Int.negSucc 774653151930, Int.ofNat 3510084235866,
    Int.negSucc 1392437685215, Int.negSucc 1159361840369, Int.negSucc 250714954801, Int.negSucc 1314749147586, Int.ofNat 4752870697919, Int.negSucc 2559140258584, Int.negSucc 371034327768, Int.negSucc 1366143111435,
    Int.ofNat 1451422463878, Int.ofNat 3132243755211, Int.negSucc 6185400269228, Int.ofNat 4402733890346, Int.negSucc 683354975856, Int.negSucc 1917469818585, Int.ofNat 2597237098491, Int.negSucc 1955582963631,
    Int.ofNat 1052938358748, Int.negSucc 516506284649, Int.ofNat 321165645847, Int.negSucc 207385774448, Int.negSucc 36560711609, Int.ofNat 423220446062, Int.negSucc 807217134973, Int.ofNat 1034970865489,
    Int.negSucc 844205175075, Int.ofNat 225990209272, Int.ofNat 395536430824, Int.negSucc 926196446404, Int.ofNat 1158744781435, Int.negSucc 384451664235, Int.negSucc 772252120989, Int.ofNat 775042903475,
    Int.ofNat 5920010890, Int.negSucc 234471383568, Int.ofNat 40400629507, Int.negSucc 18779405397, Int.ofNat 32703714314, Int.ofNat 22757930479, Int.negSucc 17655864837, Int.negSucc 9080942156,
    Int.ofNat 1580451875, Int.ofNat 2746349170, Int.ofNat 1135867627, Int.negSucc 213742758, Int.negSucc 393632759, Int.negSucc 128805339, Int.negSucc 9253721, Int.negSucc 13719563
],
  [
    Int.negSucc 10964608384441, Int.negSucc 10341234095401, Int.ofNat 1821304201371, Int.ofNat 1713470698684, Int.negSucc 339417051146, Int.ofNat 1026755376518, Int.negSucc 1496206393631, Int.negSucc 1695480111805,
    Int.ofNat 2401112471489, Int.negSucc 456107144154, Int.ofNat 1692073709905, Int.negSucc 2150982429553, Int.negSucc 1355315573423, Int.ofNat 2340895808040, Int.negSucc 204597820194, Int.ofNat 1009958508449,
    Int.negSucc 3292076584831, Int.ofNat 1944428597608, Int.ofNat 1698792173824, Int.negSucc 3566336841856, Int.ofNat 2764937925047, Int.negSucc 692039432986, Int.negSucc 1141420015383, Int.ofNat 1903157510348,
    Int.negSucc 1639962353186, Int.ofNat 869497878743, Int.negSucc 61239207191, Int.negSucc 532140797391, Int.ofNat 853476580719, Int.negSucc 906217195523, Int.ofNat 713867028436, Int.negSucc 334163636541,
    Int.negSucc 192362979982, Int.ofNat 642408825579, Int.negSucc 746077315290, Int.ofNat 588730895246, Int.negSucc 149325790109, Int.negSucc 583374157116, Int.ofNat 804812041734, Int.negSucc 131082696413,
    Int.negSucc 392360109005, Int.ofNat 194293744447, Int.ofNat 41169403322, Int.negSucc 6247987663, Int.negSucc 967440294, Int.negSucc 30114221819, Int.ofNat 1575267714, Int.ofNat 12177732985,
    Int.ofNat 2202637936, Int.negSucc 2045714624, Int.negSucc 1610635191, Int.negSucc 301499170, Int.ofNat 287813581, Int.ofNat 204452612, Int.ofNat 56646436, Int.ofNat 24205904
],
  [
    Int.ofNat 9117089353762, Int.ofNat 7110272750427, Int.negSucc 2795051549359, Int.negSucc 461460009311, Int.negSucc 247468795037, Int.negSucc 238971848505, Int.ofNat 2341767598622, Int.negSucc 802879117096,
    Int.negSucc 1110160245194, Int.negSucc 25791421912, Int.negSucc 698289980215, Int.ofNat 2907254287109, Int.negSucc 1505629937000, Int.negSucc 550699459735, Int.negSucc 487165721313, Int.ofNat 854980630425,
    Int.ofNat 1609739684434, Int.negSucc 3348466954744, Int.ofNat 2294801899806, Int.negSucc 137197508929, Int.negSucc 1243884194995, Int.ofNat 1363243514775, Int.negSucc 682083482299, Int.negSucc 25821667487,
    Int.ofNat 290706141260, Int.negSucc 132665604206, Int.negSucc 179294023676, Int.ofNat 395253429482, Int.negSucc 409237786940, Int.ofNat 225707799458, Int.ofNat 70635545015, Int.negSucc 359783883838,
    Int.ofNat 542627324081, Int.negSucc 481823711693, Int.ofNat 175911427071, Int.ofNat 159294283090, Int.negSucc 459711511932, Int.ofNat 587840987824, Int.negSucc 185799391764, Int.negSucc 389869969486,
    Int.ofNat 363379432809, Int.ofNat 28226635198, Int.negSucc 112746329193, Int.ofNat 5351454708, Int.negSucc 6467286476, Int.ofNat 17235149679, Int.ofNat 12639884314, Int.negSucc 8068406696,
    Int.negSucc 5716869416, Int.ofNat 338987824, Int.ofNat 1585482692, Int.ofNat 768817512, Int.negSucc 31451284, Int.negSucc 206120149, Int.negSucc 108552306, Int.negSucc 48616178
],
  [
    Int.negSucc 3180930102068, Int.negSucc 1265664042831, Int.ofNat 1996768967900, Int.negSucc 130235308838, Int.ofNat 604593753964, Int.negSucc 1209519858598, Int.negSucc 1154075771116, Int.ofNat 1675854950506,
    Int.negSucc 45086590628, Int.ofNat 759734862651, Int.negSucc 1231126358885, Int.negSucc 1039661556966, Int.ofNat 1758333621783, Int.negSucc 225068544224, Int.ofNat 449168627818, Int.negSucc 1817487938062,
    Int.ofNat 1079960013584, Int.ofNat 1140432243720, Int.negSucc 2348783784694, Int.ofNat 1917195061258, Int.negSucc 677102994570, Int.negSucc 446502026360, Int.ofNat 968395273882, Int.negSucc 940188779651,
    Int.ofNat 665279978785, Int.negSucc 370459282106, Int.ofNat 127219499076, Int.ofNat 72044360952, Int.negSucc 237351616200, Int.ofNat 363701447378, Int.negSucc 416667667456, Int.ofNat 361366733956,
    Int.negSucc 194181840505, Int.negSucc 72965907597, Int.ofNat 318340322969, Int.negSucc 392857154344, Int.ofNat 323402056709, Int.negSucc 86696329738, Int.negSucc 302435307140, Int.ofNat 404957304715,
    Int.negSucc 48443001933, Int.negSucc 200845474581, Int.ofNat 80291391041, Int.ofNat 30517399781, Int.ofNat 594626289, Int.negSucc 2463231529, Int.negSucc 15787543843, Int.negSucc 424629339,
    Int.ofNat 6526601010, Int.ofNat 1849719907, Int.negSucc 976897573, Int.negSucc 992535262, Int.negSucc 277888206, Int.ofNat 112550426, Int.ofNat 131271245, Int.ofNat 77456496
],
  [
    Int.negSucc 4124368388310, Int.negSucc 4718941185296, Int.negSucc 341694376257, Int.negSucc 78212679043, Int.ofNat 74912533469, Int.ofNat 1713812806749, Int.negSucc 578092864516, Int.negSucc 985887566064,
    Int.ofNat 47175532732, Int.negSucc 303367454811, Int.ofNat 1818471202344, Int.negSucc 913146341070, Int.negSucc 598432510302, Int.negSucc 30834511713, Int.ofNat 477996997428, Int.ofNat 883297243932,
    Int.negSucc 1917286923640, Int.ofNat 1227739482400, Int.ofNat 169859980861, Int.negSucc 1039413980246, Int.ofNat 1032523758059, Int.negSucc 449570492384, Int.negSucc 179980725913, Int.ofNat 501586190641,
    Int.negSucc 472790439022, Int.ofNat 233482723211, Int.ofNat 49194326007, Int.negSucc 257111068509, Int.ofNat 340065249490, Int.negSucc 303411111642, Int.ofNat 172090694738, Int.ofNat 10296673126,
    Int.negSucc 186299927894, Int.ofNat 302151409490, Int.negSucc 281309302785, Int.ofNat 121675240940, Int.ofNat 65952841579, Int.negSucc 241715599796, Int.ofNat 312593425947, Int.negSucc 90712208698,
    Int.negSucc 207525907895, Int.ofNat 175505040572, Int.ofNat 28903707847, Int.negSucc 55727427298, Int.negSucc 4667958716, Int.negSucc 2898039593, Int.ofNat 9596915115, Int.ofNat 7483072590,
    Int.negSucc 3780030193, Int.negSucc 3584461168, Int.negSucc 133606415, Int.ofNat 904244266, Int.ofNat 535285706, Int.ofNat 54843843, Int.negSucc 110468386, Int.negSucc 100047914
]
]

private def e1a_LHA_5_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 9402029807930, Int.ofNat 8641297437206, Int.negSucc 827776085469, Int.ofNat 116348333105, Int.negSucc 1157504520389, Int.negSucc 804129136066, Int.ofNat 1316637787483, Int.ofNat 130495879902,
    Int.ofNat 289669610725, Int.negSucc 784660308052, Int.negSucc 743677323996, Int.ofNat 1308733410278, Int.negSucc 180914802059, Int.ofNat 142819936742, Int.negSucc 1028439187307, Int.ofNat 664437805580,
    Int.ofNat 702549669207, Int.negSucc 1475815898717, Int.ofNat 1203730284196, Int.negSucc 424340600866, Int.negSucc 245554137833, Int.ofNat 502348633430, Int.negSucc 416681962845, Int.ofNat 229292094414,
    Int.negSucc 109736542242, Int.ofNat 87144902105, Int.negSucc 105935406337, Int.ofNat 101090190859, Int.negSucc 45712378919, Int.negSucc 46399162717, Int.ofNat 144523463533, Int.negSucc 208470916091,
    Int.ofNat 206214078872, Int.negSucc 128345082603, Int.negSucc 17497718751, Int.ofNat 159702682524, Int.negSucc 213198325968, Int.ofNat 183094414690, Int.negSucc 49642557457, Int.negSucc 165121703072,
    Int.ofNat 210921749846, Int.negSucc 13458349757, Int.negSucc 107280479488, Int.ofNat 32077069887, Int.ofNat 20517447920, Int.ofNat 2900713902, Int.negSucc 1886140409, Int.negSucc 8872848482,
    Int.negSucc 1058341024, Int.ofNat 3614541221, Int.ofNat 1461908936, Int.negSucc 430036870, Int.negSucc 638265147, Int.negSucc 251403424, Int.ofNat 28151915, Int.ofNat 101514645
],
  [
    Int.negSucc 10480618362317, Int.negSucc 9411134794722, Int.ofNat 999966137738, Int.ofNat 563842839492, Int.ofNat 1458906761070, Int.negSucc 527791393331, Int.negSucc 897461407460, Int.ofNat 74823473335,
    Int.negSucc 64981946762, Int.ofNat 1176535577659, Int.negSucc 589574909514, Int.negSucc 563330125078, Int.ofNat 178234026328, Int.ofNat 262772688201, Int.ofNat 511348022739, Int.negSucc 1174199271166,
    Int.ofNat 725544282817, Int.ofNat 217035922842, Int.negSucc 815017650070, Int.ofNat 812957521806, Int.negSucc 406457862583, Int.negSucc 52446217140, Int.ofNat 327431798702, Int.negSucc 385094733589,
    Int.ofNat 302368365545, Int.negSucc 164211285276, Int.ofNat 24466553488, Int.ofNat 90713919172, Int.negSucc 166377262686, Int.ofNat 193732877186, Int.negSucc 172169492590, Int.ofNat 104339634773,
    Int.negSucc 5019459100, Int.negSucc 97450157516, Int.ofNat 169709593831, Int.negSucc 164838857661, Int.ofNat 79419107334, Int.ofNat 28383403868, Int.negSucc 133399998022, Int.ofNat 172235690134,
    Int.negSucc 43636720714, Int.negSucc 115587579777, Int.ofNat 86396286997, Int.ofNat 23624355933, Int.negSucc 27839267665, Int.negSucc 6353831035, Int.negSucc 1863076537, Int.ofNat 5424087211,
    Int.ofNat 4647142065, Int.negSucc 1670087360, Int.negSucc 2257009148, Int.negSucc 329828078, Int.ofNat 506337913, Int.ofNat 391961676, Int.ofNat 94217141, Int.negSucc 64843756
],
  [
    Int.ofNat 8588049439971, Int.ofNat 8081629694487, Int.negSucc 881346429816, Int.negSucc 1470995998658, Int.negSucc 664321860064, Int.ofNat 1140139119983, Int.ofNat 210990444589, Int.ofNat 55170514744,
    Int.negSucc 554378655968, Int.negSucc 513332412672, Int.ofNat 978606994394, Int.negSucc 128237632561, Int.negSucc 30390750479, Int.negSucc 570953308044, Int.ofNat 418422116823, Int.ofNat 440644067057,
    Int.negSucc 941252625906, Int.ofNat 741134737401, Int.negSucc 202259432249, Int.negSucc 239065327909, Int.ofNat 369422646716, Int.negSucc 244615398523, Int.ofNat 49112481846, Int.ofNat 76008835133,
    Int.negSucc 90692113069, Int.ofNat 27929639791, Int.ofNat 54058805292, Int.negSucc 108552314077, Int.ofNat 113575592964, Int.negSucc 72777871011, Int.ofNat 5403421221, Int.ofNat 66168841244,
    Int.negSucc 116774125360, Int.ofNat 126242498473, Int.negSucc 86647328748, Int.ofNat 2678203688, Int.ofNat 82661623397, Int.negSucc 119874516028, Int.ofNat 106704595069, Int.negSucc 28050603559,
    Int.negSucc 94235334948, Int.ofNat 112792470227, Int.ofNat 517343829, Int.negSucc 59112154113, Int.ofNat 11563174357, Int.ofNat 13157377725, Int.ofNat 3270003609, Int.negSucc 1181752182,
    Int.negSucc 5201698186, Int.negSucc 1060550668, Int.ofNat 2014461773, Int.ofNat 1083074853, Int.negSucc 146917264, Int.negSucc 419406948, Int.negSucc 218560977, Int.negSucc 5939269
],
  [
    Int.negSucc 5471919621272, Int.negSucc 5329581603032, Int.ofNat 1185015733772, Int.ofNat 1586836164839, Int.negSucc 503481702423, Int.negSucc 835557832672, Int.ofNat 88854514268, Int.ofNat 69072420682,
    Int.ofNat 789204565244, Int.negSucc 414552515832, Int.negSucc 488206202077, Int.ofNat 254195620524, Int.ofNat 150389247408, Int.ofNat 295427138927, Int.negSucc 750059566788, Int.ofNat 467514895548,
    Int.ofNat 174737046568, Int.negSucc 590553300872, Int.ofNat 591322830518, Int.negSucc 314739316265, Int.ofNat 7123834520, Int.ofNat 171663541749, Int.negSucc 209606417506, Int.ofNat 171741434078,
    Int.negSucc 119682876666, Int.ofNat 78457860029, Int.negSucc 44189578440, Int.ofNat 6639446919, Int.ofNat 36250580646, Int.negSucc 75413608260, Int.ofNat 98627449574, Int.negSucc 97116734563,
    Int.ofNat 66468991802, Int.negSucc 12234735234, Int.negSucc 49479982986, Int.ofNat 96069811891, Int.negSucc 97653149396, Int.ofNat 50969189892, Int.ofNat 12745614210, Int.negSucc 76722583846,
    Int.ofNat 97506486258, Int.negSucc 20086964964, Int.negSucc 66825001839, Int.ofNat 43001155671, Int.ofNat 17667846386, Int.negSucc 13827621879, Int.negSucc 5619724854, Int.negSucc 1568184681,
    Int.ofNat 3189551573, Int.ofNat 3045422672, Int.negSucc 704303099, Int.negSucc 1456450369, Int.negSucc 363331553, Int.ofNat 287180464, Int.ofNat 300378427, Int.ofNat 101343573
],
  [
    Int.ofNat 1995399761220, Int.ofNat 1465647266960, Int.negSucc 1581491625760, Int.negSucc 590166828220, Int.ofNat 1066377913872, Int.ofNat 203705401573, Int.negSucc 91662268758, Int.negSucc 420042465223,
    Int.negSucc 335297382250, Int.ofNat 744539671973, Int.negSucc 91925887866, Int.negSucc 121853269440, Int.negSucc 301092683068, Int.ofNat 265480120073, Int.ofNat 288897471829, Int.negSucc 626899860339,
    Int.ofNat 476651681468, Int.negSucc 84387524498, Int.negSucc 232784443835, Int.ofNat 317594073550, Int.negSucc 208365671671, Int.ofNat 38448138461, Int.ofNat 86656329379, Int.negSucc 131145274377,
    Int.ofNat 109278683958, Int.negSucc 52451268846, Int.negSucc 10927751708, Int.ofNat 60881944853, Int.negSucc 86023795714, Int.ofNat 82552377432, Int.negSucc 54707719384, Int.ofNat 12096421124,
    Int.ofNat 33743977451, Int.negSucc 68375654555, Int.ofNat 78542555628, Int.negSucc 57526612044, Int.ofNat 7862263552, Int.ofNat 44455558536, Int.negSucc 69716516759, Int.ofNat 63606933742,
    Int.negSucc 15487078254, Int.negSucc 55909914823, Int.ofNat 61614159032, Int.ofNat 5403031388, Int.negSucc 33342750574, Int.ofNat 2937573362, Int.ofNat 8104465181, Int.ofNat 2938598860,
    Int.negSucc 501668887, Int.negSucc 3158137924, Int.negSucc 973529435, Int.ofNat 1127374535, Int.ofNat 806520860, Int.negSucc 5452494, Int.negSucc 285990932, Int.negSucc 188888523
],
  [
    Int.ofNat 2009424429733, Int.ofNat 3090743759588, Int.ofNat 1257888158458, Int.negSucc 744202585291, Int.negSucc 798073275301, Int.ofNat 159002513175, Int.ofNat 162280401285, Int.ofNat 541205083233,
    Int.negSucc 326866311473, Int.negSucc 407115568314, Int.ofNat 271782959921, Int.ofNat 95543406707, Int.ofNat 156601546164, Int.negSucc 486367462625, Int.ofNat 314812806494, Int.ofNat 127876554484,
    Int.negSucc 418108377525, Int.ofNat 411896418283, Int.negSucc 210235643316, Int.negSucc 4832536234, Int.ofNat 116484458964, Int.negSucc 120377302605, Int.ofNat 72962445925, Int.negSucc 29208723925,
    Int.ofNat 13189938058, Int.negSucc 20660445537, Int.ofNat 34106558309, Int.negSucc 37515806804, Int.ofNat 24347030459, Int.ofNat 2035605234, Int.negSucc 31298705070, Int.ofNat 52845442729,
    Int.negSucc 58914931455, Int.ofNat 45142826966, Int.negSucc 14069414867, Int.negSucc 24537324342, Int.ofNat 55343872938, Int.negSucc 58905195708, Int.ofNat 32690957379, Int.ofNat 5981378380,
    Int.negSucc 45699916372, Int.ofNat 56383516593, Int.negSucc 8245395346, Int.negSucc 39777049200, Int.ofNat 21304744780, Int.ofNat 12591649081, Int.negSucc 6732769699, Int.negSucc 4262964549,
    Int.negSucc 1297370296, Int.ofNat 1840463855, Int.ofNat 2004936200, Int.negSucc 225784845, Int.negSucc 939014038, Int.negSucc 333494402, Int.ofNat 164539128, Int.ofNat 232805485
],
  [
    Int.negSucc 6741346124277, Int.negSucc 7452448070383, Int.ofNat 179405059819, Int.ofNat 1456563306519, Int.ofNat 203441054327, Int.negSucc 231776399277, Int.negSucc 365820568809, Int.negSucc 209746248274,
    Int.ofNat 591963418927, Int.negSucc 70041006688, Int.negSucc 166197472071, Int.negSucc 142883734152, Int.ofNat 172691475507, Int.ofNat 194055298786, Int.negSucc 434610691589, Int.ofNat 325067298568,
    Int.negSucc 35015392466, Int.negSucc 199878649477, Int.ofNat 262095994339, Int.negSucc 179625138449, Int.ofNat 50819708200, Int.ofNat 47012527864, Int.negSucc 89924048253, Int.ofNat 90150123625,
    Int.negSucc 68823260875, Int.ofNat 40569405995, Int.negSucc 11183845700, Int.negSucc 16454307119, Int.ofNat 38927313581, Int.negSucc 51481317460, Int.ofNat 50416908119, Int.negSucc 35950588754,
    Int.ofNat 11421263821, Int.ofNat 16918754688, Int.negSucc 40141320257, Int.ofNat 49029764568, Int.negSucc 37777137711, Int.ofNat 7856492441, Int.ofNat 24724325033, Int.negSucc 41790288303,
    Int.ofNat 38625748232, Int.negSucc 8181012101, Int.negSucc 34182288666, Int.ofNat 34137513862, Int.ofNat 6318433642, Int.negSucc 19132555769, Int.negSucc 486741218, Int.ofNat 4963593017,
    Int.ofNat 2435011354, Int.negSucc 167364043, Int.negSucc 1985476611, Int.negSucc 790101632, Int.ofNat 641190044, Int.ofNat 594617866, Int.ofNat 49824285, Int.negSucc 207652663
],
  [
    Int.ofNat 9948438932524, Int.ofNat 9272122099266, Int.negSucc 1906657471487, Int.negSucc 1174811138260, Int.ofNat 205156647324, Int.ofNat 267566095164, Int.ofNat 406585633918, Int.negSucc 284583899840,
    Int.negSucc 341192729966, Int.ofNat 262844896040, Int.ofNat 68748432647, Int.ofNat 68341695223, Int.negSucc 316234499763, Int.ofNat 215362659438, Int.ofNat 95321781639, Int.negSucc 301799643098,
    Int.ofNat 289276287750, Int.negSucc 132911779568, Int.negSucc 28604798894, Int.ofNat 106101835766, Int.negSucc 96068913624, Int.ofNat 43669434412, Int.ofNat 5785138002, Int.negSucc 29508704351,
    Int.ofNat 26390834871, Int.negSucc 6964611553, Int.negSucc 16071593646, Int.ofNat 32216937942, Int.negSucc 35784328745, Int.ofNat 26120481806, Int.negSucc 7274589377, Int.negSucc 13895779005,
    Int.ofNat 30632777171, Int.negSucc 37498916481, Int.ofNat 31259983988, Int.negSucc 12676387020, Int.negSucc 12087587826, Int.ofNat 32619678611, Int.negSucc 36358361364, Int.ofNat 21114155031,
    Int.ofNat 3067472823, Int.negSucc 28018213177, Int.ofNat 33208368968, Int.negSucc 2564538479, Int.negSucc 24272649922, Int.ofNat 10307468940, Int.ofNat 8786891077, Int.negSucc 2981840987,
    Int.negSucc 3076006943, Int.negSucc 1167900947, Int.ofNat 1069432552, Int.ofNat 1379758657, Int.negSucc 6710724, Int.negSucc 619560822, Int.negSucc 286161588, Int.ofNat 99032293
]
]

private def e1a_LHA_5_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 9244242403415, Int.negSucc 7324480769416, Int.ofNat 2607617150031, Int.ofNat 381544776147, Int.negSucc 288820270846, Int.negSucc 335701221220, Int.negSucc 131663499336, Int.ofNat 480383278027,
    Int.negSucc 60849260996, Int.negSucc 178118684717, Int.negSucc 52025057127, Int.ofNat 117200360494, Int.ofNat 130008133870, Int.negSucc 308664145439, Int.ofNat 231198307744, Int.negSucc 15433600807,
    Int.negSucc 159886824936, Int.ofNat 204649822473, Int.negSucc 140767920073, Int.ofNat 44251733824, Int.ofNat 25661603014, Int.negSucc 52867508865, Int.ofNat 50313264724, Int.negSucc 37726461376,
    Int.ofNat 27324914187, Int.negSucc 21143634792, Int.ofNat 15878538511, Int.negSucc 7408220258, Int.negSucc 4848183511, Int.ofNat 18235115907, Int.negSucc 28106335772, Int.ofNat 30443396368,
    Int.negSucc 24084602855, Int.ofNat 10139616846, Int.ofNat 7727433505, Int.negSucc 23565968142, Int.ofNat 30777105188, Int.negSucc 24829619142, Int.ofNat 6410278474, Int.ofNat 14268527406,
    Int.negSucc 25685176393, Int.ofNat 23846777236, Int.negSucc 4026324897, Int.negSucc 21559698046, Int.ofNat 19073247639, Int.ofNat 5764094273, Int.negSucc 10990005998, Int.negSucc 1580269318,
    Int.ofNat 2867893440, Int.ofNat 1862871632, Int.ofNat 83281158, Int.negSucc 1248779982, Int.negSucc 629992053, Int.ofNat 360076501, Int.ofNat 434358289, Int.ofNat 64355818
],
  [
    Int.ofNat 4099016227217, Int.ofNat 2251492898842, Int.negSucc 1779135380657, Int.ofNat 239375203746, Int.ofNat 271181853764, Int.ofNat 298290036803, Int.negSucc 250177471713, Int.negSucc 274289811032,
    Int.ofNat 245683703398, Int.ofNat 49885288531, Int.ofNat 10445255842, Int.negSucc 203067263680, Int.ofNat 150261206720, Int.ofNat 72192353865, Int.negSucc 224208484958, Int.ofNat 210057632335,
    Int.negSucc 86215142351, Int.negSucc 40110405462, Int.ofNat 99189120890, Int.negSucc 87779241940, Int.ofNat 41638602000, Int.ofNat 3850066936, Int.negSucc 30491473298, Int.ofNat 36870614265,
    Int.negSucc 29158232792, Int.ofNat 14384330172, Int.ofNat 2000774025, Int.negSucc 16246252629, Int.ofNat 24934487367, Int.negSucc 26274048552, Int.ofNat 19760109099, Int.negSucc 7597246992,
    Int.negSucc 6420579792, Int.ofNat 18350857135, Int.negSucc 24162559391, Int.ofNat 21479549721, Int.negSucc 10186931979, Int.negSucc 5978525926, Int.ofNat 19705231833, Int.negSucc 22836766586,
    Int.ofNat 13736118337, Int.ofNat 1828143509, Int.negSucc 17721121676, Int.ofNat 19759370652, Int.ofNat 92413898, Int.negSucc 15036130729, Int.ofNat 4801607503, Int.ofNat 6003009646,
    Int.negSucc 1199195902, Int.negSucc 2117731826, Int.negSucc 940098126, Int.ofNat 607830276, Int.ofNat 944112818, Int.ofNat 77889726, Int.negSucc 415678103, Int.negSucc 227549313
],
  [
    Int.ofNat 3253563459679, Int.ofNat 3676751814094, Int.negSucc 22348153915, Int.negSucc 491267764892, Int.negSucc 273722379008, Int.negSucc 30443228700, Int.ofNat 412626057944, Int.negSucc 69012218707,
    Int.negSucc 181790759342, Int.ofNat 4000140360, Int.ofNat 85616922755, Int.ofNat 81866540791, Int.negSucc 220925644906, Int.ofNat 168858297271, Int.negSucc 6391593195, Int.negSucc 125942821360,
    Int.ofNat 156878262202, Int.negSucc 104236550317, Int.ofNat 28258159423, Int.ofNat 23599876165, Int.negSucc 39005643986, Int.ofNat 29894272157, Int.negSucc 14186739350, Int.ofNat 3757286276,
    Int.negSucc 1991282611, Int.ofNat 6165917292, Int.negSucc 11479478940, Int.ofNat 13610891896, Int.negSucc 10379307840, Int.ofNat 2492723704, Int.ofNat 7491683826, Int.negSucc 15669314496,
    Int.ofNat 19231493111, Int.negSucc 16750854685, Int.ofNat 8590625526, Int.ofNat 2872260039, Int.negSucc 13927531361, Int.ofNat 19525163652, Int.negSucc 16358794830, Int.ofNat 4916215651,
    Int.ofNat 8511901794, Int.negSucc 16165864453, Int.ofNat 14788752250, Int.negSucc 1711713018, Int.negSucc 13840764939, Int.ofNat 10732083785, Int.ofNat 4799743451, Int.negSucc 6399671393,
    Int.negSucc 1821886260, Int.ofNat 1661532977, Int.ofNat 1427117454, Int.ofNat 177188028, Int.negSucc 807249475, Int.negSucc 488501639, Int.ofNat 206349207, Int.ofNat 319540321
],
  [
    Int.negSucc 8363703454335, Int.negSucc 7218069648908, Int.ofNat 1545121034461, Int.ofNat 497716727226, Int.ofNat 180770576228, Int.negSucc 299649862093, Int.negSucc 233359759592, Int.ofNat 246938854324,
    Int.ofNat 42304072250, Int.negSucc 29359600922, Int.negSucc 129664691324, Int.ofNat 107250478798, Int.ofNat 55518325300, Int.negSucc 170845709609, Int.ofNat 157876670565, Int.negSucc 58803541865,
    Int.negSucc 41362879703, Int.ofNat 87385385707, Int.negSucc 77083088179, Int.ofNat 39298237325, Int.negSucc 2584433624, Int.negSucc 19266725218, Int.ofNat 26320547039, Int.negSucc 24320349814,
    Int.ofNat 18720189967, Int.negSucc 12019417197, Int.ofNat 4777696517, Int.ofNat 2935952564, Int.negSucc 10330877894, Int.ofNat 15553034570, Int.negSucc 16983417094, Int.ofNat 13642799223,
    Int.negSucc 6436523233, Int.negSucc 2627388171, Int.ofNat 10903919705, Int.negSucc 15605401625, Int.ofNat 14712650038, Int.negSucc 7708439872, Int.negSucc 2857283595, Int.ofNat 12172428022,
    Int.negSucc 14638492365, Int.ofNat 8922390491, Int.ofNat 1201296100, Int.negSucc 11407151816, Int.ofNat 11933954543, Int.ofNat 1219695945, Int.negSucc 9459362781, Int.ofNat 1889470834,
    Int.ofNat 4062581289, Int.negSucc 213222732, Int.negSucc 1417648559, Int.negSucc 783423897, Int.ofNat 327482140, Int.ofNat 655592799, Int.ofNat 105353862, Int.negSucc 281169451
],
  [
    Int.ofNat 8798393536981, Int.ofNat 7125518872114, Int.negSucc 1954376019544, Int.negSucc 449493374280, Int.ofNat 48492001380, Int.ofNat 406227285122, Int.negSucc 69605051428, Int.negSucc 181874009040,
    Int.ofNat 34456998859, Int.ofNat 66788134686, Int.ofNat 49167910471, Int.negSucc 159934426752, Int.ofNat 124462423119, Int.negSucc 265159973, Int.negSucc 100896794042, Int.ofNat 121886336597,
    Int.negSucc 76676708967, Int.ofNat 14147237203, Int.ofNat 26891125150, Int.negSucc 36539619615, Int.ofNat 25075850292, Int.negSucc 7648240965, Int.negSucc 5274677626, Int.ofNat 10111113518,
    Int.negSucc 8073065277, Int.ofNat 1888640065, Int.ofNat 5072616488, Int.negSucc 10440194475, Int.ofNat 12301109705, Int.negSucc 9984932100, Int.ofNat 4369228135, Int.ofNat 2951517132,
    Int.negSucc 9207577516, Int.ofNat 12577077225, Int.negSucc 11864000085, Int.ofNat 6954597866, Int.ofNat 585280608, Int.negSucc 8315000570, Int.ofNat 12612127340, Int.negSucc 10934535621,
    Int.ofNat 3600670012, Int.ofNat 5201425193, Int.negSucc 10381660714, Int.ofNat 9348172204, Int.negSucc 445113785, Int.negSucc 9053252079, Int.ofNat 5934849188, Int.ofNat 3717351070,
    Int.negSucc 3607909276, Int.negSucc 1596049734, Int.ofNat 866833441, Int.ofNat 1031532823, Int.ofNat 217751736, Int.negSucc 516590894, Int.negSucc 365164064, Int.ofNat 120403241
],
  [
    Int.negSucc 5103684347312, Int.negSucc 4025522919326, Int.ofNat 1369703116492, Int.ofNat 332460783262, Int.negSucc 304278097420, Int.negSucc 224766889799, Int.ofNat 223728737631, Int.ofNat 32767942016,
    Int.negSucc 46788752047, Int.negSucc 79687974484, Int.ofNat 78174258280, Int.ofNat 41607497161, Int.negSucc 132308211721, Int.ofNat 121727065612, Int.negSucc 42013463037, Int.negSucc 37885906636,
    Int.ofNat 73868002908, Int.negSucc 64006562223, Int.ofNat 32500651705, Int.negSucc 3401792578, Int.negSucc 12693411820, Int.ofNat 16344808005, Int.negSucc 13665522755, Int.ofNat 9939295162,
    Int.negSucc 7642114038, Int.ofNat 6806083972, Int.negSucc 5867465663, Int.ofNat 3797508021, Int.ofNat 97685138, Int.negSucc 4807341560, Int.ofNat 8907224833, Int.negSucc 10823509259,
    Int.ofNat 9425183269, Int.negSucc 5336694562, Int.negSucc 631317633, Int.ofNat 6440735434, Int.negSucc 10075959261, Int.ofNat 10129465704, Int.negSucc 5671747896, Int.negSucc 1377538681,
    Int.ofNat 7655650489, Int.negSucc 9577187146, Int.ofNat 5880743660, Int.ofNat 981528493, Int.negSucc 7518631630, Int.ofNat 7217730216, Int.ofNat 1475216296, Int.negSucc 5984859625,
    Int.ofNat 581808606, Int.ofNat 2709352866, Int.ofNat 165338601, Int.negSucc 925323926, Int.negSucc 611395735, Int.ofNat 170280651, Int.ofNat 455172361, Int.ofNat 97055428
],
  [
    Int.negSucc 328794248961, Int.negSucc 422718287111, Int.negSucc 308841725914, Int.negSucc 8676848591, Int.ofNat 360475114942, Int.negSucc 82072495825, Int.negSucc 169575749978, Int.ofNat 57482355944,
    Int.ofNat 52545502186, Int.ofNat 22903510164, Int.negSucc 114404488077, Int.ofNat 94319426926, Int.ofNat 1779843256, Int.negSucc 82329006809, Int.ofNat 97032170651, Int.negSucc 58071609223,
    Int.ofNat 5629335501, Int.ofNat 28321673908, Int.negSucc 35288113798, Int.ofNat 24385377055, Int.negSucc 8276112741, Int.negSucc 4286590980, Int.ofNat 10553642735, Int.negSucc 11389172367,
    Int.ofNat 8819827852, Int.negSucc 4554628424, Int.negSucc 317547161, Int.ofNat 4795515253, Int.negSucc 8104594483, Int.ofNat 9188082583, Int.negSucc 7760665199, Int.ofNat 3986119105,
    Int.ofNat 990255512, Int.negSucc 5504699784, Int.ofNat 8356059146, Int.negSucc 8296574284, Int.ofNat 5417104228, Int.negSucc 376980110, Int.negSucc 5125817828, Int.ofNat 8197031256,
    Int.negSucc 7381705881, Int.ofNat 2604916073, Int.ofNat 3408679408, Int.negSucc 6781028061, Int.ofNat 5876284680, Int.ofNat 128641447, Int.negSucc 6047762747, Int.ofNat 3322697555,
    Int.ofNat 2883710691, Int.negSucc 2058415015, Int.negSucc 1336268228, Int.ofNat 427111289, Int.ofNat 747975124, Int.ofNat 215433902, Int.negSucc 333558890, Int.negSucc 270384285
],
  [
    Int.ofNat 4345497848616, Int.ofNat 3805679658059, Int.negSucc 635459899426, Int.negSucc 369039764297, Int.negSucc 123555888185, Int.ofNat 257610029646, Int.ofNat 15398682871, Int.negSucc 74256026201,
    Int.negSucc 45246436221, Int.ofNat 63053639114, Int.ofNat 28752736990, Int.negSucc 102859409767, Int.ofNat 95810184728, Int.negSucc 31046613305, Int.negSucc 33796324107, Int.ofNat 61752185973,
    Int.negSucc 51846677496, Int.ofNat 24613894732, Int.negSucc 465484560, Int.negSucc 11620225294, Int.ofNat 12536620507, Int.negSucc 8033682860, Int.ofNat 3090731237, Int.negSucc 474243544,
    Int.ofNat 490102545, Int.negSucc 2169881359, Int.ofNat 4159097374, Int.negSucc 5067893014, Int.ofNat 4340779030, Int.negSucc 1755982748, Int.negSucc 1755964540, Int.ofNat 5100535192,
    Int.negSucc 7018234779, Int.ofNat 6681936546, Int.negSucc 4300406639, Int.ofNat 367675192, Int.ofNat 3709824461, Int.negSucc 6582864497, Int.ofNat 6920468828, Int.negSucc 4099388344,
    Int.negSucc 583211697, Int.ofNat 4981023393, Int.negSucc 6301929138, Int.ofNat 3784562463, Int.ofNat 764286114, Int.negSucc 5062713208, Int.ofNat 4430520978, Int.ofNat 1554141973,
    Int.negSucc 3831555812, Int.negSucc 152758575, Int.ofNat 1788490431, Int.ofNat 357134477, Int.negSucc 579756875, Int.negSucc 471939398, Int.ofNat 74793688, Int.ofNat 312094656
]
]

private def e1a_LHA_5_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 5683474308824, Int.negSucc 5003425861761, Int.ofNat 1125101584534, Int.ofNat 527242755999, Int.negSucc 178665736578, Int.negSucc 199149570284, Int.ofNat 83437664654, Int.ofNat 51471045185,
    Int.ofNat 2152672587, Int.negSucc 84277644882, Int.ofNat 72346037866, Int.ofNat 4047167974, Int.negSucc 68236186494, Int.ofNat 78500284239, Int.negSucc 44982762523, Int.ofNat 606103406,
    Int.ofNat 27462159636, Int.negSucc 32464377618, Int.ofNat 22569849653, Int.negSucc 8632000450, Int.negSucc 1941204820, Int.ofNat 7224457079, Int.negSucc 8389197293, Int.ofNat 7516445114,
    Int.negSucc 5851609686, Int.ofNat 4082579138, Int.negSucc 1982686405, Int.negSucc 452381939, Int.ofNat 2991144506, Int.negSucc 5238793402, Int.ofNat 6159982238, Int.negSucc 5595046222,
    Int.ofNat 3282249628, Int.ofNat 32813518, Int.negSucc 3197225272, Int.ofNat 5511651098, Int.negSucc 5805095378, Int.ofNat 4087732015, Int.negSucc 741849107, Int.negSucc 3151520111,
    Int.ofNat 5429938419, Int.negSucc 4991250537, Int.ofNat 1819148278, Int.ofNat 2209049493, Int.negSucc 4504624909, Int.ofNat 3744303094, Int.ofNat 481271962, Int.negSucc 4041779933,
    Int.ofNat 1693140609, Int.ofNat 2130606272, Int.negSucc 1065435793, Int.negSucc 1022373864, Int.ofNat 156970290, Int.ofNat 518652706, Int.ofNat 187220176, Int.negSucc 213305866
],
  [
    Int.ofNat 4603236481777, Int.ofNat 3974066326828, Int.negSucc 1145191013474, Int.negSucc 352115348753, Int.ofNat 300604320532, Int.ofNat 42346666215, Int.negSucc 78138495779, Int.negSucc 25193461841,
    Int.ofNat 47578591834, Int.ofNat 19959867634, Int.negSucc 80386826695, Int.ofNat 75455320388, Int.negSucc 22021737923, Int.negSucc 30407502285, Int.ofNat 52051013642, Int.negSucc 42150054300,
    Int.ofNat 17791955274, Int.ofNat 2872534585, Int.negSucc 12438608976, Int.ofNat 12156437256, Int.negSucc 6796035286, Int.ofNat 1185686350, Int.ofNat 2446355922, Int.negSucc 3543041273,
    Int.ofNat 2576224633, Int.negSucc 596011512, Int.negSucc 1817228674, Int.ofNat 3641048991, Int.negSucc 4550278101, Int.ofNat 4048159225, Int.negSucc 2178582207, Int.negSucc 343919700,
    Int.ofNat 3047410990, Int.negSucc 4625839375, Int.ofNat 4808831689, Int.negSucc 3473834422, Int.ofNat 742805723, Int.ofNat 2056697956, Int.negSucc 4326963970, Int.ofNat 4842178271,
    Int.negSucc 2926825809, Int.negSucc 177332947, Int.ofNat 3220280356, Int.negSucc 4266869709, Int.ofNat 2478153745, Int.ofNat 677455094, Int.negSucc 3383573288, Int.ofNat 2670300782,
    Int.ofNat 1310988100, Int.negSucc 2414250284, Int.negSucc 386005887, Int.ofNat 1147652810, Int.ofNat 377463875, Int.negSucc 352197478, Int.negSucc 351780425, Int.ofNat 29526984
],
  [
    Int.negSucc 1583057621170, Int.negSucc 1106477771307, Int.ofNat 653870390778, Int.negSucc 56499895339, Int.negSucc 187500887385, Int.ofNat 73317976778, Int.ofNat 36842485884, Int.negSucc 5362890331,
    Int.negSucc 57826364279, Int.ofNat 55587875867, Int.ofNat 3198321247, Int.negSucc 57371298358, Int.ofNat 65324517006, Int.negSucc 35619155561, Int.negSucc 1953185763, Int.ofNat 25552393970,
    Int.negSucc 28966295744, Int.ofNat 19589881155, Int.negSucc 7502629031, Int.negSucc 1324402555, Int.ofNat 5105794000, Int.negSucc 5395596532, Int.ofNat 4214048388, Int.negSucc 3086066671,
    Int.ofNat 2563521016, Int.negSucc 2445576774, Int.ofNat 2340101015, Int.negSucc 1671750446, Int.ofNat 436139106, Int.ofNat 1367334722, Int.negSucc 3060346832, Int.ofNat 4090645399,
    Int.negSucc 4039737120, Int.ofNat 2616209405, Int.negSucc 526265041, Int.negSucc 1868645054, Int.ofNat 3637278603, Int.negSucc 4036542639, Int.ofNat 3163016906, Int.negSucc 744656006,
    Int.negSucc 1990687455, Int.ofNat 3580670606, Int.negSucc 3528331985, Int.ofNat 1283632693, Int.ofNat 1580541066, Int.negSucc 2971169275, Int.ofNat 2398439674, Int.ofNat 468688472,
    Int.negSucc 2773358084, Int.ofNat 883949558, Int.ofNat 1586889319, Int.negSucc 531809353, Int.negSucc 767688102, Int.ofNat 15370279, Int.ofNat 355958578, Int.ofNat 153933494
],
  [
    Int.negSucc 1826952638152, Int.negSucc 1922477062772, Int.ofNat 183783233937, Int.ofNat 354959418715, Int.negSucc 48363595304, Int.negSucc 101481519954, Int.ofNat 3394197730, Int.ofNat 43864352646,
    Int.ofNat 9966317004, Int.negSucc 63524358620, Int.ofNat 62236788868, Int.negSucc 17390764367, Int.negSucc 27991911187, Int.ofNat 45230229291, Int.negSucc 35227285606, Int.ofNat 13287332688,
    Int.ofNat 5089991083, Int.negSucc 13141332567, Int.ofNat 12305744772, Int.negSucc 7026391497, Int.ofNat 1548583316, Int.ofNat 2212038046, Int.negSucc 3825990048, Int.ofNat 3880504399,
    Int.negSucc 2992413021, Int.ofNat 1577229891, Int.negSucc 1816645, Int.negSucc 1627750883, Int.ofNat 2859308737, Int.negSucc 3521019439, Int.ofNat 3215706111, Int.negSucc 1992101547,
    Int.ofNat 162294350, Int.ofNat 1810422990, Int.negSucc 3112815441, Int.ofNat 3498642206, Int.negSucc 2655423115, Int.ofNat 883578420, Int.ofNat 1167471357, Int.negSucc 2955785061,
    Int.ofNat 3328447185, Int.negSucc 2162191101, Int.ofNat 8402108, Int.ofNat 2273707519, Int.negSucc 2860539156, Int.ofNat 1593445687, Int.ofNat 480756138, Int.negSucc 2399595495,
    Int.ofNat 1696722778, Int.ofNat 1184617788, Int.negSucc 1550093481, Int.negSucc 499792215, Int.ofNat 717955445, Int.ofNat 350675474, Int.negSucc 198048700, Int.negSucc 252616813
],
  [
    Int.ofNat 3963357591964, Int.ofNat 3522560918407, Int.negSucc 873528445795, Int.negSucc 319335874601, Int.ofNat 186391437744, Int.ofNat 56611720243, Int.negSucc 35425121533, Int.negSucc 47244720996,
    Int.ofNat 49777873006, Int.ofNat 2983610854, Int.negSucc 48719760056, Int.ofNat 55273849608, Int.negSucc 29189457577, Int.negSucc 3518166638, Int.ofNat 23486517573, Int.negSucc 25443431732,
    Int.ofNat 16486536847, Int.negSucc 5524871107, Int.negSucc 2038758176, Int.ofNat 4717299114, Int.negSucc 4201724543, Int.ofNat 2361399641, Int.negSucc 811042383, Int.ofNat 62160588,
    Int.negSucc 237165740, Int.ofNat 880653066, Int.negSucc 1613390775, Int.ofNat 2048543142, Int.negSucc 1782794234, Int.ofNat 996490347, Int.ofNat 415227847, Int.negSucc 1771524102,
    Int.ofNat 2726656325, Int.negSucc 2936567860, Int.ofNat 2069817168, Int.negSucc 692037611, Int.negSucc 1035500569, Int.ofNat 2409672798, Int.negSucc 2844799311, Int.ofNat 2326803213,
    Int.negSucc 664293303, Int.negSucc 1269376601, Int.ofNat 2489868468, Int.negSucc 2429990705, Int.ofNat 823327201, Int.ofNat 1079084438, Int.negSucc 2064661751, Int.ofNat 1591822972,
    Int.ofNat 583222556, Int.negSucc 1930669575, Int.ofNat 309999282, Int.ofNat 1151992720, Int.negSucc 192228960, Int.negSucc 543511531, Int.negSucc 50784883, Int.ofNat 232212621
],
  [
    Int.negSucc 4030790838209, Int.negSucc 3226242270844, Int.ofNat 1038514966117, Int.ofNat 93465885709, Int.negSucc 142970072350, Int.negSucc 9240175694, Int.ofNat 39842839730, Int.ofNat 5039690877,
    Int.negSucc 50887701955, Int.ofNat 50708582509, Int.negSucc 12835428163, Int.negSucc 24980165799, Int.ofNat 38798559380, Int.negSucc 29759763755, Int.ofNat 9954423696, Int.ofNat 6221767367,
    Int.negSucc 12812559219, Int.ofNat 11748803841, Int.negSucc 6846809652, Int.ofNat 1877537995, Int.ofNat 1299253219, Int.negSucc 2762702886, Int.ofNat 2953600794, Int.negSucc 2572532896,
    Int.ofNat 2122639334, Int.negSucc 1473387804, Int.ofNat 872321712, Int.ofNat 43038508, Int.negSucc 997079168, Int.ofNat 1864629766, Int.negSucc 2496521517, Int.ofNat 2318072921,
    Int.negSucc 1677704994, Int.ofNat 368358745, Int.ofNat 1065828035, Int.negSucc 2009734420, Int.ofNat 2536457643, Int.negSucc 1987173804, Int.ofNat 791293745, Int.ofNat 601384510,
    Int.negSucc 2026085992, Int.ofNat 2331613492, Int.negSucc 1501872755, Int.ofNat 57846019, Int.ofNat 1550225971, Int.negSucc 1976093769, Int.ofNat 1017082748, Int.ofNat 471459857,
    Int.negSucc 1672463759, Int.ofNat 959079980, Int.ofNat 972604394, Int.negSucc 926505275, Int.negSucc 473817081, Int.ofNat 424019426, Int.ofNat 284108160, Int.negSucc 108051429
],
  [
    Int.ofNat 1720916918805, Int.ofNat 1083307004948, Int.negSucc 569446594358, Int.ofNat 115044793092, Int.ofNat 33639649095, Int.negSucc 13660921130, Int.negSucc 23028360881, Int.ofNat 33824148739,
    Int.negSucc 1718146828, Int.negSucc 39373715289, Int.ofNat 46673020426, Int.negSucc 23244977580, Int.negSucc 4431044091, Int.ofNat 21024622307, Int.negSucc 22382763510, Int.ofNat 13509271292,
    Int.negSucc 3624023073, Int.negSucc 2914642440, Int.ofNat 5130274989, Int.negSucc 4059192265, Int.ofNat 2019351289, Int.negSucc 70360738, Int.negSucc 1000851943, Int.ofNat 1260020070,
    Int.negSucc 893127348, Int.ofNat 130595656, Int.ofNat 654308748, Int.negSucc 1441183115, Int.ofNat 1743221741, Int.negSucc 1712117597, Int.ofNat 1074474940, Int.negSucc 44685224,
    Int.negSucc 949330664, Int.ofNat 1899858060, Int.negSucc 2047345762, Int.ofNat 1653035564, Int.negSucc 766699741, Int.negSucc 606329976, Int.ofNat 1489336476, Int.negSucc 2001438628,
    Int.ofNat 1776537860, Int.negSucc 467277431, Int.negSucc 768063500, Int.ofNat 1644464262, Int.negSucc 1766559854, Int.ofNat 505685167, Int.ofNat 826829320, Int.negSucc 1334714423,
    Int.ofNat 1003530366, Int.ofNat 490393436, Int.negSucc 1313453567, Int.ofNat 44677587, Int.ofNat 810615501, Int.negSucc 21502231, Int.negSucc 372352384, Int.negSucc 71397654
],
  [
    Int.ofNat 1644519582953, Int.ofNat 1599099295114, Int.negSucc 277194699028, Int.negSucc 190539476164, Int.ofNat 54939069827, Int.ofNat 37610960260, Int.negSucc 6685897062, Int.negSucc 36323123746,
    Int.ofNat 43160255846, Int.negSucc 11966339933, Int.negSucc 23637339134, Int.ofNat 34747296232, Int.negSucc 24858201285, Int.ofNat 7576279187, Int.ofNat 6934934541, Int.negSucc 12460172608,
    Int.ofNat 10777512888, Int.negSucc 6167145983, Int.ofNat 1620768095, Int.ofNat 1058912942, Int.negSucc 2011892409, Int.ofNat 1909102966, Int.negSucc 1466447064, Int.ofNat 1094513577,
    Int.negSucc 977692122, Int.ofNat 964661768, Int.negSucc 951165419, Int.ofNat 758398351, Int.negSucc 263389683, Int.negSucc 363285836, Int.ofNat 1146119654, Int.negSucc 1623067537,
    Int.ofNat 1740580808, Int.negSucc 1367004655, Int.ofNat 436553766, Int.ofNat 465869115, Int.negSucc 1375172265, Int.ofNat 1785049625, Int.negSucc 1445470927, Int.ofNat 821536740,
    Int.ofNat 360748143, Int.negSucc 1387072250, Int.ofNat 1525611457, Int.negSucc 1198240719, Int.ofNat 91923272, Int.ofNat 1181526114, Int.negSucc 1246734145, Int.ofNat 638553152,
    Int.ofNat 260221073, Int.negSucc 1214798180, Int.ofNat 599480090, Int.ofNat 805677343, Int.negSucc 544777472, Int.negSucc 413507700, Int.ofNat 231293338, Int.ofNat 215987460
]
]

private def e1a_LHA_5_r2_e0_M : List (List Int) := e1a_LHA_5_r2_e0_p0 ++ e1a_LHA_5_r2_e0_p1 ++ e1a_LHA_5_r2_e0_p2 ++ e1a_LHA_5_r2_e0_p3 ++ e1a_LHA_5_r2_e0_p4 ++ e1a_LHA_5_r2_e0_p5 ++ e1a_LHA_5_r2_e0_p6
private def e1a_LHA_5_r2_e0 : List (List Int) × Nat := (e1a_LHA_5_r2_e0_M, 320315580646803277)
private def e1a_LHA_5_r2 : List (List (List Int) × Nat) := [e1a_LHA_5_r2_e0]

private def e1a_LHA_5_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 12777574520570872, Int.negSucc 3114143122030910, Int.ofNat 3838582990800393, Int.negSucc 4853344131887184, Int.ofNat 5753101445305572, Int.negSucc 5903922488399684, Int.ofNat 4629597397159343, Int.negSucc 1617437400042336,
    Int.negSucc 2630181323040562, Int.ofNat 6699849172541453, Int.negSucc 8786140010901561, Int.ofNat 7731897098036008, Int.negSucc 3977700416152073, Int.negSucc 503254892328431, Int.ofNat 3263989058660002, Int.negSucc 3131087428269924,
    Int.ofNat 2058592031071425, Int.negSucc 3028953338083743, Int.ofNat 4616001642363854, Int.negSucc 3328033937715593, Int.ofNat 445659566037995, Int.ofNat 2726652914346893, Int.negSucc 7145477762851524, Int.ofNat 4755421443448698,
    Int.ofNat 9895973722361034, Int.negSucc 14983659769010520, Int.negSucc 7329057319556939, Int.ofNat 26178406768114952, Int.negSucc 7418993475499881, Int.negSucc 22034090854131999, Int.ofNat 18123719783405985, Int.ofNat 7763988717548346,
    Int.negSucc 16185249717675437, Int.ofNat 2922794262699667, Int.ofNat 8159401759160902, Int.negSucc 6477315160318165, Int.ofNat 66140215638089, Int.ofNat 3112586269649484, Int.negSucc 2519892777115389, Int.ofNat 722702631550690,
    Int.ofNat 462432144341658, Int.negSucc 689237694847168, Int.ofNat 422603971425618, Int.negSucc 133099015044903, Int.negSucc 15454459873416, Int.ofNat 52264569042678, Int.negSucc 41595073071052, Int.ofNat 23133828259191,
    Int.negSucc 10426431266069, Int.ofNat 4020137716614, Int.negSucc 1358546758529, Int.ofNat 409550712397, Int.negSucc 111606983823, Int.ofNat 27267181303, Int.negSucc 5594941261, Int.ofNat 908241823
],
  [
    Int.ofNat 26503228248647578, Int.ofNat 6109051365216440, Int.negSucc 7553715635172355, Int.ofNat 9589626166649594, Int.negSucc 11421787142712074, Int.ofNat 11791754360001242, Int.negSucc 9337397786955777, Int.ofNat 3399059869094731,
    Int.ofNat 5060225069266983, Int.negSucc 13219453633901088, Int.ofNat 17393397986929934, Int.negSucc 15117490071389397, Int.ofNat 7140805005103180, Int.ofNat 2548159916013141, Int.negSucc 8732511460962187, Int.ofNat 8517738954541138,
    Int.negSucc 5339755532052142, Int.ofNat 5250149644118448, Int.negSucc 6222146482423543, Int.ofNat 2290077648987717, Int.ofNat 3446296777030114, Int.negSucc 8408542925536951, Int.ofNat 15083294576257515, Int.negSucc 8317763358939981,
    Int.negSucc 22490818811308838, Int.ofNat 34300244512331906, Int.ofNat 9191523131415056, Int.negSucc 48743439753103928, Int.ofNat 16412204827541953, Int.ofNat 38192747317003567, Int.negSucc 31028370197813989, Int.negSucc 16486997703185566,
    Int.ofNat 30051509257007659, Int.negSucc 3370543516070612, Int.negSucc 17280822322712119, Int.ofNat 12751218426203656, Int.ofNat 330166453560654, Int.negSucc 6484443057071955, Int.ofNat 5087468605856216, Int.negSucc 1414379477666853,
    Int.negSucc 947544048200190, Int.ofNat 1377108688341804, Int.negSucc 834316628151915, Int.ofNat 257612793919455, Int.ofNat 34648600823656, Int.negSucc 105198567878490, Int.ofNat 82769556846757, Int.negSucc 45767128065112,
    Int.ofNat 20541948118962, Int.negSucc 7892691270540, Int.ofNat 2658673671312, Int.negSucc 799607973659, Int.ofNat 218262229190, Int.negSucc 54218450284, Int.ofNat 11733356145, Int.negSucc 1819006241
],
  [
    Int.negSucc 28483068583086380, Int.negSucc 5758809034075521, Int.ofNat 7188243244758843, Int.negSucc 9238618301694530, Int.ofNat 11162406188710788, Int.negSucc 11732036865271725, Int.ofNat 9559821704619643, Int.negSucc 3882307127664440,
    Int.negSucc 4477170550457053, Int.ofNat 12750461045386129, Int.negSucc 17079634037028688, Int.ofNat 14585731545348682, Int.negSucc 5596286503851529, Int.negSucc 5899434654104985, Int.ofNat 13931113503158736, Int.negSucc 14180792842066925,
    Int.ofNat 8746842737755426, Int.negSucc 3759458575675246, Int.negSucc 744251240871405, Int.ofNat 8120930040848968, Int.negSucc 13910954051509608, Int.ofNat 15596626460215526, Int.negSucc 17096895923509573, Int.ofNat 5740795265212595,
    Int.ofNat 28465828428006654, Int.negSucc 44539591489293848, Int.ofNat 4675338714865874, Int.ofNat 39047897367719297, Int.negSucc 20221139369066049, Int.negSucc 22901164252279196, Int.ofNat 17538476034472216, Int.ofNat 18552651408364022,
    Int.negSucc 23586711537416442, Int.negSucc 3112474041067841, Int.ofNat 19497510449796210, Int.negSucc 11921535991435570, Int.negSucc 1662103367359437, Int.ofNat 7140455738959116, Int.negSucc 5144141484167230, Int.ofNat 1282478421582384,
    Int.ofNat 1027207694482153, Int.negSucc 1375303572905283, Int.ofNat 802275813523434, Int.negSucc 232445058005624, Int.negSucc 45403434861682, Int.ofNat 106967801510454, Int.negSucc 81433500452327, Int.ofNat 44262976224237,
    Int.negSucc 19623024235188, Int.ofNat 7461322671051, Int.negSucc 2489462965617, Int.ofNat 743274409258, Int.negSucc 203675355334, Int.ofNat 52920994297, Int.negSucc 13005883043, Int.ofNat 1802224845
],
  [
    Int.ofNat 29528836229073092, Int.ofNat 5200467657573281, Int.negSucc 6596569478365501, Int.ofNat 8655708438808892, Int.negSucc 10711040690982613, Int.ofNat 11594901792307936, Int.negSucc 9890465868949339, Int.ofNat 4665217705748258,
    Int.ofNat 3524186015901727, Int.negSucc 12094833955470419, Int.ofNat 17050397711851259, Int.negSucc 14943734002067678, Int.ofNat 5355985709134757, Int.ofNat 8054430062141415, Int.negSucc 18667799035228610, Int.ofNat 20440485156046995,
    Int.negSucc 13509420653568800, Int.ofNat 3659288157443188, Int.ofNat 6789889360693999, Int.negSucc 18109457362838490, Int.ofNat 24306942876932567, Int.negSucc 22891192743450407, Int.ofNat 19364467623420673, Int.negSucc 4101142317044931,
    Int.negSucc 32662239214342480, Int.ofNat 53968535572271979, Int.negSucc 20630598952407216, Int.negSucc 26204344735967889, Int.ofNat 23994837998309493, Int.ofNat 4101047687855225, Int.negSucc 1226951358758852, Int.negSucc 19790144783550403,
    Int.ofNat 14353417622998441, Int.ofNat 11171312465630940, Int.negSucc 21323046891114223, Int.ofNat 9992207179272645, Int.ofNat 3666170425823677, Int.negSucc 7867580501752252, Int.ofNat 4998550532554752, Int.negSucc 964865856247944,
    Int.negSucc 1183537669834652, Int.ofNat 1374277010598021, Int.negSucc 749281987111915, Int.ofNat 192012003779578, Int.ofNat 61911756623982, Int.negSucc 109173242745189, Int.ofNat 78982406645348, Int.negSucc 41756285991439,
    Int.ofNat 18140051178885, Int.negSucc 6779338190469, Int.ofNat 2226208926988, Int.negSucc 656449078614, Int.ofNat 180580490000, Int.negSucc 49773950569, Int.ofNat 14098117622, Int.negSucc 1719745333
],
  [
    Int.negSucc 27995164240503491, Int.negSucc 4473471620005635, Int.ofNat 5808088792973130, Int.negSucc 7849370559477809, Int.ofNat 10044345369749214, Int.negSucc 11325194015240364, Int.ofNat 10266272338014303, Int.negSucc 5724450022267630,
    Int.negSucc 2146828011565483, Int.ofNat 11164826633606832, Int.negSucc 17393062607599001, Int.ofNat 16840329655892078, Int.negSucc 8059308724329462, Int.negSucc 6204027408533510, Int.ofNat 19362037897774297, Int.negSucc 24048615984362061,
    Int.ofNat 18212292112957131, Int.negSucc 6517658787777392, Int.negSucc 7307017826405499, Int.ofNat 21221679972842346, Int.negSucc 28271461096376544, Int.ofNat 25920620467087204, Int.negSucc 20653545616840849, Int.ofNat 5441148024285904,
    Int.ofNat 30207177351136499, Int.negSucc 55674674092833037, Int.ofNat 31723736784342379, Int.ofNat 13700095122262554, Int.negSucc 25265666888494522, Int.ofNat 11437493231146669, Int.negSucc 11761158800176059, Int.ofNat 18330409656478925,
    Int.negSucc 4316255740093475, Int.negSucc 17884615349042544, Int.ofNat 21021054922917563, Int.negSucc 6664444491361313, Int.negSucc 5951759726972012, Int.ofNat 8247135082826087, Int.negSucc 4434057403516208, Int.ofNat 404976083336820,
    Int.ofNat 1410953310459206, Int.negSucc 1362892476663991, Int.ofNat 672185933851700, Int.negSucc 137725326313163, Int.negSucc 82311076880792, Int.ofNat 110836372775128, Int.negSucc 75150413650785, Int.ofNat 38272899383841,
    Int.negSucc 16169476810033, Int.ofNat 5900062614367, Int.negSucc 1895008761137, Int.ofNat 548659682237, Int.negSucc 150892554903, Int.ofNat 44045393973, Int.negSucc 14051134482, Int.ofNat 1520536254
],
  [
    Int.ofNat 23744269840650906, Int.ofNat 3634316947901222, Int.negSucc 4869340287916890, Int.ofNat 6841619115597592, Int.negSucc 9141251339780330, Int.ofNat 10849641932756640, Int.negSucc 10585053808843583, Int.ofNat 7003582148549830,
    Int.ofNat 240790695650831, Int.negSucc 9603057192304904, Int.ofNat 17531888401714661, Int.negSucc 19727682429170493, Int.ofNat 13615165923177111, Int.negSucc 432245377249261, Int.negSucc 14270350465481896, Int.ofNat 22774136540670716,
    Int.negSucc 21105043351693269, Int.ofNat 12022920933721292, Int.ofNat 832815884635260, Int.negSucc 14698976083399078, Int.ofNat 22737707871809382, Int.negSucc 22332890379313734, Int.ofNat 19925932882782124, Int.negSucc 10076124692347647,
    Int.negSucc 19414081931484560, Int.ofNat 46323788731900892, Int.negSucc 33636721384551163, Int.negSucc 4233162324560025, Int.ofNat 22596057869601581, Int.negSucc 19003676004576986, Int.ofNat 17327454356156805, Int.negSucc 13521715015938478,
    Int.negSucc 4444648029964382, Int.ofNat 20994427345503527, Int.negSucc 17688949224374547, Int.ofNat 2192037240192975, Int.ofNat 7952844995249703, Int.negSucc 7920777979636903, Int.ofNat 3359138639599570, Int.ofNat 357396596739607,
    Int.negSucc 1654865624348329, Int.ofNat 1313072360906380, Int.negSucc 564792723707714, Int.ofNat 71572563093620, Int.ofNat 104078443459978, Int.negSucc 110756778755826, Int.ofNat 69677419603781, Int.negSucc 33890784662529,
    Int.ofNat 13824143247808, Int.negSucc 4893004987747, Int.ofNat 1527446360700, Int.negSucc 431456393443, Int.ofNat 117581653672, Int.negSucc 35671625640, Int.ofNat 12324097644, Int.negSucc 1195098571
],
  [
    Int.negSucc 18268429934115711, Int.negSucc 2754346256666982, Int.ofNat 3845820254589640, Int.negSucc 5676420290739313, Int.ofNat 7997160699504208, Int.negSucc 10088674002385272, Int.ofNat 10695567738696558, Int.negSucc 8352212186522232,
    Int.ofNat 2211423218896168, Int.ofNat 6987813768133606, Int.negSucc 16434165995183353, Int.ofNat 21933603000273731, Int.negSucc 19979879886001936, Int.ofNat 9993564501892122, Int.ofNat 4418784475060557, Int.negSucc 16374407776348600,
    Int.ofNat 20703064634157374, Int.negSucc 17876749024091836, Int.ofNat 10064547546762323, Int.ofNat 894796301859391, Int.negSucc 9428838110190974, Int.ofNat 12903920683997105, Int.negSucc 16761413998917341, Int.ofNat 16239343173162451,
    Int.ofNat 2889330058843909, Int.negSucc 27843326052438861, Int.ofNat 26389610248202917, Int.negSucc 1103292179787576, Int.negSucc 16245450007573955, Int.ofNat 17650453305668539, Int.negSucc 14940224743791092, Int.ofNat 6363045846189390,
    Int.ofNat 10283769448529706, Int.negSucc 19706454993610403, Int.ofNat 11731640283863790, Int.ofNat 2556443221787431, Int.negSucc 9069895270218717, Int.ofNat 6736430296394589, Int.negSucc 1881757864743897, Int.negSucc 1170478073830893,
    Int.ofNat 1820115111452176, Int.negSucc 1190088068422102, Int.ofNat 423446400092981, Int.ofNat 2031031848652, Int.negSucc 123766386472668, Int.ofNat 107619210499739, Int.negSucc 62398434830978, Int.ofNat 28768114354493,
    Int.negSucc 11252354588732, Int.ofNat 3838592430822, Int.negSucc 1157381137279, Int.ofNat 316590470059, Int.negSucc 84124078637, Int.ofNat 25557258333, Int.negSucc 9090307002, Int.ofNat 776549050
],
  [
    Int.ofNat 13712800393169639, Int.ofNat 1913068834990465, Int.negSucc 2819652990696022, Int.ofNat 4425754060590873, Int.negSucc 6642248224211971, Int.ofNat 8984231515186973, Int.negSucc 10415502746032592, Int.ofNat 9488531307465542,
    Int.negSucc 4973565630127940, Int.negSucc 3216144587990965, Int.ofNat 13269841967412371, Int.negSucc 21581023820537644, Int.ofNat 24205568956830573, Int.negSucc 18916411114311553, Int.ofNat 6945812996260176, Int.ofNat 6650080690138242,
    Int.negSucc 16502188065020549, Int.ofNat 21048169032703401, Int.negSucc 20329200315322836, Int.ofNat 14240917790330144, Int.negSucc 6308016737467835, Int.negSucc 984325512533316, Int.ofNat 11569333971727580, Int.negSucc 21026395037111472,
    Int.ofNat 13818875054416019, Int.ofNat 6238110328341852, Int.negSucc 13769303788598366, Int.ofNat 2816952258463467, Int.ofNat 7978286706185303, Int.negSucc 9996227800857821, Int.ofNat 7312480674849376, Int.ofNat 998382334745636,
    Int.negSucc 12444898747795612, Int.ofNat 14824921874426596, Int.negSucc 4663355184046888, Int.negSucc 6413649974911104, Int.ofNat 8897341596477547, Int.negSucc 4826553701787815, Int.ofNat 287923639324034, Int.ofNat 1821949487668198,
    Int.negSucc 1811982803844285, Int.ofNat 974071035563367, Int.negSucc 254892625714711, Int.negSucc 74533166672562, Int.ofNat 137080620050523, Int.negSucc 100251735745049, Int.ofNat 53363224990386, Int.negSucc 23168455741143,
    Int.ofNat 8633613874244, Int.negSucc 2820259565188, Int.ofNat 815903396241, Int.negSucc 214339063175, Int.ofNat 54102907383, Int.negSucc 15287463270, Int.ofNat 5113603159, Int.negSucc 344318547
]
]

private def e1a_LHA_5_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 11530390304616024, Int.negSucc 1185618384296730, Int.ofNat 1879684483649526, Int.negSucc 3187863501029016, Int.ofNat 5156432394336164, Int.negSucc 7539722661422214, Int.ofNat 9593402539985331, Int.negSucc 10050094743879125,
    Int.ofNat 7513420186549211, Int.negSucc 1226165185304204, Int.negSucc 8068830973520698, Int.ofNat 17747373218966022, Int.negSucc 24075814307170213, Int.ofNat 23802884040411769, Int.negSucc 15995592632284802, Int.ofNat 3405244899125541,
    Int.ofNat 9370108600887389, Int.negSucc 19546533828719313, Int.ofNat 25295953705803351, Int.negSucc 24494148810804107, Int.ofNat 18444003087590218, Int.negSucc 9275408385591848, Int.negSucc 5473444891336655, Int.ofNat 22009741335356272,
    Int.negSucc 25100141067068750, Int.ofNat 11563180855745740, Int.ofNat 1060815660879868, Int.negSucc 2353709589880319, Int.negSucc 183693183844420, Int.ofNat 476262731814919, Int.ofNat 1355897567234042, Int.negSucc 6358755309330957,
    Int.ofNat 11234472348185106, Int.negSucc 8234201246009617, Int.negSucc 1612146207780590, Int.ofNat 8430974516504479, Int.negSucc 7417228322662467, Int.ofNat 2576126950850309, Int.ofNat 1066947264114036, Int.negSucc 2131168322164800,
    Int.ofNat 1586621698390376, Int.negSucc 678869253711312, Int.ofNat 80103017644441, Int.ofNat 133888456502532, Int.negSucc 139852858679243, Int.ofNat 88099845294674, Int.negSucc 42969099637793, Int.ofNat 17468068111757,
    Int.negSucc 6162666941234, Int.ofNat 1914503791143, Int.negSucc 527806927027, Int.ofNat 131845834326, Int.negSucc 30147779233, Int.ofNat 6566937992, Int.negSucc 1415292702, Int.negSucc 20230203
],
  [
    Int.ofNat 11690856735892395, Int.ofNat 627105191651551, Int.negSucc 1104526400228231, Int.ofNat 2072645935772593, Int.negSucc 3668451569856232, Int.ofNat 5852026692237410, Int.negSucc 8194682869899772, Int.ofNat 9739912609222917,
    Int.negSucc 9171996354279993, Int.ofNat 5350803589139009, Int.ofNat 1893244925750095, Int.negSucc 11091072725622590, Int.ofNat 19300107741261844, Int.negSucc 23092073124512802, Int.ofNat 20103796644124963, Int.negSucc 10916208968474728,
    Int.negSucc 1295599946279105, Int.ofNat 13559732165195034, Int.negSucc 23096151369841805, Int.ofNat 26480607210964418, Int.negSucc 23200473966372002, Int.ofNat 14873396806738348, Int.negSucc 104699936031224, Int.negSucc 18517711010995197,
    Int.ofNat 27958077874492199, Int.negSucc 20942973273309854, Int.ofNat 7525151366607512, Int.ofNat 1232296532076350, Int.negSucc 5188409468314527, Int.ofNat 6877746206313033, Int.negSucc 7484464247001086, Int.ofNat 8484390628349803,
    Int.negSucc 7822298349590145, Int.ofNat 2030163219331614, Int.ofNat 5634970240408949, Int.negSucc 8300950350806922, Int.ofNat 5036907157864116, Int.negSucc 484073303259172, Int.negSucc 1900844055183585, Int.ofNat 2031251872824418,
    Int.negSucc 1179567183468879, Int.ofNat 354107449927867, Int.ofNat 70528621331441, Int.negSucc 168387184121424, Int.ofNat 129783030144508, Int.negSucc 71739767879524, Int.ofNat 32021517274592, Int.negSucc 12121836508175,
    Int.ofNat 4022778823731, Int.negSucc 1179073974518, Int.ofNat 307283367421, Int.negSucc 72145738168, Int.ofNat 13568846537, Int.negSucc 558602459, Int.negSucc 1203461053, Int.ofNat 253823031
],
  [
    Int.negSucc 12890131486810541, Int.negSucc 258450380252747, Int.ofNat 542557430149634, Int.negSucc 1175365474030848, Int.ofNat 2330329112754294, Int.negSucc 4107986847803074, Int.ofNat 6358707393941636, Int.negSucc 8492209495404477,
    Int.ofNat 9472306549800282, Int.negSucc 8102159003379901, Int.ofNat 3623434231984044, Int.ofNat 3549962283165668, Int.negSucc 11582996273242812, Int.ofNat 17628321585042967, Int.negSucc 18843998414908657, Int.ofNat 14255956060039429,
    Int.negSucc 5441295974475188, Int.negSucc 5288424439369331, Int.ofNat 15270333246483737, Int.negSucc 20843499058356745, Int.ofNat 20424471653785986, Int.negSucc 15074459349322113, Int.ofNat 3986456784158350, Int.ofNat 11861958288174717,
    Int.negSucc 23061435002664512, Int.ofNat 21232565340559372, Int.negSucc 10404812134642706, Int.negSucc 428375370569617, Int.ofNat 7341139398132911, Int.negSucc 9997393270690370, Int.ofNat 9483370222712504, Int.negSucc 7531976078037323,
    Int.ofNat 3745560557453685, Int.ofNat 2279003185367453, Int.negSucc 6917249855354753, Int.ofNat 6456159626816923, Int.negSucc 2432032490230317, Int.negSucc 1024230369400300, Int.ofNat 2112485574153402, Int.negSucc 1596372471143733,
    Int.ofNat 693825318471964, Int.negSucc 66704305066895, Int.negSucc 169327261448844, Int.ofNat 171962042982234, Int.negSucc 107982649937023, Int.ofNat 53054586762991, Int.negSucc 21624094994772, Int.ofNat 7574303852058,
    Int.negSucc 2347103368673, Int.ofNat 642167260149, Int.negSucc 156825109981, Int.ofNat 34119848269, Int.negSucc 3928073248, Int.negSucc 2465482807, Int.ofNat 2408468558, Int.negSucc 345293589
],
  [
    Int.ofNat 13491805608957194, Int.ofNat 62081745858170, Int.negSucc 198481103614569, Int.ofNat 548094618476195, Int.negSucc 1272201780094814, Int.ofNat 2533576158914005, Int.negSucc 4377057302349366, Int.ofNat 6545740436929029,
    Int.negSucc 8376399178919889, Int.ofNat 8878041116912080, Int.negSucc 7081560441683644, Int.ofNat 2661624574721001, Int.ofNat 3630579720649783, Int.negSucc 9955267760971447, Int.ofNat 13813775954819021, Int.negSucc 13493031924096853,
    Int.ofNat 9240963514025122, Int.negSucc 2312210661562953, Int.negSucc 5502518475263389, Int.ofNat 11219732440694045, Int.negSucc 12954489277521865, Int.ofNat 11281903852913715, Int.negSucc 5652154121338809, Int.negSucc 4500199145246648,
    Int.ofNat 13850370415480767, Int.negSucc 15198660275144580, Int.ofNat 8610883354458854, Int.ofNat 217779105843202, Int.negSucc 6715876204464980, Int.ofNat 9090438482637542, Int.negSucc 7889062579330483, Int.ofNat 4733706242452120,
    Int.negSucc 335595482800611, Int.negSucc 4178396281960395, Int.ofNat 5960368350738067, Int.negSucc 3815752275357751, Int.ofNat 270310855105754, Int.ofNat 1747323273229142, Int.negSucc 1803777194977048, Int.ofNat 1001857349653824,
    Int.negSucc 253898230761869, Int.negSucc 128298269795870, Int.ofNat 203951049876091, Int.negSucc 147646499951230, Int.ofNat 79135310193868, Int.negSucc 34790535020414, Int.ofNat 12876191532063, Int.negSucc 4137006133393,
    Int.ofNat 1186021503067, Int.negSucc 297697348191, Int.ofNat 67400015982, Int.negSucc 13373084175, Int.negSucc 321579924, Int.ofNat 3061973437, Int.negSucc 2402471137, Int.ofNat 320887589
],
  [
    Int.negSucc 12497374202229450, Int.ofNat 9840722249512, Int.ofNat 34090191436336, Int.negSucc 183876837570800, Int.ofNat 558050041811291, Int.negSucc 1314122667496297, Int.ofNat 2589475388178278, Int.negSucc 4362018094743902,
    Int.ofNat 6319061053243024, Int.negSucc 7808094692223423, Int.ofNat 7960680521564581, Int.negSucc 6110970097003170, Int.ofNat 2220801433987618, Int.ofNat 2901975137031812, Int.negSucc 7565412358626340, Int.ofNat 10040487701124260,
    Int.negSucc 9769046069950213, Int.ofNat 7027190592959454, Int.negSucc 2507966856422613, Int.negSucc 1943045172049415, Int.ofNat 4693078122244346, Int.negSucc 5965591906165033, Int.ofNat 5346293871846298, Int.negSucc 1258173445767989,
    Int.negSucc 4496816888726894, Int.ofNat 7066142353345573, Int.negSucc 4597974662354865, Int.negSucc 396525211723498, Int.ofNat 4529970156164018, Int.negSucc 5865299366068450, Int.ofNat 4500096827378988, Int.negSucc 1641294581104188,
    Int.negSucc 1683498651956589, Int.ofNat 4068070369497868, Int.negSucc 3844744386525088, Int.ofNat 1346980029748996, Int.ofNat 1040702188455750, Int.negSucc 1752820715318370, Int.ofNat 1213611528543767, Int.negSucc 442214737280565,
    Int.negSucc 47856409482611, Int.ofNat 210724314592606, Int.negSucc 182726514850056, Int.ofNat 106671686432286, Int.negSucc 49847330995776, Int.ofNat 19592818022564, Int.negSucc 6500546752767, Int.ofNat 1891114240952,
    Int.negSucc 495002567308, Int.ofNat 109734991357, Int.negSucc 23025487904, Int.ofNat 4154281730, Int.ofNat 1347859859, Int.negSucc 2256907234, Int.ofNat 1683698824, Int.negSucc 236297562
],
  [
    Int.ofNat 9956300039781735, Int.negSucc 15376970262043, Int.ofNat 14437888136209, Int.ofNat 23706779216709, Int.negSucc 167067348741484, Int.ofNat 527897571130627, Int.negSucc 1250380070666728, Int.ofNat 2427664161455285,
    Int.negSucc 3994257164770233, Int.ofNat 5631896285383209, Int.negSucc 6741901484504051, Int.ofNat 6656968493316158, Int.negSucc 4951708858620948, Int.ofNat 1678895482624317, Int.ofNat 2339883572646735, Int.negSucc 5801177392445377,
    Int.ofNat 7877960835762959, Int.negSucc 8241721451644064, Int.ofNat 6719851939319273, Int.negSucc 4045777274407380, Int.ofNat 1350958559712196, Int.ofNat 1371439068667937, Int.negSucc 3851165810352430, Int.ofNat 4233604405435114,
    Int.negSucc 2015173247766630, Int.negSucc 384511266275814, Int.ofNat 757001656525725, Int.ofNat 630342228659348, Int.negSucc 2100393268150265, Int.ofNat 2324640965180218, Int.negSucc 1197538843372111, Int.negSucc 597606649017747,
    Int.ofNat 2279069320932160, Int.negSucc 2845886193240230, Int.ofNat 1670930588359678, Int.ofNat 315025043111808, Int.negSucc 1459798771121140, Int.ofNat 1305276076701797, Int.negSucc 603922288584606, Int.ofNat 52358172247003,
    Int.ofNat 183588322009988, Int.negSucc 199524418206665, Int.ofNat 129536706190421, Int.negSucc 63461634658298, Int.ofNat 25975322827417, Int.negSucc 9018043190550, Int.ofNat 2603353634713, Int.negSucc 673772761667,
    Int.ofNat 157709091395, Int.negSucc 27192894993, Int.ofNat 5762123128, Int.negSucc 987071040, Int.negSucc 955515658, Int.ofNat 1032425328, Int.negSucc 811877463, Int.ofNat 140694372
],
  [
    Int.negSucc 6695933994506344, Int.ofNat 2297933513888, Int.negSucc 11202379565936, Int.ofNat 15697465687035, Int.ofNat 12038927040081, Int.negSucc 130346669769719, Int.ofNat 441668242822536, Int.negSucc 1056998311236885,
    Int.ofNat 2031426232838133, Int.negSucc 3284826759062693, Int.ofNat 4508450853785513, Int.negSucc 5224959009235951, Int.ofNat 4965036134990461, Int.negSucc 3413388640339881, Int.ofNat 739355895335391, Int.ofNat 2304704630722645,
    Int.negSucc 4995790343642356, Int.ofNat 6822060268013209, Int.negSucc 7189527279345441, Int.ofNat 6058650848700614, Int.negSucc 4063227218053277, Int.ofNat 1315942974427884, Int.ofNat 2077333898034958, Int.negSucc 4596007724148413,
    Int.ofNat 4762593057364124, Int.negSucc 3186514852527821, Int.ofNat 1559907323780317, Int.negSucc 706842718532152, Int.ofNat 315615867186557, Int.ofNat 177940961289511, Int.negSucc 889596729758412, Int.ofNat 1580343474143536,
    Int.negSucc 1902485426003247, Int.ofNat 1416416945514907, Int.negSucc 142989198802873, Int.negSucc 1018026851107650, Int.ofNat 1241430960984639, Int.negSucc 725060493460115, Int.ofNat 157844634592064, Int.ofNat 130137229598974,
    Int.negSucc 187206723279565, Int.ofNat 137869949280558, Int.negSucc 71736137223866, Int.ofNat 29462609949440, Int.negSucc 10453917809002, Int.ofNat 3087313595111, Int.negSucc 713093660924, Int.ofNat 165227248928,
    Int.negSucc 32562929103, Int.ofNat 756463146, Int.negSucc 1317023569, Int.ofNat 229612484, Int.ofNat 356710454, Int.negSucc 64603026, Int.ofNat 150696228, Int.negSucc 67516763
],
  [
    Int.ofNat 3700858459749157, Int.ofNat 4800289622193, Int.negSucc 336640225422, Int.negSucc 8556128175289, Int.ofNat 16156560696424, Int.negSucc 4705282942877, Int.negSucc 76635832703342, Int.ofNat 304766079981329,
    Int.negSucc 755617774109361, Int.ofNat 1465432915781412, Int.negSucc 2337181207778086, Int.ofNat 3120227785690394, Int.negSucc 3490575645125553, Int.ofNat 3087223050110932, Int.negSucc 1743401960322233, Int.negSucc 239179343210474,
    Int.ofNat 2392653710836238, Int.negSucc 4307620150648605, Int.ofNat 5373061160606263, Int.negSucc 5193105331809874, Int.ofNat 4038787753932398, Int.negSucc 2084567512484620, Int.negSucc 692135310358066, Int.ofNat 3391479964705314,
    Int.negSucc 4562809462858858, Int.ofNat 3856565202735985, Int.negSucc 2199315902147478, Int.ofNat 601401755363351, Int.ofNat 545845711064041, Int.negSucc 1258029039918020, Int.ofNat 1582065190966895, Int.negSucc 1547166661370915,
    Int.ofNat 1149849305427261, Int.negSucc 357195814145075, Int.negSucc 555365738957369, Int.ofNat 995907451875490, Int.negSucc 754896699320288, Int.ofNat 255277274653888, Int.ofNat 65290633137616, Int.negSucc 151396869569396,
    Int.ofNat 124108016304150, Int.negSucc 69833936756606, Int.ofNat 28497937435875, Int.negSucc 9324488981850, Int.ofNat 2799765522803, Int.negSucc 605010256891, Int.ofNat 68078478978, Int.negSucc 26919379627,
    Int.ofNat 1827976262, Int.ofNat 3618379958, Int.ofNat 983390811, Int.ofNat 73622459, Int.ofNat 23091157, Int.negSucc 437659211, Int.ofNat 163095437, Int.ofNat 24111290
]
]

private def e1a_LHA_5_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 1590982085947041, Int.negSucc 2400849713862, Int.ofNat 3539735945647, Int.negSucc 1476597188020, Int.negSucc 4378152235700, Int.ofNat 16031896208073, Int.negSucc 19564734797936, Int.negSucc 19091517541481,
    Int.ofNat 146925877194449, Int.negSucc 422483547761835, Int.ofNat 854396874394765, Int.negSucc 1356252754940874, Int.ofNat 1782920290957972, Int.negSucc 1897701465177148, Int.ofNat 1459715779961187, Int.negSucc 508358697272755,
    Int.negSucc 723401392489347, Int.ofNat 2024016962572701, Int.negSucc 2988372051948996, Int.ofNat 3183705211117687, Int.negSucc 2671560221676490, Int.ofNat 1649632771786642, Int.negSucc 50030655236564, Int.negSucc 1805285940113557,
    Int.ofNat 2976260810149649, Int.negSucc 2859050074972773, Int.ofNat 1760320152753194, Int.negSucc 405123435941693, Int.negSucc 675883720212201, Int.ofNat 1262032011934094, Int.negSucc 1336449596191123, Int.ofNat 1024403223875386,
    Int.negSucc 477497861275916, Int.negSucc 163232225550249, Int.ofNat 624533900794372, Int.negSucc 636574679269290, Int.ofNat 304563632113193, Int.ofNat 3332694206586, Int.negSucc 110101799510876, Int.ofNat 94582816284286,
    Int.negSucc 54620715470316, Int.ofNat 22478942981652, Int.negSucc 5731960168191, Int.ofNat 1135979210036, Int.negSucc 330393220334, Int.negSucc 29324742173, Int.ofNat 30599305103, Int.ofNat 15578659922,
    Int.ofNat 3231027666, Int.negSucc 2807913982, Int.negSucc 1252145823, Int.negSucc 324047539, Int.negSucc 160404237, Int.ofNat 515651842, Int.negSucc 199780753, Int.negSucc 2417369
],
  [
    Int.ofNat 460623215943266, Int.negSucc 2391677978599, Int.negSucc 495469738903, Int.ofNat 2186776061322, Int.negSucc 3937530037289, Int.ofNat 26127288531, Int.ofNat 11721235483178, Int.negSucc 24367027210764,
    Int.ofNat 25819298318388, Int.ofNat 19735106673863, Int.negSucc 146239952234101, Int.ofNat 343370744406087, Int.negSucc 585209641343682, Int.ofNat 785198068939202, Int.negSucc 768158894595059, Int.ofNat 475696378625574,
    Int.ofNat 226058362995, Int.negSucc 602943657829382, Int.ofNat 1167597341878973, Int.negSucc 1384369269320588, Int.ofNat 1216914759205053, Int.negSucc 850015368849147, Int.ofNat 248491543110830, Int.ofNat 613423029528145,
    Int.negSucc 1344956680725450, Int.ofNat 1479855547846709, Int.negSucc 988989518324715, Int.ofNat 219772499424131, Int.ofNat 450456395776880, Int.negSucc 793153742680927, Int.ofNat 763933483461251, Int.negSucc 475433281662117,
    Int.ofNat 82682156276232, Int.ofNat 266649305235959, Int.negSucc 401978482266029, Int.ofNat 264992816359297, Int.negSucc 36142403377737, Int.negSucc 76470794867716, Int.ofNat 66792923007124, Int.negSucc 31612679730889,
    Int.ofNat 11198579311676, Int.negSucc 1314919120956, Int.negSucc 1247921292153, Int.ofNat 293886886773, Int.ofNat 76905771906, Int.ofNat 57090667400, Int.negSucc 2982412640, Int.negSucc 17010778493,
    Int.negSucc 6520029169, Int.ofNat 1114253266, Int.ofNat 1329763918, Int.ofNat 619521906, Int.ofNat 195383322, Int.negSucc 387837364, Int.ofNat 97184627, Int.negSucc 9674317
],
  [
    Int.negSucc 39832937217996, Int.ofNat 3965908697076, Int.negSucc 1801687113250, Int.ofNat 1277894505408, Int.ofNat 1896350523868, Int.negSucc 5258090462977, Int.ofNat 4573688367967, Int.ofNat 1161998524517,
    Int.negSucc 18665457615410, Int.ofNat 39633322306406, Int.negSucc 40990620154482, Int.ofNat 19056376336742, Int.ofNat 41497907892824, Int.negSucc 150084432828683, Int.ofNat 226754219587225, Int.negSucc 207427003454305,
    Int.ofNat 128609877821209, Int.ofNat 18048975612124, Int.negSucc 230366394526951, Int.ofNat 349896168471503, Int.negSucc 304977071976368, Int.ofNat 233775858730732, Int.negSucc 164142927016968, Int.negSucc 34248776107547,
    Int.ofNat 323677416033710, Int.negSucc 478610833080611, Int.ofNat 375145760175186, Int.negSucc 96736471268555, Int.negSucc 184152479769699, Int.ofNat 325566286877563, Int.negSucc 286178456741440, Int.ofNat 128394168139370,
    Int.ofNat 54574656503224, Int.negSucc 174286673704316, Int.ofNat 158692079478914, Int.negSucc 38651207417768, Int.negSucc 53063544440197, Int.ofNat 50824153260130, Int.negSucc 13575111480363, Int.negSucc 2562670438203,
    Int.ofNat 3160202521361, Int.negSucc 2386152079943, Int.ofNat 911906886721, Int.ofNat 279886255882, Int.negSucc 156762847577, Int.negSucc 51290966471, Int.negSucc 11138404779, Int.ofNat 9267658427,
    Int.ofNat 8812257272, Int.ofNat 974280644, Int.negSucc 1049353572, Int.negSucc 756190867, Int.negSucc 250439464, Int.ofNat 189650589, Int.ofNat 17405513, Int.ofNat 22751702
],
  [
    Int.negSucc 30650331633357, Int.negSucc 2390945961837, Int.ofNat 718701644455, Int.negSucc 2335651357420, Int.ofNat 2136119903572, Int.ofNat 645513914969, Int.negSucc 4061363684959, Int.ofNat 9681903897329,
    Int.negSucc 8951192447945, Int.negSucc 4174072949557, Int.ofNat 20356809979183, Int.negSucc 43864724004607, Int.ofNat 67143247278596, Int.negSucc 51122663087810, Int.ofNat 9534029643414, Int.ofNat 15233745792933,
    Int.negSucc 46686688395986, Int.ofNat 78677327688417, Int.negSucc 51134402972505, Int.ofNat 10121396838604, Int.negSucc 30618963438178, Int.ofNat 40305462509405, Int.ofNat 31148259416967, Int.negSucc 95168803585851,
    Int.ofNat 61705885216192, Int.ofNat 21810881071047, Int.negSucc 63288024758378, Int.ofNat 35131606554709, Int.ofNat 24760111696776, Int.negSucc 58940744476013, Int.ofNat 41948113982743, Int.ofNat 6036493625499,
    Int.negSucc 51224374616060, Int.ofNat 60263390577321, Int.negSucc 16930430870591, Int.negSucc 36873955552089, Int.ofNat 41244419082500, Int.negSucc 7171309164177, Int.negSucc 12401761071302, Int.ofNat 7871491860146,
    Int.negSucc 1595891597358, Int.ofNat 253090378465, Int.ofNat 389674948248, Int.negSucc 500743155309, Int.ofNat 15095614374, Int.ofNat 81387156355, Int.ofNat 16722661714, Int.negSucc 1049951103,
    Int.negSucc 7812716253, Int.negSucc 3156375001, Int.ofNat 410845627, Int.ofNat 785677055, Int.ofNat 314419406, Int.negSucc 33998379, Int.negSucc 77467310, Int.negSucc 36053591
],
  [
    Int.ofNat 6490471388082, Int.ofNat 1127694819320, Int.ofNat 1427557910278, Int.ofNat 304257203733, Int.negSucc 2286064626264, Int.ofNat 2708924838915, Int.negSucc 2823625802989, Int.negSucc 2361178997624,
    Int.ofNat 10235027786877, Int.negSucc 12655297939816, Int.ofNat 14148518055667, Int.negSucc 6917862915130, Int.negSucc 20494996370847, Int.ofNat 39657032305608, Int.negSucc 36543103200151, Int.ofNat 36492604857314,
    Int.negSucc 22645010661969, Int.negSucc 22843581706416, Int.ofNat 46273088849764, Int.negSucc 33948085533026, Int.ofNat 45436469366613, Int.negSucc 69775465271817, Int.ofNat 36474013216932, Int.ofNat 41201295488322,
    Int.negSucc 85327316644700, Int.ofNat 68258485814056, Int.negSucc 23496479967479, Int.negSucc 10710502689983, Int.ofNat 22461033988299, Int.negSucc 22669068400500, Int.ofNat 21852057937361, Int.negSucc 19936055438337,
    Int.ofNat 14189642859824, Int.ofNat 1123793643304, Int.negSucc 23669202889888, Int.ofNat 29116825973352, Int.negSucc 6653627901735, Int.negSucc 14358046035184, Int.ofNat 11601357518279, Int.negSucc 641971343567,
    Int.negSucc 2189539530230, Int.ofNat 854434220255, Int.negSucc 473360931889, Int.ofNat 165416101715, Int.ofNat 168750413926, Int.negSucc 63417557556, Int.negSucc 30768898504, Int.negSucc 4161223898,
    Int.ofNat 4418216690, Int.ofNat 4201694928, Int.ofNat 672108255, Int.negSucc 582697287, Int.negSucc 405409046, Int.negSucc 83321519, Int.ofNat 80109285, Int.ofNat 49025957
],
  [
    Int.ofNat 6451887815178, Int.negSucc 2121471914209, Int.negSucc 1698069099538, Int.ofNat 1620560666954, Int.negSucc 129017105716, Int.negSucc 999935347971, Int.ofNat 4357195909837, Int.negSucc 5183480491309,
    Int.ofNat 759032120774, Int.ofNat 3117742696565, Int.negSucc 11568420934085, Int.ofNat 23031020769500, Int.negSucc 17739488131267, Int.ofNat 3695932547371, Int.ofNat 926179583384, Int.negSucc 13045131996618,
    Int.ofNat 28658087950729, Int.negSucc 16316267689013, Int.negSucc 1710206707023, Int.negSucc 7932442324905, Int.ofNat 11909334689244, Int.ofNat 15676442157238, Int.negSucc 34816667637312, Int.ofNat 15957433649183,
    Int.ofNat 15138192643259, Int.negSucc 26575537980230, Int.ofNat 15803178453987, Int.ofNat 1924110408611, Int.negSucc 13550420920868, Int.ofNat 15969990898427, Int.negSucc 10987550594587, Int.ofNat 2199079340042,
    Int.ofNat 5850637198358, Int.negSucc 12438920962413, Int.ofNat 14448863244921, Int.negSucc 4119900312401, Int.negSucc 11092576037163, Int.ofNat 12207412899352, Int.negSucc 1016622415488, Int.negSucc 4765819080319,
    Int.ofNat 2243666851522, Int.negSucc 2803742028, Int.negSucc 61563059193, Int.ofNat 139540976224, Int.negSucc 180058778202, Int.negSucc 12266940358, Int.ofNat 38868898308, Int.ofNat 10434685647,
    Int.negSucc 974101212, Int.negSucc 3766204637, Int.negSucc 1616269160, Int.ofNat 161556806, Int.ofNat 399412834, Int.ofNat 160222317, Int.negSucc 38489850, Int.negSucc 53310405
],
  [
    Int.ofNat 204133475441, Int.ofNat 3989724598334, Int.ofNat 58662756779, Int.negSucc 1354989210230, Int.ofNat 1297394704982, Int.negSucc 1976490539428, Int.negSucc 489028648077, Int.ofNat 4334845871782,
    Int.negSucc 4964220556859, Int.ofNat 6691831938350, Int.negSucc 5107438044558, Int.negSucc 7147939416505, Int.ofNat 15041093748187, Int.negSucc 13045353269084, Int.ofNat 15758693983467, Int.negSucc 12706876242345,
    Int.negSucc 6260550961357, Int.ofNat 14475839082088, Int.negSucc 7180827296209, Int.ofNat 14348591703383, Int.negSucc 29823560645652, Int.ofNat 20699018474683, Int.ofNat 7566546518133, Int.negSucc 24309343910197,
    Int.ofNat 20977448784131, Int.negSucc 9888301446756, Int.ofNat 1745482025479, Int.ofNat 1388012960877, Int.negSucc 1974647267622, Int.ofNat 2545577956099, Int.negSucc 4356225726547, Int.ofNat 6101891198995,
    Int.negSucc 5710671277777, Int.ofNat 3738442086081, Int.ofNat 455028702187, Int.negSucc 7355883051067, Int.ofNat 9414243801075, Int.negSucc 1794035272616, Int.negSucc 5466431669857, Int.ofNat 3963823359243,
    Int.ofNat 244043988624, Int.negSucc 954670312997, Int.ofNat 216888151746, Int.negSucc 124172056754, Int.ofNat 56134368865, Int.ofNat 74490550633, Int.negSucc 22195849287, Int.negSucc 17398787271,
    Int.negSucc 2643870228, Int.ofNat 2342201767, Int.ofNat 2153266853, Int.ofNat 387011658, Int.negSucc 308205811, Int.negSucc 204853736, Int.negSucc 11554570, Int.ofNat 49091347
],
  [
    Int.negSucc 7424850715848, Int.negSucc 4410174562331, Int.ofNat 1441068302312, Int.negSucc 83924749951, Int.negSucc 132761137823, Int.ofNat 2230382195108, Int.negSucc 2753292192520, Int.ofNat 289846248348,
    Int.ofNat 843847109183, Int.negSucc 4537228582403, Int.ofNat 10611589794235, Int.negSucc 7622640514525, Int.ofNat 599907106422, Int.ofNat 594785807810, Int.negSucc 6383810020652, Int.ofNat 14614327511718,
    Int.negSucc 8051379776051, Int.negSucc 1715501945644, Int.negSucc 2277514533854, Int.ofNat 3324751084066, Int.ofNat 10509099915503, Int.negSucc 19391263834669, Int.ofNat 9714463498431, Int.ofNat 6407546559589,
    Int.negSucc 14429417665368, Int.ofNat 12232705689427, Int.negSucc 4987864802070, Int.negSucc 1933060286533, Int.ofNat 5770775928075, Int.negSucc 6506116823946, Int.ofNat 5402230135953, Int.negSucc 2929166902562,
    Int.negSucc 370068396807, Int.ofNat 2932844524218, Int.negSucc 4706583994584, Int.ofNat 5172208535294, Int.negSucc 1363598756377, Int.negSucc 4362826991849, Int.ofNat 4646530896146, Int.negSucc 139629957115,
    Int.negSucc 1976828765697, Int.ofNat 744481548778, Int.ofNat 118845068814, Int.negSucc 23174161477, Int.ofNat 40440485806, Int.negSucc 71583027292, Int.negSucc 11230062918, Int.ofNat 17872353278,
    Int.ofNat 6603597665, Int.negSucc 361700761, Int.negSucc 1929913135, Int.negSucc 910567596, Int.ofNat 58043814, Int.ofNat 210293468, Int.ofNat 62702531, Int.negSucc 33757505
]
]

private def e1a_LHA_5_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 5923456494109, Int.ofNat 2476447767225, Int.negSucc 1297799865370, Int.ofNat 661666288484, Int.negSucc 1380100546089, Int.negSucc 80379372982, Int.ofNat 2267445062215, Int.negSucc 2054472565568,
    Int.ofNat 3068189184327, Int.negSucc 2735176671573, Int.negSucc 3829767654114, Int.ofNat 7622538995866, Int.negSucc 5787383784961, Int.ofNat 7371374935814, Int.negSucc 6316435537122, Int.negSucc 3394158885749,
    Int.ofNat 7091574425502, Int.negSucc 2160542642033, Int.ofNat 4870121019569, Int.negSucc 12680601032808, Int.ofNat 9244060681292, Int.ofNat 2862274195603, Int.negSucc 9323871174465, Int.ofNat 6840108798046,
    Int.negSucc 1691311229747, Int.negSucc 1092768830672, Int.ofNat 793490104747, Int.ofNat 810909985707, Int.negSucc 1758995252328, Int.ofNat 1400888401622, Int.negSucc 160962404896, Int.negSucc 1510404966417,
    Int.ofNat 2748655886739, Int.negSucc 2643373378804, Int.ofNat 1653070703278, Int.ofNat 151448021455, Int.negSucc 2976801334050, Int.ofNat 3819666940033, Int.negSucc 639395379105, Int.negSucc 2323740849397,
    Int.ofNat 1544783871270, Int.ofNat 234187379596, Int.negSucc 401471112019, Int.ofNat 37073337513, Int.negSucc 37498400091, Int.ofNat 24965528853, Int.ofNat 34503779155, Int.negSucc 7685254862,
    Int.negSucc 9522690925, Int.negSucc 1843955137, Int.ofNat 1189427069, Int.ofNat 1121442033, Int.ofNat 239639439, Int.negSucc 137721750, Int.negSucc 90144065, Int.ofNat 12653962
],
  [
    Int.negSucc 76821810972, Int.ofNat 213032517327, Int.ofNat 153984701395, Int.ofNat 153215642271, Int.ofNat 1318354388026, Int.negSucc 1648148223994, Int.negSucc 44719975957, Int.ofNat 264064044782,
    Int.negSucc 1933916463809, Int.ofNat 5418340370181, Int.negSucc 3450052879892, Int.negSucc 712181373361, Int.ofNat 914465011614, Int.negSucc 3727130644046, Int.ofNat 8282843718741, Int.negSucc 4497686445421,
    Int.negSucc 1311218676233, Int.negSucc 546843770796, Int.ofNat 1142865882866, Int.ofNat 6248324615819, Int.negSucc 11390860080590, Int.ofNat 6925169190753, Int.ofNat 1424471274729, Int.negSucc 6474338568370,
    Int.ofNat 6844963303933, Int.negSucc 4510177080106, Int.ofNat 1683137876654, Int.ofNat 444651262964, Int.negSucc 1718272866794, Int.ofNat 2296270681469, Int.negSucc 2337180228540, Int.ofNat 2018945729990,
    Int.negSucc 1168428502809, Int.negSucc 179751777846, Int.ofNat 1309647055590, Int.negSucc 2081779967931, Int.ofNat 2261422898040, Int.negSucc 576395004600, Int.negSucc 1922785980207, Int.ofNat 1981001759894,
    Int.ofNat 28567007124, Int.negSucc 870048026810, Int.ofNat 251079973193, Int.ofNat 92130501791, Int.negSucc 680152101, Int.ofNat 10990885446, Int.negSucc 31746465793, Int.negSucc 7753884229,
    Int.ofNat 8370939482, Int.ofNat 4145625048, Int.negSucc 27652386, Int.negSucc 1039032117, Int.negSucc 504298922, Int.ofNat 13242843, Int.ofNat 90080232, Int.ofNat 8446163
],
  [
    Int.negSucc 3688456290699, Int.negSucc 2075926732815, Int.ofNat 442244841142, Int.negSucc 1078262768213, Int.ofNat 95264707961, Int.ofNat 1422032274194, Int.negSucc 893103044498, Int.ofNat 1465444223321,
    Int.negSucc 1612869795039, Int.negSucc 2232984577899, Int.ofNat 4247771888127, Int.negSucc 2621069622792, Int.ofNat 3385366936230, Int.negSucc 3019955167674, Int.negSucc 2432148619238, Int.ofNat 4386261852068,
    Int.negSucc 961542942075, Int.ofNat 1577702126157, Int.negSucc 5408615467034, Int.ofNat 3600552419148, Int.ofNat 2620932957409, Int.negSucc 5564859006732, Int.ofNat 3401893627719, Int.ofNat 358947024751,
    Int.negSucc 2596580402724, Int.ofNat 2491012687529, Int.negSucc 924750364740, Int.negSucc 746774744126, Int.ofNat 1683601590774, Int.negSucc 1705418394262, Int.ofNat 1080456489302, Int.negSucc 203789150113,
    Int.negSucc 730824087630, Int.ofNat 1389391620303, Int.negSucc 1370266096252, Int.ofNat 880091328809, Int.ofNat 12759169762, Int.negSucc 1352184601870, Int.ofNat 1731977185353, Int.negSucc 252693320071,
    Int.negSucc 1064095742874, Int.ofNat 638565941129, Int.ofNat 161853162838, Int.negSucc 172725869285, Int.negSucc 8065311877, Int.negSucc 13908030914, Int.ofNat 12549820599, Int.ofNat 17219082160,
    Int.negSucc 2383554276, Int.negSucc 5171418568, Int.negSucc 1371577382, Int.ofNat 550632871, Int.ofNat 627014352, Int.ofNat 159293773, Int.negSucc 49702558, Int.negSucc 21662967
],
  [
    Int.ofNat 3668432320404, Int.ofNat 2731386738986, Int.ofNat 55767781967, Int.ofNat 870579466568, Int.negSucc 1211534000078, Int.negSucc 193510210812, Int.ofNat 87871724258, Int.negSucc 805245613706,
    Int.ofNat 3029887918042, Int.negSucc 1721170330699, Int.negSucc 974233327061, Int.ofNat 815207263327, Int.negSucc 2138594999251, Int.ofNat 4824834825328, Int.negSucc 2575873712069, Int.negSucc 1060506218379,
    Int.ofNat 20897646948, Int.ofNat 707626434191, Int.ofNat 3160390713072, Int.negSucc 6176047480336, Int.ofNat 4084492372136, Int.ofNat 165742828152, Int.negSucc 2707881919515, Int.ofNat 2862610591260,
    Int.negSucc 1833194534819, Int.ofNat 860168658581, Int.negSucc 400668434431, Int.ofNat 234845187014, Int.negSucc 39225735611, Int.negSucc 298463195905, Int.ofNat 665432799960, Int.negSucc 903035343012,
    Int.ofNat 943374801606, Int.negSucc 644948752154, Int.ofNat 19484871050, Int.ofNat 565203792091, Int.negSucc 989067030139, Int.ofNat 1091625958664, Int.negSucc 270758165516, Int.negSucc 915001721382,
    Int.ofNat 900348987293, Int.ofNat 61238031705, Int.negSucc 405418591530, Int.ofNat 79655863167, Int.ofNat 57918773945, Int.ofNat 6489545741, Int.ofNat 2907435146, Int.negSucc 15439599623,
    Int.negSucc 5033760291, Int.ofNat 3959350257, Int.ofNat 2509881722, Int.ofNat 149013486, Int.negSucc 521361437, Int.negSucc 289312849, Int.negSucc 26522812, Int.ofNat 16429334
],
  [
    Int.negSucc 2563042787960, Int.negSucc 3203716179874, Int.negSucc 766541208189, Int.ofNat 284283784291, Int.ofNat 1105414784831, Int.negSucc 392167893419, Int.ofNat 716381515407, Int.negSucc 1097612605408,
    Int.negSucc 1346029196246, Int.ofNat 2549685092006, Int.negSucc 1174354288382, Int.ofNat 1510243972760, Int.negSucc 1471119396897, Int.negSucc 1786950894926, Int.ofNat 2993464820746, Int.negSucc 645489120520,
    Int.ofNat 515871087028, Int.negSucc 2542198307596, Int.ofNat 1519445423138, Int.ofNat 2102450799151, Int.negSucc 3875189016099, Int.ofNat 2546980946478, Int.negSucc 48722632227, Int.negSucc 1730888639102,
    Int.ofNat 2150937186318, Int.negSucc 1550815360688, Int.ofNat 583449680820, Int.ofNat 277683762663, Int.negSucc 817924077105, Int.ofNat 1000095534554, Int.negSucc 870173974340, Int.ofNat 532671458763,
    Int.negSucc 107417426389, Int.negSucc 356842529705, Int.ofNat 704191943785, Int.negSucc 722451408576, Int.ofNat 486629682173, Int.negSucc 20170527667, Int.negSucc 664507225895, Int.ofNat 839858672880,
    Int.negSucc 97351915481, Int.negSucc 519044801870, Int.ofNat 272714606423, Int.ofNat 104675721836, Int.negSucc 75514342787, Int.negSucc 15390789879, Int.negSucc 6904630047, Int.ofNat 6669970346,
    Int.ofNat 9279534886, Int.negSucc 479137776, Int.negSucc 2880231602, Int.negSucc 968051865, Int.ofNat 237999965, Int.ofNat 338089240, Int.ofNat 110828575, Int.ofNat 8396199
],
  [
    Int.ofNat 2998037137642, Int.ofNat 4163041790243, Int.ofNat 539671020185, Int.negSucc 1214119288430, Int.negSucc 311678203740, Int.ofNat 36215928883, Int.negSucc 264511280794, Int.ofNat 1863622496252,
    Int.negSucc 984463012123, Int.negSucc 896424597945, Int.ofNat 609918199044, Int.negSucc 1167558016689, Int.ofNat 2848860055644, Int.negSucc 1474732881142, Int.negSucc 934683921806, Int.ofNat 318496388654,
    Int.ofNat 455582927427, Int.ofNat 1527061370455, Int.negSucc 3249262623409, Int.ofNat 2087065858221, Int.ofNat 308399622251, Int.negSucc 1605137216400, Int.ofNat 1386323654638, Int.negSucc 481208875454,
    Int.negSucc 211223716246, Int.ofNat 327939152957, Int.negSucc 37688356979, Int.negSucc 306749211194, Int.ofNat 453930680388, Int.negSucc 348557926894, Int.ofNat 75075945356, Int.ofNat 224333406968,
    Int.negSucc 437658805867, Int.ofNat 519230281014, Int.negSucc 394967821274, Int.ofNat 74836179783, Int.ofNat 249930100913, Int.negSucc 500008251386, Int.ofNat 561937791896, Int.negSucc 132001450266,
    Int.negSucc 463243854945, Int.ofNat 427337603330, Int.ofNat 58485867218, Int.negSucc 197933593368, Int.ofNat 19488566510, Int.ofNat 33933307837, Int.ofNat 7479869768, Int.ofNat 1005483780,
    Int.negSucc 8011477131, Int.negSucc 3360532952, Int.ofNat 1817507574, Int.ofNat 1572489746, Int.ofNat 232395721, Int.negSucc 258716881, Int.negSucc 177419755, Int.negSucc 51142140
],
  [
    Int.negSucc 4508382159720, Int.negSucc 4800951141883, Int.ofNat 561848259059, Int.ofNat 1145428141097, Int.negSucc 149773552560, Int.ofNat 340753844088, Int.negSucc 841680855274, Int.negSucc 837802071550,
    Int.ofNat 1653923255159, Int.negSucc 514307767138, Int.ofNat 638565851888, Int.negSucc 772565878642, Int.negSucc 1261202673745, Int.ofNat 2092339367764, Int.negSucc 470418207646, Int.ofNat 115786667548,
    Int.negSucc 1311725513255, Int.ofNat 807725209262, Int.ofNat 1363364332099, Int.negSucc 2525816280360, Int.ofNat 1804275303365, Int.negSucc 314277508240, Int.negSucc 794243828115, Int.ofNat 1143346000255,
    Int.negSucc 954837212868, Int.ofNat 598093304900, Int.negSucc 278194604849, Int.ofNat 24382720220, Int.ofNat 186711960799, Int.negSucc 349100381340, Int.ofNat 431881060551, Int.negSucc 406620875858,
    Int.ofNat 279879744199, Int.negSucc 85060875185, Int.negSucc 157383555468, Int.ofNat 356037648116, Int.negSucc 387986761391, Int.ofNat 275522101585, Int.negSucc 21105835550, Int.negSucc 346830966500,
    Int.ofNat 426485769652, Int.negSucc 31406057668, Int.negSucc 266964041076, Int.ofNat 117904669371, Int.ofNat 66093006868, Int.negSucc 32708520147, Int.negSucc 13162440568, Int.negSucc 4389176583,
    Int.ofNat 3597749291, Int.ofNat 5214802596, Int.ofNat 202029796, Int.negSucc 1553730099, Int.negSucc 688003213, Int.ofNat 46039725, Int.ofNat 179302491, Int.ofNat 93733071
],
  [
    Int.ofNat 4957776957360, Int.ofNat 3985886824476, Int.negSucc 1526556454863, Int.negSucc 449537860203, Int.ofNat 15619773372, Int.ofNat 1739893477, Int.ofNat 1255324251522, Int.negSucc 651114010885,
    Int.negSucc 748695208982, Int.ofNat 437474849972, Int.negSucc 600904903619, Int.ofNat 1716256559931, Int.negSucc 863464256054, Int.negSucc 813961067564, Int.ofNat 457128512929, Int.ofNat 249015614649,
    Int.ofNat 771547209597, Int.negSucc 1788478035655, Int.ofNat 1067096730188, Int.ofNat 445860568218, Int.negSucc 1244813630708, Int.ofNat 1006406897263, Int.negSucc 258918056005, Int.negSucc 375007339217,
    Int.ofNat 595699266398, Int.negSucc 450229245608, Int.ofNat 135779822338, Int.ofNat 165496820648, Int.negSucc 344479766003, Int.ofNat 367107004620, Int.negSucc 260158827255, Int.ofNat 81526258419,
    Int.ofNat 100802545610, Int.negSucc 235695943355, Int.ofNat 297393811655, Int.negSucc 240962369453, Int.ofNat 69702587864, Int.ofNat 116121136143, Int.negSucc 266919823382, Int.ofNat 302780115204,
    Int.negSucc 63991877059, Int.negSucc 247252826744, Int.ofNat 209306159581, Int.ofNat 46828968685, Int.negSucc 100045079264, Int.negSucc 617396989, Int.ofNat 19166172464, Int.ofNat 6491847768,
    Int.ofNat 665412658, Int.negSucc 4444212295, Int.negSucc 2242701596, Int.ofNat 834324261, Int.ofNat 971701837, Int.ofNat 231982054, Int.negSucc 106674789, Int.negSucc 115901752
]
]

private def e1a_LHA_5_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 2552862957011, Int.negSucc 1153002974019, Int.ofNat 1456640253532, Int.negSucc 85102883187, Int.ofNat 124734023351, Int.negSucc 705220954403, Int.negSucc 528355206464, Int.ofNat 1169800873389,
    Int.negSucc 216942875173, Int.ofNat 225597924119, Int.negSucc 453369203442, Int.negSucc 855935790089, Int.ofNat 1470983629485, Int.negSucc 326573395567, Int.negSucc 78116271246, Int.negSucc 685214850320,
    Int.ofNat 495870438030, Int.ofNat 809297447309, Int.negSucc 1559346900846, Int.ofNat 1129212408273, Int.negSucc 212121792152, Int.negSucc 434840428364, Int.ofNat 576224201420, Int.negSucc 398183159586,
    Int.ofNat 186339974635, Int.negSucc 88660736501, Int.ofNat 91430544030, Int.negSucc 111893863867, Int.ofNat 84308707304, Int.ofNat 1518009495, Int.negSucc 109289290747, Int.ofNat 191490824808,
    Int.negSucc 213917613084, Int.ofNat 170376800878, Int.negSucc 73679326017, Int.negSucc 63198358502, Int.ofNat 183610340418, Int.negSucc 214820720121, Int.ofNat 160119124481, Int.negSucc 15202955353,
    Int.negSucc 190137478542, Int.ofNat 224100825716, Int.negSucc 4024155762, Int.negSucc 143392058978, Int.ofNat 50340988650, Int.ofNat 41368662436, Int.negSucc 13449374769, Int.negSucc 9417763907,
    Int.negSucc 3275386077, Int.ofNat 1851097487, Int.ofNat 3134312098, Int.ofNat 445066758, Int.negSucc 864461686, Int.negSucc 505683887, Int.negSucc 42053889, Int.ofNat 97333275
],
  [
    Int.negSucc 1776844698572, Int.negSucc 2483265710451, Int.negSucc 499450422920, Int.ofNat 164603746977, Int.ofNat 175438298493, Int.ofNat 901236265141, Int.negSucc 517767723254, Int.negSucc 616938912811,
    Int.ofNat 332480993302, Int.negSucc 278950399926, Int.ofNat 1059930054264, Int.negSucc 535528145780, Int.negSucc 678372800871, Int.ofNat 483263707117, Int.ofNat 119969002764, Int.ofNat 407340597479,
    Int.negSucc 1053157396108, Int.ofNat 606546324280, Int.ofNat 394456860306, Int.negSucc 946337705483, Int.ofNat 794541256791, Int.negSucc 275105900323, Int.negSucc 196584326305, Int.ofNat 417017650542,
    Int.negSucc 407769639678, Int.ofNat 277480045741, Int.negSucc 114820421193, Int.negSucc 33840083949, Int.ofNat 146325052249, Int.negSucc 206707924048, Int.ofNat 205426433791, Int.negSucc 148221273731,
    Int.ofNat 54882573765, Int.ofNat 45461847822, Int.negSucc 126873077179, Int.ofNat 170530952881, Int.negSucc 145779290816, Int.ofNat 52010445986, Int.ofNat 56778099816, Int.negSucc 148992158830,
    Int.ofNat 168693778730, Int.negSucc 29716783956, Int.negSucc 138022116438, Int.ofNat 104701982723, Int.ofNat 34888034516, Int.negSucc 51681777010, Int.negSucc 6226263676, Int.ofNat 10497327384,
    Int.ofNat 4958093113, Int.ofNat 668876893, Int.negSucc 2465053843, Int.negSucc 1530741640, Int.ofNat 303379493, Int.ofNat 610029808, Int.ofNat 226492051, Int.negSucc 26666394
],
  [
    Int.ofNat 5580750689340, Int.ofNat 5245361265624, Int.negSucc 477828365980, Int.negSucc 166352611037, Int.negSucc 675735646818, Int.negSucc 322412814766, Int.ofNat 917254413242, Int.negSucc 83212209238,
    Int.ofNat 22613416409, Int.negSucc 302510815553, Int.negSucc 564075525877, Int.ofNat 1047705155910, Int.negSucc 221086533540, Int.negSucc 176801452792, Int.negSucc 331265485621, Int.ofNat 311312145254,
    Int.ofNat 482749612066, Int.negSucc 968701554318, Int.ofNat 679287492276, Int.negSucc 61589106561, Int.negSucc 354584115039, Int.ofNat 397350534731, Int.negSucc 202845508328, Int.negSucc 9072249301,
    Int.ofNat 108989338653, Int.negSucc 86943652632, Int.negSucc 734294830, Int.ofNat 87129513934, Int.negSucc 127489191703, Int.ofNat 108120001039, Int.negSucc 43567330870, Int.negSucc 35331518324,
    Int.ofNat 98261000314, Int.negSucc 124730849828, Int.ofNat 109704180178, Int.negSucc 57899108434, Int.negSucc 23086861594, Int.ofNat 97987422509, Int.negSucc 123057114382, Int.ofNat 95359479790,
    Int.negSucc 9348268307, Int.negSucc 108745235429, Int.ofNat 120877691433, Int.ofNat 6215183553, Int.negSucc 79577752465, Int.ofNat 20384696346, Int.ofNat 25766858614, Int.negSucc 4808876222,
    Int.negSucc 6334414010, Int.negSucc 2494437849, Int.ofNat 960315600, Int.ofNat 1917019179, Int.ofNat 448644535, Int.negSucc 464667524, Int.negSucc 368745316, Int.negSucc 83776454
],
  [
    Int.negSucc 6976949134096, Int.negSucc 6118376821893, Int.ofNat 945020918316, Int.ofNat 466897609305, Int.ofNat 754768801111, Int.negSucc 487000422641, Int.negSucc 542736863698, Int.ofNat 267685512503,
    Int.negSucc 90980358657, Int.ofNat 678415306989, Int.negSucc 364831063632, Int.negSucc 545474526200, Int.ofNat 449879547713, Int.ofNat 55545600733, Int.ofNat 208093029656, Int.negSucc 647364053862,
    Int.ofNat 383495410933, Int.ofNat 285519832863, Int.negSucc 672084510942, Int.ofNat 577804024480, Int.negSucc 229057603362, Int.negSucc 84700116011, Int.ofNat 227019676277, Int.negSucc 225260068406,
    Int.ofNat 165696681749, Int.negSucc 108248825274, Int.ofNat 66727906653, Int.negSucc 29258700964, Int.negSucc 14880831682, Int.ofNat 62527890519, Int.negSucc 98649276686, Int.ofNat 108259562364,
    Int.negSucc 86602121112, Int.ofNat 40242357934, Int.ofNat 16127487327, Int.negSucc 67231345896, Int.ofNat 98511106095, Int.negSucc 88727240752, Int.ofNat 36193679239, Int.ofNat 29157889870,
    Int.negSucc 86378048308, Int.ofNat 96388422310, Int.negSucc 12452506179, Int.negSucc 79951357499, Int.ofNat 53062743280, Int.ofNat 25020005932, Int.negSucc 26998649168, Int.negSucc 6817980542,
    Int.ofNat 5493459062, Int.ofNat 3689302402, Int.ofNat 727674810, Int.negSucc 1445923361, Int.negSucc 1082734416, Int.ofNat 72256044, Int.ofNat 396427976, Int.ofNat 204277341
],
  [
    Int.ofNat 5656887334237, Int.ofNat 4994397742246, Int.negSucc 967416607093, Int.negSucc 843192728633, Int.negSucc 212282057192, Int.ofNat 796624926019, Int.negSucc 18773874701, Int.negSucc 81640380890,
    Int.negSucc 226252461282, Int.negSucc 362622347178, Int.ofNat 762127918771, Int.negSucc 151683531751, Int.negSucc 218268429601, Int.negSucc 130274963994, Int.ofNat 194462918741, Int.ofNat 298807003729,
    Int.negSucc 626579290462, Int.ofNat 424992213922, Int.ofNat 14982259831, Int.negSucc 311860611586, Int.ofNat 332421232859, Int.negSucc 170070414148, Int.negSucc 15705689919, Int.ofNat 126026713140,
    Int.negSucc 144586041009, Int.ofNat 100336460849, Int.negSucc 30271244985, Int.negSucc 36985328820, Int.ofNat 82682363740, Int.negSucc 96844807521, Int.ofNat 78437654613, Int.negSucc 36431354656,
    Int.negSucc 13199659434, Int.ofNat 54245840515, Int.negSucc 74889644672, Int.ofNat 70636893760, Int.negSucc 41959753504, Int.negSucc 7018393233, Int.ofNat 54259364340, Int.negSucc 72718314046,
    Int.ofNat 57834074099, Int.negSucc 4980187081, Int.negSucc 64534329732, Int.ofNat 66566983559, Int.ofNat 9081748021, Int.negSucc 45311699582, Int.ofNat 7082011169, Int.ofNat 15933172410,
    Int.negSucc 999267675, Int.negSucc 3976532480, Int.negSucc 1928424350, Int.ofNat 382163924, Int.ofNat 1214808074, Int.ofNat 424643602, Int.negSucc 247102026, Int.negSucc 281218628
],
  [
    Int.negSucc 3003957339950, Int.negSucc 2682487056019, Int.ofNat 925313818655, Int.ofNat 795182721585, Int.negSucc 475284452534, Int.negSucc 481855330416, Int.ofNat 231387383270, Int.ofNat 5573200028,
    Int.ofNat 447121988137, Int.negSucc 269651392408, Int.negSucc 428677332764, Int.ofNat 394156863929, Int.ofNat 28575956579, Int.ofNat 87660460869, Int.negSucc 402028531922, Int.ofNat 255722547712,
    Int.ofNat 195312295978, Int.negSucc 465659826059, Int.ofNat 397495259342, Int.negSucc 149429840706, Int.negSucc 65595368068, Int.ofNat 147321503943, Int.negSucc 121111344575, Int.ofNat 60348097710,
    Int.negSucc 19120331446, Int.ofNat 12017215291, Int.negSucc 25856288291, Int.ofNat 39082208384, Int.negSucc 36279117474, Int.ofNat 14468383109, Int.ofNat 18161685550, Int.negSucc 47417784277,
    Int.ofNat 61236170475, Int.negSucc 54848857549, Int.ofNat 30941965222, Int.ofNat 2315790903, Int.negSucc 35512612162, Int.ofNat 57921340172, Int.negSucc 54827428996, Int.ofNat 24560616031,
    Int.ofNat 15680420607, Int.negSucc 51708465800, Int.ofNat 56167065324, Int.negSucc 3864528789, Int.negSucc 47704203773, Int.ofNat 26865117681, Int.ofNat 17534979384, Int.negSucc 14122068954,
    Int.negSucc 5739240821, Int.ofNat 2772728734, Int.ofNat 2581127381, Int.ofNat 664203416, Int.negSucc 820930535, Int.negSucc 760464738, Int.negSucc 41940371, Int.ofNat 263499329
],
  [
    Int.negSucc 20217279399, Int.negSucc 321626971249, Int.negSucc 822049697412, Int.negSucc 147549477093, Int.ofNat 738123948518, Int.negSucc 10583257986, Int.negSucc 142054568378, Int.negSucc 177693011697,
    Int.negSucc 226201542626, Int.ofNat 569564409852, Int.negSucc 111755568026, Int.negSucc 224895869123, Int.negSucc 18236600495, Int.ofNat 121893831833, Int.ofNat 188908126500, Int.negSucc 421449669226,
    Int.ofNat 283430039157, Int.ofNat 35606966334, Int.negSucc 255242451639, Int.ofNat 271600646636, Int.negSucc 150963364908, Int.ofNat 10410015346, Int.ofNat 77991950714, Int.negSucc 104664683831,
    Int.ofNat 91847648391, Int.negSucc 62971084720, Int.ofNat 30649741851, Int.ofNat 1188418033, Int.negSucc 29886717982, Int.ofNat 50749644903, Int.negSucc 58013883890, Int.ofNat 48615486329,
    Int.negSucc 25460289274, Int.negSucc 3765867354, Int.ofNat 29746579946, Int.negSucc 44925511255, Int.ofNat 45272036212, Int.negSucc 29238848518, Int.negSucc 881160737, Int.ofNat 31024911178,
    Int.negSucc 44165204161, Int.ofNat 35615117558, Int.negSucc 2098471842, Int.negSucc 39453360359, Int.ofNat 37158852332, Int.ofNat 8818493609, Int.negSucc 26280175513, Int.ofNat 1345503369,
    Int.ofNat 9902199784, Int.ofNat 573828135, Int.negSucc 2506762060, Int.negSucc 1484535072, Int.ofNat 124405333, Int.ofNat 790478260, Int.ofNat 357194067, Int.negSucc 131609431
],
  [
    Int.ofNat 2975223227770, Int.ofNat 3355193526817, Int.ofNat 315865824173, Int.negSucc 655315359717, Int.negSucc 437761111836, Int.ofNat 261337939191, Int.ofNat 75081810243, Int.ofNat 295232417603,
    Int.negSucc 226656700752, Int.negSucc 331858257532, Int.ofNat 341732729120, Int.ofNat 16147426923, Int.ofNat 13656571037, Int.negSucc 245972487446, Int.ofNat 172804160929, Int.ofNat 135319153328,
    Int.negSucc 327437133108, Int.ofNat 273623595363, Int.negSucc 86437361734, Int.negSucc 72536982478, Int.ofNat 125399680200, Int.negSucc 90806311919, Int.ofNat 27009774474, Int.ofNat 20548605670,
    Int.negSucc 35640436935, Int.ofNat 23637170056, Int.ofNat 1320536866, Int.negSucc 25358930419, Int.ofNat 38422879319, Int.negSucc 36104721370, Int.ofNat 19900917870, Int.ofNat 3544647086,
    Int.negSucc 25079855950, Int.ofNat 37090131572, Int.negSucc 36121836239, Int.ofNat 23315911044, Int.negSucc 2978896990, Int.negSucc 18996213998, Int.ofNat 34842125181, Int.negSucc 34557235396,
    Int.ofNat 16540682587, Int.ofNat 8932614336, Int.negSucc 31822967565, Int.ofNat 33270227994, Int.ofNat 70676445, Int.negSucc 29170032978, Int.ofNat 13401954245, Int.ofNat 12169656410,
    Int.negSucc 7186082668, Int.negSucc 4455076956, Int.ofNat 1181301340, Int.ofNat 1808764333, Int.ofNat 626453906, Int.negSucc 475849800, Int.negSucc 554699674, Int.negSucc 83907135
]
]

private def e1a_LHA_5_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 5351728013592, Int.negSucc 5427295188703, Int.ofNat 610441896218, Int.ofNat 978326136293, Int.negSucc 44044353843, Int.negSucc 221809773778, Int.negSucc 152768025656, Int.negSucc 124251397570,
    Int.ofNat 443522200091, Int.negSucc 94558589249, Int.negSucc 214636650033, Int.ofNat 41791207768, Int.ofNat 80095670221, Int.ofNat 117430076114, Int.negSucc 290423219032, Int.ofNat 198660500909,
    Int.ofNat 34189493051, Int.negSucc 197848113910, Int.ofNat 209725532825, Int.negSucc 118860172871, Int.ofNat 15092396732, Int.ofNat 46612011215, Int.negSucc 61550713976, Int.ofNat 50756666764,
    Int.negSucc 35476451171, Int.ofNat 25452409866, Int.negSucc 19742980436, Int.ofNat 13378021454, Int.negSucc 2551894452, Int.negSucc 11975263726, Int.ofNat 25751522587, Int.negSucc 33105211723,
    Int.ofNat 30385222068, Int.negSucc 18301230124, Int.ofNat 992935608, Int.ofNat 15817355085, Int.negSucc 26988241411, Int.ofNat 29076394963, Int.negSucc 20084424697, Int.ofNat 1200466170,
    Int.ofNat 18341253506, Int.negSucc 27445599020, Int.ofNat 22204998061, Int.negSucc 397999269, Int.negSucc 24842474092, Int.ofNat 20929307924, Int.ofNat 7537914347, Int.negSucc 15354056364,
    Int.negSucc 907097816, Int.ofNat 6011451663, Int.ofNat 1064817181, Int.negSucc 1458063264, Int.negSucc 1110155687, Int.negSucc 38141137, Int.ofNat 519706402, Int.ofNat 295019468
],
  [
    Int.ofNat 6340686562375, Int.ofNat 5651972400043, Int.negSucc 1489536781238, Int.negSucc 663191040128, Int.ofNat 287554716389, Int.ofNat 143308778855, Int.ofNat 213138833338, Int.negSucc 202777067292,
    Int.negSucc 261849188651, Int.ofNat 294300023223, Int.ofNat 11903899659, Int.negSucc 31330600037, Int.negSucc 146174458948, Int.ofNat 118956040878, Int.ofNat 95610264131, Int.negSucc 236996278494,
    Int.ofNat 194843420068, Int.negSucc 49867250595, Int.negSucc 73382932522, Int.ofNat 112968533537, Int.negSucc 82131916728, Int.ofNat 26525836838, Int.ofNat 18244561943, Int.negSucc 39050332642,
    Int.ofNat 38978774991, Int.negSucc 26423265295, Int.ofNat 8739273452, Int.ofNat 8834191986, Int.negSucc 22526658725, Int.ofNat 28979755764, Int.negSucc 26560928039, Int.ofNat 15865032031,
    Int.negSucc 575714817, Int.negSucc 13913393896, Int.ofNat 22960329219, Int.negSucc 23872011416, Int.ofNat 16947083736, Int.negSucc 4348920252, Int.negSucc 10351330007, Int.ofNat 21444349384,
    Int.negSucc 22099244212, Int.ofNat 11086915107, Int.ofNat 5434336306, Int.negSucc 20148257817, Int.ofNat 19892088309, Int.ofNat 1768434709, Int.negSucc 18128282704, Int.ofNat 6486616631,
    Int.ofNat 8334438352, Int.negSucc 3598647993, Int.negSucc 3248483765, Int.ofNat 421033650, Int.ofNat 1224486513, Int.ofNat 523205633, Int.negSucc 268992886, Int.negSucc 403952245
],
  [
    Int.negSucc 4683810887012, Int.negSucc 3427220744832, Int.ofNat 1605867253745, Int.ofNat 60013049104, Int.negSucc 254857107292, Int.negSucc 153603884521, Int.negSucc 67728590640, Int.ofNat 361525164917,
    Int.negSucc 81809421859, Int.negSucc 198012696368, Int.ofNat 70653962196, Int.ofNat 56244510776, Int.ofNat 68276981627, Int.negSucc 201238579888, Int.ofNat 142937053365, Int.ofNat 28524175835,
    Int.negSucc 151501882760, Int.ofNat 158204407429, Int.negSucc 86057707983, Int.ofNat 5897246870, Int.ofNat 38218489647, Int.negSucc 43029366022, Int.ofNat 27164417722, Int.negSucc 9963462940,
    Int.ofNat 1469480233, Int.negSucc 2428402631, Int.ofNat 8307753825, Int.negSucc 13510563672, Int.ofNat 13889883461, Int.negSucc 8082495041, Int.negSucc 2088552357, Int.ofNat 12824548974,
    Int.negSucc 19648494395, Int.ofNat 19905373857, Int.negSucc 13567375453, Int.ofNat 3007116058, Int.ofNat 8059605699, Int.negSucc 16330456350, Int.ofNat 18842364325, Int.negSucc 13718880975,
    Int.ofNat 1749453676, Int.ofNat 11144716679, Int.negSucc 17428280464, Int.ofNat 13883700398, Int.ofNat 532978087, Int.negSucc 15915662175, Int.ofNat 11844513546, Int.ofNat 6062988480,
    Int.negSucc 9102323854, Int.negSucc 1688187171, Int.ofNat 3699283568, Int.ofNat 1154255922, Int.negSucc 854491226, Int.negSucc 835537882, Int.negSucc 98300343, Int.ofNat 352235328
],
  [
    Int.ofNat 622934911464, Int.negSucc 329974796426, Int.negSucc 740835509910, Int.ofNat 351900344301, Int.ofNat 134478714754, Int.ofNat 136262859380, Int.negSucc 186456591099, Int.negSucc 200372065599,
    Int.ofNat 259773644034, Int.ofNat 5426929602, Int.negSucc 57681760284, Int.negSucc 80845376456, Int.ofNat 82330333116, Int.ofNat 68473795236, Int.negSucc 175315216731, Int.ofNat 143604821880,
    Int.negSucc 30371481866, Int.negSucc 66557413473, Int.ofNat 97224961387, Int.negSucc 71936225436, Int.ofNat 27117225088, Int.ofNat 8822990265, Int.negSucc 26302630996, Int.ofNat 29027453702,
    Int.negSucc 24300490550, Int.ofNat 17282569197, Int.negSucc 9725262173, Int.ofNat 1670201154, Int.ofNat 6705616596, Int.negSucc 14117703591, Int.ofNat 18299722102, Int.negSucc 17514278493,
    Int.ofNat 11441573293, Int.negSucc 2011169482, Int.negSucc 7563843055, Int.ofNat 14143080170, Int.negSucc 15745330965, Int.ofNat 12111371262, Int.negSucc 4175823257, Int.negSucc 5670750578,
    Int.ofNat 13468589284, Int.negSucc 14393440033, Int.ofNat 7374783639, Int.ofNat 3487119361, Int.negSucc 12971499663, Int.ofNat 12040420640, Int.ofNat 2299043790, Int.negSucc 11450810085,
    Int.ofNat 2799296851, Int.ofNat 5703471587, Int.negSucc 1566918581, Int.negSucc 2321133158, Int.negSucc 21000402, Int.ofNat 823504420, Int.ofNat 439918096, Int.negSucc 150323864
],
  [
    Int.ofNat 3788196790123, Int.ofNat 3709195114654, Int.negSucc 505994739770, Int.negSucc 404975557916, Int.negSucc 82595762904, Int.ofNat 7696744007, Int.ofNat 295669072607, Int.negSucc 90932123829,
    Int.negSucc 176420779795, Int.ofNat 89743961327, Int.ofNat 40415916575, Int.ofNat 33462980079, Int.negSucc 139085605528, Int.ofNat 103875158109, Int.ofNat 23972402726, Int.negSucc 117566055111,
    Int.ofNat 120509853521, Int.negSucc 61087296044, Int.negSucc 3801996513, Int.ofNat 37905063523, Int.negSucc 38477029491, Int.ofNat 21138856079, Int.negSucc 2240580621, Int.negSucc 9126409955,
    Int.ofNat 11356297083, Int.negSucc 6961670573, Int.negSucc 624161715, Int.ofNat 7950755694, Int.negSucc 12576776921, Int.ofNat 12864251028, Int.negSucc 8577597329, Int.ofNat 1223101676,
    Int.ofNat 6749062749, Int.negSucc 12234856538, Int.ofNat 13420772535, Int.negSucc 10083151821, Int.ofNat 3487358961, Int.ofNat 3953691973, Int.negSucc 10014461658, Int.ofNat 12407567099,
    Int.negSucc 9456074678, Int.ofNat 1646350436, Int.ofNat 6947649446, Int.negSucc 11269966383, Int.ofNat 8820853812, Int.ofNat 964183483, Int.negSucc 10401830935, Int.ofNat 6608363903,
    Int.ofNat 4651872716, Int.negSucc 5288086494, Int.negSucc 1714724197, Int.ofNat 2167382618, Int.ofNat 1012401619, Int.negSucc 447473535, Int.negSucc 611118478, Int.negSucc 119446599
],
  [
    Int.negSucc 6191081376119, Int.negSucc 5151416480989, Int.ofNat 1339293140022, Int.ofNat 299887402848, Int.ofNat 55517254112, Int.negSucc 219787060205, Int.negSucc 160421811220, Int.ofNat 241126972667,
    Int.ofNat 910657452, Int.negSucc 72504795270, Int.negSucc 39174538873, Int.ofNat 59560590851, Int.ofNat 47828317917, Int.negSucc 132178389513, Int.ofNat 109225234245, Int.negSucc 19873233042,
    Int.negSucc 56896632430, Int.ofNat 80620149746, Int.negSucc 59182821479, Int.ofNat 22563456592, Int.ofNat 5379643737, Int.negSucc 17515721400, Int.ofNat 17691171300, Int.negSucc 13261612901,
    Int.ofNat 9303209493, Int.negSucc 7374943791, Int.ofNat 6704806483, Int.negSucc 5432758913, Int.ofNat 2508159310, Int.ofNat 2234003221, Int.negSucc 7380215127, Int.ofNat 11023122299,
    Int.negSucc 11545008195, Int.ofNat 8290789306, Int.negSucc 2535556113, Int.negSucc 3890962230, Int.ofNat 8709408194, Int.negSucc 10377624061, Int.ofNat 8606304602, Int.negSucc 3515267729,
    Int.negSucc 3204187433, Int.ofNat 8618279882, Int.negSucc 9522811717, Int.ofNat 4947637750, Int.ofNat 2445132481, Int.negSucc 8559140124, Int.ofNat 7283918564, Int.ofNat 2218992999,
    Int.negSucc 7271710990, Int.ofNat 1051756714, Int.ofNat 3848529096, Int.negSucc 598930609, Int.negSucc 1603437565, Int.negSucc 185659708, Int.ofNat 542410688, Int.ofNat 349626554
],
  [
    Int.ofNat 5160402395899, Int.ofNat 3978437817955, Int.negSucc 1311974893454, Int.negSucc 206411091399, Int.ofNat 69329954284, Int.ofNat 299073066570, Int.negSucc 91618405631, Int.negSucc 170370286412,
    Int.ofNat 94272257690, Int.ofNat 34753475240, Int.ofNat 10193350697, Int.negSucc 96287294142, Int.ofNat 77222168228, Int.ofNat 19380977961, Int.negSucc 93244206262, Int.ofNat 94250535015,
    Int.negSucc 44533919405, Int.negSucc 9167522229, Int.ofNat 37044717658, Int.negSucc 36383748724, Int.ofNat 20526306673, Int.negSucc 3161243842, Int.negSucc 8278381063, Int.ofNat 12624904067,
    Int.negSucc 11758451688, Int.ofNat 7971722502, Int.negSucc 2928348133, Int.negSucc 2344582187, Int.ofNat 6838941127, Int.negSucc 9617808895, Int.ofNat 9690495108, Int.negSucc 6897027207,
    Int.ofNat 1905520606, Int.ofNat 3639389026, Int.negSucc 7721124529, Int.ofNat 9115599019, Int.negSucc 7314135805, Int.ofNat 3214914527, Int.ofNat 1820713298, Int.negSucc 6295789319,
    Int.ofNat 8221914768, Int.negSucc 6523415552, Int.ofNat 1376225411, Int.ofNat 4549097142, Int.negSucc 7423352226, Int.ofNat 5545289678, Int.ofNat 1062932912, Int.negSucc 6908067842,
    Int.ofNat 3724711726, Int.ofNat 3562204760, Int.negSucc 3133729107, Int.negSucc 1547415131, Int.ofNat 1281360019, Int.ofNat 840630004, Int.negSucc 221472829, Int.negSucc 445852324
],
  [
    Int.negSucc 1679669252783, Int.negSucc 1153097537325, Int.ofNat 612615531743, Int.ofNat 107971283257, Int.negSucc 221029017903, Int.negSucc 138371782739, Int.ofNat 223408492000, Int.negSucc 3279000276,
    Int.negSucc 80833560723, Int.negSucc 12830639571, Int.ofNat 45191271091, Int.ofNat 32102788970, Int.negSucc 99596385659, Int.ofNat 84149983253, Int.negSucc 13582539620, Int.negSucc 47980018006,
    Int.ofNat 65984364811, Int.negSucc 46954345004, Int.ofNat 16060939939, Int.ofNat 6568405652, Int.negSucc 14939813472, Int.ofNat 12726162098, Int.negSucc 6725231062, Int.ofNat 1797998487,
    Int.ofNat 72966332, Int.ofNat 790451711, Int.negSucc 2967514325, Int.ofNat 4921032333, Int.negSucc 5326490629, Int.ofNat 3742366497, Int.negSucc 354906272, Int.negSucc 3630494435,
    Int.ofNat 6764528541, Int.negSucc 7772616255, Int.ofNat 6125351822, Int.negSucc 2534545175, Int.negSucc 1802700022, Int.ofNat 5299061718, Int.negSucc 6887684782, Int.ofNat 6049316688,
    Int.negSucc 2771111243, Int.negSucc 1781217491, Int.ofNat 5653995632, Int.negSucc 6347370690, Int.ofNat 3211400486, Int.ofNat 1741219800, Int.negSucc 5727664328, Int.ofNat 4462797711,
    Int.ofNat 2055486928, Int.negSucc 4696256692, Int.ofNat 63989933, Int.ofNat 2610718486, Int.negSucc 44432133, Int.negSucc 1095270412, Int.negSucc 256193378, Int.ofNat 351847732
]
]

private def e1a_LHA_5_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 1867992602986, Int.negSucc 1634763050121, Int.ofNat 170078530312, Int.ofNat 67196337178, Int.ofNat 236427327787, Int.negSucc 108990261336, Int.negSucc 143870909900, Int.ofNat 105414435912,
    Int.ofNat 23649884562, Int.negSucc 8834140072, Int.negSucc 63611797922, Int.ofNat 57619809086, Int.ofNat 15807942775, Int.negSucc 74511682743, Int.ofNat 74689170778, Int.negSucc 33375106214,
    Int.negSucc 11352181249, Int.ofNat 34212297048, Int.negSucc 32905294402, Int.ofNat 19078512646, Int.negSucc 4304636539, Int.negSucc 5247380465, Int.ofNat 8979291520, Int.negSucc 8974702927,
    Int.ofNat 7432777741, Int.negSucc 5482313064, Int.ofNat 3460588953, Int.negSucc 1092003781, Int.negSucc 1634618009, Int.ofNat 4320564510, Int.negSucc 6328821419, Int.ofNat 6667050032,
    Int.negSucc 5145718841, Int.ofNat 1954965111, Int.ofNat 1840649361, Int.negSucc 4802880769, Int.ofNat 6143292234, Int.negSucc 5273343868, Int.ofNat 2699789900, Int.ofNat 701013290,
    Int.negSucc 3960703916, Int.ofNat 5536671349, Int.negSucc 4511474148, Int.ofNat 1036800550, Int.ofNat 2978898032, Int.negSucc 4945649764, Int.ofNat 3533851826, Int.ofNat 1092470035,
    Int.negSucc 4616473441, Int.ofNat 1923261569, Int.ofNat 2645659997, Int.negSucc 1730639891, Int.negSucc 1261976931, Int.ofNat 693467713, Int.ofNat 652083233, Int.negSucc 85308182
],
  [
    Int.ofNat 3868518636757, Int.ofNat 3291063418787, Int.negSucc 676770132332, Int.negSucc 294219671055, Int.negSucc 65620381213, Int.ofNat 236758413664, Int.negSucc 17817255793, Int.negSucc 87545685675,
    Int.ofNat 9307077960, Int.ofNat 34291979812, Int.ofNat 18674781282, Int.negSucc 74812485646, Int.ofNat 65551917524, Int.negSucc 8714029689, Int.negSucc 40920532328, Int.ofNat 54403380864,
    Int.negSucc 37327231171, Int.ofNat 10355752487, Int.ofNat 8755174099, Int.negSucc 14938910061, Int.ofNat 11820791557, Int.negSucc 5114266769, Int.negSucc 559099762, Int.ofNat 3523628274,
    Int.negSucc 3803924478, Int.ofNat 2176372350, Int.ofNat 248691965, Int.negSucc 2760986795, Int.ofNat 4439390273, Int.negSucc 4865092826, Int.ofNat 3721232698, Int.negSucc 1219948332,
    Int.negSucc 1728128120, Int.ofNat 4306756937, Int.negSucc 5330213603, Int.ofNat 4560386784, Int.negSucc 2343597556, Int.negSucc 694436371, Int.ofNat 3199028328, Int.negSucc 4601059652,
    Int.ofNat 4341735401, Int.negSucc 2125465383, Int.negSucc 991711531, Int.ofNat 3706216591, Int.negSucc 4326162497, Int.ofNat 2136123906, Int.ofNat 1334974649, Int.negSucc 3837897604,
    Int.ofNat 2668377259, Int.ofNat 1663852933, Int.negSucc 2977932318, Int.negSucc 301055345, Int.ofNat 1717967801, Int.ofNat 175683813, Int.negSucc 722613704, Int.negSucc 251329839
],
  [
    Int.negSucc 3727525219251, Int.negSucc 3216915988478, Int.ofNat 828833406496, Int.ofNat 373827991749, Int.negSucc 179178719756, Int.negSucc 170197527189, Int.ofNat 114760767015, Int.ofNat 27042523391,
    Int.negSucc 19192213465, Int.negSucc 43328907334, Int.ofNat 43801636699, Int.ofNat 12348774883, Int.negSucc 60984869563, Int.ofNat 61206523314, Int.negSucc 25590861249, Int.negSucc 11927791169,
    Int.ofNat 30770972848, Int.negSucc 28893863250, Int.ofNat 16315978601, Int.negSucc 3721049904, Int.negSucc 3948080819, Int.ofNat 6295298979, Int.negSucc 5578958461, Int.ofNat 4023013177,
    Int.negSucc 2913191139, Int.ofNat 2538136584, Int.negSucc 2485849313, Int.ofNat 2244409074, Int.negSucc 1307624381, Int.negSucc 285185148, Int.ofNat 2286300471, Int.negSucc 3940588721,
    Int.ofNat 4578065555, Int.negSucc 3860796418, Int.ofNat 1791072455, Int.ofNat 742605802, Int.negSucc 3005928966, Int.ofNat 4164852253, Int.negSucc 3767379335, Int.ofNat 2248240207,
    Int.ofNat 186917184, Int.negSucc 2573277981, Int.ofNat 3726190533, Int.negSucc 3221488391, Int.ofNat 796483187, Int.ofNat 2103451573, Int.negSucc 3311693789, Int.ofNat 2231263191,
    Int.ofNat 886192508, Int.negSucc 3135335655, Int.ofNat 1032583587, Int.ofNat 1964533696, Int.negSucc 965849961, Int.negSucc 990343573, Int.ofNat 360502114, Int.ofNat 490503758
],
  [
    Int.ofNat 1977773899567, Int.ofNat 1665806496364, Int.negSucc 641569830496, Int.negSucc 172928295365, Int.ofNat 274560670156, Int.negSucc 8591910657, Int.negSucc 97767850235, Int.ofNat 16758142875,
    Int.ofNat 30510768783, Int.ofNat 11362287649, Int.negSucc 57718471471, Int.ofNat 52040293011, Int.negSucc 6054474431, Int.negSucc 35823609759, Int.ofNat 46232896853, Int.negSucc 30308715422,
    Int.ofNat 6533733747, Int.ofNat 10118409834, Int.negSucc 15077591929, Int.ofNat 11734701666, Int.negSucc 5323437171, Int.negSucc 186819775, Int.ofNat 3401355085, Int.negSucc 4403090410,
    Int.ofNat 3944360259, Int.negSucc 2701873370, Int.ofNat 1052603886, Int.ofNat 685604898, Int.negSucc 2337909004, Int.ofNat 3467414166, Int.negSucc 3801381342, Int.ofNat 3047820448,
    Int.negSucc 1336286568, Int.negSucc 822478372, Int.ofNat 2768463026, Int.negSucc 3697244357, Int.ofNat 3400071695, Int.negSucc 1939172960, Int.negSucc 112392717, Int.ofNat 1969884329,
    Int.negSucc 3175194640, Int.ofNat 3060730876, Int.negSucc 1634527563, Int.negSucc 539108387, Int.ofNat 2602640743, Int.negSucc 2952501708, Int.ofNat 1356184146, Int.ofNat 950622807,
    Int.negSucc 2674344853, Int.ofNat 1697175413, Int.ofNat 1426459560, Int.negSucc 1957713648, Int.negSucc 494574874, Int.ofNat 1138085909, Int.ofNat 272068552, Int.negSucc 468676200
],
  [
    Int.ofNat 199799700508, Int.ofNat 367573172626, Int.ofNat 224285649295, Int.negSucc 151068162078, Int.negSucc 135012071444, Int.ofNat 123496386368, Int.ofNat 14327341703, Int.negSucc 31022724592,
    Int.negSucc 26461477873, Int.ofNat 35978428743, Int.ofNat 8892808639, Int.negSucc 49687782148, Int.ofNat 50440716530, Int.negSucc 20419090315, Int.negSucc 11569931676, Int.ofNat 27287424652,
    Int.negSucc 24820626235, Int.ofNat 13325881003, Int.negSucc 2211087879, Int.negSucc 4170515604, Int.ofNat 5490204113, Int.negSucc 4021512459, Int.ofNat 1869649493, Int.negSucc 389315508,
    Int.negSucc 56497844, Int.negSucc 375954067, Int.ofNat 1187045365, Int.negSucc 1909395677, Int.ofNat 2162641495, Int.negSucc 1633465714, Int.ofNat 501166668, Int.ofNat 1092630434,
    Int.negSucc 2479777658, Int.ofNat 3170587482, Int.negSucc 2895198544, Int.ofNat 1552067433, Int.ofNat 190014344, Int.negSucc 1852067386, Int.ofNat 2818774883, Int.negSucc 2703648123,
    Int.ofNat 1733302224, Int.negSucc 44549317, Int.negSucc 1676741784, Int.ofNat 2610054773, Int.negSucc 2253790368, Int.ofNat 502471518, Int.ofNat 1454536236, Int.negSucc 2286391541,
    Int.ofNat 1467496538, Int.ofNat 857471881, Int.negSucc 2191516243, Int.ofNat 390642378, Int.ofNat 1459881261, Int.negSucc 452939773, Int.negSucc 749274028, Int.ofNat 155686785
],
  [
    Int.negSucc 2081307421919, Int.negSucc 2049925062592, Int.ofNat 303605011928, Int.ofNat 334677627663, Int.negSucc 79859696010, Int.negSucc 104153327736, Int.ofNat 40970574063, Int.ofNat 23932148535,
    Int.negSucc 1219655360, Int.negSucc 42040286101, Int.ofNat 42489815550, Int.negSucc 4727852787, Int.negSucc 30603114121, Int.ofNat 38914243989, Int.negSucc 25154248349, Int.ofNat 4231981282,
    Int.ofNat 10420060728, Int.negSucc 14324011059, Int.ofNat 11094786929, Int.negSucc 5285297992, Int.ofNat 349119683, Int.ofNat 2326358409, Int.negSucc 3253979396, Int.ofNat 3101348988,
    Int.negSucc 2556150704, Int.ofNat 2001268240, Int.negSucc 1302434710, Int.ofNat 559503480, Int.ofNat 449088101, Int.negSucc 1494180752, Int.ofNat 2330772186, Int.negSucc 2743768329,
    Int.ofNat 2286703426, Int.negSucc 1233158166, Int.negSucc 308477973, Int.ofNat 1769056959, Int.negSucc 2489461476, Int.ofNat 2495956436, Int.negSucc 1541309755, Int.ofNat 116797212,
    Int.ofNat 1173320147, Int.negSucc 2177270246, Int.ofNat 2192000599, Int.negSucc 1175506604, Int.negSucc 325233161, Int.ofNat 1774252884, Int.negSucc 2047914272, Int.ofNat 864100611,
    Int.ofNat 800381537, Int.negSucc 1854818871, Int.ofNat 944888501, Int.ofNat 1157545098, Int.negSucc 1197254785, Int.negSucc 519224312, Int.ofNat 712398449, Int.ofNat 275794247
],
  [
    Int.ofNat 2962432375287, Int.ofNat 2593243320611, Int.negSucc 731891055522, Int.negSucc 247443448191, Int.ofNat 192880722845, Int.ofNat 29271518660, Int.negSucc 42646173574, Int.negSucc 14902542155,
    Int.ofNat 27998294392, Int.ofNat 3956248836, Int.negSucc 39386891718, Int.ofNat 42221648142, Int.negSucc 16042078014, Int.negSucc 11170080786, Int.ofNat 23898984378, Int.negSucc 21446477695,
    Int.ofNat 10564270938, Int.negSucc 553865483, Int.negSucc 4756775170, Int.ofNat 5644634518, Int.negSucc 3731089442, Int.ofNat 1351833363, Int.ofNat 492344749, Int.negSucc 1338705127,
    Int.ofNat 1320156523, Int.negSucc 740463128, Int.negSucc 157277861, Int.ofNat 1014815154, Int.negSucc 1727070132, Int.ofNat 1916703470, Int.negSucc 1625385932, Int.ofNat 755618882,
    Int.ofNat 457186453, Int.negSucc 1515542659, Int.ofNat 2251143871, Int.negSucc 2115255874, Int.ofNat 1315367645, Int.negSucc 157558956, Int.negSucc 1160389239, Int.ofNat 1837664460,
    Int.negSucc 1919006506, Int.ofNat 1390758307, Int.negSucc 92216615, Int.negSucc 1084974085, Int.ofNat 1741044977, Int.negSucc 1641125487, Int.ofNat 327098401, Int.ofNat 1100374372,
    Int.negSucc 1502980556, Int.ofNat 885585724, Int.ofNat 670317470, Int.negSucc 1476996652, Int.ofNat 92798636, Int.ofNat 1040219583, Int.negSucc 176518983, Int.negSucc 540567697
],
  [
    Int.negSucc 2131095476533, Int.negSucc 1546740562510, Int.ofNat 725208611324, Int.negSucc 25890344397, Int.negSucc 149013439819, Int.ofNat 31709839644, Int.ofNat 28905863094, Int.ofNat 120499132,
    Int.negSucc 32170572751, Int.ofNat 32513475459, Int.negSucc 3765313284, Int.negSucc 27186547205, Int.ofNat 34083488339, Int.negSucc 20356529862, Int.ofNat 2193095079, Int.ofNat 10416275598,
    Int.negSucc 13496772061, Int.ofNat 9922050443, Int.negSucc 4607809162, Int.ofNat 275716390, Int.ofNat 1887624802, Int.negSucc 2327441381, Int.ofNat 1933358385, Int.negSucc 1387063683,
    Int.ofNat 1047186697, Int.negSucc 977258486, Int.ofNat 995193032, Int.negSucc 934524200, Int.ofNat 634413405, Int.negSucc 19218340, Int.negSucc 729103704, Int.ofNat 1500009459,
    Int.negSucc 1886625800, Int.ofNat 1762258328, Int.negSucc 1101811086, Int.negSucc 17824770, Int.ofNat 1012944720, Int.negSucc 1723437396, Int.ofNat 1816957191, Int.negSucc 1178523486,
    Int.ofNat 332089723, Int.ofNat 728109690, Int.negSucc 1525656644, Int.ofNat 1480848029, Int.negSucc 950155255, Int.negSucc 140986582, Int.ofNat 1333043828, Int.negSucc 1349088849,
    Int.ofNat 502017917, Int.ofNat 495018144, Int.negSucc 1300673523, Int.ofNat 609379706, Int.ofNat 932318566, Int.negSucc 748679683, Int.negSucc 477354626, Int.ofNat 435290965
]
]

private def e1a_LHA_5_r3_e0_M : List (List Int) := e1a_LHA_5_r3_e0_p0 ++ e1a_LHA_5_r3_e0_p1 ++ e1a_LHA_5_r3_e0_p2 ++ e1a_LHA_5_r3_e0_p3 ++ e1a_LHA_5_r3_e0_p4 ++ e1a_LHA_5_r3_e0_p5 ++ e1a_LHA_5_r3_e0_p6
private def e1a_LHA_5_r3_e0 : List (List Int) × Nat := (e1a_LHA_5_r3_e0_M, 454414376245252824)
private def e1a_LHA_5_r3 : List (List (List Int) × Nat) := [e1a_LHA_5_r3_e0]

private def e1a_LHA_5_g0_e0 : List Int × Nat := (
[
  Int.ofNat 37366096600099576, Int.negSucc 76702507239016100, Int.ofNat 80804612792278394, Int.negSucc 82910164445637792, Int.ofNat 79503297792110045, Int.negSucc 70135019784333569, Int.ofNat 57691564993006909, Int.negSucc 46436490596861749,
  Int.ofNat 39322200511449879, Int.negSucc 36442230398441529, Int.ofNat 35469109397437424, Int.negSucc 33501320227451775, Int.ofNat 28890384440491986, Int.negSucc 21938499496546506, Int.ofNat 14293086853119752, Int.negSucc 7748681595089460,
  Int.ofNat 3310903675326236, Int.negSucc 980445626346946, Int.ofNat 116920033804208, Int.ofNat 32348484063305, Int.ofNat 12521515156684, Int.negSucc 30440051787529, Int.negSucc 797493331377, Int.ofNat 39667746221258,
  Int.negSucc 54288427590979, Int.ofNat 44860149700883, Int.negSucc 25752279195997, Int.ofNat 8910976171700, Int.ofNat 3905930008164, Int.negSucc 17697478820921, Int.ofNat 31064788463560, Int.negSucc 37791472198108,
  Int.ofNat 29535533761742, Int.negSucc 7998195216401, Int.negSucc 14904824982612, Int.ofNat 27716146539774, Int.negSucc 25379403515542, Int.ofNat 14772279681311, Int.negSucc 3753092702503, Int.negSucc 4734585501187,
  Int.ofNat 10559932736465, Int.negSucc 15202212042514, Int.ofNat 14991322795853, Int.negSucc 7084199435788, Int.negSucc 4773959209032, Int.ofNat 14334223370699, Int.negSucc 14664779516207, Int.ofNat 5880591464481,
  Int.ofNat 4092118031848, Int.negSucc 9596560756133, Int.ofNat 8620953354105, Int.negSucc 2980359798262, Int.negSucc 2008595042657, Int.ofNat 4563953529191, Int.negSucc 5403536619902, Int.ofNat 3272970324616
],
  123474661867107270
)
private def e1a_LHA_5_g0 : List (List Int × Nat) := [e1a_LHA_5_g0_e0]

private def e1a_LHA_5_g1_e0 : List Int × Nat := (
[
  Int.negSucc 23888079227431281, Int.ofNat 49069194705766941, Int.negSucc 51743339247792177, Int.ofNat 53048515656859120, Int.negSucc 50662720054193569, Int.ofNat 44329406489813915, Int.negSucc 36035892291233634, Int.ofNat 28678147087922705,
  Int.negSucc 24246611258458403, Int.ofNat 22769370946358970, Int.negSucc 22617489863580456, Int.ofNat 21758595813912249, Int.negSucc 19020301386815357, Int.ofNat 14574866941513929, Int.negSucc 9543327663517235, Int.ofNat 5170778859442097,
  Int.negSucc 2178317793867720, Int.ofNat 597604204911223, Int.negSucc 11369661962153, Int.negSucc 83752261555738, Int.ofNat 40253641205140, Int.negSucc 5937138537152, Int.negSucc 1076213165654, Int.ofNat 6057262419317,
  Int.negSucc 21220390662826, Int.ofNat 39451200874470, Int.negSucc 46438854946596, Int.ofNat 34986333654890, Int.negSucc 11922082148126, Int.negSucc 11555156019183, Int.ofNat 25308342182189, Int.negSucc 29129210392460,
  Int.ofNat 26944013716231, Int.negSucc 21026133439290, Int.ofNat 11381106514436, Int.ofNat 4025335278108, Int.negSucc 20268601031273, Int.ofNat 29541243292673, Int.negSucc 26017528421279, Int.ofNat 10191575144682,
  Int.ofNat 8071373126881, Int.negSucc 19948951508810, Int.ofNat 21093795227272, Int.negSucc 12805196674519, Int.ofNat 1777198791593, Int.ofNat 7866558245499, Int.negSucc 13242808639400, Int.ofNat 12111600164820,
  Int.negSucc 6240558837617, Int.negSucc 2161866156625, Int.ofNat 9389792524396, Int.negSucc 10334865385678, Int.ofNat 5327200425923, Int.ofNat 1726278108979, Int.negSucc 7335610395110, Int.ofNat 7616045326601
],
  61892940072044624
)
private def e1a_LHA_5_g1 : List (List Int × Nat) := [e1a_LHA_5_g1_e0]

private def e1a_LHA_5_g2_e0 : List Int × Nat := (
[
  Int.ofNat 17173869083310725, Int.negSucc 35438352675013329, Int.ofNat 37727862487815101, Int.negSucc 38977736929427365, Int.ofNat 37292482671928924, Int.negSucc 32458771271767874, Int.ofNat 26087757166188962, Int.negSucc 20534061553041501,
  Int.ofNat 17408703293731109, Int.negSucc 16715911748228408, Int.ofNat 17093026712821148, Int.negSucc 16842185254946964, Int.ofNat 14970422179649904, Int.negSucc 11602459539699274, Int.ofNat 7660360364932495, Int.negSucc 4184672776792486,
  Int.ofNat 1791686285009617, Int.negSucc 526535435921012, Int.ofNat 59557620988796, Int.ofNat 17316941030700, Int.ofNat 11917387181021, Int.negSucc 27331463845722, Int.ofNat 16610135920017, Int.negSucc 116010681815,
  Int.negSucc 9360333129402, Int.ofNat 12397368495141, Int.negSucc 14762089815591, Int.ofNat 17529341541697, Int.negSucc 18363792559542, Int.ofNat 13384092028047, Int.negSucc 2948428767962, Int.negSucc 8593260619891,
  Int.ofNat 16490413724559, Int.negSucc 17875430195276, Int.ofNat 14653187419345, Int.negSucc 8976914716351, Int.ofNat 2198752403095, Int.ofNat 5249882477504, Int.negSucc 12787224265060, Int.ofNat 16659774952682,
  Int.negSucc 14042767781367, Int.ofNat 5086085513265, Int.ofNat 6346035752893, Int.negSucc 13670649537862, Int.ofNat 13803767435261, Int.negSucc 7761965467640, Int.negSucc 873991337542, Int.ofNat 7226105048760,
  Int.negSucc 9307363583326, Int.ofNat 7355042013440, Int.negSucc 2193962856219, Int.negSucc 3327496303969, Int.ofNat 6489158096366, Int.negSucc 6251048383336, Int.ofNat 2366715357130, Int.ofNat 2851273618861
],
  107049782103869237
)
private def e1a_LHA_5_g2 : List (List Int × Nat) := [e1a_LHA_5_g2_e0]

private def e1a_LHA_5_g3_e0 : List Int × Nat := (
[
  Int.negSucc 14206848124192610, Int.ofNat 29303566353948597, Int.negSucc 31112912487014686, Int.ofNat 31888361171157400, Int.negSucc 30005652237508880, Int.ofNat 25356399599716957, Int.negSucc 19468876732453397, Int.ofNat 14526816397026245,
  Int.negSucc 12017926816970903, Int.ofNat 11935248655561737, Int.negSucc 12980831788867706, Int.ofNat 13506403026049196, Int.negSucc 12488739111546713, Int.ofNat 9949905694933076, Int.negSucc 6696386978701152, Int.ofNat 3703545349144211,
  Int.negSucc 1591391451472281, Int.ofNat 458338687184586, Int.negSucc 36825889990970, Int.negSucc 32866769391813, Int.ofNat 8259262942349, Int.ofNat 4064497382183, Int.ofNat 3358369478076, Int.negSucc 10331223694723,
  Int.ofNat 7258751785830, Int.ofNat 474101113398, Int.negSucc 5635666395725, Int.ofNat 6295400980346, Int.negSucc 5659115906086, Int.ofNat 6555211247222, Int.negSucc 8001448240698, Int.ofNat 7345271670218,
  Int.negSucc 2651958566812, Int.negSucc 4229858413375, Int.ofNat 9813524847024, Int.negSucc 11585018561492, Int.ofNat 9187094980219, Int.negSucc 4589869224307, Int.negSucc 805338447279, Int.ofNat 5911146988267,
  Int.negSucc 9494182444004, Int.ofNat 10255287577046, Int.negSucc 6733808159775, Int.negSucc 13105350578, Int.ofNat 6645626382702, Int.negSucc 9848254118328, Int.ofNat 7829459612209, Int.negSucc 2310288808219,
  Int.negSucc 3181403439386, Int.ofNat 6286494426086, Int.negSucc 5979359614268, Int.ofNat 3033264138264, Int.ofNat 611892888243, Int.negSucc 3627134763005, Int.ofNat 4759359692639, Int.negSucc 3078290735597
],
  151758299304901307
)
private def e1a_LHA_5_g3 : List (List Int × Nat) := [e1a_LHA_5_g3_e0]

private def e1a_LHA_5_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x29839e55cee094bf0 0xa8cb82e00b2dd032498 true 0x45ece237d14cdaa61151f5e078f4f9945fd2c5fe497b7eb90d52bc3b96da618040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000909896dddbe4f8923659ed151766e5122c822d9affbdce5302f4b7f3b6d78b8e6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301a4ee5f12d20995af77baaafc220d1da81693957226e4920adce7ceb15d64763000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062a94d0c8e85d97976a154268cff3f57b79f3556d549f5b381d07d14b8b073987800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258332a31cb120247f01efd29947f69fabb8093218132468ae8725d2ce60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006835249f8c546009fedac404b27847f21320a60aba30e001a177d5b248ff1ad6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a3b69c8c0a38b1d5dd3c4f64d5f88e49993cf218c0937e53024588e4a0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041acf92119161459a36467e79f393f98956c5a21f07cb84fa3a4f77e04cbc788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000545f34d7f1da65e81c6a91b5072fe6004b81717c789c4a5ca60c85bbaf200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afe0fb6238b775496f1c9a0551d5489b25d4311f58261911ca1f5b8163469730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b773de03014df5f41582ffe3ae88ce558c1dba9f0ca5fe019a8b672474000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ac54d22b23e76ff6a9569b591d61c72fb9bd73ca59c4f6161b42014e15f288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000645ee65210bb4526b54430cdac1b32999ed3bf300bfe52fbbe2bd9be040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001928381ddaba0a54266c1c681ccbac723844703725821f648b0cd7acf55f96000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032adc27840393f7fd51aa74a65fbd43033b69aac20a416256504dc846800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d43d9813063fd875b020b6f0efa9655a465cc97c3c8750ea5fbb31e11ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110d27e4eda3f5e81bfdad06d65a9f38f7e18bb5f9461856718947236000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000714f984809d6fbb49f4b9be3edfb9247920c4fd5b0266555fb1c290266a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004025234cbb1564eab3c9088c8ee593453d2e7ed42f3cd62d7655d8d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1cd2612aa8512af4aca4770d0b153cc215d832746cea4c0823378f4300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae55ccdf95f79fbb536257685bb62416b7405a2ecf6f77bc76d960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b486cecb899035c76930b2242ec5f510cb41c8f1191d704310059fc18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e851443f669d88f7e61a462ff82dcfd65ba209215b2411d9ce0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009eaf80e7e43a1afc8929a0c8d1f55dc442d05c2bdd407ccec2760fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002121ffa5ac999b7f93a7e760a6641e1715e1d0a0b1f3f6fbf0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e7222a6f3a476f72bb58f40fbdd89bebb644fe1b3d2c02837f3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000261d6c971db4c279227514036b396b33ef3e25d07b68075752000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cfcd436d112447947ca6beae789f6afd0d61245b74c681a4bc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002191220fd0c0c50b35050994d2836bd22dbbeffd7ba8af2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab11699c4320a89b3dc15007a458d62260e3645e2bfdf2a480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ae6ba17620af3a623e0d3875cfcbd9b1b2525650905e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009386dbeb871f5ea60da1f269093dda5461d72aa1c58ffe980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbc4c386db23efd01ca1f5ade5c62832be05037ae7c32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027eae430a02317ef784d5b28a649d8159058cf1202998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049e9a1cdff2fb923d3ff0267143ca448df4ccb9875d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085ca477dc3dce7b692be0853bfa91b52978ac4a54b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e0a6d33ff1ef5f319b901d60d902b7bfc5eecf98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001557b91aa4ee2d1e0b99002958188abe281954fe6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c8184d49b958cbc2a46cde55ac0b88909fe897800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002891475a430e207205ff7d8dfbe273410c717368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c057156672d364288d00929eadd4802501c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c27dbe371b8e0a13563f97cbd84c005de060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014e653cb1cb472266ae8e49494fd8c8a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000355a93470c9348c3d34dc7164e056e75e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017be191042e647f99c4afcba07fde24c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021cea1c049cb69a5bffdb257d62748c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010325d438da9fdbd2014ebad681df40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d25ceabdbc317e7f87f0aee9f724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cf65ff8dba23af7968f02d2c3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002afe7ecedf0c7b7afa90ff7d0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8520dfa5fbbea30255cffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033108aff54ec969bfe4c9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e336fde3543a82b4b05 0x23b44647c495a4347c9ec3e9c2c1eca9f05e8b6a47def81d89fd379f75e179646e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182f554079db0ea2637339e6b34269c5079b5601e848c381953804143719be366500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bd41ea78da51a417cb4abbb4ea06de7e5dfce3ff7e6d803c9ca1025ff557018780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004826a6a657dc90b1a31de28b8865cef56c0409075c38e219ba794fcc0a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cf321dfb59797612b9375d76d2bd2959cd5f002272c807d13cf126880bb077380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a79191be63f8370ac4f656de83d15baa803e22d324718b7675a05e8fb280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057acaefdf5345063c0a29ab99d8370711dd460feb86bc5a3db58843bd20ef5ac60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e3810d39432450b173fdafd127f3e6521a5ec71752c80eb9ccc756a9a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c3ab82af2f83bd26f330dbfc948dd0900514627230759413265ee2aa1c0ab120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ee4a3f749c436739f908541149abec3602f1a57f5da4191166d1be537d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f06d11c61abda6cb4a75b620e466068333901d17edde9a5036b77fb177af9d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076d282b774ff5490ea74fe0efa05377dc5742984a7c951df8ee7f7d43400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c66d63427471b0c0d4a358cbef1198e54169ebb29831895ce90553efbd9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b4ff6210582f04659e38bf18d6e08bc4573fc92fc0ac2eb89c60d11a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2bb032b9350ee55508c4d341b4b1108d1f19949643aed7622d8fa0bf34e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ed27597d6b76de3bffd6c8ca2555eb140ccc5ad13f5b3b3564b0fc10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001588a9e6a8e6a8a84d3f4e246bfa562a5e3f4fb01fc499ea1887dff094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a066922a6a3b0dd47de166904d663a284eac7f9b953302933257c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022ef0872342c212e0305c122d88e81a994c29d30ec151c6f6b2949181c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7cd41dc5cc52873009686f1c49b01f42bd6a663e4a899a0655ba3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c09f5b468a41fe792701838457a79ae39609f45825dcb860cdce74f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004018c7c49628aec971c6466596f1ece0def11cef7be1bc2af4266d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b93b43533e3fd6586eb29d68a09495e8466ecbc012babf6ebf53dac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f94bdea9f746745339932fe212bc594a1553ebf386a7568684fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002211eb7ca06148ee0680dc1736098eeaf6c9dcee1ff2e410042b350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093049587102b825c3e43953cd2a5ad690fcc2a7c566ab98b359000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000151ec1d0b30fee5918aae253816b7e5948a5be103afc302c7b65400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093e60012f9f93582ab237d340ad49d80e50bfc91f587880cb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a62d106126ea6f2030bbd72c05fcbd924839eb64749149e7ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007216b9ad1d76d49b6d4ae5dd500fa79d9097c96ae0b104f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a91449c4228ce48b14e979ac5e3ee364d67fef316dc3e24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000437e67a778e4e04f529fc8dd3a9aeec28e1f34201a095d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cac145a4e46fc73d9d4046f0c3c63c631e002529dab5e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7e6ddf600ec58b2ed95445ca7348ca1dad1d36685c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b86032844df0d9b839b43bb8253c44e3434c67ec23e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6d868dccb131af33352ff16e9a354bff4047e514800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd6cd0d61096fda3b0771fe4e220180aea1d747c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8dac66adaa0d23522274f4853d7c421648f1b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e946e2c6a8af725483f811c5c09c59784abd9d74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eade43baa49352bee42ce3df39c186abceab980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a265f9cc16ac506eedc1faf5241acf56926e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a6204681076ea7bc0e70c8b8950bb2f1e8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000393a6464d97a7137f9974275a211eddd9d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179917e47000d9c1022ce82923712c7684000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce30004199234e8f0efabb15711c9724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150b078a1086eaaafaff8b1f311d6dde0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168fb1c653f9980dc019da00aba8d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa1ccbbbff05efdafc417d48fc590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068b288c29e12499526564573e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028cfd30ba513f478b63ee61ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd49b60a5bb2f44dcbdccbb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0b516ebca566d275ecf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbd470e110d360bec0e 0x4f26e90658f7f70421c3d7bc0932fb8948e60e2b3191363fff26cafce57687204710d9ed4a638af30a3f56f9d74a418a238d6e3f1 0x253bffb2665ed70b56873c8f9eba2b9c752a7dba46ee6815ea006fdd04439fc58a56c8c7d6a74f6c21963f1086ecb1833f6b7e1b6,
  BSMonomPM.mk 56 0x202c4c0cafa514dd0 0x7e824e0b67f0bd12be9 true 0x1befd3097433c2a09e4eca0dc753fbff42d65de82317a344db135b91e2b148768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ee2bb93a7cf1dbcdc4117e1e17494cc569180847c9debf2a590e40f3e97a6e1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b60c080e97d0b221d01dffc4c18a4832436a8ef3b71aae7bf49cd51f1fd3ba0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a470e36a02be43c8d972b9ab9c1100f189fc7268834d32595c2944bd3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555a72cf3a23527d1ad7db4711cfde548d464c0798103740a154e6632f10432d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b3d8b24f68453cea886638c1bdb670835eb7f54201703f3cb16e2e4bf280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044b8f8d3e3b90f283d546f2b508db32daf6db31b5f05b45f80e0c0de356d07274000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001541ce5b71282f2b229934a3ba9ec4c0eeaa20c91c91d66a0e0da065850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b09f6cd8674aaae2d959568cd9658973e73c4fad078acbee472cf93bf678310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e8523dcff443b15de9e39aa2114950661060c3e9420f55fa818aa13ca800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcb48a217e14649e8b5f3c07e42205f83539540773e6b38b0546a659c7da08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033d73a0c5ae38011c5802ee1c33b5641d8d3f01efb3222290f3c0dfee48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d6259eea85053636b3bc719e93569c817edafa7c695b8a33be4fccfc119c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022108dd09acb7f36044310f547505cf84738c4bcbc27d409e0ab37bfd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff466744ef65abcb60aea714078a1a43e84668ead7157c85e5bd38a5018c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e69b2930ef96710ee265a2bae7c1d9c07bf9060cc53f3707e54c199d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f3909c635368332871e147c75b8be2a93e278d8e0817cf4707f6eeb920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000428f9e8edc041332e92c9a0bfff1494211c36f910e9988603e927dec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b89708b41df7906fd2714c5c84afc425e17f0375837b7a4369341399f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da3db864555d37933bbad5dd63577d70c3fa34606a516e289b57620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c4e4b88437f0e4af4f47d0861b0fec533aea0b5edd30c3f98f3abd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020aa4d8a91b092125a924bf987cac8b3c740420d9e5caf77f5f4908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002277deb80d94beeb71f0519cd83c92b904295d9170794e2e35820c8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4c925dc9b18238cbc8bcdbf8b6d4e5c913fc81b8da85d1357fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b01b8eb0e6814a1fb48743cf6addf09a8e16f416a5c4dbd47ec4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ea2389af0e95a197ff17c67038e83a9146bc77e7474415326700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c88dc5ee970c61722e06fc691cd084cc7dfca02529fb9a943fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050df6c0cd5cbfaae9b542ae5190106166d7e7ff2211f48ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000846e49ac47cfafa0857f3f832a9d7a984ae6a5e6e094954bf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fb58abe3c3416f844e407e41c478460258f56789d3a8801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033b1d96dcf3cd32837dc907236571c7d42da385aecf50238c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002674677af098a7b26ca0cb239219abb52e3a7376d906640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0d3e814ba93807a88703a197adf61f424bf264bf25060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b6d0bd004c5286e2515eb5468443b5c647f8bded458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ccd983ef9ab139f81b35609368aa1edb52a141024b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062c53871ce4a3529fd619e1a3cf54644d99fd4296a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2d0c8c8d1d85a7b2ee9c3f50a99d69546f43a73cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a9f825920f1b16cd08fdd22410a1a70c210bfef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018bb349138343f39f20cbe7134b45e23fe51c1a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dd293372854c85714ec451400af829e27154d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280926f6af50f91a049ba1aea5a6211c3e742600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6a86c4445fec1d5f9be62fae90397ef496e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002da0b90c7c03b3a44aa17a2e426fb7079b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0586e971c16e37798164cabc60dceecb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c748ddec977238f08e7b3f18ce411e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d95ae21308c89942ea209319021c42200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001094fd1d5b2d3f3e41d6241274920300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e80c890077f6cf0d9c9518c963400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000481c9e719b2e4ec762db37834540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa7ebf91b89d7d083acac93a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000917fd28f0af6a3d173baf550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228ffa6d6dbe556f1b1b16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b483fa239f4b8c6801d 0x36b443b7a51968033fc74aa9da37a98fdc85c93169a7a175dcd70000aa8e832a880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007128c62195929ef3725fe263d269873a37b89c8b2ad91f1b6a30a5f9889f303c8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a8be734d1452f5740d1d2a7fecbfa015ff05d1f06f45919fd3060dc05b62900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d464c6d7643b93e6cb0edb6c471825e3d332e673875b6771020d34cf71aeb3fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e073e5338590d0ef47b90dc266428a34ed129c258551bda78d48a22ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051a8c3794201855e9f6cafdac6e3cbda82e8e502cd0b3af6c5e1a20625dd43e4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4dee6d72e84c449625487519b34e53faa370266f1f3ac357d91847a184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000337e886d17f916917fc5d39e1b40ea38f33baa13b1ceb87618ed05418ce07a5840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a9442041819f209aa380b3d316247c2e0a7079f1fc9852d3fb31ac8620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152d8d2ee46ee986845243608ab04f9fbd03d59c88d3fd99204a3bd3af158da600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034d7af8fd028d9fb80cfc1a13d61f027df1e03880d515254b4f08fd2e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060660ba2ccf92827e74119a9072875a8f2548bb70c53fd133969cca791e82f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c9a9e4ab6649f8c80f84175f480b31d7801dc347db17728293c5a6d0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c55d79d0b9ab9855c9e2e2315cb85d2a77fa3809555dc5373107aa0374110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000175097480cbeab9bbb515ba60ff02fb874b021f5bd8f4386458f77bf5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003032f5a8c7c5b37c56d3e1f6d46a5d0b8862b1aa9f21af88839a202c33b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008197d32b251bb34557c4573ec623307e72a16874c1ef9ce766c382900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005941856a365224b64ef7ea78b7edc2ed2eeddfcef2b3bfdf060d09f66d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6302f694bdedf844991a8982298bb8b73d87cb433e2545c2f011e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fa3784b3cdabc21c543e095e339ba0233edab2d1ff2e6de1ebb349a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057b096ca40878eca8d87a629438bfe83257fc0a55252febc7fdf740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ea7860780cd4b70c1c5e5dd9e75a66be997142e9d313b7257021b0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4e8c4838079de99a7e0083377cd1f432a4baecfafd3b24339f4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007da58ac1dbe29176d5a969ab93eb8a59b41cb39e0827e745a8d25680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001184a8c0707e24e9d9e253e4af0d625beb1a2c7753762b320ab900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057a771219cfe47712b57d84d8025efba754e7fb3dc35584a3ef6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149da18da48f058b2fb0c45c63a05652a5460467a4c1c4fdeb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000308814c1a8eeb27aac6c88bb38c24c2258a5201ffbba97b9c7d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128d07956bb78eeb60ffc360e44e1d3f1593abd7cb17532f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154dfa884dbfb207548b75831c7463e57a229d9ca415c56cdd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccb7a1c465086cc64d6fdaa3913802569c51debec5f84c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076256c0f693131afc1d1bbbd3c53e10b753005fc1ac2372800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c082bccce8189d543493944fcdf9d72b6bbfe17f54e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002014bd63825fec66fce7c11efa0810c037fe0baf72d6a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b589972948454a58c02c82fd90b8a93c4e8210cfff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006be3e8d52ed702277bad2befbbd4e7e136bc4e2c764000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d12933bbff8caeccd719cf97ed15bc3c84a46f918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001140eeb1d08ed8092877ff61645074b746570b7b8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e91a31451a523b6fb36044d3bf2330c05d1b210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ca3aa0499cf95eba970dad246d5cf005236e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000773f6c56166bc525e166cb024fe3963802fd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc91d121026fe69b930d36c86dc802ec6b2e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d312650ee558f6fa2a9a2fc0b70fa16fda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0c6a92322cf70d2aca2a34117e6092fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3ae9f9e6dc73582e1aae12ba6790f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001997007b444377ebd4097f6ecca8b40200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a806f10b30d96e40cbb20dd2c007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000959137d9fa19ccff51b22176758a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c68fa09881a5bce0d78ef7cce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce178f9bc222f55c5109fd06400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000916300e9008572198e1dcf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002088e0782f8d5c91e7311e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2820d3b8b8f9eda339 0x1d22712b04d4524db70e5a4dc8b3f0d805f2d73c7535983f9c9602e52002608a35d719ad8ed89d2806a8f0c929c83c990f7625e83 0x3decc6705a853cb1bd2c5df0ede4fca0ab5ad22ff39ad0595632751288489a697aca8fef1f9b2e7ec0f9d4ac1bab326b1a39329d7,
  BSMonomPM.mk 56 0x1c06e3e2cfddf9c23 0x60ea794be10db0a7b9e true 0x2fec5ff1a799c4c2425ddf638889cb836e20710bd008bfbda24447a9b2dc753710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000632d34e6bac44cdbcbd5027314dd27b04a2cd747d41943e8847191c2540255e5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002105d1629cebe407ea6926b43f7c236447e48f072859cd11f332810f4957d2076a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043cd366d467102f5cbe6233204eeb63b0ae4bf512905256b62449d3f00255a24c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009420e359c8213b334ede976bdfd96f3c0e1354cce5de8c423a69b98c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047b3072bd0681184fd9132e6b959acfbeb31d226f3c8dcfd52ceeedc97a5d00ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001315b8b7cbb3a5ae290fe32ec9d2868e93abe8055b8733ec8c9467acf140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d40547f307eb0d064b15f5634b104ec871d45d4e747fb82ff61f4999b4fff6440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006491ccbcd4a2397deacee5617d31b1d8477e12b7cde7681c4f081e8850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a0fc308f4412907f8ebf1e8dec3ddb04874442f061500639cbdaf66978cde80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca9f2c37c3d31f2752da11b610354640d345213375e20bc6119b63ab400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054e557f5030c6d5ad431db7ccb572b9574d4d21a6810684338b95d684f29d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d05d4c14aaedf8cda3ef3e92d4751f7f756b133f39cfafe1ddc0e92e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000116fbb1b69555f116bf86536d331c8b12df9c680092fc3174189a19a8c479d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e91e58636f1b27b2fb3beeb0d8eb4428150a1b2a8adcbc63ea2a676000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a947cb2fe626ae2410f23562257215564a9b93860eb31aa6de93c16e8ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003190b9b5fc46ee9b0de3318b89349f2aa81288840eed88c8710957e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f02df26055e5c771946cfcee0b3e4a417a402546a04e0c1661255c2a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d400fb4e21fed200dd74360b678e2697b2ce812b49799ba26331e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007143a90fbe0f5bfd707119f394304773f71fe239cf32713fbcd55ac9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000283e79f3a5a8e9e0100581d48c9a1ec6eacef074083226a0b3b7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ef568596428ba1a6e1966930bf13210353b810ecddb7812d045223b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000593d5ddea025b54320cba3ad417baebf122e30811a5c13290cf4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007035e62912e86e862aa8970179203cb9da2dec975d50015ebd3d0ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093546fdb748cf1d879a86eaf9354794ef966fad4ab9d48dac3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e9a2f1251cdfa408563d8b83157019ab8011d6393327eb0bcf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7848bd6de76312392a719d575c9b7209daede4b939e11853800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bbad2926e7ee96b5c74a7cd25466dc2b01f5b68ae8747bce1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ade32341ed2f8fd3420ed145c71648e748b7a9b39ff99a82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134df5b644ce2e2970dc572169c096455727cdb5abdc699b2d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dc8bce4222f3c16bcace5607d5d6b773a5fb13dd58c9b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bbf9566439d47e3292e71da16e70788cfde14369e2c17c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004568605017b0669b73a501cc9760aeff1eda0b0f5cf9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d7953bc189de30ffb3922db57b650ef03198fb886083c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0ecb15f9774cf8d5d352b72925092e19474dcb5a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063f25a741a79060315f68683e40202e22e89ce0d785000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000921b293843141e9898709a4d32a77963ec0cb5410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001021267b3384fda64f11940ddaa9222b2730b75b29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e09a0813583ddd1739c4dfe988590d3323115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef2df7b91af11896de8ddd0c0ad3dadf73078b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a5b74f7d2b5393ee7d4ccb223254f6d416be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa7da321ee37e13ae708a3b4ff551eaa1580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6b7d52711cd083ff4609036c592e2365a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028497b15a8d02bca54c40080ec88ddfbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8c538175d0daae3201e43bdacfcd4d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001870362297edaace4b1b606ca4fde10e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ffcd2f7d0c2d29e28e701965c17100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008baa6e92e43ec2cb67336f5f33980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034d28556e9868350f8786da281000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d6c5072bec722a0a856f4c34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b0311c87aa77ed560eb40a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a24560258b990e2ce3c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000932a4e16694817e3e0f 0x187aa92a42aa115eabd6d732c714c2458a5a7be41383281e69840eab85d0d8755e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109865bf4cc7ac82a2412a076c6360129b2125e068acfce024c55cd2c09d6455b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000341525de9578a28264ba67a14e6321a2a680ce4884cdcfccb8563fd2757b12840c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aea5223cd10d50cac8d136364e800da71d1170e4242e529479e038faaf63bea800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b942eb2e507882a2e08017ee8da937486289ba00a1aeeed2299976fee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c5d57f322eadc2f251f4e2c61f3e54b1430d679e7fd561500fb0778d4bacfbb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032dd657ac25fccf99e3e7780d52b0754b372bfc15709191999ecfa05b480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7faaa8b536937c001684902fafc22c8c13f2b829454ccf94a14b1f2027cb9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d4a68932b7b1677b78f44b76dd5f1cc5c40de3803c7d47b5da0bf6fa600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a615e004cd38b58ca0cb85c1c7e0cc5e09e15a72164d4353260af10ea2ab9ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd0a4796709737c8c1fad61a24e5d0c680f909b2bf7ee1445c895f2ad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027fee89ac1bc31eee7a99f2885e5be9dfc218bfa50ea616d2cb3d1bf9ccd0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac56ab86abef418f4d907f2f2f98bfcfe45be495a5c40f9485a9e9f7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070f001cbb9322b0eac2e70f1b39ee8fd5d0f0036d3ce3ff54485ef1a73344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005354c5afe4df0ff9f2ad0b6addd21ec09ff199c38fc84b5859d103d5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efd630f01a0964d8556fd678564f922cd78c4a4f974e6440497e229fec40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ace0fe652e97f33019f7281554bfd5ec061a4c0b48675ef831eddf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186795d794f9806e950a34f2e3ae2b181f7188d6edd6dbf4f88f404bde800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006037e0847c62c7ad680fd9250f699f69fc92db80a4c1b173aca4ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee583f4a6f3a49b55ae6fb92b2fc353e5b5cb73921255b055262820c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8faf68d7bdfe3f5de0ac292601d3810a49e51f4f558d7b8bffd28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eba0da1e68539c97b435919d132119c6c371490323a97ca828241c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db6cd2e7e53cd160d164da71f497dbb14df41ece5a0fefb75e6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182a8c07da103efc84d30aed4a2eb305c36a9e9f7f8a39ebde2fd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8e002698824369a270457a38e284dfa5653483ab4191c83cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f15c769210e98905162f122d583885a205b2c2b56208bd4c26180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e3299bc518e265aa4b2d8634d34046bd323efca1f1ca975580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077a675d5fd3ce0fc3390b0499128e19fb97aace48f149a493800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263d6cd062ae7a2030464a12ee2c2f8cd6032547673b42de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002efcea2b63544e576c00aaa1733f2e13ec9eda85df693cc28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182b293f5c7614cb01b2b6e6b261de4f62008b41e7670f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e885710dbf18a4c291e64619175fe654ca0f46f22cf614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba0b7a13127168a4c105e9b84803ef1c2120c5dfef840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038165e9fa85ac2b7ffcf31f5f585ce0d67d31c3162fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004398e243b038dc57c3e35a50fb76fb5efdffedf6de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a66407293bff31463053bd85a406c5dd0c81678528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124b8b49633900ae391940b1150ae0fcb4f44b655000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173b01e94f5fb2480d45d9a6a28368a9334113a7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c6689c870ecefdae5cc33056c8906c015bb700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f74369b2efef4fe14b5ea4722980a6bc17240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080ea688e0e531fa31be55fc111df1f2cbda8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b9da715ae3424bcaf65561a062b1f9075080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1e33a452d22290a74db3cde372d11ac70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021531989dde48e7d83e8c1ce426f655100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6cbf6afaa2306d4840889e7b0c2e9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb4c8c01c00b32c181c747120879a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006012dfc85518311dc06c80bc73870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042031dd321b8f2fc8b222b5d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001718f45535600cf30bb6880688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e972c3ca132f9528bf907700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d24cd6312e943c9ab10880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fd5ea329744a851119 0x36407d268caa6cf9ff555f5bd406a60e30a3b1e8edc8d9fcb4b1fa3e8926722c312f9f010efa9d13d7217d059b726fcc0694d0e39 0x1987758b0240458969e94d0a183e35339724c0d20711bc2bd5e6b1a896a962c8207b9011968c7ceb750bd7b35f32e8f44dbe08191,
  BSMonomPM.mk 56 0x109ac431f8cbe44c6 0x69ba22e796b64af4511 true 0x102e973e280fcd85a0cac34839c25325e97cf1b21e0f84ab638b4c76cbdb1cd2c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b03575e7436a0b82ed95961ce02c7397ee56017a94dc57e7a565ee29e3c3b0064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b6980efc2e8c4db5d9092f886e8fa569e4e7e9116955505704af8ae33bb51cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000322c7447f02620d0f707c1e54a8b2b755aae97d52849f9e0b747596e7ddd94c680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177e4c8e6cbbe8d9415f0e3a3185ab0d485e8a754d4ed141385f8d2f2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a60c05b26a686ae9651c37b8a654d70d7b7f43b100a2c912830db951b0d2a6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d3c9d0eba9c886f0defca9e4ead19897198c6f5091350ecb6d7c0ad9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a9c721fc2f6b745b713c6c4a90aeebd50f6a6e4749621c509fc9bb83097b180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000374a89f7f175be8d9ef19977cb0d613977f4d7752fef3661b4fa91077b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000714d770fe4987e37d01961c652160a8e33f3a46f07107528a6ddbc1a93b8dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052721d6e869b9499e4ebe2529e72838e87d9e6317eea9f2f8931792030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7f8a3aa71eaede00174770ce3369dd44ede83b3ff446f7f2ccd5b8f2e04a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000441f51ce9719c3d17fe7b136b95a5ef7e6dab5ff76b5434494e37087e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e55e6ba574c803c419c91ef5cdcbbc9d7f5da7675b0f03d5c3bb001063940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022deeda49d01a88ccccd561b52072c0369c1d58e9add98036dac2224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a806c7a23759c991ce74a3e6edcf157393b525196f36d4f3e8e369f46560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdd1ff4199ffe9118e3f8732b50f330e9b90ef9b2e2b8dfdc250bca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114ade650d8cb5f2ec5a7ba4f52bd48d38edae796570fc51db8cf18d58800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0209cbef5df4bd4bbc5fcaef9c71c978d8457e3fc52538db842a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162ce55c1217aa2a10df2bcca3f16552ca31426f46e83bbb42d0c3dcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b038adfdb8512fc0086e130529377dd9c49735cfcb0a5cffc1ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001660474f001df25dfd51cc533d892ff52d6fbb3398fe1dd93eb793860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7fbc2c4fb9429fd9f713f8f667bac04bd9338b0cb2934302e98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e393bf7b06452d9fac9bca2bb048cf6dce36e0772e1734b244e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176d001ca7dbab618d9783fa48f0c3759c7f91f85c950d98c9b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5fb3a5c5dd3ed8946871bc66da203e41c47de450b77a8d72cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad583398de52e49b52ed8ef633ea30f2d8efc44ce52ce4238000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c15b27457139d5acfc066f9e78c3a6fd636766083f9d2fec200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176f7818112b68d91467c90d7de8d72bb22cecace1f18cd5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024fef4d4131b36f421db9ea89b68e77812c1dd07584eff7140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa0ef862e8e708f8b03b7000976e861fb534e5a7388988000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbba94eac2c7190a7c4f36a6598b3e19e41d174f5973420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ef68a51e82d9f442e2f38ee19944253b8bc227a3aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e8af05adfe6103dc9267047ce8e083832ba164b83d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b2437f08ca97c9cf5dd17d4eb3ba620a50fcc66c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e3f013b0fbf1db100988caa0e6184745eb7e3b4f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000deae00cbf1b43d88810ff6e7c29a26f595f51c0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014815a6fd206eccdcf8fa27f67ab06dd6cb9e3120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e6dda8154ea15257ade2cc25cc973b3b0b15a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022ac6519811238c7dfcd24dc9b87e16557d8a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d7adff1bc23a431dbca408734ba54b66d06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002948987e67a9fcd47016bbb524c7152dd8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae0a46322cd73c4b35e05046fa5267a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b624f5573a5dfee9572b12a06ec6cfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad6113b1586c7e1280fea43f69d4f4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff37db1aaa8a998b26d119ae09da9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060045a668204f08b2f442fc650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044ce38293080ec4b5aafa85819c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f722bd6154831beeb415af480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086cc269b54a39dbd0dc159f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7beda70a30c197118b840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008aa4f35729dc135e0be 0x1f9f828f0b61236d98db51bb8ced000947cb216fc9eedb64ab89f79a39127311f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041af582336fd7dcdaeb114cccc2c84b04926177c455e479d63b915e5d0b5e5088c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f5fbd362a48139ca8486b86066da896a2bb02ac80e4977e1eb3de639801bb52500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d4be3c27bf9b6c1fe07d072e536a7d92b201b3eaab59ae825b26f4f44097e50d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c9a775412874c7448a057e01780dddb804946e5304e51ecd7995586a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302583272753b1b16b31ed4eff159d94e5b543a0f17ad3baff6fc5b3ff178e58a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061f155789c3c3b7b306731c77164e4da580561d03d77da6520712e489c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8fdcbebca307a752928f054af4defb8fbe11e9f52e9d8c168e19592d94f36f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000224d6128feb3bd1d1320e9c1ec0aa723e85b60cbf50726673571578f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca9d94a13471743710c45eb4a73ff52bd646eb897946505e5a5eadc516206c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049617daff15973e3bfebcc22c81cafdb31e77c54bcf9ef280136cdcbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a226d712912e8fae6f31a748fa3a2567e82bf945b182c74d2594d13119ee98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050049e8f2398ca68fa465b8af1556443c45d5fd5639b2842cd48de4280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0a14524afd727d95e24dbfab8bb23a2b7a19c8a88e3b45f7cc1e533221d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000337badd05dafd65566ad417c0da0549871fa7d0e8479e947c31e1291800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dad78f2527fafed0a04334806e8cde3c2baba7fee07ef46076a1d16c1e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001555480767454ebb7a69fdd5cefd9303a60cf6c1e8c670011465fd7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037a8b0352e7cb07e6c6462af7ec7e8c9852947ab051dfde563981d9c86a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006078ce6e0ffeb4242711abbc6b62d1f764580ad1340686670447be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c1c02cd9586485ce6efe5f50405dd0ae1fc0b78a10e813740ff672c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001359266532b280f684e2300ced5785d7569537a3a6cd289e24a6980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bc405f9f6c023616e4f24204fd2b3b75351d18293e56ecf769da2ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d4e0ba172da34e919d2018243f44f6c68823b4fdee01a3ac7b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000525dd660a3525a4b2cdb68d6152fb85f4fecfcb29220605b05304a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ef30bac65ff06caa6aa0f377fff4249e523183ea9def2ed0460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab501fe7126a03d6246c05869e23d82d957abc4488f1120942d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067c655a065705f94529d091bbf1f01c08d4aed6394adabb1940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214d63d4835f8bbb3b2d5a1371741dd692d0bafc0f7e904c39c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067bf6e416da522939f3bc59176eebf348699575f82f5a4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f05e093239b99a83e030f30308ca8169c688adea8a5d360890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f2ede1ae6b10d7cbacfed6ac05bdf967a02164d4d691b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055e1c2b931a67a75f6bcfdea2d1c5cef08f13fb17ab7ec4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e1b37830a73011730e2d7e23083809da1a8cae838afe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181e2b90d1794b7d339302e14c2777ac52bbea04fe6754000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145f898972f30c63d31e242a3c7e2bd7fbdf3f84b550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000542856870a310802c91ac5a0296939ba44972f892ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c27924cc427b598174ca7944a6adc5e93853b5c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e01ee27ccfcf09187d90b9aaa3c1848bcd19fa1e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7c93dab24e6513a8d113581dbf668e701312ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc7d8c2c01939ab9f40e70ba10f87ea6d8da0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa4733cea1a1b894dca4a02129fe34d5769a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027a70d3d7d2a7f9dc15182b7d0ef523c5ad78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000918f75205d149fe487dd6c733dc393bf93800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d5a0aea77d48094abae9f840cff24a27000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b945db102d3de970f9f2a61ab2a8c4a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186a4f41e7998cd30407132ec8c50a9e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c496f27d89ae369d0aa454ac143680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fe49488d0ae07c1bbb8dc49cc730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f9ca939ff59d336f0fe8974000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b31fb6f8125ae1a4569beccc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802da8c5bcc5a94d8eac70800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c5aafac393aed7550be4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a185ab285bd4df4252d 0x10e0fb42e333493b7cba61179cefcb18cf47dea7bd817b0bbe91928d09600b3b0257fb8e1841f1e6514c4669b92d82daede92d6b2 0x23d09b893a15d055688cd61cebd09922088161795ee24eb6287b0fe2131542e3cb3969ed3f5c4fe749de49205be18c7c45bedd07b
]

private theorem e1a_LHA_5_hne :
    (bsSlice 20 4 raw_sep_bpL_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem e1a_LHA_5_hp0 :
    bBSTube2D1DListsEq (bsE1L2GT2DSubFast10 false (bsSlice 20 1 raw_sep_bpL_cH_2a_uvs) lit_pURev_bpH_cH_2a lit_v56_bpH_cH_2a)
      (bsT2DListOfInt e1a_LHA_5_r0, bsT1DListOfInt e1a_LHA_5_g0) = true := by decide +kernel

private theorem e1a_LHA_5_hp1 :
    bBSTube2D1DListsEq (bsE1L2GT2DSubFast10 false (bsSlice (20 + 1) 1 raw_sep_bpL_cH_2a_uvs) lit_pURev_bpH_cH_2a lit_v56_bpH_cH_2a)
      (bsT2DListOfInt e1a_LHA_5_r1, bsT1DListOfInt e1a_LHA_5_g1) = true := by decide +kernel

private theorem e1a_LHA_5_hp2 :
    bBSTube2D1DListsEq (bsE1L2GT2DSubFast10 false (bsSlice (20 + 2) 1 raw_sep_bpL_cH_2a_uvs) lit_pURev_bpH_cH_2a lit_v56_bpH_cH_2a)
      (bsT2DListOfInt e1a_LHA_5_r2, bsT1DListOfInt e1a_LHA_5_g2) = true := by decide +kernel

private theorem e1a_LHA_5_hp3 :
    bBSTube2D1DListsEq (bsE1L2GT2DSubFast10 false (bsSlice ((20 + 2) + 1) 1 raw_sep_bpL_cH_2a_uvs) lit_pURev_bpH_cH_2a lit_v56_bpH_cH_2a)
      (bsT2DListOfInt e1a_LHA_5_r3, bsT1DListOfInt e1a_LHA_5_g3) = true := by decide +kernel

private theorem e1a_LHA_5_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 20 4 raw_sep_bpL_cH_2a_uvs) e1a_LHA_5_pms = true := by decide +kernel

private theorem e1a_LHA_5_hs0 :
    bsCheckSliceFast 56 56 7 0 e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) st_LHA_e1l2c5.1.1 648270570610 = true := by decide +kernel

private theorem e1a_LHA_5_hs1 :
    bsCheckSliceFast 56 56 7 7 e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) st_LHA_e1l2c5.1.1 821557673059 = true := by decide +kernel

private theorem e1a_LHA_5_hs2 :
    bsCheckSliceFast 56 56 7 14 e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) st_LHA_e1l2c5.1.1 1112313748729 = true := by decide +kernel

private theorem e1a_LHA_5_hs3 :
    bsCheckSliceFast 56 56 7 21 e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) st_LHA_e1l2c5.1.1 1100663695498 = true := by decide +kernel

private theorem e1a_LHA_5_hs4 :
    bsCheckSliceFast 56 56 7 28 e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) st_LHA_e1l2c5.1.1 641445254515 = true := by decide +kernel

private theorem e1a_LHA_5_hs5 :
    bsCheckSliceFast 56 56 7 35 e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) st_LHA_e1l2c5.1.1 111421864620 = true := by decide +kernel

private theorem e1a_LHA_5_hs6 :
    bsCheckSliceFast 56 56 7 42 e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) st_LHA_e1l2c5.1.1 3386089414 = true := by decide +kernel

private theorem e1a_LHA_5_hs7 :
    bsCheckSliceFast 56 56 7 49 e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) st_LHA_e1l2c5.1.1 17644329 = true := by decide +kernel

private theorem e1a_LHA_5_hj :
    bsCheckE1L2GJoinFast e1a_LHA_5_pms ((e1a_LHA_5_r0 ++ e1a_LHA_5_r1) ++ (e1a_LHA_5_r2 ++ e1a_LHA_5_r3)) ((e1a_LHA_5_g0 ++ e1a_LHA_5_g1) ++ (e1a_LHA_5_g2 ++ e1a_LHA_5_g3)) st_LHA_e1l2c5 (648270570610 + 821557673059) (1112313748729 + 1100663695498) (641445254515 + 111421864620) (3386089414 + 17644329) = true := by decide +kernel

theorem cert_LHA_e1l2c5 :
    bTube2D1DEq (fStageE1L2GChunk false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_e1l2c5 = true :=
  cert_fStageE1L2GChunk_v10 false 20 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a lit_v56_bpH_cH_2a
    e1a_LHA_5_r0 e1a_LHA_5_r1 e1a_LHA_5_r2 e1a_LHA_5_r3 e1a_LHA_5_g0 e1a_LHA_5_g1 e1a_LHA_5_g2 e1a_LHA_5_g3 e1a_LHA_5_pms st_LHA_e1l2c5 648270570610 821557673059 1112313748729 1100663695498 641445254515 111421864620 3386089414 17644329
    eq_pURev_bpH_cH_2a eq_v56_bpH_cH_2a e1a_LHA_5_hne e1a_LHA_5_hp0 e1a_LHA_5_hp1 e1a_LHA_5_hp2 e1a_LHA_5_hp3 e1a_LHA_5_hpm e1a_LHA_5_hs0 e1a_LHA_5_hs1 e1a_LHA_5_hs2 e1a_LHA_5_hs3 e1a_LHA_5_hs4 e1a_LHA_5_hs5 e1a_LHA_5_hs6 e1a_LHA_5_hs7 e1a_LHA_5_hj

end TruthMines.UnconditionalPrimeGaps
