import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc6_p0 : List (List Int) := [
  [
    Int.negSucc 2992143634676, Int.ofNat 4615719006003, Int.negSucc 1455084234312, Int.negSucc 1467953417845, Int.ofNat 2662039809883, Int.negSucc 2106270620652, Int.ofNat 839681714909, Int.ofNat 111041973218,
    Int.negSucc 400993235696, Int.ofNat 265230387534, Int.negSucc 57821090759, Int.negSucc 47025140004, Int.ofNat 55908535097, Int.negSucc 31426130594, Int.ofNat 11600755557, Int.negSucc 2982132743,
    Int.ofNat 543570086, Int.negSucc 74925438, Int.ofNat 9814210, Int.negSucc 1205779, Int.negSucc 423444, Int.ofNat 592027, Int.negSucc 202505, Int.ofNat 61245,
    Int.negSucc 120127, Int.ofNat 10921, Int.ofNat 17617, Int.negSucc 156369, Int.ofNat 140724, Int.negSucc 103831, Int.ofNat 7976, Int.ofNat 239136,
    Int.negSucc 123696, Int.negSucc 12444, Int.ofNat 156300, Int.negSucc 224698, Int.negSucc 160170, Int.ofNat 240960, Int.ofNat 125530, Int.negSucc 137609,
    Int.negSucc 84153, Int.ofNat 45791, Int.ofNat 45401, Int.negSucc 11085, Int.negSucc 19106, Int.ofNat 1979, Int.ofNat 4420, Int.ofNat 3154,
    Int.ofNat 3872, Int.negSucc 520, Int.negSucc 1770, Int.negSucc 437, Int.negSucc 347, Int.negSucc 102, Int.negSucc 113, Int.negSucc 329,
    Int.negSucc 178, Int.negSucc 20, Int.ofNat 51, Int.ofNat 75, Int.ofNat 52, Int.ofNat 28, Int.ofNat 13, Int.ofNat 4,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3013747131897, Int.ofNat 5868203405791, Int.negSucc 5316473144635, Int.ofNat 4272274257066, Int.negSucc 2831075829863, Int.ofNat 1341514522341, Int.negSucc 213251751280, Int.negSucc 344937498124,
    Int.ofNat 418437879560, Int.negSucc 259615966861, Int.ofNat 90600027169, Int.negSucc 2497632434, Int.negSucc 17452095162, Int.ofNat 11037646215, Int.negSucc 3601964678, Int.ofNat 615946380,
    Int.negSucc 26744582, Int.negSucc 737174, Int.negSucc 7004658, Int.ofNat 2190225, Int.ofNat 3527397, Int.negSucc 2514519, Int.negSucc 888113, Int.ofNat 1623545,
    Int.negSucc 530280, Int.negSucc 399034, Int.ofNat 327705, Int.negSucc 260918, Int.ofNat 109342, Int.negSucc 168725, Int.ofNat 94952, Int.ofNat 430365,
    Int.negSucc 268112, Int.ofNat 10561, Int.ofNat 302982, Int.negSucc 469904, Int.negSucc 303478, Int.ofNat 491605, Int.ofNat 239259, Int.negSucc 279246,
    Int.negSucc 162955, Int.ofNat 93210, Int.ofNat 89144, Int.negSucc 22833, Int.negSucc 37881, Int.ofNat 4238, Int.ofNat 8834, Int.ofNat 6279,
    Int.ofNat 7675, Int.negSucc 1053, Int.negSucc 3520, Int.negSucc 917, Int.negSucc 662, Int.negSucc 193, Int.negSucc 249, Int.negSucc 649,
    Int.negSucc 353, Int.negSucc 42, Int.ofNat 106, Int.ofNat 150, Int.ofNat 103, Int.ofNat 57, Int.ofNat 25, Int.ofNat 9,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5310983622610, Int.negSucc 8138634915360, Int.ofNat 2309107181070, Int.ofNat 3303384698076, Int.negSucc 5884334482139, Int.ofNat 5089542877754, Int.negSucc 2601429290754, Int.ofNat 388512545756,
    Int.ofNat 625751842830, Int.negSucc 648454468831, Int.ofNat 311404795851, Int.negSucc 48904130450, Int.negSucc 43108826342, Int.ofNat 39687603087, Int.negSucc 17698344162, Int.ofNat 5026959859,
    Int.negSucc 954725163, Int.ofNat 135320108, Int.negSucc 25693076, Int.ofNat 6796229, Int.ofNat 3256672, Int.negSucc 3891981, Int.negSucc 290350, Int.ofNat 1931908,
    Int.negSucc 837355, Int.negSucc 393329, Int.ofNat 428964, Int.negSucc 301218, Int.ofNat 81058, Int.negSucc 140162, Int.ofNat 114542, Int.ofNat 406037,
    Int.negSucc 273989, Int.ofNat 29384, Int.ofNat 287291, Int.negSucc 483715, Int.negSucc 279901, Int.ofNat 501804, Int.ofNat 222280, Int.negSucc 286246,
    Int.negSucc 155268, Int.ofNat 97462, Int.ofNat 86840, Int.negSucc 24920, Int.negSucc 37364, Int.ofNat 4986, Int.ofNat 8863, Int.ofNat 6263,
    Int.ofNat 7546, Int.negSucc 1210, Int.negSucc 3515, Int.negSucc 888, Int.negSucc 642, Int.negSucc 188, Int.negSucc 259, Int.negSucc 647,
    Int.negSucc 346, Int.negSucc 36, Int.ofNat 109, Int.ofNat 150, Int.ofNat 102, Int.ofNat 56, Int.ofNat 24, Int.ofNat 9,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7756003749938, Int.negSucc 14948089950092, Int.ofNat 13095461315242, Int.negSucc 9843461706225, Int.ofNat 5736390349796, Int.negSucc 1951550057571, Int.negSucc 446003578920, Int.ofNat 1209810564721,
    Int.negSucc 906707847756, Int.ofNat 329644906619, Int.ofNat 40811946670, Int.negSucc 138374536130, Int.ofNat 98071959920, Int.negSucc 41725602039, Int.ofNat 11412475122, Int.negSucc 1773879150,
    Int.ofNat 50897913, Int.ofNat 33649454, Int.negSucc 5933619, Int.ofNat 1224712, Int.negSucc 610622, Int.ofNat 361776, Int.negSucc 273436, Int.ofNat 361814,
    Int.negSucc 372155, Int.negSucc 1977, Int.ofNat 66760, Int.negSucc 287161, Int.ofNat 258359, Int.negSucc 221364, Int.ofNat 80890, Int.ofNat 450197,
    Int.negSucc 285908, Int.ofNat 18459, Int.ofNat 283071, Int.negSucc 490649, Int.negSucc 259326, Int.ofNat 515233, Int.ofNat 203777, Int.negSucc 298198,
    Int.negSucc 146102, Int.ofNat 105260, Int.ofNat 83907, Int.negSucc 28722, Int.negSucc 36598, Int.ofNat 6245, Int.ofNat 8948, Int.ofNat 6236,
    Int.ofNat 7335, Int.negSucc 1504, Int.negSucc 3508, Int.negSucc 784, Int.negSucc 650, Int.negSucc 181, Int.negSucc 256, Int.negSucc 658,
    Int.negSucc 331, Int.negSucc 24, Int.ofNat 111, Int.ofNat 150, Int.ofNat 100, Int.ofNat 54, Int.ofNat 24, Int.ofNat 8,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1757566753523, Int.ofNat 1683216421216, Int.ofNat 2480651917559, Int.negSucc 6109781891156, Int.ofNat 7095415249790, Int.negSucc 5442762693876, Int.ofNat 2733689484737, Int.negSucc 590056392703,
    Int.negSucc 361934272902, Int.ofNat 427081838430, Int.negSucc 186503834844, Int.ofNat 2602535489, Int.ofNat 52474561274, Int.negSucc 39617212444, Int.ofNat 17192662806, Int.negSucc 4916609081,
    Int.ofNat 901394414, Int.negSucc 87670593, Int.negSucc 442965, Int.ofNat 346544, Int.ofNat 1964808, Int.negSucc 761961, Int.negSucc 902176, Int.ofNat 973496,
    Int.negSucc 375375, Int.negSucc 184548, Int.ofNat 132373, Int.negSucc 225971, Int.ofNat 196557, Int.negSucc 228800, Int.ofNat 151212, Int.ofNat 415651,
    Int.negSucc 317961, Int.ofNat 58863, Int.ofNat 255494, Int.negSucc 521898, Int.negSucc 206777, Int.ofNat 537617, Int.ofNat 163498, Int.negSucc 313453,
    Int.negSucc 126887, Int.ofNat 114737, Int.ofNat 77636, Int.negSucc 33462, Int.negSucc 35003, Int.ofNat 7972, Int.ofNat 8937, Int.ofNat 6164,
    Int.ofNat 7007, Int.negSucc 1853, Int.negSucc 3463, Int.negSucc 718, Int.negSucc 615, Int.negSucc 164, Int.negSucc 282, Int.negSucc 654,
    Int.negSucc 311, Int.negSucc 12, Int.ofNat 117, Int.ofNat 150, Int.ofNat 97, Int.ofNat 52, Int.ofNat 22, Int.ofNat 8,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8983834031719, Int.ofNat 17167433893087, Int.negSucc 14711999424372, Int.ofNat 10724881682764, Int.negSucc 5955472227534, Int.ofNat 1683898051234, Int.ofNat 991758263970, Int.negSucc 1823261215460,
    Int.ofNat 1416332543059, Int.negSucc 652035690396, Int.ofNat 109096360396, Int.ofNat 92602040478, Int.negSucc 92326161912, Int.ofNat 43092874165, Int.negSucc 11619064700, Int.ofNat 1336974350,
    Int.ofNat 184002438, Int.negSucc 67459155, Int.negSucc 8922836, Int.ofNat 6250662, Int.ofNat 4712786, Int.negSucc 4592840, Int.negSucc 631149, Int.ofNat 2251283,
    Int.negSucc 860865, Int.negSucc 446492, Int.ofNat 393339, Int.negSucc 196962, Int.ofNat 56253, Int.negSucc 192784, Int.ofNat 255321, Int.ofNat 342137,
    Int.negSucc 354103, Int.ofNat 122154, Int.ofNat 210799, Int.negSucc 561161, Int.negSucc 131558, Int.ofNat 561548, Int.ofNat 106874, Int.negSucc 329362,
    Int.negSucc 99610, Int.ofNat 125216, Int.ofNat 68403, Int.negSucc 39009, Int.negSucc 32526, Int.ofNat 10089, Int.ofNat 8828, Int.ofNat 6041,
    Int.ofNat 6555, Int.negSucc 2253, Int.negSucc 3382, Int.negSucc 657, Int.negSucc 557, Int.negSucc 144, Int.negSucc 324, Int.negSucc 642,
    Int.negSucc 285, Int.negSucc 0, Int.ofNat 126, Int.ofNat 148, Int.ofNat 93, Int.ofNat 49, Int.ofNat 20, Int.ofNat 7,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1027158023283, Int.ofNat 3383194166159, Int.negSucc 6374007056772, Int.ofNat 8830538058023, Int.negSucc 9032737388181, Int.ofNat 6879044084673, Int.negSucc 3672108045257, Int.ofNat 964358242048,
    Int.ofNat 453950346551, Int.negSucc 733194441173, Int.ofNat 473100728653, Int.negSucc 171575664054, Int.ofNat 15587553959, Int.ofNat 21389570741, Int.negSucc 14190133556, Int.ofNat 4497647108,
    Int.negSucc 711039543, Int.ofNat 10557437, Int.ofNat 6784806, Int.ofNat 6161336, Int.negSucc 1335775, Int.negSucc 2300639, Int.ofNat 966225, Int.ofNat 886142,
    Int.negSucc 994938, Int.ofNat 82802, Int.ofNat 177259, Int.negSucc 279669, Int.ofNat 202249, Int.negSucc 206259, Int.ofNat 240613, Int.ofNat 324486,
    Int.negSucc 356575, Int.ofNat 141336, Int.ofNat 160060, Int.negSucc 569548, Int.negSucc 54052, Int.ofNat 569294, Int.ofNat 47370, Int.negSucc 339748,
    Int.negSucc 70022, Int.ofNat 135161, Int.ofNat 57790, Int.negSucc 45070, Int.negSucc 29316, Int.ofNat 12453, Int.ofNat 8589, Int.ofNat 5904,
    Int.ofNat 6045, Int.negSucc 2784, Int.negSucc 3292, Int.negSucc 483, Int.negSucc 542, Int.negSucc 142, Int.negSucc 339, Int.negSucc 643,
    Int.negSucc 255, Int.ofNat 21, Int.ofNat 131, Int.ofNat 146, Int.ofNat 89, Int.ofNat 46, Int.ofNat 19, Int.ofNat 6,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9131949918800, Int.negSucc 17442023264195, Int.ofNat 14801732016571, Int.negSucc 10308179138934, Int.ofNat 4838299480004, Int.negSucc 77122936324, Int.negSucc 2556755965000, Int.ofNat 2872473372491,
    Int.negSucc 1826206649749, Int.ofNat 622115070389, Int.ofNat 73561077548, Int.negSucc 245197618623, Int.ofNat 168694848400, Int.negSucc 67676594622, Int.ofNat 15812608572, Int.negSucc 1135437203,
    Int.negSucc 449204724, Int.ofNat 100929123, Int.ofNat 13855512, Int.negSucc 6818972, Int.negSucc 1001681, Int.ofNat 1802663, Int.negSucc 553128, Int.negSucc 131642,
    Int.negSucc 189564, Int.ofNat 172228, Int.negSucc 171634, Int.negSucc 105800, Int.ofNat 274550, Int.negSucc 311750, Int.ofNat 303541, Int.ofNat 309666,
    Int.negSucc 394740, Int.ofNat 175144, Int.ofNat 110362, Int.negSucc 582773, Int.ofNat 37572, Int.ofNat 574870, Int.negSucc 26040, Int.negSucc 347873,
    Int.negSucc 32069, Int.ofNat 144593, Int.ofNat 43410, Int.negSucc 51311, Int.negSucc 24773, Int.ofNat 15030, Int.ofNat 8136, Int.ofNat 5698,
    Int.ofNat 5370, Int.negSucc 3335, Int.negSucc 3103, Int.negSucc 333, Int.negSucc 524, Int.negSucc 123, Int.negSucc 373, Int.negSucc 637,
    Int.negSucc 214, Int.ofNat 42, Int.ofNat 138, Int.ofNat 144, Int.ofNat 84, Int.ofNat 42, Int.ofNat 17, Int.ofNat 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p1 : List (List Int) := [
  [
    Int.ofNat 2334301026120, Int.negSucc 5574592689935, Int.ofNat 7541955286382, Int.negSucc 8930127129839, Int.ofNat 8497102410514, Int.negSucc 6261489472199, Int.ofNat 3310796782480, Int.negSucc 891610984432,
    Int.negSucc 378262566184, Int.ofNat 644681568397, Int.negSucc 424167797503, Int.ofNat 154320090908, Int.negSucc 10468006802, Int.negSucc 23522707355, Int.ofNat 14898400466, Int.negSucc 4258428828,
    Int.ofNat 318412376, Int.ofNat 173849740, Int.negSucc 51541059, Int.negSucc 1188752, Int.ofNat 8959621, Int.negSucc 4646330, Int.negSucc 1621419, Int.ofNat 2509240,
    Int.negSucc 665155, Int.negSucc 517464, Int.ofNat 264925, Int.ofNat 23761, Int.negSucc 15193, Int.negSucc 231466, Int.ofNat 478998, Int.ofNat 150391,
    Int.negSucc 424453, Int.ofNat 272611, Int.ofNat 14161, Int.negSucc 600894, Int.ofNat 172007, Int.ofNat 564982, Int.negSucc 125804, Int.negSucc 343323,
    Int.ofNat 18582, Int.ofNat 148466, Int.ofNat 23947, Int.negSucc 55998, Int.negSucc 18503, Int.ofNat 17465, Int.ofNat 7294, Int.ofNat 5414,
    Int.ofNat 4582, Int.negSucc 3837, Int.negSucc 2851, Int.negSucc 231, Int.negSucc 457, Int.negSucc 114, Int.negSucc 435, Int.negSucc 605,
    Int.negSucc 171, Int.ofNat 59, Int.ofNat 147, Int.ofNat 139, Int.ofNat 77, Int.ofNat 39, Int.ofNat 14, Int.ofNat 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7100894046397, Int.ofNat 13635843174187, Int.negSucc 11755854786907, Int.ofNat 8411457959542, Int.negSucc 4149111238707, Int.ofNat 236545240444, Int.ofNat 2118353789639, Int.negSucc 2589652073295,
    Int.ofNat 1815251656569, Int.negSucc 767454067806, Int.ofNat 79162448159, Int.ofNat 151833553506, Int.negSucc 127993904127, Int.ofNat 53064401929, Int.negSucc 10664229350, Int.negSucc 541847586,
    Int.ofNat 715765249, Int.ofNat 4249952, Int.negSucc 91824223, Int.ofNat 28807313, Int.ofNat 282502, Int.negSucc 6102246, Int.ofNat 2334442, Int.ofNat 1431433,
    Int.negSucc 1602560, Int.ofNat 156900, Int.ofNat 247054, Int.negSucc 145110, Int.ofNat 70163, Int.negSucc 156481, Int.ofNat 461861, Int.ofNat 50860,
    Int.negSucc 383404, Int.ofNat 301071, Int.negSucc 91213, Int.negSucc 557493, Int.ofNat 297941, Int.ofNat 514398, Int.negSucc 219467, Int.negSucc 318979,
    Int.ofNat 68022, Int.ofNat 145375, Int.ofNat 3561, Int.negSucc 58809, Int.negSucc 11250, Int.ofNat 19451, Int.ofNat 6195, Int.ofNat 5146,
    Int.ofNat 3689, Int.negSucc 4372, Int.negSucc 2530, Int.negSucc 52, Int.negSucc 441, Int.negSucc 123, Int.negSucc 472, Int.negSucc 579,
    Int.negSucc 122, Int.ofNat 82, Int.ofNat 152, Int.ofNat 133, Int.ofNat 71, Int.ofNat 34, Int.ofNat 12, Int.ofNat 4,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1456112887687, Int.ofNat 3550403890843, Int.negSucc 5061925606966, Int.ofNat 6462185111256, Int.negSucc 6763420230809, Int.ofNat 5595739229215, Int.negSucc 3437948019943, Int.ofNat 1254894213390,
    Int.ofNat 169647092622, Int.negSucc 656701628097, Int.ofNat 537394220176, Int.negSucc 255203196844, Int.ofNat 63978599628, Int.ofNat 3262676274, Int.negSucc 8322192942, Int.ofNat 1922489256,
    Int.ofNat 483453631, Int.negSucc 300640271, Int.negSucc 3182605, Int.ofNat 36914894, Int.negSucc 12613180, Int.ofNat 2040760, Int.ofNat 1137666, Int.negSucc 1072761,
    Int.negSucc 331528, Int.ofNat 531647, Int.negSucc 318154, Int.ofNat 47838, Int.ofNat 181820, Int.negSucc 241376, Int.ofNat 486812, Int.negSucc 9074,
    Int.negSucc 365123, Int.ofNat 311809, Int.negSucc 183082, Int.negSucc 487541, Int.ofNat 415502, Int.ofNat 437304, Int.negSucc 310569, Int.negSucc 277841,
    Int.ofNat 118678, Int.ofNat 134880, Int.negSucc 18858, Int.negSucc 59057, Int.negSucc 2712, Int.ofNat 20800, Int.ofNat 4744, Int.ofNat 4835,
    Int.ofNat 2700, Int.negSucc 4847, Int.negSucc 2116, Int.ofNat 130, Int.negSucc 453, Int.negSucc 136, Int.negSucc 503, Int.negSucc 547,
    Int.negSucc 67, Int.ofNat 105, Int.ofNat 154, Int.ofNat 126, Int.ofNat 63, Int.ofNat 29, Int.ofNat 10, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5472485457420, Int.negSucc 10594173231742, Int.ofNat 9278326780456, Int.negSucc 6659562387305, Int.ofNat 3102455944246, Int.ofNat 234764086632, Int.negSucc 2188165935936, Int.ofNat 2439040371322,
    Int.negSucc 1602632111115, Int.ofNat 596651100146, Int.ofNat 14623303585, Int.negSucc 184165095399, Int.ofNat 130643516845, Int.negSucc 48943641115, Int.ofNat 8381719201, Int.ofNat 658613328,
    Int.negSucc 223646112, Int.negSucc 282596028, Int.ofNat 121772966, Int.ofNat 6811791, Int.negSucc 12312370, Int.ofNat 2559821, Int.negSucc 2146390, Int.ofNat 1190069,
    Int.ofNat 20727, Int.negSucc 312351, Int.negSucc 91690, Int.ofNat 313111, Int.negSucc 86262, Int.negSucc 171492, Int.ofNat 607625, Int.negSucc 187709,
    Int.negSucc 331686, Int.ofNat 358157, Int.negSucc 296989, Int.negSucc 398382, Int.ofNat 540415, Int.ofNat 327188, Int.negSucc 402575, Int.negSucc 213065,
    Int.ofNat 170372, Int.ofNat 112919, Int.negSucc 42795, Int.negSucc 54980, Int.ofNat 6834, Int.ofNat 21017, Int.ofNat 2968, Int.ofNat 4543,
    Int.ofNat 1559, Int.negSucc 5159, Int.negSucc 1569, Int.ofNat 205, Int.negSucc 439, Int.negSucc 141, Int.negSucc 562, Int.negSucc 487,
    Int.negSucc 9, Int.ofNat 120, Int.ofNat 157, Int.ofNat 116, Int.ofNat 55, Int.ofNat 26, Int.ofNat 8, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 799654393154, Int.negSucc 2021809239605, Int.ofNat 3057007860592, Int.negSucc 4104591093940, Int.ofNat 4492113184022, Int.negSucc 3879356407968, Int.ofNat 2496984493628, Int.negSucc 984470901279,
    Int.negSucc 64089484291, Int.ofNat 456460893999, Int.negSucc 392632063691, Int.ofNat 191353719749, Int.negSucc 49723092929, Int.negSucc 467822767, Int.ofNat 4239065981, Int.negSucc 139948953,
    Int.negSucc 710488455, Int.ofNat 96463358, Int.ofNat 126308085, Int.negSucc 43819335, Int.negSucc 3721978, Int.ofNat 1299373, Int.negSucc 877293, Int.ofNat 2703610,
    Int.negSucc 1407677, Int.negSucc 347676, Int.ofNat 408566, Int.ofNat 210308, Int.negSucc 295911, Int.ofNat 43498, Int.ofNat 614509, Int.negSucc 395052,
    Int.negSucc 224041, Int.ofNat 369281, Int.negSucc 419243, Int.negSucc 253241, Int.ofNat 640565, Int.ofNat 169929, Int.negSucc 471424, Int.negSucc 120102,
    Int.ofNat 211209, Int.ofNat 77953, Int.negSucc 63997, Int.negSucc 45901, Int.ofNat 16336, Int.ofNat 19763, Int.ofNat 1020, Int.ofNat 4271,
    Int.ofNat 387, Int.negSucc 5291, Int.negSucc 1004, Int.ofNat 267, Int.negSucc 426, Int.negSucc 181, Int.negSucc 603, Int.negSucc 409,
    Int.ofNat 43, Int.ofNat 134, Int.ofNat 157, Int.ofNat 105, Int.ofNat 47, Int.ofNat 22, Int.ofNat 6, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3594354086395, Int.ofNat 7034613715097, Int.negSucc 6377058196483, Int.ofNat 4911484762182, Int.negSucc 2737829795197, Int.ofNat 502412022322, Int.ofNat 1018850534101, Int.negSucc 1479335839941,
    Int.ofNat 1133950054314, Int.negSucc 533708646886, Int.ofNat 98516766134, Int.ofNat 66157390560, Int.negSucc 65025859941, Int.ofNat 25387017323, Int.negSucc 3656958786, Int.negSucc 383784281,
    Int.negSucc 299340568, Int.ofNat 336392134, Int.negSucc 4786074, Int.negSucc 68958676, Int.ofNat 13527341, Int.ofNat 5425241, Int.negSucc 173816, Int.negSucc 308496,
    Int.negSucc 1514132, Int.ofNat 948304, Int.negSucc 34162, Int.negSucc 26425, Int.negSucc 33669, Int.ofNat 149029, Int.ofNat 389514, Int.negSucc 462938,
    Int.negSucc 50708, Int.ofNat 263774, Int.negSucc 493652, Int.negSucc 30140, Int.ofNat 661063, Int.negSucc 31651, Int.negSucc 482946, Int.negSucc 4872,
    Int.ofNat 225564, Int.ofNat 32830, Int.negSucc 76955, Int.negSucc 32361, Int.ofNat 24244, Int.ofNat 16862, Int.negSucc 776, Int.ofNat 4149,
    Int.negSucc 833, Int.negSucc 5320, Int.negSucc 362, Int.ofNat 354, Int.negSucc 500, Int.negSucc 223, Int.negSucc 597, Int.negSucc 340,
    Int.ofNat 97, Int.ofNat 148, Int.ofNat 150, Int.ofNat 93, Int.ofNat 39, Int.ofNat 17, Int.ofNat 4, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 296302363577, Int.negSucc 298331714343, Int.negSucc 546019275986, Int.ofNat 1720793388248, Int.negSucc 2731113351670, Int.ofNat 3031447409232, Int.negSucc 2448392005490, Int.ofNat 1346015443256,
    Int.negSucc 327725571091, Int.negSucc 220323957990, Int.ofNat 312438885454, Int.negSucc 192081965890, Int.ofNat 69613182622, Int.negSucc 13522103514, Int.ofNat 1403984908, Int.negSucc 974291600,
    Int.ofNat 427683925, Int.ofNat 183604172, Int.negSucc 146689033, Int.negSucc 31475624, Int.ofNat 44882627, Int.negSucc 2501476, Int.negSucc 7019727, Int.ofNat 614441,
    Int.ofNat 777668, Int.ofNat 349109, Int.negSucc 582074, Int.ofNat 493034, Int.negSucc 122911, Int.ofNat 43756, Int.ofNat 378384, Int.negSucc 495279,
    Int.ofNat 19235, Int.ofNat 177676, Int.negSucc 488304, Int.ofNat 164996, Int.ofNat 613848, Int.negSucc 218741, Int.negSucc 450541, Int.ofNat 108626,
    Int.ofNat 219656, Int.negSucc 15523, Int.negSucc 83121, Int.negSucc 15670, Int.ofNat 30349, Int.ofNat 12670, Int.negSucc 2278, Int.ofNat 3942,
    Int.negSucc 2139, Int.negSucc 4984, Int.ofNat 335, Int.ofNat 248, Int.negSucc 532, Int.negSucc 242, Int.negSucc 615, Int.negSucc 242,
    Int.ofNat 149, Int.ofNat 150, Int.ofNat 143, Int.ofNat 80, Int.ofNat 31, Int.ofNat 14, Int.ofNat 3, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2377285763454, Int.negSucc 4731941316660, Int.ofNat 4497856274817, Int.negSucc 3743960853932, Int.ofNat 2399097359437, Int.negSucc 813036689036, Int.negSucc 449579735223, Int.ofNat 1014549497286,
    Int.negSucc 928536242322, Int.ofNat 538241236201, Int.negSucc 186003398277, Int.ofNat 11832969957, Int.ofNat 24558594938, Int.negSucc 12527690220, Int.ofNat 2152603348, Int.negSucc 250679756,
    Int.ofNat 450124531, Int.negSucc 106820426, Int.negSucc 168148059, Int.ofNat 77479519, Int.ofNat 41527988, Int.negSucc 36745575, Int.negSucc 567443, Int.ofNat 8142128,
    Int.negSucc 1722009, Int.negSucc 1076694, Int.ofNat 563943, Int.ofNat 481173, Int.negSucc 635787, Int.ofNat 410177, Int.ofNat 320668, Int.negSucc 695732,
    Int.ofNat 180561, Int.ofNat 113720, Int.negSucc 490077, Int.ofNat 366405, Int.ofNat 519075, Int.negSucc 412036, Int.negSucc 369442, Int.ofNat 227664,
    Int.ofNat 185830, Int.negSucc 68980, Int.negSucc 78035, Int.ofNat 4613, Int.ofNat 33075, Int.ofNat 6925, Int.negSucc 3272, Int.ofNat 3808,
    Int.negSucc 3340, Int.negSucc 4385, Int.ofNat 943, Int.ofNat 77, Int.negSucc 538, Int.negSucc 288, Int.negSucc 605, Int.negSucc 124,
    Int.ofNat 184, Int.ofNat 147, Int.ofNat 135, Int.ofNat 65, Int.ofNat 24, Int.ofNat 11, Int.ofNat 1, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p2 : List (List Int) := [
  [
    Int.negSucc 861680089168, Int.ofNat 1516779449517, Int.negSucc 855311998077, Int.negSucc 218514502730, Int.ofNat 1347907673696, Int.negSucc 1989193808840, Int.ofNat 1844511075990, Int.negSucc 1120377853252,
    Int.ofNat 325735593103, Int.ofNat 150770997442, Int.negSucc 258518717104, Int.ofNat 173152956545, Int.negSucc 70865341434, Int.ofNat 18351863065, Int.negSucc 3444563354, Int.ofNat 871932609,
    Int.negSucc 3828963, Int.negSucc 252855118, Int.ofNat 5855905, Int.ofNat 137551121, Int.negSucc 49944877, Int.negSucc 34748155, Int.ofNat 28123078, Int.negSucc 48593,
    Int.negSucc 6399314, Int.ofNat 1966509, Int.ofNat 650496, Int.negSucc 354537, Int.negSucc 203092, Int.ofNat 618118, Int.negSucc 182179, Int.negSucc 589612,
    Int.ofNat 403273, Int.negSucc 112012, Int.negSucc 377179, Int.ofNat 583928, Int.ofNat 288571, Int.negSucc 569503, Int.negSucc 197185, Int.ofNat 317887,
    Int.ofNat 107868, Int.negSucc 111055, Int.negSucc 56215, Int.ofNat 22992, Int.ofNat 30571, Int.ofNat 837, Int.negSucc 3154, Int.ofNat 3552,
    Int.negSucc 4481, Int.negSucc 3542, Int.ofNat 1457, Int.negSucc 112, Int.negSucc 590, Int.negSucc 329, Int.negSucc 539, Int.negSucc 21,
    Int.ofNat 208, Int.ofNat 145, Int.ofNat 120, Int.ofNat 51, Int.ofNat 19, Int.ofNat 7, Int.ofNat 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1370415795003, Int.ofNat 2768760570504, Int.negSucc 2753052224874, Int.ofNat 2489343896510, Int.negSucc 1869707947432, Int.ofNat 1014150520643, Int.negSucc 211523924811, Int.negSucc 281119366838,
    Int.ofNat 403862657279, Int.negSucc 290242784175, Int.ofNat 127677703414, Int.negSucc 26410589104, Int.negSucc 5317415107, Int.ofNat 5088631200, Int.negSucc 1235777484, Int.ofNat 332570580,
    Int.negSucc 197910905, Int.negSucc 138898375, Int.ofNat 198178769, Int.ofNat 7900505, Int.negSucc 103513987, Int.ofNat 36810874, Int.ofNat 23915894, Int.negSucc 20388072,
    Int.ofNat 963837, Int.ofNat 4302472, Int.negSucc 1533764, Int.negSucc 12117, Int.ofNat 166490, Int.ofNat 295231, Int.negSucc 378433, Int.negSucc 311988,
    Int.ofNat 406407, Int.negSucc 290725, Int.negSucc 139196, Int.ofNat 666859, Int.negSucc 9695, Int.negSucc 611358, Int.ofNat 12001, Int.ofNat 345719,
    Int.ofNat 11159, Int.negSucc 130263, Int.negSucc 25590, Int.ofNat 36036, Int.ofNat 24345, Int.negSucc 4552, Int.negSucc 2268, Int.ofNat 2993,
    Int.negSucc 5381, Int.negSucc 2433, Int.ofNat 1819, Int.negSucc 401, Int.negSucc 621, Int.negSucc 338, Int.negSucc 456, Int.ofNat 76,
    Int.ofNat 221, Int.ofNat 135, Int.ofNat 102, Int.ofNat 39, Int.ofNat 14, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 853430698693, Int.negSucc 1613478741991, Int.ofNat 1277114385533, Int.negSucc 638738938126, Int.negSucc 178829233832, Int.ofNat 863975329929, Int.negSucc 1133572277152, Int.ofNat 955062750082,
    Int.negSucc 547828562543, Int.ofNat 182916954248, Int.ofNat 6018278025, Int.negSucc 46753613341, Int.ofNat 28166720035, Int.negSucc 9022586231, Int.ofNat 1844285770, Int.negSucc 286946403,
    Int.negSucc 148932235, Int.ofNat 118300950, Int.ofNat 121402366, Int.negSucc 145475583, Int.negSucc 1749449, Int.ofNat 67165043, Int.negSucc 25148352, Int.negSucc 13948838,
    Int.ofNat 12838845, Int.negSucc 1118248, Int.negSucc 2039265, Int.ofNat 1056080, Int.negSucc 301440, Int.ofNat 289146, Int.negSucc 365117, Int.negSucc 220251,
    Int.ofNat 360941, Int.negSucc 329801, Int.ofNat 97648, Int.ofNat 602436, Int.negSucc 295812, Int.negSucc 536259, Int.ofNat 216724, Int.ofNat 308458,
    Int.negSucc 88022, Int.negSucc 123847, Int.ofNat 9543, Int.ofNat 42008, Int.ofNat 14877, Int.negSucc 8566, Int.negSucc 545, Int.ofNat 2048,
    Int.negSucc 6037, Int.negSucc 1030, Int.ofNat 1959, Int.negSucc 833, Int.negSucc 550, Int.negSucc 323, Int.negSucc 383, Int.ofNat 186,
    Int.ofNat 217, Int.ofNat 115, Int.ofNat 89, Int.ofNat 26, Int.ofNat 9, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 278891500402, Int.negSucc 649991549364, Int.ofNat 930033003088, Int.negSucc 1323084558376, Int.ofNat 1589617152498, Int.negSucc 1465884211320, Int.ofNat 926793495542, Int.negSucc 246948181214,
    Int.negSucc 233459281322, Int.ofNat 377372330792, Int.negSucc 288163548213, Int.ofNat 144828251029, Int.negSucc 50308645475, Int.ofNat 12246735865, Int.negSucc 2232975219, Int.ofNat 286637605,
    Int.negSucc 73366549, Int.ofNat 191652000, Int.negSucc 111201989, Int.negSucc 74808327, Int.ofNat 98056027, Int.negSucc 4111777, Int.negSucc 39862693, Int.ofNat 15940166,
    Int.ofNat 7824679, Int.negSucc 7392475, Int.ofNat 1112567, Int.ofNat 905127, Int.negSucc 636784, Int.ofNat 520465, Int.negSucc 638864, Int.negSucc 35065,
    Int.ofNat 378786, Int.negSucc 369757, Int.ofNat 301582, Int.ofNat 441851, Int.negSucc 537825, Int.negSucc 357118, Int.ofNat 390194, Int.ofNat 205502,
    Int.negSucc 175133, Int.negSucc 88377, Int.ofNat 43677, Int.ofNat 38284, Int.ofNat 3829, Int.negSucc 10190, Int.ofNat 1488, Int.ofNat 633,
    Int.negSucc 6057, Int.ofNat 401, Int.ofNat 1684, Int.negSucc 1128, Int.negSucc 448, Int.negSucc 343, Int.negSucc 242, Int.ofNat 265,
    Int.ofNat 187, Int.ofNat 104, Int.ofNat 71, Int.ofNat 15, Int.ofNat 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1070368872503, Int.ofNat 2075848149852, Int.negSucc 1778193136529, Int.ofNat 1108791742249, Int.negSucc 177796357082, Int.negSucc 636201450660, Int.ofNat 982902226613, Int.negSucc 825477608068,
    Int.ofNat 423731120439, Int.negSucc 79186965796, Int.negSucc 75862048499, Int.ofNat 84620797138, Int.negSucc 44859501039, Int.ofNat 14784429379, Int.negSucc 3143146985, Int.ofNat 399585746,
    Int.ofNat 70016631, Int.negSucc 11667263, Int.negSucc 130931574, Int.ofNat 91601896, Int.ofNat 32964280, Int.negSucc 58441349, Int.ofNat 5886263, Int.ofNat 21693620,
    Int.negSucc 8879696, Int.negSucc 4106804, Int.ofNat 4104018, Int.negSucc 847574, Int.negSucc 218944, Int.ofNat 404288, Int.negSucc 918769, Int.ofNat 423461,
    Int.ofNat 247296, Int.negSucc 412326, Int.ofNat 515795, Int.ofNat 175811, Int.negSucc 703083, Int.negSucc 74983, Int.ofNat 493110, Int.ofNat 39003,
    Int.negSucc 226818, Int.negSucc 23993, Int.ofNat 67296, Int.ofNat 24163, Int.negSucc 6168, Int.negSucc 9066, Int.ofNat 3464, Int.negSucc 1063,
    Int.negSucc 5609, Int.ofNat 1663, Int.ofNat 1228, Int.negSucc 1353, Int.negSucc 373, Int.negSucc 298, Int.negSucc 86, Int.ofNat 296,
    Int.ofNat 158, Int.ofNat 91, Int.ofNat 51, Int.ofNat 9, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 106933143402, Int.ofNat 269571178915, Int.negSucc 429060800317, Int.ofNat 643511126609, Int.negSucc 800847568003, Int.ofNat 783775016865, Int.negSucc 571766171400, Int.ofNat 270483598711,
    Int.negSucc 26391171621, Int.negSucc 84471150845, Int.ofNat 86435312868, Int.negSucc 47999320056, Int.ofNat 17068223312, Int.negSucc 3898147080, Int.ofNat 584248273, Int.negSucc 80111827,
    Int.ofNat 98483355, Int.negSucc 154590548, Int.ofNat 56651439, Int.ofNat 74355181, Int.negSucc 67650036, Int.negSucc 11439487, Int.ofNat 33294661, Int.negSucc 3469407,
    Int.negSucc 12118880, Int.ofNat 4379337, Int.ofNat 2919119, Int.negSucc 2386723, Int.ofNat 390884, Int.ofNat 1677, Int.negSucc 610721, Int.ofNat 709758,
    Int.negSucc 143308, Int.negSucc 192701, Int.ofNat 620274, Int.negSucc 256601, Int.negSucc 648464, Int.ofNat 285117, Int.ofNat 432826, Int.negSucc 159810,
    Int.negSucc 199586, Int.ofNat 53545, Int.ofNat 64730, Int.ofNat 3961, Int.negSucc 10665, Int.negSucc 5439, Int.ofNat 4291, Int.negSucc 3180,
    Int.negSucc 4462, Int.ofNat 2854, Int.ofNat 441, Int.negSucc 1573, Int.negSucc 146, Int.negSucc 238, Int.ofNat 20, Int.ofNat 324,
    Int.ofNat 119, Int.ofNat 72, Int.ofNat 37, Int.ofNat 3, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 378675357102, Int.negSucc 770249879463, Int.ofNat 798400365511, Int.negSucc 796631778797, Int.ofNat 689280843629, Int.negSucc 437376627174, Int.ofNat 106225272108, Int.ofNat 165133951901,
    Int.negSucc 276407745334, Int.ofNat 239047627311, Int.negSucc 140587316144, Int.ofNat 58685332354, Int.negSucc 17334353749, Int.ofNat 3731389594, Int.negSucc 756951980, Int.ofNat 249648613,
    Int.negSucc 116709196, Int.negSucc 18917481, Int.ofNat 111514437, Int.negSucc 60726683, Int.negSucc 33087187, Int.ofNat 40133449, Int.ofNat 4409234, Int.negSucc 16240608,
    Int.negSucc 486833, Int.ofNat 7291962, Int.negSucc 1056651, Int.negSucc 2823371, Int.ofNat 1252766, Int.negSucc 31376, Int.negSucc 338482, Int.ofNat 529306,
    Int.negSucc 287529, Int.ofNat 151204, Int.ofNat 387466, Int.negSucc 583923, Int.negSucc 323003, Int.ofNat 516269, Int.ofNat 215547, Int.negSucc 284938,
    Int.negSucc 103452, Int.ofNat 104271, Int.ofNat 39514, Int.negSucc 11053, Int.negSucc 9636, Int.negSucc 2147, Int.ofNat 3667, Int.negSucc 4674,
    Int.negSucc 2588, Int.ofNat 3390, Int.negSucc 593, Int.negSucc 1476, Int.ofNat 86, Int.negSucc 219, Int.ofNat 148, Int.ofNat 317,
    Int.ofNat 69, Int.ofNat 61, Int.ofNat 24, Int.negSucc 1, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 452755469804, Int.ofNat 850431484644, Int.negSucc 618042592697, Int.ofNat 134885088656, Int.ofNat 476601195480, Int.negSucc 917520892328, Int.ofNat 962973674370, Int.negSucc 659013943592,
    Int.ofNat 256270370562, Int.ofNat 18585413658, Int.negSucc 107597175493, Int.ofNat 84578384690, Int.negSucc 39251611078, Int.ofNat 12007633026, Int.negSucc 2506940411, Int.ofNat 446590086,
    Int.negSucc 165309232, Int.ofNat 117581023, Int.negSucc 23888615, Int.negSucc 59030042, Int.ofNat 42567929, Int.ofNat 11519767, Int.negSucc 17124845, Int.negSucc 4390095,
    Int.ofNat 6638119, Int.ofNat 4038256, Int.negSucc 5213588, Int.negSucc 1046676, Int.ofNat 2869230, Int.negSucc 932254, Int.negSucc 503168, Int.ofNat 696505,
    Int.negSucc 221270, Int.ofNat 194811, Int.ofNat 67229, Int.negSucc 621136, Int.ofNat 43931, Int.ofNat 549046, Int.negSucc 30711, Int.negSucc 312835,
    Int.ofNat 10890, Int.ofNat 121144, Int.ofNat 6154, Int.negSucc 19297, Int.negSucc 6146, Int.ofNat 626, Int.ofNat 2490, Int.negSucc 5524,
    Int.negSucc 534, Int.ofNat 3244, Int.negSucc 1569, Int.negSucc 1098, Int.ofNat 222, Int.negSucc 186, Int.ofNat 284, Int.ofNat 253,
    Int.ofNat 28, Int.ofNat 60, Int.ofNat 7, Int.negSucc 1, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p3 : List (List Int) := [
  [
    Int.negSucc 273652596883, Int.ofNat 578882330829, Int.negSucc 653098909176, Int.ofNat 703354720633, Int.negSucc 637365123401, Int.ofNat 412247381727, Int.negSucc 97258666233, Int.negSucc 164776718965,
    Int.ofNat 272120972953, Int.negSucc 234785187850, Int.ofNat 137892246851, Int.negSucc 57257148020, Int.ofNat 16548359660, Int.negSucc 3323752197, Int.ofNat 592294291, Int.negSucc 167341940,
    Int.ofNat 54332515, Int.ofNat 26201555, Int.negSucc 72279705, Int.ofNat 38549509, Int.ofNat 17382931, Int.negSucc 20964265, Int.negSucc 1320092, Int.ofNat 2881751,
    Int.ofNat 5792805, Int.negSucc 2095634, Int.negSucc 5810195, Int.ofNat 3967209, Int.ofNat 1641417, Int.negSucc 2860429, Int.ofNat 770859, Int.ofNat 863359,
    Int.negSucc 602632, Int.ofNat 262138, Int.negSucc 161008, Int.negSucc 537604, Int.ofNat 406055, Int.ofNat 435155, Int.negSucc 291068, Int.negSucc 245242,
    Int.ofNat 138264, Int.ofNat 97053, Int.negSucc 34897, Int.negSucc 16862, Int.ofNat 808, Int.ofNat 1836, Int.ofNat 202, Int.negSucc 5488,
    Int.ofNat 1566, Int.ofNat 2467, Int.negSucc 2304, Int.negSucc 617, Int.ofNat 327, Int.negSucc 106, Int.ofNat 338, Int.ofNat 176,
    Int.ofNat 11, Int.ofNat 48, Int.negSucc 2, Int.ofNat 0, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 441307741700, Int.negSucc 843589706673, Int.ofNat 678344467150, Int.negSucc 332151598951, Int.negSucc 114046763424, Int.ofNat 455082669204, Int.negSucc 532810786208, Int.ofNat 371267156091,
    Int.negSucc 133502416345, Int.negSucc 30415398533, Int.ofNat 79764077623, Int.negSucc 59978254857, Int.ofNat 27755735594, Int.negSucc 8586255761, Int.ofNat 1810147993, Int.negSucc 309458438,
    Int.ofNat 101084712, Int.negSucc 72459044, Int.ofNat 21726098, Int.ofNat 31226150, Int.negSucc 30017102, Int.ofNat 1926022, Int.ofNat 5114704, Int.ofNat 665852,
    Int.ofNat 2872581, Int.negSucc 7231776, Int.ofNat 818328, Int.ofNat 5603086, Int.negSucc 3497699, Int.negSucc 1476731, Int.ofNat 2675023, Int.negSucc 504441,
    Int.negSucc 695210, Int.ofNat 561846, Int.negSucc 511034, Int.negSucc 227927, Int.ofNat 699514, Int.ofNat 80952, Int.negSucc 460147, Int.negSucc 37591,
    Int.ofNat 214407, Int.ofNat 15290, Int.negSucc 58338, Int.ofNat 1954, Int.ofNat 4420, Int.negSucc 446, Int.negSucc 1545, Int.negSucc 4133,
    Int.ofNat 3124, Int.ofNat 1129, Int.negSucc 2699, Int.negSucc 10, Int.ofNat 408, Int.negSucc 74, Int.ofNat 346, Int.ofNat 114,
    Int.negSucc 6, Int.ofNat 38, Int.negSucc 6, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62101062855, Int.negSucc 143034552324, Int.ofNat 205169241001, Int.negSucc 305141886360, Int.ofNat 396851731609, Int.negSucc 413626597730, Int.ofNat 327650720764, Int.negSucc 180321302087,
    Int.ofNat 46876710989, Int.ofNat 24557115019, Int.negSucc 37554048599, Int.ofNat 23910939553, Int.negSucc 9606758190, Int.ofNat 2616842098, Int.negSucc 556912300, Int.ofNat 152518572,
    Int.negSucc 60394559, Int.negSucc 1694765, Int.ofNat 45239886, Int.negSucc 36184257, Int.negSucc 1054470, Int.ofNat 15449667, Int.negSucc 7582027, Int.ofNat 3592240,
    Int.negSucc 2726532, Int.negSucc 4115656, Int.ofNat 6989849, Int.negSucc 876375, Int.negSucc 4555257, Int.ofNat 2965770, Int.ofNat 1311400, Int.negSucc 1980893,
    Int.ofNat 382926, Int.ofNat 373726, Int.negSucc 773306, Int.ofNat 373423, Int.ofNat 602162, Int.negSucc 376153, Int.negSucc 346930, Int.ofNat 198403,
    Int.ofNat 158864, Int.negSucc 72333, Int.negSucc 38664, Int.ofNat 20498, Int.negSucc 1171, Int.negSucc 2374, Int.negSucc 1525, Int.negSucc 2330,
    Int.ofNat 3778, Int.negSucc 598, Int.negSucc 2545, Int.ofNat 744, Int.ofNat 265, Int.negSucc 49, Int.ofNat 373, Int.ofNat 22,
    Int.negSucc 8, Int.ofNat 36, Int.negSucc 12, Int.ofNat 2, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 48842729633, Int.ofNat 120160893600, Int.negSucc 193678290913, Int.ofNat 299198426003, Int.negSucc 354885770360, Int.ofNat 274311826926, Int.negSucc 67909636850, Int.negSucc 148316261391,
    Int.ofNat 257360966959, Int.negSucc 236948008293, Int.ofNat 150255421675, Int.negSucc 69215625976, Int.ofNat 23375294725, Int.negSucc 5840660385, Int.ofNat 1139475679, Int.negSucc 173388907,
    Int.negSucc 19597794, Int.ofNat 54974014, Int.negSucc 29305324, Int.negSucc 14889990, Int.ofNat 28370728, Int.negSucc 10763746, Int.negSucc 2953865, Int.ofNat 4668210,
    Int.negSucc 6313528, Int.ofNat 4459951, Int.ofNat 2764290, Int.negSucc 5793075, Int.ofNat 1217470, Int.ofNat 3435551, Int.negSucc 2107939, Int.negSucc 932349,
    Int.ofNat 1291807, Int.negSucc 526404, Int.negSucc 436459, Int.ofNat 842685, Int.ofNat 77960, Int.negSucc 583604, Int.negSucc 20180, Int.ofNat 288798,
    Int.ofNat 18913, Int.negSucc 103290, Int.ofNat 4660, Int.ofNat 22685, Int.negSucc 10138, Int.negSucc 1022, Int.negSucc 801, Int.negSucc 784,
    Int.ofNat 3335, Int.negSucc 2137, Int.negSucc 1670, Int.ofNat 1214, Int.negSucc 12, Int.ofNat 71, Int.ofNat 329, Int.negSucc 63,
    Int.ofNat 15, Int.ofNat 25, Int.negSucc 17, Int.ofNat 6, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 410145606309, Int.negSucc 772540972030, Int.ofNat 561396430381, Int.negSucc 115994810640, Int.negSucc 434678299130, Int.ofNat 797233837398, Int.negSucc 775856805275, Int.ofNat 451255438855,
    Int.negSucc 82304363348, Int.negSucc 129871687390, Int.ofNat 161856740784, Int.negSucc 104690927251, Int.ofNat 45085692508, Int.negSucc 13491016813, Int.ofNat 2886155043, Int.negSucc 519209267,
    Int.ofNat 106952504, Int.negSucc 4893207, Int.negSucc 37560481, Int.ofNat 33845216, Int.negSucc 2173677, Int.negSucc 14980883, Int.ofNat 9839833, Int.negSucc 3714718,
    Int.negSucc 153795, Int.ofNat 4910425, Int.negSucc 4832344, Int.negSucc 868497, Int.ofNat 4268955, Int.negSucc 1076566, Int.negSucc 2225364, Int.ofNat 1300303,
    Int.ofNat 432632, Int.negSucc 1043104, Int.ofNat 453357, Int.ofNat 687183, Int.negSucc 513546, Int.negSucc 380155, Int.ofNat 281831, Int.ofNat 190617,
    Int.negSucc 104921, Int.negSucc 68600, Int.ofNat 40489, Int.ofNat 8144, Int.negSucc 15263, Int.ofNat 3296, Int.negSucc 660, Int.negSucc 33,
    Int.ofNat 2231, Int.negSucc 2863, Int.negSucc 512, Int.ofNat 1218, Int.negSucc 186, Int.ofNat 210, Int.ofNat 189, Int.negSucc 85,
    Int.ofNat 43, Int.negSucc 0, Int.negSucc 8, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 275108256742, Int.negSucc 553813364122, Int.ofNat 530017634854, Int.negSucc 416672425164, Int.ofNat 203475673157, Int.ofNat 37325821351, Int.negSucc 202711873149, Int.ofNat 239839698201,
    Int.negSucc 177419054451, Int.ofNat 86993656175, Int.negSucc 23061037246, Int.negSucc 2647322231, Int.ofNat 5601298979, Int.negSucc 2594982384, Int.ofNat 655369297, Int.negSucc 126822986,
    Int.ofNat 52029868, Int.negSucc 35774247, Int.ofNat 13921451, Int.ofNat 11705512, Int.negSucc 19846146, Int.ofNat 8872436, Int.ofNat 831416, Int.negSucc 4465919,
    Int.ofNat 6051017, Int.negSucc 3408729, Int.negSucc 2449903, Int.ofNat 4513751, Int.negSucc 205084, Int.negSucc 2797586, Int.ofNat 742923, Int.ofNat 1249948,
    Int.negSucc 963786, Int.negSucc 342070, Int.ofNat 1010083, Int.negSucc 25344, Int.negSucc 727040, Int.ofNat 63433, Int.ofNat 378299, Int.negSucc 7234,
    Int.negSucc 151050, Int.ofNat 1718, Int.ofNat 51322, Int.negSucc 14265, Int.negSucc 12424, Int.ofNat 7776, Int.negSucc 2168, Int.ofNat 633,
    Int.ofNat 1165, Int.negSucc 3101, Int.ofNat 555, Int.ofNat 1101, Int.negSucc 338, Int.ofNat 250, Int.ofNat 101, Int.negSucc 79,
    Int.ofNat 44, Int.negSucc 9, Int.negSucc 2, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 104677124827, Int.ofNat 195975371330, Int.negSucc 147873089078, Int.ofNat 58774965012, Int.ofNat 48619295458, Int.negSucc 127184305894, Int.ofNat 142485710908, Int.negSucc 101433352066,
    Int.ofNat 42219930260, Int.negSucc 146652198, Int.negSucc 14591315997, Int.ofNat 12132342813, Int.negSucc 5774860602, Int.ofNat 1807107353, Int.negSucc 391010575, Int.ofNat 70251032,
    Int.negSucc 15846807, Int.ofNat 93714, Int.ofNat 13793596, Int.negSucc 17698441, Int.ofNat 5329396, Int.ofNat 7138362, Int.negSucc 9585664, Int.ofNat 5895289,
    Int.negSucc 23422, Int.negSucc 4814528, Int.ofNat 4596267, Int.ofNat 683915, Int.negSucc 3166506, Int.ofNat 347539, Int.ofNat 1441510, Int.negSucc 411709,
    Int.negSucc 898342, Int.ofNat 686816, Int.ofNat 706353, Int.negSucc 743951, Int.negSucc 450361, Int.ofNat 491181, Int.ofNat 233800, Int.negSucc 210680,
    Int.negSucc 99516, Int.ofNat 78462, Int.ofNat 29284, Int.negSucc 35483, Int.negSucc 1308, Int.ofNat 9907, Int.negSucc 4222, Int.ofNat 1462,
    Int.negSucc 326, Int.negSucc 2693, Int.ofNat 1720, Int.ofNat 619, Int.negSucc 524, Int.ofNat 386, Int.ofNat 11, Int.negSucc 92,
    Int.ofNat 63, Int.negSucc 19, Int.negSucc 0, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56786878848, Int.negSucc 100033456379, Int.ofNat 38344493468, Int.ofNat 93330639409, Int.negSucc 254106306402, Int.ofNat 351188490601, Int.negSucc 322803017568, Int.ofNat 196270246961,
    Int.negSucc 57475962560, Int.negSucc 25933708751, Int.ofNat 45308263080, Int.negSucc 31203256062, Int.ofNat 13677382450, Int.negSucc 4085645593, Int.ofNat 864048791, Int.negSucc 154227810,
    Int.ofNat 27507388, Int.ofNat 5893447, Int.negSucc 13421038, Int.ofNat 1100196, Int.ofNat 12800758, Int.negSucc 11911532, Int.ofNat 1611271, Int.ofNat 5984166,
    Int.negSucc 6901588, Int.ofNat 3144062, Int.ofNat 2529675, Int.negSucc 3886941, Int.ofNat 272594, Int.ofNat 1436759, Int.negSucc 224854, Int.negSucc 706758,
    Int.ofNat 20540, Int.ofNat 1044162, Int.negSucc 195341, Int.negSucc 1041039, Int.ofNat 286463, Int.ofNat 652116, Int.negSucc 181945, Int.negSucc 282870,
    Int.ofNat 74199, Int.ofNat 102656, Int.negSucc 33913, Int.negSucc 37044, Int.ofNat 18783, Int.ofNat 6651, Int.negSucc 7198, Int.ofNat 2118,
    Int.negSucc 1335, Int.negSucc 1284, Int.ofNat 2185, Int.negSucc 269, Int.negSucc 302, Int.ofNat 465, Int.negSucc 163, Int.negSucc 23,
    Int.ofNat 63, Int.negSucc 37, Int.ofNat 9, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p4 : List (List Int) := [
  [
    Int.ofNat 34178534763, Int.negSucc 86824792658, Int.ofNat 138045408991, Int.negSucc 193912708364, Int.ofNat 195759028979, Int.negSucc 101459804082, Int.negSucc 58332162801, Int.ofNat 194400326141,
    Int.negSucc 237198467326, Int.ofNat 190812592780, Int.negSucc 110976477936, Int.ofNat 47482997363, Int.negSucc 14851556757, Int.ofNat 3404332082, Int.negSucc 610030101, Int.ofNat 84292544,
    Int.ofNat 7800563, Int.negSucc 13184523, Int.negSucc 1802163, Int.ofNat 13223102, Int.negSucc 7791068, Int.negSucc 5601642, Int.ofNat 10533727, Int.negSucc 5377838,
    Int.negSucc 1055038, Int.ofNat 5009341, Int.negSucc 4121653, Int.negSucc 404736, Int.ofNat 2075261, Int.negSucc 756432, Int.negSucc 199669, Int.negSucc 129084,
    Int.ofNat 570621, Int.ofNat 565331, Int.negSucc 1180542, Int.negSucc 362461, Int.ofNat 1052623, Int.ofNat 105643, Int.negSucc 566022, Int.negSucc 1208,
    Int.ofNat 217577, Int.negSucc 9044, Int.negSucc 79559, Int.ofNat 4891, Int.ofNat 30184, Int.negSucc 7724, Int.negSucc 7482, Int.ofNat 4498,
    Int.negSucc 1904, Int.negSucc 183, Int.ofNat 1835, Int.negSucc 757, Int.ofNat 66, Int.ofNat 320, Int.negSucc 230, Int.ofNat 61,
    Int.ofNat 27, Int.negSucc 36, Int.ofNat 18, Int.negSucc 4, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 403189650744, Int.ofNat 760695033614, Int.negSucc 559760349345, Int.ofNat 140232312258, Int.ofNat 368499045769, Int.negSucc 687064252994, Int.ofNat 641830232177, Int.negSucc 326581842670,
    Int.negSucc 7047765236, Int.ofNat 178480176149, Int.negSucc 181139840745, Int.ofNat 109812857034, Int.negSucc 45818204329, Int.ofNat 13487634569, Int.negSucc 2844462918, Int.ofNat 474818259,
    Int.negSucc 73194037, Int.negSucc 758199, Int.ofNat 14705056, Int.negSucc 4531535, Int.negSucc 10299057, Int.ofNat 10792999, Int.ofNat 26151, Int.negSucc 6448349,
    Int.ofNat 5939022, Int.negSucc 2141973, Int.negSucc 2485080, Int.ofNat 3171699, Int.negSucc 1037527, Int.negSucc 433545, Int.ofNat 637741, Int.negSucc 252735,
    Int.ofNat 764682, Int.negSucc 604415, Int.negSucc 1107264, Int.ofNat 1058258, Int.ofNat 699266, Int.negSucc 803001, Int.negSucc 257148, Int.ofNat 389522,
    Int.ofNat 57469, Int.negSucc 140875, Int.negSucc 17847, Int.ofNat 47485, Int.ofNat 7561, Int.negSucc 19819, Int.ofNat 1169, Int.ofNat 5459,
    Int.negSucc 3603, Int.ofNat 916, Int.ofNat 1364, Int.negSucc 940, Int.ofNat 304, Int.ofNat 123, Int.negSucc 181, Int.ofNat 95,
    Int.negSucc 17, Int.negSucc 13, Int.ofNat 14, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 214378179692, Int.ofNat 425764445565, Int.negSucc 384638903869, Int.ofNat 254850207497, Int.negSucc 47666273083, Int.negSucc 149578152433, Int.ofNat 244497236010, Int.negSucc 216557704836,
    Int.ofNat 121878885096, Int.negSucc 34164959898, Int.negSucc 9982218799, Int.ofNat 17241344739, Int.negSucc 10167768357, Int.ofNat 3614812226, Int.negSucc 837797966, Int.ofNat 151108601,
    Int.negSucc 35425505, Int.ofNat 8175531, Int.ofNat 4631082, Int.negSucc 8221841, Int.ofNat 2534637, Int.ofNat 5658685, Int.negSucc 6760682, Int.ofNat 2585280,
    Int.ofNat 1201833, Int.negSucc 3934704, Int.ofNat 3180897, Int.negSucc 300142, Int.negSucc 1517148, Int.ofNat 1771496, Int.negSucc 586189, Int.negSucc 49813,
    Int.ofNat 406062, Int.negSucc 1358766, Int.ofNat 455886, Int.ofNat 1357077, Int.negSucc 719367, Int.negSucc 737676, Int.ofNat 512333, Int.ofNat 254015,
    Int.negSucc 238801, Int.negSucc 63561, Int.ofNat 75274, Int.ofNat 21047, Int.negSucc 21872, Int.negSucc 10586, Int.ofNat 9973, Int.ofNat 841,
    Int.negSucc 4163, Int.ofNat 2598, Int.ofNat 460, Int.negSucc 1006, Int.ofNat 517, Int.negSucc 30, Int.negSucc 120, Int.ofNat 90,
    Int.negSucc 34, Int.ofNat 3, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 43303207428, Int.ofNat 85855330590, Int.negSucc 73650745028, Int.ofNat 37299003592, Int.ofNat 12397814356, Int.negSucc 44822662612, Int.ofNat 40323056782, Int.negSucc 9413961250,
    Int.negSucc 20619906937, Int.ofNat 31912829148, Int.negSucc 26100197199, Int.ofNat 14608113872, Int.negSucc 5900487825, Int.ofNat 1730372647, Int.negSucc 371971717, Int.ofNat 66244072,
    Int.negSucc 10895285, Int.negSucc 1254155, Int.ofNat 3035815, Int.negSucc 1863232, Int.ofNat 2324508, Int.negSucc 2408105, Int.negSucc 265758, Int.ofNat 2657484,
    Int.negSucc 3823621, Int.ofNat 1957259, Int.ofNat 1450963, Int.negSucc 2819214, Int.ofNat 2010118, Int.ofNat 337592, Int.negSucc 1496919, Int.ofNat 936280,
    Int.negSucc 650060, Int.negSucc 444043, Int.ofNat 1561500, Int.negSucc 215626, Int.negSucc 1200123, Int.ofNat 402620, Int.ofNat 573015, Int.negSucc 291693,
    Int.negSucc 185808, Int.ofNat 126659, Int.ofNat 41500, Int.negSucc 31792, Int.negSucc 13592, Int.ofNat 5311, Int.ofNat 7717, Int.negSucc 4519,
    Int.negSucc 1600, Int.ofNat 3530, Int.negSucc 1006, Int.negSucc 718, Int.ofNat 782, Int.negSucc 238, Int.negSucc 83, Int.ofNat 116,
    Int.negSucc 52, Int.ofNat 7, Int.ofNat 5, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 96361482251, Int.ofNat 184158502428, Int.negSucc 132919655120, Int.ofNat 5977377642, Int.ofNat 166753914208, Int.negSucc 294284342780, Int.ofNat 304137962632, Int.negSucc 207597009688,
    Int.ofNat 81083009131, Int.ofNat 5296009778, Int.negSucc 33575261417, Int.ofNat 26703608693, Int.negSucc 12595609181, Int.ofNat 3956991743, Int.negSucc 863981308, Int.ofNat 162320314,
    Int.negSucc 40255296, Int.ofNat 6795318, Int.ofNat 6109247, Int.negSucc 5381506, Int.negSucc 712862, Int.ofNat 948692, Int.ofNat 2107530, Int.negSucc 2858891,
    Int.ofNat 140399, Int.ofNat 3078975, Int.negSucc 2947493, Int.ofNat 662360, Int.ofNat 1889659, Int.negSucc 2293152, Int.ofNat 367250, Int.ofNat 641409,
    Int.negSucc 975249, Int.ofNat 1082663, Int.ofNat 436150, Int.negSucc 1351764, Int.ofNat 65165, Int.ofNat 854664, Int.negSucc 210341, Int.negSucc 370810,
    Int.ofNat 153157, Int.ofNat 106430, Int.negSucc 63017, Int.negSucc 16607, Int.ofNat 10128, Int.ofNat 3737, Int.ofNat 970, Int.negSucc 4613,
    Int.ofNat 2055, Int.ofNat 2135, Int.negSucc 2238, Int.ofNat 444, Int.ofNat 613, Int.negSucc 548, Int.ofNat 151, Int.ofNat 66,
    Int.negSucc 86, Int.ofNat 41, Int.negSucc 7, Int.negSucc 3, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31845579476, Int.negSucc 43572890899, Int.negSucc 19304327055, Int.ofNat 107909087656, Int.negSucc 162350601411, Int.ofNat 122090045907, Int.ofNat 4741350806, Int.negSucc 137930024932,
    Int.ofNat 198604491472, Int.negSucc 173753070449, Int.ofNat 107707439547, Int.negSucc 48997326596, Int.ofNat 16395064776, Int.negSucc 4043357386, Int.ofNat 766736476, Int.negSucc 113599177,
    Int.negSucc 1693528, Int.ofNat 14440699, Int.negSucc 6437058, Int.negSucc 3058792, Int.ofNat 3399762, Int.ofNat 1249284, Int.negSucc 1818255, Int.negSucc 1153997,
    Int.ofNat 3212793, Int.negSucc 1526276, Int.negSucc 1232490, Int.ofNat 2579456, Int.negSucc 1700076, Int.negSucc 825327, Int.ofNat 1597054, Int.negSucc 765959,
    Int.ofNat 180908, Int.ofNat 866838, Int.negSucc 1118409, Int.negSucc 326162, Int.ofNat 971451, Int.negSucc 31003, Int.negSucc 529199, Int.ofNat 112765,
    Int.ofNat 206605, Int.negSucc 83568, Int.negSucc 49309, Int.ofNat 34317, Int.negSucc 491, Int.negSucc 4185, Int.ofNat 2034, Int.negSucc 2146,
    Int.ofNat 2583, Int.negSucc 206, Int.negSucc 1481, Int.ofNat 1176, Int.negSucc 161, Int.negSucc 346, Int.ofNat 289, Int.negSucc 83,
    Int.negSucc 27, Int.ofNat 41, Int.negSucc 21, Int.ofNat 5, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 383676569488, Int.negSucc 725922372549, Int.ofNat 541408042407, Int.negSucc 153719942861, Int.negSucc 316860011062, Int.ofNat 610453634162, Int.negSucc 567133821460, Int.ofNat 276401743900,
    Int.ofNat 27423308032, Int.negSucc 178838934340, Int.ofNat 174729240542, Int.negSucc 104534869411, Int.ofNat 43349723007, Int.negSucc 12730738325, Int.ofNat 2684924104, Int.negSucc 449849513,
    Int.ofNat 70758633, Int.negSucc 1315990, Int.negSucc 12959862, Int.ofNat 7247741, Int.ofNat 3071885, Int.negSucc 3480866, Int.negSucc 1469714, Int.ofNat 2899719,
    Int.negSucc 18444, Int.negSucc 2459365, Int.ofNat 2105835, Int.negSucc 243680, Int.negSucc 1787483, Int.ofNat 1666523, Int.ofNat 33081, Int.negSucc 682551,
    Int.ofNat 855220, Int.negSucc 581125, Int.negSucc 618341, Int.ofNat 890017, Int.ofNat 167966, Int.negSucc 606773, Int.ofNat 32858, Int.ofNat 287727,
    Int.negSucc 66685, Int.negSucc 103157, Int.ofNat 50827, Int.ofNat 18009, Int.negSucc 24170, Int.ofNat 6857, Int.ofNat 3788, Int.negSucc 4061,
    Int.ofNat 2285, Int.negSucc 479, Int.negSucc 644, Int.ofNat 812, Int.negSucc 382, Int.negSucc 31, Int.ofNat 162, Int.negSucc 106,
    Int.ofNat 26, Int.ofNat 10, Int.negSucc 14, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 228977394032, Int.negSucc 451201689434, Int.ofNat 392775734612, Int.negSucc 226437874455, Int.negSucc 23642671513, Int.ofNat 243277926438, Int.negSucc 324454554915, Int.ofNat 257622597162,
    Int.negSucc 124860741470, Int.ofNat 17680168469, Int.ofNat 27574619173, Int.negSucc 27958651927, Int.ofNat 14611992513, Int.negSucc 4914291942, Int.ofNat 1114305935, Int.negSucc 201489327,
    Int.ofNat 46566619, Int.negSucc 10958072, Int.negSucc 2685383, Int.ofNat 5891263, Int.negSucc 1012843, Int.negSucc 2677039, Int.ofNat 1009729, Int.ofNat 1686953,
    Int.negSucc 2091856, Int.ofNat 350147, Int.ofNat 1077163, Int.negSucc 1559718, Int.ofNat 827137, Int.ofNat 686049, Int.negSucc 956920, Int.ofNat 494430,
    Int.negSucc 67605, Int.negSucc 688125, Int.ofNat 696782, Int.ofNat 303443, Int.negSucc 636287, Int.negSucc 18089, Int.ofNat 344080, Int.negSucc 54444,
    Int.negSucc 143137, Int.ofNat 49582, Int.ofNat 48596, Int.negSucc 37364, Int.negSucc 6191, Int.ofNat 19577, Int.negSucc 6948, Int.negSucc 3533,
    Int.ofNat 4695, Int.negSucc 1726, Int.negSucc 441, Int.ofNat 877, Int.negSucc 491, Int.ofNat 86, Int.ofNat 87, Int.negSucc 94,
    Int.ofNat 48, Int.negSucc 11, Int.negSucc 3, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p5 : List (List Int) := [
  [
    Int.negSucc 15397467635, Int.ofNat 23468017607, Int.negSucc 4054713326, Int.negSucc 18365599343, Int.ofNat 29682123118, Int.negSucc 20563957963, Int.negSucc 3869654817, Int.ofNat 27293308226,
    Int.negSucc 36326080244, Int.ofNat 30320232990, Int.negSucc 18025666396, Int.ofNat 7836725683, Int.negSucc 2487361248, Int.ofNat 580979059, Int.negSucc 103083829, Int.ofNat 7753883,
    Int.ofNat 6492313, Int.negSucc 2748830, Int.ofNat 53871, Int.ofNat 261596, Int.ofNat 144161, Int.negSucc 824577, Int.ofNat 636677, Int.negSucc 139596,
    Int.negSucc 598628, Int.ofNat 891247, Int.negSucc 642928, Int.ofNat 190829, Int.ofNat 745161, Int.negSucc 898107, Int.ofNat 188754, Int.ofNat 324246,
    Int.negSucc 671717, Int.ofNat 441337, Int.ofNat 445256, Int.negSucc 644426, Int.negSucc 94551, Int.ofNat 431612, Int.negSucc 55236, Int.negSucc 192359,
    Int.ofNat 57146, Int.ofNat 72031, Int.negSucc 37598, Int.negSucc 26643, Int.ofNat 27276, Int.ofNat 3861, Int.negSucc 14605, Int.ofNat 5597,
    Int.ofNat 3106, Int.negSucc 3930, Int.ofNat 1187, Int.ofNat 602, Int.negSucc 748, Int.ofNat 300, Int.ofNat 10, Int.negSucc 84,
    Int.ofNat 55, Int.negSucc 19, Int.ofNat 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46307425946, Int.negSucc 91882190335, Int.ofNat 76464804514, Int.negSucc 25307264888, Int.negSucc 57218888103, Int.ofNat 134039320787, Int.negSucc 164547033803, Int.ofNat 139003901666,
    Int.negSucc 82966205158, Int.ofNat 31576865828, Int.negSucc 3264953582, Int.negSucc 4689627242, Int.ofNat 3563034131, Int.negSucc 1348012084, Int.ofNat 317553091, Int.negSucc 62198101,
    Int.ofNat 19031565, Int.negSucc 4823460, Int.negSucc 2970773, Int.ofNat 3656058, Int.negSucc 247475, Int.negSucc 2068654, Int.ofNat 1106961, Int.ofNat 149043,
    Int.negSucc 94360, Int.negSucc 77182, Int.ofNat 66227, Int.ofNat 502928, Int.negSucc 749405, Int.negSucc 3967, Int.ofNat 606105, Int.negSucc 580386,
    Int.ofNat 110783, Int.ofNat 560537, Int.negSucc 546323, Int.negSucc 230656, Int.ofNat 506335, Int.negSucc 12937, Int.negSucc 276539, Int.ofNat 72239,
    Int.ofNat 104192, Int.negSucc 46401, Int.negSucc 37617, Int.ofNat 24335, Int.ofNat 16942, Int.negSucc 17066, Int.negSucc 3110, Int.ofNat 10065,
    Int.negSucc 3544, Int.negSucc 2445, Int.ofNat 2775, Int.negSucc 708, Int.negSucc 524, Int.ofNat 543, Int.negSucc 182, Int.negSucc 34,
    Int.ofNat 69, Int.negSucc 37, Int.ofNat 9, Int.ofNat 1, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 197318446258, Int.ofNat 363511925712, Int.negSucc 244027860928, Int.ofNat 23731940144, Int.ofNat 207214423965, Int.negSucc 302048552608, Int.ofNat 202156837084, Int.ofNat 904649548,
    Int.negSucc 158989859017, Int.ofNat 197705721350, Int.negSucc 147193298214, Int.ofNat 76810192974, Int.negSucc 29063095388, Int.ofNat 8006050027, Int.negSucc 1630238116, Int.ofNat 258149730,
    Int.negSucc 24387178, Int.negSucc 9496952, Int.ofNat 7104588, Int.ofNat 1300168, Int.negSucc 4744968, Int.ofNat 1270122, Int.ofNat 1937207, Int.negSucc 1093671,
    Int.negSucc 269347, Int.ofNat 394428, Int.ofNat 244801, Int.negSucc 634798, Int.negSucc 83142, Int.ofNat 756006, Int.negSucc 438732, Int.negSucc 223580,
    Int.ofNat 593711, Int.negSucc 332124, Int.negSucc 367970, Int.ofNat 488438, Int.ofNat 92885, Int.negSucc 356401, Int.ofNat 49849, Int.ofNat 166963,
    Int.negSucc 63720, Int.negSucc 53870, Int.ofNat 31036, Int.ofNat 18864, Int.negSucc 11919, Int.negSucc 10343, Int.ofNat 9117, Int.ofNat 2978,
    Int.negSucc 6369, Int.ofNat 1885, Int.ofNat 1784, Int.negSucc 1819, Int.ofNat 439, Int.ofNat 351, Int.negSucc 361, Int.ofNat 128,
    Int.ofNat 14, Int.negSucc 42, Int.ofNat 24, Int.negSucc 7, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 400002650320, Int.ofNat 766185149813, Int.negSucc 596105538980, Int.ofNat 210324443841, Int.ofNat 285866749615, Int.negSucc 628167354396, Int.ofNat 632834549424, Int.negSucc 364452587626,
    Int.ofNat 50972200066, Int.ofNat 128188936464, Int.negSucc 150874372556, Int.ofNat 96690921202, Int.negSucc 41738969742, Int.ofNat 12578975125, Int.negSucc 2692299941, Int.ofNat 463948648,
    Int.negSucc 84139486, Int.ofNat 6207660, Int.ofNat 13717890, Int.negSucc 9165342, Int.negSucc 2800008, Int.ofNat 5889840, Int.negSucc 652403, Int.negSucc 2240140,
    Int.ofNat 895453, Int.ofNat 686425, Int.negSucc 829614, Int.negSucc 256823, Int.ofNat 947500, Int.negSucc 245828, Int.negSucc 581599, Int.ofNat 552204,
    Int.negSucc 22480, Int.negSucc 467669, Int.ofNat 349564, Int.ofNat 231185, Int.negSucc 363010, Int.negSucc 40723, Int.ofNat 232239, Int.negSucc 46426,
    Int.negSucc 97449, Int.ofNat 45873, Int.ofNat 24640, Int.negSucc 16921, Int.negSucc 6564, Int.ofNat 3483, Int.ofNat 5875, Int.negSucc 3811,
    Int.negSucc 2368, Int.ofNat 3584, Int.negSucc 1000, Int.negSucc 957, Int.ofNat 1015, Int.negSucc 318, Int.negSucc 123, Int.ofNat 178,
    Int.negSucc 86, Int.ofNat 13, Int.ofNat 11, Int.negSucc 10, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 97202833717, Int.ofNat 203660995547, Int.negSucc 210453556626, Int.ofNat 171363441317, Int.negSucc 64293899977, Int.negSucc 80927375397, Int.ofNat 197570338436, Int.negSucc 233482786632,
    Int.ofNat 190083453457, Int.negSucc 112496231607, Int.ofNat 47275955564, Int.negSucc 12576543608, Int.ofNat 1172330182, Int.ofNat 468412589, Int.negSucc 196173040, Int.ofNat 51866358,
    Int.negSucc 28168052, Int.ofNat 13260714, Int.ofNat 1651, Int.negSucc 6103240, Int.ofNat 3335412, Int.ofNat 1850581, Int.negSucc 2268274, Int.negSucc 144812,
    Int.ofNat 967171, Int.negSucc 264712, Int.negSucc 540333, Int.ofNat 621004, Int.ofNat 146527, Int.negSucc 636545, Int.ofNat 261335, Int.ofNat 226390,
    Int.negSucc 356599, Int.ofNat 122457, Int.ofNat 244220, Int.negSucc 231154, Int.negSucc 113010, Int.ofNat 203107, Int.ofNat 12004, Int.negSucc 125064,
    Int.ofNat 36890, Int.ofNat 45732, Int.negSucc 30789, Int.negSucc 3646, Int.ofNat 7964, Int.negSucc 1166, Int.ofNat 953, Int.negSucc 2533,
    Int.ofNat 823, Int.ofNat 1479, Int.negSucc 1610, Int.ofNat 401, Int.ofNat 428, Int.negSucc 457, Int.ofNat 165, Int.ofNat 34,
    Int.negSucc 74, Int.ofNat 43, Int.negSucc 12, Int.negSucc 1, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 233082313934, Int.negSucc 438278454982, Int.ofNat 323244230779, Int.negSucc 94937003079, Int.negSucc 169235806732, Int.ofNat 319773395949, Int.negSucc 275303675225, Int.ofNat 100379698355,
    Int.ofNat 65942758080, Int.negSucc 135350512848, Int.ofNat 116330253514, Int.negSucc 65804672886, Int.ofNat 26392505688, Int.negSucc 7594893549, Int.ofNat 1583572343, Int.negSucc 254075758,
    Int.ofNat 30848184, Int.ofNat 3138971, Int.negSucc 6183184, Int.ofNat 1985380, Int.ofNat 2409328, Int.negSucc 2004039, Int.negSucc 514688, Int.ofNat 911953,
    Int.ofNat 29625, Int.negSucc 465921, Int.ofNat 238956, Int.ofNat 272794, Int.negSucc 450256, Int.ofNat 50153, Int.ofNat 271215, Int.negSucc 205219,
    Int.ofNat 5941, Int.ofNat 153143, Int.negSucc 110525, Int.negSucc 87313, Int.ofNat 113253, Int.ofNat 43748, Int.negSucc 99990, Int.ofNat 4613,
    Int.ofNat 63542, Int.negSucc 31990, Int.negSucc 15953, Int.ofNat 23010, Int.negSucc 7067, Int.negSucc 3907, Int.ofNat 5277, Int.negSucc 2823,
    Int.ofNat 322, Int.ofNat 1021, Int.negSucc 1078, Int.ofNat 449, Int.ofNat 98, Int.negSucc 254, Int.ofNat 158, Int.negSucc 33,
    Int.negSucc 24, Int.ofNat 27, Int.negSucc 14, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 150503926766, Int.negSucc 288172170091, Int.ofNat 226596264626, Int.negSucc 91395856986, Int.negSucc 77249030672, Int.ofNat 187102974624, Int.negSucc 179585413307, Int.ofNat 84260995804,
    Int.ofNat 17312180992, Int.negSucc 67023366904, Int.ofNat 63480550408, Int.negSucc 37680313879, Int.ofNat 15615640856, Int.negSucc 4601928313, Int.ofNat 978101091, Int.negSucc 166282226,
    Int.ofNat 26009163, Int.ofNat 240957, Int.negSucc 4381595, Int.ofNat 1959704, Int.ofNat 1052640, Int.negSucc 1207592, Int.negSucc 236958, Int.ofNat 625075,
    Int.negSucc 31136, Int.negSucc 355700, Int.ofNat 260220, Int.negSucc 15487, Int.negSucc 141420, Int.ofNat 121416, Int.negSucc 34211, Int.ofNat 9482,
    Int.ofNat 16637, Int.negSucc 57175, Int.ofNat 26599, Int.ofNat 17259, Int.negSucc 2106, Int.negSucc 16415, Int.negSucc 12328, Int.ofNat 38804,
    Int.negSucc 11671, Int.negSucc 28563, Int.ofNat 28724, Int.ofNat 705, Int.negSucc 18387, Int.ofNat 11671, Int.ofNat 1928, Int.negSucc 6888,
    Int.ofNat 3683, Int.ofNat 422, Int.negSucc 1712, Int.ofNat 999, Int.negSucc 96, Int.negSucc 251, Int.ofNat 201, Int.negSucc 69,
    Int.negSucc 3, Int.ofNat 19, Int.negSucc 12, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 241787918267, Int.negSucc 462000941686, Int.ofNat 356747032990, Int.negSucc 123202549228, Int.negSucc 170278056245, Int.ofNat 362954769179, Int.negSucc 349997663786, Int.ofNat 179761643781,
    Int.ofNat 5815862356, Int.negSucc 102355577452, Int.ofNat 103944066442, Int.negSucc 63310665582, Int.ofNat 26583736820, Int.negSucc 7879754820, Int.ofNat 1672873810, Int.negSucc 285715986,
    Int.ofNat 48932378, Int.negSucc 1930145, Int.negSucc 8160273, Int.ofNat 4326259, Int.ofNat 2156368, Int.negSucc 2865874, Int.negSucc 287361, Int.ofNat 1522172,
    Int.negSucc 488909, Int.negSucc 478349, Int.ofNat 490777, Int.ofNat 29352, Int.negSucc 243955, Int.negSucc 19106, Int.ofNat 196350, Int.negSucc 44292,
    Int.negSucc 164952, Int.ofNat 154740, Int.ofNat 34619, Int.negSucc 136455, Int.ofNat 46004, Int.ofNat 47305, Int.negSucc 23561, Int.negSucc 7662,
    Int.negSucc 13689, Int.ofNat 19402, Int.ofNat 12516, Int.negSucc 27385, Int.ofNat 6319, Int.ofNat 14736, Int.negSucc 12595, Int.negSucc 159,
    Int.ofNat 6112, Int.negSucc 3685, Int.negSucc 167, Int.ofNat 1475, Int.negSucc 881, Int.ofNat 94, Int.ofNat 200, Int.negSucc 158,
    Int.ofNat 54, Int.ofNat 0, Int.negSucc 12, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p6 : List (List Int) := [
  [
    Int.ofNat 160447392282, Int.negSucc 319544724857, Int.ofNat 281909373943, Int.negSucc 154413559185, Int.negSucc 52909521555, Int.ofNat 249220247911, Int.negSucc 335743939000, Int.ofNat 288954856185,
    Int.negSucc 169302917991, Int.ofNat 58838015241, Int.ofNat 184445057, Int.negSucc 14411471772, Int.ofNat 9599383676, Int.negSucc 3530343334, Int.ofNat 828024270, Int.negSucc 158379062,
    Int.ofNat 44975168, Int.negSucc 12332473, Int.negSucc 3946839, Int.ofNat 7188265, Int.negSucc 1289174, Int.negSucc 3401183, Int.ofNat 1865008, Int.ofNat 988426,
    Int.negSucc 1265761, Int.ofNat 175156, Int.ofNat 556721, Int.negSucc 347611, Int.negSucc 279180, Int.ofNat 321592, Int.ofNat 124641, Int.negSucc 319087,
    Int.ofNat 107637, Int.ofNat 184845, Int.negSucc 221369, Int.negSucc 9984, Int.ofNat 153418, Int.negSucc 50302, Int.negSucc 51687, Int.ofNat 18410,
    Int.ofNat 16478, Int.ofNat 11540, Int.negSucc 23821, Int.negSucc 6029, Int.ofNat 24181, Int.negSucc 8787, Int.negSucc 10103, Int.ofNat 10670,
    Int.negSucc 1232, Int.negSucc 4120, Int.ofNat 3026, Int.negSucc 273, Int.negSucc 924, Int.ofNat 689, Int.negSucc 160, Int.negSucc 96,
    Int.ofNat 110, Int.negSucc 51, Int.ofNat 9, Int.ofNat 4, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 332654405924, Int.ofNat 620575854581, Int.negSucc 440856463616, Int.ofNat 94020844873, Int.ofNat 291797030092, Int.negSucc 486534944498, Int.ofNat 379103985850, Int.negSucc 87832732957,
    Int.negSucc 165259967564, Int.ofNat 252454462509, Int.negSucc 201625372523, Int.ofNat 109675979628, Int.negSucc 42792012131, Int.ofNat 12063652791, Int.negSucc 2488842324, Int.ofNat 400379882,
    Int.negSucc 45888021, Int.negSucc 8861744, Int.ofNat 10837242, Int.negSucc 1230520, Int.negSucc 5191396, Int.ofNat 2372920, Int.ofNat 2067802, Int.negSucc 1812714,
    Int.negSucc 263906, Int.ofNat 962072, Int.negSucc 353241, Int.negSucc 446573, Int.ofNat 371946, Int.ofNat 256627, Int.negSucc 368411, Int.negSucc 27547,
    Int.ofNat 299959, Int.negSucc 192563, Int.negSucc 117445, Int.ofNat 223288, Int.negSucc 22993, Int.negSucc 120787, Int.ofNat 43081, Int.ofNat 35932,
    Int.negSucc 6565, Int.negSucc 16809, Int.negSucc 10902, Int.ofNat 22393, Int.ofNat 1684, Int.negSucc 17926, Int.ofNat 8287, Int.ofNat 5753,
    Int.negSucc 7524, Int.ofNat 1659, Int.ofNat 2265, Int.negSucc 2041, Int.ofNat 431, Int.ofNat 427, Int.negSucc 412, Int.ofNat 142,
    Int.ofNat 20, Int.negSucc 50, Int.ofNat 29, Int.negSucc 8, Int.ofNat 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 421819328645, Int.ofNat 814901111523, Int.negSucc 655223920393, Int.ofNat 272875585105, Int.ofNat 238683929559, Int.negSucc 615536039630, Int.ofNat 659284119208, Int.negSucc 415253535037,
    Int.ofNat 102895249124, Int.ofNat 91388578815, Int.negSucc 131973139269, Int.ofNat 89764733102, Int.negSucc 40027428183, Int.ofNat 12316927577, Int.negSucc 2667197288, Int.ofNat 466364529,
    Int.negSucc 91031743, Int.ofNat 10506187, Int.ofNat 12743743, Int.negSucc 10352621, Int.negSucc 1669565, Int.ofNat 5954577, Int.negSucc 1126736, Int.negSucc 2394563,
    Int.ofNat 1400609, Int.ofNat 441586, Int.negSucc 952781, Int.ofNat 182532, Int.ofNat 601485, Int.negSucc 330002, Int.negSucc 312785, Int.ofNat 377539,
    Int.negSucc 10816, Int.negSucc 275856, Int.ofNat 199927, Int.ofNat 97987, Int.negSucc 183620, Int.ofNat 8068, Int.ofNat 86504, Int.negSucc 15472,
    Int.negSucc 27743, Int.negSucc 5457, Int.ofNat 17322, Int.ofNat 8710, Int.negSucc 17761, Int.ofNat 543, Int.ofNat 11372, Int.negSucc 6220,
    Int.negSucc 2531, Int.ofNat 4421, Int.negSucc 1523, Int.negSucc 846, Int.ofNat 1094, Int.negSucc 405, Int.negSucc 87, Int.ofNat 179,
    Int.negSucc 97, Int.ofNat 19, Int.ofNat 9, Int.negSucc 11, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 43832690236, Int.negSucc 66295924507, Int.ofNat 2218510112, Int.ofNat 84242520213, Int.negSucc 135579381851, Int.ofNat 97761792639, Int.ofNat 18401740127, Int.negSucc 137651915588,
    Int.ofNat 188751465752, Int.negSucc 161965714286, Int.ofNat 99171261819, Int.negSucc 44648353925, Int.ofNat 14782872115, Int.negSucc 3603581083, Int.ofNat 672479825, Int.negSucc 93130413,
    Int.negSucc 5259869, Int.ofNat 12047137, Int.negSucc 3410053, Int.negSucc 3687160, Int.ofNat 3698324, Int.ofNat 682484, Int.negSucc 2241182, Int.ofNat 429386,
    Int.ofNat 850460, Int.negSucc 598718, Int.negSucc 141868, Int.ofNat 480644, Int.negSucc 73720, Int.negSucc 360560, Int.ofNat 195179, Int.ofNat 160773,
    Int.negSucc 241306, Int.ofNat 55668, Int.ofNat 159566, Int.negSucc 140238, Int.negSucc 46703, Int.ofNat 99439, Int.negSucc 1861, Int.negSucc 39404,
    Int.negSucc 1084, Int.ofNat 14105, Int.ofNat 9030, Int.negSucc 11836, Int.negSucc 6012, Int.ofNat 11454, Int.negSucc 1287, Int.negSucc 6138,
    Int.ofNat 4042, Int.ofNat 659, Int.negSucc 2164, Int.ofNat 1022, Int.ofNat 195, Int.negSucc 485, Int.ofNat 246, Int.negSucc 9,
    Int.negSucc 66, Int.ofNat 49, Int.negSucc 17, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 293379273835, Int.negSucc 556590791164, Int.ofNat 422410151859, Int.negSucc 140575490047, Int.negSucc 202002513665, Int.ofNat 417535777223, Int.negSucc 390625873819, Int.ofNat 185833826830,
    Int.ofNat 28355699011, Int.negSucc 133510969301, Int.ofNat 127980644644, Int.negSucc 76119357370, Int.ofNat 31522116934, Int.negSucc 9272362638, Int.ofNat 1960769829, Int.negSucc 324150884,
    Int.ofNat 46825848, Int.ofNat 556476, Int.negSucc 8032947, Int.ofNat 3767728, Int.ofNat 2505457, Int.negSucc 2888332, Int.negSucc 398121, Int.ofNat 1458650,
    Int.negSucc 351069, Int.negSucc 491752, Int.ofNat 445118, Int.ofNat 103612, Int.negSucc 374136, Int.ofNat 43942, Int.ofNat 256732, Int.negSucc 151680,
    Int.negSucc 80023, Int.ofNat 170042, Int.negSucc 57531, Int.negSucc 98884, Int.ofNat 84458, Int.ofNat 31009, Int.negSucc 49603, Int.negSucc 7134,
    Int.ofNat 18558, Int.ofNat 6645, Int.negSucc 7701, Int.negSucc 7483, Int.ofNat 7354, Int.ofNat 3320, Int.negSucc 6311, Int.ofNat 1170,
    Int.ofNat 2655, Int.negSucc 1985, Int.negSucc 32, Int.ofNat 806, Int.negSucc 460, Int.negSucc 2, Int.ofNat 152, Int.negSucc 96,
    Int.ofNat 20, Int.ofNat 12, Int.negSucc 13, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 195466699815, Int.negSucc 381564605709, Int.ofNat 319991273581, Int.negSucc 160923885690, Int.negSucc 63172142308, Int.ofNat 242069016489, Int.negSucc 284440360162, Int.ofNat 198187006640,
    Int.negSucc 69985642208, Int.negSucc 18529714643, Int.ofNat 44907681094, Int.negSucc 33732387841, Int.ofNat 15796799173, Int.negSucc 5012234317, Int.ofNat 1106699531, Int.negSucc 198102622,
    Int.ofNat 41321815, Int.negSucc 5907181, Int.negSucc 5061520, Int.ofNat 4879400, Int.ofNat 138359, Int.negSucc 2586069, Int.ofNat 816861, Int.ofNat 916879,
    Int.negSucc 678213, Int.negSucc 106753, Int.ofNat 401517, Int.negSucc 158748, Int.negSucc 221131, Int.ofNat 216761, Int.ofNat 61567, Int.negSucc 169014,
    Int.ofNat 65110, Int.ofNat 64999, Int.negSucc 94718, Int.ofNat 7811, Int.ofNat 62175, Int.negSucc 24418, Int.negSucc 28340, Int.ofNat 15544,
    Int.ofNat 11851, Int.negSucc 5864, Int.negSucc 7426, Int.ofNat 3280, Int.ofNat 4973, Int.negSucc 3699, Int.negSucc 1527, Int.ofNat 2671,
    Int.negSucc 516, Int.negSucc 956, Int.ofNat 718, Int.negSucc 8, Int.negSucc 268, Int.ofNat 166, Int.negSucc 14, Int.negSucc 43,
    Int.ofNat 33, Int.negSucc 11, Int.negSucc 0, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8632606468, Int.ofNat 6787848359, Int.ofNat 21646262090, Int.negSucc 54344708068, Int.ofNat 66435665166, Int.negSucc 40293957103, Int.negSucc 13776378266, Int.ofNat 62909134737,
    Int.negSucc 80429871260, Int.ofNat 66107476390, Int.negSucc 38991978791, Int.ofNat 16877755504, Int.negSucc 5343336124, Int.ofNat 1245362355, Int.negSucc 225567258, Int.ofNat 25564186,
    Int.ofNat 8345493, Int.negSucc 6497416, Int.ofNat 605428, Int.ofNat 2263236, Int.negSucc 1574691, Int.negSucc 556189, Int.ofNat 1053897, Int.negSucc 82732,
    Int.negSucc 443777, Int.ofNat 225654, Int.ofNat 105751, Int.negSucc 215914, Int.ofNat 39291, Int.ofNat 153017, Int.negSucc 98373, Int.negSucc 48159,
    Int.ofNat 86411, Int.negSucc 28049, Int.negSucc 42421, Int.ofNat 46441, Int.ofNat 9962, Int.negSucc 33950, Int.ofNat 2796, Int.ofNat 16964,
    Int.negSucc 3038, Int.negSucc 7516, Int.ofNat 971, Int.ofNat 4231, Int.negSucc 740, Int.negSucc 2518, Int.ofNat 1124, Int.ofNat 1036,
    Int.negSucc 1030, Int.negSucc 37, Int.ofNat 502, Int.negSucc 256, Int.negSucc 61, Int.ofNat 138, Int.negSucc 66, Int.negSucc 3,
    Int.ofNat 24, Int.negSucc 16, Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 191140073109, Int.ofNat 365693486049, Int.negSucc 286380180627, Int.ofNat 111939727524, Int.ofNat 107310367579, Int.negSucc 253328486333, Int.ofNat 248738599839, Int.negSucc 128120068317,
    Int.negSucc 5202427713, Int.ofNat 74792914577, Int.negSucc 75787274558, Int.ofNat 46185668394, Int.negSucc 19424622878, Int.ofNat 5774925554, Int.negSucc 1231720865, Int.ofNat 209569227,
    Int.negSucc 33771243, Int.ofNat 572053, Int.ofNat 5561419, Int.negSucc 2859613, Int.negSucc 1463741, Int.ofNat 2001917, Int.ofNat 105921, Int.negSucc 951912,
    Int.ofNat 274705, Int.ofNat 310465, Int.negSucc 295941, Int.negSucc 38450, Int.ofNat 228259, Int.negSucc 64572, Int.negSucc 125916, Int.ofNat 93953,
    Int.ofNat 27160, Int.negSucc 76593, Int.ofNat 27943, Int.ofNat 42340, Int.negSucc 38904, Int.negSucc 13924, Int.ofNat 26345, Int.ofNat 1129,
    Int.negSucc 11930, Int.ofNat 862, Int.ofNat 4142, Int.ofNat 347, Int.negSucc 1932, Int.negSucc 710, Int.ofNat 1696, Int.negSucc 151,
    Int.negSucc 979, Int.ofNat 613, Int.ofNat 129, Int.negSucc 351, Int.ofNat 162, Int.ofNat 32, Int.negSucc 79, Int.ofNat 43,
    Int.negSucc 5, Int.negSucc 8, Int.ofNat 7, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p7 : List (List Int) := [
  [
    Int.negSucc 43699683976, Int.ofNat 89113997881, Int.negSucc 86102371192, Int.ofNat 63310565390, Int.negSucc 17286608957, Int.negSucc 35676794903, Int.ofNat 70875933627, Int.negSucc 74937595242,
    Int.ofNat 54625332694, Int.negSucc 27955043974, Int.ofNat 8967980843, Int.negSucc 722313162, Int.negSucc 912207828, Int.ofNat 516560658, Int.negSucc 139622480, Int.ofNat 28934954,
    Int.negSucc 10270683, Int.ofNat 3800073, Int.ofNat 311814, Int.negSucc 1823666, Int.ofNat 776990, Int.ofNat 691067, Int.negSucc 647601, Int.negSucc 115821,
    Int.ofNat 332187, Int.negSucc 95133, Int.negSucc 126572, Int.ofNat 138738, Int.ofNat 24928, Int.negSucc 114260, Int.ofNat 29319, Int.ofNat 59035,
    Int.negSucc 49849, Int.negSucc 8443, Int.ofNat 43277, Int.negSucc 18172, Int.negSucc 23779, Int.ofNat 20857, Int.ofNat 7737, Int.negSucc 12819,
    Int.negSucc 381, Int.ofNat 4331, Int.ofNat 176, Int.negSucc 774, Int.negSucc 1637, Int.ofNat 1306, Int.ofNat 877, Int.negSucc 1467,
    Int.ofNat 356, Int.ofNat 563, Int.negSucc 520, Int.ofNat 79, Int.ofNat 165, Int.negSucc 143, Int.ofNat 41, Int.ofNat 18,
    Int.negSucc 26, Int.ofNat 14, Int.negSucc 3, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 58770254407, Int.negSucc 111419342400, Int.ofNat 84072123152, Int.negSucc 26320723185, Int.negSucc 44455908513, Int.ofNat 89879573185, Int.negSucc 85652194151, Int.ofNat 44035455817,
    Int.ofNat 814121456, Int.negSucc 24086214815, Int.ofNat 24571773299, Int.negSucc 14965663035, Int.ofNat 6281937521, Int.negSucc 1865647085, Int.ofNat 398032121, Int.negSucc 66379216,
    Int.ofNat 9404323, Int.ofNat 301009, Int.negSucc 1664933, Int.ofNat 731613, Int.ofNat 547795, Int.negSucc 598664, Int.negSucc 104141, Int.ofNat 311604,
    Int.negSucc 59548, Int.negSucc 115747, Int.ofNat 93448, Int.ofNat 27092, Int.negSucc 83444, Int.ofNat 10974, Int.ofNat 53608, Int.negSucc 29807,
    Int.negSucc 18506, Int.ofNat 32386, Int.negSucc 6440, Int.negSucc 22334, Int.ofNat 14648, Int.ofNat 10344, Int.negSucc 12556, Int.negSucc 1387,
    Int.ofNat 5523, Int.negSucc 892, Int.negSucc 257, Int.negSucc 1304, Int.ofNat 371, Int.ofNat 1603, Int.negSucc 1446, Int.negSucc 138,
    Int.ofNat 932, Int.negSucc 531, Int.negSucc 90, Int.ofNat 289, Int.negSucc 160, Int.ofNat 6, Int.ofNat 49, Int.negSucc 37,
    Int.ofNat 12, Int.ofNat 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1484303826, Int.negSucc 4029285023, Int.ofNat 6973125662, Int.negSucc 10192560681, Int.ofNat 10332232021, Int.negSucc 4994352366, Int.negSucc 4046596969, Int.ofNat 11680796788,
    Int.negSucc 13954799033, Int.ofNat 11142657853, Int.negSucc 6459923823, Int.ofNat 2758958071, Int.negSucc 859728730, Int.ofNat 194266528, Int.negSucc 33347043, Int.ofNat 4348087,
    Int.ofNat 320954, Int.negSucc 674167, Int.ofNat 215502, Int.ofNat 246124, Int.negSucc 237568, Int.negSucc 69184, Int.ofNat 151005, Int.negSucc 11664,
    Int.negSucc 64519, Int.ofNat 35820, Int.ofNat 18324, Int.negSucc 36812, Int.negSucc 533, Int.ofNat 30132, Int.negSucc 10712, Int.negSucc 15591,
    Int.ofNat 16242, Int.ofNat 491, Int.negSucc 13357, Int.ofNat 6159, Int.ofNat 8844, Int.negSucc 8383, Int.negSucc 2525, Int.ofNat 5638,
    Int.negSucc 1489, Int.negSucc 325, Int.negSucc 267, Int.negSucc 545, Int.ofNat 1698, Int.negSucc 984, Int.negSucc 584, Int.ofNat 1070,
    Int.negSucc 422, Int.negSucc 249, Int.ofNat 369, Int.negSucc 155, Int.negSucc 31, Int.ofNat 77, Int.negSucc 45, Int.ofNat 10,
    Int.ofNat 4, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1946722522, Int.negSucc 3907946073, Int.ofNat 3991309850, Int.negSucc 4254402555, Int.ofNat 4759946001, Int.negSucc 5301343359, Int.ofNat 5402858633, Int.negSucc 4707088544,
    Int.ofNat 3357367506, Int.negSucc 1901971778, Int.ofNat 831911502, Int.negSucc 272553009, Int.ofNat 65355537, Int.negSucc 11650501, Int.ofNat 1447815, Int.ofNat 154288,
    Int.negSucc 203264, Int.ofNat 34482, Int.ofNat 81544, Int.negSucc 65194, Int.negSucc 31087, Int.ofNat 53822, Int.ofNat 3325, Int.negSucc 28702,
    Int.ofNat 11148, Int.ofNat 8778, Int.negSucc 11549, Int.negSucc 2278, Int.ofNat 12353, Int.negSucc 1732, Int.negSucc 9687, Int.ofNat 6900,
    Int.ofNat 1580, Int.negSucc 5610, Int.ofNat 1236, Int.ofNat 5295, Int.negSucc 3559, Int.negSucc 3277, Int.ofNat 4732, Int.negSucc 1164,
    Int.negSucc 870, Int.ofNat 758, Int.negSucc 1030, Int.ofNat 1290, Int.negSucc 342, Int.negSucc 871, Int.ofNat 990, Int.negSucc 229,
    Int.negSucc 375, Int.ofNat 395, Int.negSucc 125, Int.negSucc 68, Int.ofNat 97, Int.negSucc 50, Int.ofNat 7, Int.ofNat 8,
    Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1054215365, Int.ofNat 2087705562, Int.negSucc 2025040074, Int.ofNat 1916906729, Int.negSucc 1750530310, Int.ofNat 1504511453, Int.negSucc 1172532413, Int.ofNat 794021937,
    Int.negSucc 447818836, Int.ofNat 201807333, Int.negSucc 69699334, Int.ofNat 17781932, Int.negSucc 3307029, Int.ofNat 400936, Int.ofNat 50604, Int.negSucc 50016,
    Int.negSucc 349, Int.ofNat 22252, Int.negSucc 14485, Int.negSucc 9555, Int.ofNat 13097, Int.ofNat 4333, Int.negSucc 11880, Int.ofNat 3067,
    Int.ofNat 3366, Int.negSucc 3316, Int.negSucc 545, Int.ofNat 2766, Int.ofNat 1539, Int.negSucc 5551, Int.ofNat 3105, Int.ofNat 853,
    Int.negSucc 1912, Int.ofNat 191, Int.ofNat 1659, Int.negSucc 126, Int.negSucc 3094, Int.ofNat 3066, Int.negSucc 219, Int.negSucc 1449,
    Int.ofNat 1298, Int.negSucc 977, Int.ofNat 627, Int.ofNat 232, Int.negSucc 944, Int.ofNat 749, Int.negSucc 9, Int.negSucc 448,
    Int.ofNat 370, Int.negSucc 78, Int.negSucc 100, Int.ofNat 110, Int.negSucc 49, Int.ofNat 2, Int.ofNat 12, Int.negSucc 10,
    Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 232573656, Int.negSucc 454480155, Int.ofNat 423089853, Int.negSucc 372806453, Int.ofNat 306933862, Int.negSucc 231087283, Int.ofNat 154352411, Int.negSucc 88099289,
    Int.ofNat 41182609, Int.negSucc 15044436, Int.ofNat 4099323, Int.negSucc 799720, Int.ofNat 98745, Int.ofNat 12108, Int.negSucc 8218, Int.negSucc 3013,
    Int.ofNat 7101, Int.negSucc 3642, Int.negSucc 973, Int.ofNat 1434, Int.ofNat 2222, Int.negSucc 3865, Int.negSucc 282, Int.ofNat 2193,
    Int.negSucc 2474, Int.ofNat 1348, Int.negSucc 1258, Int.ofNat 2144, Int.negSucc 2932, Int.ofNat 1183, Int.ofNat 849, Int.negSucc 1340,
    Int.ofNat 941, Int.negSucc 637, Int.ofNat 1225, Int.negSucc 2015, Int.ofNat 1213, Int.ofNat 723, Int.negSucc 1663, Int.ofNat 1234,
    Int.negSucc 545, Int.negSucc 15, Int.ofNat 576, Int.negSucc 811, Int.ofNat 430, Int.ofNat 183, Int.negSucc 459, Int.ofNat 303,
    Int.negSucc 21, Int.negSucc 124, Int.ofNat 112, Int.negSucc 44, Int.negSucc 2, Int.ofNat 15, Int.negSucc 11, Int.ofNat 4,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33529376, Int.ofNat 64805081, Int.negSucc 58350935, Int.ofNat 48583685, Int.negSucc 36892352, Int.ofNat 25002577, Int.negSucc 14673011, Int.ofNat 7171730,
    Int.negSucc 2785462, Int.ofNat 814723, Int.negSucc 170237, Int.ofNat 22764, Int.ofNat 223, Int.ofNat 41, Int.negSucc 2406, Int.ofNat 2321,
    Int.negSucc 1007, Int.negSucc 163, Int.ofNat 813, Int.negSucc 407, Int.ofNat 866, Int.negSucc 2024, Int.ofNat 2926, Int.negSucc 2546,
    Int.ofNat 2109, Int.negSucc 1609, Int.ofNat 1228, Int.negSucc 691, Int.negSucc 458, Int.ofNat 1529, Int.negSucc 1742, Int.ofNat 1499,
    Int.negSucc 1200, Int.ofNat 953, Int.negSucc 618, Int.negSucc 206, Int.ofNat 1187, Int.negSucc 1392, Int.ofNat 754, Int.negSucc 15,
    Int.negSucc 439, Int.ofNat 646, Int.negSucc 542, Int.ofNat 120, Int.ofNat 306, Int.negSucc 411, Int.ofNat 209, Int.ofNat 34,
    Int.negSucc 137, Int.ofNat 105, Int.negSucc 35, Int.negSucc 7, Int.ofNat 18, Int.negSucc 12, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3624240, Int.negSucc 6935225, Int.ofNat 6056391, Int.negSucc 4787808, Int.ofNat 3372864, Int.negSucc 2068969, Int.ofNat 1067582, Int.negSucc 444203,
    Int.ofNat 140123, Int.negSucc 32198, Int.ofNat 4237, Int.negSucc 458, Int.negSucc 721, Int.negSucc 101, Int.negSucc 1097, Int.ofNat 1104,
    Int.negSucc 2129, Int.ofNat 2073, Int.negSucc 2410, Int.ofNat 2382, Int.negSucc 2456, Int.ofNat 2358, Int.negSucc 1612, Int.ofNat 1035,
    Int.negSucc 189, Int.negSucc 381, Int.ofNat 1065, Int.negSucc 1544, Int.ofNat 1858, Int.negSucc 1639, Int.ofNat 1147, Int.negSucc 598,
    Int.ofNat 53, Int.ofNat 433, Int.negSucc 855, Int.ofNat 1068, Int.negSucc 805, Int.ofNat 173, Int.ofNat 368, Int.negSucc 572,
    Int.ofNat 498, Int.negSucc 235, Int.negSucc 113, Int.ofNat 345, Int.negSucc 318, Int.ofNat 110, Int.ofNat 79, Int.negSucc 137,
    Int.ofNat 91, Int.negSucc 24, Int.negSucc 12, Int.ofNat 19, Int.negSucc 12, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p8 : List (List Int) := [
  [
    Int.negSucc 311509, Int.ofNat 588220, Int.negSucc 499721, Int.ofNat 372785, Int.negSucc 244159, Int.ofNat 132532, Int.negSucc 59782, Int.ofNat 18166,
    Int.negSucc 4082, Int.negSucc 2094, Int.ofNat 1431, Int.negSucc 3090, Int.ofNat 1918, Int.negSucc 3091, Int.ofNat 2336, Int.negSucc 2831,
    Int.ofNat 2337, Int.negSucc 2058, Int.ofNat 1799, Int.negSucc 952, Int.ofNat 811, Int.ofNat 362, Int.negSucc 489, Int.ofNat 1429,
    Int.negSucc 1401, Int.ofNat 1811, Int.negSucc 1561, Int.ofNat 1384, Int.negSucc 839, Int.ofNat 276, Int.ofNat 239, Int.negSucc 615,
    Int.ofNat 811, Int.negSucc 800, Int.ofNat 591, Int.negSucc 197, Int.negSucc 242, Int.ofNat 494, Int.negSucc 464, Int.ofNat 247,
    Int.ofNat 21, Int.negSucc 239, Int.ofNat 308, Int.negSucc 204, Int.ofNat 20, Int.ofNat 107, Int.negSucc 125, Int.ofNat 71,
    Int.negSucc 12, Int.negSucc 16, Int.ofNat 19, Int.negSucc 11, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21243, Int.negSucc 37242, Int.ofNat 32292, Int.negSucc 19965, Int.ofNat 12846, Int.negSucc 3060, Int.ofNat 1155, Int.ofNat 3147,
    Int.negSucc 1382, Int.ofNat 3629, Int.negSucc 1466, Int.ofNat 3147, Int.negSucc 1301, Int.ofNat 2329, Int.negSucc 953, Int.ofNat 1179,
    Int.negSucc 380, Int.negSucc 127, Int.ofNat 322, Int.negSucc 1274, Int.ofNat 971, Int.negSucc 1917, Int.ofNat 1275, Int.negSucc 1792,
    Int.ofNat 1031, Int.negSucc 1015, Int.ofNat 324, Int.negSucc 5, Int.negSucc 449, Int.ofNat 656, Int.negSucc 725, Int.ofNat 620,
    Int.negSucc 387, Int.ofNat 89, Int.ofNat 196, Int.negSucc 383, Int.ofNat 394, Int.negSucc 235, Int.ofNat 9, Int.ofNat 176,
    Int.negSucc 260, Int.ofNat 222, Int.negSucc 93, Int.negSucc 45, Int.ofNat 116, Int.negSucc 104, Int.ofNat 50, Int.negSucc 1,
    Int.negSucc 19, Int.ofNat 18, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 446, Int.ofNat 878, Int.negSucc 233, Int.negSucc 129, Int.ofNat 870, Int.negSucc 840, Int.ofNat 1272, Int.negSucc 730,
    Int.ofNat 1062, Int.negSucc 256, Int.ofNat 645, Int.ofNat 310, Int.ofNat 114, Int.ofNat 880, Int.negSucc 472, Int.ofNat 1343,
    Int.negSucc 986, Int.ofNat 1565, Int.negSucc 1262, Int.ofNat 1445, Int.negSucc 1163, Int.ofNat 971, Int.negSucc 676, Int.ofNat 283,
    Int.negSucc 8, Int.negSucc 344, Int.ofNat 501, Int.negSucc 622, Int.ofNat 568, Int.negSucc 429, Int.ofNat 213, Int.ofNat 14,
    Int.negSucc 203, Int.ofNat 305, Int.negSucc 296, Int.ofNat 184, Int.negSucc 12, Int.negSucc 143, Int.ofNat 221, Int.negSucc 206,
    Int.ofNat 119, Int.negSucc 4, Int.negSucc 82, Int.ofNat 108, Int.negSucc 79, Int.ofNat 29, Int.ofNat 7, Int.negSucc 20,
    Int.ofNat 16, Int.negSucc 8, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 344, Int.negSucc 1684, Int.negSucc 686, Int.negSucc 1725, Int.negSucc 623, Int.negSucc 1862, Int.negSucc 436, Int.negSucc 2063,
    Int.negSucc 146, Int.negSucc 2224, Int.ofNat 203, Int.negSucc 2247, Int.ofNat 560, Int.negSucc 2050, Int.ofNat 841, Int.negSucc 1595,
    Int.ofNat 944, Int.negSucc 927, Int.ofNat 799, Int.negSucc 188, Int.ofNat 427, Int.ofNat 415, Int.negSucc 22, Int.ofNat 705,
    Int.negSucc 321, Int.ofNat 625, Int.negSucc 311, Int.ofNat 284, Int.negSucc 48, Int.negSucc 84, Int.ofNat 202, Int.negSucc 240,
    Int.ofNat 205, Int.negSucc 110, Int.negSucc 14, Int.ofNat 127, Int.negSucc 190, Int.ofNat 182, Int.negSucc 117, Int.ofNat 27,
    Int.ofNat 52, Int.negSucc 94, Int.ofNat 88, Int.negSucc 52, Int.ofNat 11, Int.ofNat 13, Int.negSucc 19, Int.ofNat 14,
    Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 87, Int.ofNat 2057, Int.negSucc 207, Int.ofNat 2010, Int.negSucc 304, Int.ofNat 1905, Int.negSucc 453, Int.ofNat 1718,
    Int.negSucc 622, Int.ofNat 1427, Int.negSucc 766, Int.ofNat 1024, Int.negSucc 831, Int.ofNat 534, Int.negSucc 766, Int.ofNat 26,
    Int.negSucc 558, Int.negSucc 399, Int.negSucc 254, Int.negSucc 639, Int.ofNat 33, Int.negSucc 637, Int.ofNat 176, Int.negSucc 422,
    Int.ofNat 120, Int.negSucc 115, Int.negSucc 53, Int.ofNat 120, Int.negSucc 172, Int.ofNat 168, Int.negSucc 118, Int.ofNat 37,
    Int.ofNat 53, Int.negSucc 127, Int.ofNat 164, Int.negSucc 154, Int.ofNat 103, Int.negSucc 31, Int.negSucc 36, Int.ofNat 77,
    Int.negSucc 85, Int.ofNat 63, Int.negSucc 28, Int.negSucc 1, Int.ofNat 16, Int.negSucc 17, Int.ofNat 11, Int.negSucc 5,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 235, Int.negSucc 832, Int.ofNat 496, Int.negSucc 707, Int.ofNat 567, Int.negSucc 465, Int.ofNat 665, Int.negSucc 127,
    Int.ofNat 761, Int.ofNat 265, Int.ofNat 815, Int.ofNat 642, Int.ofNat 785, Int.ofNat 913, Int.ofNat 649, Int.ofNat 997,
    Int.ofNat 424, Int.ofNat 856, Int.ofNat 177, Int.ofNat 538, Int.ofNat 2, Int.ofNat 169, Int.negSucc 38, Int.negSucc 104,
    Int.ofNat 20, Int.negSucc 196, Int.ofNat 69, Int.negSucc 124, Int.ofNat 21, Int.ofNat 21, Int.negSucc 89, Int.ofNat 129,
    Int.negSucc 143, Int.ofNat 125, Int.negSucc 81, Int.ofNat 23, Int.ofNat 30, Int.negSucc 66, Int.ofNat 77, Int.negSucc 64,
    Int.ofNat 38, Int.negSucc 10, Int.negSucc 9, Int.ofNat 16, Int.negSucc 14, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 104, Int.negSucc 1, Int.negSucc 217, Int.negSucc 70, Int.negSucc 239, Int.negSucc 198, Int.negSucc 272, Int.negSucc 362,
    Int.negSucc 306, Int.negSucc 528, Int.negSucc 330, Int.negSucc 649, Int.negSucc 333, Int.negSucc 676, Int.negSucc 305, Int.negSucc 582,
    Int.negSucc 247, Int.negSucc 380, Int.negSucc 175, Int.negSucc 135, Int.negSucc 106, Int.ofNat 55, Int.negSucc 50, Int.ofNat 117,
    Int.ofNat 2, Int.ofNat 54, Int.ofNat 63, Int.negSucc 57, Int.ofNat 117, Int.negSucc 122, Int.ofNat 121, Int.negSucc 95,
    Int.ofNat 55, Int.negSucc 8, Int.negSucc 32, Int.ofNat 60, Int.negSucc 69, Int.ofNat 61, Int.negSucc 40, Int.ofNat 17,
    Int.ofNat 2, Int.negSucc 13, Int.ofNat 15, Int.negSucc 11, Int.ofNat 6, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27, Int.ofNat 30, Int.negSucc 69, Int.negSucc 2, Int.negSucc 111, Int.negSucc 65, Int.negSucc 170, Int.negSucc 150,
    Int.negSucc 233, Int.negSucc 245, Int.negSucc 277, Int.negSucc 325, Int.negSucc 282, Int.negSucc 362, Int.negSucc 236, Int.negSucc 332,
    Int.negSucc 145, Int.negSucc 231, Int.negSucc 42, Int.negSucc 84, Int.ofNat 26, Int.ofNat 57, Int.ofNat 28, Int.ofNat 149,
    Int.negSucc 25, Int.ofNat 171, Int.negSucc 81, Int.ofNat 136, Int.negSucc 82, Int.ofNat 68, Int.negSucc 27, Int.negSucc 7,
    Int.ofNat 38, Int.negSucc 57, Int.ofNat 62, Int.negSucc 55, Int.ofNat 39, Int.negSucc 19, Int.ofNat 2, Int.ofNat 9,
    Int.negSucc 13, Int.ofNat 12, Int.negSucc 8, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p9 : List (List Int) := [
  [
    Int.ofNat 17, Int.ofNat 33, Int.ofNat 64, Int.ofNat 113, Int.ofNat 146, Int.ofNat 264, Int.ofNat 271, Int.ofNat 461,
    Int.ofNat 413, Int.ofNat 662, Int.ofNat 541, Int.ofNat 810, Int.ofNat 612, Int.ofNat 841, Int.ofNat 595, Int.ofNat 716,
    Int.ofNat 482, Int.ofNat 449, Int.ofNat 307, Int.ofNat 124, Int.ofNat 136, Int.negSucc 137, Int.ofNat 30, Int.negSucc 241,
    Int.ofNat 0, Int.negSucc 192, Int.ofNat 2, Int.negSucc 76, Int.negSucc 14, Int.ofNat 16, Int.negSucc 45, Int.ofNat 54,
    Int.negSucc 56, Int.ofNat 48, Int.negSucc 34, Int.ofNat 18, Int.negSucc 4, Int.negSucc 6, Int.ofNat 11, Int.negSucc 12,
    Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 69, Int.ofNat 167, Int.ofNat 112, Int.ofNat 106, Int.ofNat 36, Int.negSucc 9, Int.negSucc 83, Int.negSucc 164,
    Int.negSucc 231, Int.negSucc 328, Int.negSucc 382, Int.negSucc 460, Int.negSucc 500, Int.negSucc 516, Int.negSucc 549, Int.negSucc 465,
    Int.negSucc 506, Int.negSucc 315, Int.negSucc 381, Int.negSucc 119, Int.negSucc 216, Int.ofNat 37, Int.negSucc 71, Int.ofNat 94,
    Int.ofNat 16, Int.ofNat 56, Int.ofNat 50, Int.negSucc 11, Int.ofNat 57, Int.negSucc 47, Int.ofNat 50, Int.negSucc 41,
    Int.ofNat 29, Int.negSucc 15, Int.ofNat 3, Int.ofNat 4, Int.negSucc 9, Int.ofNat 10, Int.negSucc 9, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 118, Int.negSucc 397, Int.negSucc 224, Int.negSucc 378, Int.negSucc 185, Int.negSucc 340, Int.negSucc 121, Int.negSucc 283,
    Int.negSucc 33, Int.negSucc 208, Int.ofNat 69, Int.negSucc 121, Int.ofNat 171, Int.negSucc 32, Int.ofNat 250, Int.ofNat 42,
    Int.ofNat 281, Int.ofNat 91, Int.ofNat 253, Int.ofNat 109, Int.ofNat 175, Int.ofNat 102, Int.ofNat 77, Int.ofNat 85,
    Int.negSucc 2, Int.ofNat 68, Int.negSucc 40, Int.ofNat 52, Int.negSucc 41, Int.ofNat 33, Int.negSucc 22, Int.ofNat 11,
    Int.negSucc 2, Int.negSucc 4, Int.ofNat 8, Int.negSucc 9, Int.ofNat 8, Int.negSucc 6, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 92, Int.ofNat 400, Int.ofNat 185, Int.ofNat 411, Int.ofNat 184, Int.ofNat 428, Int.ofNat 178, Int.ofNat 442,
    Int.ofNat 162, Int.ofNat 437, Int.ofNat 132, Int.ofNat 400, Int.ofNat 85, Int.ofNat 318, Int.ofNat 27, Int.ofNat 194,
    Int.negSucc 30, Int.ofNat 50, Int.negSucc 69, Int.negSucc 76, Int.negSucc 76, Int.negSucc 146, Int.negSucc 53, Int.negSucc 147,
    Int.negSucc 17, Int.negSucc 100, Int.ofNat 6, Int.negSucc 46, Int.ofNat 9, Int.negSucc 10, Int.negSucc 0, Int.ofNat 4,
    Int.negSucc 7, Int.ofNat 8, Int.negSucc 8, Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29, Int.negSucc 208, Int.negSucc 64, Int.negSucc 227, Int.negSucc 82, Int.negSucc 260, Int.negSucc 108, Int.negSucc 298,
    Int.negSucc 136, Int.negSucc 327, Int.negSucc 158, Int.negSucc 329, Int.negSucc 163, Int.negSucc 289, Int.negSucc 145, Int.negSucc 203,
    Int.negSucc 105, Int.negSucc 87, Int.negSucc 52, Int.ofNat 25, Int.negSucc 6, Int.ofNat 95, Int.ofNat 18, Int.ofNat 103,
    Int.ofNat 20, Int.ofNat 66, Int.ofNat 12, Int.ofNat 22, Int.ofNat 7, Int.negSucc 2, Int.ofNat 7, Int.negSucc 7,
    Int.ofNat 7, Int.negSucc 5, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23, Int.negSucc 3, Int.negSucc 40, Int.ofNat 10, Int.negSucc 20, Int.ofNat 36, Int.ofNat 10, Int.ofNat 69,
    Int.ofNat 49, Int.ofNat 103, Int.ofNat 88, Int.ofNat 128, Int.ofNat 119, Int.ofNat 132, Int.ofNat 133, Int.ofNat 111,
    Int.ofNat 122, Int.ofNat 68, Int.ofNat 90, Int.ofNat 17, Int.ofNat 47, Int.negSucc 19, Int.ofNat 10, Int.negSucc 30,
    Int.negSucc 9, Int.negSucc 19, Int.negSucc 12, Int.negSucc 2, Int.negSucc 9, Int.ofNat 5, Int.negSucc 6, Int.ofNat 4,
    Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 44, Int.ofNat 119, Int.ofNat 85, Int.ofNat 113, Int.ofNat 71, Int.ofNat 99, Int.ofNat 49, Int.ofNat 79,
    Int.ofNat 19, Int.ofNat 53, Int.negSucc 15, Int.ofNat 23, Int.negSucc 49, Int.negSucc 5, Int.negSucc 75, Int.negSucc 26,
    Int.negSucc 84, Int.negSucc 37, Int.negSucc 75, Int.negSucc 36, Int.negSucc 51, Int.negSucc 27, Int.negSucc 23, Int.negSucc 16,
    Int.negSucc 3, Int.negSucc 9, Int.ofNat 5, Int.negSucc 6, Int.ofNat 5, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 41, Int.negSucc 136, Int.negSucc 81, Int.negSucc 134, Int.negSucc 74, Int.negSucc 129, Int.negSucc 62, Int.negSucc 119,
    Int.negSucc 44, Int.negSucc 103, Int.negSucc 21, Int.negSucc 79, Int.ofNat 3, Int.negSucc 48, Int.ofNat 26, Int.negSucc 14,
    Int.ofNat 42, Int.ofNat 16, Int.ofNat 46, Int.ofNat 35, Int.ofNat 38, Int.ofNat 39, Int.ofNat 23, Int.ofNat 31,
    Int.ofNat 9, Int.ofNat 17, Int.ofNat 0, Int.ofNat 7, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_ccc6_M : List (List Int) := st_LHB_ccc6_p0 ++ st_LHB_ccc6_p1 ++ st_LHB_ccc6_p2 ++ st_LHB_ccc6_p3 ++ st_LHB_ccc6_p4 ++ st_LHB_ccc6_p5 ++ st_LHB_ccc6_p6 ++ st_LHB_ccc6_p7 ++ st_LHB_ccc6_p8 ++ st_LHB_ccc6_p9
def st_LHB_ccc6 : List (List Int) × Nat := (st_LHB_ccc6_M, 196028009298145825)
private def c2_LHB_6_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 853227717963975523, Int.ofNat 782090214094005442, Int.ofNat 1244614963275014494, Int.negSucc 2818477076256906783, Int.ofNat 2924131248194390060, Int.negSucc 1784871341274795647, Int.ofNat 398893872545628379, Int.ofNat 416178595275253419,
    Int.negSucc 525896818914940060, Int.ofNat 276603354872905757, Int.negSucc 32965538092673040, Int.negSucc 66998929531031698, Int.ofNat 63380330717812377, Int.negSucc 32125061401040562, Int.ofNat 10828919438171014, Int.negSucc 2533789968175006,
    Int.ofNat 427166906068480, Int.negSucc 61141295209303, Int.ofNat 10141631859236, Int.negSucc 5473890243, Int.negSucc 2730445500192, Int.ofNat 1069898502533, Int.ofNat 788962234992, Int.negSucc 612090560264,
    Int.negSucc 143294001980, Int.ofNat 322172639129, Int.negSucc 107644493649, Int.negSucc 97542983121, Int.ofNat 138377595469, Int.negSucc 34805806145, Int.negSucc 26183622749, Int.ofNat 41671240070,
    Int.negSucc 34760415309, Int.ofNat 12122037848, Int.ofNat 7622545404, Int.negSucc 46107464638, Int.ofNat 21136648383, Int.ofNat 21857476221, Int.negSucc 34845089252, Int.ofNat 10626455834,
    Int.ofNat 30937503393, Int.negSucc 22551923928, Int.negSucc 9897177153, Int.ofNat 33021102010, Int.ofNat 774621541, Int.negSucc 37134122300, Int.negSucc 5544961375, Int.ofNat 29963942622,
    Int.ofNat 9860219147, Int.negSucc 23114640064, Int.negSucc 18825103903, Int.ofNat 7963891879, Int.ofNat 20362176845, Int.ofNat 11286933977, Int.negSucc 2610702626, Int.negSucc 8513026621,
    Int.negSucc 6501179726, Int.negSucc 2270679543, Int.ofNat 457620011, Int.ofNat 1245008580, Int.ofNat 1011535621, Int.ofNat 572295663, Int.ofNat 258940947, Int.ofNat 97952730,
    Int.ofNat 32112640, Int.ofNat 9160382, Int.ofNat 2329103, Int.ofNat 522954, Int.ofNat 106124, Int.ofNat 19119, Int.ofNat 3137, Int.ofNat 456,
    Int.ofNat 60, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1093294414473256521, Int.ofNat 3288928784481587375, Int.negSucc 5512056212674884804, Int.ofNat 6672536590963738721, Int.negSucc 5548801458573321143, Int.ofNat 2833428390098197129, Int.negSucc 241144844774458268, Int.negSucc 1040465441670613654,
    Int.ofNat 1030742938346749788, Int.negSucc 471891237571004199, Int.ofNat 13653475865844655, Int.ofNat 147800008735379703, Int.negSucc 122642757583716607, Int.ofNat 58192558985792606, Int.negSucc 18444884122579261, Int.ofNat 4001431383948242,
    Int.negSucc 613569307631574, Int.ofNat 83309658265277, Int.negSucc 14667902186532, Int.negSucc 1299900749886, Int.ofNat 5773710673269, Int.negSucc 2034089651858, Int.negSucc 1684788961920, Int.ofNat 1300794478664,
    Int.ofNat 126693469211, Int.negSucc 419498574851, Int.ofNat 99560159863, Int.ofNat 152650882856, Int.negSucc 55345735230, Int.negSucc 130053324487, Int.ofNat 144439214203, Int.ofNat 42758152908,
    Int.negSucc 150003858729, Int.ofNat 84720194224, Int.ofNat 29561172165, Int.negSucc 137273334638, Int.ofNat 52155709587, Int.ofNat 66418188975, Int.negSucc 80400221590, Int.ofNat 13284659437,
    Int.ofNat 67268455087, Int.negSucc 43149496401, Int.negSucc 21267335277, Int.ofNat 65709775798, Int.ofNat 1145953061, Int.negSucc 74201956610, Int.negSucc 10273842499, Int.ofNat 59947176911,
    Int.ofNat 19062365768, Int.negSucc 46385934952, Int.negSucc 37290453483, Int.ofNat 16186546503, Int.ofNat 40797794780, Int.ofNat 22401893805, Int.negSucc 5458992803, Int.negSucc 17042114588,
    Int.negSucc 12937096003, Int.negSucc 4494879500, Int.ofNat 953358933, Int.ofNat 2493280171, Int.ofNat 2015954747, Int.ofNat 1140136019, Int.ofNat 512979924, Int.ofNat 194630573,
    Int.ofNat 63330998, Int.ofNat 18160986, Int.ofNat 4573360, Int.ofNat 1034521, Int.ofNat 207414, Int.ofNat 37735, Int.ofNat 6099, Int.ofNat 899,
    Int.ofNat 117, Int.ofNat 13, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5720869101030895686, Int.negSucc 10988895137674663724, Int.ofNat 9473405023383092562, Int.negSucc 6781128506392354835, Int.ofNat 3411905528464953757, Int.negSucc 436585086770541471, Int.negSucc 1227193511015029857, Int.ofNat 1459979611859585838,
    Int.negSucc 874756276704390842, Int.ofNat 217646544567328813, Int.ofNat 126727629956718192, Int.negSucc 176296423109344612, Int.ofNat 106013775122361715, Int.negSucc 40134848226576708, Int.ofNat 9688924728526327, Int.negSucc 1303170956743316,
    Int.ofNat 55487512305877, Int.negSucc 2761804576926, Int.ofNat 4089332570224, Int.ofNat 3495756453115, Int.negSucc 5641847129858, Int.ofNat 1094282017413, Int.ofNat 2034003851195, Int.negSucc 985595149387,
    Int.negSucc 507801025037, Int.ofNat 639322652843, Int.negSucc 138991673455, Int.negSucc 224784335444, Int.ofNat 252080806344, Int.negSucc 44484290382, Int.negSucc 45944950086, Int.ofNat 64899494310,
    Int.negSucc 65051377897, Int.ofNat 32558140556, Int.ofNat 5611912787, Int.negSucc 91696047307, Int.ofNat 49813662474, Int.ofNat 39575806846, Int.negSucc 71895573722, Int.ofNat 25452198030,
    Int.ofNat 60712217984, Int.negSucc 47430731263, Int.negSucc 17256914007, Int.ofNat 66588319819, Int.negSucc 1621507284, Int.negSucc 74494920718, Int.negSucc 8174658899, Int.ofNat 60520694936,
    Int.ofNat 17501499579, Int.negSucc 47358565686, Int.negSucc 36390449826, Int.ofNat 17453311896, Int.ofNat 40835596198, Int.ofNat 21695229912, Int.negSucc 5948962577, Int.negSucc 17156512373,
    Int.negSucc 12777184881, Int.negSucc 4298143114, Int.ofNat 1034980421, Int.ofNat 2507260558, Int.ofNat 2000390201, Int.ofNat 1119988699, Int.ofNat 502683104, Int.ofNat 188831790,
    Int.ofNat 61485367, Int.ofNat 17429254, Int.ofNat 4400964, Int.ofNat 981940, Int.ofNat 197750, Int.ofNat 35389, Int.ofNat 5755, Int.ofNat 831,
    Int.ofNat 109, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5702606377676287279, Int.ofNat 9937004814308165549, Int.negSucc 6184581362584485043, Int.ofNat 1755211449924141187, Int.ofNat 1645963074066865243, Int.negSucc 3083188629368842861, Int.ofNat 2732118760646892003, Int.negSucc 1517043333989418790,
    Int.ofNat 387830676986664125, Int.ofNat 197496896494514845, Int.negSucc 297188120579221644, Int.ofNat 184449339646018243, Int.negSucc 67855477549761592, Int.ofNat 11848472780941561, Int.ofNat 1845103725915025, Int.negSucc 1689665038902542,
    Int.ofNat 429103708230707, Int.negSucc 45281394588576, Int.ofNat 2568955800054, Int.negSucc 6343107041397, Int.ofNat 5594445637389, Int.ofNat 107975475946, Int.negSucc 2424487956786, Int.ofNat 730668741059,
    Int.ofNat 551021215566, Int.negSucc 370218827247, Int.negSucc 76441806475, Int.ofNat 225801749812, Int.negSucc 11353488665, Int.negSucc 186010897059, Int.ofNat 148955297260, Int.ofNat 59352129595,
    Int.negSucc 157505313364, Int.ofNat 82830064881, Int.ofNat 28230745376, Int.negSucc 134003495205, Int.ofNat 55554665058, Int.ofNat 60689018124, Int.negSucc 79309848120, Int.ofNat 19285972438,
    Int.ofNat 62965024194, Int.negSucc 46527671434, Int.negSucc 15660557641, Int.ofNat 66254502330, Int.negSucc 5302608424, Int.negSucc 74412157266, Int.negSucc 4383740113, Int.ofNat 60993270953,
    Int.ofNat 14538850695, Int.negSucc 48556156499, Int.negSucc 34661498808, Int.ofNat 19203726955, Int.ofNat 40931278312, Int.ofNat 20632349275, Int.negSucc 6889865605, Int.negSucc 17284103947,
    Int.negSucc 12473429364, Int.negSucc 4011139403, Int.ofNat 1185622174, Int.ofNat 2525125408, Int.ofNat 1969272195, Int.ofNat 1091080921, Int.ofNat 483122736, Int.ofNat 180694828,
    Int.ofNat 58036418, Int.ofNat 16417833, Int.ofNat 4082998, Int.ofNat 910287, Int.ofNat 180153, Int.ofNat 32238, Int.ofNat 5137, Int.ofNat 742,
    Int.ofNat 95, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16153573017669829, Int.ofNat 1277221224892417350, Int.negSucc 4113773239834201478, Int.ofNat 6556422718542996814, Int.negSucc 7035123228562763337, Int.ofNat 5421136674064523204, Int.negSucc 2840266136411742863, Int.ofNat 647312489845494902,
    Int.ofNat 470134466486129510, Int.negSucc 644918398787349569, Int.ofNat 392955906894718508, Int.negSucc 131435143357848267, Int.ofNat 5039670706945131, Int.ofNat 20245966802033650, Int.negSucc 11695411263506747, Int.ofNat 3368096313643621,
    Int.negSucc 494814020467512, Int.ofNat 22444707720559, Int.negSucc 4146930348653, Int.ofNat 8663740620903, Int.negSucc 4292439312295, Int.negSucc 2209682319708, Int.ofNat 2792379932136, Int.negSucc 8502811210,
    Int.negSucc 1047905124350, Int.ofNat 504401195776, Int.ofNat 95470882110, Int.negSucc 273808322733, Int.ofNat 155697468978, Int.ofNat 23308088647, Int.negSucc 14099836767, Int.ofNat 8145876645,
    Int.negSucc 55625848655, Int.ofNat 59103043403, Int.negSucc 22222025958, Int.negSucc 90580245929, Int.ofNat 71693648877, Int.ofNat 27435591511, Int.negSucc 77715836443, Int.ofNat 37443379412,
    Int.ofNat 56612211258, Int.negSucc 53625030848, Int.negSucc 9407792926, Int.ofNat 67370737556, Int.negSucc 11167261227, Int.negSucc 74348668469, Int.ofNat 644745856, Int.ofNat 61631335399,
    Int.ofNat 10648411102, Int.negSucc 50304534903, Int.negSucc 32302376273, Int.ofNat 21879212905, Int.ofNat 40893582037, Int.ofNat 18972903981, Int.negSucc 8046192651, Int.negSucc 17444749875,
    Int.negSucc 12063168887, Int.negSucc 3581034589, Int.ofNat 1370828610, Int.ofNat 2544907015, Int.ofNat 1928348590, Int.ofNat 1047038799, Int.ofNat 458787046, Int.ofNat 168774790,
    Int.ofNat 53834470, Int.ofNat 14973976, Int.ofNat 3702272, Int.ofNat 810435, Int.ofNat 159442, Int.ofNat 27958, Int.ofNat 4424, Int.ofNat 625,
    Int.ofNat 79, Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6024230834953736369, Int.negSucc 12295179231717045593, Int.ofNat 12418807270375233294, Int.negSucc 11230893465124580036, Int.ofNat 8254684235849998302, Int.negSucc 4311591023420876359, Int.ofNat 889052997654222781, Int.ofNat 990399051905944446,
    Int.negSucc 1336069313978400614, Int.ofNat 864958462839323613, Int.negSucc 309284281172170629, Int.ofNat 4959342178163098, Int.ofNat 67552278288093010, Int.negSucc 44245745886200040, Int.ofNat 15267609140688217, Int.negSucc 2816199897300978,
    Int.ofNat 139437069692387, Int.ofNat 23645384039407, Int.ofNat 11303648696492, Int.negSucc 11230910427265, Int.ofNat 2171790336406, Int.ofNat 4335093576582, Int.negSucc 2625987488966, Int.negSucc 822528246584,
    Int.ofNat 1106239685642, Int.negSucc 56819210651, Int.negSucc 414712301981, Int.ofNat 290800165617, Int.ofNat 108671161670, Int.negSucc 272022895292, Int.ofNat 130940683717, Int.ofNat 89636351109,
    Int.negSucc 157501414344, Int.ofNat 72603078124, Int.ofNat 21297520391, Int.negSucc 120141404767, Int.ofNat 60882017929, Int.ofNat 45348788785, Int.negSucc 74351878869, Int.ofNat 31812482932,
    Int.ofNat 52390797444, Int.negSucc 52219986107, Int.negSucc 3734840876, Int.ofNat 65749260335, Int.negSucc 18255271511, Int.negSucc 73205125692, Int.ofNat 7464482865, Int.ofNat 61752066827,
    Int.ofNat 5167393206, Int.negSucc 52001098219, Int.negSucc 28820802242, Int.ofNat 24918322922, Int.ofNat 40648786703, Int.ofNat 16933143862, Int.negSucc 9568953601, Int.negSucc 17564084784,
    Int.negSucc 11475579188, Int.negSucc 3070562129, Int.ofNat 1603260840, Int.ofNat 2561290815, Int.ofNat 1868689973, Int.ofNat 994848745, Int.ofNat 426823757, Int.ofNat 155117932,
    Int.ofNat 48537970, Int.ofNat 13356683, Int.ofNat 3238768, Int.ofNat 700899, Int.ofNat 135101, Int.ofNat 23363, Int.ofNat 3617, Int.ofNat 501,
    Int.ofNat 62, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7028992796617945911, Int.ofNat 13487080592327606354, Int.negSucc 11605502332540653948, Int.ofNat 8292931575812686195, Int.negSucc 4116355261149196088, Int.ofNat 327695837572238362, Int.ofNat 1917877609798233013, Int.negSucc 2348634476207314513,
    Int.ofNat 1615367432413911947, Int.negSucc 653582796458475347, Int.ofNat 43097571719821577, Int.ofNat 147806731218939758, Int.negSucc 117050351623120560, Int.ofNat 48346857715653376, Int.negSucc 10979083501978204, Int.ofNat 683481792251571,
    Int.ofNat 232484922462877, Int.negSucc 5117321237940, Int.negSucc 26803882583925, Int.ofNat 10644824161959, Int.ofNat 2169003748749, Int.negSucc 6795477049818, Int.ofNat 1887416172793, Int.ofNat 2017411910268,
    Int.negSucc 1347583334569, Int.negSucc 36821777074, Int.ofNat 424167827697, Int.negSucc 215807459186, Int.negSucc 53098221761, Int.ofNat 96362335674, Int.ofNat 74730404856, Int.negSucc 81984494030,
    Int.negSucc 54046251976, Int.ofNat 104875638539, Int.negSucc 62509882308, Int.negSucc 89606507517, Int.ofNat 103782648052, Int.ofNat 8731717154, Int.negSucc 84021028627, Int.ofNat 54748668945,
    Int.ofNat 47751436882, Int.negSucc 60976956236, Int.ofNat 4161794686, Int.ofNat 65727119348, Int.negSucc 26825610282, Int.negSucc 71338932321, Int.ofNat 15267896067, Int.ofNat 61217825861,
    Int.negSucc 1195268932, Int.negSucc 53651053077, Int.negSucc 24581717432, Int.ofNat 28643154362, Int.ofNat 40087035162, Int.ofNat 14216906265, Int.negSucc 11223333051, Int.negSucc 17591872351,
    Int.negSucc 10765442602, Int.negSucc 2437839360, Int.ofNat 1852654470, Int.ofNat 2564082874, Int.ofNat 1797393194, Int.ofNat 929174549, Int.ofNat 391325107, Int.ofNat 139041013,
    Int.ofNat 42833388, Int.ofNat 11539867, Int.ofNat 2752179, Int.ofNat 583248, Int.ofNat 110189, Int.ofNat 18660, Int.ofNat 2813, Int.ofNat 382,
    Int.ofNat 45, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3280813808297861213, Int.negSucc 5856273372414527269, Int.ofNat 3859586338464396322, Int.negSucc 1044889868514514398, Int.negSucc 1683943831780648978, Int.ofNat 3337270841841188808, Int.negSucc 3456816064414017579, Int.ofNat 2412337376784362285,
    Int.negSucc 1060852354659259198, Int.ofNat 107095205662259095, Int.ofNat 257547075112452670, Int.negSucc 239163371085855872, Int.ofNat 115222345053120599, Int.negSucc 31318929087636894, Int.ofNat 2556606557144218, Int.ofNat 1066300669898021,
    Int.negSucc 179162665054568, Int.negSucc 85707605785104, Int.ofNat 32340036483576, Int.negSucc 4460269184722, Int.negSucc 7280557347991, Int.ofNat 7913163338445, Int.ofNat 145327880735, Int.negSucc 3183925048632,
    Int.ofNat 934384576375, Int.ofNat 737141769614, Int.negSucc 738117796402, Int.ofNat 186601950529, Int.ofNat 315106006710, Int.negSucc 311150298370, Int.ofNat 48717414682, Int.ofNat 113469786622,
    Int.negSucc 120334516146, Int.ofNat 46707765613, Int.negSucc 1130886610, Int.negSucc 83332694532, Int.ofNat 66302139501, Int.ofNat 13902357088, Int.negSucc 60994754076, Int.ofNat 51157910420,
    Int.ofNat 32596340509, Int.negSucc 57785866784, Int.ofNat 15048083769, Int.ofNat 60997679535, Int.negSucc 37035102133, Int.negSucc 67380782685, Int.ofNat 24748421293, Int.ofNat 59518118628,
    Int.negSucc 9220068691, Int.negSucc 54770047826, Int.negSucc 18866718349, Int.ofNat 32479079975, Int.ofNat 38899094099, Int.ofNat 11122282357, Int.negSucc 13070523662, Int.negSucc 17497349022,
    Int.negSucc 9843799731, Int.negSucc 1746353154, Int.ofNat 2113518902, Int.ofNat 2553553728, Int.ofNat 1704476592, Int.ofNat 856812315, Int.ofNat 350900890, Int.ofNat 122112262,
    Int.ofNat 36733536, Int.ofNat 9686710, Int.ofNat 2259779, Int.ofNat 466764, Int.ofNat 86379, Int.ofNat 14145, Int.ofNat 2094, Int.ofNat 271,
    Int.ofNat 31, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 973363750433805249, Int.negSucc 2305739188549331442, Int.ofNat 3213880073682934110, Int.negSucc 4193907355798403809, Int.ofNat 4630049554392297815, Int.negSucc 4123528728955787465, Int.ofNat 2800226790307743946, Int.negSucc 1248407259497666391,
    Int.ofNat 94315601815691821, Int.ofNat 402707809018949514, Int.negSucc 400045882124586145, Int.ofNat 215626039283925343, Int.negSucc 67599071015704824, Int.ofNat 6883920350774901, Int.ofNat 3215130398942244, Int.negSucc 920906218639754,
    Int.negSucc 240106703597201, Int.ofNat 127504938414284, Int.negSucc 7351969270867, Int.negSucc 5183728606329, Int.ofNat 12210649139470, Int.negSucc 7611682814060, Int.negSucc 2916274755827, Int.ofNat 3950002452678,
    Int.negSucc 296671304083, Int.negSucc 1011633284176, Int.ofNat 543756131224, Int.ofNat 112074466183, Int.negSucc 346003388834, Int.ofNat 84042648990, Int.ofNat 240461224938, Int.negSucc 170214662795,
    Int.negSucc 78706759712, Int.ofNat 158386432403, Int.negSucc 99279546231, Int.negSucc 87245878875, Int.ofNat 133628402488, Int.negSucc 12724379042, Int.negSucc 83480016955, Int.ofNat 71495320539,
    Int.ofNat 31291435228, Int.negSucc 64150935677, Int.ofNat 23088125956, Int.ofNat 57185618472, Int.negSucc 46963005935, Int.negSucc 61502481569, Int.ofNat 34461675062, Int.ofNat 55918502892,
    Int.negSucc 17821343001, Int.negSucc 54843438975, Int.negSucc 12346520133, Int.ofNat 36483775007, Int.ofNat 37163927354, Int.ofNat 7342696389, Int.negSucc 14906965659, Int.negSucc 17147640047,
    Int.negSucc 8794041133, Int.negSucc 976977555, Int.ofNat 2366687205, Int.ofNat 2511673438, Int.ofNat 1599132026, Int.ofNat 774441371, Int.ofNat 308727520, Int.ofNat 104494342,
    Int.ofNat 30623601, Int.ofNat 7883746, Int.ofNat 1783552, Int.ofNat 360709, Int.ofNat 64148, Int.ofNat 10324, Int.ofNat 1446, Int.ofNat 185,
    Int.ofNat 19, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2567163771137083995, Int.ofNat 5128671895012366405, Int.negSucc 5022402308679978775, Int.ofNat 4603397164734576122, Int.negSucc 3698755671392701296, Int.ofNat 2367367753856975352, Int.negSucc 951416505793173425, Int.negSucc 113235331053845670,
    Int.ofNat 588772299678576430, Int.negSucc 564623930574302486, Int.ofNat 324561790146469658, Int.negSucc 112612413730483325, Int.ofNat 13136696244951520, Int.ofNat 7169653027700451, Int.negSucc 2775611670884974, Int.negSucc 496761269613835,
    Int.ofNat 451157133467236, Int.negSucc 20458758486395, Int.negSucc 26373764806327, Int.ofNat 8123020567968, Int.negSucc 14702752375241, Int.ofNat 4368083212910, Int.ofNat 6652320494728, Int.negSucc 3885612493671,
    Int.negSucc 996874150868, Int.ofNat 1613106583960, Int.negSucc 595777990748, Int.negSucc 203816747501, Int.ofNat 492339750634, Int.negSucc 171939233349, Int.negSucc 108366581935, Int.ofNat 76318553875,
    Int.negSucc 15772829325, Int.ofNat 9259598979, Int.negSucc 52329856876, Int.negSucc 14242760455, Int.ofNat 71292601960, Int.negSucc 38094442294, Int.negSucc 35706539006, Int.ofNat 75295608497,
    Int.ofNat 2194367933, Int.negSucc 58980651339, Int.ofNat 39091520720, Int.ofNat 47609894308, Int.negSucc 58680971791, Int.negSucc 52694494114, Int.ofNat 45080343776, Int.ofNat 50469396863,
    Int.negSucc 27647879530, Int.negSucc 53753304625, Int.negSucc 4193121795, Int.ofNat 40171575057, Int.ofNat 34314307805, Int.ofNat 3270912163, Int.negSucc 16648572836, Int.negSucc 16589278338,
    Int.negSucc 7528738029, Int.negSucc 186329575, Int.ofNat 2585646516, Int.ofNat 2447280953, Int.ofNat 1472478808, Int.ofNat 688019348, Int.ofNat 265148096, Int.ofNat 87009100,
    Int.ofNat 24817563, Int.ofNat 6167401, Int.ofNat 1364360, Int.ofNat 263705, Int.ofNat 46109, Int.ofNat 6974, Int.ofNat 968, Int.ofNat 112,
    Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1722518729741797822, Int.negSucc 3301364110327067667, Int.ofNat 2860906484066604504, Int.negSucc 2125643476434720757, Int.ofNat 1177950463784926809, Int.negSucc 220699179490893681, Int.negSucc 485202862129993993, Int.ofNat 771523981950989233,
    Int.negSucc 674819116970675909, Int.ofNat 396356336044065153, Int.negSucc 146006319129300891, Int.ofNat 17518421814642602, Int.ofNat 12538730713279643, Int.negSucc 5714174784242095, Int.negSucc 831074870103238, Int.ofNat 1180890942588501,
    Int.negSucc 114057551453213, Int.negSucc 122804252558029, Int.ofNat 15639449874555, Int.negSucc 4417099770428, Int.ofNat 16905591516485, Int.ofNat 1060171665407, Int.negSucc 9496229197031, Int.ofNat 2123223711031,
    Int.ofNat 2478576615591, Int.negSucc 1491839952587, Int.ofNat 5136361643, Int.ofNat 674821341007, Int.negSucc 518860260573, Int.negSucc 120748106697, Int.ofNat 420971111214, Int.negSucc 175264667676,
    Int.negSucc 132342880363, Int.ofNat 180392787488, Int.negSucc 105564392827, Int.negSucc 74433520683, Int.ofNat 136502764486, Int.negSucc 30720832246, Int.negSucc 63414589790, Int.ofNat 77675807967,
    Int.ofNat 4386248007, Int.negSucc 55357410562, Int.ofNat 44646149376, Int.ofNat 36431942109, Int.negSucc 66995785926, Int.negSucc 40464638525, Int.ofNat 54425096079, Int.ofNat 41706302113,
    Int.negSucc 37259378161, Int.negSucc 50291379372, Int.ofNat 4550669206, Int.ofNat 43137307933, Int.ofNat 30729594815, Int.negSucc 1298859029, Int.negSucc 18181402784, Int.negSucc 15619550371,
    Int.negSucc 6158672031, Int.ofNat 608068054, Int.ofNat 2769674458, Int.ofNat 2338207852, Int.ofNat 1335242467, Int.ofNat 597232065, Int.ofNat 221903997, Int.ofNat 70549364,
    Int.ofNat 19341274, Int.ofNat 4689019, Int.ofNat 986574, Int.ofNat 187374, Int.ofNat 30595, Int.ofNat 4593, Int.ofNat 577, Int.ofNat 67,
    Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 348920511196818937, Int.ofNat 594257955956713814, Int.negSucc 304064153766902296, Int.negSucc 105981089562518538, Int.ofNat 519881414054992623, Int.negSucc 798656447661499603, Int.ofNat 845618162740255161, Int.negSucc 670919195284430186,
    Int.ofNat 390662905822466735, Int.negSucc 146799490932943567, Int.ofNat 15409734973874927, Int.ofNat 17549276198457669, Int.negSucc 8442941194221402, Int.negSucc 1337353740659756, Int.ofNat 2307337070776384, Int.negSucc 351802368177561,
    Int.negSucc 333031209776271, Int.ofNat 89051598863386, Int.ofNat 35685533442611, Int.ofNat 13003531601011, Int.negSucc 17887170404568, Int.negSucc 9998030546982, Int.ofNat 10762457065441, Int.ofNat 1007657846848,
    Int.negSucc 3596119890491, Int.ofNat 1133350311873, Int.ofNat 300452839520, Int.negSucc 657638470967, Int.ofNat 361759343390, Int.ofNat 223627192307, Int.negSucc 242663797311, Int.negSucc 91073502097,
    Int.ofNat 143355802814, Int.negSucc 12682903303, Int.negSucc 134018782790, Int.ofNat 77279692814, Int.ofNat 76474521020, Int.negSucc 102667827597, Int.negSucc 522401732, Int.ofNat 96012979308,
    Int.negSucc 34339831908, Int.negSucc 49773295056, Int.ofNat 61876526934, Int.ofNat 21613774661, Int.negSucc 76109498492, Int.negSucc 25605221012, Int.ofNat 62708041779, Int.ofNat 30844257150,
    Int.negSucc 46663096625, Int.negSucc 45090087025, Int.ofNat 14491980820, Int.ofNat 45204858180, Int.ofNat 25671656887, Int.negSucc 5931381827, Int.negSucc 19233564022, Int.negSucc 14386300437,
    Int.negSucc 4633260831, Int.ofNat 1371201790, Int.ofNat 2874045849, Int.ofNat 2202372072, Int.ofNat 1182621259, Int.ofNat 506124247, Int.ofNat 180978206, Int.ofNat 55067821,
    Int.ofNat 14674930, Int.ofNat 3369400, Int.ofNat 695464, Int.ofNat 122684, Int.ofNat 19891, Int.ofNat 2685, Int.ofNat 341, Int.ofNat 34,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 336778401496469551, Int.ofNat 701193473496491595, Int.negSucc 768123091446304992, Int.ofNat 830648988304920499, Int.negSucc 832588027836099386, Int.ofNat 733417232225353919, Int.negSucc 538428283746459373, Int.ofNat 305492220955916840,
    Int.negSucc 112593768232625875, Int.ofNat 7007133112625507, Int.ofNat 19410133794495027, Int.negSucc 8945692244655769, Int.negSucc 2192709235828381, Int.ofNat 3460146517158690, Int.negSucc 636723039531618, Int.negSucc 646152192099883,
    Int.ofNat 267442719801081, Int.ofNat 96619150714336, Int.negSucc 37924983488833, Int.negSucc 42533251402881, Int.ofNat 8753844403143, Int.ofNat 20482435102371, Int.negSucc 7168378079717, Int.negSucc 5575684505905,
    Int.ofNat 3785019713869, Int.negSucc 32167261515, Int.negSucc 967706535998, Int.ofNat 981224858788, Int.negSucc 266313320116, Int.negSucc 474748854503, Int.ofNat 413033080535, Int.negSucc 19085215660,
    Int.negSucc 162046378691, Int.ofNat 108775027969, Int.negSucc 59577985152, Int.negSucc 31541000765, Int.ofNat 82266510732, Int.negSucc 39747967525, Int.negSucc 10184531148, Int.ofNat 62199421209,
    Int.negSucc 32747908629, Int.negSucc 27566342006, Int.ofNat 61926595797, Int.ofNat 553417039, Int.negSucc 78174013176, Int.negSucc 6251724487, Int.ofNat 67600272070, Int.ofNat 15850294401,
    Int.negSucc 54477312389, Int.negSucc 36298446856, Int.ofNat 24353517155, Int.ofNat 45354347228, Int.ofNat 19880699912, Int.negSucc 10569425969, Int.negSucc 19862064290, Int.negSucc 12669651634,
    Int.negSucc 3069531504, Int.ofNat 2040761224, Int.ofNat 2921711357, Int.ofNat 2020286513, Int.ofNat 1024704085, Int.ofNat 417819578, Int.ofNat 142318703, Int.ofNat 41876298,
    Int.ofNat 10528843, Int.ofNat 2364775, Int.ofNat 451297, Int.ofNat 78982, Int.ofNat 11445, Int.ofNat 1565, Int.ofNat 168, Int.ofNat 17,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 354925909423574252, Int.negSucc 699892691493246237, Int.ofNat 665231040404633313, Int.negSucc 595136385918285765, Int.ofNat 482728303169974773, Int.negSucc 336484027374158096, Int.ofNat 184568147234722565, Int.negSucc 63987986789079048,
    Int.negSucc 1451080221573439, Int.ofNat 16274047317013151, Int.negSucc 6396623782985414, Int.negSucc 3201493476350107, Int.ofNat 3989299130921099, Int.negSucc 686244026534710, Int.negSucc 996041152333771, Int.ofNat 498605570897392,
    Int.ofNat 164503964406579, Int.negSucc 146996081501923, Int.negSucc 53497916535532, Int.ofNat 54861668713668, Int.ofNat 19723991863190, Int.negSucc 25634228154284, Int.negSucc 1960788186839, Int.ofNat 8654757444538,
    Int.negSucc 1847452620965, Int.negSucc 1239110937124, Int.ofNat 1091149957760, Int.negSucc 603628031519, Int.negSucc 252037655639, Int.ofNat 673740760853, Int.negSucc 142171754601, Int.negSucc 363892856329,
    Int.ofNat 249499587240, Int.ofNat 15248288335, Int.negSucc 207195849653, Int.ofNat 147213215313, Int.ofNat 77761725553, Int.negSucc 146933469939, Int.ofNat 33408700747, Int.ofNat 95297104295,
    Int.negSucc 62826116907, Int.negSucc 24078213711, Int.ofNat 70296736816, Int.negSucc 16953471685, Int.negSucc 77673471164, Int.ofNat 13142778526, Int.ofNat 68050714204, Int.negSucc 336330499,
    Int.negSucc 59388434859, Int.negSucc 25688089775, Int.ofNat 33977848374, Int.ofNat 44039782346, Int.ofNat 12705716183, Int.negSucc 14881723259, Int.negSucc 19624238066, Int.negSucc 10712454480,
    Int.negSucc 1493644403, Int.ofNat 2622003779, Int.ofNat 2860725011, Int.ofNat 1815626624, Int.ofNat 863250503, Int.ofNat 333283611, Int.ofNat 108985646, Int.ofNat 30148808,
    Int.ofNat 7383706, Int.ofNat 1527447, Int.ofNat 288583, Int.ofNat 44900, Int.ofNat 6593, Int.ofNat 755, Int.ofNat 85, Int.ofNat 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 171712531128543869, Int.ofNat 330424049764214198, Int.negSucc 292118815146758332, Int.ofNat 231753410803035094, Int.negSucc 157538991265442787, Int.ofNat 83547812316514257, Int.negSucc 26083360869710310, Int.negSucc 4308918073145096,
    Int.ofNat 9561781712550067, Int.negSucc 2421370421935401, Int.negSucc 3597372452362596, Int.ofNat 3420681744800524, Int.negSucc 318473004523000, Int.negSucc 1243187489758954, Int.ofNat 625127223736047, Int.ofNat 249670201293469,
    Int.negSucc 284338602046395, Int.negSucc 44454996530860, Int.ofNat 123221359807582, Int.negSucc 3413818810598, Int.negSucc 50545818094294, Int.ofNat 13321900899583, Int.ofNat 14346070931312, Int.negSucc 7915215683955,
    Int.negSucc 1194292041281, Int.ofNat 1894711881627, Int.negSucc 987477731091, Int.ofNat 516499559603, Int.ofNat 414178402020, Int.negSucc 614140594714, Int.negSucc 4611315950, Int.ofNat 226557517096,
    Int.negSucc 58363953578, Int.negSucc 78749611777, Int.ofNat 22541218816, Int.ofNat 57088205523, Int.negSucc 35918755687, Int.negSucc 39749995670, Int.ofNat 74638295724, Int.ofNat 22005434697,
    Int.negSucc 70728569816, Int.ofNat 17595637644, Int.ofNat 63245998720, Int.negSucc 44895374065, Int.negSucc 68735246272, Int.ofNat 35970403370, Int.ofNat 63440527501, Int.negSucc 19501065096,
    Int.negSucc 61096990483, Int.negSucc 11327646346, Int.ofNat 42355068493, Int.ofNat 39715288936, Int.ofNat 5153129391, Int.negSucc 18407570683, Int.negSucc 18818292457, Int.negSucc 8369930829,
    Int.ofNat 14012016, Int.ofNat 3015658241, Int.ofNat 2736506300, Int.ofNat 1579375637, Int.ofNat 704409200, Int.ofNat 258431571, Int.ofNat 79161855, Int.ofNat 21206173,
    Int.ofNat 4768101, Int.ofNat 973117, Int.ofNat 162733, Int.ofNat 25628, Int.ofNat 3130, Int.ofNat 377, Int.ofNat 31, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 50583704412049758, Int.negSucc 94978902416210034, Int.ofNat 77734805346006202, Int.negSucc 53352637948456798, Int.ofNat 27865347907248042, Int.negSucc 7832090522726304, Int.negSucc 2426520446016785, Int.ofNat 3305496419747691,
    Int.ofNat 325572838407094, Int.negSucc 2823430838496346, Int.ofNat 2003311761940189, Int.ofNat 233456778236518, Int.negSucc 1199524193768235, Int.ofNat 504006905369647, Int.ofNat 357184336896534, Int.negSucc 378246554886123,
    Int.negSucc 43658326005740, Int.ofNat 199806116125880, Int.negSucc 45871444921334, Int.negSucc 75196962180901, Int.ofNat 43277906022493, Int.ofNat 15486352466777, Int.negSucc 19252006360015, Int.ofNat 918400892222,
    Int.ofNat 4316129671843, Int.negSucc 1631372256366, Int.ofNat 609098461965, Int.ofNat 42822846772, Int.negSucc 990785692287, Int.ofNat 641978881854, Int.ofNat 280768250917, Int.negSucc 483930216902,
    Int.ofNat 144882374716, Int.ofNat 73476938482, Int.negSucc 182810748232, Int.ofNat 131229474307, Int.ofNat 57548846390, Int.negSucc 116495780349, Int.ofNat 49456882988, Int.ofNat 49970044783,
    Int.negSucc 62311725017, Int.ofNat 18737679144, Int.ofNat 48694756004, Int.negSucc 58838661293, Int.negSucc 51336291157, Int.ofNat 53839024690, Int.ofNat 50605647135, Int.negSucc 37268642459,
    Int.negSucc 56552503224, Int.ofNat 3875319580, Int.ofNat 48023866931, Int.ofNat 33731886269, Int.negSucc 2930193326, Int.negSucc 21147932862, Int.negSucc 16953272434, Int.negSucc 5920326357,
    Int.ofNat 1329907346, Int.ofNat 3280261977, Int.ofNat 2507641018, Int.ofNat 1333636643, Int.ofNat 556840768, Int.ofNat 190542299, Int.ofNat 56078000, Int.ofNat 13753385,
    Int.ofNat 3035819, Int.ofNat 546460, Int.ofNat 92254, Int.ofNat 12017, Int.ofNat 1548, Int.ofNat 137, Int.ofNat 12, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 9655207461607291, Int.ofNat 17569817471967233, Int.negSucc 12971617593769513, Int.ofNat 7178459978863304, Int.negSucc 2262041380986801, Int.negSucc 253464236460546, Int.ofNat 255289480031098, Int.ofNat 886219592337736,
    Int.negSucc 1405460930702790, Int.ofNat 651087581647971, Int.ofNat 488380006241088, Int.negSucc 797876007006104, Int.ofNat 178558818904402, Int.ofNat 426110767413913, Int.negSucc 350162935523601, Int.negSucc 89246895696891,
    Int.ofNat 262899636145660, Int.negSucc 81676629367358, Int.negSucc 99211441948010, Int.ofNat 82824617472227, Int.ofNat 9325137276164, Int.negSucc 35269348330395, Int.ofNat 8493209978175, Int.ofNat 7432682514709,
    Int.negSucc 3744012335124, Int.ofNat 22016667844, Int.negSucc 164258486685, Int.negSucc 403159346005, Int.ofNat 970361244210, Int.negSucc 68565034417, Int.negSucc 663733659021, Int.ofNat 253918803206,
    Int.ofNat 200925815532, Int.negSucc 263988041501, Int.ofNat 77271770281, Int.ofNat 161236913542, Int.negSucc 160775340136, Int.negSucc 34842543261, Int.ofNat 149807844979, Int.negSucc 26976915537,
    Int.negSucc 85169092004, Int.ofNat 60579088382, Int.ofNat 35952631932, Int.negSucc 80132345841, Int.negSucc 30206560770, Int.ofNat 69704292134, Int.ofNat 33519251864, Int.negSucc 53494670999,
    Int.negSucc 48004633859, Int.ofNat 20702795097, Int.ofNat 51134314451, Int.ofNat 24554750261, Int.negSucc 10627774196, Int.negSucc 22254526170, Int.negSucc 14560905827, Int.negSucc 3392043776,
    Int.ofNat 2462282967, Int.ofNat 3308911699, Int.ofNat 2230664788, Int.ofNat 1084584833, Int.ofNat 419789229, Int.ofNat 136575838, Int.ofNat 36705745, Int.ofNat 8779476,
    Int.ofNat 1704417, Int.ofNat 308461, Int.ofNat 42873, Int.ofNat 5882, Int.ofNat 553, Int.ofNat 55, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1368295082106201, Int.negSucc 2421564216703293, Int.ofNat 1644920375906632, Int.negSucc 814223299387721, Int.ofNat 324636097722417, Int.negSucc 289120431432161, Int.ofNat 451636251609599, Int.negSucc 418705674383966,
    Int.ofNat 67537257017134, Int.ofNat 291182364310198, Int.negSucc 266036133949413, Int.negSucc 103136703106087, Int.ofNat 353067061554703, Int.negSucc 180241382262398, Int.negSucc 175570412162706, Int.ofNat 281354971287278,
    Int.negSucc 77057069087164, Int.negSucc 126905897650016, Int.ofNat 118032362388591, Int.ofNat 1365273116512, Int.negSucc 53494600026820, Int.ofNat 21717528486234, Int.ofNat 10327363789621, Int.negSucc 9128578822966,
    Int.ofNat 129260654148, Int.ofNat 599618096823, Int.ofNat 409369187115, Int.ofNat 847302391852, Int.negSucc 1044243970614, Int.negSucc 247660752584, Int.ofNat 597207189221, Int.negSucc 98491219120,
    Int.negSucc 145679775164, Int.ofNat 55993474553, Int.negSucc 1148366247, Int.ofNat 7601721935, Int.negSucc 6525245017, Int.ofNat 18235325603, Int.ofNat 39135681710, Int.negSucc 43595513721,
    Int.negSucc 21591229137, Int.ofNat 63880083071, Int.negSucc 6825285491, Int.negSucc 82325897336, Int.ofNat 3878442644, Int.ofNat 75894601502, Int.ofNat 7268450742, Int.negSucc 64681848521,
    Int.negSucc 31366268343, Int.ofNat 36118986370, Int.ofNat 48914124401, Int.ofNat 14317672972, Int.negSucc 17227658337, Int.negSucc 22266757473, Int.negSucc 11324572180, Int.negSucc 982600201,
    Int.ofNat 3216002106, Int.ofNat 3207197332, Int.ofNat 1891649574, Int.ofNat 843747989, Int.ofNat 306136178, Int.ofNat 90707902, Int.ofNat 23573095, Int.ofNat 4948129,
    Int.ofNat 960376, Int.ofNat 142560, Int.ofNat 20811, Int.ofNat 2071, Int.ofNat 223, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 242623265006869, Int.ofNat 444383024632662, Int.negSucc 350845566109261, Int.ofNat 266220724602499, Int.negSucc 228082473125602, Int.ofNat 212758809292861, Int.negSucc 162413374454994, Int.ofNat 63987677373294,
    Int.ofNat 8950217705732, Int.ofNat 25729158481462, Int.negSucc 125491802199738, Int.ofNat 129311993338668, Int.ofNat 40294012872021, Int.negSucc 231664086748922, Int.ofNat 223903914766504, Int.negSucc 17569838510379,
    Int.negSucc 155897973643436, Int.ofNat 132090890006100, Int.ofNat 2240293874914, Int.negSucc 70550072304912, Int.ofNat 35844198806260, Int.ofNat 12609782279962, Int.negSucc 17208863302783, Int.ofNat 1517740876070,
    Int.ofNat 3107338218123, Int.ofNat 140556767455, Int.negSucc 38349323267, Int.negSucc 1546370034630, Int.ofNat 499161596608, Int.ofNat 994684852730, Int.negSucc 729428958436, Int.negSucc 144490299111,
    Int.ofNat 335616772149, Int.negSucc 223875647823, Int.ofNat 57589470018, Int.ofNat 180079223795, Int.negSucc 173084220562, Int.negSucc 21448123326, Int.ofNat 133945606995, Int.negSucc 51814907034,
    Int.negSucc 44692067858, Int.ofNat 66232119691, Int.negSucc 21441116111, Int.negSucc 75243267567, Int.ofNat 30385945171, Int.ofNat 70246656106, Int.negSucc 18325302773, Int.negSucc 66896001734,
    Int.negSucc 12203847500, Int.ofNat 48298542472, Int.ofNat 43551170706, Int.ofNat 2459484754, Int.negSucc 22496826388, Int.negSucc 20244030306, Int.negSucc 7855308548, Int.ofNat 1071651323,
    Int.ofNat 3717807632, Int.ofNat 2902807603, Int.ofNat 1537915006, Int.ofNat 630365445, Int.ofNat 207579544, Int.ofNat 58830109, Int.ofNat 13394177, Int.ofNat 2790305,
    Int.ofNat 442900, Int.ofNat 68741, Int.ofNat 7234, Int.ofNat 823, Int.ofNat 48, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 108314153327278, Int.negSucc 209228068075999, Int.ofNat 190333836484407, Int.negSucc 166000606546218, Int.ofNat 137144563962678, Int.negSucc 99400409798279, Int.ofNat 52669873812248, Int.negSucc 9284568337474,
    Int.negSucc 17961796371160, Int.ofNat 39699383735740, Int.negSucc 86267447145952, Int.ofNat 156546352406349, Int.negSucc 183019831426681, Int.ofNat 95255668555561, Int.ofNat 68457907070554, Int.negSucc 166323578604578,
    Int.ofNat 111201786877956, Int.ofNat 19682935121274, Int.negSucc 83299348525709, Int.ofNat 43900110001494, Int.ofNat 15270004594492, Int.negSucc 25535733505492, Int.ofNat 4016414178709, Int.ofNat 6474979282176,
    Int.negSucc 1326896038560, Int.negSucc 1730375073144, Int.negSucc 796873073193, Int.ofNat 1507361115808, Int.ofNat 525549696590, Int.negSucc 1210221053127, Int.ofNat 20981976982, Int.ofNat 569262317097,
    Int.negSucc 250263435740, Int.negSucc 74119409967, Int.ofNat 221500831630, Int.negSucc 138921450643, Int.negSucc 95851973942, Int.ofNat 182250136783, Int.ofNat 13780490231, Int.negSucc 130699737501,
    Int.ofNat 36994323128, Int.ofNat 74764202529, Int.negSucc 69129824219, Int.negSucc 60331863643, Int.ofNat 63645857867, Int.ofNat 55990602387, Int.negSucc 46429031561, Int.negSucc 61958131727,
    Int.ofNat 12031064009, Int.ofNat 56356537564, Int.ofNat 32102005926, Int.negSucc 8943541297, Int.negSucc 24910869094, Int.negSucc 17246343573, Int.negSucc 4223790434, Int.ofNat 2781675533,
    Int.ofNat 3778847618, Int.ofNat 2514922474, Int.ofNat 1187992625, Int.ofNat 439584527, Int.ofNat 136548982, Int.ofNat 33854757, Int.ofNat 7579620, Int.ofNat 1288445,
    Int.ofNat 212536, Int.ofNat 23654, Int.ofNat 2840, Int.ofNat 176, Int.ofNat 13, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2314837316703, Int.negSucc 9026141021502, Int.ofNat 21636038354390, Int.negSucc 40939591476467, Int.ofNat 65196904307871, Int.negSucc 91585037462671, Int.ofNat 115420934439601, Int.negSucc 131069476806889,
    Int.ofNat 135609798631918, Int.negSucc 128524233598395, Int.ofNat 104524267595269, Int.negSucc 50070046664192, Int.negSucc 37153014021993, Int.ofNat 119832947213957, Int.negSucc 133837456120154, Int.ofNat 56658410926748,
    Int.ofNat 47365836597518, Int.negSucc 85184540427624, Int.ofNat 39096845806836, Int.ofNat 20738956401523, Int.negSucc 31670372924895, Int.ofNat 6197622168384, Int.ofNat 9631611393912, Int.negSucc 3715851076463,
    Int.negSucc 3249805795539, Int.ofNat 755500781571, Int.ofNat 2555468634871, Int.negSucc 888423535121, Int.negSucc 1468978866795, Int.ofNat 889059159207, Int.ofNat 387585914575, Int.negSucc 403183539670,
    Int.negSucc 4086613193, Int.ofNat 48928788552, Int.negSucc 1201139505, Int.ofNat 33216429193, Int.negSucc 494523653, Int.ofNat 14865615546, Int.negSucc 18994801755, Int.negSucc 30673857986,
    Int.ofNat 49624336250, Int.ofNat 13220762006, Int.negSucc 80731884690, Int.negSucc 14991401643, Int.ofNat 79704394111, Int.ofNat 22826455140, Int.negSucc 66593034939, Int.negSucc 42528938718,
    Int.ofNat 34494666757, Int.ofNat 55596790214, Int.ofNat 18657978012, Int.negSucc 18653290212, Int.negSucc 25429304122, Int.negSucc 12761663518, Int.negSucc 827813074, Int.ofNat 3794570789,
    Int.ofNat 3615579898, Int.ofNat 2035867120, Int.ofNat 859877548, Int.ofNat 294790335, Int.ofNat 79988471, Int.ofNat 19280983, Int.ofNat 3516638, Int.ofNat 616442,
    Int.ofNat 72577, Int.ofNat 9182, Int.ofNat 596, Int.ofNat 50, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 63907979458117, Int.ofNat 128014272656103, Int.negSucc 128191843988339, Int.ofNat 126950136076739, Int.negSucc 122322519532643, Int.ofNat 111775478968971, Int.negSucc 93012448404694, Int.ofNat 64714883662323,
    Int.negSucc 27726221710316, Int.negSucc 15191431486167, Int.ofNat 58794819227960, Int.negSucc 92868501319484, Int.ofNat 99821408977915, Int.negSucc 64223980108176, Int.negSucc 4878701393780, Int.ofNat 64425437531920,
    Int.negSucc 68973569074028, Int.ofNat 20801351209685, Int.ofNat 27638687389926, Int.negSucc 32223825926137, Int.ofNat 5023916224565, Int.ofNat 12532476282794, Int.negSucc 6096338152702, Int.negSucc 4234443760478,
    Int.ofNat 2788665084391, Int.ofNat 2912727969348, Int.negSucc 2476966387079, Int.negSucc 1399096038475, Int.ofNat 2079785072140, Int.negSucc 73366343885, Int.negSucc 932912763107, Int.ofNat 405131670166,
    Int.ofNat 24236443523, Int.negSucc 87761671794, Int.ofNat 236279785898, Int.negSucc 154844700824, Int.negSucc 118560518432, Int.ofNat 188770952368, Int.negSucc 6685066316, Int.negSucc 104177943209,
    Int.ofNat 58181367530, Int.ofNat 14416650654, Int.negSucc 81843451540, Int.ofNat 13349389790, Int.ofNat 79963303951, Int.negSucc 8891285973, Int.negSucc 74151309941, Int.negSucc 18769376532,
    Int.ofNat 52630557143, Int.ofNat 49644136574, Int.ofNat 2302136450, Int.negSucc 26106544276, Int.negSucc 22473127520, Int.negSucc 7955149457, Int.ofNat 1863256025, Int.ofNat 4374369475,
    Int.ofNat 3135819420, Int.ofNat 1548439462, Int.ofNat 591569814, Int.ofNat 176792584, Int.ofNat 45992851, Int.ofNat 9020981, Int.ofNat 1680563, Int.ofNat 209407,
    Int.ofNat 27878, Int.ofNat 1888, Int.ofNat 170, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16726387526759, Int.negSucc 31417042641265, Int.ofNat 25278437131975, Int.negSucc 14963137052269, Int.ofNat 637505275997, Int.ofNat 17054701233627, Int.negSucc 36486317391188, Int.ofNat 54914700754787,
    Int.negSucc 68323190067100, Int.ofNat 72237449506377, Int.negSucc 62364597236957, Int.ofNat 36682681949913, Int.ofNat 1533774767879, Int.negSucc 39180237048640, Int.ofNat 55925652245976, Int.negSucc 38572240365060,
    Int.negSucc 880430876885, Int.ofNat 29482856259496, Int.negSucc 24841604399595, Int.negSucc 89850909838, Int.ofNat 13993380353375, Int.negSucc 6151915917165, Int.negSucc 5584192302133, Int.ofNat 4851099992994,
    Int.ofNat 2726027388127, Int.negSucc 4109349388703, Int.negSucc 614233827754, Int.ofNat 2898923603278, Int.negSucc 775420511159, Int.negSucc 1316920430358, Int.ofNat 873958822348, Int.ofNat 200156930430,
    Int.negSucc 349008970173, Int.ofNat 205594611964, Int.negSucc 68167195728, Int.negSucc 173519206170, Int.ofNat 222516212807, Int.ofNat 65365196248, Int.negSucc 190900974151, Int.ofNat 12825505842,
    Int.ofNat 114514262970, Int.negSucc 61975935322, Int.negSucc 81339944234, Int.ofNat 65002645342, Int.ofNat 68597048301, Int.negSucc 49406604444, Int.negSucc 70589679942, Int.ofNat 14492250939,
    Int.ofNat 64092801499, Int.ofNat 33572000562, Int.negSucc 13087482647, Int.negSucc 28602329741, Int.negSucc 18034899672, Int.negSucc 3131560125, Int.ofNat 3933619510, Int.ofNat 4245892506,
    Int.ofNat 2551718274, Int.ofNat 1101791605, Int.ofNat 365667768, Int.ofNat 102996081, Int.ofNat 21783720, Int.ofNat 4314182, Int.ofNat 569228, Int.ofNat 79668,
    Int.ofNat 5619, Int.ofNat 529, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22271893237119, Int.negSucc 45122299361755, Int.ofNat 46744305713891, Int.negSucc 48811299538645, Int.ofNat 50466164104299, Int.negSucc 50393559484586, Int.ofNat 47156150568382, Int.negSucc 39344084993416,
    Int.ofNat 26243881778297, Int.negSucc 8456619717732, Int.negSucc 11446420986314, Int.ofNat 28578256530983, Int.negSucc 36528439207005, Int.ofNat 29943894505369, Int.negSucc 9858075722462, Int.negSucc 12906395538324,
    Int.ofNat 22571791895384, Int.negSucc 12622625579976, Int.negSucc 5127073937595, Int.ofNat 11810730122648, Int.negSucc 2854909603200, Int.negSucc 7150807470802, Int.ofNat 5379963955536, Int.ofNat 3234914631711,
    Int.negSucc 5818288981880, Int.ofNat 492032643836, Int.ofNat 3575574485512, Int.negSucc 1948378900354, Int.negSucc 1129838243562, Int.ofNat 1363019037601, Int.ofNat 62805648425, Int.negSucc 488056383656,
    Int.ofNat 65008795380, Int.ofNat 79821827815, Int.ofNat 7325889248, Int.ofNat 40145571961, Int.ofNat 1946920647, Int.negSucc 58244473135, Int.negSucc 20762862102, Int.ofNat 65704209134,
    Int.ofNat 9577909072, Int.negSucc 88560875117, Int.negSucc 12207722042, Int.ofNat 88813155319, Int.ofNat 21156416570, Int.negSucc 76293493665, Int.negSucc 42500059228, Int.ofNat 44067612848,
    Int.ofNat 60680432890, Int.ofNat 14899233384, Int.negSucc 24852867169, Int.negSucc 28104482609, Int.negSucc 11620308941, Int.ofNat 1131796435, Int.ofNat 4810560277, Int.ofNat 3807912113,
    Int.ofNat 1899093169, Int.ofNat 707705261, Int.ofNat 216723825, Int.ofNat 49589001, Int.ofNat 10445674, Int.ofNat 1460256, Int.ofNat 214661, Int.ofNat 15757,
    Int.ofNat 1546, Int.ofNat 31, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 11723700350454, Int.ofNat 22870894775811, Int.negSucc 21159706008479, Int.ofNat 18086642694528, Int.negSucc 13551087035633, Int.ofNat 7415619512603, Int.ofNat 52979924475, Int.negSucc 8236155897501,
    Int.ofNat 15841317744260, Int.negSucc 21101453030685, Int.ofNat 22095334105662, Int.negSucc 17500678191013, Int.ofNat 7854790654102, Int.ofNat 3753284543126, Int.negSucc 11640618474874, Int.ofNat 11118864521732,
    Int.negSucc 2677822589046, Int.negSucc 5796544831335, Int.ofNat 6000472833869, Int.ofNat 1668573243367, Int.negSucc 7246807188694, Int.ofNat 3365079248049, Int.ofNat 4772263070248, Int.negSucc 6715800008000,
    Int.ofNat 749706257538, Int.ofNat 4523635444165, Int.negSucc 3258934093766, Int.negSucc 859750047780, Int.ofNat 2110660868992, Int.negSucc 571912039039, Int.negSucc 540665773639, Int.ofNat 266588593413,
    Int.ofNat 39695815080, Int.ofNat 174777400722, Int.negSucc 101378602647, Int.negSucc 197787869445, Int.ofNat 175764645073, Int.ofNat 63007764668, Int.negSucc 127574892156, Int.ofNat 26068955748,
    Int.ofNat 31287914265, Int.negSucc 72066543650, Int.ofNat 13870205421, Int.ofNat 81385767487, Int.negSucc 17258651162, Int.negSucc 80908323692, Int.negSucc 10272615015, Int.ofNat 64520451370,
    Int.ofNat 49806126480, Int.negSucc 6654222134, Int.negSucc 32687481433, Int.negSucc 22414476899, Int.negSucc 5107778656, Int.ofNat 3926395190, Int.ofNat 5044709360, Int.ofNat 3014256477,
    Int.ofNat 1280746608, Int.ofNat 428772737, Int.ofNat 106556925, Int.ofNat 23890501, Int.ofNat 3540735, Int.ofNat 546242, Int.ofNat 41698, Int.ofNat 4261,
    Int.ofNat 87, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2900073510794, Int.ofNat 6193553804217, Int.negSucc 7199704107474, Int.ofNat 8837707017926, Int.negSucc 10741568173782, Int.ofNat 12701797478950, Int.negSucc 14084137821760, Int.ofNat 14469419103549,
    Int.negSucc 13184150066134, Int.ofNat 10122699287508, Int.negSucc 5427687482578, Int.ofNat 232708749708, Int.ofNat 3933303555937, Int.negSucc 5346337206742, Int.ofNat 3524846320091, Int.negSucc 95701442560,
    Int.negSucc 1670959813895, Int.negSucc 426616415770, Int.ofNat 4262058680346, Int.negSucc 4747398515157, Int.negSucc 351780908074, Int.ofNat 6267624733781, Int.negSucc 6046313923479, Int.negSucc 281902103855,
    Int.ofNat 5351468922495, Int.negSucc 3882992689031, Int.negSucc 1021021066584, Int.ofNat 2948101936975, Int.negSucc 1157108736088, Int.negSucc 762851437926, Int.ofNat 818725462534, Int.negSucc 84890983704,
    Int.negSucc 5007213775, Int.negSucc 34690790582, Int.negSucc 259080626863, Int.ofNat 258992631916, Int.ofNat 169679317845, Int.negSucc 274349302400, Int.negSucc 36631028651, Int.ofNat 171411198366,
    Int.negSucc 53376225685, Int.negSucc 100780671805, Int.ofNat 76832996111, Int.ofNat 71401885149, Int.negSucc 67753760265, Int.negSucc 72031586948, Int.ofNat 33784261059, Int.ofNat 74293441440,
    Int.ofNat 24528124870, Int.negSucc 25365825533, Int.negSucc 32054630803, Int.negSucc 15064710933, Int.ofNat 485645835, Int.ofNat 5683111368, Int.ofNat 4367453336, Int.ofNat 2164069139,
    Int.ofNat 797892618, Int.ofNat 216393118, Int.ofNat 51686157, Int.ofNat 8126376, Int.ofNat 1314678, Int.ofNat 104292, Int.ofNat 11086, Int.ofNat 230,
    Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6112902683019, Int.negSucc 12216464697330, Int.ofNat 12139396656352, Int.negSucc 11925773644886, Int.ofNat 11414849943035, Int.negSucc 10482391603920, Int.ofNat 8954489615808, Int.negSucc 6830881208562,
    Int.ofNat 4154780928656, Int.negSucc 1290727204292, Int.negSucc 1355592665108, Int.ofNat 3195166646218, Int.negSucc 3958123107381, Int.ofNat 3734724093820, Int.negSucc 3171764133383, Int.ofNat 3045060151993,
    Int.negSucc 3288708656267, Int.ofNat 2822697509009, Int.negSucc 91027498843, Int.negSucc 4123154425032, Int.ofNat 6520576245186, Int.negSucc 3939983549146, Int.negSucc 2080909990177, Int.ofNat 5662910088568,
    Int.negSucc 3550107472452, Int.negSucc 1416677934809, Int.ofNat 3406530456847, Int.negSucc 1313178857837, Int.negSucc 1071515550853, Int.ofNat 1222619691097, Int.negSucc 66169375875, Int.negSucc 396858517620,
    Int.ofNat 84510186401, Int.negSucc 9213627788, Int.ofNat 137579906730, Int.ofNat 83995163742, Int.negSucc 210539716225, Int.negSucc 54424659180, Int.ofNat 170929601097, Int.ofNat 2886823563,
    Int.negSucc 139110578742, Int.ofNat 12954044825, Int.ofNat 115452097670, Int.negSucc 5277831347, Int.negSucc 97940164592, Int.negSucc 22933177391, Int.ofNat 68862903056, Int.ofNat 58574442214,
    Int.negSucc 2128199498, Int.negSucc 35134155657, Int.negSucc 27378855398, Int.negSucc 6427182762, Int.ofNat 4810948066, Int.ofNat 5685159869, Int.ofNat 3404959109, Int.ofNat 1396649961,
    Int.ofNat 415773900, Int.ofNat 105914167, Int.ofNat 17676891, Int.ofNat 2996670, Int.ofNat 246862, Int.ofNat 27267, Int.ofNat 578, Int.ofNat 25,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2761430459496, Int.ofNat 5358508054569, Int.negSucc 4844638999801, Int.ofNat 3994290407032, Int.negSucc 2780133609779, Int.ofNat 1269528518148, Int.ofNat 516635764408, Int.negSucc 2363345359400,
    Int.ofNat 4160247065761, Int.negSucc 5535247097363, Int.ofNat 6399175393849, Int.negSucc 6427184907249, Int.ofNat 5802129661624, Int.negSucc 4448644554538, Int.ofNat 2727015686533, Int.negSucc 545687028392,
    Int.negSucc 1931683166525, Int.ofNat 4408837426957, Int.negSucc 5826261687184, Int.ofNat 4611758151490, Int.negSucc 653855760781, Int.negSucc 3994403932094, Int.ofNat 5447290233081, Int.negSucc 2491983666425,
    Int.negSucc 1914344458989, Int.ofNat 3452899264070, Int.negSucc 1273379997873, Int.negSucc 1197482078004, Int.ofNat 1289484820315, Int.ofNat 13801917846, Int.negSucc 570932959696, Int.ofNat 72064641846,
    Int.ofNat 314903935540, Int.ofNat 7940254134, Int.negSucc 216714444732, Int.ofNat 2666994534, Int.ofNat 96607522407, Int.negSucc 12370304178, Int.negSucc 12881257366, Int.negSucc 30354607511,
    Int.negSucc 39497480428, Int.ofNat 58057607677, Int.ofNat 61920644582, Int.negSucc 56624591229, Int.negSucc 76142648506, Int.ofNat 24228718712, Int.ofNat 78833664959, Int.ofNat 34730790222,
    Int.negSucc 26078268939, Int.negSucc 38513521511, Int.negSucc 16916956467, Int.ofNat 1302726945, Int.ofNat 6431938080, Int.ofNat 4965887788, Int.ofNat 2298929864, Int.ofNat 756630966,
    Int.ofNat 205827988, Int.ofNat 36487226, Int.ofNat 6476980, Int.ofNat 553659, Int.ofNat 63486, Int.ofNat 1366, Int.ofNat 63, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2652085322923, Int.ofNat 5448577047517, Int.negSucc 5681077361282, Int.ofNat 6148470661909, Int.negSucc 6598780087114, Int.ofNat 7109984216189, Int.negSucc 7385068751598, Int.ofNat 7434511719971,
    Int.negSucc 6978291022764, Int.ofNat 6026180663062, Int.negSucc 4465146782942, Int.ofNat 2420465615984, Int.negSucc 86277040905, Int.negSucc 2274062170122, Int.ofNat 4200438799205, Int.negSucc 5396099659357,
    Int.ofNat 5294990863562, Int.negSucc 3724883959768, Int.ofNat 665930754013, Int.ofNat 2839660463058, Int.negSucc 4997012224268, Int.ofNat 4217041875972, Int.negSucc 749963765757, Int.negSucc 2685952193856,
    Int.ofNat 3276831803592, Int.negSucc 1078051762162, Int.negSucc 1249695252394, Int.ofNat 1343851998504, Int.negSucc 42719264142, Int.negSucc 483621370395, Int.ofNat 28302414826, Int.ofNat 367812376944,
    Int.ofNat 11337768019, Int.negSucc 462710479759, Int.ofNat 159406916349, Int.ofNat 342321501296, Int.negSucc 245288474594, Int.negSucc 141510492554, Int.ofNat 171633160739, Int.negSucc 13200158808,
    Int.negSucc 84808760078, Int.ofNat 78598068041, Int.ofNat 43057342684, Int.negSucc 91218302948, Int.negSucc 48130616641, Int.ofNat 69904594020, Int.ofNat 74503683774, Int.negSucc 2124857909,
    Int.negSucc 43054215590, Int.negSucc 29634411684, Int.negSucc 5865944151, Int.ofNat 5803695709, Int.ofNat 6660368692, Int.ofNat 3555705072, Int.ofNat 1305483716, Int.ofNat 379788446,
    Int.ofNat 71545324, Int.ofNat 13289296, Int.ofNat 1177838, Int.ofNat 140090, Int.ofNat 3066, Int.ofNat 144, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2822820449696, Int.negSucc 5603058538964, Int.ofNat 5389463008531, Int.negSucc 5058700202606, Int.ofNat 4493517411157, Int.negSucc 3740120810202, Int.ofNat 2682290264049, Int.negSucc 1410102863453,
    Int.negSucc 120561712491, Int.ofNat 1713769422519, Int.negSucc 3266882430548, Int.ofNat 4480610075821, Int.negSucc 5127987790401, Int.ofNat 4972587556392, Int.negSucc 3863915210916, Int.ofNat 1936528762080,
    Int.ofNat 564798009094, Int.negSucc 2896627263914, Int.ofNat 4286098232171, Int.negSucc 3916466856795, Int.ofNat 1672925048738, Int.ofNat 1267342125513, Int.negSucc 3207469678504, Int.ofNat 2612294681968,
    Int.negSucc 358114205366, Int.negSucc 1469895253961, Int.ofNat 1433818563882, Int.negSucc 90187418339, Int.negSucc 507288030894, Int.ofNat 123103890020, Int.ofNat 208142232830, Int.ofNat 34483570468,
    Int.negSucc 416686049981, Int.ofNat 172707633818, Int.ofNat 444070978032, Int.negSucc 358224919925, Int.negSucc 269257541118, Int.ofNat 324553884614, Int.ofNat 72031177516, Int.negSucc 222699355995,
    Int.ofNat 30222355245, Int.ofNat 147169394958, Int.negSucc 53932503531, Int.negSucc 115663106622, Int.ofNat 28019396054, Int.ofNat 99963810904, Int.ofNat 33718965835, Int.negSucc 35142023759,
    Int.negSucc 41446610442, Int.negSucc 17142775768, Int.ofNat 2828683772, Int.ofNat 8098011822, Int.ofNat 5160410788, Int.ofNat 2137797718, Int.ofNat 666141192, Int.ofNat 133404077,
    Int.ofNat 25909910, Int.ofNat 2379057, Int.ofNat 293278, Int.ofNat 6524, Int.ofNat 315, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 703086295026, Int.negSucc 1451674401627, Int.ofNat 1698759470028, Int.negSucc 2017319234675, Int.ofNat 2507130826379, Int.negSucc 2993688126325, Int.ofNat 3559740249522, Int.negSucc 3961953721363,
    Int.ofNat 4263921510821, Int.negSucc 4171138864208, Int.ofNat 3766002374249, Int.negSucc 2814936436235, Int.ofNat 1511096593806, Int.ofNat 124975339528, Int.negSucc 1735542877541, Int.ofNat 2949304706033,
    Int.negSucc 3443481367739, Int.ofNat 2795544480190, Int.negSucc 1299345185904, Int.negSucc 805517471634, Int.ofNat 2311385347110, Int.negSucc 2556205773897, Int.ofNat 1266966000750, Int.ofNat 653427917166,
    Int.negSucc 1573247884286, Int.ofNat 1106412858502, Int.ofNat 150130670720, Int.negSucc 713251778217, Int.ofNat 220373526013, Int.ofNat 213300562392, Int.negSucc 73102724647, Int.negSucc 214054743552,
    Int.ofNat 171759152587, Int.ofNat 276176014657, Int.negSucc 330558304173, Int.negSucc 220404616529, Int.ofNat 326684930661, Int.ofNat 102526013599, Int.negSucc 254153437489, Int.negSucc 30552757252,
    Int.ofNat 184836770586, Int.ofNat 12114061521, Int.negSucc 137994677394, Int.negSucc 32261599512, Int.ofNat 93596560251, Int.ofNat 71549795264, Int.negSucc 10772274535, Int.negSucc 47763332676,
    Int.negSucc 31910468092, Int.negSucc 3406337931, Int.ofNat 8669466156, Int.ofNat 7011592349, Int.ofNat 3326085017, Int.ofNat 1111908685, Int.ofNat 236762053, Int.ofNat 48046698,
    Int.ofNat 4566479, Int.ofNat 583060, Int.ofNat 13185, Int.ofNat 653, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1586003401573, Int.ofNat 3194405245229, Int.negSucc 3136852026020, Int.ofNat 3098101467447, Int.negSucc 2949196665787, Int.ofNat 2746857931994, Int.negSucc 2391807226609, Int.ofNat 1893471686041,
    Int.negSucc 1239813673692, Int.ofNat 407480800979, Int.ofNat 453349768223, Int.negSucc 1376081441927, Int.ofNat 2017358116938, Int.negSucc 2445818521426, Int.ofNat 2253821045895, Int.negSucc 1671683805700,
    Int.ofNat 547336757335, Int.ofNat 622040053952, Int.negSucc 1536871889425, Int.ofNat 1768910940388, Int.negSucc 1091706815913, Int.negSucc 8365086519, Int.ofNat 1010024009702, Int.negSucc 1086419219848,
    Int.ofNat 314516106487, Int.ofNat 489594235142, Int.negSucc 649768295421, Int.ofNat 34566130986, Int.ofNat 468736292984, Int.negSucc 196773780221, Int.negSucc 214765408754, Int.ofNat 296851538564,
    Int.ofNat 18749667897, Int.negSucc 307713538635, Int.ofNat 44032931743, Int.ofNat 215968104861, Int.negSucc 32101611342, Int.negSucc 147858440212, Int.negSucc 13985714610, Int.ofNat 113577586725,
    Int.ofNat 52551734799, Int.negSucc 87910279820, Int.negSucc 80855615269, Int.ofNat 45705342394, Int.ofNat 96649194817, Int.ofNat 29966478004, Int.negSucc 43650083175, Int.negSucc 48225254013,
    Int.negSucc 13443570840, Int.ofNat 7602338227, Int.ofNat 8887231288, Int.ofNat 4922341479, Int.ofNat 1768229300, Int.ofNat 400300509, Int.ofNat 84812049, Int.ofNat 8336031,
    Int.ofNat 1101732, Int.ofNat 25332, Int.ofNat 1284, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 311719122903, Int.negSucc 639165798506, Int.ofNat 482363980881, Int.negSucc 358207284184, Int.ofNat 61222155236, Int.ofNat 191760196448, Int.negSucc 597505947587, Int.ofNat 918050339282,
    Int.negSucc 1319086211033, Int.ofNat 1550880332968, Int.negSucc 1728641960700, Int.ofNat 1646845947516, Int.negSucc 1382094734104, Int.ofNat 882940575619, Int.negSucc 233431810647, Int.negSucc 384996956161,
    Int.ofNat 882737193984, Int.negSucc 988695039037, Int.ofNat 760795589194, Int.negSucc 230028541987, Int.negSucc 306122469571, Int.ofNat 479845503625, Int.negSucc 287725652259, Int.negSucc 196660597057,
    Int.ofNat 402829881295, Int.negSucc 88241541235, Int.negSucc 355943000662, Int.ofNat 563075769955, Int.negSucc 60395772186, Int.negSucc 514506792359, Int.ofNat 463228461228, Int.negSucc 6310553819,
    Int.negSucc 423970017864, Int.ofNat 339683799141, Int.ofNat 138802515276, Int.negSucc 319633400417, Int.ofNat 26266190645, Int.ofNat 135354447049, Int.negSucc 49540005698, Int.ofNat 14193746573,
    Int.ofNat 32250541407, Int.negSucc 85273268423, Int.negSucc 39909524207, Int.ofNat 94655993669, Int.ofNat 81941461216, Int.negSucc 25481163047, Int.negSucc 63016619761, Int.negSucc 27156681536,
    Int.ofNat 4103904791, Int.ofNat 10448624834, Int.ofNat 6938120282, Int.ofNat 2682044718, Int.ofNat 645263864, Int.ofNat 142618762, Int.ofNat 14482660, Int.ofNat 1980166,
    Int.ofNat 46302, Int.ofNat 2403, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 608008496211, Int.negSucc 1218910786629, Int.ofNat 1270802282722, Int.negSucc 1317016962812, Int.ofNat 1399617204677, Int.negSucc 1441859234350, Int.ofNat 1493103526319, Int.negSucc 1451152675494,
    Int.ofNat 1381151953139, Int.negSucc 1172364671921, Int.ofNat 913993902459, Int.negSucc 532744831211, Int.ofNat 135466973382, Int.ofNat 257736576543, Int.negSucc 578139812212, Int.ofNat 705221089565,
    Int.negSucc 723276863469, Int.ofNat 491554140185, Int.negSucc 294672609205, Int.ofNat 43246024746, Int.ofNat 31179135666, Int.negSucc 13034471672, Int.ofNat 79882693512, Int.negSucc 152717857325,
    Int.ofNat 457531361399, Int.negSucc 474472851593, Int.ofNat 157944919985, Int.ofNat 362245849179, Int.negSucc 768366619266, Int.ofNat 419811114202, Int.ofNat 301544586548, Int.negSucc 629347409571,
    Int.ofNat 404505754965, Int.ofNat 214535995335, Int.negSucc 603181366545, Int.ofNat 143833031452, Int.ofNat 382200534623, Int.negSucc 233609240618, Int.negSucc 117420786075, Int.ofNat 189221122304,
    Int.negSucc 28038223303, Int.negSucc 146218136884, Int.ofNat 57871953341, Int.ofNat 136141861343, Int.ofNat 7470382411, Int.negSucc 72838008396, Int.negSucc 43602348181, Int.negSucc 2423975785,
    Int.ofNat 11287949557, Int.ofNat 9328052504, Int.ofNat 3884636236, Int.ofNat 992392611, Int.ofNat 228621882, Int.ofNat 23962182, Int.ofNat 3387590, Int.ofNat 80575,
    Int.ofNat 4281, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 641144113422, Int.ofNat 1263547890864, Int.negSucc 1238238350967, Int.ofNat 1165014729895, Int.negSucc 1086503048393, Int.ofNat 932070112448, Int.negSucc 782580462362, Int.ofNat 523340178684,
    Int.negSucc 302986597145, Int.negSucc 44785523328, Int.ofNat 282914768572, Int.negSucc 626213532667, Int.ofNat 766071520691, Int.negSucc 947851451817, Int.ofNat 877701187284, Int.negSucc 784129891371,
    Int.ofNat 529643511784, Int.negSucc 223364719594, Int.negSucc 21615608602, Int.ofNat 337978452808, Int.negSucc 424380494364, Int.ofNat 590525474655, Int.negSucc 526717255768, Int.ofNat 358650051217,
    Int.negSucc 55963668393, Int.negSucc 472490388449, Int.ofNat 707085032899, Int.negSucc 591738327934, Int.ofNat 53569982174, Int.ofNat 683023217822, Int.negSucc 716991747861, Int.ofNat 145615067680,
    Int.ofNat 422082042212, Int.negSucc 692123722830, Int.ofNat 114171697144, Int.ofNat 610054775168, Int.negSucc 352714121401, Int.negSucc 301519536069, Int.ofNat 333375345361, Int.ofNat 81486469828,
    Int.negSucc 249369807422, Int.negSucc 10282875461, Int.ofNat 182744980148, Int.ofNat 52213129058, Int.negSucc 75006258863, Int.negSucc 61124973325, Int.negSucc 12148353981, Int.ofNat 11020899474,
    Int.ofNat 11983498130, Int.ofNat 5378992748, Int.ofNat 1457186936, Int.ofNat 349581097, Int.ofNat 37778221, Int.ofNat 5519668, Int.ofNat 133581, Int.ofNat 7265,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 118353102384, Int.ofNat 173250469279, Int.negSucc 302624521314, Int.ofNat 304032053996, Int.negSucc 489661166653, Int.ofNat 543601410370, Int.negSucc 755644925302, Int.ofNat 829748190943,
    Int.negSucc 1005345592759, Int.ofNat 1040800093081, Int.negSucc 1085777369229, Int.ofNat 1012825975669, Int.negSucc 842859458251, Int.ofNat 632499464880, Int.negSucc 257147164982, Int.negSucc 17406260738,
    Int.ofNat 429156733233, Int.negSucc 601936948498, Int.ofNat 782246996370, Int.negSucc 717893347195, Int.ofNat 501345654422, Int.negSucc 220060766421, Int.negSucc 253194255761, Int.ofNat 533759882682,
    Int.negSucc 724761555783, Int.ofNat 594573532420, Int.negSucc 35801554240, Int.negSucc 427939905948, Int.ofNat 776908432882, Int.negSucc 527115515466, Int.negSucc 264313804885, Int.ofNat 611060518668,
    Int.negSucc 513939702326, Int.negSucc 57379208928, Int.ofNat 695383351166, Int.negSucc 351820367324, Int.negSucc 460576197762, Int.ofNat 420163366131, Int.ofNat 208500226546, Int.negSucc 327708481430,
    Int.negSucc 95067458953, Int.ofNat 214721792534, Int.ofNat 102428879972, Int.negSucc 68720939980, Int.negSucc 77722566033, Int.negSucc 24623102743, Int.ofNat 9406659766, Int.ofNat 14741088981,
    Int.ofNat 7129151424, Int.ofNat 2044074017, Int.ofNat 510159095, Int.ofNat 56782422, Int.ofNat 8570533, Int.ofNat 211092, Int.ofNat 11753, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 533025082582, Int.negSucc 1048026856814, Int.ofNat 1063459821978, Int.negSucc 1031385702654, Int.ofNat 1037106436367, Int.negSucc 962584526742, Int.ofNat 935034036994, Int.negSucc 780793041503,
    Int.ofNat 689725987573, Int.negSucc 431372386582, Int.ofNat 263266786762, Int.ofNat 72689989099, Int.negSucc 281085857704, Int.ofNat 582725779480, Int.negSucc 728562504775, Int.ofNat 819899928550,
    Int.negSucc 781405965585, Int.ofNat 547755692628, Int.negSucc 301318862168, Int.negSucc 132655308948, Int.ofNat 418254218321, Int.negSucc 656760130261, Int.ofNat 692071256880, Int.negSucc 390503967807,
    Int.ofNat 74731618856, Int.ofNat 457789915465, Int.negSucc 666309484578, Int.ofNat 483320125802, Int.negSucc 116819031856, Int.negSucc 539448002536, Int.ofNat 623528919379, Int.negSucc 172118577829,
    Int.negSucc 275385321756, Int.ofNat 591142649265, Int.negSucc 232275116693, Int.negSucc 523485419581, Int.ofNat 426436559139, Int.ofNat 307618767406, Int.negSucc 368445359830, Int.negSucc 174892303868,
    Int.ofNat 230136964931, Int.ofNat 149988321734, Int.negSucc 55658856515, Int.negSucc 91557626446, Int.negSucc 38736838558, Int.ofNat 6459298575, Int.ofNat 17406218601, Int.ofNat 9055001076,
    Int.ofNat 2740724167, Int.ofNat 710889739, Int.ofNat 81402438, Int.ofNat 12687837, Int.ofNat 318128, Int.ofNat 18133, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 58876622452, Int.ofNat 147759756479, Int.negSucc 73174402103, Int.ofNat 55658750173, Int.ofNat 59479754944, Int.negSucc 125769264606, Int.ofNat 269286490898, Int.negSucc 375578663457,
    Int.ofNat 514982935618, Int.negSucc 629687580329, Int.ofNat 703789403406, Int.negSucc 766244716280, Int.ofNat 699316493248, Int.negSucc 639802225684, Int.ofNat 397591444542, Int.negSucc 196161114704,
    Int.negSucc 131255046454, Int.ofNat 378018625933, Int.negSucc 555701117512, Int.ofNat 651348748871, Int.negSucc 464567590374, Int.ofNat 288028337563, Int.ofNat 140807235238, Int.negSucc 407297176886,
    Int.ofNat 538482230809, Int.negSucc 495462002478, Int.ofNat 36791458542, Int.ofNat 273419651903, Int.negSucc 524645105665, Int.ofNat 419194260463, Int.ofNat 138137990364, Int.negSucc 417886720820,
    Int.ofNat 355831244900, Int.negSucc 46340689932, Int.negSucc 465588597724, Int.ofNat 355140037203, Int.ofNat 343559284364, Int.negSucc 369029871812, Int.negSucc 228640974953, Int.ofNat 231907336091,
    Int.ofNat 187006080245, Int.negSucc 39685255150, Int.negSucc 101411402129, Int.negSucc 52834707726, Int.ofNat 2506938475, Int.ofNat 19785665180, Int.ofNat 11035206991, Int.ofNat 3514251682,
    Int.ofNat 946287299, Int.ofNat 111347573, Int.ofNat 17915900, Int.ofNat 457434, Int.ofNat 26696, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 309002058681, Int.ofNat 580797870914, Int.negSucc 624689219233, Int.ofNat 589817424985, Int.negSucc 633590336413, Int.ofNat 586810545878, Int.negSucc 611573241363, Int.ofNat 531774265693,
    Int.negSucc 508904530668, Int.ofNat 377845703229, Int.negSucc 280998787599, Int.ofNat 104277668108, Int.ofNat 64743799627, Int.negSucc 231682875976, Int.ofNat 413802988176, Int.negSucc 464391069901,
    Int.ofNat 547367182038, Int.negSucc 392547063014, Int.ofNat 290638119293, Int.ofNat 5899008057, Int.negSucc 223324755662, Int.ofNat 386952657318, Int.negSucc 479357682446, Int.ofNat 268151461363,
    Int.negSucc 91011228485, Int.negSucc 252202068289, Int.ofNat 419215203727, Int.negSucc 295906972589, Int.ofNat 104111315028, Int.ofNat 276240012648, Int.negSucc 410674456673, Int.ofNat 108775282066,
    Int.ofNat 130871609833, Int.negSucc 320050319506, Int.ofNat 229999338713, Int.ofNat 306769266562, Int.negSucc 334082534045, Int.negSucc 242768454595, Int.ofNat 225214957610, Int.ofNat 207670582819,
    Int.negSucc 25678988544, Int.negSucc 106890437432, Int.negSucc 65003988321, Int.negSucc 1835310525, Int.ofNat 21719260256, Int.ofNat 12919001855, Int.ofNat 4311059955, Int.ofNat 1203726598,
    Int.ofNat 145374689, Int.ofNat 24139169, Int.ofNat 627795, Int.ofNat 37520, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 77145464618, Int.negSucc 136945603426, Int.ofNat 133037829987, Int.negSucc 89409016225, Int.ofNat 68007323415, Int.ofNat 7177503034, Int.negSucc 40698445044, Int.ofNat 147447133199,
    Int.negSucc 180278414080, Int.ofNat 303911754313, Int.negSucc 310466048623, Int.ofNat 413343617085, Int.negSucc 359057460571, Int.ofNat 386237706699, Int.negSucc 252241160396, Int.ofNat 166165209394,
    Int.ofNat 6995989145, Int.negSucc 169472265785, Int.ofNat 262301967555, Int.negSucc 369507944256, Int.ofNat 266089259315, Int.negSucc 193388755851, Int.negSucc 36171332817, Int.ofNat 214995721990,
    Int.negSucc 273596645923, Int.ofNat 288048503463, Int.negSucc 49685218607, Int.negSucc 151085396767, Int.ofNat 238768059324, Int.negSucc 266026638836, Int.negSucc 49859960880, Int.ofNat 235324379188,
    Int.negSucc 155067603855, Int.ofNat 85908857379, Int.ofNat 216233124327, Int.negSucc 271396628436, Int.negSucc 215424062722, Int.ofNat 214151751247, Int.ofNat 209300337704, Int.negSucc 17875291952,
    Int.negSucc 108308293141, Int.negSucc 73457821760, Int.negSucc 5786040402, Int.ofNat 23100347430, Int.ofNat 14545194378, Int.ofNat 5061469785, Int.ofNat 1463699964, Int.ofNat 181210537,
    Int.ofNat 31043910, Int.ofNat 822649, Int.ofNat 50356, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 140959523596, Int.negSucc 231969508498, Int.ofNat 286692043015, Int.negSucc 241968674797, Int.ofNat 295933655973, Int.negSucc 252855866068, Int.ofNat 294152167878, Int.negSucc 246173883213,
    Int.ofNat 256760323204, Int.negSucc 197419507876, Int.ofNat 158782385573, Int.negSucc 89054369850, Int.negSucc 3113625436, Int.ofNat 64418882668, Int.negSucc 180157483131, Int.ofNat 194040016302,
    Int.negSucc 263838275580, Int.ofNat 196900523694, Int.negSucc 152860660733, Int.ofNat 33853874711, Int.ofNat 103206022593, Int.negSucc 158470343378, Int.ofNat 240336106667, Int.negSucc 142323773497,
    Int.ofNat 40610592488, Int.ofNat 77680829149, Int.negSucc 232094175597, Int.ofNat 124127232949, Int.negSucc 67452250993, Int.negSucc 93442341885, Int.ofNat 239251684219, Int.negSucc 33826181111,
    Int.negSucc 40828545490, Int.ofNat 108904833057, Int.negSucc 190054581811, Int.negSucc 156331689912, Int.ofNat 199596354832, Int.ofNat 192508927976, Int.negSucc 18379969353, Int.negSucc 106326820971,
    Int.negSucc 76916088698, Int.negSucc 8584575266, Int.ofNat 23879375265, Int.ofNat 15764741030, Int.ofNat 5689060088, Int.ofNat 1701793079, Int.ofNat 215707103, Int.ofNat 38116742,
    Int.ofNat 1029529, Int.ofNat 64559, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 43980177403, Int.ofNat 63896833190, Int.negSucc 80131184567, Int.ofNat 44959377393, Int.negSucc 55538446534, Int.ofNat 6071872309, Int.negSucc 12389313731, Int.negSucc 51333925750,
    Int.ofNat 47129855942, Int.negSucc 116848096304, Int.ofNat 109890922641, Int.negSucc 164616172719, Int.ofNat 147331527710, Int.negSucc 156000879546, Int.ofNat 123984423869, Int.negSucc 64259263999,
    Int.ofNat 28392493406, Int.ofNat 79415993879, Int.negSucc 87880829652, Int.ofNat 162676720838, Int.negSucc 120079708054, Int.ofNat 72816670845, Int.negSucc 20382416338, Int.negSucc 122829390078,
    Int.ofNat 86289633289, Int.negSucc 148724844115, Int.ofNat 33055481756, Int.ofNat 84863489181, Int.negSucc 64244080611, Int.ofNat 159069390730, Int.ofNat 16733940781, Int.negSucc 121467056057,
    Int.ofNat 22075731224, Int.negSucc 100889926039, Int.negSucc 82898422876, Int.ofNat 179496193596, Int.ofNat 160711041771, Int.negSucc 26463525254, Int.negSucc 101559823448, Int.negSucc 74880679579,
    Int.negSucc 9688794456, Int.ofNat 24052404527, Int.ofNat 16462319758, Int.ofNat 6123179582, Int.ofNat 1892253263, Int.ofNat 245250559, Int.ofNat 44692355, Int.ofNat 1230805,
    Int.ofNat 79085, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 45742609149, Int.ofNat 82160042074, Int.negSucc 92809257009, Int.ofNat 88102232484, Int.negSucc 94989492345, Int.ofNat 96806873061, Int.negSucc 92564661301, Int.ofNat 101396202026,
    Int.negSucc 76919762460, Int.ofNat 91654257602, Int.negSucc 39576468334, Int.ofNat 57865509366, Int.ofNat 19438983075, Int.ofNat 96791111, Int.ofNat 79929222939, Int.negSucc 60762975969,
    Int.ofNat 98885258860, Int.negSucc 84655535345, Int.ofNat 38329426582, Int.negSucc 43896697918, Int.negSucc 74363340297, Int.ofNat 29388969495, Int.negSucc 120335461331, Int.ofNat 51628774718,
    Int.negSucc 7085251988, Int.negSucc 398636061, Int.ofNat 132169729679, Int.negSucc 25360414477, Int.ofNat 43825404888, Int.ofNat 11204055161, Int.negSucc 142592233939, Int.negSucc 22156480061,
    Int.negSucc 17010973901, Int.negSucc 14257895304, Int.ofNat 151194395653, Int.ofNat 119289317892, Int.negSucc 38914418941, Int.negSucc 94347497752, Int.negSucc 67733352690, Int.negSucc 8919521468,
    Int.ofNat 23642840492, Int.ofNat 16572756778, Int.ofNat 6311869578, Int.ofNat 2012488303, Int.ofNat 266365088, Int.ofNat 50049538, Int.ofNat 1405870, Int.ofNat 92587,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25459610375, Int.ofNat 6000427659, Int.ofNat 48378093311, Int.ofNat 11541604063, Int.ofNat 40084537155, Int.ofNat 22455742582, Int.ofNat 24512385961, Int.ofNat 37309908595,
    Int.ofNat 876137556, Int.ofNat 51434173257, Int.negSucc 28114146526, Int.ofNat 55308367463, Int.negSucc 53508010636, Int.ofNat 36567070509, Int.negSucc 60909808101, Int.negSucc 10027449989,
    Int.negSucc 39354149658, Int.negSucc 65782871215, Int.ofNat 3321254569, Int.negSucc 82401343999, Int.ofNat 35333739791, Int.negSucc 19276429449, Int.ofNat 28037751098, Int.ofNat 80463322004,
    Int.negSucc 2389389941, Int.ofNat 83698547111, Int.negSucc 13124698137, Int.negSucc 50492880454, Int.negSucc 13360727334, Int.negSucc 110295544728, Int.negSucc 23287503929, Int.ofNat 47949236420,
    Int.ofNat 34593295426, Int.ofNat 114208097075, Int.ofNat 74616568862, Int.negSucc 51276255399, Int.negSucc 84799624087, Int.negSucc 56635444391, Int.negSucc 6503366237, Int.ofNat 22686827750,
    Int.ofNat 16089559574, Int.ofNat 6231970514, Int.ofNat 2047431583, Int.ofNat 276377591, Int.ofNat 53538539, Int.ofNat 1534484, Int.ofNat 103609, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11737484840, Int.negSucc 26038746887, Int.ofNat 22402249406, Int.negSucc 29915367393, Int.ofNat 18665613594, Int.negSucc 36728313165, Int.ofNat 10824604355, Int.negSucc 44183929084,
    Int.negSucc 2910053602, Int.negSucc 48238838678, Int.negSucc 23058812429, Int.negSucc 43667804729, Int.negSucc 45816021445, Int.negSucc 26746486180, Int.negSucc 59848641683, Int.ofNat 48306306,
    Int.negSucc 47920189846, Int.ofNat 24950898138, Int.negSucc 656016974, Int.ofNat 32136414693, Int.ofNat 59333642067, Int.ofNat 16440142890, Int.ofNat 72170783872, Int.negSucc 7991573133,
    Int.negSucc 1355142809, Int.negSucc 23337999777, Int.negSucc 88106079965, Int.negSucc 24541178215, Int.negSucc 47492733131, Int.ofNat 1951702269, Int.ofNat 83928824984, Int.ofNat 56671964015,
    Int.ofNat 71697457017, Int.ofNat 32990875003, Int.negSucc 59434589254, Int.negSucc 73046058489, Int.negSucc 43262468558, Int.negSucc 3001009381, Int.ofNat 21229321726, Int.ofNat 15064577771,
    Int.ofNat 5893728704, Int.ofNat 1992619107, Int.ofNat 273969750, Int.ofNat 54709410, Int.ofNat 1600583, Int.ofNat 110838, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19119018098, Int.negSucc 40800548238, Int.negSucc 37692669984, Int.negSucc 42600119414, Int.negSucc 35617754257, Int.negSucc 45384224381, Int.negSucc 30814837010, Int.negSucc 47221680456,
    Int.negSucc 21790048287, Int.negSucc 44704516980, Int.negSucc 7790533996, Int.negSucc 33214381923, Int.ofNat 9607399107, Int.negSucc 9077606371, Int.ofNat 25210613728, Int.ofNat 25302466885,
    Int.ofNat 31131857859, Int.ofNat 55155092758, Int.ofNat 21494053016, Int.ofNat 54410755819, Int.negSucc 1117533574, Int.ofNat 6588580780, Int.negSucc 24030205923, Int.negSucc 59334009463,
    Int.negSucc 31232405139, Int.negSucc 67549093822, Int.negSucc 11702080319, Int.ofNat 16009638142, Int.ofNat 30831257912, Int.ofNat 88510101206, Int.ofNat 53814523373, Int.ofNat 29784728290,
    Int.negSucc 451912305, Int.negSucc 60918388321, Int.negSucc 59519293613, Int.negSucc 29447583947, Int.ofNat 852349755, Int.ofNat 19330861630, Int.ofNat 13599402812, Int.ofNat 5338656667,
    Int.ofNat 1855117767, Int.ofNat 259461149, Int.ofNat 53406670, Int.ofNat 1595545, Int.ofNat 113357, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8991102699, Int.negSucc 277897031, Int.negSucc 16264465235, Int.ofNat 2483283921, Int.negSucc 10888469146, Int.ofNat 7865813013, Int.negSucc 1367250013, Int.ofNat 15283372689,
    Int.ofNat 12434683165, Int.ofNat 23186632428, Int.ofNat 29127642279, Int.ofNat 28649938759, Int.ofNat 44227599899, Int.ofNat 27693975498, Int.ofNat 49292325541, Int.ofNat 17071766696,
    Int.ofNat 34345817568, Int.negSucc 2515276969, Int.negSucc 3565609161, Int.negSucc 23653455882, Int.negSucc 47953071534, Int.negSucc 33328954505, Int.negSucc 61352301842, Int.negSucc 20060155197,
    Int.negSucc 15753387035, Int.ofNat 14633826915, Int.ofNat 56316109814, Int.ofNat 46101024391, Int.ofNat 68108680256, Int.ofNat 34468718755, Int.negSucc 4786398952, Int.negSucc 22654007333,
    Int.negSucc 55464528740, Int.negSucc 45088019292, Int.negSucc 16826113218, Int.ofNat 4339463916, Int.ofNat 17078491158, Int.ofNat 11830290621, Int.ofNat 4631258445, Int.ofNat 1652040852,
    Int.ofNat 234740101, Int.ofNat 49802972, Int.ofNat 1520027, Int.ofNat 110838, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13037320045, Int.ofNat 38168502925, Int.ofNat 26271231151, Int.ofNat 39657265324, Int.ofNat 26555890688, Int.ofNat 41786781055, Int.ofNat 26006556927, Int.ofNat 42708383946,
    Int.ofNat 23141265038, Int.ofNat 39486423821, Int.ofNat 16257145291, Int.ofNat 28577607739, Int.ofNat 4321098683, Int.ofNat 7603743377, Int.negSucc 11538967091, Int.negSucc 21184402369,
    Int.negSucc 26576369175, Int.negSucc 47137583274, Int.negSucc 32609978918, Int.negSucc 51963612631, Int.negSucc 21777026823, Int.negSucc 21638579341, Int.ofNat 5994679643, Int.ofNat 32136843490,
    Int.ofNat 36047232734, Int.ofNat 64343105245, Int.ofNat 42165825584, Int.ofNat 35208831572, Int.ofNat 9633487735, Int.negSucc 27276054678, Int.negSucc 33093070505, Int.negSucc 44747212292,
    Int.negSucc 30956666954, Int.negSucc 6565531843, Int.ofNat 6925380446, Int.ofNat 14591714048, Int.ofNat 9909180609, Int.ofNat 3846869654, Int.ofNat 1407077738, Int.ofNat 202862710,
    Int.ofNat 44361791, Int.ofNat 1383825, Int.ofNat 103609, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 9541005430, Int.ofNat 7487729991, Int.ofNat 17628502650, Int.ofNat 5420393113, Int.ofNat 13045526965, Int.ofNat 1112175655, Int.ofNat 4815876744, Int.negSucc 5567694226,
    Int.negSucc 7372554872, Int.negSucc 14254818115, Int.negSucc 22697475719, Int.negSucc 23454064027, Int.negSucc 37966419351, Int.negSucc 30015874503, Int.negSucc 46803121635, Int.negSucc 29400574635,
    Int.negSucc 40894058420, Int.negSucc 17612452144, Int.negSucc 15176436128, Int.ofNat 4960170137, Int.ofNat 23716629710, Int.ofNat 29663755452, Int.ofNat 53091733715, Int.ofNat 40402631617,
    Int.ofNat 46430715063, Int.ofNat 24214420451, Int.ofNat 3124309682, Int.negSucc 11279152255, Int.negSucc 36505274339, Int.negSucc 33577999841, Int.negSucc 31516746390, Int.negSucc 18379114169,
    Int.ofNat 764917262, Int.ofNat 8349032524, Int.ofNat 12016993521, Int.ofNat 7983868915, Int.ofNat 3058734493, Int.ofNat 1146001248, Int.ofNat 167436864, Int.ofNat 37740171,
    Int.ofNat 1203801, Int.ofNat 92587, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11709163601, Int.negSucc 31775837682, Int.negSucc 24029955053, Int.negSucc 33770333833, Int.negSucc 25664338392, Int.negSucc 37164024360, Int.negSucc 27663218363, Int.negSucc 40588631435,
    Int.negSucc 28786401461, Int.negSucc 41693306727, Int.negSucc 27174595660, Int.negSucc 37248969652, Int.negSucc 20678754891, Int.negSucc 24114209511, Int.negSucc 7879592121, Int.negSucc 1523820927,
    Int.ofNat 10149236843, Int.ofNat 25760618027, Int.ofNat 28115355901, Int.ofNat 45953078320, Int.ofNat 36824632522, Int.ofNat 44743881832, Int.ofNat 27908570555, Int.ofNat 17588297032,
    Int.ofNat 2540867868, Int.negSucc 18859831992, Int.negSucc 23079360883, Int.negSucc 34756812452, Int.negSucc 27429282641, Int.negSucc 18573605377, Int.negSucc 8326984811, Int.ofNat 5173897201,
    Int.ofNat 8627527312, Int.ofNat 9510322918, Int.ofNat 6180517653, Int.ofNat 2327312338, Int.ofNat 892316224, Int.ofNat 131961299, Int.ofNat 30659524, Int.ofNat 1000477,
    Int.ofNat 79085, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15668374068, Int.negSucc 21464207854, Int.negSucc 30515131567, Int.negSucc 20191682453, Int.negSucc 27776930686, Int.negSucc 17284530719, Int.negSucc 22378387658, Int.negSucc 12130027546,
    Int.negSucc 13385961800, Int.negSucc 4150753088, Int.negSucc 280505182, Int.ofNat 6659030428, Int.ofNat 16061177121, Int.ofNat 18981550011, Int.ofNat 32283112177, Int.ofNat 29550005212,
    Int.ofNat 42271817110, Int.ofNat 33432534828, Int.ofNat 39128021379, Int.ofNat 26171791051, Int.ofNat 20145404636, Int.ofNat 7796855702, Int.negSucc 7597250843, Int.negSucc 13807648490,
    Int.negSucc 27698435739, Int.negSucc 25239141931, Int.negSucc 26363078472, Int.negSucc 18353750339, Int.negSucc 7974128347, Int.negSucc 1260597243, Int.ofNat 7107926433, Int.ofNat 7988931107,
    Int.ofNat 7213353636, Int.ofNat 4591271739, Int.ofNat 1693820473, Int.ofNat 664035031, Int.ofNat 99284093, Int.ofNat 23779236, Int.ofNat 794242, Int.ofNat 64559,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3872224172, Int.ofNat 9720408354, Int.ofNat 8695169250, Int.ofNat 12241023308, Int.ofNat 11500017546, Int.ofNat 17108573173, Int.ofNat 15947466412, Int.ofNat 23788120454,
    Int.ofNat 21466828377, Int.ofNat 31063180024, Int.ofNat 26871147698, Int.ofNat 36749404469, Int.ofNat 30203397432, Int.ofNat 37786712189, Int.ofNat 28986307440, Int.ofNat 31179448687,
    Int.ofNat 21212241326, Int.ofNat 16012109436, Int.ofNat 7085351809, Int.negSucc 4209499230, Int.negSucc 9362299112, Int.negSucc 21143809079, Int.negSucc 20734162352, Int.negSucc 25714908019,
    Int.negSucc 20518162939, Int.negSucc 15872979990, Int.negSucc 9434283916, Int.negSucc 680725034, Int.ofNat 2916169491, Int.ofNat 7250202012, Int.ofNat 6768544688, Int.ofNat 5231444482,
    Int.ofNat 3268709894, Int.ofNat 1178609312, Int.ofNat 472114822, Int.ofNat 71288394, Int.ofNat 17602862, Int.ofNat 602123, Int.ofNat 50356, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16619467245, Int.ofNat 26736245055, Int.ofNat 33472605268, Int.ofNat 27138278612, Int.ofNat 33949470362, Int.ofNat 27602061624, Int.ofNat 33995446580, Int.ofNat 27441176167,
    Int.ofNat 32521751616, Int.ofNat 25669646704, Int.ofNat 28210057805, Int.ofNat 21207876219, Int.ofNat 19990979884, Int.ofNat 13356485095, Int.ofNat 7865541380, Int.ofNat 2526409181,
    Int.negSucc 6194792990, Int.negSucc 9092147503, Int.negSucc 18025313177, Int.negSucc 17635424469, Int.negSucc 22715460941, Int.negSucc 19207215623, Int.negSucc 17878056588, Int.negSucc 12840360413,
    Int.negSucc 6654526642, Int.negSucc 2554225323, Int.ofNat 3352669393, Int.ofNat 4728759774, Int.ofNat 6322301952, Int.ofNat 5306774487, Int.ofNat 3620780189, Int.ofNat 2227336204,
    Int.ofNat 783647993, Int.ofNat 320559019, Int.ofNat 48832528, Int.ofNat 12433132, Int.ofNat 435787, Int.ofNat 37520, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9442395140, Int.ofNat 21440551891, Int.ofNat 18376695523, Int.ofNat 20083150506, Int.ofNat 16763114722, Int.ofNat 17183817397, Int.ofNat 13815371307, Int.ofNat 12482954629,
    Int.ofNat 9291854585, Int.ofNat 5875690673, Int.ofNat 3164323363, Int.negSucc 2253863427, Int.negSucc 4081267296, Int.negSucc 10703818296, Int.negSucc 11193064513, Int.negSucc 17390357108,
    Int.negSucc 16205552755, Int.negSucc 19896269746, Int.negSucc 17087653216, Int.negSucc 16768619371, Int.negSucc 13002454715, Int.negSucc 9006915433, Int.negSucc 5503884829, Int.negSucc 349715323,
    Int.ofNat 1657159681, Int.ofNat 4825117044, Int.ofNat 4911928137, Int.ofNat 4937253594, Int.ofNat 3876208195, Int.ofNat 2387592569, Int.ofNat 1450754082, Int.ofNat 497563707,
    Int.ofNat 207760871, Int.ofNat 31898598, Int.ofNat 8375769, Int.ofNat 301001, Int.ofNat 26696, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 971846067, Int.negSucc 503805761, Int.negSucc 2606902732, Int.negSucc 1641596390, Int.negSucc 4541390367, Int.negSucc 3839854069, Int.negSucc 7547749618, Int.negSucc 6886278880,
    Int.negSucc 11195806609, Int.negSucc 10340982876, Int.negSucc 14737739483, Int.negSucc 13464753124, Int.negSucc 17117564576, Int.negSucc 15263323908, Int.negSucc 17198441481, Int.negSucc 14753879555,
    Int.negSucc 14268603496, Int.negSucc 11477295054, Int.negSucc 8675308430, Int.negSucc 6055084164, Int.negSucc 2126772147, Int.negSucc 314090419, Int.ofNat 2900685055, Int.ofNat 3494291709,
    Int.ofNat 4671560629, Int.ofNat 4192657420, Int.ofNat 3525211710, Int.ofNat 2648647208, Int.ofNat 1497872356, Int.ofNat 902069030, Int.ofNat 301473762, Int.ofNat 128462935,
    Int.ofNat 19861006, Int.ofNat 5379300, Int.ofNat 198330, Int.ofNat 18133, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3949213135, Int.negSucc 11738329597, Int.negSucc 8168136515, Int.negSucc 12187384697, Int.negSucc 8915167589, Int.negSucc 12917972526, Int.negSucc 9946010529, Int.negSucc 13597084169,
    Int.negSucc 10925042839, Int.negSucc 13755075906, Int.negSucc 11391934861, Int.negSucc 12881557897, Int.negSucc 10851114241, Int.negSucc 10617581179, Int.negSucc 8962870427, Int.negSucc 7014832082,
    Int.negSucc 5801390558, Int.negSucc 2727380182, Int.negSucc 2033621661, Int.ofNat 1082617603, Int.ofNat 1207947087, Int.ofNat 3262816724, Int.ofNat 2878414438, Int.ofNat 3405758920,
    Int.ofNat 2736452224, Int.ofNat 2194558945, Int.ofNat 1570021499, Int.ofNat 863657088, Int.ofNat 514856122, Int.ofNat 171691277, Int.ofNat 74710670, Int.ofNat 11742832,
    Int.ofNat 3287777, Int.ofNat 124605, Int.ofNat 11753, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r0_e0_M : List (List Int) := c2_LHB_6_r0_e0_p0 ++ c2_LHB_6_r0_e0_p1 ++ c2_LHB_6_r0_e0_p2 ++ c2_LHB_6_r0_e0_p3 ++ c2_LHB_6_r0_e0_p4 ++ c2_LHB_6_r0_e0_p5 ++ c2_LHB_6_r0_e0_p6
private def c2_LHB_6_r0_e0 : List (List Int) × Nat := (c2_LHB_6_r0_e0_M, 64376340524921354)
private def c2_LHB_6_r0 : List (List (List Int) × Nat) := [c2_LHB_6_r0_e0]

private def c2_LHB_6_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 736967180631773924, Int.ofNat 876150875165137811, Int.ofNat 449178829831230753, Int.negSucc 1521303738601656572, Int.ofNat 1684969175843365213, Int.negSucc 1053716414253634845, Int.ofNat 235021882589512305, Int.ofNat 258231301498573927,
    Int.negSucc 327706678963062694, Int.ofNat 175954963027248699, Int.negSucc 24874159202412169, Int.negSucc 38807255566850191, Int.ofNat 38069522241603961, Int.negSucc 19438052606799950, Int.ofNat 6516808438524693, Int.negSucc 1498236564912173,
    Int.ofNat 255392652304299, Int.negSucc 47239328154383, Int.ofNat 11622141224482, Int.ofNat 600785244678, Int.negSucc 3397478075467, Int.ofNat 996144683667, Int.ofNat 1004511330083, Int.negSucc 659504131832,
    Int.negSucc 235947618662, Int.ofNat 386156983148, Int.negSucc 69645921074, Int.negSucc 165181525577, Int.ofNat 145456220915, Int.negSucc 12616226795, Int.negSucc 53929847655, Int.ofNat 49723692470,
    Int.negSucc 30131597791, Int.ofNat 3675317190, Int.ofNat 23427659304, Int.negSucc 45760436264, Int.ofNat 18772823464, Int.ofNat 37979870448, Int.negSucc 42397039157, Int.negSucc 4306953491,
    Int.ofNat 44033341954, Int.negSucc 21283133728, Int.negSucc 33992318360, Int.ofNat 31900338360, Int.ofNat 23324172546, Int.negSucc 35301886723, Int.negSucc 22622337469, Int.ofNat 30861618182,
    Int.ofNat 30548300576, Int.negSucc 12910019149, Int.negSucc 31500091171, Int.negSucc 11233597514, Int.ofNat 12601730207, Int.ofNat 16453907130, Int.ofNat 6596582100, Int.negSucc 2417229368,
    Int.negSucc 4893841038, Int.negSucc 3241760835, Int.negSucc 1070467187, Int.ofNat 106772846, Int.ofNat 390586054, Int.ofNat 298591011, Int.ofNat 156484958, Int.ofNat 64972346,
    Int.ofNat 22712313, Int.ofNat 6812786, Int.ofNat 1798501, Int.ofNat 417429, Int.ofNat 86822, Int.ofNat 16026, Int.ofNat 2674, Int.ofNat 397,
    Int.ofNat 53, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 335844907799895558, Int.ofNat 1399236034497749644, Int.negSucc 2898904987653450062, Int.ofNat 3784423216563196289, Int.negSucc 3251361696013907313, Int.ofNat 1687111351801500441, Int.negSucc 138922986585031017, Int.negSucc 642875579734651924,
    Int.ofNat 643082773066012327, Int.negSucc 301964167580509897, Int.ofNat 17087934540279187, Int.ofNat 86608421753571497, Int.negSucc 73870694367005625, Int.ofNat 35241633584870891, Int.negSucc 11086183387239646, Int.ofNat 2354545770225366,
    Int.negSucc 369261316013068, Int.ofNat 71578367476287, Int.negSucc 18809891871950, Int.negSucc 2678081025955, Int.ofNat 7041664831791, Int.negSucc 1752320180864, Int.negSucc 2196191302817, Int.ofNat 1447808622119,
    Int.ofNat 282373853756, Int.negSucc 571801333188, Int.ofNat 74367192924, Int.ofNat 193731043440, Int.negSucc 35679877132, Int.negSucc 172097333436, Int.ofNat 118371138020, Int.ofNat 91033315627,
    Int.negSucc 176456801344, Int.ofNat 64231229072, Int.ofNat 88212758334, Int.negSucc 143922098689, Int.ofNat 33358659631, Int.ofNat 106473489064, Int.negSucc 91223409954, Int.negSucc 20750583175,
    Int.ofNat 92977353932, Int.negSucc 39407189968, Int.negSucc 69656178062, Int.ofNat 63453906381, Int.ofNat 46623159748, Int.negSucc 70970121545, Int.negSucc 44556419696, Int.ofNat 62176558940,
    Int.ofNat 60562035952, Int.negSucc 26291465742, Int.negSucc 63020150159, Int.negSucc 22095826003, Int.ofNat 25513675590, Int.ofNat 32858345750, Int.ofNat 12992362922, Int.negSucc 4926833420,
    Int.negSucc 9790289673, Int.negSucc 6459104123, Int.negSucc 2105849119, Int.ofNat 223603241, Int.ofNat 782797912, Int.ofNat 595797848, Int.ofNat 310640166, Int.ofNat 129124168,
    Int.ofNat 44872582, Int.ofNat 13500126, Int.ofNat 3538448, Int.ofNat 824899, Int.ofNat 170081, Int.ofNat 31580, Int.ofNat 5214, Int.ofNat 779,
    Int.ofNat 103, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3400779886096271109, Int.negSucc 6548354975966599472, Int.ofNat 5680999455494702535, Int.negSucc 4101438846785040951, Int.ofNat 2087488757131871638, Int.negSucc 282478427434178008, Int.negSucc 743934450583762434, Int.ofNat 900672409055324524,
    Int.negSucc 549616420269758574, Int.ofNat 145503846435301029, Int.ofNat 70918643180811718, Int.negSucc 105596749379391462, Int.ofNat 64349712628416114, Int.negSucc 24362686016239092, Int.ofNat 5772630611830343, Int.negSucc 732694748831417,
    Int.ofNat 44039724670241, Int.negSucc 24570193341596, Int.ofNat 9677997793263, Int.ofNat 5503799542377, Int.negSucc 6741916010324, Int.ofNat 693256458748, Int.ofNat 2450456989121, Int.negSucc 995614863202,
    Int.negSucc 727334493182, Int.ofNat 742369297622, Int.negSucc 37994081736, Int.negSucc 354448177971, Int.ofNat 253884322141, Int.negSucc 857482299, Int.negSucc 94473646656, Int.ofNat 78890856603,
    Int.negSucc 59060302536, Int.ofNat 20145198173, Int.ofNat 37518990709, Int.negSucc 94389401836, Int.ofNat 46804273652, Int.ofNat 72532054034, Int.negSucc 89264459805, Int.negSucc 3600041199,
    Int.ofNat 87982662582, Int.negSucc 46693480708, Int.negSucc 65619035566, Int.ofNat 66543134717, Int.ofNat 43592808600, Int.negSucc 72614132088, Int.negSucc 42332362956, Int.ofNat 63933781796,
    Int.ofNat 59234251680, Int.negSucc 28331621741, Int.negSucc 62899413618, Int.negSucc 20724763483, Int.ofNat 26252178382, Int.ofNat 32661921258, Int.ofNat 12492644101, Int.negSucc 5245085262,
    Int.negSucc 9812958479, Int.negSucc 6348045646, Int.negSucc 2025962869, Int.ofNat 261938703, Int.ofNat 787184657, Int.ofNat 589376887, Int.ofNat 305452013, Int.ofNat 125754377,
    Int.ofNat 43628862, Int.ofNat 12997255, Int.ofNat 3406703, Int.ofNat 785406, Int.ofNat 162118, Int.ofNat 29714, Int.ofNat 4916, Int.ofNat 723,
    Int.ofNat 96, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3623335641114911434, Int.ofNat 6338211810701105689, Int.negSucc 4011172589713353308, Int.ofNat 1249743887782093199, Int.ofNat 895308213054098681, Int.negSucc 1836696973900971683, Int.ofNat 1666630647422507294, Int.negSucc 943806229943969797,
    Int.ofNat 254097624427136703, Int.ofNat 111286933188876570, Int.negSucc 178909205789764617, Int.ofNat 112799133484972868, Int.negSucc 41772846671425724, Int.ofNat 7210426229836444, Int.ofNat 1238372435281041, Int.negSucc 1054950788199583,
    Int.ofNat 230257618079631, Int.negSucc 4393929645642, Int.negSucc 231275068920, Int.negSucc 9572928047963, Int.ofNat 6267043228637, Int.ofNat 859908870500, Int.negSucc 2867926266581, Int.ofNat 709920680486,
    Int.ofNat 755061129716, Int.negSucc 459135815141, Int.negSucc 153486430055, Int.ofNat 250247104023, Int.ofNat 39232959950, Int.negSucc 232509335981, Int.ofNat 112959923257, Int.ofNat 115016941782,
    Int.negSucc 183167099867, Int.ofNat 60216601029, Int.ofNat 87443092116, Int.negSucc 140257687987, Int.ofNat 38010154229, Int.ofNat 98868575917, Int.negSucc 92763457036, Int.negSucc 12130054928,
    Int.ofNat 89829367297, Int.negSucc 46519125360, Int.negSucc 63933449544, Int.ofNat 68330879374, Int.ofNat 40190700777, Int.negSucc 74688107674, Int.negSucc 38563432946, Int.ofNat 66448988912,
    Int.ofNat 56657797704, Int.negSucc 31257453643, Int.negSucc 62664507388, Int.negSucc 18594046252, Int.ofNat 27544958668, Int.ofNat 32325397189, Int.ofNat 11586938214, Int.negSucc 5732876126,
    Int.negSucc 9824100436, Int.negSucc 6184738274, Int.negSucc 1878924883, Int.ofNat 318251631, Int.ofNat 793157273, Int.ofNat 579911215, Int.ofNat 295724722, Int.ofNat 120846714,
    Int.ofNat 41382857, Int.ofNat 12272036, Int.ofNat 3173663, Int.ofNat 729072, Int.ofNat 148270, Int.ofNat 27085, Int.ofNat 4405, Int.ofNat 646,
    Int.ofNat 84, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 230407248816677987, Int.ofNat 334103701198083033, Int.negSucc 2160210723692639937, Int.ofNat 3777377986231721159, Int.negSucc 4190881908781483502, Int.ofNat 3292103204219894192, Int.negSucc 1757035782538382400, Int.ofNat 422201050455002611,
    Int.ofNat 272519239608037296, Int.negSucc 391246394047089326, Int.ofNat 242410604047824793, Int.negSucc 82516869663432836, Int.ofNat 3825134461386770, Int.ofNat 12396813216506222, Int.negSucc 7225604982457232, Int.ofNat 2026065132529149,
    Int.negSucc 248582210065859, Int.negSucc 4851855012089, Int.negSucc 8380730161171, Int.ofNat 12902507584734, Int.negSucc 4121254177658, Int.negSucc 3221234734589, Int.ofNat 3018154494612, Int.ofNat 234192995947,
    Int.negSucc 1322448511713, Int.ofNat 511909786469, Int.ofNat 256810087438, Int.negSucc 371602906557, Int.ofNat 122634518473, Int.ofNat 57711412813, Int.negSucc 40067316895, Int.ofNat 17839657919,
    Int.negSucc 61035848433, Int.ofNat 59887706858, Int.ofNat 11334781748, Int.negSucc 103437997355, Int.ofNat 73359071040, Int.ofNat 62321746140, Int.negSucc 101411955318, Int.ofNat 11051697725,
    Int.ofNat 86614406186, Int.negSucc 58329178621, Int.negSucc 57707558503, Int.ofNat 73891939525, Int.ofNat 33860876321, Int.negSucc 77805961658, Int.negSucc 33084125788, Int.ofNat 69926278147,
    Int.ofNat 53074090474, Int.negSucc 35598753956, Int.negSucc 62089846632, Int.negSucc 15403220563, Int.ofNat 29164442583, Int.ofNat 31730877062, Int.ofNat 10376955850, Int.negSucc 6401765414,
    Int.negSucc 9831119305, Int.negSucc 5928241358, Int.negSucc 1690439795, Int.ofNat 396128892, Int.ofNat 799726571, Int.ofNat 564747736, Int.ofNat 283272610, Int.ofNat 113727218,
    Int.ofNat 38570839, Int.ofNat 11255208, Int.ofNat 2886886, Int.ofNat 652186, Int.ofNat 131524, Int.ofNat 23590, Int.ofNat 3800, Int.ofNat 545,
    Int.ofNat 70, Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3495466908993112547, Int.negSucc 7178375588060617267, Int.ofNat 7349755379139071989, Int.negSucc 6742537718537773526, Int.ofNat 5023864970611137672, Int.negSucc 2668903505564579336, Int.ofNat 585777099225384905, Int.ofNat 580766423619403158,
    Int.negSucc 812669397481255036, Int.ofNat 535086413867393019, Int.negSucc 195733964405730187, Int.ofNat 6205196523967666, Int.ofNat 40700981486388823, Int.negSucc 27182246772586292, Int.ofNat 9352001282714516, Int.negSucc 1622451721056547,
    Int.ofNat 19537601528337, Int.ofNat 19418885744046, Int.ofNat 22183776006597, Int.negSucc 15166687852811, Int.ofNat 658729507986, Int.ofNat 5604262176738, Int.negSucc 2663934577861, Int.negSucc 1148454145577,
    Int.ofNat 1310611438303, Int.ofNat 14491611059, Int.negSucc 563628969493, Int.ofNat 256830015394, Int.ofNat 212663432076, Int.negSucc 314045653516, Int.ofNat 75076719531, Int.ofNat 153581150016,
    Int.negSucc 178046567621, Int.ofNat 47839957038, Int.ofNat 77816209927, Int.negSucc 125173219021, Int.ofNat 47762335878, Int.ofNat 78392333693, Int.negSucc 93204053727, Int.ofNat 6687884509,
    Int.ofNat 80805560628, Int.negSucc 59984292256, Int.negSucc 50635269458, Int.ofNat 76472550723, Int.ofNat 26183372147, Int.negSucc 80434795394, Int.negSucc 25617422458, Int.ofNat 73674227510,
    Int.ofNat 47754666292, Int.negSucc 40612041750, Int.negSucc 60947984737, Int.negSucc 11431464110, Int.ofNat 31123259370, Int.ofNat 30881847525, Int.ofNat 8762260557, Int.negSucc 7191876939,
    Int.negSucc 9779798609, Int.negSucc 5611669778, Int.negSucc 1445002594, Int.ofNat 485671546, Int.ofNat 803388916, Int.ofNat 545898810, Int.ofNat 266722971, Int.ofNat 105378753,
    Int.ofNat 35042295, Int.ofNat 10093497, Int.ofNat 2540434, Int.ofNat 566359, Int.ofNat 111997, Int.ofNat 19783, Int.ofNat 3119, Int.ofNat 439,
    Int.ofNat 55, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4232993075237467959, Int.ofNat 8140544802898899612, Int.negSucc 7048713656426076824, Int.ofNat 5087207590406875684, Int.negSucc 2572943433387601435, Int.ofNat 258911965966459187, Int.ofNat 1138536617960276692, Int.negSucc 1431230733651310425,
    Int.ofNat 999983462514136955, Int.negSucc 413791797861993377, Int.ofNat 34525489572832098, Int.ofNat 87972818806063274, Int.negSucc 71613994624719992, Int.ofNat 29770555484038355, Int.negSucc 6607339111515903, Int.ofNat 255985147389917,
    Int.ofNat 197042348871674, Int.ofNat 14657769985493, Int.negSucc 39365245336171, Int.ofNat 12371433124259, Int.ofNat 5299783203958, Int.negSucc 7895005112174, Int.ofNat 1443707590334, Int.ofNat 2563240303664,
    Int.negSucc 1552547782325, Int.negSucc 222024305704, Int.ofNat 620933101757, Int.negSucc 220584791909, Int.negSucc 127128491342, Int.ofNat 93950289611, Int.ofNat 87354072048, Int.negSucc 71745367009,
    Int.negSucc 82040849775, Int.ofNat 125364004057, Int.negSucc 23981164561, Int.negSucc 118358191363, Int.ofNat 111347793469, Int.ofNat 45767950074, Int.negSucc 116340749163, Int.ofNat 33468034458,
    Int.ofNat 80433820615, Int.negSucc 74659398911, Int.negSucc 42067538296, Int.ofNat 82857643853, Int.ofNat 16128709946, Int.negSucc 83429046694, Int.negSucc 16294248084, Int.ofNat 77567149790,
    Int.ofNat 41096123723, Int.negSucc 46605547839, Int.negSucc 59092967962, Int.negSucc 6365992267, Int.ofNat 33187721933, Int.ofNat 29579550253, Int.ofNat 6852739539, Int.negSucc 8067793336,
    Int.negSucc 9680745862, Int.negSucc 5195506089, Int.negSucc 1166480037, Int.ofNat 583977590, Int.ofNat 803948598, Int.ofNat 520573951, Int.ofNat 247819814, Int.ofNat 95477887,
    Int.ofNat 31175033, Int.ofNat 8786623, Int.ofNat 2172056, Int.ofNat 474053, Int.ofNat 91837, Int.ofNat 15872, Int.ofNat 2439, Int.ofNat 335,
    Int.ofNat 40, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2026200396715815039, Int.negSucc 3628622986808032614, Int.ofNat 2423253807196112609, Int.negSucc 710090680327064565, Int.negSucc 969956634580279075, Int.ofNat 2009889507467282834, Int.negSucc 2115181831371350406, Int.ofNat 1496532768447210776,
    Int.negSucc 672714556447707348, Int.ofNat 80913586761515448, Int.ofNat 151833894799532021, Int.negSucc 145851456110472861, Int.ofNat 71059642535796397, Int.negSucc 19198245364908318, Int.ofNat 1279248829600323, Int.ofNat 834349297280573,
    Int.negSucc 121200033323483, Int.negSucc 96812413461881, Int.ofNat 44593477158482, Int.negSucc 2711665298312, Int.negSucc 11701371250472, Int.ofNat 8359785619144, Int.ofNat 1010369263762, Int.negSucc 3698179868249,
    Int.ofNat 922166157290, Int.ofNat 1057121885529, Int.negSucc 890081590969, Int.ofNat 26876287951, Int.ofNat 459506545286, Int.negSucc 317490354673, Int.negSucc 28656748818, Int.ofNat 172254639416,
    Int.negSucc 127141540480, Int.ofNat 25693020647, Int.ofNat 42599565879, Int.negSucc 86621961870, Int.ofNat 64305424585, Int.ofNat 36630309305, Int.negSucc 88088870568, Int.ofNat 37437200235,
    Int.ofNat 61396627683, Int.negSucc 77392433739, Int.negSucc 27026559398, Int.ofNat 84126574397, Int.ofNat 3196533560, Int.negSucc 84459796683, Int.negSucc 4507094357, Int.ofNat 80825291136,
    Int.ofNat 32100258868, Int.negSucc 52791661048, Int.negSucc 55976879417, Int.negSucc 581441313, Int.ofNat 35193673178, Int.ofNat 27867346560, Int.ofNat 4585989775, Int.negSucc 8978624188,
    Int.negSucc 9458264207, Int.negSucc 4713895489, Int.negSucc 850932161, Int.ofNat 684035840, Int.ofNat 795784949, Int.ofNat 491063328, Int.ofNat 225760400, Int.ofNat 84846557,
    Int.ofNat 27000916, Int.ofNat 7438569, Int.ofNat 1796225, Int.ofNat 382173, Int.ofNat 72366, Int.ofNat 12121, Int.ofNat 1821, Int.ofNat 240,
    Int.ofNat 28, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 567397062296613285, Int.negSucc 1356021217993529332, Int.ofNat 1918574110210694928, Int.negSucc 2534183587476752119, Int.ofNat 2825469016841989491, Int.negSucc 2540761310583238985, Int.ofNat 1746567646848774584, Int.negSucc 797429589599340075,
    Int.ofNat 80308774663217094, Int.ofNat 236947445385149824, Int.negSucc 243572095595992432, Int.ofNat 133039340613445125, Int.negSucc 41788124894594919, Int.ofNat 3847333146856677, Int.ofNat 2371692314046070, Int.negSucc 679594777710708,
    Int.negSucc 203215677086614, Int.ofNat 139377899357097, Int.negSucc 20587485321257, Int.negSucc 12032728618185, Int.ofNat 17021854770291, Int.negSucc 6726073980972, Int.negSucc 4238437015834, Int.ofNat 4430926821332,
    Int.negSucc 159265377004, Int.negSucc 1409877682801, Int.ofNat 630663907401, Int.ofNat 270716977182, Int.negSucc 416195095031, Int.negSucc 290993227, Int.ofNat 294070262719, Int.negSucc 143156048099,
    Int.negSucc 138787942379, Int.ofNat 197457221567, Int.negSucc 51033074550, Int.negSucc 132615401090, Int.ofNat 144989395778, Int.ofNat 23811134615, Int.negSucc 122904470496, Int.ofNat 58609919627,
    Int.ofNat 63360897593, Int.negSucc 89443752334, Int.negSucc 16158694096, Int.ofNat 87593526803, Int.negSucc 10432733771, Int.negSucc 84376130148, Int.ofNat 8840243053, Int.ofNat 82752483714,
    Int.ofNat 21546383113, Int.negSucc 59029246187, Int.negSucc 51686482568, Int.ofNat 6132374548, Int.ofNat 36950346887, Int.ofNat 25489591234, Int.ofNat 2084482841, Int.negSucc 9826890794,
    Int.negSucc 9136579088, Int.negSucc 4138368351, Int.negSucc 517776866, Int.ofNat 775882450, Int.ofNat 780539259, Int.ofNat 455067789, Int.ofNat 202085377, Int.ofNat 73576753,
    Int.ofNat 22767659, Int.ofNat 6108437, Int.ofNat 1431205, Int.ofNat 297163, Int.ofNat 54243, Int.ofNat 8877, Int.ofNat 1271, Int.ofNat 163,
    Int.ofNat 17, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1573875949669742095, Int.ofNat 3147080987228506725, Int.negSucc 3090167702672257540, Int.ofNat 2845564333897663558, Int.negSucc 2303198680107944349, Int.ofNat 1493270081879908576, Int.negSucc 621572017804071989, Int.negSucc 43200689908782297,
    Int.ofNat 348919909496492154, Int.negSucc 344007559246677700, Int.ofNat 200355159950629337, Int.negSucc 69880684942385269, Int.ofNat 7666372578512261, Int.ofNat 5090822560011241, Int.negSucc 2024552835102587, Int.negSucc 335195117467935,
    Int.ofNat 390544481957026, Int.negSucc 66331672905251, Int.negSucc 18522680789549, Int.ofNat 21730126463618, Int.negSucc 17714012954822, Int.ofNat 1711226726527, Int.ofNat 7968205428856, Int.negSucc 3992678294150,
    Int.negSucc 1472592498636, Int.ofNat 2094410345430, Int.negSucc 555817075290, Int.negSucc 513470007227, Int.ofNat 587670592209, Int.negSucc 103821194071, Int.negSucc 180283457133, Int.ofNat 98935236770,
    Int.negSucc 2077269302, Int.ofNat 8394968248, Int.negSucc 37540979985, Int.negSucc 18237969708, Int.ofNat 90312501399, Int.negSucc 31288836516, Int.negSucc 73155927900, Int.ofNat 78277399741,
    Int.ofNat 27933029417, Int.negSucc 93003579040, Int.ofNat 8075300237, Int.ofNat 84806324021, Int.negSucc 28406684972, Int.negSucc 80685268252, Int.ofNat 24616415628, Int.ofNat 82746326998,
    Int.ofNat 8363806098, Int.negSucc 64603852921, Int.negSucc 45389046710, Int.ofNat 13287932667, Int.ofNat 38063888174, Int.ofNat 22571666395, Int.negSucc 625830613, Int.negSucc 10587800937,
    Int.negSucc 8631268941, Int.negSucc 3504134765, Int.negSucc 178672483, Int.ofNat 857641959, Int.ofNat 751774837, Int.ofNat 415155848, Int.ofNat 176805807, Int.ofNat 62201399,
    Int.ofNat 18663559, Int.ofNat 4835890, Int.ofNat 1103140, Int.ofNat 219722, Int.ofNat 39154, Int.ofNat 6071, Int.ofNat 851, Int.ofNat 101,
    Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1078411357545548925, Int.negSucc 2069423326035523682, Int.ofNat 1800844060233569488, Int.negSucc 1350520411014082290, Int.ofNat 766464416888915297, Int.negSucc 171350478378620879, Int.negSucc 273939778551773227, Int.ofNat 462462035571901428,
    Int.negSucc 412254372341923000, Int.ofNat 244889303918554656, Int.negSucc 90702159782990607, Int.ofNat 10304925917049517, Int.ofNat 8719396959176381, Int.negSucc 4117929676190693, Int.negSucc 463696896019836, Int.ofNat 898390785882289,
    Int.negSucc 188619993298281, Int.negSucc 56530740323548, Int.ofNat 32569983619093, Int.negSucc 22192833064952, Int.ofNat 14882375729121, Int.ofNat 5065348784688, Int.negSucc 10239002480503, Int.ofNat 1862217516663,
    Int.ofNat 3068212231708, Int.negSucc 1859275773729, Int.negSucc 254163720073, Int.ofNat 963169333768, Int.negSucc 465807987001, Int.negSucc 307328532765, Int.ofNat 479947268512, Int.negSucc 110092953756,
    Int.negSucc 217636894731, Int.ofNat 222623363906, Int.negSucc 46681873925, Int.negSucc 125265333077, Int.ofNat 145773349015, Int.negSucc 3132999480, Int.negSucc 102593890594, Int.ofNat 77122211141,
    Int.ofNat 28094858570, Int.negSucc 92252471268, Int.ofNat 20581350662, Int.ofNat 79361727648, Int.negSucc 43800049815, Int.negSucc 73369728717, Int.ofNat 40677955884, Int.ofNat 79265849663,
    Int.negSucc 6091620544, Int.negSucc 68648862230, Int.negSucc 37573331254, Int.ofNat 20792160469, Int.ofNat 38471244468, Int.ofNat 18880399018, Int.negSucc 3422401353, Int.negSucc 11101383442,
    Int.negSucc 7987568661, Int.negSucc 2806768020, Int.ofNat 155093160, Int.ofNat 914016772, Int.ofNat 713373309, Int.ofNat 370338098, Int.ofNat 151040265, Int.ofNat 51195776,
    Int.ofNat 14762307, Int.ofNat 3711741, Int.ofNat 808523, Int.ofNat 156949, Int.ofNat 26359, Int.ofNat 4001, Int.ofNat 517, Int.ofNat 60,
    Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 234905306635005427, Int.ofNat 405391465175502263, Int.negSucc 224538233400577114, Int.negSucc 32240141323903126, Int.ofNat 293934730557138762, Int.negSucc 474427320608028507, Int.ofNat 512297320787512221, Int.negSucc 411310188406757279,
    Int.ofNat 241513681140385033, Int.negSucc 90998713137709889, Int.ofNat 8743907779405804, Int.ofNat 12137986589183089, Int.negSucc 6081095234131559, Int.negSucc 677871210485785, Int.ofNat 1651649493746848, Int.negSucc 423405716633331,
    Int.negSucc 146128028816478, Int.ofNat 80197698782366, Int.negSucc 11557295574593, Int.ofNat 21990528588707, Int.negSucc 8590093791186, Int.negSucc 13455310955153, Int.ofNat 10293057979267, Int.ofNat 1656595289404,
    Int.negSucc 4376724985586, Int.ofNat 1375331153045, Int.ofNat 720697219923, Int.negSucc 953336645154, Int.ofNat 255201840370, Int.ofNat 350101704636, Int.negSucc 239772369063, Int.negSucc 135669028316,
    Int.ofNat 168507850114, Int.ofNat 31616569648, Int.negSucc 160710979741, Int.ofNat 64121542376, Int.ofNat 123946568581, Int.negSucc 113528136748, Int.negSucc 47168160252, Int.ofNat 117362233850,
    Int.negSucc 17635164979, Int.negSucc 96085358165, Int.ofNat 50150384349, Int.ofNat 69781116502, Int.negSucc 63311613433, Int.negSucc 61615161517, Int.ofNat 57701401149, Int.ofNat 72520488347,
    Int.negSucc 22453675040, Int.negSucc 70827535660, Int.negSucc 27362487336, Int.ofNat 28120574433, Int.ofNat 37566846244, Int.ofNat 14645993434, Int.negSucc 6138860229, Int.negSucc 11390769143,
    Int.negSucc 7139027601, Int.negSucc 2078014891, Int.ofNat 455747946, Int.ofNat 949756115, Int.ofNat 660268215, Int.ofNat 323075445, Int.ofNat 125686383, Int.ofNat 40706257,
    Int.ofNat 11336903, Int.ofNat 2709894, Int.ofNat 573820, Int.ofNat 104478, Int.ofNat 17160, Int.ofNat 2387, Int.ofNat 303, Int.ofNat 31,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 196916562211686296, Int.ofNat 411726860732930373, Int.negSucc 455511930438057015, Int.ofNat 498036990004385331, Int.negSucc 504098183198755782, Int.ofNat 447689588868973162, Int.negSucc 330856081815031519, Int.ofNat 188537959801751523,
    Int.negSucc 69150254192259912, Int.ofNat 3072972553880265, Int.ofNat 13547191859149875, Int.negSucc 6541566112968429, Int.negSucc 1166134722778831, Int.ofNat 2431155789519790, Int.negSucc 697008504520252, Int.negSucc 286574491370042,
    Int.ofNat 188611720546212, Int.ofNat 9031569821715, Int.ofNat 3968771904328, Int.negSucc 28957553590507, Int.negSucc 3242865328493, Int.ofNat 20255953959646, Int.negSucc 5631368961709, Int.negSucc 6233684900298,
    Int.ofNat 4436152666581, Int.ofNat 110510734658, Int.negSucc 1628447538784, Int.ofNat 1125601047362, Int.ofNat 16902886218, Int.negSucc 672558094011, Int.ofNat 404298560964, Int.ofNat 80030832651,
    Int.negSucc 231913450569, Int.ofNat 126309920959, Int.negSucc 4127715349, Int.negSucc 60539485551, Int.ofNat 83455805525, Int.negSucc 36804020937, Int.negSucc 36661096589, Int.ofNat 77283394616,
    Int.negSucc 28480528180, Int.negSucc 70980325783, Int.ofNat 62671159081, Int.ofNat 49247944988, Int.negSucc 75970995071, Int.negSucc 43274097091, Int.ofNat 72448361750, Int.ofNat 60070686141,
    Int.negSucc 38845153888, Int.negSucc 69409692633, Int.negSucc 15752960119, Int.ofNat 34656639967, Int.ofNat 35527885918, Int.ofNat 9796424996, Int.negSucc 8692282720, Int.negSucc 11263660949,
    Int.negSucc 6151156612, Int.negSucc 1348304333, Int.ofNat 724471268, Int.ofNat 948661339, Int.ofNat 597991995, Int.ofNat 274287692, Int.ofNat 101180476, Int.ofNat 31441785,
    Int.ofNat 8287203, Int.ofNat 1918644, Int.ofNat 379386, Int.ofNat 67426, Int.ofNat 10094, Int.ofNat 1384, Int.ofNat 153, Int.ofNat 15,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 215284813278020330, Int.negSucc 424859401089511907, Int.ofNat 404675565038479664, Int.negSucc 363094757779679148, Int.ofNat 295400328744406839, Int.negSucc 206312743797192547, Int.ofNat 112913648073909010, Int.negSucc 38194775118784657,
    Int.negSucc 2581697200759610, Int.ofNat 11636403233468385, Int.negSucc 4867644402745003, Int.negSucc 1881273717203220, Int.ofNat 2845003675795162, Int.negSucc 809565282646606, Int.negSucc 456884520112970, Int.ofNat 330578740634384,
    Int.ofNat 31572316692140, Int.negSucc 47402905476170, Int.negSucc 42729989765134, Int.ofNat 25382656156756, Int.ofNat 23801007402098, Int.negSucc 21132536583791, Int.negSucc 3098495663784, Int.ofNat 9064669511551,
    Int.negSucc 2425419508341, Int.negSucc 1709078579928, Int.ofNat 1706884734139, Int.negSucc 495968294692, Int.negSucc 596854937847, Int.ofNat 718310634066, Int.ofNat 74629053, Int.negSucc 460888103696,
    Int.ofNat 253862034941, Int.ofNat 117900505301, Int.negSucc 265147272358, Int.ofNat 113257444982, Int.ofNat 145488118981, Int.negSucc 168307575179, Int.negSucc 13310425094, Int.ofNat 127500469403,
    Int.negSucc 62607385362, Int.negSucc 71922688341, Int.ofNat 84766106090, Int.ofNat 31593318190, Int.negSucc 88339516524, Int.negSucc 21942309043, Int.ofNat 84297053559, Int.ofNat 43878067503,
    Int.negSucc 54631915949, Int.negSucc 64942003297, Int.negSucc 2335989975, Int.ofNat 40058925019, Int.ofNat 31703885475, Int.ofNat 4637151286, Int.negSucc 10760622252, Int.negSucc 10809710442,
    Int.negSucc 5010668605, Int.negSucc 635936158, Int.ofNat 923236456, Int.ofNat 921907687, Int.ofNat 525088460, Int.ofNat 225611621, Int.ofNat 79083452, Int.ofNat 23141084,
    Int.ofNat 5878188, Int.ofNat 1265569, Int.ofNat 243564, Int.ofNat 39264, Int.ofNat 5787, Int.ofNat 689, Int.ofNat 76, Int.ofNat 5,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 104448335942612327, Int.ofNat 200993999590561917, Int.negSucc 177667514715282215, Int.ofNat 140790910298592690, Int.negSucc 95282085569704220, Int.ofNat 49744929224936658, Int.negSucc 14308468808382904, Int.negSucc 4316129199774384,
    Int.ofNat 7135328799504576, Int.negSucc 2043405401996658, Int.negSucc 2341996223173129, Int.ofNat 2580465165994839, Int.negSucc 616912048441969, Int.negSucc 596076780001656, Int.ofNat 416310026207119, Int.ofNat 64788930762419,
    Int.negSucc 116593398239810, Int.negSucc 44032809770487, Int.ofNat 68536883057454, Int.ofNat 12498000461454, Int.negSucc 41127172287577, Int.ofNat 8749056593630, Int.ofNat 13731769130224, Int.negSucc 8417158944730,
    Int.negSucc 892082864672, Int.ofNat 2840586753061, Int.negSucc 1531960536344, Int.ofNat 144028966056, Int.ofNat 769679466133, Int.negSucc 605650942103, Int.negSucc 109891908332, Int.ofNat 294110925953,
    Int.negSucc 48139182354, Int.negSucc 104231203020, Int.ofNat 37945450323, Int.ofNat 82105017795, Int.negSucc 40330749639, Int.negSucc 77820948461, Int.ofNat 71488383916, Int.ofNat 51756154159,
    Int.negSucc 94078936117, Int.negSucc 20365009260, Int.ofNat 94049129481, Int.negSucc 4390824426, Int.negSucc 91107665711, Int.ofNat 7042492794, Int.ofNat 90597880801, Int.ofNat 21282591130,
    Int.negSucc 68078687098, Int.negSucc 55169569995, Int.ofNat 11515395620, Int.ofNat 43123143552, Int.ofNat 26595323668, Int.negSucc 589543481, Int.negSucc 12365280134, Int.negSucc 9872869864,
    Int.negSucc 3788412702, Int.negSucc 6057144, Int.ofNat 1068645452, Int.ofNat 858453090, Int.ofNat 447067500, Int.ofNat 179800748, Int.ofNat 58978689, Int.ofNat 16519661,
    Int.ofNat 3886359, Int.ofNat 811112, Int.ofNat 140982, Int.ofNat 22325, Int.ofNat 2842, Int.ofNat 338, Int.ofNat 29, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30096824284871743, Int.negSucc 56417920608738840, Int.ofNat 45895839484932212, Int.negSucc 31022477522287834, Int.ofNat 15507844036604962, Int.negSucc 3415267478386884, Int.negSucc 2550673637701435, Int.ofNat 2618288285925360,
    Int.ofNat 140844456688702, Int.negSucc 2090690117764727, Int.ofNat 1736137190759320, Int.negSucc 237119581307453, Int.negSucc 603187996480706, Int.ofNat 361949807554742, Int.ofNat 115133659219161, Int.negSucc 162922636500917,
    Int.negSucc 48729180854353, Int.ofNat 116563035408482, Int.negSucc 11665384636356, Int.negSucc 60630206535662, Int.ofNat 30964490815984, Int.ofNat 14188174328721, Int.negSucc 17694668298050, Int.ofNat 2062018944761,
    Int.ofNat 4552033038292, Int.negSucc 2839575164944, Int.ofNat 614588370844, Int.ofNat 740408378218, Int.negSucc 1230840499094, Int.ofNat 443458109255, Int.ofNat 492466537273, Int.negSucc 546847559568,
    Int.ofNat 100410622145, Int.ofNat 198840350570, Int.negSucc 226652008959, Int.ofNat 77855275824, Int.ofNat 108783848150, Int.negSucc 133460796994, Int.ofNat 23102017407, Int.ofNat 74179675919,
    Int.negSucc 83881361031, Int.negSucc 10576958975, Int.ofNat 88669203568, Int.negSucc 27666037958, Int.negSucc 83905749712, Int.ofNat 34346035263, Int.ofNat 87961577846, Int.negSucc 3446521583,
    Int.negSucc 76494700791, Int.negSucc 42009424865, Int.ofNat 25083691144, Int.ofNat 44037076847, Int.ofNat 19852763296, Int.negSucc 5618071740, Int.negSucc 13098962550, Int.negSucc 8606820522,
    Int.negSucc 2550421761, Int.ofNat 549233022, Int.ofNat 1124955024, Int.ofNat 773108389, Int.ofNat 367090658, Int.ofNat 136928199, Int.ofNat 42593904, Int.ofNat 11002126,
    Int.ofNat 2495681, Int.ofNat 468544, Int.ofNat 79734, Int.ofNat 10851, Int.ofNat 1381, Int.ofNat 129, Int.ofNat 11, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 5400653775259061, Int.ofNat 9766616962060165, Int.negSucc 7044324867926692, Int.ofNat 3652847280960688, Int.negSucc 860199175680646, Int.negSucc 408400072214056, Int.ofNat 113041687852932, Int.ofNat 847044311626949,
    Int.negSucc 1311993493935105, Int.ofNat 830294443716421, Int.ofNat 30966780043130, Int.negSucc 427607944840504, Int.ofNat 188785034153957, Int.ofNat 149718396076688, Int.negSucc 141901357764838, Int.negSucc 78346356034700,
    Int.ofNat 154776107033096, Int.negSucc 31544962634412, Int.negSucc 79205018631937, Int.ofNat 59376404614508, Int.ofNat 9127235475957, Int.negSucc 29685002289984, Int.ofNat 9365246848943, Int.ofNat 5795802293705,
    Int.negSucc 5039319231472, Int.ofNat 1118382361640, Int.ofNat 415123729239, Int.negSucc 1077738147106, Int.ofNat 885913487755, Int.ofNat 225701055598, Int.negSucc 740550030434, Int.ofNat 203615246201,
    Int.ofNat 316329695617, Int.negSucc 309834741406, Int.ofNat 13762236180, Int.ofNat 241775275932, Int.negSucc 155295776765, Int.negSucc 110431525448, Int.ofNat 166832517748, Int.ofNat 5997224170,
    Int.negSucc 130146992518, Int.ofNat 45276429334, Int.ofNat 88580297220, Int.negSucc 65323040138, Int.negSucc 69613562172, Int.ofNat 64355245057, Int.ofNat 77812494966, Int.negSucc 31267199375,
    Int.negSucc 79775996988, Int.negSucc 23816896461, Int.ofNat 37186700570, Int.ofNat 41347819548, Int.ofNat 12239766830, Int.negSucc 9838385793, Int.negSucc 13147369900, Int.negSucc 6979833797,
    Int.negSucc 1342134151, Int.ofNat 948208491, Int.ofNat 1122455141, Int.ofNat 664771994, Int.ofNat 288375911, Int.ofNat 100662815, Int.ofNat 28734829, Int.ofNat 7106684,
    Int.ofNat 1444671, Int.ofNat 264366, Int.ofNat 38488, Int.ofNat 5224, Int.ofNat 521, Int.ofNat 50, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 831847850380322, Int.negSucc 1491159563540630, Int.ofNat 1073708953388169, Int.negSucc 651681007455397, Int.ofNat 450891545242052, Int.negSucc 516768733279917, Int.ofNat 663205070340812, Int.negSucc 622648763895218,
    Int.ofNat 311861074360859, Int.ofNat 53879251479822, Int.negSucc 180261121963530, Int.ofNat 37531502120952, Int.ofNat 107908190895287, Int.negSucc 42704251817555, Int.negSucc 128463171285512, Int.ofNat 163508459665249,
    Int.negSucc 25822242718730, Int.negSucc 99382811095454, Int.ofNat 84129731276015, Int.ofNat 2936998583231, Int.negSucc 42619246211300, Int.ofNat 20375469676348, Int.ofNat 6372195008107, Int.negSucc 9256325104902,
    Int.ofNat 2526833722552, Int.ofNat 386681425990, Int.negSucc 840737396448, Int.ofNat 1301709628996, Int.negSucc 704175853555, Int.negSucc 509396691897, Int.ofNat 648466721932, Int.negSucc 53830185265,
    Int.negSucc 210590101057, Int.ofNat 109821960293, Int.ofNat 23518830134, Int.negSucc 29754531469, Int.negSucc 24749475915, Int.ofNat 14734519893, Int.ofNat 56343551057, Int.negSucc 47918290827,
    Int.negSucc 60784464649, Int.ofNat 73393110476, Int.ofNat 43675224239, Int.negSucc 85462774702, Int.negSucc 35565765219, Int.ofNat 86197406494, Int.ofNat 53906151698, Int.negSucc 56883800527,
    Int.negSucc 73406255409, Int.negSucc 3760805631, Int.ofNat 45661410117, Int.ofNat 36060815294, Int.ofNat 4105674536, Int.negSucc 13216502755, Int.negSucc 12191819062, Int.negSucc 5165882430,
    Int.negSucc 300959802, Int.ofNat 1232744455, Int.ofNat 1042108002, Int.ofNat 546629350, Int.ofNat 217509268, Int.ofNat 69232477, Int.ofNat 18750357, Int.ofNat 4140375,
    Int.ofNat 815657, Int.ofNat 127161, Int.ofNat 18392, Int.ofNat 1948, Int.ofNat 200, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 299114481744778, Int.ofNat 574834703028816, Int.negSucc 520159939861644, Int.ofNat 465774778481781, Int.negSucc 425819024933364, Int.ofNat 377152463635249, Int.negSucc 279866152432703, Int.ofNat 130878553667567,
    Int.ofNat 7771920654339, Int.negSucc 60252194879848, Int.ofNat 31085561084625, Int.negSucc 15502533439717, Int.ofNat 78993142016695, Int.negSucc 154472190553808, Int.ofNat 122471010241237, Int.ofNat 15069126877208,
    Int.negSucc 120007204395547, Int.ofNat 94366686630106, Int.ofNat 3087481175142, Int.negSucc 54532789091398, Int.ofNat 31609541308678, Int.ofNat 6290374388298, Int.negSucc 14754354516632, Int.ofNat 4710450937011,
    Int.ofNat 1294747524897, Int.negSucc 1259859658547, Int.ofNat 1236937958952, Int.negSucc 1286448503447, Int.negSucc 106762791194, Int.ofNat 1176852876956, Int.negSucc 634253215812, Int.negSucc 276815899812,
    Int.ofNat 478705069005, Int.negSucc 230651233860, Int.negSucc 66944679139, Int.ofNat 252107948853, Int.negSucc 146270760926, Int.negSucc 88583628735, Int.ofNat 149872053870, Int.negSucc 40186781818,
    Int.negSucc 83924056376, Int.ofNat 87188890274, Int.ofNat 25993372375, Int.negSucc 95880854583, Int.negSucc 3520420767, Int.ofNat 97434659640, Int.ofNat 24698390834, Int.negSucc 76882063139,
    Int.negSucc 60615099623, Int.ofNat 17478534159, Int.ofNat 50494179934, Int.ofNat 27320017444, Int.negSucc 3835929121, Int.negSucc 14959991303, Int.negSucc 10576931059, Int.negSucc 3309608201,
    Int.ofNat 588688144, Int.ofNat 1337399863, Int.ofNat 919067347, Int.ofNat 427624496, Int.ofNat 153710945, Int.ofNat 45862199, Int.ofNat 11046122, Int.ofNat 2346578,
    Int.ofNat 392311, Int.ofNat 60464, Int.ofNat 6784, Int.ofNat 740, Int.ofNat 48, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 132640023588478, Int.negSucc 255853813538585, Int.ofNat 229303190808144, Int.negSucc 188808887210009, Int.ofNat 135204495675663, Int.negSucc 68297073310679, Int.negSucc 6101219245343, Int.ofNat 71176915917673,
    Int.negSucc 108783837278618, Int.ofNat 118759670852225, Int.negSucc 121511945242968, Int.ofNat 127330912852020, Int.negSucc 109316212649437, Int.ofNat 34112311841674, Int.ofNat 72927918916565, Int.negSucc 127562437982020,
    Int.ofNat 80235650155777, Int.ofNat 15766163743501, Int.negSucc 64383495411601, Int.ofNat 38632271380723, Int.ofNat 6631230136185, Int.negSucc 20221381343381, Int.ofNat 7576920824843, Int.ofNat 2411946174407,
    Int.negSucc 2105057901372, Int.ofNat 565742659899, Int.negSucc 1118887657123, Int.ofNat 645778149541, Int.ofNat 925108464443, Int.negSucc 1059860129114, Int.negSucc 135518181106, Int.ofNat 665352516996,
    Int.negSucc 263729131256, Int.negSucc 170016162879, Int.ofNat 308319880845, Int.negSucc 105215445841, Int.negSucc 193811023764, Int.ofNat 180027215415, Int.ofNat 71122307564, Int.negSucc 163687473197,
    Int.ofNat 2020603975, Int.ofNat 123182751208, Int.negSucc 37071644134, Int.negSucc 97430957956, Int.ofNat 44240131317, Int.ofNat 96844838381, Int.negSucc 14747506020, Int.negSucc 89097762985,
    Int.negSucc 37508418044, Int.ofNat 36906191503, Int.ofNat 48836613097, Int.ofNat 16810895019, Int.negSucc 10429345954, Int.negSucc 15431480913, Int.negSucc 8277680049, Int.negSucc 1519735062,
    Int.ofNat 1173060462, Int.ofNat 1330680974, Int.ofNat 758192803, Int.ofNat 313686145, Int.ofNat 103977007, Int.ofNat 27463025, Int.ofNat 6305671, Int.ofNat 1132583,
    Int.ofNat 186024, Int.ofNat 22122, Int.ofNat 2548, Int.ofNat 176, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23818373226202, Int.negSucc 52834772674995, Int.ofNat 67685727354347, Int.negSucc 89823458053223, Int.ofNat 115782256031911, Int.negSucc 140302289515771, Int.ofNat 156577356339531, Int.negSucc 157776428743289,
    Int.ofNat 141220878966935, Int.negSucc 109380422249156, Int.ofNat 65553292811878, Int.negSucc 9088896196622, Int.negSucc 56020470367452, Int.ofNat 105942506643677, Int.negSucc 104012408542741, Int.ofNat 41075022921734,
    Int.ofNat 37349312124299, Int.negSucc 67827773893897, Int.ofNat 36380211500474, Int.ofNat 10044018807204, Int.negSucc 24794898805169, Int.ofNat 10255205633879, Int.ofNat 3395822015900, Int.negSucc 3514552508312,
    Int.ofNat 159166214878, Int.negSucc 689295201899, Int.ofNat 1559268966917, Int.ofNat 37520371520, Int.negSucc 1458784327273, Int.ofNat 686631137294, Int.ofNat 476127811131, Int.negSucc 468383381465,
    Int.ofNat 34263653069, Int.ofNat 114790965785, Int.negSucc 72248069647, Int.ofNat 2107106578, Int.ofNat 20376798204, Int.ofNat 25396499475, Int.negSucc 24157949338, Int.negSucc 61765495499,
    Int.ofNat 50840647841, Int.ofNat 63905379459, Int.negSucc 72413565105, Int.negSucc 57761484688, Int.ofNat 79670947890, Int.ofNat 71230939986, Int.negSucc 51913958285, Int.negSucc 85211666176,
    Int.negSucc 10591911074, Int.ofNat 50602524275, Int.ofNat 42626962677, Int.ofNat 5218348797, Int.negSucc 15524133003, Int.negSucc 14095271915, Int.negSucc 5670858410, Int.negSucc 67931265,
    Int.ofNat 1543372483, Int.ofNat 1192429893, Int.ofNat 585636377, Int.ofNat 218273214, Int.ofNat 63669514, Int.ofNat 15849214, Int.ofNat 3065415, Int.ofNat 536788,
    Int.ofNat 67675, Int.ofNat 8220, Int.ofNat 595, Int.ofNat 45, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 72830761922700, Int.ofNat 145260846467353, Int.negSucc 143519335922059, Int.ofNat 138872879273058, Int.negSucc 129107487921000, Int.ofNat 111796527416718, Int.negSucc 85282247628834, Int.ofNat 49721448410894,
    Int.negSucc 8132079941373, Int.negSucc 34126018735634, Int.ofNat 70060763339732, Int.negSucc 91221437125836, Int.ofNat 87174453189715, Int.negSucc 51489795624504, Int.negSucc 5757423369976, Int.ofNat 53107352394364,
    Int.negSucc 58811110243376, Int.ofNat 23637345837318, Int.ofNat 16040306718242, Int.negSucc 26282023705161, Int.ofNat 10289128966347, Int.ofNat 4815100250957, Int.negSucc 5198938692499, Int.ofNat 104541406977,
    Int.ofNat 117970915876, Int.ofNat 1881307090823, Int.negSucc 798766132189, Int.negSucc 1662901428752, Int.ofNat 1667481324289, Int.ofNat 173184896292, Int.negSucc 1019281783514, Int.ofNat 483147597939,
    Int.ofNat 93525567632, Int.negSucc 271211815834, Int.ofNat 278330679100, Int.negSucc 57878433797, Int.negSucc 204251773077, Int.ofNat 169657094380, Int.ofNat 34171618944, Int.negSucc 133617993459,
    Int.ofNat 62324710094, Int.ofNat 66173605002, Int.negSucc 94046871226, Int.negSucc 27239008526, Int.ofNat 102089791119, Int.ofNat 38047213551, Int.negSucc 82314755901, Int.negSucc 71022062608,
    Int.ofNat 19138584662, Int.ofNat 58308873006, Int.ofNat 30408169920, Int.negSucc 5949402456, Int.negSucc 17701695952, Int.negSucc 11661318174, Int.negSucc 3091427161, Int.ofNat 1086082146,
    Int.ofNat 1607216711, Int.ofNat 991789959, Int.ofNat 423292787, Int.ofNat 137661352, Int.ofNat 37303103, Int.ofNat 7791253, Int.ofNat 1455589, Int.ofNat 194656,
    Int.ofNat 24906, Int.ofNat 1885, Int.ofNat 151, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14118162221259, Int.negSucc 25890661230516, Int.ofNat 18848103854133, Int.negSucc 7206990903961, Int.negSucc 8600145028386, Int.ofNat 27456548211318, Int.negSucc 47185012518812, Int.ofNat 64469127198465,
    Int.negSucc 75070897599696, Int.ofNat 74900646809620, Int.negSucc 61075436729452, Int.ofNat 33699787989630, Int.ofNat 2463261042978, Int.negSucc 35866778939659, Int.ofNat 51005438436529, Int.negSucc 38348662024050,
    Int.ofNat 6552742288953, Int.ofNat 20084471147751, Int.negSucc 22858149996794, Int.ofNat 7123945137883, Int.ofNat 5954666201741, Int.negSucc 5500980383997, Int.negSucc 430941160811, Int.ofNat 1204832744546,
    Int.ofNat 1801501308732, Int.negSucc 1747510143572, Int.negSucc 1228663770929, Int.ofNat 2231919633255, Int.negSucc 318049912094, Int.negSucc 1316946913698, Int.ofNat 855688199533, Int.ofNat 232735818949,
    Int.negSucc 495353374109, Int.ofNat 277865095123, Int.ofNat 32809987388, Int.negSucc 298285375713, Int.ofNat 182158660988, Int.ofNat 154662685947, Int.negSucc 206368572219, Int.negSucc 39415966218,
    Int.ofNat 160115586482, Int.negSucc 20109982506, Int.negSucc 119408526500, Int.ofNat 39595689567, Int.ofNat 110165673417, Int.negSucc 15682840779, Int.negSucc 101127873461, Int.negSucc 39093911460,
    Int.ofNat 45797548762, Int.ofNat 54895546384, Int.ofNat 15535777969, Int.negSucc 14438762885, Int.negSucc 17725262608, Int.negSucc 8268488793, Int.negSucc 728180198, Int.ofNat 1697897928,
    Int.ofNat 1499795411, Int.ofNat 755122445, Int.ofNat 277436285, Int.ofNat 82278626, Int.ofNat 18623449, Int.ofNat 3715687, Int.ofNat 527412, Int.ofNat 71031,
    Int.ofNat 5609, Int.ofNat 470, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27109067745460, Int.negSucc 54768580043164, Int.ofNat 56300824390585, Int.negSucc 58101175968471, Int.ofNat 59208503770465, Int.negSucc 58151739597665, Int.ofNat 53444743994152, Int.negSucc 43720107975302,
    Int.ofNat 28531647641007, Int.negSucc 8879036056885, Int.negSucc 12263319185317, Int.ofNat 29959319212053, Int.negSucc 38425795666299, Int.ofNat 33229686024819, Int.negSucc 15428152532364, Int.negSucc 6368012584000,
    Int.ofNat 19145580330129, Int.negSucc 16005615871377, Int.ofNat 3252029933479, Int.ofNat 5462850886706, Int.negSucc 3881976434606, Int.negSucc 1173014803339, Int.ofNat 1356121078617, Int.ofNat 2240998283119,
    Int.negSucc 2873054709218, Int.negSucc 581619479243, Int.ofNat 2783117162406, Int.negSucc 1254742620755, Int.negSucc 1076903236570, Int.ofNat 1254718616642, Int.negSucc 4110275789, Int.negSucc 502417059598,
    Int.ofNat 184104628453, Int.ofNat 45831010699, Int.negSucc 90986001127, Int.ofNat 64896061328, Int.ofNat 49758474742, Int.negSucc 72248511640, Int.negSucc 60704883350, Int.ofNat 74601643236,
    Int.ofNat 64046511318, Int.negSucc 82896062910, Int.negSucc 58838143471, Int.ofNat 89425674078, Int.ofNat 72375025673, Int.negSucc 64991061652, Int.negSucc 92227800482, Int.negSucc 2068508336,
    Int.ofNat 61673629882, Int.ofNat 44411176957, Int.negSucc 97737821, Int.negSucc 20158981963, Int.negSucc 14968297313, Int.negSucc 4598699951, Int.ofNat 932096496, Int.ofNat 1960549614,
    Int.ofNat 1229906644, Int.ofNat 520452874, Int.ofNat 170148396, Int.ofNat 41918840, Int.ofNat 8943340, Int.ofNat 1348401, Int.ofNat 191027, Int.ofNat 15729,
    Int.ofNat 1372, Int.ofNat 37, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 13857954450913, Int.ofNat 26970666515817, Int.negSucc 24784669133365, Int.ofNat 20890757198968, Int.negSucc 15235938139794, Int.ofNat 7682324839610, Int.ofNat 1358548802663, Int.negSucc 11163302011628,
    Int.ofNat 20171329552456, Int.negSucc 26476838708761, Int.ofNat 27938894919072, Int.negSucc 23261584923032, Int.ofNat 12862751398269, Int.ofNat 285213294016, Int.negSucc 10928426071363, Int.ofNat 14210900927696,
    Int.negSucc 9166865927626, Int.ofNat 958377119958, Int.ofNat 3434135453901, Int.negSucc 1786561699502, Int.negSucc 1093439023334, Int.ofNat 87924465717, Int.ofNat 3139380421455, Int.negSucc 3306360090188,
    Int.negSucc 613390855639, Int.ofNat 3600002756341, Int.negSucc 2217736684097, Int.negSucc 899113194739, Int.ofNat 1915651513462, Int.negSucc 660703689120, Int.negSucc 480413936332, Int.ofNat 448793529884,
    Int.negSucc 145130294716, Int.ofNat 96860313483, Int.ofNat 59726706662, Int.negSucc 234940168941, Int.ofNat 100938400488, Int.ofNat 104400927331, Int.negSucc 125998595673, Int.ofNat 26472110027,
    Int.ofNat 74030803018, Int.negSucc 86143682583, Int.negSucc 26294854224, Int.ofNat 108283896677, Int.ofNat 29270193527, Int.negSucc 99036394735, Int.negSucc 69073333330, Int.ofNat 36188027788,
    Int.ofNat 67622733997, Int.ofNat 25568548320, Int.negSucc 14072400464, Int.negSucc 20922816318, Int.negSucc 10785151165, Int.negSucc 1396235656, Int.ofNat 2039335232, Int.ofNat 1804065575,
    Int.ofNat 906380354, Int.ofNat 329902695, Int.ofNat 88950728, Int.ofNat 20326377, Int.ofNat 3258007, Int.ofNat 485223, Int.ofNat 41622, Int.ofNat 3775,
    Int.ofNat 106, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5501760894037, Int.ofNat 11470242214635, Int.negSucc 12723824260891, Int.ofNat 14696816327474, Int.negSucc 16986505324680, Int.ofNat 19234375470551, Int.negSucc 20706279925492, Int.ofNat 20802521088455,
    Int.negSucc 18752433914037, Int.ofNat 14353989904413, Int.negSucc 7795134777856, Int.ofNat 331776615473, Int.ofNat 6226216087336, Int.negSucc 9755482193030, Int.ofNat 9148056364666, Int.negSucc 5283500431196,
    Int.ofNat 906415576976, Int.ofNat 1083238498292, Int.negSucc 613433395477, Int.ofNat 155594459418, Int.negSucc 1790215762056, Int.ofNat 3764681842692, Int.negSucc 2657328957993, Int.negSucc 1372206676047,
    Int.ofNat 4148565804788, Int.negSucc 2556046960585, Int.negSucc 1123448689433, Int.ofNat 2558299694702, Int.negSucc 1126019488439, Int.negSucc 653255335786, Int.ofNat 968006713336, Int.negSucc 314512869445,
    Int.negSucc 64145727921, Int.ofNat 198636737298, Int.negSucc 349537454129, Int.ofNat 119455734980, Int.ofNat 282821701948, Int.negSucc 241003476865, Int.negSucc 107325307929, Int.ofNat 207310122118,
    Int.negSucc 6877313980, Int.negSucc 143974651527, Int.ofNat 54042653187, Int.ofNat 120175046387, Int.negSucc 41733482422, Int.negSucc 116745293182, Int.negSucc 20697411569, Int.ofNat 67399193928,
    Int.ofNat 55620654851, Int.ofNat 4322900510, Int.negSucc 22146111632, Int.negSucc 18478282969, Int.negSucc 5937433355, Int.ofNat 1178496416, Int.ofNat 2318488867, Int.ofNat 1458526538,
    Int.ofNat 599460980, Int.ofNat 178121359, Int.ofNat 43682977, Int.ofNat 7450254, Int.ofNat 1165807, Int.ofNat 104102, Int.ofNat 9802, Int.ofNat 282,
    Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8329594488008, Int.negSucc 16577505360594, Int.ofNat 16266485841273, Int.negSucc 15643533365773, Int.ofNat 14504719319043, Int.negSucc 12711978217523, Int.ofNat 10063300803472, Int.negSucc 6615366283519,
    Int.ofNat 2471266755108, Int.ofNat 1794999882485, Int.negSucc 5591960332456, Int.ofNat 7984486902320, Int.negSucc 8513624524445, Int.ofNat 7021978851023, Int.negSucc 4321610583944, Int.ofNat 1541936963292,
    Int.ofNat 367746612322, Int.negSucc 1406538514924, Int.ofNat 2452246679617, Int.negSucc 3570387088398, Int.ofNat 3662272992374, Int.negSucc 1287395792894, Int.negSucc 2466608008893, Int.ofNat 4247693758505,
    Int.negSucc 2298907283304, Int.negSucc 1384462998490, Int.ofNat 2823188635536, Int.negSucc 1193596703910, Int.negSucc 821554097649, Int.ofNat 1224345294375, Int.negSucc 308339586725, Int.negSucc 356028070448,
    Int.ofNat 267102117851, Int.negSucc 138020378258, Int.ofNat 33274713897, Int.ofNat 207334643580, Int.negSucc 175655223765, Int.negSucc 142070409297, Int.ofNat 180195270369, Int.ofNat 78695016084,
    Int.negSucc 148134555302, Int.negSucc 42713166411, Int.ofNat 130817836467, Int.ofNat 49344212100, Int.negSucc 104991651361, Int.negSucc 85392458217, Int.ofNat 31090155646, Int.ofNat 75832650532,
    Int.ofNat 34420882847, Int.negSucc 13953869542, Int.negSucc 25266669797, Int.negSucc 12857782586, Int.negSucc 1350868598, Int.ofNat 2441986183, Int.ofNat 2150863444, Int.ofNat 1019676157,
    Int.ofNat 336892430, Int.ofNat 88881412, Int.ofNat 16145388, Int.ofNat 2652947, Int.ofNat 246432, Int.ofNat 24062, Int.ofNat 707, Int.ofNat 24,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1691361428331, Int.ofNat 3128170105350, Int.negSucc 2447467951364, Int.ofNat 1273759681839, Int.ofNat 286189325626, Int.negSucc 2209899540295, Int.ofNat 4296304248336, Int.negSucc 6330073929781,
    Int.ofNat 7987021141447, Int.negSucc 8888065586378, Int.ofNat 8794023533773, Int.negSucc 7493614520707, Int.ofNat 5262431277625, Int.negSucc 2391590592385, Int.negSucc 361156885948, Int.ofNat 2639681226183,
    Int.negSucc 4053640938231, Int.ofNat 4613161573061, Int.negSucc 4114176199902, Int.ofNat 2172468987605, Int.ofNat 867015331094, Int.negSucc 3730974267110, Int.ofNat 4137845537720, Int.negSucc 1627591224844,
    Int.negSucc 1685934403705, Int.ofNat 2899148472142, Int.negSucc 1245231329046, Int.negSucc 794244683983, Int.ofNat 1190011594885, Int.negSucc 327496711089, Int.negSucc 355409691538, Int.ofNat 192414131963,
    Int.ofNat 92428054853, Int.ofNat 34646479473, Int.negSucc 104725416247, Int.negSucc 50375893855, Int.ofNat 57055395313, Int.ofNat 12074213940, Int.ofNat 26485901315, Int.negSucc 10403897741,
    Int.negSucc 77433343030, Int.ofNat 31955656442, Int.ofNat 107052390346, Int.negSucc 22408139408, Int.negSucc 119380234085, Int.negSucc 37520907707, Int.ofNat 69846613082, Int.ofNat 68638895196,
    Int.ofNat 6779441748, Int.negSucc 27133586055, Int.negSucc 21304523412, Int.negSucc 6254396878, Int.ofNat 1644754501, Int.ofNat 2862706625, Int.ofNat 1620263474, Int.ofNat 602299835,
    Int.ofNat 171427790, Int.ofNat 33198041, Int.ofNat 5724953, Int.ofNat 552772, Int.ofNat 55924, Int.ofNat 1678, Int.ofNat 59, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4010505519477, Int.ofNat 8134125728412, Int.negSucc 8296966462131, Int.ofNat 8612270179862, Int.negSucc 8831370209650, Int.ofNat 8981847782642, Int.negSucc 8764214129602, Int.ofNat 8165688991579,
    Int.negSucc 6938764829704, Int.ofNat 5149876461720, Int.negSucc 2802938110616, Int.ofNat 180224586512, Int.ofNat 2349657677814, Int.negSucc 4392691216354, Int.ofNat 5464357218572, Int.negSucc 5458286264571,
    Int.ofNat 4174400799853, Int.negSucc 1970725451131, Int.negSucc 848988667602, Int.ofNat 3345581577457, Int.negSucc 4406039537998, Int.ofNat 3273080352806, Int.negSucc 294875051496, Int.negSucc 2404457354445,
    Int.ofNat 2949959283134, Int.negSucc 1223975068758, Int.negSucc 849003763582, Int.ofNat 1309622991088, Int.negSucc 511960423897, Int.negSucc 151117925037, Int.ofNat 183349134312, Int.ofNat 5609428575,
    Int.ofNat 142800148670, Int.negSucc 318453826180, Int.negSucc 27618233020, Int.ofNat 357355251906, Int.negSucc 143959008898, Int.negSucc 177842248174, Int.ofNat 175061653425, Int.ofNat 11332510727,
    Int.negSucc 123806952382, Int.ofNat 77439704370, Int.ofNat 96361627379, Int.negSucc 92615641170, Int.negSucc 113517042205, Int.ofNat 28725309550, Int.ofNat 92787483169, Int.ofNat 38792680812,
    Int.negSucc 19368997319, Int.negSucc 28998196051, Int.negSucc 13867868598, Int.negSucc 758633156, Int.ofNat 3331811184, Int.ofNat 2396597716, Int.ofNat 1018549194, Int.ofNat 313781505,
    Int.ofNat 64841356, Int.ofNat 11728317, Int.ofNat 1176184, Int.ofNat 123197, Int.ofNat 3769, Int.ofNat 138, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2667917318877, Int.negSucc 5269540718086, Int.ofNat 4941743392432, Int.negSucc 4456250355892, Int.ofNat 3657931530597, Int.negSucc 2661622678095, Int.ofNat 1324962670168, Int.ofNat 159823497685,
    Int.negSucc 1848740578419, Int.ofNat 3414950840386, Int.negSucc 4781416355421, Int.ofNat 5547364086434, Int.negSucc 5597678936867, Int.ofNat 4724079046460, Int.negSucc 3010638196715, Int.ofNat 745683020564,
    Int.ofNat 1667814412275, Int.negSucc 3484546276595, Int.ofNat 4226775625496, Int.negSucc 3356315227490, Int.ofNat 1155724854591, Int.ofNat 1435471276753, Int.negSucc 3032098074740, Int.ofNat 2532469332768,
    Int.negSucc 604416869870, Int.negSucc 1209805394136, Int.ofNat 1559504211467, Int.negSucc 590406124423, Int.negSucc 199083481453, Int.ofNat 357725947670, Int.negSucc 245005906771, Int.ofNat 168449562700,
    Int.negSucc 205138518235, Int.negSucc 90014718595, Int.ofNat 467575811788, Int.negSucc 176613113606, Int.negSucc 360669283431, Int.ofNat 276408008585, Int.ofNat 160609968374, Int.negSucc 234556518576,
    Int.negSucc 26299520338, Int.ofNat 184522733975, Int.negSucc 9564346108, Int.negSucc 158907115281, Int.negSucc 39810397897, Int.ofNat 90644197020, Int.ofNat 74499473431, Int.ofNat 1587707707,
    Int.negSucc 32264426867, Int.negSucc 23735185287, Int.negSucc 5467199759, Int.ofNat 3126295643, Int.ofNat 3280274456, Int.ofNat 1630333498, Int.ofNat 545684268, Int.ofNat 120426213,
    Int.ofNat 22832631, Int.ofNat 2376334, Int.ofNat 257510, Int.ofNat 8034, Int.ofNat 300, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1335472502026, Int.negSucc 2741697233687, Int.ofNat 2968127721554, Int.negSucc 3305472128431, Int.ofNat 3751243987623, Int.negSucc 4201599409873, Int.ofNat 4641643767685, Int.negSucc 4884775058798,
    Int.ofNat 4925357137016, Int.negSucc 4521245731122, Int.ofNat 3751681453659, Int.negSucc 2439644125695, Int.ofNat 862494735923, Int.ofNat 930724514418, Int.negSucc 2466371976282, Int.ofNat 3470695605332,
    Int.negSucc 3593475610148, Int.ofNat 2664471855896, Int.negSucc 1001761534944, Int.negSucc 1029418240489, Int.ofNat 2395054041591, Int.negSucc 2590186464600, Int.ofNat 1403087814811, Int.ofNat 411176139293,
    Int.negSucc 1481359087933, Int.ofNat 1378804004672, Int.negSucc 308003699971, Int.negSucc 511158554255, Int.ofNat 484418846277, Int.negSucc 236489366137, Int.ofNat 24723582827, Int.ofNat 32838483120,
    Int.negSucc 75371913154, Int.ofNat 278332632343, Int.negSucc 139657894643, Int.negSucc 316080494208, Int.ofNat 249885146612, Int.ofNat 213281671693, Int.negSucc 228041816910, Int.negSucc 115200433008,
    Int.ofNat 183991020048, Int.ofNat 82106940995, Int.negSucc 141649964912, Int.negSucc 109002842795, Int.ofNat 51520963390, Int.ofNat 100549500933, Int.ofNat 35963412923, Int.negSucc 26733620681,
    Int.negSucc 34284305060, Int.negSucc 12958897050, Int.ofNat 1661060269, Int.ofNat 4111960217, Int.ofNat 2471529100, Int.ofNat 902635383, Int.ofNat 212882913, Int.ofNat 42279478,
    Int.ofNat 4562722, Int.ofNat 511195, Int.ofNat 16261, Int.ofNat 622, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1884502839004, Int.ofNat 3784391617504, Int.negSucc 3675796589068, Int.ofNat 3571449324646, Int.negSucc 3307275353268, Int.ofNat 2977677532400, Int.negSucc 2443887259589, Int.ofNat 1771919475033,
    Int.negSucc 911240700943, Int.negSucc 80467849005, Int.ofNat 1087686146058, Int.negSucc 2052779976843, Int.ofNat 2675271232047, Int.negSucc 2965315711552, Int.ofNat 2587520647660, Int.negSucc 1779534822546,
    Int.ofNat 470731037715, Int.ofNat 821082904702, Int.negSucc 1782680596776, Int.ofNat 2035098342417, Int.negSucc 1356058366428, Int.ofNat 250643091710, Int.ofNat 895311163004, Int.negSucc 1215458954396,
    Int.ofNat 710766979255, Int.ofNat 65967824605, Int.negSucc 567867381942, Int.ofNat 316473329508, Int.ofNat 56767350166, Int.negSucc 92639889707, Int.ofNat 15267129642, Int.ofNat 77134266335,
    Int.ofNat 24699754516, Int.negSucc 176403122134, Int.negSucc 33665761394, Int.ofNat 179250392874, Int.ofNat 53675965620, Int.negSucc 120659609082, Int.negSucc 80758982507, Int.ofNat 85298278025,
    Int.ofNat 112171198869, Int.negSucc 54931957657, Int.negSucc 141563208025, Int.negSucc 22952254881, Int.ofNat 101596128325, Int.ofNat 79228724140, Int.negSucc 8662510035, Int.negSucc 42823617732,
    Int.negSucc 23224631028, Int.negSucc 1720837671, Int.ofNat 4630232198, Int.ofNat 3550875049, Int.ofNat 1421787119, Int.ofNat 358511737, Int.ofNat 74527640, Int.ofNat 8332389,
    Int.ofNat 964599, Int.ofNat 31286, Int.ofNat 1224, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 93887864841, Int.negSucc 194639915605, Int.ofNat 3855043538, Int.ofNat 167845278231, Int.negSucc 530646256924, Int.ofNat 849102903527, Int.negSucc 1322231578318, Int.ofNat 1684897190606,
    Int.negSucc 2103898223791, Int.ofNat 2299624545684, Int.negSucc 2392175201165, Int.ofNat 2161982477333, Int.negSucc 1698826511939, Int.ofNat 978184399017, Int.negSucc 92805814607, Int.negSucc 698971411578,
    Int.ofNat 1343562673056, Int.negSucc 1461714038504, Int.ofNat 1214676976866, Int.negSucc 517696910890, Int.negSucc 211405063481, Int.ofNat 655441928311, Int.negSucc 700491875771, Int.ofNat 265435989085,
    Int.ofNat 81243105607, Int.negSucc 172528946365, Int.ofNat 19647199132, Int.ofNat 173390335096, Int.ofNat 45488851817, Int.negSucc 291612138995, Int.ofNat 205893233808, Int.ofNat 40252960533,
    Int.negSucc 336268501642, Int.ofNat 251630430660, Int.ofNat 189316967077, Int.negSucc 269324473233, Int.negSucc 4616137204, Int.ofNat 119489822272, Int.negSucc 63918356788, Int.ofNat 29629849258,
    Int.ofNat 76383958447, Int.negSucc 106806406017, Int.negSucc 117242370641, Int.ofNat 66276149921, Int.ofNat 122541921188, Int.ofNat 23532854010, Int.negSucc 46024287670, Int.negSucc 35581267438,
    Int.negSucc 7600018665, Int.ofNat 4491474064, Int.ofNat 4838621667, Int.ofNat 2135093625, Int.ofNat 575669394, Int.ofNat 125154452, Int.ofNat 14482867, Int.ofNat 1731431,
    Int.ofNat 57263, Int.ofNat 2290, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1018211185515, Int.negSucc 2035775675137, Int.ofNat 2075347394380, Int.negSucc 2096170029102, Int.ofNat 2141701858133, Int.negSucc 2117159340132, Int.ofNat 2088066378513, Int.negSucc 1914267423116,
    Int.ofNat 1707312534414, Int.negSucc 1295264219507, Int.ofNat 860387591808, Int.negSucc 244583004954, Int.negSucc 300191572229, Int.ofNat 861544825412, Int.negSucc 1198382305409, Int.ofNat 1316563647335,
    Int.negSucc 1163305674933, Int.ofNat 720470151515, Int.negSucc 245061978434, Int.negSucc 279888272500, Int.ofNat 509396947265, Int.negSucc 547308107039, Int.ofNat 414651881875, Int.negSucc 188808853186,
    Int.ofNat 147746473220, Int.ofNat 1632945659, Int.negSucc 167422071992, Int.ofNat 357547273558, Int.negSucc 490676877572, Int.ofNat 102080744874, Int.ofNat 368923244185, Int.negSucc 498291776357,
    Int.ofNat 265888057382, Int.ofNat 322824988348, Int.negSucc 554461398945, Int.ofNat 24507496734, Int.ofNat 414665352019, Int.negSucc 188760237774, Int.negSucc 160320403056, Int.ofNat 207593171247,
    Int.ofNat 2045673106, Int.negSucc 207523514712, Int.negSucc 7134720647, Int.ofNat 155435304050, Int.ofNat 68186547929, Int.negSucc 40875607671, Int.negSucc 48682119529, Int.negSucc 16292199754,
    Int.ofNat 3330329897, Int.ofNat 6259832597, Int.ofNat 3060487342, Int.ofNat 882040123, Int.ofNat 200360438, Int.ofNat 23974938, Int.ofNat 2958425, Int.ofNat 99779,
    Int.ofNat 4080, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 621333350408, Int.ofNat 1247436900351, Int.negSucc 1155472452833, Int.ofNat 1064301783072, Int.negSucc 878286016035, Int.ofNat 671389521999, Int.negSucc 386193870092, Int.ofNat 60041701757,
    Int.ofNat 290380657114, Int.negSucc 678027344611, Int.ofNat 980749070677, Int.negSucc 1279476513765, Int.ofNat 1352520109396, Int.negSucc 1368048700318, Int.ofNat 1084440696808, Int.negSucc 747067977875,
    Int.ofNat 233086867420, Int.ofNat 240359249920, Int.negSucc 586700278170, Int.ofNat 820608663135, Int.negSucc 713108895129, Int.ofNat 578011060192, Int.negSucc 215342116688, Int.negSucc 102127132627,
    Int.ofNat 348351451716, Int.negSucc 613202212937, Int.ofNat 497070538179, Int.negSucc 245075170303, Int.negSucc 232100444449, Int.ofNat 692941018887, Int.negSucc 485257801951, Int.negSucc 39489066138,
    Int.ofNat 499751682178, Int.negSucc 599074406636, Int.negSucc 63193181713, Int.ofNat 655086517196, Int.negSucc 232212740619, Int.negSucc 390460480919, Int.ofNat 296968241215, Int.ofNat 160407221724,
    Int.negSucc 272077796694, Int.negSucc 108228253581, Int.ofNat 169904357981, Int.ofNat 120312688160, Int.negSucc 25857888683, Int.negSucc 60786973470, Int.negSucc 27672110691, Int.ofNat 857008618,
    Int.ofNat 7699688877, Int.ofNat 4192909988, Int.ofNat 1290511769, Int.ofNat 305970997, Int.ofNat 37820485, Int.ofNat 4814821, Int.ofNat 165619, Int.ofNat 6924,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 434433662585, Int.ofNat 819546935410, Int.negSucc 936499325062, Int.ofNat 948996175404, Int.negSucc 1116555155375, Int.ofNat 1161931993424, Int.negSucc 1332076723710, Int.ofNat 1352871700178,
    Int.negSucc 1440005609921, Int.ofNat 1355865038711, Int.negSucc 1255428885502, Int.ofNat 1003553541229, Int.negSucc 660199523362, Int.ofNat 275094624568, Int.ofNat 216866010814, Int.negSucc 547001909922,
    Int.ofNat 914980199871, Int.negSucc 940941478540, Int.ofNat 906163048488, Int.negSucc 580384160796, Int.ofNat 158683238502, Int.ofNat 215360625506, Int.negSucc 631082451088, Int.ofNat 665202173620,
    Int.negSucc 610757299880, Int.ofNat 247097195408, Int.ofNat 288758626843, Int.negSucc 552325671802, Int.ofNat 667470908116, Int.negSucc 239482882536, Int.negSucc 434824841899, Int.ofNat 587198829887,
    Int.negSucc 361061827901, Int.negSucc 219023290678, Int.ofNat 708327355800, Int.negSucc 182864308862, Int.negSucc 563813390073, Int.ofNat 324481692494, Int.ofNat 319942437919, Int.negSucc 300643095824,
    Int.negSucc 216641961413, Int.ofNat 164034986840, Int.ofNat 172709387904, Int.negSucc 1889560672, Int.negSucc 70241763384, Int.negSucc 41073449724, Int.negSucc 3029765497, Int.ofNat 9022957520,
    Int.ofNat 5497738671, Int.ofNat 1804189314, Int.ofNat 445952765, Int.ofNat 56883224, Int.ofNat 7467960, Int.ofNat 262026, Int.ofNat 11201, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 597496301982, Int.negSucc 1165227522853, Int.ofNat 1164731151378, Int.negSucc 1092483580400, Int.ofNat 1054867205810, Int.negSucc 911648940353, Int.ofNat 817174461325, Int.negSucc 572594636647,
    Int.ofNat 406634008574, Int.negSucc 59498855421, Int.negSucc 156538101156, Int.ofNat 535723423208, Int.negSucc 716422202471, Int.ofNat 966689086294, Int.negSucc 981029862350, Int.ofNat 918993208462,
    Int.negSucc 694994379442, Int.ofNat 291747747374, Int.ofNat 46979921286, Int.negSucc 514724791682, Int.ofNat 669659384123, Int.negSucc 756336774101, Int.ofNat 546289278506, Int.negSucc 115547150702,
    Int.negSucc 223030477928, Int.ofNat 632945665927, Int.negSucc 598765191913, Int.ofNat 278538504652, Int.ofNat 117497293321, Int.negSucc 621938105360, Int.ofNat 504835245515, Int.ofNat 9239085041,
    Int.negSucc 357370700564, Int.ofNat 546435390718, Int.negSucc 70422117874, Int.negSucc 605390599931, Int.ofNat 295193921223, Int.ofNat 428140351199, Int.negSucc 297132973239, Int.negSucc 308165681126,
    Int.ofNat 143195845095, Int.ofNat 217824456566, Int.ofNat 27407091500, Int.negSucc 75999553776, Int.negSucc 55313869180, Int.negSucc 8149962580, Int.ofNat 10104275923, Int.ofNat 6909075511,
    Int.ofNat 2411636141, Int.ofNat 620652511, Int.ofNat 81606228, Int.ofNat 11044263, Int.ofNat 395329, Int.ofNat 17281, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 119642954295, Int.negSucc 186950383386, Int.ofNat 289697085988, Int.negSucc 289839866672, Int.ofNat 432966496384, Int.negSucc 479502518091, Int.ofNat 637381489338, Int.negSucc 708717516128,
    Int.ofNat 829530715547, Int.negSucc 880636720453, Int.ofNat 886321625826, Int.negSucc 855093071737, Int.ofNat 673586652479, Int.negSucc 518893566160, Int.ofNat 159763023370, Int.ofNat 74883256772,
    Int.negSucc 444565265346, Int.ofNat 604920964005, Int.negSucc 704213547735, Int.ofNat 629940166938, Int.negSucc 318301071510, Int.ofNat 53673823899, Int.ofNat 380187458338, Int.negSucc 528933279914,
    Int.ofNat 522235669600, Int.negSucc 331796399809, Int.negSucc 165153429692, Int.ofNat 382502487204, Int.negSucc 492161820206, Int.ofNat 277239301387, Int.ofNat 290439919544, Int.negSucc 409712467388,
    Int.ofNat 260582780179, Int.ofNat 58992057582, Int.negSucc 501742421931, Int.ofNat 228327325036, Int.ofNat 450180204693, Int.negSucc 274346084039, Int.negSucc 362208084438, Int.ofNat 117886132695,
    Int.ofNat 249601644428, Int.ofNat 56366715564, Int.negSucc 77958178903, Int.negSucc 68856730108, Int.negSucc 14008904558, Int.ofNat 10860190430, Int.ofNat 8334331708, Int.ofNat 3083815518,
    Int.ofNat 825171199, Int.ofNat 111715615, Int.ofNat 15580061, Int.ofNat 569044, Int.ofNat 25442, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 374432428933, Int.ofNat 697743696507, Int.negSucc 743346449168, Int.ofNat 679352295054, Int.negSucc 714146534022, Int.ofNat 619490306220, Int.negSucc 626161967670, Int.ofNat 479388115325,
    Int.negSucc 434724494576, Int.ofNat 226672987076, Int.negSucc 117944772152, Int.negSucc 121982012297, Int.ofNat 271406573345, Int.negSucc 453673953892, Int.ofNat 568513378476, Int.negSucc 566440829528,
    Int.ofNat 551291194321, Int.negSucc 306910824894, Int.ofNat 142033786647, Int.ofNat 193816948784, Int.negSucc 371083326869, Int.ofNat 463664810252, Int.negSucc 451863954826, Int.ofNat 142572674690,
    Int.ofNat 47661970340, Int.negSucc 359020769359, Int.ofNat 422035597773, Int.negSucc 188035278660, Int.ofNat 8677078377, Int.ofNat 354294691311, Int.negSucc 354195034242, Int.negSucc 3907017961,
    Int.ofNat 165129774093, Int.negSucc 305069572271, Int.ofNat 143201497809, Int.ofNat 382549799889, Int.negSucc 244577625078, Int.negSucc 367685826137, Int.ofNat 99073157132, Int.ofNat 264594278523,
    Int.ofNat 78750163461, Int.negSucc 76943361486, Int.negSucc 80076086872, Int.negSucc 19850086636, Int.ofNat 11270969092, Int.ofNat 9664798525, Int.ofNat 3774180598, Int.ofNat 1048419818,
    Int.ofNat 145982753, Int.ofNat 20972940, Int.ofNat 781765, Int.ofNat 35758, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6461836521, Int.negSucc 19901277229, Int.negSucc 12868340955, Int.ofNat 37156079518, Int.negSucc 88638017676, Int.ofNat 147425802153, Int.negSucc 205236310711, Int.ofNat 294075959636,
    Int.negSucc 334733450975, Int.ofNat 433067208666, Int.negSucc 420069065357, Int.ofNat 486816312308, Int.negSucc 383642416790, Int.ofNat 369893685735, Int.negSucc 177061826329, Int.ofNat 65151723041,
    Int.ofNat 134338388460, Int.negSucc 285148526390, Int.ofNat 335681169074, Int.negSucc 400639377901, Int.ofNat 211365551874, Int.negSucc 118940018346, Int.negSucc 144225173063, Int.ofNat 282305446299,
    Int.negSucc 267840805094, Int.ofNat 254352591289, Int.ofNat 59553244842, Int.negSucc 184008333738, Int.ofNat 236708185435, Int.negSucc 215488314634, Int.negSucc 140534145284, Int.ofNat 222104942323,
    Int.negSucc 101666966950, Int.ofNat 52954291753, Int.ofNat 252669995988, Int.negSucc 212589395761, Int.negSucc 325476919608, Int.ofNat 93274744580, Int.ofNat 262093255827, Int.ofNat 89550621404,
    Int.negSucc 74319348365, Int.negSucc 87557598162, Int.negSucc 24794198748, Int.ofNat 11382385520, Int.ofNat 10790113095, Int.ofNat 4422801643, Int.ofNat 1273377762, Int.ofNat 182141544,
    Int.ofNat 26949072, Int.ofNat 1025400, Int.ofNat 47990, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 179640722247, Int.negSucc 296804847805, Int.ofNat 360125185836, Int.negSucc 297773720611, Int.ofNat 356431809692, Int.negSucc 289138567295, Int.ofNat 330160038408, Int.negSucc 251505232744,
    Int.ofNat 255688448942, Int.negSucc 163983702661, Int.ofNat 113418835915, Int.negSucc 21794512154, Int.negSucc 83823265880, Int.ofNat 138783056387, Int.negSucc 263379836559, Int.ofNat 231209889393,
    Int.negSucc 303199947348, Int.ofNat 166169673772, Int.negSucc 125233509844, Int.negSucc 36548658381, Int.ofNat 161867312570, Int.negSucc 183364787117, Int.ofNat 262067293396, Int.negSucc 80064575436,
    Int.ofNat 17860460439, Int.ofNat 132733688039, Int.negSucc 233746993888, Int.ofNat 74473038804, Int.negSucc 48514011079, Int.negSucc 136286706311, Int.ofNat 218454598425, Int.ofNat 34266057545,
    Int.negSucc 32277995409, Int.ofNat 105881293408, Int.negSucc 175323588659, Int.negSucc 247210741335, Int.ofNat 99853039520, Int.ofNat 243555127925, Int.ofNat 86492841745, Int.negSucc 71389567456,
    Int.negSucc 90359380321, Int.negSucc 28032835019, Int.ofNat 11284945275, Int.ofNat 11613438302, Int.ofNat 4964392256, Int.ofNat 1478840923, Int.ofNat 217038542, Int.ofNat 33062559,
    Int.ofNat 1284458, Int.ofNat 61526, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30834686970, Int.ofNat 29144130077, Int.negSucc 52112090282, Int.ofNat 4056716087, Int.negSucc 23143674861, Int.negSucc 45520875925, Int.ofNat 24387133369, Int.negSucc 114205906316,
    Int.ofNat 83609880069, Int.negSucc 184699154995, Int.ofNat 135789601494, Int.negSucc 222708781297, Int.ofNat 149972464139, Int.negSucc 185006167645, Int.ofNat 98353215197, Int.negSucc 52460087904,
    Int.negSucc 9799114802, Int.ofNat 121044480880, Int.negSucc 102612866415, Int.ofNat 200628348498, Int.negSucc 87329368321, Int.ofNat 80268229798, Int.ofNat 27417957597, Int.negSucc 134617050024,
    Int.ofNat 81232384477, Int.negSucc 152399135304, Int.negSucc 17218077716, Int.ofNat 84092239080, Int.negSucc 57436040241, Int.ofNat 158213925140, Int.ofNat 74189791465, Int.negSucc 100038570943,
    Int.negSucc 13368574049, Int.negSucc 127695505186, Int.negSucc 151376492543, Int.ofNat 111818544397, Int.ofNat 211876803922, Int.ofNat 70679697486, Int.negSucc 68859302241, Int.negSucc 88173739387,
    Int.negSucc 29021962423, Int.ofNat 11077559149, Int.ofNat 12064211630, Int.ofNat 5338887935, Int.ofNat 1642538115, Int.ofNat 247038248, Int.ofNat 38737283, Int.ofNat 1536937,
    Int.ofNat 75370, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 72914501410, Int.ofNat 88461570730, Int.negSucc 146359778354, Int.ofNat 92869568855, Int.negSucc 145434504431, Int.ofNat 98147083903, Int.negSucc 135641943826, Int.ofNat 97199972099,
    Int.negSucc 106076978510, Int.ofNat 80786371197, Int.negSucc 47542418429, Int.ofNat 42570423365, Int.ofNat 36398098733, Int.negSucc 11756683463, Int.ofNat 116318110225, Int.negSucc 57537111709,
    Int.ofNat 137851523398, Int.negSucc 61051951449, Int.ofNat 59533163752, Int.negSucc 14719595614, Int.negSucc 78485467540, Int.ofNat 33007295254, Int.negSucc 136688268946, Int.ofNat 21037896697,
    Int.negSucc 16534200223, Int.negSucc 18418990605, Int.ofNat 137657882669, Int.ofNat 11369943890, Int.ofNat 63254527277, Int.ofNat 39668319514, Int.negSucc 136104239827, Int.negSucc 77655671483,
    Int.negSucc 69595045795, Int.negSucc 58169234304, Int.ofNat 119575862446, Int.ofNat 170910659952, Int.ofNat 46167019626, Int.negSucc 66605613414, Int.negSucc 81362165146, Int.negSucc 27615678158,
    Int.ofNat 10829911325, Int.ofNat 12106349341, Int.ofNat 5502260338, Int.ofNat 1745032273, Int.ofNat 268626675, Int.ofNat 43350321, Int.ofNat 1757038, Int.ofNat 88238,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24893410570, Int.ofNat 3345709766, Int.ofNat 47396553774, Int.ofNat 12921225153, Int.ofNat 39680005899, Int.ofNat 31655959916, Int.ofNat 25501278402, Int.ofNat 57117942635,
    Int.ofNat 4685959283, Int.ofNat 82105764536, Int.negSucc 19616225048, Int.ofNat 92631441705, Int.negSucc 39245654441, Int.ofNat 71055921165, Int.negSucc 43252961940, Int.ofNat 9609817632,
    Int.negSucc 26535295383, Int.negSucc 68218572094, Int.ofNat 156349185, Int.negSucc 101382883837, Int.ofNat 14915989759, Int.negSucc 36714682273, Int.ofNat 12078277627, Int.ofNat 82506653070,
    Int.ofNat 15296646591, Int.ofNat 106443186405, Int.ofNat 24476244137, Int.negSucc 30881065372, Int.negSucc 19858235947, Int.negSucc 131789159899, Int.negSucc 83752418823, Int.negSucc 8840689565,
    Int.ofNat 15562208492, Int.ofNat 115568122969, Int.ofNat 125223980949, Int.ofNat 18655760749, Int.negSucc 63846999272, Int.negSucc 70867647437, Int.negSucc 24098249529, Int.ofNat 10558855444,
    Int.ofNat 11741224028, Int.ofNat 5434910634, Int.ofNat 1773480319, Int.ofNat 279080287, Int.ofNat 46342075, Int.ofNat 1919345, Int.ofNat 98743, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27960183385, Int.negSucc 12673570041, Int.ofNat 55156877643, Int.negSucc 16525565416, Int.ofNat 51918426442, Int.negSucc 23503556958, Int.ofNat 43493187097, Int.negSucc 31796800184,
    Int.ofNat 26160258105, Int.negSucc 38171786914, Int.negSucc 2508998452, Int.negSucc 38418316880, Int.negSucc 39111639669, Int.negSucc 29326546027, Int.negSucc 69263292178, Int.negSucc 11710532672,
    Int.negSucc 68447144597, Int.ofNat 8409902440, Int.negSucc 18769558932, Int.ofNat 23642178943, Int.ofNat 59379344103, Int.ofNat 30410483926, Int.ofNat 94787475308, Int.ofNat 24258761081,
    Int.ofNat 25879666302, Int.negSucc 8230204689, Int.negSucc 89456468565, Int.negSucc 58888407019, Int.negSucc 91456232681, Int.negSucc 49123543647, Int.ofNat 41819605919, Int.ofNat 60072916727,
    Int.ofNat 97503286535, Int.ofNat 79813356509, Int.negSucc 6197207316, Int.negSucc 59609004553, Int.negSucc 58031320742, Int.negSucc 19105608680, Int.ofNat 10228189308, Int.ofNat 11005880137,
    Int.ofNat 5145463771, Int.ofNat 1724256057, Int.ofNat 277026529, Int.ofNat 47326830, Int.ofNat 2003593, Int.ofNat 105632, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19817274366, Int.negSucc 30267389637, Int.negSucc 39704175031, Int.negSucc 34292078831, Int.negSucc 39460614822, Int.negSucc 41621864305, Int.negSucc 37599297665, Int.negSucc 50203171890,
    Int.negSucc 32224512718, Int.negSucc 55692553687, Int.negSucc 21551185756, Int.negSucc 51066626165, Int.negSucc 5156097231, Int.negSucc 28692006875, Int.ofNat 14613029929, Int.ofNat 13041147695,
    Int.ofNat 32052573338, Int.ofNat 59763128535, Int.ofNat 39156369058, Int.ofNat 77971422694, Int.ofNat 28083087611, Int.ofNat 36081271659, Int.negSucc 4376168608, Int.negSucc 49656816044,
    Int.negSucc 46145097417, Int.negSucc 95928918394, Int.negSucc 57918546149, Int.negSucc 32920401454, Int.negSucc 816087358, Int.ofNat 71273636236, Int.ofNat 74246284458, Int.ofNat 68817173027,
    Int.ofNat 39510436058, Int.negSucc 24254703606, Int.negSucc 53247815789, Int.negSucc 44353611129, Int.negSucc 13463390280, Int.ofNat 9770873272, Int.ofNat 9967451746, Int.ofNat 4668969976,
    Int.ofNat 1603702444, Int.ofNat 262737779, Int.ofNat 46173893, Int.ofNat 1998791, Int.ofNat 108033, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17295815272, Int.negSucc 15093312935, Int.negSucc 33128145583, Int.negSucc 11995472102, Int.negSucc 28246894865, Int.negSucc 5558673254, Int.negSucc 18631171427, Int.ofNat 4370623036,
    Int.negSucc 2758768906, Int.ofNat 17203754449, Int.ofNat 19645150008, Int.ofNat 30757978248, Int.ofNat 45147022623, Int.ofNat 40641289054, Int.ofNat 64100264845, Int.ofNat 40679026783,
    Int.ofNat 61364350959, Int.ofNat 25305306911, Int.ofNat 25150944581, Int.negSucc 5657817904, Int.negSucc 35583245417, Int.negSucc 40984334022, Int.negSucc 80052447396, Int.negSucc 55943270345,
    Int.negSucc 59576182866, Int.negSucc 25899397528, Int.ofNat 20634055531, Int.ofNat 37251790075, Int.ofNat 75673577973, Int.ofNat 64494010680, Int.ofNat 36569252254, Int.ofNat 8110190908,
    Int.negSucc 33709547735, Int.negSucc 44788084206, Int.negSucc 31246330335, Int.negSucc 7993441356, Int.ofNat 9123189850, Int.ofNat 8714726431, Int.ofNat 4060026650, Int.ofNat 1426799809,
    Int.ofNat 238072444, Int.ofNat 43035870, Int.ofNat 1905567, Int.ofNat 105632, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15888305142, Int.ofNat 37872589187, Int.ofNat 32836945475, Int.ofNat 41222972176, Int.ofNat 35709452755, Int.ofNat 47200643294, Int.ofNat 39374959509, Int.ofNat 53985612905,
    Int.ofNat 41897561463, Int.ofNat 58110857762, Int.ofNat 40353598733, Int.ofNat 54299979436, Int.ofNat 31335145197, Int.ofNat 36774310313, Int.ofNat 12537506792, Int.ofNat 3235052066,
    Int.negSucc 14433777037, Int.negSucc 38865398765, Int.negSucc 41103130196, Int.negSucc 68609175908, Int.negSucc 52129968021, Int.negSucc 60060089760, Int.negSucc 32970148911, Int.negSucc 7517760035,
    Int.ofNat 13314481708, Int.ofNat 51814252862, Int.ofNat 52778643706, Int.ofNat 59804799285, Int.ofNat 41515602946, Int.ofNat 8167842295, Int.negSucc 12440825560, Int.negSucc 35074324675,
    Int.negSucc 34944901618, Int.negSucc 19822713300, Int.negSucc 3345860920, Int.ofNat 8256030563, Int.ofNat 7347688008, Int.ofNat 3382656506, Int.ofNat 1214132923, Int.ofNat 206080637,
    Int.ofNat 38315726, Int.ofNat 1736029, Int.ofNat 98743, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 22764289811, Int.ofNat 33519620562, Int.ofNat 44441344353, Int.ofNat 31668354144, Int.ofNat 40729078035, Int.ofNat 27349194925, Int.ofNat 33144050458, Int.ofNat 19516553555,
    Int.ofNat 20056990255, Int.ofNat 7185469685, Int.ofNat 442156646, Int.negSucc 9636036634, Int.negSucc 24384480771, Int.negSucc 28624316092, Int.negSucc 48694654736, Int.negSucc 44030727496,
    Int.negSucc 61689238303, Int.negSucc 47226885711, Int.negSucc 51314107251, Int.negSucc 30778628013, Int.negSucc 14337044293, Int.ofNat 3659752550, Int.ofNat 32581518916, Int.ofNat 38573942066,
    Int.ofNat 55960525336, Int.ofNat 46507051363, Int.ofNat 33988776078, Int.ofNat 16235943165, Int.negSucc 11396469770, Int.negSucc 22386513503, Int.negSucc 30506834539, Int.negSucc 24860945272,
    Int.negSucc 10764992376, Int.ofNat 101099320, Int.ofNat 7191086374, Int.ofNat 5966024292, Int.ofNat 2699489219, Int.ofNat 987997574, Int.ofNat 170389165, Int.ofNat 32582361,
    Int.ofNat 1511201, Int.ofNat 88238, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5766187542, Int.negSucc 15239453809, Int.negSucc 13029762988, Int.negSucc 19029425634, Int.negSucc 17433002713, Int.negSucc 26317833008, Int.negSucc 24348733214, Int.negSucc 36192640479,
    Int.negSucc 32725928472, Int.negSucc 46554094406, Int.negSucc 40398829169, Int.negSucc 53610923514, Int.negSucc 43850557499, Int.negSucc 52105460762, Int.negSucc 38790433495, Int.negSucc 37216103715,
    Int.negSucc 22207218451, Int.negSucc 8592548720, Int.ofNat 4125859338, Int.ofNat 25176978673, Int.ofNat 30660761374, Int.ofNat 46741598731, Int.ofNat 42020541758, Int.ofNat 40341737253,
    Int.ofNat 27694229711, Int.ofNat 8957233497, Int.negSucc 3488352465, Int.negSucc 20734054601, Int.negSucc 23835792105, Int.negSucc 22827619208, Int.negSucc 15710966679, Int.negSucc 4291486325,
    Int.ofNat 2257865157, Int.ofNat 5997307141, Int.ofNat 4658002996, Int.ofNat 2062707491, Int.ofNat 768652087, Int.ofNat 134535726, Int.ofNat 26458951, Int.ofNat 1256770,
    Int.ofNat 75370, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23903004791, Int.negSucc 39337789422, Int.negSucc 47946003636, Int.negSucc 39625415766, Int.negSucc 47983679502, Int.negSucc 39588893012, Int.negSucc 46778009809, Int.negSucc 38012563400,
    Int.negSucc 42523724587, Int.negSucc 33209824200, Int.negSucc 33150640687, Int.negSucc 23492258694, Int.negSucc 17296777823, Int.negSucc 8173158564, Int.ofNat 4088036721, Int.ofNat 10981449918,
    Int.ofNat 26144097711, Int.ofNat 28634678888, Int.ofNat 40209374410, Int.ofNat 36733483765, Int.ofNat 37713970778, Int.ofNat 28913373106, Int.ofNat 17635093399, Int.ofNat 7344779533,
    Int.negSucc 8267933114, Int.negSucc 14307982231, Int.negSucc 21563708144, Int.negSucc 19909593202, Int.negSucc 14614135209, Int.negSucc 8354702784, Int.negSucc 219748386, Int.ofNat 3269383263,
    Int.ofNat 4771483634, Int.ofNat 3491460493, Int.ofNat 1508442785, Int.ofNat 571558460, Int.ofNat 101418363, Int.ofNat 20514045, Int.ofNat 998328, Int.ofNat 61526,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9984597991, Int.negSucc 21396360008, Int.negSucc 18936210574, Int.negSucc 18827981045, Int.negSucc 15715468559, Int.negSucc 13472927010, Int.negSucc 10026331009, Int.negSucc 5111641533,
    Int.negSucc 1696474790, Int.ofNat 6033204530, Int.ofNat 8880772528, Int.ofNat 18687484566, Int.ofNat 20189766112, Int.ofNat 30021188942, Int.ofNat 29253601540, Int.ofNat 35828614370,
    Int.ofNat 32099777854, Int.ofNat 32093936419, Int.ofNat 25601064548, Int.ofNat 18002220185, Int.ofNat 10423552262, Int.negSucc 1309797442, Int.negSucc 6996288324, Int.negSucc 15764636319,
    Int.negSucc 16858438099, Int.negSucc 17221671749, Int.negSucc 13738329329, Int.negSucc 7634773161, Int.negSucc 3160687016, Int.ofNat 1902823468, Int.ofNat 3420706062, Int.ofNat 3612274211,
    Int.ofNat 2508514931, Int.ofNat 1055174239, Int.ofNat 406064616, Int.ofNat 72970776, Int.ofNat 15181004, Int.ofNat 757299, Int.ofNat 47990, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8374560342, Int.ofNat 13674649347, Int.ofNat 17691451549, Int.ofNat 15383962093, Int.ofNat 20361892537, Int.ofNat 18548794499, Int.ofNat 24237420618, Int.ofNat 22565366117,
    Int.ofNat 28305098748, Int.ofNat 26347095942, Int.ofNat 30988084778, Int.ofNat 28291782925, Int.ofNat 30328609725, Int.ofNat 26559834423, Int.ofNat 24655568683, Int.ofNat 19853275617,
    Int.ofNat 13762411781, Int.ofNat 8610868236, Int.ofNat 71513356, Int.negSucc 4065727052, Int.negSucc 11419337054, Int.negSucc 13020787963, Int.negSucc 15553199553, Int.negSucc 14030589825,
    Int.negSucc 11079897337, Int.negSucc 7698969803, Int.negSucc 2696816318, Int.negSucc 24931159, Int.ofNat 2644497387, Int.ofNat 3037523314, Int.ofNat 2597634037, Int.ofNat 1724862411,
    Int.ofNat 705602166, Int.ofNat 275520123, Int.ofNat 50093525, Int.ofNat 10719615, Int.ofNat 548414, Int.ofNat 35758, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12461059600, Int.ofNat 27184007368, Int.ofNat 24932596076, Int.ofNat 27019465479, Int.ofNat 24811164226, Int.ofNat 26361358627, Int.ofNat 24115333497, Int.ofNat 24607536359,
    Int.ofNat 22183949859, Int.ofNat 21038576119, Int.ofNat 18320288254, Int.ofNat 15130488525, Int.ofNat 12138707578, Int.ofNat 7020549508, Int.ofNat 4037759200, Int.negSucc 2045111338,
    Int.negSucc 4429879259, Int.negSucc 9679504799, Int.negSucc 10730261177, Int.negSucc 13192815632, Int.negSucc 12454095388, Int.negSucc 11284528837, Int.negSucc 9092606399, Int.negSucc 5520678757,
    Int.negSucc 3099636805, Int.ofNat 181665122, Int.ofNat 1474354905, Int.ofNat 2553592278, Int.ofNat 2408891763, Int.ofNat 1772180005, Int.ofNat 1133373948, Int.ofNat 450754878,
    Int.ofNat 178454531, Int.ofNat 32797225, Int.ofNat 7219757, Int.ofNat 379007, Int.ofNat 25442, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6755467332, Int.ofNat 13718907296, Int.ofNat 12967488915, Int.ofNat 12748239070, Int.ofNat 11302430435, Int.ofNat 10729923406, Int.ofNat 8452214453, Int.ofNat 7582883683,
    Int.ofNat 4442720103, Int.ofNat 3363342231, Int.negSucc 437200336, Int.negSucc 1554728690, Int.negSucc 5475838451, Int.negSucc 6345395800, Int.negSucc 9527173607, Int.negSucc 9793230598,
    Int.negSucc 11309182559, Int.negSucc 10701363674, Int.negSucc 10054113400, Int.negSucc 8613871146, Int.negSucc 6224720381, Int.negSucc 4441608093, Int.negSucc 1650153782, Int.negSucc 285035602,
    Int.ofNat 1446267644, Int.ofNat 1879000697, Int.ofNat 2069731651, Int.ofNat 1744925229, Int.ofNat 1145951300, Int.ofNat 710649780, Int.ofNat 274877387, Int.ofNat 110276132,
    Int.ofNat 20469756, Int.ofNat 4635973, Int.ofNat 249864, Int.ofNat 17281, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1063439970, Int.negSucc 364756578, Int.ofNat 1741329297, Int.negSucc 1115428439, Int.ofNat 610713545, Int.negSucc 2532573629, Int.negSucc 1167059606, Int.negSucc 4416154291,
    Int.negSucc 3371890412, Int.negSucc 6409363631, Int.negSucc 5610814811, Int.negSucc 7994174982, Int.negSucc 7321233738, Int.negSucc 8582962159, Int.negSucc 7892885078, Int.negSucc 7742287546,
    Int.negSucc 6935143424, Int.negSucc 5494463099, Int.negSucc 4599514299, Int.negSucc 2502655764, Int.negSucc 1712324348, Int.ofNat 120583518, Int.ofNat 551894441, Int.ofNat 1443243257,
    Int.ofNat 1414814770, Int.ofNat 1374593584, Int.ofNat 1071540003, Int.ofNat 672542166, Int.ofNat 408238808, Int.ofNat 157092421, Int.ofNat 64113042, Int.ofNat 12123363,
    Int.ofNat 2832650, Int.ofNat 157066, Int.ofNat 11201, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r1_e0_M : List (List Int) := c2_LHB_6_r1_e0_p0 ++ c2_LHB_6_r1_e0_p1 ++ c2_LHB_6_r1_e0_p2 ++ c2_LHB_6_r1_e0_p3 ++ c2_LHB_6_r1_e0_p4 ++ c2_LHB_6_r1_e0_p5 ++ c2_LHB_6_r1_e0_p6
private def c2_LHB_6_r1_e0 : List (List Int) × Nat := (c2_LHB_6_r1_e0_M, 139745958536843717)
private def c2_LHB_6_r1 : List (List (List Int) × Nat) := [c2_LHB_6_r1_e0]

private def c2_LHB_6_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 70596205299739798, Int.ofNat 115621060869042828, Int.negSucc 60162114138008662, Int.ofNat 17198072573048379, Int.negSucc 10078188652969971, Int.ofNat 26881981212766439, Int.negSucc 40004307192252049, Int.ofNat 34579161917141345,
    Int.negSucc 16629157828415065, Int.ofNat 209338625076666, Int.ofNat 7030991705763230, Int.negSucc 6649687117033815, Int.ofNat 3665055655675908, Int.negSucc 1342313453057516, Int.ofNat 311137708606834, Int.negSucc 34592045975290,
    Int.ofNat 2578573443358, Int.negSucc 5793407062040, Int.ofNat 3600578899008, Int.ofNat 109584362347, Int.negSucc 1096463463526, Int.ofNat 287681492279, Int.ofNat 297997442916, Int.negSucc 199374896329,
    Int.negSucc 70530436367, Int.ofNat 121517956836, Int.negSucc 20886052129, Int.negSucc 61158465431, Int.ofNat 46227818321, Int.ofNat 417003141, Int.negSucc 19550982408, Int.ofNat 19330768372,
    Int.negSucc 6169134347, Int.ofNat 767907986, Int.ofNat 10981562848, Int.negSucc 13407104841, Int.ofNat 2962730485, Int.ofNat 10211254448, Int.negSucc 15988336606, Int.negSucc 2541105255,
    Int.ofNat 16318393854, Int.negSucc 6519606914, Int.negSucc 12424630925, Int.ofNat 12437154763, Int.ofNat 10313142365, Int.negSucc 13867861104, Int.negSucc 11081620040, Int.ofNat 11539676840,
    Int.ofNat 14640983071, Int.negSucc 3066582939, Int.negSucc 14113881696, Int.negSucc 7944647778, Int.ofNat 3182482196, Int.ofNat 7490346536, Int.ofNat 4875797006, Int.ofNat 793902656,
    Int.negSucc 1347829425, Int.negSucc 1518713921, Int.negSucc 921735862, Int.negSucc 380140361, Int.negSucc 100490643, Int.negSucc 6104630, Int.ofNat 11013590, Int.ofNat 7672306,
    Int.ofNat 3378019, Int.ofNat 1153323, Int.ofNat 331906, Int.ofNat 81805, Int.ofNat 17777, Int.ofNat 3397, Int.ofNat 581, Int.ofNat 87,
    Int.ofNat 11, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 63604781889653559, Int.negSucc 97321966778709722, Int.ofNat 37397106834572553, Int.negSucc 4094282246336856, Int.ofNat 21632048508582649, Int.negSucc 62338867238157687, Int.ofNat 82114117161425775, Int.negSucc 64305150826064080,
    Int.ofNat 26816149386974844, Int.ofNat 3594722543677101, Int.negSucc 15149225587404485, Int.ofNat 12863645067980899, Int.negSucc 6667846180252442, Int.ofNat 2292982607694255, Int.negSucc 478835174327980, Int.ofNat 37030694783380,
    Int.negSucc 2107010580244, Int.ofNat 11576860447832, Int.negSucc 6622945765881, Int.negSucc 677711282649, Int.ofNat 2260163292181, Int.negSucc 491850012969, Int.negSucc 678241859191, Int.ofNat 443767362183,
    Int.ofNat 69127010061, Int.negSucc 196049822366, Int.ofNat 29592103698, Int.ofNat 61119755147, Int.negSucc 8450175950, Int.negSucc 55060195461, Int.ofNat 32366956577, Int.ofNat 38676452495,
    Int.negSucc 51754130762, Int.ofNat 20426944519, Int.ofNat 37974571619, Int.negSucc 45280496175, Int.ofNat 2928111706, Int.ofNat 31259484486, Int.negSucc 33372726349, Int.negSucc 9389690562,
    Int.ofNat 34132628118, Int.negSucc 11995056073, Int.negSucc 25408484329, Int.ofNat 24879873375, Int.ofNat 20582961671, Int.negSucc 27938922840, Int.negSucc 21998365077, Int.ofNat 23418233817,
    Int.ofNat 29127966094, Int.negSucc 6473244058, Int.negSucc 28225533553, Int.negSucc 15739118485, Int.ofNat 6506637894, Int.ofNat 15007749464, Int.ofNat 9684670697, Int.ofNat 1530294006,
    Int.negSucc 2714284921, Int.negSucc 3033974886, Int.negSucc 1834555722, Int.negSucc 752158274, Int.negSucc 198752128, Int.negSucc 10813763, Int.ofNat 21914908, Int.ofNat 15368813,
    Int.ofNat 6676820, Int.ofNat 2291600, Int.ofNat 653580, Int.ofNat 161780, Int.ofNat 34879, Int.ofNat 6690, Int.ofNat 1135, Int.ofNat 172,
    Int.ofNat 22, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 61469145120199613, Int.negSucc 110443385074325344, Int.ofNat 71326444552349990, Int.negSucc 9503177394588971, Int.negSucc 54120624121709388, Int.ofNat 89927237302382961, Int.negSucc 83229769148597865, Int.ofNat 46680290366200429,
    Int.negSucc 7690891491378664, Int.negSucc 14164772640637250, Int.ofNat 17287573064809316, Int.negSucc 11145316878205928, Int.ofNat 4683771957307992, Int.negSucc 1216483990269873, Int.ofNat 113179228643227, Int.ofNat 35520881237581,
    Int.negSucc 1624412269381, Int.negSucc 12238336552465, Int.ofNat 5183650780810, Int.ofNat 1648658347915, Int.negSucc 2192150513078, Int.ofNat 162709074291, Int.ofNat 725328864357, Int.negSucc 301715292786,
    Int.negSucc 221120042544, Int.ofNat 235901570424, Int.negSucc 7937796581, Int.negSucc 130106275314, Int.ofNat 79758820988, Int.ofNat 8185449957, Int.negSucc 34113772635, Int.ofNat 32371024784,
    Int.negSucc 12318684167, Int.ofNat 5934482954, Int.ofNat 18931806411, Int.negSucc 28358645542, Int.ofNat 8865551048, Int.ofNat 19484683439, Int.negSucc 33444926652, Int.negSucc 3277152869,
    Int.ofNat 32705444515, Int.negSucc 14541559569, Int.negSucc 23996015766, Int.ofNat 25955875700, Int.ofNat 19421112897, Int.negSucc 28677347289, Int.negSucc 21034995788, Int.ofNat 24160363386,
    Int.ofNat 28645082055, Int.negSucc 7300457097, Int.negSucc 28403275776, Int.negSucc 15205538398, Int.ofNat 6953882610, Int.ofNat 15036720166, Int.ofNat 9500445435, Int.ofNat 1363247888,
    Int.negSucc 2776075003, Int.negSucc 3021510804, Int.negSucc 1804049551, Int.negSucc 732668574, Int.negSucc 188737661, Int.negSucc 8630152, Int.ofNat 22427362, Int.ofNat 15103263,
    Int.ofNat 6551094, Int.ofNat 2215043, Int.ofNat 631744, Int.ofNat 154518, Int.ofNat 33300, Int.ofNat 6315, Int.ofNat 1070, Int.ofNat 160,
    Int.ofNat 21, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 62686080307217720, Int.ofNat 89528002969553565, Int.negSucc 2843254474190200, Int.negSucc 85642028379710504, Int.ofNat 130169106347081044, Int.negSucc 115967629131140855, Int.ofNat 63711798457428276, Int.negSucc 9453312647745018,
    Int.negSucc 21568173406040751, Int.ofNat 26504327286530344, Int.negSucc 17468978511957944, Int.ofNat 7272187410073381, Int.negSucc 1539298604224605, Int.negSucc 229912476304311, Int.ofNat 298547772422631, Int.negSucc 90635006587302,
    Int.negSucc 4280304759778, Int.ofNat 13429805767430, Int.negSucc 2290939598610, Int.negSucc 3271801110169, Int.ofNat 2036494487162, Int.ofNat 337586665503, Int.negSucc 870906433225, Int.ofNat 223283004888,
    Int.ofNat 216388287773, Int.negSucc 163333609603, Int.negSucc 46473878484, Int.ofNat 78653168218, Int.ofNat 19063610271, Int.negSucc 74191562612, Int.ofNat 29797321879, Int.ofNat 47076166567,
    Int.negSucc 54252141083, Int.ofNat 18869231227, Int.ofNat 37980026626, Int.negSucc 44598882203, Int.ofNat 3974965711, Int.ofNat 28766730671, Int.negSucc 33701459987, Int.negSucc 6106258113,
    Int.ofNat 33219140808, Int.negSucc 14641597671, Int.negSucc 23369056465, Int.ofNat 26827409203, Int.ofNat 18063141029, Int.negSucc 29694371670, Int.negSucc 19680671716, Int.ofNat 25508292911,
    Int.ofNat 27798548902, Int.negSucc 8798709440, Int.negSucc 28524326048, Int.negSucc 14343042797, Int.ofNat 7662465363, Int.ofNat 15095867436, Int.ofNat 9176181925, Int.ofNat 1085223044,
    Int.negSucc 2868766553, Int.negSucc 2998732691, Int.negSucc 1755589505, Int.negSucc 697635919, Int.negSucc 174793833, Int.negSucc 4007706, Int.ofNat 22663118, Int.ofNat 14854150,
    Int.ofNat 6277629, Int.ofNat 2110003, Int.ofNat 591990, Int.ofNat 144075, Int.ofNat 30596, Int.ofNat 5769, Int.ofNat 963, Int.ofNat 143,
    Int.ofNat 18, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 58643373785234104, Int.ofNat 141210424050343085, Int.negSucc 188303152997547208, Int.ofNat 207578693609126543, Int.negSucc 168125679037395151, Int.ofNat 84568323878266219, Int.negSucc 1025730611700228, Int.negSucc 46111692068783905,
    Int.ofNat 51066618392919902, Int.negSucc 32477128035432804, Int.ofNat 12216415615023122, Int.negSucc 907048445440953, Int.negSucc 2118072840184404, Int.ofNat 1520318230492091, Int.negSucc 534981235937707, Int.ofNat 74778852632114,
    Int.ofNat 23580133886957, Int.negSucc 13222721654718, Int.negSucc 2088323864794, Int.ofNat 4765586862234, Int.negSucc 1320901616606, Int.negSucc 1081590666282, Int.ofNat 876100756139, Int.ofNat 66713846121,
    Int.negSucc 410416720037, Int.ofNat 169654700897, Int.ofNat 91279695815, Int.negSucc 134682407918, Int.ofNat 35349063409, Int.ofNat 24870687895, Int.negSucc 14568921551, Int.ofNat 13829286088,
    Int.negSucc 14172682695, Int.ofNat 19618837501, Int.ofNat 10450893103, Int.negSucc 33214159486, Int.ofNat 17299413167, Int.ofNat 16760783728, Int.negSucc 37386029631, Int.ofNat 1999229409,
    Int.ofNat 32483787702, Int.negSucc 18798780151, Int.negSucc 21121789754, Int.ofNat 28872198446, Int.ofNat 15560925665, Int.negSucc 31175928674, Int.negSucc 17403811562, Int.ofNat 27168111959,
    Int.ofNat 26460148625, Int.negSucc 10737029625, Int.negSucc 28706131577, Int.negSucc 13070156751, Int.ofNat 8644168592, Int.ofNat 15110893309, Int.ofNat 8717896247, Int.ofNat 709113135,
    Int.negSucc 2991603757, Int.negSucc 2961582232, Int.negSucc 1684856642, Int.negSucc 652640173, Int.negSucc 154386768, Int.ofNat 973508, Int.ofNat 23278844, Int.ofNat 14325574,
    Int.ofNat 5952397, Int.ofNat 1955687, Int.ofNat 542968, Int.ofNat 129774, Int.ofNat 27268, Int.ofNat 5051, Int.ofNat 833, Int.ofNat 121,
    Int.ofNat 15, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 137915743795165119, Int.negSucc 272150021010019381, Int.ofNat 247536985623401572, Int.negSucc 180419868902325094, Int.ofNat 75248398723476225, Int.ofNat 29908309562809700, Int.negSucc 91887481207545851, Int.ofNat 96181784258119688,
    Int.negSucc 62814670785926039, Int.ofNat 24144168892290533, Int.negSucc 459209242467217, Int.negSucc 6585452155470772, Int.ofNat 5023598993843612, Int.negSucc 2075087714410279, Int.ofNat 450340954870288, Int.ofNat 15917068335397,
    Int.negSucc 43977241336411, Int.ofNat 7098687432245, Int.ofNat 8122053315304, Int.negSucc 5731257023831, Int.ofNat 64389986128, Int.ofNat 1828086883361, Int.negSucc 771091268608, Int.negSucc 330276479188,
    Int.ofNat 394912925469, Int.negSucc 17776430207, Int.negSucc 185603370437, Int.ofNat 77726405099, Int.ofNat 81047511329, Int.negSucc 98743093707, Int.ofNat 16496752439, Int.ofNat 60259268759,
    Int.negSucc 53256458606, Int.ofNat 14505549844, Int.ofNat 34957963116, Int.negSucc 40708154588, Int.ofNat 6557935310, Int.ofNat 22064142128, Int.negSucc 33538087248, Int.ofNat 1006854179,
    Int.ofNat 30414279448, Int.negSucc 19682042498, Int.negSucc 18593451363, Int.ofNat 30103597436, Int.ofNat 12530505595, Int.negSucc 32536041655, Int.negSucc 14569996544, Int.ofNat 29187315449,
    Int.ofNat 24605571652, Int.negSucc 13290242032, Int.negSucc 28676556295, Int.negSucc 11397540450, Int.ofNat 9814161512, Int.ofNat 15085771112, Int.ofNat 8106320193, Int.ofNat 236859670,
    Int.negSucc 3126834020, Int.negSucc 2904975479, Int.negSucc 1596387520, Int.negSucc 594377189, Int.negSucc 131555978, Int.ofNat 7425385, Int.ofNat 23496863, Int.ofNat 13736551,
    Int.ofNat 5511675, Int.ofNat 1778306, Int.ofNat 482866, Int.ofNat 113576, Int.ofNat 23389, Int.ofNat 4257, Int.ofNat 687, Int.ofNat 98,
    Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 69309845600851673, Int.ofNat 120072219947107031, Int.negSucc 63940532433880935, Int.negSucc 22043165707957501, Int.ofNat 110029518985766616, Int.negSucc 161610701677493876, Int.ofNat 155507015775058823, Int.negSucc 104501944754137287,
    Int.ofNat 43397865760939987, Int.negSucc 1496729538186038, Int.negSucc 13760102406126832, Int.ofNat 12031807852125237, Int.negSucc 5818946548739113, Int.ofNat 1620087820821149, Int.negSucc 100387949607212, Int.negSucc 117788226808332,
    Int.ofNat 43469882446127, Int.ofNat 6966655189586, Int.negSucc 13779913511243, Int.ofNat 4801689447976, Int.ofNat 2041929427307, Int.negSucc 2496942332244, Int.ofNat 344228017063, Int.ofNat 756641710021,
    Int.negSucc 497948738641, Int.negSucc 55022819613, Int.ofNat 217332483360, Int.negSucc 80714408007, Int.negSucc 47354755699, Int.ofNat 30902960087, Int.ofNat 29427980201, Int.negSucc 12816091900,
    Int.negSucc 23204417023, Int.ofNat 42260011543, Int.negSucc 932373314, Int.negSucc 41386447290, Int.ofNat 29343071622, Int.ofNat 12527359736, Int.negSucc 42039623176, Int.ofNat 10099544096,
    Int.ofNat 30625463843, Int.negSucc 24852557694, Int.negSucc 15380090678, Int.ofNat 32498147143, Int.ofNat 8457601648, Int.negSucc 34145308122, Int.negSucc 10658567941, Int.ofNat 31290053032,
    Int.ofNat 21974359841, Int.negSucc 16147366590, Int.negSucc 28466764767, Int.negSucc 9290262875, Int.ofNat 11174068975, Int.ofNat 14931822370, Int.ofNat 7337780031, Int.negSucc 306658496,
    Int.negSucc 3266805880, Int.negSucc 2825463649, Int.negSucc 1485603180, Int.negSucc 529112482, Int.negSucc 104763680, Int.ofNat 13529169, Int.ofNat 23701925, Int.ofNat 12905229,
    Int.ofNat 5017428, Int.ofNat 1573521, Int.ofNat 417756, Int.ofNat 96035, Int.ofNat 19326, Int.ofNat 3439, Int.ofNat 540, Int.ofNat 75,
    Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 73019713893321651, Int.ofNat 158564286600258878, Int.negSucc 190769180517601997, Int.ofNat 225413994527369444, Int.negSucc 236821808781239402, Int.ofNat 206047126678761223, Int.negSucc 137611028053515558, Int.ofNat 59075921455994127,
    Int.negSucc 1035162522903358, Int.negSucc 23578888604470948, Int.ofNat 22695436532796108, Int.negSucc 12477097185131748, Int.ofNat 4154424164491101, Int.negSucc 502789763352412, Int.negSucc 255760417347610, Int.ofNat 143799617078950,
    Int.negSucc 11491324247279, Int.negSucc 24405477241160, Int.ofNat 16120613071998, Int.negSucc 1634609754142, Int.negSucc 4341093399424, Int.ofNat 2518398792625, Int.ofNat 403583054360, Int.negSucc 1073735669767,
    Int.ofNat 297792797760, Int.ofNat 314297225120, Int.negSucc 303880380194, Int.negSucc 5360378008, Int.ofNat 166445744060, Int.negSucc 95145155011, Int.negSucc 16500946448, Int.ofNat 66019497562,
    Int.negSucc 37896041514, Int.ofNat 7281405888, Int.ofNat 22624169841, Int.negSucc 29726495259, Int.ofNat 11972216745, Int.ofNat 8458026826, Int.negSucc 31548279527, Int.ofNat 12508208105,
    Int.ofNat 24087095827, Int.negSucc 26264113855, Int.negSucc 10035210115, Int.ofNat 33253455113, Int.ofNat 3336949084, Int.negSucc 34949222110, Int.negSucc 5990436763, Int.ofNat 33259688572,
    Int.ofNat 18633606951, Int.negSucc 19435341477, Int.negSucc 27804512457, Int.negSucc 6717655749, Int.ofNat 12582104264, Int.ofNat 14629268694, Int.ofNat 6411158413, Int.negSucc 913999939,
    Int.negSucc 3390899338, Int.negSucc 2714950116, Int.negSucc 1359143546, Int.negSucc 454765853, Int.negSucc 77750701, Int.ofNat 19779079, Int.ofNat 23410508, Int.ofNat 11938924,
    Int.ofNat 4459847, Int.ofNat 1355658, Int.ofNat 350482, Int.ofNat 78256, Int.ofNat 15368, Int.ofNat 2648, Int.ofNat 405, Int.ofNat 54,
    Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 148307250278558306, Int.negSucc 295084315671728731, Int.ofNat 286476001277903558, Int.negSucc 260733952141272535, Int.ofNat 208906570831345336, Int.negSucc 133534772839795043, Int.ofNat 52859586426802893, Int.ofNat 8612657215745904,
    Int.negSucc 36658193052578239, Int.ofNat 35565767026382291, Int.negSucc 21269046350763160, Int.ofNat 8048696549104262, Int.negSucc 1305116784577082, Int.negSucc 466724257855963, Int.ofNat 354523051560935, Int.negSucc 67441315213929,
    Int.negSucc 34132681178710, Int.ofNat 34626497437543, Int.negSucc 12259467090821, Int.negSucc 3746770299533, Int.ofNat 6283958286512, Int.negSucc 1783973071077, Int.negSucc 1397226100806, Int.ofNat 1280222386195,
    Int.negSucc 107247756310, Int.negSucc 436575647485, Int.ofNat 232312617463, Int.ofNat 92712108387, Int.negSucc 138474108986, Int.negSucc 9924628421, Int.ofNat 98116411109, Int.negSucc 32586731885,
    Int.negSucc 44643715872, Int.ofNat 67530273964, Int.negSucc 9607271315, Int.negSucc 50477775193, Int.ofNat 39902268294, Int.ofNat 7077327897, Int.negSucc 43496210582, Int.ofNat 19326611655,
    Int.ofNat 24829170349, Int.negSucc 30538930732, Int.negSucc 5774187262, Int.ofNat 34607957727, Int.negSucc 2322448526, Int.negSucc 35514348439, Int.negSucc 263169216, Int.ofNat 34880594561,
    Int.ofNat 14222421656, Int.negSucc 22731054459, Int.negSucc 26618268517, Int.negSucc 3748635763, Int.ofNat 14019315103, Int.ofNat 14094947212, Int.ofNat 5319264896, Int.negSucc 1545606006,
    Int.negSucc 3484912476, Int.negSucc 2574084453, Int.negSucc 1213136294, Int.negSucc 377955339, Int.negSucc 50076162, Int.ofNat 24972487, Int.ofNat 22726328, Int.ofNat 10813527,
    Int.ofNat 3861057, Int.ofNat 1136579, Int.ofNat 283373, Int.ofNat 61608, Int.ofNat 11643, Int.ofNat 1953, Int.ofNat 285, Int.ofNat 37,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 111637650596461740, Int.ofNat 214095812320424978, Int.negSucc 186059954561001914, Int.ofNat 139291233093735002, Int.negSucc 78551008971406094, Int.ofNat 16139562786154604, Int.ofNat 31286341155284696, Int.negSucc 52067940818282920,
    Int.ofNat 47352037282231996, Int.negSucc 29431839096757889, Int.ofNat 12100091899485729, Int.negSucc 2273141165215804, Int.negSucc 758817494001431, Int.ofNat 697533933340845, Int.negSucc 176879792346724, Int.negSucc 42033096919108,
    Int.ofNat 60447473623969, Int.negSucc 30739992976961, Int.ofNat 3003821945376, Int.ofNat 9235986286391, Int.negSucc 6453960941793, Int.negSucc 130884790597, Int.ofNat 2418898642280, Int.negSucc 1120139669382,
    Int.negSucc 389699223479, Int.ofNat 673690224842, Int.negSucc 209412661063, Int.negSucc 197865553386, Int.ofNat 205335122586, Int.negSucc 18743961751, Int.negSucc 59755077881, Int.ofNat 40202662927,
    Int.ofNat 687773040, Int.ofNat 2570212229, Int.negSucc 6469163020, Int.negSucc 9730191988, Int.ofNat 22165882860, Int.negSucc 13435435591, Int.negSucc 26551043662, Int.ofNat 27607824662,
    Int.ofNat 12847793989, Int.negSucc 32289059212, Int.ofNat 2821443847, Int.ofNat 33731984153, Int.negSucc 9526564806, Int.negSucc 34411977379, Int.ofNat 6283902579, Int.ofNat 35586478536,
    Int.ofNat 8996482188, Int.negSucc 26039305201, Int.negSucc 24710051055, Int.negSucc 336577902, Int.ofNat 15288277240, Int.ofNat 13290179193, Int.ofNat 4095884829, Int.negSucc 2185051390,
    Int.negSucc 3531042868, Int.negSucc 2393758779, Int.negSucc 1057019612, Int.negSucc 298195907, Int.negSucc 24544551, Int.ofNat 29027395, Int.ofNat 21572047, Int.ofNat 9530763,
    Int.ofNat 3263216, Int.ofNat 917902, Int.ofNat 222150, Int.ofNat 46173, Int.ofNat 8484, Int.ofNat 1352, Int.ofNat 191, Int.ofNat 23,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28526752473369934, Int.negSucc 49431870027170558, Int.ofNat 27970151544450278, Int.ofNat 2756623549045456, Int.negSucc 34644840969853353, Int.ofNat 57581713139833738, Int.negSucc 63878287057928798, Int.ofNat 53189734477709391,
    Int.negSucc 33166294621500466, Int.ofNat 14219225639251774, Int.negSucc 2776953120005317, Int.negSucc 1140858286408868, Int.ofNat 1116358651985861, Int.negSucc 325751349202051, Int.negSucc 52978266590328, Int.ofNat 95236900819424,
    Int.negSucc 54358621051098, Int.ofNat 16177247398597, Int.ofNat 8143263951021, Int.negSucc 12763358510088, Int.ofNat 4400369320346, Int.ofNat 2530086946884, Int.negSucc 2887231715404, Int.ofNat 498098983804,
    Int.ofNat 826940627699, Int.negSucc 628777117584, Int.negSucc 54868312866, Int.ofNat 342697681964, Int.negSucc 139050674702, Int.negSucc 120628179061, Int.ofNat 155731593295, Int.negSucc 19508361110,
    Int.negSucc 73087076239, Int.ofNat 77504672209, Int.negSucc 8427479225, Int.negSucc 52390728862, Int.ofNat 39870637889, Int.ofNat 25962820, Int.negSucc 35436141477, Int.ofNat 26592791073,
    Int.ofNat 12367781299, Int.negSucc 32184400124, Int.ofNat 7946269557, Int.ofNat 31819709725, Int.negSucc 16102020056, Int.negSucc 32217823636, Int.ofNat 13391821009, Int.ofNat 35288377623,
    Int.ofNat 2619142658, Int.negSucc 28840359380, Int.negSucc 21914645842, Int.ofNat 3290803415, Int.ofNat 16335693123, Int.ofNat 12173201325, Int.ofNat 2741275917, Int.negSucc 2781800348,
    Int.negSucc 3510597928, Int.negSucc 2182246565, Int.negSucc 888906219, Int.negSucc 221539328, Int.negSucc 1736848, Int.ofNat 31638653, Int.ofNat 19821579, Int.ofNat 8219383,
    Int.ofNat 2653512, Int.ofNat 721191, Int.ofNat 165612, Int.ofNat 33411, Int.ofNat 5795, Int.ofNat 895, Int.ofNat 118, Int.ofNat 13,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25573710410658840, Int.negSucc 53750747693946175, Int.ofNat 60264292934879539, Int.negSucc 67097126910107451, Int.ofNat 69466058589299576, Int.negSucc 63550744384534889, Int.ofNat 49028915620205052, Int.negSucc 30022520106490686,
    Int.ofNat 12911790919800032, Int.negSucc 2277831770241094, Int.negSucc 1561135304265153, Int.ofNat 1457791337934207, Int.negSucc 452661505753692, Int.negSucc 74762397705406, Int.ofNat 138788276387155, Int.negSucc 79149031039323,
    Int.ofNat 31966453740612, Int.ofNat 1119346567548, Int.negSucc 17317733034728, Int.ofNat 12103411126693, Int.ofNat 94274594911, Int.negSucc 4882122652400, Int.ofNat 2533181228509, Int.ofNat 461423422054,
    Int.negSucc 1242429189217, Int.ofNat 535587461065, Int.ofNat 220605829619, Int.negSucc 359259412554, Int.ofNat 75068411938, Int.ofNat 130645221448, Int.negSucc 64573893569, Int.negSucc 38471274219,
    Int.ofNat 53071250937, Int.ofNat 12413998187, Int.negSucc 52568150565, Int.ofNat 13907323261, Int.ofNat 37390337145, Int.negSucc 39305962006, Int.negSucc 18280028744, Int.ofNat 41906615801,
    Int.negSucc 2833921315, Int.negSucc 33786210071, Int.ofNat 18439405010, Int.ofNat 28071040179, Int.negSucc 24146187804, Int.negSucc 27688146829, Int.ofNat 20945344118, Int.ofNat 33119146006,
    Int.negSucc 4367371666, Int.negSucc 30940692921, Int.negSucc 18232381547, Int.ofNat 7148303604, Int.ofNat 16947292178, Int.ofNat 10701024541, Int.ofNat 1334857825, Int.negSucc 3308603119,
    Int.negSucc 3417403264, Int.negSucc 1932424828, Int.negSucc 720348262, Int.negSucc 149210841, Int.ofNat 17161870, Int.ofNat 32296893, Int.ofNat 17806071, Int.ofNat 6802376,
    Int.ofNat 2105402, Int.ofNat 537976, Int.ofNat 119617, Int.ofNat 22618, Int.ofNat 3800, Int.ofNat 543, Int.ofNat 69, Int.ofNat 7,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33364431994038034, Int.ofNat 66066974729336552, Int.negSucc 63584150155426767, Int.ofNat 58107068627657165, Int.negSucc 48666309374567703, Int.ofNat 35602674226160571, Int.negSucc 21152380959947266, Int.ofNat 8716090269202120,
    Int.negSucc 950838197958933, Int.negSucc 1842675151190118, Int.ofNat 1542946280461348, Int.negSucc 477109741371776, Int.negSucc 111020868996379, Int.ofNat 182957683267620, Int.negSucc 101771003168045, Int.ofNat 46067164145943,
    Int.negSucc 10147373011802, Int.negSucc 17381696633266, Int.ofNat 21317225682881, Int.negSucc 6406675988305, Int.negSucc 5457136028176, Int.ofNat 5551728155420, Int.negSucc 918120609553, Int.negSucc 1599976017405,
    Int.ofNat 1294174074921, Int.negSucc 105868763369, Int.negSucc 561613314607, Int.ofNat 411347457106, Int.ofNat 52248995189, Int.negSucc 236316233093, Int.ofNat 123239756101, Int.ofNat 38274405334,
    Int.negSucc 79103661363, Int.ofNat 46880993980, Int.ofNat 3814487473, Int.negSucc 32765818210, Int.ofNat 20012594770, Int.negSucc 10476629817, Int.negSucc 11768935658, Int.ofNat 28078322860,
    Int.negSucc 7883219177, Int.negSucc 25431485600, Int.ofNat 23716974862, Int.ofNat 20562939273, Int.negSucc 29788034429, Int.negSucc 21018477460, Int.ofNat 27800886543, Int.ofNat 29230035799,
    Int.negSucc 12056101407, Int.negSucc 31840690335, Int.negSucc 13467346881, Int.ofNat 10833552013, Int.ofNat 17033874963, Int.ofNat 8918979239, Int.negSucc 103447948, Int.negSucc 3718139486,
    Int.negSucc 3232985326, Int.negSucc 1661828141, Int.negSucc 552389068, Int.negSucc 85191411, Int.ofNat 30834972, Int.ofNat 31676635, Int.ofNat 15253562, Int.ofNat 5504585,
    Int.ofNat 1582318, Int.ofNat 390031, Int.ofNat 80656, Int.ofNat 14754, Int.ofNat 2280, Int.ofNat 314, Int.ofNat 35, Int.ofNat 3,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19245578974280759, Int.negSucc 37199591490393808, Int.ofNat 33347308893034186, Int.negSucc 27131043090263091, Int.ofNat 19214201503081401, Int.negSucc 10909777531037638, Int.ofNat 3929118078887217, Int.ofNat 372382516559175,
    Int.negSucc 1780798891566901, Int.ofNat 1305173017846554, Int.negSucc 370176563792672, Int.negSucc 152942203269780, Int.ofNat 212662945554883, Int.negSucc 119260193469169, Int.ofNat 57335078541945, Int.negSucc 21786696661460,
    Int.negSucc 13629257677495, Int.ofNat 29748756203969, Int.negSucc 16463032879035, Int.negSucc 3408356971264, Int.ofNat 9231975747310, Int.negSucc 3932513061981, Int.negSucc 1233052309259, Int.ofNat 2168356106783,
    Int.negSucc 869452857582, Int.negSucc 367116328170, Int.ofNat 641787067130, Int.negSucc 186248600640, Int.negSucc 241966316259, Int.ofNat 230004200886, Int.ofNat 30535055053, Int.negSucc 143157685244,
    Int.ofNat 78485910324, Int.ofNat 43690461864, Int.negSucc 94824096905, Int.ofNat 26001277522, Int.ofNat 50515785721, Int.negSucc 55015897866, Int.negSucc 7385651329, Int.ofNat 45676863208,
    Int.negSucc 18896815057, Int.negSucc 25330934698, Int.ofNat 31632986035, Int.ofNat 13248251353, Int.negSucc 35418134513, Int.negSucc 12230353186, Int.ofNat 33955922078, Int.ofNat 22767530357,
    Int.negSucc 19577915706, Int.negSucc 31144367884, Int.negSucc 7966578193, Int.ofNat 14278351501, Int.ofNat 16453682710, Int.ofNat 6806009997, Int.negSucc 1457063124, Int.negSucc 3976020287,
    Int.negSucc 2971911752, Int.negSucc 1368311649, Int.negSucc 396030631, Int.negSucc 32050047, Int.ofNat 40162748, Int.ofNat 29043889, Int.ofNat 12774381, Int.ofNat 4203955,
    Int.ofNat 1158889, Int.ofNat 263297, Int.ofNat 52571, Int.ofNat 8782, Int.ofNat 1308, Int.ofNat 160, Int.ofNat 17, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6424206994681488, Int.ofNat 12093783907543838, Int.negSucc 9966810871903025, Int.ofNat 6885233184516374, Int.negSucc 3527107435176073, Int.ofNat 694116297084565, Int.ofNat 980386104672639, Int.negSucc 1353364811631452,
    Int.ofNat 855832537621584, Int.negSucc 183419733559735, Int.negSucc 187251818773824, Int.ofNat 221452389544100, Int.negSucc 131987836284795, Int.ofNat 68006124102963, Int.negSucc 30401144967871, Int.negSucc 10337888588820,
    Int.ofNat 36920767877850, Int.negSucc 27985357280277, Int.ofNat 1380616785036, Int.ofNat 12537310106874, Int.negSucc 8384624165027, Int.ofNat 3012698947, Int.ofNat 3154632131015, Int.negSucc 2027533317233,
    Int.ofNat 126971314330, Int.ofNat 826582932312, Int.negSucc 666581990168, Int.ofNat 30186202239, Int.ofNat 322970817286, Int.negSucc 177195296379, Int.negSucc 45328171959, Int.ofNat 92816764157,
    Int.negSucc 19813741543, Int.negSucc 30281544364, Int.ofNat 13018565727, Int.ofNat 18367014301, Int.negSucc 17808947781, Int.negSucc 26123908915, Int.ofNat 25594664150, Int.ofNat 21271834149,
    Int.negSucc 31388252029, Int.negSucc 8154581712, Int.ofNat 35429281417, Int.negSucc 132197247, Int.negSucc 37018270621, Int.negSucc 815939481, Int.ofNat 37457787180, Int.ofNat 14307170674,
    Int.negSucc 26565235760, Int.negSucc 28636300578, Int.negSucc 1626455490, Int.ofNat 16985800057, Int.ofNat 15110694401, Int.ofNat 4526050506, Int.negSucc 2681096072, Int.negSucc 4062227626,
    Int.negSucc 2622631379, Int.negSucc 1075960714, Int.negSucc 255143485, Int.ofNat 9887994, Int.ofNat 43515155, Int.ofNat 25834022, Int.ofNat 10032805, Int.ofNat 3134743,
    Int.ofNat 787749, Int.ofNat 172298, Int.ofNat 31167, Int.ofNat 5011, Int.ofNat 662, Int.ofNat 77, Int.ofNat 6, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 986537381564727, Int.negSucc 1728542573029842, Int.ofNat 1077129587588766, Int.negSucc 243120023298682, Int.negSucc 477892086503151, Int.ofNat 837060799518467, Int.negSucc 758031662329108, Int.ofNat 386508004361999,
    Int.ofNat 5363146168120, Int.negSucc 211726556743872, Int.ofNat 217591454758652, Int.negSucc 140319438776009, Int.ofNat 75504090842488, Int.negSucc 30472790796928, Int.negSucc 14426081707102, Int.ofNat 45168799943472,
    Int.negSucc 38590310816317, Int.ofNat 6993148097412, Int.ofNat 15137723391278, Int.negSucc 13833317315646, Int.ofNat 2444247173785, Int.ofNat 3878512287911, Int.negSucc 3362521423354, Int.ofNat 811056066169,
    Int.ofNat 813836341498, Int.negSucc 1050304842689, Int.ofNat 370773503433, Int.ofNat 351884932417, Int.negSucc 445391311961, Int.ofNat 93142975105, Int.ofNat 184844258929, Int.negSucc 166792730534,
    Int.ofNat 31561713552, Int.ofNat 72754955431, Int.negSucc 88808817280, Int.ofNat 11487470407, Int.ofNat 42793718470, Int.negSucc 40551404327, Int.ofNat 5757308831, Int.ofNat 27024949165,
    Int.negSucc 27729027525, Int.negSucc 3373189444, Int.ofNat 33808441376, Int.negSucc 10040954618, Int.negSucc 35369702593, Int.ofNat 10892209859, Int.ofNat 38360353068, Int.ofNat 3589301919,
    Int.negSucc 31966590679, Int.negSucc 23870844291, Int.ofNat 4780613259, Int.ofNat 18794738344, Int.ofNat 13058318246, Int.ofNat 2108263125, Int.negSucc 3661054544, Int.negSucc 3946499658,
    Int.negSucc 2223578068, Int.negSucc 788865183, Int.negSucc 135985355, Int.ofNat 37518007, Int.ofNat 43687859, Int.ofNat 21265263, Int.ofNat 7695647, Int.ofNat 2160117,
    Int.ofNat 520263, Int.ofNat 102192, Int.ofNat 17763, Int.ofNat 2513, Int.ofNat 316, Int.ofNat 31, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 108159492670601, Int.negSucc 251547291491815, Int.ofNat 331169131713153, Int.negSucc 390757251788139, Int.ofNat 364579561523697, Int.negSucc 229685472507944, Int.ofNat 29852656587011, Int.ofNat 146098352607429,
    Int.negSucc 225637870458640, Int.ofNat 204097208176045, Int.negSucc 134434688541582, Int.ofNat 67469075022945, Int.negSucc 14600238494857, Int.negSucc 29877876544158, Int.ofNat 55059535770692, Int.negSucc 44722905110623,
    Int.ofNat 9367600858802, Int.ofNat 18160049833043, Int.negSucc 19466182295052, Int.ofNat 5591546670691, Int.ofNat 4425274776189, Int.negSucc 5088868160738, Int.ofNat 1853355892463, Int.ofNat 523772532976,
    Int.negSucc 1251245522152, Int.ofNat 813563512130, Int.ofNat 69119223942, Int.negSucc 515149203017, Int.ofNat 282258998738, Int.ofNat 142282559542, Int.negSucc 221264525943, Int.ofNat 48037837490,
    Int.ofNat 96875610375, Int.negSucc 104773568197, Int.negSucc 3227552065, Int.ofNat 81591761313, Int.negSucc 49281436018, Int.negSucc 41354229456, Int.ofNat 57119238613, Int.ofNat 7191458653,
    Int.negSucc 44278880160, Int.ofNat 15088342235, Int.ofNat 33196844058, Int.negSucc 24486444299, Int.negSucc 29656657482, Int.ofNat 23791933961, Int.ofNat 34787136734, Int.negSucc 8164183828,
    Int.negSucc 34960466321, Int.negSucc 17294326078, Int.ofNat 11141085664, Int.ofNat 19332672594, Int.ofNat 10256821409, Int.negSucc 187584522, Int.negSucc 4338656878, Int.negSucc 3659754353,
    Int.negSucc 1775543251, Int.negSucc 529462863, Int.negSucc 43841102, Int.ofNat 54851020, Int.ofNat 39110951, Int.ofNat 17036486, Int.ofNat 5421653, Int.ofNat 1448550,
    Int.ofNat 310146, Int.ofNat 58396, Int.ofNat 8860, Int.ofNat 1194, Int.ofNat 125, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15708159270508, Int.ofNat 26008656759304, Int.negSucc 6177230428052, Int.negSucc 34571630496702, Int.ofNat 95608858597930, Int.negSucc 161599719986433, Int.ofNat 205932768218320, Int.negSucc 206642537136150,
    Int.ofNat 163170640396379, Int.negSucc 96837897051051, Int.ofNat 32476463321146, Int.ofNat 18024108105876, Int.negSucc 51637265691918, Int.ofNat 61656882682506, Int.negSucc 42271277821686, Int.ofNat 5216343063200,
    Int.ofNat 22372300465072, Int.negSucc 23739425763507, Int.ofNat 7915907496768, Int.ofNat 5135925234548, Int.negSucc 7045723651657, Int.ofNat 3017184510296, Int.ofNat 323777755597, Int.negSucc 1492824364064,
    Int.ofNat 1311527924714, Int.negSucc 387552584479, Int.negSucc 478676145525, Int.ofNat 608222884192, Int.negSucc 134895473372, Int.negSucc 217252188646, Int.ofNat 186071941120, Int.negSucc 16774233475,
    Int.negSucc 61506585028, Int.ofNat 44612397653, Int.negSucc 4607822683, Int.negSucc 21465291653, Int.negSucc 4028962442, Int.ofNat 9551936047, Int.ofNat 20847093495, Int.negSucc 15114591445,
    Int.negSucc 22121572385, Int.ofNat 26520761640, Int.ofNat 17799924365, Int.negSucc 33058882956, Int.negSucc 17417753617, Int.ofNat 33568009325, Int.ofNat 26998509742, Int.negSucc 20115651332,
    Int.negSucc 34814161476, Int.negSucc 8719201669, Int.ofNat 16412614790, Int.ofNat 18425422228, Int.ofNat 7038056159, Int.negSucc 2276108449, Int.negSucc 4666337554, Int.negSucc 3190834707,
    Int.negSucc 1330990518, Int.negSucc 306148394, Int.ofNat 23448480, Int.ofNat 59090742, Int.ofNat 33585638, Int.ofNat 12413471, Int.ofNat 3718624, Int.ofNat 872484,
    Int.ofNat 178434, Int.ofNat 29065, Int.ofNat 4193, Int.ofNat 469, Int.ofNat 45, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 84719962616647, Int.ofNat 170957260331620, Int.negSucc 174821337796526, Int.ofNat 178463038618502, Int.negSucc 176528613980438, Int.ofNat 161960406820299, Int.negSucc 129780662621136, Int.ofNat 81809436037049,
    Int.negSucc 27637070304268, Int.negSucc 20174502472144, Int.ofNat 52489712448741, Int.negSucc 65104505634786, Int.ofNat 56306590445615, Int.negSucc 28662596512254, Int.negSucc 5567063946472, Int.ofNat 27109910801871,
    Int.negSucc 25217480092946, Int.ofNat 8144281297651, Int.ofNat 6157231962221, Int.negSucc 8690196121768, Int.ofNat 3998067826233, Int.ofNat 252090191859, Int.negSucc 1696150074340, Int.ofNat 1575934781682,
    Int.negSucc 738863908708, Int.negSucc 345916828994, Int.ofNat 841386861703, Int.negSucc 423889054027, Int.negSucc 206703799592, Int.ofNat 391455674696, Int.negSucc 149327796057, Int.negSucc 91797157176,
    Int.ofNat 152843542550, Int.negSucc 91096759341, Int.negSucc 40190854452, Int.ofNat 95104844088, Int.negSucc 38177637409, Int.negSucc 36220296146, Int.ofNat 49508080971, Int.negSucc 9499969132,
    Int.negSucc 28189095068, Int.ofNat 31065679072, Int.ofNat 9537375337, Int.negSucc 38136439839, Int.negSucc 3893612481, Int.ofNat 40363904577, Int.ofNat 14721857045, Int.negSucc 30392041805,
    Int.negSucc 30692396353, Int.ofNat 484750741, Int.ofNat 20269248339, Int.ofNat 16133243235, Int.ofNat 3480325632, Int.negSucc 3909085801, Int.negSucc 4602774240, Int.negSucc 2624820193,
    Int.negSucc 902439265, Int.negSucc 128750982, Int.ofNat 61190798, Int.ofNat 57460483, Int.ofNat 25756357, Int.ofNat 8790806, Int.ofNat 2276794, Int.ofNat 507675,
    Int.ofNat 88947, Int.ofNat 13743, Int.ofNat 1631, Int.ofNat 169, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48820304059151, Int.negSucc 94917323958125, Int.ofNat 86475834758947, Int.negSucc 71745528596207, Int.ofNat 50217175101680, Int.negSucc 22566873364086, Int.negSucc 8359499119737, Int.ofNat 37151266415577,
    Int.negSucc 57432733547128, Int.ofNat 64245151275303, Int.negSucc 56035735427111, Int.ofNat 34843235830112, Int.negSucc 6667372419542, Int.negSucc 18461753312933, Int.ofNat 29543107971155, Int.negSucc 22553849795617,
    Int.ofNat 5479927553852, Int.ofNat 7736180510432, Int.negSucc 9810254260508, Int.ofNat 4659235555503, Int.ofNat 181662716844, Int.negSucc 1860827061104, Int.ofNat 1736597595895, Int.negSucc 1067054445253,
    Int.ofNat 14528305874, Int.ofNat 827187737205, Int.negSucc 695138582396, Int.negSucc 16860665173, Int.ofNat 435636920682, Int.negSucc 251748659006, Int.negSucc 85003339527, Int.ofNat 180480084262,
    Int.negSucc 86365340423, Int.negSucc 52618148946, Int.ofNat 105313933711, Int.negSucc 33620863352, Int.negSucc 70657817197, Int.ofNat 60203017445, Int.ofNat 31432508330, Int.negSucc 53903804654,
    Int.negSucc 2288533345, Int.ofNat 43605543968, Int.negSucc 12543334838, Int.negSucc 38447762212, Int.ofNat 14945038210, Int.ofNat 40648352815, Int.negSucc 834070391, Int.negSucc 37289358335,
    Int.negSucc 23061351173, Int.ofNat 9989469866, Int.ofNat 21917158911, Int.ofNat 12429116890, Int.ofNat 121691504, Int.negSucc 4985724095, Int.negSucc 4221378962, Int.negSucc 1977188556,
    Int.negSucc 533017788, Int.negSucc 5456850, Int.ofNat 80172511, Int.ofNat 47819248, Int.ofNat 19080895, Int.ofNat 5511872, Int.ofNat 1346785, Int.ofNat 254437,
    Int.ofNat 42143, Int.ofNat 5305, Int.ofNat 583, Int.ofNat 44, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10550289320280, Int.negSucc 22896239712987, Int.ofNat 28042666074156, Int.negSucc 35762026039275, Int.ofNat 44620160534054, Int.negSucc 52436102066094, Int.ofNat 56477653429922, Int.negSucc 54130598823403,
    Int.ofNat 43985146456518, Int.negSucc 26802520887219, Int.ofNat 5817074930128, Int.ofNat 13735838104453, Int.negSucc 25878913474918, Int.ofNat 26252768956144, Int.negSucc 15503542975996, Int.ofNat 525391471615,
    Int.ofNat 9386449352602, Int.negSucc 9945062114487, Int.ofNat 4565337317904, Int.ofNat 372417201237, Int.negSucc 2148437792292, Int.ofNat 2001387157130, Int.negSucc 1364387626275, Int.ofNat 360272646146,
    Int.ofNat 775359304617, Int.negSucc 1053820137415, Int.ofNat 357599457299, Int.ofNat 378897044212, Int.negSucc 449982603945, Int.ofNat 100524105603, Int.ofNat 136056708707, Int.negSucc 124223322061,
    Int.ofNat 32387988541, Int.ofNat 22861082218, Int.negSucc 45836935254, Int.ofNat 7682977832, Int.ofNat 18560946010, Int.ofNat 8600614970, Int.negSucc 9179725516, Int.negSucc 21871597620,
    Int.ofNat 17972940690, Int.ofNat 24621237403, Int.negSucc 27202749866, Int.negSucc 25272196210, Int.ofNat 30026053773, Int.ofNat 33303134641, Int.negSucc 17480460898, Int.negSucc 39103184237,
    Int.negSucc 11810164212, Int.ofNat 17815225357, Int.ofNat 21061050475, Int.ofNat 7985998884, Int.negSucc 2853625353, Int.negSucc 5431057083, Int.negSucc 3529154571, Int.negSucc 1353504198,
    Int.negSucc 238486803, Int.ofNat 73110405, Int.ofNat 77417059, Int.ofNat 37813030, Int.ofNat 12368899, Int.ofNat 3334457, Int.ofNat 681504, Int.ofNat 121179,
    Int.ofNat 16183, Int.ofNat 1879, Int.ofNat 152, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21988597379821, Int.ofNat 43754091723592, Int.negSucc 42932767280491, Int.ofNat 40970039337251, Int.negSucc 37166550009067, Int.ofNat 30755078487849, Int.negSucc 21394134482389, Int.ofNat 9425463256811,
    Int.ofNat 3642495208952, Int.negSucc 15391667631165, Int.ofNat 22844008172670, Int.negSucc 23723037215465, Int.ofNat 17465276776880, Int.negSucc 6479316665184, Int.negSucc 4372746132422, Int.ofNat 10000842293913,
    Int.negSucc 8790188129149, Int.ofNat 3680428311561, Int.ofNat 741754630559, Int.negSucc 2357839437069, Int.ofNat 2170530434109, Int.negSucc 1493272535456, Int.ofNat 487767073041, Int.ofNat 754583269776,
    Int.negSucc 1316344456225, Int.ofNat 673212614324, Int.ofNat 361502267059, Int.negSucc 693915808995, Int.ofNat 319136596472, Int.ofNat 140400181876, Int.negSucc 268373797698, Int.ofNat 141888212384,
    Int.negSucc 503402284, Int.negSucc 111803156119, Int.ofNat 111642689471, Int.ofNat 1939974052, Int.negSucc 79949171889, Int.ofNat 49302964638, Int.ofNat 19229807918, Int.negSucc 42475067445,
    Int.ofNat 19837376163, Int.ofNat 22409109330, Int.negSucc 35915629091, Int.negSucc 11856294416, Int.ofNat 41339281464, Int.ofNat 19227772464, Int.negSucc 32184176299, Int.negSucc 34557254705,
    Int.ofNat 687781458, Int.ofNat 23269376678, Int.ofNat 17875354585, Int.ofNat 3036623873, Int.negSucc 4990998146, Int.negSucc 5206420398, Int.negSucc 2706438441, Int.negSucc 784967746,
    Int.negSucc 28218868, Int.ofNat 102706438, Int.ofNat 67700128, Int.ofNat 25675846, Int.ofNat 7708640, Int.ofNat 1711675, Int.ofNat 327353, Int.ofNat 46405,
    Int.ofNat 5693, Int.ofNat 480, Int.ofNat 33, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3687445548421, Int.negSucc 6690589615059, Int.ofNat 4601721764106, Int.negSucc 1201202402933, Int.negSucc 3380260154298, Int.ofNat 8699047403648, Int.negSucc 14062206786042, Int.ofNat 18373521580342,
    Int.negSucc 20433007143063, Int.ofNat 19194289819290, Int.negSucc 14368799670937, Int.ofNat 6797032022462, Int.ofNat 1420398852684, Int.negSucc 7522318808924, Int.ofNat 9393977191446, Int.negSucc 6980891930224,
    Int.ofNat 2532332176374, Int.ofNat 1057843734639, Int.negSucc 2476103988225, Int.ofNat 2330089066671, Int.negSucc 1638760459685, Int.ofNat 580316403426, Int.ofNat 714972533234, Int.negSucc 1419419936574,
    Int.ofNat 912152178900, Int.ofNat 259162617993, Int.negSucc 808856733007, Int.ofNat 453133524457, Int.ofNat 133155790465, Int.negSucc 353365484636, Int.ofNat 178178351729, Int.ofNat 40931227747,
    Int.negSucc 140555400403, Int.ofNat 111771558073, Int.ofNat 12950923116, Int.negSucc 113348179741, Int.ofNat 57280658993, Int.ofNat 64226743365, Int.negSucc 65347781553, Int.negSucc 19729382027,
    Int.ofNat 53617425043, Int.negSucc 5033650791, Int.negSucc 44349839449, Int.ofNat 12949249979, Int.ofNat 44467736828, Int.negSucc 1279392775, Int.negSucc 41760586651, Int.negSucc 24156166426,
    Int.ofNat 13474779671, Int.ofNat 24998169318, Int.ofNat 12465337508, Int.negSucc 1394813998, Int.negSucc 6130763345, Int.negSucc 4504223830, Int.negSucc 1808067997, Int.negSucc 337661041,
    Int.ofNat 89473374, Int.ofNat 107269772, Int.ofNat 49108008, Int.ofNat 16639013, Int.ofNat 4036078, Int.ofNat 832215, Int.ofNat 125319, Int.ofNat 16233,
    Int.ofNat 1429, Int.ofNat 102, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7587310329065, Int.negSucc 15345903444241, Int.ofNat 15795606105587, Int.negSucc 16344530530693, Int.ofNat 16685502820124, Int.negSucc 16427363381208, Int.ofNat 15132492640777, Int.negSucc 12478059201880,
    Int.ofNat 8377530275567, Int.negSucc 3221030433981, Int.negSucc 2146549327569, Int.ofNat 6450035969024, Int.negSucc 8539923727078, Int.ofNat 7805912915688, Int.negSucc 4837695057574, Int.ofNat 1096014010339,
    Int.ofNat 1719094087379, Int.negSucc 2884546748835, Int.ofNat 2699656362474, Int.negSucc 1797910395797, Int.ofNat 513181440383, Int.ofNat 903064485666, Int.negSucc 1638721255349, Int.ofNat 1162662864017,
    Int.ofNat 87695404744, Int.negSucc 880820961411, Int.ofNat 647910856683, Int.ofNat 2920845134, Int.negSucc 330543133356, Int.ofNat 224817738518, Int.negSucc 7209274219, Int.negSucc 86926608095,
    Int.ofNat 64799368766, Int.negSucc 25757047851, Int.negSucc 32524326732, Int.ofNat 42621037282, Int.ofNat 21094532993, Int.negSucc 28941394470, Int.negSucc 23721913036, Int.ofNat 25853258414,
    Int.ofNat 25085025658, Int.negSucc 30089836338, Int.negSucc 25237619441, Int.ofNat 33361851614, Int.ofNat 33589020097, Int.negSucc 22939046681, Int.negSucc 42727231793, Int.negSucc 8486132502,
    Int.ofNat 23050386530, Int.ofNat 22627948897, Int.ofNat 6237194104, Int.negSucc 4936237248, Int.negSucc 6259577685, Int.negSucc 3395268989, Int.negSucc 1015302845, Int.negSucc 33395576,
    Int.ofNat 143586887, Int.ofNat 85915080, Int.ofNat 33507122, Int.ofNat 8943352, Int.ofNat 1994132, Int.ofNat 319275, Int.ofNat 43652, Int.ofNat 4007,
    Int.ofNat 298, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 4647709058244, Int.ofNat 9076500304260, Int.negSucc 8471610932091, Int.ofNat 7358667752472, Int.negSucc 5752998602021, Int.ofNat 3562864558514, Int.negSucc 930957573465, Int.negSucc 1995227998459,
    Int.ofNat 4757560721257, Int.negSucc 6890742217966, Int.ofNat 7798075823176, Int.negSucc 7182206306768, Int.ofNat 5078489295044, Int.negSucc 2092268914252, Int.negSucc 831617403092, Int.ofNat 2808495964176,
    Int.negSucc 3396950618784, Int.ofNat 2820250274193, Int.negSucc 1500871028718, Int.negSucc 66218081485, Int.ofNat 1422497095390, Int.negSucc 1921604991328, Int.ofNat 1215819858916, Int.ofNat 154012312715,
    Int.negSucc 1066611772251, Int.ofNat 905355541589, Int.negSucc 122834845983, Int.negSucc 380763602563, Int.ofNat 368158600661, Int.negSucc 137593854870, Int.negSucc 56373950371, Int.ofNat 109578262320,
    Int.negSucc 113492034495, Int.ofNat 52630422591, Int.ofNat 66340278999, Int.negSucc 90664183346, Int.ofNat 12114038087, Int.ofNat 43801049603, Int.negSucc 34185717545, Int.ofNat 6035519477,
    Int.ofNat 22519177596, Int.negSucc 32170218214, Int.negSucc 9778291311, Int.ofNat 43940602802, Int.ofNat 14717474173, Int.negSucc 40054458929, Int.negSucc 34120624775, Int.ofNat 8040914190,
    Int.ofNat 28174237188, Int.ofNat 16971946005, Int.negSucc 212364354, Int.negSucc 6960004657, Int.negSucc 5406690887, Int.negSucc 2227843192, Int.negSucc 384707659, Int.ofNat 140979923,
    Int.ofNat 135649811, Int.ofNat 62840304, Int.ofNat 18636059, Int.ofNat 4510113, Int.ofNat 768576, Int.ofNat 110886, Int.ofNat 10600, Int.ofNat 818,
    Int.ofNat 33, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1496123332613, Int.ofNat 3143866090403, Int.negSucc 3588866046552, Int.ofNat 4276611304423, Int.negSucc 5121109372214, Int.ofNat 5985779817577, Int.negSucc 6676693568323, Int.ofNat 6976945424560,
    Int.negSucc 6654690412991, Int.ofNat 5584348967603, Int.negSucc 3765738957074, Int.ofNat 1461647026210, Int.ofNat 891796467187, Int.negSucc 2724416727009, Int.ofNat 3595138540038, Int.negSucc 3352305164280,
    Int.ofNat 2193471948074, Int.negSucc 589638005818, Int.negSucc 956449326208, Int.ofNat 1913225953241, Int.negSucc 1896237382384, Int.ofNat 904567298612, Int.ofNat 478685824642, Int.negSucc 1240318266016,
    Int.ofNat 975915045997, Int.negSucc 90247361033, Int.negSucc 526982524947, Int.ofNat 494182727163, Int.negSucc 174082538310, Int.negSucc 111642473137, Int.ofNat 204707271357, Int.negSucc 150533705810,
    Int.ofNat 35299575737, Int.ofNat 104738225096, Int.negSucc 147032720131, Int.ofNat 14907294921, Int.ofNat 115907190710, Int.negSucc 66446935939, Int.negSucc 48006500456, Int.ofNat 63969767930,
    Int.ofNat 1535984934, Int.negSucc 49649242449, Int.ofNat 18731491001, Int.ofNat 46709573371, Int.negSucc 12535633288, Int.negSucc 48606425313, Int.negSucc 17316140628, Int.ofNat 23241875223,
    Int.ofNat 27263128724, Int.ofNat 8622431967, Int.negSucc 5179321268, Int.negSucc 7308049387, Int.negSucc 4056624404, Int.negSucc 1125920811, Int.ofNat 27666315, Int.ofNat 188045475,
    Int.ofNat 109398736, Int.ofNat 36535800, Int.ofNat 9640575, Int.ofNat 1750679, Int.ofNat 266462, Int.ofNat 26507, Int.ofNat 2119, Int.ofNat 88,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2998197645434, Int.negSucc 5977807903722, Int.ofNat 5883474656753, Int.negSucc 5699221707837, Int.ofNat 5337340560567, Int.negSucc 4757927728686, Int.ofNat 3867258130824, Int.negSucc 2677660793862,
    Int.ofNat 1189239543623, Int.ofNat 419943402444, Int.negSucc 1972126999184, Int.ofNat 3128494534571, Int.negSucc 3667322362208, Int.ofNat 3388402254367, Int.negSucc 2379272941075, Int.ofNat 893748781999,
    Int.ofNat 634902473671, Int.negSucc 1726900972345, Int.ofNat 2082217479681, Int.negSucc 1524566146632, Int.ofNat 386964720823, Int.ofNat 790912526381, Int.negSucc 1266488434137, Int.ofNat 836647018330,
    Int.ofNat 11115994566, Int.negSucc 579956760405, Int.ofNat 498767842478, Int.negSucc 113942191058, Int.negSucc 151107387631, Int.ofNat 201772783599, Int.negSucc 112497607752, Int.negSucc 11276447091,
    Int.ofNat 82484942590, Int.negSucc 96182925574, Int.ofNat 15219845305, Int.ofNat 96741963040, Int.negSucc 55546109754, Int.negSucc 62656931898, Int.ofNat 56473267445, Int.ofNat 34388681972,
    Int.negSucc 49752437599, Int.negSucc 19824437154, Int.ofNat 47583029073, Int.ofNat 24789564175, Int.negSucc 39387472113, Int.negSucc 42110846223, Int.ofNat 5125879618, Int.ofNat 31458498556,
    Int.ofNat 20322082640, Int.ofNat 438778542, Int.negSucc 8088396589, Int.negSucc 6358376672, Int.negSucc 2425508462, Int.negSucc 314225841, Int.ofNat 213916793, Int.ofNat 175780049,
    Int.ofNat 67401127, Int.ofNat 19499786, Int.ofNat 3778338, Int.ofNat 606530, Int.ofNat 62735, Int.ofNat 5190, Int.ofNat 223, Int.ofNat 5,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 463713595041, Int.ofNat 830452025413, Int.negSucc 590095422700, Int.ofNat 161347293765, Int.ofNat 397296903392, Int.negSucc 1098677157162, Int.ofNat 1850954362024, Int.negSucc 2594682655241,
    Int.ofNat 3190255556307, Int.negSucc 3506565732121, Int.ofNat 3423067262684, Int.negSucc 2848092416888, Int.ofNat 1850272987540, Int.negSucc 539122963398, Int.negSucc 744703511152, Int.ofNat 1745291217300,
    Int.negSucc 2116726867142, Int.ofNat 1809242333629, Int.negSucc 898883650628, Int.negSucc 224570078316, Int.ofNat 1054800815198, Int.negSucc 1219620610302, Int.ofNat 677247650947, Int.ofNat 95691414781,
    Int.negSucc 545421066915, Int.ofNat 478947268599, Int.negSucc 125173079214, Int.negSucc 108825037439, Int.ofNat 130344146715, Int.negSucc 101580853373, Int.ofNat 37973634977, Int.ofNat 8990170195,
    Int.negSucc 40863294387, Int.ofNat 65911187579, Int.negSucc 6117296190, Int.negSucc 46788077934, Int.ofNat 9782013441, Int.ofNat 15432521141, Int.ofNat 12656421588, Int.negSucc 7436583970,
    Int.negSucc 30957661509, Int.ofNat 12169604437, Int.ofNat 45112780513, Int.negSucc 6200190675, Int.negSucc 51473756301, Int.negSucc 22391630893, Int.ofNat 24105431541, Int.ofNat 31317906732,
    Int.ofNat 10356969135, Int.negSucc 6389334020, Int.negSucc 8620383898, Int.negSucc 4383349840, Int.negSucc 1046207633, Int.ofNat 154564841, Int.ofNat 258029825, Int.ofNat 116984533,
    Int.ofNat 37365290, Int.ofNat 7735771, Int.ofNat 1309316, Int.ofNat 140701, Int.ofNat 12031, Int.ofNat 530, Int.ofNat 13, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1463082810343, Int.ofNat 2957879795041, Int.negSucc 3000434761609, Int.ofNat 3080586544799, Int.negSucc 3118149501840, Int.ofNat 3116598865677, Int.negSucc 2973969895462, Int.ofNat 2686819965928,
    Int.negSucc 2167284081294, Int.ofNat 1453587458652, Int.negSucc 545830105974, Int.negSucc 417959093204, Int.ofNat 1303270925154, Int.negSucc 1909053542712, Int.ofNat 2074659127998, Int.negSucc 1741332172851,
    Int.ofNat 962250501303, Int.ofNat 8482524245, Int.negSucc 858035800992, Int.ofNat 1261748099224, Int.negSucc 1062795880272, Int.ofNat 443299603245, Int.ofNat 260954239607, Int.negSucc 599128461708,
    Int.ofNat 503955000749, Int.negSucc 190821795901, Int.negSucc 87936231540, Int.ofNat 152310076259, Int.negSucc 166401518361, Int.ofNat 135810135156, Int.negSucc 20105374950, Int.negSucc 84763879988,
    Int.ofNat 142120516612, Int.negSucc 78832842076, Int.negSucc 76650202725, Int.ofNat 120609672844, Int.negSucc 11720810245, Int.negSucc 66672392813, Int.ofNat 42805224443, Int.ofNat 6388958159,
    Int.negSucc 37417658725, Int.ofNat 29658156043, Int.ofNat 35511162659, Int.negSucc 35758475509, Int.negSucc 48764589693, Int.ofNat 3431049423, Int.ofNat 36380409035, Int.ofNat 23274980413,
    Int.negSucc 923752382, Int.negSucc 9888799669, Int.negSucc 6922560426, Int.negSucc 2348779383, Int.negSucc 86590968, Int.ofNat 339331528, Int.ofNat 190921777, Int.ofNat 67904652,
    Int.ofNat 15042218, Int.ofNat 2683377, Int.ofNat 299367, Int.ofNat 26438, Int.ofNat 1194, Int.ofNat 31, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 757962825208, Int.negSucc 1488414808219, Int.ofNat 1374700355727, Int.negSucc 1198969954966, Int.ofNat 923717361132, Int.negSucc 577943249647, Int.ofNat 132227214517, Int.ofNat 357367965290,
    Int.negSucc 887308657509, Int.ofNat 1357042395009, Int.negSucc 1718684011305, Int.ofNat 1855750188072, Int.negSucc 1721031403572, Int.ofNat 1289168904177, Int.negSucc 608729264215, Int.negSucc 148458323177,
    Int.ofNat 831384807749, Int.negSucc 1168751700443, Int.ofNat 1122790683591, Int.negSucc 649949912996, Int.ofNat 24245405542, Int.ofNat 488581417879, Int.negSucc 669845078774, Int.ofNat 455711912590,
    Int.negSucc 129695676945, Int.negSucc 159723618151, Int.ofNat 256482700021, Int.negSucc 213301210076, Int.ofNat 135275795078, Int.ofNat 27862996921, Int.negSucc 171811925372, Int.ofNat 168116012506,
    Int.negSucc 48875538676, Int.negSucc 116316317363, Int.ofNat 169683693878, Int.negSucc 5046232529, Int.negSucc 139972295181, Int.ofNat 64204458213, Int.ofNat 66434528940, Int.negSucc 68165828682,
    Int.negSucc 13678249452, Int.ofNat 62510604233, Int.ofNat 644242452, Int.negSucc 60890448094, Int.negSucc 25834848327, Int.ofNat 30605670062, Int.ofNat 35718771189, Int.ofNat 8878431179,
    Int.negSucc 8858401714, Int.negSucc 9681686669, Int.negSucc 4369896523, Int.negSucc 644482477, Int.ofNat 382970990, Int.ofNat 292668670, Int.ofNat 117164333, Int.ofNat 27809291,
    Int.ofNat 5226256, Int.ofNat 604848, Int.ofNat 55132, Int.ofNat 2549, Int.ofNat 68, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 472962411841, Int.negSucc 965279016986, Int.ofNat 1032983380479, Int.negSucc 1128358814500, Int.ofNat 1256213496234, Int.negSucc 1374506047087, Int.ofNat 1487308277870, Int.negSucc 1523167680063,
    Int.ofNat 1496899531910, Int.negSucc 1316909921844, Int.ofNat 1038868857191, Int.negSucc 589501146119, Int.ofNat 103159595138, Int.ofNat 431619640288, Int.negSucc 818482249966, Int.ofNat 1030309983503,
    Int.negSucc 946098954610, Int.ofNat 609679270863, Int.negSucc 135142126997, Int.negSucc 338392091463, Int.ofNat 570651056125, Int.negSucc 554495819829, Int.ofNat 283881382399, Int.ofNat 30655501600,
    Int.negSucc 221719803615, Int.ofNat 272020612336, Int.negSucc 175083057291, Int.ofNat 43646623250, Int.ofNat 71146397568, Int.negSucc 175103913118, Int.ofNat 131416587353, Int.ofNat 16374492960,
    Int.negSucc 111518235112, Int.ofNat 123090649367, Int.ofNat 4109114496, Int.negSucc 136463203271, Int.ofNat 55280858087, Int.ofNat 91701823094, Int.negSucc 63563728450, Int.negSucc 50045930395,
    Int.ofNat 59016962475, Int.ofNat 37823325382, Int.negSucc 50217456939, Int.negSucc 52459335229, Int.ofNat 12028336828, Int.ofNat 42556494049, Int.ofNat 22244655697, Int.negSucc 4169108830,
    Int.negSucc 11963081484, Int.negSucc 7153848274, Int.negSucc 1679114333, Int.ofNat 327200328, Int.ofNat 420644428, Int.ofNat 192145518, Int.ofNat 48929731, Int.ofNat 9681887,
    Int.ofNat 1161470, Int.ofNat 109200, Int.ofNat 5167, Int.ofNat 141, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 583154796561, Int.ofNat 1179251013112, Int.negSucc 1134226702295, Int.ofNat 1107511984244, Int.negSucc 1011099752263, Int.ofNat 913604488213, Int.negSucc 732350392811, Int.ofNat 531687676787,
    Int.negSucc 253382953600, Int.negSucc 36622538118, Int.ofNat 347966050851, Int.negSucc 615681768750, Int.ofNat 794952295576, Int.negSucc 853537916994, Int.ofNat 734829133301, Int.negSucc 495628734797,
    Int.ofNat 139248847707, Int.ofNat 188817798796, Int.negSucc 425867556160, Int.ofNat 482838745664, Int.negSucc 350218446595, Int.ofNat 137596200651, Int.ofNat 89925270079, Int.negSucc 197961333989,
    Int.ofNat 189734276255, Int.negSucc 132216678746, Int.ofNat 13638516712, Int.ofNat 52374085978, Int.negSucc 103296007688, Int.ofNat 106705311084, Int.ofNat 5429946484, Int.negSucc 64917865892,
    Int.ofNat 59266200932, Int.negSucc 24175980036, Int.negSucc 56093477944, Int.ofNat 49625396661, Int.ofNat 43363124212, Int.negSucc 37542490322, Int.negSucc 40368844251, Int.ofNat 28188127146,
    Int.ofNat 49459305614, Int.negSucc 18465229216, Int.negSucc 62531708045, Int.negSucc 16556912444, Int.ofNat 38539998241, Int.ofNat 36818163911, Int.ofNat 5140255440, Int.negSucc 12796643279,
    Int.negSucc 10573452249, Int.negSucc 3345594655, Int.ofNat 85741864, Int.ofNat 565279222, Int.ofNat 299841999, Int.ofNat 82010491, Int.ofNat 17074246, Int.ofNat 2121470,
    Int.ofNat 205616, Int.ofNat 9955, Int.ofNat 277, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 44677296247, Int.negSucc 81594184828, Int.ofNat 29428912653, Int.ofNat 36404498924, Int.negSucc 144796794876, Int.ofNat 258291849028, Int.negSucc 403535001789, Int.ofNat 531813240146,
    Int.negSucc 662582658080, Int.ofNat 739008186350, Int.negSucc 771285293382, Int.ofNat 715384559034, Int.negSucc 579398598844, Int.ofNat 370360715243, Int.negSucc 103818234373, Int.negSucc 139816509791,
    Int.ofNat 352536905958, Int.negSucc 428241812081, Int.ofNat 408771712325, Int.negSucc 266508443984, Int.ofNat 79376430113, Int.ofNat 71169320997, Int.negSucc 192636820411, Int.ofNat 185696304841,
    Int.negSucc 161840707684, Int.ofNat 73209726451, Int.ofNat 40224925543, Int.negSucc 96149065023, Int.ofNat 145247973502, Int.negSucc 73702570820, Int.negSucc 43794214070, Int.ofNat 77719671063,
    Int.negSucc 82206572121, Int.ofNat 20698294301, Int.ofNat 77962237137, Int.negSucc 57803637229, Int.negSucc 21737522942, Int.ofNat 27883474322, Int.negSucc 9584173473, Int.ofNat 18455006918,
    Int.ofNat 22261932756, Int.negSucc 45871831416, Int.negSucc 47925578370, Int.ofNat 20403004015, Int.ofNat 49095796906, Int.ofNat 19176921924, Int.negSucc 11148922326, Int.negSucc 14299630635,
    Int.negSucc 5750611948, Int.negSucc 442404390, Int.ofNat 707214749, Int.ofNat 445756440, Int.ofNat 131058249, Int.ofNat 28684936, Int.ofNat 3688449, Int.ofNat 368331,
    Int.ofNat 18247, Int.ofNat 519, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 362921386743, Int.negSucc 719494529012, Int.ofNat 740220614432, Int.negSucc 742464611700, Int.ofNat 766174956965, Int.negSucc 754369416819, Int.ofNat 753276480870, Int.negSucc 691800312174,
    Int.ofNat 629615083582, Int.negSucc 486620294248, Int.ofNat 342984539392, Int.negSucc 125853995584, Int.negSucc 65945451477, Int.ofNat 276217712611, Int.negSucc 415447236597, Int.ofNat 487318496039,
    Int.negSucc 470926948345, Int.ofNat 338636322567, Int.negSucc 183235309193, Int.negSucc 41706534764, Int.ofNat 180360674118, Int.negSucc 286741595749, Int.ofNat 280655492327, Int.negSucc 178630750045,
    Int.ofNat 57366954092, Int.ofNat 122005931548, Int.negSucc 203635511390, Int.ofNat 190604027978, Int.negSucc 92730759986, Int.negSucc 97337878271, Int.ofNat 175582037003, Int.negSucc 115054017617,
    Int.ofNat 9346761145, Int.ofNat 133512748944, Int.negSucc 141020789984, Int.negSucc 37788284178, Int.ofNat 126288118344, Int.negSucc 30775452940, Int.negSucc 50643686076, Int.ofNat 55732471924,
    Int.negSucc 1845323565, Int.negSucc 73207103564, Int.negSucc 11387418224, Int.ofNat 55554156979, Int.ofNat 36945074109, Int.negSucc 6248219934, Int.negSucc 17839437189, Int.negSucc 8905844627,
    Int.negSucc 1352173351, Int.ofNat 818147265, Int.ofNat 632123254, Int.ofNat 199857218, Int.ofNat 45939302, Int.ofNat 6108129, Int.ofNat 628147, Int.ofNat 31834,
    Int.ofNat 926, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 219488972748, Int.ofNat 448301874339, Int.negSucc 406530211599, Int.ofNat 380197999094, Int.negSucc 303635384312, Int.ofNat 234379233752, Int.negSucc 121409761703, Int.ofNat 7449107278,
    Int.ofNat 129314797459, Int.negSucc 268240746056, Int.ofNat 387068388853, Int.negSucc 497637046756, Int.ofNat 529390724975, Int.negSucc 539400252476, Int.ofNat 429453325553, Int.negSucc 305383797237,
    Int.ofNat 87939060199, Int.ofNat 99868765824, Int.negSucc 273745131214, Int.ofNat 371247872446, Int.negSucc 344361758552, Int.ofNat 256345834200, Int.negSucc 54907712973, Int.negSucc 122205183688,
    Int.ofNat 251133416315, Int.negSucc 285414851697, Int.ofNat 145276366834, Int.ofNat 25860846104, Int.negSucc 190109541779, Int.ofNat 242834662772, Int.negSucc 77554945900, Int.negSucc 92879095881,
    Int.ofNat 176575598399, Int.negSucc 141452969571, Int.negSucc 79986774460, Int.ofNat 200976052773, Int.negSucc 24253163735, Int.negSucc 131287009459, Int.ofNat 70400851401, Int.ofNat 58766395949,
    Int.negSucc 85885376938, Int.negSucc 52111519588, Int.ofNat 54082578400, Int.ofNat 56453966521, Int.ofNat 2070508312, Int.negSucc 20651353794, Int.negSucc 12693846410, Int.negSucc 2702884771,
    Int.ofNat 865395361, Int.ofNat 856276388, Int.ofNat 291055841, Int.ofNat 70176367, Int.ofNat 9640068, Int.ofNat 1020447, Int.ofNat 52903, Int.ofNat 1571,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 179620462394, Int.ofNat 346371008440, Int.negSucc 383159401117, Int.ofNat 391027860168, Int.negSucc 446139091288, Int.ofNat 462572309706, Int.negSucc 518905938874, Int.ofNat 520877371768,
    Int.negSucc 547705408595, Int.ofNat 503872892014, Int.negSucc 463804039569, Int.ofNat 350396888063, Int.negSucc 224352903454, Int.ofNat 56604364670, Int.ofNat 118838417975, Int.negSucc 262337554071,
    Int.ofNat 382796532171, Int.negSucc 392580975727, Int.ofNat 350798050851, Int.negSucc 197173929661, Int.ofNat 10964198279, Int.ofNat 163335499522, Int.negSucc 302061731637, Int.ofNat 284323186378,
    Int.negSucc 192772360295, Int.negSucc 1652515393, Int.ofNat 194766451504, Int.negSucc 234722725984, Int.ofNat 184767561845, Int.ofNat 18035935011, Int.negSucc 201220498231, Int.ofNat 170868627491,
    Int.negSucc 53996317161, Int.negSucc 122258553432, Int.ofNat 208204184027, Int.ofNat 3562352728, Int.negSucc 187996145822, Int.ofNat 64910511606, Int.ofNat 117269257073, Int.negSucc 84796106632,
    Int.negSucc 93867850356, Int.ofNat 45069936017, Int.ofNat 75179480986, Int.ofNat 13136154976, Int.negSucc 22310598030, Int.negSucc 16861205925, Int.negSucc 4486851678, Int.ofNat 820088335,
    Int.ofNat 1109702279, Int.ofNat 405091144, Int.ofNat 102306517, Int.ofNat 14507123, Int.ofNat 1580020, Int.ofNat 83792, Int.ofNat 2542, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 205291601472, Int.negSucc 407853592367, Int.ofNat 396959193512, Int.negSucc 377207654664, Int.ofNat 349573895708, Int.negSucc 303794686176, Int.ofNat 252487334805, Int.negSucc 171352927742,
    Int.ofNat 92894485738, Int.ofNat 21968045559, Int.negSucc 115664438715, Int.ofNat 236737341609, Int.negSucc 308428208957, Int.ofNat 376901817817, Int.negSucc 373358475578, Int.ofNat 326440343162,
    Int.negSucc 222998707727, Int.ofNat 61231732111, Int.ofNat 80563963012, Int.negSucc 239830385013, Int.ofNat 284363326713, Int.negSucc 275490783588, Int.ofNat 157962835377, Int.ofNat 25004994444,
    Int.negSucc 152104115467, Int.ofNat 256568178923, Int.negSucc 180757501976, Int.ofNat 27939636661, Int.ofNat 113086698743, Int.negSucc 223617374606, Int.ofNat 113361685790, Int.ofNat 62694339023,
    Int.negSucc 139941209074, Int.ofNat 143792870334, Int.ofNat 36367967974, Int.negSucc 195346090439, Int.ofNat 46804785595, Int.ofNat 154463161231, Int.negSucc 74293035910, Int.negSucc 127843010179,
    Int.ofNat 31542307919, Int.ofNat 90700378745, Int.ofNat 25445320240, Int.negSucc 22663872348, Int.negSucc 21046105067, Int.negSucc 6606564186, Int.ofNat 667178319, Int.ofNat 1378223137,
    Int.ofNat 539195134, Int.ofNat 142404926, Int.ofNat 20826070, Int.ofNat 2332846, Int.ofNat 126556, Int.ofNat 3922, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 61093485934, Int.negSucc 114790069093, Int.ofNat 139467520648, Int.negSucc 149754980929, Int.ofNat 187849408277, Int.negSucc 212508884634, Int.ofNat 254316493310, Int.negSucc 283765934066,
    Int.ofNat 310555365695, Int.negSucc 326784083815, Int.ofNat 311756769951, Int.negSucc 292243034033, Int.ofNat 213227682502, Int.negSucc 146921931496, Int.ofNat 13714519148, Int.ofNat 75030791737,
    Int.negSucc 196327883977, Int.ofNat 242754319898, Int.negSucc 253258752673, Int.ofNat 202653036716, Int.negSucc 70866594736, Int.negSucc 34337396810, Int.ofNat 177427953664, Int.negSucc 200132146347,
    Int.ofNat 162326170047, Int.negSucc 58989773998, Int.negSucc 109339803675, Int.ofNat 153282675244, Int.negSucc 143922069499, Int.ofNat 32301092326, Int.ofNat 134191035031, Int.negSucc 125562386563,
    Int.ofNat 44843037409, Int.ofNat 60321563973, Int.negSucc 151392638970, Int.ofNat 26037382714, Int.ofNat 158412008004, Int.negSucc 61423326576, Int.negSucc 146861944095, Int.ofNat 18152942292,
    Int.ofNat 101243235793, Int.ofNat 36941469916, Int.negSucc 21902923850, Int.negSucc 24835434594, Int.negSucc 8871027120, Int.ofNat 413979162, Int.ofNat 1643452630, Int.ofNat 686798654,
    Int.ofNat 189336291, Int.ofNat 28531764, Int.ofNat 3285816, Int.ofNat 182352, Int.ofNat 5775, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 128717266299, Int.ofNat 233128008577, Int.negSucc 253697143330, Int.ofNat 223583955347, Int.negSucc 238213214781, Int.ofNat 196830428089, Int.negSucc 199452819586, Int.ofNat 140622868562,
    Int.negSucc 123923241661, Int.ofNat 46635133149, Int.negSucc 8276722889, Int.negSucc 74335216429, Int.ofNat 122987752054, Int.negSucc 177576465953, Int.ofNat 208054842535, Int.negSucc 192195965580,
    Int.ofNat 174325251128, Int.negSucc 76378830251, Int.ofNat 14563940967, Int.ofNat 100546844981, Int.negSucc 146493401478, Int.ofNat 160809524291, Int.negSucc 129838134072, Int.ofNat 12668542084,
    Int.ofNat 53969087774, Int.negSucc 139141583644, Int.ofNat 125823910590, Int.negSucc 27827952571, Int.negSucc 36859225099, Int.ofNat 126873417004, Int.negSucc 87979921497, Int.negSucc 36385138210,
    Int.ofNat 70658146237, Int.negSucc 77761019970, Int.ofNat 8533540533, Int.ofNat 128975028195, Int.negSucc 51830677803, Int.negSucc 147279593356, Int.ofNat 9395592040, Int.ofNat 105931886276,
    Int.ofNat 45505788322, Int.negSucc 20511365768, Int.negSucc 27835873964, Int.negSucc 11017580685, Int.ofNat 93494668, Int.ofNat 1885254038, Int.ofNat 837628294, Int.ofNat 240537661,
    Int.ofNat 37315722, Int.ofNat 4416648, Int.ofNat 250762, Int.ofNat 8116, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8419210344, Int.ofNat 12086267424, Int.negSucc 25353593515, Int.ofNat 31327131730, Int.negSucc 49995505351, Int.ofNat 67760095860, Int.negSucc 86634785810, Int.ofNat 114294404619,
    Int.negSucc 124398790917, Int.ofNat 154489360293, Int.negSucc 143067530015, Int.ofNat 161762921706, Int.negSucc 117759031855, Int.ofNat 110259632889, Int.negSucc 37688973893, Int.ofNat 1868395318,
    Int.ofNat 66030362892, Int.negSucc 106705845344, Int.ofNat 115877666016, Int.negSucc 122730439049, Int.ofNat 50919577758, Int.negSucc 14058696535, Int.negSucc 68685135496, Int.ofNat 100239846962,
    Int.negSucc 78724928978, Int.ofNat 57614510000, Int.ofNat 44964929315, Int.negSucc 72046174840, Int.ofNat 65953012501, Int.negSucc 41694368126, Int.negSucc 66139654126, Int.ofNat 69335049613,
    Int.negSucc 7063729444, Int.negSucc 5619817603, Int.ofNat 77279298858, Int.negSucc 46890513751, Int.negSucc 129689077902, Int.ofNat 7831921207, Int.ofNat 104712411768, Int.ofNat 49508408170,
    Int.negSucc 19092740490, Int.negSucc 29739141088, Int.negSucc 12757704506, Int.negSucc 240013259, Int.ofNat 2084587905, Int.ofNat 978660546, Int.ofNat 292080113, Int.ofNat 46603735,
    Int.ofNat 5667212, Int.ofNat 329216, Int.ofNat 10893, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 59823956846, Int.negSucc 96071838155, Int.ofNat 119376272218, Int.negSucc 95088529690, Int.ofNat 116491212994, Int.negSucc 89725871637, Int.ofNat 105113900857, Int.negSucc 74004015990,
    Int.ofNat 77312417028, Int.negSucc 42174796444, Int.ofNat 28051529290, Int.ofNat 5215691411, Int.negSucc 36030349014, Int.ofNat 53725405523, Int.negSucc 88868163637, Int.ofNat 74351670129,
    Int.negSucc 91641471952, Int.ofNat 42653314343, Int.negSucc 26502131309, Int.negSucc 24461531923, Int.ofNat 60549867777, Int.negSucc 57942682468, Int.ofNat 74944291371, Int.negSucc 9474083005,
    Int.negSucc 10062651967, Int.ofNat 48503043396, Int.negSucc 69550939476, Int.ofNat 5658205174, Int.ofNat 1052226574, Int.negSucc 46550861571, Int.ofNat 59037773215, Int.ofNat 34286635078,
    Int.negSucc 18969534214, Int.ofNat 20759474366, Int.negSucc 43714693287, Int.negSucc 98445965307, Int.ofNat 13144752574, Int.ofNat 98098444563, Int.ofNat 48239242094, Int.negSucc 18144831599,
    Int.negSucc 30365792794, Int.negSucc 13836610011, Int.negSucc 523113277, Int.ofNat 2226029046, Int.ofNat 1095875939, Int.ofNat 339075598, Int.ofNat 55592586, Int.ofNat 6943618,
    Int.ofNat 412753, Int.ofNat 13966, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7858848585, Int.ofNat 6572246270, Int.negSucc 12692763726, Int.negSucc 1560409207, Int.negSucc 3619528857, Int.negSucc 17436095432, Int.ofNat 10948462809, Int.negSucc 38920572412,
    Int.ofNat 28416340014, Int.negSucc 59934985994, Int.ofNat 42544751387, Int.negSucc 69209266170, Int.ofNat 43906844506, Int.negSucc 53633638358, Int.ofNat 25434733791, Int.negSucc 9503963262,
    Int.negSucc 7093772304, Int.ofNat 42786156241, Int.negSucc 29758664915, Int.ofNat 60210812002, Int.negSucc 18283739337, Int.ofNat 16369332303, Int.ofNat 14285040463, Int.negSucc 45739129217,
    Int.ofNat 16860951511, Int.negSucc 39582323947, Int.negSucc 16727312578, Int.ofNat 31218666269, Int.negSucc 7215692082, Int.ofNat 40622533914, Int.ofNat 37957825720, Int.negSucc 32092029054,
    Int.negSucc 23776628475, Int.negSucc 37762022439, Int.negSucc 60346275562, Int.ofNat 22428735849, Int.ofNat 86940306529, Int.ofNat 42079036741, Int.negSucc 17875128236, Int.negSucc 29681597448,
    Int.negSucc 14090404042, Int.negSucc 699720562, Int.ofNat 2299417161, Int.ofNat 1176508858, Int.ofNat 376400117, Int.ofNat 63352018, Int.ofNat 8125169, Int.ofNat 494302,
    Int.ofNat 17108, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22413542100, Int.ofNat 25895370198, Int.negSucc 44895807552, Int.ofNat 27318529503, Int.negSucc 44293552853, Int.ofNat 29098414989, Int.negSucc 40668624915, Int.ofNat 29124242933,
    Int.negSucc 30660939925, Int.ofNat 24718289387, Int.negSucc 11689826212, Int.ofNat 14189211754, Int.ofNat 14475042832, Int.negSucc 573894022, Int.ofNat 37856033938, Int.negSucc 12566389980,
    Int.ofNat 41479484713, Int.negSucc 13396993392, Int.ofNat 14376229487, Int.negSucc 3351475675, Int.negSucc 27602166057, Int.ofNat 3499349252, Int.negSucc 40674975716, Int.negSucc 2933477530,
    Int.negSucc 661292830, Int.negSucc 3530134841, Int.ofNat 42244875438, Int.ofNat 19171569132, Int.ofNat 15606961084, Int.ofNat 14536514550, Int.negSucc 41771349141, Int.negSucc 46064739994,
    Int.negSucc 26184728620, Int.negSucc 22885786903, Int.ofNat 31528519394, Int.ofNat 72336351848, Int.ofNat 32363829876, Int.negSucc 18136864724, Int.negSucc 27789912805, Int.negSucc 13484004046,
    Int.negSucc 736642464, Int.ofNat 2300481455, Int.ofNat 1211302172, Int.ofNat 399596779, Int.ofNat 68978005, Int.ofNat 9081936, Int.ofNat 565546, Int.ofNat 20029,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10057774689, Int.ofNat 2647271589, Int.ofNat 19524131538, Int.ofNat 5641313866, Int.ofNat 17542143699, Int.ofNat 11457931538, Int.ofNat 13686242327, Int.ofNat 19243389064,
    Int.ofNat 7635628740, Int.ofNat 26604633121, Int.negSucc 86047634, Int.ofNat 29051131099, Int.negSucc 7580916998, Int.ofNat 21165521876, Int.negSucc 12038772526, Int.ofNat 1058639476,
    Int.negSucc 11721676879, Int.negSucc 23047987737, Int.negSucc 7917942807, Int.negSucc 31745243469, Int.negSucc 3085391305, Int.negSucc 9805062433, Int.ofNat 4406579710, Int.ofNat 27008300349,
    Int.ofNat 16651923475, Int.ofNat 32508241167, Int.ofNat 17946598644, Int.negSucc 10626753145, Int.negSucc 15454449494, Int.negSucc 43234725919, Int.negSucc 45047600731, Int.negSucc 9777863188,
    Int.ofNat 7497792415, Int.ofNat 36758504926, Int.ofNat 55651167576, Int.ofNat 21000179677, Int.negSucc 18510334022, Int.negSucc 24908041157, Int.negSucc 12118403822, Int.negSucc 632691862,
    Int.ofNat 2230644427, Int.ofNat 1196223764, Int.ofNat 405743039, Int.ofNat 71763894, Int.ofNat 9697781, Int.ofNat 618266, Int.ofNat 22413, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9107637971, Int.ofNat 980302448, Int.ofNat 17930993041, Int.negSucc 721534324, Int.ofNat 16771395199, Int.negSucc 4003134971, Int.ofNat 13863441714, Int.negSucc 8455706138,
    Int.ofNat 8026101735, Int.negSucc 13147785095, Int.negSucc 1463654381, Int.negSucc 16527060164, Int.negSucc 13391707547, Int.negSucc 16721131786, Int.negSucc 22984399739, Int.negSucc 12294746707,
    Int.negSucc 22314256792, Int.negSucc 3084565008, Int.negSucc 5842994054, Int.ofNat 9210792892, Int.ofNat 19512075294, Int.ofNat 19848102496, Int.ofNat 30841760687, Int.ofNat 19073706986,
    Int.ofNat 8611670466, Int.negSucc 2975955698, Int.negSucc 29627877587, Int.negSucc 33864515399, Int.negSucc 34182425785, Int.negSucc 27627238501, Int.ofNat 7482428100, Int.ofNat 26816214777,
    Int.ofNat 36226390294, Int.ofNat 38502524387, Int.ofNat 9964646194, Int.negSucc 18488187423, Int.negSucc 21334518356, Int.negSucc 10205422532, Int.negSucc 418146251, Int.ofNat 2096377726,
    Int.ofNat 1133213894, Int.ofNat 394051008, Int.ofNat 71345199, Int.ofNat 9893320, Int.ofNat 645882, Int.ofNat 23977, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9217129639, Int.negSucc 10069940605, Int.negSucc 18719108597, Int.negSucc 11460419670, Int.negSucc 19366326088, Int.negSucc 14001671397, Int.negSucc 19741905377, Int.negSucc 17006100386,
    Int.negSucc 18797825750, Int.negSucc 19012562733, Int.negSucc 15243665768, Int.negSucc 17645952049, Int.negSucc 8041567476, Int.negSucc 10295015802, Int.ofNat 2708680274, Int.ofNat 3685292850,
    Int.ofNat 14695804217, Int.ofNat 19637445890, Int.ofNat 22746078779, Int.ofNat 26426450270, Int.ofNat 19808694131, Int.ofNat 13108023625, Int.ofNat 1585908711, Int.negSucc 16131476422,
    Int.negSucc 24339260924, Int.negSucc 34702070188, Int.negSucc 33321223242, Int.negSucc 17138768268, Int.negSucc 4552826768, Int.ofNat 20722339993, Int.ofNat 34203409766, Int.ofNat 30256821098,
    Int.ofNat 22599529540, Int.ofNat 844838247, Int.negSucc 17680008986, Int.negSucc 17410865962, Int.negSucc 8018120648, Int.negSucc 144947859, Int.ofNat 1908400203, Int.ofNat 1029778494,
    Int.ofNat 366031918, Int.ofNat 67777392, Int.ofNat 9642619, Int.ofNat 644792, Int.ofNat 24522, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6430852721, Int.negSucc 11629718900, Int.negSucc 12396275932, Int.negSucc 10164704714, Int.negSucc 10821736830, Int.negSucc 7007261465, Int.negSucc 7652459533, Int.negSucc 1860210439,
    Int.negSucc 2297526653, Int.ofNat 5295171436, Int.ofNat 5449490096, Int.ofNat 13660044375, Int.ofNat 14552108566, Int.ofNat 21049069918, Int.ofNat 21798772923, Int.ofNat 23760189789,
    Int.ofNat 21883065413, Int.ofNat 17675702985, Int.ofNat 10214906093, Int.ofNat 1310061689, Int.negSucc 11144175775, Int.negSucc 19782681531, Int.negSucc 28988296002, Int.negSucc 31197458970,
    Int.negSucc 25496428828, Int.negSucc 18064477660, Int.ofNat 1628552803, Int.ofNat 14406783622, Int.ofNat 26695018871, Int.ofNat 31670026542, Int.ofNat 20886571663, Int.ofNat 9433526744,
    Int.negSucc 5451593639, Int.negSucc 15950892829, Int.negSucc 13479559641, Int.negSucc 5831919274, Int.ofNat 128577243, Int.ofNat 1680780379, Int.ofNat 897545075, Int.ofNat 325177759,
    Int.ofNat 61523914, Int.ofNat 8978803, Int.ofNat 615138, Int.ofNat 23977, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7378409545, Int.ofNat 11881897621, Int.ofNat 15445454318, Int.ofNat 13158006782, Int.ofNat 17372995126, Int.ofNat 15488563946, Int.ofNat 20060082987, Int.ofNat 18287168045,
    Int.ofNat 22528128254, Int.ofNat 20377017008, Int.ofNat 23171179569, Int.ofNat 19868342767, Int.ofNat 19908399360, Int.ofNat 14519715246, Int.ofNat 10965237232, Int.ofNat 3056703057,
    Int.negSucc 3506277118, Int.negSucc 12545846062, Int.negSucc 19448985155, Int.negSucc 25310806546, Int.negSucc 28403539987, Int.negSucc 25379107064, Int.negSucc 21449150134, Int.negSucc 8320732500,
    Int.ofNat 1441504866, Int.ofNat 15573163563, Int.ofNat 23842906549, Int.ofNat 25105982708, Int.ofNat 23043342172, Int.ofNat 10813950425, Int.negSucc 54011191, Int.negSucc 8762571489,
    Int.negSucc 13447329195, Int.negSucc 9841565663, Int.negSucc 3872839271, Int.ofNat 353023615, Int.ofNat 1429819312, Int.ofNat 750157488, Int.ofNat 276251940, Int.ofNat 53357971,
    Int.ofNat 7986914, Int.ofNat 560777, Int.ofNat 22413, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 8668899167, Int.ofNat 20417261708, Int.ofNat 17028600196, Int.ofNat 19675608299, Int.ofNat 15926864479, Int.ofNat 17822042325, Int.ofNat 13537267590, Int.ofNat 14194828618,
    Int.ofNat 9164636170, Int.ofNat 8070282456, Int.ofNat 2234936628, Int.negSucc 853852155, Int.negSucc 7083522565, Int.negSucc 11701960063, Int.negSucc 17045226245, Int.negSucc 21667188869,
    Int.negSucc 23835119745, Int.negSucc 26042014188, Int.negSucc 22544027832, Int.negSucc 20162013917, Int.negSucc 10554535148, Int.negSucc 3637203090, Int.ofNat 7916626220, Int.ofNat 15595512884,
    Int.ofNat 21134937465, Int.ofNat 23495946758, Int.ofNat 18263733656, Int.ofNat 12518028309, Int.ofNat 2342720707, Int.negSucc 5664793744, Int.negSucc 9533192138, Int.negSucc 10517942050,
    Int.negSucc 6720066193, Int.negSucc 2285184484, Int.ofNat 498391097, Int.ofNat 1172584630, Int.ofNat 601023679, Int.ofNat 224386343, Int.ofNat 44206635, Int.ofNat 6786140,
    Int.ofNat 488460, Int.ofNat 20029, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 983746535, Int.negSucc 3638571432, Int.negSucc 2799419640, Int.negSucc 5121697203, Int.negSucc 5280381979, Int.negSucc 8037581039, Int.negSucc 9295924649, Int.negSucc 12157707769,
    Int.negSucc 14430248272, Int.negSucc 16839751464, Int.negSucc 19682428067, Int.negSucc 20771614345, Int.negSucc 23255482297, Int.negSucc 21922250020, Int.negSucc 22733247329, Int.negSucc 18075547727,
    Int.negSucc 16043323217, Int.negSucc 8245838651, Int.negSucc 3304949503, Int.ofNat 5402091128, Int.ofNat 11335514718, Int.ofNat 16808216413, Int.ofNat 20149941856, Int.ofNat 18828355691,
    Int.ofNat 16736825189, Int.ofNat 9603758776, Int.ofNat 3384328648, Int.negSucc 3261172936, Int.negSucc 7904065579, Int.negSucc 8554608052, Int.negSucc 7578389892, Int.negSucc 4238504528,
    Int.negSucc 1123500746, Int.ofNat 557300043, Int.ofNat 925145092, Int.ofNat 461413751, Int.ofNat 174218490, Int.ofNat 34980326, Int.ofNat 5506492, Int.ofNat 406468,
    Int.ofNat 17108, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9524041907, Int.negSucc 20190910295, Int.negSucc 19233525244, Int.negSucc 20654586264, Int.negSucc 19647706561, Int.negSucc 21269450144, Int.negSucc 19854288224, Int.negSucc 21393132409,
    Int.negSucc 19121469099, Int.negSucc 20080156648, Int.negSucc 16514202816, Int.negSucc 16270285367, Int.negSucc 11202378859, Int.negSucc 9266788997, Int.negSucc 3063215914, Int.ofNat 489809324,
    Int.ofNat 6568717838, Int.ofNat 10693272843, Int.ofNat 14576186614, Int.ofNat 17310844583, Int.ofNat 17055028799, Int.ofNat 16502423012, Int.ofNat 11996834899, Int.ofNat 8037937525,
    Int.ofNat 2093389906, Int.negSucc 2637504698, Int.negSucc 5862640467, Int.negSucc 7733605675, Int.negSucc 6683599837, Int.negSucc 4981894555, Int.negSucc 2418573245, Int.negSucc 365835568,
    Int.ofNat 541412676, Int.ofNat 700791765, Int.ofNat 339254786, Int.ofNat 129263101, Int.ofNat 26430314, Int.ofNat 4266182, Int.ofNat 323071, Int.ofNat 13966,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7200153709, Int.negSucc 12420387638, Int.negSucc 13956049933, Int.negSucc 11527982456, Int.negSucc 12535931433, Int.negSucc 9602431163, Int.negSucc 9916681924, Int.negSucc 6437426531,
    Int.negSucc 5866184704, Int.negSucc 1926428999, Int.negSucc 375886915, Int.ofNat 3680856941, Int.ofNat 6025690872, Int.ofNat 9501393422, Int.ofNat 12015329801, Int.ofNat 13923786000,
    Int.ofNat 15565506392, Int.ofNat 15008453477, Int.ofNat 14719102060, Int.ofNat 11569402844, Int.ofNat 9039176445, Int.ofNat 4531667154, Int.ofNat 855093431, Int.negSucc 2696907850,
    Int.negSucc 5356135808, Int.negSucc 6129885090, Int.negSucc 6236138459, Int.negSucc 4628496387, Int.negSucc 2940159978, Int.negSucc 1197893819, Int.ofNat 60057129, Int.ofNat 473710312,
    Int.ofNat 508664555, Int.ofNat 238746457, Int.ofNat 91619524, Int.ofNat 19063137, Int.ofNat 3154985, Int.ofNat 245209, Int.ofNat 10893, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1652499045, Int.ofNat 2605665059, Int.ofNat 3765578557, Int.ofNat 3602124815, Int.ofNat 5107927178, Int.ofNat 5511094571, Int.ofNat 7186437364, Int.ofNat 8105728146,
    Int.ofNat 9677927818, Int.ofNat 10923357873, Int.ofNat 12005512207, Int.ofNat 13201008698, Int.ofNat 13336382899, Int.ofNat 13946506682, Int.ofNat 12762330655, Int.ofNat 12262071375,
    Int.ofNat 9733164557, Int.ofNat 7930330401, Int.ofNat 4631600738, Int.ofNat 1991276818, Int.negSucc 927378573, Int.negSucc 3288828577, Int.negSucc 4646757087, Int.negSucc 5578221765,
    Int.negSucc 5047460990, Int.negSucc 4328085880, Int.negSucc 2843586258, Int.negSucc 1508361041, Int.negSucc 460891923, Int.ofNat 247515095, Int.ofNat 379989906, Int.ofNat 353139795,
    Int.ofNat 160704215, Int.ofNat 62009649, Int.ofNat 13120439, Int.ofNat 2226424, Int.ofNat 177670, Int.ofNat 8116, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5816148197, Int.ofNat 11406675881, Int.ofNat 11761159364, Int.ofNat 11598773769, Int.ofNat 12071675258, Int.ofNat 11841727173, Int.ofNat 12336894325, Int.ofNat 11859977924,
    Int.ofNat 12194949893, Int.ofNat 11278596712, Int.ofNat 11212377139, Int.ofNat 9720020700, Int.ofNat 9031780546, Int.ofNat 6984803701, Int.ofNat 5607251632, Int.ofNat 3282392376,
    Int.ofNat 1441753565, Int.negSucc 622904022, Int.negSucc 2376443813, Int.negSucc 3564828562, Int.negSucc 4565034709, Int.negSucc 4549996110, Int.negSucc 4445250453, Int.negSucc 3506781986,
    Int.negSucc 2606604082, Int.negSucc 1527094779, Int.negSucc 620006070, Int.negSucc 72936432, Int.ofNat 286830810, Int.ofNat 282268678, Int.ofNat 234104499, Int.ofNat 103387520,
    Int.ofNat 40057688, Int.ofNat 8613674, Int.ofNat 1498671, Int.ofNat 122851, Int.ofNat 5775, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4404518786, Int.ofNat 9226805631, Int.ofNat 8644736028, Int.ofNat 8884581237, Int.ofNat 8119555828, Int.ofNat 8132106046, Int.ofNat 7151503249, Int.ofNat 6865611391,
    Int.ofNat 5654859550, Int.ofNat 5012540506, Int.ofNat 3616956899, Int.ofNat 2627498507, Int.ofNat 1190183158, Int.negSucc 13920967, Int.negSucc 1246477761, Int.negSucc 2391492773,
    Int.negSucc 3130882314, Int.negSucc 3871395229, Int.negSucc 3925945492, Int.negSucc 4016168261, Int.negSucc 3447388559, Int.negSucc 2931925044, Int.negSucc 2093026378, Int.negSucc 1340043066,
    Int.negSucc 686157745, Int.negSucc 143920030, Int.ofNat 91455101, Int.ofNat 250397621, Int.ofNat 195358680, Int.ofNat 147964753, Int.ofNat 63518441, Int.ofNat 24685233,
    Int.ofNat 5391546, Int.ofNat 961839, Int.ofNat 81032, Int.ofNat 3922, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1626096302, Int.ofNat 3211409713, Int.ofNat 3070246677, Int.ofNat 2875038142, Int.ofNat 2526305050, Int.ofNat 2208474273, Int.ofNat 1636785935, Int.ofNat 1242416892,
    Int.ofNat 461538813, Int.ofNat 62558362, Int.negSucc 860873489, Int.negSucc 1163136161, Int.negSucc 2095202600, Int.negSucc 2186185558, Int.negSucc 2941529981, Int.negSucc 2736305804,
    Int.negSucc 3139912271, Int.negSucc 2642035236, Int.negSucc 2624024226, Int.negSucc 1962330939, Int.negSucc 1627069970, Int.negSucc 1019692088, Int.negSucc 609919786, Int.negSucc 243858418,
    Int.ofNat 15542625, Int.ofNat 110025354, Int.ofNat 168163932, Int.ofNat 119123673, Int.ofNat 85587613, Int.ofNat 36432183, Int.ofNat 14330936, Int.ofNat 3199450,
    Int.ofNat 587349, Int.ofNat 50961, Int.ofNat 2542, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r2_e0_M : List (List Int) := c2_LHB_6_r2_e0_p0 ++ c2_LHB_6_r2_e0_p1 ++ c2_LHB_6_r2_e0_p2 ++ c2_LHB_6_r2_e0_p3 ++ c2_LHB_6_r2_e0_p4 ++ c2_LHB_6_r2_e0_p5 ++ c2_LHB_6_r2_e0_p6
private def c2_LHB_6_r2_e0 : List (List Int) × Nat := (c2_LHB_6_r2_e0_M, 130338386852097584)
private def c2_LHB_6_r2 : List (List (List Int) × Nat) := [c2_LHB_6_r2_e0]

private def c2_LHB_6_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 25362992673318815, Int.ofNat 76911402511244521, Int.negSucc 128621699916516083, Int.ofNat 152801211189978326, Int.negSucc 122181513920682242, Int.ofNat 56954271260396804, Int.ofNat 531829086554608, Int.negSucc 24550465081413637,
    Int.ofNat 19631869366332703, Int.negSucc 5356059444920746, Int.negSucc 3902180633863508, Int.ofNat 5617828629769199, Int.negSucc 3657478035073734, Int.ofNat 1576221795683960, Int.negSucc 486570834937628, Int.ofNat 111160754227509,
    Int.negSucc 18371775869712, Int.ofNat 1075874763655, Int.ofNat 668057821265, Int.negSucc 145802946401, Int.negSucc 145123606433, Int.ofNat 102678832313, Int.ofNat 16602990163, Int.negSucc 55027397251,
    Int.ofNat 6478097598, Int.ofNat 25893147519, Int.negSucc 15393786087, Int.negSucc 2406583070, Int.ofNat 12892286721, Int.negSucc 4744609605, Int.ofNat 1670273505, Int.ofNat 4039834041,
    Int.negSucc 3274406446, Int.ofNat 2506410514, Int.negSucc 1584725865, Int.negSucc 4834775019, Int.ofNat 3369593031, Int.negSucc 1042986556, Int.negSucc 5850308621, Int.ofNat 3472024383,
    Int.ofNat 4419832529, Int.negSucc 3483346657, Int.negSucc 358250544, Int.ofNat 5150008613, Int.negSucc 560384807, Int.negSucc 5403167427, Int.ofNat 167507617, Int.ofNat 5298580566,
    Int.ofNat 1323431866, Int.negSucc 4836291466, Int.negSucc 4771188059, Int.negSucc 78950995, Int.ofNat 3337747451, Int.ofNat 3166936371, Int.ofNat 1182579237, Int.negSucc 375969690,
    Int.negSucc 848698826, Int.negSucc 656656965, Int.negSucc 333312478, Int.negSucc 118136031, Int.negSucc 25352885, Int.ofNat 1615868, Int.ofNat 4400457, Int.ofNat 2577467,
    Int.ofNat 1014134, Int.ofNat 330230, Int.ofNat 88792, Int.ofNat 21238, Int.ofNat 4361, Int.ofNat 814, Int.ofNat 131, Int.ofNat 19,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 130395407549861325, Int.negSucc 286315695340387323, Int.ofNat 325616854274774895, Int.negSucc 308872445682145773, Int.ofNat 210884712338967001, Int.negSucc 77279921953174383, Int.negSucc 21989239578640623, Int.ofNat 53646289826186977,
    Int.negSucc 35830451758820676, Int.ofNat 6781041571332938, Int.ofNat 9497899399680345, Int.negSucc 11229442070219026, Int.ofNat 6815117589125058, Int.negSucc 2783726823294061, Int.ofNat 813237719341673, Int.negSucc 174141252063110,
    Int.ofNat 25996549751225, Int.negSucc 383290601056, Int.negSucc 1449076544032, Int.ofNat 203125006561, Int.ofNat 325170991392, Int.negSucc 220102882471, Int.negSucc 40594547579, Int.ofNat 109493589801,
    Int.negSucc 27473703811, Int.negSucc 30625676222, Int.ofNat 15038888926, Int.ofNat 13939238632, Int.negSucc 4583033124, Int.negSucc 5791680689, Int.ofNat 19144928882, Int.negSucc 928125360,
    Int.negSucc 12208723296, Int.ofNat 12950408722, Int.negSucc 3323833876, Int.negSucc 14377851811, Int.ofNat 8661700677, Int.negSucc 149137354, Int.negSucc 13288721512, Int.ofNat 6552332857,
    Int.ofNat 9603389469, Int.negSucc 7008934982, Int.negSucc 896822649, Int.ofNat 10289011106, Int.negSucc 1106517818, Int.negSucc 10844762530, Int.ofNat 450748608, Int.ofNat 10601128800,
    Int.ofNat 2527496968, Int.negSucc 9684089620, Int.negSucc 9544274628, Int.negSucc 61930064, Int.ofNat 6717833017, Int.ofNat 6297028554, Int.ofNat 2340607918, Int.negSucc 771199270,
    Int.negSucc 1701145748, Int.negSucc 1308343543, Int.negSucc 661337354, Int.negSucc 234643816, Int.negSucc 48946637, Int.ofNat 3031395, Int.ofNat 9014078, Int.ofNat 5047127,
    Int.ofNat 2038187, Int.ofNat 645207, Int.ofNat 177409, Int.ofNat 41344, Int.ofNat 8681, Int.ofNat 1578, Int.ofNat 261, Int.ofNat 37,
    Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 233398549322079877, Int.ofNat 439266312512350436, Int.negSucc 355689958853524422, Int.ofNat 224820870425528829, Int.negSucc 80643296012088029, Int.negSucc 28326375449144181, Int.ofNat 71873974213499818, Int.negSucc 58512716579958173,
    Int.ofNat 22748825259828674, Int.ofNat 4590636923202336, Int.negSucc 13601235610975399, Int.ofNat 10703387366930205, Int.negSucc 5233735723312434, Int.ofNat 1741245580611077, Int.negSucc 391049296634199, Int.ofNat 54929477967237,
    Int.negSucc 1263196623685, Int.negSucc 3317128118127, Int.ofNat 1537014900050, Int.negSucc 19244949316, Int.negSucc 357418179641, Int.ofNat 155120318383, Int.ofNat 77506225949, Int.negSucc 108033426125,
    Int.negSucc 5463789035, Int.ofNat 56937053153, Int.negSucc 25182599448, Int.negSucc 8361906500, Int.ofNat 24542223957, Int.negSucc 7078876090, Int.ofNat 3079154456, Int.ofNat 6375863424,
    Int.negSucc 5585565541, Int.ofNat 5448894293, Int.negSucc 4345162024, Int.negSucc 9267766286, Int.ofNat 7319015284, Int.negSucc 2774109358, Int.negSucc 11585540439, Int.ofNat 7591329270,
    Int.ofNat 8509370220, Int.negSucc 7245821560, Int.negSucc 303901527, Int.ofNat 10299665556, Int.negSucc 1601705869, Int.negSucc 10769473788, Int.ofNat 802151903, Int.ofNat 10636345136,
    Int.ofNat 2223932635, Int.negSucc 9916548306, Int.negSucc 9347783354, Int.ofNat 161830250, Int.ofNat 6795228413, Int.ofNat 6250021541, Int.ofNat 2234591001, Int.negSucc 825047585,
    Int.negSucc 1706556831, Int.negSucc 1294913156, Int.negSucc 648170515, Int.negSucc 225952364, Int.negSucc 46774994, Int.ofNat 4156569, Int.ofNat 8834918, Int.ofNat 5040979,
    Int.ofNat 1960935, Int.ofNat 631678, Int.ofNat 168649, Int.ofNat 39961, Int.ofNat 8154, Int.ofNat 1507, Int.ofNat 242, Int.ofNat 35,
    Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 146618496000550522, Int.negSucc 238437783458342718, Int.ofNat 102395250165034741, Int.ofNat 46955769113718442, Int.negSucc 142695453896314213, Int.ofNat 156465358152116115, Int.negSucc 107892726184438221, Int.ofNat 42004440977458815,
    Int.ofNat 4348219277701246, Int.negSucc 20638401198645581, Int.ofNat 17128598876047088, Int.negSucc 8415126753702752, Int.ofNat 2493361795710242, Int.negSucc 254985790996086, Int.negSucc 130208104465920, Int.ofNat 71207998426773,
    Int.negSucc 20405044005519, Int.ofNat 5579742019160, Int.negSucc 1100328606750, Int.negSucc 368356949508, Int.ofNat 418496748322, Int.negSucc 107733478284, Int.negSucc 120779394724, Int.ofNat 96650045557,
    Int.ofNat 11567590331, Int.negSucc 38142691585, Int.ofNat 1899420855, Int.ofNat 23012959371, Int.negSucc 3203216095, Int.negSucc 10422341342, Int.ofNat 20751795388, Int.negSucc 62841990,
    Int.negSucc 13258874002, Int.ofNat 12627099416, Int.negSucc 3446652457, Int.negSucc 13779848937, Int.ofNat 8623009533, Int.negSucc 993802924, Int.negSucc 12585474214, Int.ofNat 7450814712,
    Int.ofNat 8820897997, Int.negSucc 7374680278, Int.negSucc 56173132, Int.ofNat 10198818287, Int.negSucc 2062113792, Int.negSucc 10721366412, Int.ofNat 1379643610, Int.ofNat 10652696757,
    Int.ofNat 1665872228, Int.negSucc 10148596653, Int.negSucc 9134164678, Int.ofNat 567926622, Int.ofNat 6949341312, Int.ofNat 6122730470, Int.ofNat 2078115995, Int.negSucc 913062766,
    Int.negSucc 1717157939, Int.negSucc 1271039774, Int.negSucc 624500720, Int.negSucc 214384082, Int.negSucc 41371967, Int.ofNat 4841477, Int.ofNat 9022867, Int.ofNat 4833749,
    Int.ofNat 1898835, Int.ofNat 591269, Int.ofNat 159448, Int.ofNat 36674, Int.ofNat 7553, Int.ofNat 1355, Int.ofNat 220, Int.ofNat 31,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 113131940766167349, Int.negSucc 260871426923324053, Int.ofNat 331096029356927252, Int.negSucc 366112728838321862, Int.ofNat 319159647792922604, Int.negSucc 203726019339816317, Int.ofNat 76439125847723549, Int.ofNat 10248936968039521,
    Int.negSucc 40863347676850383, Int.ofNat 33651352751245223, Int.negSucc 15731350264992224, Int.ofNat 3327849465533529, Int.ofNat 1061221908811343, Int.negSucc 1222233388150469, Int.ofNat 525143602533937, Int.negSucc 135153216399173,
    Int.ofNat 25090920150820, Int.negSucc 4573156437237, Int.ofNat 49682923553, Int.ofNat 772282708890, Int.negSucc 389900978942, Int.negSucc 39257665164, Int.ofNat 182890179952, Int.negSucc 75780406870,
    Int.negSucc 60096769398, Int.ofNat 62118408983, Int.negSucc 5146068139, Int.negSucc 16349913327, Int.ofNat 18431757912, Int.ofNat 115818232, Int.ofNat 3302045848, Int.ofNat 842599487,
    Int.negSucc 2978139944, Int.ofNat 6999151773, Int.negSucc 7761886208, Int.negSucc 8153117010, Int.ofNat 8958757567, Int.negSucc 4733186780, Int.negSucc 11127105917, Int.ofNat 9403626890,
    Int.ofNat 7438383423, Int.negSucc 7961089830, Int.ofNat 946865178, Int.ofNat 10173077747, Int.negSucc 3026788944, Int.negSucc 10533516853, Int.ofNat 2197214979, Int.ofNat 10639387716,
    Int.ofNat 923930977, Int.negSucc 10569834408, Int.negSucc 8699003871, Int.ofNat 1109954656, Int.ofNat 7108093323, Int.ofNat 5970630216, Int.ofNat 1844893257, Int.negSucc 1030861245,
    Int.negSucc 1724504883, Int.negSucc 1236971045, Int.negSucc 593703985, Int.negSucc 196484800, Int.negSucc 35899477, Int.ofNat 6562704, Int.ofNat 8839895, Int.ofNat 4692927,
    Int.ofNat 1766237, Int.ofNat 551003, Int.ofNat 144032, Int.ofNat 33167, Int.ofNat 6638, Int.ofNat 1190, Int.ofNat 187, Int.ofNat 26,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 305959176870747976, Int.ofNat 604177211428161927, Int.negSucc 562100440260850293, Int.ofNat 454601596396662085, Int.negSucc 284760216308994080, Int.ofNat 103065571182339594, Int.ofNat 27700946712998813, Int.negSucc 78475852098908984,
    Int.ofNat 66926191534857768, Int.negSucc 32896811887134860, Int.ofNat 6541616776196631, Int.ofNat 3932446302997936, Int.negSucc 4337440198330756, Int.ofNat 2098683075323971, Int.negSucc 611558972376757, Int.ofNat 109246873393531,
    Int.negSucc 14156424092872, Int.ofNat 1741843553634, Int.ofNat 1210947691596, Int.negSucc 1115688228890, Int.ofNat 274156801230, Int.ofNat 171663719948, Int.negSucc 215883651493, Int.ofNat 23082209927,
    Int.ofNat 83696762568, Int.negSucc 33107360723, Int.negSucc 28522891592, Int.ofNat 34989257175, Int.ofNat 3459323390, Int.negSucc 18573536954, Int.ofNat 21340667496, Int.ofNat 2263252018,
    Int.negSucc 14111216967, Int.ofNat 10946711990, Int.negSucc 3811552997, Int.negSucc 11816139846, Int.ofNat 8168593449, Int.negSucc 2895435905, Int.negSucc 10739348114, Int.ofNat 9116470710,
    Int.ofNat 6980020455, Int.negSucc 7884088433, Int.ofNat 1688722899, Int.ofNat 9770053725, Int.negSucc 3940970317, Int.negSucc 10223911471, Int.ofNat 3215290299, Int.ofNat 10526378375,
    Int.negSucc 110140645, Int.negSucc 10918060511, Int.negSucc 8186304323, Int.ofNat 1800243353, Int.ofNat 7317495355, Int.ofNat 5721773664, Int.ofNat 1558942559, Int.negSucc 1169749808,
    Int.negSucc 1730397441, Int.negSucc 1191449974, Int.negSucc 552833757, Int.negSucc 176813000, Int.negSucc 28019340, Int.ofNat 7754793, Int.ofNat 8866853, Int.ofNat 4394241,
    Int.ofNat 1637368, Int.ofNat 493639, Int.ofNat 128029, Int.ofNat 28680, Int.ofNat 5679, Int.ofNat 993, Int.ofNat 153, Int.ofNat 21,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 261774980902134736, Int.negSucc 490082497452177087, Int.ofNat 389002921815816048, Int.negSucc 231014489781557726, Int.ofNat 55710404507997892, Int.ofNat 78994850089232244, Int.negSucc 133708492177034144, Int.ofNat 114078379809754740,
    Int.negSucc 60481133856474175, Int.ofNat 14030712737913129, Int.ofNat 7856135763224402, Int.negSucc 10373962257144762, Int.ofNat 5837621575594359, Int.negSucc 1979975143940389, Int.ofNat 386824706421292, Int.negSucc 34241608528999,
    Int.ofNat 3011675291074, Int.ofNat 269478441523, Int.negSucc 2323197444614, Int.ofNat 1154377301446, Int.ofNat 18913496691, Int.negSucc 376839112904, Int.ofNat 232491832846, Int.ofNat 44244891209,
    Int.negSucc 129035982316, Int.ofNat 36744445273, Int.ofNat 31936811249, Int.negSucc 18599293795, Int.ofNat 2055662351, Int.ofNat 10401459652, Int.ofNat 6953209660, Int.negSucc 8952909493,
    Int.ofNat 79528541, Int.ofNat 10117319351, Int.negSucc 12750924414, Int.negSucc 6629888673, Int.ofNat 11184951826, Int.negSucc 7526290011, Int.negSucc 9960550946, Int.ofNat 11892142160,
    Int.ofNat 5426823339, Int.negSucc 8701007042, Int.ofNat 3019287139, Int.ofNat 9539072038, Int.negSucc 5286195487, Int.negSucc 9728536784, Int.ofNat 4448969438, Int.ofNat 10259909553,
    Int.negSucc 1306187392, Int.negSucc 11378447827, Int.negSucc 7419880418, Int.ofNat 2631443605, Int.ofNat 7472847138, Int.ofNat 5421758400, Int.ofNat 1209370115, Int.negSucc 1327705738,
    Int.negSucc 1724631995, Int.negSucc 1133090936, Int.negSucc 506590248, Int.negSucc 152321983, Int.negSucc 20642950, Int.ofNat 9477836, Int.ofNat 8580221, Int.ofNat 4107073,
    Int.ofNat 1467870, Int.ofNat 434438, Int.ofNat 109645, Int.ofNat 24052, Int.ofNat 4659, Int.ofNat 792, Int.ofNat 120, Int.ofNat 15,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59883943835181793, Int.ofNat 90830655960423624, Int.negSucc 12420535935571007, Int.negSucc 88392217775869461, Int.ofNat 169669346535490587, Int.negSucc 194872823188159504, Int.ofNat 157751733890867033, Int.negSucc 86663511007573402,
    Int.ofNat 21791789132507213, Int.ofNat 13037449048780065, Int.negSucc 19397438472507401, Int.ofNat 12393728279174423, Int.negSucc 4828601791635877, Int.ofNat 1067805355698856, Int.negSucc 68783651967115, Int.negSucc 11470136128373,
    Int.negSucc 3854836143496, Int.negSucc 1681651443475, Int.ofNat 3292948331395, Int.negSucc 832118977884, Int.negSucc 413113029659, Int.ofNat 487096907792, Int.negSucc 158518850354, Int.negSucc 154872351191,
    Int.ofNat 141083416980, Int.ofNat 19383840519, Int.negSucc 70029605670, Int.ofNat 34229779037, Int.ofNat 19433779581, Int.negSucc 25210619491, Int.ofNat 15951722746, Int.ofNat 5932202752,
    Int.negSucc 11911840397, Int.ofNat 6355377296, Int.negSucc 4948451954, Int.negSucc 7183033341, Int.ofNat 6759288256, Int.negSucc 6146934990, Int.negSucc 7064412251, Int.ofNat 11207162987,
    Int.ofNat 3687723514, Int.negSucc 8071438139, Int.ofNat 4337660991, Int.ofNat 8528311731, Int.negSucc 6564498377, Int.negSucc 8878420497, Int.ofNat 5809628965, Int.ofNat 9765690121,
    Int.negSucc 2822652633, Int.negSucc 11642110478, Int.negSucc 6486578667, Int.ofNat 3538838553, Int.ofNat 7630017017, Int.ofNat 5008786038, Int.ofNat 809051944, Int.negSucc 1485548492,
    Int.negSucc 1707493491, Int.negSucc 1063109961, Int.negSucc 451603864, Int.negSucc 127740414, Int.negSucc 12094701, Int.ofNat 10611907, Int.ofNat 8303340, Int.ofNat 3730819,
    Int.ofNat 1290253, Int.ofNat 371051, Int.ofNat 90711, Int.ofNat 19523, Int.ofNat 3635, Int.ofNat 610, Int.ofNat 87, Int.ofNat 10,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 99975228872651849, Int.ofNat 209307671951634721, Int.negSucc 229898458278087181, Int.ofNat 242064815467441152, Int.negSucc 224168694322579396, Int.ofNat 168446167543301619, Int.negSucc 90243921680352148, Int.ofNat 19188500652122197,
    Int.ofNat 21824436682328842, Int.negSucc 30551045169293354, Int.ofNat 21077876898714975, Int.negSucc 9157233096155616, Int.ofNat 2275662517084258, Int.negSucc 116438903431830, Int.negSucc 77774632385556, Int.negSucc 6833574277904,
    Int.ofNat 8389044362436, Int.ofNat 5487556504557, Int.negSucc 3781822860838, Int.negSucc 73293853869, Int.ofNat 851065578264, Int.negSucc 544432057167, Int.ofNat 37384574830, Int.ofNat 247815933321,
    Int.negSucc 129899832395, Int.negSucc 51108364505, Int.ofNat 67368479665, Int.ofNat 3134307954, Int.negSucc 25723058874, Int.ofNat 16922379496, Int.ofNat 17421178817, Int.negSucc 20921115413,
    Int.ofNat 965668864, Int.ofNat 14452740189, Int.negSucc 17262358553, Int.negSucc 5167529381, Int.ofNat 12700000911, Int.negSucc 10121199519, Int.negSucc 7426935632, Int.ofNat 13979756487,
    Int.ofNat 2289256405, Int.negSucc 8680442244, Int.ofNat 5703644151, Int.ofNat 7786751518, Int.negSucc 8017028835, Int.negSucc 7792497905, Int.ofNat 7269742003, Int.ofNat 8939022553,
    Int.negSucc 4415637731, Int.negSucc 11876436093, Int.negSucc 5289665086, Int.ofNat 4567287685, Int.ofNat 7654770742, Int.ofNat 4514272333, Int.ofNat 372186712, Int.negSucc 1644677491,
    Int.negSucc 1669811262, Int.negSucc 978319972, Int.negSucc 394254604, Int.negSucc 100618132, Int.negSucc 4637293, Int.ofNat 11691217, Int.ofNat 7822725, Int.ofNat 3315471,
    Int.ofNat 1108089, Int.ofNat 304912, Int.ofNat 73263, Int.ofNat 14978, Int.ofNat 2768, Int.ofNat 434, Int.ofNat 62, Int.ofNat 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 119512488836155875, Int.negSucc 234007407829684049, Int.ofNat 216219368770581895, Int.negSucc 180102466216221794, Int.ofNat 124185579418318865, Int.negSucc 57560685059768096, Int.negSucc 1390024761997991, Int.ofNat 35777161966340567,
    Int.negSucc 41695050413123199, Int.ofNat 29413162102362940, Int.negSucc 13750981203937393, Int.ofNat 3740007359144611, Int.negSucc 149008550320721, Int.negSucc 228194385364760, Int.ofNat 3729616227017, Int.ofNat 38791561998774,
    Int.ofNat 1369112607113, Int.negSucc 10820382339458, Int.ofNat 2254326056935, Int.ofNat 1419743113515, Int.negSucc 1061512537013, Int.ofNat 378710616099, Int.ofNat 185607333138, Int.negSucc 345745395956,
    Int.ofNat 73414703301, Int.ofNat 127586117203, Int.negSucc 83258978576, Int.ofNat 1346416719, Int.ofNat 38907152689, Int.negSucc 19062373878, Int.ofNat 359269564, Int.ofNat 7730054850,
    Int.negSucc 2769738605, Int.negSucc 1685253120, Int.negSucc 8019749873, Int.ofNat 1066255264, Int.ofNat 4178504695, Int.negSucc 10689447967, Int.negSucc 1149785672, Int.ofNat 13015921555,
    Int.negSucc 1165044435, Int.negSucc 7247390387, Int.ofNat 7553381196, Int.ofNat 5887631946, Int.negSucc 9393974989, Int.negSucc 6107221562, Int.ofNat 8694255266, Int.ofNat 7746957819,
    Int.negSucc 6292075865, Int.negSucc 11753301852, Int.negSucc 3835209834, Int.ofNat 5548082641, Int.ofNat 7608527004, Int.ofNat 3907422168, Int.negSucc 101849016, Int.negSucc 1777254092,
    Int.negSucc 1609959780, Int.negSucc 884278335, Int.negSucc 330982027, Int.negSucc 75315270, Int.ofNat 2581276, Int.ofNat 12243255, Int.ofNat 7179090, Int.ofNat 2895274,
    Int.ofNat 911695, Int.ofNat 246567, Int.ofNat 55599, Int.ofNat 11329, Int.ofNat 1933, Int.ofNat 306, Int.ofNat 39, Int.ofNat 4,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 51998117538919019, Int.ofNat 96453642994959474, Int.negSucc 74363652611606306, Int.ofNat 40365215296434880, Int.negSucc 1163108181517610, Int.negSucc 32522497246605354, Int.ofNat 50326970642984659, Int.negSucc 48762422032146792,
    Int.ofNat 33834173804248612, Int.negSucc 16458450044369453, Int.ofNat 4733933338123057, Int.negSucc 103128006602921, Int.negSucc 436968898899834, Int.ofNat 29816346800146, Int.ofNat 95219012114085, Int.negSucc 18459225669258,
    Int.negSucc 22451874882241, Int.ofNat 10135467632028, Int.ofNat 1894316192551, Int.negSucc 2363480517152, Int.ofNat 814050465755, Int.negSucc 113406161784, Int.negSucc 383960889896, Int.ofNat 338996928132,
    Int.ofNat 47804091567, Int.negSucc 166744986563, Int.ofNat 46647918047, Int.ofNat 57129542230, Int.negSucc 49038267882, Int.ofNat 7895886731, Int.ofNat 33114292763, Int.negSucc 27444085297,
    Int.negSucc 3380685756, Int.ofNat 17035906830, Int.negSucc 17421260726, Int.negSucc 3939130503, Int.ofNat 11052097714, Int.negSucc 10826563825, Int.negSucc 2663657282, Int.ofNat 13911017320,
    Int.negSucc 1889338408, Int.negSucc 6795100471, Int.ofNat 8359842511, Int.ofNat 4252587751, Int.negSucc 10392172247, Int.negSucc 4166147986, Int.ofNat 9942994768, Int.ofNat 6028798057,
    Int.negSucc 8044356317, Int.negSucc 11388704539, Int.negSucc 2178635690, Int.ofNat 6578600835, Int.ofNat 7353612444, Int.ofNat 3198997554, Int.negSucc 568012537, Int.negSucc 1887064499,
    Int.negSucc 1524590326, Int.negSucc 776122227, Int.negSucc 269470518, Int.negSucc 50281341, Int.ofNat 8382573, Int.ofNat 12243448, Int.ofNat 6493588, Int.ofNat 2410121,
    Int.ofNat 743507, Int.ofNat 186246, Int.ofNat 41982, Int.ofNat 7796, Int.ofNat 1352, Int.ofNat 189, Int.ofNat 25, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9342079225550135, Int.ofNat 22360157041701425, Int.negSucc 32182022783935230, Int.ofNat 44575691925741612, Int.negSucc 54177653903196167, Int.ofNat 55765186455536899, Int.negSucc 47283649824015883, Int.ofNat 31747946017024103,
    Int.negSucc 15650825915826755, Int.ofNat 4592779038117408, Int.ofNat 45292803623046, Int.negSucc 592656219346121, Int.ofNat 40020693276601, Int.ofNat 169855930059802, Int.negSucc 54631436719422, Int.negSucc 37133705671126,
    Int.ofNat 27062911327309, Int.ofNat 701695322559, Int.negSucc 5620003330743, Int.ofNat 1688370211201, Int.negSucc 203369528018, Int.negSucc 204751753138, Int.ofNat 569715792985, Int.negSucc 269453618706,
    Int.negSucc 178310427176, Int.ofNat 192578444711, Int.negSucc 6665254925, Int.negSucc 55434706264, Int.ofNat 37049485437, Int.ofNat 10491536199, Int.negSucc 21147186463, Int.ofNat 495707668,
    Int.ofNat 14512786316, Int.negSucc 10221341422, Int.negSucc 13999475453, Int.ofNat 11574798655, Int.ofNat 1109535880, Int.negSucc 15213803333, Int.ofNat 6238418841, Int.ofNat 13299928351,
    Int.negSucc 6733294402, Int.negSucc 4681795693, Int.ofNat 10292534006, Int.ofNat 1471772183, Int.negSucc 11304397967, Int.negSucc 1547067499, Int.ofNat 10868346882, Int.ofNat 3896511868,
    Int.negSucc 9904911570, Int.negSucc 10523117996, Int.negSucc 225210529, Int.ofNat 7387840553, Int.ofNat 6942359921, Int.ofNat 2414755759, Int.negSucc 1039873704, Int.negSucc 1945544207,
    Int.negSucc 1409391947, Int.negSucc 664754327, Int.negSucc 206525523, Int.negSucc 28620020, Int.ofNat 12698757, Int.ofNat 11953380, Int.ofNat 5557415, Int.ofNat 2000782,
    Int.ofNat 562961, Int.ofNat 141148, Int.ofNat 28625, Int.ofNat 5432, Int.ofNat 821, Int.ofNat 120, Int.ofNat 12, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27537073014832810, Int.negSucc 55195051674359930, Int.ofNat 54933023603791266, Int.negSucc 52693834032306189, Int.ofNat 46771255507542759, Int.negSucc 36620617087773582, Int.ofNat 23826227649664802, Int.negSucc 11710532461452455,
    Int.ofNat 3399167324841633, Int.ofNat 189850846350258, Int.negSucc 565073144403741, Int.negSucc 6954015145220, Int.ofNat 236222271961067, Int.negSucc 87167380995725, Int.negSucc 54873919296317, Int.ofNat 52218988240232,
    Int.negSucc 3684607875199, Int.negSucc 11567742749017, Int.ofNat 4176954764734, Int.ofNat 277219442610, Int.negSucc 167432261927, Int.ofNat 398385809890, Int.negSucc 618287285086, Int.ofNat 41382115718,
    Int.ofNat 340892035743, Int.negSucc 149763853858, Int.negSucc 66918384548, Int.ofNat 101444043400, Int.negSucc 34751600270, Int.negSucc 20243782554, Int.ofNat 40020425771, Int.negSucc 17001194028,
    Int.negSucc 12172106300, Int.ofNat 11374652224, Int.negSucc 9300995589, Int.negSucc 1945720695, Int.ofNat 3469674201, Int.negSucc 7975051688, Int.ofNat 4811375323, Int.ofNat 9814403113,
    Int.negSucc 6374482158, Int.negSucc 2127705673, Int.ofNat 9746213713, Int.negSucc 1283443567, Int.negSucc 11027083311, Int.ofNat 1253463313, Int.ofNat 11183630691, Int.ofNat 1131046961,
    Int.negSucc 11302209814, Int.negSucc 9170972107, Int.ofNat 1744110022, Int.ofNat 8107491523, Int.ofNat 6287213238, Int.ofNat 1539184183, Int.negSucc 1446620406, Int.negSucc 1955927457,
    Int.negSucc 1272158891, Int.negSucc 544234387, Int.negSucc 149682546, Int.negSucc 10004232, Int.ofNat 15758490, Int.ofNat 10849766, Int.ofNat 4761536, Int.ofNat 1531849,
    Int.ofNat 430827, Int.ofNat 95885, Int.ofNat 19947, Int.ofNat 3256, Int.ofNat 519, Int.ofNat 61, Int.ofNat 7, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19093611062474022, Int.ofNat 37195616846304603, Int.negSucc 34143109905782554, Int.ofNat 28948309106536025, Int.negSucc 21900326198037346, Int.ofNat 13994242024583009, Int.negSucc 6839790871188243, Int.ofNat 1949835711928349,
    Int.ofNat 178344715126265, Int.negSucc 341515064345840, Int.negSucc 96982291257809, Int.ofNat 253362453676002, Int.negSucc 84641499417410, Int.negSucc 77065864167882, Int.ofNat 77041954887991, Int.negSucc 8984950984494,
    Int.negSucc 19883948987444, Int.ofNat 9191444982348, Int.ofNat 1200205729162, Int.negSucc 1073945186422, Int.negSucc 89689643774, Int.negSucc 627508586290, Int.ofNat 563675520907, Int.ofNat 245077235845,
    Int.negSucc 382422411782, Int.ofNat 32193962355, Int.ofNat 137115322846, Int.negSucc 68070851906, Int.negSucc 10190014772, Int.ofNat 52081882021, Int.negSucc 29980140620, Int.negSucc 20331157442,
    Int.ofNat 31482816560, Int.negSucc 12069122527, Int.negSucc 20802194917, Int.ofNat 18641640864, Int.negSucc 926577350, Int.negSucc 16207722386, Int.ofNat 12352865952, Int.ofNat 10341843079,
    Int.negSucc 10624767019, Int.negSucc 85109261, Int.ofNat 10632617235, Int.negSucc 4295037917, Int.negSucc 10606046162, Int.ofNat 4377026324, Int.ofNat 10776501853, Int.negSucc 1845067059,
    Int.negSucc 12441277792, Int.negSucc 7304132707, Int.ofNat 3926636011, Int.ofNat 8422401753, Int.ofNat 5410319831, Int.ofNat 671509250, Int.negSucc 1810144557, Int.negSucc 1902630026,
    Int.negSucc 1105396440, Int.negSucc 429609593, Int.negSucc 96893924, Int.ofNat 4712638, Int.ofNat 16603439, Int.ofNat 9832736, Int.ofNat 3730452, Int.ofNat 1192646,
    Int.ofNat 293392, Int.ofNat 67128, Int.ofNat 11852, Int.ofNat 2053, Int.ofNat 262, Int.ofNat 34, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7839763987650182, Int.negSucc 14965287095264152, Int.ofNat 12919653578554113, Int.negSucc 9859943596534159, Int.ofNat 6356039613013050, Int.negSucc 3159235028973709, Int.ofNat 947242448898355, Int.ofNat 24182791550193,
    Int.negSucc 76840116362488, Int.negSucc 149324301306064, Int.ofNat 193545128062666, Int.negSucc 35970809460209, Int.negSucc 98144158192415, Int.ofNat 87562894496913, Int.negSucc 8948536177804, Int.negSucc 28855115021321,
    Int.ofNat 15313221355432, Int.ofNat 2392822595415, Int.negSucc 3388858642663, Int.negSucc 426085818417, Int.ofNat 98034975924, Int.ofNat 1020557264508, Int.negSucc 235466973279, Int.negSucc 590296500943,
    Int.ofNat 333213541424, Int.ofNat 122125174961, Int.negSucc 158407444236, Int.ofNat 50804629796, Int.ofNat 24758335278, Int.negSucc 43026179251, Int.ofNat 16249577304, Int.ofNat 13063204881,
    Int.negSucc 15773299120, Int.negSucc 8002049788, Int.ofNat 5837799915, Int.ofNat 2951323199, Int.negSucc 9889038301, Int.negSucc 1557594296, Int.ofNat 13627926088, Int.ofNat 1369121875,
    Int.negSucc 9416522777, Int.ofNat 4859291655, Int.ofNat 8223937196, Int.negSucc 7745646369, Int.negSucc 8331915228, Int.ofNat 7411003407, Int.ofNat 9352521650, Int.negSucc 5305951995,
    Int.negSucc 12718950443, Int.negSucc 4784644917, Int.ofNat 5796955130, Int.ofNat 8460101085, Int.ofNat 4343024947, Int.negSucc 229997072, Int.negSucc 2055686181, Int.negSucc 1784558906,
    Int.negSucc 930602436, Int.negSucc 315058506, Int.negSucc 53158231, Int.ofNat 14439626, Int.ofNat 16871730, Int.ofNat 8032896, Int.ofNat 2984332, Int.ofNat 820039,
    Int.ofNat 207382, Int.ofNat 39732, Int.ofNat 7478, Int.ofNat 1023, Int.ofNat 146, Int.ofNat 13, Int.ofNat 1, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2189852024176620, Int.ofNat 4097082946000920, Int.negSucc 3323510078681922, Int.ofNat 2267483674039514, Int.negSucc 1219654421014999, Int.ofNat 451753257876896, Int.negSucc 91073744421360, Int.ofNat 51747395620191,
    Int.negSucc 107999807186381, Int.ofNat 81199482173642, Int.ofNat 28282695670776, Int.negSucc 101916187621867, Int.ofNat 73713742838592, Int.ofNat 368151253631, Int.negSucc 35261941414296, Int.ofNat 18810186709946,
    Int.ofNat 4045460272745, Int.negSucc 6388022913388, Int.negSucc 426664654146, Int.ofNat 1567500064267, Int.ofNat 997687390648, Int.negSucc 1114544196237, Int.negSucc 441498273451, Int.ofNat 754018136346,
    Int.negSucc 35922006768, Int.negSucc 285289545239, Int.ofNat 141181846050, Int.ofNat 18858289153, Int.negSucc 68472426342, Int.ofNat 62274179415, Int.negSucc 7129815872, Int.negSucc 42098384101,
    Int.ofNat 28307934346, Int.negSucc 1881925127, Int.negSucc 20269527025, Int.ofNat 13819020900, Int.negSucc 1063034888, Int.negSucc 8784428819, Int.ofNat 13075671191, Int.ofNat 2853833839,
    Int.negSucc 9401998435, Int.ofNat 5603393670, Int.ofNat 6450293412, Int.negSucc 9535201329, Int.negSucc 5769066119, Int.ofNat 9816311327, Int.ofNat 6837622815, Int.negSucc 8380098680,
    Int.negSucc 12226395113, Int.negSucc 2013856851, Int.ofNat 7621582975, Int.ofNat 7991267742, Int.ofNat 3059081537, Int.negSucc 1005087598, Int.negSucc 2204932465, Int.negSucc 1613394331,
    Int.negSucc 737689481, Int.negSucc 215562784, Int.negSucc 18343433, Int.ofNat 21157217, Int.ofNat 14912536, Int.ofNat 6702281, Int.ofNat 2090334, Int.ofNat 588599,
    Int.ofNat 122918, Int.ofNat 25172, Int.ofNat 3692, Int.ofNat 568, Int.ofNat 56, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 460754957586195, Int.negSucc 846016837920649, Int.ofNat 647992317507190, Int.negSucc 400881840491993, Int.ofNat 189749015911691, Int.negSucc 68160723866160, Int.ofNat 29248300582049, Int.negSucc 18284656803266,
    Int.negSucc 13540446834360, Int.ofNat 60797621423513, Int.negSucc 77345391139124, Int.ofNat 40665653053021, Int.ofNat 13707897339131, Int.negSucc 34799417990468, Int.ofNat 16329534664769, Int.ofNat 6304498945887,
    Int.negSucc 8425448214495, Int.negSucc 538358850350, Int.ofNat 3273709421904, Int.ofNat 517692602385, Int.negSucc 2194659463000, Int.ofNat 204616876109, Int.ofNat 1176793110645, Int.negSucc 495669272831,
    Int.negSucc 320263576864, Int.ofNat 297312235816, Int.negSucc 10966341934, Int.negSucc 72173149210, Int.ofNat 64285522798, Int.negSucc 23188548581, Int.negSucc 37960714861, Int.ofNat 39691935087,
    Int.negSucc 1047947128, Int.negSucc 33228492476, Int.ofNat 16881866884, Int.ofNat 10712656803, Int.negSucc 21426778623, Int.ofNat 5395864416, Int.ofNat 18806686975, Int.negSucc 8045959892,
    Int.negSucc 8405162249, Int.ofNat 10950365533, Int.ofNat 2737648774, Int.negSucc 12057479098, Int.negSucc 1653880508, Int.ofNat 11562934012, Int.ofNat 3368292419, Int.negSucc 11365674079,
    Int.negSucc 10670565179, Int.ofNat 1318434775, Int.ofNat 8747281997, Int.ofNat 7089252441, Int.ofNat 1753629365, Int.negSucc 1712031707, Int.negSucc 2215383674, Int.negSucc 1381031394,
    Int.negSucc 557794932, Int.negSucc 127064763, Int.ofNat 7446376, Int.ofNat 22443946, Int.ofNat 13319859, Int.ofNat 4840541, Int.ofNat 1534352, Int.ofNat 351403,
    Int.ofNat 78499, Int.ofNat 12359, Int.ofNat 2049, Int.ofNat 217, Int.ofNat 26, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 65140536134309, Int.ofNat 114729103747484, Int.negSucc 75396243221269, Int.ofNat 29702944735164, Int.ofNat 5644465176991, Int.negSucc 24997584889248, Int.ofNat 34888915307500, Int.negSucc 43552810996243,
    Int.ofNat 48291515985934, Int.negSucc 37447886464910, Int.ofNat 8586930929017, Int.ofNat 19987401181241, Int.negSucc 25715434649816, Int.ofNat 8800329509890, Int.ofNat 7813922336448, Int.negSucc 7718166279189,
    Int.negSucc 1534839986248, Int.ofNat 4559389758394, Int.ofNat 95778191489, Int.negSucc 3219506904759, Int.ofNat 1146836479885, Int.ofNat 1471210213808, Int.negSucc 1205803442641, Int.negSucc 200256741944,
    Int.ofNat 572987532555, Int.negSucc 150976328764, Int.negSucc 84073943327, Int.ofNat 80507249158, Int.negSucc 56551018349, Int.ofNat 12112773102, Int.ofNat 34005554064, Int.negSucc 32480483515,
    Int.negSucc 7561693986, Int.ofNat 11972468439, Int.negSucc 2877923931, Int.negSucc 4866772238, Int.negSucc 826232528, Int.ofNat 8097539502, Int.ofNat 6171243566, Int.negSucc 7661566741,
    Int.negSucc 1377574715, Int.ofNat 9545487433, Int.negSucc 2422315516, Int.negSucc 10937950721, Int.ofNat 2836267343, Int.ofNat 11483727053, Int.negSucc 1189801815, Int.negSucc 13076904898,
    Int.negSucc 7925671291, Int.ofNat 4290718460, Int.ofNat 9434769001, Int.ofNat 5778447467, Int.ofNat 349038554, Int.negSucc 2186626882, Int.negSucc 2098740323, Int.negSucc 1131096200,
    Int.negSucc 380370657, Int.negSucc 58294300, Int.ofNat 22012788, Int.ofNat 22736504, Int.ofNat 10103958, Int.ofNat 3667350, Int.ofNat 928913, Int.ofNat 227183,
    Int.ofNat 38493, Int.ofNat 6872, Int.ofNat 774, Int.ofNat 101, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9616887373647, Int.ofNat 21499962207079, Int.negSucc 26844468349425, Int.ofNat 31926631224427, Int.negSucc 33998066243278, Int.ofNat 32367993380889, Int.negSucc 27689869810563, Int.ofNat 19789207093977,
    Int.negSucc 7816418135963, Int.negSucc 6305753893039, Int.ofNat 15535938809971, Int.negSucc 13205504226923, Int.ofNat 2025128516150, Int.ofNat 6218633417684, Int.negSucc 3944484097268, Int.negSucc 3140645731476,
    Int.ofNat 4551923402807, Int.ofNat 563551521706, Int.negSucc 4147587209605, Int.ofNat 1983305672336, Int.ofNat 1643030059767, Int.negSucc 1989505629211, Int.ofNat 96066578122, Int.ofNat 874361572454,
    Int.negSucc 396599363398, Int.negSucc 124506902337, Int.ofNat 161382663872, Int.negSucc 73666901045, Int.ofNat 34637987677, Int.ofNat 30294400439, Int.negSucc 74411796935, Int.ofNat 23799229698,
    Int.ofNat 25645016260, Int.negSucc 36378186916, Int.ofNat 9961172819, Int.ofNat 14035614589, Int.negSucc 17396755273, Int.ofNat 8228938086, Int.ofNat 12940291519, Int.negSucc 11480725143,
    Int.negSucc 1562789555, Int.ofNat 10626243258, Int.negSucc 5385446017, Int.negSucc 9985391281, Int.ofNat 6965704133, Int.ofNat 9959148265, Int.negSucc 5691685046, Int.negSucc 13729049020,
    Int.negSucc 4494646224, Int.ofNat 7335402993, Int.ofNat 9200923713, Int.ofNat 4038387667, Int.negSucc 832300739, Int.negSucc 2485119130, Int.negSucc 1877787723, Int.negSucc 848884340,
    Int.negSucc 234400656, Int.negSucc 8517077, Int.ofNat 30903691, Int.ofNat 18724715, Int.ofNat 8006840, Int.ofNat 2270006, Int.ofNat 610933, Int.ofNat 111782,
    Int.ofNat 21499, Int.ofNat 2572, Int.ofNat 361, Int.ofNat 25, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9732469192585, Int.negSucc 19233610063141, Int.ofNat 18284626201594, Int.negSucc 16194535518273, Int.ofNat 12685899077506, Int.negSucc 7972915274348, Int.ofNat 2513659506236, Int.ofNat 2950066916845,
    Int.negSucc 7198195993961, Int.ofNat 8368980080764, Int.negSucc 5507464420613, Int.ofNat 627354384465, Int.ofNat 1806123215324, Int.ofNat 324360572914, Int.negSucc 3492218648609, Int.ofNat 2517081420729,
    Int.ofNat 2164078672187, Int.negSucc 4730803601429, Int.ofNat 2101129392528, Int.ofNat 1990599011207, Int.negSucc 2712450084498, Int.ofNat 473211532859, Int.ofNat 1132650614408, Int.negSucc 739852686611,
    Int.negSucc 108593948000, Int.ofNat 274389805550, Int.negSucc 76819207931, Int.ofNat 9120184398, Int.ofNat 4559127890, Int.negSucc 62854339677, Int.ofNat 42559957805, Int.ofNat 23283301934,
    Int.negSucc 47758522512, Int.ofNat 8362990016, Int.ofNat 24290840067, Int.negSucc 22103260633, Int.negSucc 2158974370, Int.ofNat 23868884930, Int.negSucc 4452605748, Int.negSucc 14389356182,
    Int.ofNat 9163684251, Int.ofNat 7690431036, Int.negSucc 11426746121, Int.negSucc 5595871593, Int.ofNat 10982434878, Int.ofNat 6311790555, Int.negSucc 10456908255, Int.negSucc 12522682595,
    Int.ofNat 25629795, Int.ofNat 9252992560, Int.ofNat 8204334743, Int.ofNat 2241019069, Int.negSucc 1899412469, Int.negSucc 2527288794, Int.negSucc 1547874201, Int.negSucc 595638363,
    Int.negSucc 112125498, Int.ofNat 24542534, Int.ofNat 29832834, Int.ofNat 15852659, Int.ofNat 5121211, Int.ofNat 1527672, Int.ofNat 303155, Int.ofNat 62900,
    Int.ofNat 7994, Int.ofNat 1195, Int.ofNat 88, Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1404006218466, Int.ofNat 2474641109977, Int.negSucc 1507905676148, Int.negSucc 37790747898, Int.ofNat 1944390240796, Int.negSucc 3897766647852, Int.ofNat 5455432148428, Int.negSucc 6197732467078,
    Int.ofNat 5768784656317, Int.negSucc 4255431600065, Int.ofNat 2417507199401, Int.negSucc 1428368546164, Int.ofNat 1516109294951, Int.negSucc 1263109315092, Int.negSucc 870723725028, Int.ofNat 3795098163087,
    Int.negSucc 4271141951819, Int.ofNat 1080176293046, Int.ofNat 2656165634547, Int.negSucc 3112647399482, Int.ofNat 608039539487, Int.ofNat 1418189946507, Int.negSucc 1132184840795, Int.negSucc 29529972185,
    Int.ofNat 422652357649, Int.negSucc 145025466051, Int.negSucc 16684086949, Int.negSucc 21801791059, Int.negSucc 14763171286, Int.ofNat 67543246320, Int.negSucc 29221703022, Int.negSucc 35364677752,
    Int.ofNat 24547397260, Int.ofNat 2818016146, Int.negSucc 9922014338, Int.ofNat 2869786803, Int.ofNat 6734025754, Int.ofNat 5156435034, Int.negSucc 5389256458, Int.negSucc 4092078736,
    Int.ofNat 8331306657, Int.ofNat 852183379, Int.negSucc 11050630644, Int.negSucc 21582674, Int.ofNat 11937955127, Int.ofNat 820807456, Int.negSucc 13367813756, Int.negSucc 9389645346,
    Int.ofNat 4087577424, Int.ofNat 10462900075, Int.ofNat 6505583365, Int.ofNat 269154104, Int.negSucc 2550499192, Int.negSucc 2347146148, Int.negSucc 1198116807, Int.negSucc 354295737,
    Int.negSucc 26041145, Int.ofNat 37581885, Int.ofNat 28071800, Int.ofNat 10634341, Int.ofNat 3552423, Int.ofNat 768839, Int.ofNat 172412, Int.ofNat 23310,
    Int.ofNat 3707, Int.ofNat 288, Int.ofNat 32, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2885748328860, Int.ofNat 5848333706078, Int.negSucc 6080800075567, Int.ofNat 6343595128130, Int.negSucc 6524139783664, Int.ofNat 6419158309881, Int.negSucc 5912576246464, Int.ofNat 4903721286775,
    Int.negSucc 3492304391514, Int.ofNat 1880473535014, Int.negSucc 387126650189, Int.negSucc 902942982346, Int.ofNat 2149855373571, Int.negSucc 3385715692029, Int.ofNat 3840544715039, Int.negSucc 2391691206387,
    Int.negSucc 730061577542, Int.ofNat 3243181761337, Int.negSucc 2872848480271, Int.ofNat 262600578671, Int.ofNat 1714270918557, Int.negSucc 1378907824079, Int.negSucc 13519523174, Int.ofNat 612264033852,
    Int.negSucc 268222357059, Int.negSucc 51256431347, Int.ofNat 17126158048, Int.ofNat 13001343808, Int.ofNat 74699727982, Int.negSucc 86986434797, Int.negSucc 22983097991, Int.ofNat 66428450037,
    Int.negSucc 29996186094, Int.negSucc 13468640837, Int.ofNat 28076811699, Int.negSucc 14546570501, Int.negSucc 1969804481, Int.ofNat 18944785514, Int.negSucc 9356403275, Int.negSucc 8105565526,
    Int.ofNat 11801229897, Int.negSucc 1502543963, Int.negSucc 11892574220, Int.ofNat 5047890944, Int.ofNat 11283550054, Int.negSucc 4934964702, Int.negSucc 14812084449, Int.negSucc 5048279892,
    Int.ofNat 8294772951, Int.ofNat 10166205963, Int.ofNat 4093991328, Int.negSucc 1284750966, Int.negSucc 2888364918, Int.negSucc 2010021796, Int.negSucc 808664258, Int.negSucc 172825774,
    Int.ofNat 25812960, Int.ofNat 43208867, Int.ofNat 20210998, Int.ofNat 7676659, Int.ofNat 1825207, Int.ofNat 443508, Int.ofNat 63901, Int.ofNat 10805,
    Int.ofNat 878, Int.ofNat 102, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2395403406179, Int.negSucc 4709949396968, Int.ofNat 4437293593749, Int.negSucc 3962538446372, Int.ofNat 3235141076818, Int.negSucc 2257001419393, Int.ofNat 1041840388858, Int.ofNat 305710085674,
    Int.negSucc 1638073704314, Int.ofNat 2748590348768, Int.negSucc 3454927106802, Int.ofNat 3618932851391, Int.negSucc 3117712381853, Int.ofNat 1819685267751, Int.ofNat 223261537720, Int.negSucc 2306881526185,
    Int.ofNat 3146978907857, Int.negSucc 1924542464959, Int.negSucc 438547391357, Int.ofNat 1878626347164, Int.negSucc 1320045227904, Int.negSucc 114245598624, Int.ofNat 754853588576, Int.negSucc 340844761129,
    Int.negSucc 117380259036, Int.ofNat 97831766247, Int.ofNat 33790580851, Int.ofNat 22580602721, Int.negSucc 102838607776, Int.ofNat 8098297495, Int.ofNat 83650583075, Int.negSucc 50531601111,
    Int.negSucc 25473214631, Int.ofNat 43518954003, Int.negSucc 14376539208, Int.negSucc 14531497448, Int.ofNat 28218637775, Int.negSucc 536966509, Int.negSucc 20770445367, Int.ofNat 8243582633,
    Int.ofNat 11673947375, Int.negSucc 11650463555, Int.negSucc 7548897475, Int.ofNat 11349953944, Int.ofNat 7009171503, Int.negSucc 11374961015, Int.negSucc 13284192724, Int.ofNat 1008362488,
    Int.ofNat 10650039515, Int.ofNat 8601215593, Int.ofNat 1703882262, Int.negSucc 2590907349, Int.negSucc 2824347956, Int.negSucc 1516324847, Int.negSucc 487651374, Int.negSucc 38418573,
    Int.ofNat 53849626, Int.ofNat 34791041, Int.ofNat 15388258, Int.ofNat 4058552, Int.ofNat 1072197, Int.ofNat 164988, Int.ofNat 29658, Int.ofNat 2516,
    Int.ofNat 309, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 598487232604, Int.negSucc 1283948171947, Int.ofNat 1521840806899, Int.negSucc 1903757857186, Int.ofNat 2369763194195, Int.negSucc 2864535934389, Int.ofNat 3273286205514, Int.negSucc 3490090843691,
    Int.ofNat 3379715346111, Int.negSucc 2866223239454, Int.ofNat 1920262377325, Int.negSucc 632464457260, Int.negSucc 802835334407, Int.ofNat 2043504108169, Int.negSucc 2612765301115, Int.ofNat 2099180060319,
    Int.negSucc 554978827051, Int.negSucc 1124031418099, Int.ofNat 1769712269275, Int.negSucc 967202760816, Int.negSucc 290955454457, Int.ofNat 780521242214, Int.negSucc 327300842499, Int.negSucc 170135749934,
    Int.ofNat 139274877360, Int.ofNat 73242321137, Int.negSucc 50487788904, Int.negSucc 105121788480, Int.ofNat 79459143317, Int.ofNat 52996268168, Int.negSucc 78528383129, Int.negSucc 3892017226,
    Int.ofNat 37687580488, Int.negSucc 11239775950, Int.negSucc 7372162744, Int.ofNat 13676335093, Int.ofNat 4092842717, Int.negSucc 9807242351, Int.negSucc 2897698327, Int.ofNat 9542714040,
    Int.ofNat 321023401, Int.negSucc 11341397368, Int.ofNat 320414053, Int.ofNat 12242821117, Int.negSucc 204260799, Int.negSucc 14709419948, Int.negSucc 8753311203, Int.ofNat 6098914177,
    Int.ofNat 11709922079, Int.ofNat 6114069031, Int.negSucc 833066894, Int.negSucc 3205011472, Int.negSucc 2418170367, Int.negSucc 1042012255, Int.negSucc 209208121, Int.ofNat 41189195,
    Int.ofNat 53145652, Int.ofNat 28514612, Int.ofNat 8455032, Int.ofNat 2439138, Int.ofNat 401849, Int.ofNat 76792, Int.ofNat 6803, Int.ofNat 875,
    Int.ofNat 30, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 1405762572674, Int.ofNat 2795347090815, Int.negSucc 2755248530325, Int.ofNat 2653126018792, Int.negSucc 2469360972625, Int.ofNat 2151740389775, Int.negSucc 1676751432584, Int.ofNat 1024679847241,
    Int.negSucc 225929938609, Int.negSucc 635912065997, Int.ofNat 1426424198455, Int.negSucc 1949076206209, Int.ofNat 2038232185616, Int.negSucc 1553985831675, Int.ofNat 582165852370, Int.ofNat 587909883800,
    Int.negSucc 1361101042403, Int.ofNat 1295408010260, Int.negSucc 434972983714, Int.negSucc 468806099509, Int.ofNat 689934405670, Int.negSucc 240313434770, Int.negSucc 184744647742, Int.ofNat 132029217300,
    Int.ofNat 102342539067, Int.negSucc 81855640346, Int.negSucc 124019051614, Int.ofNat 149944972498, Int.ofNat 17070010810, Int.negSucc 127588806397, Int.ofNat 52644310873, Int.ofNat 35839942766,
    Int.negSucc 36947123462, Int.ofNat 15580887487, Int.ofNat 2805587721, Int.negSucc 9335578821, Int.ofNat 14663748661, Int.negSucc 4123958403, Int.negSucc 10155716488, Int.ofNat 10046112531,
    Int.ofNat 179312776, Int.negSucc 11657814204, Int.ofNat 5215019278, Int.ofNat 10971936610, Int.negSucc 7050222181, Int.negSucc 15630235958, Int.negSucc 2833187435, Int.ofNat 11004497691,
    Int.ofNat 10564341047, Int.ofNat 2675780327, Int.negSucc 2542909792, Int.negSucc 3281143273, Int.negSucc 1862269167, Int.negSucc 558188688, Int.negSucc 30943315, Int.ofNat 68803030,
    Int.ofNat 48538576, Int.ofNat 16498216, Int.ofNat 5227092, Int.ofNat 924654, Int.ofNat 187869, Int.ofNat 17367, Int.ofNat 2339, Int.ofNat 83,
    Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 139070186741, Int.negSucc 235269766932, Int.ofNat 118712993053, Int.ofNat 81071498647, Int.negSucc 343674362334, Int.ofNat 665271206449, Int.negSucc 997908901035, Int.ofNat 1306936315100,
    Int.negSucc 1506142236816, Int.ofNat 1540600076791, Int.negSucc 1329729957634, Int.ofNat 879821874965, Int.negSucc 229732584976, Int.negSucc 445910761535, Int.ofNat 940634943821, Int.negSucc 1016302678996,
    Int.ofNat 626651162974, Int.ofNat 26394905880, Int.negSucc 492480043034, Int.ofNat 474334675989, Int.negSucc 92822853775, Int.negSucc 172771629840, Int.ofNat 84757051752, Int.ofNat 115331380645,
    Int.negSucc 80148082310, Int.negSucc 140423009264, Int.ofNat 179283570850, Int.ofNat 4034548020, Int.negSucc 164011876201, Int.ofNat 99498265843, Int.ofNat 46950437419, Int.negSucc 80038872678,
    Int.ofNat 28282518261, Int.ofNat 16774152034, Int.negSucc 26753031286, Int.ofNat 24157106285, Int.ofNat 6915837572, Int.negSucc 27146697261, Int.ofNat 7012594213, Int.ofNat 16180892083,
    Int.negSucc 13235557484, Int.negSucc 8263820942, Int.ofNat 13380225326, Int.ofNat 5221445817, Int.negSucc 14735858423, Int.negSucc 12290883677, Int.ofNat 5222894203, Int.ofNat 12807658640,
    Int.ofNat 7464692894, Int.negSucc 279414650, Int.negSucc 3665132061, Int.negSucc 2864898308, Int.negSucc 1156021322, Int.negSucc 219387742, Int.ofNat 65662057, Int.ofNat 75037233,
    Int.ofNat 30127038, Int.ofNat 10562160, Int.ofNat 2012760, Int.ofNat 434890, Int.ofNat 41948, Int.ofNat 5900, Int.ofNat 213, Int.ofNat 19,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 548390026042, Int.negSucc 1104081059811, Int.ofNat 1124773407801, Int.negSucc 1147255808035, Int.ofNat 1158407317767, Int.negSucc 1134082468122, Int.ofNat 1054593731743, Int.negSucc 893086221388,
    Int.ofNat 645133119249, Int.negSucc 310417114331, Int.negSucc 61884313817, Int.ofNat 417866133728, Int.negSucc 650034725045, Int.ofNat 700046736806, Int.negSucc 511704992425, Int.ofNat 179478164329,
    Int.ofNat 168681099780, Int.negSucc 313633961154, Int.ofNat 219969856269, Int.negSucc 1714227021, Int.negSucc 86669828141, Int.negSucc 25141547704, Int.ofNat 132950152109, Int.negSucc 52765225843,
    Int.negSucc 160274745574, Int.ofNat 193365945915, Int.negSucc 4278465798, Int.negSucc 169605185765, Int.ofNat 121211735644, Int.ofNat 43261921981, Int.negSucc 103137988702, Int.ofNat 29858769578,
    Int.ofNat 36557325362, Int.negSucc 28087947496, Int.ofNat 10976988187, Int.ofNat 12987315470, Int.negSucc 21882346821, Int.negSucc 2144828514, Int.ofNat 18155805561, Int.negSucc 3995816051,
    Int.negSucc 14632927676, Int.ofNat 4967819188, Int.ofNat 12895712874, Int.negSucc 5567588812, Int.negSucc 16772500373, Int.negSucc 4361675174, Int.ofNat 10694106596, Int.ofNat 12092134528,
    Int.ofNat 3729895128, Int.negSucc 2988740443, Int.negSucc 3795480984, Int.negSucc 2035146367, Int.negSucc 597279170, Int.ofNat 13229485, Int.ofNat 102998707, Int.ofNat 51394500,
    Int.ofNat 20140000, Int.ofNat 4150046, Int.ofNat 953831, Int.ofNat 95965, Int.ofNat 14081, Int.ofNat 518, Int.ofNat 49, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 300518261611, Int.ofNat 593721857715, Int.negSucc 548072859140, Int.ofNat 485059672073, Int.negSucc 377324361504, Int.ofNat 250174914052, Int.negSucc 78110520452, Int.negSucc 97159987137,
    Int.ofNat 290294226713, Int.negSucc 435514429591, Int.ofNat 539075640020, Int.negSucc 530768115823, Int.ofNat 441975409608, Int.negSucc 251964601412, Int.ofNat 52737397477, Int.ofNat 114449957092,
    Int.negSucc 171211313648, Int.ofNat 136945552647, Int.negSucc 82290255005, Int.ofNat 76321806822, Int.negSucc 124373069883, Int.ofNat 97373492590, Int.ofNat 47454658350, Int.negSucc 216169630774,
    Int.ofNat 203612380650, Int.ofNat 1885773666, Int.negSucc 184043137294, Int.ofNat 143923399236, Int.ofNat 18937153854, Int.negSucc 105640291172, Int.ofNat 47040189014, Int.ofNat 33159830186,
    Int.negSucc 21504704561, Int.negSucc 512233976, Int.ofNat 2905656546, Int.negSucc 427193509, Int.negSucc 2089710630, Int.ofNat 153964030, Int.ofNat 4750690079, Int.negSucc 4937472620,
    Int.negSucc 7039691059, Int.ofNat 8819133038, Int.ofNat 6632636163, Int.negSucc 12560604753, Int.negSucc 13825767496, Int.ofNat 3565187789, Int.ofNat 14448162727, Int.ofNat 8864052845,
    Int.negSucc 727390003, Int.negSucc 4212872532, Int.negSucc 3138652224, Int.negSucc 1236971554, Int.negSucc 136426672, Int.ofNat 119154532, Int.ofNat 81658088, Int.ofNat 36263479,
    Int.ofNat 8114864, Int.ofNat 1984554, Int.ofNat 208181, Int.ofNat 31838, Int.ofNat 1188, Int.ofNat 119, Int.ofNat 1, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 115555210979, Int.ofNat 249743802725, Int.negSucc 269395691798, Int.ofNat 322691246194, Int.negSucc 369802614753, Int.ofNat 437543404043, Int.negSucc 481949826330, Int.ofNat 522269739177,
    Int.negSucc 514702933315, Int.ofNat 475746697153, Int.negSucc 376692112771, Int.ofNat 244586421587, Int.negSucc 83324929591, Int.negSucc 66239502098, Int.ofNat 179434934359, Int.negSucc 235335245516,
    Int.ofNat 235423172555, Int.negSucc 202301751790, Int.ofNat 148698316587, Int.negSucc 69191406635, Int.negSucc 54931402813, Int.ofNat 195269324950, Int.negSucc 260192882112, Int.ofNat 150118123937,
    Int.ofNat 66749400561, Int.negSucc 227120737337, Int.ofNat 163001135574, Int.ofNat 17198673693, Int.negSucc 121241067188, Int.ofNat 82129509197, Int.ofNat 15149745967, Int.negSucc 32593938721,
    Int.ofNat 11610619327, Int.negSucc 9468783254, Int.ofNat 11590732920, Int.ofNat 10104367946, Int.negSucc 22933220520, Int.ofNat 2783835312, Int.ofNat 15448369835, Int.negSucc 12360759111,
    Int.negSucc 5596898116, Int.ofNat 14007820720, Int.negSucc 880932681, Int.negSucc 18356250652, Int.negSucc 6735545116, Int.ofNat 12634147149, Int.ofNat 13636522075, Int.ofNat 3290617702,
    Int.negSucc 3560850823, Int.negSucc 4272624297, Int.negSucc 2178659234, Int.negSucc 447046439, Int.ofNat 98144001, Int.ofNat 120221554, Int.ofNat 61691119, Int.ofNat 15065019,
    Int.ofNat 3921437, Int.ofNat 428682, Int.ofNat 68270, Int.ofNat 2585, Int.ofNat 269, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 249196952534, Int.negSucc 493320564052, Int.ofNat 491225757414, Int.negSucc 475667324544, Int.ofNat 456812788280, Int.negSucc 415992811791, Int.ofNat 362825752280, Int.negSucc 279846901452,
    Int.ofNat 181832313968, Int.negSucc 58274847549, Int.negSucc 64140944372, Int.ofNat 186424534637, Int.negSucc 271822753530, Int.ofNat 322002232814, Int.negSucc 308188103450, Int.ofNat 249329528166,
    Int.negSucc 141524836268, Int.ofNat 13667855144, Int.ofNat 115869207900, Int.negSucc 224591279324, Int.ofNat 254723757088, Int.negSucc 193754616521, Int.ofNat 10529236349, Int.ofNat 169704714111,
    Int.negSucc 243015368047, Int.ofNat 130862730872, Int.ofNat 63224999206, Int.negSucc 152715138381, Int.ofNat 96902038080, Int.ofNat 17078759394, Int.negSucc 61853440132, Int.ofNat 34812477017,
    Int.negSucc 2959378516, Int.ofNat 83531568, Int.ofNat 19051689370, Int.negSucc 29860651597, Int.negSucc 6516207773, Int.ofNat 30114936386, Int.negSucc 7583205544, Int.negSucc 20081829052,
    Int.ofNat 11983293436, Int.ofNat 11785070662, Int.negSucc 15172414766, Int.negSucc 16090600023, Int.ofNat 6091644117, Int.ofNat 16034079563, Int.ofNat 8610271977, Int.negSucc 1340561926,
    Int.negSucc 5089437337, Int.negSucc 3390402183, Int.negSucc 989170307, Int.ofNat 127698, Int.ofNat 162574195, Int.ofNat 99201524, Int.ofNat 26582214, Int.ofNat 7366696,
    Int.ofNat 838679, Int.ofNat 138978, Int.ofNat 5338, Int.ofNat 576, Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42701868860, Int.ofNat 88039509168, Int.negSucc 59105228901, Int.ofNat 35626244880, Int.ofNat 18871146583, Int.negSucc 65806028629, Int.ofNat 139111960734, Int.negSucc 197062923358,
    Int.ofNat 267638914735, Int.negSucc 307371284394, Int.ofNat 336489874154, Int.negSucc 318928076953, Int.ofNat 270059150694, Int.negSucc 178394349475, Int.ofNat 58519991593, Int.ofNat 63890546527,
    Int.negSucc 180384921079, Int.ofNat 237461252414, Int.negSucc 246894186033, Int.ofNat 161597155920, Int.negSucc 30751247939, Int.negSucc 126359497519, Int.ofNat 216946062234, Int.negSucc 182664764414,
    Int.ofNat 40430951277, Int.ofNat 115342619976, Int.negSucc 157755923225, Int.ofNat 67013940629, Int.ofNat 45327959009, Int.negSucc 77834796236, Int.ofNat 38525989611, Int.ofNat 19665202487,
    Int.negSucc 19981243150, Int.ofNat 9929242219, Int.negSucc 15433253213, Int.negSucc 9010278458, Int.ofNat 25982533800, Int.negSucc 34082813, Int.negSucc 22607392767, Int.ofNat 3264949492,
    Int.ofNat 17079083560, Int.negSucc 5722511522, Int.negSucc 19792549552, Int.negSucc 3667017457, Int.ofNat 14267068911, Int.ofNat 14067580929, Int.ofNat 2658879353, Int.negSucc 5128604711,
    Int.negSucc 4734277274, Int.negSucc 1823111303, Int.negSucc 228011179, Int.ofNat 198717493, Int.ofNat 150844107, Int.ofNat 44627634, Int.ofNat 13169376, Int.ofNat 1560213,
    Int.ofNat 268825, Int.ofNat 10473, Int.ofNat 1171, Int.ofNat 17, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 138226916700, Int.ofNat 282929368543, Int.negSucc 284324948821, Int.ofNat 295965844861, Int.negSucc 300239503497, Int.ofNat 306522267013, Int.negSucc 301049075962, Int.ofNat 284702804126,
    Int.negSucc 252452244436, Int.ofNat 196746301603, Int.negSucc 127990718108, Int.ofNat 34080571024, Int.ofNat 54186591248, Int.negSucc 148607822109, Int.ofNat 203869414024, Int.negSucc 232528317993,
    Int.ofNat 198168572232, Int.negSucc 123433618287, Int.ofNat 10181557387, Int.ofNat 101902182234, Int.negSucc 172617882693, Int.ofNat 167929921886, Int.negSucc 83364345090, Int.negSucc 44087065484,
    Int.ofNat 122913638964, Int.negSucc 114363139499, Int.ofNat 20967850358, Int.ofNat 65564314598, Int.negSucc 60241334730, Int.ofNat 16490842714, Int.ofNat 32071784686, Int.negSucc 22759260653,
    Int.negSucc 11187054815, Int.ofNat 3633917878, Int.ofNat 4147373456, Int.ofNat 5482231305, Int.negSucc 1054780746, Int.negSucc 8585082276, Int.negSucc 3823217435, Int.ofNat 9885865872,
    Int.ofNat 4648859272, Int.negSucc 14908510661, Int.negSucc 13327427970, Int.ofNat 7621139366, Int.ofNat 18026838690, Int.ofNat 8171039199, Int.negSucc 3924513921, Int.negSucc 5959205816,
    Int.negSucc 2976953210, Int.negSucc 646002405, Int.ofNat 212412224, Int.ofNat 216978667, Int.ofNat 71360271, Int.ofNat 22423895, Int.ofNat 2762008, Int.ofNat 494482,
    Int.ofNat 19542, Int.ofNat 2260, Int.ofNat 35, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 88713396407, Int.negSucc 177429361150, Int.ofNat 165036766256, Int.negSucc 151990544727, Int.ofNat 124990832619, Int.negSucc 96105649138, Int.ofNat 52207995732, Int.negSucc 6986875384,
    Int.negSucc 49770345708, Int.ofNat 101990529306, Int.negSucc 153705388384, Int.ofNat 188250697483, Int.negSucc 203496067703, Int.ofNat 188770683517, Int.negSucc 143479946181, Int.ofNat 71703765697,
    Int.ofNat 12707974250, Int.negSucc 92752165844, Int.ofNat 137164954389, Int.negSucc 142866667631, Int.ofNat 84697627799, Int.negSucc 9980455053, Int.negSucc 71769280682, Int.ofNat 95559940048,
    Int.negSucc 59107231615, Int.ofNat 181106510, Int.ofNat 52045334472, Int.negSucc 29386302648, Int.negSucc 3634542088, Int.ofNat 17813903504, Int.negSucc 3016013367, Int.negSucc 22149918362,
    Int.ofNat 5816397688, Int.ofNat 25245322965, Int.negSucc 14943645241, Int.negSucc 14793478819, Int.ofNat 15247652303, Int.negSucc 1812384273, Int.negSucc 8295215674, Int.ofNat 9759158880,
    Int.negSucc 1937892738, Int.negSucc 19139138787, Int.negSucc 3052818996, Int.ofNat 18925091261, Int.ofNat 14420514063, Int.negSucc 1160062723, Int.negSucc 6738013532, Int.negSucc 4426548043,
    Int.negSucc 1307556859, Int.ofNat 182313626, Int.ofNat 295374876, Int.ofNat 108790855, Int.ofNat 36397287, Int.ofNat 4655987, Int.ofNat 865575, Int.ofNat 34700,
    Int.ofNat 4149, Int.ofNat 65, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48379894466, Int.negSucc 96606100215, Int.ofNat 106820671770, Int.negSucc 116068182304, Int.ofNat 133864365211, Int.negSucc 148402270724, Int.ofNat 166910830254, Int.negSucc 177856146954,
    Int.ofNat 184651925896, Int.negSucc 178838914147, Int.ofNat 158865907679, Int.negSucc 125623034033, Int.ofNat 72450788404, Int.negSucc 18002340216, Int.negSucc 49903731383, Int.ofNat 91870204202,
    Int.negSucc 129562119956, Int.ofNat 116630970512, Int.negSucc 90194502107, Int.ofNat 26607848948, Int.ofNat 30237101798, Int.negSucc 66820637330, Int.ofNat 74547516791, Int.negSucc 35086242085,
    Int.ofNat 3460833222, Int.ofNat 25184814875, Int.negSucc 18752671927, Int.ofNat 3678947537, Int.negSucc 8228739114, Int.ofNat 17042316431, Int.negSucc 9596519756, Int.negSucc 13405288842,
    Int.ofNat 36635251839, Int.negSucc 18501816458, Int.negSucc 33572559696, Int.ofNat 35272522891, Int.ofNat 9856676099, Int.negSucc 30049152275, Int.ofNat 6495904644, Int.ofNat 15287911822,
    Int.negSucc 18771042403, Int.negSucc 15542643978, Int.ofNat 15933057958, Int.ofNat 20313867644, Int.ofNat 3184459753, Int.negSucc 6751805792, Int.negSucc 6086346385, Int.negSucc 2243562664,
    Int.ofNat 85670904, Int.ofNat 380770835, Int.ofNat 158289782, Int.ofNat 56359835, Int.ofNat 7478364, Int.ofNat 1442817, Int.ofNat 58683, Int.ofNat 7249,
    Int.ofNat 117, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 82791558457, Int.ofNat 160085300679, Int.negSucc 162662595286, Int.ofNat 152730693851, Int.negSucc 150844846851, Int.ofNat 132281262195, Int.negSucc 122210211391, Int.ofNat 90124742435,
    Int.negSucc 68763833432, Int.ofNat 22163418131, Int.ofNat 7778499567, Int.negSucc 59466162391, Int.ofNat 84508331542, Int.negSucc 118723560342, Int.ofNat 117906917644, Int.negSucc 110465401703,
    Int.ofNat 74421927483, Int.negSucc 27130555166, Int.negSucc 18810968812, Int.ofNat 62332266102, Int.negSucc 71012153874, Int.ofNat 65535815918, Int.negSucc 31921065904, Int.negSucc 1459305971,
    Int.ofNat 22531911500, Int.negSucc 31748032920, Int.ofNat 28389350088, Int.negSucc 18177322908, Int.ofNat 12837181335, Int.ofNat 16320010770, Int.negSucc 37150944163, Int.ofNat 28034334891,
    Int.negSucc 1506829522, Int.negSucc 44456122182, Int.ofNat 40044660929, Int.ofNat 24345493620, Int.negSucc 46178333008, Int.negSucc 3161696351, Int.ofNat 31390346905, Int.negSucc 12617225238,
    Int.negSucc 27120144185, Int.ofNat 9431011562, Int.ofNat 24808421898, Int.ofNat 8749130098, Int.negSucc 5802394963, Int.negSucc 7817701381, Int.negSucc 3445328429, Int.negSucc 95537053,
    Int.ofNat 465278415, Int.ofNat 220028665, Int.ofNat 83313719, Int.ofNat 11450991, Int.ofNat 2291512, Int.ofNat 94570, Int.ofNat 12063, Int.ofNat 199,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1034785740, Int.negSucc 9954254353, Int.negSucc 5578899596, Int.ofNat 5550374232, Int.negSucc 27905189666, Int.ofNat 35150642437, Int.negSucc 61671334449, Int.ofNat 73366276525,
    Int.negSucc 97616448981, Int.ofNat 106969205033, Int.negSucc 118030695733, Int.ofNat 114844762414, Int.negSucc 101399171356, Int.ofNat 78230817520, Int.negSucc 39507954222, Int.ofNat 2636498939,
    Int.ofNat 40540436230, Int.negSucc 66836969530, Int.ofNat 79695801893, Int.negSucc 71918987531, Int.ofNat 42067517601, Int.negSucc 9664462648, Int.negSucc 25724726089, Int.ofNat 45893018497,
    Int.negSucc 41987960747, Int.ofNat 36881081736, Int.negSucc 3297183868, Int.negSucc 15217441694, Int.ofNat 33693626153, Int.negSucc 43303562319, Int.ofNat 5727676889, Int.ofNat 24376932211,
    Int.negSucc 40424485991, Int.ofNat 27189089193, Int.ofNat 32875469791, Int.negSucc 50382713615, Int.negSucc 13524151209, Int.ofNat 41769324948, Int.negSucc 3720117408, Int.negSucc 35576973128,
    Int.ofNat 1038971602, Int.ofNat 27302596514, Int.ofNat 14822829460, Int.negSucc 3913281254, Int.negSucc 9454918758, Int.negSucc 4853466419, Int.negSucc 367302540, Int.ofNat 539804916,
    Int.ofNat 292491299, Int.ofNat 117648444, Int.ofNat 16723527, Int.ofNat 3469450, Int.ofNat 145307, Int.ofNat 19130, Int.ofNat 322, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 53197857371, Int.negSucc 105534290257, Int.ofNat 107469277960, Int.negSucc 106808110740, Int.ofNat 108619310724, Int.negSucc 105399299366, Int.ofNat 103804899154, Int.negSucc 93996773976,
    Int.ofNat 84377256978, Int.negSucc 64646467058, Int.ofNat 43649493828, Int.negSucc 15314019498, Int.negSucc 14441387747, Int.ofNat 41215371013, Int.negSucc 67408590501, Int.ofNat 75217462291,
    Int.negSucc 80117811777, Int.ofNat 58273125236, Int.negSucc 34850136489, Int.negSucc 1101810130, Int.ofNat 34501432306, Int.negSucc 46406781137, Int.ofNat 58770736018, Int.negSucc 29765879307,
    Int.ofNat 12815800772, Int.ofNat 20002237859, Int.negSucc 41978192322, Int.ofNat 31031940098, Int.negSucc 24538338614, Int.negSucc 14933500652, Int.ofNat 41627209160, Int.negSucc 25400211340,
    Int.ofNat 3960801055, Int.ofNat 31368050741, Int.negSucc 41760179723, Int.negSucc 19020560042, Int.ofNat 44139608723, Int.ofNat 3741763020, Int.negSucc 39880451674, Int.negSucc 6868212123,
    Int.ofNat 27851249848, Int.ofNat 20484833596, Int.negSucc 1373580271, Int.negSucc 10841299893, Int.negSucc 6357382466, Int.negSucc 717432322, Int.ofNat 596262310, Int.ofNat 372214602,
    Int.ofNat 158792098, Int.ofNat 23304632, Int.ofNat 5009834, Int.ofNat 212968, Int.ofNat 28927, Int.ofNat 497, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19952923840, Int.ofNat 35339158977, Int.negSucc 35697765816, Int.ofNat 26241628783, Int.negSucc 22735562280, Int.ofNat 7594773865, Int.negSucc 815611926, Int.negSucc 19791729154,
    Int.ofNat 27800076258, Int.negSucc 50777757123, Int.ofNat 55405261076, Int.negSucc 73297452249, Int.ofNat 68109991476, Int.negSucc 70591584555, Int.ofNat 52084021463, Int.negSucc 32952759176,
    Int.ofNat 8265275552, Int.ofNat 24593845255, Int.negSucc 35912876020, Int.ofNat 59233319203, Int.negSucc 41427572643, Int.ofNat 35279465448, Int.negSucc 2567994979, Int.negSucc 23769216100,
    Int.ofNat 31687086867, Int.negSucc 43344842269, Int.ofNat 14637634934, Int.ofNat 6053374111, Int.negSucc 23775475648, Int.ofNat 39580397125, Int.negSucc 9254859149, Int.negSucc 17763703421,
    Int.ofNat 22734103257, Int.negSucc 24376835011, Int.negSucc 17726157042, Int.ofNat 38717770291, Int.ofNat 6584997739, Int.negSucc 40145082678, Int.negSucc 11984666589, Int.ofNat 27081244082,
    Int.ofNat 24816779058, Int.ofNat 1305663571, Int.negSucc 11861996545, Int.negSucc 7807598256, Int.negSucc 1113185696, Int.ofNat 629904703, Int.ofNat 453892841, Int.ofNat 204959489,
    Int.ofNat 30998679, Int.ofNat 6902109, Int.ofNat 297865, Int.ofNat 41727, Int.ofNat 732, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27962849626, Int.ofNat 46654119837, Int.negSucc 57556787941, Int.ofNat 50105595078, Int.negSucc 61368338855, Int.ofNat 55047310907, Int.negSucc 63983944382, Int.ofNat 57365328114,
    Int.negSucc 59815308353, Int.ofNat 51269974296, Int.negSucc 42697737996, Int.ofNat 31882640626, Int.negSucc 10504580556, Int.ofNat 588622559, Int.ofNat 28167188036, Int.negSucc 29855618875,
    Int.ofNat 51764797117, Int.negSucc 38710696884, Int.ofNat 38435056544, Int.negSucc 15530620223, Int.negSucc 6799498845, Int.ofNat 19415461295, Int.negSucc 39905010307, Int.ofNat 26560284708,
    Int.negSucc 19275484075, Int.negSucc 2398595407, Int.ofNat 27132058137, Int.negSucc 21694554312, Int.ofNat 20974922054, Int.ofNat 1064526076, Int.negSucc 28237277963, Int.ofNat 13426110994,
    Int.negSucc 4960595301, Int.negSucc 12148577134, Int.ofNat 27488318405, Int.ofNat 4173712545, Int.negSucc 37083626493, Int.negSucc 12893812011, Int.ofNat 25838078741, Int.ofNat 27116249841,
    Int.ofNat 3520555913, Int.negSucc 12461221925, Int.negSucc 9039197638, Int.negSucc 1504616953, Int.ofNat 640895322, Int.ofNat 530897703, Int.ofNat 253104411, Int.ofNat 39369912,
    Int.ofNat 9075773, Int.ofNat 397699, Int.ofNat 57440, Int.ofNat 1029, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17242167747, Int.negSucc 28970762820, Int.ofNat 32876523818, Int.negSucc 24675796494, Int.ofNat 27612122378, Int.negSucc 15429916974, Int.ofNat 17721325334, Int.negSucc 762176980,
    Int.ofNat 2840665863, Int.ofNat 17902679002, Int.negSucc 14929010864, Int.ofNat 35224381678, Int.negSucc 29414771349, Int.ofNat 41670860412, Int.negSucc 31515164383, Int.ofNat 28309115416,
    Int.negSucc 15721726015, Int.negSucc 2556058444, Int.ofNat 10304378272, Int.negSucc 29636646422, Int.ofNat 24901280711, Int.negSucc 25408022275, Int.ofNat 12148459408, Int.ofNat 8501770735,
    Int.negSucc 12643247724, Int.ofNat 26900546065, Int.negSucc 15019023509, Int.negSucc 1331253263, Int.ofNat 5517583815, Int.negSucc 24573960870, Int.ofNat 7866767712, Int.ofNat 9842015225,
    Int.negSucc 6953424580, Int.ofNat 13350043283, Int.negSucc 1445976100, Int.negSucc 31422338837, Int.negSucc 9544438285, Int.ofNat 24745589334, Int.ofNat 27047860250, Int.ofNat 4749824501,
    Int.negSucc 12638584439, Int.negSucc 9901117739, Int.negSucc 1833756127, Int.ofNat 634342432, Int.ofNat 596154198, Int.ofNat 299152052, Int.ofNat 47754837, Int.ofNat 11393398,
    Int.ofNat 507047, Int.ofNat 75487, Int.ofNat 1381, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 11263524838, Int.negSucc 13698706891, Int.ofNat 23620540919, Int.negSucc 16178126796, Int.ofNat 26453643101, Int.negSucc 20409855501, Int.ofNat 29558491088, Int.negSucc 24662344878,
    Int.ofNat 30277370545, Int.negSucc 26014569158, Int.ofNat 25190210068, Int.negSucc 21028610946, Int.ofNat 12018555678, Int.negSucc 8070767286, Int.negSucc 6869821324, Int.ofNat 9205777912,
    Int.negSucc 21888503862, Int.ofNat 20665310953, Int.negSucc 20313346785, Int.ofNat 15981321619, Int.negSucc 20853097, Int.negSucc 2516897467, Int.ofNat 19048998336, Int.negSucc 15640085376,
    Int.ofNat 11074535889, Int.negSucc 7762062522, Int.negSucc 14104454673, Int.ofNat 7677119653, Int.negSucc 11447506333, Int.ofNat 5671158390, Int.ofNat 15775018034, Int.negSucc 5520589368,
    Int.negSucc 458765541, Int.negSucc 6817644932, Int.negSucc 23702761556, Int.negSucc 3203334000, Int.ofNat 23912996149, Int.ofNat 24696462869, Int.ofNat 4714543881, Int.negSucc 12429410891,
    Int.negSucc 10284184216, Int.negSucc 2047556440, Int.ofNat 618580774, Int.ofNat 643206373, Int.ofNat 338519679, Int.ofNat 55333950, Int.ofNat 13658189, Int.ofNat 617466,
    Int.ofNat 94731, Int.ofNat 1771, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9011736208, Int.ofNat 15118361088, Int.negSucc 17524552902, Int.ofNat 13644570290, Int.negSucc 15749223370, Int.ofNat 10316945390, Int.negSucc 11984100922, Int.ofNat 4695352848,
    Int.negSucc 5524096547, Int.negSucc 3015143686, Int.ofNat 3447939906, Int.negSucc 11000432965, Int.ofNat 12748574243, Int.negSucc 15380395312, Int.ofNat 17849848075, Int.negSucc 11793303108,
    Int.ofNat 13991840458, Int.ofNat 42839782, Int.ofNat 1213564610, Int.ofNat 11834281939, Int.negSucc 11764328286, Int.ofNat 10679417405, Int.negSucc 12690938774, Int.negSucc 4473417066,
    Int.negSucc 403584375, Int.negSucc 12640710536, Int.ofNat 9302031405, Int.ofNat 2235071300, Int.ofNat 3459037173, Int.ofNat 12384664994, Int.negSucc 7847347169, Int.negSucc 10848459693,
    Int.negSucc 8951323464, Int.negSucc 14517882687, Int.ofNat 4063816437, Int.ofNat 22940550649, Int.ofNat 20522076355, Int.ofNat 3462633409, Int.negSucc 11881233518, Int.negSucc 10141251950,
    Int.negSucc 2110838628, Int.ofNat 602212884, Int.ofNat 667245504, Int.ofNat 366846722, Int.ofNat 61257029, Int.ofNat 15638097, Int.ofNat 718349, Int.ofNat 113550,
    Int.ofNat 2170, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2431393174, Int.ofNat 5812947215, Int.negSucc 5276677254, Int.ofNat 7186448235, Int.negSucc 6384427473, Int.ofNat 9688124983, Int.negSucc 7728411403, Int.ofNat 12645337096,
    Int.negSucc 8430067214, Int.ofNat 14728394908, Int.negSucc 7279718651, Int.ofNat 14008214695, Int.negSucc 3361666236, Int.ofNat 8796395964, Int.ofNat 2653961601, Int.negSucc 542799486,
    Int.ofNat 7400416537, Int.negSucc 9889849604, Int.ofNat 6142188351, Int.negSucc 12524567155, Int.negSucc 1851986840, Int.negSucc 5042119746, Int.negSucc 8303575127, Int.ofNat 6250965439,
    Int.negSucc 2656103894, Int.ofNat 8805403312, Int.ofNat 8763372796, Int.negSucc 1140492781, Int.ofNat 3041413376, Int.negSucc 11052629268, Int.negSucc 15586513734, Int.negSucc 6748971347,
    Int.negSucc 4857770806, Int.ofNat 10144827441, Int.ofNat 21205455507, Int.ofNat 15241246999, Int.ofNat 1347024672, Int.negSucc 11038923182, Int.negSucc 9495106081, Int.negSucc 2015098809,
    Int.ofNat 591016138, Int.ofNat 665878013, Int.ofNat 380778450, Int.ofNat 64797462, Int.ofNat 17103513, Int.ofNat 798511, Int.ofNat 130029, Int.ofNat 2540,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5807601640, Int.negSucc 2233821406, Int.ofNat 11427121278, Int.negSucc 1926697434, Int.ofNat 10705623241, Int.negSucc 1218317319, Int.ofNat 9018871430, Int.negSucc 8189814,
    Int.ofNat 5827294275, Int.ofNat 1613719617, Int.ofNat 879936590, Int.ofNat 3099252967, Int.negSucc 5146762119, Int.ofNat 3346514538, Int.negSucc 10109771719, Int.ofNat 1273758130,
    Int.negSucc 10826919907, Int.negSucc 2651108245, Int.negSucc 5332813217, Int.negSucc 5073789766, Int.ofNat 3844338319, Int.negSucc 1770727736, Int.ofNat 9183874877, Int.ofNat 5563159898,
    Int.ofNat 4291600815, Int.ofNat 5962308788, Int.negSucc 7128959854, Int.negSucc 6716354203, Int.negSucc 11752672578, Int.negSucc 14107279742, Int.negSucc 1294738632, Int.ofNat 3837241451,
    Int.ofNat 13561945181, Int.ofNat 18256745774, Int.ofNat 9669816271, Int.negSucc 1092091186, Int.negSucc 9944285705, Int.negSucc 8432899925, Int.negSucc 1780293196, Int.ofNat 585950097,
    Int.ofNat 639475937, Int.ofNat 378611227, Int.ofNat 65497586, Int.ofNat 17870487, Int.ofNat 848197, Int.ofNat 142268, Int.ofNat 2843, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 353038541, Int.negSucc 2080005512, Int.ofNat 685146880, Int.negSucc 2963508219, Int.ofNat 595093848, Int.negSucc 4640696472, Int.ofNat 350500716, Int.negSucc 6822160681,
    Int.negSucc 185284874, Int.negSucc 8847073625, Int.negSucc 1128107469, Int.negSucc 9594616166, Int.negSucc 2366751448, Int.negSucc 7756027812, Int.negSucc 3251296843, Int.negSucc 2739851917,
    Int.negSucc 2526021560, Int.ofNat 3989588935, Int.ofNat 765154706, Int.ofNat 8385266903, Int.ofNat 5145100206, Int.ofNat 5999667721, Int.ofNat 5535590701, Int.negSucc 3077513187,
    Int.negSucc 2255684754, Int.negSucc 11169861014, Int.negSucc 11945747923, Int.negSucc 8412907873, Int.negSucc 7875388288, Int.ofNat 4970490712, Int.ofNat 10061174636, Int.ofNat 13841861309,
    Int.ofNat 14100958690, Int.ofNat 4562277973, Int.negSucc 3294533277, Int.negSucc 8646572629, Int.negSucc 7088906655, Int.negSucc 1449111210, Int.ofNat 583064130, Int.ofNat 591054345,
    Int.ofNat 360630060, Int.ofNat 63265215, Int.ofNat 17838387, Int.ofNat 861011, Int.ofNat 148740, Int.ofNat 3041, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4008520081, Int.negSucc 3182171881, Int.negSucc 7963910345, Int.negSucc 3228508969, Int.negSucc 7704274721, Int.negSucc 3259549258, Int.negSucc 6950129721, Int.negSucc 3134490916,
    Int.negSucc 5292598853, Int.negSucc 2612594019, Int.negSucc 2396375955, Int.negSucc 1376127520, Int.ofNat 1618444913, Int.ofNat 802711700, Int.ofNat 5700640024, Int.ofNat 3638621486,
    Int.ofNat 7723296354, Int.ofNat 5755065741, Int.ofNat 5380491797, Int.ofNat 4676266282, Int.negSucc 1583916627, Int.negSucc 1296676742, Int.negSucc 9221193688, Int.negSucc 9285879133,
    Int.negSucc 10583459944, Int.negSucc 10691082511, Int.negSucc 2129106605, Int.ofNat 147551597, Int.ofNat 9586774220, Int.ofNat 12848171219, Int.ofNat 11486958561, Int.ofNat 9239021781,
    Int.ofNat 479401042, Int.negSucc 4835448782, Int.negSucc 7214001692, Int.negSucc 5619673988, Int.negSucc 1075804468, Int.ofNat 575298123, Int.ofNat 525724774, Int.ofNat 329047467,
    Int.ofNat 58393430, Int.ofNat 17011440, Int.ofNat 835261, Int.ofNat 148602, Int.ofNat 3110, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 90944729, Int.ofNat 412317832, Int.ofNat 15117279, Int.ofNat 1028622763, Int.ofNat 618254760, Int.ofNat 2235168538, Int.ofNat 1644455665, Int.ofNat 3905231775,
    Int.ofNat 3051608337, Int.ofNat 5677560203, Int.ofNat 4621518046, Int.ofNat 6828043311, Int.ofNat 5808533464, Int.ofNat 6306661417, Int.ofNat 5663106672, Int.ofNat 3177219949,
    Int.ofNat 3093911706, Int.negSucc 2431198589, Int.negSucc 2204296004, Int.negSucc 8313480249, Int.negSucc 8293452046, Int.negSucc 10404081060, Int.negSucc 10505799326, Int.negSucc 5519304261,
    Int.negSucc 4572720327, Int.ofNat 4372631778, Int.ofNat 6790020141, Int.ofNat 11166000485, Int.ofNat 12203544978, Int.ofNat 7624718560, Int.ofNat 4461079492, Int.negSucc 2290142619,
    Int.negSucc 5517988713, Int.negSucc 5736517786, Int.negSucc 4177036941, Int.negSucc 713303625, Int.ofNat 555377609, Int.ofNat 449855307, Int.ofNat 287561652, Int.ofNat 51497825,
    Int.ofNat 15497821, Int.ofNat 774326, Int.ofNat 141871, Int.ofNat 3041, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3082783622, Int.ofNat 5922533371, Int.ofNat 6169869189, Int.ofNat 6036503061, Int.ofNat 6108034041, Int.ofNat 6147350246, Int.ofNat 5755171870, Int.ofNat 6004907165,
    Int.ofNat 4753370373, Int.ofNat 5220501465, Int.ofNat 2701721736, Int.ofNat 3332289628, Int.negSucc 609841944, Int.ofNat 30909060, Int.negSucc 4806886234, Int.negSucc 4395469376,
    Int.negSucc 8551144671, Int.negSucc 8535862197, Int.negSucc 9646413838, Int.negSucc 9815739438, Int.negSucc 6198750934, Int.negSucc 5846285716, Int.ofNat 1277451084, Int.ofNat 2673955317,
    Int.ofNat 8529077512, Int.ofNat 10008038652, Int.ofNat 9757749561, Int.ofNat 9084733005, Int.ofNat 3521662843, Int.ofNat 528847964, Int.negSucc 3739647985, Int.negSucc 5382159337,
    Int.negSucc 4315912104, Int.negSucc 2884682933, Int.negSucc 402522838, Int.ofNat 518604488, Int.ofNat 370112453, Int.ofNat 240654218, Int.ofNat 43389608, Int.ofNat 13486572,
    Int.ofNat 685928, Int.ofNat 129424, Int.ofNat 2843, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 1364871901, Int.ofNat 379409030, Int.ofNat 2483471253, Int.negSucc 178689435, Int.ofNat 1709752179, Int.negSucc 1323399658, Int.ofNat 325083710, Int.negSucc 3057680821,
    Int.negSucc 1731447691, Int.negSucc 5248112799, Int.negSucc 4362822473, Int.negSucc 7474861370, Int.negSucc 7123884056, Int.negSucc 8921715292, Int.negSucc 9064440710, Int.negSucc 8477901087,
    Int.negSucc 8826502874, Int.negSucc 5257462825, Int.negSucc 5296100495, Int.ofNat 466725339, Int.ofNat 1144219370, Int.ofNat 6493245496, Int.ofNat 7576761609, Int.ofNat 9262888398,
    Int.ofNat 9530288961, Int.ofNat 6485493792, Int.ofNat 4956353232, Int.ofNat 164984083, Int.negSucc 2089921094, Int.negSucc 4088850138, Int.negSucc 4642217415, Int.negSucc 3046985595,
    Int.negSucc 1822926036, Int.negSucc 166510467, Int.ofNat 464496951, Int.ofNat 292565006, Int.ofNat 192808994, Int.ofNat 34920437, Int.ofNat 11209089, Int.ofNat 580541,
    Int.ofNat 112809, Int.ofNat 2540, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3603157844, Int.negSucc 5914023435, Int.negSucc 7350594340, Int.negSucc 6341735216, Int.negSucc 7731420983, Int.negSucc 7110164527, Int.negSucc 8180815955, Int.negSucc 8011167027,
    Int.negSucc 8390302245, Int.negSucc 8666403486, Int.negSucc 7910780187, Int.negSucc 8512437225, Int.negSucc 6240703453, Int.negSucc 6906199874, Int.negSucc 3069803993, Int.negSucc 3445477285,
    Int.ofNat 1328232723, Int.ofNat 1502598209, Int.ofNat 5757105488, Int.ofNat 6360274288, Int.ofNat 8258295593, Int.ofNat 8642095466, Int.ofNat 7178689681, Int.ofNat 6556878134,
    Int.ofNat 2812547297, Int.ofNat 1191019181, Int.negSucc 1953854126, Int.negSucc 3326377670, Int.negSucc 3685177825, Int.negSucc 3588025331, Int.negSucc 1998183523, Int.negSucc 1024118682,
    Int.negSucc 10124907, Int.ofNat 396813769, Int.ofNat 221999727, Int.ofNat 147836241, Int.ofNat 26839504, Int.ofNat 8895947, Int.ofNat 469365, Int.ofNat 93934,
    Int.ofNat 2170, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3942420964, Int.negSucc 6572776650, Int.negSucc 7804173711, Int.negSucc 6269160691, Int.negSucc 7506504292, Int.negSucc 5575718217, Int.negSucc 6832485077, Int.negSucc 4346076684,
    Int.negSucc 5551790813, Int.negSucc 2438820270, Int.negSucc 3446207525, Int.ofNat 163860237, Int.negSucc 467211449, Int.ofNat 3195302122, Int.ofNat 3048148271, Int.ofNat 5977767762,
    Int.ofNat 6216893044, Int.ofNat 7490697360, Int.ofNat 7740416164, Int.ofNat 6804108398, Int.ofNat 6554048154, Int.ofNat 3831016202, Int.ofNat 2853357094, Int.negSucc 119657622,
    Int.negSucc 1371118078, Int.negSucc 2829288752, Int.negSucc 3444881498, Int.negSucc 2895797029, Int.negSucc 2490672977, Int.negSucc 1199846221, Int.negSucc 478249680, Int.ofNat 75929411,
    Int.ofNat 322191568, Int.ofNat 161541686, Int.ofNat 108435294, Int.ofNat 19694821, Int.ofNat 6740012, Int.ofNat 362423, Int.ofNat 74707, Int.ofNat 1771,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 90895688, Int.negSucc 1773133974, Int.ofNat 414174832, Int.negSucc 1284110129, Int.ofNat 1105075306, Int.negSucc 297041717, Int.ofNat 2220685866, Int.ofNat 1171523916,
    Int.ofNat 3657381758, Int.ofNat 3013393593, Int.ofNat 5185313507, Int.ofNat 4948157816, Int.ofNat 6411201359, Int.ofNat 6475745772, Int.ofNat 6819066444, Int.ofNat 6946303586,
    Int.ofNat 5951526380, Int.ofNat 5830059897, Int.ofNat 3729056315, Int.ofNat 3157225781, Int.ofNat 743452535, Int.negSucc 150738468, Int.negSucc 1805851120, Int.negSucc 2539839682,
    Int.negSucc 2775729720, Int.negSucc 2876166384, Int.negSucc 2022887511, Int.negSucc 1541111481, Int.negSucc 643911529, Int.negSucc 145673570, Int.ofNat 108917955, Int.ofNat 248105574,
    Int.ofNat 112600727, Int.ofNat 76046844, Int.ofNat 13793401, Int.ofNat 4873568, Int.ofNat 267197, Int.ofNat 56736, Int.ofNat 1381, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2220232069, Int.ofNat 5323016140, Int.ofNat 4584268104, Int.ofNat 5510756269, Int.ofNat 4983559074, Int.ofNat 5818897099, Int.ofNat 5535654452, Int.ofNat 6108690277,
    Int.ofNat 6054623618, Int.ofNat 6173163987, Int.ofNat 6271607226, Int.ofNat 5768444838, Int.ofNat 5878819252, Int.ofNat 4695018839, Int.ofNat 4645693735, Int.ofNat 2929747597,
    Int.ofNat 2599154289, Int.ofNat 756423287, Int.ofNat 177896829, Int.negSucc 1223549888, Int.negSucc 1815891717, Int.negSucc 2323657104, Int.negSucc 2608296673, Int.negSucc 2215677659,
    Int.negSucc 2043712470, Int.negSucc 1260767696, Int.negSucc 831080832, Int.negSucc 293545863, Int.ofNat 27502192, Int.ofNat 108004598, Int.ofNat 180966225, Int.ofNat 75096293,
    Int.ofNat 50964292, Int.ofNat 9216539, Int.ofNat 3362011, Int.ofNat 188025, Int.ofNat 41133, Int.ofNat 1029, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2641171708, Int.ofNat 5571856016, Int.ofNat 5226442596, Int.ofNat 5505121289, Int.ofNat 5036233075, Int.ofNat 5316659572, Int.ofNat 4650433021, Int.ofNat 4908208439,
    Int.ofNat 3989791138, Int.ofNat 4167711404, Int.ofNat 2996308379, Int.ofNat 3023266853, Int.ofNat 1689155651, Int.ofNat 1517383043, Int.ofNat 219272037, Int.negSucc 128582498,
    Int.negSucc 1118133166, Int.negSucc 1520968893, Int.negSucc 1962884579, Int.negSucc 2233588670, Int.negSucc 2071802340, Int.negSucc 2065714945, Int.negSucc 1513840539, Int.negSucc 1251253003,
    Int.negSucc 695056454, Int.negSucc 368223947, Int.negSucc 97630399, Int.ofNat 95663254, Int.ofNat 89844372, Int.ofNat 124926232, Int.ofNat 47862621, Int.ofNat 32617277,
    Int.ofNat 5872893, Int.ofNat 2211772, Int.ofNat 126243, Int.ofNat 28457, Int.ofNat 732, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1431370595, Int.ofNat 2293383964, Int.ofNat 2757536001, Int.ofNat 2085699992, Int.ofNat 2436963710, Int.ofNat 1669928074, Int.ofNat 1893089116, Int.ofNat 1056686586,
    Int.ofNat 1134879146, Int.ofNat 287523388, Int.ofNat 216544120, Int.negSucc 544703649, Int.negSucc 737672677, Int.negSucc 1289935083, Int.negSucc 1533867046, Int.negSucc 1768259165,
    Int.negSucc 1957961482, Int.negSucc 1839648320, Int.negSucc 1877945606, Int.negSucc 1494039384, Int.negSucc 1352651185, Int.negSucc 898333745, Int.negSucc 650857412, Int.negSucc 329997601,
    Int.negSucc 108386688, Int.negSucc 4501310, Int.ofNat 104362917, Int.ofNat 66396878, Int.ofNat 81577515, Int.ofNat 29116903, Int.ofNat 19921324, Int.ofNat 3567046,
    Int.ofNat 1386976, Int.ofNat 80838, Int.ofNat 18780, Int.ofNat 497, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 81492397, Int.ofNat 267655060, Int.ofNat 99914461, Int.ofNat 117011847, Int.negSucc 81947693, Int.negSucc 169945692, Int.negSucc 358717979, Int.negSucc 558659711,
    Int.negSucc 686007640, Int.negSucc 986493278, Int.negSucc 997363004, Int.negSucc 1360922249, Int.negSucc 1211754615, Int.negSucc 1574043842, Int.negSucc 1255562310, Int.negSucc 1539635531,
    Int.negSucc 1096887754, Int.negSucc 1244035422, Int.negSucc 775974124, Int.negSucc 779572733, Int.negSucc 404031336, Int.negSucc 319072876, Int.negSucc 112138719, Int.negSucc 21138207,
    Int.ofNat 27585403, Int.ofNat 72630144, Int.ofNat 42890831, Int.ofNat 47375900, Int.ofNat 16542414, Int.ofNat 11360429, Int.ofNat 2052333, Int.ofNat 824707,
    Int.ofNat 49226, Int.ofNat 11817, Int.ofNat 322, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_6_r3_e0_M : List (List Int) := c2_LHB_6_r3_e0_p0 ++ c2_LHB_6_r3_e0_p1 ++ c2_LHB_6_r3_e0_p2 ++ c2_LHB_6_r3_e0_p3 ++ c2_LHB_6_r3_e0_p4 ++ c2_LHB_6_r3_e0_p5 ++ c2_LHB_6_r3_e0_p6
private def c2_LHB_6_r3_e0 : List (List Int) × Nat := (c2_LHB_6_r3_e0_M, 268537903209494461)
private def c2_LHB_6_r3 : List (List (List Int) × Nat) := [c2_LHB_6_r3_e0]

private def c2_LHB_6_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x1390ce70ac9218e3b940 0x2dc28e0c4fea27941699 true 0x3ea354ecd19293ef3e06931056771d6b9200e507f293669a49ba9100519fcbd389000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102a299da424d7f262a62e84ec224df23d6a59c7c18ae60c6d8fc67cba1d04bb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c1db67feb1db35a0ddd9ea9dabc9dd9e3ac707cc8f4aa1ec17fe66dab37e4787c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000243a5c41d7b4e6178654c573c8c862bbb281836b6ee8fe53225241d8c37f91e4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002773e3cc0818600e12f4b06620f5602067829439b2ab326d15121b66f856a1b7a9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce41f6cd238086f1aa9dd48206a7f40f29596a6456a32920bab667b4ba9c5a29c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d17a558f21b6f15f512fe06e0cfe8ef4c73e28a766c8cdd3f22b4b7d4bcdddd5e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf33a63090ab1e318b621362c1a5b2d1300b47a633cf844cdd7ccf565c1d0b58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d57231447d53ab1f0048516cf268511817fd4d737de1e5a5ab8ece258e4f2dc518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001edf14cd8f72e28bdfe32a134aa1eacca93e3f1e2a3a87d6a496c59e5668bac92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e27724d37a8c338f586d40fc9c89fda0aea5ee3b6c8795cdace68b40d8d687ecc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001423fe32e6c2f73c6a9bb31c4a92a925b79c18318a56655d390f591bda6f8e6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e7d0b31c70a7b1a2ea4a1cb5dfb2c75b7b77db4bdd548ae923c37e59a4933550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087c620fad2b25dd0cf56dbf94f651443bdefd242ba0b8a59655c3fbf12b1e9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ca2678d60aa01cbc901e92eab58ab1d98d45b034dffaa674e7bffbd12ee9050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002731b69de2b46ea62db709708a2908f66a62099be83f89786a28baf173ee58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebb40e8a394e8b06da149dd5682449510ad002484e6d99103b16e5f74584a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081468f8225ea760635b145895a2f11020b0c7a5ac49730b139e2a54dc18bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218eacba8dbaaaaf743436eb7ae7b4ccd0963bc4964b96f6c9a9792692c2580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139c69ced5f3b5266779dfca50675f997d4a2f4d9f30494932a0fa280f8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e6346b5670fa8bcd202a8147ba417e13c1a52ea43642bf8ab545caccf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023cfba0b3e4ee903489cb87ee163a2e683d98f76dc5df55d6517c9ebbf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cf30252b35913b0391e00913fb82ecd9f38fc5e139bd51eee7e78f70a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003202706bff34a06409db92d693d5798594fb9c359a1c49f390388dd28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fc37c7806381161788f546ffaeabe46472409b2a9d613b2a855c873e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360a54c93e1d1c16deaa7938cdd99cfe3d7c76023757fb20dfe007f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000411195bdf7591702b4498322cc47dc998f0cad2979e56fa0be71cee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d8dceb523627dcb33a1b3ec104fc3265dc014bcb40201a2ef0fea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0617ec38c77fbbe37a74d0715dd0ef7cb0a1d1222a7d142421990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e19b2ad3374badd447632d84a4bb3c72ff88438183a6020a0f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000158e5bf60f67b077ded7f87848b11261e9965b7e53133535cddc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9e61b40fe289912ce20c32b1ec8d8982395a6a43be5469eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c9668bedbe5dc58eb74d9f7290f205b783da10ff503b27c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065b5977b606253e7bca843104802b37bc63af439540beee3400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d6f8703418fe6b4e639666a8178b610f0362303a800269e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002054f277e3f572bed26caa533ba77612f45d26604d8c7a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9442e701a0b6a725670b885fb4378541b2e75b9b3df44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f73b62aa677a38e1fbc50e63f8889d45b641d293d5f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e33f3d723e4788334c844f204dd3950b161193b1590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180dc8b589f62599917373f1fb34bbead9e56b549bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a8409b9018463d2b790b5d7c72946ec32e40b794900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036b942cd7c840f5cf4d02e8632c0ee1a1395f30800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7897ba1d36de47cc3a3e1d32345bed16cc75920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005baddfefdc1f2969577f88e8d921ce326328140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2d8d4323b0ace2b4520390d00e8b1b2cd0be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d99ba8b170dff869f668187644294de61c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6bbc2ce305c47505c7033a437ce309a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005968d3669a3a2bfbea66166bf71fc102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084a5b26b416a04d60f4bf0d007e7c92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e6e05e7d3e82bd972d447c4e202838000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff0d5f15a3313ea7d3cdd71a27ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d832272fa19367195d29bbc173800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086ac51fea8bb95118eee1b03a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a73d55aa64fb0b06830534b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bfb915cf9cc1a8588c19c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002215041f1353b3e6b7f5 0x1f51aa7668c949f79f0349882b3b8eb5c9007283f949b34d24dd488028cfe5e9c4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089b987308025341eb7f66d60e0bf829b9bc897fd6db58a3438fc5cadf8e367324000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144cbb390a80628427b57fbbc2865416e0fa810f6afd5ac38e8483e1b2212555932000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000646cb4d44fb91aa18047b6a2c73ac29981bcea7cf6c34f71c9e387ac7a1451add00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cba12841f64d894da679c919b09c94064910e2b56331708cc3ee1fef376d5362800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ec401b5ab77564f5afae32e2e499766df9f22f5db25db36b96cb7f0b68b015280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000530002bda5a469a83d75e04245199021b2ab953114cb13497fdf15a8ce45f6a67a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f9a9352556342e8de4c561668226fdec51c02aabe1f59a547c59e77ddc326fcb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f57d3680993b9d491b8a2a15c82ce17df4b1b502071d4a63afddbae42304c1b6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a75819f2af83cfc629f8a393ce1c7dba91645f16d89eede6b57de4cb897f5fa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e35dc4d8f6dc5a61b91fde098f9010aefd562da20b73a62de63810ba7e779ffa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbfe8c7630cb05fea12ca0ba9978bdfa8c66aa00e20edc071401c2137b072e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ac5238c8faef502d3d3bfd64edf1850241c23aadf4bde53c79f011c94b86344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c41e6cdbb21d5cd1f6c741cd811b225020f6c27db83ca791fc3c3029407d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f16b9ee9610b411b50c4131b0c5cde60bd2cd8354b6cf8c3bbe5d2d5b09c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128588b2cf8c90fc448429dc5f5946c7c894aa0b0f407ae4b2cb68a035af7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c319e6173759ae32902962a16749c4824925c3f4409617c6452b8fe8a0d2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000343cff86c914358ef64af9689c20ca1e24234a159c49fcad9c5546cf25b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6555bb872b8e597913b3ce91bc0e130e0dc4944a065593330c90c16adae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006db78aeb22507f943b60f02a5e15453e51a0078ec8d68567855f7f15624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001139b53e24abe6963f65ae0e8e15581acadcd95d3f78619ae9985d0d6d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aee726e1236c4e366020c5dfb95d77624116b35419aa56870380747cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001430eb44b04230fee176339ed012e2b27ee0a3472a9b969924a68d7db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6975bcaaf89585f32c5c902ef5541c790a966fd7b0f85aeeed9340e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128cc72931d882b18f6b5a5189c66208eeee2f8a385640255dd12baa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cca533a71e115807ae61b27afbe7437cd50ee16e708531a04ca495c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d74ecb78f4f25f1ef7864393c0e5bae328ce2a2217bc907ca6a22800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098ab2c71faae7beeb61e82b315149807a3d5647bd56299e7562ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007be55757f2307fea0026e5cb033f011d8de67861577aef6c614c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005963eebdd5d9f78eae1f96f513aec386333c4e298d987a807978000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a8a90711dd30b6282cd172b9bdb1ef85275ae43370e03f56e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002917db4f003cd647ac1bdfede9bbe57d4e3de7c20500f20568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149306ddb0e8492c6fbcb5fd936ee122e33916cfa20928802800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecab8446c440f50fa4f5b2c6be351cf4331f8c4e3ac40548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e8f0074d90f1394f42b83a79900bc7ac877e6fa6e8dd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000425005484027e7085a30837a9ef78742d5df29dc57963600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001554ac3a5ead982596737a0b2e016a1ffd056b40355168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e52ff10c7510e84c98a28556ead502b8ab90611869800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bc4550e72fe54db23c3b1a54a5d1757b0bb91b0a840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a2b4a1218e011b4629029e389f419b4d31eb26660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc5ca26809406789db021ada9f97b546a5d948c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b84caffc7e17f0ba310088267619f375a6069800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb35188daa79d7b89772f0a5402d49b7cab5ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068cf68f988f3aca54424470b7287ac4c43e8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7a43653ffebf68133ec081d0672820d1a78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000683417c6957aa35f96a58dd4fb100d5ef200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b30511621548eec6918b2dc591321fab40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004494382e4535339fbbce91a82eadfca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000560e16b0a947a039f66ebe328fbe7b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4187948e6a86f9b7e13c6314c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000165a09eea2c04d7fa073722a251c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056dedc2aace7b0e2de0fcdbbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d1c80a62072652732694d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056f43ec77f1091e7fb6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025388cd4ca0c31f443ce 0x469f6c6d5a5e03832d5dd3674e57728ed441af55d13248456d850ab219f73530dc601de22eab915659b166458aa0180e37d25a60c1 0x20a34855006fc1373c02113b748673c173f07a6fd3478080aa6b2a11323d0d182c07cad2c068fc279becc06361515ffe0cd87d585e,
  BSMonomPM.mk 56 0x15041bc009368703cd13 0x2a7d78ca9c22854a1990 true 0x97c0bb34d049a3f6e8114e8473df10d3f4be59abf0cb7543c2d18eff38d3aca45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134467ac32adea6e7d7656e43b1dad6d4a47449e7164564c2686f9ff05c4b5664ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a0df26045340346b628e0ba3aa0aa41c26411e077bc1178a6c8f51bdc6fcce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000647c1cf3eeea97187e7b821573789170e48076e0d5b2f7396c350bbfcb4374cb538000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301ef42a9bbf58e59fa205a9d36d0661dae6ecbe0991bd6f3b7167d028c0124a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c95cea88017ea2810640e7ccba7bcc1ab518c01a5b6a9d96eb4767fda238d2774a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000901a1537e944f5b36c7d7fb008d0ed8771b7729fe8ee5f45a322f8c161bd7ef200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf23ba9d338bdf5eac858bacf55fbcfd4fe3eb0058bc77daf872bbded51fbc3ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4d12b66be33949cd04d18be97f36da47aa76f038bdaec9a82b909a0d106b52c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eb450b961254c5bf62e68a6c7988a0b27864edbffe9cdbc9ff932e36616f37984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095cda3006332cc37386a05c274b1e2abe4509302abfbbd3eb91e4ca09203e690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003259803e19def58ff19b9941689a61c3a6036408d832705ff466f754aab13f13600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471830fb4913d8494aba8fa656e734f52b37502c259617611ff06fe744fa9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc7ef93426fbb0dc51ce14b292348acd0b5aaa05c928abe4bb36675a67e1bb70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001697f2519aa01fef43db9908ae12f332d29cfe476644adb0eba357e06567c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4df52748599613551c91861bbc6f3d09abd81dd247973ff7389222df18881000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c47d1ad4bdb8648b73c218bb12c6888b0963582a397e4ecf94fb93092f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064931a086e1d6b2a78ee3eb20076aa8d0288846ffb309491614280fd22e7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d22c091e48295f3c643f2fb5f88ef338bf399ffbe2a7802f45a2066b87e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b07127b74ea187eeb63caea69372303b0879410eb257af84bd9e69f816fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019860f2808634ab3e8e6dafd1da0ce6526159e15071fa674dcc9f8d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed97400dd8365d6d8e3a55d44c6c25e065a5ef041d5241b3d8edb073530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025bcb4b0c2f86dcb19bc1c2e13f848a81a1daf1fc9be58c1897f3a3a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f86a80092d653db06b67448943508c35344f82a6a834cd6eb02b7de498000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b0c0b7f0a2ceae02789c5b19fd9bf202dcddfe22034cbb3c1124510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb42f7d22fe7aa0d95299a2b9e45fdc7d4a15958e8ed1f6d842e4ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026423eba21d0fc6a3c9f8e0343667d3872088968a11b145bfc449e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082c14aeb6bb0ba713246311dec0961aa8335fceba9756094c2c4370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa99ec0237399f1d15213cbcd27608f107639299fa19f14f67d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000423c33f94a0d0b8928c703d2627f94fab6eca626e85b704de3da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9defc16f879ceb105cb2ac1dc6080aaf1bb9486ec045f6a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a6290a207072ecae85f232e5ff94d7ba4cfa88c89630b79f18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064de5684d2b4bae06d7fe4e6ba4802031c692f6362c90c2d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a7cd03147554d86b82407df56d98f5b9f8cb91d9b29cf5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221d769b5d6ee1f44b78d77480b0255b33d5863b31727b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe35302eefacbdc2ebe79f675b467923b9cea14ff7b60e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fbd67b9ba38bbb577c8eba0dc15c6c79dadaba712ae8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ed1a333eb8b3455fdf17af0539b9153ddb2d4ef0f6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1fa4e5f6aea57f699f872a83312a5d60f5f40b2c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d49fcabef66e797ef1f8b93d9f45021057084d755e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000475684fbe9843b63238bf9db3c6fbc103a076ffcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f0a71a06b422bcc60f3c7b4b95bac4ca92870f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808ce7ab0cf462c758b36ac38950e8dd2c175200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019cdc2db166b903b0d0d8842332738e1d9a28400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3d5e38c67efd73fa8db2b05ae7c811cf8b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a9c7d68bf5b3133d2a44582da0b7312f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b2e649f8b63e0fca35b08c5f981b8560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a97f2d2cc7541114c258212d744fd188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047c0989408cbf851f93a6d2664256a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000332ec0bc8e3024ef8c65f4d6db7ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131512ce3500ad7f0b9b437859cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000804fa4a753140237162a2b878c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e30d3505fd50e532163a94700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007450a537e861d89766bc1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0aab9fe2e031493f15 0x4cd2eb9e04945687b908bfd0fe2273d72bca6a87ad2b6ac66f6532bd419428bad0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093d8cf1597ed7d4c2f79927a59d8ead333fc5f915bebc5e05fcda35f18d88800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330e664c03e2ba585b6b695c093d95009223242a4077d3832fdd32b2fcd4040b646000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125e6183df1ecdd3478cc9e0c020f5081253b92f6d7f5b25dafe86dc153c92d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ca18abbc8303ae4e0c2f045efa85c2a1bf4b68c3e5e9a7225017ed45faa101009c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d97183d6a30f47d8937b61ed3e746ce6697da98f437db7c5a217bb67f8a9ef500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db88fd4c4ef77fa60539442d91b052ec3f9a5bc71a24c95ed9c77794841686e49c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6ea1f6c47d4c5c25e67b55cf7587d7c2164834cfd9a914e0baf526de10dc88b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abc505b15637033022d44e67dda82adc90882cddf70d57534eb715093263812ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7330dff0f79af4db4030ae90cc1a5ede3115fc5fede2fa3790d411dd86b552c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053f214d3365038b79bc817c6433c9fa4dde7044c8f512e0d02ad5b500eb915ca2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cea8288b8d6bd61f9a6c07e555ddbd48e37de37be7c94784d83608b3625cea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b84cdb2fc6e6eb4428a8c7add40bc4d323a0659984b54ddbf49466a775e31b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029fe68a56c738d909386dc55e0e0c49cadf9cd8e36a9fe50b7d4d70c4ef3f58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065a54e1e80c6c2bd9ee4bd67b4284345fc7e45f72b2d74d94c51a29160554b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b221b34c65ece4523d6ed2779072deb1cb8612012b0e1582e5556bf63232e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111bb4cfdd2c37c5339ca1db8b1f47da91b7bcdf7de127d002742d63d2eaeb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d4bfd07bf9b9ba7ca1c827212bfbc025fe5e4a200ca7d8ef4ee504f0e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022740632ec6e0e3833cf7ebaf5384e044c9e004522844c23f803f7fdf9ffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bdda3db3475a8c4d94dc869c08bfc9cd6c32e18dbba7fce685bea10fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034dd44e3e105223331dd818e2814d7637a7b05b141b4c4b98fa56099d9c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000805479f6bee1022c92117f9ed17c331227b01cdefb1fed06c3c26a73500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea6cd5250b0ff5a0ec8e8618888b4b39169e1b0fbf9babfad16e2f768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a66a5dd7d665a91bb42132ada07022329de45786b6e79634e3eecd330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e77c9417b95841def6d82b27a91a195ec6b2adca5ddcf1f03bf823c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a764d0a8b5f5b6d55a9138ff8fc96cfa64cd2d2d21d29c307ad183400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029fe5777d2407175ac220b933959d4610c568908e463b94a494c72900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a969b837125f4050243b917fb8d66fe47c815ad10da54c4c1d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f8a65c81be799be1cabad864be13fc1d6f39b18a738720f73ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515d24086604b16863686ddc59008e00d38f734bf8370ec583f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac5a237b46064ce90ea4bc6cacc63e02a32d355dea77e1c19e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002792400686464661f9d6221d4ecbfad6692f708fee9d4b6eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ccb6a558ed49c6146ad8e0514c9e27897c369fa6d2f1ff5a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1f814ccdbe97339f50535efa5527842332cca331a68ce40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bab27828aebffeaf8d47d656ae1fece801755be95765a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484bcf0a508daf4f8f309cdfb7b22f6f2bcf406096102e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e45ad8af27c7e5355fd57118ffb8fa82cff93593d5980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010baec57b93d6076c839a06307fdb8194ff87f5067c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009347dd11dd90cbac15bfde33697faaa0d835b16da0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f460df4332c9773a40cf70f0da3347bf6169d63d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c60d64905fd712642eab83ccfa86dd4d9e2ebe34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063b7e1c43acfa8f27ecfa91686546954b097cfe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018e2d3ec0dd27383fc57437a09f0599a0f996dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009804ceb3563673fb4c1bdd48d9c4f02c6c99e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184f66d0e03d559a34b41fc318dfbd0e8d9f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f9fd85a95d7a68d21df9296c86181276700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb73719d7d758c2336ba8c9b361971f8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b372cb1d2fd453f11f60de131c6194000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006424a4e1c7b98e7dad124a1a12e3a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c963727f8d442ee84ba7081446200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001640594412d8333c35aaea9de83c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007044010677a69d0d7b96fcd0d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002477d7b289a13367c7dc9968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054603849eb2fdf4a17d5a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e9ee9bcb1785d2520e3 0xab6ab64373aa8625066a674cb5f93571cb4055cf7884ffb12554d63ecba66a320c12184fa9279c3ad3039bc887423e95121269a461 0x500e50744148733adc86a634ec17cae9aa5d98df1883675ba13eefa14ec962d1294ace2373b7e7fd022e2cffc9718d606a73a4f649,
  BSMonomPM.mk 56 0x129408e715c702d7eb65 0x258549a17b58f0bebce5 true 0x7a86668efe104ddb6baef29c878c4daaafc05003014c134068c1c95054ee6e04bd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fc0435acc6bfa4d55219861d63d03c4292aba50664729bab5b9d03e254a9f2ed90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efb2ed4364b326b61ebe8a073596df8277917e2c9ddd6220da2f05384e9eb15a68400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149484fff78132f505bcfd26fafb247c15656be18f2330cdbba661595512667f10c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5b6225381cfe2cd229173e5568d6c570964abdf45b557fa02f434c4af80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fca3b4731fc20321ef0f8f83ac3b1cbeae5dbb9479472a2980027a20fc26df7d4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d36d34c61400fe564481b9b39f568f1bfe2b6a8f362062dd89a86d4ecc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007924d73f752e20d1ce3b851beed4357ea34bedc86d6050b82365526b5bc1840f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354e708e163b0e0fe4e08a495308f278c49f4043dbb4e6f4c4d223843ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026fe4d941b1a786dc8ee59bc0a5d1dfb274bf77f5d6351d9b8065f81f22eae0a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000485ab764063e6210c0ae37d98e45c2786d57c8e1938867e6affe3b5d59800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d8a2f94e9f820a930d03dce45c81ab711edc576f9562d4f529cb89033c45200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000366bd73e0e875a8d54139f7c7670e92d8f4bd477fd19ec54c33a5686ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176f4b932f41392274854eb31304ba36cc84a10e63463131646e1ff1691c93c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195af4d88cb8896b492085ccf8f436bf355f141fcc94e4fa328ef2ef380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e7af9d5ad76bff8b50722d826bdb81f1442d7a2a30e88aeda23d4d9183880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d98174f63c45ff5ac4e9c41faaa97afad16f2b626b660649097a266000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004656f242d27eba410d73ef17bf412be2d543238e84861e96373918f796a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b16b833f0824ddc9ce5f464df41e08300c527be90634e19b32a3ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000525ae999f15f6ab014a25c195b01cd61e592eecc976f184ac95ea06cd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043526c73bd4ecef5b16573446b5bb2a0bcacf692f6e61e65ac458a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b57e76a8764dff8aaedc629137af87ddce4b31ba8c0474e0d4375a3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b5ae8f35b76f12bda587ee4b98b59863f1bfbcd4e67b76e6f330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363682c5c2e6d75c8ceb596ec09d54e32b80bb241fa4bed9381125400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9688092faeb628703503520c3501d275e08acae0f1ae10a91a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec9eebd9681e2a2b2b1f7307d5d032ae0c83147083ec2bf5e4fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b04a6e2ed2b22d7367295a0fb7a17a74ea0ac2de9945b099400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcf5d2ef2fb5125daa68ab1fd4f7c046380afa5c2f15467e814000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008be0e7c69ace199f4fc5f5d6f13f008f6fbf22c1e9f891980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e18f2d67a07415f201e0bf02608f39389bda95997e17fe59400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054ca82ae7d74d52fc167e37dadd368eb4b9cc1159ebfba8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a1fe0c8b509c9c08cfb184e46c256b800b2276c20251fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000272d503be5de091370e3489873dc2507faf89c10e724e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a749ccfcd51a427332dc25babba49d34ff4f2733193780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db3d6dc0195a2d0a582735a97afc340258095578d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c44f5f3974e3905d831e7335e1e1c58c72a501bcce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003955b29f12e4be9943d1fb408e0c114d7e8e0cc3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184d346cadcf3f4565d37e90ab65ffd349b8022fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aff11bb8cff96b8a18b9f0d9f7eb225aaf6fb580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000232b447307adb7cc51dab3ff07230ebc00ccc9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180989f96033f35a53d1dcfe83ef41d0cef7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023bc7c74f28616a752f11aba13ea001815b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023d10a4bde1a8b5b268a358fd07207bd580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180abd96eab7ce20091c623d7e1492c11000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f481ad2744dcf9b76a30e3d91f367c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c7e34749f37fb1627e5cc0d45e1f9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123e8bd872d0e4edcf709264ad3c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212a33a1f23f015ece9773e4c848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476dbb6cd386b405f00890ffdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c7c36fdb4d248279a9a737f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bbd12fb9e5c110377d47c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab9de058a694ad60f31 0xf495bac1a5868e142d4ba1d0167d2232fb404996fa10e337f72fce37021ee735aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e68dbfa5c699e3893c22bbbe2188233a9f62daf55c5db53272ac9cecf5a18d650fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b5a454011170e7973dcb1b4130a0f2bc07e1000bdcf09e4a06a12313bcc345ac65000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001310ebe2cc69921efa6ec21b89fd89ec57aaee9d9e1536b776306e188900ccc8d49000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036776a642cc8a9cdb63480a564646afe02911c4ae040a07f6ac9ee0f660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133a3f3f5d17006d77cde08fdacf54ae70e0e024d9e74c73aa96dd59dd50f205ef88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cc618dc0f4eb4e269cf8cd728e1f8d7fc8d40fdfc7a6ae708b19cf6c9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8948fa6ef233dac01ceeaef33803b86e836de38695e9c5d0a8451c9fca5be97c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022aa27aa61b67eacf78e957fd4f3f17a1475686add2adb91958354e0dc500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047fe0d3c364944f5187e89765d5a796ae6427bdcff2443456cfcfea5baa5cb8b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000437f53d5ee3a3e83343df184935e30d3154ee3efa8820746a3355b3d69c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135b07268544382cbb4d82597b2e3064b5fe989bf6205995dc5fc460a575ed3980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004300274baad939f9d2ac891efd1df14c2835cf8f4ce90ade34287ca8b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bcc9ea32152495134210c973482750d12533fceb983ac0daf17daf7a5148730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000273d304c0004fe794f9493c9784de0f9e552008646e59b2accb42fe27c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088b2f59b98e0489e59b001cbcc255a1d2b9e1af283a67731d989e79fbd5fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecc27019067acc6896f7302fdbd4bae66e4a943552508ebc35df74d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec59dbb84b08fd8cef34056671b69692b191faad824681b3f96802a17df80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ce19f011c5a7b02c29869dce615d41fb211b9ba6914085ffddd0ab80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a2501a7ed75bd188efde930cdada3b6ab559c670bd863d3ae081d78d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1adaa9471603c576a0f0b5bb2ecc217673b49f9caaefd02ab33640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144cbb73df6a65c057afa69ac9e2a889c42f162ace3b5a18f5c0c355d78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a3a7443400d8d6775bb498ae965e17a2ccefe35d946e89806c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001075b8e69c8fa41a1751fe09f09dd923104a377ca7fece844f1eaa538000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256fa9856d1d9dcd7abddf1ecc772a90e21a17a9ea38af01d2ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a84f17c3bb6943be992b1a3d10242903ad4f84580ca1b9f927c561000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb4ccad0fcc6af4ee284b7f21088eeced9724951c6ae04fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054f4d312f0467d080351e5460eb35b72d1399460a68716bea65a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289a52377b02ee0e07210bf08be4964388d00afc24847a4700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d7b6dbed0553bd5c4e5f8acc5f9b9cbcbbd4dbbd60e5d0c8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c28d08c5fcd124adc823a02154e83affdefe833e26c8cbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a99442e901b8c78d798883f1b3cbbed1bd86285810820e1980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee9393a35ade5eca05f25f9063961d2bd02c07a8d91320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002973d15e9cd00258dc3953523093779513f9f2583fb63060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006005319995766a303c28688c97606973ea4097477878000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d2055b41f8adcdc58203f2f9c26456cdb9718662e79000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d189ca846ef1f040d7523ae1702c34bb93eec622c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ec4e35075561aef5c7b4a4aee69ae38f740d9bac60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689162167cfdf78c89bee95ecfdc5bcb524c80380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e782dceaff4790f66411d9e3e92b61903f0ac398000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100656e3935a2d974eb60f8e81e4a59ffb11a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252b5ce0eadb9d142b4f5a17ce52c1ca310d04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee41c8a76e536decc0d5449998c5c0df128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f01ee70195e47a21ff346c781e1b26d87200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000251d1bfecace4d0ebe4f0bc3bc06d5174000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001073d2c0fc9240b5ccd2a0a155cf7f11800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afe204206bcd2c4a057eba75e9b248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f2c79fd490c909bdb3257711ccb900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2b0760f308978c38bd93a42e14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b12577131c51105d3a8680379c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f566c9cd642db14cdd8337000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078b3eb3890b7141e6b9fd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001821c6fe8146f5be9749 0x7f917a97d5dd57140cd51621904bda6b8cb213b6a6e273b5d40c0f7e00a68e50ef81bf5d7294639449be7a1cc80108f0a0a47eb15d 0x1139b23445cfea4af27e8a200ec8cd125d8d4015d0ace22c3fb5e1f684cee31236392cb14b730d75fff1b112ba2fa1b4b14887c0851,
  BSMonomPM.mk 56 0x1139579aa0c3e395204d 0x20663accd3dc7e0be583 true 0x50f8ba452f4371cf69a99e51b69ec95a43ed163d90bbc383bc87a91cd5887cc8a020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034f3af19f4beff5a5bf1e5c20ce1c6a9e30860ce715ff1c967b5cca91389e1e46da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ac0e650147512fb1b5b5d27900dea0d0c9fa57f0a24c71df9762bc1fda3a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fe7cbe5ee65ad0b76a87537fd28ed64b5f423d7b792bdcc9ece112633af4c3ea84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005400fba284f67bdc739b942d8b2fae83f9e8aecffadf850437025808a96c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcb4b2cc153b59cc56219dceaec4ef38137556c5ceb772dc5bc43f7123c2cb37c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b3f74659947d8c27ff5889707824a58a7f64e2add15b7acec7275f386e03d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa1ff7055bbaa4f0bf5344b8b5a6e18946168c9ef82e9564c51c5346e801346b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002381cbcd16ab0daa4b02db1576cb7c8f29618f039711cc5005156d9380863680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051f2884afac48aa49fe9be7ff954afe460cac98973807c456f028939a7976136100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020dea4b6e8c1ea3cecc08b3e5ee1b95d7fa6c5e0900a054c1e24729b9865fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7dc661bd25ee25e91529d7daa5946aded96268b24f87022856e6d6df803e5f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128a3ca4afd1250c47d3048a7be2b4cabe23f97094c2a40bac4f873ab78ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000608c32e767cf95cdae6c55724edaab84a7a5857053d9de1283ce7645f3601e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e1443f29a7106eedd6b8d30a3d57746b29d6dd8c8966abac1e6537b136200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100b1bd75ac220ec82d1c5b8ace616affb789f4631be0da165f74bc578d4668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c504ad1ca501778982ff0c4cdece68792f35c574e74a968f322b02f40e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001feb1b2cebe9e0bf59acc5a511e3bbddaac42f3d77eea1c8a851b11864026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053cf26765c4c33b41943554c4f926d7bf194d772a0f5c0c47df1f6e4ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306ab6b8987f68271f347fbadb8d454af2ca8c16e5312a6b05de8e2bcc5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b74a974dd0ac9576e8bdb15108907a2f1c60026214f124b79d5b2dba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c4f1655531d78c031cfcbee285fe1b366f67b505b98ea217d6b25bb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e0b11f1e44863cb686e126249fdceeb396c33a8ad1eb516955aef20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033f3451041bdacdd716ab8f77461a5806a8bcca8dc8c50f7f72b5e924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c5dc0cb7b1be13f9a942ca391e487a48bfe67abc6a2c4db0e98f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002555fc18d1404b285e351ebbf61a75610920e24a560487e2a6eda540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001719a66e4235eeef5b636bc7c7d8a34031c2556e626c529484bb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001523b888925617125c9bad54c3560d263767b666ab2ef60f9ca4500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000116bd7912cc311483a9800b3a47f63b3c6b6a195c7b042f28428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096e6e9edcdb8e63526ff56f13fba2137e9a119fe5dc944d7bfa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3868eb1ae9b4e31dcf72c320394414cef9be2bb8418f2f8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e63864dc5aacc328f08155452ed5ac730071e6e204cec078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a89015b9fff461e243dc3a13b17a9c8e8a3de97207f950800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7b3f3145eb43d5d855a4b4e496b582e6798bb3fd5bf09600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a4392b96d991fe1514c34ef8064a85b4e3fc34e83d3ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310adb80f2db1f450d593fec74fc2683e0f8dcd5aa2828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000716924ff5d7318786c045e3206cfb434f7a44f5ee4b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e8bd2ea9f0426742578a18cae0bef3b9d1afb87950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001719becbf8701e37b69df1260ec7169cbac6074df7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3b355cd428ee6252223d0481d6ff063d4bc6804c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000379822d66445e744966ddb5d0f29dfb35806f63000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001544c59551928afad8cfca3f61907ce9349a09e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fb18ea8353a1185d0f8ed89b7d2b20b2a238000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014af33dae2a073109d4763a99666e418c25a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000705a3c71f4dd3c83e902bbe90b16612ad400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3e0eacdc3293c47cba3074b95fd3d314000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000539ec84b987475290b696725e8ac9b94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052a468bf9f9f8494934b8ba08bb22880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022edc11c16b14e63618b0b1c1650f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c6bd30b06246f99637ea13a80c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067fc5e59cca0fd4ed205cf72d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd9cc09860b6e95cb54093400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d79605cf56489f938573600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000158e3aeaa567e9659c3d 0xa142d20c3ea827370cbbf8b950a3ecfdb1d56a8ebf11f2eb5ae4f3e27f1533068a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001424bb16ff2e921ac34c422ac61a402f0837419353910c4cb6bc07e5ed3fc07be25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090750edc4a2b9eb5ba278f5db9d3d2f4276e4d7adebae2ccaf46b2252b315000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067647a3e97bc43cdf783af7a4b4d95a07c5a6655623c88093988460c3a45630621c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b371b28e89d945967a40d1edfd58421aba36baa86d556f01ec7205f1d6aec80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbfcf4ccd66bc793afdc4340e1b1cb2a90bfcaf426161f2e1a89975b70c2413762000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcdc97f8bf40da6a66c11061e1835b32e143c65dd537cbb7a3fef72f0c8fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ceaeca394c11c106681aa9c37494d95dac9148c9adbc35da72d70409cb4eb11328000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d968c6f8ef3e901d7fce06ee29b811f3ed4e1aad595c57420e326abd28bc56000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c942d3ecfc16dc5281e59adb733a3fcfabe8f6ef0472fe6d1d051eba8806f27400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024921e905babf26194b431ac1f359b19067f1cb8025040dcb4fea94c98dd2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030ce54929dd20d2aba1972127009eb6536808a400082e46be8aa13c546c9e20b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1e4fd4dc3faec977eacb40eb00dd50b1586a967ace635d2ae75d6a2be7840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2d48bd75573710df45af0107da9348cd8d31ef7fb2822ad7938383b3b3481a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdb5f46d8ed2de01e9f1406a1f901e339d715319fdb38d805f27dbe8a2380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028ddeada583bb41e693fd5a2fe57893974004853b1185c53d50dfb2f61f9109000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4b2edb787999c3c31feca6614357b39c89fd2d2d69ee1c6aa701317b480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dbc3abca904ee6f4cb323ef27ba3330e141e7156d3e2c116e0954b42dfad8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000caaa315115ac005121f3a6c064d9978d1d2b2821ab772c7fd30555cbba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2830c9239a985e48c3327c5bf09b2e0262f90f7e729b2c2bfccd75a497800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022d078ee94501de32ede552c1b4fa39ca0fc907c6978e66666567758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d86b412a0a8a291f8557ae7601372dfbf759ded1f848b8a14369b22ae80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ce169a217b2cef0017f3fd53f0ba287de330a69ea123904e631d99000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dff4ef2285a96d14afe5715b47b46ce7a9f1800611fd31b35bb4f7e6b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005792bd24df32a62f7c7fc320cf606b26ab0a57e016c9b43fc7f986a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b58475347e2583b86682d2eef38151ca0cf21fbc7663a106fcb2eb080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060c7dacac86978facbf61b5ff34f4074d213f60948926e7dbe0be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073c42960729f41e3ead8d0f12396a6c225b99f8c03cf089b5c1966000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052ceaf5a60ca372de524f5f0e742617b4ef400c285a9fa710f9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a319e19b8aaaf49ac6b81383b378a0c4a04df7570e736b65cdf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037138466a7f6713bc0ef6fcb7a4e865f617940b44cd536cbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001706de7e3fdc314f41b4b5f3aca02e5d389ad0c3a905db4469d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c7dbb81031c15560303643f67cd7de8c11b22dbf5015fa780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000723f1b6d5bf76c3aeaad8ae41dcfe11072f44890907a8d0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6d9e23df0cde5a37a863c60b7e688a1fa248def96ea820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8ad811788dea00c67796cdd76e4fc19a4f5acf7e860c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000387878ce934f372e76707a96ee4e6c623fda0cf6405e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005198407227427cec006f20d5f15515174eeaf77737d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d450caa73040a0ae1e0b62854b47c83c8dd7136c8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b670f51076fb891cbca949571673514e161ec086a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548de89617226ffa8c93e04b23a995458e2feda400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c71f1942df8493f00584c6103917355a2d34b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c40225e6da28fbcd9c11cd544859fc1b5ad5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016032ccd05845de91bf610198dfad999ad6b26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d2e9865352b83327a0cda49f5a8cecf25700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011836b96faa1371d9fe0ba4e03c1465c60900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000673c18d79c7c5826df9a8cea9c38303800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d9787faf5000e826926d368972f9bee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab67700e0dfa133ecbbf363b019b78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002994d1afc2c6b9ad44c4508268c430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110bc063cd5b8f8e7706c85aaac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006553a833c6ed31fabe5c030bdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9224224b8f02b6d6b639f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cab8e181a833d814c5d920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d0e5512f531206fbfe 0x5452018f809824cf057f20560f0731070a0a1c0426301c87c275a3d1e6e7fd37b53ccb92d3dddb960c0a489a50330653ec91cb2fb3 0xb5cfbe746378b31c218305d94a8ef73f23a1304e9cf184fb7bed223cd7a61c5366b23502dd3f9e6d8dbf7c5f12a01ad7e848fc26c0
]

private theorem c2_LHB_6_hne :
    (bsSlice 24 4 raw_sep_bpH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LHB_6_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 24 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_6_r0) = true := by decide +kernel

private theorem c2_LHB_6_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (24 + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_6_r1) = true := by decide +kernel

private theorem c2_LHB_6_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (24 + 2) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_6_r2) = true := by decide +kernel

private theorem c2_LHB_6_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((24 + 2) + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_6_r3) = true := by decide +kernel

private theorem c2_LHB_6_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 24 4 raw_sep_bpH_cH_2a_uvs) c2_LHB_6_pms = true := by decide +kernel

private theorem c2_LHB_6_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 184899565121375127 = true := by decide +kernel

private theorem c2_LHB_6_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 10598357162090040 = true := by decide +kernel

private theorem c2_LHB_6_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 5749039849388 = true := by decide +kernel

private theorem c2_LHB_6_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 180134481402 = true := by decide +kernel

private theorem c2_LHB_6_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 38493424572 = true := by decide +kernel

private theorem c2_LHB_6_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 15348937746 = true := by decide +kernel

private theorem c2_LHB_6_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 4585261745 = true := by decide +kernel

private theorem c2_LHB_6_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 240618293 = true := by decide +kernel

private theorem c2_LHB_6_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 426330 = true := by decide +kernel

private theorem c2_LHB_6_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6.1 76 = true := by decide +kernel

private theorem c2_LHB_6_hj :
    bsCheckConv80JoinFast c2_LHB_6_pms ((c2_LHB_6_r0 ++ c2_LHB_6_r1) ++ (c2_LHB_6_r2 ++ c2_LHB_6_r3)) st_LHB_ccc6 (184899565121375127 + 10598357162090040) (5749039849388 + 180134481402) (38493424572 + 15348937746) (4585261745 + 240618293) (426330 + 76) = true := by decide +kernel

theorem cert_LHB_ccc6 :
    bTube2DEq (fStageC2Chunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc6 = true :=
  cert_fStageC2Chunk_v10 false 24 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a
    c2_LHB_6_r0 c2_LHB_6_r1 c2_LHB_6_r2 c2_LHB_6_r3 c2_LHB_6_pms st_LHB_ccc6 184899565121375127 10598357162090040 5749039849388 180134481402 38493424572 15348937746 4585261745 240618293 426330 76
    eq_pURev_bpL_cH_2a c2_LHB_6_hne c2_LHB_6_hp0 c2_LHB_6_hp1 c2_LHB_6_hp2 c2_LHB_6_hp3 c2_LHB_6_hpm c2_LHB_6_hs0 c2_LHB_6_hs1 c2_LHB_6_hs2 c2_LHB_6_hs3 c2_LHB_6_hs4 c2_LHB_6_hs5 c2_LHB_6_hs6 c2_LHB_6_hs7 c2_LHB_6_hs8 c2_LHB_6_hs9 c2_LHB_6_hj

end TruthMines.UnconditionalPrimeGaps
