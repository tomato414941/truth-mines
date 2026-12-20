import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_ccc4_p0 : List (List Int) := [
  [
    Int.ofNat 302870722503, Int.negSucc 562741729869, Int.ofNat 446948643925, Int.negSucc 292536528801, Int.ofNat 140990967522, Int.negSucc 25782798312, Int.negSucc 37784801837, Int.ofNat 53895619587,
    Int.negSucc 39694346388, Int.ofNat 15349005924, Int.ofNat 4216929009, Int.negSucc 12846021033, Int.ofNat 11862994712, Int.negSucc 6184932962, Int.ofNat 510395322, Int.ofNat 2709102564,
    Int.negSucc 3329895964, Int.ofNat 2447856883, Int.negSucc 1253322879, Int.ofNat 414715845, Int.negSucc 47223083, Int.negSucc 23438578, Int.negSucc 2893252, Int.ofNat 20769303,
    Int.negSucc 12759575, Int.negSucc 2408116, Int.ofNat 10264596, Int.negSucc 8745348, Int.ofNat 3740171, Int.ofNat 561085, Int.negSucc 2340139, Int.ofNat 2367343,
    Int.negSucc 1646094, Int.ofNat 594966, Int.ofNat 72014, Int.negSucc 678684, Int.ofNat 713095, Int.negSucc 603942, Int.ofNat 319851, Int.ofNat 147114,
    Int.negSucc 409440, Int.ofNat 715973, Int.negSucc 458257, Int.negSucc 204704, Int.ofNat 808680, Int.negSucc 920891, Int.negSucc 20272, Int.ofNat 1089842,
    Int.negSucc 1047479, Int.negSucc 194939, Int.ofNat 1393792, Int.negSucc 778020, Int.negSucc 997325, Int.ofNat 1538820, Int.ofNat 606008, Int.negSucc 2116839,
    Int.negSucc 1085087, Int.ofNat 1775322, Int.ofNat 1825535, Int.negSucc 335006, Int.negSucc 1472446, Int.negSucc 813708, Int.ofNat 267003, Int.ofNat 698675,
    Int.ofNat 438639, Int.negSucc 13170, Int.negSucc 239387, Int.negSucc 213487, Int.negSucc 90737, Int.ofNat 19026, Int.ofNat 57719, Int.ofNat 43501,
    Int.ofNat 22008, Int.ofNat 4829, Int.negSucc 2102, Int.negSucc 2550, Int.negSucc 2025, Int.negSucc 838, Int.negSucc 402, Int.negSucc 113
],
  [
    Int.ofNat 249417961099, Int.negSucc 470952626826, Int.ofNat 394499020247, Int.negSucc 288484591670, Int.ofNat 177115843599, Int.negSucc 81966251912, Int.ofNat 16049285716, Int.ofNat 18210803118,
    Int.negSucc 27024346193, Int.ofNat 20847741119, Int.negSucc 9799030292, Int.ofNat 644017182, Int.ofNat 3978490652, Int.negSucc 4563071017, Int.ofNat 3002484574, Int.negSucc 1108024284,
    Int.negSucc 130301631, Int.ofNat 552743789, Int.negSucc 462636170, Int.ofNat 226754671, Int.negSucc 61560814, Int.ofNat 8153993, Int.negSucc 15708666, Int.ofNat 27226252,
    Int.negSucc 19375983, Int.ofNat 280440, Int.ofNat 15090634, Int.negSucc 17532922, Int.ofNat 10680283, Int.negSucc 1071442, Int.negSucc 4734841, Int.ofNat 5650210,
    Int.negSucc 3631651, Int.ofNat 883137, Int.ofNat 268061, Int.negSucc 804367, Int.ofNat 586994, Int.negSucc 874043, Int.ofNat 1183471, Int.negSucc 688394,
    Int.negSucc 211981, Int.ofNat 1640147, Int.negSucc 1667117, Int.ofNat 200271, Int.ofNat 1598422, Int.negSucc 2287615, Int.ofNat 398933, Int.ofNat 2096552,
    Int.negSucc 2333997, Int.negSucc 128240, Int.ofNat 2737506, Int.negSucc 1689054, Int.negSucc 1866560, Int.ofNat 3080361, Int.ofNat 1125449, Int.negSucc 4209077,
    Int.negSucc 2124978, Int.ofNat 3546984, Int.ofNat 3635882, Int.negSucc 677507, Int.negSucc 2958679, Int.negSucc 1625708, Int.ofNat 560992, Int.ofNat 1399703,
    Int.ofNat 859921, Int.negSucc 24014, Int.negSucc 477917, Int.negSucc 432602, Int.negSucc 175551, Int.ofNat 39312, Int.ofNat 113155, Int.ofNat 88975,
    Int.ofNat 42753, Int.ofNat 9503, Int.negSucc 3864, Int.negSucc 5491, Int.negSucc 3782, Int.negSucc 1799, Int.negSucc 743, Int.negSucc 245
],
  [
    Int.negSucc 347551488971, Int.ofNat 637744229164, Int.negSucc 484624871467, Int.ofNat 284445503459, Int.negSucc 95284429778, Int.negSucc 37909755038, Int.ofNat 97574188517, Int.negSucc 94259081496,
    Int.ofNat 55771429129, Int.negSucc 11891666544, Int.negSucc 17535589993, Int.ofNat 26732010196, Int.negSucc 20803559340, Int.ofNat 9052815183, Int.ofNat 902952665, Int.negSucc 5788906486,
    Int.ofNat 6138634005, Int.negSucc 4205822558, Int.ofNat 2041657037, Int.negSucc 640408925, Int.ofNat 56565146, Int.ofNat 61150106, Int.negSucc 36946634, Int.ofNat 15343074,
    Int.negSucc 10568124, Int.ofNat 4177600, Int.ofNat 8525334, Int.negSucc 16414837, Int.ofNat 14022629, Int.negSucc 4132142, Int.negSucc 4280053, Int.ofNat 6702642,
    Int.negSucc 4312224, Int.ofNat 657299, Int.ofNat 561784, Int.negSucc 363270, Int.negSucc 378180, Int.negSucc 288026, Int.ofNat 1619482, Int.negSucc 1818036,
    Int.ofNat 658458, Int.ofNat 1701734, Int.negSucc 2506910, Int.ofNat 1028306, Int.ofNat 1436233, Int.negSucc 2774111, Int.ofNat 996897, Int.ofNat 1901838,
    Int.negSucc 2605628, Int.ofNat 250079, Int.ofNat 2628541, Int.negSucc 1875774, Int.negSucc 1659524, Int.ofNat 3092257, Int.ofNat 961582, Int.negSucc 4193693,
    Int.negSucc 2012950, Int.ofNat 3579165, Int.ofNat 3591887, Int.negSucc 733127, Int.negSucc 2990534, Int.negSucc 1594911, Int.ofNat 620797, Int.ofNat 1398695,
    Int.ofNat 828792, Int.negSucc 26541, Int.negSucc 482458, Int.negSucc 437164, Int.negSucc 163799, Int.ofNat 41285, Int.ofNat 111249, Int.ofNat 90995,
    Int.ofNat 40432, Int.ofNat 9279, Int.negSucc 3670, Int.negSucc 5914, Int.negSucc 3446, Int.negSucc 1930, Int.negSucc 657, Int.negSucc 266
],
  [
    Int.negSucc 605381109829, Int.ofNat 1132100477261, Int.negSucc 919229200086, Int.ofNat 632212638536, Int.negSucc 344715980110, Int.ofNat 117550584179, Int.ofNat 19293438229, Int.negSucc 69762220024,
    Int.ofNat 61345471333, Int.negSucc 28428039293, Int.negSucc 2095727004, Int.ofNat 17526488247, Int.negSucc 17976871075, Int.ofNat 10303318857, Int.negSucc 1805753089, Int.negSucc 3384290697,
    Int.ofNat 4706667730, Int.negSucc 3653346075, Int.ofNat 1986258066, Int.negSucc 743669688, Int.ofNat 144063859, Int.ofNat 28195234, Int.negSucc 36932243, Int.ofNat 22164086,
    Int.negSucc 13127174, Int.ofNat 3060542, Int.ofNat 9802820, Int.negSucc 16260828, Int.ofNat 13023198, Int.negSucc 3466531, Int.negSucc 4182205, Int.ofNat 6232063,
    Int.negSucc 4088832, Int.ofNat 829159, Int.ofNat 366623, Int.negSucc 547299, Int.ofNat 143349, Int.negSucc 659308, Int.ofNat 1445132, Int.negSucc 1192095,
    Int.ofNat 113459, Int.ofNat 1727174, Int.negSucc 2062976, Int.ofNat 538267, Int.ofNat 1576197, Int.negSucc 2561630, Int.ofNat 712976, Int.ofNat 2036816,
    Int.negSucc 2571574, Int.ofNat 155600, Int.ofNat 2721593, Int.negSucc 1962739, Int.negSucc 1641066, Int.ofNat 3226772, Int.ofNat 791866, Int.negSucc 4302056,
    Int.negSucc 1809113, Int.ofNat 3705858, Int.ofNat 3483105, Int.negSucc 873510, Int.negSucc 3001143, Int.negSucc 1514959, Int.ofNat 671880, Int.ofNat 1401759,
    Int.ofNat 808639, Int.negSucc 57632, Int.negSucc 490811, Int.negSucc 426291, Int.negSucc 158589, Int.ofNat 46648, Int.ofNat 113556, Int.ofNat 88138,
    Int.ofNat 39848, Int.ofNat 8408, Int.negSucc 4121, Int.negSucc 5668, Int.negSucc 3546, Int.negSucc 1797, Int.negSucc 669, Int.negSucc 243
],
  [
    Int.negSucc 291490546169, Int.ofNat 572811563593, Int.negSucc 540717324221, Int.ofNat 483769834406, Int.negSucc 401894512903, Int.ofNat 301425432967, Int.negSucc 195351655408, Int.ofNat 99675026439,
    Int.negSucc 27752423733, Int.negSucc 14344278535, Int.ofNat 29122004582, Int.negSucc 25318971684, Int.ofNat 13526001501, Int.negSucc 2152779943, Int.negSucc 4586578600, Int.ofNat 6366424652,
    Int.negSucc 5040628332, Int.ofNat 2788515074, Int.negSucc 1007606576, Int.ofNat 107230255, Int.ofNat 126548567, Int.negSucc 70485694, Int.negSucc 15682567, Int.ofNat 43214063,
    Int.negSucc 25124369, Int.negSucc 1089531, Int.ofNat 15810745, Int.negSucc 16235552, Int.ofNat 9848668, Int.negSucc 2048894, Int.negSucc 3101644, Int.ofNat 4908494,
    Int.negSucc 4181265, Int.ofNat 1806347, Int.negSucc 40514, Int.negSucc 1285751, Int.ofNat 1274039, Int.negSucc 1015991, Int.ofNat 698939, Int.negSucc 57141,
    Int.negSucc 380948, Int.ofNat 1238863, Int.negSucc 1176367, Int.ofNat 77721, Int.ofNat 1300010, Int.negSucc 1983908, Int.ofNat 444432, Int.ofNat 1860766,
    Int.negSucc 2278298, Int.ofNat 83268, Int.ofNat 2604927, Int.negSucc 1907186, Int.negSucc 1585221, Int.ofNat 3259230, Int.ofNat 654836, Int.negSucc 4426417,
    Int.negSucc 1598195, Int.ofNat 3925587, Int.ofNat 3332670, Int.negSucc 1105802, Int.negSucc 2987498, Int.negSucc 1394238, Int.ofNat 725865, Int.ofNat 1410136,
    Int.ofNat 781912, Int.negSucc 105068, Int.negSucc 499694, Int.negSucc 409738, Int.negSucc 152605, Int.ofNat 54304, Int.ofNat 116981, Int.ofNat 83545,
    Int.ofNat 39340, Int.ofNat 7194, Int.negSucc 4837, Int.negSucc 5193, Int.negSucc 3773, Int.negSucc 1563, Int.negSucc 710, Int.negSucc 201
],
  [
    Int.ofNat 380225974472, Int.negSucc 683025612935, Int.ofNat 477017353133, Int.negSucc 209985771365, Int.negSucc 37366944406, Int.ofNat 202497335702, Int.negSucc 261190461183, Int.ofNat 229083704170,
    Int.negSucc 146888358775, Int.ofNat 58901161856, Int.ofNat 4336190815, Int.negSucc 32778683433, Int.ofNat 33119166512, Int.negSucc 19506588803, Int.ofNat 4723278958, Int.ofNat 4410060985,
    Int.negSucc 7032923890, Int.ofNat 5595860853, Int.negSucc 3009705202, Int.ofNat 1040114965, Int.negSucc 118433977, Int.negSucc 83285646, Int.ofNat 21346136, Int.ofNat 38419672,
    Int.negSucc 35463487, Int.ofNat 5534001, Int.ofNat 15686842, Int.negSucc 18163814, Int.ofNat 11072391, Int.negSucc 2707839, Int.negSucc 2458667, Int.ofNat 4420487,
    Int.negSucc 4271721, Int.ofNat 2382406, Int.negSucc 646522, Int.negSucc 997674, Int.ofNat 1341342, Int.negSucc 1222533, Int.ofNat 919231, Int.negSucc 226154,
    Int.negSucc 278709, Int.ofNat 1239509, Int.negSucc 1334099, Int.ofNat 306082, Int.ofNat 1158361, Int.negSucc 2064786, Int.ofNat 708176, Int.ofNat 1670849,
    Int.negSucc 2362852, Int.ofNat 356558, Int.ofNat 2466214, Int.negSucc 2082363, Int.negSucc 1329421, Int.ofNat 3316062, Int.ofNat 336514, Int.negSucc 4490629,
    Int.negSucc 1273624, Int.ofNat 4113004, Int.ofNat 3138151, Int.negSucc 1352329, Int.negSucc 2990872, Int.negSucc 1249671, Int.ofNat 821459, Int.ofNat 1408585,
    Int.ofNat 730316, Int.negSucc 149988, Int.negSucc 509443, Int.negSucc 396746, Int.negSucc 137865, Int.ofNat 62915, Int.ofNat 117934, Int.ofNat 80836,
    Int.ofNat 37073, Int.ofNat 5841, Int.negSucc 5206, Int.negSucc 5134, Int.negSucc 3679, Int.negSucc 1467, Int.negSucc 675, Int.negSucc 182
],
  [
    Int.ofNat 677423134132, Int.negSucc 1282155633306, Int.ofNat 1081431700661, Int.negSucc 799029000694, Int.ofNat 495492898552, Int.negSucc 227386132206, Int.ofNat 32437882739, Int.ofNat 77192032732,
    Int.negSucc 112443851466, Int.ofNat 98226635447, Int.negSucc 62239312532, Int.ofNat 26129921915, Int.negSucc 1457118899, Int.negSucc 9606348381, Int.ofNat 10675918485, Int.negSucc 7068140057,
    Int.ofNat 2948838524, Int.negSucc 309619143, Int.negSucc 659949399, Int.ofNat 624480527, Int.negSucc 296487007, Int.ofNat 62962540, Int.ofNat 6902136, Int.ofNat 7554580,
    Int.negSucc 24220795, Int.ofNat 16544778, Int.ofNat 4012705, Int.negSucc 17090561, Int.ofNat 16742997, Int.negSucc 7438035, Int.negSucc 1652017, Int.ofNat 5637918,
    Int.negSucc 5032124, Int.ofNat 2157103, Int.negSucc 536172, Int.negSucc 153495, Int.ofNat 31571, Int.negSucc 588218, Int.ofNat 1653344, Int.negSucc 1760283,
    Int.ofNat 822320, Int.ofNat 1360344, Int.negSucc 2459752, Int.ofNat 1413460, Int.ofNat 907541, Int.negSucc 2696599, Int.ofNat 1574756, Int.ofNat 1323270,
    Int.negSucc 2741179, Int.ofNat 993546, Int.ofNat 2232517, Int.negSucc 2432829, Int.negSucc 870565, Int.ofNat 3357230, Int.negSucc 145152, Int.negSucc 4483184,
    Int.negSucc 829310, Int.ofNat 4258218, Int.ofNat 2875756, Int.negSucc 1595878, Int.negSucc 2997132, Int.negSucc 1094403, Int.ofNat 963282, Int.ofNat 1398373,
    Int.ofNat 643281, Int.negSucc 186411, Int.negSucc 516731, Int.negSucc 391414, Int.negSucc 111638, Int.ofNat 71948, Int.ofNat 115032, Int.ofNat 81113,
    Int.ofNat 32484, Int.ofNat 4503, Int.negSucc 5098, Int.negSucc 5617, Int.negSucc 3170, Int.negSucc 1559, Int.negSucc 544, Int.negSucc 194
],
  [
    Int.ofNat 329343553044, Int.negSucc 668855456153, Int.ofNat 687556546294, Int.negSucc 686359370673, Int.ofNat 637027394011, Int.negSucc 528412970513, Int.ofNat 373943390870, Int.negSucc 206076951515,
    Int.ofNat 61586321004, Int.ofNat 33864771633, Int.negSucc 74105081912, Int.ofNat 70885487482, Int.negSucc 45075806921, Int.ofNat 16370130810, Int.ofNat 3396336203, Int.negSucc 11415914751,
    Int.ofNat 10900151678, Int.negSucc 6834581010, Int.ofNat 2930665048, Int.negSucc 669441914, Int.negSucc 111855677, Int.ofNat 155717246, Int.negSucc 45201323, Int.ofNat 977443,
    Int.negSucc 11068206, Int.ofNat 18280293, Int.negSucc 4172206, Int.negSucc 13234342, Int.ofNat 18298937, Int.negSucc 10279999, Int.negSucc 314578, Int.ofNat 5574024,
    Int.negSucc 5205029, Int.ofNat 2184784, Int.negSucc 653976, Int.ofNat 183798, Int.negSucc 263713, Int.negSucc 528039, Int.ofNat 1841113, Int.negSucc 1967699,
    Int.ofNat 890593, Int.ofNat 1408542, Int.negSucc 2567883, Int.ofNat 1482377, Int.ofNat 903125, Int.negSucc 2769999, Int.ofNat 1714041, Int.ofNat 1266070,
    Int.negSucc 2882768, Int.ofNat 1239659, Int.ofNat 2179491, Int.negSucc 2722431, Int.negSucc 543107, Int.ofNat 3495402, Int.negSucc 692151, Int.negSucc 4519657,
    Int.negSucc 242680, Int.ofNat 4406792, Int.ofNat 2513625, Int.negSucc 1871387, Int.negSucc 2970272, Int.negSucc 892728, Int.ofNat 1104449, Int.ofNat 1372065,
    Int.ofNat 555770, Int.negSucc 236510, Int.negSucc 525844, Int.negSucc 373481, Int.negSucc 87425, Int.ofNat 81638, Int.ofNat 114336, Int.ofNat 78184,
    Int.ofNat 28568, Int.ofNat 2969, Int.negSucc 5364, Int.negSucc 5688, Int.negSucc 2876, Int.negSucc 1517, Int.negSucc 459, Int.negSucc 186
]
]

private def st_LHA_ccc4_p1 : List (List Int) := [
  [
    Int.negSucc 295221558551, Int.ofNat 512220142213, Int.negSucc 304568275154, Int.ofNat 37154260083, Int.ofNat 206309397328, Int.negSucc 360297345823, Int.ofNat 398891651950, Int.negSucc 338402629137,
    Int.ofNat 222871504572, Int.negSucc 101733565867, Int.ofNat 10742681529, Int.ofNat 36566968495, Int.negSucc 46149127906, Int.ofNat 33966965534, Int.negSucc 16023033516, Int.ofNat 2321312190,
    Int.ofNat 4138224011, Int.negSucc 4992343826, Int.ofNat 3314736049, Int.negSucc 1443647286, Int.ofNat 334473793, Int.ofNat 48737199, Int.negSucc 76771458, Int.ofNat 32951320,
    Int.negSucc 13324010, Int.ofNat 10618434, Int.negSucc 2908820, Int.negSucc 8663427, Int.ofNat 14758810, Int.negSucc 10802001, Int.ofNat 2182781, Int.ofNat 4008864,
    Int.negSucc 5468504, Int.ofNat 3156250, Int.negSucc 995092, Int.negSucc 363804, Int.ofNat 492307, Int.negSucc 619302, Int.ofNat 1179023, Int.negSucc 1168313,
    Int.ofNat 690822, Int.ofNat 860381, Int.negSucc 1879984, Int.ofNat 1291937, Int.ofNat 486247, Int.negSucc 2266841, Int.ofNat 1690084, Int.ofNat 888040,
    Int.negSucc 2630510, Int.ofNat 1427905, Int.ofNat 1855704, Int.negSucc 2771461, Int.negSucc 167721, Int.ofNat 3425569, Int.negSucc 1181206, Int.negSucc 4477335,
    Int.ofNat 330590, Int.ofNat 4595511, Int.ofNat 2088842, Int.negSucc 2236889, Int.negSucc 2870053, Int.negSucc 627283, Int.ofNat 1210406, Int.ofNat 1337392,
    Int.ofNat 472565, Int.negSucc 307572, Int.negSucc 530722, Int.negSucc 341531, Int.negSucc 68103, Int.ofNat 92794, Int.ofNat 115832, Int.ofNat 71197,
    Int.ofNat 25964, Int.ofNat 1147, Int.negSucc 6090, Int.negSucc 5157, Int.negSucc 2942, Int.negSucc 1257, Int.negSucc 462, Int.negSucc 143
],
  [
    Int.negSucc 622236751929, Int.ofNat 1187721455379, Int.negSucc 1026924983581, Int.ofNat 789045226501, Int.negSucc 514057842016, Int.ofNat 247196759702, Int.negSucc 28932891823, Int.negSucc 114650630069,
    Int.ofNat 177564567863, Int.negSucc 173243869128, Int.ofNat 127660066195, Int.negSucc 69215888394, Int.ofNat 19689083693, Int.ofNat 10401227827, Int.negSucc 21159774851, Int.ofNat 19042145186,
    Int.negSucc 11801872743, Int.ofNat 4996578517, Int.negSucc 931059667, Int.negSucc 545586224, Int.ofNat 586410102, Int.negSucc 231789403, Int.negSucc 10984779, Int.ofNat 69993867,
    Int.negSucc 41208429, Int.ofNat 8903794, Int.ofNat 4932029, Int.negSucc 7989626, Int.ofNat 9573983, Int.negSucc 9193116, Int.ofNat 5159590, Int.ofNat 677554,
    Int.negSucc 5044132, Int.ofNat 4953219, Int.negSucc 2438022, Int.negSucc 593735, Int.ofNat 1690389, Int.negSucc 1209977, Int.ofNat 609470, Int.negSucc 158798,
    Int.ofNat 324095, Int.ofNat 243404, Int.negSucc 1013434, Int.ofNat 1044584, Int.negSucc 63545, Int.negSucc 1575385, Int.ofNat 1619804, Int.ofNat 367685,
    Int.negSucc 2204474, Int.ofNat 1595702, Int.ofNat 1396467, Int.negSucc 2704510, Int.ofNat 246898, Int.ofNat 3234846, Int.negSucc 1683316, Int.negSucc 4343460,
    Int.ofNat 961975, Int.ofNat 4743142, Int.ofNat 1575509, Int.negSucc 2619083, Int.negSucc 2710659, Int.negSucc 321492, Int.ofNat 1306370, Int.ofNat 1281366,
    Int.ofNat 379275, Int.negSucc 381860, Int.negSucc 531356, Int.negSucc 302737, Int.negSucc 47543, Int.ofNat 103676, Int.ofNat 116759, Int.ofNat 62991,
    Int.ofNat 23275, Int.negSucc 737, Int.negSucc 6795, Int.negSucc 4521, Int.negSucc 3024, Int.negSucc 967, Int.negSucc 474, Int.negSucc 96
],
  [
    Int.negSucc 343545364004, Int.ofNat 708176540765, Int.negSucc 754600608492, Int.ofNat 785183671165, Int.negSucc 757077183785, Int.ofNat 649086847658, Int.negSucc 473128912446, Int.ofNat 268545795118,
    Int.negSucc 83678472164, Int.negSucc 44713625745, Int.ofNat 103898452659, Int.negSucc 105027191262, Int.ofNat 73042513685, Int.negSucc 33609851194, Int.ofNat 3716096007, Int.ofNat 11010336767,
    Int.negSucc 13378685029, Int.ofNat 9491795095, Int.negSucc 4583040621, Int.ofNat 1269780695, Int.ofNat 113915005, Int.negSucc 313037796, Int.ofNat 127036588, Int.ofNat 23719532,
    Int.negSucc 56253817, Int.ofNat 30400615, Int.negSucc 2144846, Int.negSucc 10341380, Int.ofNat 12596328, Int.negSucc 10304387, Int.ofNat 5666038, Int.negSucc 381875,
    Int.negSucc 3957836, Int.ofNat 4779855, Int.negSucc 3401055, Int.ofNat 893040, Int.ofNat 699310, Int.negSucc 1211551, Int.ofNat 1511850, Int.negSucc 1272714,
    Int.ofNat 924367, Int.ofNat 393707, Int.negSucc 1737375, Int.ofNat 1789131, Int.negSucc 367855, Int.negSucc 1834076, Int.ofNat 2270285, Int.negSucc 161115,
    Int.negSucc 2263495, Int.ofNat 2195566, Int.ofNat 870369, Int.negSucc 2854359, Int.ofNat 915764, Int.ofNat 2952493, Int.negSucc 2365740, Int.negSucc 3996620,
    Int.ofNat 1709294, Int.ofNat 4718078, Int.ofNat 967261, Int.negSucc 2925394, Int.negSucc 2506198, Int.negSucc 19743, Int.ofNat 1422393, Int.ofNat 1205710,
    Int.ofNat 246169, Int.negSucc 438767, Int.negSucc 518950, Int.negSucc 273407, Int.negSucc 16813, Int.ofNat 114321, Int.ofNat 111391, Int.ofNat 58365,
    Int.ofNat 18522, Int.negSucc 2589, Int.negSucc 6681, Int.negSucc 4535, Int.negSucc 2638, Int.negSucc 897, Int.negSucc 391, Int.negSucc 83
],
  [
    Int.ofNat 187051208771, Int.negSucc 310864014429, Int.ofNat 142057287779, Int.ofNat 77782582653, Int.negSucc 281405051214, Int.ofNat 413266214284, Int.negSucc 447268649806, Int.ofNat 391347694502,
    Int.negSucc 278819064332, Int.ofNat 152017396376, Int.negSucc 46135157414, Int.negSucc 20448592771, Int.ofNat 47118682572, Int.negSucc 45251077171, Int.ofNat 29974728932, Int.negSucc 13537468935,
    Int.ofNat 2338396761, Int.ofNat 2567983550, Int.negSucc 3132661109, Int.ofNat 1909282879, Int.negSucc 643778905, Int.negSucc 17259861, Int.ofNat 153044357, Int.negSucc 65867416,
    Int.negSucc 22514917, Int.ofNat 44702632, Int.negSucc 22594773, Int.negSucc 3799114, Int.ofNat 15976087, Int.negSucc 14442047, Int.ofNat 7114455, Int.negSucc 730349,
    Int.negSucc 3186362, Int.ofNat 3942608, Int.negSucc 3532056, Int.ofNat 2173944, Int.negSucc 684840, Int.negSucc 687167, Int.ofNat 2097094, Int.negSucc 2317076,
    Int.ofNat 1582095, Int.ofNat 396909, Int.negSucc 2234160, Int.ofNat 2312989, Int.negSucc 600345, Int.negSucc 1926643, Int.ofNat 2636445, Int.negSucc 532607,
    Int.negSucc 2236158, Int.ofNat 2588037, Int.ofNat 462429, Int.negSucc 2967942, Int.ofNat 1508532, Int.ofNat 2678667, Int.negSucc 3112701, Int.negSucc 3539316,
    Int.ofNat 2592886, Int.ofNat 4513378, Int.ofNat 243117, Int.negSucc 3125712, Int.negSucc 2252665, Int.ofNat 284450, Int.ofNat 1545318, Int.ofNat 1090611,
    Int.ofNat 93688, Int.negSucc 477235, Int.negSucc 502572, Int.negSucc 242781, Int.ofNat 19713, Int.ofNat 121462, Int.ofNat 103695, Int.ofNat 54729,
    Int.ofNat 12566, Int.negSucc 4016, Int.negSucc 6292, Int.negSucc 4767, Int.negSucc 2025, Int.negSucc 946, Int.negSucc 254, Int.negSucc 94
],
  [
    Int.ofNat 460432160969, Int.negSucc 887755745209, Int.ofNat 789339389040, Int.negSucc 630902117874, Int.ofNat 427415470954, Int.negSucc 206333642705, Int.ofNat 3691125158, Int.ofNat 146245703547,
    Int.negSucc 222952092589, Int.ofNat 226815860381, Int.negSucc 177624981112, Int.ofNat 105301863972, Int.negSucc 37873835095, Int.negSucc 7521676678, Int.ofNat 27197186023, Int.negSucc 27477480671,
    Int.ofNat 18447009447, Int.negSucc 8532189700, Int.ofNat 1998594786, Int.ofNat 669914591, Int.negSucc 926692828, Int.ofNat 395210854, Int.ofNat 10888300, Int.negSucc 100436304,
    Int.ofNat 30873437, Int.ofNat 32392992, Int.negSucc 36000672, Int.ofNat 8629583, Int.ofNat 12884183, Int.negSucc 16251669, Int.ofNat 8941679, Int.negSucc 1866993,
    Int.negSucc 1989380, Int.ofNat 2833114, Int.negSucc 3247219, Int.ofNat 2926658, Int.negSucc 1668401, Int.negSucc 187282, Int.ofNat 2255257, Int.negSucc 2732536,
    Int.ofNat 1826277, Int.ofNat 332362, Int.negSucc 2295579, Int.ofNat 2421755, Int.negSucc 751055, Int.negSucc 1785973, Int.ofNat 2745922, Int.negSucc 862478,
    Int.negSucc 2058002, Int.ofNat 2861397, Int.negSucc 17165, Int.negSucc 2938906, Int.ofNat 2119447, Int.ofNat 2201663, Int.negSucc 3811509, Int.negSucc 2853343,
    Int.ofNat 3433961, Int.ofNat 4148974, Int.negSucc 520499, Int.negSucc 3285588, Int.negSucc 1909563, Int.ofNat 621981, Int.ofNat 1607338, Int.ofNat 947309,
    Int.negSucc 48147, Int.negSucc 519872, Int.negSucc 477025, Int.negSucc 199745, Int.ofNat 50118, Int.ofNat 127111, Int.ofNat 96844, Int.ofNat 48035,
    Int.ofNat 7832, Int.negSucc 5318, Int.negSucc 6171, Int.negSucc 4537, Int.negSucc 1670, Int.negSucc 862, Int.negSucc 177, Int.negSucc 86
],
  [
    Int.ofNat 314350730096, Int.negSucc 648423780026, Int.ofNat 692236940276, Int.negSucc 722329919286, Int.ofNat 698643790497, Int.negSucc 600121006924, Int.ofNat 435898680003, Int.negSucc 241328910300,
    Int.ofNat 61961987916, Int.ofNat 65515730507, Int.negSucc 126023946551, Int.ofNat 127633184482, Int.negSucc 93346526884, Int.ofNat 48893371057, Int.negSucc 12880475658, Int.negSucc 7124390412,
    Int.ofNat 12762800610, Int.negSucc 10113111636, Int.ofNat 5161664761, Int.negSucc 1408207633, Int.negSucc 269848579, Int.ofNat 504285818, Int.negSucc 222973219, Int.negSucc 6116297,
    Int.ofNat 53444985, Int.negSucc 8454990, Int.negSucc 26728763, Int.ofNat 22832695, Int.negSucc 510460, Int.negSucc 14414634, Int.ofNat 13909672, Int.negSucc 5856156,
    Int.negSucc 1627218, Int.ofNat 3958677, Int.negSucc 3297113, Int.ofNat 1836933, Int.negSucc 875913, Int.ofNat 491646, Int.ofNat 602568, Int.negSucc 1584882,
    Int.ofNat 2128495, Int.negSucc 1153104, Int.negSucc 995178, Int.ofNat 2390495, Int.negSucc 1883771, Int.negSucc 563618, Int.ofNat 2598268, Int.negSucc 1829602,
    Int.negSucc 1066909, Int.ofNat 2899737, Int.negSucc 942177, Int.negSucc 2333942, Int.ofNat 2612201, Int.ofNat 1304446, Int.negSucc 4166801, Int.negSucc 1964645,
    Int.ofNat 4055626, Int.ofNat 3692980, Int.negSucc 1284506, Int.negSucc 3424351, Int.negSucc 1459015, Int.ofNat 991266, Int.ofNat 1586474, Int.ofNat 771201,
    Int.negSucc 166054, Int.negSucc 563353, Int.negSucc 446774, Int.negSucc 140837, Int.ofNat 72599, Int.ofNat 129004, Int.ofNat 92678, Int.ofNat 37430,
    Int.ofNat 4683, Int.negSucc 6260, Int.negSucc 6555, Int.negSucc 3664, Int.negSucc 1688, Int.negSucc 594, Int.negSucc 186, Int.negSucc 50
],
  [
    Int.negSucc 66242310998, Int.ofNat 87938856106, Int.ofNat 31571080693, Int.negSucc 188565712820, Int.ofNat 335092991142, Int.negSucc 428839027060, Int.ofNat 446521706729, Int.negSucc 389794886849,
    Int.ofNat 281918116953, Int.negSucc 157220789598, Int.ofNat 48114609917, Int.ofNat 25020202025, Int.negSucc 57634406000, Int.ofNat 58207824365, Int.negSucc 41438814626, Int.ofNat 21159799578,
    Int.negSucc 5932345950, Int.negSucc 1732089035, Int.ofNat 3473901518, Int.negSucc 2348379964, Int.ofNat 796133166, Int.ofNat 89767853, Int.negSucc 274744538, Int.ofNat 142407147,
    Int.negSucc 8391243, Int.negSucc 25768721, Int.ofNat 2004542, Int.ofNat 18383251, Int.negSucc 13686517, Int.negSucc 3192671, Int.ofNat 13168881, Int.negSucc 11384533,
    Int.ofNat 2804238, Int.ofNat 3565798, Int.negSucc 4969585, Int.ofNat 2794127, Int.negSucc 202265, Int.negSucc 523744, Int.ofNat 562208, Int.negSucc 457027,
    Int.ofNat 1024131, Int.negSucc 1214357, Int.ofNat 72150, Int.ofNat 1418925, Int.negSucc 1924147, Int.ofNat 374074, Int.ofNat 1881518, Int.negSucc 2089842,
    Int.negSucc 242277, Int.ofNat 2566173, Int.negSucc 1509907, Int.negSucc 1705484, Int.ofNat 2881886, Int.ofNat 413432, Int.negSucc 4405479, Int.negSucc 937996,
    Int.ofNat 4628605, Int.ofNat 3014016, Int.negSucc 2092446, Int.negSucc 3396555, Int.negSucc 912571, Int.ofNat 1305601, Int.ofNat 1507121, Int.ofNat 588796,
    Int.negSucc 287831, Int.negSucc 597317, Int.negSucc 395615, Int.negSucc 83699, Int.ofNat 90361, Int.ofNat 131444, Int.ofNat 84780, Int.ofNat 26965,
    Int.ofNat 2404, Int.negSucc 7483, Int.negSucc 6468, Int.negSucc 2876, Int.negSucc 1695, Int.negSucc 324, Int.negSucc 212, Int.negSucc 10
],
  [
    Int.negSucc 327605248497, Int.ofNat 638639875054, Int.negSucc 584059232308, Int.ofNat 482173047070, Int.negSucc 331325331780, Int.ofNat 147369231943, Int.ofNat 36408935167, Int.negSucc 180584870622,
    Int.ofNat 256021339456, Int.negSucc 256112766463, Int.ofNat 198221369429, Int.negSucc 114240853878, Int.ofNat 36139465025, Int.ofNat 15795206639, Int.negSucc 37054333414, Int.ofNat 35299439976,
    Int.negSucc 22866337135, Int.ofNat 10035887678, Int.negSucc 1881542555, Int.negSucc 1241075172, Int.ofNat 1337737955, Int.negSucc 525720106, Int.negSucc 46769884, Int.ofNat 177889895,
    Int.negSucc 92285499, Int.ofNat 9206126, Int.ofNat 8273873, Int.ofNat 5595810, Int.negSucc 11124851, Int.ofNat 1461405, Int.ofNat 8980121, Int.negSucc 11070849,
    Int.ofNat 5168398, Int.ofNat 1140491, Int.negSucc 4158693, Int.ofNat 3927040, Int.negSucc 2129193, Int.ofNat 763638, Int.ofNat 822598, Int.negSucc 1945947,
    Int.ofNat 2450453, Int.negSucc 1666483, Int.negSucc 612741, Int.ofNat 2574674, Int.negSucc 2708657, Int.ofNat 486154, Int.ofNat 2463489, Int.negSucc 3016670,
    Int.ofNat 355375, Int.ofNat 2835055, Int.negSucc 2492127, Int.negSucc 1000951, Int.ofNat 3314410, Int.negSucc 846211, Int.negSucc 4404939, Int.ofNat 420387,
    Int.ofNat 4901931, Int.ofNat 2070061, Int.negSucc 2779206, Int.negSucc 3182966, Int.negSucc 349653, Int.ofNat 1558144, Int.ofNat 1404811, Int.ofNat 374435,
    Int.negSucc 419439, Int.negSucc 588490, Int.negSucc 336867, Int.negSucc 38814, Int.ofNat 115967, Int.ofNat 127675, Int.ofNat 71924, Int.ofNat 21057,
    Int.negSucc 1882, Int.negSucc 7931, Int.negSucc 5719, Int.negSucc 2726, Int.negSucc 1256, Int.negSucc 305, Int.negSucc 141, Int.negSucc 11
]
]

private def st_LHA_ccc4_p2 : List (List Int) := [
  [
    Int.negSucc 225705559669, Int.ofNat 474373075443, Int.negSucc 528779190464, Int.ofNat 578424987500, Int.negSucc 583363965259, Int.ofNat 519451510445, Int.negSucc 389818560595, Int.ofNat 223164420431,
    Int.negSucc 60673102665, Int.negSucc 61276421594, Int.ofNat 124196231622, Int.negSucc 131136408305, Int.ofNat 100927339908, Int.negSucc 57457060814, Int.ofNat 19770759496, Int.ofNat 2966388891,
    Int.negSucc 10922906498, Int.ofNat 9532425011, Int.negSucc 4933072510, Int.ofNat 1122304438, Int.ofNat 619114173, Int.negSucc 781802420, Int.ofNat 351618669, Int.ofNat 6217268,
    Int.negSucc 112990428, Int.ofNat 72214357, Int.negSucc 17130852, Int.negSucc 457954, Int.negSucc 4652971, Int.ofNat 6020593, Int.ofNat 1525844, Int.negSucc 9863146,
    Int.ofNat 9965285, Int.negSucc 3652856, Int.negSucc 3054592, Int.ofNat 5581058, Int.negSucc 3519576, Int.ofNat 657954, Int.ofNat 1386681, Int.negSucc 1632468,
    Int.ofNat 1209400, Int.negSucc 874721, Int.ofNat 13239, Int.ofNat 1021935, Int.negSucc 1683441, Int.ofNat 1014541, Int.ofNat 1042336, Int.negSucc 2215895,
    Int.ofNat 887991, Int.ofNat 1790136, Int.negSucc 2245828, Int.negSucc 388889, Int.ofNat 2925946, Int.negSucc 1501366, Int.negSucc 4253427, Int.ofNat 1579991,
    Int.ofNat 5229722, Int.ofNat 865669, Int.negSucc 3488957, Int.negSucc 2649588, Int.ofNat 232064, Int.ofNat 1677306, Int.ofNat 1274834, Int.ofNat 152038,
    Int.negSucc 544913, Int.negSucc 553333, Int.negSucc 267100, Int.ofNat 1361, Int.ofNat 137305, Int.ofNat 121441, Int.ofNat 56623, Int.ofNat 16355,
    Int.negSucc 5796, Int.negSucc 8205, Int.negSucc 4580, Int.negSucc 2810, Int.negSucc 684, Int.negSucc 381, Int.negSucc 40, Int.negSucc 28
],
  [
    Int.ofNat 55602627364, Int.negSucc 89339467357, Int.ofNat 27689986889, Int.ofNat 61834263111, Int.negSucc 160045362860, Int.ofNat 243574035391, Int.negSucc 290967762562, Int.ofNat 289982847020,
    Int.negSucc 242563233388, Int.ofNat 164454421704, Int.negSucc 79085872275, Int.ofNat 8499449815, Int.ofNat 34294025198, Int.negSucc 48152140640, Int.ofNat 41252459174, Int.negSucc 25368128611,
    Int.ofNat 10309300302, Int.negSucc 994924805, Int.negSucc 2343894416, Int.ofNat 2037073544, Int.negSucc 658947773, Int.negSucc 282977132, Int.ofNat 478324014, Int.negSucc 259395293,
    Int.ofNat 17155050, Int.ofNat 80508339, Int.negSucc 63055852, Int.ofNat 19033055, Int.ofNat 1473143, Int.negSucc 774742, Int.negSucc 2690030, Int.negSucc 1254050,
    Int.ofNat 7002069, Int.negSucc 7969260, Int.ofNat 2905536, Int.ofNat 3590695, Int.negSucc 5843906, Int.ofNat 3848054, Int.ofNat 473132, Int.negSucc 3196441,
    Int.ofNat 3080936, Int.negSucc 1321343, Int.negSucc 1032926, Int.ofNat 2304178, Int.negSucc 2081540, Int.ofNat 627861, Int.ofNat 1675402, Int.negSucc 2721676,
    Int.ofNat 1139564, Int.ofNat 1924004, Int.negSucc 2906021, Int.ofNat 319487, Int.ofNat 2994941, Int.negSucc 2823034, Int.negSucc 3643565, Int.ofNat 3175753,
    Int.ofNat 4805689, Int.negSucc 479739, Int.negSucc 3766201, Int.negSucc 2070195, Int.ofNat 767000, Int.ofNat 1781382, Int.ofNat 1056137, Int.negSucc 88677,
    Int.negSucc 622088, Int.negSucc 498689, Int.negSucc 199523, Int.ofNat 43524, Int.ofNat 153165, Int.ofNat 108367, Int.ofNat 43475, Int.ofNat 11319,
    Int.negSucc 9279, Int.negSucc 7530, Int.negSucc 3881, Int.negSucc 2593, Int.negSucc 287, Int.negSucc 411, Int.ofNat 33, Int.negSucc 42
],
  [
    Int.ofNat 154986206398, Int.negSucc 306437033646, Int.ofNat 291212572168, Int.negSucc 254162485258, Int.ofNat 188283515851, Int.negSucc 97489827599, Int.negSucc 1769065784, Int.ofNat 86395891926,
    Int.negSucc 136722189890, Int.ofNat 145034209451, Int.negSucc 118039559955, Int.ofNat 72510122010, Int.negSucc 27113062852, Int.negSucc 5021563835, Int.ofNat 19655068607, Int.negSucc 20148945752,
    Int.ofNat 13408339733, Int.negSucc 5766329949, Int.ofNat 712349364, Int.ofNat 1196315601, Int.negSucc 1081177250, Int.ofNat 336679393, Int.ofNat 189624937, Int.negSucc 302308205,
    Int.ofNat 173423165, Int.negSucc 19591911, Int.negSucc 54214641, Int.ofNat 53064236, Int.negSucc 24506267, Int.ofNat 2095755, Int.ofNat 5079027, Int.negSucc 4938995,
    Int.ofNat 3827798, Int.negSucc 4020705, Int.ofNat 3785934, Int.negSucc 1310493, Int.negSucc 1700272, Int.ofNat 4085394, Int.negSucc 3559730, Int.ofNat 869234,
    Int.ofNat 2040921, Int.negSucc 3577609, Int.ofNat 2228813, Int.ofNat 688452, Int.negSucc 2956135, Int.ofNat 2911151, Int.negSucc 21652, Int.negSucc 2900765,
    Int.ofNat 2840142, Int.ofNat 420542, Int.negSucc 3095810, Int.ofNat 1780231, Int.ofNat 1949269, Int.negSucc 3815367, Int.negSucc 2236850, Int.ofNat 4249024,
    Int.ofNat 3955772, Int.negSucc 1644523, Int.negSucc 3857031, Int.negSucc 1422758, Int.ofNat 1315051, Int.ofNat 1814360, Int.ofNat 720263, Int.negSucc 315298,
    Int.negSucc 615108, Int.negSucc 457136, Int.negSucc 138053, Int.ofNat 107152, Int.ofNat 145290, Int.ofNat 92093, Int.ofNat 38870, Int.negSucc 427,
    Int.negSucc 8762, Int.negSucc 6594, Int.negSucc 4302, Int.negSucc 1289, Int.negSucc 614, Int.negSucc 115, Int.negSucc 37, Int.negSucc 7
],
  [
    Int.ofNat 146655880204, Int.negSucc 303174528502, Int.ofNat 324644139759, Int.negSucc 337785095149, Int.ofNat 321684874795, Int.negSucc 265864776081, Int.ofNat 176264839228, Int.negSucc 72960834310,
    Int.negSucc 18756865563, Int.ofNat 79037416708, Int.negSucc 100599573797, Int.ofNat 89489482341, Int.negSucc 60163146553, Int.ofNat 28197182232, Int.negSucc 4383800237, Int.negSucc 7550075860,
    Int.ofNat 9649451140, Int.negSucc 6560913260, Int.ofNat 2545021662, Int.ofNat 78261429, Int.negSucc 924390092, Int.ofNat 676425429, Int.negSucc 157528403, Int.negSucc 163141285,
    Int.ofNat 212492350, Int.negSucc 117477699, Int.ofNat 13518941, Int.ofNat 38206717, Int.negSucc 42290379, Int.ofNat 24505466, Int.negSucc 6640282, Int.negSucc 4254494,
    Int.ofNat 7678032, Int.negSucc 6755267, Int.ofNat 4307377, Int.negSucc 1408665, Int.negSucc 451068, Int.ofNat 2113358, Int.negSucc 2643905, Int.ofNat 2020227,
    Int.negSucc 417971, Int.negSucc 1765875, Int.ofNat 2370701, Int.negSucc 1038249, Int.negSucc 1256940, Int.ofNat 2719575, Int.negSucc 1209174, Int.negSucc 1714160,
    Int.ofNat 2927418, Int.negSucc 717173, Int.negSucc 2490886, Int.ofNat 2456156, Int.ofNat 826558, Int.negSucc 4303070, Int.negSucc 734566, Int.ofNat 5090351,
    Int.ofNat 2810776, Int.negSucc 2826259, Int.negSucc 3692801, Int.negSucc 553873, Int.ofNat 1776810, Int.ofNat 1615660, Int.ofNat 397612, Int.negSucc 456151,
    Int.negSucc 641951, Int.negSucc 383845, Int.negSucc 44909, Int.ofNat 128993, Int.ofNat 140626, Int.ofNat 81690, Int.ofNat 23058, Int.negSucc 4251,
    Int.negSucc 8969, Int.negSucc 6607, Int.negSucc 3129, Int.negSucc 1117, Int.negSucc 414, Int.negSucc 66, Int.negSucc 33, Int.ofNat 0
],
  [
    Int.ofNat 46298001871, Int.negSucc 108345555816, Int.ofNat 151707045068, Int.negSucc 211350869422, Int.ofNat 270069661565, Int.negSucc 308568991551, Int.ofNat 311382792380, Int.negSucc 272909406510,
    Int.ofNat 200459994507, Int.negSucc 112133736183, Int.ofNat 29978569706, Int.ofNat 28411882330, Int.negSucc 55794703751, Int.ofNat 56089705926, Int.negSucc 40393378678, Int.ofNat 20905955332,
    Int.negSucc 6031152426, Int.negSucc 1387619776, Int.ofNat 2834640917, Int.negSucc 1480220011, Int.negSucc 69749164, Int.ofNat 706020401, Int.negSucc 535643338, Int.ofNat 115281951,
    Int.ofNat 149291661, Int.negSucc 176892684, Int.ofNat 83201679, Int.ofNat 3753219, Int.negSucc 35976498, Int.ofNat 28575112, Int.negSucc 13030382, Int.ofNat 3197262,
    Int.ofNat 1219041, Int.negSucc 4300623, Int.ofNat 6540604, Int.negSucc 5399205, Int.ofNat 1816168, Int.ofNat 2582324, Int.negSucc 4341788, Int.ofNat 2897198,
    Int.negSucc 39130, Int.negSucc 2560201, Int.ofNat 2696985, Int.negSucc 750198, Int.negSucc 1657897, Int.ofNat 2989982, Int.negSucc 1399740, Int.negSucc 1695282,
    Int.ofNat 3395491, Int.negSucc 1500707, Int.negSucc 2292676, Int.ofNat 3224402, Int.negSucc 416382, Int.negSucc 4617287, Int.ofNat 1234352, Int.ofNat 5514760,
    Int.ofNat 1075635, Int.negSucc 3710565, Int.negSucc 3030954, Int.ofNat 237248, Int.ofNat 2019061, Int.ofNat 1423918, Int.ofNat 40460, Int.negSucc 622843,
    Int.negSucc 567618, Int.negSucc 299901, Int.ofNat 8156, Int.ofNat 169340, Int.ofNat 124403, Int.ofNat 60473, Int.ofNat 18570, Int.negSucc 11908,
    Int.negSucc 7884, Int.negSucc 5215, Int.negSucc 3318, Int.negSucc 141, Int.negSucc 666, Int.ofNat 140, Int.negSucc 93, Int.ofNat 26
],
  [
    Int.negSucc 172098771652, Int.ofNat 344165634183, Int.negSucc 336190893558, Int.ofNat 302350436562, Int.negSucc 228138943689, Int.ofNat 115022475232, Int.ofNat 15980175676, Int.negSucc 132113026832,
    Int.ofNat 203586201682, Int.negSucc 216801315701, Int.ofNat 179112147941, Int.negSucc 113423169617, Int.ofNat 46594613576, Int.ofNat 1732515862, Int.negSucc 24661625386, Int.ofNat 26659331381,
    Int.negSucc 17752522192, Int.ofNat 7340601774, Int.negSucc 621998382, Int.negSucc 1629136076, Int.ofNat 1165961970, Int.negSucc 69158280, Int.negSucc 505244359, Int.ofNat 435885282,
    Int.negSucc 108237053, Int.negSucc 122515231, Int.ofNat 152630729, Int.negSucc 68160175, Int.negSucc 14713489, Int.ofNat 42372940, Int.negSucc 28384728, Int.ofNat 5929987,
    Int.ofNat 5283489, Int.negSucc 5589728, Int.ofNat 3498567, Int.negSucc 2870541, Int.ofNat 3436480, Int.negSucc 1934879, Int.negSucc 1289351, Int.ofNat 4024541,
    Int.negSucc 4136274, Int.ofNat 966585, Int.ofNat 2478134, Int.negSucc 3626350, Int.ofNat 1595498, Int.ofNat 2055465, Int.negSucc 3235585, Int.ofNat 1010105,
    Int.ofNat 2491163, Int.negSucc 3135297, Int.negSucc 237787, Int.ofNat 2940780, Int.negSucc 2268132, Int.negSucc 3418210, Int.ofNat 2893607, Int.ofNat 4924346,
    Int.negSucc 344410, Int.negSucc 4300103, Int.negSucc 2385612, Int.ofNat 1241875, Int.ofNat 2152248, Int.ofNat 907459, Int.negSucc 219808, Int.negSucc 636890,
    Int.negSucc 570351, Int.negSucc 191089, Int.ofNat 103544, Int.ofNat 149129, Int.ofNat 115695, Int.ofNat 52181, Int.negSucc 2139, Int.negSucc 7982,
    Int.negSucc 8455, Int.negSucc 5532, Int.negSucc 1078, Int.negSucc 1013, Int.ofNat 19, Int.negSucc 92, Int.ofNat 7, Int.negSucc 2
],
  [
    Int.negSucc 137739541719, Int.ofNat 289188211178, Int.negSucc 324251153077, Int.ofNat 364419130349, Int.negSucc 388678766921, Int.ofNat 378785988487, Int.negSucc 326482799584, Int.ofNat 237471811630,
    Int.negSucc 130034109440, Int.ofNat 28424314689, Int.ofNat 46229998783, Int.negSucc 83368712204, Int.ofNat 85458337809, Int.negSucc 64772829712, Int.ofNat 36726900285, Int.negSucc 13393349576,
    Int.ofNat 141090001, Int.ofNat 3872660751, Int.negSucc 2710667376, Int.ofNat 417541965, Int.ofNat 821226229, Int.negSucc 762423806, Int.ofNat 150370793, Int.ofNat 291098753,
    Int.negSucc 325766196, Int.ofNat 117920427, Int.ofNat 75662937, Int.negSucc 129092687, Int.ofNat 70834935, Int.ofNat 7065066, Int.negSucc 43414171, Int.ofNat 33932803,
    Int.negSucc 7439631, Int.negSucc 9886567, Int.ofNat 11641490, Int.negSucc 4888127, Int.negSucc 256914, Int.ofNat 1156513, Int.ofNat 156300, Int.negSucc 268851,
    Int.negSucc 1509403, Int.ofNat 2452918, Int.negSucc 1399848, Int.negSucc 1090302, Int.ofNat 2451241, Int.negSucc 835127, Int.negSucc 1379949, Int.ofNat 1757260,
    Int.ofNat 558721, Int.negSucc 2437361, Int.ofNat 715990, Int.ofNat 1823335, Int.negSucc 2885325, Int.negSucc 2224024, Int.ofNat 4159915, Int.ofNat 4242957,
    Int.negSucc 2154483, Int.negSucc 4600631, Int.negSucc 1068855, Int.ofNat 2001778, Int.ofNat 1828751, Int.ofNat 533438, Int.negSucc 393178, Int.negSucc 743901,
    Int.negSucc 469479, Int.negSucc 45218, Int.ofNat 118964, Int.ofNat 148519, Int.ofNat 111387, Int.ofNat 23482, Int.negSucc 7108, Int.negSucc 6085,
    Int.negSucc 10773, Int.negSucc 2857, Int.negSucc 850, Int.negSucc 1088, Int.ofNat 416, Int.negSucc 292, Int.ofNat 116, Int.negSucc 44
],
  [
    Int.ofNat 69530146542, Int.negSucc 137896451368, Int.ofNat 128884390411, Int.negSucc 99955834225, Int.ofNat 42873793708, Int.ofNat 37710192572, Int.negSucc 122901817502, Int.ofNat 187245112389,
    Int.negSucc 210927682400, Int.ofNat 189295383630, Int.negSucc 134382631229, Int.ofNat 68206588966, Int.negSucc 12214496701, Int.negSucc 21188853251, Int.ofNat 31239264530, Int.negSucc 25575815878,
    Int.ofNat 14262934623, Int.negSucc 4748744379, Int.negSucc 103923416, Int.ofNat 1076311612, Int.negSucc 348077597, Int.negSucc 356499864, Int.ofNat 442244191, Int.negSucc 134037797,
    Int.negSucc 151472589, Int.ofNat 210464024, Int.negSucc 98849901, Int.negSucc 31644686, Int.ofNat 83127645, Int.negSucc 56178805, Int.ofNat 3378876, Int.ofNat 29104063,
    Int.negSucc 28677644, Int.ofNat 9725428, Int.ofNat 8502305, Int.negSucc 14581763, Int.ofNat 9637781, Int.negSucc 529579, Int.negSucc 5722430, Int.ofNat 6450553,
    Int.negSucc 3364452, Int.negSucc 618756, Int.ofNat 2847295, Int.negSucc 2945803, Int.ofNat 1298451, Int.ofNat 1194996, Int.negSucc 2506342, Int.ofNat 1877642,
    Int.ofNat 1085356, Int.negSucc 3316713, Int.ofNat 1386648, Int.ofNat 1656851, Int.negSucc 3985318, Int.negSucc 632797, Int.ofNat 5629860, Int.ofNat 2396413,
    Int.negSucc 3939414, Int.negSucc 3777194, Int.ofNat 194183, Int.ofNat 2191868, Int.ofNat 1621766, Int.ofNat 187712, Int.negSucc 735967, Int.negSucc 673010,
    Int.negSucc 275932, Int.negSucc 22812, Int.ofNat 156734, Int.ofNat 172186, Int.ofNat 60084, Int.ofNat 13392, Int.negSucc 2741, Int.negSucc 16304,
    Int.negSucc 4514, Int.negSucc 2371, Int.negSucc 1839, Int.ofNat 529, Int.negSucc 473, Int.ofNat 173, Int.negSucc 66, Int.ofNat 19
]
]

private def st_LHA_ccc4_p3 : List (List Int) := [
  [
    Int.ofNat 84493262706, Int.negSucc 173207975501, Int.ofNat 182772556579, Int.negSucc 189688606594, Int.ofNat 184536893988, Int.negSucc 160769844082, Int.ofNat 118082182301, Int.negSucc 63268561549,
    Int.ofNat 8003995404, Int.ofNat 35601808222, Int.negSucc 59634693857, Int.ofNat 63032122064, Int.negSucc 51107181479, Int.ofNat 32467139716, Int.negSucc 15096599878, Int.ofNat 3590364303,
    Int.ofNat 1436669666, Int.negSucc 2037331360, Int.ofNat 922028102, Int.ofNat 45348530, Int.negSucc 280009358, Int.ofNat 54494194, Int.ofNat 173102700, Int.negSucc 186114346,
    Int.ofNat 46457698, Int.ofNat 82387163, Int.negSucc 108718911, Int.ofNat 51244589, Int.ofNat 17822492, Int.negSucc 46928494, Int.ofNat 32736553, Int.negSucc 1738272,
    Int.negSucc 18881343, Int.ofNat 20090997, Int.negSucc 8019505, Int.negSucc 5369937, Int.ofNat 11794825, Int.negSucc 9608456, Int.ofNat 2521620, Int.ofNat 4320620,
    Int.negSucc 7094316, Int.ofNat 5065397, Int.negSucc 618922, Int.negSucc 3461252, Int.ofNat 4376109, Int.negSucc 1793679, Int.negSucc 1641098, Int.ofNat 3456881,
    Int.negSucc 1238886, Int.negSucc 2561332, Int.ofNat 2608539, Int.negSucc 120558, Int.negSucc 3988754, Int.ofNat 1697431, Int.ofNat 5711977, Int.ofNat 168297,
    Int.negSucc 4831840, Int.negSucc 2747003, Int.ofNat 1287538, Int.ofNat 2447433, Int.ofNat 1121104, Int.negSucc 343308, Int.negSucc 750665, Int.negSucc 551571,
    Int.negSucc 227803, Int.ofNat 90968, Int.ofNat 192090, Int.ofNat 119368, Int.ofNat 51645, Int.ofNat 4833, Int.negSucc 15310, Int.negSucc 8987,
    Int.negSucc 4844, Int.negSucc 2357, Int.negSucc 246, Int.negSucc 252, Int.negSucc 5, Int.ofNat 3, Int.negSucc 9, Int.ofNat 4
],
  [
    Int.ofNat 26903719599, Int.negSucc 57256442902, Int.ofNat 66292734485, Int.negSucc 77333902986, Int.ofNat 85566051567, Int.negSucc 86503072326, Int.ofNat 77659366022, Int.negSucc 59663146552,
    Int.ofNat 36228635494, Int.negSucc 12831728028, Int.negSucc 5374102757, Int.ofNat 15450685851, Int.negSucc 17474183700, Int.ofNat 13964261209, Int.negSucc 8371892286, Int.ofNat 3512576680,
    Int.negSucc 690629922, Int.negSucc 231753516, Int.ofNat 136659083, Int.ofNat 124330648, Int.negSucc 153157212, Int.negSucc 14195486, Int.ofNat 170000500, Int.negSucc 183485705,
    Int.ofNat 75870061, Int.ofNat 45468740, Int.negSucc 97307790, Int.ofNat 70217958, Int.negSucc 10500653, Int.negSucc 31537954, Int.ofNat 36956514, Int.negSucc 17168695,
    Int.negSucc 4526841, Int.ofNat 14263803, Int.negSucc 11227673, Int.ofNat 2777707, Int.ofNat 3803709, Int.negSucc 5868110, Int.ofNat 4042283, Int.negSucc 527232,
    Int.negSucc 2455096, Int.ofNat 3632074, Int.negSucc 2489358, Int.negSucc 485277, Int.ofNat 2771786, Int.negSucc 2708027, Int.ofNat 293032, Int.ofNat 2756961,
    Int.negSucc 2326967, Int.negSucc 1192968, Int.ofNat 2618136, Int.negSucc 1714214, Int.negSucc 2957652, Int.ofNat 3816400, Int.ofNat 4762730, Int.negSucc 2144453,
    Int.negSucc 5117792, Int.negSucc 1249184, Int.ofNat 2364280, Int.ofNat 2123096, Int.ofNat 467447, Int.negSucc 525859, Int.negSucc 803606, Int.negSucc 489343,
    Int.negSucc 28407, Int.ofNat 135049, Int.ofNat 160362, Int.ofNat 124123, Int.ofNat 20565, Int.negSucc 11279, Int.negSucc 6605, Int.negSucc 12768,
    Int.negSucc 2549, Int.negSucc 684, Int.negSucc 1226, Int.ofNat 602, Int.negSucc 373, Int.ofNat 157, Int.negSucc 58, Int.ofNat 18
],
  [
    Int.ofNat 31374875335, Int.negSucc 62759784476, Int.ofNat 64851973493, Int.negSucc 73141066968, Int.ofNat 89243449512, Int.negSucc 108920559531, Int.ofNat 122839314531, Int.negSucc 121348820579,
    Int.ofNat 100241619103, Int.negSucc 63679072958, Int.ofNat 22397520308, Int.ofNat 11613685474, Int.negSucc 30645228115, Int.ofNat 33938059845, Int.negSucc 26491702170, Int.ofNat 15409372268,
    Int.negSucc 6247664577, Int.ofNat 1253470308, Int.ofNat 200206650, Int.ofNat 34841248, Int.negSucc 417403426, Int.ofNat 359645703, Int.negSucc 20687257, Int.negSucc 242175816,
    Int.ofNat 256798422, Int.negSucc 99186988, Int.negSucc 62027316, Int.ofNat 119727656, Int.negSucc 78355560, Int.ofNat 5923394, Int.ofNat 38579522, Int.negSucc 37938177,
    Int.ofNat 12728451, Int.ofNat 9932484, Int.negSucc 15668330, Int.ofNat 7110772, Int.ofNat 3510159, Int.negSucc 7988602, Int.ofNat 4886341, Int.ofNat 1271129,
    Int.negSucc 4768715, Int.ofNat 4309813, Int.negSucc 1252952, Int.negSucc 2263676, Int.ofNat 3422359, Int.negSucc 2421140, Int.negSucc 25101, Int.ofNat 2998817,
    Int.negSucc 2929780, Int.negSucc 562129, Int.ofNat 2625537, Int.negSucc 2746100, Int.negSucc 1582860, Int.ofNat 5492928, Int.ofNat 2952051, Int.negSucc 4484763,
    Int.negSucc 4271146, Int.ofNat 583977, Int.ofNat 2593320, Int.ofNat 1688239, Int.ofNat 71371, Int.negSucc 931794, Int.negSucc 718657, Int.negSucc 206795,
    Int.negSucc 17509, Int.ofNat 164097, Int.ofNat 204361, Int.ofNat 53626, Int.ofNat 4009, Int.negSucc 13, Int.negSucc 20777, Int.negSucc 5232,
    Int.negSucc 762, Int.negSucc 2658, Int.ofNat 903, Int.negSucc 403, Int.ofNat 48, Int.ofNat 31, Int.negSucc 30, Int.ofNat 15
],
  [
    Int.negSucc 49959864282, Int.ofNat 103899915938, Int.negSucc 110655465692, Int.ofNat 107904967020, Int.negSucc 84136575952, Int.ofNat 36428155548, Int.ofNat 26385463455, Int.negSucc 87020189617,
    Int.ofNat 127637774557, Int.negSucc 137920481038, Int.ofNat 119101938155, Int.negSucc 82227394334, Int.ofNat 42186811143, Int.negSucc 11053719357, Int.negSucc 5918227120, Int.ofNat 10303408515,
    Int.negSucc 7503852128, Int.ofNat 3037431935, Int.negSucc 139706517, Int.negSucc 596593978, Int.ofNat 131660622, Int.ofNat 393476617, Int.negSucc 453071263, Int.ofNat 155786432,
    Int.ofNat 148613047, Int.negSucc 241304708, Int.ofNat 138775401, Int.ofNat 13285595, Int.negSucc 93268155, Int.ofNat 77768812, Int.negSucc 15232079, Int.negSucc 32917243,
    Int.ofNat 39937202, Int.negSucc 15829891, Int.negSucc 12250334, Int.ofNat 23027426, Int.negSucc 14458354, Int.negSucc 2614841, Int.ofNat 13580933, Int.negSucc 11847718,
    Int.ofNat 1941209, Int.ofNat 7312287, Int.negSucc 9045950, Int.ofNat 3183479, Int.ofNat 3722317, Int.negSucc 6657571, Int.ofNat 3715674, Int.ofNat 2412491,
    Int.negSucc 5458916, Int.ofNat 2462443, Int.ofNat 1968296, Int.negSucc 4726266, Int.ofNat 1530102, Int.ofNat 6324620, Int.negSucc 556443, Int.negSucc 5381615,
    Int.negSucc 2494928, Int.ofNat 1606712, Int.ofNat 2851725, Int.ofNat 1177691, Int.negSucc 778960, Int.negSucc 900174, Int.negSucc 398644, Int.negSucc 231339,
    Int.ofNat 80985, Int.ofNat 265729, Int.ofNat 111567, Int.ofNat 25816, Int.ofNat 18132, Int.negSucc 23732, Int.negSucc 14792, Int.ofNat 1606,
    Int.negSucc 5209, Int.ofNat 302, Int.ofNat 560, Int.negSucc 790, Int.ofNat 503, Int.negSucc 242, Int.ofNat 94, Int.negSucc 30
],
  [
    Int.negSucc 90199528367, Int.ofNat 181782655890, Int.negSucc 186381433905, Int.ofNat 194225354829, Int.negSucc 202322321931, Int.ofNat 203646931345, Int.negSucc 189586595877, Int.ofNat 154939272937,
    Int.negSucc 102209259897, Int.ofNat 42004723739, Int.ofNat 11202271979, Int.negSucc 45595663057, Int.ofNat 57011890840, Int.negSucc 49719997626, Int.ofNat 33051361227, Int.negSucc 16330681524,
    Int.ofNat 5091898648, Int.negSucc 201070492, Int.negSucc 520732562, Int.negSucc 152040933, Int.ofNat 520924135, Int.negSucc 273060260, Int.negSucc 155324586, Int.ofNat 337924525,
    Int.negSucc 212081034, Int.negSucc 20207701, Int.ofNat 150856639, Int.negSucc 125240682, Int.ofNat 22019137, Int.ofNat 56532296, Int.negSucc 64313868, Int.ofNat 23083773,
    Int.ofNat 21531792, Int.negSucc 37402686, Int.ofNat 22851891, Int.ofNat 3090008, Int.negSucc 20882263, Int.ofNat 20161833, Int.negSucc 6483277, Int.negSucc 7995304,
    Int.ofNat 13571478, Int.negSucc 7892049, Int.negSucc 1907186, Int.ofNat 7265832, Int.negSucc 5644749, Int.negSucc 875181, Int.ofNat 5110315, Int.negSucc 3103887,
    Int.negSucc 1983769, Int.ofNat 3903443, Int.negSucc 1778785, Int.negSucc 2803627, Int.ofNat 4382837, Int.ofNat 4141222, Int.negSucc 2900446, Int.negSucc 5244641,
    Int.negSucc 980889, Int.ofNat 3066699, Int.ofNat 2463933, Int.negSucc 15056, Int.negSucc 894833, Int.negSucc 705597, Int.negSucc 432830, Int.negSucc 32035,
    Int.ofNat 213520, Int.ofNat 179272, Int.ofNat 91030, Int.ofNat 24824, Int.negSucc 14073, Int.negSucc 18127, Int.negSucc 7379, Int.negSucc 2263,
    Int.negSucc 2131, Int.ofNat 444, Int.negSucc 32, Int.negSucc 265, Int.ofNat 253, Int.negSucc 158, Int.ofNat 76, Int.negSucc 30
],
  [
    Int.ofNat 19766394934, Int.negSucc 40865806600, Int.ofNat 40984344068, Int.negSucc 31141917140, Int.ofNat 4483970477, Int.ofNat 37843173026, Int.negSucc 85326234494, Int.ofNat 122498742625,
    Int.negSucc 136517251922, Int.ofNat 123431960951, Int.negSucc 89676857609, Int.ofNat 48328247762, Int.negSucc 12662416514, Int.negSucc 9303538048, Int.ofNat 16733510756, Int.negSucc 14175559716,
    Int.ofNat 7865845654, Int.negSucc 2491864890, Int.negSucc 138178003, Int.ofNat 524604837, Int.negSucc 31384383, Int.negSucc 318245482, Int.ofNat 248966250, Int.ofNat 11135058,
    Int.negSucc 173897391, Int.ofNat 145369673, Int.negSucc 17349300, Int.negSucc 79038702, Int.ofNat 86440687, Int.negSucc 32259659, Int.negSucc 22849022, Int.ofNat 42514096,
    Int.negSucc 26805215, Int.negSucc 653934, Int.ofNat 17887921, Int.negSucc 17820464, Int.ofNat 5261953, Int.ofNat 7248441, Int.negSucc 11813125, Int.ofNat 6973839,
    Int.ofNat 2140738, Int.negSucc 7568815, Int.ofNat 6161652, Int.negSucc 515511, Int.negSucc 4316729, Int.ofNat 3645906, Int.ofNat 265419, Int.negSucc 2794048,
    Int.ofNat 856449, Int.ofNat 1951982, Int.negSucc 2345200, Int.negSucc 375167, Int.ofNat 4935210, Int.ofNat 2008756, Int.negSucc 4882960, Int.negSucc 4442887,
    Int.ofNat 1364764, Int.ofNat 3541960, Int.ofNat 1375253, Int.negSucc 615886, Int.negSucc 983984, Int.negSucc 615867, Int.negSucc 204405, Int.ofNat 77609,
    Int.ofNat 224309, Int.ofNat 165778, Int.ofNat 47255, Int.ofNat 7487, Int.negSucc 19285, Int.negSucc 18269, Int.negSucc 734, Int.negSucc 4407,
    Int.negSucc 235, Int.ofNat 766, Int.negSucc 888, Int.ofNat 562, Int.negSucc 272, Int.ofNat 105, Int.negSucc 33, Int.ofNat 8
],
  [
    Int.ofNat 60641118084, Int.negSucc 125999647290, Int.ofNat 136710195632, Int.negSucc 144751293476, Int.ofNat 140460189710, Int.negSucc 117989660877, Int.ofNat 78451398467, Int.negSucc 29884162128,
    Int.negSucc 15940911784, Int.ofNat 48326022853, Int.negSucc 61758479986, Int.ofNat 57458714672, Int.negSucc 41895365929, Int.ofNat 23333498795, Int.negSucc 8327451173, Int.negSucc 223754081,
    Int.ofNat 2919362090, Int.negSucc 2248253336, Int.ofNat 728534201, Int.ofNat 212373508, Int.negSucc 345913559, Int.ofNat 89986242, Int.ofNat 113468813, Int.negSucc 110356601,
    Int.negSucc 6190107, Int.ofNat 88826746, Int.negSucc 77418701, Int.ofNat 10344110, Int.ofNat 44702507, Int.negSucc 53169485, Int.ofNat 27115455, Int.ofNat 3018892,
    Int.negSucc 16245133, Int.ofNat 12916102, Int.negSucc 4080676, Int.negSucc 828690, Int.negSucc 320903, Int.ofNat 2592999, Int.negSucc 2831406, Int.negSucc 439781,
    Int.ofNat 4305189, Int.negSucc 5314073, Int.ofNat 2949928, Int.ofNat 1430682, Int.negSucc 4365146, Int.ofNat 3003471, Int.ofNat 408895, Int.negSucc 3372985,
    Int.ofNat 1605282, Int.ofNat 2121719, Int.negSucc 3157070, Int.ofNat 1431214, Int.ofNat 5673766, Int.negSucc 1353421, Int.negSucc 6251779, Int.negSucc 1873267,
    Int.ofNat 3039182, Int.ofNat 3088170, Int.ofNat 431273, Int.negSucc 1246589, Int.negSucc 870101, Int.negSucc 280946, Int.negSucc 159170, Int.ofNat 161085,
    Int.ofNat 287745, Int.ofNat 76541, Int.ofNat 17061, Int.ofNat 13900, Int.negSucc 36724, Int.negSucc 9902, Int.ofNat 4230, Int.negSucc 7745,
    Int.ofNat 2628, Int.ofNat 21, Int.negSucc 1026, Int.ofNat 936, Int.negSucc 564, Int.ofNat 267, Int.negSucc 106, Int.ofNat 36
],
  [
    Int.ofNat 25039309656, Int.negSucc 48179073746, Int.ofNat 45813697754, Int.negSucc 50159156156, Int.ofNat 65879127497, Int.negSucc 90027538567, Int.ofNat 112128513009, Int.negSucc 119661891152,
    Int.ofNat 105372707890, Int.negSucc 71653168028, Int.ofNat 29332244943, Int.ofNat 8060291265, Int.negSucc 30833775637, Int.ofNat 36740620157, Int.negSucc 30231106015, Int.ofNat 18681194540,
    Int.negSucc 8328367893, Int.ofNat 2085293739, Int.ofNat 257844625, Int.negSucc 424371169, Int.ofNat 37525553, Int.ofNat 132879039, Int.negSucc 54957702, Int.negSucc 45524876,
    Int.ofNat 42538813, Int.ofNat 24947031, Int.negSucc 65948192, Int.ofNat 44399216, Int.ofNat 6927221, Int.negSucc 38643694, Int.ofNat 32297610, Int.negSucc 5073359,
    Int.negSucc 14621140, Int.ofNat 14433190, Int.negSucc 1347349, Int.negSucc 8991050, Int.ofNat 7437343, Int.ofNat 1919876, Int.negSucc 10016296, Int.ofNat 8739385,
    Int.negSucc 64429, Int.negSucc 8414886, Int.ofNat 10087193, Int.negSucc 3544849, Int.negSucc 4732995, Int.ofNat 7745117, Int.negSucc 4307753, Int.negSucc 3089387,
    Int.ofNat 5059459, Int.negSucc 1185719, Int.negSucc 2525016, Int.ofNat 5040422, Int.ofNat 2904026, Int.negSucc 4610447, Int.negSucc 4947347, Int.ofNat 402501,
    Int.ofNat 4092423, Int.ofNat 2239954, Int.negSucc 1040827, Int.negSucc 1187237, Int.negSucc 417119, Int.negSucc 387238, Int.ofNat 41741, Int.ofNat 345100,
    Int.ofNat 121060, Int.ofNat 53609, Int.ofNat 46030, Int.negSucc 45135, Int.negSucc 20378, Int.ofNat 6300, Int.negSucc 10367, Int.ofNat 1478,
    Int.ofNat 1320, Int.negSucc 1740, Int.ofNat 1057, Int.negSucc 435, Int.ofNat 118, Int.negSucc 11, Int.negSucc 9, Int.ofNat 6
]
]

private def st_LHA_ccc4_p4 : List (List Int) := [
  [
    Int.negSucc 24717182337, Int.ofNat 52546080964, Int.negSucc 59100747205, Int.ofNat 62283574754, Int.negSucc 55034437609, Int.ofNat 34117508818, Int.negSucc 2336624473, Int.negSucc 32285693168,
    Int.ofNat 59943443162, Int.negSucc 73319016373, Int.ofNat 70516991073, Int.negSucc 55308172507, Int.ofNat 34817417001, Int.negSucc 16113590188, Int.ofNat 3508074806, Int.ofNat 2283146612,
    Int.negSucc 3173839432, Int.ofNat 1898001186, Int.negSucc 514896881, Int.negSucc 149385629, Int.ofNat 202369419, Int.negSucc 59412044, Int.negSucc 10959390, Int.negSucc 12223688,
    Int.ofNat 38341402, Int.negSucc 13375189, Int.negSucc 36535577, Int.ofNat 58379883, Int.negSucc 31991870, Int.negSucc 16996841, Int.ofNat 47382217, Int.negSucc 39902281,
    Int.ofNat 6440806, Int.ofNat 24886393, Int.negSucc 32956390, Int.ofNat 17976300, Int.ofNat 5088671, Int.negSucc 18576255, Int.ofNat 15072947, Int.negSucc 2372590,
    Int.negSucc 8644351, Int.ofNat 9103204, Int.negSucc 1131333, Int.negSucc 5321890, Int.ofNat 5840782, Int.negSucc 416331, Int.negSucc 5184354, Int.ofNat 3127955,
    Int.ofNat 569852, Int.negSucc 1850199, Int.ofNat 2021742, Int.ofNat 3250809, Int.ofNat 135372, Int.negSucc 5133045, Int.negSucc 4104788, Int.ofNat 3309967,
    Int.ofNat 4477231, Int.negSucc 131540, Int.negSucc 1400848, Int.negSucc 626592, Int.negSucc 628281, Int.negSucc 111676, Int.ofNat 343232, Int.ofNat 151089,
    Int.ofNat 100013, Int.ofNat 94703, Int.negSucc 39155, Int.negSucc 37704, Int.ofNat 7015, Int.negSucc 10351, Int.negSucc 3678, Int.ofNat 4513,
    Int.negSucc 2619, Int.ofNat 524, Int.ofNat 406, Int.negSucc 507, Int.ofNat 328, Int.negSucc 158, Int.ofNat 62, Int.negSucc 20
],
  [
    Int.negSucc 24749731111, Int.ofNat 48406162014, Int.negSucc 46511332630, Int.ofNat 46787049817, Int.negSucc 51145067408, Int.ofNat 58333944310, Int.negSucc 64032972611, Int.ofNat 63202209363,
    Int.negSucc 53161138582, Int.ofNat 35358110822, Int.negSucc 14738883819, Int.negSucc 2803320143, Int.ofNat 13240436220, Int.negSucc 15892627371, Int.ofNat 12981202654, Int.negSucc 7902013978,
    Int.ofNat 3423525600, Int.negSucc 779046622, Int.negSucc 179160599, Int.ofNat 223938646, Int.negSucc 44437679, Int.negSucc 51853823, Int.ofNat 58818386, Int.negSucc 52211177,
    Int.ofNat 59601599, Int.negSucc 54037596, Int.ofNat 16108465, Int.ofNat 36635180, Int.negSucc 67108792, Int.ofNat 53854265, Int.negSucc 10686039, Int.negSucc 31295758,
    Int.ofNat 45977888, Int.negSucc 30063406, Int.ofNat 738855, Int.ofNat 22324560, Int.negSucc 26047652, Int.ofNat 13336824, Int.ofNat 3458096, Int.negSucc 14189000,
    Int.ofNat 12484228, Int.negSucc 3895027, Int.negSucc 3593891, Int.ofNat 6937384, Int.negSucc 3991110, Int.ofNat 269774, Int.ofNat 752245, Int.negSucc 2621583,
    Int.ofNat 2177640, Int.ofNat 283648, Int.negSucc 63519, Int.ofNat 4272296, Int.negSucc 2120784, Int.negSucc 7518713, Int.ofNat 320410, Int.ofNat 5452422,
    Int.ofNat 1861840, Int.negSucc 956141, Int.negSucc 1213511, Int.negSucc 878872, Int.negSucc 123220, Int.ofNat 178388, Int.ofNat 129507, Int.ofNat 214891,
    Int.ofNat 122225, Int.negSucc 29751, Int.negSucc 23871, Int.negSucc 10881, Int.negSucc 13329, Int.ofNat 21, Int.ofNat 123, Int.negSucc 644,
    Int.ofNat 326, Int.negSucc 148, Int.ofNat 103, Int.negSucc 87, Int.ofNat 62, Int.negSucc 35, Int.ofNat 16, Int.negSucc 6
],
  [
    Int.ofNat 5677968663, Int.negSucc 10591703774, Int.ofNat 8607447821, Int.negSucc 6152933734, Int.ofNat 4002932703, Int.negSucc 2572813079, Int.ofNat 1790452692, Int.negSucc 1274992704,
    Int.ofNat 659084883, Int.ofNat 165001446, Int.negSucc 1024556216, Int.ofNat 1631918649, Int.negSucc 1799954233, Int.ofNat 1548460611, Int.negSucc 1067563362, Int.ofNat 584715486,
    Int.negSucc 250883598, Int.ofNat 97553290, Int.negSucc 72665497, Int.ofNat 99372621, Int.negSucc 119649286, Int.ofNat 107746483, Int.negSucc 62066822, Int.negSucc 1137337,
    Int.ofNat 59850303, Int.negSucc 90671333, Int.ofNat 83491991, Int.negSucc 44496159, Int.negSucc 5324261, Int.ofNat 41794980, Int.negSucc 52538127, Int.ofNat 38202816,
    Int.negSucc 12495994, Int.negSucc 10501865, Int.ofNat 22283372, Int.negSucc 20517310, Int.ofNat 11153823, Int.ofNat 488510, Int.negSucc 8596404, Int.ofNat 9603468,
    Int.negSucc 6114355, Int.negSucc 211217, Int.ofNat 5130372, Int.negSucc 4738008, Int.ofNat 2291402, Int.ofNat 2177084, Int.negSucc 5345317, Int.ofNat 2443341,
    Int.ofNat 1962455, Int.negSucc 3528246, Int.ofNat 4458072, Int.ofNat 2196695, Int.negSucc 7441641, Int.negSucc 3695225, Int.ofNat 4033255, Int.ofNat 4139750,
    Int.ofNat 548864, Int.negSucc 1773873, Int.negSucc 1326461, Int.negSucc 105054, Int.negSucc 4134, Int.ofNat 50726, Int.ofNat 316742, Int.ofNat 158193,
    Int.negSucc 7160, Int.ofNat 2342, Int.negSucc 27811, Int.negSucc 23355, Int.ofNat 4703, Int.negSucc 2823, Int.negSucc 1058, Int.ofNat 1452,
    Int.negSucc 845, Int.ofNat 311, Int.negSucc 73, Int.ofNat 10, Int.negSucc 4, Int.ofNat 5, Int.negSucc 4, Int.ofNat 2
],
  [
    Int.negSucc 12585959387, Int.ofNat 22594325299, Int.negSucc 17112882316, Int.ofNat 13843852070, Int.negSucc 17010156247, Int.ofNat 26699152796, Int.negSucc 38378538174, Int.ofNat 45473504077,
    Int.negSucc 43249611878, Int.ofNat 31485414233, Int.negSucc 14390550179, Int.negSucc 1913147184, Int.ofNat 12577033707, Int.negSucc 15998986120, Int.ofNat 13740892975, Int.negSucc 8925908948,
    Int.ofNat 4358736373, Int.negSucc 1448031234, Int.ofNat 209174308, Int.ofNat 50943856, Int.negSucc 18314128, Int.ofNat 24420120, Int.negSucc 85623791, Int.ofNat 114605125,
    Int.negSucc 70958475, Int.negSucc 6640708, Int.ofNat 61589818, Int.negSucc 66518237, Int.ofNat 36214112, Int.negSucc 2395364, Int.negSucc 15657517, Int.ofNat 15454691,
    Int.negSucc 9680743, Int.ofNat 6888976, Int.negSucc 7659087, Int.ofNat 7624905, Int.negSucc 597471, Int.negSucc 9202965, Int.ofNat 15157613, Int.negSucc 12022769,
    Int.negSucc 76700, Int.ofNat 11139675, Int.negSucc 13253484, Int.ofNat 6683306, Int.ofNat 4541463, Int.negSucc 9371926, Int.ofNat 5022607, Int.ofNat 1823650,
    Int.negSucc 4498777, Int.ofNat 2787993, Int.ofNat 3500821, Int.negSucc 4102621, Int.negSucc 5403346, Int.negSucc 214496, Int.ofNat 4974193, Int.ofNat 3503218,
    Int.negSucc 1767512, Int.negSucc 2197875, Int.negSucc 83518, Int.negSucc 113731, Int.negSucc 141838, Int.ofNat 416140, Int.ofNat 216487, Int.negSucc 14238,
    Int.ofNat 57106, Int.negSucc 21382, Int.negSucc 59115, Int.ofNat 11916, Int.ofNat 2929, Int.negSucc 10382, Int.ofNat 5627, Int.negSucc 351,
    Int.negSucc 1623, Int.ofNat 1319, Int.negSucc 523, Int.ofNat 41, Int.ofNat 101, Int.negSucc 89, Int.ofNat 48, Int.negSucc 20
],
  [
    Int.ofNat 18757765876, Int.negSucc 38172271062, Int.ofNat 39646438800, Int.negSucc 40446595626, Int.ofNat 38282180346, Int.negSucc 30828407083, Int.ofNat 17017810597, Int.ofNat 1799311890,
    Int.negSucc 21737988479, Int.ofNat 37697894682, Int.negSucc 45574808263, Int.ofNat 44118085848, Int.negSucc 35355344064, Int.ofNat 23380796174, Int.negSucc 12321836004, Int.ofNat 4675100362,
    Int.negSucc 817211300, Int.negSucc 354904797, Int.ofNat 317650850, Int.negSucc 92215824, Int.ofNat 29628474, Int.negSucc 60987882, Int.ofNat 52545292, Int.ofNat 17239669,
    Int.negSucc 77316425, Int.ofNat 72467558, Int.negSucc 14379569, Int.negSucc 39841296, Int.ofNat 47435141, Int.negSucc 11875497, Int.negSucc 31177163, Int.ofNat 45699949,
    Int.negSucc 25019141, Int.negSucc 11563559, Int.ofNat 35625387, Int.negSucc 31830584, Int.ofNat 8073713, Int.ofNat 16133367, Int.negSucc 22859513, Int.ofNat 11499579,
    Int.ofNat 5210903, Int.negSucc 12803330, Int.ofNat 7334327, Int.ofNat 3479762, Int.negSucc 8408691, Int.ofNat 4849376, Int.ofNat 2356100, Int.negSucc 4588121,
    Int.ofNat 3561321, Int.ofNat 74618, Int.negSucc 1077830, Int.negSucc 2237854, Int.negSucc 5606445, Int.ofNat 2765124, Int.ofNat 7267021, Int.negSucc 627884,
    Int.negSucc 3266671, Int.negSucc 186208, Int.negSucc 241724, Int.negSucc 397159, Int.ofNat 570602, Int.ofNat 255142, Int.negSucc 88789, Int.ofNat 165946,
    Int.ofNat 23026, Int.negSucc 133980, Int.ofNat 20454, Int.ofNat 26127, Int.negSucc 34208, Int.ofNat 11088, Int.ofNat 6398, Int.negSucc 9451,
    Int.ofNat 5149, Int.negSucc 875, Int.negSucc 991, Int.ofNat 1144, Int.negSucc 730, Int.ofNat 350, Int.negSucc 137, Int.ofNat 45
],
  [
    Int.ofNat 25880675273, Int.negSucc 48419729624, Int.ofNat 41423371760, Int.negSucc 37696362493, Int.ofNat 43049848554, Int.negSucc 57739183134, Int.ofNat 75581021438, Int.negSucc 87211011060,
    Int.ofNat 85351325452, Int.negSucc 68782794241, Int.ofNat 42748030940, Int.negSucc 15876596183, Int.negSucc 4223784561, Int.ofNat 14115001586, Int.negSucc 14980780793, Int.ofNat 10767593262,
    Int.negSucc 5576515438, Int.ofNat 1878369134, Int.negSucc 187803066, Int.negSucc 173315341, Int.ofNat 78643274, Int.negSucc 13278907, Int.ofNat 39284579, Int.negSucc 51245385,
    Int.negSucc 1648673, Int.ofNat 70542150, Int.negSucc 84518756, Int.ofNat 29827051, Int.ofNat 46716469, Int.negSucc 83869528, Int.ofNat 58491610, Int.ofNat 5045516,
    Int.negSucc 59917044, Int.ofNat 70072412, Int.negSucc 35590972, Int.negSucc 16842670, Int.ofNat 51319317, Int.negSucc 48148004, Int.ofNat 16816159, Int.ofNat 19501029,
    Int.negSucc 34952215, Int.ofNat 24823021, Int.negSucc 2370699, Int.negSucc 15586961, Int.ofNat 17356321, Int.negSucc 7028674, Int.negSucc 3192065, Int.ofNat 9856421,
    Int.negSucc 5834285, Int.negSucc 1319533, Int.ofNat 4086600, Int.negSucc 9126461, Int.negSucc 1855476, Int.ofNat 9710826, Int.ofNat 1629777, Int.negSucc 3415741,
    Int.negSucc 710072, Int.negSucc 789482, Int.negSucc 378493, Int.ofNat 813752, Int.ofNat 83998, Int.negSucc 143891, Int.ofNat 360966, Int.ofNat 32919,
    Int.negSucc 210377, Int.ofNat 48040, Int.ofNat 34353, Int.negSucc 57487, Int.ofNat 20763, Int.ofNat 9833, Int.negSucc 15608, Int.ofNat 8241,
    Int.negSucc 1018, Int.negSucc 1867, Int.ofNat 1853, Int.negSucc 1044, Int.ofNat 424, Int.negSucc 129, Int.ofNat 27, Int.negSucc 2
],
  [
    Int.negSucc 27239178743, Int.ofNat 53648417320, Int.negSucc 51596681137, Int.ofNat 49081095767, Int.negSucc 46051597637, Int.ofNat 41098432953, Int.negSucc 32201268624, Int.ofNat 18400693885,
    Int.negSucc 1144749314, Int.negSucc 15812435196, Int.ofNat 28071266843, Int.negSucc 32778054171, Int.ofNat 29966164326, Int.negSucc 22272044538, Int.ofNat 13367948565, Int.negSucc 6177710226,
    Int.ofNat 1902272302, Int.negSucc 162453885, Int.negSucc 149384786, Int.ofNat 19953557, Int.ofNat 73296351, Int.negSucc 73544935, Int.ofNat 63224551, Int.negSucc 72829018,
    Int.ofNat 63406495, Int.negSucc 3453241, Int.negSucc 81829480, Int.ofNat 132744893, Int.negSucc 108950980, Int.ofNat 25208098, Int.ofNat 65211713, Int.negSucc 108454382,
    Int.ofNat 85632372, Int.negSucc 20314652, Int.negSucc 44385633, Int.ofNat 70016805, Int.negSucc 49504676, Int.ofNat 3858264, Int.ofNat 34700630, Int.negSucc 41200838,
    Int.ofNat 20232679, Int.ofNat 9987427, Int.negSucc 26907232, Int.ofNat 20119285, Int.negSucc 2322770, Int.negSucc 13281211, Int.ofNat 17335159, Int.negSucc 4951079,
    Int.negSucc 5846856, Int.ofNat 8884900, Int.negSucc 8218363, Int.negSucc 6692702, Int.ofNat 8817909, Int.ofNat 4483498, Int.negSucc 1900928, Int.negSucc 1664286,
    Int.negSucc 1761767, Int.negSucc 129580, Int.ofNat 1025725, Int.negSucc 146470, Int.negSucc 158106, Int.ofNat 509210, Int.ofNat 60624, Int.negSucc 240569,
    Int.ofNat 40782, Int.ofNat 41808, Int.negSucc 63219, Int.ofNat 12571, Int.ofNat 19691, Int.negSucc 17309, Int.ofNat 3301, Int.ofNat 4498,
    Int.negSucc 4545, Int.ofNat 1891, Int.ofNat 22, Int.negSucc 626, Int.ofNat 535, Int.negSucc 298, Int.ofNat 129, Int.negSucc 46
],
  [
    Int.negSucc 13187239445, Int.ofNat 26071867563, Int.negSucc 25760990358, Int.ofNat 26741729944, Int.negSucc 29900872264, Int.ofNat 34746470250, Int.negSucc 39308117587, Int.ofNat 41025930578,
    Int.negSucc 38118017823, Int.ofNat 30587608790, Int.negSucc 20276645735, Int.ofNat 9965577640, Int.negSucc 2079049397, Int.negSucc 2262615140, Int.ofNat 3414283610, Int.negSucc 2647645561,
    Int.ofNat 1335615368, Int.negSucc 346391810, Int.negSucc 87027371, Int.ofNat 143124608, Int.negSucc 76949357, Int.ofNat 25429625, Int.ofNat 5035497, Int.negSucc 48824626,
    Int.ofNat 103288520, Int.negSucc 131486668, Int.ofNat 98383389, Int.negSucc 13043346, Int.negSucc 79303153, Int.ofNat 128528583, Int.negSucc 109692869, Int.ofNat 40401106,
    Int.ofNat 40059608, Int.negSucc 88870801, Int.ofNat 84445629, Int.negSucc 38540019, Int.negSucc 20691791, Int.ofNat 56726271, Int.negSucc 53170177, Int.ofNat 21372800,
    Int.ofNat 17451595, Int.negSucc 34939085, Int.ofNat 25216057, Int.negSucc 3723118, Int.negSucc 16389488, Int.ofNat 18285669, Int.negSucc 3951650, Int.negSucc 6311828,
    Int.ofNat 9788894, Int.negSucc 5433800, Int.negSucc 8302708, Int.ofNat 5267781, Int.ofNat 5440792, Int.ofNat 1528931, Int.negSucc 1868328, Int.negSucc 3604974,
    Int.ofNat 28111, Int.ofNat 1517582, Int.negSucc 472802, Int.negSucc 237042, Int.ofNat 721875, Int.ofNat 64573, Int.negSucc 285187, Int.ofNat 81521,
    Int.ofNat 35957, Int.negSucc 95618, Int.ofNat 25824, Int.ofNat 29469, Int.negSucc 29343, Int.ofNat 6016, Int.ofNat 8393, Int.negSucc 8806,
    Int.ofNat 3743, Int.ofNat 106, Int.negSucc 1369, Int.ofNat 1181, Int.negSucc 667, Int.ofNat 294, Int.negSucc 107, Int.ofNat 33
]
]

private def st_LHA_ccc4_p5 : List (List Int) := [
  [
    Int.ofNat 7164133878, Int.negSucc 15464841012, Int.ofNat 17674890520, Int.negSucc 18170025466, Int.ofNat 14470667397, Int.negSucc 6160841187, Int.negSucc 4616469894, Int.ofNat 14205389758,
    Int.negSucc 19334487540, Int.ofNat 18718066003, Int.negSucc 13478794470, Int.ofNat 6317208986, Int.negSucc 39799085, Int.negSucc 3650656714, Int.ofNat 4570239277, Int.negSucc 3634818558,
    Int.ofNat 2082486467, Int.negSucc 806467790, Int.ofNat 124010127, Int.ofNat 90011245, Int.negSucc 102933466, Int.ofNat 99804052, Int.negSucc 124456763, Int.ofNat 133373795,
    Int.negSucc 92098819, Int.ofNat 6149436, Int.ofNat 79378677, Int.negSucc 124051219, Int.ofNat 112991108, Int.negSucc 58360562, Int.negSucc 7512698, Int.ofNat 58293577,
    Int.negSucc 73983783, Int.ofNat 53581098, Int.negSucc 12677111, Int.negSucc 28599953, Int.ofNat 45920463, Int.negSucc 34540873, Int.ofNat 5127329, Int.ofNat 23528310,
    Int.negSucc 30306085, Int.ofNat 16014159, Int.ofNat 5649272, Int.negSucc 20856873, Int.ofNat 16301196, Int.negSucc 1521118, Int.negSucc 8720591, Int.ofNat 10557916,
    Int.negSucc 4181669, Int.negSucc 4976655, Int.ofNat 1551870, Int.ofNat 2496893, Int.ofNat 6123439, Int.negSucc 305131, Int.negSucc 6209337, Int.negSucc 127189,
    Int.ofNat 2144124, Int.negSucc 883673, Int.negSucc 136687, Int.ofNat 912892, Int.negSucc 132780, Int.negSucc 205240, Int.ofNat 212898, Int.negSucc 82684,
    Int.negSucc 118789, Int.ofNat 88297, Int.ofNat 2923, Int.negSucc 39301, Int.ofNat 23178, Int.ofNat 471, Int.negSucc 9264, Int.ofNat 6660,
    Int.negSucc 1920, Int.negSucc 648, Int.ofNat 1141, Int.negSucc 801, Int.ofNat 402, Int.negSucc 162, Int.ofNat 55, Int.negSucc 16
],
  [
    Int.ofNat 11859109833, Int.negSucc 24544675185, Int.ofNat 26716391669, Int.negSucc 29239367826, Int.ofNat 30425452121, Int.negSucc 28294373597, Int.ofNat 21481890740, Int.negSucc 10215009310,
    Int.negSucc 3325352456, Int.ofNat 15688879300, Int.negSucc 23623054251, Int.ofNat 25527663179, Int.negSucc 22046381002, Int.ofNat 15522197455, Int.negSucc 8714661208, Int.ofNat 3584942786,
    Int.negSucc 755009450, Int.negSucc 242474019, Int.ofNat 297889484, Int.negSucc 128453624, Int.ofNat 42331873, Int.negSucc 38924083, Int.ofNat 25692436, Int.ofNat 31595455,
    Int.negSucc 98679494, Int.ofNat 125723062, Int.negSucc 99877436, Int.ofNat 42634989, Int.ofNat 14137494, Int.negSucc 51960543, Int.ofNat 68146019, Int.negSucc 64412091,
    Int.ofNat 43841988, Int.negSucc 9699410, Int.negSucc 26803730, Int.ofNat 49785715, Int.negSucc 48428516, Int.ofNat 23090528, Int.ofNat 9624132, Int.negSucc 31283616,
    Int.ofNat 31060167, Int.negSucc 13480616, Int.negSucc 6811626, Int.ofNat 16315938, Int.negSucc 13040359, Int.ofNat 2637040, Int.ofNat 5207401, Int.negSucc 8071428,
    Int.ofNat 2992958, Int.ofNat 744193, Int.negSucc 4242734, Int.ofNat 10138270, Int.ofNat 3314249, Int.negSucc 8759337, Int.negSucc 829181, Int.ofNat 2475234,
    Int.negSucc 1163522, Int.ofNat 379019, Int.ofNat 874822, Int.negSucc 603569, Int.ofNat 141480, Int.ofNat 405746, Int.negSucc 366550, Int.negSucc 91375,
    Int.ofNat 201017, Int.negSucc 75988, Int.negSucc 42113, Int.ofNat 59270, Int.negSucc 22317, Int.negSucc 7806, Int.ofNat 14248, Int.negSucc 8196,
    Int.ofNat 1707, Int.ofNat 1239, Int.negSucc 1590, Int.ofNat 1046, Int.negSucc 513, Int.ofNat 206, Int.negSucc 70, Int.ofNat 21
],
  [
    Int.ofNat 13411930450, Int.negSucc 22351167605, Int.ofNat 12613214878, Int.negSucc 6177400947, Int.ofNat 10714302540, Int.negSucc 27699286149, Int.ofNat 51000685519, Int.negSucc 70155865222,
    Int.ofNat 76143299862, Int.negSucc 66071519080, Int.ofNat 44168974016, Int.negSucc 18945644360, Int.negSucc 1373903667, Int.ofNat 12397613306, Int.negSucc 14451644782, Int.ofNat 10990344576,
    Int.negSucc 6032570793, Int.ofNat 2233057083, Int.negSucc 353197160, Int.negSucc 127373112, Int.ofNat 56555611, Int.ofNat 24054719, Int.ofNat 10056843, Int.negSucc 70686690,
    Int.ofNat 77797766, Int.negSucc 38646626, Int.negSucc 583590, Int.ofNat 12780154, Int.negSucc 11403023, Int.ofNat 16737954, Int.negSucc 32081015, Int.ofNat 40763473,
    Int.negSucc 25480229, Int.negSucc 8668355, Int.ofNat 41555078, Int.negSucc 48816693, Int.ofNat 25183451, Int.ofNat 12218428, Int.negSucc 39452729, Int.ofNat 37396311,
    Int.negSucc 12431944, Int.negSucc 17412770, Int.ofNat 31421630, Int.negSucc 21829456, Int.ofNat 924967, Int.ofNat 16600507, Int.negSucc 20828588, Int.ofNat 6739173,
    Int.ofNat 5177723, Int.negSucc 11450630, Int.ofNat 11690733, Int.ofNat 7650294, Int.negSucc 9764240, Int.negSucc 2027437, Int.ofNat 1819885, Int.negSucc 957898,
    Int.ofNat 1409105, Int.ofNat 368479, Int.negSucc 1225848, Int.ofNat 798878, Int.ofNat 555705, Int.negSucc 775958, Int.ofNat 20030, Int.ofNat 328284,
    Int.negSucc 202342, Int.negSucc 27695, Int.ofNat 106273, Int.negSucc 56783, Int.negSucc 4861, Int.ofNat 25286, Int.negSucc 16693, Int.ofNat 3959,
    Int.ofNat 2271, Int.negSucc 3003, Int.ofNat 1829, Int.negSucc 760, Int.ofNat 221, Int.negSucc 35, Int.negSucc 5, Int.ofNat 7
],
  [
    Int.negSucc 30490294554, Int.ofNat 58061284203, Int.negSucc 51807041826, Int.ofNat 47643324461, Int.negSucc 49270676239, Int.ofNat 55124534681, Int.negSucc 58740409690, Int.ofNat 52917038281,
    Int.negSucc 34713165185, Int.ofNat 7800352750, Int.ofNat 19372280056, Int.negSucc 38198585908, Int.ofNat 44249404779, Int.negSucc 38781956305, Int.ofNat 27023576027, Int.negSucc 14846715416,
    Int.ofNat 6036567865, Int.negSucc 1463790628, Int.negSucc 32435509, Int.ofNat 132775210, Int.ofNat 12403218, Int.negSucc 20436529, Int.negSucc 48993936, Int.ofNat 76039801,
    Int.negSucc 45946423, Int.ofNat 10192076, Int.ofNat 4801549, Int.negSucc 14039487, Int.ofNat 39635649, Int.negSucc 72514083, Int.ofNat 78656557, Int.negSucc 39526279,
    Int.negSucc 30830239, Int.ofNat 87788928, Int.negSucc 93336110, Int.ofNat 46407175, Int.ofNat 24194661, Int.negSucc 70483395, Int.ofNat 67602592, Int.negSucc 26753966,
    Int.negSucc 24642488, Int.ofNat 47257643, Int.negSucc 33992641, Int.ofNat 4022077, Int.ofNat 24179106, Int.negSucc 26572067, Int.ofNat 6059092, Int.ofNat 8771204,
    Int.negSucc 16629958, Int.ofNat 10440783, Int.ofNat 11716485, Int.negSucc 9472105, Int.negSucc 2977281, Int.ofNat 515944, Int.negSucc 965950, Int.ofNat 2894170,
    Int.negSucc 117323, Int.negSucc 2145724, Int.ofNat 1558244, Int.ofNat 831695, Int.negSucc 1300223, Int.ofNat 123357, Int.ofNat 532835, Int.negSucc 368006,
    Int.negSucc 44041, Int.ofNat 195367, Int.negSucc 95648, Int.negSucc 25126, Int.ofNat 54997, Int.negSucc 26270, Int.negSucc 2784, Int.ofNat 11611,
    Int.negSucc 7823, Int.ofNat 2317, Int.ofNat 558, Int.negSucc 1146, Int.ofNat 823, Int.negSucc 420, Int.ofNat 172, Int.negSucc 59
],
  [
    Int.negSucc 4253123375, Int.ofNat 5769056910, Int.ofNat 256254147, Int.negSucc 4206852471, Int.ofNat 543756189, Int.ofNat 13224171716, Int.negSucc 34776467618, Int.ofNat 57674877408,
    Int.negSucc 74188020977, Int.ofNat 78793585332, Int.negSucc 70538509856, Int.ofNat 53098213948, Int.negSucc 32704617403, Int.ofNat 15196395398, Int.negSucc 3823610613, Int.negSucc 1301538477,
    Int.ofNat 2172429182, Int.negSucc 1274965885, Int.ofNat 329938796, Int.ofNat 47959587, Int.negSucc 4528539, Int.negSucc 123361097, Int.ofNat 157590752, Int.negSucc 105318666,
    Int.ofNat 43461251, Int.ofNat 2803849, Int.negSucc 43746449, Int.ofNat 90981222, Int.negSucc 121495725, Int.ofNat 99008334, Int.negSucc 24412363, Int.negSucc 69145770,
    Int.ofNat 121174848, Int.negSucc 100597834, Int.ofNat 25245243, Int.ofNat 59450120, Int.negSucc 94747774, Int.ofNat 67505131, Int.negSucc 3160674, Int.negSucc 55800054,
    Int.ofNat 65260682, Int.negSucc 31017079, Int.negSucc 15975214, Int.ofNat 46058950, Int.negSucc 34484299, Int.ofNat 1485549, Int.ofNat 20652699, Int.negSucc 24863019,
    Int.ofNat 8422927, Int.ofNat 13514453, Int.negSucc 9546183, Int.negSucc 1326886, Int.negSucc 1451446, Int.negSucc 2530008, Int.ofNat 5473033, Int.negSucc 344490,
    Int.negSucc 3735250, Int.ofNat 2660926, Int.ofNat 1179626, Int.negSucc 2127274, Int.ofNat 437331, Int.ofNat 813220, Int.negSucc 725088, Int.negSucc 613,
    Int.ofNat 361320, Int.negSucc 209074, Int.negSucc 41633, Int.ofNat 118897, Int.negSucc 59998, Int.negSucc 7951, Int.ofNat 30052, Int.negSucc 20390,
    Int.ofNat 5699, Int.ofNat 2153, Int.negSucc 3693, Int.ofNat 2637, Int.negSucc 1358, Int.ofNat 564, Int.negSucc 198, Int.ofNat 60
],
  [
    Int.ofNat 38276326342, Int.negSucc 71288603478, Int.ofNat 59635341533, Int.negSucc 51051664713, Int.ofNat 53488210687, Int.negSucc 67474593799, Int.ofNat 85147185958, Int.negSucc 94843169250,
    Int.ofNat 88085276051, Int.negSucc 64467037885, Int.ofNat 31558250637, Int.negSucc 415669235, Int.negSucc 20192009103, Int.ofNat 27362612592, Int.negSucc 23955815084, Int.ofNat 15676432352,
    Int.negSucc 7672692561, Int.ofNat 2554816993, Int.negSucc 403401247, Int.ofNat 1504720, Int.negSucc 122357490, Int.ofNat 158425197, Int.negSucc 42732741, Int.negSucc 88702382,
    Int.ofNat 158831346, Int.negSucc 175030274, Int.ofNat 163180622, Int.negSucc 119528710, Int.ofNat 28817525, Int.ofNat 87877993, Int.negSucc 177726267, Int.ofNat 185329850,
    Int.negSucc 101847963, Int.negSucc 24621195, Int.ofNat 123937042, Int.negSucc 142307107, Int.ofNat 81687960, Int.ofNat 11044261, Int.negSucc 77334213, Int.ofNat 81955505,
    Int.negSucc 36246599, Int.negSucc 18730435, Int.ofNat 46481218, Int.negSucc 33689997, Int.ofNat 1371997, Int.ofNat 21157999, Int.negSucc 20893401, Int.ofNat 5890687,
    Int.ofNat 11098230, Int.negSucc 10569709, Int.ofNat 2695081, Int.negSucc 3316487, Int.negSucc 5774586, Int.ofNat 8371459, Int.ofNat 102085, Int.negSucc 5410103,
    Int.ofNat 3569258, Int.ofNat 1326728, Int.negSucc 2785990, Int.ofNat 960400, Int.ofNat 884209, Int.negSucc 1141636, Int.ofNat 191760, Int.ofNat 484590,
    Int.negSucc 368348, Int.negSucc 14405, Int.ofNat 172841, Int.negSucc 101207, Int.negSucc 4973, Int.ofNat 43615, Int.negSucc 30223, Int.ofNat 7798,
    Int.ofNat 3783, Int.negSucc 5498, Int.ofNat 3538, Int.negSucc 1590, Int.ofNat 539, Int.negSucc 135, Int.ofNat 20, Int.ofNat 1
],
  [
    Int.negSucc 22495079353, Int.ofNat 42658041459, Int.negSucc 37359896232, Int.ofNat 32710659130, Int.negSucc 31025735892, Int.ofNat 31014876511, Int.negSucc 28352349491, Int.ofNat 18815503680,
    Int.negSucc 1682800839, Int.negSucc 19120824870, Int.ofNat 36963751697, Int.negSucc 46147747334, Int.ofNat 44825868781, Int.negSucc 35466412904, Int.ofNat 22961663110, Int.negSucc 11879076329,
    Int.ofNat 4605707876, Int.negSucc 1130525338, Int.ofNat 81497661, Int.ofNat 13645176, Int.negSucc 6353666, Int.ofNat 104863425, Int.negSucc 217257343, Int.ofNat 248415620,
    Int.negSucc 198586685, Int.ofNat 107515567, Int.negSucc 2361906, Int.negSucc 102932977, Int.ofNat 185357301, Int.negSucc 203361299, Int.ofNat 136807489, Int.negSucc 7151186,
    Int.negSucc 120304105, Int.ofNat 176006081, Int.negSucc 135784373, Int.ofNat 27828928, Int.ofNat 77917759, Int.negSucc 121356321, Int.ofNat 88831481, Int.negSucc 9692748,
    Int.negSucc 56235589, Int.ofNat 72913256, Int.negSucc 41109167, Int.negSucc 9045544, Int.ofNat 37368711, Int.negSucc 32610430, Int.ofNat 10315625, Int.ofNat 14616893,
    Int.negSucc 16793645, Int.ofNat 7185086, Int.negSucc 2511375, Int.negSucc 11382302, Int.ofNat 10478430, Int.ofNat 2531337, Int.negSucc 7285664, Int.ofNat 3513189,
    Int.ofNat 1760564, Int.negSucc 3130029, Int.ofNat 1362613, Int.ofNat 883132, Int.negSucc 1546142, Int.ofNat 399317, Int.ofNat 632142, Int.negSucc 541926,
    Int.negSucc 12364, Int.ofNat 251175, Int.negSucc 135263, Int.negSucc 25141, Int.ofNat 69892, Int.negSucc 36245, Int.negSucc 564, Int.ofNat 12996,
    Int.negSucc 9567, Int.ofNat 3420, Int.ofNat 14, Int.negSucc 903, Int.ofNat 718, Int.negSucc 376, Int.ofNat 155, Int.negSucc 53
],
  [
    Int.negSucc 15215993413, Int.ofNat 28657577730, Int.negSucc 24765079082, Int.ofNat 22210888112, Int.negSucc 24424408086, Int.ofNat 32664940051, Int.negSucc 44984718732, Int.ofNat 56910559789,
    Int.negSucc 63507927484, Int.ofNat 61724840971, Int.negSucc 51757753119, Int.ofNat 36772098849, Int.negSucc 21240929558, Int.ofNat 8912670668, Int.negSucc 1480070204, Int.negSucc 1509250860,
    Int.ofNat 1754709344, Int.negSucc 1030442723, Int.ofNat 424350699, Int.negSucc 224596827, Int.ofNat 255707981, Int.negSucc 279059149, Int.ofNat 198431017, Int.negSucc 49839392,
    Int.negSucc 97920249, Int.ofNat 204625678, Int.negSucc 257333228, Int.ofNat 246432696, Int.negSucc 163453252, Int.ofNat 23384425, Int.ofNat 126017788, Int.negSucc 217544150,
    Int.ofNat 208091608, Int.negSucc 105115176, Int.negSucc 33840860, Int.ofNat 132578518, Int.negSucc 147395959, Int.ofNat 81674659, Int.ofNat 13313999, Int.negSucc 76398614,
    Int.ofNat 81889841, Int.negSucc 35591558, Int.negSucc 18939213, Int.ofNat 43219410, Int.negSucc 35644616, Int.ofNat 5652140, Int.ofNat 21331702, Int.negSucc 20073277,
    Int.ofNat 9997273, Int.ofNat 1442142, Int.negSucc 18632563, Int.ofNat 11654046, Int.ofNat 6685901, Int.negSucc 9355668, Int.ofNat 2703149, Int.ofNat 2296974,
    Int.negSucc 3224939, Int.ofNat 1914820, Int.ofNat 686096, Int.negSucc 2106489, Int.ofNat 814015, Int.ofNat 821520, Int.negSucc 866555, Int.ofNat 30304,
    Int.ofNat 395144, Int.negSucc 225139, Int.negSucc 47119, Int.ofNat 124450, Int.negSucc 60215, Int.negSucc 8596, Int.ofNat 29367, Int.negSucc 19365,
    Int.ofNat 5362, Int.ofNat 1827, Int.negSucc 3167, Int.ofNat 2225, Int.negSucc 1125, Int.ofNat 459, Int.negSucc 158, Int.ofNat 47
]
]

private def st_LHA_ccc4_p6 : List (List Int) := [
  [
    Int.ofNat 27509767033, Int.negSucc 51986602767, Int.ofNat 45110259763, Int.negSucc 39473057926, Int.ofNat 39335169634, Int.negSucc 44986534483, Int.ofNat 52265030866, Int.negSucc 55078795831,
    Int.ofNat 49154538529, Int.negSucc 34593717476, Int.ofNat 15703953480, Int.ofNat 1516156855, Int.negSucc 12493788933, Int.ofNat 15940570019, Int.negSucc 13657891614, Int.ofNat 8883026032,
    Int.negSucc 4410369413, Int.ofNat 1589640505, Int.negSucc 380795278, Int.ofNat 89209148, Int.negSucc 53015443, Int.negSucc 27967918, Int.ofNat 161350038, Int.negSucc 261561007,
    Int.ofNat 275714821, Int.negSucc 217197783, Int.ofNat 107875670, Int.ofNat 21674331, Int.negSucc 144385844, Int.ofNat 221226601, Int.negSucc 212066294, Int.ofNat 119298797,
    Int.ofNat 23347893, Int.negSucc 142781872, Int.ofNat 180278144, Int.negSucc 127738343, Int.ofNat 14779406, Int.ofNat 84755604, Int.negSucc 120753716, Int.ofNat 87265878,
    Int.negSucc 8173682, Int.negSucc 55227665, Int.ofNat 70047641, Int.negSucc 44088095, Int.negSucc 5504691, Int.ofNat 37575157, Int.negSucc 32356661, Int.ofNat 11829661,
    Int.ofNat 10142065, Int.negSucc 24560475, Int.ofNat 10845412, Int.ofNat 11628682, Int.negSucc 10794318, Int.ofNat 993440, Int.ofNat 2666471, Int.negSucc 2676947,
    Int.ofNat 2527820, Int.ofNat 9368, Int.negSucc 2600061, Int.ofNat 1522795, Int.ofNat 863479, Int.negSucc 1292118, Int.ofNat 192186, Int.ofNat 529086,
    Int.negSucc 361466, Int.negSucc 39342, Int.ofNat 178357, Int.negSucc 93626, Int.negSucc 9951, Int.ofNat 43112, Int.negSucc 28427, Int.ofNat 7268,
    Int.ofNat 3279, Int.negSucc 4872, Int.ofNat 3198, Int.negSucc 1498, Int.ofNat 552, Int.negSucc 164, Int.ofNat 39, Int.negSucc 7
],
  [
    Int.negSucc 11052149387, Int.ofNat 20489813228, Int.negSucc 16742759000, Int.ofNat 13278084190, Int.negSucc 11867915838, Int.ofNat 12166876023, Int.negSucc 11855577939, Int.ofNat 8350348880,
    Int.negSucc 771074087, Int.negSucc 9212251426, Int.ofNat 18268758633, Int.negSucc 23292078153, Int.ofNat 23056642490, Int.negSucc 18585421813, Int.ofNat 12282811870, Int.negSucc 6505609736,
    Int.ofNat 2571438737, Int.negSucc 570227094, Int.negSucc 136246182, Int.ofNat 277660530, Int.negSucc 297199009, Int.ofNat 311532572, Int.negSucc 293507859, Int.ofNat 202561662,
    Int.negSucc 61878217, Int.negSucc 87417335, Int.ofNat 202785014, Int.negSucc 255987337, Int.ofNat 237773834, Int.negSucc 143875793, Int.ofNat 7927733, Int.ofNat 122878559,
    Int.negSucc 193142562, Int.ofNat 169881772, Int.negSucc 76025202, Int.negSucc 41196376, Int.ofNat 116954153, Int.negSucc 116170703, Int.ofNat 56428257, Int.ofNat 23327777,
    Int.negSucc 71715670, Int.ofNat 63282529, Int.negSucc 21532972, Int.negSucc 24436389, Int.ofNat 45338598, Int.negSucc 27281201, Int.negSucc 3561005, Int.ofNat 19758382,
    Int.negSucc 24451798, Int.ofNat 7637920, Int.ofNat 16630897, Int.negSucc 11562424, Int.negSucc 1370771, Int.ofNat 3173069, Int.negSucc 1783270, Int.ofNat 3011210,
    Int.negSucc 859854, Int.negSucc 3045902, Int.ofNat 2376505, Int.ofNat 856576, Int.negSucc 1798939, Int.ofNat 401939, Int.ofNat 690567, Int.negSucc 525760,
    Int.negSucc 38485, Int.ofNat 246854, Int.negSucc 126126, Int.negSucc 21406, Int.ofNat 62388, Int.negSucc 35266, Int.ofNat 4089, Int.ofNat 8176,
    Int.negSucc 7422, Int.ofNat 3522, Int.negSucc 920, Int.negSucc 53, Int.ofNat 208, Int.negSucc 135, Int.ofNat 61, Int.negSucc 21
],
  [
    Int.negSucc 7347872175, Int.ofNat 14527292335, Int.negSucc 14170613483, Int.ofNat 14056286890, Int.negSucc 14721681568, Int.ofNat 16554894169, Int.negSucc 19446904741, Int.ofNat 22648661751,
    Int.negSucc 24934055700, Int.ofNat 25132193664, Int.negSucc 22705298331, Int.ofNat 18063026270, Int.negSucc 12383385146, Int.ofNat 7052096928, Int.negSucc 3074486148, Int.ofNat 747217017,
    Int.ofNat 228709870, Int.negSucc 432712322, Int.ofNat 349056295, Int.negSucc 239877316, Int.ofNat 149774463, Int.negSucc 53902114, Int.negSucc 61731786, Int.ofNat 175444641,
    Int.negSucc 243932927, Int.ofNat 252770315, Int.negSucc 192561829, Int.ofNat 87278072, Int.ofNat 38395465, Int.negSucc 148658012, Int.ofNat 199699527, Int.negSucc 179125052,
    Int.ofNat 85342627, Int.ofNat 34318066, Int.negSucc 124052562, Int.ofNat 149611062, Int.negSucc 94693745, Int.ofNat 4730283, Int.ofNat 70845303, Int.negSucc 99033570,
    Int.ofNat 61036900, Int.negSucc 505939, Int.negSucc 44532498, Int.ofNat 57917841, Int.negSucc 26126552, Int.negSucc 13467427, Int.ofNat 26579256, Int.negSucc 25593545,
    Int.ofNat 4123607, Int.ofNat 20218430, Int.negSucc 11835567, Int.negSucc 3366844, Int.ofNat 3712952, Int.negSucc 1103272, Int.ofNat 3590583, Int.negSucc 1751700,
    Int.negSucc 3643669, Int.ofNat 3443334, Int.ofNat 869031, Int.negSucc 2505173, Int.ofNat 702478, Int.ofNat 937208, Int.negSucc 787773, Int.negSucc 34497,
    Int.ofNat 365015, Int.negSucc 188096, Int.negSucc 39160, Int.ofNat 99185, Int.negSucc 51027, Int.negSucc 205, Int.ofNat 17539, Int.negSucc 13065,
    Int.ofNat 4761, Int.negSucc 59, Int.negSucc 1199, Int.ofNat 978, Int.negSucc 520, Int.ofNat 218, Int.negSucc 76, Int.ofNat 23
],
  [
    Int.ofNat 11555200458, Int.negSucc 22206167365, Int.ofNat 20105621571, Int.negSucc 18235119633, Int.ofNat 17830091430, Int.negSucc 19069894052, Int.ofNat 20870175397, Int.negSucc 21528461799,
    Int.ofNat 19719446830, Int.negSucc 15290790319, Int.ofNat 9301770439, Int.negSucc 3448628824, Int.negSucc 832623541, Int.ofNat 2929262387, Int.negSucc 3153738574, Int.ofNat 2321674879,
    Int.negSucc 1266158073, Int.ofNat 472048564, Int.negSucc 45818710, Int.negSucc 129695823, Int.ofNat 208161033, Int.negSucc 255516595, Int.ofNat 281108687, Int.negSucc 251579504,
    Int.ofNat 170220105, Int.negSucc 50772189, Int.negSucc 72859386, Int.ofNat 165156133, Int.negSucc 210021229, Int.ofNat 184855172, Int.negSucc 106862998, Int.negSucc 2693226,
    Int.ofNat 100728327, Int.negSucc 141942765, Int.ofNat 121864867, Int.negSucc 46108075, Int.negSucc 36841186, Int.ofNat 82930814, Int.negSucc 81247669, Int.ofNat 31308239,
    Int.ofNat 23633820, Int.negSucc 49003469, Int.ofNat 43156613, Int.negSucc 7699755, Int.negSucc 24778123, Int.ofNat 27704717, Int.negSucc 14947192, Int.negSucc 4391702,
    Int.ofNat 19883450, Int.negSucc 11589264, Int.negSucc 4415454, Int.ofNat 4223974, Int.negSucc 963465, Int.ofNat 4253578, Int.negSucc 2489771, Int.negSucc 4358764,
    Int.ofNat 4633917, Int.ofNat 860405, Int.negSucc 3349870, Int.ofNat 1118616, Int.ofNat 1218208, Int.negSucc 1144528, Int.ofNat 2851, Int.ofNat 514872,
    Int.negSucc 285554, Int.negSucc 49634, Int.ofNat 146652, Int.negSucc 76932, Int.negSucc 1364, Int.ofNat 28084, Int.negSucc 20521, Int.ofNat 6997,
    Int.ofNat 513, Int.negSucc 2342, Int.ofNat 1788, Int.negSucc 925, Int.ofNat 378, Int.negSucc 129, Int.ofNat 38, Int.negSucc 9
],
  [
    Int.negSucc 5674689726, Int.ofNat 10639961545, Int.negSucc 8981850674, Int.ofNat 7413868115, Int.negSucc 6790392498, Int.ofNat 7120620998, Int.negSucc 7563487919, Int.ofNat 6996332386,
    Int.negSucc 4815450044, Int.ofNat 1349424245, Int.ofNat 2314163806, Int.negSucc 4969606075, Int.ofNat 5929621508, Int.negSucc 5283856268, Int.ofNat 3709522173, Int.negSucc 2004587339,
    Int.ofNat 723708112, Int.negSucc 15297356, Int.negSucc 239182450, Int.ofNat 260721913, Int.negSucc 197710796, Int.ofNat 117081152, Int.negSucc 26993960, Int.negSucc 71188094,
    Int.ofNat 154057424, Int.negSucc 205618396, Int.ofNat 201078451, Int.negSucc 147942755, Int.ofNat 56856671, Int.ofNat 46130573, Int.negSucc 124632999, Int.ofNat 160091575,
    Int.negSucc 131473424, Int.ofNat 57270454, Int.ofNat 30555907, Int.negSucc 97307656, Int.ofNat 106336075, Int.negSucc 67180724, Int.ofNat 2903802, Int.ofNat 53569707,
    Int.negSucc 64913954, Int.ofNat 41334131, Int.negSucc 1603463, Int.negSucc 33296899, Int.ofNat 33580058, Int.negSucc 13054166, Int.negSucc 4449483, Int.ofNat 19344839,
    Int.negSucc 13720110, Int.negSucc 4542023, Int.ofNat 5144463, Int.negSucc 1795441, Int.ofNat 4817865, Int.negSucc 2604740, Int.negSucc 5275491, Int.ofNat 5702129,
    Int.ofNat 974919, Int.negSucc 4273578, Int.ofNat 1562412, Int.ofNat 1545100, Int.negSucc 1563385, Int.ofNat 51702, Int.ofNat 693294, Int.negSucc 404787,
    Int.negSucc 61314, Int.ofNat 203598, Int.negSucc 106993, Int.negSucc 3969, Int.ofNat 40702, Int.negSucc 28295, Int.ofNat 8438, Int.ofNat 1808,
    Int.negSucc 3705, Int.ofNat 2475, Int.negSucc 1120, Int.ofNat 379, Int.negSucc 93, Int.ofNat 13, Int.ofNat 1, Int.negSucc 2
],
  [
    Int.negSucc 415898833, Int.ofNat 1088211282, Int.negSucc 1682009463, Int.ofNat 2244026026, Int.negSucc 2490355740, Int.ofNat 2464641937, Int.negSucc 2478491051, Int.ofNat 2873233980,
    Int.negSucc 3706735525, Int.ofNat 4694520828, Int.negSucc 5345334938, Int.ofNat 5293488946, Int.negSucc 4478887274, Int.ofNat 3188429056, Int.negSucc 1838959717, Int.ofNat 785607265,
    Int.negSucc 163484313, Int.negSucc 79037167, Int.ofNat 90583743, Int.negSucc 12406820, Int.negSucc 80409263, Int.ofNat 149746415, Int.negSucc 196786483, Int.ofNat 206026167,
    Int.negSucc 180071055, Int.ofNat 116110140, Int.negSucc 27888678, Int.negSucc 58300437, Int.ofNat 126864327, Int.negSucc 149147893, Int.ofNat 127982054, Int.negSucc 66456172,
    Int.negSucc 12752798, Int.ofNat 73207918, Int.negSucc 101185932, Int.ofNat 78957523, Int.negSucc 26437347, Int.negSucc 25839042, Int.ofNat 59859660, Int.negSucc 51848138,
    Int.ofNat 19464896, Int.ofNat 13105484, Int.negSucc 34634591, Int.ofNat 26138703, Int.negSucc 3507432, Int.negSucc 10449746, Int.ofNat 17738741, Int.negSucc 10544588,
    Int.negSucc 4638317, Int.ofNat 6908272, Int.negSucc 3742445, Int.ofNat 5048621, Int.negSucc 1691815, Int.negSucc 6499791, Int.ofNat 6445487, Int.ofNat 1380332,
    Int.negSucc 5279794, Int.ofNat 1976903, Int.ofNat 1957910, Int.negSucc 2061945, Int.ofNat 108572, Int.ofNat 919616, Int.negSucc 561576, Int.negSucc 74675,
    Int.ofNat 280003, Int.negSucc 148042, Int.negSucc 8358, Int.ofNat 58979, Int.negSucc 38912, Int.ofNat 9488, Int.ofNat 4527, Int.negSucc 6012,
    Int.ofNat 3397, Int.negSucc 1176, Int.ofNat 174, Int.ofNat 87, Int.negSucc 87, Int.ofNat 45, Int.negSucc 17, Int.ofNat 5
],
  [
    Int.ofNat 2434036775, Int.negSucc 4855246753, Int.ofNat 4817191430, Int.negSucc 4745664642, Int.ofNat 4662568633, Int.negSucc 4598082852, Int.ofNat 4576125669, Int.negSucc 4557992867,
    Int.ofNat 4450290038, Int.negSucc 4137332793, Int.ofNat 3561710953, Int.negSucc 2769415221, Int.ofNat 1899851003, Int.negSucc 1126190178, Int.ofNat 566952592, Int.negSucc 258628183,
    Int.ofNat 143921347, Int.negSucc 142202347, Int.ofNat 168474685, Int.negSucc 184386858, Int.ofNat 170301393, Int.negSucc 130980276, Int.ofNat 72578544, Int.negSucc 1135151,
    Int.negSucc 66890514, Int.ofNat 123827025, Int.negSucc 148626204, Int.ofNat 139254096, Int.negSucc 93882557, Int.ofNat 24222035, Int.ofNat 45304119, Int.negSucc 99065840,
    Int.ofNat 112482328, Int.negSucc 86460339, Int.ofNat 31839030, Int.ofNat 31295001, Int.negSucc 69501905, Int.ofNat 74127253, Int.negSucc 44675146, Int.negSucc 2850333,
    Int.ofNat 35830313, Int.negSucc 45747895, Int.ofNat 30260045, Int.ofNat 780481, Int.negSucc 19567042, Int.ofNat 21838967, Int.negSucc 14317021, Int.negSucc 3596807,
    Int.ofNat 11677791, Int.negSucc 6168803, Int.ofNat 4436770, Int.ofNat 416635, Int.negSucc 7866458, Int.ofNat 6568249, Int.ofNat 2187603, Int.negSucc 6266548,
    Int.ofNat 2260866, Int.ofNat 2459906, Int.negSucc 2614464, Int.ofNat 171312, Int.ofNat 1190395, Int.negSucc 764696, Int.negSucc 80207, Int.ofNat 377592,
    Int.negSucc 208558, Int.negSucc 9008, Int.ofNat 83263, Int.negSucc 55451, Int.ofNat 12559, Int.ofNat 7904, Int.negSucc 9521, Int.ofNat 5040,
    Int.negSucc 1434, Int.negSucc 78, Int.ofNat 363, Int.negSucc 256, Int.ofNat 123, Int.negSucc 48, Int.ofNat 15, Int.negSucc 4
],
  [
    Int.negSucc 1995779917, Int.ofNat 3892964032, Int.negSucc 3654352496, Int.ofNat 3393080704, Int.negSucc 3227811652, Int.ofNat 3182389106, Int.negSucc 3186825719, Int.ofNat 3097783710,
    Int.negSucc 2807280546, Int.ofNat 2285076318, Int.negSucc 1623393497, Int.ofNat 962656813, Int.negSucc 448240276, Int.ofNat 141079671, Int.negSucc 30954255, Int.ofNat 39406048,
    Int.negSucc 86911414, Int.ofNat 115093053, Int.negSucc 103500023, Int.ofNat 62370854, Int.negSucc 3178703, Int.negSucc 52001691, Int.ofNat 100599838, Int.negSucc 127616366,
    Int.ofNat 133219075, Int.negSucc 111963084, Int.ofNat 66494774, Int.negSucc 10945509, Int.negSucc 47292473, Int.ofNat 84494999, Int.negSucc 96784277, Int.ofNat 77598952,
    Int.negSucc 33481372, Int.negSucc 13624377, Int.ofNat 53556498, Int.negSucc 64227031, Int.ofNat 47194846, Int.negSucc 15095912, Int.negSucc 22045462, Int.ofNat 38049264,
    Int.negSucc 33076607, Int.ofNat 14641444, Int.ofNat 11140821, Int.negSucc 21364959, Int.ofNat 16843140, Int.negSucc 7574693, Int.negSucc 7454947, Int.ofNat 12642084,
    Int.negSucc 6596305, Int.ofNat 2414905, Int.ofNat 3537580, Int.negSucc 8947793, Int.ofNat 5737060, Int.ofNat 3448949, Int.negSucc 7046220, Int.ofNat 2238797,
    Int.ofNat 3060469, Int.negSucc 3139804, Int.ofNat 191935, Int.ofNat 1498425, Int.negSucc 993888, Int.negSucc 85190, Int.ofNat 494201, Int.negSucc 286043,
    Int.negSucc 6425, Int.ofNat 113465, Int.negSucc 78058, Int.ofNat 17865, Int.ofNat 11886, Int.negSucc 14312, Int.ofNat 7501, Int.negSucc 1951,
    Int.negSucc 356, Int.ofNat 730, Int.negSucc 492, Int.ofNat 236, Int.negSucc 92, Int.ofNat 30, Int.negSucc 8, Int.ofNat 2
]
]

private def st_LHA_ccc4_p7 : List (List Int) := [
  [
    Int.ofNat 1048016810, Int.negSucc 1983670241, Int.ofNat 1714553102, Int.negSucc 1454975912, Int.ofNat 1341803134, Int.negSucc 1396288885, Int.ofNat 1500079355, Int.negSucc 1483742025,
    Int.ofNat 1232408531, Int.negSucc 763904331, Int.ofNat 212651133, Int.ofNat 250629839, Int.negSucc 508005913, Int.ofNat 547762016, Int.negSucc 438490448, Int.ofNat 286729887,
    Int.negSucc 165322659, Int.ofNat 107651504, Int.negSucc 96037473, Int.ofNat 105853026, Int.negSucc 109656374, Int.ofNat 97954310, Int.negSucc 70440764, Int.ofNat 29761866,
    Int.ofNat 13427775, Int.negSucc 55945973, Int.ofNat 84037581, Int.negSucc 94106518, Int.ofNat 80565246, Int.negSucc 45513348, Int.ofNat 1387850, Int.ofNat 43002962,
    Int.negSucc 68884460, Int.ofNat 70829487, Int.negSucc 48371121, Int.ofNat 8507636, Int.ofNat 28010255, Int.negSucc 50092843, Int.ofNat 47978318, Int.negSucc 23373103,
    Int.negSucc 5604131, Int.ofNat 28035584, Int.negSucc 32778925, Int.ofNat 18006447, Int.ofNat 739122, Int.negSucc 14398230, Int.ofNat 18935385, Int.negSucc 8811958,
    Int.negSucc 2584152, Int.ofNat 6969234, Int.negSucc 9163388, Int.ofNat 3798126, Int.ofNat 5034620, Int.negSucc 7392802, Int.ofNat 1764882, Int.ofNat 3743090,
    Int.negSucc 3539392, Int.ofNat 110695, Int.ofNat 1835792, Int.negSucc 1218370, Int.negSucc 105628, Int.ofNat 628257, Int.negSucc 373455, Int.negSucc 5034,
    Int.ofNat 150175, Int.negSucc 105317, Int.ofNat 23894, Int.ofNat 17174, Int.negSucc 20314, Int.ofNat 10391, Int.negSucc 2392, Int.negSucc 817,
    Int.ofNat 1207, Int.negSucc 758, Int.ofNat 343, Int.negSucc 123, Int.ofNat 36, Int.negSucc 8, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 131394560, Int.ofNat 209225767, Int.negSucc 80785250, Int.negSucc 35498660, Int.ofNat 79674239, Int.negSucc 48932675, Int.ofNat 16057715, Int.negSucc 58081849,
    Int.ofNat 216627757, Int.negSucc 447482003, Int.ofNat 666611920, Int.negSucc 781528510, Int.ofNat 761846195, Int.negSucc 629465836, Int.ofNat 453263312, Int.negSucc 293017890,
    Int.ofNat 183429336, Int.negSucc 123409149, Int.ofNat 90814798, Int.negSucc 67371684, Int.ofNat 36578869, Int.negSucc 3198627, Int.negSucc 33427960, Int.ofNat 61395957,
    Int.negSucc 78785996, Int.ofNat 80816112, Int.negSucc 65106731, Int.ofNat 38519113, Int.negSucc 1475335, Int.negSucc 30515594, Int.ofNat 53265448, Int.negSucc 58360251,
    Int.ofNat 43267284, Int.negSucc 18554215, Int.negSucc 12591182, Int.ofNat 33093267, Int.negSucc 37825953, Int.ofNat 28629242, Int.negSucc 5450993, Int.negSucc 13360159,
    Int.ofNat 23201664, Int.negSucc 21708357, Int.ofNat 6421977, Int.ofNat 6513760, Int.negSucc 13058003, Int.ofNat 13863959, Int.negSucc 3083303, Int.negSucc 5650064,
    Int.ofNat 7814900, Int.negSucc 7995547, Int.ofNat 927884, Int.ofNat 6581260, Int.negSucc 7081359, Int.ofNat 798384, Int.ofNat 4423775, Int.negSucc 3708737,
    Int.negSucc 111742, Int.ofNat 2177517, Int.negSucc 1403814, Int.negSucc 152364, Int.ofNat 774016, Int.negSucc 464477, Int.negSucc 6715, Int.ofNat 193189,
    Int.negSucc 136900, Int.ofNat 30356, Int.ofNat 24111, Int.negSucc 27739, Int.ofNat 13675, Int.negSucc 2585, Int.negSucc 1608, Int.ofNat 1849,
    Int.negSucc 1042, Int.ofNat 405, Int.negSucc 109, Int.ofNat 13, Int.ofNat 5, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0
],
  [
    Int.negSucc 324861706, Int.ofNat 652447278, Int.negSucc 656606275, Int.ofNat 658111978, Int.negSucc 654474492, Int.ofNat 651463678, Int.negSucc 654902936, Int.ofNat 664706384,
    Int.negSucc 668711398, Int.ofNat 647218467, Int.negSucc 585895100, Int.ofNat 482979973, Int.negSucc 356407794, Int.ofNat 228777192, Int.negSucc 124352263, Int.ofNat 49789533,
    Int.negSucc 5493389, Int.negSucc 21237130, Int.ofNat 36737767, Int.negSucc 47936720, Int.ofNat 53682616, Int.negSucc 52545849, Int.ofNat 44114006, Int.negSucc 26970662,
    Int.ofNat 6200621, Int.ofNat 17463262, Int.negSucc 36466242, Int.ofNat 48120816, Int.negSucc 48331036, Int.ofNat 35461740, Int.negSucc 14452982, Int.negSucc 11536067,
    Int.ofNat 32047470, Int.negSucc 41650954, Int.ofNat 37114423, Int.negSucc 18605310, Int.negSucc 4345448, Int.ofNat 24184195, Int.negSucc 32519009, Int.ofNat 25097241,
    Int.negSucc 8618653, Int.negSucc 9987503, Int.ofNat 21677202, Int.negSucc 19680778, Int.ofNat 9043122, Int.ofNat 3629629, Int.negSucc 13278465, Int.ofNat 11819568,
    Int.negSucc 4245739, Int.negSucc 2353336, Int.ofNat 7591928, Int.negSucc 5964122, Int.negSucc 573815, Int.ofNat 4962239, Int.negSucc 3550690, Int.negSucc 493221,
    Int.ofNat 2482322, Int.negSucc 1506625, Int.negSucc 236071, Int.ofNat 918893, Int.negSucc 547578, Int.negSucc 12960, Int.ofNat 239468, Int.negSucc 171253,
    Int.ofNat 37843, Int.ofNat 31828, Int.negSucc 36476, Int.ofNat 17771, Int.negSucc 2938, Int.negSucc 2561, Int.ofNat 2677, Int.negSucc 1425,
    Int.ofNat 496, Int.negSucc 91, Int.negSucc 19, Int.ofNat 26, Int.negSucc 14, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 286269849, Int.negSucc 570208913, Int.ofNat 559126302, Int.negSucc 543006156, Int.ofNat 517720034, Int.negSucc 487327826, Int.ofNat 447076928, Int.negSucc 400002260,
    Int.ofNat 340581546, Int.negSucc 273693731, Int.ofNat 198730637, Int.negSucc 126256537, Int.ofNat 60025109, Int.negSucc 8711582, Int.negSucc 28129963, Int.ofNat 50570151,
    Int.negSucc 62105357, Int.ofNat 66432783, Int.negSucc 62865288, Int.ofNat 54966234, Int.negSucc 38932465, Int.ofNat 20333139, Int.ofNat 2787226, Int.negSucc 23751175,
    Int.ofNat 40822228, Int.negSucc 50729860, Int.ofNat 49175719, Int.negSucc 39846482, Int.ofNat 19894392, Int.ofNat 1482785, Int.negSucc 21944133, Int.ofNat 35149688,
    Int.negSucc 35501064, Int.ofNat 27489146, Int.negSucc 9236815, Int.negSucc 8585507, Int.ofNat 20657950, Int.negSucc 25177524, Int.ofNat 16380876, Int.negSucc 4446801,
    Int.negSucc 7792542, Int.ofNat 15690383, Int.negSucc 12041788, Int.ofNat 5021915, Int.ofNat 3094302, Int.negSucc 10190961, Int.ofNat 7043656, Int.negSucc 1604196,
    Int.negSucc 3089923, Int.ofNat 7616672, Int.negSucc 4078960, Int.negSucc 2120056, Int.ofNat 5196444, Int.negSucc 3018931, Int.negSucc 1012800, Int.ofNat 2705161,
    Int.negSucc 1489841, Int.negSucc 366899, Int.ofNat 1051705, Int.negSucc 608919, Int.negSucc 29033, Int.ofNat 287205, Int.negSucc 205311, Int.ofNat 44991,
    Int.ofNat 40272, Int.negSucc 46144, Int.ofNat 22479, Int.negSucc 3426, Int.negSucc 3653, Int.ofNat 3677, Int.negSucc 1910, Int.ofNat 619,
    Int.negSucc 71, Int.negSucc 61, Int.ofNat 54, Int.negSucc 28, Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 108824549, Int.ofNat 215129731, Int.negSucc 206865365, Int.ofNat 193921438, Int.negSucc 175821985, Int.ofNat 154186915, Int.negSucc 128666245, Int.ofNat 101679236,
    Int.negSucc 73175409, Int.ofNat 46785517, Int.negSucc 22671759, Int.ofNat 4779874, Int.ofNat 8113445, Int.negSucc 13740893, Int.ofNat 15378772, Int.negSucc 12326808,
    Int.ofNat 7815358, Int.negSucc 1493078, Int.negSucc 4995110, Int.ofNat 11047664, Int.negSucc 16338646, Int.ofNat 18692501, Int.negSucc 19074358, Int.ofNat 15074370,
    Int.negSucc 8951769, Int.ofNat 181051, Int.ofNat 8737640, Int.negSucc 15521046, Int.ofNat 19292258, Int.negSucc 16998059, Int.ofNat 10706126, Int.negSucc 586155,
    Int.negSucc 9812417, Int.ofNat 16330420, Int.negSucc 17999732, Int.ofNat 12242704, Int.negSucc 2237545, Int.negSucc 7797822, Int.ofNat 15223443, Int.negSucc 14496459,
    Int.ofNat 7876675, Int.ofNat 1352679, Int.negSucc 10386506, Int.ofNat 12210301, Int.negSucc 7942720, Int.ofNat 1686820, Int.ofNat 6447930, Int.negSucc 8346788,
    Int.ofNat 5040559, Int.negSucc 1686116, Int.negSucc 3503269, Int.ofNat 4978695, Int.negSucc 2136502, Int.negSucc 1599086, Int.ofNat 2793803, Int.negSucc 1330687,
    Int.negSucc 543943, Int.ofNat 1158521, Int.negSucc 635183, Int.negSucc 59682, Int.ofNat 334174, Int.negSucc 235438, Int.ofNat 49993, Int.ofNat 49482,
    Int.negSucc 56223, Int.ofNat 27453, Int.negSucc 3961, Int.negSucc 4861, Int.ofNat 4821, Int.negSucc 2484, Int.ofNat 773, Int.negSucc 52,
    Int.negSucc 112, Int.ofNat 90, Int.negSucc 45, Int.ofNat 18, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 14164844, Int.negSucc 26822056, Int.ofNat 24823567, Int.negSucc 20137385, Int.ofNat 15640208, Int.negSucc 9384217, Int.ofNat 4523030, Int.ofNat 752370,
    Int.negSucc 3261859, Int.ofNat 4847890, Int.negSucc 2865283, Int.negSucc 589015, Int.ofNat 6940101, Int.negSucc 14048606, Int.ofNat 21899256, Int.negSucc 29165908,
    Int.ofNat 34535182, Int.negSucc 38195260, Int.ofNat 37707508, Int.negSucc 34891386, Int.ofNat 26996427, Int.negSucc 17173999, Int.ofNat 4030378, Int.ofNat 9039425,
    Int.negSucc 20720159, Int.ofNat 29383682, Int.negSucc 31510189, Int.ofNat 28994801, Int.negSucc 19017389, Int.ofNat 6424130, Int.ofNat 7642959, Int.negSucc 19330230,
    Int.ofNat 23968693, Int.negSucc 23062051, Int.ofNat 13764983, Int.negSucc 1783182, Int.negSucc 9429285, Int.ofNat 17326791, Int.negSucc 16156916, Int.ofNat 10313702,
    Int.negSucc 652684, Int.negSucc 8636980, Int.ofNat 11053354, Int.negSucc 9101972, Int.ofNat 2934754, Int.ofNat 4833085, Int.negSucc 6608008, Int.ofNat 5048852,
    Int.negSucc 972322, Int.negSucc 4373294, Int.ofNat 4237804, Int.negSucc 1009000, Int.negSucc 2139771, Int.ofNat 2700481, Int.negSucc 1028758, Int.negSucc 751534,
    Int.ofNat 1223217, Int.negSucc 616038, Int.negSucc 107393, Int.ofNat 377443, Int.negSucc 257819, Int.ofNat 50931, Int.ofNat 59503, Int.negSucc 66089,
    Int.ofNat 32231, Int.negSucc 4395, Int.negSucc 6168, Int.ofNat 6063, Int.negSucc 3123, Int.ofNat 952, Int.negSucc 31, Int.negSucc 171,
    Int.ofNat 133, Int.negSucc 67, Int.ofNat 27, Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2475924, Int.ofNat 4296880, Int.negSucc 4258368, Int.ofNat 3011131, Int.negSucc 2673433, Int.ofNat 1379663, Int.negSucc 1450709, Int.ofNat 828056,
    Int.negSucc 1944178, Int.ofNat 2450559, Int.negSucc 4701269, Int.ofNat 6137318, Int.negSucc 8804387, Int.ofNat 10312537, Int.negSucc 12151298, Int.ofNat 12698197,
    Int.negSucc 12565057, Int.ofNat 11463383, Int.negSucc 8883250, Int.ofNat 6167242, Int.negSucc 1863439, Int.negSucc 1401153, Int.ofNat 5309167, Int.negSucc 7281113,
    Int.ofNat 8254479, Int.negSucc 7585582, Int.ofNat 4813166, Int.negSucc 2167939, Int.negSucc 1877614, Int.ofNat 3868411, Int.negSucc 5028007, Int.ofNat 4360032,
    Int.negSucc 1452253, Int.negSucc 572349, Int.ofNat 3372736, Int.negSucc 3664981, Int.ofNat 1983464, Int.negSucc 388782, Int.negSucc 3062739, Int.ofNat 3467209,
    Int.negSucc 2386170, Int.ofNat 860504, Int.ofNat 2990776, Int.negSucc 3890271, Int.ofNat 2788896, Int.negSucc 2238126, Int.negSucc 1954861, Int.ofNat 3379042,
    Int.negSucc 2532573, Int.ofNat 3029022, Int.ofNat 184796, Int.negSucc 2508029, Int.ofNat 2398507, Int.negSucc 611033, Int.negSucc 959656, Int.ofNat 1229712,
    Int.negSucc 546569, Int.negSucc 170949, Int.ofNat 413200, Int.negSucc 268948, Int.ofNat 46192, Int.ofNat 70260, Int.negSucc 75045, Int.ofNat 36283,
    Int.negSucc 4545, Int.negSucc 7556, Int.ofNat 7344, Int.negSucc 3788, Int.ofNat 1141, Int.negSucc 9, Int.negSucc 237, Int.ofNat 181,
    Int.negSucc 92, Int.ofNat 37, Int.negSucc 12, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9431240, Int.negSucc 18821176, Int.ofNat 18256519, Int.negSucc 17611043, Int.ofNat 16458473, Int.negSucc 15215792, Int.ofNat 13479984, Int.negSucc 11604807,
    Int.ofNat 9239147, Int.negSucc 6642514, Int.ofNat 3591475, Int.negSucc 245547, Int.negSucc 3364096, Int.ofNat 7165755, Int.negSucc 10752950, Int.ofNat 14154619,
    Int.negSucc 16578793, Int.ofNat 18218516, Int.negSucc 18085112, Int.ofNat 16628054, Int.negSucc 13083831, Int.ofNat 8219358, Int.negSucc 2031343, Int.negSucc 4506839,
    Int.ofNat 10380297, Int.negSucc 14859104, Int.ofNat 16410244, Int.negSucc 15251802, Int.ofNat 10599268, Int.negSucc 3973116, Int.negSucc 3618198, Int.ofNat 10205117,
    Int.negSucc 13652952, Int.ofNat 13519669, Int.negSucc 8949830, Int.ofNat 2094649, Int.ofNat 5203253, Int.negSucc 10314290, Int.ofNat 10959146, Int.negSucc 7677758,
    Int.ofNat 1266659, Int.ofNat 4936977, Int.negSucc 8167276, Int.ofNat 7547825, Int.negSucc 3130863, Int.negSucc 1911706, Int.ofNat 4995742, Int.negSucc 4942982,
    Int.ofNat 1946674, Int.ofNat 1229343, Int.negSucc 2599505, Int.ofNat 1897969, Int.negSucc 131079, Int.negSucc 1129229, Int.ofNat 1165808, Int.negSucc 429206,
    Int.negSucc 244764, Int.ofNat 436945, Int.negSucc 266151, Int.ofNat 34876, Int.ofNat 81418, Int.negSucc 82360, Int.ofNat 39081, Int.negSucc 4224,
    Int.negSucc 9008, Int.ofNat 8593, Int.negSucc 4433, Int.ofNat 1323, Int.ofNat 16, Int.negSucc 307, Int.ofNat 234, Int.negSucc 120,
    Int.ofNat 49, Int.negSucc 17, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc4_p8 : List (List Int) := [
  [
    Int.negSucc 5832367, Int.ofNat 11918228, Int.negSucc 11231043, Int.ofNat 11054517, Int.negSucc 9894092, Int.ofNat 9252085, Int.negSucc 7558254, Int.ofNat 6390013,
    Int.negSucc 4126452, Int.ofNat 2399665, Int.ofNat 351338, Int.negSucc 2533374, Int.ofNat 5438864, Int.negSucc 7711413, Int.ofNat 10100711, Int.negSucc 11792312,
    Int.ofNat 12750746, Int.negSucc 13039347, Int.ofNat 11790573, Int.negSucc 10121577, Int.ofNat 6655934, Int.negSucc 3307518, Int.negSucc 1089810, Int.ofNat 4698497,
    Int.negSucc 7668132, Int.ofNat 9478551, Int.negSucc 9003764, Int.ofNat 7744886, Int.negSucc 4116167, Int.ofNat 714224, Int.ofNat 2956549, Int.negSucc 5640557,
    Int.ofNat 5964679, Int.negSucc 5601417, Int.ofNat 2738283, Int.negSucc 36924, Int.negSucc 2133905, Int.ofNat 4010963, Int.negSucc 2976112, Int.ofNat 2023508,
    Int.negSucc 206151, Int.negSucc 1847099, Int.ofNat 1460600, Int.negSucc 1244736, Int.ofNat 335964, Int.ofNat 1733700, Int.negSucc 853655, Int.ofNat 325728,
    Int.ofNat 346794, Int.negSucc 2367930, Int.ofNat 1253203, Int.ofNat 339152, Int.negSucc 1221395, Int.ofNat 1027653, Int.negSucc 274516, Int.negSucc 319353,
    Int.ofNat 444104, Int.negSucc 248117, Int.ofNat 17123, Int.ofNat 92302, Int.negSucc 87324, Int.ofNat 40175, Int.negSucc 3286, Int.negSucc 10490,
    Int.ofNat 9736, Int.negSucc 5005, Int.ofNat 1478, Int.ofNat 51, Int.negSucc 381, Int.ofNat 290, Int.negSucc 150, Int.ofNat 62,
    Int.negSucc 22, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1758661, Int.ofNat 3321424, Int.negSucc 3434337, Int.ofNat 3140171, Int.negSucc 3156560, Int.ofNat 2725357, Int.negSucc 2607441, Int.ofNat 1992509,
    Int.negSucc 1692172, Int.ofNat 864977, Int.negSucc 348552, Int.negSucc 663349, Int.ofNat 1375253, Int.negSucc 2440588, Int.ofNat 3220555, Int.negSucc 4067519,
    Int.ofNat 4643746, Int.negSucc 4886033, Int.ofNat 4881239, Int.negSucc 4172946, Int.ofNat 3286756, Int.negSucc 1619915, Int.negSucc 52008, Int.ofNat 2048970,
    Int.negSucc 3751509, Int.ofNat 4861835, Int.negSucc 5365785, Int.ofNat 4523042, Int.negSucc 3041429, Int.ofNat 535907, Int.ofNat 2092113, Int.negSucc 4154290,
    Int.ofNat 5465080, Int.negSucc 4814670, Int.ofNat 3019848, Int.negSucc 149129, Int.negSucc 3027636, Int.ofNat 4562057, Int.negSucc 4958422, Int.ofNat 3031051,
    Int.ofNat 168260, Int.negSucc 2614983, Int.ofNat 4478255, Int.negSucc 3871751, Int.ofNat 1306538, Int.ofNat 551706, Int.negSucc 2767730, Int.ofNat 2888852,
    Int.negSucc 1236046, Int.ofNat 556646, Int.ofNat 724271, Int.negSucc 1208369, Int.ofNat 823217, Int.negSucc 100351, Int.negSucc 382966, Int.ofNat 431043,
    Int.negSucc 215314, Int.negSucc 5766, Int.ofNat 101903, Int.negSucc 89325, Int.ofNat 39268, Int.negSucc 1663, Int.negSucc 11948, Int.ofNat 10695,
    Int.negSucc 5452, Int.ofNat 1582, Int.ofNat 98, Int.negSucc 456, Int.ofNat 345, Int.negSucc 180, Int.ofNat 75, Int.negSucc 27,
    Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3643590, Int.negSucc 7301246, Int.ofNat 7017257, Int.negSucc 6753352, Int.ofNat 6166701, Int.negSucc 5579940, Int.ofNat 4634476, Int.negSucc 3669074,
    Int.ofNat 2326461, Int.negSucc 966444, Int.negSucc 727423, Int.ofNat 2384832, Int.negSucc 4219165, Int.ofNat 5888081, Int.negSucc 7431340, Int.ofNat 8613018,
    Int.negSucc 9256655, Int.ofNat 9348293, Int.negSucc 8532948, Int.ofNat 7129131, Int.negSucc 4758273, Int.ofNat 2078476, Int.ofNat 1074517, Int.negSucc 3921448,
    Int.ofNat 6237606, Int.negSucc 7589193, Int.ofNat 7454379, Int.negSucc 6213109, Int.ofNat 3468296, Int.negSucc 372373, Int.negSucc 2886648, Int.ofNat 5261196,
    Int.negSucc 6032309, Int.ofNat 5401665, Int.negSucc 2896797, Int.negSucc 30235, Int.ofNat 2859896, Int.negSucc 4598517, Int.ofNat 4228290, Int.negSucc 2671024,
    Int.negSucc 67319, Int.ofNat 2455360, Int.negSucc 3266458, Int.ofNat 2816941, Int.negSucc 859020, Int.negSucc 1268101, Int.ofNat 2033766, Int.negSucc 1848818,
    Int.ofNat 518204, Int.ofNat 963598, Int.negSucc 1082431, Int.ofNat 573130, Int.ofNat 70852, Int.negSucc 424085, Int.ofNat 396182, Int.negSucc 170181,
    Int.negSucc 31430, Int.ofNat 109005, Int.negSucc 87934, Int.ofNat 36270, Int.ofNat 608, Int.negSucc 13306, Int.ofNat 11397, Int.negSucc 5730,
    Int.ofNat 1619, Int.ofNat 159, Int.negSucc 530, Int.ofNat 397, Int.negSucc 208, Int.ofNat 88, Int.negSucc 32, Int.ofNat 10,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 909500, Int.ofNat 1953823, Int.negSucc 1746013, Int.ofNat 1810801, Int.negSucc 1519299, Int.ofNat 1508283, Int.negSucc 1121600, Int.ofNat 1025042,
    Int.negSucc 544174, Int.ofNat 358729, Int.ofNat 184593, Int.negSucc 441469, Int.ofNat 967715, Int.negSucc 1244785, Int.ofNat 1624643, Int.negSucc 1836249,
    Int.ofNat 1922965, Int.negSucc 1973130, Int.ofNat 1679660, Int.negSucc 1512710, Int.ofNat 909595, Int.negSucc 563464, Int.negSucc 79347, Int.ofNat 465455,
    Int.negSucc 789492, Int.ofNat 1046685, Int.negSucc 872821, Int.ofNat 912692, Int.negSucc 461753, Int.ofNat 316313, Int.negSucc 62546, Int.negSucc 186229,
    Int.ofNat 44891, Int.negSucc 306982, Int.ofNat 150878, Int.negSucc 247447, Int.ofNat 474240, Int.negSucc 218589, Int.ofNat 449590, Int.negSucc 59941,
    Int.negSucc 327994, Int.ofNat 325164, Int.negSucc 801197, Int.ofNat 584638, Int.negSucc 119745, Int.ofNat 292739, Int.ofNat 447076, Int.negSucc 555550,
    Int.ofNat 330631, Int.negSucc 859804, Int.ofNat 307959, Int.ofNat 216270, Int.negSucc 434183, Int.ofNat 340878, Int.negSucc 116975, Int.negSucc 56799,
    Int.ofNat 112401, Int.negSucc 83000, Int.ofNat 31336, Int.ofNat 3377, Int.negSucc 14464, Int.ofNat 11783, Int.negSucc 5805, Int.ofNat 1575,
    Int.ofNat 237, Int.negSucc 599, Int.ofNat 443, Int.negSucc 234, Int.ofNat 100, Int.negSucc 36, Int.ofNat 11, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1304432, Int.ofNat 2506745, Int.negSucc 2489884, Int.ofNat 2263393, Int.negSucc 2118013, Int.ofNat 1750128, Int.negSucc 1457174, Int.ofNat 931734,
    Int.negSucc 477859, Int.negSucc 197648, Int.ofNat 794246, Int.negSucc 1557403, Int.ofNat 2214512, Int.negSucc 2918830, Int.ofNat 3466196, Int.negSucc 3878866,
    Int.ofNat 4072276, Int.negSucc 3934401, Int.ofNat 3543035, Int.negSucc 2715280, Int.ofNat 1690361, Int.negSucc 346467, Int.negSucc 999395, Int.ofNat 2272709,
    Int.negSucc 3249737, Int.ofNat 3653607, Int.negSucc 3532220, Int.ofNat 2631704, Int.negSucc 1291966, Int.negSucc 372480, Int.ofNat 1986136, Int.negSucc 2996557,
    Int.ofNat 3373915, Int.negSucc 2667916, Int.ofNat 1260937, Int.ofNat 449791, Int.negSucc 2148149, Int.ofNat 2797324, Int.negSucc 2616579, Int.ofNat 1386905,
    Int.ofNat 467040, Int.negSucc 1730631, Int.ofNat 2426989, Int.negSucc 1949149, Int.ofNat 450911, Int.ofNat 582700, Int.negSucc 1467172, Int.ofNat 1411675,
    Int.negSucc 472480, Int.ofNat 62200, Int.ofNat 317416, Int.negSucc 409948, Int.ofNat 269708, Int.negSucc 61232, Int.negSucc 78634, Int.ofNat 111168,
    Int.negSucc 74720, Int.ofNat 24856, Int.ofNat 6392, Int.negSucc 15309, Int.ofNat 11809, Int.negSucc 5662, Int.ofNat 1447, Int.ofNat 329,
    Int.negSucc 662, Int.ofNat 481, Int.negSucc 254, Int.ofNat 109, Int.negSucc 40, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1197123, Int.negSucc 2386141, Int.ofNat 2280860, Int.negSucc 2157537, Int.ofNat 1928592, Int.negSucc 1677883, Int.ofNat 1309605, Int.negSucc 919382,
    Int.ofNat 406634, Int.ofNat 115769, Int.negSucc 742866, Int.ofNat 1344541, Int.negSucc 1992939, Int.ofNat 2552469, Int.negSucc 3051945, Int.ofNat 3380625,
    Int.negSucc 3510350, Int.ofNat 3404972, Int.negSucc 2986559, Int.ofNat 2346573, Int.negSucc 1394966, Int.ofNat 365802, Int.ofNat 784078, Int.negSucc 1754696,
    Int.ofNat 2498502, Int.negSucc 2832728, Int.ofNat 2639130, Int.negSucc 2046541, Int.ofNat 963835, Int.ofNat 169228, Int.negSucc 1308400, Int.ofNat 2038697,
    Int.negSucc 2188400, Int.ofNat 1825355, Int.negSucc 830996, Int.negSucc 223168, Int.ofNat 1208131, Int.negSucc 1719170, Int.ofNat 1475763, Int.negSucc 846990,
    Int.negSucc 189260, Int.ofNat 999028, Int.negSucc 1221001, Int.ofNat 997922, Int.negSucc 214878, Int.negSucc 539184, Int.ofNat 769513, Int.negSucc 682597,
    Int.ofNat 155198, Int.ofNat 364118, Int.negSucc 354301, Int.ofNat 189952, Int.negSucc 8904, Int.negSucc 94134, Int.ofNat 104906, Int.negSucc 63662,
    Int.ofNat 17413, Int.ofNat 9342, Int.negSucc 15737, Int.ofNat 11459, Int.negSucc 5307, Int.ofNat 1240, Int.ofNat 432, Int.negSucc 713,
    Int.ofNat 509, Int.negSucc 269, Int.ofNat 116, Int.negSucc 43, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 128935, Int.ofNat 306567, Int.negSucc 248000, Int.ofNat 288080, Int.negSucc 217784, Int.ofNat 249279, Int.negSucc 166223, Int.ofNat 188045,
    Int.negSucc 94266, Int.ofNat 104894, Int.negSucc 8062, Int.ofNat 6535, Int.ofNat 78529, Int.negSucc 91803, Int.ofNat 145065, Int.negSucc 168228,
    Int.ofNat 172151, Int.negSucc 202465, Int.ofNat 154884, Int.negSucc 188344, Int.ofNat 113150, Int.negSucc 140884, Int.ofNat 82703, Int.negSucc 85511,
    Int.ofNat 79086, Int.negSucc 30742, Int.ofNat 61145, Int.ofNat 44803, Int.negSucc 42571, Int.ofNat 151699, Int.negSucc 217354, Int.ofNat 219778,
    Int.negSucc 278126, Int.ofNat 122361, Int.negSucc 37025, Int.negSucc 136028, Int.ofNat 334819, Int.negSucc 294197, Int.ofNat 330593, Int.negSucc 106814,
    Int.negSucc 152203, Int.ofNat 237079, Int.negSucc 416500, Int.ofNat 308767, Int.negSucc 62091, Int.ofNat 55301, Int.ofNat 214480, Int.negSucc 236388,
    Int.ofNat 114328, Int.negSucc 275844, Int.ofNat 110351, Int.ofNat 34668, Int.negSucc 101479, Int.ofNat 93891, Int.negSucc 50723, Int.ofNat 9706,
    Int.ofNat 11900, Int.negSucc 15669, Int.ofNat 10746, Int.negSucc 4764, Int.ofNat 971, Int.ofNat 537, Int.negSucc 751, Int.ofNat 524,
    Int.negSucc 276, Int.ofNat 120, Int.negSucc 45, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 472180, Int.ofNat 897930, Int.negSucc 891389, Int.ofNat 790347, Int.negSucc 727419, Int.ofNat 566547, Int.negSucc 441135, Int.ofNat 217083,
    Int.negSucc 26932, Int.negSucc 252256, Int.ofNat 494947, Int.negSucc 797574, Int.ofNat 1053746, Int.negSucc 1314588, Int.ofNat 1510932, Int.negSucc 1634269,
    Int.ofNat 1672948, Int.negSucc 1561950, Int.ofNat 1359956, Int.negSucc 978119, Int.ofNat 535390, Int.ofNat 20838, Int.negSucc 557770, Int.ofNat 1035546,
    Int.negSucc 1384292, Int.ofNat 1476297, Int.negSucc 1368306, Int.ofNat 948626, Int.negSucc 381338, Int.negSucc 281669, Int.ofNat 900719, Int.negSucc 1239240,
    Int.ofNat 1330078, Int.negSucc 987947, Int.ofNat 395303, Int.ofNat 273888, Int.negSucc 920769, Int.ofNat 1115454, Int.negSucc 994286, Int.ofNat 482099,
    Int.ofNat 258187, Int.negSucc 718270, Int.ofNat 954778, Int.negSucc 742296, Int.ofNat 134810, Int.ofNat 240031, Int.negSucc 556258, Int.ofNat 525491,
    Int.negSucc 156058, Int.ofNat 39418, Int.ofNat 65693, Int.negSucc 100166, Int.ofNat 79081, Int.negSucc 37018, Int.ofNat 2447, Int.ofNat 13786,
    Int.negSucc 15070, Int.ofNat 9715, Int.negSucc 4076, Int.ofNat 661, Int.ofNat 637, Int.negSucc 773, Int.ofNat 526, Int.negSucc 276,
    Int.ofNat 121, Int.negSucc 45, Int.ofNat 15, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc4_p9 : List (List Int) := [
  [
    Int.ofNat 401231, Int.negSucc 785358, Int.ofNat 756626, Int.negSucc 693032, Int.ofNat 615238, Int.negSucc 501536, Int.ofNat 370013, Int.negSucc 203924,
    Int.ofNat 18544, Int.ofNat 193228, Int.negSucc 418871, Int.ofNat 650938, Int.negSucc 879587, Int.ofNat 1080396, Int.negSucc 1246771, Int.ofNat 1341746,
    Int.negSucc 1363957, Int.ofNat 1279269, Int.negSucc 1094959, Int.ofNat 804957, Int.negSucc 427741, Int.ofNat 8039, Int.ofNat 427589, Int.negSucc 787537,
    Int.ofNat 1049901, Int.negSucc 1127345, Int.ofNat 1020698, Int.negSucc 730159, Int.ofNat 286606, Int.ofNat 179097, Int.negSucc 625369, Int.ofNat 874365,
    Int.negSucc 910991, Int.ofNat 700802, Int.negSucc 272428, Int.negSucc 171797, Int.ofNat 587106, Int.negSucc 744671, Int.ofNat 628346, Int.negSucc 319862,
    Int.negSucc 150164, Int.ofNat 466327, Int.negSucc 570714, Int.ofNat 446356, Int.negSucc 71222, Int.negSucc 214133, Int.ofNat 344595, Int.negSucc 311373,
    Int.ofNat 71738, Int.ofNat 82538, Int.negSucc 91058, Int.ofNat 61961, Int.negSucc 23721, Int.negSucc 3743, Int.ofNat 14809, Int.negSucc 13962,
    Int.ofNat 8439, Int.negSucc 3298, Int.ofNat 337, Int.ofNat 723, Int.negSucc 776, Int.ofNat 515, Int.negSucc 269, Int.ofNat 118,
    Int.negSucc 45, Int.ofNat 15, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 102725, Int.ofNat 211706, Int.negSucc 193636, Int.ofNat 188237, Int.negSucc 157383, Int.ofNat 139748, Int.negSucc 95136, Int.ofNat 64862,
    Int.negSucc 7211, Int.negSucc 34221, Int.ofNat 100118, Int.negSucc 147222, Int.ofNat 210254, Int.negSucc 252024, Int.ofNat 294489, Int.negSucc 315322,
    Int.ofNat 317133, Int.negSucc 302087, Int.ofNat 250988, Int.negSucc 195400, Int.ofNat 100502, Int.negSucc 19532, Int.negSucc 81319, Int.ofNat 152306,
    Int.negSucc 204601, Int.ofNat 226661, Int.negSucc 194959, Int.ofNat 154461, Int.negSucc 60855, Int.negSucc 12062, Int.ofNat 89758, Int.negSucc 137999,
    Int.ofNat 131175, Int.negSucc 117898, Int.ofNat 44747, Int.ofNat 11428, Int.negSucc 56943, Int.ofNat 96891, Int.negSucc 63163, Int.ofNat 44187,
    Int.ofNat 3155, Int.negSucc 52175, Int.ofNat 36396, Int.negSucc 31735, Int.ofNat 319, Int.ofNat 60928, Int.negSucc 32692, Int.ofNat 22091,
    Int.ofNat 6278, Int.negSucc 76132, Int.ofNat 44285, Int.negSucc 11889, Int.negSucc 8426, Int.ofNat 14899, Int.negSucc 12423, Int.ofNat 7012,
    Int.negSucc 2490, Int.ofNat 27, Int.ofNat 786, Int.negSucc 760, Int.ofNat 492, Int.negSucc 255, Int.ofNat 112, Int.negSucc 43,
    Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 83756, Int.ofNat 154241, Int.negSucc 156761, Int.ofNat 132369, Int.negSucc 123597, Int.ofNat 87158, Int.negSucc 66053, Int.ofNat 17247,
    Int.ofNat 16493, Int.negSucc 75434, Int.ofNat 119338, Int.negSucc 181188, Int.ofNat 227609, Int.negSucc 278346, Int.ofNat 313028, Int.negSucc 332831,
    Int.ofNat 336799, Int.negSucc 306571, Int.ofNat 263808, Int.negSucc 178163, Int.ofNat 88985, Int.ofNat 29017, Int.negSucc 135309, Int.ofNat 230587,
    Int.negSucc 297617, Int.ofNat 306419, Int.negSucc 280399, Int.ofNat 181227, Int.negSucc 62003, Int.negSucc 81037, Int.ofNat 209403, Int.negSucc 272256,
    Int.ofNat 288536, Int.negSucc 201904, Int.ofNat 72249, Int.ofNat 74459, Int.negSucc 215963, Int.ofNat 245821, Int.negSucc 218471, Int.ofNat 96899,
    Int.ofNat 70139, Int.negSucc 163821, Int.ofNat 218971, Int.negSucc 166011, Int.ofNat 26300, Int.ofNat 44156, Int.negSucc 121276, Int.ofNat 114305,
    Int.negSucc 32652, Int.ofNat 27750, Int.negSucc 2308, Int.negSucc 11390, Int.ofNat 14112, Int.negSucc 10578, Int.ofNat 5537, Int.negSucc 1712,
    Int.negSucc 245, Int.ofNat 820, Int.negSucc 725, Int.ofNat 458, Int.negSucc 235, Int.ofNat 103, Int.negSucc 40, Int.ofNat 13,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 109950, Int.negSucc 210200, Int.ofNat 205521, Int.negSucc 181201, Int.ofNat 161331, Int.negSucc 121450, Int.ofNat 85209, Int.negSucc 29524,
    Int.negSucc 22872, Int.ofNat 91502, Int.negSucc 155723, Int.ofNat 228397, Int.negSucc 293057, Int.ofNat 352757, Int.negSucc 398187, Int.ofNat 421251,
    Int.negSucc 422999, Int.ofNat 387192, Int.negSucc 326954, Int.ofNat 226796, Int.negSucc 109433, Int.negSucc 27380, Int.ofNat 160284, Int.negSucc 270438,
    Int.ofNat 347727, Int.negSucc 360401, Int.ofNat 321983, Int.negSucc 215274, Int.ofNat 71676, Int.ofNat 83422, Int.negSucc 226290, Int.ofNat 297625,
    Int.negSucc 306681, Int.ofNat 221628, Int.negSucc 76461, Int.negSucc 75203, Int.ofNat 217595, Int.negSucc 256652, Int.ofNat 216981, Int.negSucc 100259,
    Int.negSucc 67369, Int.ofNat 167844, Int.negSucc 209073, Int.ofNat 158875, Int.negSucc 21109, Int.negSucc 63857, Int.ofNat 119963, Int.negSucc 109184,
    Int.ofNat 24941, Int.ofNat 4603, Int.negSucc 12667, Int.ofNat 12611, Int.negSucc 8579, Int.ofNat 4113, Int.negSucc 1013, Int.negSucc 462,
    Int.ofNat 823, Int.negSucc 674, Int.ofNat 415, Int.negSucc 212, Int.ofNat 93, Int.negSucc 36, Int.ofNat 12, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 62931, Int.ofNat 121975, Int.negSucc 117347, Int.ofNat 104871, Int.negSucc 91243, Int.ofNat 69724, Int.negSucc 46485, Int.ofNat 15879,
    Int.ofNat 16639, Int.negSucc 54603, Int.ofNat 93541, Int.negSucc 133719, Int.ofNat 172041, Int.negSucc 204772, Int.ofNat 230743, Int.negSucc 242802,
    Int.ofNat 242331, Int.negSucc 221575, Int.ofNat 184822, Int.negSucc 128725, Int.ofNat 59853, Int.ofNat 15726, Int.negSucc 91503, Int.ofNat 151657,
    Int.negSucc 193554, Int.ofNat 200319, Int.negSucc 176152, Int.ofNat 118868, Int.negSucc 37830, Int.negSucc 44735, Int.ofNat 121692, Int.negSucc 159907,
    Int.ofNat 161633, Int.negSucc 118247, Int.ofNat 39107, Int.ofNat 39495, Int.negSucc 112098, Int.ofNat 134280, Int.negSucc 109705, Int.ofNat 51580,
    Int.ofNat 34251, Int.negSucc 87225, Int.ofNat 103518, Int.negSucc 78603, Int.ofNat 8625, Int.ofNat 39047, Int.negSucc 60698, Int.ofNat 54044,
    Int.negSucc 10080, Int.negSucc 12490, Int.ofNat 10631, Int.negSucc 6584, Int.ofNat 2824, Int.negSucc 429, Int.negSucc 614, Int.ofNat 795,
    Int.negSucc 610, Int.ofNat 367, Int.negSucc 185, Int.ofNat 81, Int.negSucc 31, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 16660, Int.negSucc 33222, Int.ofNat 30975, Int.negSucc 28546, Int.ofNat 23813, Int.negSucc 18972, Int.ofNat 11622, Int.negSucc 4395,
    Int.negSucc 5392, Int.ofNat 14528, Int.negSucc 25830, Int.ofNat 35540, Int.negSucc 46273, Int.ofNat 54118, Int.negSucc 60995, Int.ofNat 63715,
    Int.negSucc 63012, Int.ofNat 57731, Int.negSucc 47174, Int.ofNat 33475, Int.negSucc 14789, Int.negSucc 3324, Int.ofNat 22922, Int.negSucc 37172,
    Int.ofNat 47057, Int.negSucc 48892, Int.ofNat 41741, Int.negSucc 29166, Int.ofNat 8826, Int.ofNat 9335, Int.negSucc 26969, Int.ofNat 35847,
    Int.negSucc 34782, Int.ofNat 26658, Int.negSucc 8292, Int.negSucc 7841, Int.ofNat 22228, Int.negSucc 28303, Int.ofNat 21186, Int.negSucc 10863,
    Int.negSucc 6166, Int.ofNat 17845, Int.negSucc 18481, Int.ofNat 14263, Int.negSucc 785, Int.negSucc 11411, Int.ofNat 11719, Int.negSucc 9959,
    Int.ofNat 782, Int.ofNat 8433, Int.negSucc 4734, Int.ofNat 1733, Int.ofNat 20, Int.negSucc 698, Int.ofNat 740, Int.negSucc 537,
    Int.ofNat 315, Int.negSucc 158, Int.ofNat 69, Int.negSucc 27, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5705, Int.negSucc 10162, Int.ofNat 10593, Int.negSucc 8495, Int.ofNat 8077, Int.negSucc 5062, Int.ofNat 3728, Int.ofNat 210,
    Int.negSucc 2477, Int.ofNat 7140, Int.negSucc 10154, Int.ofNat 14943, Int.negSucc 18142, Int.ofNat 21938, Int.negSucc 24272, Int.ofNat 25523,
    Int.negSucc 25595, Int.ofNat 22852, Int.negSucc 19483, Int.ofNat 12435, Int.negSucc 5664, Int.negSucc 3719, Int.ofNat 11675, Int.negSucc 18920,
    Int.ofNat 23800, Int.negSucc 23886, Int.ofNat 21623, Int.negSucc 13123, Int.ofNat 3757, Int.ofNat 7780, Int.negSucc 17704, Int.ofNat 22140,
    Int.negSucc 23169, Int.ofNat 15372, Int.negSucc 4889, Int.negSucc 7053, Int.ofNat 18364, Int.negSucc 19908, Int.ofNat 17557, Int.negSucc 7023,
    Int.negSucc 6653, Int.ofNat 13695, Int.negSucc 18197, Int.ofNat 13310, Int.negSucc 1674, Int.negSucc 3214, Int.ofNat 9822, Int.negSucc 8941,
    Int.ofNat 2248, Int.negSucc 3132, Int.ofNat 870, Int.ofNat 332, Int.negSucc 721, Int.ofNat 665, Int.negSucc 460, Int.ofNat 264,
    Int.negSucc 131, Int.ofNat 57, Int.negSucc 22, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10109, Int.ofNat 19002, Int.negSucc 18704, Int.ofNat 15949, Int.negSucc 14070, Int.ofNat 9698, Int.negSucc 6144, Int.ofNat 173,
    Int.ofNat 4995, Int.negSucc 12202, Int.ofNat 18500, Int.negSucc 25940, Int.ofNat 32169, Int.negSucc 38013, Int.ofNat 42158, Int.negSucc 43944,
    Int.ofNat 43561, Int.negSucc 39089, Int.ofNat 32434, Int.negSucc 21376, Int.ofNat 9119, Int.ofNat 5324, Int.negSucc 18788, Int.ofNat 29809,
    Int.negSucc 37202, Int.ofNat 37534, Int.negSucc 32916, Int.ofNat 20818, Int.negSucc 5622, Int.negSucc 10775, Int.ofNat 25391, Int.negSucc 32010,
    Int.ofNat 32371, Int.negSucc 22301, Int.ofNat 6662, Int.ofNat 9461, Int.negSucc 24369, Int.ofNat 27419, Int.negSucc 22780, Int.ofNat 9604,
    Int.ofNat 8501, Int.negSucc 18521, Int.ofNat 22723, Int.negSucc 16688, Int.ofNat 1522, Int.ofNat 6692, Int.negSucc 12776, Int.ofNat 11301,
    Int.negSucc 2124, Int.ofNat 240, Int.ofNat 518, Int.negSucc 693, Int.ofNat 577, Int.negSucc 382, Int.ofNat 215, Int.negSucc 106,
    Int.ofNat 46, Int.negSucc 18, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_LHA_ccc4_M : List (List Int) := st_LHA_ccc4_p0 ++ st_LHA_ccc4_p1 ++ st_LHA_ccc4_p2 ++ st_LHA_ccc4_p3 ++ st_LHA_ccc4_p4 ++ st_LHA_ccc4_p5 ++ st_LHA_ccc4_p6 ++ st_LHA_ccc4_p7 ++ st_LHA_ccc4_p8 ++ st_LHA_ccc4_p9
def st_LHA_ccc4 : List (List Int) × Nat := (st_LHA_ccc4_M, 178120339906841)
private def c2_LHA_4_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 103324151717574136, Int.ofNat 187947113301606408, Int.negSucc 138489504984226358, Int.ofNat 75180436838910793, Int.negSucc 17695095582441541, Int.negSucc 19586628945859743, Int.ofNat 32323599203942115, Int.negSucc 25833255191783458,
    Int.ofNat 10617357964560873, Int.ofNat 3300788992222907, Int.negSucc 10306266630859165, Int.ofNat 9999294471249369, Int.negSucc 5402978817970630, Int.ofNat 250163636801043, Int.ofNat 3027999906508951, Int.negSucc 3888078565374756,
    Int.ofNat 3101816370193513, Int.negSucc 1791177330945851, Int.ofNat 733146715586733, Int.negSucc 171320975696370, Int.negSucc 9268725220793, Int.ofNat 18421797857858, Int.ofNat 1964726582991, Int.negSucc 6165680563516,
    Int.ofNat 332990199808, Int.ofNat 2840389590588, Int.negSucc 1231055068732, Int.negSucc 1001324498058, Int.ofNat 1204382806186, Int.negSucc 83335143156, Int.negSucc 534099388353, Int.ofNat 227964907161,
    Int.ofNat 311851539120, Int.negSucc 288444513462, Int.negSucc 188889863188, Int.ofNat 521235847202, Int.negSucc 334849446590, Int.negSucc 212091971859, Int.ofNat 541344194490, Int.negSucc 404444324356,
    Int.negSucc 72358344981, Int.ofNat 430246704774, Int.negSucc 371880133322, Int.ofNat 56135658627, Int.ofNat 273413656844, Int.negSucc 293499742166, Int.ofNat 98040460154, Int.ofNat 118127037798,
    Int.negSucc 227446788799, Int.ofNat 117638030936, Int.ofNat 52917061402, Int.negSucc 161186633388, Int.ofNat 151794625783, Int.ofNat 57445342767, Int.negSucc 179101032568, Int.ofNat 88459512034,
    Int.ofNat 98726650253, Int.negSucc 176921463561, Int.negSucc 21363663178, Int.ofNat 206183797093, Int.ofNat 19631240133, Int.negSucc 175661000671, Int.negSucc 51924235791, Int.ofNat 135429359438,
    Int.ofNat 114430756456, Int.negSucc 54164296016, Int.negSucc 135007405617, Int.negSucc 31804673150, Int.ofNat 112694738697, Int.ofNat 143558150022, Int.ofNat 70581098682, Int.negSucc 21795301784,
    Int.negSucc 77221261806, Int.negSucc 82362843491, Int.negSucc 61152810942, Int.negSucc 36494254202, Int.negSucc 17909681139, Int.negSucc 7752753460, Int.negSucc 2857277065, Int.negSucc 962455218
],
  [
    Int.ofNat 150451147928684419, Int.negSucc 270145877673530653, Int.ofNat 189350272086657725, Int.negSucc 87559369542531523, Int.negSucc 1838615005635881, Int.ofNat 55215361434026070, Int.negSucc 66732915271528696, Int.ofNat 47201200871090836,
    Int.negSucc 15779548875947607, Int.negSucc 10144059677202483, Int.ofNat 21670464222937879, Int.negSucc 19358079700200504, Int.ofNat 9592447177212343, Int.ofNat 479229502854075, Int.negSucc 6508073699054645, Int.ofNat 7789081626144056,
    Int.negSucc 6008798406437453, Int.ofNat 3372645488362175, Int.negSucc 1329848976398154, Int.ofNat 282682356188666, Int.ofNat 33609863050176, Int.negSucc 36544206318360, Int.negSucc 5437286021601, Int.ofNat 12246297375673,
    Int.negSucc 363112995578, Int.negSucc 5352818720375, Int.ofNat 1750131636809, Int.ofNat 2604949201053, Int.negSucc 2585797109288, Int.ofNat 89405195655, Int.ofNat 1425805648479, Int.negSucc 860764440233,
    Int.negSucc 146536969673, Int.ofNat 303590111862, Int.ofNat 342700176413, Int.negSucc 683336329939, Int.ofNat 104773448935, Int.ofNat 777617786697, Int.negSucc 1112169964161, Int.ofNat 387196004640,
    Int.ofNat 680717257085, Int.negSucc 1128328684236, Int.ofNat 612699049062, Int.ofNat 444609328173, Int.negSucc 928839749963, Int.ofNat 576838480794, Int.ofNat 257181248720, Int.negSucc 726783371948,
    Int.ofNat 382793264442, Int.ofNat 216938692969, Int.negSucc 499386773710, Int.ofNat 198651845946, Int.ofNat 301928851242, Int.negSucc 245680675830, Int.negSucc 65817081461, Int.ofNat 195602131819,
    Int.negSucc 22248145273, Int.negSucc 204908569108, Int.ofNat 3164871121, Int.ofNat 285401337162, Int.ofNat 89880936130, Int.negSucc 306981467710, Int.negSucc 160049591898, Int.ofNat 281456508283,
    Int.ofNat 254507793276, Int.negSucc 131971962436, Int.negSucc 270593672857, Int.negSucc 49640396672, Int.ofNat 218328353583, Int.ofNat 286970041574, Int.ofNat 144077011410, Int.negSucc 48326829036,
    Int.negSucc 153332200935, Int.negSucc 164478650920, Int.negSucc 122742751820, Int.negSucc 72009590059, Int.negSucc 36064636433, Int.negSucc 15191134993, Int.negSucc 5762340550, Int.negSucc 1875471161
],
  [
    Int.negSucc 15162020993941137, Int.ofNat 16472582159946759, Int.ofNat 18374174625242029, Int.negSucc 57627990651564029, Int.ofNat 83380707215780982, Int.negSucc 85138455912630075, Int.ofNat 64058020302213725, Int.negSucc 30906622487863394,
    Int.negSucc 385110253953174, Int.ofNat 19573497472069264, Int.negSucc 23795038362123226, Int.ofNat 16911078968205271, Int.negSucc 5874884296357443, Int.negSucc 3273749588051231, Int.ofNat 7691441859513015, Int.negSucc 7719429286891827,
    Int.ofNat 5389465568860679, Int.negSucc 2753223004874518, Int.ofNat 942980154793135, Int.negSucc 120970974523702, Int.negSucc 69434384047712, Int.ofNat 32054967060902, Int.ofNat 10600178812837, Int.negSucc 11748238569709,
    Int.negSucc 1551118454561, Int.ofNat 5974962373251, Int.negSucc 1554457675151, Int.negSucc 2504231708784, Int.ofNat 2163513229494, Int.ofNat 229887296605, Int.negSucc 1152296755788, Int.ofNat 299910875894,
    Int.ofNat 728750826536, Int.negSucc 516890327022, Int.negSucc 483462479462, Int.ofNat 1037216429028, Int.negSucc 547794341198, Int.negSucc 537326487187, Int.ofNat 1072263682162, Int.negSucc 685473789188,
    Int.negSucc 262227475862, Int.ofNat 871786267125, Int.negSucc 651043644807, Int.ofNat 10558173571, Int.ofNat 568730247934, Int.negSucc 526493075649, Int.ofNat 121504892800, Int.ofNat 255449788987,
    Int.negSucc 415551449608, Int.ofNat 187825290920, Int.ofNat 116255635497, Int.negSucc 294826676166, Int.ofNat 278090617031, Int.ofNat 113500109143, Int.negSucc 343006930381, Int.ofNat 168400524190,
    Int.ofNat 192627238888, Int.negSucc 348737547128, Int.negSucc 39030614438, Int.ofNat 413917464075, Int.ofNat 32244546696, Int.negSucc 357170363706, Int.negSucc 94901774295, Int.ofNat 278738159922,
    Int.ofNat 221866674936, Int.negSucc 116810539851, Int.negSucc 268197479632, Int.negSucc 56408752804, Int.ofNat 230132054309, Int.ofNat 286184772446, Int.ofNat 136306671114, Int.negSucc 47804881087,
    Int.negSucc 155986531395, Int.negSucc 164327851413, Int.negSucc 121046149680, Int.negSucc 71830242122, Int.negSucc 35080495058, Int.negSucc 15109405833, Int.negSucc 5547237063, Int.negSucc 1858564096
],
  [
    Int.negSucc 120597071748977313, Int.ofNat 235370416609108313, Int.negSucc 217153771724303203, Int.ofNat 185436027377393046, Int.negSucc 141242362332099481, Int.ofNat 89586947306796304, Int.negSucc 39027820453474849, Int.negSucc 1177171548684215,
    Int.ofNat 24770322292102060, Int.negSucc 30919288534215951, Int.ofNat 24054243772183578, Int.negSucc 11383254980698187, Int.negSucc 384833301435600, Int.ofNat 7383997015862114, Int.negSucc 9096161395301312, Int.ofNat 7271958524155905,
    Int.negSucc 4263467557032859, Int.ofNat 1758839934744835, Int.negSucc 367827028292686, Int.negSucc 98843547865767, Int.ofNat 107460687893992, Int.negSucc 20322068683466, Int.negSucc 18081176072631, Int.ofNat 10078223000865,
    Int.ofNat 4069385976470, Int.negSucc 5647402618920, Int.negSucc 135889373431, Int.ofNat 3519639792015, Int.negSucc 2047603404403, Int.negSucc 650167213325, Int.ofNat 1516905985489, Int.negSucc 522708639000,
    Int.negSucc 328159830742, Int.ofNat 133390202324, Int.ofNat 585509996210, Int.negSucc 683595224141, Int.negSucc 148343012733, Int.ofNat 1022116386114, Int.negSucc 1113441096974, Int.ofNat 161127979114,
    Int.ofNat 915022547209, Int.negSucc 1168071505394, Int.ofNat 458466134829, Int.ofNat 631422976001, Int.negSucc 987359814838, Int.ofNat 486517048435, Int.ofNat 382753550010, Int.negSucc 780259277407,
    Int.ofNat 339224605322, Int.ofNat 296949081377, Int.negSucc 538767404427, Int.ofNat 180624960132, Int.ofNat 350984800315, Int.negSucc 279446564388, Int.negSucc 77962193158, Int.ofNat 233337040929,
    Int.negSucc 45125908903, Int.negSucc 222206467698, Int.ofNat 38915832196, Int.ofNat 287475628010, Int.ofNat 58344478311, Int.negSucc 307386203099, Int.negSucc 138226521912, Int.ofNat 288661279106,
    Int.ofNat 242961285951, Int.negSucc 146108360214, Int.negSucc 269665468685, Int.negSucc 34527727454, Int.ofNat 228700196900, Int.ofNat 283822204686, Int.ofNat 134618695367, Int.negSucc 56462968526,
    Int.negSucc 156643316916, Int.negSucc 163440580390, Int.negSucc 120252320946, Int.negSucc 69729230157, Int.negSucc 34564523272, Int.negSucc 14436589663, Int.negSucc 5420009857, Int.negSucc 1751574445
],
  [
    Int.ofNat 182193812571565090, Int.negSucc 344184008414962213, Int.ofNat 287959153567017029, Int.negSucc 207739330851703985, Int.ofNat 120057758156381328, Int.negSucc 41602945665214055, Int.negSucc 15117848182032687, Int.ofNat 44721669992788906,
    Int.negSucc 49496024919777128, Int.ofNat 37429366085988955, Int.negSucc 18630646340348219, Int.ofNat 1678422046092869, Int.ofNat 8676077801455893, Int.negSucc 11815362194874070, Int.ofNat 9929970008212152, Int.negSucc 6067052914075577,
    Int.ofNat 2576242964729399, Int.negSucc 484354115910522, Int.negSucc 285624121095199, Int.ofNat 307330525631040, Int.negSucc 119929615975838, Int.negSucc 4268736907607, Int.ofNat 26780339823263, Int.negSucc 6256209806682,
    Int.negSucc 7866088323951, Int.ofNat 5596568646988, Int.ofNat 1415754702847, Int.negSucc 3564436567125, Int.ofNat 1127279916896, Int.ofNat 1346777897804, Int.negSucc 1224068496910, Int.negSucc 215538979615,
    Int.ofNat 966861005179, Int.negSucc 272676296216, Int.negSucc 776679209547, Int.ofNat 951768354729, Int.negSucc 148891670508, Int.negSucc 842374662647, Int.ofNat 979005843132, Int.negSucc 285575932412,
    Int.negSucc 590521213029, Int.ofNat 857503678077, Int.negSucc 345935734574, Int.negSucc 282384076720, Int.ofNat 601871336457, Int.negSucc 324322129863, Int.negSucc 97223113679, Int.ofNat 293794372719,
    Int.negSucc 283624270965, Int.ofNat 46995291208, Int.ofNat 136677297172, Int.negSucc 203842068773, Int.ofNat 201496988867, Int.ofNat 103173818053, Int.negSucc 291861173567, Int.ofNat 142792511558,
    Int.ofNat 173731572058, Int.negSucc 329606155361, Int.negSucc 26481861824, Int.ofNat 414368423152, Int.ofNat 11272085311, Int.negSucc 371739895888, Int.negSucc 68013578919, Int.ofNat 300763860221,
    Int.ofNat 200059631370, Int.negSucc 141759852429, Int.negSucc 261448042620, Int.negSucc 34330493719, Int.ofNat 243524817665, Int.ofNat 282518821083, Int.ofNat 121548839351, Int.negSucc 60194674718,
    Int.negSucc 160236990661, Int.negSucc 162893259400, Int.negSucc 117221134470, Int.negSucc 68394377421, Int.negSucc 32924142452, Int.negSucc 13966401661, Int.negSucc 5069171569, Int.negSucc 1670966714
],
  [
    Int.negSucc 143255073560486643, Int.ofNat 261965392850754373, Int.negSucc 195561445989647898, Int.ofNat 106319314821275981, Int.negSucc 18173471824885786, Int.negSucc 48238352527583878, Int.ofNat 81830521460613857, Int.negSucc 83133263771846284,
    Int.ofNat 61888017769793112, Int.negSucc 31786853163990356, Int.ofNat 4921586441164080, Int.ofNat 11818080719758051, Int.negSucc 17430330166891776, Int.ofNat 15067671533919560, Int.negSucc 9297727442530447, Int.ofNat 3812698981947864,
    Int.negSucc 394791402151384, Int.negSucc 893443917256963, Int.ofNat 874280372178237, Int.negSucc 433510944969450, Int.ofNat 87908252105686, Int.ofNat 38976209145151, Int.negSucc 31949372588817, Int.negSucc 1019502137721,
    Int.ofNat 11543215888727, Int.negSucc 3749062315290, Int.negSucc 4162676414842, Int.ofNat 4384814946960, Int.negSucc 432210866306, Int.negSucc 1926634479670, Int.ofNat 1336788818664, Int.ofNat 227080438380,
    Int.negSucc 534191537521, Int.negSucc 319622659383, Int.ofNat 1010734149878, Int.negSucc 550397673348, Int.negSucc 701670457489, Int.ofNat 1427415680487, Int.negSucc 992235446440, Int.negSucc 335967518491,
    Int.ofNat 1319741261462, Int.negSucc 1146232463480, Int.ofNat 103347514805, Int.ofNat 967327632242, Int.negSucc 1031853224289, Int.ofNat 267562868848, Int.ofNat 613590901298, Int.negSucc 840286067008,
    Int.ofNat 226472870638, Int.ofNat 444830587645, Int.negSucc 588925766951, Int.ofNat 130887467797, Int.ofNat 439404128194, Int.negSucc 331850175168, Int.negSucc 106447567042, Int.ofNat 302465713501,
    Int.negSucc 84678105498, Int.negSucc 255951608363, Int.ofNat 108078063788, Int.ofNat 290882754151, Int.negSucc 6020814593, Int.negSucc 305760446680, Int.negSucc 91653205273, Int.ofNat 300012430667,
    Int.ofNat 216609613238, Int.negSucc 172432768856, Int.negSucc 264895086619, Int.negSucc 4044857695, Int.ofNat 247968410578, Int.ofNat 275922316997, Int.ofNat 115174558195, Int.negSucc 72121811158,
    Int.negSucc 162496304138, Int.negSucc 160931867295, Int.negSucc 115159537366, Int.negSucc 65260287453, Int.negSucc 31685018512, Int.negSucc 13013829144, Int.negSucc 4784649644, Int.negSucc 1524579239
],
  [
    Int.ofNat 36799753433618218, Int.negSucc 54372192596995408, Int.ofNat 4095610088813893, Int.ofNat 58251934623301603, Int.negSucc 110245344484254709, Int.ofNat 135121782308717291, Int.negSucc 127708793511382320, Int.ofNat 94850683307642718,
    Int.negSucc 50838526406626214, Int.ofNat 10607769356486976, Int.ofNat 15939688108951497, Int.negSucc 26267579765538170, Int.ofNat 23972924013751089, Int.negSucc 15456168023205611, Int.ofNat 6539756950481665, Int.negSucc 517364364412463,
    Int.negSucc 2010480752697939, Int.ofNat 2110802053062096, Int.negSucc 1242473090546691, Int.ofNat 419832175099079, Int.negSucc 5370923333948, Int.negSucc 76853485249069, Int.ofNat 29469596048792, Int.ofNat 11668308654670,
    Int.negSucc 14540710973891, Int.ofNat 1042635353717, Int.ofNat 6262551280071, Int.negSucc 3632672131945, Int.negSucc 1314364519950, Int.ofNat 2746002159611, Int.negSucc 769440034217, Int.negSucc 1115427851540,
    Int.ofNat 1065029257696, Int.ofNat 302728489133, Int.negSucc 1134589131772, Int.ofNat 578826088876, Int.ofNat 584559415106, Int.negSucc 1203341454122, Int.ofNat 623329060936, Int.ofNat 446475439012,
    Int.negSucc 1031048698243, Int.ofNat 675552293612, Int.ofNat 229699488067, Int.negSucc 710562761367, Int.ofNat 548082865459, Int.ofNat 67418303125, Int.negSucc 432250554259, Int.ofNat 292503893047,
    Int.negSucc 25657897044, Int.negSucc 174998197123, Int.ofNat 134112243716, Int.negSucc 29311665733, Int.ofNat 77397311040, Int.ofNat 65856963575, Int.negSucc 190695217969, Int.ofNat 101434657280,
    Int.ofNat 128146269868, Int.negSucc 286108440765, Int.negSucc 593577715, Int.ofNat 401277713471, Int.negSucc 23332357817, Int.negSucc 385687805368, Int.negSucc 23423209551, Int.ofNat 331536463294,
    Int.ofNat 161376267597, Int.negSucc 181182385650, Int.negSucc 246027280094, Int.ofNat 3725435984, Int.ofNat 262938236231, Int.ofNat 273568113856, Int.ofNat 96472901432, Int.negSucc 79907418905,
    Int.negSucc 166063949146, Int.negSucc 159743504423, Int.negSucc 110725727171, Int.negSucc 62813478936, Int.negSucc 29530454092, Int.negSucc 12207770935, Int.negSucc 4347841983, Int.negSucc 1393848140
],
  [
    Int.ofNat 70926671337902384, Int.negSucc 150578895890868698, Int.ofNat 171194386700637995, Int.negSucc 189950212437873530, Int.ofNat 192094196916367845, Int.negSucc 169408714511094164, Int.ofNat 124175243792534885, Int.negSucc 67787726376698703,
    Int.ofNat 15191174853308888, Int.ofNat 21654940931570273, Int.negSucc 38019518840053875, Int.ofNat 36748172067877610, Int.negSucc 25337322591439144, Int.ofNat 11823726704909512, Int.negSucc 1653818998823870, Int.negSucc 3352984218431315,
    Int.ofNat 4165219398119866, Int.negSucc 2873756513736805, Int.ofNat 1275737271819115, Int.negSucc 255790137058595, Int.negSucc 105992990835134, Int.ofNat 100344440196193, Int.negSucc 13744550987314, Int.negSucc 24774533435969,
    Int.ofNat 14663757129627, Int.ofNat 4116841640519, Int.negSucc 9016843890167, Int.ofNat 3041326496743, Int.ofNat 2702466511053, Int.negSucc 2950325288373, Int.ofNat 268322009108, Int.ofNat 1299787491552,
    Int.negSucc 390475977736, Int.negSucc 1174349444026, Int.ofNat 1398337693936, Int.negSucc 29329081819, Int.negSucc 1561897081593, Int.ofNat 1764304838583, Int.negSucc 518264310138, Int.negSucc 1127832671523,
    Int.ofNat 1719330701732, Int.negSucc 867703949318, Int.negSucc 502015445978, Int.ofNat 1341736100271, Int.negSucc 917910016975, Int.negSucc 130412173822, Int.ofNat 886535806792, Int.negSucc 811385449508,
    Int.ofNat 7422163122, Int.ofNat 623085227711, Int.negSucc 591080048688, Int.ofNat 29225987342, Int.ofNat 540719764353, Int.negSucc 371138122274, Int.negSucc 156015237259, Int.ofNat 385986627071,
    Int.negSucc 127422642126, Int.negSucc 301732730959, Int.ofNat 202862892261, Int.ofNat 293540125286, Int.negSucc 103005228717, Int.negSucc 297438201542, Int.negSucc 16184519962, Int.ofNat 309345345278,
    Int.ofNat 169686527937, Int.negSucc 206515522300, Int.negSucc 250499085569, Int.ofNat 41693430556, Int.ofNat 272801572069, Int.ofNat 260287042295, Int.ofNat 85014706943, Int.negSucc 93936410681,
    Int.negSucc 169365079309, Int.negSucc 156181421985, Int.negSucc 107314451452, Int.negSucc 58810986111, Int.negSucc 27667841224, Int.negSucc 11085709737, Int.negSucc 3946306676, Int.negSucc 1231373092
]
]

private def c2_LHA_4_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 123339357360809772, Int.ofNat 245380964451180739, Int.negSucc 238585170738748797, Int.ofNat 219686031502616376, Int.negSucc 183342707765180001, Int.ofNat 130158370266967230, Int.negSucc 68118114165004876, Int.ofNat 9859257913919788,
    Int.ofNat 32649162598654647, Int.negSucc 53033411068964048, Int.ofNat 52517703738202749, Int.negSucc 38322784794301746, Int.ofNat 19768374422291624, Int.negSucc 4342823699997480, Int.negSucc 4441270714136402, Int.ofNat 6901726746610175,
    Int.negSucc 5509575695161134, Int.ofNat 2957242961327244, Int.negSucc 950103233320313, Int.negSucc 14116594136527, Int.ofNat 206812735421750, Int.negSucc 94784091743146, Int.negSucc 14114444622647, Int.ofNat 35737032553880,
    Int.negSucc 10244475793660, Int.negSucc 10240408477634, Int.ofNat 9886693425454, Int.negSucc 219927970259, Int.negSucc 5021893426708, Int.ofNat 3192157327386, Int.ofNat 788818514792, Int.negSucc 2062265144557,
    Int.ofNat 524366392247, Int.ofNat 1257831559414, Int.negSucc 1212173531819, Int.negSucc 373274944648, Int.ofNat 1595848084994, Int.negSucc 1309341141926, Int.negSucc 242431959976, Int.ofNat 1485234727918,
    Int.negSucc 1349977787247, Int.ofNat 117340163592, Int.ofNat 1090894475560, Int.negSucc 1125325640582, Int.ofNat 254883274729, Int.ofNat 677257778942, Int.negSucc 799159769663, Int.ofNat 157221448670,
    Int.ofNat 383773122281, Int.negSucc 434664408426, Int.ofNat 55817700132, Int.ofNat 244326752779, Int.negSucc 76361973779, Int.negSucc 25314384751, Int.negSucc 25666687321, Int.ofNat 51058256442,
    Int.ofNat 38043121594, Int.negSucc 205264422780, Int.ofNat 45985621762, Int.ofNat 355219683550, Int.negSucc 70725513841, Int.negSucc 382631174910, Int.ofNat 37243423168, Int.ofNat 360472846604,
    Int.ofNat 103760584377, Int.negSucc 230153519076, Int.negSucc 216329179159, Int.ofNat 58453309563, Int.ofNat 283663343612, Int.ofNat 255368292979, Int.ofNat 60901820004, Int.negSucc 105243841112,
    Int.negSucc 171655458948, Int.negSucc 153903591751, Int.negSucc 101494953431, Int.negSucc 55354123648, Int.negSucc 25194595182, Int.negSucc 10036080771, Int.negSucc 3482283578, Int.negSucc 1071992575
],
  [
    Int.ofNat 104178281131178150, Int.negSucc 201443892944208777, Int.ofNat 180134019618646560, Int.negSucc 143857299965022214, Int.ofNat 94566569307251604, Int.negSucc 38543777737628431, Int.negSucc 14243115949018261, Int.ofNat 53346710050964189,
    Int.negSucc 71968766276514556, Int.ofNat 69690866700994224, Int.negSucc 52302032140324653, Int.ofNat 28926032882867392, Int.negSucc 8110024860735528, Int.negSucc 5119293362310971, Int.ofNat 10051543557181623, Int.negSucc 9085442959291298,
    Int.ofNat 5625252600621855, Int.negSucc 2326176280898255, Int.ofNat 370343095753588, Int.ofNat 289835587058753, Int.negSucc 247636650337375, Int.ofNat 49948666627762, Int.ofNat 49111138633227, Int.negSucc 39918058719417,
    Int.ofNat 348825331701, Int.ofNat 16963762146002, Int.negSucc 9420553970022, Int.negSucc 2736655415392, Int.ofNat 6222811738101, Int.negSucc 2096772164361, Int.negSucc 2016240725499, Int.ofNat 2042339074117,
    Int.ofNat 620063410284, Int.negSucc 2277815462385, Int.ofNat 1246221024474, Int.ofNat 1137365834510, Int.negSucc 2508263314067, Int.ofNat 1592393072982, Int.ofNat 552716652036, Int.negSucc 2077934072588,
    Int.ofNat 1769502822095, Int.negSucc 98765636884, Int.negSucc 1313861670139, Int.ofNat 1523488090335, Int.negSucc 456747673264, Int.negSucc 710467482015, Int.ofNat 1062876182489, Int.negSucc 561811214376,
    Int.negSucc 333678619757, Int.ofNat 749228743704, Int.negSucc 461830204931, Int.negSucc 134585336796, Int.ofNat 601614531952, Int.negSucc 350233800958, Int.negSucc 224190022225, Int.ofNat 449907461564,
    Int.negSucc 152198427088, Int.negSucc 346555771613, Int.ofNat 304835315101, Int.ofNat 290689528998, Int.negSucc 225387534145, Int.negSucc 276025246990, Int.ofNat 89739774326, Int.ofNat 307613418132,
    Int.ofNat 95883422149, Int.negSucc 240650874303, Int.negSucc 218277259612, Int.ofNat 100991477138, Int.ofNat 297426413530, Int.ofNat 233101719647, Int.ofNat 43859360875, Int.negSucc 119575963516,
    Int.negSucc 175043122612, Int.negSucc 148271357715, Int.negSucc 96664578866, Int.negSucc 50742569591, Int.negSucc 22869304817, Int.negSucc 8871165982, Int.negSucc 3019521317, Int.negSucc 916581379
],
  [
    Int.negSucc 38993896372882344, Int.ofNat 70675342947518635, Int.negSucc 49524104080799811, Int.ofNat 17267364930109071, Int.ofNat 20795318250034687, Int.negSucc 57011505978793060, Int.ofNat 83102094145647289, Int.negSucc 92973116503649717,
    Int.ofNat 85208214180992279, Int.negSucc 63764100245195138, Int.ofNat 36332821612610307, Int.negSucc 11166575828881222, Int.negSucc 6008384541049806, Int.ofNat 13534670846005721, Int.negSucc 13357322044681157, Int.ofNat 9184782525285439,
    Int.negSucc 4470778879728753, Int.ofNat 1195969327559463, Int.ofNat 253102153374305, Int.negSucc 458762617186254, Int.ofNat 200279310546179, Int.ofNat 23277759415535, Int.negSucc 76289197124672, Int.ofNat 30857368654182,
    Int.ofNat 14361127730665, Int.negSucc 21358353322453, Int.ofNat 5411141502912, Int.ofNat 7486703909138, Int.negSucc 7460687596834, Int.ofNat 900137270771, Int.ofNat 3227053085440, Int.negSucc 2014111033574,
    Int.negSucc 1109950134436, Int.ofNat 2182685355756, Int.negSucc 391407819990, Int.negSucc 2051075348627, Int.ofNat 2486597900906, Int.negSucc 657920204805, Int.negSucc 1764498194961, Int.ofNat 2548542306154,
    Int.negSucc 1144739347441, Int.negSucc 986903980125, Int.ofNat 2081880619793, Int.negSucc 1243843640811, Int.negSucc 427221609590, Int.ofNat 1431045025952, Int.negSucc 1022319528740, Int.negSucc 213310611544,
    Int.ofNat 911690542269, Int.negSucc 633812083742, Int.negSucc 155136197154, Int.ofNat 598514344594, Int.negSucc 215025445309, Int.negSucc 195335282229, Int.ofNat 200582562711, Int.ofNat 8335324018,
    Int.negSucc 111447005699, Int.negSucc 79284629090, Int.ofNat 121527711861, Int.ofNat 254354916420, Int.negSucc 128878271231, Int.negSucc 339994036941, Int.ofNat 109353238586, Int.ofNat 370570751633,
    Int.ofNat 27297635726, Int.negSucc 278821784956, Int.negSucc 166177197315, Int.ofNat 128363985233, Int.ofNat 298737139049, Int.ofNat 223205772267, Int.ofNat 15613426496, Int.negSucc 133363806411,
    Int.negSucc 174693696150, Int.negSucc 144349149500, Int.negSucc 89643013073, Int.negSucc 46461803525, Int.negSucc 20309706113, Int.negSucc 7698884056, Int.negSucc 2584780944, Int.negSucc 753004181
],
  [
    Int.negSucc 28146309615360051, Int.ofNat 60581962724389045, Int.negSucc 72324554218308776, Int.ofNat 88219380990158380, Int.negSucc 103211307252656382, Int.ofNat 111605509068447795, Int.negSucc 108872293170450802, Int.ofNat 93516529864080056,
    Int.negSucc 68021263853447107, Int.ofNat 38166506414705039, Int.negSucc 10871740211288368, Int.negSucc 8431740578330245, Int.ofNat 17612659391133356, Int.negSucc 18038769846514761, Int.ofNat 13283454294600255, Int.negSucc 7212388927166674,
    Int.ofNat 2473780050949388, Int.ofNat 18827666115851, Int.negSucc 681415426971411, Int.ofNat 443697965906527, Int.negSucc 71935786503216, Int.negSucc 99935626083992, Int.ofNat 82396886537419, Int.negSucc 8644696254654,
    Int.negSucc 29228377143443, Int.ofNat 21017511674058, Int.ofNat 1197009070072, Int.negSucc 11052294495983, Int.ofNat 6256849943448, Int.ofNat 1976376436951, Int.negSucc 4419270010812, Int.ofNat 1135584887896,
    Int.ofNat 2616990061674, Int.negSucc 2811359368653, Int.negSucc 140718727739, Int.ofNat 2861514473389, Int.negSucc 2872209671930, Int.ofNat 338966262192, Int.ofNat 2230268951652, Int.negSucc 2716840710230,
    Int.ofNat 987850340702, Int.ofNat 1269524938582, Int.negSucc 2063140825080, Int.ofNat 1159605798744, Int.ofNat 487905637318, Int.negSucc 1339567757128, Int.ofNat 918673726971, Int.ofNat 23650045053,
    Int.negSucc 739454300776, Int.ofNat 687961994223, Int.negSucc 121174746289, Int.negSucc 334875356741, Int.ofNat 539171587936, Int.negSucc 218604381692, Int.negSucc 290411369130, Int.ofNat 440695985053,
    Int.negSucc 133699823894, Int.negSucc 363430445466, Int.ofNat 380465594063, Int.ofNat 272973811247, Int.negSucc 351760721670, Int.negSucc 234374432897, Int.ofNat 219006120123, Int.ofNat 283968490104,
    Int.negSucc 7801007981, Int.negSucc 263390433309, Int.negSucc 159153752310, Int.ofNat 168986578858, Int.ofNat 313237053349, Int.ofNat 190729497470, Int.negSucc 7190628913, Int.negSucc 145605268880,
    Int.negSucc 176871578847, Int.negSucc 136420514161, Int.negSucc 83422044756, Int.negSucc 41594508795, Int.negSucc 17736255162, Int.negSucc 6613915362, Int.negSucc 2121621957, Int.negSucc 622600376
],
  [
    Int.ofNat 63502017529784271, Int.negSucc 127560534587459389, Int.ofNat 128423078272428494, Int.negSucc 127398061169958444, Int.ofNat 121604119499781122, Int.negSucc 108594962375473215, Int.ofNat 87610897171059366, Int.negSucc 60404731727887119,
    Int.ofNat 31095819874623708, Int.negSucc 4915767671076274, Int.negSucc 13677594733385796, Int.ofNat 22622283072872751, Int.negSucc 22812163054938001, Int.ofNat 17370232046280328, Int.negSucc 10105834485978753, Int.ofNat 3995914997211563,
    Int.negSucc 389601308815253, Int.negSucc 875353233402998, Int.ofNat 760741570253564, Int.negSucc 252711832867439, Int.negSucc 84683539011485, Int.ofNat 142822790577288, Int.negSucc 56679143160688, Int.negSucc 23183395570247,
    Int.ofNat 39188538428927, Int.negSucc 14029912510014, Int.negSucc 10023043035496, Int.ofNat 13760551455760, Int.negSucc 4028120393256, Int.negSucc 4273831099874, Int.ofNat 4419491259828, Int.ofNat 357226762033,
    Int.negSucc 3406631897534, Int.ofNat 1909392151631, Int.ofNat 1877021337078, Int.negSucc 3971676554427, Int.ofNat 2357983640992, Int.ofNat 1216314136259, Int.negSucc 3647616838536, Int.ofNat 2948187566777,
    Int.ofNat 37347414183, Int.negSucc 2539885147892, Int.ofNat 2744695807490, Int.negSucc 693202337956, Int.negSucc 1506331389938, Int.ofNat 2055997207809, Int.negSucc 844216793033, Int.negSucc 851781353823,
    Int.ofNat 1404700184543, Int.negSucc 617077701627, Int.negSucc 519453862927, Int.ofNat 943611281742, Int.negSucc 263147788616, Int.negSucc 444219860225, Int.ofNat 447260203266, Int.ofNat 679026477,
    Int.negSucc 316340193611, Int.ofNat 82620877633, Int.ofNat 229338932729, Int.ofNat 84945725075, Int.negSucc 193127075540, Int.negSucc 234213938085, Int.ofNat 183557831067, Int.ofNat 339292092947,
    Int.negSucc 62968557741, Int.negSucc 310813094093, Int.negSucc 91161370106, Int.ofNat 207427371501, Int.ofNat 299316074326, Int.ofNat 172922261108, Int.negSucc 36838632347, Int.negSucc 160136409541,
    Int.negSucc 172707615348, Int.negSucc 130352725152, Int.negSucc 75603139370, Int.negSucc 36780141151, Int.negSucc 15329158447, Int.negSucc 5450940845, Int.negSucc 1759491859, Int.negSucc 476651185
],
  [
    Int.negSucc 59410351894259646, Int.ofNat 116946052150659702, Int.negSucc 111028568028934263, Int.ofNat 100380142294261933, Int.negSucc 84444717224602286, Int.ofNat 63484615574862544, Int.negSucc 39117228466705905, Int.ofNat 14350186276370798,
    Int.ofNat 7073167733520318, Int.negSucc 21855065435251174, Int.ofNat 28339895108806181, Int.negSucc 27121089676080711, Int.ofNat 20720858236059329, Int.negSucc 12498160244394045, Int.ofNat 5346087275582632, Int.negSucc 809235474651677,
    Int.negSucc 1045792586536865, Int.ofNat 1113826853471644, Int.negSucc 503330332469056, Int.negSucc 20022819241956, Int.ofNat 198307772298262, Int.negSucc 128652853604472, Int.ofNat 6188145226863, Int.ofNat 51049425528747,
    Int.negSucc 36738397880449, Int.ofNat 269202985523, Int.ofNat 18191884756736, Int.negSucc 12565682669164, Int.negSucc 895726684911, Int.ofNat 7255784529924, Int.negSucc 3885180294725, Int.negSucc 2247914208382,
    Int.ofNat 4310818934124, Int.negSucc 1292296341625, Int.negSucc 2989299495347, Int.ofNat 4180332836588, Int.negSucc 1570862165710, Int.negSucc 2266295646386, Int.ofNat 3901710881346, Int.negSucc 2206733427883,
    Int.negSucc 981268640986, Int.ofNat 2936789458914, Int.negSucc 2180534938235, Int.negSucc 82963153937, Int.ofNat 1811284929853, Int.negSucc 1677516146623, Int.ofNat 215159180842, Int.ofNat 931368456077,
    Int.negSucc 1030500047837, Int.ofNat 286917263695, Int.ofNat 444354584965, Int.negSucc 485159699608, Int.ofNat 262695948646, Int.ofNat 48006126941, Int.negSucc 307891061639, Int.ofNat 296357924285,
    Int.negSucc 53378425985, Int.negSucc 310678358820, Int.ofNat 382900331537, Int.ofNat 225191116747, Int.negSucc 441221218404, Int.negSucc 166309085789, Int.ofNat 348656489472, Int.ofNat 228375492671,
    Int.negSucc 135112262414, Int.negSucc 260322724233, Int.negSucc 66580243544, Int.ofNat 236193563251, Int.ofNat 309259040880, Int.ofNat 131240718638, Int.negSucc 64640146953, Int.negSucc 167608810515,
    Int.negSucc 172204389591, Int.negSucc 120323054554, Int.negSucc 68209166490, Int.negSucc 32070575863, Int.negSucc 12755151008, Int.negSucc 4543001459, Int.negSucc 1349745460, Int.negSucc 380666362
],
  [
    Int.ofNat 30821666461262167, Int.negSucc 59225248038080143, Int.ofNat 52059326884524793, Int.negSucc 40503700886886470, Int.ofNat 25411707638663543, Int.negSucc 8342189482965958, Int.negSucc 8442413041925095, Int.ofNat 22332997080161405,
    Int.negSucc 31060476629567258, Int.ofNat 33464317797313001, Int.negSucc 29969808172297769, Int.ofNat 22480107829211381, Int.negSucc 13674657670605918, Int.ofNat 6023685583534840, Int.negSucc 987934664344219, Int.negSucc 1247755330028399,
    Int.ofNat 1463653957231395, Int.negSucc 779279289776067, Int.ofNat 81276475079028, Int.ofNat 238548808324566, Int.negSucc 213424078972125, Int.ofNat 58129235972016, Int.ofNat 50882500888149, Int.negSucc 63156956745675,
    Int.ofNat 21272109084993, Int.ofNat 15826258610997, Int.negSucc 22171507012242, Int.ofNat 7819035513443, Int.ofNat 5950253830649, Int.negSucc 7792157205035, Int.ofNat 1148396681897, Int.ofNat 4665133421955,
    Int.negSucc 4148821100602, Int.negSucc 945473070301, Int.ofNat 5076338949637, Int.negSucc 4571960404541, Int.ofNat 134833324659, Int.ofNat 4106830568730, Int.negSucc 4795783010473, Int.ofNat 1724564732307,
    Int.ofNat 2297479409716, Int.negSucc 3890293469080, Int.ofNat 2339160738012, Int.ofNat 761556823597, Int.negSucc 2649768566431, Int.ofNat 2059223376855, Int.negSucc 42032241255, Int.negSucc 1604204923318,
    Int.ofNat 1561567254120, Int.negSucc 226598882587, Int.negSucc 957813167566, Int.ofNat 1099310250274, Int.negSucc 136707168363, Int.negSucc 714108297788, Int.ofNat 619754949785, Int.ofNat 57082042400,
    Int.negSucc 532324941534, Int.ofNat 242331475111, Int.ofNat 356692919045, Int.negSucc 141590695512, Int.negSucc 253529230978, Int.negSucc 53069090391, Int.ofNat 244780855908, Int.ofNat 244336633185,
    Int.negSucc 154296867278, Int.negSucc 303891151966, Int.ofNat 7960168798, Int.ofNat 282862206074, Int.ofNat 276104439164, Int.ofNat 102957555838, Int.negSucc 91496811239, Int.negSucc 180392842693,
    Int.negSucc 163630066942, Int.negSucc 111873714085, Int.negSucc 60210164585, Int.negSucc 27112473990, Int.negSucc 10704904113, Int.negSucc 3509620850, Int.negSucc 1082780182, Int.negSucc 266816240
],
  [
    Int.negSucc 1322500177373, Int.negSucc 1643695853692301, Int.ofNat 6351327854535362, Int.negSucc 13416911000788385, Int.ofNat 21666782243019046, Int.negSucc 29544546340459311, Int.ofNat 35355189557113475, Int.negSucc 37671285304808838,
    Int.ofNat 35792813014937567, Int.negSucc 30061733641143483, Int.ofNat 21836564506570280, Int.negSucc 13069931245836111, Int.ofNat 5635754476318236, Int.negSucc 705183507171241, Int.negSucc 1543563722233341, Int.ofNat 1772519584468301,
    Int.negSucc 1017554818754462, Int.ofNat 180922604934607, Int.ofNat 268425062646940, Int.negSucc 300801936937093, Int.ofNat 126555612376980, Int.ofNat 35048471145911, Int.negSucc 86049205238644, Int.ofNat 49315404341780,
    Int.ofNat 5152429789793, Int.negSucc 29286602127980, Int.ofNat 19797003567345, Int.ofNat 515650878469, Int.negSucc 10742325351250, Int.ofNat 7053376133393, Int.ofNat 1813080101378, Int.negSucc 5946345900282,
    Int.ofNat 2781393043982, Int.ofNat 3101234928791, Int.negSucc 5857021810113, Int.ofNat 3149149931873, Int.ofNat 2119574895160, Int.negSucc 5380822037297, Int.ofNat 4128318081591, Int.ofNat 242612022864,
    Int.negSucc 3803915596001, Int.ofNat 3951442276626, Int.negSucc 976411225043, Int.negSucc 2164050249202, Int.ofNat 2962230342406, Int.negSucc 1237130407014, Int.negSucc 1101042963766, Int.ofNat 1877538444434,
    Int.negSucc 917978027782, Int.negSucc 513611570276, Int.ofNat 1095188158271, Int.negSucc 442100112214, Int.negSucc 263807908190, Int.ofNat 402798105047, Int.negSucc 210976980916, Int.negSucc 18718668764,
    Int.ofNat 82147502176, Int.negSucc 144588728247, Int.ofNat 267125675350, Int.ofNat 128968370391, Int.negSucc 436988702194, Int.negSucc 69532887617, Int.ofNat 435777025842, Int.ofNat 136166017981,
    Int.negSucc 263905755691, Int.negSucc 217148669936, Int.ofNat 57926942103, Int.ofNat 288105526716, Int.ofNat 274264736500, Int.ofNat 56266162892, Int.negSucc 121931258459, Int.negSucc 180771669577,
    Int.negSucc 159126160210, Int.negSucc 100456295586, Int.negSucc 52109596061, Int.negSucc 22964548452, Int.negSucc 8374488368, Int.negSucc 2832415929, Int.negSucc 762481621, Int.negSucc 205547273
]
]

private def c2_LHA_4_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 17955805153226563, Int.ofNat 36435987150519546, Int.negSucc 37816233692954639, Int.ofNat 39502759081344744, Int.negSucc 40685421124899827, Int.ofNat 40469162067927609, Int.negSucc 38123230750567258, Int.ofNat 33349775616460663,
    Int.negSucc 26472622418282454, Int.ofNat 18435287537719395, Int.negSucc 10559066696102179, Int.ofNat 4122039947872358, Int.ofNat 68985641205415, Int.negSucc 1918652084105130, Int.ofNat 1981324732751081, Int.negSucc 1143724086738706,
    Int.ofNat 224455992620317, Int.ofNat 306846772551656, Int.negSucc 383580441961355, Int.ofNat 198221694073157, Int.ofNat 9735685386403, Int.negSucc 103938352762482, Int.ofNat 81826688890198, Int.negSucc 14714628297231,
    Int.negSucc 30237481246892, Int.ofNat 32163910571571, Int.negSucc 9440389367659, Int.negSucc 9819571061596, Int.ofNat 12284641737650, Int.negSucc 2815185211668, Int.negSucc 6084889527137, Int.ofNat 6641925627052,
    Int.negSucc 374913683403, Int.negSucc 5893172735033, Int.ofNat 6580011402762, Int.negSucc 1729749666693, Int.negSucc 4212694537717, Int.ofNat 6357623949537, Int.negSucc 3469614182058, Int.negSucc 1614609625593,
    Int.ofNat 4778829550784, Int.negSucc 3788313915982, Int.ofNat 245184010332, Int.ofNat 2799904014711, Int.negSucc 3080250736544, Int.ofNat 927464288990, Int.ofNat 1322216288590, Int.negSucc 2044506136875,
    Int.ofNat 1025096865192, Int.ofNat 562883288014, Int.negSucc 1241026699748, Int.ofNat 839200484965, Int.ofNat 196410733692, Int.negSucc 867404004719, Int.ofNat 583603943905, Int.ofNat 185121419855,
    Int.negSucc 660809411240, Int.ofNat 330924001701, Int.ofNat 461880081441, Int.negSucc 370769949003, Int.negSucc 291515734881, Int.ofNat 185274101242, Int.ofNat 273103172700, Int.ofNat 76499522065,
    Int.negSucc 225190814839, Int.negSucc 235393442668, Int.ofNat 121511480136, Int.ofNat 334640992237, Int.ofNat 222154768923, Int.ofNat 16802369922, Int.negSucc 141007992597, Int.negSucc 188819430846,
    Int.negSucc 146488926103, Int.negSucc 89867544875, Int.negSucc 44664274536, Int.negSucc 18307433279, Int.negSucc 6809892921, Int.negSucc 2013976263, Int.negSucc 590731734, Int.negSucc 128576186
],
  [
    Int.ofNat 20490258534122365, Int.negSucc 40727908644356187, Int.ofNat 39881943814356387, Int.negSucc 38209979270451809, Int.ofNat 35424400010711354, Int.negSucc 31316910139157745, Int.ofNat 25902021403117061, Int.negSucc 19518482404196815,
    Int.ofNat 12828387047741941, Int.negSucc 6683484697114027, Int.ofNat 1881825481065047, Int.ofNat 1094095663748411, Int.negSucc 2239996852352191, Int.ofNat 2006331835588286, Int.negSucc 1094136030887014, Int.ofNat 168312078944031,
    Int.ofNat 370227326760644, Int.negSucc 454197636703045, Int.ofNat 256016984112974, Int.negSucc 13095777362922, Int.negSucc 118344906133739, Int.ofNat 113738898592114, Int.negSucc 38968830483809, Int.negSucc 26442924190681,
    Int.ofNat 44016481379721, Int.negSucc 23281270295247, Int.negSucc 4337485064682, Int.ofNat 15997773154618, Int.negSucc 9555187793333, Int.negSucc 2630711555304, Int.ofNat 8338858836639, Int.negSucc 4354558410543,
    Int.negSucc 3693468765356, Int.ofNat 7966992730113, Int.negSucc 5259253021916, Int.negSucc 1744593580670, Int.ofNat 6968928977191, Int.negSucc 6530135130098, Int.ofNat 1307415202256, Int.ofNat 4329793354407,
    Int.negSucc 5910999471669, Int.ofNat 2935147772448, Int.ofNat 1745727632639, Int.negSucc 4234755783399, Int.ofNat 2964198931915, Int.ofNat 293653417314, Int.negSucc 2615685696208, Int.ofNat 2264900911310,
    Int.negSucc 155475971830, Int.negSucc 1514109536781, Int.ofNat 1492372745672, Int.negSucc 75902279493, Int.negSucc 927381604148, Int.ofNat 694243199817, Int.ofNat 47242495044, Int.negSucc 456781396659,
    Int.ofNat 223425955072, Int.ofNat 147089197794, Int.ofNat 22300620178, Int.negSucc 26010514474, Int.negSucc 287773344256, Int.ofNat 49783619460, Int.ofNat 424077561186, Int.ofNat 14057784185,
    Int.negSucc 353145964869, Int.negSucc 125652582561, Int.ofNat 198377814804, Int.ofNat 307068009672, Int.ofNat 201023117433, Int.negSucc 27441127645, Int.negSucc 169764366639, Int.negSucc 180991623596,
    Int.negSucc 137286783030, Int.negSucc 78226150074, Int.negSucc 36555400206, Int.negSucc 15025375895, Int.negSucc 4916359763, Int.negSucc 1570997727, Int.negSucc 372120293, Int.negSucc 95414726
],
  [
    Int.negSucc 13836367724569657, Int.ofNat 27176530573670560, Int.negSucc 25684695806447272, Int.ofNat 23204627369412035, Int.negSucc 19800216602083104, Int.ofNat 15647534002284292, Int.negSucc 11073245520355421, Int.ofNat 6544645085494341,
    Int.negSucc 2594116757790431, Int.negSucc 313491669363389, Int.ofNat 1925445594184886, Int.negSucc 2293988501884562, Int.ofNat 1762226187663794, Int.negSucc 837045799206335, Int.negSucc 991219959549, Int.ofNat 460850707831989,
    Int.negSucc 503739402413035, Int.ofNat 284535679696183, Int.negSucc 20591402819350, Int.negSucc 133630366249669, Int.ofNat 142167377129926, Int.negSucc 63098570006034, Int.negSucc 19113546915161, Int.ofNat 52903398560761,
    Int.negSucc 37431205622241, Int.ofNat 3821978026408, Int.ofNat 17666043787447, Int.negSucc 16710700098340, Int.ofNat 2874399285815, Int.ofNat 8474070420743, Int.negSucc 8916420956181, Int.ofNat 826516873446,
    Int.ofNat 7154993285326, Int.negSucc 8451665091676, Int.ofNat 2677618862536, Int.ofNat 4827327756614, Int.negSucc 8085080387699, Int.ofNat 5053935890611, Int.ofNat 1348531041860, Int.negSucc 5860888601701,
    Int.ofNat 5443183805674, Int.negSucc 1069180271055, Int.negSucc 3196835681751, Int.ofNat 4220631925276, Int.negSucc 1868020014074, Int.negSucc 1367784378209, Int.ofNat 2639095945031, Int.negSucc 1584485972094,
    Int.negSucc 339724913515, Int.ofNat 1475002141070, Int.negSucc 1037561515440, Int.ofNat 41747420965, Int.ofNat 634283492772, Int.negSucc 718261704419, Int.ofNat 234077775943, Int.ofNat 341458728719,
    Int.negSucc 568932338638, Int.ofNat 271177415346, Int.ofNat 471511962796, Int.negSucc 501931209979, Int.negSucc 278981840077, Int.ofNat 414852674684, Int.ofNat 248114190217, Int.negSucc 142097534330,
    Int.negSucc 248344059917, Int.negSucc 94151646061, Int.ofNat 228628595069, Int.ofNat 338921267179, Int.ofNat 136738390836, Int.negSucc 75165935714, Int.negSucc 176721112112, Int.negSucc 181523666934,
    Int.negSucc 122021958660, Int.negSucc 66336941561, Int.negSucc 30339881079, Int.negSucc 11082359807, Int.negSucc 3865644392, Int.negSucc 1001579811, Int.negSucc 277996969, Int.negSucc 51252114
],
  [
    Int.ofNat 5827053478772555, Int.negSucc 11272870918571910, Int.ofNat 10160760478628065, Int.negSucc 8417046216986202, Int.ofNat 6215278519214109, Int.negSucc 3804403507250972, Int.ofNat 1488695229632857, Int.ofNat 418833384302775,
    Int.negSucc 1668197991371617, Int.ofNat 2146038912268841, Int.negSucc 1921502213632345, Int.ofNat 1232821744543825, Int.negSucc 410096557116878, Int.negSucc 241994264802869, Int.ofNat 549016888067908, Int.negSucc 511089498576912,
    Int.ofNat 266538910235650, Int.ofNat 610309676974, Int.negSucc 156279006336210, Int.ofNat 166262944806684, Int.negSucc 82303650681780, Int.negSucc 12544710186133, Int.ofNat 60204507059931, Int.negSucc 51464017379893,
    Int.ofNat 14461850428997, Int.ofNat 15988033276862, Int.negSucc 22276848572572, Int.ofNat 9387995184346, Int.ofNat 6299871962209, Int.negSucc 11772409895246, Int.ofNat 5407554696268, Int.ofNat 5100838373925,
    Int.negSucc 10571520705549, Int.ofNat 7188434718938, Int.ofNat 1493594904926, Int.negSucc 8554253111656, Int.ofNat 8834006209258, Int.negSucc 2830382293802, Int.negSucc 4395540800657, Int.ofNat 7609502272302,
    Int.negSucc 4857150502285, Int.negSucc 799906277166, Int.ofNat 4849365773217, Int.negSucc 4614947915492, Int.ofNat 985482696835, Int.ofNat 2507947621693, Int.negSucc 3336421230473, Int.ofNat 1438194773714,
    Int.ofNat 1160723035641, Int.negSucc 2158745042011, Int.ofNat 1204497090058, Int.ofNat 585256383701, Int.negSucc 1405982165408, Int.ofNat 695857068713, Int.ofNat 428588934968, Int.negSucc 839268829463,
    Int.ofNat 280237892419, Int.ofNat 497194316939, Int.negSucc 288342628029, Int.negSucc 220621553253, Int.ofNat 10219426798, Int.ofNat 171097489669, Int.ofNat 269168683416, Int.negSucc 114460765282,
    Int.negSucc 350686375897, Int.ofNat 8288096516, Int.ofNat 320835166952, Int.ofNat 277361032665, Int.ofNat 92030627107, Int.negSucc 107767464054, Int.negSucc 198017030387, Int.negSucc 166330693798,
    Int.negSucc 108520481606, Int.negSucc 55816183536, Int.negSucc 23027774200, Int.negSucc 8793980779, Int.negSucc 2507912627, Int.negSucc 753872977, Int.negSucc 150681285, Int.negSucc 36588783
],
  [
    Int.negSucc 911336911795089, Int.ofNat 1651237195310081, Int.negSucc 1166442691059324, Int.ofNat 453863411250344, Int.ofNat 354471627797386, Int.negSucc 1099604110073362, Int.ofNat 1626018360736411, Int.negSucc 1820195768217348,
    Int.ofNat 1646941497165613, Int.negSucc 1168962441150051, Int.ofNat 535494338146253, Int.ofNat 63047528179184, Int.negSucc 461698627688520, Int.ofNat 581093606884735, Int.negSucc 452548714330853, Int.ofNat 193833708129304,
    Int.ofNat 52239057035024, Int.negSucc 184557110115870, Int.ofNat 180828472158429, Int.negSucc 89494016196838, Int.negSucc 12729506507761, Int.ofNat 68346345727819, Int.negSucc 64030188015251, Int.ofNat 24609129548275,
    Int.ofNat 13567461330611, Int.negSucc 27372155148369, Int.ofNat 17103242296452, Int.ofNat 1753761359631, Int.negSucc 12804481997135, Int.ofNat 10088517400935, Int.ofNat 930101686836, Int.negSucc 10124604618464,
    Int.ofNat 10408758772181, Int.negSucc 2667442019227, Int.negSucc 6696137246394, Int.ofNat 10603911254247, Int.negSucc 6663219991016, Int.negSucc 1462561429355, Int.ofNat 7663215333005, Int.negSucc 7592471802870,
    Int.ofNat 2221106602081, Int.ofNat 3818312662067, Int.negSucc 5976045856351, Int.ofNat 3329014867203, Int.ofNat 1189215166105, Int.negSucc 3800236521284, Int.ofNat 2814636173738, Int.ofNat 78452734161,
    Int.negSucc 2071080137461, Int.ofNat 1895398031107, Int.negSucc 139391894376, Int.negSucc 1085846927909, Int.ofNat 906958257276, Int.negSucc 155952463477, Int.negSucc 382218119538, Int.ofNat 421797201543,
    Int.negSucc 169771408116, Int.ofNat 31878308753, Int.ofNat 308031693169, Int.negSucc 422356672086, Int.negSucc 186646162835, Int.ofNat 525335815087, Int.ofNat 158195347790, Int.negSucc 344323293411,
    Int.negSucc 199709003006, Int.ofNat 103276382426, Int.ofNat 299257580012, Int.ofNat 277012956592, Int.ofNat 28935993168, Int.negSucc 156140536987, Int.negSucc 191030534445, Int.negSucc 157877320897,
    Int.negSucc 92892919297, Int.negSucc 43973627729, Int.negSucc 18465183503, Int.negSucc 5840964854, Int.negSucc 1903362371, Int.negSucc 414358677, Int.negSucc 108394250, Int.negSucc 15852389
],
  [
    Int.negSucc 561750012675882, Int.ofNat 1153039622429680, Int.negSucc 1227495055115743, Int.ofNat 1307226216688737, Int.negSucc 1338222003807304, Int.ofNat 1267531040958080, Int.negSucc 1062928780301683, Int.ofNat 728718221861990,
    Int.negSucc 313556324852360, Int.negSucc 98475464844458, Int.ofNat 411879076092654, Int.negSucc 554737055088272, Int.ofNat 508184881950108, Int.negSucc 317349809829541, Int.ofNat 73704948025153, Int.ofNat 123656807639291,
    Int.negSucc 210415213873577, Int.ofNat 180859288859500, Int.negSucc 81139303278743, Int.negSucc 21723992099317, Int.ofNat 77398723483262, Int.negSucc 73140457934582, Int.ofNat 31528917739197, Int.ofNat 11881678454606,
    Int.negSucc 31431402640852, Int.ofNat 23700359181815, Int.negSucc 2758525504549, Int.negSucc 13286882589894, Int.ofNat 14626702724970, Int.negSucc 3994975959008, Int.negSucc 8464204398825, Int.ofNat 13194812819370,
    Int.negSucc 7757250292584, Int.negSucc 2899750032344, Int.ofNat 10729999184217, Int.negSucc 10536017585262, Int.ofNat 3235305489400, Int.ofNat 5381339232271, Int.negSucc 9152598661642, Int.ofNat 6197668602221,
    Int.ofNat 571354698139, Int.negSucc 5624543324143, Int.ofNat 5748909205387, Int.negSucc 1841456762146, Int.negSucc 2560437926274, Int.ofNat 3970167997406, Int.negSucc 2159854435251, Int.negSucc 685412990948,
    Int.ofNat 2338139396103, Int.negSucc 1735194277268, Int.ofNat 42045099463, Int.ofNat 1222355175445, Int.negSucc 1264837774464, Int.ofNat 245803976707, Int.ofNat 757856623011, Int.negSucc 887042535486,
    Int.ofNat 164434817015, Int.ofNat 732974401759, Int.negSucc 512097190490, Int.negSucc 385181141811, Int.ofNat 367091832946, Int.ofNat 255741535204, Int.negSucc 18378439762, Int.negSucc 208637901985,
    Int.negSucc 217929671794, Int.ofNat 158024468255, Int.ofNat 378869529101, Int.ofNat 193071805328, Int.negSucc 35880744431, Int.negSucc 169403803575, Int.negSucc 199287759447, Int.negSucc 138261155384,
    Int.negSucc 76798982896, Int.negSucc 35688385245, Int.negSucc 12643207317, Int.negSucc 4473299036, Int.negSucc 1066501620, Int.negSucc 300516258, Int.negSucc 47466728, Int.negSucc 10874614
],
  [
    Int.ofNat 305179026436577, Int.negSucc 594172482412829, Int.ofNat 542814430966613, Int.negSucc 449949293403529, Int.ofNat 310677958012580, Int.negSucc 128370889689393, Int.negSucc 79878216803996, Int.ofNat 281881338800572,
    Int.negSucc 435803656011552, Int.ofNat 502450024787970, Int.negSucc 460843508389589, Int.ofNat 320793725811580, Int.negSucc 124530492497378, Int.negSucc 65451632131157, Int.ofNat 190206619137695, Int.negSucc 218224325141593,
    Int.ofNat 158507496155894, Int.negSucc 53790270449511, Int.negSucc 41568641823058, Int.ofNat 88505288820032, Int.negSucc 79041649263170, Int.ofNat 34473108951899, Int.ofNat 11894487357790, Int.negSucc 34857075450994,
    Int.ofNat 29142654682226, Int.negSucc 7165155639336, Int.negSucc 12427654053325, Int.ofNat 17548204299475, Int.negSucc 8174801664745, Int.negSucc 6207636077650, Int.ofNat 14606061940455, Int.negSucc 11907370194268,
    Int.ofNat 957166691960, Int.ofNat 9897302251350, Int.negSucc 13457311348279, Int.ofNat 7892594772603, Int.ofNat 2294338200988, Int.negSucc 9683245662633, Int.ofNat 9827929747731, Int.negSucc 3346614850029,
    Int.negSucc 4289492536999, Int.ofNat 7622469280977, Int.negSucc 5115321520391, Int.negSucc 529724599395, Int.ofNat 4562407796691, Int.negSucc 4380327209276, Int.ofNat 1013554467857, Int.ofNat 2332427613228,
    Int.negSucc 3010438740778, Int.ofNat 1189969758048, Int.ofNat 1191508770985, Int.negSucc 1896882393084, Int.ofNat 692426721178, Int.ofNat 671552054660, Int.negSucc 969733578560, Int.ofNat 305592867296,
    Int.ofNat 450172982579, Int.negSucc 305751692570, Int.negSucc 41142823584, Int.negSucc 89266926723, Int.negSucc 8410966472, Int.ofNat 409079354835, Int.ofNat 14454234199, Int.negSucc 427770121309,
    Int.negSucc 73544363575, Int.ofNat 301385356796, Int.ofNat 302920737935, Int.ofNat 148457166499, Int.negSucc 81452337849, Int.negSucc 207175477974, Int.negSucc 180443528728, Int.negSucc 121730411820,
    Int.negSucc 63214819213, Int.negSucc 25395206256, Int.negSucc 9778770776, Int.negSucc 2570151572, Int.negSucc 780211029, Int.negSucc 133648359, Int.negSucc 32842965, Int.negSucc 3383007
],
  [
    Int.ofNat 112460477316606, Int.negSucc 234954598977444, Int.ofNat 263680439055843, Int.negSucc 306853695915385, Int.ofNat 356171608680497, Int.negSucc 399087689559661, Int.ofNat 419558609463293, Int.negSucc 401764026982685,
    Int.ofNat 335339583772451, Int.negSucc 221799995870764, Int.ofNat 77884254495171, Int.ofNat 65818154794779, Int.negSucc 173641447200061, Int.ofNat 217607343733089, Int.negSucc 190024641862208, Int.ofNat 108282636473118,
    Int.negSucc 8806597849318, Int.negSucc 68509489725638, Int.ofNat 97987379815142, Int.negSucc 78203225320527, Int.ofNat 30157393555054, Int.ofNat 16643970622328, Int.negSucc 39584462792153, Int.ofNat 33847946100006,
    Int.negSucc 10619605566953, Int.negSucc 11813022654882, Int.ofNat 20182464812861, Int.negSucc 12580578510192, Int.negSucc 2879627466569, Int.ofNat 14443995465910, Int.negSucc 15050101622932, Int.ofNat 5307078118059,
    Int.ofNat 7307348325604, Int.negSucc 14306555072300, Int.ofNat 11643125548762, Int.negSucc 1756299225423, Int.negSucc 8108285859819, Int.ofNat 11588902453500, Int.negSucc 7052336863502, Int.negSucc 1387204898134,
    Int.ofNat 7478071249366, Int.negSucc 7366333515566, Int.ofNat 2225358012078, Int.ofNat 3328929952350, Int.negSucc 5304797939500, Int.ofNat 2914437424448, Int.ofNat 973439034771, Int.negSucc 2994536107707,
    Int.ofNat 2292661407848, Int.ofNat 5395359826, Int.negSucc 1525787774334, Int.ofNat 1295811334265, Int.negSucc 289864539838, Int.negSucc 539734483778, Int.ofNat 769927794010, Int.negSucc 392848841488,
    Int.negSucc 128020040323, Int.ofNat 634974513751, Int.negSucc 462646143684, Int.negSucc 407480833237, Int.ofNat 593530270185, Int.ofNat 254235604658, Int.negSucc 334881305126, Int.negSucc 220667143761,
    Int.ofNat 32527929418, Int.ofNat 276756745464, Int.ofNat 332533619128, Int.ofNat 65872577306, Int.negSucc 152390398721, Int.negSucc 198730278394, Int.negSucc 172902058229, Int.negSucc 101928686293,
    Int.negSucc 47210900609, Int.negSucc 19853866641, Int.negSucc 5798836505, Int.negSucc 1897432477, Int.negSucc 354189416, Int.negSucc 93302378, Int.negSucc 10339346, Int.negSucc 2228083
]
]

private def c2_LHA_4_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 154146307836685, Int.ofNat 305633305100062, Int.negSucc 296806741862611, Int.ofNat 279104665519580, Int.negSucc 248832996841664, Int.ofNat 202169510356149, Int.negSucc 137188156546191, Int.ofNat 55836324796837,
    Int.ofNat 34185329416321, Int.negSucc 119199311140556, Int.ofNat 181956646954778, Int.negSucc 206492711975941, Int.ofNat 184944838129622, Int.negSucc 122233195505708, Int.ofNat 37363385635167, Int.ofNat 42719944270681,
    Int.negSucc 92469612383142, Int.ofNat 99193600276159, Int.negSucc 67608819895661, Int.ofNat 17887004857850, Int.ofNat 25282526934925, Int.negSucc 44080161666573, Int.ofNat 35597028752938, Int.negSucc 10850817565180,
    Int.negSucc 13099681311360, Int.ofNat 22999154424121, Int.negSucc 16116366748135, Int.negSucc 349963281936, Int.ofNat 14678568794895, Int.negSucc 18222236607519, Int.ofNat 9892611404648, Int.ofNat 4043332202090,
    Int.negSucc 14508340526560, Int.ofNat 15284550155268, Int.negSucc 6749635263666, Int.negSucc 4979958823560, Int.ofNat 12282157082270, Int.negSucc 10930046765127, Int.ofNat 3034054018681, Int.ofNat 5578359335699,
    Int.negSucc 9024917089905, Int.ofNat 5866514927372, Int.ofNat 443711857256, Int.negSucc 5176656132012, Int.ofNat 5242893367254, Int.negSucc 1632335136828, Int.negSucc 2138163208668, Int.ofNat 3517241784721,
    Int.negSucc 1964820330395, Int.negSucc 620046055074, Int.ofNat 2082263409037, Int.negSucc 1594231991474, Int.negSucc 92469133261, Int.ofNat 1278404660767, Int.negSucc 1058839703627, Int.negSucc 38286467430,
    Int.ofNat 953869353642, Int.negSucc 529658092459, Int.negSucc 443572288407, Int.ofNat 374314170332, Int.ofNat 204258369992, Int.ofNat 53180226475, Int.negSucc 136325238518, Int.negSucc 305108322773,
    Int.ofNat 101786134925, Int.ofNat 415051597814, Int.ofNat 223912526211, Int.negSucc 18522874431, Int.negSucc 168159655187, Int.negSucc 215111247164, Int.negSucc 148006592808, Int.negSucc 80902448759,
    Int.negSucc 37346859993, Int.negSucc 12242785740, Int.negSucc 4322052827, Int.negSucc 884134333, Int.negSucc 249553630, Int.negSucc 29860539, Int.negSucc 6876047, Int.negSucc 373641
],
  [
    Int.negSucc 156200882132, Int.ofNat 5095116076517, Int.negSucc 19196449188291, Int.ofNat 42142130916856, Int.negSucc 72449121280223, Int.ofNat 107498915316463, Int.negSucc 142666294509398, Int.ofNat 171640784715947,
    Int.negSucc 186734678401997, Int.ofNat 180989972764572, Int.negSucc 150389471473463, Int.ofNat 96844532771024, Int.negSucc 29295938793840, Int.negSucc 37146984809942, Int.ofNat 85581801261060, Int.negSucc 103263498417433,
    Int.ofNat 87321424674986, Int.negSucc 46729400403947, Int.negSucc 746168142547, Int.ofNat 36100530907063, Int.negSucc 47293825261430, Int.ofNat 34413512946122, Int.negSucc 8322410412584, Int.negSucc 15384002770723,
    Int.ofNat 25027229890173, Int.negSucc 17888196220877, Int.ofNat 770632451201, Int.ofNat 15040083827823, Int.negSucc 20456790985684, Int.ofNat 13099997161428, Int.ofNat 1517583532457, Int.negSucc 14455233936764,
    Int.ofNat 18070684251672, Int.negSucc 10925477810102, Int.negSucc 1844171001716, Int.ofNat 12295218875301, Int.negSucc 14072709230069, Int.ofNat 7214846835163, Int.ofNat 3089849149356, Int.negSucc 9845648294929,
    Int.ofNat 9105072307482, Int.negSucc 2655353980042, Int.negSucc 4304710608197, Int.ofNat 6913445364392, Int.negSucc 4178711026751, Int.negSucc 864781336090, Int.ofNat 4097809001108, Int.negSucc 3469638275700,
    Int.ofNat 467174170192, Int.ofNat 2165844060252, Int.negSucc 2335852351834, Int.ofNat 460258924839, Int.ofNat 1099529551314, Int.negSucc 1162508465630, Int.ofNat 309296991771, Int.ofNat 506719112809,
    Int.negSucc 447290997288, Int.ofNat 116813978110, Int.negSucc 65987559273, Int.negSucc 202728920715, Int.ofNat 489684484341, Int.ofNat 135714325319, Int.negSucc 497086900092, Int.negSucc 120538664581,
    Int.ofNat 309499361819, Int.ofNat 311602580690, Int.ofNat 177014353494, Int.negSucc 72671753817, Int.negSucc 223565024673, Int.negSucc 190032624415, Int.negSucc 126983922916, Int.negSucc 64845398818,
    Int.negSucc 24160281943, Int.negSucc 9216073602, Int.negSucc 2079772876, Int.negSucc 628853504, Int.negSucc 81587511, Int.negSucc 20055898, Int.negSucc 1167715, Int.negSucc 236152
],
  [
    Int.ofNat 80301750143119, Int.negSucc 161226545331173, Int.ofNat 162601984130404, Int.negSucc 163615607615471, Int.ofNat 162229689526769, Int.negSucc 155980129952510, Int.ofNat 142040970180236, Int.negSucc 118166744626048,
    Int.ofNat 83416999428788, Int.negSucc 39354203828514, Int.negSucc 9322592981194, Int.ofNat 54950023383414, Int.negSucc 88218218467414, Int.ofNat 101170966426167, Int.negSucc 90036424555087, Int.ofNat 58204162783963,
    Int.negSucc 15548845127657, Int.negSucc 23642911753992, Int.ofNat 46876201365648, Int.negSucc 47666125474342, Int.ofNat 29278380899098, Int.negSucc 2302545519688, Int.negSucc 19776864276900, Int.ofNat 27384014626977,
    Int.negSucc 19019836516408, Int.ofNat 1072116051752, Int.ofNat 15568756922252, Int.negSucc 22179125318815, Int.ofNat 15773427320629, Int.negSucc 972834251449, Int.negSucc 13486004615142, Int.ofNat 19584957943423,
    Int.negSucc 14324124195869, Int.ofNat 1620563331205, Int.ofNat 10786320325264, Int.negSucc 15608927495159, Int.ofNat 10775977794198, Int.negSucc 244635811587, Int.negSucc 8789172337950, Int.ofNat 10935250594386,
    Int.negSucc 5812537378132, Int.negSucc 2036559486760, Int.ofNat 6849872110614, Int.negSucc 6117981687133, Int.ofNat 1373294833521, Int.ofNat 3156332945445, Int.negSucc 4160055158358, Int.ofNat 2068735029234,
    Int.ofNat 930769415999, Int.negSucc 2368163399697, Int.ofNat 1557298185378, Int.ofNat 11929849499, Int.negSucc 1022657631157, Int.ofNat 1094149026268, Int.negSucc 355319621927, Int.negSucc 453835865333,
    Int.ofNat 890299580645, Int.negSucc 401449633639, Int.negSucc 625002481873, Int.ofNat 666978838779, Int.ofNat 331661550638, Int.negSucc 377306346498, Int.negSucc 214494068877, Int.ofNat 14569617076,
    Int.ofNat 259179554876, Int.ofNat 370425713098, Int.ofNat 76956859135, Int.negSucc 170019200092, Int.negSucc 208351429359, Int.negSucc 180698334759, Int.negSucc 103329439137, Int.negSucc 44484489473,
    Int.negSucc 18376163311, Int.negSucc 4611211648, Int.negSucc 1493593417, Int.negSucc 211109294, Int.negSucc 55352442, Int.negSucc 3464172, Int.negSucc 746241, Int.ofNat 0
],
  [
    Int.negSucc 37363106691106, Int.ofNat 72696892123550, Int.negSucc 66293337935259, Int.ofNat 55490375883742, Int.negSucc 39831627026028, Int.ofNat 19587039653807, Int.ofNat 4832290331185, Int.negSucc 31568777819949,
    Int.ofNat 58073540923086, Int.negSucc 80153359967997, Int.ofNat 93562125950203, Int.negSucc 94047030208053, Int.ofNat 79881204487457, Int.negSucc 52245439284092, Int.ofNat 16774466814223, Int.ofNat 18113323500940,
    Int.negSucc 42915133843068, Int.ofNat 50922054431996, Int.negSucc 40826101569701, Int.ofNat 17849191583990, Int.ofNat 7926732160049, Int.negSucc 25896372885510, Int.ofNat 29160425651604, Int.negSucc 17930525536816,
    Int.negSucc 1157694252063, Int.ofNat 18108189523830, Int.negSucc 24664675674435, Int.ofNat 18205095430292, Int.negSucc 2765657410512, Int.negSucc 13205256016380, Int.ofNat 21354027649079, Int.negSucc 17911531014177,
    Int.ofNat 5376327061919, Int.ofNat 8799887074241, Int.negSucc 16671289292477, Int.ofNat 14530925666349, Int.negSucc 4430225872743, Int.negSucc 6615365536263, Int.ofNat 12081629449120, Int.negSucc 9440116484125,
    Int.ofNat 1450897379866, Int.ofNat 5736751317501, Int.negSucc 7866756936405, Int.ofNat 4486315186332, Int.ofNat 1139275103983, Int.negSucc 4559315398634, Int.ofNat 4122272466269, Int.negSucc 950556465625,
    Int.negSucc 2106429774500, Int.ofNat 2886280593542, Int.negSucc 1344317638607, Int.negSucc 895111570466, Int.ofNat 1842669980008, Int.negSucc 996129343957, Int.negSucc 426336611979, Int.ofNat 1203606814932,
    Int.negSucc 525565777451, Int.negSucc 568620325897, Int.ofNat 480589861494, Int.ofNat 168437901085, Int.ofNat 27730268733, Int.negSucc 63778035367, Int.negSucc 347457113945, Int.ofNat 70057334096,
    Int.ofNat 464285699354, Int.ofNat 231618419484, Int.negSucc 36857201919, Int.negSucc 179641530625, Int.negSucc 229034978890, Int.negSucc 149756548731, Int.negSucc 76200116057, Int.negSucc 34199895701,
    Int.negSucc 9635391035, Int.negSucc 3344064068, Int.negSucc 517745179, Int.negSucc 144692476, Int.negSucc 9768162, Int.negSucc 2238725, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27965090634745, Int.ofNat 57254287240648, Int.negSucc 61055633033673, Int.ofNat 66909660873507, Int.negSucc 73989422943458, Int.ofNat 81106086177880, Int.negSucc 86628990677625, Int.ofNat 88636496165134,
    Int.negSucc 85148067422166, Int.ofNat 74588081182908, Int.negSucc 56415899047200, Int.ofNat 31709182897732, Int.negSucc 3564684920400, Int.negSucc 23149333487557, Int.ofNat 42762000386452, Int.negSucc 50447281315640,
    Int.ofNat 44216938554189, Int.negSucc 26052068590704, Int.ofNat 2143884639864, Int.ofNat 19276468205009, Int.negSucc 30481491836365, Int.ofNat 27919830234017, Int.negSucc 13386621730630, Int.negSucc 6155621880423,
    Int.ofNat 21802027514056, Int.negSucc 26663495447354, Int.ofNat 18751462398533, Int.negSucc 2444534278717, Int.negSucc 14393869248210, Int.ofNat 23396742487540, Int.negSucc 20583478567314, Int.ofNat 7933880635073,
    Int.ofNat 7708040530455, Int.negSucc 17788805943888, Int.ofNat 17664374201904, Int.negSucc 8059171072611, Int.negSucc 4643973940458, Int.ofNat 12861338606013, Int.negSucc 12507159647999, Int.ofNat 4805497656822,
    Int.ofNat 4358063709905, Int.negSucc 9070959507156, Int.ofNat 7148876374962, Int.negSucc 1010515108990, Int.negSucc 4431504719135, Int.ofNat 5632870926812, Int.negSucc 2578968575280, Int.negSucc 1453177597492,
    Int.ofNat 3431643713470, Int.negSucc 2333449748507, Int.negSucc 361769515094, Int.ofNat 1852334813586, Int.negSucc 1299894564439, Int.ofNat 43831520730, Int.ofNat 804258244024, Int.negSucc 635049686890,
    Int.ofNat 105847500973, Int.ofNat 113630395412, Int.negSucc 355229175641, Int.ofNat 486261715547, Int.ofNat 250129502035, Int.negSucc 573865415367, Int.negSucc 145667573825, Int.ofNat 372713925799,
    Int.ofNat 314082479708, Int.ofNat 164447280008, Int.negSucc 88359485948, Int.negSucc 249820840710, Int.negSucc 194502046814, Int.negSucc 120903020374, Int.negSucc 59242782896, Int.negSucc 18965989826,
    Int.negSucc 7056676007, Int.negSucc 1204339932, Int.negSucc 358527014, Int.negSucc 26211910, Int.negSucc 6384513, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37835446560149, Int.negSucc 75167279988778, Int.ofNat 73682485787762, Int.negSucc 70726700519827, Int.ofNat 65939883406328, Int.negSucc 58556299077236, Int.ofNat 48224023741160, Int.negSucc 34483548640031,
    Int.ofNat 17813211482316, Int.ofNat 1008365418255, Int.negSucc 19816915634949, Int.ofNat 36192105881790, Int.negSucc 46776963322094, Int.ofNat 49205529429221, Int.negSucc 41903433456137, Int.ofNat 26115673585528,
    Int.negSucc 5150406698004, Int.negSucc 15245478402344, Int.ofNat 29163611435390, Int.negSucc 32175625297315, Int.ofNat 23350246027224, Int.negSucc 6222212265562, Int.negSucc 12733275087971, Int.ofNat 25704750561913,
    Int.negSucc 27717964193535, Int.ofNat 17857884809662, Int.negSucc 737018556160, Int.negSucc 16042093494751, Int.ofNat 24999063751470, Int.negSucc 22139896848633, Int.ofNat 9425296812441, Int.ofNat 6805153989952,
    Int.negSucc 18263995179749, Int.ofNat 19587912448053, Int.negSucc 10867978032003, Int.negSucc 2409529248067, Int.ofNat 12570037234473, Int.negSucc 14281452039006, Int.ofNat 7719013807302, Int.ofNat 2143288852890,
    Int.negSucc 8915171080997, Int.ofNat 8836384388229, Int.negSucc 3374295768934, Int.negSucc 2985668105270, Int.ofNat 5977524652757, Int.negSucc 4118487166862, Int.ofNat 113627732178, Int.ofNat 2834366759266,
    Int.negSucc 3060848422827, Int.ofNat 1010871675102, Int.ofNat 1036181182596, Int.negSucc 1644221404102, Int.ofNat 1060809651682, Int.ofNat 92419483349, Int.negSucc 891366605522, Int.ofNat 969659366475,
    Int.negSucc 176224113400, Int.negSucc 859335039321, Int.ofNat 727537627425, Int.ofNat 447138960603, Int.negSucc 503759368402, Int.negSucc 215300723051, Int.ofNat 82595753904, Int.ofNat 258548972964,
    Int.ofNat 380646141587, Int.ofNat 57588661234, Int.negSucc 215579253861, Int.negSucc 220358643236, Int.negSucc 176478092038, Int.negSucc 95113818374, Int.negSucc 35134674231, Int.negSucc 14027128441,
    Int.negSucc 2658496820, Int.negSucc 842646565, Int.negSucc 67009231, Int.negSucc 17329394, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4001305378311, Int.ofNat 7079041743920, Int.negSucc 4075220678836, Int.negSucc 703395725323, Int.ofNat 7342948248136, Int.negSucc 15299398846583, Int.ofNat 24229873041068, Int.negSucc 33068652995917,
    Int.ofNat 40793539172163, Int.negSucc 45810896135995, Int.ofNat 46741338558582, Int.negSucc 42331648573092, Int.ofNat 32195379890823, Int.negSucc 17136733026738, Int.negSucc 684404105256, Int.ofNat 17675310817965,
    Int.negSucc 29933027094807, Int.ofNat 33847704732757, Int.negSucc 28069934663276, Int.ofNat 13759909975620, Int.ofNat 4693652583250, Int.negSucc 21323098985978, Int.ofNat 30223973451417, Int.negSucc 28027730307864,
    Int.ofNat 15482357502416, Int.ofNat 2669333706898, Int.negSucc 19141094626635, Int.ofNat 27252970008062, Int.negSucc 23773577121889, Int.ofNat 10457850223701, Int.ofNat 6373727440688, Int.negSucc 18937892889247,
    Int.ofNat 21628682025596, Int.negSucc 13707088179475, Int.ofNat 178030313219, Int.ofNat 11761714074678, Int.negSucc 15847123781154, Int.ofNat 10856162489329, Int.negSucc 901530292265, Int.negSucc 7897510654182,
    Int.ofNat 10377345236588, Int.negSucc 6278441326214, Int.negSucc 606193746186, Int.ofNat 5714591975870, Int.negSucc 5965507651571, Int.ofNat 2394299767633, Int.ofNat 1804943715933, Int.negSucc 3811457266084,
    Int.ofNat 2751224849249, Int.negSucc 39903462895, Int.negSucc 2075000520290, Int.ofNat 2119277544090, Int.negSucc 455156587720, Int.negSucc 1077795832757, Int.ofNat 1417203124381, Int.negSucc 353880698411,
    Int.negSucc 862341840787, Int.ofNat 661604441400, Int.ofNat 247051776382, Int.negSucc 141494014776, Int.negSucc 26657911567, Int.negSucc 309160225701, Int.ofNat 65781704969, Int.ofNat 523186780199,
    Int.ofNat 215659400157, Int.negSucc 103872114606, Int.negSucc 205450439969, Int.negSucc 234369613004, Int.negSucc 140615905800, Int.negSucc 61164552760, Int.negSucc 26238217253, Int.negSucc 5571007672,
    Int.negSucc 1879417396, Int.negSucc 163364962, Int.negSucc 44817398, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20423985321604, Int.ofNat 41081652608297, Int.negSucc 41757594775048, Int.ofNat 42609812764338, Int.negSucc 43318701876882, Int.ofNat 43339305538462, Int.negSucc 42103151042139, Int.ofNat 38931730066213,
    Int.negSucc 33282888075810, Int.ofNat 24822700703333, Int.negSucc 13674012497835, Int.ofNat 614205176193, Int.ofNat 12914491972101, Int.negSucc 24715876234035, Int.ofNat 32447070718602, Int.negSucc 33848422777965,
    Int.ofNat 27951556182123, Int.negSucc 15230641542717, Int.negSucc 1553999846492, Int.ofNat 18230247311740, Int.negSucc 29868784038416, Int.ofNat 32596971987182, Int.negSucc 25156988988616, Int.ofNat 9465494233929,
    Int.ofNat 9097403459547, Int.negSucc 24189365870755, Int.ofNat 29959128192564, Int.negSucc 24369103438537, Int.ofNat 9686371367153, Int.ofNat 7988683937518, Int.negSucc 20892129629595, Int.ofNat 23922199009460,
    Int.negSucc 15932380961457, Int.ofNat 1630990957979, Int.ofNat 11724380632778, Int.negSucc 17673710094336, Int.ofNat 13759688817057, Int.negSucc 3425336944087, Int.negSucc 7083224034635, Int.ofNat 11869065484975,
    Int.negSucc 8994507003768, Int.ofNat 1523251579768, Int.ofNat 5351406793802, Int.negSucc 7484909126398, Int.ofNat 4451345944740, Int.ofNat 824414628236, Int.negSucc 4220253213680, Int.ofNat 3925612019191,
    Int.negSucc 1008339859809, Int.negSucc 1994841090179, Int.ofNat 2601252287769, Int.negSucc 913031604330, Int.negSucc 754761591068, Int.ofNat 1277862230675, Int.negSucc 633865450836, Int.negSucc 232271515473,
    Int.ofNat 439611585001, Int.negSucc 360001526092, Int.ofNat 326725983270, Int.ofNat 346736789070, Int.negSucc 622738016149, Int.negSucc 163881789155, Int.ofNat 501316614969, Int.ofNat 314292299612,
    Int.ofNat 87417432584, Int.negSucc 131764499790, Int.negSucc 277699617652, Int.negSucc 189471018848, Int.negSucc 99831704174, Int.negSucc 46108459270, Int.negSucc 11084565362, Int.negSucc 3979071677,
    Int.negSucc 380166313, Int.negSucc 110549582, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 12473387144093, Int.negSucc 24383550816247, Int.ofNat 22970079076588, Int.negSucc 20316085134983, Int.ofNat 16616453095217, Int.negSucc 11471314320924, Int.ofNat 5165250250585, Int.ofNat 2458172972739,
    Int.negSucc 10737110104010, Int.ofNat 19260346434634, Int.negSucc 26778932332957, Int.ofNat 32246192284588, Int.negSucc 34155246593629, Int.ofNat 31517656021266, Int.negSucc 23798638130663, Int.ofNat 11501638390508,
    Int.ofNat 3513036466121, Int.negSucc 18528785797536, Int.ofNat 29770031917810, Int.negSucc 34326439685661, Int.ofNat 30029079135279, Int.negSucc 17706247678224, Int.ofNat 163978423027, Int.ofNat 17282556273172,
    Int.negSucc 29113871272405, Int.ofNat 31256387575877, Int.negSucc 22638247122872, Int.ofNat 6577379552756, Int.ofNat 11124498201261, Int.negSucc 23265220203183, Int.ofNat 25271018283612, Int.negSucc 16664433381571,
    Int.ofNat 1746276524055, Int.ofNat 12217938503225, Int.negSucc 18860068595787, Int.ofNat 15608763296948, Int.negSucc 5101026896158, Int.negSucc 6312141796843, Int.ofNat 12468190617254, Int.negSucc 10804663303586,
    Int.ofNat 3353855297970, Int.ofNat 4462657604727, Int.negSucc 7914352900277, Int.ofNat 5929599266158, Int.negSucc 584558804702, Int.negSucc 3707448325505, Int.ofNat 4383854282068, Int.negSucc 2131992309199,
    Int.negSucc 969605363922, Int.ofNat 2466756506587, Int.negSucc 1695388570467, Int.ofNat 203441272195, Int.ofNat 925673785638, Int.negSucc 1165745973700, Int.ofNat 653577136719, Int.ofNat 270676750027,
    Int.negSucc 1025289883568, Int.ofNat 663324886813, Int.ofNat 636238780124, Int.negSucc 690590638699, Int.negSucc 261047840821, Int.ofNat 273035546556, Int.ofNat 283183973124, Int.ofNat 326200268220,
    Int.ofNat 1723647751, Int.negSucc 282148660831, Int.negSucc 228648804411, Int.negSucc 152242689300, Int.negSucc 75930695816, Int.negSucc 20940036359, Int.negSucc 7997565973, Int.negSucc 845177598,
    Int.negSucc 260326436, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9760746709269, Int.negSucc 19975420769532, Int.ofNat 21232691550990, Int.negSucc 23278454639419, Int.ofNat 25848348297964, Int.negSucc 28773412753309, Int.ofNat 31535774502244, Int.negSucc 33762239146989,
    Int.ofNat 34647866619880, Int.negSucc 33705638113515, Int.ofNat 30074063117139, Int.negSucc 23578475363677, Int.ofNat 13936440206842, Int.negSucc 2005231307200, Int.negSucc 11189050836914, Int.ofNat 23419904689461,
    Int.negSucc 32523917450556, Int.ofNat 36046682460945, Int.negSucc 32588183798379, Int.ofNat 22058967100323, Int.negSucc 6230806765011, Int.negSucc 11219616082967, Int.ofNat 25843287757888, Int.negSucc 33172499586428,
    Int.ofNat 30839075144734, Int.negSucc 19194526182729, Int.ofNat 1925534850474, Int.ofNat 15046779273586, Int.negSucc 25714281479722, Int.ofNat 26176586530440, Int.negSucc 16595039896804, Int.ofNat 1406029243033,
    Int.ofNat 12836962998016, Int.negSucc 19757870304349, Int.ofNat 17020014442474, Int.negSucc 6803398699002, Int.negSucc 5206926778707, Int.ofNat 12513150920244, Int.negSucc 12279816966541, Int.ofNat 5593870580268,
    Int.ofNat 2865162255304, Int.negSucc 7790370683249, Int.ofNat 7377762463183, Int.negSucc 2702675028731, Int.negSucc 2491940581352, Int.ofNat 4788599546061, Int.negSucc 3646425295756, Int.ofNat 537492430358,
    Int.ofNat 2173846970859, Int.negSucc 2780339455349, Int.ofNat 1376937974756, Int.ofNat 724660381023, Int.negSucc 1740522042588, Int.ofNat 1264825480913, Int.ofNat 168611231242, Int.negSucc 1278616247446,
    Int.ofNat 765514774128, Int.ofNat 540802201301, Int.negSucc 467237966799, Int.negSucc 88817069613, Int.negSucc 113662974116, Int.ofNat 101156681107, Int.ofNat 543586257749, Int.ofNat 166752363830,
    Int.negSucc 221415856271, Int.negSucc 238961837079, Int.negSucc 215778503379, Int.negSucc 116736226313, Int.negSucc 37548321004, Int.negSucc 15257505392, Int.negSucc 1796474258, Int.negSucc 585734481,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16860847948984, Int.ofNat 33576707505331, Int.negSucc 33126064977944, Int.ofNat 32228823593638, Int.negSucc 30710767238729, Int.ofNat 28318444523238, Int.negSucc 24774673840723, Int.ofNat 19843279472673,
    Int.negSucc 13318888242595, Int.ofNat 5254706563644, Int.ofNat 4161467536381, Int.negSucc 14228847269258, Int.ofNat 24064944651394, Int.negSucc 32209283762167, Int.ofNat 37263060377209, Int.negSucc 37681592567819,
    Int.ofNat 32636465998867, Int.negSucc 22054239026116, Int.ofNat 7175905158974, Int.ofNat 9433329098176, Int.negSucc 24421191938192, Int.ofNat 33953249520439, Int.negSucc 35461076351859, Int.ofNat 27844177510675,
    Int.negSucc 13003881869690, Int.negSucc 5031092966918, Int.ofNat 20747466865293, Int.negSucc 28879564277092, Int.ofNat 26999895844527, Int.negSucc 15639456024654, Int.negSucc 278556659240, Int.ofNat 14607255864778,
    Int.negSucc 21529912941116, Int.ofNat 18559134626051, Int.negSucc 8109596429390, Int.negSucc 4666854065004, Int.ofNat 13232661731462, Int.negSucc 14029887052271, Int.ofNat 7808896752627, Int.ofNat 1429118745863,
    Int.negSucc 8050245331147, Int.ofNat 8998571402433, Int.negSucc 4739355146849, Int.negSucc 1372315914100, Int.ofNat 5357701816875, Int.negSucc 5121226012214, Int.ofNat 1729624072221, Int.ofNat 1935531705999,
    Int.negSucc 3531897836772, Int.ofNat 2240128641748, Int.ofNat 509070185954, Int.negSucc 1919362625911, Int.ofNat 1448372867417, Int.negSucc 87133088206, Int.negSucc 925712773668, Int.ofNat 739745897076,
    Int.negSucc 29187367377, Int.negSucc 69166640879, Int.ofNat 337471066367, Int.negSucc 522737381678, Int.negSucc 164597561729, Int.ofNat 650909537208, Int.ofNat 303468517187, Int.negSucc 77614430335,
    Int.negSucc 199647745136, Int.negSucc 281872493060, Int.negSucc 166588768934, Int.negSucc 63871697250, Int.negSucc 27616156155, Int.negSucc 3653456693, Int.negSucc 1260216611, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1424494518243, Int.negSucc 2330256651861, Int.ofNat 892325232705, Int.ofNat 1588782223846, Int.negSucc 4999913145204, Int.ofNat 9389009895965, Int.negSucc 14569838301034, Int.ofNat 20358289167191,
    Int.negSucc 26368957584643, Int.ofNat 32016750665972, Int.negSucc 36651854367875, Int.ofNat 39279997453440, Int.negSucc 39198039991895, Int.ofNat 35407734399566, Int.negSucc 27816924795119, Int.ofNat 16293366655886,
    Int.negSucc 2208955567859, Int.negSucc 12967637988508, Int.ofNat 26364720338810, Int.negSucc 35514608701046, Int.ofNat 37883591954155, Int.negSucc 32404109936180, Int.ofNat 19817897421297, Int.negSucc 2609468508498,
    Int.negSucc 14576719166205, Int.ofNat 27335511012393, Int.negSucc 31420745339766, Int.ofNat 25850422796282, Int.negSucc 12319764085321, Int.negSucc 4308836509416, Int.ofNat 17820437810487, Int.negSucc 23477704430135,
    Int.ofNat 19271620310947, Int.negSucc 7809105089809, Int.negSucc 5447119865567, Int.ofNat 14492701993007, Int.negSucc 15473297815729, Int.ofNat 8983213465674, Int.ofNat 791272478491, Int.negSucc 8445825259773,
    Int.ofNat 10185140948108, Int.negSucc 5977885380892, Int.negSucc 563301841055, Int.ofNat 5472879600486, Int.negSucc 5968089090218, Int.ofNat 2559572078908, Int.ofNat 1419785184416, Int.negSucc 3485447633417,
    Int.ofNat 2746353452221, Int.negSucc 187736224793, Int.negSucc 1495964773750, Int.ofNat 1536030422192, Int.negSucc 697580412518, Int.negSucc 228895568267, Int.ofNat 776616496766, Int.negSucc 829879892813,
    Int.ofNat 303509606713, Int.ofNat 806363158317, Int.negSucc 789552884029, Int.negSucc 362738160829, Int.ofNat 575833449859, Int.ofNat 336631677042, Int.ofNat 145894019866, Int.negSucc 97514474596,
    Int.negSucc 334605191892, Int.negSucc 218661705472, Int.negSucc 102971154040, Int.negSucc 47384721598, Int.negSucc 7113485828, Int.negSucc 2594563610, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17245989084925, Int.negSucc 34852533187690, Int.ofNat 35516916560157, Int.negSucc 36776998673181, Int.ofNat 38078915922711, Int.negSucc 39569222821177, Int.ofNat 40533206811803, Int.negSucc 40952587337462,
    Int.ofNat 39983149456699, Int.negSucc 37504631492520, Int.ofNat 32739345807698, Int.negSucc 25709859874495, Int.ofNat 16136435333013, Int.negSucc 4602405927715, Int.negSucc 8159310618802, Int.ofNat 20725563978826,
    Int.negSucc 31284339653955, Int.ofNat 38045600536493, Int.negSucc 39143732175418, Int.ofNat 33952966686171, Int.negSucc 22478824183866, Int.ofNat 6819591524419, Int.ofNat 10155573760838, Int.negSucc 24332713534148,
    Int.ofNat 32125884815895, Int.negSucc 31264747521789, Int.ofNat 21768257478007, Int.negSucc 6573375152576, Int.negSucc 9566398788255, Int.ofNat 21220392381573, Int.negSucc 24425292793018, Int.ofNat 18553822206163,
    Int.negSucc 6262021023617, Int.negSucc 6935212451141, Int.ofNat 15428344589726, Int.negSucc 16152894382663, Int.ofNat 9406764002823, Int.ofNat 487625707445, Int.negSucc 8348987502345, Int.ofNat 10720803717740,
    Int.negSucc 6904279691287, Int.ofNat 413291848172, Int.ofNat 4868096249866, Int.negSucc 6323904523943, Int.ofNat 3638552507227, Int.ofNat 357510528566, Int.negSucc 3005014776269, Int.ofNat 3280306549438,
    Int.negSucc 1421710368338, Int.negSucc 747811555847, Int.ofNat 1877820683634, Int.negSucc 1559383147617, Int.ofNat 346320450572, Int.ofNat 929724990756, Int.negSucc 1429059320106, Int.ofNat 519254821819,
    Int.ofNat 1008007730181, Int.negSucc 812806919880, Int.negSucc 323929222190, Int.ofNat 303482748398, Int.ofNat 211033722405, Int.ofNat 414915871182, Int.ofNat 61313135909, Int.negSucc 351455659843,
    Int.negSucc 259924290475, Int.negSucc 157099215786, Int.negSucc 76971910983, Int.negSucc 13268391855, Int.negSucc 5114996832, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18856412174866, Int.ofNat 37495135153913, Int.negSucc 36729606899925, Int.ofNat 35413895012526, Int.negSucc 33315734462605, Int.ofNat 30362938760012, Int.negSucc 26249217600374, Int.ofNat 20936702008534,
    Int.negSucc 14175738131259, Int.ofNat 6149508095150, Int.ofNat 3105961424891, Int.negSucc 12955171648599, Int.ofNat 22840373676413, Int.negSucc 31582580629254, Int.ofNat 38123045004957, Int.negSucc 41110797929014,
    Int.ofNat 39584799755228, Int.negSucc 33025862402142, Int.ofNat 21682998968305, Int.negSucc 6968813099084, Int.negSucc 8967671949140, Int.ofNat 22979029480643, Int.negSucc 32145001719845, Int.ofNat 34066750582500,
    Int.negSucc 27971317261475, Int.ofNat 15332001511146, Int.ofNat 754147828794, Int.negSucc 15342763335662, Int.ofNat 24352051346382, Int.negSucc 24789795733531, Int.ofNat 16953687084443, Int.negSucc 4153907530117,
    Int.negSucc 8820081129962, Int.ofNat 16536949917451, Int.negSucc 16714260609700, Int.ofNat 9873355681497, Int.ofNat 251950840817, Int.negSucc 8344229447764, Int.ofNat 11318637515456, Int.negSucc 8177363642520,
    Int.ofNat 1602475725946, Int.ofNat 4317902831689, Int.negSucc 6836235533044, Int.ofNat 5092936002210, Int.negSucc 881669298542, Int.negSucc 2799703665246, Int.ofNat 4037310610150, Int.negSucc 2624146217306,
    Int.negSucc 132962807928, Int.ofNat 2348037222598, Int.negSucc 2293116929389, Int.ofNat 597218780341, Int.ofNat 1021578109022, Int.negSucc 1539458488728, Int.ofNat 620317426811, Int.ofNat 737626575150,
    Int.negSucc 620364431997, Int.ofNat 33410596562, Int.negSucc 101372028655, Int.negSucc 66640251885, Int.ofNat 665228832902, Int.ofNat 242172846016, Int.negSucc 307381498915, Int.negSucc 271653530422,
    Int.negSucc 226325793734, Int.negSucc 118130439235, Int.negSucc 23721982641, Int.negSucc 9661660683, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 954485166442, Int.negSucc 1442818240119, Int.negSucc 82859989631, Int.ofNat 2530265307330, Int.negSucc 6021308453748, Int.ofNat 10342412691372, Int.negSucc 15556539659880, Int.ofNat 21260458735151,
    Int.negSucc 27364434263638, Int.ofNat 33159439458164, Int.negSucc 38334552348224, Int.ofNat 41871290949711, Int.negSucc 43325366095931, Int.ofNat 41648709268114, Int.negSucc 36641659751874, Int.ofNat 27874439515724,
    Int.negSucc 15988793130825, Int.ofNat 1906932705754, Int.ofNat 12589416348138, Int.negSucc 25195656029400, Int.ofNat 33789934087846, Int.negSucc 36112814712507, Int.ofNat 31709505848376, Int.negSucc 20680198001446,
    Int.ofNat 5747913982878, Int.ofNat 9900790643623, Int.negSucc 22000598431179, Int.ofNat 27212676325634, Int.negSucc 24316977342237, Int.ofNat 14073795325677, Int.negSucc 530748880628, Int.negSucc 11856706313804,
    Int.ofNat 18521441979854, Int.negSucc 17366601511825, Int.ofNat 9759148611226, Int.ofNat 865329488220, Int.negSucc 9369874424782, Int.ofNat 12384873781839, Int.negSucc 9284191198268, Int.ofNat 2281845315503,
    Int.ofNat 4529815795500, Int.negSucc 7654151727854, Int.ofNat 6227920119371, Int.negSucc 1682577532209, Int.negSucc 2949475932754, Int.ofNat 4703372530676, Int.negSucc 3253647946521, Int.ofNat 226351184191,
    Int.ofNat 2456748329965, Int.negSucc 2601998672555, Int.ofNat 776250708920, Int.ofNat 798171696243, Int.negSucc 1258894828306, Int.ofNat 780170969749, Int.ofNat 63587463082, Int.negSucc 354589171138,
    Int.ofNat 621482337717, Int.negSucc 511715445952, Int.negSucc 404037557758, Int.ofNat 818478666574, Int.ofNat 382222622991, Int.negSucc 182418955767, Int.negSucc 232966279027, Int.negSucc 306891098091,
    Int.negSucc 170760672897, Int.negSucc 40672357349, Int.negSucc 17495439616, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18930115689790, Int.negSucc 38200134178783, Int.ofNat 38882976280191, Int.negSucc 40126729753675, Int.ofNat 41494320635624, Int.negSucc 43044578752296, Int.ofNat 44250407647006, Int.negSucc 44971005300999,
    Int.ofNat 44637004003540, Int.negSucc 42924942997468, Int.ofNat 39379233320352, Int.negSucc 33645676573328, Int.ofNat 25696557698199, Int.negSucc 15461333113868, Int.ofNat 3733083914131, Int.ofNat 8945991149464,
    Int.negSucc 20815439681741, Int.ofNat 30764884331558, Int.negSucc 36658326541972, Int.ofNat 37621706396517, Int.negSucc 32618773009401, Int.ofNat 22315217951631, Int.negSucc 8197569652920, Int.negSucc 7074871135117,
    Int.ofNat 19998636512750, Int.negSucc 27756546290208, Int.ofNat 28018080934646, Int.negSucc 21010824106394, Int.ofNat 8655861138877, Int.ofNat 5161001204191, Int.negSucc 15887443115174, Int.ofNat 20294678662114,
    Int.negSucc 17041514277507, Int.ofNat 8001069200952, Int.ofNat 2812462324901, Int.negSucc 11009104937549, Int.ofNat 13290510457249, Int.negSucc 9383575735103, Int.ofNat 2043026969318, Int.ofNat 5106837024707,
    Int.negSucc 8273477051327, Int.ofNat 6591016244478, Int.negSucc 1986712074718, Int.negSucc 2886857538149, Int.ofNat 4909018787440, Int.negSucc 3473997485665, Int.ofNat 627601076334, Int.ofNat 1973971099688,
    Int.negSucc 2580318184909, Int.ofNat 1277633408828, Int.ofNat 199996654562, Int.negSucc 976839094283, Int.ofNat 1134054733674, Int.negSucc 689311546881, Int.negSucc 173821637766, Int.ofNat 1194986080719,
    Int.negSucc 795976538584, Int.negSucc 641567709001, Int.ofNat 811076649056, Int.ofNat 405851593757, Int.ofNat 28744336536, Int.negSucc 127809361857, Int.negSucc 389749875954, Int.negSucc 231392313990,
    Int.negSucc 66905627380, Int.negSucc 30386816175, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 20791719746710, Int.ofNat 41464525183876, Int.negSucc 40725309039758, Int.ofNat 39647950421853, Int.negSucc 37747490235809, Int.ofNat 35237915369370, Int.negSucc 31571057961979, Int.ofNat 26964130890724,
    Int.negSucc 20914079036845, Int.ofNat 13766646499981, Int.negSucc 5256908028400, Int.negSucc 3980670812032, Int.ofNat 13746634562223, Int.negSucc 23029601065162, Int.ofNat 31080086317160, Int.negSucc 36701341486498,
    Int.ofNat 38908819763322, Int.negSucc 36961562480154, Int.ofNat 30457247380505, Int.negSucc 19996633542263, Int.ofNat 6631314694587, Int.ofNat 7402058216448, Int.negSucc 19719596453126, Int.ofNat 27734004046754,
    Int.negSucc 29545807555349, Int.ofNat 24752651147206, Int.negSucc 14250352399070, Int.ofNat 1021670002295, Int.ofNat 11405441987588, Int.negSucc 19381888407994, Int.ofNat 20507665907526, Int.negSucc 15054704914277,
    Int.ofNat 5005046978235, Int.ofNat 5410315854889, Int.negSucc 12291854280386, Int.ofNat 13500592191884, Int.negSucc 8762758847833, Int.ofNat 1350461687118, Int.ofNat 5407326114658, Int.negSucc 8477788737783,
    Int.ofNat 6699150527440, Int.negSucc 2261400285825, Int.negSucc 2387477292912, Int.ofNat 4815020207167, Int.negSucc 3903924145417, Int.ofNat 1321864729903, Int.ofNat 1292343187167, Int.negSucc 2606491839607,
    Int.ofNat 2143635949989, Int.negSucc 530897275107, Int.negSucc 1004314804611, Int.ofNat 1628346007871, Int.negSucc 1163004625731, Int.negSucc 133810124479, Int.ofNat 1475981710830, Int.negSucc 889113870730,
    Int.negSucc 618545265640, Int.ofNat 625331129315, Int.ofNat 254444010630, Int.ofNat 308670451218, Int.ofNat 45712948504, Int.negSucc 460006549111, Int.negSucc 291707375399, Int.negSucc 105638388019,
    Int.negSucc 50644693625, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3738038855354, Int.negSucc 7059822779463, Int.ofNat 5680326785891, Int.negSucc 3470529378737, Int.ofNat 298077642834, Int.ofNat 3652924501620, Int.negSucc 8473302796767, Int.ofNat 13843436468960,
    Int.negSucc 19731662784036, Int.ofNat 25595486114610, Int.negSucc 31201199566999, Int.ofNat 35770246331488, Int.negSucc 38875533703190, Int.ofNat 39683094000782, Int.negSucc 37778878959766, Int.ofNat 32730717128318,
    Int.negSucc 24559997564662, Int.ofNat 13836663730157, Int.negSucc 1408306189785, Int.negSucc 10912063768774, Int.ofNat 21624836443934, Int.negSucc 28455923049230, Int.ofNat 30358186909767, Int.negSucc 26420326265738,
    Int.ofNat 17453227852023, Int.negSucc 5334304816211, Int.negSucc 7294964480400, Int.ofNat 16888449535973, Int.negSucc 21424291513081, Int.ofNat 19325154560743, Int.negSucc 11842715681879, Int.ofNat 1574545640986,
    Int.ofNat 8097027349476, Int.negSucc 13403782732791, Int.ofNat 13372721468094, Int.negSucc 8134117876529, Int.ofNat 561582630231, Int.ofNat 5801352870990, Int.negSucc 8762242515930, Int.ofNat 7172564620034,
    Int.negSucc 2661043361226, Int.negSucc 2061605234704, Int.ofNat 4961400491680, Int.negSucc 4736468026145, Int.ofNat 2101405805254, Int.ofNat 1026467817640, Int.negSucc 2919255559670, Int.ofNat 2955794364940,
    Int.negSucc 1045569453020, Int.negSucc 1271305071041, Int.ofNat 2037742557771, Int.negSucc 1238622732570, Int.negSucc 141111519382, Int.ofNat 1328426862145, Int.negSucc 833700028984, Int.negSucc 261716351805,
    Int.ofNat 306608225353, Int.negSucc 79305837646, Int.ofNat 614988972096, Int.ofNat 266734361267, Int.negSucc 497993877757, Int.negSucc 337713790720, Int.negSucc 160154869523, Int.negSucc 81031509800,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15686429730889, Int.negSucc 31630237365021, Int.ofNat 32429294010325, Int.negSucc 33648093504548, Int.ofNat 35247176739037, Int.negSucc 36963011841319, Int.ofNat 38706637141974, Int.negSucc 40025873934251,
    Int.ofNat 40815111985524, Int.negSucc 40430546562666, Int.ofNat 38842980252979, Int.negSucc 35322400324642, Int.ofNat 30104669483472, Int.negSucc 22630634513169, Int.ofNat 13649355971373, Int.negSucc 3118492599035,
    Int.negSucc 7577801195965, Int.ofNat 17776053110360, Int.negSucc 25782457770426, Int.ofNat 30546642721209, Int.negSucc 31026950318216, Int.ofNat 26702493731790, Int.negSucc 18346218820879, Int.ofNat 6852045550768,
    Int.ofNat 5055440180285, Int.negSucc 15385643401465, Int.ofNat 21364516790600, Int.negSucc 21798187132401, Int.ofNat 16721410105223, Int.negSucc 7428354944269, Int.negSucc 2762575471594, Int.ofNat 11177269044739,
    Int.negSucc 14850806576910, Int.ofNat 13087895179411, Int.negSucc 7062504567526, Int.negSucc 815340849725, Int.ofNat 7061576804461, Int.negSucc 9482232935234, Int.ofNat 7641256833819, Int.negSucc 2681169753725,
    Int.negSucc 2548182769476, Int.ofNat 5556200628195, Int.negSucc 5439490764401, Int.ofNat 2495765484055, Int.ofNat 1308467060080, Int.negSucc 3361119492423, Int.ofNat 3270195666123, Int.negSucc 1207565440406,
    Int.negSucc 1403404204729, Int.ofNat 2155368246064, Int.negSucc 1130397782782, Int.negSucc 25571810000, Int.ofNat 863930739180, Int.negSucc 758496651948, Int.ofNat 353584896684, Int.negSucc 46840627299,
    Int.negSucc 529619376070, Int.ofNat 887605628798, Int.ofNat 488185513600, Int.negSucc 482479962339, Int.negSucc 350302593807, Int.negSucc 233219403631, Int.negSucc 124511832132, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19808891761697, Int.ofNat 39631588364170, Int.negSucc 39072315249501, Int.ofNat 38451845085101, Int.negSucc 37097422648707, Int.ofNat 35434167660754, Int.negSucc 32764763117800, Int.ofNat 29452015405637,
    Int.negSucc 24875720955885, Int.ofNat 19394552975259, Int.negSucc 12637018157366, Int.ofNat 5046455068054, Int.ofNat 3288084430985, Int.negSucc 11770664188386, Int.ofNat 19718067629531, Int.negSucc 26452965251900,
    Int.ofNat 30845581493227, Int.negSucc 32473456431344, Int.ofNat 30341746367216, Int.negSucc 24833628148362, Int.ofNat 15930462568577, Int.negSucc 5156097944631, Int.negSucc 6112708924494, Int.ofNat 15769152871130,
    Int.negSucc 21847176840486, Int.ofNat 23258493770327, Int.negSucc 19326341606334, Int.ofNat 11381393012209, Int.negSucc 1191295877843, Int.negSucc 8302459818676, Int.ofNat 14428108188479, Int.negSucc 15696274004300,
    Int.ofNat 11797374305865, Int.negSucc 4538187780094, Int.negSucc 3240526921308, Int.ofNat 8892956464536, Int.negSucc 10131017738065, Int.ofNat 7227918720801, Int.negSucc 1856852530704, Int.negSucc 3600924537193,
    Int.ofNat 6207293241516, Int.negSucc 5475022969834, Int.ofNat 2332622942798, Int.ofNat 1670284348028, Int.negSucc 3595726769271, Int.ofNat 3121182605808, Int.negSucc 1206327905391, Int.negSucc 1124352250869,
    Int.ofNat 1991515932509, Int.negSucc 1201004131491, Int.ofNat 314362958501, Int.ofNat 387882602129, Int.negSucc 799465815352, Int.ofNat 1016350906378, Int.negSucc 322498020359, Int.negSucc 965179659871,
    Int.ofNat 1065496792543, Int.ofNat 642644928231, Int.negSucc 395857228500, Int.negSucc 307781371153, Int.negSucc 326307036363, Int.negSucc 183803180767, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5658345598582, Int.negSucc 11007227967015, Int.ofNat 9861533045908, Int.negSucc 8094312531008, Int.ofNat 5470312410869, Int.negSucc 2249275824399, Int.negSucc 1800576709559, Int.ofNat 6303450516194,
    Int.negSucc 11430820430331, Int.ofNat 16619889032288, Int.negSucc 21909432372455, Int.ofNat 26531733878582, Int.negSucc 30358186068456, Int.ofNat 32534770348305, Int.negSucc 32849264069008, Int.ofNat 30685000857301,
    Int.negSucc 25997457616997, Int.ofNat 18876781207305, Int.negSucc 9768809299869, Int.negSucc 222355088649, Int.ofNat 10077484577039, Int.negSucc 18025405387300, Int.ofNat 22981161580271, Int.negSucc 23722153988531,
    Int.ofNat 20096917894589, Int.negSucc 12794886334979, Int.ofNat 3184096750168, Int.ofNat 6211633759997, Int.negSucc 13401814274499, Int.ofNat 16351341168551, Int.negSucc 14449974029222, Int.ofNat 8726483330253,
    Int.negSucc 760795239967, Int.negSucc 6151859519070, Int.ofNat 10166557632732, Int.negSucc 9959394038958, Int.ofNat 5848503944141, Int.negSucc 426902830245, Int.negSucc 4464804543771, Int.ofNat 6478355050748,
    Int.negSucc 5034723006656, Int.ofNat 1920127608801, Int.ofNat 1687279191058, Int.negSucc 3543105879124, Int.ofNat 2998945982485, Int.negSucc 1332180439292, Int.negSucc 584206282962, Int.ofNat 1789337221418,
    Int.negSucc 1638247956968, Int.ofNat 807486335972, Int.ofNat 202831296099, Int.negSucc 1009743745664, Int.ofNat 1476182859519, Int.negSucc 445243272834, Int.negSucc 1231866147208, Int.ofNat 1108629891398,
    Int.ofNat 658930956320, Int.negSucc 230302618648, Int.negSucc 190490120450, Int.negSucc 438774466354, Int.negSucc 260744047134, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11674162484814, Int.negSucc 23563870336964, Int.ofNat 24261434164644, Int.negSucc 25321749002890, Int.ofNat 26750491673178, Int.negSucc 28323230380414, Int.ofNat 30012832502358, Int.negSucc 31451765706850,
    Int.ofNat 32598500353514, Int.negSucc 32934995937227, Int.ofNat 32456685066133, Int.negSucc 30565825281465, Int.ofNat 27402409346830, Int.negSucc 22477547179547, Int.ofNat 16224096829712, Int.negSucc 8544000533854,
    Int.ofNat 250830802607, Int.ofNat 8139233058666, Int.negSucc 15593476849604, Int.ofNat 21083227815080, Int.negSucc 23908022070809, Int.ofNat 23136194623812, Int.negSucc 19144323543527, Int.ofNat 11967760309240,
    Int.negSucc 3293681130785, Int.negSucc 5540338162741, Int.ofNat 12563892758445, Int.negSucc 16061541788094, Int.ofNat 15702107590726, Int.negSucc 11087404834151, Int.ofNat 4326880128786, Int.ofNat 3061680176207,
    Int.negSucc 8570318493667, Int.ofNat 10463355637483, Int.negSucc 8917559566286, Int.ofNat 4216637359757, Int.ofNat 1055125098786, Int.negSucc 4978328769238, Int.ofNat 6457766420806, Int.negSucc 4733582890296,
    Int.ofNat 1598024252232, Int.ofNat 1569682887390, Int.negSucc 3502304146147, Int.ofNat 3291349146261, Int.negSucc 1640083609420, Int.negSucc 260803106481, Int.ofNat 1825374712205, Int.negSucc 2272796064575,
    Int.ofNat 1238804084099, Int.ofNat 400105155737, Int.negSucc 1319708337613, Int.ofNat 1578329279988, Int.negSucc 415598896156, Int.negSucc 1218214886187, Int.ofNat 1016656886644, Int.ofNat 486288945078,
    Int.ofNat 6886991370, Int.ofNat 13170415352, Int.negSucc 567166727568, Int.negSucc 355560064274, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15799372492382, Int.ofNat 31619453200705, Int.negSucc 31275743810359, Int.ofNat 30904000918951, Int.negSucc 30060493156494, Int.ofNat 28992011409535, Int.negSucc 27269071058137, Int.ofNat 25041551794393,
    Int.negSucc 21982758540396, Int.ofNat 18160124974683, Int.negSucc 13484017740384, Int.ofNat 7981005863012, Int.negSucc 1956564243773, Int.negSucc 4552095107546, Int.ofNat 10744925130004, Int.negSucc 16566801181435,
    Int.ofNat 20826999342754, Int.negSucc 23559806774776, Int.ofNat 23619797143006, Int.negSucc 21353865971477, Int.ofNat 16361234734409, Int.negSucc 9461114936988, Int.ofNat 1526041275521, Int.ofNat 6388241725612,
    Int.negSucc 12435745340463, Int.ofNat 16091829185869, Int.negSucc 15886714640849, Int.ofNat 12586557753791, Int.negSucc 6551727798455, Int.negSucc 461345978121, Int.ofNat 6417554811459, Int.negSucc 10181033711382,
    Int.ofNat 10254032831373, Int.negSucc 7398764021932, Int.ofNat 2576736597399, Int.ofNat 2518844665362, Int.negSucc 5700731113800, Int.ofNat 6510405087703, Int.negSucc 4669307723858, Int.ofNat 1250638181838,
    Int.ofNat 1923207126873, Int.negSucc 3796993170953, Int.ofNat 3814530278273, Int.negSucc 1860360986177, Int.negSucc 509633761761, Int.ofNat 2168372725899, Int.negSucc 2709961436684, Int.ofNat 1399354633525,
    Int.ofNat 796419476030, Int.negSucc 1579850778130, Int.ofNat 1358050916317, Int.negSucc 311109020896, Int.negSucc 914751584915, Int.ofNat 835316080477, Int.ofNat 118307136534, Int.ofNat 290886018614,
    Int.ofNat 300798787860, Int.negSucc 704890866688, Int.negSucc 466178750937, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5469769736981, Int.negSucc 10832691727012, Int.ofNat 9912251749326, Int.negSucc 8774958750473, Int.ofNat 6799125352138, Int.negSucc 4616550593009, Int.ofNat 1593467471801, Int.ofNat 1556714984196,
    Int.negSucc 5435710369297, Int.ofNat 9213762004355, Int.negSucc 13386238505436, Int.ofNat 17021464796956, Int.negSucc 20430171572173, Int.ofNat 22695799031255, Int.negSucc 23914030445176, Int.ofNat 23443387025325,
    Int.negSucc 21236687708155, Int.ofNat 17288289271017, Int.negSucc 11581250679298, Int.ofNat 5004611174906, Int.ofNat 2272719682083, Int.negSucc 8649589034472, Int.ofNat 13833917365816, Int.negSucc 16350274743624,
    Int.ofNat 16143660348636, Int.negSucc 13005545923270, Int.ofNat 7493138117803, Int.negSucc 1072545996225, Int.negSucc 5233316364833, Int.ofNat 9485498669096, Int.negSucc 11016168145477, Int.ofNat 9480091654871,
    Int.negSucc 5321384199372, Int.ofNat 312941043619, Int.ofNat 4297908647955, Int.negSucc 6839968692081, Int.ofNat 6577272106011, Int.negSucc 4180687565671, Int.ofNat 440158392941, Int.ofNat 2956173531616,
    Int.negSucc 4357280365373, Int.ofNat 3981382657072, Int.negSucc 1658721231581, Int.negSucc 1212279613329, Int.ofNat 2619763983618, Int.negSucc 2671028151003, Int.ofNat 1240878985543, Int.ofNat 1074437486315,
    Int.negSucc 1662842529192, Int.ofNat 1028710252252, Int.negSucc 245473476689, Int.negSucc 434832937600, Int.ofNat 645220864678, Int.negSucc 393623025322, Int.ofNat 581482781940, Int.ofNat 652164312778,
    Int.negSucc 842458142261, Int.negSucc 587790599007, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 7833677417392, Int.negSucc 15886483343649, Int.ofNat 16361353702419, Int.negSucc 17224051880496, Int.ofNat 18281889073190, Int.negSucc 19566185143887, Int.ofNat 20907971476499, Int.negSucc 22183567907276,
    Int.ofNat 23285708442501, Int.negSucc 23897745692918, Int.ofNat 24029843233149, Int.negSucc 23185682384128, Int.ofNat 21574224972830, Int.negSucc 18622226247898, Int.ofNat 14827513147063, Int.negSucc 9740469343894,
    Int.ofNat 4181396359318, Int.ofNat 1946247506782, Int.negSucc 7634051942015, Int.ofNat 12532922719193, Int.negSucc 15830897693386, Int.ofNat 16960563157925, Int.negSucc 15834557098473, Int.ofNat 12210070928741,
    Int.negSucc 6989402691194, Int.ofNat 736289522502, Int.ofNat 5147377771125, Int.negSucc 9468934603217, Int.ofNat 11513356014225, Int.negSucc 10481117344292, Int.ofNat 7172420263072, Int.negSucc 2212634212334,
    Int.negSucc 2833060629012, Int.ofNat 6274308939900, Int.negSucc 7610710334059, Int.ofNat 6058976402421, Int.negSucc 2687719424551, Int.negSucc 994463296403, Int.ofNat 4134611406793, Int.negSucc 4736910345616,
    Int.ofNat 3430177423136, Int.negSucc 973561715392, Int.negSucc 1889703604492, Int.ofNat 2893963320577, Int.negSucc 2240547554003, Int.ofNat 907459430883, Int.ofNat 1030545951597, Int.negSucc 1556208526623,
    Int.ofNat 859333781831, Int.negSucc 304228745399, Int.ofNat 20682174645, Int.ofNat 534939781598, Int.negSucc 945432781305, Int.ofNat 830124493081, Int.ofNat 1029378267996, Int.negSucc 968390077304,
    Int.negSucc 712852428583, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11681603831765, Int.ofNat 23423953998008, Int.negSucc 23167416455814, Int.ofNat 22987233681351, Int.negSucc 22412695543236, Int.ofNat 21785201013746, Int.negSucc 20630498205276, Int.ofNat 19234253349232,
    Int.negSucc 17175495923332, Int.ofNat 14687000502992, Int.negSucc 11495556419933, Int.ofNat 7793042514503, Int.negSucc 3575233667693, Int.negSucc 991484260755, Int.ofNat 5545891253724, Int.negSucc 9949741925314,
    Int.ofNat 13503579586841, Int.negSucc 16147580506895, Int.ofNat 17100259127227, Int.negSucc 16480219894376, Int.ofNat 13907910703201, Int.negSucc 9755277481649, Int.ofNat 4512440201127, Int.ofNat 1291406625698,
    Int.negSucc 6317589099356, Int.ofNat 10221122541507, Int.negSucc 11661646044796, Int.ofNat 10853910350068, Int.negSucc 7724360881364, Int.ofNat 2997786114021, Int.ofNat 1725864763296, Int.negSucc 5853098237445,
    Int.ofNat 7583561959194, Int.negSucc 7045506602159, Int.ofNat 4497557280041, Int.negSucc 492178325243, Int.negSucc 2638284400670, Int.ofNat 4729234330184, Int.negSucc 4550189551821, Int.ofNat 2400146467233,
    Int.negSucc 75158095335, Int.negSucc 2172303681399, Int.ofNat 2869328420803, Int.negSucc 1789418655591, Int.ofNat 613379518405, Int.ofNat 742215629855, Int.negSucc 1378504720155, Int.ofNat 1009562646540,
    Int.negSucc 491516074304, Int.ofNat 245027967745, Int.ofNat 567820686775, Int.negSucc 1405738468304, Int.ofNat 990511807750, Int.ofNat 1382017422636, Int.negSucc 1070717912415, Int.negSucc 831661166680,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3898953712219, Int.negSucc 7735621904085, Int.ofNat 7090153375227, Int.negSucc 6319174960621, Int.ofNat 4948235778671, Int.negSucc 3460788779939, Int.ofNat 1371208302747, Int.ofNat 782286799020,
    Int.negSucc 3465630783110, Int.ofNat 6070272511819, Int.negSucc 8983931243483, Int.ofNat 11552019841690, Int.negSucc 14009371294995, Int.ofNat 15754348602560, Int.negSucc 16808859176106, Int.ofNat 16820454782206,
    Int.negSucc 15597385754254, Int.ofNat 13294347099786, Int.negSucc 9596574770246, Int.ofNat 5340428971860, Int.negSucc 248777651668, Int.negSucc 4312106354078, Int.ofNat 8444241456930, Int.negSucc 10900271652846,
    Int.ofNat 11605932994185, Int.negSucc 10361345563996, Int.ofNat 7071156415230, Int.negSucc 3022604445904, Int.negSucc 1723413777560, Int.ofNat 5264778035915, Int.negSucc 7367129658077, Int.ofNat 7398854320853,
    Int.negSucc 5135947102600, Int.ofNat 2152460522196, Int.ofNat 1529222933393, Int.negSucc 3872000001237, Int.ofNat 4571141718979, Int.negSucc 3821836772917, Int.ofNat 1431553971014, Int.ofNat 707403272417,
    Int.negSucc 2145572892178, Int.ofNat 2672561635481, Int.negSucc 1633993066853, Int.ofNat 464425368725, Int.ofNat 520746717043, Int.negSucc 1302513620305, Int.ofNat 1423298284066, Int.negSucc 718940914220,
    Int.ofNat 117513905646, Int.ofNat 755988488418, Int.negSucc 1654560009491, Int.ofNat 1029907138166, Int.ofNat 1656612352291, Int.negSucc 1138824760370, Int.negSucc 933497227907, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5653362200662, Int.negSucc 11424385980915, Int.ofNat 11741893329932, Int.negSucc 12254707778753, Int.ofNat 12940989543727, Int.negSucc 13696781160208, Int.ofNat 14564826073526, Int.negSucc 15279984763554,
    Int.ofNat 16003235143932, Int.negSucc 16258376292398, Int.ofNat 16384131094292, Int.negSucc 15683018849460, Int.ofNat 14730152732792, Int.negSucc 12672665704184, Int.ofNat 10351909809972, Int.negSucc 6927053751140,
    Int.ofNat 3449377717959, Int.ofNat 662083319095, Int.negSucc 4360357773612, Int.ofNat 7738849047391, Int.negSucc 10148312629117, Int.ofNat 11153648717924, Int.negSucc 10937067130842, Int.ofNat 8810656249754,
    Int.negSucc 5908275014310, Int.ofNat 1807224071694, Int.ofNat 1978021920080, Int.negSucc 5204767658633, Int.ofNat 7139642597655, Int.negSucc 7031511989038, Int.ofNat 5731929406494, Int.negSucc 2723948843779,
    Int.negSucc 263604230894, Int.ofNat 2888325065130, Int.negSucc 4427309205152, Int.ofNat 4085011146723, Int.negSucc 2864197430177, Int.ofNat 748758552604, Int.ofNat 1289579065283, Int.negSucc 2214217410070,
    Int.ofNat 2519228954527, Int.negSucc 1734867913583, Int.ofNat 369892445886, Int.ofNat 677472358207, Int.negSucc 1434174814894, Int.ofNat 1850403935871, Int.negSucc 845281730641, Int.negSucc 338759184980,
    Int.ofNat 1052881613389, Int.negSucc 1621875085260, Int.ofNat 937724115047, Int.ofNat 1808293474299, Int.negSucc 1165245711619, Int.negSucc 1008177006139, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7430852995079, Int.ofNat 15061553951104, Int.negSucc 14704573039449, Int.ofNat 14722446794835, Int.negSucc 14137172553846, Int.ofNat 13854224039871, Int.negSucc 12893429976878, Int.ofNat 12123975833810,
    Int.negSucc 10614994296967, Int.ofNat 9172301180592, Int.negSucc 7011198138066, Int.ofNat 4823223267288, Int.negSucc 2110384959069, Int.negSucc 629357504865, Int.ofNat 3457338293426, Int.negSucc 6173531466228,
    Int.ofNat 8322806815483, Int.negSucc 10107464217108, Int.ofNat 10655699330761, Int.negSucc 10611881742324, Int.ofNat 9037213275485, Int.negSucc 6890427685479, Int.ofNat 3682125698698, Int.negSucc 314300607983,
    Int.negSucc 2877176711923, Int.ofNat 5567888434600, Int.negSucc 6761790595439, Int.ofNat 7016456369730, Int.negSucc 5477023098430, Int.ofNat 3233967032568, Int.negSucc 421093584094, Int.negSucc 2260611328486,
    Int.ofNat 3797623685275, Int.negSucc 4445593172294, Int.ofNat 3602004436072, Int.negSucc 1868165679134, Int.ofNat 46300951084, Int.ofNat 1838546521249, Int.negSucc 2622477483925, Int.ofNat 2466961455982,
    Int.negSucc 1709486601854, Int.ofNat 120538379655, Int.ofNat 1275990933351, Int.negSucc 1728727229947, Int.ofNat 1986765404345, Int.negSucc 747424878203, Int.negSucc 962999046450, Int.ofNat 1368126860854,
    Int.negSucc 1311268908823, Int.ofNat 728609668862, Int.ofNat 1811352140931, Int.negSucc 1147006868344, Int.negSucc 1047713359321, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2111326648455, Int.negSucc 4135069018160, Int.ofNat 3792235157530, Int.negSucc 3287317391962, Int.ofNat 2496529104775, Int.negSucc 1589757366181, Int.ofNat 352241838402, Int.ofNat 903689709598,
    Int.negSucc 2517192975054, Int.ofNat 3978038809907, Int.negSucc 5761927736949, Int.ofNat 7140703216935, Int.negSucc 8707927241498, Int.ofNat 9570823960261, Int.negSucc 10382903538134, Int.ofNat 10249814301852,
    Int.negSucc 9785913744581, Int.ofNat 8367219855468, Int.negSucc 6440178675823, Int.ofNat 3944975356055, Int.negSucc 1035451129299, Int.negSucc 1661237886672, Int.ofNat 4342553704607, Int.negSucc 5958072270601,
    Int.ofNat 6974185123210, Int.negSucc 6584797491173, Int.ofNat 5279219470961, Int.negSucc 3163320651298, Int.ofNat 471496511747, Int.ofNat 1812354348848, Int.negSucc 3741923196586, Int.ofNat 4477946915469,
    Int.negSucc 4046873214906, Int.ofNat 2863558489299, Int.negSucc 722503613211, Int.negSucc 1070157345540, Int.ofNat 2484063252006, Int.negSucc 3121258046493, Int.ofNat 2321431399357, Int.negSucc 1156570177945,
    Int.negSucc 426681041321, Int.ofNat 2055289096727, Int.negSucc 2001854976210, Int.ofNat 1648943187661, Int.negSucc 385293422067, Int.negSucc 1524526176884, Int.ofNat 1598973993951, Int.negSucc 799234098442,
    Int.ofNat 438951798909, Int.ofNat 1665524973477, Int.negSucc 1086173005255, Int.negSucc 1047713359321, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3622132420859, Int.negSucc 7456562052053, Int.ofNat 7487146555454, Int.negSucc 7921844286284, Int.ofNat 8154508107340, Int.negSucc 8724927945919, Int.ofNat 9053068188746, Int.negSucc 9595307246656,
    Int.ofNat 9840364334842, Int.negSucc 10111010925981, Int.ofNat 10032951133274, Int.negSucc 9740726173355, Int.ofNat 9089770078536, Int.negSucc 7987834410932, Int.ofNat 6614480671276, Int.negSucc 4658643287437,
    Int.ofNat 2664931378047, Int.negSucc 186294165711, Int.negSucc 1960396253377, Int.ofNat 4198439248654, Int.negSucc 5722716134743, Int.ofNat 6748401519821, Int.negSucc 6899612217655, Int.ofNat 6088500680325,
    Int.negSucc 4670116880240, Int.ofNat 2374171866238, Int.negSucc 115422221514, Int.negSucc 2213653506129, Int.ofNat 3897533480787, Int.negSucc 4564115133558, Int.ofNat 4510042425110, Int.negSucc 3053239999068,
    Int.ofNat 1374297386555, Int.ofNat 716730275723, Int.negSucc 2484326242051, Int.ofNat 3053109469911, Int.negSucc 3127435165319, Int.ofNat 1792622033089, Int.negSucc 19005960815, Int.negSucc 1201853386682,
    Int.ofNat 2580743992485, Int.negSucc 2030595171837, Int.ofNat 879756803560, Int.ofNat 172914078839, Int.negSucc 1819409755449, Int.ofNat 1665559756208, Int.negSucc 210321924785, Int.ofNat 117900465523,
    Int.ofNat 1396027845075, Int.negSucc 989465203905, Int.negSucc 1008177006139, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6452681640855, Int.ofNat 12903181273211, Int.negSucc 12575612082534, Int.ofNat 12241837009857, Int.negSucc 11519350048477, Int.ofNat 10790586936647, Int.negSucc 9563339964856, Int.ofNat 8348267089656,
    Int.negSucc 6517236197574, Int.ofNat 4762655131056, Int.negSucc 2332449163635, Int.ofNat 119496406963, Int.ofNat 2684436950686, Int.negSucc 5039752052113, Int.ofNat 7679891940472, Int.negSucc 9586112794245,
    Int.ofNat 11243919329571, Int.negSucc 11947879081281, Int.ofNat 11785518534715, Int.negSucc 10706162754765, Int.ofNat 8376858250859, Int.negSucc 5586177463404, Int.ofNat 1779268227988, Int.ofNat 1669093163460,
    Int.negSucc 5133224443874, Int.ofNat 7461943085801, Int.negSucc 8467926510337, Int.ofNat 8210918582279, Int.negSucc 5973033636336, Int.ofNat 3269307560636, Int.ofNat 482370642493, Int.negSucc 3524607118064,
    Int.ofNat 5468435111851, Int.negSucc 6217332468863, Int.ofNat 4577608562224, Int.negSucc 2384105635101, Int.negSucc 692540580881, Int.ofNat 3378637120396, Int.negSucc 3969163082798, Int.ofNat 3914098166006,
    Int.negSucc 1642882725541, Int.negSucc 930578745553, Int.ofNat 2146907484052, Int.negSucc 3103332580466, Int.ofNat 1806900336776, Int.ofNat 474925542503, Int.negSucc 767516644980, Int.ofNat 1760186921220,
    Int.negSucc 867045789962, Int.negSucc 933497227907, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r0_e0_M : List (List Int) := c2_LHA_4_r0_e0_p0 ++ c2_LHA_4_r0_e0_p1 ++ c2_LHA_4_r0_e0_p2 ++ c2_LHA_4_r0_e0_p3 ++ c2_LHA_4_r0_e0_p4 ++ c2_LHA_4_r0_e0_p5 ++ c2_LHA_4_r0_e0_p6
private def c2_LHA_4_r0_e0 : List (List Int) × Nat := (c2_LHA_4_r0_e0_M, 98079591757778318)
private def c2_LHA_4_r0 : List (List (List Int) × Nat) := [c2_LHA_4_r0_e0]

private def c2_LHA_4_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 71037122348266892, Int.ofNat 129287288096644591, Int.negSucc 95459392179331553, Int.ofNat 52126580117691059, Int.negSucc 12730747734884447, Int.negSucc 12879037283134311, Int.ofNat 21695344601496968, Int.negSucc 17316279132098267,
    Int.ofNat 6911090596811740, Int.ofNat 2644234073939130, Int.negSucc 7468524654140308, Int.ofNat 7252674694567465, Int.negSucc 4053060650459420, Int.ofNat 437961860520670, Int.ofNat 1901535392141112, Int.negSucc 2569428865475429,
    Int.ofNat 2083241304434695, Int.negSucc 1213246489870231, Int.ofNat 499957259288815, Int.negSucc 118379487686934, Int.negSucc 5187296285437, Int.ofNat 12149872304253, Int.ofNat 1245150218400, Int.negSucc 4049474523902,
    Int.ofNat 339556299436, Int.ofNat 1606409309763, Int.negSucc 670311121667, Int.negSucc 455620467476, Int.ofNat 333299709173, Int.ofNat 301867772666, Int.negSucc 375043740699, Int.negSucc 68105120958,
    Int.ofNat 412303429072, Int.negSucc 250165907596, Int.negSucc 108002615352, Int.ofNat 255065904802, Int.negSucc 89102197736, Int.negSucc 141111205011, Int.ofNat 141665745055, Int.ofNat 24624847854,
    Int.negSucc 178995956193, Int.ofNat 125409468772, Int.ofNat 59906148514, Int.negSucc 165728986663, Int.ofNat 131293428633, Int.ofNat 35265781995, Int.negSucc 127115262236, Int.ofNat 97126654027,
    Int.negSucc 17808001717, Int.negSucc 74536938099, Int.ofNat 75725334912, Int.negSucc 36381363078, Int.negSucc 2355568595, Int.ofNat 87651450474, Int.negSucc 71557669198, Int.negSucc 21484754116,
    Int.ofNat 84998166693, Int.negSucc 83658537443, Int.negSucc 70164662189, Int.ofNat 139310582964, Int.ofNat 75804776940, Int.negSucc 108451294397, Int.negSucc 83705405436, Int.ofNat 42237913593,
    Int.ofNat 82551598849, Int.ofNat 20458476371, Int.negSucc 55220775013, Int.negSucc 46385819701, Int.ofNat 23450298613, Int.ofNat 58446918864, Int.ofNat 40834615868, Int.ofNat 4664620291,
    Int.negSucc 25088429918, Int.negSucc 32951785890, Int.negSucc 26567573429, Int.negSucc 17008020392, Int.negSucc 8590681727, Int.negSucc 3894736710, Int.negSucc 1456027514, Int.negSucc 508354042
],
  [
    Int.ofNat 103649771738162045, Int.negSucc 186258604158900246, Int.ofNat 130965022849607194, Int.negSucc 61247543685253548, Int.negSucc 71200862751891, Int.ofNat 36795158308897387, Int.negSucc 44859333525871694, Int.ofNat 31592557029001853,
    Int.negSucc 10085048097287778, Int.negSucc 7722907943891145, Int.ofNat 15665030427398066, Int.negSucc 14059215686989031, Int.ofNat 7258088026267722, Int.negSucc 184372929351432, Int.negSucc 4131182143929251, Int.ofNat 5160835569844285,
    Int.negSucc 4040552544968553, Int.ofNat 2286345519293129, Int.negSucc 907727383196131, Int.ofNat 196039878117577, Int.ofNat 20628674928108, Int.negSucc 24060736987843, Int.negSucc 3612211144843, Int.ofNat 8144785279069,
    Int.negSucc 567779999361, Int.negSucc 3006578297010, Int.ofNat 943551206256, Int.ofNat 1159820416363, Int.negSucc 663268405748, Int.negSucc 735927000193, Int.ofNat 1000302247139, Int.negSucc 85473237581,
    Int.negSucc 586520326488, Int.ofNat 440222933501, Int.ofNat 113390598136, Int.negSucc 240010211269, Int.negSucc 121182929569, Int.ofNat 388587431419, Int.negSucc 201506991375, Int.negSucc 355832708011,
    Int.ofNat 610308713919, Int.negSucc 311618808777, Int.negSucc 287954992693, Int.ofNat 661051560368, Int.negSucc 390858599230, Int.negSucc 162579586180, Int.ofNat 551936401498, Int.negSucc 408991025490,
    Int.negSucc 114160532440, Int.ofNat 418833354848, Int.negSucc 316849115241, Int.negSucc 88604629913, Int.ofNat 363672160001, Int.negSucc 134955577330, Int.negSucc 144128982436, Int.ofNat 184294745384,
    Int.negSucc 20452770680, Int.negSucc 177733350142, Int.ofNat 3698297192, Int.ofNat 180095581979, Int.ofNat 126294488107, Int.negSucc 138125182167, Int.negSucc 206294354882, Int.ofNat 65233287526,
    Int.ofNat 201871376587, Int.ofNat 26004142676, Int.negSucc 121368562916, Int.negSucc 77063854619, Int.ofNat 41436559435, Int.ofNat 114344560743, Int.ofNat 86720585326, Int.ofNat 5185044610,
    Int.negSucc 49409841477, Int.negSucc 65353868780, Int.negSucc 53986797977, Int.negSucc 33138510750, Int.negSucc 17535324263, Int.negSucc 7534560185, Int.negSucc 2974757057, Int.negSucc 978730885
],
  [
    Int.negSucc 11090373024889192, Int.ofNat 12675829905450928, Int.ofNat 11252984093937122, Int.negSucc 38256751869155341, Int.ofNat 56062664227719259, Int.negSucc 57443764566069110, Int.ofNat 43135569392683411, Int.negSucc 20472975568976778,
    Int.negSucc 996813351109117, Int.ofNat 14206177875797792, Int.negSucc 17125998981025861, Int.ofNat 12355820951896525, Int.negSucc 4657862035638108, Int.negSucc 1792363388619812, Int.ofNat 4996299245023913, Int.negSucc 5151001239395242,
    Int.ofNat 3637648555599846, Int.negSucc 1871656602455957, Int.ofNat 646006447093313, Int.negSucc 85864173931921, Int.negSucc 45437590080536, Int.ofNat 21378474839288, Int.ofNat 6890743081808, Int.negSucc 7755468607418,
    Int.negSucc 721491351938, Int.ofNat 3414514509665, Int.negSucc 861512359441, Int.negSucc 1104606152940, Int.ofNat 477082585726, Int.ofNat 767315828281, Int.negSucc 682059037650, Int.negSucc 289382483425,
    Int.ofNat 868841668002, Int.negSucc 426379271614, Int.negSucc 285738463478, Int.ofNat 495647584158, Int.negSucc 121272464777, Int.negSucc 299038194055, Int.ofNat 235428532621, Int.ofNat 107325460146,
    Int.negSucc 360820448470, Int.ofNat 195347434553, Int.ofNat 179993669628, Int.negSucc 339564526194, Int.ofNat 216012952030, Int.ofNat 123918394729, Int.negSucc 267633668443, Int.ofNat 161257384887,
    Int.ofNat 6029328751, Int.negSucc 161164566788, Int.ofNat 129626927433, Int.negSucc 43013621107, Int.negSucc 11264358765, Int.ofNat 158751993710, Int.negSucc 127249170718, Int.negSucc 44165130928,
    Int.ofNat 159287250809, Int.negSucc 161025359212, Int.negSucc 135678986044, Int.ofNat 277828852430, Int.ofNat 149260924321, Int.negSucc 222577298979, Int.negSucc 165711802430, Int.ofNat 92155469319,
    Int.ofNat 164557894336, Int.ofNat 35210258415, Int.negSucc 111539237942, Int.negSucc 90260175260, Int.ofNat 49446940661, Int.ofNat 117702524936, Int.ofNat 80087025521, Int.ofNat 7351567877,
    Int.negSucc 51091373924, Int.negSucc 65988443369, Int.negSucc 52695374087, Int.negSucc 33523385263, Int.negSucc 16852661695, Int.negSucc 7596592563, Int.negSucc 2830787167, Int.negSucc 982185190
],
  [
    Int.negSucc 81939156119459205, Int.ofNat 159941332560084528, Int.negSucc 147605618264902440, Int.ofNat 126072048553066050, Int.negSucc 95985620082925371, Int.ofNat 60724591407676366, Int.negSucc 26118819217015001, Int.negSucc 1480903984986128,
    Int.ofNat 17738628989235285, Int.negSucc 22017012881782925, Int.ofNat 17298873022972931, Int.negSucc 8509286264644874, Int.ofNat 272782675857906, Int.ofNat 4711797552770189, Int.negSucc 6044118715551389, Int.ofNat 4901248940403856,
    Int.negSucc 2896841372272893, Int.ofNat 1203572299331000, Int.negSucc 256187240291142, Int.negSucc 64030297614976, Int.ofNat 71778069753451, Int.negSucc 13663991052576, Int.negSucc 11985464259854, Int.ofNat 6808404695150,
    Int.ofNat 2229071841086, Int.negSucc 3225076708048, Int.negSucc 56995677168, Int.ofNat 1501918406037, Int.negSucc 273188503710, Int.negSucc 1019418485561, Int.ofNat 826603972219, Int.ofNat 217786168991,
    Int.negSucc 643598585239, Int.ofNat 261308559788, Int.ofNat 264479141714, Int.negSucc 211428900219, Int.negSucc 244338675115, Int.ofNat 434324917943, Int.negSucc 121522692764, Int.negSucc 459773778687,
    Int.ofNat 619738898085, Int.negSucc 216575541047, Int.negSucc 386344362489, Int.ofNat 671671086427, Int.negSucc 312683585748, Int.negSucc 248209524949, Int.ofNat 567774697001, Int.negSucc 358527251437,
    Int.negSucc 175957236606, Int.ofNat 438491245356, Int.negSucc 287936316109, Int.negSucc 126641457679, Int.ofNat 381865705509, Int.negSucc 124969848127, Int.negSucc 171268323705, Int.ofNat 201119627436,
    Int.negSucc 16004057473, Int.negSucc 199549604600, Int.ofNat 21747314632, Int.ofNat 195376365497, Int.ofNat 103622810096, Int.negSucc 147940933954, Int.negSucc 192764358406, Int.ofNat 73280773811,
    Int.ofNat 199747373190, Int.ofNat 18967892437, Int.negSucc 125974076531, Int.negSucc 72366982405, Int.ofNat 48065041009, Int.ofNat 114868051139, Int.ofNat 83573464811, Int.ofNat 1619968042,
    Int.negSucc 51551161189, Int.negSucc 65334915006, Int.negSucc 53110419744, Int.negSucc 32197457775, Int.negSucc 16840599995, Int.negSucc 7181134242, Int.negSucc 2801624636, Int.negSucc 916639748
],
  [
    Int.ofNat 124392824069271158, Int.negSucc 234999600773754463, Int.ofNat 196618766307106666, Int.negSucc 141813119820244802, Int.ofNat 81832873128274613, Int.negSucc 28065175939126963, Int.negSucc 10913477011766221, Int.ofNat 31357258313755291,
    Int.negSucc 34753650705433757, Int.ofNat 26512703980915555, Int.negSucc 13541786622135631, Int.ofNat 1748052943818518, Int.ofNat 5555455892200368, Int.negSucc 7889568046508754, Int.ofNat 6723462080914568, Int.negSucc 4142717364375485,
    Int.ofNat 1774477262444678, Int.negSucc 343531946057329, Int.negSucc 188012471326112, Int.ofNat 206859538800870, Int.negSucc 81151591154838, Int.negSucc 2481404566973, Int.ofNat 17661979812465, Int.negSucc 4277961503063,
    Int.negSucc 4725174129707, Int.ofNat 3261641277482, Int.ofNat 692452208357, Int.negSucc 1429155118947, Int.negSucc 206333944353, Int.ofNat 1162532426764, Int.negSucc 378623419180, Int.negSucc 732316390778,
    Int.ofNat 927079075971, Int.negSucc 172382147103, Int.negSucc 465324741888, Int.ofNat 413614694004, Int.ofNat 51559100058, Int.negSucc 321857709584, Int.ofNat 72022362107, Int.ofNat 272004925241,
    Int.negSucc 343730259511, Int.ofNat 15340290623, Int.ofNat 350241957261, Int.negSucc 342494229244, Int.ofNat 64746131171, Int.ofNat 277063589288, Int.negSucc 292253092551, Int.ofNat 53319893020,
    Int.ofNat 127527116990, Int.negSucc 187441206671, Int.ofNat 57866530971, Int.ofNat 44794124311, Int.negSucc 25449210945, Int.ofNat 104831907358, Int.negSucc 79712778012, Int.negSucc 44488313226,
    Int.ofNat 124132516952, Int.negSucc 141734731920, Int.negSucc 118925277759, Int.ofNat 272928439967, Int.ofNat 140704679845, Int.negSucc 237360258680, Int.negSucc 159893095690, Int.ofNat 114271738957,
    Int.ofNat 162397573728, Int.ofNat 17954463560, Int.negSucc 114370238464, Int.negSucc 82163873612, Int.ofNat 56890559593, Int.ofNat 119681553091, Int.ofNat 75186384758, Int.ofNat 1456406368,
    Int.negSucc 53688381204, Int.negSucc 66114808572, Int.negSucc 51341821415, Int.negSucc 32052145020, Int.negSucc 15889595346, Int.negSucc 7038618818, Int.negSucc 2597863366, Int.negSucc 884431864
],
  [
    Int.negSucc 98060609864899851, Int.ofNat 179327742030143601, Int.negSucc 133874482101316310, Int.ofNat 72731926660753469, Int.negSucc 12244627704778268, Int.negSucc 33453627012942467, Int.ofNat 56713757267282345, Int.negSucc 57809133875694928,
    Int.ofNat 43333592661335891, Int.negSucc 22636893599793362, Int.ofNat 4033880468961793, Int.ofNat 7683393732292218, Int.negSucc 11752696695047756, Int.ofNat 10286404376870854, Int.negSucc 6406056109589638, Int.ofNat 2662940438331269,
    Int.negSucc 308634216027407, Int.negSucc 591090027943536, Int.ofNat 589873468706009, Int.negSucc 294110061876950, Int.ofNat 60193465642032, Int.ofNat 25745449630347, Int.negSucc 21303882498921, Int.negSucc 299828387855,
    Int.ofNat 6967381747869, Int.negSucc 2171563609712, Int.negSucc 2149421466274, Int.ofNat 1644011208465, Int.ofNat 692933881561, Int.negSucc 1368492408950, Int.ofNat 289840527796, Int.ofNat 776465475081,
    Int.negSucc 611626118208, Int.negSucc 148623826401, Int.ofNat 502433340286, Int.negSucc 84630765035, Int.negSucc 483443972773, Int.ofNat 466548440903, Int.ofNat 72965471982, Int.negSucc 639741447022,
    Int.ofNat 582725541680, Int.negSucc 1014871196, Int.negSucc 556894539273, Int.ofNat 644829683037, Int.negSucc 132825222392, Int.negSucc 401889820688, Int.ofNat 563277731233, Int.negSucc 237580457858,
    Int.negSucc 289325202029, Int.ofNat 453089087502, Int.negSucc 215557694671, Int.negSucc 196350667144, Int.ofNat 401887714118, Int.negSucc 97041948450, Int.negSucc 220553274778, Int.ofNat 225620173503,
    Int.negSucc 3841655001, Int.negSucc 238836481529, Int.ofNat 54358568410, Int.ofNat 225054757264, Int.ofNat 58211086370, Int.negSucc 167514748265, Int.negSucc 163089461860, Int.ofNat 89203818622,
    Int.ofNat 192685629115, Int.ofNat 4911657132, Int.negSucc 133495522001, Int.negSucc 62487429943, Int.ofNat 60969910321, Int.ofNat 115244037090, Int.ofNat 76793792719, Int.negSucc 5366885685,
    Int.negSucc 55506457255, Int.negSucc 65090545941, Int.negSucc 51266834144, Int.negSucc 30338021087, Int.negSucc 15499715316, Int.negSucc 6511359797, Int.negSucc 2479421209, Int.negSucc 802366763
],
  [
    Int.ofNat 25300801377490747, Int.negSucc 37406229967220136, Int.ofNat 2879905465614630, Int.ofNat 40000817686311809, Int.negSucc 75875491849578015, Int.ofNat 93215294363940106, Int.negSucc 88390343232374902, Int.ofNat 65999558387795329,
    Int.negSucc 35786142045423090, Int.ofNat 8003397931775969, Int.ofNat 10485983019997743, Int.negSucc 17847148456850328, Int.ofNat 16473035337813531, Int.negSucc 10726954710694702, Int.ofNat 4621097218892981, Int.negSucc 455237068571984,
    Int.negSucc 1321644052719205, Int.ofNat 1421929022810626, Int.negSucc 843347944158035, Int.ofNat 286544704227579, Int.negSucc 5011475096406, Int.negSucc 51059577437697, Int.ofNat 19632155373464, Int.ofNat 7285320434473,
    Int.negSucc 8988967494386, Int.ofNat 670210568320, Int.ofNat 3124149525147, Int.negSucc 1039478527713, Int.negSucc 1540312010602, Int.ofNat 1410384676116, Int.ofNat 397646720295, Int.negSucc 1339114806241,
    Int.ofNat 774146200257, Int.ofNat 313524339007, Int.negSucc 640280443650, Int.ofNat 162113348748, Int.ofNat 321238231740, Int.negSucc 262193490527, Int.negSucc 250259261141, Int.ofNat 498416248790,
    Int.negSucc 230157764329, Int.negSucc 316215594724, Int.ofNat 587496033231, Int.negSucc 276398676480, Int.negSucc 215604131429, Int.ofNat 499757663929, Int.negSucc 280916450952, Int.negSucc 149675346749,
    Int.ofNat 312181206853, Int.negSucc 197271226651, Int.negSucc 78510741165, Int.ofNat 182243044110, Int.negSucc 30548802992, Int.ofNat 3367467406, Int.negSucc 2872047865, Int.negSucc 34228757411,
    Int.ofNat 56997271868, Int.negSucc 109114031195, Int.negSucc 82099687598, Int.ofNat 256843352956, Int.ofNat 121345018087, Int.negSucc 254337208566, Int.negSucc 147709808458, Int.ofNat 147579210879,
    Int.ofNat 157042055379, Int.negSucc 10872229493, Int.negSucc 117526816235, Int.negSucc 66960217296, Int.ofNat 68572823845, Int.ofNat 121477027573, Int.ofNat 66561185753, Int.negSucc 8182455364,
    Int.negSucc 57525524116, Int.negSucc 65914281499, Int.negSucc 48986715937, Int.negSucc 29632123160, Int.negSucc 14362051783, Int.negSucc 6175965203, Int.negSucc 2244213983, Int.negSucc 739631595
],
  [
    Int.ofNat 48652218111068693, Int.negSucc 103330559288025212, Int.ofNat 117597414788757272, Int.negSucc 130671465385868594, Int.ofNat 132403517785227943, Int.negSucc 117088181274276688, Int.ofNat 86201926940553812, Int.negSucc 47493041109038271,
    Int.ofNat 11205563740259067, Int.ofNat 14395304303618383, Int.negSucc 25961156712375759, Int.ofNat 25347964002840367, Int.negSucc 17649159573877259, Int.ofNat 8387098387932851, Int.negSucc 1345964980375144, Int.negSucc 2171839945941324,
    Int.ofNat 2795239647547667, Int.negSucc 1948191967466677, Int.ofNat 869666143437099, Int.negSucc 176446002504948, Int.negSucc 70137046697786, Int.ofNat 67014861583228, Int.negSucc 9445277467538, Int.negSucc 15657145242253,
    Int.ofNat 8989812197943, Int.ofNat 2352851350656, Int.negSucc 4454408183046, Int.ofNat 466119455790, Int.ofNat 2209020089136, Int.negSucc 1204160599638, Int.negSucc 841985106358, Int.ofNat 1351961625245,
    Int.negSucc 212814592156, Int.negSucc 799522696554, Int.ofNat 653744786568, Int.ofNat 246502622377, Int.negSucc 774385078100, Int.ofNat 358915446950, Int.ofNat 418907848482, Int.negSucc 810261725533,
    Int.ofNat 390465131465, Int.ofNat 358957996080, Int.negSucc 726003457038, Int.ofNat 487445202712, Int.ofNat 175848139480, Int.negSucc 572867771377, Int.ofNat 467402097820, Int.negSucc 18813476140,
    Int.negSucc 423364562264, Int.ofNat 413127809387, Int.negSucc 78003604998, Int.negSucc 278789484935, Int.ofNat 390547033815, Int.negSucc 38898766417, Int.negSucc 278366691700, Int.ofNat 238741194364,
    Int.ofNat 20757455500, Int.negSucc 284455038792, Int.ofNat 93692747977, Int.ofNat 265538539388, Int.negSucc 8238284416, Int.negSucc 195924453768, Int.negSucc 113332600646, Int.ofNat 112346559570,
    Int.ofNat 175442261080, Int.negSucc 15903291440, Int.negSucc 140372463366, Int.negSucc 46637963723, Int.ofNat 79140389926, Int.ofNat 114161809898, Int.ofNat 65560990701, Int.negSucc 15415460134,
    Int.negSucc 60600111898, Int.negSucc 64239975073, Int.negSucc 48311328705, Int.negSucc 27618827956, Int.negSucc 13612788473, Int.negSucc 5596012879, Int.negSucc 2052425625, Int.negSucc 653638152
]
]

private def c2_LHA_4_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 84918638650804538, Int.ofNat 168987413437073421, Int.negSucc 164437996682002614, Int.ofNat 151628155531534586, Int.negSucc 126838973269365043, Int.ofNat 90412451890998830, Int.negSucc 47764772665449127, Int.ofNat 7547765668624543,
    Int.ofNat 21982632003298288, Int.negSucc 36359148670966270, Int.ofNat 36317874766399733, Int.negSucc 26745242482210574, Int.ofNat 14029001867602867, Int.negSucc 3353351325340225, Int.negSucc 2804202371777213, Int.ofNat 4607272026722046,
    Int.negSucc 3727079523499890, Int.ofNat 2013554051152668, Int.negSucc 651082500734759, Int.negSucc 6211101237629, Int.ofNat 138302312462364, Int.negSucc 63340784333847, Int.negSucc 9028793532600, Int.ofNat 22832859157767,
    Int.negSucc 6386213635606, Int.negSucc 5733731510058, Int.ofNat 4519816986569, Int.ofNat 1248973169359, Int.negSucc 3096145519044, Int.ofNat 738527076823, Int.ofNat 1752855034026, Int.negSucc 1691518649520,
    Int.ofNat 95688460201, Int.ofNat 960191142804, Int.negSucc 567734607574, Int.negSucc 358089911247, Int.ofNat 578228459294, Int.ofNat 26219393920, Int.negSucc 742263971411, Int.ofNat 665679238786,
    Int.ofNat 94117609768, Int.negSucc 794322113714, Int.ofNat 785818813955, Int.negSucc 44611592695, Int.negSucc 628862086271, Int.ofNat 715310505042, Int.negSucc 159274093442, Int.negSucc 456966689992,
    Int.ofNat 513252877186, Int.negSucc 140791011433, Int.negSucc 288820170852, Int.ofNat 342882152124, Int.ofNat 498567015, Int.negSucc 153132809503, Int.ofNat 92592083171, Int.ofNat 1601854023,
    Int.negSucc 49030342815, Int.negSucc 65460429328, Int.negSucc 14024633610, Int.ofNat 219779490650, Int.ofNat 83667609659, Int.negSucc 261764038514, Int.negSucc 125277150254, Int.ofNat 185292949502,
    Int.ofNat 145875173258, Int.negSucc 50047467899, Int.negSucc 118624379678, Int.negSucc 42711160729, Int.ofNat 83175644435, Int.ofNat 120839060791, Int.ofNat 53723765271, Int.negSucc 21087717114,
    Int.negSucc 61865970171, Int.negSucc 64833286526, Int.negSucc 45531681259, Int.negSucc 26341827722, Int.negSucc 12387619279, Int.negSucc 5103362877, Int.negSucc 1815816416, Int.negSucc 570785660
],
  [
    Int.ofNat 72051919903345501, Int.negSucc 139372805716141311, Int.ofNat 124775938067919616, Int.negSucc 99889527000237315, Int.ofNat 66006592181197379, Int.negSucc 27393686727895722, Int.negSucc 9125532794694976, Int.ofNat 36351389155412268,
    Int.negSucc 49542229881009485, Int.ofNat 48315280034372184, Int.negSucc 36568937069364432, Int.ofNat 20543524095638721, Int.negSucc 6141640543467592, Int.negSucc 3115710427683782, Int.ofNat 6671618907817578, Int.negSucc 6131593481099836,
    Int.ofNat 3825576748998569, Int.negSucc 1590962161677967, Int.ofNat 258100112139250, Int.ofNat 193448970221565, Int.negSucc 166120932423402, Int.ofNat 33494671404464, Int.ofNat 31921614641782, Int.negSucc 25361477136597,
    Int.ofNat 177085986956, Int.ofNat 9456351561580, Int.negSucc 3868385231177, Int.negSucc 2880224571556, Int.ofNat 3242864484528, Int.ofNat 341316786022, Int.negSucc 2414982693016, Int.ofNat 1345027530485,
    Int.ofNat 808033216653, Int.negSucc 1469566813612, Int.ofNat 416834904231, Int.ofNat 816559837053, Int.negSucc 916562508600, Int.negSucc 57191337952, Int.ofNat 877756652670, Int.negSucc 788889384029,
    Int.negSucc 86927588703, Int.ofNat 825515717671, Int.negSucc 745318668024, Int.ofNat 85401874208, Int.ofNat 599956572394, Int.negSucc 655629152813, Int.ofNat 188669110225, Int.ofNat 303544734659,
    Int.negSucc 511160632177, Int.ofNat 251617151541, Int.ofNat 136336918810, Int.negSucc 333248740524, Int.ofNat 301330618740, Int.ofNat 57513949969, Int.negSucc 317192827618, Int.ofNat 212367729281,
    Int.ofNat 59950463949, Int.negSucc 314904024208, Int.ofNat 126774948280, Int.ofNat 307138740594, Int.negSucc 88938704680, Int.negSucc 229662685075, Int.negSucc 41037210912, Int.ofNat 140871234946,
    Int.ofNat 141490973471, Int.negSucc 42503196467, Int.negSucc 141068555517, Int.negSucc 24121686906, Int.ofNat 100372137503, Int.ofNat 109777409901, Int.ofNat 49044059449, Int.negSucc 27823919999,
    Int.negSucc 65796571599, Int.negSucc 62297116631, Int.negSucc 44115687546, Int.negSucc 24155952737, Int.negSucc 11333496318, Int.negSucc 4532142440, Int.negSucc 1577650842, Int.negSucc 492230155
],
  [
    Int.negSucc 27292873677247451, Int.ofNat 49545606814720880, Int.negSucc 34957529051030900, Int.ofNat 12679452152983516, Int.ofNat 13670071644581929, Int.negSucc 38842411761684566, Int.ofNat 57129012949209643, Int.negSucc 64287398621813593,
    Int.ofNat 59266739176124774, Int.negSucc 44714721350813332, Int.ofNat 25883633516783931, Int.negSucc 8463452123427988, Int.negSucc 3549276090734517, Int.ofNat 8941777862368034, Int.negSucc 8995676764950266, Int.ofNat 6238988118530637,
    Int.negSucc 3054273664623727, Int.ofNat 824395585997060, Int.ofNat 166358822355492, Int.negSucc 308554324135021, Int.ofNat 134313659695753, Int.ofNat 15375011972872, Int.negSucc 49729593867799, Int.ofNat 19539485518663,
    Int.ofNat 8602018921505, Int.negSucc 11401731634026, Int.ofNat 1068916012567, Int.ofNat 5254604589956, Int.negSucc 3107050952721, Int.negSucc 1587483684835, Int.ofNat 3093412199358, Int.negSucc 1019100907021,
    Int.negSucc 1224658564068, Int.ofNat 1370964211418, Int.ofNat 70154660889, Int.negSucc 1079925201929, Int.ofNat 552424039409, Int.ofNat 677454411194, Int.negSucc 1275869658407, Int.ofNat 547071734577,
    Int.ofNat 719611368675, Int.negSucc 1303367697840, Int.ofNat 753868196667, Int.ofNat 439989552148, Int.negSucc 1100489964322, Int.ofNat 779721693769, Int.ofNat 149584948706, Int.negSucc 828061254613,
    Int.ofNat 636339653739, Int.ofNat 38280139751, Int.negSucc 552419630176, Int.ofNat 469403528583, Int.ofNat 98090408505, Int.negSucc 354084768353, Int.ofNat 180153042011, Int.ofNat 78522154266,
    Int.negSucc 190761806949, Int.negSucc 18988903424, Int.ofNat 94567426221, Int.ofNat 153208258483, Int.ofNat 18721047242, Int.negSucc 244150370842, Int.negSucc 87334828434, Int.ofNat 215869037752,
    Int.ofNat 125433847805, Int.negSucc 95402826878, Int.negSucc 114365117137, Int.negSucc 8107928605, Int.ofNat 98470992722, Int.ofNat 114796737097, Int.ofNat 36390685890, Int.negSucc 36250165117,
    Int.negSucc 65710495917, Int.negSucc 62239859175, Int.negSucc 40932027140, Int.negSucc 22340298326, Int.negSucc 10128656738, Int.negSucc 3939167409, Int.negSucc 1365883976, Int.negSucc 402604613
],
  [
    Int.negSucc 19186212124804467, Int.ofNat 41356188334144137, Int.negSucc 49535265338991612, Int.ofNat 60642123230968167, Int.negSucc 71195897953403635, Int.ofNat 77259447833540875, Int.negSucc 75675026475179643, Int.ofNat 65355326560929028,
    Int.negSucc 47950014927250697, Int.ofNat 27401094963153819, Int.negSucc 8475704420611522, Int.negSucc 5042232942737337, Int.ofNat 11618608552967810, Int.negSucc 12134249754322187, Int.ofNat 9016111043166360, Int.negSucc 4924169784039102,
    Int.ofNat 1700554183716506, Int.ofNat 3322436530397, Int.negSucc 458627875187480, Int.ofNat 298620343342201, Int.negSucc 47952864324289, Int.negSucc 66179954077379, Int.ofNat 53302415916762, Int.negSucc 5211950826026,
    Int.negSucc 17386594865746, Int.ofNat 10515235615814, Int.ofNat 2833557642775, Int.negSucc 6480138914100, Int.ofNat 1486247055273, Int.ofNat 3458441935699, Int.negSucc 3279476641292, Int.negSucc 27862828799,
    Int.ofNat 2246316539362, Int.negSucc 1543571428435, Int.negSucc 476077021335, Int.ofNat 1385188952338, Int.negSucc 547947912484, Int.negSucc 864012230520, Int.ofNat 1219578291998, Int.negSucc 305337844770,
    Int.negSucc 898411171184, Int.ofNat 1215285606025, Int.negSucc 397748550685, Int.negSucc 623286197323, Int.ofNat 1021784571846, Int.negSucc 487584244963, Int.negSucc 337846917410, Int.ofNat 669440657070,
    Int.negSucc 444365436375, Int.negSucc 88604442809, Int.ofNat 401204980946, Int.negSucc 293582665513, Int.ofNat 89656666821, Int.ofNat 182135746511, Int.negSucc 293688853434, Int.ofNat 116121665293,
    Int.ofNat 107203434110, Int.negSucc 296933138891, Int.ofNat 136639972921, Int.ofNat 330319813566, Int.negSucc 168414747728, Int.negSucc 260119019671, Int.ofNat 50447642344, Int.ofNat 170623415168,
    Int.ofNat 85510643264, Int.negSucc 72505758199, Int.negSucc 128550606581, Int.ofNat 5047062352, Int.ofNat 120711261234, Int.ofNat 99971791571, Int.ofNat 26915330779, Int.negSucc 41419754366,
    Int.negSucc 69753048737, Int.negSucc 58780814818, Int.negSucc 38660956793, Int.negSucc 20142887410, Int.negSucc 8863473038, Int.negSucc 3430918893, Int.negSucc 1114487269, Int.negSucc 339349549
],
  [
    Int.ofNat 44034015415574991, Int.negSucc 88483515576980688, Int.ofNat 89171587759006374, Int.negSucc 88611926449031564, Int.ofNat 84800341778897882, Int.negSucc 76019360427053699, Int.ofNat 61702783794277075, Int.negSucc 43014239653418420,
    Int.ofNat 22762438755578466, Int.negSucc 4551227930083576, Int.negSucc 8515450314391557, Int.ofNat 14961902116337703, Int.negSucc 15347619509407753, Int.ofNat 11787426713194197, Int.negSucc 6897608046809017, Int.ofNat 2743960794105944,
    Int.negSucc 279340233464676, Int.negSucc 588976795978061, Int.ofNat 513477125824051, Int.negSucc 169531293759834, Int.negSucc 56966385606554, Int.ofNat 94034117493795, Int.negSucc 36151472373309, Int.negSucc 14665850108705,
    Int.ofNat 22426336562870, Int.negSucc 5466859531387, Int.negSucc 7711391028427, Int.ofNat 6863725238513, Int.ofNat 709715609550, Int.negSucc 4752350765205, Int.ofNat 2733899075179, Int.ofNat 1239172719909,
    Int.negSucc 2559126797079, Int.ofNat 808138410975, Int.ofNat 1347981876136, Int.negSucc 1549183639702, Int.negSucc 126579381045, Int.ofNat 1612806957098, Int.negSucc 1472147915118, Int.negSucc 127673248640,
    Int.ofNat 1570933114100, Int.negSucc 1539082393561, Int.ofNat 254568403368, Int.ofNat 1156704926504, Int.negSucc 1415817675071, Int.ofNat 499123371390, Int.ofNat 663367330451, Int.negSucc 1127945046860,
    Int.ofNat 542472194409, Int.ofNat 367236661707, Int.negSucc 788880255772, Int.ofNat 471227857075, Int.ofNat 277018711806, Int.negSucc 551566612848, Int.ofNat 214080425769, Int.ofNat 201540469343,
    Int.negSucc 342197940849, Int.ofNat 14289361508, Int.ofNat 241199123765, Int.ofNat 56412370958, Int.negSucc 79494470756, Int.negSucc 186286728053, Int.negSucc 28673167248, Int.ofNat 223191049549,
    Int.ofNat 92054852042, Int.negSucc 138122198725, Int.negSucc 100878703480, Int.ofNat 35957163963, Int.ofNat 111150085785, Int.ofNat 100192588369, Int.ofNat 14860547829, Int.negSucc 51935051743,
    Int.negSucc 67896240612, Int.negSucc 57590252464, Int.negSucc 35268498750, Int.negSucc 17889361803, Int.negSucc 7780866855, Int.negSucc 2808536618, Int.negSucc 945356558, Int.negSucc 256053535
],
  [
    Int.negSucc 41689370715714486, Int.ofNat 82103139894152007, Int.negSucc 78069378333239434, Int.ofNat 70789327204473042, Int.negSucc 59857017009859753, Int.ofNat 45424488695343892, Int.negSucc 28577904431723717, Int.ofNat 11371543303420647,
    Int.ofNat 3613890046495721, Int.negSucc 14081226551266887, Int.ofNat 18847120565020474, Int.negSucc 18274411709722775, Int.ofNat 14067922941914873, Int.negSucc 8531808303935346, Int.ofNat 3670595378931079, Int.negSucc 570348261015883,
    Int.negSucc 702708401529861, Int.ofNat 752859823312201, Int.negSucc 338758923269650, Int.negSucc 14561399662774, Int.ofNat 132244549583088, Int.negSucc 83736837005792, Int.ofNat 3205224135046, Int.ofNat 31368228642439,
    Int.negSucc 19675131593628, Int.negSucc 3003193830891, Int.ofNat 11242474557216, Int.negSucc 4533656584187, Int.negSucc 4174204490938, Int.ofNat 5887348605293, Int.negSucc 1485738261730, Int.negSucc 2723278537433,
    Int.ofNat 2932018146983, Int.negSucc 266549350875, Int.negSucc 1793833143967, Int.ofNat 1286218668544, Int.ofNat 648107339355, Int.negSucc 1794422314210, Int.ofNat 967448685101, Int.ofNat 840693260192,
    Int.negSucc 1828285026010, Int.ofNat 1155729203344, Int.ofNat 498206412312, Int.negSucc 1514878032014, Int.ofNat 1173668175939, Int.ofNat 91527192510, Int.negSucc 1059925829958, Int.ofNat 913221854463,
    Int.negSucc 103478993450, Int.negSucc 598211529646, Int.ofNat 623707672796, Int.negSucc 84795161902, Int.negSucc 253485943956, Int.ofNat 291850554761, Int.negSucc 158537510225, Int.negSucc 65491120522,
    Int.ofNat 141410774373, Int.negSucc 191991627893, Int.ofNat 107596700332, Int.ofNat 304750210663, Int.negSucc 221190506721, Int.negSucc 271272812520, Int.ofNat 147118811113, Int.ofNat 193779090037,
    Int.ofNat 7508952133, Int.negSucc 101305597434, Int.negSucc 95998233563, Int.ofNat 39325147971, Int.ofNat 134271988899, Int.ofNat 82840820038, Int.negSucc 5599456, Int.negSucc 54502783865,
    Int.negSucc 70999640346, Int.negSucc 53360811068, Int.negSucc 32128662850, Int.negSucc 15856303237, Int.negSucc 6432704861, Int.negSucc 2401140703, Int.negSucc 713245795, Int.negSucc 211295937
],
  [
    Int.ofNat 22215930667621101, Int.negSucc 42760257555914736, Int.ofNat 37802752129221619, Int.negSucc 29796012840495729, Int.ofNat 19314082613841107, Int.negSucc 7417513636241590, Int.negSucc 4341822745335078, Int.ofNat 14161161785431022,
    Int.negSucc 20457172344285727, Int.ofNat 22398698860967827, Int.negSucc 20244291470798389, Int.ofNat 15279296531627090, Int.negSucc 9340499044484360, Int.ofNat 4137872971023738, Int.negSucc 696212704652186, Int.negSucc 838214527561636,
    Int.ofNat 990334832386012, Int.negSucc 525791615241102, Int.ofNat 53052807392380, Int.ofNat 160448869992597, Int.negSucc 140625629464549, Int.ofNat 36467833245690, Int.ofNat 32844413746940, Int.negSucc 37157728790367,
    Int.ofNat 8881080862580, Int.ofNat 12104829219621, Int.negSucc 11727617407377, Int.ofNat 354230550956, Int.ofNat 7017211320470, Int.negSucc 5115583457874, Int.negSucc 881240026446, Int.ofNat 4051533755225,
    Int.negSucc 2318177429277, Int.negSucc 1171420717127, Int.ofNat 2542450049192, Int.negSucc 936870700551, Int.negSucc 1554497888267, Int.ofNat 2264015012833, Int.negSucc 753009471945, Int.negSucc 1418996164735,
    Int.ofNat 2222932034177, Int.negSucc 1038285300186, Int.negSucc 825549435207, Int.ofNat 1840906478125, Int.negSucc 1220967732867, Int.negSucc 266638755455, Int.ofNat 1246445648793, Int.negSucc 1115121792877,
    Int.ofNat 103396822666, Int.ofNat 785736327634, Int.negSucc 844748301674, Int.ofNat 251541883048, Int.ofNat 505205569971, Int.negSucc 649263365893, Int.ofNat 139695646451, Int.ofNat 348248054278,
    Int.negSucc 444811875565, Int.ofNat 13628037777, Int.ofNat 398134445383, Int.negSucc 55825660689, Int.negSucc 205618918657, Int.negSucc 81438430478, Int.ofNat 52316667037, Int.ofNat 190090457004,
    Int.ofNat 43406053242, Int.negSucc 164266508884, Int.negSucc 74587085206, Int.ofNat 84605940977, Int.ofNat 116939491611, Int.ofNat 74728325779, Int.negSucc 9593014733, Int.negSucc 65672321472,
    Int.negSucc 67291587736, Int.negSucc 50639039152, Int.negSucc 28803861518, Int.negSucc 13347847808, Int.negSucc 5550301447, Int.negSucc 1821911689, Int.negSucc 593583408, Int.negSucc 144066174
],
  [
    Int.negSucc 904840997713393, Int.ofNat 655600961051736, Int.ofNat 2648416524114080, Int.negSucc 7620488687446620, Int.ofNat 13454098643762592, Int.negSucc 19075203985470289, Int.ofNat 23307499878223479, Int.negSucc 25150816741946863,
    Int.ofNat 24099728380960122, Int.negSucc 20365377861806391, Int.ofNat 14865036037269134, Int.negSucc 8936668405244597, Int.ofNat 3876626432024721, Int.negSucc 505611150866649, Int.negSucc 1038213674921970, Int.ofNat 1199731573321143,
    Int.negSucc 687080923833986, Int.ofNat 119566605176305, Int.ofNat 181918317540120, Int.negSucc 199969714921578, Int.ofNat 81412753475090, Int.ofNat 23999863565924, Int.negSucc 53205327565298, Int.ofNat 26294269845426,
    Int.ofNat 7473511626237, Int.negSucc 18099650591468, Int.ofNat 7773141971953, Int.ofNat 5537774486328, Int.negSucc 8945812625383, Int.ofNat 3277644213367, Int.ofNat 3268708589354, Int.negSucc 4520832609455,
    Int.ofNat 1164082315224, Int.ofNat 2203894525276, Int.negSucc 2336787596974, Int.negSucc 244692363807, Int.ofNat 2382847899568, Int.negSucc 2017132467411, Int.negSucc 373368199406, Int.ofNat 2416383305991,
    Int.negSucc 2243006588934, Int.ofNat 220558334824, Int.ofNat 1843576390183, Int.negSucc 2148515241806, Int.ofNat 698447419884, Int.ofNat 1084135378337, Int.negSucc 1705328270428, Int.ofNat 779794975930,
    Int.ofNat 551756194925, Int.negSucc 1128873172515, Int.ofNat 642537313581, Int.ofNat 325537570430, Int.negSucc 654602227778, Int.ofNat 307598861616, Int.ofNat 113524513522, Int.negSucc 306166585732,
    Int.ofNat 127287095947, Int.ofNat 23378922606, Int.ofNat 35473388812, Int.ofNat 196619650018, Int.negSucc 216673855904, Int.negSucc 240240034694, Int.ofNat 221831495262, Int.ofNat 198165753777,
    Int.negSucc 82223041848, Int.negSucc 121499491969, Int.negSucc 40158704976, Int.ofNat 74797883223, Int.ofNat 133982933614, Int.ofNat 57445391970, Int.negSucc 29182507688, Int.negSucc 64954346328,
    Int.negSucc 68282030606, Int.negSucc 46013837761, Int.negSucc 24952462728, Int.negSucc 11635751940, Int.negSucc 4263915109, Int.negSucc 1530826940, Int.negSucc 405457151, Int.negSucc 116604870
]
]

private def c2_LHA_4_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 11727315379024026, Int.ofNat 23838438011571782, Int.negSucc 24856169265895203, Int.ofNat 26126539789567118, Int.negSucc 27085771818049962, Int.ofNat 27107709060989347, Int.negSucc 25675064325595813, Int.ofNat 22565823439002511,
    Int.negSucc 17986135170721875, Int.ofNat 12573113933316174, Int.negSucc 7231494840691138, Int.ofNat 2844712123346344, Int.ofNat 22331613922756, Int.negSucc 1293071819993327, Int.ofNat 1340906785300492, Int.negSucc 772078228638374,
    Int.ofNat 148386002805731, Int.ofNat 208638163898822, Int.negSucc 256038589724503, Int.ofNat 128704095557688, Int.ofNat 8794155547960, Int.negSucc 66448807083020, Int.ofNat 47417610629252, Int.negSucc 3416896099099,
    Int.negSucc 21179623726472, Int.ofNat 16676526301078, Int.ofNat 412523583735, Int.negSucc 10599441263832, Int.ofNat 7957759937694, Int.ofNat 692482034945, Int.negSucc 5822457057361, Int.ofNat 4160242452316,
    Int.ofNat 690296715454, Int.negSucc 3424463422827, Int.ofNat 2022809207791, Int.ofNat 1229864467735, Int.negSucc 2921114209137, Int.ofNat 1576451972211, Int.ofNat 1194573387985, Int.negSucc 2769736842659,
    Int.ofNat 1883054639613, Int.ofNat 525057972330, Int.negSucc 2182245225174, Int.ofNat 1928904120605, Int.negSucc 192921479409, Int.negSucc 1401114432026, Int.ofNat 1546201873503, Int.negSucc 529488175919,
    Int.negSucc 673245340885, Int.ofNat 1094492078301, Int.negSucc 537057060307, Int.negSucc 221630698900, Int.ofNat 675600938846, Int.negSucc 522777732088, Int.negSucc 74081167949, Int.ofNat 454770856443,
    Int.negSucc 414211984302, Int.negSucc 35263866087, Int.ofNat 502481094119, Int.negSucc 149104416112, Int.negSucc 332180918852, Int.ofNat 57516467640, Int.ofNat 147674436966, Int.ofNat 106644895279,
    Int.negSucc 18757022909, Int.negSucc 157316943731, Int.negSucc 33819040288, Int.ofNat 127881141787, Int.ofNat 111257240166, Int.ofNat 38448831480, Int.negSucc 34467595459, Int.negSucc 74596446555,
    Int.negSucc 63085852930, Int.negSucc 41635142229, Int.negSucc 21995806768, Int.negSucc 9124225201, Int.negSucc 3620196862, Int.negSucc 1053619455, Int.negSucc 331634299, Int.negSucc 69794169
],
  [
    Int.ofNat 13756287775123640, Int.negSucc 27355869966264233, Int.ofNat 26823575492702761, Int.negSucc 25750939221360043, Int.ofNat 23932418936115291, Int.negSucc 21214497751866633, Int.ofNat 17595635764409503, Int.negSucc 13297907728208361,
    Int.ofNat 8768701548058631, Int.negSucc 4590549289838214, Int.ofNat 1314149569399683, Int.ofNat 723126480764732, Int.negSucc 1511831349339326, Int.ofNat 1356719518317172, Int.negSucc 737355365470128, Int.ofNat 109795621919270,
    Int.ofNat 251734725690332, Int.negSucc 303641332421061, Int.ofNat 166988178925357, Int.negSucc 5326057711854, Int.negSucc 77108293840768, Int.ofNat 68437723028754, Int.negSucc 17611971054897, Int.negSucc 21213920905225,
    Int.ofNat 25870603493893, Int.negSucc 7820894508383, Int.negSucc 9473441231249, Int.ofNat 12573063103138, Int.negSucc 4160615804830, Int.negSucc 4711814103921, Int.ofNat 6535700672795, Int.negSucc 2008507554932,
    Int.negSucc 2931698704231, Int.ofNat 3658165521854, Int.negSucc 498224470503, Int.negSucc 2924907564556, Int.ofNat 3223848279485, Int.negSucc 481470406101, Int.negSucc 2631898138946, Int.ofNat 3396078953770,
    Int.negSucc 1271380137908, Int.negSucc 1632978498514, Int.ofNat 2978804428908, Int.negSucc 1822868742570, Int.negSucc 587626258863, Int.ofNat 2127771884577, Int.negSucc 1775587088178, Int.ofNat 63705611532,
    Int.ofNat 1346863155217, Int.negSucc 1364442465406, Int.ofNat 294599335991, Int.ofNat 846851964272, Int.negSucc 928279163722, Int.ofNat 143550559182, Int.ofNat 475923730556, Int.negSucc 514317528334,
    Int.ofNat 30313040999, Int.ofNat 323119781440, Int.negSucc 60423590383, Int.negSucc 10428978399, Int.negSucc 133503198413, Int.negSucc 144824179285, Int.ofNat 238939278695, Int.ofNat 169133564115,
    Int.negSucc 160101601690, Int.negSucc 123328342955, Int.ofNat 34172200204, Int.ofNat 104720887011, Int.ofNat 113734535754, Int.ofNat 24715634329, Int.negSucc 56241727860, Int.negSucc 70592245160,
    Int.negSucc 61022358558, Int.negSucc 37139039683, Int.negSucc 17787831115, Int.negSucc 7832374079, Int.negSucc 2527319066, Int.negSucc 871535083, Int.negSucc 199148071, Int.negSucc 55527401
],
  [
    Int.negSucc 9378270872179339, Int.ofNat 18424830285379143, Int.negSucc 17426188195381163, Int.ofNat 15762038223181930, Int.negSucc 13470720729848958, Int.ofNat 10666705886607301, Int.negSucc 7568144195774114, Int.ofNat 4491360343663061,
    Int.negSucc 1799882174649436, Int.negSucc 186418045918668, Int.ofNat 1291405299308873, Int.negSucc 1547833646126054, Int.ofNat 1188949022440874, Int.negSucc 561618236845487, Int.negSucc 4931971639774, Int.ofNat 312245049661290,
    Int.negSucc 336124602347838, Int.ofNat 185269235041890, Int.negSucc 9404900018144, Int.negSucc 88110368531157, Int.ofNat 87337928549838, Int.negSucc 32301636242752, Int.negSucc 18550787974458, Int.ofNat 33383808849047,
    Int.negSucc 16973556796386, Int.negSucc 6094653597984, Int.ofNat 16041865384389, Int.negSucc 9901048288608, Int.negSucc 1889899034480, Int.ofNat 8193334892628, Int.negSucc 5733585002722, Int.negSucc 697949769763,
    Int.ofNat 4418250461629, Int.negSucc 2945697340854, Int.negSucc 1247530306825, Int.ofNat 3705464189795, Int.negSucc 2395984549627, Int.negSucc 1139429591122, Int.ofNat 3574236386857, Int.negSucc 2856700623947,
    Int.negSucc 116099609319, Int.ofNat 2757224664960, Int.negSucc 2897481172682, Int.ofNat 804283291290, Int.ofNat 1574089767501, Int.negSucc 2340227485688, Int.ofNat 1093008537488, Int.ofNat 674098979229,
    Int.negSucc 1496414000585, Int.ofNat 985205768388, Int.ofNat 212110078806, Int.negSucc 817885151713, Int.ofNat 618958051915, Int.negSucc 94004514652, Int.negSucc 384228472897, Int.ofNat 424322623458,
    Int.negSucc 179320951891, Int.negSucc 122423377352, Int.ofNat 465421419393, Int.negSucc 176553468019, Int.negSucc 404014915671, Int.ofNat 189998889695, Int.ofNat 233601585723, Int.negSucc 17961133233,
    Int.negSucc 84999430448, Int.negSucc 105165043922, Int.ofNat 18863045776, Int.ofNat 151812858099, Int.ofNat 90600061513, Int.negSucc 4842356957, Int.negSucc 56140103878, Int.negSucc 76216649338,
    Int.negSucc 55115285208, Int.negSucc 31406211725, Int.negSucc 15441739242, Int.negSucc 5589958188, Int.negSucc 2115290430, Int.negSucc 528034476, Int.negSucc 160436743, Int.negSucc 27969580
],
  [
    Int.ofNat 3973778358920295, Int.negSucc 7689545730211082, Int.ofNat 6936515790548707, Int.negSucc 5754645341737397, Int.ofNat 4260305127158445, Int.negSucc 2621409897458702, Int.ofNat 1044361478353099, Int.ofNat 257416929953220,
    Int.negSucc 1112558246530124, Int.ofNat 1442497172359373, Int.negSucc 1293558978029643, Int.ofNat 828184617481118, Int.negSucc 272150309759959, Int.negSucc 166435845263371, Int.ofNat 369384827274591, Int.negSucc 339008891372785,
    Int.ofNat 172024596643033, Int.ofNat 5123455025551, Int.negSucc 103043737033256, Int.ofNat 102676310510341, Int.negSucc 43622746576173, Int.negSucc 16182993020451, Int.ofNat 39883570903381, Int.negSucc 26462948237544,
    Int.negSucc 660561942198, Int.ofNat 17421817623977, Int.negSucc 15334251391037, Int.ofNat 2404362085847, Int.ofNat 8088301922006, Int.negSucc 8829527987624, Int.ofNat 2257445158103, Int.ofNat 4185377692639,
    Int.negSucc 5160916032348, Int.ofNat 1097149535003, Int.ofNat 3391023858812, Int.negSucc 4322434904142, Int.ofNat 1227663417137, Int.ofNat 2767985619348, Int.negSucc 4237544292180, Int.ofNat 2243347968115,
    Int.ofNat 1382765642341, Int.negSucc 3495469499311, Int.ofNat 2738227757259, Int.negSucc 49481474669, Int.negSucc 2275897840506, Int.ofNat 2441375679588, Int.negSucc 795281959452, Int.negSucc 1123707593170,
    Int.ofNat 1817128893313, Int.negSucc 936263575884, Int.negSucc 432128135263, Int.ofNat 1211029073824, Int.negSucc 823541860970, Int.negSucc 220945255667, Int.ofNat 773521521131, Int.negSucc 542715261418,
    Int.negSucc 150813296036, Int.ofNat 599723484851, Int.negSucc 133109637727, Int.negSucc 282786097589, Int.ofNat 18566991446, Int.ofNat 18985089812, Int.ofNat 170303798627, Int.ofNat 96309856224,
    Int.negSucc 192863331904, Int.negSucc 97299198478, Int.ofNat 110753262895, Int.ofNat 120132464247, Int.ofNat 71795638980, Int.negSucc 11814675207, Int.negSucc 75726899827, Int.negSucc 69775120355,
    Int.negSucc 49733904026, Int.negSucc 27565917962, Int.negSucc 11376824764, Int.negSucc 4735031489, Int.negSucc 1301304782, Int.negSucc 430977777, Int.negSucc 81148756, Int.negSucc 21929205
],
  [
    Int.negSucc 635151022029822, Int.ofNat 1153697836106088, Int.negSucc 823857137166579, Int.ofNat 338655558973365, Int.ofNat 212407870059198, Int.negSucc 721396347167542, Int.ofNat 1082407143313347, Int.negSucc 1217955762862083,
    Int.ofNat 1103799148093526, Int.negSucc 782589793971718, Int.ofNat 356082216629135, Int.ofNat 45873367942806, Int.negSucc 311294291898505, Int.ofNat 387285268375056, Int.negSucc 297085382353997, Int.ofNat 122550940642128,
    Int.ofNat 38839156664268, Int.negSucc 120385654400075, Int.ofNat 110827229771245, Int.negSucc 47004952816648, Int.negSucc 17569499800404, Int.ofNat 46129468791124, Int.negSucc 34634808922796, Int.ofNat 4542848055958,
    Int.ofNat 18164335957659, Int.negSucc 20625830206489, Int.ofNat 7861990140208, Int.ofNat 6327322030167, Int.negSucc 11177148453760, Int.ofNat 6036573026739, Int.ofNat 2182879656790, Int.negSucc 6110738917821,
    Int.ofNat 3523209294081, Int.ofNat 1879576972042, Int.negSucc 4999188717372, Int.ofNat 3308964930491, Int.ofNat 1251456318114, Int.negSucc 4599977461603, Int.ofNat 4135504630019, Int.negSucc 430367413794,
    Int.negSucc 3253735875497, Int.ofNat 4127660927248, Int.negSucc 1806434092927, Int.negSucc 1533425045730, Int.ofNat 3179644528156, Int.negSucc 2177521576013, Int.negSucc 323342581489, Int.ofNat 2036576735168,
    Int.negSucc 1778394410319, Int.ofNat 231716037603, Int.ofNat 1184703697110, Int.negSucc 1199941848937, Int.ofNat 200114676860, Int.ofNat 551379917560, Int.negSucc 637823277678, Int.ofNat 179933656792,
    Int.ofNat 243842758566, Int.negSucc 200523686411, Int.ofNat 217928101390, Int.negSucc 103296096500, Int.negSucc 351638208378, Int.ofNat 253635795472, Int.ofNat 270159242217, Int.negSucc 146400280670,
    Int.negSucc 135904068606, Int.negSucc 10609665448, Int.ofNat 74361643522, Int.ofNat 142974068761, Int.ofNat 54567172330, Int.negSucc 47225577678, Int.negSucc 70548815817, Int.negSucc 69466424377,
    Int.negSucc 44098719084, Int.negSucc 21231499657, Int.negSucc 9751474788, Int.negSucc 2979833719, Int.negSucc 1076386591, Int.negSucc 220077065, Int.negSucc 64563307, Int.negSucc 8695829
],
  [
    Int.negSucc 368917737010472, Int.ofNat 758193072562413, Int.negSucc 809655681296305, Int.ofNat 865328392710046, Int.negSucc 888536480735343, Int.ofNat 843292148284321, Int.negSucc 707667333429493, Int.ofNat 484544043976327,
    Int.negSucc 206973355522030, Int.negSucc 68005382670197, Int.ofNat 275774145889734, Int.negSucc 368208819335572, Int.ofNat 333633136219123, Int.negSucc 204107076094947, Int.ofNat 42557115677320, Int.ofNat 84147295514080,
    Int.negSucc 134644553663838, Int.ofNat 108455963824770, Int.negSucc 40112192823859, Int.negSucc 24047710087176, Int.ofNat 52102451284518, Int.negSucc 40102563622813, Int.ofNat 7860399608713, Int.ofNat 18855736523767,
    Int.negSucc 24907473779744, Int.ofNat 12733967342659, Int.ofNat 4218777594815, Int.negSucc 13017191597320, Int.ofNat 9935703112911, Int.negSucc 617415481345, Int.negSucc 6353194454443, Int.ofNat 6198696548922,
    Int.negSucc 759358400748, Int.negSucc 4486774480912, Int.ofNat 5156347775913, Int.negSucc 1288133993551, Int.negSucc 3488116917581, Int.ofNat 5206676078539, Int.negSucc 2743066922664, Int.negSucc 1567817852151,
    Int.ofNat 4330898927225, Int.negSucc 3529523920075, Int.ofNat 293489701574, Int.ofNat 2624352217769, Int.negSucc 3169875291145, Int.ofNat 1236188804500, Int.ofNat 1149864064420, Int.negSucc 2135817116250,
    Int.ofNat 1379774254343, Int.ofNat 260867659832, Int.negSucc 1232992712019, Int.ofNat 1049520741872, Int.negSucc 193117348114, Int.negSucc 655943955191, Int.ofNat 775408333695, Int.negSucc 264199748350,
    Int.negSucc 349436056037, Int.ofNat 673866917574, Int.negSucc 124295511031, Int.negSucc 512496234870, Int.ofNat 181647802563, Int.ofNat 214184397015, Int.ofNat 20699177560, Int.negSucc 14367470575,
    Int.negSucc 151854944763, Int.negSucc 39844136012, Int.ofNat 163421761323, Int.ofNat 112300789026, Int.ofNat 14163218083, Int.negSucc 45994374047, Int.negSucc 82894556365, Int.negSucc 62112303685,
    Int.negSucc 36129649843, Int.negSucc 18402005963, Int.negSucc 6334103525, Int.negSucc 2498006468, Int.negSucc 558263139, Int.negSucc 177752104, Int.negSucc 25716035, Int.negSucc 6739263
],
  [
    Int.ofNat 201111496987146, Int.negSucc 391632295757140, Int.ofNat 357901223541527, Int.negSucc 296765658930426, Int.ofNat 204803579442190, Int.negSucc 84276906399059, Int.negSucc 53411910399420, Int.ofNat 186590780941604,
    Int.negSucc 287302490077891, Int.ofNat 329448686972897, Int.negSucc 299618460316472, Int.ofNat 205243543415985, Int.negSucc 75655699585379, Int.negSucc 46866821606755, Int.ofNat 123431182705629, Int.negSucc 134996611855298,
    Int.ofNat 90445519285722, Int.negSucc 20924908639759, Int.negSucc 36595841992469, Int.ofNat 58097189282075, Int.negSucc 42477336022914, Int.ofNat 8260181765241, Int.ofNat 20430944610811, Int.negSucc 28502335045240,
    Int.ofNat 16874422421418, Int.ofNat 1863338463178, Int.negSucc 13783946698838, Int.ofNat 13009198976768, Int.negSucc 3479162377297, Int.negSucc 5779512320276, Int.ofNat 8098703859978, Int.negSucc 3332746280883,
    Int.negSucc 3480359610925, Int.ofNat 6500469887016, Int.negSucc 3896028459987, Int.negSucc 1765792196747, Int.ofNat 5762123212172, Int.negSucc 5114667439325, Int.ofNat 803756850849, Int.ofNat 3771354280645,
    Int.negSucc 5115744035743, Int.ofNat 2666001467635, Int.ofNat 1300795428137, Int.negSucc 3776061901873, Int.ofNat 3101407679539, Int.negSucc 339501128943, Int.negSucc 2140581265016, Int.ofNat 2568091352515,
    Int.negSucc 956983275097, Int.negSucc 989537835231, Int.ofNat 1788545633078, Int.negSucc 956667504805, Int.negSucc 511946562379, Int.ofNat 1088015293756, Int.negSucc 610804653281, Int.negSucc 243944072375,
    Int.ofNat 681907967308, Int.negSucc 196408987489, Int.negSucc 209035424366, Int.ofNat 57074939314, Int.negSucc 135241022012, Int.ofNat 194064058945, Int.ofNat 216073112741, Int.negSucc 218443487152,
    Int.negSucc 145357220597, Int.ofNat 100106596151, Int.ofNat 116621619350, Int.ofNat 96182118552, Int.ofNat 7842433374, Int.negSucc 78444064530, Int.negSucc 74483595555, Int.negSucc 55560511731,
    Int.negSucc 31618388273, Int.negSucc 12476238223, Int.negSucc 5379741408, Int.negSucc 1324923217, Int.negSucc 457836491, Int.negSucc 71475742, Int.negSucc 20271335, Int.negSucc 1864715
],
  [
    Int.ofNat 72883709252630, Int.negSucc 152281661035229, Int.ofNat 170905482979130, Int.negSucc 198870990407998, Int.ofNat 230696914808399, Int.negSucc 258141956532169, Int.ofNat 270650840729177, Int.negSucc 257945896178160,
    Int.ofNat 213471195873042, Int.negSucc 138745784420596, Int.ofNat 45396119323694, Int.ofNat 45904941864241, Int.negSucc 111714083653213, Int.ofNat 134466389414335, Int.negSucc 110952145349160, Int.ofNat 54847938312772,
    Int.ofNat 8112992475408, Int.negSucc 51669728559006, Int.ofNat 61057255271148, Int.negSucc 39201509056041, Int.ofNat 3642875327028, Int.ofNat 24530981548762, Int.negSucc 32040439548051, Int.ofNat 19850594489088,
    Int.ofNat 381402551140, Int.negSucc 14659899817997, Int.ofNat 15915930318977, Int.negSucc 6686159293648, Int.negSucc 4338884303284, Int.ofNat 9147393041886, Int.negSucc 5849090007252, Int.negSucc 1561287660817,
    Int.ofNat 6633415231289, Int.negSucc 5812099516954, Int.ofNat 342857572078, Int.ofNat 5193714407681, Int.negSucc 6530115176568, Int.ofNat 3041868045123, Int.ofNat 2401539302439, Int.negSucc 5632852454126,
    Int.ofNat 4576476186028, Int.negSucc 437810237138, Int.negSucc 3411119218104, Int.ofNat 4219239816419, Int.negSucc 1926237771800, Int.negSucc 1361186278424, Int.ofNat 2954809457915, Int.negSucc 1990290083244,
    Int.negSucc 147715543304, Int.ofNat 1704403686969, Int.negSucc 1506253063176, Int.ofNat 176563785633, Int.ofNat 767374860848, Int.negSucc 869998622982, Int.ofNat 326164129962, Int.ofNat 291232571343,
    Int.negSucc 432954117085, Int.ofNat 389245427277, Int.negSucc 5903239282, Int.negSucc 540390363464, Int.ofNat 259989989352, Int.ofNat 353448799104, Int.negSucc 151968094771, Int.negSucc 129054107162,
    Int.negSucc 35884314533, Int.ofNat 39148024548, Int.ofNat 165898687253, Int.ofNat 77195841590, Int.negSucc 44734182259, Int.negSucc 70350585084, Int.negSucc 76046017746, Int.negSucc 48959091008,
    Int.negSucc 22705199471, Int.negSucc 10727133092, Int.negSucc 2941509405, Int.negSucc 1103308692, Int.negSucc 186887197, Int.negSucc 57328224, Int.negSucc 5632232, Int.negSucc 1433521
]
]

private def c2_LHA_4_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 96581379370255, Int.ofNat 191398806125244, Int.negSucc 185632206526642, Int.ofNat 174081670126410, Int.negSucc 154489662056903, Int.ofNat 124430985502400, Int.negSucc 82908937449726, Int.ofNat 31364485411072,
    Int.ofNat 24855297131870, Int.negSucc 76748379298318, Int.ofNat 113090507863662, Int.negSucc 124090844701358, Int.ofNat 105621276597350, Int.negSucc 62431745007694, Int.ofNat 8256985042329, Int.ofNat 38627037077450,
    Int.negSucc 62369416690797, Int.ofNat 57012179053178, Int.negSucc 28948549841382, Int.negSucc 5773037712122, Int.ofNat 30132370767663, Int.negSucc 34246014058417, Int.ofNat 20134413656108, Int.ofNat 1087035006975,
    Int.negSucc 16354983896687, Int.ofNat 18417322219942, Int.negSucc 9118297754932, Int.negSucc 3311280741048, Int.ofNat 10275507853715, Int.negSucc 8410174150831, Int.ofNat 740391078199, Int.ofNat 6247231246147,
    Int.negSucc 7608194024880, Int.ofNat 2986327357864, Int.ofNat 3580639109501, Int.negSucc 7165645193755, Int.ofNat 5416046671284, Int.ofNat 29438267291, Int.negSucc 4908924002218, Int.ofNat 5987388025894,
    Int.negSucc 2824606191184, Int.negSucc 1814857604512, Int.ofNat 4445544122239, Int.negSucc 3662809686786, Int.ofNat 454078113723, Int.ofNat 2414837635703, Int.negSucc 2946375554272, Int.ofNat 1367137888850,
    Int.ofNat 861390638018, Int.negSucc 1921824748188, Int.ofNat 1342248370373, Int.ofNat 38970511666, Int.negSucc 1129730291285, Int.ofNat 1063106236071, Int.negSucc 163441894454, Int.negSucc 637046808373,
    Int.ofNat 825257194874, Int.negSucc 60218903471, Int.negSucc 620325911889, Int.ofNat 219394829546, Int.ofNat 191898648097, Int.ofNat 13661998018, Int.ofNat 62244768647, Int.negSucc 180011235874,
    Int.negSucc 93727805352, Int.ofNat 180258246079, Int.ofNat 126731565836, Int.ofNat 21741517124, Int.negSucc 39264049884, Int.negSucc 90034674640, Int.negSucc 67132841793, Int.negSucc 38004583682,
    Int.negSucc 19732606233, Int.negSucc 6105355673, Int.negSucc 2486532816, Int.negSucc 460008510, Int.negSucc 152555483, Int.negSucc 16068616, Int.negSucc 4415338, Int.negSucc 206843
],
  [
    Int.negSucc 1553198528435, Int.ofNat 5988460854166, Int.negSucc 14507910038588, Int.ofNat 28273384530961, Int.negSucc 46316936275513, Int.ofNat 66851048653680, Int.negSucc 86910327969678, Int.ofNat 102445210453077,
    Int.negSucc 108738986220267, Int.ofNat 101698902318303, Int.negSucc 79437414537399, Int.ofNat 44043398422513, Int.negSucc 2171948298970, Int.negSucc 35918275352904, Int.ofNat 59569454306584, Int.negSucc 61857511365819,
    Int.ofNat 43192920840308, Int.negSucc 11942377855377, Int.negSucc 18552791883675, Int.ofNat 35926963014763, Int.negSucc 34452312231132, Int.ofNat 17752327132389, Int.ofNat 3726896466742, Int.negSucc 18388967416938,
    Int.ofNat 20028571601256, Int.negSucc 10306812997310, Int.negSucc 2895594874509, Int.ofNat 11087624814036, Int.negSucc 10205489672256, Int.ofNat 2412453325022, Int.ofNat 5870694756693, Int.negSucc 9015443004915,
    Int.ofNat 5291235331429, Int.ofNat 1984726644224, Int.negSucc 7477086687073, Int.ofNat 7584418506814, Int.negSucc 2502470120405, Int.negSucc 3767855723637, Int.ofNat 7011717339232, Int.negSucc 5285897565662,
    Int.ofNat 266208041808, Int.ofNat 4190040516586, Int.negSucc 5216432218836, Int.ofNat 2545074615420, Int.ofNat 1384087452552, Int.negSucc 3618376212985, Int.ofNat 2890325978097, Int.negSucc 216174815740,
    Int.negSucc 1985689518531, Int.ofNat 2272070556492, Int.negSucc 751807727129, Int.negSucc 1050047803641, Int.ofNat 1434755130534, Int.negSucc 572437228669, Int.negSucc 435212329530, Int.ofNat 830096685489,
    Int.negSucc 280285836560, Int.negSucc 216145680555, Int.ofNat 173289936674, Int.negSucc 259400676924, Int.ofNat 174869332381, Int.ofNat 332138977457, Int.negSucc 247444505275, Int.negSucc 188843043911,
    Int.ofNat 111036019384, Int.ofNat 112084225683, Int.ofNat 108427130935, Int.ofNat 20534748655, Int.negSucc 86457495780, Int.negSucc 78840847125, Int.negSucc 58091555170, Int.negSucc 33296654393,
    Int.negSucc 11832873533, Int.negSucc 5235645547, Int.negSucc 1066369133, Int.negSucc 382208440, Int.negSucc 43351526, Int.negSucc 12850767, Int.negSucc 639155, Int.negSucc 158362
],
  [
    Int.ofNat 44959059484432, Int.negSucc 90107952369911, Int.ofNat 90338130302824, Int.negSucc 89981424597894, Int.ofNat 87787569236617, Int.negSucc 82376323300089, Int.ofNat 72138682029765, Int.negSucc 56022009668538,
    Int.ofNat 33815491747664, Int.negSucc 7054098194351, Int.negSucc 20867938831291, Int.ofNat 44780680838000, Int.negSucc 58991210857444, Int.ofNat 59175824527159, Int.negSucc 44412339497519, Int.ofNat 18652679423702,
    Int.ofNat 10091388488881, Int.negSucc 31933324196749, Int.ofNat 39580546036872, Int.negSucc 31139738994811, Int.ofNat 11856608880499, Int.ofNat 8851993337907, Int.negSucc 21406264621343, Int.ofNat 21265179947050,
    Int.negSucc 10638293746446, Int.negSucc 3119146485127, Int.ofNat 11866208784409, Int.negSucc 11603573579938, Int.ofNat 3898220110564, Int.ofNat 5175562438991, Int.negSucc 9646226367341, Int.ofNat 7021276834512,
    Int.ofNat 327849045202, Int.negSucc 7072111239383, Int.ofNat 8815189831595, Int.negSucc 4654794874192, Int.negSucc 2213604228980, Int.ofNat 7106582264702, Int.negSucc 6951634761242, Int.ofNat 2372640007192,
    Int.ofNat 3158730469013, Int.negSucc 5841127615995, Int.ofNat 4220571139100, Int.negSucc 132602782058, Int.negSucc 3321334227023, Int.ofNat 3804289065826, Int.negSucc 1482758549439, Int.negSucc 1240972708222,
    Int.ofNat 2471202926289, Int.negSucc 1609070098923, Int.negSucc 237732693408, Int.ofNat 1265486514297, Int.negSucc 1105322164613, Int.ofNat 267535014691, Int.ofNat 549089412185, Int.negSucc 689216961215,
    Int.ofNat 423744991055, Int.ofNat 168760952581, Int.negSucc 708027950711, Int.ofNat 255731061107, Int.ofNat 454488903215, Int.negSucc 193916688637, Int.negSucc 132601674640, Int.negSucc 29220323899,
    Int.ofNat 11075409079, Int.ofNat 184287190139, Int.ofNat 92897498386, Int.negSucc 54207829583, Int.negSucc 73343940788, Int.negSucc 80145394600, Int.negSucc 51075288611, Int.negSucc 21372215502,
    Int.negSucc 10281758918, Int.negSucc 2328503450, Int.negSucc 901776472, Int.negSucc 110709609, Int.negSucc 35381719, Int.negSucc 1874061, Int.negSucc 500424, Int.ofNat 0
],
  [
    Int.negSucc 13223733076207, Int.ofNat 25199213804969, Int.negSucc 21351037824289, Int.ofNat 14909219764013, Int.negSucc 5793749072540, Int.negSucc 5693913592822, Int.ofNat 19013111090402, Int.negSucc 32827428128863,
    Int.ofNat 45328595984995, Int.negSucc 53908146034883, Int.ofNat 56101726195009, Int.negSucc 49824232115377, Int.ofNat 34906264905592, Int.negSucc 13262522637658, Int.negSucc 10380262732372, Int.ofNat 30021103117408,
    Int.negSucc 39759065183217, Int.ofNat 36668428242792, Int.negSucc 22065722132170, Int.ofNat 1812885794240, Int.ofNat 16002725246352, Int.negSucc 24478850540162, Int.ofNat 21075073347058, Int.negSucc 8916007276553,
    Int.negSucc 5038331365554, Int.ofNat 13527318624348, Int.negSucc 12942140801834, Int.ofNat 4914244714417, Int.ofNat 4915817955706, Int.negSucc 10479201492688, Int.ofNat 8776138094253, Int.negSucc 1551004401915,
    Int.negSucc 6285976689148, Int.ofNat 9701300780520, Int.negSucc 6839280157334, Int.negSucc 23193013764, Int.ofNat 6380030813729, Int.negSucc 8131116622123, Int.ofNat 4732074278220, Int.ofNat 1177251429416,
    Int.negSucc 5575858914692, Int.ofNat 5706221060675, Int.negSucc 2261673785977, Int.negSucc 2036736307259, Int.ofNat 4213437520826, Int.negSucc 3101355022933, Int.ofNat 240421269668, Int.ofNat 2173480205279,
    Int.negSucc 2558433902956, Int.ofNat 1070987361549, Int.ofNat 785817094927, Int.negSucc 1706905122714, Int.ofNat 1112615529053, Int.ofNat 219169719729, Int.negSucc 1002771217830, Int.ofNat 888338410345,
    Int.ofNat 86504704533, Int.negSucc 790249236083, Int.ofNat 283579441313, Int.ofNat 236904795801, Int.negSucc 53446548369, Int.ofNat 113701636148, Int.negSucc 182545911422, Int.negSucc 141494053469,
    Int.ofNat 209154013536, Int.ofNat 141079636830, Int.ofNat 11404335033, Int.negSucc 40318141932, Int.negSucc 97750083614, Int.negSucc 70149892623, Int.negSucc 35864301763, Int.negSucc 18779252701,
    Int.negSucc 4788659214, Int.negSucc 2003516515, Int.negSucc 267842716, Int.negSucc 92239596, Int.negSucc 5220764, Int.negSucc 1501271, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21684362246127, Int.ofNat 43881571215793, Int.negSucc 45297061334658, Int.ofNat 47329426300318, Int.negSucc 49425668352921, Int.ofNat 50842619824634, Int.negSucc 50598184733710, Int.ofNat 47644031769985,
    Int.negSucc 41009879771835, Int.ofNat 30170936981779, Int.negSucc 15385173008200, Int.negSucc 1947571965700, Int.ofNat 19231114071748, Int.negSucc 32983850485387, Int.ofNat 39741869938256, Int.negSucc 37226819657101,
    Int.ofNat 25635562824876, Int.negSucc 8035745346148, Int.negSucc 10024054743023, Int.ofNat 22596343367254, Int.negSucc 25417194049251, Int.ofNat 18247642880634, Int.negSucc 4841292564859, Int.negSucc 8293695849019,
    Int.ofNat 15212149404566, Int.negSucc 13301042144563, Int.ofNat 4479033679105, Int.ofNat 5711403866533, Int.negSucc 11635162279030, Int.ofNat 10118175943998, Int.negSucc 2680590423913, Int.negSucc 6004043336928,
    Int.ofNat 10740368667679, Int.negSucc 8828351358993, Int.ofNat 1946415151557, Int.ofNat 5650555379968, Int.negSucc 9234644956495, Int.ofNat 7021368938843, Int.negSucc 927629884300, Int.negSucc 5010073055711,
    Int.ofNat 7037471402902, Int.negSucc 4446498395298, Int.negSucc 498227423611, Int.ofNat 4280730988002, Int.negSucc 4591298564427, Int.ofNat 1836599807045, Int.ofNat 1635925333746, Int.negSucc 3194859813077,
    Int.ofNat 2209109094213, Int.ofNat 120903656188, Int.negSucc 1893699000043, Int.ofNat 1676473625045, Int.negSucc 225849715089, Int.negSucc 861251924138, Int.ofNat 1020683928995, Int.negSucc 249892953380,
    Int.negSucc 399313518879, Int.ofNat 343281509612, Int.negSucc 284962875936, Int.ofNat 92072938162, Int.ofNat 437956747066, Int.negSucc 275348963916, Int.negSucc 246340110281, Int.ofNat 154534256957,
    Int.ofNat 119984777106, Int.ofNat 101577336447, Int.ofNat 22624638250, Int.negSucc 101002098719, Int.negSucc 83870884495, Int.negSucc 55654925968, Int.negSucc 31763864943, Int.negSucc 9270515311,
    Int.negSucc 4189675814, Int.negSucc 614297920, Int.negSucc 227862351, Int.negSucc 13834673, Int.negSucc 4281404, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16383466596487, Int.negSucc 32204941679168, Int.ofNat 30508130006365, Int.negSucc 27481663128922, Int.ofNat 22969774748867, Int.negSucc 16717778878816, Int.ofNat 8711572600223, Int.ofNat 972737740295,
    Int.negSucc 11698334297314, Int.ofNat 22557694522962, Int.negSucc 31906539385053, Int.ofNat 38066778124110, Int.negSucc 39103362577787, Int.ofNat 34078860185782, Int.negSucc 22939603335860, Int.ofNat 7705150864212,
    Int.ofNat 8407485998140, Int.negSucc 20999855910269, Int.ofNat 26543682482522, Int.negSucc 23324323306720, Int.ofNat 12791655235779, Int.ofNat 819890091669, Int.negSucc 12083757723341, Int.ofNat 16408142197141,
    Int.negSucc 12625714897705, Int.ofNat 3038838228520, Int.ofNat 7038150175145, Int.negSucc 12512019957605, Int.ofNat 10719442804650, Int.negSucc 3006266466640, Int.negSucc 6036539008735, Int.ofNat 11396665101388,
    Int.negSucc 10115527495893, Int.ofNat 3293585077694, Int.ofNat 4942772663248, Int.negSucc 9772790636093, Int.ofNat 8649615413189, Int.negSucc 2693023102467, Int.negSucc 4104937138249, Int.ofNat 7610776654195,
    Int.negSucc 6102177959464, Int.ofNat 1083141776020, Int.ofNat 3689809551720, Int.negSucc 5295329823990, Int.ofNat 3243404338791, Int.ofNat 583913580668, Int.negSucc 3068841158082, Int.ofNat 2932731024291,
    Int.negSucc 890249931886, Int.negSucc 1312678409653, Int.ofNat 1899509891682, Int.negSucc 1002904222660, Int.negSucc 219089517062, Int.ofNat 992285342700, Int.negSucc 823850991901, Int.ofNat 215218911476,
    Int.ofNat 437398582676, Int.negSucc 816697656244, Int.ofNat 195358439934, Int.ofNat 607376365109, Int.negSucc 267889680742, Int.negSucc 185213503367, Int.ofNat 25249386723, Int.ofNat 5031044771,
    Int.ofNat 191044102587, Int.ofNat 101252018708, Int.negSucc 78794711918, Int.negSucc 81977380923, Int.negSucc 79290162086, Int.negSucc 49421029441, Int.negSucc 16878803331, Int.negSucc 8238443159,
    Int.negSucc 1336305579, Int.negSucc 533697123, Int.negSucc 34910430, Int.negSucc 11620955, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9013569406783, Int.negSucc 18543463643258, Int.ofNat 20238992729454, Int.negSucc 22820706546095, Int.ofNat 26253995990606, Int.negSucc 30014316237492, Int.ofNat 33762290606103, Int.negSucc 36643701664248,
    Int.ofNat 37988943535282, Int.negSucc 36781466910960, Int.ofNat 32430369217112, Int.negSucc 24499031716405, Int.ofNat 13439320040013, Int.negSucc 424988258557, Int.negSucc 12396749978497, Int.ofNat 22391958460011,
    Int.negSucc 27092938158904, Int.ofNat 25001728230335, Int.negSucc 16559438615028, Int.ofNat 4145364117140, Int.ofNat 8139450401968, Int.negSucc 16132671498580, Int.ofNat 17000784753882, Int.negSucc 10783748890386,
    Int.ofNat 454638393454, Int.ofNat 9192311355190, Int.negSucc 13700861270342, Int.ofNat 11113797724314, Int.negSucc 3004663884383, Int.negSucc 6351518196304, Int.ofNat 12025020894269, Int.negSucc 11209898618997,
    Int.ofNat 4590272058594, Int.ofNat 4073675248043, Int.negSucc 9866837359074, Int.ofNat 9952057561749, Int.negSucc 4576313108777, Int.negSucc 2696377813079, Int.ofNat 7495304133404, Int.negSucc 7465636482592,
    Int.ofNat 3048477184822, Int.ofNat 2378916426421, Int.negSucc 5395400157766, Int.ofNat 4657811081712, Int.negSucc 1112498103895, Int.negSucc 2320498122234, Int.ofNat 3523777186831, Int.negSucc 2234244710418,
    Int.negSucc 247338821609, Int.ofNat 1951854655189, Int.negSucc 1981519501418, Int.ofNat 609216811880, Int.ofNat 939261045120, Int.negSucc 1341658789653, Int.ofNat 715739615542, Int.ofNat 414091202664,
    Int.negSucc 1017025013643, Int.ofNat 296506474986, Int.ofNat 422906215294, Int.negSucc 183120898928, Int.ofNat 90765089265, Int.negSucc 135152564145, Int.negSucc 174874385721, Int.ofNat 243955403723,
    Int.ofNat 160857068746, Int.negSucc 23577940573, Int.negSucc 53335810836, Int.negSucc 102480809269, Int.negSucc 69962214718, Int.negSucc 28858712475, Int.negSucc 15208553714, Int.negSucc 2758113035,
    Int.negSucc 1185637079, Int.negSucc 83969121, Int.negSucc 30054195, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17820012950426, Int.ofNat 35541075347309, Int.negSucc 35199289348277, Int.ofNat 34465521012744, Int.negSucc 33113174952248, Int.ofNat 30844651766985, Int.negSucc 27344983221970, Int.ofNat 22338877985026,
    Int.negSucc 15683649196106, Int.ofNat 7493926602373, Int.ofNat 1778901575966, Int.negSucc 11221177933059, Int.ofNat 19574568530623, Int.negSucc 25274841410268, Int.ofNat 26974837100300, Int.negSucc 23771182735604,
    Int.ofNat 15958654056576, Int.negSucc 4957800814823, Int.negSucc 6456065568230, Int.ofNat 15158697870664, Int.negSucc 18394045662062, Int.ofNat 15114004568689, Int.negSucc 6549123232663, Int.negSucc 4062906416076,
    Int.ofNat 12336685967218, Int.negSucc 14983805972747, Int.ofNat 10761970056567, Int.negSucc 1815957793502, Int.negSucc 7741901868288, Int.ofNat 13351453099988, Int.negSucc 12319740633541, Int.ofNat 5483523881962,
    Int.ofNat 3750336276154, Int.negSucc 10412622968485, Int.ofNat 11355181989727, Int.negSucc 6422925710516, Int.negSucc 1393938814476, Int.ofNat 7486687516140, Int.negSucc 8826308670910, Int.ofNat 5097766275945,
    Int.ofNat 947000348379, Int.negSucc 5439457126358, Int.ofNat 6016709179058, Int.negSucc 2875418808212, Int.negSucc 1410595439738, Int.ofNat 4007270623282, Int.negSucc 3468850746216, Int.ofNat 782668221032,
    Int.ofNat 1793231654424, Int.negSucc 2646615653842, Int.ofNat 1328368474922, Int.ofNat 676576384579, Int.negSucc 1472889427607, Int.ofNat 1022456630623, Int.ofNat 86100537989, Int.negSucc 783323706689,
    Int.ofNat 474060247902, Int.negSucc 105699040911, Int.negSucc 81379202907, Int.ofNat 488208807524, Int.negSucc 265789655259, Int.negSucc 325851375852, Int.ofNat 229254538805, Int.ofNat 154497630271,
    Int.ofNat 62682023400, Int.ofNat 8015509987, Int.negSucc 117628385851, Int.negSucc 88398537912, Int.negSucc 46230260656, Int.negSucc 26291423569, Int.negSucc 5402243152, Int.negSucc 2498727789,
    Int.negSucc 192686671, Int.negSucc 74133681, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 4274241628083, Int.negSucc 8042147426577, Int.ofNat 6717520639930, Int.negSucc 4370972272319, Int.ofNat 1216321463010, Int.ofNat 2887788960359, Int.negSucc 7587309971466, Int.ofNat 12809532915855,
    Int.negSucc 17904946115867, Int.ofNat 22460408729566, Int.negSucc 25524344193085, Int.ofNat 26490825832866, Int.negSucc 24536108651157, Int.ofNat 19510449006173, Int.negSucc 11610580955532, Int.ofNat 1954471084434,
    Int.ofNat 7712865332933, Int.negSucc 15263829289903, Int.ofNat 18601053805332, Int.negSucc 16745424508121, Int.ofNat 9850490373855, Int.negSucc 140299597207, Int.negSucc 9376685912927, Int.ofNat 15100675807345,
    Int.negSucc 14931222416957, Int.ofNat 8778939580821, Int.ofNat 925097557482, Int.negSucc 10024271010253, Int.ofNat 14701787463332, Int.negSucc 12730961276973, Int.ofNat 5219330277910, Int.ofNat 4336621467386,
    Int.negSucc 11320999746897, Int.ofNat 12449546619130, Int.negSucc 7510323175185, Int.negSucc 670569148855, Int.ofNat 7642324379527, Int.negSucc 9842546144730, Int.ofNat 6565255110746, Int.negSucc 240115665666,
    Int.negSucc 5293178985830, Int.ofNat 6885862637257, Int.negSucc 4195224280720, Int.negSucc 400927567537, Int.ofNat 3947753831303, Int.negSucc 4219681528765, Int.ofNat 1734962254762, Int.ofNat 1171653679556,
    Int.negSucc 2687907957782, Int.ofNat 1955855951245, Int.negSucc 62265129188, Int.negSucc 1167079815581, Int.ofNat 1317922021606, Int.negSucc 552857295663, Int.negSucc 321401192435, Int.ofNat 724716302117,
    Int.negSucc 727364675257, Int.ofNat 6278793220, Int.ofNat 787503466868, Int.negSucc 327228377447, Int.negSucc 322315672206, Int.ofNat 138893004002, Int.ofNat 46367224521, Int.ofNat 164423606899,
    Int.ofNat 94752041157, Int.negSucc 114672610374, Int.negSucc 95917784251, Int.negSucc 69155558346, Int.negSucc 42397579883, Int.negSucc 10041177345, Int.negSucc 4995347484, Int.negSucc 422189111,
    Int.negSucc 174572862, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10981939813218, Int.negSucc 22159910627911, Int.ofNat 22763257768035, Int.negSucc 23636260246865, Int.ofNat 24652760401747, Int.negSucc 25552270516753, Int.ofNat 26045340201033, Int.negSucc 25777495450691,
    Int.ofNat 24351535501652, Int.negSucc 21477239414375, Int.ofNat 16888677820758, Int.negSucc 10712691707482, Int.ofNat 3219802255363, Int.ofNat 4678219097764, Int.negSucc 11971154149626, Int.ofNat 17145520387148,
    Int.negSucc 19084802855868, Int.ofNat 16888264402177, Int.negSucc 10805318079512, Int.ofNat 2001697229943, Int.ofNat 7226330516097, Int.negSucc 14171183741344, Int.ofNat 16539477379931, Int.negSucc 13283219315397,
    Int.ofNat 5379035020322, Int.ofNat 4470249075103, Int.negSucc 12535931237724, Int.ofNat 15600429798375, Int.negSucc 12387583644469, Int.ofNat 4204818591812, Int.ofNat 5392361783587, Int.negSucc 12118756963382,
    Int.ofNat 13125424472087, Int.negSucc 8064321664613, Int.negSucc 215241094292, Int.ofNat 7558665148071, Int.negSucc 10428877526786, Int.ofNat 7645980670420, Int.negSucc 1443297316588, Int.negSucc 4643884146322,
    Int.ofNat 7264671067216, Int.negSucc 5353140649657, Int.ofNat 922654082636, Int.ofNat 3250741681335, Int.negSucc 4642170051656, Int.ofNat 2911570002698, Int.ofNat 84659616442, Int.negSucc 2369873679470,
    Int.ofNat 2629637430585, Int.negSucc 1166936991560, Int.negSucc 658108280360, Int.ofNat 1698136519890, Int.negSucc 1262209047582, Int.ofNat 95391606530, Int.ofNat 900769468326, Int.negSucc 1125912508610,
    Int.ofNat 124048162725, Int.ofNat 769221012186, Int.negSucc 328536819635, Int.negSucc 82198038702, Int.negSucc 3372225678, Int.negSucc 156981183115, Int.ofNat 254028736293, Int.ofNat 180053609426,
    Int.negSucc 83785429925, Int.negSucc 80911612765, Int.negSucc 96112453648, Int.negSucc 63393781373, Int.negSucc 17706836618, Int.negSucc 9469622550, Int.negSucc 883913881, Int.negSucc 392788939,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10144479746554, Int.ofNat 20077854259610, Int.negSucc 19439755107606, Int.ofNat 18299447341189, Int.negSucc 16580301631773, Int.ofNat 14171738985482, Int.negSucc 10991564250056, Int.ofNat 7006466315085,
    Int.negSucc 2266898881154, Int.negSucc 3006036536367, Int.ofNat 8459634785793, Int.negSucc 13481884703951, Int.ofNat 17393598103341, Int.negSucc 19350392979186, Int.ofNat 18739190884765, Int.negSucc 15151380109639,
    Int.ofNat 8849196302032, Int.negSucc 695993033935, Int.negSucc 7720401217870, Int.ofNat 14401501704966, Int.negSucc 17525839843575, Int.ofNat 15840342449972, Int.negSucc 9617057979006, Int.ofNat 336394278334,
    Int.ofNat 9011599457221, Int.negSucc 15377632809665, Int.ofNat 16358637939002, Int.negSucc 11436169518724, Int.ofNat 2513248550532, Int.ofNat 7124706741749, Int.negSucc 13356322265933, Int.ofNat 13879995881761,
    Int.negSucc 8528854197136, Int.negSucc 63956367584, Int.ofNat 7720628227178, Int.negSucc 11153061850549, Int.ofNat 8861636449830, Int.negSucc 2647229033751, Int.negSucc 3980389373004, Int.ofNat 7667162142638,
    Int.negSucc 6691084547735, Int.ofNat 2370473438182, Int.ofNat 2485533265824, Int.negSucc 5056662454603, Int.ofNat 4226755491590, Int.negSucc 1076966022790, Int.negSucc 2088932754325, Int.ofNat 3248031092654,
    Int.negSucc 2165769612875, Int.negSucc 143994680133, Int.ofNat 1936241438449, Int.negSucc 1752436507969, Int.ofNat 425464162026, Int.ofNat 802929424761, Int.negSucc 1171617500246, Int.ofNat 358334333894,
    Int.ofNat 375557712262, Int.negSucc 314728575568, Int.ofNat 357299531511, Int.negSucc 152563855232, Int.negSucc 386280836540, Int.ofNat 300855639226, Int.ofNat 219183859876, Int.negSucc 19636377583,
    Int.negSucc 32605510047, Int.negSucc 123128309071, Int.negSucc 87030157662, Int.negSucc 29609310191, Int.negSucc 17009721406, Int.negSucc 1769520719, Int.negSucc 845091355, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2354657356529, Int.ofNat 5022341709575, Int.negSucc 5823181460064, Int.ofNat 7208305450613, Int.negSucc 8996146775002, Int.ofNat 11197451845570, Int.negSucc 13549029078697, Int.ofNat 15905790797411,
    Int.negSucc 17890187562904, Int.ofNat 19168898357622, Int.negSucc 19314217082603, Int.ofNat 17922264104022, Int.negSucc 14783958154585, Int.ofNat 9768687420832, Int.negSucc 3326705154602, Int.negSucc 4001066351804,
    Int.ofNat 10885513433190, Int.negSucc 16208536580451, Int.ofNat 18407368407580, Int.negSucc 16838786711573, Int.ofNat 11244022483230, Int.negSucc 2779060793163, Int.negSucc 6593938025673, Int.ofNat 14301447203200,
    Int.negSucc 17808785169854, Int.ofNat 15981518529784, Int.negSucc 8964971683564, Int.negSucc 759579308424, Int.ofNat 9978494929279, Int.negSucc 15184529595133, Int.ofNat 14437371065238, Int.negSucc 8229247879696,
    Int.negSucc 863483551627, Int.ofNat 8747077889582, Int.negSucc 12157460552475, Int.ofNat 9843984191277, Int.negSucc 3301016116448, Int.negSucc 3925886091175, Int.ofNat 8253084457633, Int.negSucc 7838837411906,
    Int.ofNat 3460568810055, Int.ofNat 2046079768149, Int.negSucc 5392044455711, Int.ofNat 5182486001062, Int.negSucc 2002174407465, Int.negSucc 1782046375007, Int.ofNat 3525265521425, Int.negSucc 2770719177603,
    Int.ofNat 436104751626, Int.ofNat 1715822293820, Int.negSucc 1948877080153, Int.ofNat 867641658829, Int.ofNat 363902089267, Int.negSucc 1009122390696, Int.ofNat 739086519381, Int.negSucc 226875073867,
    Int.negSucc 316605102753, Int.ofNat 824934420240, Int.negSucc 270223305256, Int.negSucc 521609101174, Int.ofNat 285203300068, Int.ofNat 163483971129, Int.ofNat 74242629535, Int.ofNat 52642462697,
    Int.negSucc 143507639848, Int.negSucc 107830182155, Int.negSucc 46913177731, Int.negSucc 28914730811, Int.negSucc 3389316950, Int.negSucc 1739893966, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9557803276427, Int.negSucc 19179856248537, Int.ofNat 19150317305229, Int.negSucc 19166713901374, Int.ofNat 18917329165012, Int.negSucc 18473069244114, Int.ofNat 17443839053537, Int.negSucc 15872212541257,
    Int.ofNat 13357233942104, Int.negSucc 10017668941687, Int.ofNat 5604347423170, Int.negSucc 488648616570, Int.negSucc 5201769293180, Int.ofNat 10702651758235, Int.negSucc 15415523190245, Int.ofNat 18346543158004,
    Int.negSucc 18773692157844, Int.ofNat 16164929179355, Int.negSucc 10514847612556, Int.ofNat 2638831545173, Int.ofNat 6138062071690, Int.negSucc 13703055583436, Int.ofNat 18210357345008, Int.negSucc 18073872318308,
    Int.ofNat 13112739391275, Int.negSucc 4455720048137, Int.negSucc 5389676752636, Int.ofNat 13259652485959, Int.negSucc 16523876227712, Int.ofNat 13990734375287, Int.negSucc 6624175435045, Int.negSucc 2639329974081,
    Int.ofNat 10178719559879, Int.negSucc 12946575680208, Int.ofNat 10061322565455, Int.negSucc 3253087435342, Int.negSucc 4239081827564, Int.ofNat 8712766606585, Int.negSucc 8426543218947, Int.ofNat 4144589662608,
    Int.ofNat 1639674990300, Int.negSucc 5415715021578, Int.ofNat 5652973230908, Int.negSucc 2814089211839, Int.negSucc 1126721590980, Int.ofNat 3407097584357, Int.negSucc 3200567269824, Int.ofNat 1228761611109,
    Int.ofNat 1060651450859, Int.negSucc 2016406644094, Int.ofNat 1554748574677, Int.negSucc 266953412061, Int.negSucc 878270628723, Int.ofNat 1167876339517, Int.negSucc 760133340056, Int.negSucc 303396126013,
    Int.ofNat 1095747866592, Int.negSucc 351718742480, Int.negSucc 444533482864, Int.ofNat 209850692764, Int.negSucc 14419796952, Int.ofNat 183435580760, Int.ofNat 164025920532, Int.negSucc 148543626176,
    Int.negSucc 116512190028, Int.negSucc 70342243298, Int.negSucc 46425142497, Int.negSucc 6214728147, Int.negSucc 3430076677, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3961269760021, Int.ofNat 7692880657337, Int.negSucc 7008736852739, Int.ofNat 5840672727875, Int.negSucc 4169820135003, Int.ofNat 1978833585127, Int.ofNat 734771345764, Int.negSucc 3901784287111,
    Int.ofNat 7431150892740, Int.negSucc 11072114222646, Int.ofNat 14559889020716, Int.negSucc 17416200615395, Int.ofNat 19216118128547, Int.negSucc 19389149023668, Int.ofNat 17588891314824, Int.negSucc 13568110940524,
    Int.ofNat 7522545331565, Int.negSucc 50616599335, Int.negSucc 7792302804560, Int.ofNat 14534614863440, Int.negSucc 18750836558665, Int.ofNat 19154064278818, Int.negSucc 15375123682137, Int.ofNat 7932728269828,
    Int.ofNat 1464827358598, Int.negSucc 10296383783377, Int.ofNat 16101475979707, Int.negSucc 16858642636853, Int.ofNat 12465681141703, Int.negSucc 4192256609661, Int.negSucc 4922535852376, Int.ofNat 11563563712882,
    Int.negSucc 13451464026494, Int.ofNat 9861851540919, Int.negSucc 2852452557878, Int.negSucc 4570157415838, Int.ofNat 9093063548388, Int.negSucc 8856061514280, Int.ofNat 4750214834313, Int.ofNat 1055646394393,
    Int.negSucc 5311292957805, Int.ofNat 6112833688067, Int.negSucc 3728580447476, Int.negSucc 213415771224, Int.ofNat 3201071099488, Int.negSucc 3794984038487, Int.ofNat 2154002073915, Int.ofNat 368414697392,
    Int.negSucc 2113833299901, Int.ofNat 2306442651673, Int.negSucc 849551656471, Int.negSucc 841120236401, Int.ofNat 1461458478566, Int.negSucc 1050911752536, Int.negSucc 187965649187, Int.ofNat 1030747922284,
    Int.negSucc 430124078683, Int.negSucc 110240830655, Int.ofNat 100499181118, Int.negSucc 294214988835, Int.ofNat 285272349050, Int.ofNat 271556959904, Int.negSucc 129500107627, Int.negSucc 100726784737,
    Int.negSucc 99641877969, Int.negSucc 70194209919, Int.negSucc 10914504923, Int.negSucc 6479033723, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6961068680639, Int.ofNat 14088982494231, Int.negSucc 14626086886528, Int.ofNat 15442335610160, Int.negSucc 16527078580064, Int.ofNat 17706013489841, Int.negSucc 18912210461772, Int.ofNat 19854111669683,
    Int.negSucc 20409543459214, Int.ofNat 20172345938627, Int.negSucc 19025715834681, Int.ofNat 16551872559692, Int.negSucc 12808222775996, Int.ofNat 7605410870520, Int.negSucc 1421430648860, Int.negSucc 5423549668591,
    Int.ofNat 11921044425811, Int.negSucc 17222677277508, Int.ofNat 20175122398980, Int.negSucc 19975224961807, Int.ofNat 16311572527738, Int.negSucc 9407255709028, Int.ofNat 655663271376, Int.ofNat 8360129709294,
    Int.negSucc 15163828494090, Int.ofNat 18166505567633, Int.negSucc 16199501252012, Int.ofNat 9808449685803, Int.negSucc 907114755859, Int.negSucc 7838184059552, Int.ofNat 13291362150192, Int.negSucc 13915946269695,
    Int.ofNat 9472366839463, Int.negSucc 1980938998135, Int.negSucc 5394986952271, Int.ofNat 9830067265558, Int.negSucc 9523702166660, Int.ofNat 5221606899061, Int.ofNat 780502917277, Int.negSucc 5519628984123,
    Int.ofNat 6850598088489, Int.negSucc 4589578360672, Int.ofNat 433781220001, Int.ofNat 3187334421346, Int.negSucc 4474468377231, Int.ofNat 2922852542696, Int.negSucc 47403976668, Int.negSucc 2187714582633,
    Int.ofNat 2778593113441, Int.negSucc 1273637169621, Int.negSucc 712107381518, Int.ofNat 1494018542238, Int.negSucc 1163385408557, Int.ofNat 105074913597, Int.ofNat 678187927579, Int.negSucc 547313269222,
    Int.ofNat 404822839164, Int.negSucc 8581445242, Int.negSucc 596912655055, Int.ofNat 356615214126, Int.ofNat 328424572932, Int.negSucc 80633362797, Int.negSucc 47812867129, Int.negSucc 133019158783,
    Int.negSucc 99482854347, Int.negSucc 18367648775, Int.negSucc 11732304310, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10072506515955, Int.negSucc 20133093547340, Int.ofNat 19818310369290, Int.negSucc 19414268186796, Int.ofNat 18588894652248, Int.negSucc 17491219164620, Int.ofNat 15769751796610, Int.negSucc 13531868956491,
    Int.ofNat 10482835645252, Int.negSucc 6750590218083, Int.ofNat 2231395086824, Int.ofNat 2825685223855, Int.negSucc 8172274103263, Int.ofNat 13362301684371, Int.negSucc 17731779086004, Int.ofNat 20733186720397,
    Int.negSucc 21518202531149, Int.ofNat 19841372684180, Int.negSucc 15275663206526, Int.ofNat 8454689258515, Int.negSucc 1798024113, Int.negSucc 8430059283356, Int.ofNat 15314112891083, Int.negSucc 18967445122412,
    Int.ofNat 18333087933955, Int.negSucc 13457484887112, Int.ofNat 5288012089985, Int.ofNat 3833836429297, Int.negSucc 11444966726220, Int.ofNat 15145792430322, Int.negSucc 13832179923748, Int.ofNat 8131075770215,
    Int.negSucc 113747387322, Int.negSucc 7111736201989, Int.ofNat 10870825249282, Int.negSucc 9967063932038, Int.ofNat 5099281058670, Int.ofNat 1270812911267, Int.negSucc 6090692215910, Int.ofNat 7502414558073,
    Int.negSucc 5063948133821, Int.ofNat 572594405230, Int.ofNat 3289531038768, Int.negSucc 4864938906767, Int.ofNat 3384016729177, Int.negSucc 311605070130, Int.negSucc 2073721293070, Int.ofNat 2860886913621,
    Int.negSucc 1635566098700, Int.negSucc 285779478717, Int.ofNat 1309830475560, Int.negSucc 1315885880762, Int.ofNat 559625256519, Int.ofNat 246646116972, Int.negSucc 709683043423, Int.ofNat 922320667128,
    Int.negSucc 97503586445, Int.negSucc 803645617747, Int.ofNat 384250767463, Int.ofNat 283427031108, Int.negSucc 2320426590, Int.ofNat 50296909973, Int.negSucc 166778430456, Int.negSucc 131175589175,
    Int.negSucc 29630876403, Int.negSucc 20377160117, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 1504337677802, Int.ofNat 2800717759844, Int.negSucc 2039594253033, Int.ofNat 859502743981, Int.ofNat 883717241505, Int.negSucc 3027052530151, Int.ofNat 5695082583937, Int.negSucc 8641227512316,
    Int.ofNat 11916998974173, Int.negSucc 15133178091422, Int.ofNat 18212128364906, Int.negSucc 20608151864304, Int.ofNat 22117300782588, Int.negSucc 22151339114874, Int.ofNat 20525229858675, Int.negSucc 16910537999044,
    Int.ofNat 11446774602359, Int.negSucc 4461580796777, Int.negSucc 3303272829366, Int.ofNat 10736451277885, Int.negSucc 16656219972916, Int.ofNat 19765810430407, Int.negSucc 19310944805674, Int.ofNat 15061946857736,
    Int.negSucc 7730659229007, Int.negSucc 1077310360708, Int.ofNat 9321838984964, Int.negSucc 14717394279997, Int.ofNat 15844704235736, Int.negSucc 12353642836681, Int.ofNat 5352143948913, Int.ofNat 2659589252327,
    Int.negSucc 9119012607222, Int.ofNat 11637824962044, Int.negSucc 9624319978414, Int.ofNat 4266281480134, Int.ofNat 2220136994499, Int.negSucc 6698330847501, Int.ofNat 7722418867353, Int.negSucc 5154518055024,
    Int.ofNat 533729938355, Int.ofNat 3309610745813, Int.negSucc 4911843588749, Int.ofNat 3703373661974, Int.negSucc 740424826115, Int.negSucc 1771818382751, Int.ofNat 2828334514510, Int.negSucc 2082567647609,
    Int.ofNat 382705257821, Int.ofNat 1087155259889, Int.negSucc 1647509408411, Int.ofNat 1052990152048, Int.negSucc 47891308631, Int.negSucc 864824815547, Int.ofNat 1253398270740, Int.negSucc 177564741197,
    Int.negSucc 804682901426, Int.ofNat 372647216765, Int.ofNat 102011316373, Int.ofNat 97187256443, Int.ofNat 190960645380, Int.negSucc 195424221669, Int.negSucc 158876067161, Int.negSucc 45838407757,
    Int.negSucc 33961933528, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9170533041514, Int.ofNat 18472795212895, Int.negSucc 18905408239090, Int.ofNat 19547889355551, Int.negSucc 20390127018510, Int.ofNat 21269556960466, Int.negSucc 22125185642409, Int.ofNat 22705721403807,
    Int.negSucc 22903879498616, Int.ofNat 22393329789721, Int.negSucc 21063994902209, Int.ofNat 18601404184360, Int.negSucc 15004401976328, Int.ofNat 10154736498642, Int.negSucc 4323691227966, Int.negSucc 2186542044113,
    Int.ofNat 8738461787091, Int.negSucc 14539456170969, Int.ofNat 18781917848817, Int.negSucc 20523510978746, Int.ofNat 19395158509654, Int.negSucc 15071654154488, Int.ofNat 8313490587971, Int.negSucc 38272693789,
    Int.negSucc 7947208706746, Int.ofNat 13923912829311, Int.negSucc 16470760095733, Int.ofNat 14714653738277, Int.negSucc 9383637960140, Int.ofNat 1698869370698, Int.ofNat 5739814363042, Int.negSucc 10767588216883,
    Int.ofNat 11880157345446, Int.negSucc 8709404466045, Int.ofNat 3019695437183, Int.ofNat 3205409186133, Int.negSucc 7269829918806, Int.ofNat 7795468829531, Int.negSucc 5135313769403, Int.ofNat 580381296421,
    Int.ofNat 3345322891970, Int.negSucc 5029919239128, Int.ofNat 4099870459584, Int.negSucc 1320079879872, Int.negSucc 1519485641066, Int.ofNat 3025845591323, Int.negSucc 2605677707654, Int.ofNat 976571847998,
    Int.ofNat 976682513140, Int.negSucc 2061137857078, Int.ofNat 1434336248467, Int.negSucc 147866436310, Int.negSucc 926141877203, Int.ofNat 1313133720765, Int.negSucc 287610128172, Int.negSucc 558673473508,
    Int.ofNat 343644501488, Int.negSucc 211521150310, Int.ofNat 202825111263, Int.ofNat 355689177185, Int.negSucc 212456752467, Int.negSucc 172497630518, Int.negSucc 68020659412, Int.negSucc 54339093645,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10896435666924, Int.negSucc 21713378554711, Int.ofNat 21407408541776, Int.negSucc 20885668281225, Int.ofNat 20046334841076, Int.negSucc 18833671425026, Int.ofNat 17151033742269, Int.negSucc 14886018264253,
    Int.ofNat 12015399070954, Int.negSucc 8412075956154, Int.ofNat 4229033097185, Int.ofNat 598368009427, Int.negSucc 5629266808708, Int.ofNat 10786924947670, Int.negSucc 15307319090677, Int.ofNat 18979235541208,
    Int.negSucc 20891956118354, Int.ofNat 20894148338087, Int.negSucc 18394578941087, Int.ofNat 13661555154974, Int.negSucc 6997026828323, Int.negSucc 686133802662, Int.ofNat 8051102134492, Int.negSucc 13924540044283,
    Int.ofNat 16757169097147, Int.negSucc 16176377196831, Int.ofNat 11897835990848, Int.negSucc 5151882904719, Int.negSucc 2447932999949, Int.ofNat 8885526650100, Int.negSucc 12155689244780, Int.ofNat 11671779032061,
    Int.negSucc 7469326395797, Int.ofNat 1361360267811, Int.ofNat 4489515057125, Int.negSucc 8055512866835, Int.ofNat 8065987534334, Int.negSucc 5000319973434, Int.ofNat 376909434424, Int.ofNat 3711819605261,
    Int.negSucc 5513831068947, Int.ofNat 4505139762922, Int.negSucc 1646706656728, Int.negSucc 1546778957585, Int.ofNat 3458449817897, Int.negSucc 3030123544478, Int.ofNat 1225753569331, Int.ofNat 973653551259,
    Int.negSucc 2312139483618, Int.ofNat 1638903126019, Int.negSucc 191515971990, Int.negSucc 835715084302, Int.ofNat 1179553187802, Int.negSucc 467753418305, Int.negSucc 128170186360, Int.ofNat 326111740007,
    Int.negSucc 602283419095, Int.ofNat 297130821341, Int.ofNat 508952408819, Int.negSucc 211902253115, Int.negSucc 158831254908, Int.negSucc 96847974306, Int.negSucc 83496656089, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1989281811014, Int.ofNat 3838305225849, Int.negSucc 3054757300856, Int.ofNat 1988086945133, Int.negSucc 277102364792, Int.negSucc 1703882585604, Int.ofNat 4284807140409, Int.negSucc 7046637146373,
    Int.ofNat 10233202240205, Int.negSucc 13352033791745, Int.ofNat 16496306996070, Int.negSucc 19107222863752, Int.ofNat 21095602357948, Int.negSucc 21931821270837, Int.ofNat 21410158707948, Int.negSucc 19253200356884,
    Int.ofNat 15341235332276, Int.negSucc 9946628771039, Int.ofNat 3297462894708, Int.ofNat 3636878159022, Int.negSucc 10207852245340, Int.ofNat 15085186675428, Int.negSucc 17590202259547, Int.ofNat 16945297147598,
    Int.negSucc 13199269392715, Int.ofNat 7027244500223, Int.ofNat 402584856825, Int.negSucc 7198382865914, Int.ofNat 11872471995333, Int.negSucc 13074625136786, Int.ofNat 10619332520770, Int.negSucc 5356316002991,
    Int.negSucc 1051424391892, Int.ofNat 6409839202284, Int.negSucc 8986286619023, Int.ofNat 8161697883971, Int.negSucc 4366356009971, Int.negSucc 530912647779, Int.ofNat 4473840415093, Int.negSucc 6082786496944,
    Int.ofNat 4635402533206, Int.negSucc 1433539660384, Int.negSucc 1828098153663, Int.ofNat 3807921213709, Int.negSucc 3217151157547, Int.ofNat 1185181389674, Int.ofNat 957587267604, Int.negSucc 2267627913530,
    Int.ofNat 1736055244406, Int.negSucc 378335510696, Int.negSucc 619211712215, Int.ofNat 1045482895024, Int.negSucc 725464105928, Int.ofNat 336989962622, Int.ofNat 339586366642, Int.negSucc 973926024188,
    Int.ofNat 366957758894, Int.ofNat 603475332681, Int.negSucc 190323034662, Int.negSucc 103458128332, Int.negSucc 132333824167, Int.negSucc 123256968513, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8816245718147, Int.ofNat 17764615088893, Int.negSucc 18179983965765, Int.ofNat 18811732615232, Int.negSucc 19645386874718, Int.ofNat 20543102756592, Int.negSucc 21463529220902, Int.ofNat 22176106409803,
    Int.negSucc 22622409888407, Int.ofNat 22481688106814, Int.negSucc 21711280459040, Int.ofNat 19959604128539, Int.negSucc 17275229096633, Int.ofNat 13415047012479, Int.negSucc 8630879415951, Int.ofNat 2979044076357,
    Int.ofNat 3005306239535, Int.negSucc 8847709825668, Int.ofNat 13819764036083, Int.negSucc 17179582905892, Int.ofNat 18379500299608, Int.negSucc 16931075258753, Int.ofNat 13003440657876, Int.negSucc 6988553728737,
    Int.negSucc 20755206007, Int.ofNat 6690248317117, Int.negSucc 11664868120687, Int.ofNat 13668505753978, Int.negSucc 12383359675809, Int.ofNat 8032947263833, Int.negSucc 1907142417595, Int.negSucc 4106345676955,
    Int.ofNat 8430494707099, Int.negSucc 9479745170940, Int.ofNat 7406967215502, Int.negSucc 3014306754277, Int.negSucc 1982262895824, Int.ofNat 5318397736484, Int.negSucc 6260790187878, Int.ofNat 4364432848851,
    Int.negSucc 876586028367, Int.negSucc 2160555165123, Int.ofNat 3864490787931, Int.negSucc 3228429277009, Int.ofNat 1151168054375, Int.ofNat 858272757514, Int.negSucc 2071614632358, Int.ofNat 1860384712964,
    Int.negSucc 771426833844, Int.negSucc 384433549232, Int.ofNat 1085805253263, Int.negSucc 1018501077831, Int.ofNat 669505018069, Int.ofNat 380948121957, Int.negSucc 1220770976154, Int.ofNat 409831540087,
    Int.ofNat 592571931301, Int.negSucc 148737345368, Int.ofNat 5972479962, Int.negSucc 173561811175, Int.negSucc 174852908821, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10775848242565, Int.negSucc 21476986754742, Int.ofNat 21238195654260, Int.negSucc 20803188480732, Int.ofNat 20126853368558, Int.negSucc 19123898039187, Int.ofNat 17747615577279, Int.negSucc 15868338369894,
    Int.ofNat 13486575857055, Int.negSucc 10462328513844, Int.ofNat 6915448547626, Int.negSucc 2760030209484, Int.negSucc 1686618964149, Int.ofNat 6379064535944, Int.negSucc 10774713376738, Int.ofNat 14662562622546,
    Int.negSucc 17389021962222, Int.ofNat 18666532831939, Int.negSucc 18051713279543, Int.ofNat 15423537060758, Int.negSucc 10983789282756, Int.ofNat 5045300299394, Int.ofNat 1345555066243, Int.negSucc 7454586275244,
    Int.ofNat 11869816613512, Int.negSucc 13947669120922, Int.ofNat 13063182633011, Int.negSucc 9374210789911, Int.ofNat 3936387691437, Int.ofNat 2219261790445, Int.negSucc 7032520930282, Int.ofNat 9616062908587,
    Int.negSucc 9064509826281, Int.ofNat 5756309772509, Int.negSucc 1182480148554, Int.negSucc 3407458783714, Int.ofNat 5956396079928, Int.negSucc 6018427068232, Int.ofNat 3845563152965, Int.negSucc 348866506206,
    Int.negSucc 2460744844707, Int.ofNat 3814629118512, Int.negSucc 3241985558393, Int.ofNat 1293298296547, Int.ofNat 766187854704, Int.negSucc 2029575068910, Int.ofNat 2082717366265, Int.negSucc 1213846182496,
    Int.negSucc 256043673697, Int.ofNat 1331822220509, Int.negSucc 1271186252403, Int.ofNat 773443180324, Int.ofNat 423401579759, Int.negSucc 1272660632207, Int.ofNat 436655348468, Int.ofNat 446900163187,
    Int.negSucc 93696571091, Int.ofNat 175610716240, Int.negSucc 218520801045, Int.negSucc 238435784756, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2619264085301, Int.ofNat 5116690082154, Int.negSucc 4462549802380, Int.ofNat 3558317965336, Int.negSucc 2125273510676, Int.ofNat 438106353222, Int.ofNat 1736145988150, Int.negSucc 4122148914247,
    Int.ofNat 6851274788468, Int.negSucc 9640605034524, Int.ofNat 12455189082875, Int.negSucc 15018942794658, Int.ofNat 17088859083726, Int.negSucc 18460862387361, Int.ofNat 18717763078053, Int.negSucc 17863533019491,
    Int.ofNat 15462576774341, Int.negSucc 11899819390131, Int.ofNat 6977365325673, Int.negSucc 1535022692697, Int.negSucc 4180215772763, Int.ofNat 9107824234401, Int.negSucc 12635332878948, Int.ofNat 14110269217035,
    Int.negSucc 13027063000959, Int.ofNat 9833081200892, Int.negSucc 4692998473355, Int.negSucc 849284995455, Int.ofNat 5944536185949, Int.negSucc 9126196714983, Int.ofNat 9686819532812, Int.negSucc 7754630809631,
    Int.ofNat 3674679438333, Int.ofNat 827168593281, Int.negSucc 4618001068783, Int.ofNat 6402033105499, Int.negSucc 5688299651977, Int.ofNat 3209290854271, Int.ofNat 151152750170, Int.negSucc 2871266347885,
    Int.ofNat 3993219202950, Int.negSucc 3312889059354, Int.ofNat 1423620939769, Int.ofNat 860684325258, Int.negSucc 2312261578933, Int.ofNat 2339267038371, Int.negSucc 1444259016684, Int.negSucc 292863667052,
    Int.ofNat 1649287943921, Int.negSucc 1417766359515, Int.ofNat 678773001885, Int.ofNat 430992169537, Int.negSucc 1132138740418, Int.ofNat 468481841486, Int.ofNat 169970848830, Int.negSucc 36857252364,
    Int.ofNat 401480249962, Int.negSucc 264130465513, Int.negSucc 312615806680, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6899277477998, Int.ofNat 13847885000100, Int.negSucc 14277421226126, Int.ofNat 14767867882234, Int.negSucc 15583551580823, Int.ofNat 16341149089891, Int.negSucc 17299954985473, Int.ofNat 17990674943458,
    Int.negSucc 18674984318167, Int.ofNat 18799339096636, Int.negSucc 18639095927738, Int.ofNat 17608654852059, Int.negSucc 16021544816024, Int.ofNat 13384384211130, Int.negSucc 10084184720718, Int.ofNat 5903584116012,
    Int.negSucc 1316965634949, Int.negSucc 3455672665335, Int.ofNat 7926998255724, Int.negSucc 11453531350751, Int.ofNat 13754496193297, Int.negSucc 14084044557315, Int.ofNat 12671597007596, Int.negSucc 9220531292959,
    Int.ofNat 4595979326444, Int.ofNat 677863501517, Int.negSucc 5479419501393, Int.ofNat 8787474461674, Int.negSucc 10066581644684, Int.ofNat 8801003629498, Int.negSucc 5629054655697, Int.ofNat 1265054626282,
    Int.ofNat 2988662753406, Int.negSucc 5852018477001, Int.ofNat 6689923888684, Int.negSucc 5286469482258, Int.ofNat 2302946993677, Int.ofNat 998182898157, Int.negSucc 3522314621193, Int.ofNat 4402206315737,
    Int.negSucc 3269611574809, Int.ofNat 1182921310995, Int.ofNat 1227917454301, Int.negSucc 2777835031366, Int.ofNat 2486139293380, Int.negSucc 1316715595668, Int.negSucc 453726774467, Int.ofNat 1843470737736,
    Int.negSucc 1444696301745, Int.ofNat 522696342247, Int.ofNat 382305460922, Int.negSucc 882932170438, Int.ofNat 527611623442, Int.negSucc 194490266494, Int.ofNat 7204960268, Int.ofNat 667142726413,
    Int.negSucc 306508044819, Int.negSucc 394167756248, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 9130854890673, Int.negSucc 18274736068853, Int.ofNat 18069283620836, Int.negSucc 17851679697219, Int.ofNat 17362125294308, Int.negSucc 16751637971068, Int.ofNat 15778008873411, Int.negSucc 14526963935449,
    Int.ofNat 12823504206205, Int.negSucc 10691296424013, Int.ofNat 8091929263666, Int.negSucc 5009663910702, Int.ofNat 1619503899249, Int.ofNat 2094892115869, Int.negSucc 5701235793074, Int.ofNat 9184987650369,
    Int.negSucc 11914305314399, Int.ofNat 13862136199039, Int.negSucc 14416977627118, Int.ofNat 13638295801644, Int.negSucc 11285327358598, Int.ofNat 7643862867685, Int.negSucc 3117799324504, Int.negSucc 1743677251589,
    Int.ofNat 6023836344797, Int.negSucc 9135901021306, Int.ofNat 10332482401505, Int.negSucc 9436700736272, Int.ofNat 6668518831955, Int.negSucc 2556074896101, Int.negSucc 1716816288888, Int.ofNat 5212639775430,
    Int.negSucc 6985947385933, Int.ofNat 6510948711673, Int.negSucc 4313485847272, Int.ofNat 888520169642, Int.ofNat 2353758127459, Int.negSucc 4262378555826, Int.ofNat 4618189733456, Int.negSucc 2878166436456,
    Int.ofNat 442118376959, Int.ofNat 1763927810460, Int.negSucc 3101174980680, Int.ofNat 2426699860943, Int.negSucc 926077676620, Int.negSucc 641447011658, Int.ofNat 1814860390556, Int.negSucc 1400327908180,
    Int.ofNat 462569902295, Int.ofNat 289786298673, Int.negSucc 660239407471, Int.ofNat 626262959463, Int.negSucc 568420964350, Int.ofNat 24564526411, Int.ofNat 944201319183, Int.negSucc 341468928195,
    Int.negSucc 478033236301, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2936868701621, Int.ofNat 5782580860238, Int.negSucc 5284767255219, Int.ofNat 4600280772806, Int.negSucc 3502705352396, Int.ofNat 2215641166605, Int.negSucc 527281702510, Int.negSucc 1321949749198,
    Int.ofNat 3496068652419, Int.negSucc 5727336872172, Int.ofNat 8087015681639, Int.negSucc 10286214188042, Int.ofNat 12265043353396, Int.negSucc 13755807256699, Int.ofNat 14570376780055, Int.negSucc 14554825127149,
    Int.ofNat 13475820637718, Int.negSucc 11418134392877, Int.ofNat 8273025708433, Int.negSucc 4441809408993, Int.ofNat 123066715834, Int.ofNat 4065417339321, Int.negSucc 7585384532490, Int.ofNat 9957838413176,
    Int.negSucc 10575453526404, Int.ofNat 9553058151646, Int.negSucc 6724018909563, Int.ofNat 2910309702514, Int.ofNat 1272757419605, Int.negSucc 4898607135179, Int.ofNat 6908359991241, Int.negSucc 7243261859952,
    Int.ofNat 5406532550324, Int.negSucc 2408264425177, Int.negSucc 952348532865, Int.ofNat 3795443956214, Int.negSucc 4719667120449, Int.ofNat 4226477022032, Int.negSucc 2083786576642, Int.negSucc 539692476067,
    Int.ofNat 2265876948200, Int.negSucc 3082555051144, Int.ofNat 2187976201538, Int.negSucc 519246555501, Int.negSucc 789310579737, Int.ofNat 1643379035931, Int.negSucc 1361032977206, Int.ofNat 571215145256,
    Int.ofNat 201604530365, Int.negSucc 592521113817, Int.ofNat 757886766182, Int.negSucc 858924780191, Int.ofNat 5915085103, Int.ofNat 1196215452111, Int.negSucc 365183317528, Int.negSucc 557705442351,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5077256779818, Int.ofNat 10195045928284, Int.negSucc 10539047802479, Int.ofNat 10938125343644, Int.negSucc 11601225729350, Int.ofNat 12237412094641, Int.negSucc 13047975428916, Int.ofNat 13686489098320,
    Int.negSucc 14346671653270, Int.ofNat 14631305007206, Int.negSucc 14724896112506, Int.ofNat 14221331625786, Int.negSucc 13297544285498, Int.ofNat 11634460952446, Int.negSucc 9406968965350, Int.ofNat 6527258585588,
    Int.negSucc 3165809180750, Int.negSucc 396892965302, Int.ofNat 4031203282205, Int.negSucc 7073972824821, Int.ofNat 9527251594849, Int.negSucc 10579348781992, Int.ofNat 10475848946799, Int.negSucc 8741463185487,
    Int.ofNat 5875538770427, Int.negSucc 2207971851142, Int.negSucc 1741187769550, Int.ofNat 4871298418799, Int.negSucc 7065692639357, Int.ofNat 7270066141062, Int.negSucc 5991002491716, Int.ofNat 3309971306603,
    Int.ofNat 57757559090, Int.negSucc 2761240547498, Int.ofNat 4679706503516, Int.negSucc 4622120770738, Int.ofNat 3250244830304, Int.negSucc 1052231796669, Int.negSucc 1379562134636, Int.ofNat 2607522675522,
    Int.negSucc 2817487624769, Int.ofNat 1872579169130, Int.negSucc 268002509946, Int.negSucc 916418051501, Int.ofNat 1529562572846, Int.negSucc 1374031214728, Int.ofNat 781392752638, Int.ofNat 182017523244,
    Int.negSucc 741052705472, Int.ofNat 895658330895, Int.negSucc 985936317962, Int.negSucc 50354572494, Int.ofNat 1385529136714, Int.negSucc 374851999845, Int.negSucc 625995904680, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7014243728387, Int.negSucc 14027880416615, Int.ofNat 13896887161388, Int.negSucc 13733558579708, Int.ofNat 13410876472068, Int.negSucc 12966188795780, Int.ofNat 12315129804649, Int.negSucc 11408644269455,
    Int.ofNat 10257123193207, Int.negSucc 8708159416547, Int.ofNat 6930365696390, Int.negSucc 4668094140737, Int.ofNat 2309518901824, Int.ofNat 479650507273, Int.negSucc 3068188511335, Int.ofNat 5820267549792,
    Int.negSucc 7933336361586, Int.ofNat 9741687654117, Int.negSucc 10490014845834, Int.ofNat 10433639864846, Int.negSucc 9210876732442, Int.ofNat 6973048276134, Int.negSucc 4062288396215, Int.ofNat 514792577383,
    Int.ofNat 2646952610388, Int.negSucc 5518238695739, Int.ofNat 6972376577212, Int.negSucc 7238596288113, Int.ofNat 5989438377565, Int.negSucc 3506881932059, Int.ofNat 698937415852, Int.ofNat 2285182267817,
    Int.negSucc 4060670135014, Int.ofNat 4757655263465, Int.negSucc 3978684680078, Int.ofNat 2056546681228, Int.ofNat 15899644394, Int.negSucc 1945774848185, Int.ofNat 2805316401268, Int.negSucc 2552313659950,
    Int.ofNat 1536994889187, Int.negSucc 111096531371, Int.negSucc 1102340327801, Int.ofNat 1632384234180, Int.negSucc 1416138168654, Int.ofNat 918200218797, Int.ofNat 278839419064, Int.negSucc 1067260456383,
    Int.ofNat 999734237191, Int.negSucc 908342470892, Int.negSucc 137097004503, Int.ofNat 1481420153663, Int.negSucc 369239586044, Int.negSucc 676075577055, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2136777497775, Int.ofNat 4320113945755, Int.negSucc 3862888783203, Int.ofNat 3498873275721, Int.negSucc 2622737663028, Int.ofNat 1845329660113, Int.negSucc 557538844557, Int.negSucc 605739065467,
    Int.ofNat 2232422791770, Int.negSucc 3668360041421, Int.ofNat 5431223738000, Int.negSucc 6882587857338, Int.ofNat 8401818391317, Int.negSucc 9447350257455, Int.ofNat 10192965628540, Int.negSucc 10325891342526,
    Int.ofNat 9782749033002, Int.negSucc 8632813276774, Int.ofNat 6616721716557, Int.negSucc 4274603718874, Int.ofNat 1275485817407, Int.ofNat 1475299506402, Int.negSucc 4218742739761, Int.ofNat 6069640637311,
    Int.negSucc 7079223650512, Int.ofNat 6931422828880, Int.negSucc 5536596778491, Int.ofNat 3464147927864, Int.negSucc 654203422114, Int.negSucc 1792218812907, Int.ofNat 3789843133842, Int.negSucc 4641387342309,
    Int.ofNat 4246185710763, Int.negSucc 2935077147249, Int.ofNat 893078614992, Int.ofNat 1050341158110, Int.negSucc 2407437484544, Int.ofNat 2908915480989, Int.negSucc 2379508509239, Int.ofNat 1122424176211,
    Int.ofNat 184670906067, Int.negSucc 1399383269107, Int.ofNat 1927079162196, Int.negSucc 1399137182288, Int.ofNat 802739848171, Int.ofNat 495114566208, Int.negSucc 1445383272954, Int.ofNat 1030848509888,
    Int.negSucc 638512936871, Int.negSucc 239837078970, Int.ofNat 1467307936939, Int.negSucc 348927093819, Int.negSucc 702588344782, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3465478193860, Int.ofNat 7032346050874, Int.negSucc 7184103691127, Int.ofNat 7514851789315, Int.negSucc 7884942201954, Int.ofNat 8359534440351, Int.negSucc 8846876136309, Int.ofNat 9307531916222,
    Int.negSucc 9733804886856, Int.ofNat 9946902888670, Int.negSucc 10060835199421, Int.ofNat 9744841423982, Int.negSucc 9268608342132, Int.ofNat 8180341172161, Int.negSucc 6920396346849, Int.ofNat 5006826006174,
    Int.negSucc 3019135656521, Int.ofNat 587409613589, Int.ofNat 1679062114543, Int.negSucc 3898813292961, Int.ofNat 5626653620205, Int.negSucc 6689442713145, Int.ofNat 7022634881283, Int.negSucc 6302547677570,
    Int.ofNat 4936002218702, Int.negSucc 2736416473431, Int.ofNat 391499071825, Int.ofNat 1932255606734, Int.negSucc 3707826534612, Int.ofNat 4555727828119, Int.negSucc 4461998945190, Int.ofNat 3339953143617,
    Int.negSucc 1559782970417, Int.negSucc 329580964938, Int.ofNat 2048288534099, Int.negSucc 2907290591957, Int.ofNat 2851036477072, Int.negSucc 2097433651931, Int.ofNat 515500151094, Int.ofNat 791385695958,
    Int.negSucc 1755037095971, Int.ofNat 2194545826998, Int.negSucc 1221539121870, Int.ofNat 364408581573, Int.ofNat 780824144683, Int.negSucc 1715426585111, Int.ofNat 964764689350, Int.negSucc 239307002203,
    Int.negSucc 340314634222, Int.ofNat 1344845678304, Int.negSucc 316214050589, Int.negSucc 702588344782, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4694570717034, Int.negSucc 9466090076108, Int.ofNat 9304119921328, Int.negSucc 9282061245203, Int.ofNat 8993615700976, Int.negSucc 8804252118642, Int.ofNat 8302360211804, Int.negSucc 7837073690703,
    Int.ofNat 7014896214146, Int.negSucc 6159065526727, Int.ofNat 4938730863322, Int.negSucc 3633652729983, Int.ofNat 2039454301580, Int.negSucc 367121165142, Int.negSucc 1395927557506, Int.ofNat 3137352261445,
    Int.negSucc 4650295662454, Int.ofNat 5947069851919, Int.negSucc 6662763549424, Int.ofNat 6940318409939, Int.negSucc 6434490745279, Int.ofNat 5384330099616, Int.negSucc 3703496490104, Int.ofNat 1645124795409,
    Int.ofNat 486809107569, Int.negSucc 2519567371760, Int.ofNat 3939560433709, Int.negSucc 4683056617812, Int.ofNat 4528518496330, Int.negSucc 3443757394375, Int.ofNat 1918798562796, Int.ofNat 110071912879,
    Int.negSucc 1727608388643, Int.ofNat 2874201485990, Int.negSucc 3249776548764, Int.ofNat 2443380369700, Int.negSucc 1394808616437, Int.negSucc 309549603434, Int.ofNat 1617812694677, Int.negSucc 2011938286387,
    Int.ofNat 2155664575349, Int.negSucc 834983879576, Int.negSucc 306456825285, Int.ofNat 1049915479126, Int.negSucc 1751137461249, Int.ofNat 801597153109, Int.ofNat 195493382947, Int.negSucc 421017632221,
    Int.ofNat 1133604261950, Int.negSucc 274692655096, Int.negSucc 676075577055, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10728360243, Int.negSucc 93070456943, Int.ofNat 432058142707, Int.negSucc 986625261046, Int.ofNat 1772163310552, Int.negSucc 2726390764524, Int.ofNat 3911305290724, Int.negSucc 5167549379612,
    Int.ofNat 6622909165528, Int.negSucc 7982473160226, Int.ofNat 9449579785869, Int.negSucc 10579489060968, Int.ofNat 11647952813220, Int.negSucc 12099255201014, Int.ofNat 12261037837538, Int.negSucc 11586628719052,
    Int.ofNat 10413410942625, Int.negSucc 8404732621259, Int.ofNat 5843342973780, Int.negSucc 2817536552281, Int.negSucc 520178870923, Int.ofNat 3579938330035, Int.negSucc 6392688952153, Int.ofNat 8106746776238,
    Int.negSucc 8912175327674, Int.ofNat 8280068367909, Int.negSucc 6422980366695, Int.ofNat 3736547855235, Int.negSucc 276209740914, Int.negSucc 2663230351171, Int.ofNat 5209257274311, Int.negSucc 6211362176579,
    Int.ofNat 5732920203458, Int.negSucc 4126446818539, Int.ofNat 1168917884725, Int.ofNat 1333662216630, Int.negSucc 3550905946339, Int.ofNat 4401224083965, Int.negSucc 3378012026210, Int.ofNat 1938361357591,
    Int.ofNat 636247601860, Int.negSucc 2312587772967, Int.ofNat 2583970868885, Int.negSucc 2331300671149, Int.ofNat 470364791677, Int.ofNat 989463191815, Int.negSucc 1118835500464, Int.ofNat 1344464153215,
    Int.negSucc 228602392871, Int.negSucc 625995904680, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r1_e0_M : List (List Int) := c2_LHA_4_r1_e0_p0 ++ c2_LHA_4_r1_e0_p1 ++ c2_LHA_4_r1_e0_p2 ++ c2_LHA_4_r1_e0_p3 ++ c2_LHA_4_r1_e0_p4 ++ c2_LHA_4_r1_e0_p5 ++ c2_LHA_4_r1_e0_p6
private def c2_LHA_4_r1_e0 : List (List Int) × Nat := (c2_LHA_4_r1_e0_M, 115752914698816427)
private def c2_LHA_4_r1 : List (List (List Int) × Nat) := [c2_LHA_4_r1_e0]

private def c2_LHA_4_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 72666519720712205, Int.ofNat 132232805036282070, Int.negSucc 97580779399525343, Int.ofNat 53204485418429853, Int.negSucc 12877753237486233, Int.negSucc 13319365012524222, Int.ofNat 22324990460894315, Int.negSucc 17841239793004345,
    Int.ofNat 7213672406017183, Int.ofNat 2529824682191590, Int.negSucc 7437687264351623, Int.ofNat 7211851809162631, Int.negSucc 3962279884198977, Int.ofNat 308374076417819, Int.ofNat 2035295041099050, Int.negSucc 2677264692499290,
    Int.ofNat 2152908769748169, Int.negSucc 1248870204803530, Int.ofNat 513258650500107, Int.negSucc 120848265617165, Int.negSucc 6087697093342, Int.ofNat 13037495363751, Int.ofNat 1070436122829, Int.negSucc 4182469759676,
    Int.ofNat 313613493805, Int.ofNat 1868540745637, Int.negSucc 873601007770, Int.negSucc 558886784617, Int.ofNat 749458567188, Int.negSucc 109245672398, Int.negSucc 214721812265, Int.ofNat 74751509675,
    Int.ofNat 175235488372, Int.negSucc 108980293286, Int.negSucc 140337550369, Int.ofNat 260446188489, Int.negSucc 169687793136, Int.negSucc 88362929090, Int.ofNat 193528044995, Int.negSucc 172054099824,
    Int.ofNat 17245462635, Int.ofNat 102558772628, Int.negSucc 95353461291, Int.ofNat 73886567109, Int.ofNat 41077910231, Int.negSucc 47871464482, Int.ofNat 46155906121, Int.negSucc 18861804054,
    Int.negSucc 71728981786, Int.ofNat 10432033360, Int.ofNat 7862298741, Int.negSucc 45662734048, Int.ofNat 46334153696, Int.ofNat 106131859397, Int.negSucc 44554560478, Int.negSucc 53516400455,
    Int.ofNat 77693684040, Int.negSucc 59969676302, Int.negSucc 156519525697, Int.ofNat 94900695210, Int.ofNat 192370494448, Int.negSucc 30353718373, Int.negSucc 135705447865, Int.negSucc 35004408934,
    Int.ofNat 56299547234, Int.ofNat 58466376411, Int.negSucc 7594705366, Int.negSucc 47456005968, Int.negSucc 3220854773, Int.ofNat 39291161790, Int.ofNat 34843935232, Int.ofNat 13126067414,
    Int.negSucc 14291231272, Int.negSucc 25656789425, Int.negSucc 22187559700, Int.negSucc 15669301057, Int.negSucc 8049329026, Int.negSucc 3891255781, Int.negSucc 1463685761, Int.negSucc 536404104
],
  [
    Int.ofNat 105966943629855784, Int.negSucc 190382096028097183, Int.ofNat 133754009132850241, Int.negSucc 62374897536117372, Int.negSucc 375044318294054, Int.ofNat 37925823726508534, Int.negSucc 46148082286135960, Int.ofNat 32575121892132962,
    Int.negSucc 10613223765865121, Int.negSucc 7540289822455987, Int.ofNat 15615176439255937, Int.negSucc 13969856964461284, Int.ofNat 7065587065427748, Int.ofNat 79643346830162, Int.negSucc 4396258933130012, Int.ofNat 5369869607556395,
    Int.negSucc 4172902896836159, Int.ofNat 2352377099467953, Int.negSucc 931435017238172, Int.ofNat 199778730306104, Int.ofNat 22622426610810, Int.negSucc 25651781737465, Int.negSucc 3548237193145, Int.ofNat 8669747571146,
    Int.negSucc 704728903926, Int.negSucc 3370761938434, Int.ofNat 1315470294007, Int.ofNat 1339414034581, Int.negSucc 1285342367225, Int.negSucc 140113311379, Int.ofNat 937244164874, Int.negSucc 466118520300,
    Int.negSucc 172372246757, Int.ofNat 352505255419, Int.negSucc 91489336499, Int.negSucc 119216003033, Int.negSucc 4289869003, Int.ofNat 85081042872, Int.negSucc 106619232334, Int.negSucc 135851230190,
    Int.ofNat 210140437850, Int.negSucc 51391060804, Int.negSucc 146628946213, Int.ofNat 313217388405, Int.negSucc 33383642185, Int.negSucc 203474646608, Int.ofNat 298135993562, Int.negSucc 102496110672,
    Int.negSucc 307582839338, Int.ofNat 259445361471, Int.negSucc 47975516844, Int.negSucc 266987786515, Int.ofNat 315353222108, Int.ofNat 161704072092, Int.negSucc 232222652552, Int.ofNat 71625198420,
    Int.ofNat 109273735213, Int.negSucc 235483109862, Int.negSucc 171688849335, Int.ofNat 171505666999, Int.ofNat 288371429149, Int.ofNat 25252346563, Int.negSucc 268356868121, Int.negSucc 132026532163,
    Int.ofNat 158566844785, Int.ofNat 122713682554, Int.negSucc 49023937952, Int.negSucc 71416713179, Int.negSucc 6920122755, Int.ofNat 66793814272, Int.ofNat 81524366329, Int.ofNat 20131347604,
    Int.negSucc 28640948057, Int.negSucc 49098305335, Int.negSucc 46718216563, Int.negSucc 29592882654, Int.negSucc 16909024936, Int.negSucc 7340239153, Int.negSucc 3061263159, Int.negSucc 1011484139
],
  [
    Int.negSucc 11162801039691057, Int.ofNat 12601333735043351, Int.ofNat 11873959310781338, Int.negSucc 39479082238595896, Int.ofNat 57656779371817524, Int.negSucc 59029042691537425, Int.ofNat 44373705237156815, Int.negSucc 21212143421680698,
    Int.negSucc 694274235411853, Int.ofNat 14144040447825374, Int.negSucc 17097693382498513, Int.ofNat 12237340572146929, Int.negSucc 4432396761058578, Int.negSucc 2069316604680637, Int.ofNat 5252856515004292, Int.negSucc 5340430410645948,
    Int.ofNat 3750081665023314, Int.negSucc 1923491233272231, Int.ofNat 662003933405967, Int.negSucc 86601395293020, Int.negSucc 48107021489133, Int.ofNat 22900819582728, Int.ofNat 6826462648571, Int.negSucc 8051867265593,
    Int.negSucc 880399680296, Int.ofNat 3993674587236, Int.negSucc 1198155592213, Int.negSucc 1430652994138, Int.ofNat 1361119387365, Int.ofNat 1285683585, Int.negSucc 463443783930, Int.ofNat 52756328237,
    Int.ofNat 413118200413, Int.negSucc 193932953301, Int.negSucc 330154379576, Int.ofNat 527552360422, Int.negSucc 308647466077, Int.negSucc 201890463665, Int.ofNat 379832874078, Int.negSucc 318823981570,
    Int.ofNat 24983290117, Int.ofNat 193206791104, Int.negSucc 171979272357, Int.ofNat 146694712475, Int.ofNat 64204274853, Int.negSucc 81234411637, Int.ofNat 95440893786, Int.negSucc 58482499384,
    Int.negSucc 129597645459, Int.ofNat 28211660270, Int.negSucc 3088937739, Int.negSucc 78585982449, Int.ofNat 103318202207, Int.ofNat 195030241041, Int.negSucc 86532477023, Int.negSucc 99060141156,
    Int.ofNat 144649688350, Int.negSucc 121579681544, Int.negSucc 304345313278, Int.ofNat 193569873755, Int.ofNat 384041025336, Int.negSucc 68204235269, Int.negSucc 276334385671, Int.negSucc 62551080796,
    Int.ofNat 117638764135, Int.ofNat 112511321127, Int.negSucc 17862380833, Int.negSucc 93785744335, Int.negSucc 4928081321, Int.ofNat 80042604714, Int.ofNat 69102231256, Int.ofNat 24532975734,
    Int.negSucc 29428206881, Int.negSucc 51592508715, Int.negSucc 44117877932, Int.negSucc 30920709823, Int.negSucc 15823010730, Int.negSucc 7593885107, Int.negSucc 2851117590, Int.negSucc 1036676540
],
  [
    Int.negSucc 84065213140032918, Int.ofNat 164080864479913967, Int.negSucc 151402132937440656, Int.ofNat 129295975600374416, Int.negSucc 98449800504790194, Int.ofNat 62346291912201092, Int.negSucc 26963356966575780, Int.negSucc 1210062617581601,
    Int.ofNat 17766964232645877, Int.negSucc 22092487288260399, Int.ofNat 17265485330347671, Int.negSucc 8329322112435695, Int.negSucc 3240236118519, Int.ofNat 5000766552668638, Int.negSucc 6279478324357342, Int.ofNat 5055215663207569,
    Int.negSucc 2976490926605561, Int.ofNat 1233173029318298, Int.negSucc 260773343314057, Int.negSucc 67439187987062, Int.ofNat 74979386144621, Int.negSucc 14629970001591, Int.negSucc 12454648529920, Int.ofNat 7351432404925,
    Int.ofNat 2308590495584, Int.negSucc 3665485743825, Int.ofNat 140539918982, Int.ofNat 1936657346104, Int.negSucc 994122619027, Int.negSucc 548638254034, Int.ofNat 976391388739, Int.negSucc 284543250055,
    Int.negSucc 258146590569, Int.ofNat 260907387602, Int.ofNat 21650411194, Int.negSucc 124032536748, Int.negSucc 95804891203, Int.ofNat 166068378640, Int.negSucc 108627609941, Int.negSucc 188431570112,
    Int.ofNat 258050380954, Int.negSucc 53892201466, Int.negSucc 168678887768, Int.ofNat 330773732047, Int.negSucc 30972718673, Int.negSucc 215900722673, Int.ofNat 296490732383, Int.negSucc 96101381474,
    Int.negSucc 316024772473, Int.ofNat 259843199006, Int.negSucc 35569840184, Int.negSucc 273468028635, Int.ofNat 320488878649, Int.ofNat 168191284984, Int.negSucc 251137651051, Int.ofNat 76262474959,
    Int.ofNat 118805010994, Int.negSucc 257474096797, Int.negSucc 164081748383, Int.ofNat 202739878850, Int.ofNat 275982687260, Int.ofNat 271665856, Int.negSucc 263159838448, Int.negSucc 120723643055,
    Int.ofNat 161733225208, Int.ofNat 120881215252, Int.negSucc 55728107189, Int.negSucc 71963833039, Int.negSucc 764853230, Int.ofNat 68552242382, Int.ofNat 79731021439, Int.ofNat 17687248750,
    Int.negSucc 30967098906, Int.negSucc 49423060581, Int.negSucc 46137412130, Int.negSucc 28878980258, Int.negSucc 16263876545, Int.negSucc 7023467174, Int.negSucc 2885316761, Int.negSucc 950880041
],
  [
    Int.ofNat 127439252971618393, Int.negSucc 240748892012303623, Int.ofNat 201420115635173512, Int.negSucc 145285905444541674, Int.ofNat 83894361756904956, Int.negSucc 28916970873590593, Int.negSucc 10879106557282372, Int.ofNat 31694941848650716,
    Int.negSucc 35096151585573992, Int.ofNat 26650756274043177, Int.negSucc 13433406190828210, Int.ofNat 1468659752446356, Int.ofNat 5887571997453503, Int.negSucc 8176570508741607, Int.ofNat 6917981808816651, Int.negSucc 4245164816895378,
    Int.ofNat 1811717734906257, Int.negSucc 346946421855007, Int.negSucc 195633242253826, Int.ofNat 213927047365388, Int.negSucc 84427026682061, Int.negSucc 2159213798883, Int.ofNat 18322552293425, Int.negSucc 4501113239670,
    Int.negSucc 5227974527398, Int.ofNat 3928800063893, Int.ofNat 630014966594, Int.negSucc 2101206497234, Int.ofNat 765998077637, Int.ofNat 618689690370, Int.negSucc 465662652442, Int.negSucc 259837972099,
    Int.ofNat 559364833884, Int.negSucc 90943708905, Int.negSucc 467361020908, Int.ofNat 519559914249, Int.negSucc 205161309502, Int.negSucc 265656462535, Int.ofNat 341448269766, Int.negSucc 237734349862,
    Int.ofNat 3328053195, Int.ofNat 149271843049, Int.negSucc 114401910433, Int.ofNat 147440885660, Int.ofNat 6915466273, Int.negSucc 39006326168, Int.ofNat 107998095771, Int.negSucc 121794261744,
    Int.negSucc 89687535624, Int.ofNat 53289913283, Int.negSucc 60295465464, Int.negSucc 42093151793, Int.ofNat 137418189472, Int.ofNat 141819314979, Int.negSucc 79873138196, Int.negSucc 72589184721,
    Int.ofNat 110877951366, Int.negSucc 127317502314, Int.negSucc 274779906335, Int.ofNat 203838103959, Int.ofNat 378568984542, Int.negSucc 89402989215, Int.negSucc 289246384396, Int.negSucc 40623090469,
    Int.ofNat 132308037387, Int.ofNat 98876919590, Int.negSucc 25971503393, Int.negSucc 89764186932, Int.negSucc 261400101, Int.ofNat 84023507201, Int.ofNat 67196010382, Int.ofNat 19352808116,
    Int.negSucc 31887704945, Int.negSucc 52300231879, Int.negSucc 43308842903, Int.negSucc 29664092092, Int.negSucc 15010937054, Int.negSucc 7047200824, Int.negSucc 2631582486, Int.negSucc 934282497
],
  [
    Int.negSucc 100393609086917642, Int.ofNat 183595725372194921, Int.negSucc 137075711721967505, Int.ofNat 74528097297639576, Int.negSucc 12701056520275438, Int.negSucc 33944670804647303, Int.ofNat 57613930586470267, Int.negSucc 58634945422629414,
    Int.ofNat 43795619431008603, Int.negSucc 22675784317907925, Int.ofNat 3762782913043899, Int.ofNat 8081853235308167, Int.negSucc 12120373492608198, Int.ofNat 10538756832140231, Int.negSucc 6532751712433344, Int.ofNat 2698260364520438,
    Int.negSucc 297689077274546, Int.negSucc 614272942052890, Int.ofNat 608149549650806, Int.negSucc 303360444499357, Int.ofNat 62558747845030, Int.ofNat 26567197928989, Int.negSucc 22484678737997, Int.negSucc 35241449394,
    Int.ofNat 7494320768533, Int.negSucc 2602457367813, Int.negSucc 2416313202356, Int.ofNat 2548343829910, Int.negSucc 90826675809, Int.negSucc 1242500041332, Int.ofNat 849795313772, Int.ofNat 113730452637,
    Int.negSucc 343912830562, Int.ofNat 19311013800, Int.ofNat 225993472147, Int.negSucc 85294720511, Int.negSucc 292232160366, Int.ofNat 303007416939, Int.negSucc 85226935475, Int.negSucc 294065948001,
    Int.ofNat 334808360423, Int.negSucc 45130627939, Int.negSucc 208156795404, Int.ofNat 350539168669, Int.negSucc 19719932107, Int.negSucc 232343473706, Int.ofNat 280143508757, Int.negSucc 79884495002,
    Int.negSucc 322865923222, Int.ofNat 249211276919, Int.negSucc 9234068071, Int.negSucc 276614080617, Int.ofNat 321059679097, Int.ofNat 179332216750, Int.negSucc 281054399481, Int.ofNat 80584987104,
    Int.ofNat 135771127773, Int.negSucc 295491763874, Int.negSucc 149229810797, Int.ofNat 262757637217, Int.ofNat 250269029856, Int.negSucc 50945348985, Int.negSucc 250217051402, Int.negSucc 95706264553,
    Int.ofNat 165512542063, Int.ofNat 115649149579, Int.negSucc 67753766890, Int.negSucc 72426031870, Int.ofNat 11479798219, Int.ofNat 71792771804, Int.ofNat 75564621131, Int.ofNat 12771433025,
    Int.negSucc 35347681656, Int.negSucc 49913232161, Int.negSucc 44861732841, Int.negSucc 27452443317, Int.negSucc 15012851766, Int.negSucc 6418802207, Int.negSucc 2557290763, Int.negSucc 838622031
],
  [
    Int.ofNat 25929630616913900, Int.negSucc 38369885117567737, Int.ofNat 3085290047677249, Int.ofNat 40705529383308744, Int.negSucc 77286833452826809, Int.ofNat 94887895382840251, Int.negSucc 89840712367189877, Int.ofNat 66896824365463553,
    Int.negSucc 36047005545873430, Int.ofNat 7766410756629494, Int.ofNat 10969249801926171, Int.negSucc 18336697765212728, Int.ofNat 16821849487062223, Int.negSucc 10897871548587157, Int.ofNat 4653486501879791, Int.negSucc 415437278926807,
    Int.negSucc 1378368155319685, Int.ofNat 1465968892461585, Int.negSucc 867439724497446, Int.ofNat 295115347871401, Int.negSucc 5441034828606, Int.negSucc 52975992328115, Int.ofNat 20778021838199, Int.ofNat 7634361335376,
    Int.negSucc 10001769617006, Int.ofNat 1190178274146, Int.ofNat 3679744530354, Int.negSucc 2181008962803, Int.negSucc 658204103603, Int.ofNat 1379749744815, Int.negSucc 155673244928, Int.negSucc 789955752439,
    Int.ofNat 643261266271, Int.ofNat 160933278589, Int.negSucc 636295950578, Int.ofNat 414457679129, Int.negSucc 9451715497, Int.negSucc 324707390371, Int.ofNat 225977230783, Int.negSucc 93488404648,
    Int.negSucc 7064163795, Int.ofNat 52437566452, Int.negSucc 18530528810, Int.ofNat 162432967873, Int.negSucc 96533626877, Int.ofNat 24157058946, Int.ofNat 138832059951, Int.negSucc 227609307495,
    Int.negSucc 30766652445, Int.ofNat 104125250501, Int.negSucc 155453264386, Int.ofNat 11541203086, Int.ofNat 200066911804, Int.ofNat 50215016147, Int.negSucc 72839887488, Int.negSucc 21035216280,
    Int.ofNat 50686022825, Int.negSucc 139597716019, Int.negSucc 214753167622, Int.ofNat 217668476381, Int.ofNat 358250288668, Int.negSucc 120257492314, Int.negSucc 304160555267, Int.negSucc 5973154270,
    Int.ofNat 154882353577, Int.ofNat 75271501016, Int.negSucc 39618183211, Int.negSucc 81055246302, Int.ofNat 7886241161, Int.ofNat 89288501968, Int.ofNat 63531837405, Int.ofNat 10709117324,
    Int.negSucc 35716387627, Int.negSucc 53061398944, Int.negSucc 41845695809, Int.negSucc 27570802313, Int.negSucc 13708639195, Int.negSucc 6198990081, Int.negSucc 2295251612, Int.negSucc 782364191
],
  [
    Int.ofNat 49605618649513264, Int.negSucc 105355054018123719, Int.ofNat 119887808469485752, Int.negSucc 133165418762464221, Int.ofNat 134826511086349585, Int.negSucc 119072977855789879, Int.ofNat 87459103797450216, Int.negSucc 47939298921246754,
    Int.ofNat 10986942035938984, Int.ofNat 14984388017587801, Int.negSucc 26608994023713601, Int.ofNat 25835899132362158, Int.negSucc 17896367823574646, Int.ofNat 8427130658479811, Int.negSucc 1267181118557678, Int.negSucc 2283649310765543,
    Int.ofNat 2887378686290487, Int.negSucc 2003667460872007, Int.ofNat 893715764010140, Int.negSucc 181831501823328, Int.negSucc 72273684592586, Int.ofNat 69924914093248, Int.negSucc 10491842913184, Int.negSucc 16324739596628,
    Int.ofNat 9960693145546, Int.ofNat 2381286947852, Int.negSucc 5581239145644, Int.ofNat 1848009468386, Int.ofNat 1682016057872, Int.negSucc 1752518579602, Int.ofNat 214372022761, Int.ofNat 670225942687,
    Int.negSucc 231604717265, Int.negSucc 434907649668, Int.ofNat 434818044950, Int.ofNat 85950575050, Int.negSucc 588523613724, Int.ofNat 428977899464, Int.ofNat 9987246673, Int.negSucc 437059292662,
    Int.ofNat 395631154363, Int.negSucc 3226233742, Int.negSucc 248012772351, Int.ofNat 340377918241, Int.ofNat 8741389862, Int.negSucc 232239890570, Int.ofNat 224254573918, Int.negSucc 50648783606,
    Int.negSucc 305984202367, Int.ofNat 206166166988, Int.ofNat 30895935608, Int.negSucc 255546156635, Int.ofNat 298689839090, Int.ofNat 189449649366, Int.negSucc 304638401033, Int.ofNat 75067081958,
    Int.ofNat 154280118777, Int.negSucc 335809411353, Int.negSucc 127638257249, Int.ofNat 343995392873, Int.ofNat 210249496970, Int.negSucc 128923964454, Int.negSucc 225287611111, Int.negSucc 52955903359,
    Int.ofNat 165034073428, Int.ofNat 103953506717, Int.negSucc 82085692481, Int.negSucc 71441461588, Int.ofNat 29351001846, Int.ofNat 75888044652, Int.ofNat 67998207713, Int.ofNat 5381507108,
    Int.negSucc 41201391678, Int.negSucc 50261124850, Int.negSucc 42699510586, Int.negSucc 25327667488, Int.negSucc 13239659493, Int.negSucc 5582390130, Int.negSucc 2121351100, Int.negSucc 690933432
]
]

private def c2_LHA_4_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 86503839002225160, Int.ofNat 172123607705671934, Int.negSucc 167431152868946816, Int.ofNat 154282046587542666, Int.negSucc 128901561746688763, Int.ofNat 91674471857380769, Int.negSucc 48166872846592908, Int.ofNat 7228497866151233,
    Int.ofNat 22728850282509457, Int.negSucc 37192229549779863, Int.ofNat 36970681369582046, Int.negSucc 27094015659831093, Int.ofNat 14091509092367761, Int.negSucc 3233039319986461, Int.negSucc 2988803263828808, Int.ofNat 4771619406545035,
    Int.negSucc 3835505565379079, Int.ofNat 2067442162802374, Int.negSucc 668538163887973, Int.negSucc 6304233777132, Int.ofNat 143071128925760, Int.negSucc 66555136265266, Int.negSucc 8803244041229, Int.ofNat 24346526056255,
    Int.negSucc 7575337950282, Int.negSucc 6030681545228, Int.ofNat 6032279857471, Int.negSucc 131922806525, Int.negSucc 2823919367493, Int.ofNat 1571544214550, Int.ofNat 764197669150, Int.negSucc 1332681609077,
    Int.ofNat 403246165982, Int.ofNat 582836669739, Int.negSucc 685282646898, Int.ofNat 98854895167, Int.ofNat 260406216966, Int.negSucc 289455396825, Int.negSucc 21137020006, Int.ofNat 98734280747,
    Int.ofNat 37120400436, Int.negSucc 116454223812, Int.ofNat 99868548683, Int.ofNat 211292306845, Int.negSucc 244820449191, Int.ofNat 88518673735, Int.ofNat 198936147474, Int.negSucc 365140843833,
    Int.ofNat 29709801588, Int.ofNat 189448075618, Int.negSucc 278715644587, Int.ofNat 67335085159, Int.ofNat 294616280913, Int.negSucc 76716754533, Int.negSucc 72798695221, Int.ofNat 62464101775,
    Int.negSucc 37105547556, Int.negSucc 162131699425, Int.negSucc 111779731586, Int.ofNat 230805624372, Int.ofNat 307053409852, Int.negSucc 153694468391, Int.negSucc 310071186219, Int.ofNat 37273119782,
    Int.ofNat 181321737166, Int.ofNat 41590823706, Int.negSucc 58389189182, Int.negSucc 65188836338, Int.ofNat 19873196228, Int.ofNat 93706354165, Int.ofNat 57427547629, Int.negSucc 1194448593,
    Int.negSucc 40473700342, Int.negSucc 53297499298, Int.negSucc 39590071548, Int.negSucc 24677390251, Int.negSucc 11997340941, Int.negSucc 5139124169, Int.negSucc 1882283800, Int.negSucc 604817217
],
  [
    Int.ofNat 73218014052562621, Int.negSucc 141600393599076501, Int.ofNat 126686132121506600, Int.negSucc 101275757366196318, Int.ofNat 66712857597358785, Int.negSucc 27378003056837100, Int.negSucc 9750017775447931, Int.ofNat 37333104377044694,
    Int.negSucc 50569466931240471, Int.ofNat 49120902037968024, Int.negSucc 37011126421550968, Int.ofNat 20626235818426446, Int.negSucc 5974679410937884, Int.negSucc 3387523952864524, Int.ofNat 6930626413101732, Int.negSucc 6316903455228282,
    Int.ofNat 3928409590454708, Int.negSucc 1632156667698805, Int.ofNat 265219658127140, Int.ofNat 198985287388744, Int.negSucc 172371829691641, Int.ofNat 36066995810090, Int.ofNat 32753833818718, Int.negSucc 27220975136163,
    Int.ofNat 819315264386, Int.ofNat 10770825428132, Int.negSucc 6014960481548, Int.negSucc 1539086384319, Int.ofNat 3623732568254, Int.negSucc 1134409976264, Int.negSucc 1092217733947, Int.ofNat 1021841348723,
    Int.ofNat 339937350372, Int.negSucc 1032514760292, Int.ofNat 447608075893, Int.ofNat 469300496805, Int.negSucc 898287898451, Int.ofNat 422298231045, Int.ofNat 212298443395, Int.negSucc 556508126004,
    Int.ofNat 368104135444, Int.ofNat 85247746130, Int.negSucc 247094142993, Int.ofNat 255200532581, Int.ofNat 53831176928, Int.negSucc 179115094818, Int.ofNat 99076812127, Int.negSucc 13212348773,
    Int.negSucc 230373365180, Int.ofNat 105444399264, Int.ofNat 76772498692, Int.negSucc 178658651445, Int.ofNat 230554090727, Int.ofNat 185688887483, Int.negSucc 294191958072, Int.ofNat 47472299318,
    Int.ofNat 161953453969, Int.negSucc 354741707111, Int.negSucc 99314025362, Int.ofNat 429109512650, Int.ofNat 156479426139, Int.negSucc 229377873837, Int.negSucc 184304130801, Int.ofNat 11170305409,
    Int.ofNat 153912124148, Int.ofNat 81632385064, Int.negSucc 93820546363, Int.negSucc 66815608348, Int.ofNat 51393954896, Int.ofNat 79729212711, Int.ofNat 55857548203, Int.negSucc 4353079482,
    Int.negSucc 47593846297, Int.negSucc 50039217021, Int.negSucc 39452679095, Int.negSucc 22553163790, Int.negSucc 11078378025, Int.negSucc 4593614942, Int.negSucc 1634863748, Int.negSucc 528213946
],
  [
    Int.negSucc 27519680718155920, Int.ofNat 49905663398962816, Int.negSucc 35051759270019189, Int.ofNat 12383849396050838, Int.ofNat 14393221737916760, Int.negSucc 39917689227051246, Int.ofNat 58373791459673773, Int.negSucc 65461681097027191,
    Int.ofNat 60151869836903365, Int.negSucc 45186941047226403, Int.ofNat 25946897270841976, Int.negSucc 8228873785383486, Int.negSucc 3922742931435442, Int.ofNat 9311682348820965, Int.negSucc 9276695362482298, Int.ofNat 6408267928519633,
    Int.negSucc 3131647271474791, Int.ofNat 845159162991645, Int.ofNat 170802096151633, Int.negSucc 318418382383505, Int.ofNat 140622312364641, Int.ofNat 14356878414780, Int.negSucc 51892924100944, Int.ofNat 21731898860716,
    Int.ofNat 8535937948902, Int.negSucc 13343797337711, Int.ofNat 3319547079775, Int.ofNat 4529007710005, Int.negSucc 4195241834015, Int.ofNat 193343067573, Int.ofNat 2111885175343, Int.negSucc 1303816682177,
    Int.negSucc 391262562231, Int.ofNat 982171221727, Int.negSucc 356005614635, Int.negSucc 479898960769, Int.ofNat 481609537761, Int.negSucc 35882194362, Int.negSucc 409520212188, Int.ofNat 268589751615,
    Int.ofNat 187428399091, Int.negSucc 344263465799, Int.ofNat 194039290256, Int.ofNat 310340162601, Int.negSucc 408150502297, Int.ofNat 114477267508, Int.ofNat 291144579645, Int.negSucc 497876984928,
    Int.ofNat 59696670996, Int.ofNat 308791894678, Int.negSucc 398508636478, Int.ofNat 99293450534, Int.ofNat 413427269881, Int.negSucc 220491187385, Int.negSucc 90798839802, Int.ofNat 177537178126,
    Int.negSucc 144677287617, Int.negSucc 198206317377, Int.ofNat 42466268666, Int.ofNat 238738394512, Int.ofNat 206217238780, Int.negSucc 179924292482, Int.negSucc 290695716372, Int.ofNat 81431244557,
    Int.ofNat 203925635260, Int.negSucc 15796019, Int.negSucc 80471570973, Int.negSucc 39964216286, Int.ofNat 35737810005, Int.ofNat 94321945422, Int.ofNat 48066370837, Int.negSucc 15682716662,
    Int.negSucc 45492116977, Int.negSucc 52319447215, Int.negSucc 36415263909, Int.negSucc 21093332283, Int.negSucc 9995946738, Int.negSucc 3981918282, Int.negSucc 1440640914, Int.negSucc 427481165
],
  [
    Int.negSucc 19729135099063983, Int.ofNat 42482006667902629, Int.negSucc 50764693561916174, Int.ofNat 61991971456666486, Int.negSucc 72615648482059038, Int.ofNat 78630810818969595, Int.negSucc 76839857264828117, Int.ofNat 66166607469249576,
    Int.negSucc 48326921256234966, Int.ofNat 27361394185507978, Int.negSucc 8129201310416950, Int.negSucc 5536584796034516, Int.ofNat 12109242555025418, Int.negSucc 12520786402379527, Int.ofNat 9263333180167742, Int.negSucc 5048365682542453,
    Int.ofNat 1742287414014668, Int.ofNat 3151248892519, Int.negSucc 471354899602815, Int.ofNat 309377882089476, Int.negSucc 52063936322927, Int.negSucc 67543223300365, Int.ofNat 56517216484582, Int.negSucc 6813246457421,
    Int.negSucc 18704387870979, Int.ofNat 13601760999500, Int.ofNat 471678489427, Int.negSucc 6405688517638, Int.ofNat 3407380041835, Int.ofNat 1335197883999, Int.negSucc 2413863461718, Int.ofNat 474351117347,
    Int.ofNat 1406665393300, Int.negSucc 1393995002349, Int.negSucc 1323366684, Int.ofNat 1003671463646, Int.negSucc 994264377456, Int.ofNat 143921338994, Int.ofNat 482753755297, Int.negSucc 526033333783,
    Int.ofNat 177612676426, Int.ofNat 194791953368, Int.negSucc 137449117803, Int.ofNat 58090231274, Int.ofNat 89229028553, Int.negSucc 26091222303, Int.negSucc 110711507183, Int.ofNat 9278506925,
    Int.negSucc 55722491672, Int.negSucc 66615572270, Int.ofNat 105019344758, Int.negSucc 11370983365, Int.ofNat 100149818957, Int.ofNat 145605667562, Int.negSucc 215588492836, Int.negSucc 12028043025,
    Int.ofNat 138259292209, Int.negSucc 319220785923, Int.negSucc 62573791324, Int.ofNat 486390442226, Int.ofNat 92762453063, Int.negSucc 337448229455, Int.negSucc 126271595142, Int.ofNat 96322734722,
    Int.ofNat 126117275913, Int.ofNat 44620071979, Int.negSucc 96389930788, Int.negSucc 55622031372, Int.ofNat 74492669757, Int.ofNat 81596562261, Int.ofNat 38322873275, Int.negSucc 16016283553,
    Int.negSucc 53248945445, Int.negSucc 48757341413, Int.negSucc 35014301733, Int.negSucc 19235796458, Int.negSucc 8712641375, Int.negSucc 3547489942, Int.negSucc 1158275657, Int.negSucc 371067292
],
  [
    Int.ofNat 44780531927011720, Int.negSucc 89965397736840945, Int.ofNat 90610692132882825, Int.negSucc 89952756083575570, Int.ofNat 85959784002264218, Int.negSucc 76899578682341110, Int.ofNat 62219236444650005, Int.negSucc 43129764546634339,
    Int.ofNat 22510586792311350, Int.negSucc 4035445833070393, Int.negSucc 9150342082484411, Int.ofNat 15573452698605810, Int.negSucc 15835449403090416, Int.ofNat 12111369076973366, Int.negSucc 7070950782738816, Int.ofNat 2809922397515849,
    Int.negSucc 286136077068013, Int.negSucc 604364250939207, Int.ofNat 529738969991984, Int.negSucc 178291318911830, Int.negSucc 56089376878749, Int.ofNat 97506940644275, Int.negSucc 39513811033683, Int.negSucc 14275807810117,
    Int.ofNat 25113758738318, Int.negSucc 8848121768970, Int.negSucc 6214559151824, Int.ofNat 8195436450910, Int.negSucc 2054973056247, Int.negSucc 2727670963669, Int.ofNat 2640044271527, Int.negSucc 4132366217,
    Int.negSucc 1515686302072, Int.ofNat 841271082226, Int.ofNat 552142473514, Int.negSucc 1139320092115, Int.ofNat 402006833485, Int.ofNat 504766315080, Int.negSucc 819428380921, Int.ofNat 281982768500,
    Int.ofNat 456275470336, Int.negSucc 544569709873, Int.ofNat 185608836268, Int.ofNat 444669757473, Int.negSucc 506569797076, Int.ofNat 47994935186, Int.ofNat 390351344148, Int.negSucc 550647904280,
    Int.ofNat 17322692615, Int.ofNat 436057055395, Int.negSucc 451206501151, Int.ofNat 74142818683, Int.ofNat 524709581455, Int.negSucc 337519188759, Int.negSucc 138093957584, Int.ofNat 305424200293,
    Int.negSucc 247197489684, Int.negSucc 246458905160, Int.ofNat 240205985401, Int.ofNat 238030238897, Int.ofNat 42367074470, Int.negSucc 188257628254, Int.negSucc 226833874557, Int.ofNat 115013079011,
    Int.ofNat 210572744149, Int.negSucc 43459811188, Int.negSucc 101575535377, Int.negSucc 4941739004, Int.ofNat 54627309541, Int.ofNat 87772269637, Int.ofNat 34723958500, Int.negSucc 31355966323,
    Int.negSucc 49873452124, Int.negSucc 49484783067, Int.negSucc 32268592977, Int.negSucc 17032115897, Int.negSucc 7858230701, Int.negSucc 2850768723, Int.negSucc 1018421237, Int.negSucc 272477504
],
  [
    Int.negSucc 42122119240630301, Int.ofNat 82934001790996313, Int.negSucc 78795150274773964, Int.ofNat 71338125303136054, Int.negSucc 60162285786636730, Int.ofNat 45438859058924346, Int.negSucc 28291043871973041, Int.ofNat 10822821576789438,
    Int.ofNat 4336113093221463, Int.negSucc 14858420574666335, Int.ofNat 19561627152546005, Int.negSucc 18840907326701485, Int.ofNat 14451190431291070, Int.negSucc 8745135567763155, Int.ofNat 3757974340811617, Int.negSucc 583877917392691,
    Int.negSucc 720133600114984, Int.ofNat 774436573153087, Int.negSucc 352446526313974, Int.negSucc 10899648567496, Int.ofNat 135456068937011, Int.negSucc 88726910098386, Int.ofNat 5689196077427, Int.ofNat 33018041234299,
    Int.negSucc 23835958947722, Int.ofNat 485786672047, Int.ofNat 10832390939760, Int.negSucc 6982056711632, Int.negSucc 1039729177829, Int.ofNat 4353549509226, Int.negSucc 2048771421224, Int.negSucc 1335630260114,
    Int.ofNat 2290676121666, Int.negSucc 865158908823, Int.negSucc 961560296201, Int.ofNat 1323630497046, Int.negSucc 559783282985, Int.negSucc 426685993683, Int.ofNat 640142638942, Int.negSucc 192433035856,
    Int.negSucc 179657628501, Int.ofNat 232432729511, Int.ofNat 144626475577, Int.negSucc 232786823363, Int.ofNat 51316795479, Int.ofNat 255070431764, Int.negSucc 371410872137, Int.negSucc 29428920845,
    Int.ofNat 238072813455, Int.negSucc 285379940224, Int.ofNat 74668425668, Int.ofNat 261587762523, Int.negSucc 83860176991, Int.ofNat 40485949589, Int.negSucc 42702135207, Int.negSucc 101367211862,
    Int.ofNat 57807926421, Int.negSucc 195039876372, Int.negSucc 12822626089, Int.ofNat 469835150414, Int.ofNat 26943800877, Int.negSucc 422392808754, Int.negSucc 56581358953, Int.ofNat 193061134455,
    Int.ofNat 79201820148, Int.negSucc 8597446710, Int.negSucc 82887270856, Int.negSucc 34831628216, Int.ofNat 93507112113, Int.ofNat 79154331838, Int.ofNat 15596778102, Int.negSucc 28730139883,
    Int.negSucc 56688238024, Int.negSucc 45958997260, Int.negSucc 29470430466, Int.negSucc 15558995335, Int.negSucc 6360349802, Int.negSucc 2542780018, Int.negSucc 743546457, Int.negSucc 236287309
],
  [
    Int.ofNat 22142973183892547, Int.negSucc 42584246901668464, Int.ofNat 37539542523678367, Int.negSucc 29398872131006270, Int.ofNat 18755227305495696, Int.negSucc 6697354187988803, Int.negSucc 5189005157724108, Int.ofNat 15069028679682638,
    Int.negSucc 21339933091042258, Int.ofNat 23171811061302834, Int.negSucc 20846863613452752, Int.ofNat 15688475717978673, Int.negSucc 9572573547091091, Int.ofNat 4236061285215092, Int.negSucc 712613826871705, Int.negSucc 858601995006820,
    Int.ofNat 1017488045476344, Int.negSucc 544929307501296, Int.ofNat 60391438270531, Int.ofNat 162329607425970, Int.negSucc 146399422454453, Int.ofNat 40861818121418, Int.ofNat 32896895085256, Int.negSucc 41170091278363,
    Int.ofNat 13755870755940, Int.ofNat 9897668623810, Int.negSucc 13385681869573, Int.ofNat 4310536696943, Int.ofNat 3768718503834, Int.negSucc 4452277788966, Int.ofNat 618632491072, Int.ofNat 2290985439983,
    Int.negSucc 1903258378846, Int.negSucc 378025414896, Int.ofNat 1772866131397, Int.negSucc 1345753807095, Int.negSucc 210793160737, Int.ofNat 1166270284204, Int.negSucc 955003517271, Int.ofNat 13909101845,
    Int.ofNat 734946861591, Int.negSucc 544097205958, Int.ofNat 7546585756, Int.ofNat 528097963548, Int.negSucc 412598961124, Int.negSucc 145434603174, Int.ofNat 421310227132, Int.negSucc 417696722648,
    Int.negSucc 125005106571, Int.ofNat 502954432319, Int.negSucc 347325757368, Int.negSucc 31841878746, Int.ofNat 562109818502, Int.negSucc 359090533890, Int.negSucc 216787111153, Int.ofNat 398527042033,
    Int.negSucc 298569900024, Int.negSucc 293927349959, Int.ofNat 442827767747, Int.ofNat 227136411341, Int.negSucc 178153572794, Int.negSucc 171027191200, Int.negSucc 103744546472, Int.ofNat 124821303298,
    Int.ofNat 186137857281, Int.negSucc 77978882480, Int.negSucc 114223342991, Int.ofNat 36771628819, Int.ofNat 74078419182, Int.ofNat 71233608210, Int.ofNat 17153007963, Int.negSucc 46002134537,
    Int.negSucc 52553895482, Int.negSucc 44410486721, Int.negSucc 27237067408, Int.negSucc 12814848829, Int.negSucc 5760234993, Int.negSucc 1857126038, Int.negSucc 655559394, Int.negSucc 153652684
],
  [
    Int.negSucc 456088673106973, Int.negSucc 254148227937413, Int.ofNat 3591051187235393, Int.negSucc 8605876787797663, Int.ofNat 14475164463812168, Int.negSucc 20105082229894521, Int.ofNat 24301079935309860, Int.negSucc 26052833852018708,
    Int.ofNat 24857486714929278, Int.negSucc 20943209593957664, Int.ofNat 15254161566085927, Int.negSucc 9156920315132011, Int.ofNat 3968568293275598, Int.negSucc 517458336194315, Int.negSucc 1063566714975716, Int.ofNat 1232261994736746,
    Int.negSucc 710953710213579, Int.ofNat 130048440157819, Int.ofNat 182725953366478, Int.negSucc 206627510055977, Int.ofNat 87968915615767, Int.ofNat 21834511890215, Int.negSucc 56246020268989, Int.ofNat 32024619257261,
    Int.ofNat 3173151692387, Int.negSucc 17904127350050, Int.ofNat 11333471368772, Int.ofNat 1156567641965, Int.negSucc 6699668689281, Int.ofNat 4031266778932, Int.ofNat 1068600065967, Int.negSucc 3171231696447,
    Int.ofNat 1603576116949, Int.ofNat 842471850093, Int.negSucc 1836709042687, Int.ofNat 817676634213, Int.ofNat 516254585702, Int.negSucc 1000731700237, Int.ofNat 394812979464, Int.ofNat 473375309608,
    Int.negSucc 540121655571, Int.ofNat 60750594168, Int.ofNat 572695700092, Int.negSucc 488817340239, Int.negSucc 139215436820, Int.ofNat 613742321512, Int.negSucc 565368103456, Int.negSucc 181123204146,
    Int.ofNat 604116343725, Int.negSucc 460352060320, Int.negSucc 58378962775, Int.ofNat 597752663995, Int.negSucc 266682559852, Int.negSucc 149066430627, Int.ofNat 214917420239, Int.negSucc 194844982575,
    Int.negSucc 96371232060, Int.ofNat 32663627838, Int.ofNat 56873811236, Int.ofNat 330940452808, Int.negSucc 30522044328, Int.negSucc 437757123238, Int.ofNat 11025679671, Int.ofNat 278135992796,
    Int.ofNat 18294429506, Int.negSucc 73316638436, Int.negSucc 48929652765, Int.negSucc 2794861290, Int.ofNat 101773079112, Int.ofNat 69768280563, Int.negSucc 10448697101, Int.negSucc 41027968080,
    Int.negSucc 56547677601, Int.negSucc 41357045498, Int.negSucc 23167704798, Int.negSucc 11783283014, Int.negSucc 4240445172, Int.negSucc 1666659402, Int.negSucc 423972239, Int.negSucc 133818203
]
]

private def c2_LHA_4_r2_e0_p2 : List (List Int) := [
  [
    Int.negSucc 12286313518436866, Int.ofNat 24952309679067252, Int.negSucc 25955551407908739, Int.ofNat 27195034822878675, Int.negSucc 28099111398533866, Int.ofNat 28034512205251186, Int.negSucc 26481303744050050, Int.ofNat 23221890585744320,
    Int.negSucc 18475036826495167, Int.ofNat 12896233505835266, Int.negSucc 7409671127193037, Int.ofNat 2913241297112504, Int.ofNat 22548927347430, Int.negSucc 1325053159366749, Int.ofNat 1377848846916494, Int.negSucc 799199746021668,
    Int.ofNat 160953659594250, Int.ofNat 208671691588404, Int.negSucc 263250447485827, Int.ofNat 136773585049389, Int.ofNat 4903285375786, Int.negSucc 68584691778606, Int.ofNat 53769697598745, Int.negSucc 9660432992588,
    Int.negSucc 18877367675366, Int.ofNat 19396579873526, Int.negSucc 4950669805394, Int.negSucc 6254866770525, Int.ofNat 7002893653665, Int.negSucc 1256161199427, Int.negSucc 3417990783776, Int.ofNat 3345136408791,
    Int.negSucc 293592260653, Int.negSucc 2305502959300, Int.ofNat 2266332743982, Int.negSucc 500947165505, Int.negSucc 1187892700657, Int.ofNat 1426321387116, Int.negSucc 483226047612, Int.negSucc 472145377860,
    Int.ofNat 749008952449, Int.negSucc 168783994888, Int.negSucc 298011918446, Int.ofNat 392210566469, Int.negSucc 20134201082, Int.negSucc 414720342230, Int.ofNat 261848850544, Int.negSucc 18988570906,
    Int.negSucc 334781901096, Int.ofNat 402618524571, Int.negSucc 14731898021, Int.negSucc 201540016823, Int.ofNat 433329546923, Int.negSucc 215199670730, Int.negSucc 305581265566, Int.ofNat 382117636525,
    Int.negSucc 240136622422, Int.negSucc 309524005507, Int.ofNat 572204745876, Int.ofNat 205504140878, Int.negSucc 411942528418, Int.negSucc 128907451697, Int.ofNat 75427774337, Int.ofNat 101409480610,
    Int.ofNat 117988302379, Int.negSucc 89879397214, Int.negSucc 108482399244, Int.ofNat 77259736793, Int.ofNat 89474452209, Int.ofNat 43872141147, Int.negSucc 3898725890, Int.negSucc 56856044830,
    Int.negSucc 52480203366, Int.negSucc 37187803828, Int.negSucc 21594881016, Int.negSucc 8830094811, Int.negSucc 3875976806, Int.negSucc 1078384968, Int.negSucc 376792423, Int.negSucc 74599344
],
  [
    Int.ofNat 14211823329309347, Int.negSucc 28255219647977479, Int.ofNat 27687208922197839, Int.negSucc 26554095064533380, Int.ofNat 24650062995585898, Int.negSucc 21823839277696000, Int.ofNat 18079530148076581, Int.negSucc 13649091113351123,
    Int.ofNat 8992411607182276, Int.negSucc 4704891504675734, Int.ofNat 1346687315353429, Int.ofNat 740990024629007, Int.negSucc 1551432352414553, Int.ofNat 1396749071245655, Int.negSucc 765772770199542, Int.ofNat 122817337897712,
    Int.ofNat 252007217872656, Int.negSucc 311785178357793, Int.ofNat 176604999447480, Int.negSucc 10965438724793, Int.negSucc 77964912155934, Int.ofNat 74696255380893, Int.negSucc 25101827214254, Int.negSucc 17012504341583,
    Int.ofNat 27263338716261, Int.negSucc 13363105029410, Int.negSucc 3610189274663, Int.ofNat 9897771775779, Int.negSucc 5461565888176, Int.negSucc 1523445426573, Int.ofNat 4351459363631, Int.negSucc 2270400742455,
    Int.negSucc 1251996863930, Int.ofNat 2629183723098, Int.negSucc 1438107553149, Int.negSucc 763711200558, Int.ofNat 1696294367629, Int.negSucc 982967921677, Int.negSucc 383186513003, Int.ofNat 1160940304968,
    Int.negSucc 569673809071, Int.negSucc 368706807777, Int.ofNat 922134120042, Int.negSucc 474856332034, Int.negSucc 492634519211, Int.ofNat 856974161562, Int.negSucc 501573623536, Int.negSucc 447276898810,
    Int.ofNat 881770568181, Int.negSucc 438262769689, Int.negSucc 300117403388, Int.ofNat 859623237464, Int.negSucc 343434623680, Int.negSucc 402751333241, Int.ofNat 479887398654, Int.negSucc 237444344318,
    Int.negSucc 307889998390, Int.ofNat 328176667021, Int.ofNat 150451213075, Int.ofNat 48266864950, Int.negSucc 70845807677, Int.negSucc 334516808923, Int.ofNat 56658060050, Int.ofNat 314647680156,
    Int.negSucc 41247386846, Int.negSucc 135125955692, Int.ofNat 3339557400, Int.ofNat 38435011645, Int.ofNat 92969617555, Int.ofNat 51355125964, Int.negSucc 36018772429, Int.negSucc 50896182352,
    Int.negSucc 52041466757, Int.negSucc 34985617444, Int.negSucc 16700246216, Int.negSucc 8218663614, Int.negSucc 2527179702, Int.negSucc 978949101, Int.negSucc 208840077, Int.negSucc 65606103
],
  [
    Int.negSucc 9648418723713646, Int.ofNat 18953636278006810, Int.negSucc 17921149313288615, Int.ofNat 16202577586817104, Int.negSucc 13839818705642473, Int.ofNat 10952773965470570, Int.negSucc 7767063512549303, Int.ofNat 4607557850966130,
    Int.negSucc 1846119624058014, Int.negSucc 191257001600808, Int.ofNat 1325901563203850, Int.negSucc 1592201151895485, Int.ofNat 1228320072363486, Int.negSucc 587616622698554, Int.ofNat 5557044991265, Int.ofNat 314685709181759,
    Int.negSucc 346055626519985, Int.ofNat 196369925524351, Int.negSucc 16224842716341, Int.negSucc 88359666067966, Int.ofNat 93913930221608, Int.negSucc 41230639445730, Int.negSucc 12233304238459, Int.ofNat 32979603981803,
    Int.negSucc 22069872173787, Int.ofNat 982636121403, Int.ofNat 11297763254680, Int.negSucc 9589453391647, Int.ofNat 1100457778422, Int.ofNat 4999281625765, Int.negSucc 4848374466859, Int.ofNat 702491446758,
    Int.ofNat 2669259778307, Int.negSucc 3030127478863, Int.ofNat 867620321534, Int.ofNat 1212036466536, Int.negSucc 1674532279551, Int.ofNat 682593931375, Int.ofNat 560914144986, Int.negSucc 771844894458,
    Int.ofNat 203980423827, Int.ofNat 532557057316, Int.negSucc 492587791164, Int.negSucc 117045086994, Int.ofNat 603034546177, Int.negSucc 567533473468, Int.negSucc 183261771046, Int.ofNat 586542446658,
    Int.negSucc 477303609794, Int.ofNat 44340796346, Int.ofNat 512997942748, Int.negSucc 346916243059, Int.ofNat 69165513034, Int.ofNat 108978330273, Int.negSucc 349527440101, Int.ofNat 184747480092,
    Int.negSucc 32072256563, Int.negSucc 246523670465, Int.ofNat 524955719184, Int.ofNat 170456449278, Int.negSucc 570056765375, Int.negSucc 74678517480, Int.ofNat 273984342152, Int.ofNat 47058267479,
    Int.ofNat 6197952908, Int.negSucc 67985395772, Int.negSucc 75430633316, Int.ofNat 104428279598, Int.ofNat 94333033222, Int.ofNat 8337633556, Int.negSucc 26206455411, Int.negSucc 61313614502,
    Int.negSucc 48911222774, Int.negSucc 28498659211, Int.negSucc 15803274678, Int.negSucc 5449397406, Int.negSucc 2344630318, Int.negSucc 542486452, Int.negSucc 188117428, Int.negSucc 29953370
],
  [
    Int.ofNat 4083474951594167, Int.negSucc 7901475481015899, Int.ofNat 7126745928828311, Int.negSucc 5911322255309929, Int.ofNat 4375226248647987, Int.negSucc 2691336416191155, Int.ofNat 1071433992231445, Int.ofNat 265818368145013,
    Int.negSucc 1145291652750576, Int.ofNat 1486689434839661, Int.negSucc 1337268813715759, Int.ofNat 862435836341120, Int.negSucc 292265930713272, Int.negSucc 160837019625002, Int.ofNat 375150215451321, Int.negSucc 350812180609622,
    Int.ofNat 183913994638214, Int.negSucc 1815800678068, Int.negSucc 103573183440118, Int.ofNat 109931922927637, Int.negSucc 53673626426083, Int.negSucc 8419134841239, Int.ofNat 38294559603111, Int.negSucc 31350460267411,
    Int.ofNat 7557843199982, Int.ofNat 10651183734156, Int.negSucc 13269994329544, Int.ofNat 4959364698192, Int.ofNat 3813958918966, Int.negSucc 6262316135609, Int.ofNat 2662166431539, Int.ofNat 2087720058842,
    Int.negSucc 3981299157202, Int.ofNat 2226265190959, Int.ofNat 734569462947, Int.negSucc 2423851080833, Int.ofNat 1806058510246, Int.ofNat 9456506389, Int.negSucc 1251847917826, Int.ofNat 1210241425692,
    Int.negSucc 16913198454, Int.negSucc 810678816543, Int.ofNat 782404442046, Int.negSucc 7914023188, Int.negSucc 826030344777, Int.ofNat 674617166212, Int.negSucc 33432012458, Int.negSucc 700750211455,
    Int.ofNat 812675500003, Int.negSucc 81913164867, Int.negSucc 561201396843, Int.ofNat 826060410970, Int.negSucc 201116671290, Int.negSucc 628476763532, Int.ofNat 599472937436, Int.negSucc 159579458167,
    Int.negSucc 500672501377, Int.ofNat 579509506061, Int.ofNat 257080678422, Int.negSucc 329329333936, Int.negSucc 92433289893, Int.negSucc 92404055817, Int.ofNat 62934246097, Int.ofNat 263373043351,
    Int.negSucc 76054033866, Int.negSucc 169905372986, Int.ofNat 61997417372, Int.ofNat 80812597598, Int.ofNat 64302206458, Int.ofNat 23787249152, Int.negSucc 55988109282, Int.negSucc 56125284358,
    Int.negSucc 43415264167, Int.negSucc 27311603944, Int.negSucc 10786349371, Int.negSucc 5166250259, Int.negSucc 1307648029, Int.negSucc 500988152, Int.negSucc 85314860, Int.negSucc 26750085
],
  [
    Int.negSucc 651248534321169, Int.ofNat 1182510904202240, Int.negSucc 843152937971882, Int.ofNat 343880353052966, Int.ofNat 223281846166539, Int.negSucc 747530265183663, Int.ofNat 1120102933320480, Int.negSucc 1261418315571225,
    Int.ofNat 1146279740906716, Int.negSucc 817858278433085, Int.ofNat 379745439775005, Int.ofNat 35550519643632, Int.negSucc 313139692919014, Int.ofNat 397765734169342, Int.negSucc 311106196211530, Int.ofNat 134839238892200,
    Int.ofNat 32572551492902, Int.negSucc 121988877855650, Int.ofNat 119206196562629, Int.negSucc 58185960340089, Int.negSucc 8668740648219, Int.ofNat 43544785765104, Int.negSucc 39132071521975, Int.ofNat 13319473691840,
    Int.ofNat 9972474442681, Int.negSucc 17003930574425, Int.ofNat 9666725907977, Int.ofNat 1583208199783, Int.negSucc 7333107078007, Int.ofNat 5456566199684, Int.negSucc 27238506571, Int.negSucc 3819162567667,
    Int.ofNat 3502198974915, Int.negSucc 697224048608, Int.negSucc 1919337234681, Int.ofNat 2249695967598, Int.negSucc 682473404203, Int.negSucc 935655884376, Int.ofNat 1410897611570, Int.negSucc 343432652932,
    Int.negSucc 804869478403, Int.ofNat 1075619143036, Int.negSucc 233523365219, Int.negSucc 898943581924, Int.ofNat 1072619490333, Int.negSucc 329955828038, Int.negSucc 822882880195, Int.ofNat 1093705950590,
    Int.negSucc 342389523358, Int.negSucc 529200880796, Int.ofNat 1004243973140, Int.negSucc 320087863507, Int.negSucc 483547357497, Int.ofNat 502515307192, Int.negSucc 271594059361, Int.negSucc 195047781624,
    Int.ofNat 293748991514, Int.negSucc 65847050142, Int.ofNat 227151861349, Int.ofNat 114061265048, Int.negSucc 538949097701, Int.negSucc 30626523900, Int.ofNat 415854403326, Int.negSucc 18050178514,
    Int.negSucc 124953378228, Int.negSucc 12077623725, Int.negSucc 13703767637, Int.ofNat 105813053538, Int.ofNat 82205621500, Int.negSucc 28659382699, Int.negSucc 45984574089, Int.negSucc 57979218735,
    Int.negSucc 41785649694, Int.negSucc 19523173896, Int.negSucc 10436840112, Int.negSucc 2923531015, Int.negSucc 1238862933, Int.negSucc 226845032, Int.negSucc 78337211, Int.negSucc 9327673
],
  [
    Int.negSucc 385573684315411, Int.ofNat 792205098387812, Int.negSucc 845492202202068, Int.ofNat 903300386341219, Int.negSucc 927843772868850, Int.ofNat 881964257410079, Int.negSucc 742876276986297, Int.ofNat 513173298915876,
    Int.negSucc 226386020164731, Int.negSucc 59243646232415, Int.ofNat 277389308376819, Int.negSucc 378091825427966, Int.ofNat 348161176040036, Int.negSucc 218819833275989, Int.ofNat 53169935329607, Int.ofNat 80701071490415,
    Int.negSucc 139180159183230, Int.ofNat 119162846293362, Int.negSucc 52819762011896, Int.negSucc 14303975177882, Int.ofNat 49210375862208, Int.negSucc 44828017186521, Int.ofNat 17579899104372, Int.ofNat 9089433935659,
    Int.negSucc 19516249148294, Int.ofNat 13384878639576, Int.negSucc 566758074724, Int.negSucc 8046087049998, Int.ofNat 7938604596449, Int.negSucc 2144049839651, Int.negSucc 3641957949224, Int.ofNat 5142787186619,
    Int.negSucc 2687534563862, Int.negSucc 984414761685, Int.ofNat 2879857238224, Int.negSucc 2168340773568, Int.ofNat 172531514858, Int.ofNat 1328205663382, Int.negSucc 1205757268415, Int.ofNat 158693698507,
    Int.ofNat 827524787654, Int.negSucc 710180270413, Int.negSucc 119899292084, Int.ofNat 738569909040, Int.negSucc 744835647096, Int.negSucc 130488919202, Int.ofNat 717934413063, Int.negSucc 669184019261,
    Int.ofNat 199803567306, Int.ofNat 564067681319, Int.negSucc 637749472672, Int.ofNat 313700798409, Int.ofNat 180307688542, Int.negSucc 666133887282, Int.ofNat 406564123945, Int.ofNat 76026461181,
    Int.negSucc 540479165218, Int.ofNat 613587578772, Int.ofNat 337970320723, Int.negSucc 652245532244, Int.negSucc 103104100265, Int.ofNat 238092953379, Int.ofNat 28614040378, Int.ofNat 108501291695,
    Int.negSucc 64802512784, Int.negSucc 151641330499, Int.ofNat 106158850073, Int.ofNat 110108172544, Int.ofNat 19806420634, Int.negSucc 9610224312, Int.negSucc 65554878602, Int.negSucc 55030262881,
    Int.negSucc 32121070732, Int.negSucc 19223452719, Int.negSucc 6055366818, Int.negSucc 2841794718, Int.negSucc 563347997, Int.negSucc 214382336, Int.negSucc 27093157, Int.negSucc 8507449
],
  [
    Int.ofNat 215106714439970, Int.negSucc 419217531030207, Int.ofNat 384143124627864, Int.negSucc 320566840611243, Int.ofNat 224802721938116, Int.negSucc 99053825716691, Int.negSucc 45132471501133, Int.ofNat 185533181402618,
    Int.negSucc 293317402633852, Int.ofNat 341286525573617, Int.negSucc 314901960202018, Int.ofNat 220820323904027, Int.negSucc 88060724394657, Int.negSucc 40495364347922, Int.ofNat 124720976381270, Int.negSucc 143461071401049,
    Int.ofNat 103568257030325, Int.negSucc 34381172233307, Int.negSucc 27325815952910, Int.ofNat 56315160198281, Int.negSucc 48484980346080, Int.ofNat 19254916906873, Int.ofNat 9396361490216, Int.negSucc 22039067825586,
    Int.ofNat 16978029392088, Int.negSucc 3294442221478, Int.negSucc 7587495287636, Int.ofNat 9556110023237, Int.negSucc 4192087733141, Int.negSucc 2660350894464, Int.ofNat 5745938140801, Int.negSucc 4033693352663,
    Int.negSucc 150365962192, Int.ofNat 3103559893841, Int.negSucc 3183886538002, Int.ofNat 963878427905, Int.ofNat 1406674047445, Int.negSucc 1998953796298, Int.ofNat 983832703479, Int.ofNat 775618421023,
    Int.negSucc 1453138544332, Int.ofNat 731516850474, Int.ofNat 534394944475, Int.negSucc 1388029503798, Int.ofNat 802594635892, Int.ofNat 389959063676, Int.negSucc 1243851879790, Int.ofNat 1013852421657,
    Int.ofNat 193322151348, Int.negSucc 1029061940169, Int.ofNat 1050093567059, Int.negSucc 9116049680, Int.negSucc 978950618136, Int.ofNat 710073454402, Int.negSucc 21762487005, Int.negSucc 614170689972,
    Int.ofNat 588576342590, Int.ofNat 216926512543, Int.negSucc 274945892223, Int.ofNat 25798556853, Int.negSucc 247638642435, Int.negSucc 16220818119, Int.ofNat 408044512356, Int.negSucc 58900839860,
    Int.negSucc 223855823486, Int.ofNat 60041296619, Int.ofNat 63322859283, Int.ofNat 75361134502, Int.ofNat 50395804098, Int.negSucc 57777304878, Int.negSucc 58650915243, Int.negSucc 47590812934,
    Int.negSucc 31990750413, Int.negSucc 11596628296, Int.negSucc 6035529546, Int.negSucc 1306840150, Int.negSucc 548424727, Int.negSucc 73871689, Int.negSucc 25506641, Int.negSucc 2002608
],
  [
    Int.ofNat 72799622849835, Int.negSucc 152580135602389, Int.ofNat 172647554550329, Int.negSucc 202872645061181, Int.ofNat 237654542347549, Int.negSucc 268344088347229, Int.ofNat 283972793478658, Int.negSucc 273556523718141,
    Int.ofNat 229959624996729, Int.negSucc 154048256154319, Int.ofNat 57268086122687, Int.ofNat 39618895478334, Int.negSucc 112319541380595, Int.ofNat 142068519367255, Int.negSucc 123928177755610, Int.ofNat 70100419428435,
    Int.negSucc 5296291163339, Int.negSucc 43936373163554, Int.ofNat 61305540309289, Int.negSucc 47018675903664, Int.ofNat 15883293766311, Int.ofNat 12731438675428, Int.negSucc 25103653289772, Int.ofNat 19772123135247,
    Int.negSucc 4978667307166, Int.negSucc 7765299559860, Int.ofNat 11569901114619, Int.negSucc 6826336015050, Int.negSucc 1021623923424, Int.ofNat 5868154985092, Int.negSucc 5610139130369, Int.ofNat 1598397756724,
    Int.ofNat 2265429926481, Int.negSucc 3525293770860, Int.ofNat 2000547895834, Int.ofNat 587087594638, Int.negSucc 1867010726169, Int.ofNat 1383635289446, Int.ofNat 285121368645, Int.negSucc 1354836800533,
    Int.ofNat 1015998466057, Int.ofNat 286721745265, Int.negSucc 1358640519856, Int.ofNat 1080443407712, Int.ofNat 59565582051, Int.negSucc 1246245336638, Int.ofNat 1216634830753, Int.negSucc 106513771157,
    Int.negSucc 800949697199, Int.ofNat 1124228368483, Int.negSucc 314570710130, Int.negSucc 591523427872, Int.ofNat 616954504567, Int.negSucc 372928718944, Int.negSucc 132423158620, Int.ofNat 406002593119,
    Int.negSucc 301976908979, Int.ofNat 290603109386, Int.ofNat 327781777723, Int.negSucc 702854377857, Int.negSucc 113742487396, Int.ofNat 514098319289, Int.negSucc 21212741777, Int.negSucc 110997868985,
    Int.negSucc 4449806664, Int.negSucc 69539682215, Int.ofNat 113788985762, Int.ofNat 110345601162, Int.negSucc 28627174357, Int.negSucc 41583614157, Int.negSucc 62518701116, Int.negSucc 47364303209,
    Int.negSucc 20471491541, Int.negSucc 11831037246, Int.negSucc 2831024850, Int.negSucc 1311235085, Int.negSucc 189226701, Int.negSucc 71872396, Int.negSucc 5943129, Int.negSucc 1876061
]
]

private def c2_LHA_4_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 104468714054315, Int.ofNat 207250726082203, Int.negSucc 201674496230916, Int.ofNat 190279274340680, Int.negSucc 170580924798173, Int.ofNat 139854313025093, Int.negSucc 96776758532153, Int.ofNat 42520204414722,
    Int.ofNat 17714283345026, Int.negSucc 74783602494313, Int.ofNat 117041402464342, Int.negSucc 133839225013562, Int.ofNat 120016786362903, Int.negSucc 79090759814696, Int.ofNat 23996643277391, Int.ofNat 27336792117241,
    Int.negSucc 58203432219887, Int.ofNat 61051483852737, Int.negSucc 39748467424057, Int.ofNat 8267946751008, Int.ofNat 17628983788750, Int.negSucc 27265422325732, Int.ofNat 20343675141360, Int.negSucc 4799379219876,
    Int.negSucc 8695427740552, Int.ofNat 13107320931905, Int.negSucc 8478126699499, Int.negSucc 215235169808, Int.ofNat 6486787384290, Int.negSucc 7273446119687, Int.ofNat 3336973818513, Int.ofNat 1613640309539,
    Int.negSucc 4262276655205, Int.ofNat 3521375241575, Int.negSucc 723287725397, Int.negSucc 1689253786977, Int.ofNat 2248929287561, Int.negSucc 898396880409, Int.negSucc 703291028207, Int.ofNat 1426704154264,
    Int.negSucc 679830419794, Int.negSucc 637412784643, Int.ofNat 1166918230793, Int.negSucc 807364863737, Int.negSucc 422324092062, Int.ofNat 1167810706435, Int.negSucc 863088860759, Int.ofNat 63067832766,
    Int.ofNat 915671452376, Int.negSucc 983808435096, Int.ofNat 331731216270, Int.ofNat 498984201378, Int.negSucc 1024265653391, Int.ofNat 456790679220, Int.ofNat 348432655887, Int.negSucc 785095450766,
    Int.ofNat 612278615695, Int.ofNat 486932763504, Int.negSucc 745044707212, Int.negSucc 93476158844, Int.ofNat 235074042313, Int.negSucc 30094050495, Int.ofNat 201442440074, Int.negSucc 43649244418,
    Int.negSucc 229633821035, Int.ofNat 114377853818, Int.ofNat 125980047785, Int.ofNat 20057198395, Int.ofNat 4091040345, Int.negSucc 70780404140, Int.negSucc 60613095679, Int.negSucc 33158230476,
    Int.negSucc 21297603763, Int.negSucc 5722867896, Int.negSucc 2927968771, Int.negSucc 455635025, Int.negSucc 190479678, Int.negSucc 16640259, Int.negSucc 5769967, Int.negSucc 222295
],
  [
    Int.ofNat 2794697517387, Int.negSucc 2412301057464, Int.negSucc 6895575406633, Int.ofNat 22112245772695, Int.negSucc 42210757211840, Int.ofNat 65568909217969, Int.negSucc 89053968393546, Int.ofNat 108597359030764,
    Int.negSucc 118998721772376, Int.ofNat 115795663330718, Int.negSucc 96246599249959, Int.ofNat 61865425522453, Int.negSucc 18513439177497, Int.negSucc 23635591118905, Int.ofNat 53752626751441, Int.negSucc 63704136249990,
    Int.ofNat 52354014109598, Int.negSucc 26038769702916, Int.negSucc 3349535320988, Int.ofNat 23931003668590, Int.negSucc 28922255677442, Int.ofNat 19544846888101, Int.negSucc 3480688042625, Int.negSucc 9781821141354,
    Int.ofNat 14104965013066, Int.negSucc 9387021461019, Int.ofNat 444890043520, Int.ofNat 6541649965322, Int.negSucc 8028230174565, Int.ofNat 4284951117305, Int.ofNat 1073575248804, Int.negSucc 4588250182648,
    Int.ofNat 4345220609931, Int.negSucc 1438644919473, Int.negSucc 1630443142442, Int.ofNat 2932195113518, Int.negSucc 1673280634341, Int.negSucc 432018972611, Int.ofNat 1916485623681, Int.negSucc 1578594037533,
    Int.negSucc 144525545108, Int.ofNat 1507521101715, Int.negSucc 1676566791973, Int.ofNat 301394492548, Int.ofNat 1243398784519, Int.negSucc 1703287995975, Int.ofNat 780557085611, Int.ofNat 846018652060,
    Int.negSucc 1504456907070, Int.ofNat 999420410612, Int.ofNat 390257168498, Int.negSucc 1362493620465, Int.ofNat 734466569485, Int.ofNat 216790832499, Int.negSucc 760223197519, Int.ofNat 629035835500,
    Int.ofNat 196855044964, Int.negSucc 331655632191, Int.ofNat 170875631021, Int.negSucc 332911273930, Int.negSucc 123829971379, Int.ofNat 547559491791, Int.negSucc 41884798366, Int.negSucc 291457749431,
    Int.ofNat 77308777836, Int.ofNat 52917609107, Int.ofNat 75366037392, Int.ofNat 73405049081, Int.negSucc 64872157670, Int.negSucc 62830036478, Int.negSucc 48936818074, Int.negSucc 34924689773,
    Int.negSucc 10781083807, Int.negSucc 6097521729, Int.negSucc 1031606311, Int.negSucc 475016389, Int.negSucc 44002692, Int.negSucc 16766405, Int.negSucc 675080, Int.negSucc 215101
],
  [
    Int.ofNat 50020679348700, Int.negSucc 100478906751923, Int.ofNat 101516047490607, Int.negSucc 102386477820620, Int.ofNat 101809159590876, Int.negSucc 98144217861283, Int.ofNat 89592536189075, Int.negSucc 74672196144815,
    Int.ofNat 52818674225505, Int.negSucc 25063196943007, Int.negSucc 5490462258775, Int.ofNat 33868425992401, Int.negSucc 54106960265311, Int.ofNat 61263690916511, Int.negSucc 53251909727775, Int.ofNat 32676970120645,
    Int.negSucc 6182647484056, Int.negSucc 17071301660322, Int.ofNat 29639539001743, Int.negSucc 28219067104049, Int.ofNat 15869154979616, Int.ofNat 393486586130, Int.negSucc 12450852711748, Int.ofNat 15594896063853,
    Int.negSucc 10190772761630, Int.ofNat 722481822505, Int.ofNat 6790217707963, Int.negSucc 8994632325849, Int.ofNat 5600071424872, Int.negSucc 28130907254, Int.negSucc 4223415424880, Int.ofNat 4906095297098,
    Int.negSucc 2411828579927, Int.negSucc 806804281816, Int.ofNat 2725273112911, Int.negSucc 2113012262751, Int.ofNat 130758712723, Int.ofNat 1604631853160, Int.negSucc 1711856017203, Int.ofNat 290289688828,
    Int.ofNat 1299801192011, Int.negSucc 1793769542433, Int.ofNat 645125701540, Int.ofNat 887184785452, Int.negSucc 1758264262430, Int.ofNat 1132153946846, Int.ofNat 461529900785, Int.negSucc 1283057709763,
    Int.ofNat 1200643069778, Int.negSucc 127736384687, Int.negSucc 919207345740, Int.ofNat 833905696392, Int.negSucc 370798011243, Int.negSucc 270473642576, Int.ofNat 645769529755, Int.negSucc 445356122599,
    Int.ofNat 189851496899, Int.ofNat 549649378953, Int.negSucc 818863593255, Int.negSucc 211209337743, Int.ofNat 650995332976, Int.negSucc 41308540262, Int.negSucc 134759982884, Int.ofNat 28624588024,
    Int.negSucc 114698927700, Int.ofNat 116976066054, Int.ofNat 139604486529, Int.negSucc 39265536728, Int.negSucc 42478345207, Int.negSucc 65097406443, Int.negSucc 51468564313, Int.negSucc 18889317082,
    Int.negSucc 11814126658, Int.negSucc 2196273553, Int.negSucc 1114799543, Int.negSucc 109987811, Int.negSucc 46080276, Int.negSucc 1943115, Int.negSucc 679721, Int.ofNat 0
],
  [
    Int.negSucc 23368277304617, Int.ofNat 45494638599417, Int.negSucc 41543766593654, Int.ofNat 34894552394767, Int.negSucc 25225606203716, Int.ofNat 12750260062430, Int.ofNat 2314633860511, Int.negSucc 18720005282310,
    Int.ofNat 34922172553110, Int.negSucc 48179824946984, Int.ofNat 55968076658924, Int.negSucc 55574007705092, Int.ofNat 46247620247246, Int.negSucc 28799892095652, Int.ofNat 7180712282724, Int.ofNat 13442577558352,
    Int.negSucc 27118929436006, Int.ofNat 30337771620880, Int.negSucc 22832825417035, Int.ofNat 8547193462998, Int.ofNat 6201132476847, Int.negSucc 15449423187154, Int.ofNat 15977386319191, Int.negSucc 9172712425529,
    Int.negSucc 736356307036, Int.ofNat 8223615384777, Int.negSucc 10210914662919, Int.ofNat 6599238422197, Int.negSucc 429558288374, Int.negSucc 4573840466936, Int.ofNat 5976207036153, Int.negSucc 3769984735342,
    Int.ofNat 36717462324, Int.ofNat 2746680532694, Int.negSucc 3030987942323, Int.ofNat 1325096771846, Int.ofNat 990313636676, Int.negSucc 1951161422817, Int.ofNat 1267023244384, Int.ofNat 374499315026,
    Int.negSucc 1679228054466, Int.ofNat 1335945465177, Int.negSucc 120518828604, Int.negSucc 1272512254116, Int.ofNat 1636197764731, Int.negSucc 582603644540, Int.negSucc 631612875403, Int.ofNat 1449925465620,
    Int.negSucc 1062859399841, Int.negSucc 96709260313, Int.ofNat 1026763719374, Int.negSucc 1245099867339, Int.ofNat 236471710395, Int.ofNat 785088535406, Int.negSucc 961781310064, Int.ofNat 483116342469,
    Int.ofNat 687292044426, Int.negSucc 883123359373, Int.negSucc 110017909703, Int.ofNat 337588965149, Int.negSucc 111107596887, Int.ofNat 243221368837, Int.negSucc 8493562, Int.negSucc 309726910146,
    Int.ofNat 128787923747, Int.ofNat 155235803231, Int.ofNat 5274557501, Int.ofNat 9116543333, Int.negSucc 76642515290, Int.negSucc 66488219184, Int.negSucc 30690681816, Int.negSucc 21216033603,
    Int.negSucc 4395613574, Int.negSucc 2461523030, Int.negSucc 260047929, Int.negSucc 119891508, Int.negSucc 5307273, Int.negSucc 2039163, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16524326590108, Int.ofNat 33879437857577, Int.negSucc 36081606546187, Int.ofNat 39576646698974, Int.negSucc 43671912997747, Int.ofNat 47816658644932, Int.negSucc 50837213855158, Int.ofNat 51740101640188,
    Int.negSucc 49183466420689, Int.ofNat 42418613874226, Int.negSucc 31079792551840, Int.ofNat 16072838339002, Int.ofNat 678385323866, Int.negSucc 16071789611990, Int.ofNat 26757228342048, Int.negSucc 30046971156461,
    Int.ofNat 25125211013209, Int.negSucc 13708691532578, Int.negSucc 256633375199, Int.ofNat 11832702073939, Int.negSucc 17083804372163, Int.ofNat 14708466913840, Int.negSucc 6646057152267, Int.negSucc 2904768946816,
    Int.ofNat 9454166169094, Int.negSucc 10518669912285, Int.ofNat 6353314388973, Int.negSucc 10579249020, Int.negSucc 5165874512420, Int.ofNat 6547014395708, Int.negSucc 4263926692447, Int.ofNat 184086722587,
    Int.ofNat 3135553881185, Int.negSucc 3703287582748, Int.ofNat 1994654829641, Int.ofNat 857902770558, Int.negSucc 2499339073648, Int.ofNat 2088166216004, Int.negSucc 213447676030, Int.negSucc 1847511513411,
    Int.ofNat 2204978986936, Int.negSucc 956901928763, Int.negSucc 1054087927139, Int.ofNat 2207680265003, Int.negSucc 1572843467574, Int.negSucc 166393601106, Int.ofNat 1798276463307, Int.negSucc 1750732043736,
    Int.ofNat 458571829231, Int.ofNat 1080907305628, Int.negSucc 1717991596011, Int.ofNat 551454239560, Int.ofNat 689423613282, Int.negSucc 992297686009, Int.ofNat 609785357063, Int.ofNat 332856154146,
    Int.negSucc 539506468863, Int.ofNat 267037176845, Int.negSucc 276616997888, Int.negSucc 259405137591, Int.ofNat 665026745822, Int.negSucc 8004974742, Int.negSucc 398156023242, Int.ofNat 112097337060,
    Int.ofNat 71755409597, Int.ofNat 59261119635, Int.ofNat 88523552075, Int.negSucc 77152386675, Int.negSucc 71336371314, Int.negSucc 46049428670, Int.negSucc 35102937280, Int.negSucc 8265257025,
    Int.negSucc 5109980442, Int.negSucc 581874774, Int.negSucc 295508922, Int.negSucc 13769758, Int.negSucc 5815392, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21061555314155, Int.negSucc 41806865218186, Int.ofNat 40862294982951, Int.negSucc 39017477777109, Int.ofNat 36057652832911, Int.negSucc 31560113082777, Int.ofNat 25336541887940, Int.negSucc 17167348552006,
    Int.ofNat 7389506137502, Int.ofNat 3471703007759, Int.negSucc 14070217271242, Int.ofNat 22972061011201, Int.negSucc 28209992403044, Int.ofNat 28577653082827, Int.negSucc 23326715343211, Int.ofNat 13558573020569,
    Int.negSucc 1358965763376, Int.negSucc 9768061022782, Int.ofNat 16738090431247, Int.negSucc 17457473276621, Int.ofNat 12128349201282, Int.negSucc 3246438311152, Int.negSucc 5626925611053, Int.ofNat 10733438151990,
    Int.negSucc 10735403776536, Int.ofNat 6014238364512, Int.ofNat 322174356361, Int.negSucc 5338192891752, Int.ofNat 6753179241050, Int.negSucc 4503938003798, Int.ofNat 562563187084, Int.ofNat 2892611184839,
    Int.negSucc 3738807432718, Int.ofNat 2223575560424, Int.ofNat 502963942824, Int.negSucc 2382160608360, Int.ofNat 2245270502402, Int.negSucc 448606587516, Int.negSucc 1643687069659, Int.ofNat 2346450246904,
    Int.negSucc 1313773902923, Int.negSucc 817666066437, Int.ofNat 2149003917162, Int.negSucc 1880665390548, Int.ofNat 293719736506, Int.ofNat 1578152822347, Int.negSucc 1818360698187, Int.ofNat 852411628880,
    Int.ofNat 552233471065, Int.negSucc 1484743526801, Int.ofNat 921302075672, Int.ofNat 3379998042, Int.negSucc 669594286633, Int.ofNat 875514692758, Int.negSucc 359534464257, Int.negSucc 121524220368,
    Int.ofNat 748239606802, Int.negSucc 830445616023, Int.negSucc 368269792675, Int.ofNat 848146403994, Int.negSucc 44521556092, Int.negSucc 248176026460, Int.ofNat 87682898226, Int.negSucc 123737144859,
    Int.ofNat 107283277738, Int.ofNat 171026574413, Int.negSucc 61145908656, Int.negSucc 53978422702, Int.negSucc 63427695702, Int.negSucc 52992468589, Int.negSucc 14587483094, Int.negSucc 9960269398,
    Int.negSucc 1232602010, Int.negSucc 690382346, Int.negSucc 33967400, Int.negSucc 15784635, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 965334610177, Int.ofNat 1466731433100, Int.ofNat 265462852223, Int.negSucc 2870502693584, Int.ofNat 6595143808334, Int.negSucc 10892258509700, Int.ofNat 15760194249916, Int.negSucc 20349682487613,
    Int.ofNat 24285622133919, Int.negSucc 26454303836452, Int.ofNat 26325981443549, Int.negSucc 23084362314563, Int.ofNat 16824565263487, Int.negSucc 8016482999244, Int.negSucc 1871222858336, Int.ofNat 10834901349079,
    Int.negSucc 16801344625402, Int.ofNat 18020781543536, Int.negSucc 14331145903436, Int.ofNat 6646534402140, Int.ofNat 2187813885469, Int.negSucc 9439235554203, Int.ofNat 12405478671458, Int.negSucc 10573889754237,
    Int.ofNat 4988575318094, Int.ofNat 1610880944928, Int.negSucc 6366485775683, Int.ofNat 7553224146523, Int.negSucc 5131373647333, Int.ofNat 912770881546, Int.ofNat 2819631439450, Int.negSucc 4196417039723,
    Int.ofNat 3003885808212, Int.negSucc 257489674885, Int.negSucc 1981060159162, Int.ofNat 2591770476436, Int.negSucc 1220303337918, Int.negSucc 899514549732, Int.ofNat 2107483857446, Int.negSucc 1891387704207,
    Int.ofNat 67599070024, Int.ofNat 1584234674132, Int.negSucc 2048521636992, Int.ofNat 1195718866285, Int.ofNat 671101651602, Int.negSucc 1712531732595, Int.ofNat 1581777030546, Int.negSucc 409690548324,
    Int.negSucc 1024445879958, Int.ofNat 1495571075312, Int.negSucc 1005560493080, Int.negSucc 358333081081, Int.ofNat 1297080742062, Int.negSucc 947788715940, Int.ofNat 116204924042, Int.ofNat 977539313927,
    Int.negSucc 1011967500109, Int.negSucc 248750501031, Int.ofNat 604804162853, Int.negSucc 174423115797, Int.ofNat 163409563081, Int.ofNat 77821910142, Int.negSucc 373332433310, Int.ofNat 136831699901,
    Int.ofNat 209140269788, Int.negSucc 27300970698, Int.negSucc 3136505764, Int.negSucc 79500279489, Int.negSucc 71766507232, Int.negSucc 24132003943, Int.negSucc 18189870143, Int.negSucc 2472341410,
    Int.negSucc 1529270724, Int.negSucc 79730947, Int.negSucc 40822333, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11636540345300, Int.ofNat 23383097386059, Int.negSucc 23660479204001, Int.ofNat 23993048094901, Int.negSucc 24176458687742, Int.ofNat 23933895517825, Int.negSucc 22957988959423, Int.ofNat 20889758917485,
    Int.negSucc 17498309684674, Int.ofNat 12608941068842, Int.negSucc 6428170139137, Int.negSucc 639611541810, Int.ofNat 7648897389035, Int.negSucc 13542089999241, Int.ofNat 17005926789659, Int.negSucc 17172418587883,
    Int.ofNat 13668623176130, Int.negSucc 7186137991224, Int.negSucc 737686178890, Int.ofNat 7887378553970, Int.negSucc 12180763537027, Int.ofNat 12310783853094, Int.negSucc 8484722309007, Int.ofNat 2186846238202,
    Int.ofNat 3963116142162, Int.negSucc 7811100740140, Int.ofNat 7901380831558, Int.negSucc 4814714333586, Int.ofNat 201002863408, Int.ofNat 3652509240683, Int.negSucc 4897043220730, Int.ofNat 3572260368993,
    Int.negSucc 376709646421, Int.negSucc 2305971634511, Int.ofNat 3283574577656, Int.negSucc 2048369882047, Int.negSucc 536274211872, Int.ofNat 2384225287371, Int.negSucc 2714262719581, Int.ofNat 1005740290484,
    Int.ofNat 1302331937862, Int.negSucc 2593972497507, Int.ofNat 2148009743244, Int.negSucc 116137366527, Int.negSucc 1798153987312, Int.ofNat 2437461722187, Int.negSucc 1165615106833, Int.negSucc 795359089650,
    Int.ofNat 1902392138041, Int.negSucc 1676563053175, Int.negSucc 107200430310, Int.ofNat 1439378694074, Int.negSucc 1159046669809, Int.ofNat 304109961704, Int.ofNat 722343734658, Int.negSucc 838128673949,
    Int.ofNat 187400935512, Int.ofNat 16178173546, Int.negSucc 399609479233, Int.ofNat 684888416631, Int.ofNat 75805089172, Int.negSucc 546089422284, Int.ofNat 148562407767, Int.ofNat 146853324402,
    Int.ofNat 19355782406, Int.ofNat 83794860728, Int.negSucc 89460373418, Int.negSucc 84338292318, Int.negSucc 37350158946, Int.negSucc 31020013566, Int.negSucc 4695534290, Int.negSucc 3212125121,
    Int.negSucc 178203924, Int.negSucc 100695088, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 6374197844189, Int.negSucc 12432153495245, Int.ofNat 11657553543715, Int.negSucc 10197893816422, Int.ofNat 8198305045537, Int.negSucc 5430768287889, Int.ofNat 2108447335553, Int.ofNat 1871373675473,
    Int.negSucc 6079085828012, Int.ofNat 10343445373179, Int.negSucc 13938603629168, Int.ofNat 16429591300244, Int.negSucc 17026892069720, Int.ofNat 15429958951060, Int.negSucc 11452462758004, Int.ofNat 5581409832343,
    Int.ofNat 1168035480862, Int.negSucc 7465031865884, Int.ofNat 11616817503689, Int.negSucc 12757719616985, Int.ofNat 10250008665678, Int.negSucc 5254286380815, Int.negSucc 958132606837, Int.ofNat 5939686211283,
    Int.negSucc 8317275976902, Int.ofNat 7305327983225, Int.negSucc 3629833871806, Int.negSucc 770026384185, Int.ofNat 4220017362177, Int.negSucc 4918101437959, Int.ofNat 3254757393569, Int.negSucc 37548447362,
    Int.negSucc 2666791057205, Int.ofNat 3440713947828, Int.negSucc 2088970780254, Int.negSucc 604112062701, Int.ofNat 2688901922535, Int.negSucc 3007746521407, Int.ofNat 1260274207889, Int.ofNat 1228152257417,
    Int.negSucc 2908450776858, Int.ofNat 2523814014196, Int.negSucc 427913992507, Int.negSucc 1671324599795, Int.ofNat 2703336817951, Int.negSucc 1535155517664, Int.negSucc 498530987655, Int.ofNat 1718841179383,
    Int.negSucc 1810978291669, Int.ofNat 386180683976, Int.ofNat 941880320433, Int.negSucc 1144968715246, Int.ofNat 759171339725, Int.ofNat 113410245685, Int.negSucc 608582968852, Int.ofNat 788049769816,
    Int.negSucc 597996427282, Int.negSucc 602355958073, Int.ofNat 1042251124419, Int.ofNat 29730173185, Int.negSucc 491520167066, Int.ofNat 158730655140, Int.negSucc 48962720319, Int.ofNat 68734823946,
    Int.ofNat 191165916917, Int.negSucc 88348387436, Int.negSucc 79277205432, Int.negSucc 53957472252, Int.negSucc 49140148240, Int.negSucc 8442568177, Int.negSucc 6396352608, Int.negSucc 379472239,
    Int.negSucc 237120691, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5077350606494, Int.negSucc 10337763861559, Int.ofNat 10961975437712, Int.negSucc 11891089099631, Int.ofNat 13105521357379, Int.negSucc 14409837219964, Int.ofNat 15634855751735, Int.negSucc 16531042410634,
    Int.ofNat 16760627097882, Int.negSucc 16106574926567, Int.ofNat 14175038660934, Int.negSucc 11026428128713, Int.ofNat 6495169618409, Int.negSucc 1244912772212, Int.negSucc 4406546066166, Int.ofNat 9171561827303,
    Int.negSucc 12484766813992, Int.ofNat 13159706365409, Int.negSucc 11266382887709, Int.ofNat 6849684552122, Int.negSucc 1227185528871, Int.negSucc 4206899851361, Int.ofNat 7864478382585, Int.negSucc 8649189626320,
    Int.ofNat 6649291150651, Int.negSucc 2592206572434, Int.negSucc 1627390377240, Int.ofNat 4546823296267, Int.negSucc 4967165629904, Int.ofNat 3111141508870, Int.negSucc 43809756881, Int.negSucc 2515675695828,
    Int.ofNat 3370082810750, Int.negSucc 2098823867474, Int.negSucc 307079676944, Int.ofNat 2378207957267, Int.negSucc 2954981751624, Int.ofNat 1452339155948, Int.ofNat 723212977201, Int.negSucc 2551494152509,
    Int.ofNat 2647518143093, Int.negSucc 918233592569, Int.negSucc 998896004391, Int.ofNat 2400821560680, Int.negSucc 1987172054302, Int.ofNat 333741703465, Int.ofNat 1140720447181, Int.negSucc 1887093874512,
    Int.ofNat 1221967981957, Int.ofNat 56430545280, Int.negSucc 1195634798963, Int.ofNat 1489057788075, Int.negSucc 477513349400, Int.negSucc 543771642355, Int.ofNat 1224834316934, Int.negSucc 934074186248,
    Int.negSucc 588251987233, Int.ofNat 1010447784339, Int.negSucc 131536619693, Int.negSucc 135400729417, Int.ofNat 186196164938, Int.negSucc 351799555798, Int.ofNat 111586565280, Int.ofNat 279204903023,
    Int.negSucc 73224550438, Int.negSucc 42682456569, Int.negSucc 72548376634, Int.negSucc 71704542517, Int.negSucc 14365632686, Int.negSucc 12069101572, Int.negSucc 770211549, Int.negSucc 533521556,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7524567056955, Int.ofNat 14919924908373, Int.negSucc 14740405123449, Int.ofNat 14234195986493, Int.negSucc 13547811176293, Int.ofNat 12355320529618, Int.negSucc 10776826645358, Int.ofNat 8501131817660,
    Int.negSucc 5704757974678, Int.ofNat 2219510402806, Int.ofNat 1597739057366, Int.negSucc 5624727485851, Int.ofNat 9258745642264, Int.negSucc 12086527861538, Int.ofNat 13449661076631, Int.negSucc 12990841250922,
    Int.ofNat 10518751824145, Int.negSucc 6320447034209, Int.ofNat 1111399660513, Int.ofNat 4014797343922, Int.negSucc 7869441312338, Int.ofNat 9437882730380, Int.negSucc 8399365207227, Int.ofNat 5060512929817,
    Int.negSucc 658771036960, Int.negSucc 3357424852093, Int.ofNat 5606284650306, Int.negSucc 5324414767264, Int.ofNat 3052346304115, Int.ofNat 363647006125, Int.negSucc 2932297478654, Int.ofNat 3873108434409,
    Int.negSucc 2601111751411, Int.negSucc 12224606969, Int.ofNat 2290785701253, Int.negSucc 3371107523521, Int.ofNat 2163381477157, Int.ofNat 107143978286, Int.negSucc 2303977024262, Int.ofNat 3149384164851,
    Int.negSucc 1861227644637, Int.negSucc 300252712682, Int.ofNat 2309434092669, Int.negSucc 2712297726370, Int.ofNat 1391003212231, Int.ofNat 726129902762, Int.negSucc 2253442890425, Int.ofNat 2003694044201,
    Int.negSucc 614567574849, Int.negSucc 1282728783378, Int.ofNat 2055188586667, Int.negSucc 826958576245, Int.negSucc 501332227716, Int.ofNat 1253356700491, Int.negSucc 969526537134, Int.negSucc 230854746122,
    Int.ofNat 588570235382, Int.negSucc 432134400461, Int.ofNat 440313102833, Int.ofNat 227239736885, Int.negSucc 657886995438, Int.ofNat 147761353585, Int.ofNat 289049909796, Int.negSucc 45197551184,
    Int.ofNat 36656409465, Int.negSucc 90497945269, Int.negSucc 94986665119, Int.negSucc 23121638961, Int.negSucc 21557512463, Int.negSucc 1490552877, Int.negSucc 1147879711, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 631209720681, Int.negSucc 1051552407890, Int.ofNat 506474162848, Int.ofNat 454906957383, Int.negSucc 1738507631120, Int.ofNat 3388705802944, Int.negSucc 5275732104008, Int.ofNat 7345926097255,
    Int.negSucc 9397924509174, Int.ofNat 11222756281497, Int.negSucc 12559666882765, Int.ofNat 13062383485621, Int.negSucc 12553344905326, Int.ofNat 10719815447800, Int.negSucc 7760368575369, Int.ofNat 3671487059406,
    Int.ofNat 732293267998, Int.negSucc 5059527883090, Int.ofNat 8117526911544, Int.negSucc 9558364964943, Int.ofNat 8692128829870, Int.negSucc 5928311398485, Int.ofNat 1880201173048, Int.ofNat 2318453417644,
    Int.negSucc 5209395649395, Int.ofNat 6247471869356, Int.negSucc 4724881639064, Int.ofNat 1832298708905, Int.ofNat 1669803459299, Int.negSucc 3960784330394, Int.ofNat 4235678429995, Int.negSucc 2528395073803,
    Int.negSucc 528327680700, Int.ofNat 2976757452081, Int.negSucc 3930832737498, Int.ofNat 2596860154282, Int.ofNat 129177608228, Int.negSucc 2707289620157, Int.ofNat 3717878437223, Int.negSucc 2496469813906,
    Int.negSucc 111528809017, Int.ofNat 2620172355925, Int.negSucc 3217477674688, Int.ofNat 1958773421847, Int.ofNat 556943632979, Int.negSucc 2537833795750, Int.ofNat 2322762925062, Int.negSucc 896190204054,
    Int.negSucc 1075109766778, Int.ofNat 2053466066995, Int.negSucc 1073022484814, Int.negSucc 132841412052, Int.ofNat 932230466349, Int.negSucc 965070465215, Int.ofNat 392498588252, Int.ofNat 21459880684,
    Int.negSucc 789463022095, Int.ofNat 1005592755183, Int.ofNat 236107304770, Int.negSucc 812055281783, Int.ofNat 190787895648, Int.ofNat 163354737463, Int.negSucc 9674758135, Int.ofNat 159046354113,
    Int.negSucc 104432375798, Int.negSucc 111084745640, Int.negSucc 35180371940, Int.negSucc 36393089999, Int.negSucc 2750884299, Int.negSucc 2363281759, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5612483779877, Int.negSucc 11392259886628, Int.ofNat 11516837515335, Int.negSucc 11933048179441, Int.ofNat 12199684903031, Int.negSucc 12622740793913, Int.ofNat 12679045060492, Int.negSucc 12664502469306,
    Int.ofNat 11987841125187, Int.negSucc 10980967848792, Int.ofNat 9069117503346, Int.negSucc 6709829237509, Int.ofNat 3509605019399, Int.negSucc 139920911354, Int.negSucc 3452385259299, Int.ofNat 6443621585587,
    Int.negSucc 8585403806492, Int.ofNat 9276774847694, Int.negSucc 8322236275873, Int.ofNat 5913263542861, Int.negSucc 2306568363801, Int.negSucc 1351033540444, Int.ofNat 4513563364222, Int.negSucc 5897820461502,
    Int.ofNat 5518778990527, Int.negSucc 3229529611815, Int.ofNat 93895105328, Int.ofNat 2794876417016, Int.negSucc 4329085316978, Int.ofNat 3810685056207, Int.negSucc 1632510986508, Int.negSucc 1294013832324,
    Int.ofNat 3483845632736, Int.negSucc 3907732172186, Int.ofNat 2252202321602, Int.ofNat 466126938062, Int.negSucc 3036530447145, Int.ofNat 3774080843500, Int.negSucc 2456973032135, Int.negSucc 65843541368,
    Int.ofNat 2656846836356, Int.negSucc 3208959193689, Int.ofNat 2065924165860, Int.ofNat 184888738545, Int.negSucc 2253334022145, Int.ofNat 2337767027029, Int.negSucc 1234207412468, Int.negSucc 439135828219,
    Int.ofNat 1635336683212, Int.negSucc 1480231744261, Int.ofNat 659243224312, Int.ofNat 556193944809, Int.negSucc 1167034539265, Int.ofNat 1016527979536, Int.negSucc 386522017450, Int.negSucc 1025178349046,
    Int.ofNat 1303826893258, Int.ofNat 134616179448, Int.negSucc 680365007810, Int.ofNat 261994255839, Int.negSucc 120945825415, Int.ofNat 26578574037, Int.ofNat 305105658083, Int.negSucc 111392331587,
    Int.negSucc 107442524486, Int.negSucc 50574876543, Int.negSucc 57925613581, Int.negSucc 4841694573, Int.negSucc 4659041183, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5255283440179, Int.ofNat 10357681274036, Int.negSucc 10145542683306, Int.ofNat 9600808573246, Int.negSucc 8928370207051, Int.ofNat 7860905876048, Int.negSucc 6564885807009, Int.ofNat 4835976472514,
    Int.negSucc 2827647706140, Int.ofNat 479677343075, Int.ofNat 2026900027024, Int.negSucc 4533152460276, Int.ofNat 6815736949358, Int.negSucc 8506210355715, Int.ofNat 9423671130663, Int.negSucc 9174388015210,
    Int.ofNat 7834709064451, Int.negSucc 5313506087728, Int.ofNat 2139475122275, Int.ofNat 1286125571364, Int.negSucc 4138602659805, Int.ofNat 5848192186860, Int.negSucc 5934596140708, Int.ofNat 4413599252884,
    Int.negSucc 1707221143690, Int.negSucc 1250312466966, Int.ofNat 3587013121739, Int.negSucc 4295547374671, Int.ofNat 3359095663030, Int.negSucc 959098269059, Int.negSucc 1736528867202, Int.ofNat 3520307423525,
    Int.negSucc 3786172336560, Int.ofNat 1985720337205, Int.ofNat 487641199624, Int.negSucc 2887310326985, Int.ofNat 3719456259482, Int.negSucc 2496943984258, Int.ofNat 320628949632, Int.ofNat 2231872988775,
    Int.negSucc 3187839424052, Int.ofNat 2419942245684, Int.negSucc 519567516115, Int.negSucc 1670557891801, Int.ofNat 2537004759982, Int.negSucc 1977347798042, Int.ofNat 283320413920, Int.ofNat 1347606902785,
    Int.negSucc 2038185601462, Int.ofNat 1515367183133, Int.ofNat 343188801699, Int.negSucc 1504105245123, Int.ofNat 1381328383232, Int.negSucc 529598735733, Int.negSucc 968304123967, Int.ofNat 1222260118960,
    Int.negSucc 140917621269, Int.negSucc 237398337464, Int.ofNat 372526028680, Int.negSucc 522103871271, Int.ofNat 61406066087, Int.ofNat 431228904893, Int.negSucc 110430644197, Int.negSucc 68188099698,
    Int.negSucc 68680497394, Int.negSucc 86597139986, Int.negSucc 8125604922, Int.negSucc 8800411124, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 579117651796, Int.ofNat 1284874364668, Int.negSucc 1675522077730, Int.ofNat 2305121093713, Int.negSucc 3174338521052, Int.ofNat 4223061675527, Int.negSucc 5433297232013, Int.ofNat 6677291455047,
    Int.negSucc 7909392577933, Int.ofNat 8908498544727, Int.negSucc 9617217519689, Int.ofNat 9739603627526, Int.negSucc 9278594219558, Int.ofNat 7965477133327, Int.negSucc 5991193798752, Int.ofNat 3287082815684,
    Int.negSucc 320702264316, Int.negSucc 2657954373020, Int.ofNat 5048210367641, Int.negSucc 6405889035372, Int.ofNat 6479569799531, Int.negSucc 5010543877859, Int.ofNat 2616902781245, Int.ofNat 521068347052,
    Int.negSucc 3059998249146, Int.ofNat 4720653368682, Int.negSucc 4558950251000, Int.ofNat 2868456640900, Int.negSucc 220578649820, Int.negSucc 2613539990727, Int.ofNat 4058128151344, Int.negSucc 4078650851009,
    Int.ofNat 2060613689367, Int.ofNat 698377624064, Int.negSucc 3110097979653, Int.ofNat 4170392429857, Int.negSucc 2998689439677, Int.ofNat 621277687359, Int.ofNat 2132320968741, Int.negSucc 3623368467198,
    Int.ofNat 3161597049673, Int.negSucc 1040142765540, Int.negSucc 1504708078336, Int.ofNat 2999701678043, Int.negSucc 2785833247789, Int.ofNat 666823833505, Int.ofNat 1439075939929, Int.negSucc 2423000706030,
    Int.ofNat 1972090301058, Int.ofNat 207437675490, Int.negSucc 1626269125327, Int.ofNat 1447645667545, Int.negSucc 594152868220, Int.negSucc 588153127493, Int.ofNat 883742083251, Int.negSucc 578653151370,
    Int.ofNat 389670548739, Int.ofNat 501539590706, Int.negSucc 926448862944, Int.ofNat 103519333552, Int.ofNat 474887614666, Int.negSucc 103885643694, Int.ofNat 21880449445, Int.negSucc 88168684305,
    Int.negSucc 120865224835, Int.negSucc 12998208419, Int.negSucc 15935879603, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4609715691384, Int.negSucc 9352766074787, Int.ofNat 9317919511942, Int.negSucc 9515904748040, Int.ofNat 9486449614927, Int.negSucc 9587686858577, Int.ofNat 9350373631173, Int.negSucc 9081124146078,
    Int.ofNat 8343374476694, Int.negSucc 7392172865387, Int.ofNat 5908357580911, Int.negSucc 4109454606301, Int.ofNat 1918851395848, Int.ofNat 472564441021, Int.negSucc 2788361339163, Int.ofNat 4911919785315,
    Int.negSucc 6234036288358, Int.ofNat 6877644940517, Int.negSucc 6152233304813, Int.ofNat 4648026449006, Int.negSucc 1992097858094, Int.negSucc 744667905516, Int.ofNat 3420588585379, Int.negSucc 5014578264049,
    Int.ofNat 5200014176356, Int.negSucc 3915163228135, Int.ofNat 1245084283420, Int.ofNat 1593519213758, Int.negSucc 4095328890965, Int.ofNat 4893646852255, Int.negSucc 3956525292319, Int.ofNat 1411711251436,
    Int.ofNat 1732652588694, Int.negSucc 4068888482959, Int.ofNat 4672867192500, Int.negSucc 3143282241238, Int.ofNat 227107290369, Int.ofNat 2757254381984, Int.negSucc 4145080551205, Int.ofNat 3580087804444,
    Int.negSucc 1004682247034, Int.negSucc 1844681775310, Int.ofNat 3296205879279, Int.negSucc 3088330823605, Int.ofNat 750715972862, Int.ofNat 1552235881320, Int.negSucc 2407458325698, Int.ofNat 1995585472729,
    Int.negSucc 111887824060, Int.negSucc 1286721402236, Int.ofNat 1422043236797, Int.negSucc 873487184284, Int.negSucc 43744031438, Int.ofNat 566613179753, Int.negSucc 1063801227672, Int.ofNat 966955362215,
    Int.ofNat 587163946637, Int.negSucc 1180544304117, Int.ofNat 174261793366, Int.ofNat 372842304802, Int.negSucc 97240943504, Int.ofNat 170653761742, Int.negSucc 107303028287, Int.negSucc 155920890028,
    Int.negSucc 19805873463, Int.negSucc 27678106680, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 2915120319623, Int.ofNat 5795236237320, Int.negSucc 5527193250688, Int.ofNat 5183499653824, Int.negSucc 4566029066630, Int.ofNat 3866752079014, Int.negSucc 2837054946490, Int.ofNat 1752178648179,
    Int.negSucc 316325567545, Int.negSucc 1063006655280, Int.ofNat 2707286769122, Int.negSucc 4052383798965, Int.ofNat 5421464801245, Int.negSucc 6140581804226, Int.ofNat 6540383243859, Int.negSucc 6000479064422,
    Int.ofNat 4914457477618, Int.negSucc 2971347358666, Int.ofNat 681123118762, Int.ofNat 1777774131652, Int.negSucc 3870935169827, Int.ofNat 5086543741298, Int.negSucc 5198589309367, Int.ofNat 3911493060270,
    Int.negSucc 1660514934324, Int.negSucc 1160832661588, Int.ofNat 3622056231467, Int.negSucc 4987157270929, Int.ofNat 4704246981662, Int.negSucc 2815792160698, Int.negSucc 171426285645, Int.ofNat 2986689841963,
    Int.negSucc 4785521729579, Int.ofNat 4519418335091, Int.negSucc 2428006399494, Int.negSucc 536729373207, Int.ofNat 3402110069893, Int.negSucc 4228599828924, Int.ofNat 3331225974310, Int.negSucc 774169253089,
    Int.negSucc 2056845933065, Int.ofNat 3209413824140, Int.negSucc 2945998557521, Int.ofNat 947213504581, Int.ofNat 1257414356356, Int.negSucc 2196211668008, Int.ofNat 2030082412014, Int.negSucc 697695203053,
    Int.negSucc 661833619724, Int.ofNat 1544586335514, Int.negSucc 1456782271943, Int.ofNat 416180759325, Int.ofNat 490139914624, Int.negSucc 1422481545715, Int.ofNat 1282298194642, Int.ofNat 544978154383,
    Int.negSucc 1158640576246, Int.ofNat 300606533443, Int.ofNat 89207007578, Int.negSucc 96692262916, Int.ofNat 370842526249, Int.negSucc 124683426846, Int.negSucc 182561014423, Int.negSucc 28716905966,
    Int.negSucc 46130177800, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1088677172699, Int.ofNat 2304363891998, Int.negSucc 2470644068571, Int.ofNat 2876341845112, Int.negSucc 3300452531401, Int.ofNat 3912033046550, Int.negSucc 4487223252558, Int.ofNat 5141693898865,
    Int.negSucc 5654998630645, Int.ofNat 6072383863919, Int.negSucc 6198263612481, Int.ofNat 6017084118792, Int.negSucc 5406157159743, Int.ofNat 4347975087552, Int.negSucc 2859958709262, Int.ofNat 1026241366403,
    Int.ofNat 961551209313, Int.negSucc 2835914740804, Int.ofNat 4325324967712, Int.negSucc 5038228447324, Int.ofNat 4895265537442, Int.negSucc 3639457185110, Int.ofNat 1670913787520, Int.ofNat 841919711162,
    Int.negSucc 3123951773111, Int.ofNat 4618246076773, Int.negSucc 4918590514085, Int.ofNat 3576322760082, Int.negSucc 1361910958795, Int.negSucc 1615413640223, Int.ofNat 3792636120604, Int.negSucc 4782311819689,
    Int.ofNat 4034384204865, Int.negSucc 1575193331014, Int.negSucc 1071842589271, Int.ofNat 3566579532224, Int.negSucc 4149978247032, Int.ofNat 3038229576679, Int.negSucc 794003355124, Int.negSucc 1873619426175,
    Int.ofNat 3143402289098, Int.negSucc 2997201994327, Int.ofNat 1403951669483, Int.ofNat 722559978348, Int.negSucc 2213870206033, Int.ofNat 2452355092538, Int.negSucc 1296585242638, Int.negSucc 221994035333,
    Int.ofNat 1838825301568, Int.negSucc 2099451989369, Int.ofNat 641321816581, Int.ofNat 630995242686, Int.negSucc 1525370288767, Int.ofNat 1282381522952, Int.ofNat 313176932002, Int.negSucc 835617997769,
    Int.ofNat 499328218424, Int.negSucc 357304771195, Int.negSucc 104507172187, Int.ofNat 593900549820, Int.negSucc 140375894378, Int.negSucc 186776395914, Int.negSucc 39558490406, Int.negSucc 73808284481,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3173476183090, Int.negSucc 6361213949026, Int.ofNat 6344043967044, Int.negSucc 6330931026197, Int.ofNat 6257341840393, Int.negSucc 6115843746746, Int.ofNat 5863440603021, Int.negSucc 5433227982592,
    Int.ofNat 4844141501957, Int.negSucc 3960479840922, Int.ofNat 2923078172613, Int.negSucc 1531521226988, Int.ofNat 117948230399, Int.ofNat 1566942486327, Int.negSucc 2962934345750, Int.ofNat 4358020134277,
    Int.negSucc 5035781268691, Int.ofNat 5340945137793, Int.negSucc 4645403906622, Int.ofNat 3380199063444, Int.negSucc 1368778175906, Int.negSucc 933013880959, Int.ofNat 3023396992281, Int.negSucc 4701502867978,
    Int.ofNat 5029492856940, Int.negSucc 4468424032696, Int.ofNat 2363137218769, Int.ofNat 125816241257, Int.negSucc 2792374147431, Int.ofNat 4601534535565, Int.negSucc 4811018546361, Int.ofNat 3703412823590,
    Int.negSucc 1009897478364, Int.negSucc 1686956437473, Int.ofNat 3868606312641, Int.negSucc 4443938441522, Int.ofNat 3163260998800, Int.negSucc 774805679499, Int.negSucc 1903400318148, Int.ofNat 3531749071625,
    Int.negSucc 3500698665459, Int.ofNat 1734278472973, Int.ofNat 565403042501, Int.negSucc 2584966021338, Int.ofNat 3086950832184, Int.negSucc 1570552598488, Int.negSucc 252106350119, Int.ofNat 2088022977751,
    Int.negSucc 2433468705048, Int.ofNat 698171130687, Int.ofNat 737358473772, Int.negSucc 1383813494088, Int.ofNat 1118889131080, Int.negSucc 98379017348, Int.negSucc 321069808856, Int.ofNat 758855913732,
    Int.negSucc 882257306972, Int.negSucc 113773887837, Int.ofNat 789630635626, Int.negSucc 157118323253, Int.negSucc 150690641446, Int.negSucc 51653385900, Int.negSucc 113412729812, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1255333202651, Int.ofNat 2604163988463, Int.negSucc 2251239383211, Int.ofNat 2083929205406, Int.negSucc 1454723169949, Int.ofNat 1012912461654, Int.negSucc 97900143531, Int.negSucc 607310394533,
    Int.ofNat 1754005386591, Int.negSucc 2623067665465, Int.ofNat 3809268043436, Int.negSucc 4588899308247, Int.ofNat 5436490946355, Int.negSucc 5715704030324, Int.ofNat 5725286738622, Int.negSucc 5083725895190,
    Int.ofNat 3898010634552, Int.negSucc 2246020360503, Int.ofNat 73817023216, Int.ofNat 1974742895095, Int.negSucc 4082756762516, Int.ofNat 5231979591201, Int.negSucc 5768797540987, Int.ofNat 4866546063543,
    Int.negSucc 3102482708478, Int.ofNat 468283764670, Int.ofNat 2335536156781, Int.negSucc 4478125068218, Int.ofNat 5591368407550, Int.negSucc 4916182611589, Int.ofNat 2922389688200, Int.ofNat 85420982368,
    Int.negSucc 2975650630060, Int.ofNat 4798653903605, Int.negSucc 4806082114482, Int.ofNat 3089352177521, Int.negSucc 115609438573, Int.negSucc 2675765679567, Int.ofNat 4143462257971, Int.negSucc 3902296806414,
    Int.ofNat 1531391559789, Int.ofNat 1045356494834, Int.negSucc 2986903129309, Int.ofNat 3410871595794, Int.negSucc 1479507096630, Int.negSucc 548594205943, Int.ofNat 2080055360004, Int.negSucc 2334992205365,
    Int.ofNat 800836478868, Int.ofNat 551971976473, Int.negSucc 1158967920796, Int.ofNat 1053305850027, Int.negSucc 590097703099, Int.ofNat 177593228802, Int.ofNat 1030269402307, Int.negSucc 1352859592792,
    Int.negSucc 105457772360, Int.ofNat 894580315125, Int.negSucc 181061798204, Int.negSucc 55310064448, Int.negSucc 63710818736, Int.negSucc 167418791627, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2263179819406, Int.ofNat 4634530561903, Int.negSucc 4699726027568, Int.ofNat 4958790343779, Int.negSucc 5164927087963, Int.ofNat 5493329324188, Int.negSucc 5742975729663, Int.ofNat 5986144908204,
    Int.negSucc 6103693279349, Int.ofNat 6031411732692, Int.negSucc 5775382394416, Int.ofNat 5127869481654, Int.negSucc 4269899502815, Int.ofNat 2891454622483, Int.negSucc 1388092542792, Int.negSucc 557804098772,
    Int.ofNat 2350194847969, Int.negSucc 4205363775092, Int.ofNat 5457381493319, Int.negSucc 6187908679655, Int.ofNat 5933078319458, Int.negSucc 4761908388558, Int.ofNat 2709148153303, Int.negSucc 49269086386,
    Int.negSucc 2657280745353, Int.ofNat 4879628235666, Int.negSucc 6017071660366, Int.ofNat 5657325292504, Int.negSucc 3880299293836, Int.ofNat 998873023916, Int.ofNat 2167480150814, Int.negSucc 4508442888651,
    Int.ofNat 5574422007522, Int.negSucc 4440207607951, Int.ofNat 2066212363920, Int.ofNat 1103621480966, Int.negSucc 3738628433796, Int.ofNat 4389623107911, Int.negSucc 3614513951905, Int.ofNat 934263811870,
    Int.ofNat 1711323331605, Int.negSucc 3091079925795, Int.ofNat 3218011178806, Int.negSucc 1326559387275, Int.negSucc 661629207664, Int.ofNat 1868605669270, Int.negSucc 2076571155997, Int.ofNat 1100563970718,
    Int.ofNat 63738831637, Int.negSucc 1059936085228, Int.ofNat 1271594627562, Int.negSucc 1008613385187, Int.ofNat 456144587959, Int.ofNat 1237689203227, Int.negSucc 1634334352789, Int.negSucc 50824002301,
    Int.ofNat 849484649598, Int.negSucc 221433912590, Int.ofNat 114938734863, Int.negSucc 73835323618, Int.negSucc 237501076495, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2644311988024, Int.negSucc 5297133088661, Int.ofNat 5163445259431, Int.negSucc 5032581084836, Int.ofNat 4735433478603, Int.negSucc 4401384962661, Int.ofNat 3863073075958, Int.negSucc 3234148638287,
    Int.ofNat 2373740383256, Int.negSucc 1382179082472, Int.ofNat 185295581107, Int.ofNat 1123536532622, Int.negSucc 2506033569589, Int.ofNat 3868302024002, Int.negSucc 5040523691544, Int.ofNat 5930587418746,
    Int.negSucc 6297750043201, Int.ofNat 6077186632657, Int.negSucc 5136883041736, Int.ofNat 3481285279009, Int.negSucc 1335915541093, Int.negSucc 1219629242762, Int.ofNat 3487294954179, Int.negSucc 5416299782143,
    Int.ofNat 6129014349634, Int.negSucc 5791520457077, Int.ofNat 4071406442701, Int.negSucc 1383718896276, Int.negSucc 1464591049902, Int.ofNat 4205546789600, Int.negSucc 5314837846284, Int.ofNat 5251944119927,
    Int.negSucc 3277896043341, Int.ofNat 438342761723, Int.ofNat 2222242319702, Int.negSucc 4293007273798, Int.ofNat 4167811194435, Int.negSucc 2854622495627, Int.ofNat 407063374637, Int.ofNat 2027386105503,
    Int.negSucc 3014106175838, Int.ofNat 2895899678528, Int.negSucc 1383438444811, Int.negSucc 435283503818, Int.ofNat 1757365303937, Int.negSucc 2080436129175, Int.ofNat 1522115983042, Int.negSucc 441431997570,
    Int.negSucc 1195746201157, Int.ofNat 1739502172607, Int.negSucc 1225893190763, Int.ofNat 427072356052, Int.ofNat 1309256193621, Int.negSucc 1649345442839, Int.ofNat 79420747059, Int.ofNat 621753300902,
    Int.negSucc 288717047332, Int.ofNat 366627440780, Int.negSucc 79705404998, Int.negSucc 323865104311, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 351363292830, Int.negSucc 677148041954, Int.ofNat 941870728092, Int.negSucc 1155428537678, Int.ofNat 1649965707882, Int.negSucc 2089307274456, Int.ofNat 2776707889835, Int.negSucc 3389896633861,
    Int.ofNat 4168705851546, Int.negSucc 4826264944382, Int.ofNat 5489650217880, Int.negSucc 5954146049507, Int.ofNat 6180406151390, Int.negSucc 6128616534069, Int.ofNat 5559646683392, Int.negSucc 4711187704273,
    Int.ofNat 3164611635607, Int.negSucc 1528046778989, Int.negSucc 701968061950, Int.ofNat 2584468333986, Int.negSucc 4559965676182, Int.ofNat 5653447380538, Int.negSucc 6110733197232, Int.ofNat 5484126739679,
    Int.negSucc 3777009728415, Int.ofNat 1574593534834, Int.ofNat 1331667486055, Int.negSucc 3465772468289, Int.ofNat 5203973520797, Int.negSucc 5262747291533, Int.ofNat 4115364117122, Int.negSucc 1926649162539,
    Int.negSucc 951193373174, Int.ofNat 3015659595297, Int.negSucc 4352037094105, Int.ofNat 3911352759025, Int.negSucc 2259166573625, Int.ofNat 37196762097, Int.ofNat 2121672982013, Int.negSucc 3158567718790,
    Int.ofNat 2928367158221, Int.negSucc 1531908644686, Int.negSucc 227359296920, Int.ofNat 1999884917550, Int.negSucc 2495886229479, Int.ofNat 1807914869403, Int.negSucc 597579669989, Int.negSucc 1494875620161,
    Int.ofNat 2214935457965, Int.negSucc 1215812450690, Int.ofNat 175221988333, Int.ofNat 1216689127980, Int.negSucc 1422520990439, Int.ofNat 301174573095, Int.ofNat 225115679763, Int.negSucc 391439103985,
    Int.ofNat 692172215497, Int.negSucc 78936104672, Int.negSucc 424623136764, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2904876681017, Int.ofNat 5746456678260, Int.negSucc 5897599061606, Int.ofNat 5897619694511, Int.negSucc 6109377130455, Int.ofNat 6095856603058, Int.negSucc 6284827480132, Int.ofNat 6126645149720,
    Int.negSucc 6151490014971, Int.ofNat 5674699141618, Int.negSucc 5355629518865, Int.ofNat 4391647176898, Int.negSucc 3575541819935, Int.ofNat 2065814691175, Int.negSucc 748283462788, Int.negSucc 1108336090336,
    Int.ofNat 2641457475436, Int.negSucc 4285489052901, Int.ofNat 5415163777389, Int.negSucc 6032318989401, Int.ofNat 6027217266048, Int.negSucc 4999976045068, Int.ofNat 3552104765934, Int.negSucc 1127058371928,
    Int.negSucc 1095330430839, Int.ofNat 3496437490757, Int.negSucc 4929407068012, Int.ofNat 5458434196305, Int.negSucc 4782082668602, Int.ofNat 2861115345964, Int.negSucc 501451992687, Int.negSucc 2120261306651,
    Int.ofNat 3888033457896, Int.negSucc 4527632529700, Int.ofNat 3755732281617, Int.negSucc 1844454410406, Int.negSucc 611550710628, Int.ofNat 2590413445967, Int.negSucc 3628927563279, Int.ofNat 3232606509517,
    Int.negSucc 1364460660055, Int.negSucc 530826803225, Int.ofNat 2524366254769, Int.negSucc 3027434805978, Int.ofNat 1741410785330, Int.negSucc 267091147605, Int.negSucc 1763722703377, Int.ofNat 2422141102011,
    Int.negSucc 1074503818049, Int.negSucc 88152086732, Int.ofNat 1002092693847, Int.negSucc 1083472256907, Int.ofNat 603468556041, Int.negSucc 272714513637, Int.negSucc 532334805827, Int.ofNat 1066979206701,
    Int.negSucc 69581343189, Int.negSucc 535394389832, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 2511978622341, Int.negSucc 5175844978950, Int.ofNat 4869516285340, Int.negSucc 4852653721764, Int.ofNat 4367483430773, Int.negSucc 4130192559491, Int.ofNat 3416496623681, Int.negSucc 2887818049757,
    Int.ofNat 1902688454480, Int.negSucc 1033832024241, Int.negSucc 203539085868, Int.ofNat 1371218447721, Int.negSucc 2707679858264, Int.ofNat 3964195805152, Int.negSucc 5059374986200, Int.ofNat 5989801663775,
    Int.negSucc 6353470918366, Int.ofNat 6431206324429, Int.negSucc 5630940262631, Int.ofNat 4506950224249, Int.negSucc 2540272562182, Int.ofNat 453320923192, Int.ofNat 1928121512467, Int.negSucc 3938129163943,
    Int.ofNat 5363952018345, Int.negSucc 5879172570324, Int.ofNat 5230918370836, Int.negSucc 3592172126241, Int.ofNat 1180923287271, Int.ofNat 1477644472053, Int.negSucc 3664077187167, Int.ofNat 4887498669352,
    Int.negSucc 4778058018280, Int.ofNat 3151682647227, Int.negSucc 912034641493, Int.negSucc 1835783253115, Int.ofNat 3590657477110, Int.negSucc 3994225907160, Int.ofNat 3184397220205, Int.negSucc 645950961672,
    Int.negSucc 1407406874487, Int.ofNat 2983988603658, Int.negSucc 3204365754394, Int.ofNat 1343999603472, Int.ofNat 335019276294, Int.negSucc 1845932607297, Int.ofNat 2263423711021, Int.negSucc 961731969666,
    Int.negSucc 154978392509, Int.ofNat 772852552275, Int.negSucc 819019838841, Int.ofNat 942284865264, Int.negSucc 760613800799, Int.negSucc 705171661969, Int.ofNat 1450532030939, Int.negSucc 50670276788,
    Int.negSucc 649308089797, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 660176478274, Int.negSucc 1363355572874, Int.ofNat 1569690555958, Int.negSucc 1852288801701, Int.ofNat 2302978832800, Int.negSucc 2797072038421, Int.ofNat 3457487806587, Int.negSucc 4095872990583,
    Int.ofNat 4871502241797, Int.negSucc 5517241184774, Int.ofNat 6220268059792, Int.negSucc 6644523110934, Int.ofNat 6984843870621, Int.negSucc 6886934328054, Int.ofNat 6531006144161, Int.negSucc 5641499959569,
    Int.ofNat 4377027035287, Int.negSucc 2656830860978, Int.ofNat 641762312083, Int.ofNat 1497682162457, Int.negSucc 3549478863574, Int.ofNat 5204728252880, Int.negSucc 6169788184913, Int.ofNat 6320139955015,
    Int.negSucc 5337555395480, Int.ofNat 3634756634400, Int.negSucc 1047316790666, Int.negSucc 1514160098403, Int.ofNat 3846122786379, Int.negSucc 5275690629878, Int.ofNat 5209306966513, Int.negSucc 4181787525561,
    Int.ofNat 1596333685990, Int.ofNat 892383550298, Int.negSucc 3241906513032, Int.ofNat 4466592920828, Int.negSucc 3732479446225, Int.ofNat 2332482390624, Int.ofNat 403252231480, Int.negSucc 2378290326872,
    Int.ofNat 3090041030529, Int.negSucc 2831234954825, Int.ofNat 853672018534, Int.ofNat 824122947856, Int.negSucc 1756105403228, Int.ofNat 1903549147342, Int.negSucc 993627938162, Int.ofNat 42239273900,
    Int.ofNat 660434092692, Int.negSucc 791400586085, Int.ofNat 1246683631191, Int.negSucc 1112495728996, Int.negSucc 893640819060, Int.ofNat 1792107025374, Int.negSucc 22631175349, Int.negSucc 757526104763,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3580814128356, Int.ofNat 7142122153509, Int.negSucc 7226109509036, Int.ofNat 7253544666907, Int.negSucc 7365744334774, Int.ofNat 7368549833202, Int.negSucc 7417226271471, Int.ofNat 7270662634556,
    Int.negSucc 7111687116070, Int.ofNat 6652063469186, Int.negSucc 6112109077097, Int.ofNat 5183222757266, Int.negSucc 4122284303553, Int.ofNat 2669132721616, Int.negSucc 1090436466043, Int.negSucc 711798750693,
    Int.ofNat 2534676645553, Int.negSucc 4185939828708, Int.ofNat 5658328672861, Int.negSucc 6407297078229, Int.ofNat 6778009936014, Int.negSucc 5989523591821, Int.ofNat 4803306782012, Int.negSucc 2555080827935,
    Int.ofNat 210418394208, Int.ofNat 2312882238343, Int.negSucc 4418741743751, Int.ofNat 5392355869384, Int.negSucc 5654251683921, Int.ofNat 4112525851623, Int.negSucc 2209559396739, Int.negSucc 567290050073,
    Int.ofNat 2892554277163, Int.negSucc 4092845894655, Int.ofNat 4447356247577, Int.negSucc 2801176786787, Int.ofNat 929577011310, Int.ofNat 1336471413339, Int.negSucc 2904880296579, Int.ofNat 2875834272200,
    Int.negSucc 2162910360748, Int.ofNat 497189000249, Int.ofNat 982719246730, Int.negSucc 1673552909566, Int.ofNat 1651728557310, Int.negSucc 1155264420346, Int.ofNat 373588430515, Int.ofNat 759408213271,
    Int.negSucc 1059843813003, Int.ofNat 1437377152594, Int.negSucc 1225439544884, Int.negSucc 1073223794502, Int.ofNat 2040335592351, Int.ofNat 12541445760, Int.negSucc 850284403306, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2482266393291, Int.negSucc 5001661802240, Int.ofNat 4772192950132, Int.negSucc 4599666798455, Int.ofNat 4165123627972, Int.negSucc 3737644037068, Int.ofNat 3068761895954, Int.negSucc 2332183701248,
    Int.ofNat 1414098967971, Int.negSucc 345443428050, Int.negSucc 773202825340, Int.ofNat 2105354613205, Int.negSucc 3255079204084, Int.ofNat 4626592512634, Int.negSucc 5484122047459, Int.ofNat 6492751885926,
    Int.negSucc 6630937919030, Int.ofNat 6784641567390, Int.negSucc 5862650767890, Int.ofNat 4828990938055, Int.negSucc 2905528354415, Int.ofNat 862586659401, Int.ofNat 1350314848298, Int.negSucc 3510305506438,
    Int.ofNat 4789633103269, Int.negSucc 5763526734463, Int.ofNat 5137156862709, Int.negSucc 4132980955155, Int.ofNat 1901840742692, Int.ofNat 403639966161, Int.negSucc 2450652889892, Int.ofNat 4072519900442,
    Int.negSucc 4081876622964, Int.ofNat 3502347575152, Int.negSucc 1617851099554, Int.negSucc 366706169583, Int.ofNat 1944788596149, Int.negSucc 2918274448050, Int.ofNat 2608066994635, Int.negSucc 1622990199678,
    Int.ofNat 269238241510, Int.ofNat 950232877989, Int.negSucc 1791761984301, Int.ofNat 1721911707290, Int.negSucc 1294515354118, Int.ofNat 577631446093, Int.ofNat 1076760176893, Int.negSucc 1545072546024,
    Int.ofNat 1452001651230, Int.negSucc 1053994665547, Int.negSucc 1215960965997, Int.ofNat 2154365056004, Int.ofNat 51466700541, Int.negSucc 918307155570, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1266980954579, Int.negSucc 2380824476416, Int.ofNat 2753109773467, Int.negSucc 2802314407512, Int.ofNat 3387220055204, Int.negSucc 3597563160765, Int.ofNat 4352743760653, Int.negSucc 4646034317697,
    Int.ofNat 5470608045654, Int.negSucc 5715330881159, Int.ofNat 6428192134156, Int.negSucc 6435396584240, Int.ofNat 6777135356438, Int.negSucc 6332831335801, Int.ofNat 6022880673295, Int.negSucc 4979642786420,
    Int.ofNat 3851726013208, Int.negSucc 2273889833702, Int.ofNat 466056311058, Int.ofNat 1242170324870, Int.negSucc 3155046655943, Int.ofNat 4283255715705, Int.negSucc 5403282487257, Int.ofNat 5266365427258,
    Int.negSucc 4859991504942, Int.ofNat 3360861156442, Int.negSucc 1538500456936, Int.negSucc 462024211239, Int.ofNat 2475480968274, Int.negSucc 3550933945193, Int.ofNat 4166093039646, Int.negSucc 3493212446996,
    Int.ofNat 2245727170506, Int.negSucc 511457684126, Int.negSucc 1232552355335, Int.ofNat 2400296063609, Int.negSucc 2801490716454, Int.ofNat 2441338215114, Int.negSucc 1352232928166, Int.negSucc 65685555169,
    Int.ofNat 1089241971098, Int.negSucc 2138819344168, Int.ofNat 2051032905342, Int.negSucc 1207660715792, Int.ofNat 414992198872, Int.ofNat 1519041312005, Int.negSucc 2056835522428, Int.ofNat 1267451453049,
    Int.negSucc 627317042133, Int.negSucc 1296931767086, Int.ofNat 2113510234563, Int.ofNat 89900133920, Int.negSucc 954319200886, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3152543250738, Int.ofNat 6519129813490, Int.negSucc 6326634411763, Int.ofNat 6540985217304, Int.negSucc 6349602225277, Int.ofNat 6499402914484, Int.negSucc 6250533890576, Int.ofNat 6229321923280,
    Int.negSucc 5835159219194, Int.ofNat 5509380591732, Int.negSucc 4875862056648, Int.ofNat 4123989576872, Int.negSucc 3196344435850, Int.ofNat 1980276541180, Int.negSucc 809799059528, Int.negSucc 733536782553,
    Int.ofNat 1926974623767, Int.negSucc 3423063525084, Int.ofNat 4250102534891, Int.negSucc 5139546811217, Int.ofNat 5170393826624, Int.negSucc 4951351644505, Int.ofNat 3986913500309, Int.negSucc 2603041552449,
    Int.ofNat 957843512647, Int.ofNat 925102888092, Int.negSucc 2400224251866, Int.ofNat 3609369849000, Int.negSucc 3973647974989, Int.ofNat 3652539699306, Int.negSucc 2609530788997, Int.ofNat 1084230112912,
    Int.ofNat 612587551431, Int.negSucc 1931996353530, Int.ofNat 2911182838453, Int.negSucc 2854514687243, Int.ofNat 2192434660204, Int.negSucc 1050855230809, Int.negSucc 736897410788, Int.ofNat 1637933012430,
    Int.negSucc 2513287513676, Int.ofNat 2316117032758, Int.negSucc 766376862701, Int.negSucc 182302019828, Int.ofNat 1926339059170, Int.negSucc 2373187456889, Int.ofNat 910021909608, Int.negSucc 41912526812,
    Int.negSucc 1300492133044, Int.ofNat 1922471699103, Int.ofNat 123490791174, Int.negSucc 954319200886, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1926084252981, Int.negSucc 3888662167977, Int.ofNat 3694039795400, Int.negSucc 3576512276984, Int.ofNat 3201163216409, Int.negSucc 2916330301970, Int.ofNat 2329305792422, Int.negSucc 1858781257984,
    Int.ofNat 1043496652804, Int.negSucc 388062090825, Int.negSucc 622595200495, Int.ofNat 1408700802953, Int.negSucc 2492405766546, Int.ofNat 3267827826505, Int.negSucc 4189535419151, Int.ofNat 4717105297633,
    Int.negSucc 5158751748840, Int.ofNat 5156153634711, Int.negSucc 4833976400832, Int.ofNat 4106470097117, Int.negSucc 2968074140228, Int.ofNat 1593957590184, Int.ofNat 3179781650, Int.negSucc 1547939363064,
    Int.ofNat 2860926501412, Int.negSucc 3805353099530, Int.ofNat 4075159970610, Int.negSucc 3769257547355, Int.ofNat 2807997381847, Int.negSucc 1286608034075, Int.negSucc 199859769821, Int.ofNat 1948488019790,
    Int.negSucc 2786447512687, Int.ofNat 3308701083381, Int.negSucc 2859131848810, Int.ofNat 1493011494339, Int.negSucc 285504547893, Int.negSucc 1703696802962, Int.ofNat 2448951289111, Int.negSucc 2593527887621,
    Int.ofNat 2144070572754, Int.negSucc 7520259934, Int.negSucc 1055912663698, Int.ofNat 2137682866002, Int.negSucc 2334180627680, Int.ofNat 448874884705, Int.ofNat 567680210452, Int.negSucc 1224268476973,
    Int.ofNat 1610451824903, Int.ofNat 148586950289, Int.negSucc 918307155570, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3467033272128, Int.negSucc 7085653905646, Int.ofNat 7148269011324, Int.negSucc 7495536876340, Int.ofNat 7744192040223, Int.negSucc 8217898711745, Int.ofNat 8571720957995, Int.negSucc 9040453524296,
    Int.ofNat 9354681853480, Int.negSucc 9616780674334, Int.ofNat 9679632135753, Int.negSucc 9478208080722, Int.ofNat 9037139446803, Int.negSucc 8123316369881, Int.ofNat 6964056734028, Int.negSucc 5224530125262,
    Int.ofNat 3310230971585, Int.negSucc 937277810423, Int.negSucc 1430676640721, Int.ofNat 3818598611949, Int.negSucc 5926206562075, Int.ofNat 7372124889590, Int.negSucc 8259426170796, Int.ofNat 7896623585052,
    Int.negSucc 6854238971690, Int.ofNat 4590096112683, Int.negSucc 1828104780194, Int.negSucc 1178829267738, Int.ofNat 4190214690546, Int.negSucc 5926102447997, Int.ofNat 7059407300454, Int.negSucc 6121428601014,
    Int.ofNat 4229536288332, Int.negSucc 1370127404871, Int.negSucc 2132595534151, Int.ofNat 4204082443795, Int.negSucc 5840151003818, Int.ofNat 5039340848297, Int.negSucc 2762314578823, Int.ofNat 211724089859,
    Int.ofNat 3208975895861, Int.negSucc 4257421378174, Int.ofNat 3947807796950, Int.negSucc 2441552197118, Int.negSucc 740153185990, Int.ofNat 2185876211705, Int.negSucc 2308671888555, Int.ofNat 1873705037197,
    Int.ofNat 162885421735, Int.negSucc 850284403306, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r2_e0_M : List (List Int) := c2_LHA_4_r2_e0_p0 ++ c2_LHA_4_r2_e0_p1 ++ c2_LHA_4_r2_e0_p2 ++ c2_LHA_4_r2_e0_p3 ++ c2_LHA_4_r2_e0_p4 ++ c2_LHA_4_r2_e0_p5 ++ c2_LHA_4_r2_e0_p6
private def c2_LHA_4_r2_e0 : List (List Int) × Nat := (c2_LHA_4_r2_e0_M, 178608007306626944)
private def c2_LHA_4_r2 : List (List (List Int) × Nat) := [c2_LHA_4_r2_e0]

private def c2_LHA_4_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 64880355549250942, Int.negSucc 118119555636710959, Int.ofNat 87318221121450454, Int.negSucc 47848685695154353, Int.ofNat 11939837496713936, Int.ofNat 11441332036073722, Int.negSucc 19546199404190483, Int.ofNat 15634014626215279,
    Int.negSucc 6217419027742993, Int.negSucc 2449890879661960, Int.ofNat 6831140634826107, Int.negSucc 6635664813177023, Int.ofNat 3725640309382814, Int.negSucc 433072653890368, Int.negSucc 1703663486502099, Int.ofNat 2321487641746720,
    Int.negSucc 1887978759796966, Int.ofNat 1101946647433170, Int.negSucc 455067792906826, Int.ofNat 107862724673946, Int.ofNat 5197494948288, Int.negSucc 11743236264978, Int.negSucc 700678365291, Int.ofNat 3692742047080,
    Int.negSucc 492612442630, Int.negSucc 1256780189804, Int.ofNat 460594382589, Int.ofNat 677647272254, Int.negSucc 652017277970, Int.ofNat 13833679770, Int.ofNat 336288258124, Int.negSucc 283737255148,
    Int.ofNat 78300684077, Int.negSucc 104231720432, Int.ofNat 86770988931, Int.negSucc 2906107298, Int.negSucc 208606046737, Int.ofNat 313632074734, Int.negSucc 139842383280, Int.negSucc 90553706455,
    Int.ofNat 334732373354, Int.negSucc 233241713709, Int.ofNat 18245606486, Int.ofNat 231701028101, Int.negSucc 288670277013, Int.ofNat 43489601139, Int.ofNat 154630205548, Int.negSucc 272178617696,
    Int.ofNat 71052129382, Int.ofNat 224007528874, Int.negSucc 185137472713, Int.ofNat 18156527816, Int.ofNat 262027065392, Int.negSucc 156974751074, Int.negSucc 213103292812, Int.ofNat 206822557328,
    Int.ofNat 61789151771, Int.negSucc 259396659150, Int.ofNat 73507677128, Int.ofNat 345336079998, Int.negSucc 48348957827, Int.negSucc 335917587056, Int.negSucc 35732671325, Int.ofNat 285643171895,
    Int.ofNat 168671517321, Int.negSucc 154811680613, Int.negSucc 235175796276, Int.ofNat 11038172813, Int.ofNat 256628023617, Int.ofNat 262043516777, Int.ofNat 97765056703, Int.negSucc 78815447269,
    Int.negSucc 166377036607, Int.negSucc 160708272847, Int.negSucc 114137059727, Int.negSucc 65126755662, Int.negSucc 31377549656, Int.negSucc 13128673760, Int.negSucc 4789411971, Int.negSucc 1566819274
],
  [
    Int.negSucc 94779846621070414, Int.ofNat 170399514188671250, Int.negSucc 120039662127699547, Int.ofNat 56516161190118502, Int.negSucc 595511858616910, Int.negSucc 32973117419006549, Int.ofNat 40466850129547886, Int.negSucc 28527732847662969,
    Int.ofNat 9048228148904647, Int.ofNat 7109887699118785, Int.negSucc 14324629012131186, Int.ofNat 12866706682337268, Int.negSucc 6680385118673987, Int.ofNat 236330458455392, Int.ofNat 3707331115736365, Int.negSucc 4664737318827300,
    Int.ofNat 3662942671615727, Int.negSucc 2077616397173919, Int.ofNat 827331491104182, Int.negSucc 179693356683763, Int.negSucc 18577936244280, Int.ofNat 22250494933339, Int.ofNat 3292089268019, Int.negSucc 7710248945911,
    Int.ofNat 717150381537, Int.ofNat 3147411403394, Int.negSucc 1608567603651, Int.negSucc 389506117020, Int.ofNat 448247557394, Int.ofNat 410675759435, Int.negSucc 546372593043, Int.negSucc 233489978453,
    Int.ofNat 760883169287, Int.negSucc 712995165707, Int.ofNat 58753114997, Int.ofNat 358084173363, Int.negSucc 492933322443, Int.ofNat 350667533555, Int.negSucc 44481536866, Int.negSucc 103496583355,
    Int.ofNat 404682787717, Int.negSucc 292715477906, Int.ofNat 105957624974, Int.ofNat 273018604571, Int.negSucc 491503250926, Int.ofNat 141810781549, Int.ofNat 223158526097, Int.negSucc 526427773127,
    Int.ofNat 206865868211, Int.ofNat 404543753422, Int.negSucc 426237787869, Int.ofNat 117584949667, Int.ofNat 522009077129, Int.negSucc 389326411868, Int.negSucc 350067406218, Int.ofNat 408385645475,
    Int.ofNat 44068859989, Int.negSucc 433926798789, Int.ofNat 157304887961, Int.ofNat 603087477432, Int.negSucc 41963374113, Int.negSucc 644606795165, Int.negSucc 131555064854, Int.ofNat 600044780195,
    Int.ofNat 357857901608, Int.negSucc 347930096708, Int.negSucc 456179903641, Int.ofNat 35412931630, Int.ofNat 500034646214, Int.ofNat 531159612423, Int.ofNat 192758282809, Int.negSucc 162689357195,
    Int.negSucc 330281317225, Int.negSucc 322686871768, Int.negSucc 227119192639, Int.negSucc 129698392856, Int.negSucc 62537321738, Int.negSucc 25987987816, Int.negSucc 9555984377, Int.negSucc 3084926018
],
  [
    Int.ofNat 10491135000736043, Int.negSucc 12314069090436491, Int.negSucc 9517780697208445, Int.ofNat 34184317872237396, Int.negSucc 50509973176748690, Int.ofNat 51902023627775133, Int.negSucc 39008164814646959, Int.ofNat 18483057150404636,
    Int.ofNat 995543457678761, Int.negSucc 12993429942347239, Int.ofNat 15650799852998924, Int.negSucc 11316830677463047, Int.ofNat 4312452554904207, Int.ofNat 1567242389187765, Int.negSucc 4500988126278453, Int.ofNat 4661632194050005,
    Int.negSucc 3300124780098066, Int.ofNat 1701714218701436, Int.negSucc 588801478785942, Int.ofNat 78233374063306, Int.ofNat 42549971152180, Int.negSucc 20841882165588, Int.negSucc 5528331475247, Int.ofNat 7143483675975,
    Int.ofNat 332040330256, Int.negSucc 2775874364440, Int.ofNat 500316074219, Int.ofNat 1590066901664, Int.negSucc 1199463451016, Int.negSucc 109086136081, Int.ofNat 649470196050, Int.negSucc 466491069240,
    Int.ofNat 115413198033, Int.negSucc 251530129296, Int.ofNat 230586314682, Int.negSucc 20458466126, Int.negSucc 435209583577, Int.ofNat 647787831745, Int.negSucc 282315205284, Int.negSucc 182410511990,
    Int.ofNat 667138202343, Int.negSucc 465617007704, Int.ofNat 41290800624, Int.ofNat 449888335625, Int.negSucc 574749481119, Int.ofNat 99039704254, Int.ofNat 293931266061, Int.negSucc 541494026104,
    Int.ofNat 160220316263, Int.ofNat 432630810648, Int.negSucc 373519257535, Int.ofNat 55963342962, Int.ofNat 511293358376, Int.negSucc 328928601209, Int.negSucc 410135668996, Int.ofNat 417981253626,
    Int.ofNat 110146402550, Int.negSucc 515231300665, Int.ofNat 161921614156, Int.ofNat 688048037043, Int.negSucc 115579269172, Int.negSucc 675186255332, Int.negSucc 51365638895, Int.ofNat 580334241500,
    Int.ofNat 321483033880, Int.negSucc 322244607122, Int.negSucc 463760890284, Int.ofNat 35939352493, Int.ofNat 520454321848, Int.ofNat 519785195976, Int.ofNat 185444684677, Int.negSucc 164923782051,
    Int.negSucc 334923647908, Int.negSucc 320021418360, Int.negSucc 225641498866, Int.negSucc 128071581701, Int.negSucc 61394248703, Int.negSucc 25571809866, Int.negSucc 9288023755, Int.negSucc 3024365714
],
  [
    Int.ofNat 74293183659105730, Int.negSucc 145025680090355776, Int.ofNat 133862141256420639, Int.negSucc 114357720551967844, Int.ofNat 87082415628212956, Int.negSucc 55091391957373197, Int.ofNat 23673132897128630, Int.ofNat 1401685656788261,
    Int.negSucc 16185836024042055, Int.ofNat 20088621347248825, Int.negSucc 15810167816012638, Int.ofNat 7819931197602256, Int.negSucc 320538788149862, Int.negSucc 4230928164939878, Int.ofNat 5464075798623957, Int.negSucc 4443221560147786,
    Int.ofNat 2632125311742004, Int.negSucc 1096968503130405, Int.ofNat 235417243303451, Int.ofNat 57485789643685, Int.negSucc 65594205934217, Int.ofNat 12737575622194, Int.ofNat 11235250263806, Int.negSucc 6703852205267,
    Int.negSucc 1840034589030, Int.ofNat 3429918477502, Int.negSucc 683932458911, Int.negSucc 813142865869, Int.ofNat 161624341284, Int.ofNat 738698253031, Int.negSucc 559006766160, Int.negSucc 386156354802,
    Int.ofNat 822223927530, Int.negSucc 659458193942, Int.ofNat 22097454339, Int.ofNat 315662205042, Int.negSucc 419248640851, Int.ofNat 342540692761, Int.negSucc 107393072650, Int.negSucc 29158606766,
    Int.ofNat 385768844904, Int.negSucc 339375609941, Int.ofNat 166551276132, Int.ofNat 243552770607, Int.negSucc 518015821426, Int.ofNat 187662329384, Int.ofNat 196713732197, Int.negSucc 537825723893,
    Int.ofNat 249632613008, Int.ofNat 387250067434, Int.negSucc 445593523822, Int.ofNat 149982463274, Int.ofNat 512564545067, Int.negSucc 426503672845, Int.negSucc 324643330910, Int.ofNat 432428528591,
    Int.ofNat 7507231288, Int.negSucc 434763805288, Int.ofNat 204637214496, Int.ofNat 591601385978, Int.negSucc 91243735214, Int.negSucc 638097666553, Int.negSucc 90903776826, Int.ofNat 608751581191,
    Int.ofNat 331409518842, Int.negSucc 371550878080, Int.negSucc 446489516838, Int.ofNat 65619262623, Int.ofNat 514182511755, Int.ofNat 520895813604, Int.ofNat 173499041053, Int.negSucc 177383864016,
    Int.negSucc 334574144044, Int.negSucc 319590951882, Int.negSucc 221970063092, Int.negSucc 125310432471, Int.negSucc 59852128721, Int.negSucc 24643412809, Int.negSucc 8979575174, Int.negSucc 2874466628
],
  [
    Int.negSucc 113120924454199735, Int.ofNat 213714170242746713, Int.negSucc 178834471523215824, Int.ofNat 129021167950200084, Int.negSucc 74492145630099475, Int.ofNat 25593233653694667, Int.ofNat 9877776414318187, Int.negSucc 28508099555811883,
    Int.ofNat 31638514589261760, Int.negSucc 24176838120761965, Int.ofNat 12396522523510167, Int.negSucc 1668221664241091, Int.negSucc 4990674140913061, Int.ofNat 7136425448422467, Int.negSucc 6097360221735287, Int.ofNat 3764987195280663,
    Int.negSucc 1617739029429283, Int.ofNat 316624620396623, Int.ofNat 169464787151355, Int.negSucc 189087580001645, Int.ofNat 75662835226374, Int.ofNat 1015776296255, Int.negSucc 15734235446865, Int.ofNat 4117923126382,
    Int.ofNat 4164880496268, Int.negSucc 2866674067971, Int.negSucc 909176920805, Int.ofNat 2076016527385, Int.negSucc 751832683552, Int.negSucc 472749691150, Int.ofNat 500210257018, Int.negSucc 152829022673,
    Int.ofNat 26627239271, Int.negSucc 398562033670, Int.ofNat 388758247667, Int.negSucc 47498791492, Int.negSucc 487345369370, Int.ofNat 693761068514, Int.negSucc 280377236391, Int.negSucc 181822819917,
    Int.ofNat 647950282447, Int.negSucc 455608526323, Int.ofNat 58011884359, Int.ofNat 401346991170, Int.negSucc 561291692352, Int.ofNat 136023688900, Int.ofNat 243365495972, Int.negSucc 528437254627,
    Int.ofNat 214837488174, Int.ofNat 382278698246, Int.negSucc 380678279268, Int.ofNat 116064748796, Int.ofNat 468991034887, Int.negSucc 372322293652, Int.negSucc 358103472812, Int.ofNat 427554449061,
    Int.ofNat 68101211791, Int.negSucc 499652274088, Int.ofNat 206119289394, Int.ofNat 674770998289, Int.negSucc 170999416446, Int.negSucc 680620409127, Int.ofNat 8675290622, Int.ofNat 604359215988,
    Int.ofNat 272559718433, Int.negSucc 358575211394, Int.negSucc 441529087353, Int.ofNat 77776354732, Int.ofNat 540202809945, Int.ofNat 505444016244, Int.ofNat 155020673740, Int.negSucc 186182248089,
    Int.negSucc 340685348697, Int.negSucc 315450235878, Int.negSucc 217695062005, Int.negSucc 121623288917, Int.negSucc 57432496318, Int.negSucc 23596950599, Int.negSucc 8459006946, Int.negSucc 2715725856
],
  [
    Int.ofNat 89370893392936649, Int.negSucc 163465484621202400, Int.ofNat 122114285889449379, Int.negSucc 66477177893541740, Int.ofNat 11412834508229293, Int.ofNat 30223606968691200, Int.negSucc 51466226801704821, Int.ofNat 52547949939058566,
    Int.negSucc 39450034836103714, Int.ofNat 20665515757585869, Int.negSucc 3755320288192758, Int.negSucc 6915652839837025, Int.ofNat 10642714310853533, Int.negSucc 9335819011141003, Int.ofNat 5826035175786160, Int.negSucc 2430962895527370,
    Int.ofNat 290407888549132, Int.ofNat 531803621411236, Int.negSucc 535051934658467, Int.ofNat 268436603808623, Int.negSucc 55656052336085, Int.negSucc 23564199076322, Int.ofNat 20378785076138, Int.negSucc 489378176979,
    Int.negSucc 6283518280302, Int.ofNat 2598394868028, Int.ofNat 1349688624192, Int.negSucc 1207320832825, Int.negSucc 630297456710, Int.ofNat 1268532583546, Int.negSucc 431417022905, Int.negSucc 687091101411,
    Int.ofNat 855532738378, Int.negSucc 506050468489, Int.negSucc 27087507796, Int.ofNat 192325093962, Int.negSucc 262666847406, Int.ofNat 341393180351, Int.negSucc 244102568943, Int.ofNat 114560404475,
    Int.ofNat 355222701341, Int.negSucc 432021338345, Int.ofNat 279607200696, Int.ofNat 188241741139, Int.negSucc 564164460051, Int.ofNat 271850456935, Int.ofNat 143512527847, Int.negSucc 551665522547,
    Int.ofNat 328426510826, Int.ofNat 348458687777, Int.negSucc 474546601201, Int.ofNat 210756796824, Int.ofNat 485734032316, Int.negSucc 492730514185, Int.negSucc 270800561975, Int.ofNat 473679415836,
    Int.negSucc 64205047301, Int.negSucc 431319141435, Int.ofNat 297074827955, Int.ofNat 562889349670, Int.negSucc 189762840308, Int.negSucc 617924931575, Int.negSucc 7096373747, Int.ofNat 619076586550,
    Int.ofNat 274469130297, Int.negSucc 414085536889, Int.negSucc 422416802919, Int.ofNat 125722611781, Int.ofNat 539270662033, Int.ofNat 497450361126, Int.ofNat 134570328034, Int.negSucc 205346193505,
    Int.negSucc 341739583737, Int.negSucc 312653098810, Int.negSucc 211569259769, Int.negSucc 116751409293, Int.negSucc 54715647805, Int.negSucc 22116810338, Int.negSucc 7911873827, Int.negSucc 2490210064
],
  [
    Int.negSucc 23314076848346354, Int.ofNat 34611101550600744, Int.negSucc 3161199412082525, Int.negSucc 35919951577549842, Int.ofNat 68657662060854536, Int.negSucc 84554685617640071, Int.ofNat 80290812478765730, Int.negSucc 60028740078305422,
    Int.ofNat 32615110803362616, Int.negSucc 7371253521075570, Int.negSucc 9454441225807187, Int.ofNat 16178873064198925, Int.negSucc 14962848547402556, Int.ofNat 9762844521325830, Int.negSucc 4222546603593463, Int.ofNat 434401854226637,
    Int.ofNat 1188447854824809, Int.negSucc 1288097356468765, Int.ofNat 767859592512692, Int.negSucc 263461055316091, Int.ofNat 6639944207444, Int.ofNat 45985065873515, Int.negSucc 18161617264359, Int.negSucc 6456397524046,
    Int.ofNat 8507232799497, Int.negSucc 812067691466, Int.negSucc 3250729635410, Int.ofNat 2047680280502, Int.ofNat 297547037392, Int.negSucc 831914662198, Int.ofNat 13487843618, Int.ofNat 351362159886,
    Int.ofNat 4226077315, Int.negSucc 679525166756, Int.ofNat 592162124545, Int.negSucc 39641305806, Int.negSucc 557310826750, Int.ofNat 714700204429, Int.negSucc 248608485376, Int.negSucc 161928134281,
    Int.ofNat 575975236606, Int.negSucc 417194705190, Int.ofNat 94776079542, Int.ofNat 295715213786, Int.negSucc 521832090363, Int.ofNat 199836305623, Int.ofNat 145817163203, Int.negSucc 492812352260,
    Int.ofNat 305478863702, Int.ofNat 286286690668, Int.negSucc 384222265771, Int.ofNat 218245155316, Int.ofNat 386473759303, Int.negSucc 438557548328, Int.negSucc 260129763816, Int.ofNat 432088782577,
    Int.negSucc 6822429495, Int.negSucc 457803368040, Int.ofNat 277276861517, Int.ofNat 634798591766, Int.negSucc 258331309847, Int.negSucc 673989489669, Int.ofNat 106754145351, Int.ofNat 633415898053,
    Int.ofNat 187503606621, Int.negSucc 413326429764, Int.negSucc 396694171114, Int.ofNat 147752415747, Int.ofNat 566781857911, Int.ofNat 476951085931, Int.ofNat 104068556462, Int.negSucc 219416785331,
    Int.negSucc 347848317272, Int.negSucc 306634762870, Int.negSucc 204354095354, Int.negSucc 111223520510, Int.negSucc 51228363962, Int.negSucc 20568447720, Int.negSucc 7213845782, Int.negSucc 2260769357
],
  [
    Int.negSucc 43945924828511043, Int.ofNat 93396260477519168, Int.negSucc 106441058714889654, Int.ofNat 118439349896101215, Int.negSucc 120146972890649677, Int.ofNat 106354687777154319, Int.negSucc 78382764423350363, Int.ofNat 43259284195063909,
    Int.negSucc 10292547403364798, Int.negSucc 12996513954605503, Int.ofNat 23548264631847584, Int.negSucc 23032448736911807, Int.ofNat 16065483343565731, Int.negSucc 7661053694321738, Int.ofNat 1259816257127206, Int.ofNat 1948585916191975,
    Int.negSucc 2528680771149547, Int.ofNat 1769116355393377, Int.negSucc 793503071261012, Int.ofNat 163286183920585, Int.ofNat 63272820522218, Int.negSucc 62317849637094, Int.ofNat 10315668703378, Int.ofNat 13564626691764,
    Int.negSucc 8464978874861, Int.negSucc 1527127885531, Int.ofNat 3875678761888, Int.negSucc 552392275348, Int.negSucc 2045882568135, Int.ofNat 1586563326277, Int.ofNat 70653490987, Int.negSucc 1027315616842,
    Int.ofNat 675057376746, Int.negSucc 207357900679, Int.negSucc 16588758896, Int.negSucc 72350335080, Int.negSucc 29460753437, Int.ofNat 380864139124, Int.negSucc 461232621918, Int.ofNat 304137183840,
    Int.ofNat 327867922990, Int.negSucc 559968235137, Int.ofNat 420733999579, Int.ofNat 115005057305, Int.negSucc 611276732357, Int.ofNat 374799011914, Int.ofNat 64047718809, Int.negSucc 547773662458,
    Int.ofNat 426414096586, Int.ofNat 280373137101, Int.negSucc 491544580923, Int.ofNat 289674325786, Int.ofNat 425721150792, Int.negSucc 568992675339, Int.negSucc 184326788815, Int.ofNat 516409325936,
    Int.negSucc 165160678932, Int.negSucc 412925687166, Int.ofNat 426349112436, Int.ofNat 506309080387, Int.negSucc 333843841825, Int.negSucc 570682669843, Int.ofNat 122241606791, Int.ofNat 616869241709,
    Int.ofNat 180465167290, Int.negSucc 465133213550, Int.negSucc 375027711381, Int.ofNat 213822402454, Int.ofNat 568446050665, Int.ofNat 455540473379, Int.ofNat 75725855064, Int.negSucc 243501202224,
    Int.negSucc 349017635495, Int.negSucc 300576231417, Int.negSucc 195836098655, Int.negSucc 104493916798, Int.negSucc 47589202458, Int.negSucc 18712628501, Int.negSucc 6507545894, Int.negSucc 1996787211
]
]

private def c2_LHA_4_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 77029415139538891, Int.negSucc 153309544588010451, Int.ofNat 149238870046208231, Int.negSucc 137687481380991091, Int.ofNat 115254727671726928, Int.negSucc 82229882460513094, Int.ofNat 43518433273736267, Int.negSucc 6976756079615201,
    Int.negSucc 19887245680777055, Int.ofNat 32999524650654697, Int.negSucc 33011710679055326, Int.ofNat 24349824696343554, Int.negSucc 12811366111251830, Int.ofNat 3107784822009431, Int.ofNat 2503308282823615, Int.negSucc 4162013886434219,
    Int.ofNat 3379520730781876, Int.negSucc 1832558308830452, Int.ofNat 597229625447516, Int.ofNat 2116148400346, Int.negSucc 125169011776530, Int.ofNat 58659429676681, Int.ofNat 7576612455811, Int.negSucc 21245225449600,
    Int.ofNat 6834010583412, Int.ofNat 4910873018870, Int.negSucc 4926849590748, Int.ofNat 295303305390, Int.ofNat 1810048938085, Int.negSucc 615049111684, Int.negSucc 988404251423, Int.ofNat 846068038367,
    Int.ofNat 228614723200, Int.negSucc 1056808305747, Int.ofNat 707530429455, Int.ofNat 57881531443, Int.negSucc 585032938918, Int.ofNat 623589698603, Int.negSucc 162977309659, Int.negSucc 83922273411,
    Int.ofNat 398600609797, Int.negSucc 329810422365, Int.ofNat 167085850526, Int.ofNat 105251276573, Int.negSucc 438379884056, Int.ofNat 291128681249, Int.negSucc 10453346984, Int.negSucc 418039541609,
    Int.ofNat 426671894840, Int.ofNat 134123770579, Int.negSucc 372540249395, Int.ofNat 358770880846, Int.ofNat 251229919148, Int.negSucc 515378427409, Int.negSucc 105187839481, Int.ofNat 415174609761,
    Int.negSucc 118083598899, Int.negSucc 368256913783, Int.ofNat 368983403578, Int.ofNat 542911327305, Int.negSucc 366914881814, Int.negSucc 631492229025, Int.ofNat 236084587894, Int.ofNat 649425398297,
    Int.ofNat 64480518361, Int.negSucc 475585397997, Int.negSucc 319279639082, Int.ofNat 244207404798, Int.ofNat 590249673961, Int.ofNat 428204045097, Int.ofNat 33281989987, Int.negSucc 260945330038,
    Int.negSucc 352968739419, Int.negSucc 292096241161, Int.negSucc 185685706080, Int.negSucc 97459628651, Int.negSucc 43361050488, Int.negSucc 16846319903, Int.negSucc 5730159329, Int.negSucc 1733988578
],
  [
    Int.negSucc 65464035162669894, Int.ofNat 126642010173098982, Int.negSucc 113412575485847143, Int.ofNat 90842624224578511, Int.negSucc 60091434108866921, Int.ofNat 25021604864403328, Int.ofNat 8173900770935529, Int.negSucc 32951243870870099,
    Int.ofNat 44991276290076448, Int.negSucc 43931215767805785, Int.ofNat 33299243256831913, Int.negSucc 18757362789007314, Int.ofNat 5668168522959447, Int.ofNat 2763088084075266, Int.negSucc 6021063680212057, Int.ofNat 5555330314317088,
    Int.negSucc 3476735970003969, Int.ofNat 1453015322538710, Int.negSucc 240812599404700, Int.negSucc 173919040023065, Int.ofNat 152845043013239, Int.negSucc 33231846431782, Int.negSucc 27415608206036, Int.ofNat 23163571907708,
    Int.negSucc 756158377422, Int.negSucc 8522220425746, Int.ofNat 4179040495679, Int.ofNat 2129715024925, Int.negSucc 3392650116824, Int.ofNat 939116315389, Int.ofNat 988104942421, Int.negSucc 1051712008672,
    Int.ofNat 69226830859, Int.ofNat 174784769900, Int.ofNat 186932757614, Int.negSucc 504453237546, Int.ofNat 215224146221, Int.ofNat 504619765286, Int.negSucc 726547204999, Int.ofNat 477126311292,
    Int.ofNat 320301903437, Int.negSucc 684582673424, Int.ofNat 538076491574, Int.ofNat 34742110731, Int.negSucc 621282112079, Int.ofNat 459135203859, Int.negSucc 38767641698, Int.negSucc 492582101978,
    Int.ofNat 512270036429, Int.ofNat 173338886513, Int.negSucc 461673974810, Int.ofNat 367139304318, Int.ofNat 310592956695, Int.negSucc 621757597490, Int.negSucc 63576317924, Int.ofNat 533304131926,
    Int.negSucc 279379755788, Int.negSucc 363302636677, Int.ofNat 571123997533, Int.ofNat 408632916134, Int.negSucc 509119978330, Int.negSucc 479351931813, Int.ofNat 293775198365, Int.ofNat 581889975389,
    Int.ofNat 43845882140, Int.negSucc 507286532841, Int.negSucc 292565441577, Int.ofNat 324033180411, Int.ofNat 590658796207, Int.ofNat 388794321034, Int.negSucc 2010356029, Int.negSucc 286827833687,
    Int.negSucc 352547329671, Int.negSucc 281900554206, Int.negSucc 174933901439, Int.negSucc 89319098290, Int.negSucc 39137996083, Int.negSucc 14835172424, Int.negSucc 4961667865, Int.negSucc 1471525877
],
  [
    Int.ofNat 24858396547781954, Int.negSucc 45140067518750677, Int.ofNat 31890678299131127, Int.negSucc 11649949993324016, Int.negSucc 12302561399657289, Int.ofNat 35203058054655872, Int.negSucc 51864332368291130, Int.ofNat 58424343773435369,
    Int.negSucc 53916788606401749, Int.ofNat 40735161428255729, Int.negSucc 23643626293258983, Int.ofNat 7810344624429954, Int.ofNat 3128467843561698, Int.negSucc 8061710900478874, Int.ofNat 8143747601828069, Int.negSucc 5663640668706751,
    Int.ofNat 2782765874976461, Int.negSucc 758622218996246, Int.negSucc 145828758908915, Int.ofNat 280362738849843, Int.negSucc 124607489025192, Int.negSucc 12016437460362, Int.ofNat 45517961979360, Int.negSucc 19479114788182,
    Int.negSucc 6448361332994, Int.ofNat 10587004259562, Int.negSucc 2375966458679, Int.negSucc 3444530529076, Int.ofNat 2504014557672, Int.ofNat 867514391131, Int.negSucc 2228537809200, Int.ofNat 848862872351,
    Int.ofNat 801471312116, Int.negSucc 1301694333560, Int.ofNat 533727994881, Int.ofNat 239555014122, Int.negSucc 439420971954, Int.ofNat 325149637106, Int.negSucc 35228998790, Int.ofNat 112307484279,
    Int.ofNat 72708957103, Int.negSucc 191607140993, Int.ofNat 293521447440, Int.negSucc 182668246122, Int.negSucc 302350123335, Int.ofNat 402806499601, Int.negSucc 222449956441, Int.negSucc 290885283492,
    Int.ofNat 560073310628, Int.negSucc 71779226220, Int.negSucc 332200176510, Int.ofNat 518346304174, Int.ofNat 58511686786, Int.negSucc 580285525194, Int.ofNat 108589255449, Int.ofNat 357401536598,
    Int.negSucc 261901814022, Int.negSucc 208853533560, Int.ofNat 467269435994, Int.ofNat 370185326194, Int.negSucc 476649968205, Int.negSucc 522004146482, Int.ofNat 380338777986, Int.ofNat 625666225744,
    Int.negSucc 92132081744, Int.negSucc 526515683925, Int.negSucc 199442715673, Int.ofNat 360846590559, Int.ofNat 596501456188, Int.ofNat 352552149468, Int.negSucc 54414187106, Int.negSucc 305071161142,
    Int.negSucc 351783261674, Int.negSucc 270400472953, Int.negSucc 162151810773, Int.negSucc 81244691923, Int.negSucc 34586830286, Int.negSucc 12864301689, Int.negSucc 4206514477, Int.negSucc 1213937479
],
  [
    Int.ofNat 17388111129417548, Int.negSucc 37490770940980221, Int.ofNat 44933718856994709, Int.negSucc 55047075720032161, Int.ofNat 64669588374111626, Int.negSucc 70222695974076169, Int.ofNat 68831891917027434, Int.negSucc 59500631504790592,
    Int.ofNat 43718221594143451, Int.negSucc 25059239081116357, Int.ofNat 7852942769865994, Int.ofNat 4458884340546992, Int.negSucc 10474082414298787, Int.ofNat 10982908400068035, Int.negSucc 8181737971257374, Int.ofNat 4482545275676087,
    Int.negSucc 1558938425911770, Int.ofNat 6893702825387, Int.ofNat 414099098052441, Int.negSucc 274129045837590, Int.ofNat 47749850727802, Int.ofNat 57886627909827, Int.negSucc 48580871542771, Int.ofNat 5816854385116,
    Int.ofNat 15744587324715, Int.negSucc 10827234282347, Int.negSucc 1030742600606, Int.ofNat 5614225388274, Int.negSucc 2732769149054, Int.negSucc 1130069103344, Int.ofNat 1690512056895, Int.negSucc 216472150979,
    Int.negSucc 936259602945, Int.ofNat 358957795424, Int.ofNat 699553979391, Int.negSucc 985506935264, Int.ofNat 320004536909, Int.ofNat 719598769893, Int.negSucc 921695813580, Int.ofNat 526078871097,
    Int.ofNat 330275237238, Int.negSucc 721050976777, Int.ofNat 550996278394, Int.negSucc 45465252799, Int.negSucc 533780805801, Int.ofNat 470546665482, Int.negSucc 158169903125, Int.negSucc 342798969398,
    Int.ofNat 540067256848, Int.ofNat 19924323140, Int.negSucc 341178364158, Int.ofNat 412974978016, Int.ofNat 118770317183, Int.negSucc 602935423133, Int.ofNat 84777170756, Int.ofNat 485589400233,
    Int.negSucc 374876896389, Int.negSucc 262619810291, Int.ofNat 689129549250, Int.ofNat 258900184141, Int.negSucc 681350941656, Int.negSucc 329003332033, Int.ofNat 490074384920, Int.ofNat 491417179898,
    Int.negSucc 133719847006, Int.negSucc 515920978650, Int.negSucc 163742626723, Int.ofNat 443531006483, Int.ofNat 590684223877, Int.ofNat 291961792110, Int.negSucc 94868945429, Int.negSucc 328270391447,
    Int.negSucc 347888421222, Int.negSucc 255557234939, Int.negSucc 149530428656, Int.negSucc 72339607976, Int.negSucc 30174641292, Int.negSucc 10926358174, Int.negSucc 3471682220, Int.negSucc 986548278
],
  [
    Int.negSucc 40032548226825303, Int.ofNat 80447639605348844, Int.negSucc 81087915853602394, Int.ofNat 80603508923389078, Int.negSucc 77171176536813108, Int.ofNat 69225699652592392, Int.negSucc 56246265997642636, Int.ofNat 39282852833412524,
    Int.negSucc 20881975413284495, Int.ofNat 4315975289005791, Int.ofNat 7592087176259758, Int.negSucc 13494580230450830, Int.ofNat 13890701196659355, Int.negSucc 10693404205633621, Int.ofNat 6274298649533793, Int.negSucc 2509205029900233,
    Int.ofNat 267302529208395, Int.ofNat 529799317340733, Int.negSucc 468596476551663, Int.ofNat 159246453141096, Int.ofNat 48126478169103, Int.negSucc 85270131240348, Int.ofNat 35228617213963, Int.ofNat 11094063456090,
    Int.negSucc 19996356725960, Int.ofNat 6305921906760, Int.ofNat 5565112904903, Int.negSucc 6058836797397, Int.ofNat 339736103560, Int.ofNat 3298299919160, Int.negSucc 2571101598362, Int.negSucc 123511753930,
    Int.ofNat 1417899761659, Int.negSucc 964046961116, Int.negSucc 45432422164, Int.ofNat 340239168660, Int.ofNat 45565861490, Int.negSucc 194226028241, Int.ofNat 48398079237, Int.ofNat 473485545318,
    Int.negSucc 379784121744, Int.negSucc 42066522838, Int.ofNat 475541630657, Int.negSucc 529906676716, Int.negSucc 129364708456, Int.ofNat 507537978736, Int.negSucc 450947122545, Int.negSucc 112550217704,
    Int.ofNat 664039299083, Int.negSucc 298066883997, Int.negSucc 252141034519, Int.ofNat 649683001962, Int.negSucc 174254352125, Int.negSucc 598300522931, Int.ofNat 358411348926, Int.ofNat 244202296818,
    Int.negSucc 417740497666, Int.ofNat 29597299664, Int.ofNat 547015430328, Int.ofNat 97188557702, Int.negSucc 555828129016, Int.negSucc 315467457170, Int.ofNat 509427970354, Int.ofNat 529825235193,
    Int.negSucc 265467838373, Int.negSucc 538282300607, Int.negSucc 32815768527, Int.ofNat 483387865292, Int.ofNat 568630726425, Int.ofNat 245255999823, Int.negSucc 152432683395, Int.negSucc 344087129869,
    Int.negSucc 339989474681, Int.negSucc 240757778947, Int.negSucc 134838884193, Int.negSucc 63819458601, Int.negSucc 25755678370, Int.negSucc 9060669821, Int.negSucc 2823025806, Int.negSucc 765461515
],
  [
    Int.ofNat 37977997898978424, Int.negSucc 74800164282856870, Int.ofNat 71143939681730056, Int.negSucc 64541765873601956, Int.ofNat 54621272746068196, Int.negSucc 41515963084337848, Int.ofNat 26207764886965189, Int.negSucc 10559272797936888,
    Int.negSucc 3086027079041950, Int.ofNat 12638838771611438, Int.negSucc 17018369453283004, Int.ofNat 16546693779386589, Int.negSucc 12765021690910265, Int.ofNat 7761541037359847, Int.negSucc 3355792016062058, Int.ofNat 537246029484626,
    Int.ofNat 628433718957892, Int.negSucc 683663823819748, Int.ofNat 313121553404909, Int.ofNat 7719131351344, Int.negSucc 117912059440724, Int.ofNat 77284159064929, Int.negSucc 5017126967982, Int.negSucc 28002848752380,
    Int.ofNat 19763969100351, Int.ofNat 35680308373, Int.negSucc 8830562981413, Int.ofNat 5082229289856, Int.ofNat 1367217605023, Int.negSucc 3340443530183, Int.ofNat 854823105172, Int.ofNat 1581363800524,
    Int.negSucc 1714333622156, Int.negSucc 59452685090, Int.ofNat 1381981231149, Int.negSucc 1160834425153, Int.ofNat 115656856017, Int.ofNat 904374849452, Int.negSucc 827821537179, Int.ofNat 343191627889,
    Int.ofNat 303431431967, Int.negSucc 545556346327, Int.ofNat 378831696114, Int.negSucc 133379223379, Int.negSucc 282973045596, Int.ofNat 356382689537, Int.negSucc 281729321860, Int.negSucc 64172437721,
    Int.ofNat 461424523884, Int.negSucc 176702315957, Int.negSucc 96212404824, Int.ofNat 391677764239, Int.negSucc 155826909964, Int.negSucc 460680375406, Int.ofNat 239358501176, Int.ofNat 331761100427,
    Int.negSucc 402466017535, Int.negSucc 94370792281, Int.ofNat 714450560069, Int.ofNat 56612695336, Int.negSucc 789565503431, Int.negSucc 116481290894, Int.ofNat 670549871907, Int.ofNat 328344077865,
    Int.negSucc 334740020861, Int.negSucc 462242837186, Int.ofNat 16240002010, Int.ofNat 550289327875, Int.ofNat 550740153715, Int.ofNat 164049883484, Int.negSucc 194904485162, Int.negSucc 359232352927,
    Int.negSucc 330926470339, Int.negSucc 221493934396, Int.negSucc 121000457477, Int.negSucc 54942980640, Int.negSucc 21558467521, Int.negSucc 7390326744, Int.negSucc 2198301572, Int.negSucc 593244359
],
  [
    Int.negSucc 20328072952864284, Int.ofNat 39137233920580722, Int.negSucc 34632066564332052, Int.ofNat 27353797538764245, Int.negSucc 17821526641036189, Int.ofNat 6995947943540688, Int.ofNat 3714919198858758, Int.negSucc 12673633172892664,
    Int.ofNat 18439511883051221, Int.negSucc 20253003091987334, Int.ofNat 18342785338891686, Int.negSucc 13870423951325526, Int.ofNat 8500040296988741, Int.negSucc 3783668579118223, Int.ofNat 654499895968062, Int.ofNat 749574414071223,
    Int.negSucc 899050248574430, Int.ofNat 484518056862197, Int.negSucc 56325606004170, Int.negSucc 141050043937862, Int.ofNat 127999786327343, Int.negSucc 36160396485363, Int.negSucc 27153853169075, Int.ofNat 33585967968261,
    Int.negSucc 9854494759599, Int.negSucc 9322884012168, Int.ofNat 10851061747057, Int.negSucc 2367959832484, Int.negSucc 4295569064747, Int.ofNat 4157200631548, Int.negSucc 693233505775, Int.negSucc 1666159938413,
    Int.ofNat 1189182590944, Int.ofNat 280174244374, Int.negSucc 759394877843, Int.ofNat 37636369073, Int.ofNat 889741672343, Int.negSucc 735151921571, Int.negSucc 58942981181, Int.ofNat 941694259224,
    Int.negSucc 805778926193, Int.ofNat 37662919260, Int.ofNat 657330927904, Int.negSucc 812207499490, Int.ofNat 35022031129, Int.ofNat 543479856399, Int.negSucc 603664702559, Int.ofNat 91142494837,
    Int.ofNat 667346581534, Int.negSucc 466438217788, Int.negSucc 129455596487, Int.ofNat 671414537982, Int.negSucc 393134677456, Int.negSucc 525613712779, Int.ofNat 580898753301, Int.ofNat 79426713451,
    Int.negSucc 538838902710, Int.ofNat 321859637696, Int.ofNat 570957741320, Int.negSucc 263024021998, Int.negSucc 563655766755, Int.negSucc 785689328, Int.ofNat 579368205602, Int.ofNat 334201315085,
    Int.negSucc 420969534902, Int.negSucc 476992856095, Int.ofNat 172259513887, Int.ofNat 587061089697, Int.ofNat 490533579798, Int.ofNat 106925554067, Int.negSucc 249664654181, Int.negSucc 369004499329,
    Int.negSucc 314382526682, Int.negSucc 203648193525, Int.negSucc 105557573258, Int.negSucc 46654710957, Int.negSucc 17686538572, Int.negSucc 5800577855, Int.negSucc 1706580240, Int.negSucc 426671176
],
  [
    Int.ofNat 962287454528440, Int.negSucc 873241871862504, Int.negSucc 2137292015634378, Int.ofNat 6669977384854752, Int.negSucc 11992904764004738, Int.ofNat 17130707282551480, Int.negSucc 21013992527817670, Int.ofNat 22731982732768481,
    Int.negSucc 21821665619357681, Int.ofNat 18470149746683934, Int.negSucc 13505772895592037, Int.ofNat 8140628183891168, Int.negSucc 3551069318007267, Int.ofNat 484701571065088, Int.ofNat 928799937742176, Int.negSucc 1087702971013363,
    Int.ofNat 630613771878975, Int.negSucc 117375289698971, Int.negSucc 159534097695237, Int.ofNat 181303919526361, Int.negSucc 77379115381440, Int.negSucc 18138213917359, Int.ofNat 47490405823994, Int.negSucc 26283295483587,
    Int.negSucc 3176660823401, Int.ofNat 14362444732050, Int.negSucc 7774879113066, Int.negSucc 2491095643197, Int.ofNat 5888427527617, Int.negSucc 2548092539593, Int.negSucc 1966002340111, Int.ofNat 3040346201874,
    Int.negSucc 1188578485364, Int.negSucc 1063458247919, Int.ofNat 1600218715938, Int.negSucc 585627175532, Int.negSucc 362110984401, Int.ofNat 754705863830, Int.negSucc 235783264834, Int.negSucc 64183843590,
    Int.ofNat 123790091664, Int.negSucc 67933325469, Int.ofNat 11282141585, Int.negSucc 252852594841, Int.ofNat 148377789665, Int.ofNat 107876893641, Int.negSucc 386223088596, Int.ofNat 327518156340,
    Int.ofNat 255740799178, Int.negSucc 388814162061, Int.ofNat 258869203121, Int.ofNat 278366614960, Int.negSucc 478941227656, Int.negSucc 168221404519, Int.ofNat 361035987606, Int.ofNat 51119246254,
    Int.negSucc 307744199078, Int.ofNat 140558950242, Int.ofNat 570483196593, Int.negSucc 177537358576, Int.negSucc 750797079770, Int.ofNat 137144221419, Int.ofNat 767750112325, Int.ofNat 94308556372,
    Int.negSucc 517597004775, Int.negSucc 321836958525, Int.ofNat 237091919106, Int.ofNat 613602861816, Int.ofNat 454765147885, Int.ofNat 11790341178, Int.negSucc 289363052060, Int.negSucc 370977404729,
    Int.negSucc 299127784875, Int.negSucc 181185897138, Int.negSucc 91450502418, Int.negSucc 38622802953, Int.negSucc 14055977802, Int.negSucc 4520271094, Int.negSucc 1235598564, Int.negSucc 313763396
]
]

private def c2_LHA_4_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 10557002308452512, Int.negSucc 21466527847319066, Int.ofNat 22402582704963343, Int.negSucc 23575540710052310, Int.ofNat 24472559275347094, Int.negSucc 24523444083823158, Int.ofNat 23255985395281354, Int.negSucc 20465326499332058,
    Int.ofNat 16335008332669020, Int.negSucc 11440220899706902, Int.ofNat 6600307163592644, Int.negSucc 2617124565228461, Int.ofNat 5504093542213, Int.ofNat 1161315724001325, Int.negSucc 1217685897964202, Int.ofNat 710048045711637,
    Int.negSucc 146260910413455, Int.negSucc 181002569009993, Int.ofNat 230023491607341, Int.negSucc 119334315411276, Int.negSucc 3908593642793, Int.ofNat 58353168203283, Int.negSucc 44371320832076, Int.ofNat 6397657871854,
    Int.ofNat 16941000485179, Int.negSucc 15825618757768, Int.ofNat 2901430506860, Int.ofNat 6009317163439, Int.negSucc 5819809855552, Int.ofNat 646211171405, Int.ofNat 2584636354641, Int.negSucc 1934491019333,
    Int.negSucc 597776508985, Int.ofNat 1868702477707, Int.negSucc 845505751477, Int.negSucc 822099453491, Int.ofNat 1684150647523, Int.negSucc 864176367914, Int.negSucc 422119015853, Int.ofNat 1247641690161,
    Int.negSucc 921447564130, Int.negSucc 19952762524, Int.ofNat 691379916869, Int.negSucc 829861692883, Int.ofNat 135389546828, Int.ofNat 417395839181, Int.negSucc 550608446631, Int.ofNat 269549111364,
    Int.ofNat 483241423771, Int.negSucc 464701348239, Int.ofNat 24802360712, Int.ofNat 486043433437, Int.negSucc 506689120756, Int.negSucc 325580796042, Int.ofNat 669868969712, Int.negSucc 99150932650,
    Int.negSucc 551727448328, Int.ofNat 586561381193, Int.ofNat 496079785536, Int.negSucc 637186849896, Int.negSucc 461690797006, Int.ofNat 387491531376, Int.ofNat 541352810613, Int.ofNat 35380574670,
    Int.negSucc 506922745733, Int.negSucc 312983343735, Int.ofNat 387767269833, Int.ofNat 637483891836, Int.ofNat 353115022491, Int.negSucc 52824008566, Int.negSucc 331082867694, Int.negSucc 371309701998,
    Int.negSucc 274149321911, Int.negSucc 161249916895, Int.negSucc 76703139395, Int.negSucc 31233077380, Int.negSucc 11021340923, Int.negSucc 3308743555, Int.negSucc 910758760, Int.negSucc 204689216
],
  [
    Int.negSucc 12454681852594258, Int.ofNat 24770210447351064, Int.negSucc 24296015821141543, Int.ofNat 23336323373450885, Int.negSucc 21703025376975583, Int.ofNat 19254702379015599, Int.negSucc 15987416184342477, Int.ofNat 12100242724069327,
    Int.negSucc 7997020395419982, Int.ofNat 4205431805339126, Int.negSucc 1225361139589519, Int.negSucc 635016848085034, Int.ofNat 1364342913551033, Int.negSucc 1235364291678834, Int.ofNat 680613294529940, Int.negSucc 112202038235252,
    Int.negSucc 219880123273639, Int.ofNat 273719727956429, Int.negSucc 155334904177145, Int.ofNat 10815785901927, Int.ofNat 65954132250467, Int.negSucc 62160972193708, Int.ofNat 19377199961473, Int.ofNat 15381994148897,
    Int.negSucc 22003628555041, Int.ofNat 8743269650181, Int.ofNat 5376457719710, Int.negSucc 9274846461026, Int.ofNat 4127998375061, Int.ofNat 2097847521413, Int.negSucc 4098332029262, Int.ofNat 1914577775852,
    Int.ofNat 823412713084, Int.negSucc 1596478490467, Int.ofNat 537682594956, Int.ofNat 717867017839, Int.negSucc 655148987197, Int.negSucc 36215533163, Int.ofNat 770457272032, Int.negSucc 458709693238,
    Int.negSucc 300581231448, Int.ofNat 619998353288, Int.negSucc 412226885172, Int.negSucc 410372755344, Int.ofNat 644682794055, Int.negSucc 191514159906, Int.negSucc 427071011810, Int.ofNat 714280523339,
    Int.negSucc 29131340367, Int.negSucc 548707489096, Int.ofNat 614675089257, Int.ofNat 84037695665, Int.negSucc 750960710777, Int.ofNat 231013009907, Int.ofNat 400215341353, Int.negSucc 318122411648,
    Int.negSucc 64333060761, Int.ofNat 404066092975, Int.ofNat 209894458378, Int.negSucc 392866459022, Int.negSucc 489010806161, Int.ofNat 376922771514, Int.ofNat 699546385142, Int.negSucc 175371403170,
    Int.negSucc 615209791154, Int.negSucc 89302237055, Int.ofNat 464828109970, Int.ofNat 599871656663, Int.ofNat 295704152313, Int.negSucc 148013124193, Int.negSucc 361844913277, Int.negSucc 356965666582,
    Int.negSucc 252859636131, Int.negSucc 137775035998, Int.negSucc 63464806682, Int.negSucc 24709584281, Int.negSucc 8192897543, Int.negSucc 2448920898, Int.negSucc 599881177, Int.negSucc 141974979
],
  [
    Int.ofNat 8520360359552908, Int.negSucc 16741046932812352, Int.ofNat 15838726374869568, Int.negSucc 14334061181733927, Int.ofNat 12260747761718469, Int.negSucc 9720967727005321, Int.ofNat 6911324048195099, Int.negSucc 4117519596144348,
    Int.ofNat 1669111540885535, Int.ofNat 143313604838205, Int.negSucc 1158267666855702, Int.ofNat 1403304730908967, Int.negSucc 1087378941869552, Int.ofNat 523305970208639, Int.negSucc 8934584206310, Int.negSucc 274620000880023,
    Int.ofNat 303035020403272, Int.negSucc 171739941133109, Int.ofNat 14310567367012, Int.ofNat 76112838052370, Int.negSucc 79655310849854, Int.ofNat 33550893668148, Int.ofNat 11761918630238, Int.negSucc 27666331479693,
    Int.ofNat 16899376949267, Int.ofNat 1083476454929, Int.negSucc 10126908294516, Int.ofNat 7115628216828, Int.ofNat 378544361411, Int.negSucc 4758599721495, Int.ofNat 3316653101085, Int.ofNat 509187484360,
    Int.negSucc 2801989905502, Int.ofNat 2133265727416, Int.ofNat 255153610138, Int.negSucc 1654911432398, Int.ofNat 1582615327141, Int.negSucc 233609897529, Int.negSucc 794875974041, Int.ofNat 955792635020,
    Int.negSucc 487005539837, Int.negSucc 166840771820, Int.ofNat 384048136227, Int.negSucc 423864353879, Int.ofNat 153819035595, Int.ofNat 59419372563, Int.negSucc 203530015130, Int.ofNat 365141258024,
    Int.ofNat 65039790029, Int.negSucc 208646188809, Int.ofNat 182008175595, Int.ofNat 42062222875, Int.negSucc 417915941210, Int.negSucc 861619989, Int.ofNat 510541659722, Int.negSucc 215105956722,
    Int.negSucc 379333626093, Int.ofNat 685391148152, Int.ofNat 292858016814, Int.negSucc 878584079956, Int.negSucc 236370706136, Int.ofNat 745084842884, Int.ofNat 364024933040, Int.negSucc 320173505763,
    Int.negSucc 466750799761, Int.negSucc 39963719763, Int.ofNat 564002876249, Int.ofNat 598020844034, Int.ofNat 161932715689, Int.negSucc 213293753824, Int.negSucc 380578594541, Int.negSucc 345663155985,
    Int.negSucc 221857357780, Int.negSucc 117389549709, Int.negSucc 50831663189, Int.negSucc 18744678165, Int.negSucc 6100777126, Int.negSucc 1635508983, Int.negSucc 417170485, Int.negSucc 81219114
],
  [
    Int.negSucc 3627273992858915, Int.ofNat 7020403137107186, Int.negSucc 6336891447004167, Int.ofNat 5263594997393998, Int.negSucc 3905503931127224, Int.ofNat 2414365327234891, Int.negSucc 977061502719862, Int.negSucc 212664895707212,
    Int.ofNat 998733411236664, Int.negSucc 1308509016294436, Int.ofNat 1182478984914617, Int.negSucc 766159723769217, Int.ofNat 263431319728880, Int.ofNat 137319992211089, Int.negSucc 327423547484184, Int.ofNat 307101195204728,
    Int.negSucc 161084216949226, Int.ofNat 2513505835719, Int.ofNat 88308005154965, Int.negSucc 92248583523751, Int.ofNat 42885595816009, Int.ofNat 9864942507990, Int.negSucc 33230576606628, Int.ofNat 24903307491633,
    Int.negSucc 3627556736696, Int.negSucc 11182547131952, Int.ofNat 11724835970962, Int.negSucc 3728259331147, Int.negSucc 3629185381514, Int.ofNat 4888961158612, Int.negSucc 1591827409630, Int.negSucc 1738981413248,
    Int.ofNat 2236394433255, Int.negSucc 239404015718, Int.negSucc 1590795528529, Int.ofNat 1726006634135, Int.negSucc 138630101635, Int.negSucc 1271177532596, Int.ofNat 1560023218569, Int.negSucc 456272889528,
    Int.negSucc 836790905379, Int.ofNat 1126976347599, Int.negSucc 613690004466, Int.negSucc 524830513985, Int.ofNat 914528949138, Int.negSucc 365486423458, Int.negSucc 332813992099, Int.ofNat 862727973297,
    Int.negSucc 259049908475, Int.negSucc 549185052612, Int.ofNat 755216929939, Int.negSucc 123916996123, Int.negSucc 810194428528, Int.ofNat 586661970680, Int.ofNat 321453593142, Int.negSucc 644720203291,
    Int.ofNat 275138493194, Int.ofNat 606276352709, Int.negSucc 319063948175, Int.negSucc 511432448771, Int.ofNat 5108056678, Int.ofNat 518090643699, Int.ofNat 407896594663, Int.negSucc 404275064704,
    Int.negSucc 550677165379, Int.ofNat 204830850699, Int.ofNat 639327185548, Int.ofNat 484926997403, Int.ofNat 84222725983, Int.negSucc 289405696961, Int.negSucc 396038605277, Int.negSucc 315577452979,
    Int.negSucc 196203702922, Int.negSucc 95610670741, Int.negSucc 39561961444, Int.negSucc 14074818412, Int.negSucc 4149713595, Int.negSucc 1141937444, Int.negSucc 241640706, Int.negSucc 52765582
],
  [
    Int.ofNat 589263589308499, Int.negSucc 1072012700311453, Int.ofNat 770899487766923, Int.negSucc 327294841020314, Int.negSucc 177274852328850, Int.ofNat 645098412425373, Int.negSucc 979361672461766, Int.ofNat 1109428831470471,
    Int.negSucc 1011982015151248, Int.ofNat 724972753355993, Int.negSucc 339424291989106, Int.negSucc 26992846038683, Int.ofNat 272667267594315, Int.negSucc 348112410910991, Int.ofNat 272736725762492, Int.negSucc 118571908382532,
    Int.negSucc 27185434151306, Int.ofNat 104144442191566, Int.negSucc 100540372022670, Int.ofNat 47289411874584, Int.ofNat 9349098889759, Int.negSucc 36962189952178, Int.ofNat 30736716660137, Int.negSucc 7648636612771,
    Int.negSucc 11183793101706, Int.ofNat 14913333437417, Int.negSucc 6797119777754, Int.negSucc 3189763798189, Int.ofNat 7081532933832, Int.negSucc 4422299289310, Int.negSucc 623400483135, Int.ofNat 3277182342678,
    Int.negSucc 2414944185593, Int.ofNat 31574299036, Int.ofNat 1645667065395, Int.negSucc 1188475113638, Int.ofNat 72164295972, Int.ofNat 827182217686, Int.negSucc 623443607032, Int.negSucc 141579684010,
    Int.ofNat 363709554750, Int.negSucc 203820460976, Int.negSucc 305096795114, Int.ofNat 310372110837, Int.ofNat 143125270512, Int.negSucc 455981534709, Int.ofNat 349203399680, Int.ofNat 345225049772,
    Int.negSucc 496555123413, Int.ofNat 246398707827, Int.ofNat 296814417480, Int.negSucc 563844598178, Int.negSucc 99415415625, Int.ofNat 368333563561, Int.ofNat 65788644897, Int.negSucc 180402380677,
    Int.ofNat 1344496788, Int.ofNat 475167013015, Int.negSucc 22006937104, Int.negSucc 802618907038, Int.ofNat 72724323319, Int.ofNat 903302161284, Int.ofNat 66050431663, Int.negSucc 619756553094,
    Int.negSucc 266507102566, Int.ofNat 301640108032, Int.ofNat 638710778227, Int.ofNat 445244877610, Int.negSucc 57159417553, Int.negSucc 344769570898, Int.negSucc 386009401928, Int.negSucc 292756171391,
    Int.negSucc 163513472219, Int.negSucc 76810467876, Int.negSucc 30036131903, Int.negSucc 9797177100, Int.negSucc 2913520343, Int.negSucc 672586325, Int.negSucc 157380635, Int.negSucc 25007892
],
  [
    Int.ofNat 336002625226206, Int.negSucc 690994906399373, Int.ofNat 739199705236751, Int.negSucc 792066628728372, Int.ofNat 816049747793971, Int.negSucc 778072714487550, Int.ofNat 657690015768537, Int.negSucc 456858858359407,
    Int.ofNat 204980490901685, Int.ofNat 46624336588680, Int.negSucc 239263422135407, Int.ofNat 328780105715578, Int.negSucc 303354554291063, Int.ofNat 190743835768918, Int.negSucc 46493985525621, Int.negSucc 69230724530133,
    Int.ofNat 118790297193722, Int.negSucc 99923447925613, Int.ofNat 42065986482030, Int.ofNat 14999870078234, Int.negSucc 42680822413135, Int.ofNat 36523210393577, Int.negSucc 11920138735021, Int.negSucc 10222054650938,
    Int.ofNat 17132946140503, Int.negSucc 10273875772805, Int.negSucc 1066024143232, Int.ofNat 7135626113454, Int.negSucc 5716933828859, Int.ofNat 237793200136, Int.ofNat 3761097773866, Int.negSucc 3497764161233,
    Int.ofNat 562930720816, Int.ofNat 2358754593225, Int.negSucc 2694357394635, Int.ofNat 1062296587553, Int.ofNat 1049028956108, Int.negSucc 1900402247797, Int.ofNat 1239229894707, Int.ofNat 66421536332,
    Int.negSucc 1007720251165, Int.ofNat 919343423811, Int.negSucc 375366013609, Int.negSucc 400448268399, Int.ofNat 624649238607, Int.negSucc 252852899069, Int.negSucc 39173550046, Int.ofNat 533002150066,
    Int.negSucc 270158904350, Int.negSucc 291626613530, Int.ofNat 453204999866, Int.negSucc 233661762277, Int.negSucc 506268746438, Int.ofNat 667258290167, Int.ofNat 142348571661, Int.negSucc 719187395871,
    Int.ofNat 542404928804, Int.ofNat 620254451768, Int.negSucc 813720765771, Int.negSucc 454779781751, Int.ofNat 601942328877, Int.ofNat 476431390200, Int.negSucc 77787222559, Int.negSucc 489422745938,
    Int.negSucc 277276544435, Int.ofNat 485221696955, Int.ofNat 686701568447, Int.ofNat 270461853625, Int.negSucc 145630610146, Int.negSucc 383300222417, Int.negSucc 381733658157, Int.negSucc 252013412696,
    Int.negSucc 136571729398, Int.negSucc 59168170475, Int.negSucc 21507162350, Int.negSucc 6929048755, Int.negSucc 1752651118, Int.negSucc 439610155, Int.negSucc 75735163, Int.negSucc 15094183
],
  [
    Int.negSucc 191094536623793, Int.ofNat 372737222299105, Int.negSucc 342160946827157, Int.ofNat 286829609915103, Int.negSucc 202994049058509, Int.ofNat 92823716730824, Int.ofNat 34050608495836, Int.negSucc 157719499901746,
    Int.ofNat 253266505769084, Int.negSucc 296246082497718, Int.ofNat 274326168290206, Int.negSucc 192865882372517, Int.ofNat 77947335664229, Int.ofNat 33252377687726, Int.negSucc 105205034663099, Int.ofNat 120275556783219,
    Int.negSucc 84786776656298, Int.ofNat 25306180940363, Int.ofNat 26149836653709, Int.negSucc 48197454798849, Int.ofNat 38552169730357, Int.negSucc 12044277906541, Int.negSucc 12002735644679, Int.ofNat 20636646477040,
    Int.negSucc 14130239050885, Int.ofNat 1323439954785, Int.ofNat 7495670875717, Int.negSucc 8076820041444, Int.ofNat 2913192151738, Int.ofNat 2371039715287, Int.negSucc 3839396031377, Int.ofNat 1668255235380,
    Int.ofNat 1357796394623, Int.negSucc 2400182030245, Int.ofNat 1228552020746, Int.ofNat 974033421436, Int.negSucc 1862213791841, Int.ofNat 1212295324566, Int.ofNat 351656219950, Int.negSucc 1450863677444,
    Int.ofNat 974181569592, Int.ofNat 33189842783, Int.negSucc 1002129318450, Int.ofNat 895677186082, Int.ofNat 175877227859, Int.negSucc 806139879014, Int.ofNat 762339831238, Int.ofNat 224927687185,
    Int.negSucc 902519737873, Int.ofNat 621248986496, Int.ofNat 316438425822, Int.negSucc 1015605503549, Int.ofNat 318420945110, Int.ofNat 616198718568, Int.negSucc 513028334239, Int.ofNat 31824830867,
    Int.ofNat 482712688467, Int.negSucc 70011832089, Int.negSucc 353706768103, Int.negSucc 300890522697, Int.ofNat 357542485804, Int.ofNat 697734298831, Int.negSucc 257731986084, Int.negSucc 704566939029,
    Int.ofNat 68665937505, Int.ofNat 612120926675, Int.ofNat 561090547884, Int.ofNat 189070593792, Int.negSucc 259556672521, Int.negSucc 416707172389, Int.negSucc 344934857555, Int.negSucc 220813379319,
    Int.negSucc 107234838859, Int.negSucc 43835297717, Int.negSucc 15354266099, Int.negSucc 4277228533, Int.negSucc 1150913427, Int.negSucc 215708348, Int.negSucc 45807439, Int.negSucc 5313860
],
  [
    Int.negSucc 61299490530214, Int.ofNat 128791174346668, Int.negSucc 146394625875174, Int.ofNat 173088753610639, Int.negSucc 203795370081865, Int.ofNat 231168477855258, Int.negSucc 245425075186774, Int.ofNat 237114493005335,
    Int.negSucc 199823967611849, Int.ofNat 134453614358384, Int.negSucc 50927883872962, Int.negSucc 32486475542458, Int.ofNat 94698259510056, Int.negSucc 119489656077470, Int.ofNat 103022197272493, Int.negSucc 56391150459666,
    Int.ofNat 1507257680257, Int.ofNat 38741630495963, Int.negSucc 50852958967956, Int.ofNat 36292920060067, Int.negSucc 8784399512237, Int.negSucc 14468470702705, Int.ofNat 22490039021252, Int.negSucc 15371289081282,
    Int.ofNat 1527718237632, Int.ofNat 8652678615311, Int.negSucc 10282504880861, Int.ofNat 4673971083966, Int.ofNat 2106553958179, Int.negSucc 5374473258157, Int.ofNat 3947920313265, Int.negSucc 96189159191,
    Int.negSucc 2473674922531, Int.ofNat 2726317501046, Int.negSucc 757307194832, Int.negSucc 992208709656, Int.ofNat 1489686129059, Int.negSucc 806514569725, Int.negSucc 312611547107, Int.ofNat 590553738081,
    Int.negSucc 338400548137, Int.negSucc 117863603700, Int.ofNat 165508772861, Int.ofNat 109466554251, Int.negSucc 230600107616, Int.ofNat 102020647560, Int.ofNat 404899909814, Int.negSucc 259710640019,
    Int.negSucc 17885652136, Int.ofNat 200937716971, Int.negSucc 296186133395, Int.negSucc 157270993819, Int.ofNat 144162165088, Int.ofNat 303336775482, Int.negSucc 41232840643, Int.negSucc 369538777140,
    Int.ofNat 497583053282, Int.ofNat 352097132090, Int.negSucc 944277737433, Int.negSucc 199355712993, Int.ofNat 1010334071961, Int.ofNat 227148369337, Int.negSucc 585779178901, Int.negSucc 348781156748,
    Int.ofNat 165311505634, Int.ofNat 645592082871, Int.ofNat 551816427231, Int.negSucc 3535946754, Int.negSucc 340411739634, Int.negSucc 408257682027, Int.negSucc 320932582029, Int.negSucc 177895092018,
    Int.negSucc 82747574962, Int.negSucc 31670128107, Int.negSucc 9775271051, Int.negSucc 2825432842, Int.negSucc 578366768, Int.negSucc 130828954, Int.negSucc 16418710, Int.negSucc 2951555
]
]

private def c2_LHA_4_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 89502208071941, Int.negSucc 177553679171866, Int.ofNat 172974405420407, Int.negSucc 163363441696902, Int.ofNat 146798475067571, Int.negSucc 120652498387292, Int.ofNat 84048501837458, Int.negSucc 37698504904143,
    Int.negSucc 13543950972661, Int.ofNat 62120075585559, Int.negSucc 97567165471341, Int.ofNat 111225422162514, Int.negSucc 98404884101486, Int.ofNat 62991617951389, Int.negSucc 16017582044595, Int.negSucc 26402359425303,
    Int.ofNat 50548128496862, Int.negSucc 50239857483975, Int.ofNat 30049593160086, Int.negSucc 2643429962426, Int.negSucc 18297086348945, Int.ofNat 24134713281550, Int.negSucc 16202378356891, Int.ofNat 1969651762288,
    Int.ofNat 8599900841606, Int.negSucc 10775164288738, Int.ofNat 5446980818227, Int.ofNat 1833181615208, Int.negSucc 5687353111000, Int.ofNat 4617390334843, Int.negSucc 295540427539, Int.negSucc 3184198628374,
    Int.ofNat 3841370077584, Int.negSucc 1601723919479, Int.negSucc 1249265960573, Int.ofNat 2714874653190, Int.negSucc 2040088761346, Int.ofNat 205870511889, Int.ofNat 1314110828743, Int.negSucc 1655660076173,
    Int.ofNat 658939559613, Int.ofNat 353111383833, Int.negSucc 981857485871, Int.ofNat 739983859734, Int.ofNat 214834298456, Int.negSucc 548397534770, Int.ofNat 600241762426, Int.ofNat 57876553055,
    Int.negSucc 751078243143, Int.ofNat 514784857777, Int.ofNat 206410492085, Int.negSucc 883957211838, Int.ofNat 539576093731, Int.ofNat 566725610539, Int.negSucc 855759234983, Int.ofNat 297487901792,
    Int.ofNat 798618347909, Int.negSucc 717108329344, Int.negSucc 534931189283, Int.ofNat 491938251893, Int.ofNat 469271063188, Int.ofNat 107222533949, Int.negSucc 447653491374, Int.negSucc 450279435770,
    Int.ofNat 431006058227, Int.ofNat 753551078240, Int.ofNat 325322208774, Int.negSucc 113753510801, Int.negSucc 394696936214, Int.negSucc 410959018622, Int.negSucc 267986336330, Int.negSucc 144112818839,
    Int.negSucc 60698731523, Int.negSucc 20911048005, Int.negSucc 6505182542, Int.negSucc 1460896329, Int.negSucc 352008076, Int.negSucc 47944366, Int.negSucc 9132332, Int.negSucc 584573
],
  [
    Int.negSucc 3686600122988, Int.ofNat 4827621806328, Int.ofNat 3121362217995, Int.negSucc 15789738566723, Int.ofNat 32793984822515, Int.negSucc 52275875638787, Int.ofNat 72020726535006, Int.negSucc 88133209650072,
    Int.ofNat 96602136881102, Int.negSucc 93342157081727, Int.ofNat 76460618549116, Int.negSucc 47229399289055, Int.ofNat 11057556188409, Int.ofNat 23294886904701, Int.negSucc 46642563262127, Int.ofNat 52341038582673,
    Int.negSucc 40266164375587, Int.ofNat 16382483645003, Int.ofNat 8360565550612, Int.negSucc 24164193181618, Int.ofNat 25700005782986, Int.negSucc 15390064388980, Int.ofNat 599293446635, Int.ofNat 10203789230113,
    Int.negSucc 12456301319468, Int.ofNat 7205366491181, Int.ofNat 522996019285, Int.negSucc 5450810342011, Int.ofNat 5297793594639, Int.negSucc 1575810881215, Int.negSucc 2226517754013, Int.ofNat 3535221718774,
    Int.negSucc 1780466910253, Int.negSucc 784437911068, Int.ofNat 2488375130054, Int.negSucc 1885527566945, Int.ofNat 38676863729, Int.ofNat 1394624861237, Int.negSucc 1690928311948, Int.ofNat 360820912429,
    Int.ofNat 842694086364, Int.negSucc 1167880780730, Int.ofNat 494595877721, Int.ofNat 758250560544, Int.negSucc 1005315014801, Int.ofNat 369082458489, Int.ofNat 723492845341, Int.negSucc 1009346367638,
    Int.ofNat 279776425465, Int.ofNat 670965270037, Int.negSucc 1043141067214, Int.ofNat 64351353837, Int.ofNat 815323198852, Int.negSucc 382323575809, Int.negSucc 97283511683, Int.ofNat 332314319910,
    Int.ofNat 12232469281, Int.negSucc 142204192155, Int.negSucc 451084317304, Int.ofNat 162163243236, Int.ofNat 894692108957, Int.negSucc 133776019600, Int.negSucc 825018944852, Int.ofNat 7891400308,
    Int.ofNat 615033480568, Int.ofNat 594331347287, Int.ofNat 242684290920, Int.negSucc 262346145081, Int.negSucc 445477591699, Int.negSucc 361885452252, Int.negSucc 230179217900, Int.negSucc 107803254250,
    Int.negSucc 41825439563, Int.negSucc 14043290003, Int.negSucc 3477907476, Int.negSucc 892948302, Int.negSucc 132468374, Int.negSucc 26713053, Int.negSucc 1846413, Int.negSucc 295475
],
  [
    Int.negSucc 40118097472076, Int.ofNat 80578250791783, Int.negSucc 81379536560341, Int.ofNat 81995647014563, Int.negSucc 81362846774973, Int.ofNat 78121035153188, Int.negSucc 70788772247814, Int.ofNat 58190662660655,
    Int.negSucc 39920715710599, Int.ofNat 17003245903306, Int.ofNat 7879799494523, Int.negSucc 30372304079227, Int.ofNat 45590314568647, Int.negSucc 49431014138896, Int.ofNat 40728497344548, Int.negSucc 22014700900739,
    Int.negSucc 377504680349, Int.ofNat 18756269680829, Int.negSucc 26913696052733, Int.ofNat 23016410507363, Int.negSucc 10580259483167, Int.negSucc 3726561457310, Int.ofNat 12763084451972, Int.negSucc 13561645781857,
    Int.ofNat 7121847049298, Int.ofNat 1269930646186, Int.negSucc 6861160153929, Int.ofNat 7071113285147, Int.negSucc 2993350371307, Int.negSucc 1650941122971, Int.ofNat 4327241021263, Int.negSucc 3372181649709,
    Int.ofNat 775842313077, Int.ofNat 1724342528102, Int.negSucc 2416906046677, Int.ofNat 1268734100701, Int.ofNat 176944611839, Int.negSucc 1125624162197, Int.ofNat 858372167414, Int.negSucc 123228707798,
    Int.negSucc 360767585938, Int.ofNat 261936232305, Int.ofNat 93281166860, Int.negSucc 175632057396, Int.ofNat 86114143662, Int.ofNat 380393455079, Int.negSucc 194326074389, Int.negSucc 99232124536,
    Int.ofNat 80363712343, Int.negSucc 207765427928, Int.negSucc 5495162543, Int.negSucc 7876034876, Int.ofNat 286725766579, Int.ofNat 199169225332, Int.negSucc 570298971581, Int.ofNat 339236621316,
    Int.ofNat 646947599234, Int.negSucc 972243422758, Int.negSucc 412234528572, Int.ofNat 1114941988707, Int.ofNat 309198320418, Int.negSucc 610570325537, Int.negSucc 355820054229, Int.ofNat 108135827836,
    Int.ofNat 652151902727, Int.ofNat 618476314312, Int.negSucc 5267175362, Int.negSucc 369161958487, Int.negSucc 428215623360, Int.negSucc 333967458308, Int.negSucc 176688275558, Int.negSucc 78080527772,
    Int.negSucc 28406980817, Int.negSucc 7805181166, Int.negSucc 2136838377, Int.negSucc 346655144, Int.negSucc 73958950, Int.negSucc 5536719, Int.negSucc 933701, Int.ofNat 0
],
  [
    Int.ofNat 16734452154109, Int.negSucc 32305032659090, Int.ofNat 29201828729666, Int.negSucc 23617638373709, Int.ofNat 15884854168386, Int.negSucc 5661046512651, Int.negSucc 6258011641252, Int.ofNat 19319247758143,
    Int.negSucc 31655472231979, Int.ofNat 41465502663931, Int.negSucc 46229712667179, Int.ofNat 44232909711265, Int.negSucc 34771167728463, Int.ofNat 19096601159329, Int.negSucc 720921386872, Int.negSucc 15835185368242,
    Int.ofNat 25522649251514, Int.negSucc 26109858156600, Int.ofNat 17651830234404, Int.negSucc 4710909811657, Int.negSucc 7590878683937, Int.ofNat 13797552739230, Int.negSucc 12515932539706, Int.ofNat 5489535284750,
    Int.ofNat 2708853215458, Int.negSucc 7481250778024, Int.ofNat 7172817270492, Int.negSucc 2576667717903, Int.negSucc 2485333500772, Int.ofNat 5281227308728, Int.negSucc 4309589596887, Int.ofNat 975380712018,
    Int.ofNat 2345508406898, Int.negSucc 3618140623679, Int.ofNat 2516968766720, Int.negSucc 118209603366, Int.negSucc 1787356921174, Int.ofNat 2101471421384, Int.negSucc 1175890111215, Int.negSucc 456478040074,
    Int.ofNat 1205166550591, Int.negSucc 981462719003, Int.ofNat 238809805194, Int.ofNat 832206685886, Int.negSucc 747670896653, Int.ofNat 194058196550, Int.ofNat 517361063099, Int.negSucc 921015771647,
    Int.ofNat 227440305658, Int.ofNat 698245975209, Int.negSucc 1014469820113, Int.ofNat 217546793971, Int.ofNat 969520135891, Int.negSucc 864620567644, Int.ofNat 4906765447, Int.ofNat 935911799571,
    Int.negSucc 671782594179, Int.negSucc 583867701001, Int.ofNat 523784962657, Int.ofNat 416741220881, Int.ofNat 159908605181, Int.negSucc 386943183177, Int.negSucc 549028442982, Int.ofNat 430055518414,
    Int.ofNat 829102508917, Int.ofNat 318841562600, Int.negSucc 142279251950, Int.negSucc 423885358274, Int.negSucc 433116137895, Int.negSucc 265566876886, Int.negSucc 135664137578, Int.negSucc 53778001118,
    Int.negSucc 16510613876, Int.negSucc 4825394980, Int.negSucc 859921866, Int.negSucc 194012380, Int.negSucc 15782718, Int.negSucc 2801105, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14869098871524, Int.negSucc 30350751346964, Int.ofNat 31880969708086, Int.negSucc 34329134205657, Int.ofNat 37026102772959, Int.negSucc 39623469871131, Int.ofNat 41021453806603, Int.negSucc 40608578048985,
    Int.ofNat 37138108206025, Int.negSucc 30367286293188, Int.ofNat 19879995487016, Int.negSucc 6961691703444, Int.negSucc 6937994093306, Int.ofNat 18756615218940, Int.negSucc 26099015374854, Int.ofNat 26639518200338,
    Int.negSucc 20442354153377, Int.ofNat 9261098730157, Int.ofNat 2999154503572, Int.negSucc 12145290519145, Int.ofNat 15193757599155, Int.negSucc 11691221899000, Int.ofNat 4128237854717, Int.ofNat 3555350166886,
    Int.negSucc 7726332446319, Int.ofNat 6973180453803, Int.negSucc 2651062495235, Int.negSucc 2237584043771, Int.ofNat 4860123172059, Int.negSucc 3958475377637, Int.ofNat 957155601594, Int.ofNat 2334684402252,
    Int.negSucc 3387804658897, Int.ofNat 2284778000748, Int.ofNat 101790254413, Int.negSucc 2089293942825, Int.ofNat 2066648177870, Int.negSucc 909315058337, Int.negSucc 882000205974, Int.ofNat 1622046980519,
    Int.negSucc 850001237850, Int.negSucc 307573781887, Int.ofNat 1297722860681, Int.negSucc 896114583477, Int.negSucc 261700881065, Int.ofNat 1186748593056, Int.negSucc 927601044320, Int.negSucc 214169880954,
    Int.ofNat 1020741422299, Int.negSucc 988514610523, Int.negSucc 203413254610, Int.ofNat 1071423466091, Int.negSucc 350635682383, Int.negSucc 232397798425, Int.ofNat 325966143539, Int.negSucc 55563363784,
    Int.negSucc 14409250124, Int.negSucc 407837135030, Int.negSucc 4402341303, Int.ofNat 993368811324, Int.negSucc 50034361968, Int.negSucc 955365403186, Int.ofNat 26957467754, Int.ofNat 698463226826,
    Int.ofNat 588778521239, Int.ofNat 222671233514, Int.negSucc 309505308318, Int.negSucc 486983103599, Int.negSucc 362447959762, Int.negSucc 218447777095, Int.negSucc 95099616095, Int.negSucc 32903935379,
    Int.negSucc 10283519878, Int.negSucc 2023446911, Int.negSucc 482636645, Int.negSucc 42819309, Int.negSucc 7988338, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15054226541845, Int.ofNat 29820391423386, Int.negSucc 28809103279857, Int.ofNat 27029649609198, Int.negSucc 24170181857354, Int.ofNat 20113592296674, Int.negSucc 14581652048518, Int.ofNat 7696917356977,
    Int.ofNat 385714909969, Int.negSucc 8876800713624, Int.ofNat 16841573973653, Int.negSucc 22795841702948, Int.ofNat 25447714133393, Int.negSucc 23734352220320, Int.ofNat 17562143957076, Int.negSucc 8064337001258,
    Int.negSucc 2607229846240, Int.ofNat 11336045535641, Int.negSucc 15839499836415, Int.ofNat 14520952156695, Int.negSucc 8645494950896, Int.ofNat 383571617172, Int.ofNat 6398102061831, Int.negSucc 9363900189898,
    Int.ofNat 7635226073096, Int.negSucc 2654664825147, Int.negSucc 2406242344606, Int.ofNat 5499157918373, Int.negSucc 4824541972342, Int.ofNat 2050254044689, Int.ofNat 1412149892861, Int.negSucc 3214430483677,
    Int.ofNat 2731691617255, Int.negSucc 976872404162, Int.negSucc 1056135764826, Int.ofNat 1670344494301, Int.negSucc 1123418979047, Int.ofNat 3738910159, Int.ofNat 746135239250, Int.negSucc 590588516019,
    Int.negSucc 45814891545, Int.ofNat 494357623900, Int.negSucc 249257572410, Int.negSucc 95491875444, Int.ofNat 595852568909, Int.negSucc 310525247667, Int.negSucc 262810900002, Int.ofNat 235709045163,
    Int.negSucc 303670565532, Int.ofNat 95522731264, Int.ofNat 128248782147, Int.ofNat 65978439096, Int.ofNat 338666814218, Int.negSucc 536044009542, Int.ofNat 70531282775, Int.ofNat 831351607098,
    Int.negSucc 898465144482, Int.negSucc 597836149544, Int.ofNat 1265104575617, Int.ofNat 355532806846, Int.negSucc 771010157870, Int.negSucc 307715321762, Int.ofNat 184371398127, Int.ofNat 667096616255,
    Int.ofNat 631701973886, Int.negSucc 74678846443, Int.negSucc 442448326859, Int.negSucc 441841764302, Int.negSucc 323827845836, Int.negSucc 156639399047, Int.negSucc 61720194474, Int.negSucc 20677714546,
    Int.negSucc 4518770299, Int.negSucc 1139408604, Int.negSucc 110689164, Int.negSucc 21682632, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1978244400364, Int.ofNat 4359161741598, Int.negSucc 5677394087572, Int.ofNat 7718989620325, Int.negSucc 10526056787169, Int.ofNat 13707965754226, Int.negSucc 17171267284959, Int.ofNat 20180992000618,
    Int.negSucc 22490162024867, Int.ofNat 23053542472952, Int.negSucc 21753308729478, Int.ofNat 17712376631086, Int.negSucc 11636961673227, Int.ofNat 3594131683873, Int.ofNat 4399264786165, Int.negSucc 11288087574622,
    Int.ofNat 14737159345136, Int.negSucc 14305238254295, Int.ofNat 9689078402195, Int.negSucc 2689024585059, Int.negSucc 4344704305974, Int.ofNat 8986515284105, Int.negSucc 9366101675600, Int.ofNat 6106190955009,
    Int.negSucc 421102025237, Int.negSucc 4421876053144, Int.ofNat 6771229461059, Int.negSucc 5489223599127, Int.ofNat 1844646564168, Int.ofNat 2090450698592, Int.negSucc 4365424614619, Int.ofNat 4017151233387,
    Int.negSucc 1718385695977, Int.negSucc 944846546133, Int.ofNat 2537146682356, Int.negSucc 2419771826017, Int.ofNat 898856412324, Int.ofNat 552555836270, Int.negSucc 1474632075812, Int.ofNat 1169118179937,
    Int.negSucc 87804205398, Int.negSucc 517899728829, Int.ofNat 986121509162, Int.negSucc 357977342787, Int.negSucc 473717423906, Int.ofNat 719349626713, Int.negSucc 613467559770, Int.negSucc 277714769406,
    Int.ofNat 1028666936919, Int.negSucc 795885159358, Int.negSucc 251491870799, Int.ofNat 1268825848658, Int.negSucc 744087122271, Int.negSucc 368065236591, Int.ofNat 1108423074999, Int.negSucc 646640052159,
    Int.negSucc 723209280588, Int.ofNat 749592333531, Int.ofNat 399685446482, Int.negSucc 1617801124, Int.negSucc 327670059750, Int.negSucc 530655132102, Int.ofNat 485456516176, Int.ofNat 915217140364,
    Int.ofNat 237747060951, Int.negSucc 252703317756, Int.negSucc 466541606710, Int.negSucc 437248147694, Int.negSucc 239287358097, Int.negSucc 108800837254, Int.negSucc 39207355465, Int.negSucc 9580597684,
    Int.negSucc 2554219471, Int.negSucc 272908885, Int.negSucc 56075773, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10851452740949, Int.negSucc 21855791049993, Int.ofNat 21756207237426, Int.negSucc 21824722169256, Int.ofNat 21384141552851, Int.negSucc 20722381485506, Int.ofNat 19110554930810, Int.negSucc 16778290135407,
    Int.ofNat 13137104974052, Int.negSucc 8563573264185, Int.ofNat 2943949310254, Int.ofNat 2946333891294, Int.negSucc 8515308940852, Int.ofNat 12684058645847, Int.negSucc 14549591266776, Int.ofNat 13578753096047,
    Int.negSucc 9681803347046, Int.ofNat 3902731405031, Int.ofNat 2430576772508, Int.negSucc 7230846785743, Int.ofNat 9197720996106, Int.negSucc 7648575189840, Int.ofNat 3427929555789, Int.ofNat 1647626912268,
    Int.negSucc 5441316307976, Int.ofNat 6412438096980, Int.negSucc 4320101112703, Int.ofNat 586484163349, Int.ofNat 3133813020054, Int.negSucc 4615390456256, Int.ofNat 3811948435219, Int.negSucc 1058014258006,
    Int.negSucc 1786799374999, Int.ofNat 3036459325447, Int.negSucc 2656216031574, Int.ofNat 495938709802, Int.ofNat 1307628374690, Int.negSucc 2031932660661, Int.ofNat 1403826707002, Int.ofNat 396111062012,
    Int.negSucc 1355988505348, Int.ofNat 1377739719309, Int.negSucc 212851268851, Int.negSucc 1135766859580, Int.ofNat 1430055512485, Int.negSucc 473678088909, Int.negSucc 916388647171, Int.ofNat 1358021992394,
    Int.negSucc 728023140104, Int.negSucc 660192052641, Int.ofNat 1439903419693, Int.negSucc 315320961070, Int.negSucc 567886595983, Int.ofNat 541510621736, Int.negSucc 162828278623, Int.negSucc 103253577007,
    Int.negSucc 131344635974, Int.negSucc 81762307545, Int.ofNat 919755005151, Int.ofNat 2057839110, Int.negSucc 1076226207777, Int.ofNat 119338463246, Int.ofNat 889046135365, Int.ofNat 527267512390,
    Int.ofNat 92495197341, Int.negSucc 397906712378, Int.negSucc 527858262226, Int.negSucc 336856493706, Int.negSucc 179818846754, Int.negSucc 70032798022, Int.negSucc 19287389492, Int.negSucc 5439262203,
    Int.negSucc 642363496, Int.negSucc 138320241, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 4033057340394, Int.ofNat 7834747073365, Int.negSucc 7028098271525, Int.ofNat 5734254667215, Int.negSucc 3841577756588, Int.ofNat 1450764268158, Int.ofNat 1457973127127, Int.negSucc 4686421374652,
    Int.ofNat 8030310858148, Int.negSucc 11127711162622, Int.ofNat 13486637890044, Int.negSucc 14695453454442, Int.ofNat 14174235457395, Int.negSucc 11904776652076, Int.ofNat 7728561717877, Int.negSucc 2559967295827,
    Int.negSucc 3008896142996, Int.ofNat 7316418022222, Int.negSucc 9659015189894, Int.ofNat 9040085758340, Int.negSucc 5926752889242, Int.ofNat 1292288290674, Int.ofNat 3329028181519, Int.negSucc 5966678659329,
    Int.ofNat 6287107633932, Int.negSucc 3710719001220, Int.ofNat 324180355706, Int.ofNat 2966203794356, Int.negSucc 4208331042282, Int.ofNat 3294311375414, Int.negSucc 1108211361877, Int.negSucc 1442355356360,
    Int.ofNat 2397768392041, Int.negSucc 2061538701160, Int.ofNat 488124219183, Int.ofNat 1021279763325, Int.negSucc 1384812653873, Int.ofNat 811124176767, Int.ofNat 382879274644, Int.negSucc 1050814181510,
    Int.ofNat 784584350385, Int.ofNat 250528841374, Int.negSucc 854914826046, Int.ofNat 920383407482, Int.negSucc 116344849822, Int.negSucc 876141244245, Int.ofNat 685752255098, Int.negSucc 258546937272,
    Int.negSucc 205517795794, Int.ofNat 617973389642, Int.negSucc 144896625090, Int.ofNat 110232252858, Int.negSucc 223134304808, Int.negSucc 187418700391, Int.ofNat 810095154707, Int.negSucc 659486899822,
    Int.negSucc 755000149670, Int.ofNat 1394906835412, Int.ofNat 415675547776, Int.negSucc 1088222638380, Int.negSucc 215605720277, Int.ofNat 459821995716, Int.ofNat 667620899487, Int.ofNat 536423955050,
    Int.negSucc 214847232473, Int.negSucc 549101329795, Int.negSucc 432619445140, Int.negSucc 277641858517, Int.negSucc 117659147405, Int.negSucc 36866471486, Int.negSucc 11006159107, Int.negSucc 1444658818,
    Int.negSucc 325721857, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5282804778800, Int.ofNat 10522217789745, Int.negSucc 11085180069020, Int.ofNat 11491081602418, Int.negSucc 12371578141830, Int.ofNat 12870336100838, Int.negSucc 13552749766244, Int.ofNat 13472501299997,
    Int.negSucc 13148500017260, Int.ofNat 11647027275683, Int.negSucc 9539825405831, Int.ofNat 6164434175857, Int.negSucc 2307832978587, Int.negSucc 2104394801420, Int.ofNat 6065364820240, Int.negSucc 9036198637208,
    Int.ofNat 10291756188911, Int.negSucc 9253191045663, Int.ofNat 6382764229519, Int.negSucc 1792642253906, Int.negSucc 2630688848418, Int.ofNat 6347891428619, Int.negSucc 7479011496188, Int.ofNat 6396115918636,
    Int.negSucc 3091567456355, Int.negSucc 824324727874, Int.ofNat 3879249309767, Int.negSucc 5126552569055, Int.ofNat 4000051754603, Int.negSucc 1590009343137, Int.negSucc 1098222024226, Int.ofNat 2715521285701,
    Int.negSucc 2702917302854, Int.ofNat 1453128528912, Int.ofNat 143317927441, Int.negSucc 1313443868767, Int.ofNat 1292095344488, Int.negSucc 635912254931, Int.negSucc 153754489321, Int.ofNat 833012939587,
    Int.negSucc 418547574279, Int.ofNat 126156131365, Int.ofNat 359137526235, Int.negSucc 701104059723, Int.ofNat 176713611426, Int.ofNat 145721219221, Int.negSucc 577964667058, Int.ofNat 833302107760,
    Int.negSucc 152614460783, Int.negSucc 705922123537, Int.ofNat 1205121678648, Int.negSucc 388404696662, Int.negSucc 783407374465, Int.ofNat 1233473928646, Int.negSucc 511188812840, Int.negSucc 1012291015981,
    Int.ofNat 1122584292868, Int.ofNat 503893142320, Int.negSucc 465694893305, Int.negSucc 279332547932, Int.negSucc 278225686429, Int.ofNat 573199839469, Int.ofNat 945038786447, Int.ofNat 64505515236,
    Int.negSucc 448309902092, Int.negSucc 498386958878, Int.negSucc 398300588761, Int.negSucc 185494539757, Int.negSucc 66883842116, Int.negSucc 21162927099, Int.negSucc 3106787384, Int.negSucc 732874179,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5048277308828, Int.negSucc 10030150467526, Int.ofNat 9726341555044, Int.negSucc 9233348608620, Int.ofNat 8440754581975, Int.negSucc 7316704885159, Int.ofNat 5824754798224, Int.negSucc 3867646934760,
    Int.ofNat 1597653317743, Int.ofNat 1088474383879, Int.negSucc 3730405037920, Int.ofNat 6377652362287, Int.negSucc 8252340867710, Int.ofNat 9412356736349, Int.negSucc 9028697252932, Int.ofNat 7444058627277,
    Int.negSucc 4308067993197, Int.ofNat 527668880378, Int.ofNat 3449483949724, Int.negSucc 6437975264531, Int.ofNat 7731478140695, Int.negSucc 6890547700671, Int.ofNat 4081953652154, Int.negSucc 242404170953,
    Int.negSucc 3377650908522, Int.ofNat 5612324800562, Int.negSucc 5540213910507, Int.ofNat 3627367555901, Int.negSucc 416933894901, Int.negSucc 2394435199348, Int.ofNat 3787004854083, Int.negSucc 3469899516257,
    Int.ofNat 1372760150533, Int.ofNat 660368715722, Int.negSucc 2267177066951, Int.ofNat 2287730602319, Int.negSucc 910355965695, Int.negSucc 432475811815, Int.ofNat 1735812247468, Int.negSucc 1399257278074,
    Int.ofNat 254855975064, Int.ofNat 907400696345, Int.negSucc 1602173977029, Int.ofNat 873935867147, Int.ofNat 525628762157, Int.negSucc 1513186134951, Int.ofNat 1271745095126, Int.negSucc 13985873157,
    Int.negSucc 1305124261151, Int.ofNat 1644158257120, Int.negSucc 9002538578, Int.negSucc 1189926283650, Int.ofNat 875399814246, Int.negSucc 100409472580, Int.negSucc 526546575883, Int.ofNat 377374742030,
    Int.ofNat 48864978174, Int.ofNat 498540057317, Int.ofNat 14803253884, Int.negSucc 1030489306861, Int.ofNat 269318505519, Int.ofNat 1136633034092, Int.ofNat 370967824461, Int.negSucc 187010357337,
    Int.negSucc 498880069760, Int.negSucc 526322959286, Int.negSucc 273486423762, Int.negSucc 115094280888, Int.negSucc 38663095745, Int.negSucc 6393407655, Int.negSucc 1576789901, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 534475476965, Int.negSucc 1196598226334, Int.ofNat 1606233638019, Int.negSucc 2261409250851, Int.ofNat 3150758087257, Int.negSucc 4233691628351, Int.ofNat 5411521002167, Int.negSucc 6633781689801,
    Int.ofNat 7665292194940, Int.negSucc 8458542146656, Int.ofNat 8645042527115, Int.negSucc 8258125856400, Int.ofNat 6919753831458, Int.negSucc 4900770029869, Int.ofNat 2057755465141, Int.ofNat 990878632233,
    Int.negSucc 3972659349137, Int.ofNat 6148886055105, Int.negSucc 7006845117635, Int.ofNat 6392750252649, Int.negSucc 4056067749557, Int.ofNat 1060266380555, Int.ofNat 2414799725025, Int.negSucc 4575460758828,
    Int.ofNat 5484083307543, Int.negSucc 4252311271797, Int.ofNat 1776536095945, Int.ofNat 996745846471, Int.negSucc 3276835150075, Int.ofNat 3546775000312, Int.negSucc 2655580605820, Int.ofNat 360845653973,
    Int.ofNat 1577179060592, Int.negSucc 2369332683198, Int.ofNat 1970011840198, Int.negSucc 172762825205, Int.negSucc 1224756145131, Int.ofNat 1860355106051, Int.negSucc 1160154438316, Int.negSucc 364873406227,
    Int.ofNat 1564021082082, Int.negSucc 1509011457918, Int.ofNat 448215840628, Int.ofNat 941518610790, Int.negSucc 1748234117536, Int.ofNat 826418704203, Int.ofNat 455055484132, Int.negSucc 1040604081225,
    Int.ofNat 1129905945369, Int.ofNat 80379065147, Int.negSucc 711420433203, Int.ofNat 270992127085, Int.negSucc 150533716648, Int.ofNat 385009423805, Int.negSucc 195695799225, Int.negSucc 732422771021,
    Int.ofNat 1260838434677, Int.ofNat 487679318525, Int.negSucc 1419637251730, Int.negSucc 84404041702, Int.ofNat 955688726610, Int.ofNat 596424691176, Int.ofNat 231921908642, Int.negSucc 403041669694,
    Int.negSucc 631284881054, Int.negSucc 375179550363, Int.negSucc 187652380505, Int.negSucc 67084619279, Int.negSucc 12598391302, Int.negSucc 3246332148, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4460148617738, Int.ofNat 8813811109438, Int.negSucc 8984439921366, Int.ofNat 8911978931759, Int.negSucc 9019812326050, Int.ofNat 8799217258622, Int.negSucc 8570237611694, Int.ofNat 7901695209888,
    Int.negSucc 6983560510914, Int.ofNat 5576831164148, Int.negSucc 3739486997200, Int.ofNat 1588005537571, Int.ofNat 937576830504, Int.negSucc 3226014335182, Int.ofNat 5489305976193, Int.negSucc 6670629825016,
    Int.ofNat 7296810393333, Int.negSucc 6240965488008, Int.ofNat 4556474092964, Int.negSucc 1595273373566, Int.negSucc 1188358447563, Int.ofNat 3755025964686, Int.negSucc 5061741229836, Int.ofNat 4830357657307,
    Int.negSucc 3418325106043, Int.ofNat 846860197164, Int.ofNat 1311055733465, Int.negSucc 2971972501912, Int.ofNat 3041437246029, Int.negSucc 1976214635567, Int.ofNat 338237471471, Int.ofNat 1230236527525,
    Int.negSucc 1719447728003, Int.ofNat 1271437560826, Int.negSucc 188592828371, Int.negSucc 859709044968, Int.ofNat 1146090908892, Int.negSucc 505791484155, Int.negSucc 205472404290, Int.ofNat 1060135779151,
    Int.negSucc 854444098921, Int.ofNat 68154209740, Int.ofNat 382908258815, Int.negSucc 974610247568, Int.ofNat 566062338702, Int.ofNat 115900038913, Int.negSucc 146910091635, Int.ofNat 567535801942,
    Int.negSucc 606933217959, Int.ofNat 377944154484, Int.ofNat 174285180961, Int.negSucc 881142726237, Int.ofNat 1012885338107, Int.negSucc 155531115797, Int.negSucc 1295015143788, Int.ofNat 1396121291697,
    Int.ofNat 766363169010, Int.negSucc 1197898076997, Int.negSucc 256305594347, Int.ofNat 366289619522, Int.ofNat 635818619729, Int.ofNat 741257724651, Int.negSucc 200770473677, Int.negSucc 668358806351,
    Int.negSucc 475190709056, Int.negSucc 289395593375, Int.negSucc 110468512226, Int.negSucc 23786090383, Int.negSucc 6399911950, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2212521820835, Int.negSucc 4146227922221, Int.ofNat 4031332410571, Int.negSucc 3338386024291, Int.ofNat 2803879310033, Int.negSucc 1649573064508, Int.ofNat 671283763336, Int.ofNat 930486634568,
    Int.negSucc 2261222129581, Int.ofNat 4091126773223, Int.negSucc 5423114945069, Int.ofNat 6930752420382, Int.negSucc 7600883632580, Int.ofNat 7976526729023, Int.negSucc 7255584807723, Int.ofNat 5895137734441,
    Int.negSucc 3623173182736, Int.ofNat 884887526871, Int.ofNat 1896275347502, Int.negSucc 4356918663836, Int.ofNat 5696600031910, Int.negSucc 5933196275671, Int.ofNat 4657246874653, Int.negSucc 2467264396394,
    Int.negSucc 158672639364, Int.ofNat 2470372766298, Int.negSucc 3645074618976, Int.ofNat 3603844926513, Int.negSucc 2322919423671, Int.ofNat 408011776050, Int.ofNat 1137089952090, Int.negSucc 2152855671179,
    Int.ofNat 1816211150637, Int.negSucc 859251655789, Int.negSucc 231191493754, Int.ofNat 1282139301441, Int.negSucc 997287480473, Int.ofNat 641471195796, Int.ofNat 314854932516, Int.negSucc 1065035309808,
    Int.ofNat 783220860426, Int.negSucc 478431824318, Int.negSucc 471729790081, Int.ofNat 1210934548257, Int.negSucc 960588517357, Int.ofNat 275818453323, Int.ofNat 857009551927, Int.negSucc 1496081926367,
    Int.ofNat 1079601069274, Int.ofNat 658837736938, Int.negSucc 1696815562359, Int.ofNat 944529239815, Int.ofNat 302831099390, Int.negSucc 1200016643123, Int.ofNat 932373591885, Int.ofNat 535979070698,
    Int.negSucc 429789141821, Int.negSucc 78600399477, Int.negSucc 486043739300, Int.ofNat 447116679108, Int.ofNat 1206221892527, Int.ofNat 80949701157, Int.negSucc 585657017681, Int.negSucc 548718293041,
    Int.negSucc 421084383363, Int.negSucc 172441896254, Int.negSucc 43052424350, Int.negSucc 12088722572, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2692986792163, Int.negSucc 5442579982609, Int.ofNat 5657394257358, Int.negSucc 5971461622920, Int.ofNat 6384124929177, Int.negSucc 6845604459619, Int.ofNat 7274832437003, Int.negSucc 7648505314991,
    Int.ofNat 7784714272107, Int.negSucc 7707210423349, Int.ofNat 7158358241172, Int.negSucc 6242506935189, Int.ofNat 4728941643036, Int.negSucc 2839320675331, Int.ofNat 541623110608, Int.ofNat 1844730829403,
    Int.negSucc 4012129278843, Int.ofNat 5718755018823, Int.negSucc 6379391441140, Int.ofNat 6172458652864, Int.negSucc 4572929849575, Int.ofNat 2412116365897, Int.ofNat 393176195731, Int.negSucc 2733724670338,
    Int.ofNat 4233089219085, Int.negSucc 4554021674630, Int.ofNat 3248543279944, Int.negSucc 1475173420424, Int.negSucc 1004983280215, Int.ofNat 2433871491088, Int.negSucc 2957338829322, Int.ofNat 2253216032138,
    Int.negSucc 377261419597, Int.negSucc 972624648395, Int.ofNat 2212102422401, Int.negSucc 1811688791361, Int.ofNat 586447983510, Int.ofNat 782192310755, Int.negSucc 1944686853998, Int.ofNat 1634243732692,
    Int.negSucc 384354439284, Int.negSucc 1069274014068, Int.ofNat 1962357845525, Int.negSucc 1526961972021, Int.negSucc 161732161037, Int.ofNat 1646826769148, Int.negSucc 1668972044694, Int.ofNat 860410843634,
    Int.ofNat 1011105815314, Int.negSucc 1795640803835, Int.ofNat 495445035797, Int.ofNat 510762879592, Int.negSucc 519255193051, Int.ofNat 356779816198, Int.negSucc 195757286982, Int.ofNat 498375033015,
    Int.ofNat 418692571026, Int.negSucc 1297075927797, Int.ofNat 98442589161, Int.ofNat 1453928924171, Int.ofNat 372111095770, Int.negSucc 339529856759, Int.negSucc 564868359687, Int.negSucc 575871835926,
    Int.negSucc 254731589058, Int.negSucc 74741073154, Int.negSucc 21890389523, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3254091260647, Int.ofNat 6521965098456, Int.negSucc 6382539591479, Int.ofNat 6263116057581, Int.negSucc 5923633964962, Int.ofNat 5588079278564, Int.negSucc 4912283650816, Int.ofNat 4239998505736,
    Int.negSucc 3092803691901, Int.ofNat 2013387631382, Int.negSucc 385964249841, Int.negSucc 979364204827, Int.ofNat 2805429825348, Int.negSucc 4015910397739, Int.ofNat 5388384120698, Int.negSucc 5742191232583,
    Int.ofNat 5855637484119, Int.negSucc 4817366935314, Int.ofNat 3331553040616, Int.negSucc 1216035389757, Int.negSucc 1088795726968, Int.ofNat 2850733423391, Int.negSucc 4248318403607, Int.ofNat 4070013818477,
    Int.negSucc 3361613852428, Int.ofNat 1314944122391, Int.ofNat 605133206920, Int.negSucc 2274063370353, Int.ofNat 3059313893013, Int.negSucc 2332471898459, Int.ofNat 1124773219571, Int.ofNat 858725537979,
    Int.negSucc 2002163969851, Int.ofNat 2211437663732, Int.negSucc 1326987542039, Int.negSucc 365308913269, Int.ofNat 1731725199888, Int.negSucc 2037786431417, Int.ofNat 1311852836272, Int.ofNat 353526930973,
    Int.negSucc 1794855465360, Int.ofNat 1789327026059, Int.negSucc 1028147018399, Int.negSucc 572491039797, Int.ofNat 1815241925291, Int.negSucc 1107304387321, Int.ofNat 325622923162, Int.ofNat 605433056724,
    Int.negSucc 1080290180088, Int.ofNat 382182508728, Int.negSucc 13282662050, Int.ofNat 188191690804, Int.ofNat 234798721738, Int.negSucc 1046668177635, Int.ofNat 1092709423106, Int.ofNat 977828712087,
    Int.negSucc 1727608693801, Int.negSucc 234070176782, Int.ofNat 1335328836775, Int.ofNat 572945755874, Int.ofNat 84481022111, Int.negSucc 494817463829, Int.negSucc 735839534553, Int.negSucc 355174328704,
    Int.negSucc 124511471603, Int.negSucc 38020150224, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 694080117535, Int.negSucc 1042490908527, Int.ofNat 1109975096156, Int.negSucc 491210398792, Int.ofNat 275449174530, Int.ofNat 598781268386, Int.negSucc 1080027242489, Int.ofNat 2134100850333,
    Int.negSucc 2788269663492, Int.ofNat 3825907000470, Int.negSucc 4430396892705, Int.ofNat 5101005042434, Int.negSucc 5306034823366, Int.ofNat 5182915383289, Int.negSucc 4655297797714, Int.ofNat 3495479538237,
    Int.negSucc 2220198264491, Int.ofNat 329710790121, Int.ofNat 1120902881401, Int.negSucc 2756575769398, Int.ofNat 3389370304709, Int.negSucc 3640145875506, Int.ofNat 2861245904114, Int.negSucc 1551656628199,
    Int.ofNat 37956390390, Int.ofNat 1491074274306, Int.negSucc 2141776634574, Int.ofNat 2209651347473, Int.negSucc 1305133718265, Int.ofNat 15086811989, Int.ofNat 1087099419076, Int.negSucc 1713675609832,
    Int.ofNat 1402125571215, Int.negSucc 321692171962, Int.negSucc 636667304896, Int.ofNat 1612882150154, Int.negSucc 1334939695395, Int.ofNat 476399031684, Int.ofNat 405116218754, Int.negSucc 1490370629138,
    Int.ofNat 1128768065834, Int.negSucc 471259878678, Int.negSucc 133776761360, Int.ofNat 1073771232424, Int.negSucc 754888750905, Int.ofNat 466557703560, Int.negSucc 280800448151, Int.negSucc 327777401366,
    Int.ofNat 937581796421, Int.negSucc 1037335537270, Int.ofNat 363458206887, Int.ofNat 725518994957, Int.negSucc 1510679893923, Int.ofNat 1076749286169, Int.ofNat 1240553152375, Int.negSucc 1581257879828,
    Int.negSucc 335410039579, Int.ofNat 799942128351, Int.ofNat 588584096347, Int.ofNat 651690053472, Int.negSucc 323956428524, Int.negSucc 870009611746, Int.negSucc 465636291590, Int.negSucc 199127180720,
    Int.negSucc 63366917040, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2197888945313, Int.negSucc 4509283338203, Int.ofNat 4547998242658, Int.negSucc 4809518159554, Int.ofNat 4944606977605, Int.negSucc 5284950681497, Int.ofNat 5396081610736, Int.negSucc 5670850634209,
    Int.ofNat 5574285109977, Int.negSucc 5571653970150, Int.ofNat 5058235878486, Int.negSucc 4561801664264, Int.ofNat 3504537012120, Int.negSucc 2435647896741, Int.ofNat 957909216789, Int.ofNat 446707303393,
    Int.negSucc 1852118241266, Int.ofNat 2987556006827, Int.negSucc 3595805182434, Int.ofNat 3767415410790, Int.negSucc 3135553853792, Int.ofNat 2154664134477, Int.negSucc 718173832315, Int.negSucc 679884533136,
    Int.ofNat 1669323915912, Int.negSucc 2275458457277, Int.ofNat 1883121401267, Int.negSucc 1234398299725, Int.ofNat 66726115963, Int.ofNat 933520126855, Int.negSucc 1240123585827, Int.ofNat 1409244890905,
    Int.negSucc 391726531562, Int.negSucc 195064620691, Int.ofNat 974757987633, Int.negSucc 1286967963848, Int.ofNat 593391946937, Int.negSucc 235043350652, Int.negSucc 768677823924, Int.ofNat 1211854376605,
    Int.negSucc 899379360927, Int.ofNat 639375892365, Int.ofNat 439349232598, Int.negSucc 1252684981711, Int.ofNat 1380701654038, Int.negSucc 752988692133, Int.negSucc 355672943559, Int.ofNat 1719769686916,
    Int.negSucc 1789587086110, Int.negSucc 29036665704, Int.ofNat 1416811861665, Int.negSucc 1348379513761, Int.ofNat 600757402204, Int.ofNat 976780494849, Int.negSucc 937071608776, Int.negSucc 65930726207,
    Int.negSucc 52487466082, Int.ofNat 375497481716, Int.ofNat 1269123025640, Int.negSucc 64584500155, Int.negSucc 935529597307, Int.negSucc 570584520956, Int.negSucc 305835815441, Int.negSucc 101387067264,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2748920684204, Int.ofNat 5532791895775, Int.negSucc 5375524046528, Int.ofNat 5285109126451, Int.negSucc 4957414493442, Int.ofNat 4691482093999, Int.negSucc 4110114890368, Int.ofNat 3596820354418,
    Int.negSucc 2687020997140, Int.ofNat 1886834195124, Int.negSucc 660334972653, Int.negSucc 353396742052, Int.ofNat 1702604783971, Int.negSucc 2672702764129, Int.ofNat 3721528566810, Int.negSucc 4230237093913,
    Int.ofNat 4440723983876, Int.negSucc 4118265495507, Int.ofNat 3180978834737, Int.negSucc 2066301027210, Int.ofNat 326389044366, Int.ofNat 909880998111, Int.negSucc 2377987912396, Int.ofNat 2770703218646,
    Int.negSucc 2840798028623, Int.ofNat 2040273110426, Int.negSucc 660186656973, Int.negSucc 447033287849, Int.ofNat 1882616809946, Int.negSucc 1926442976044, Int.ofNat 1870619745778, Int.negSucc 718430568805,
    Int.negSucc 617488286141, Int.ofNat 1414489737852, Int.negSucc 2068164065451, Int.ofNat 1298827002485, Int.negSucc 200551105390, Int.negSucc 1038364311902, Int.ofNat 2066322872970, Int.negSucc 1765801729077,
    Int.ofNat 625822534647, Int.ofNat 849114490806, Int.negSucc 2058662140410, Int.ofNat 2110091548947, Int.negSucc 381577649275, Int.negSucc 1097497753666, Int.ofNat 1984773306135, Int.negSucc 1712486083659,
    Int.negSucc 459842841520, Int.ofNat 1665270082361, Int.negSucc 799857774058, Int.ofNat 156880920525, Int.ofNat 264797997128, Int.negSucc 140864096798, Int.ofNat 539664725770, Int.negSucc 979498995953,
    Int.negSucc 21124391373, Int.ofNat 1796399240967, Int.ofNat 236423111639, Int.negSucc 883398175816, Int.negSucc 647250606060, Int.negSucc 451265109066, Int.negSucc 155789883846, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 35457696991, Int.ofNat 263892779660, Int.negSucc 296378582146, Int.ofNat 695182375388, Int.negSucc 958345172709, Int.ofNat 1520922144378, Int.negSucc 1991572893123, Int.ofNat 2626598058620,
    Int.negSucc 3222155842283, Int.ofNat 3756922145562, Int.negSucc 4305409847883, Int.ofNat 4479732382063, Int.negSucc 4727769949250, Int.ofNat 4262171085205, Int.negSucc 3967472017401, Int.ofNat 2740710909650,
    Int.negSucc 1859995060331, Int.ofNat 146325288944, Int.ofNat 979054880634, Int.negSucc 2414296586149, Int.ofNat 3100716208366, Int.negSucc 3328363133509, Int.ofNat 3004396746851, Int.negSucc 1715328078618,
    Int.ofNat 580101184132, Int.ofNat 1268070242408, Int.negSucc 2110459684941, Int.ofNat 2780980323202, Int.negSucc 2295948681148, Int.ofNat 1054709851755, Int.ofNat 342140223248, Int.negSucc 1942540898570,
    Int.ofNat 2488612098367, Int.negSucc 2165176159067, Int.ofNat 975383237981, Int.ofNat 885736202529, Int.negSucc 2163836698366, Int.ofNat 2441687296584, Int.negSucc 1729987105726, Int.negSucc 235011344686,
    Int.ofNat 1842122622395, Int.negSucc 2190356947521, Int.ofNat 1853272195862, Int.ofNat 263755864007, Int.negSucc 1673029639166, Int.ofNat 1528802480176, Int.negSucc 1045902415840, Int.negSucc 352437802092,
    Int.ofNat 1176405490041, Int.negSucc 412554207542, Int.ofNat 227438884986, Int.negSucc 522133208297, Int.ofNat 367651907298, Int.ofNat 1256773290881, Int.negSucc 1676363728577, Int.negSucc 462790816072,
    Int.ofNat 2080026037577, Int.ofNat 500776549776, Int.negSucc 668967165454, Int.negSucc 668209402713, Int.negSucc 639873402468, Int.negSucc 229975542820, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1921802189662, Int.negSucc 4145754304111, Int.ofNat 3879727113163, Int.negSucc 4214270844574, Int.ofNat 3943998033125, Int.negSucc 4258937926309, Int.ofNat 3905641097467, Int.negSucc 4100456929941,
    Int.ofNat 3562523366921, Int.negSucc 3504969614192, Int.ofNat 2698728951895, Int.negSucc 2277050282790, Int.ofNat 1212891414765, Int.negSucc 429830661631, Int.negSucc 696172716538, Int.ofNat 1623492513876,
    Int.negSucc 2399032433083, Int.ofNat 3032885592247, Int.negSucc 2979260078551, Int.ofNat 2868827654730, Int.negSucc 1819654270075, Int.ofNat 911122002575, Int.ofNat 593407574670, Int.negSucc 1656645389129,
    Int.ofNat 2470170190165, Int.negSucc 2662440069324, Int.ofNat 1971412937913, Int.negSucc 903396121496, Int.negSucc 633697605788, Int.ofNat 1938023580522, Int.negSucc 2456661540548, Int.ofNat 2389236936689,
    Int.negSucc 1071146256348, Int.negSucc 435391960400, Int.ofNat 1739974559499, Int.negSucc 2632549902087, Int.ofNat 1796594324595, Int.negSucc 687224278354, Int.negSucc 856569801020, Int.ofNat 2196764355447,
    Int.negSucc 1586270486412, Int.ofNat 1006328051551, Int.ofNat 329344017540, Int.negSucc 1415577589903, Int.ofNat 948310228117, Int.negSucc 610089214905, Int.ofNat 327413779512, Int.ofNat 307642379922,
    Int.negSucc 595775397524, Int.ofNat 912152055699, Int.negSucc 943793430749, Int.ofNat 307502450362, Int.ofNat 1768371573834, Int.negSucc 1905142781589, Int.negSucc 758910776118, Int.ofNat 2004430110420,
    Int.ofNat 635804815878, Int.negSucc 265656200950, Int.negSucc 606643179984, Int.negSucc 872154575873, Int.negSucc 326244374698, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1072784484299, Int.ofNat 2098508099413, Int.negSucc 2036170391959, Int.ofNat 1891093877956, Int.negSucc 1691994794412, Int.ofNat 1447016892289, Int.negSucc 1078990008498, Int.ofNat 734620808794,
    Int.negSucc 187882598810, Int.negSucc 225431479715, Int.ofNat 896966212181, Int.negSucc 1287688025222, Int.ofNat 1927552460300, Int.negSucc 2132652768906, Int.ofNat 2485816089130, Int.negSucc 2320662367984,
    Int.ofNat 2133417135190, Int.negSucc 1526599123835, Int.ofNat 754364574912, Int.ofNat 86997739603, Int.negSucc 1077617943996, Int.ofNat 1648603749164, Int.negSucc 2139819663910, Int.ofNat 1956972879725,
    Int.negSucc 1395784998222, Int.ofNat 552878108062, Int.ofNat 746371529616, Int.negSucc 1393046187864, Int.ofNat 2197527405660, Int.negSucc 1817813362728, Int.ofNat 1150090493368, Int.negSucc 130853354257,
    Int.negSucc 1322073097358, Int.ofNat 1592124465759, Int.negSucc 1971984451349, Int.ofNat 1122846024321, Int.ofNat 85951177710, Int.negSucc 643796054849, Int.ofNat 1649698873204, Int.negSucc 1192652358995,
    Int.ofNat 661861918595, Int.negSucc 233645270131, Int.negSucc 675520052120, Int.ofNat 992885523899, Int.negSucc 971578090331, Int.ofNat 1005816234581, Int.negSucc 208416152000, Int.negSucc 1270578625666,
    Int.ofNat 1826464012318, Int.negSucc 792444525930, Int.negSucc 264856463759, Int.ofNat 1835801578402, Int.negSucc 1613901716953, Int.negSucc 744539768756, Int.ofNat 1542750433465, Int.ofNat 562926837889,
    Int.ofNat 321595854504, Int.negSucc 443621944116, Int.negSucc 1142967026867, Int.negSucc 444878692770, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 262335531015, Int.ofNat 605242456571, Int.negSucc 624113790495, Int.ofNat 788393334693, Int.negSucc 909408809002, Int.ofNat 1124741709530, Int.negSucc 1332864619975, Int.ofNat 1539645810191,
    Int.negSucc 1791306213333, Int.ofNat 1895149062146, Int.negSucc 2109974092475, Int.ofNat 1991820426029, Int.negSucc 2062258869751, Int.ofNat 1625790829413, Int.negSucc 1460571180980, Int.ofNat 722644478665,
    Int.negSucc 321768903560, Int.negSucc 493378614260, Int.ofNat 977150471893, Int.negSucc 1443421729198, Int.ofNat 1741306552144, Int.negSucc 1451541060666, Int.ofNat 1363577720092, Int.negSucc 332146908869,
    Int.negSucc 47174075182, Int.ofNat 1136457602373, Int.negSucc 1419019348031, Int.ofNat 1594090275452, Int.negSucc 1461396651772, Int.ofNat 446079651553, Int.negSucc 31200653843, Int.negSucc 1168978606101,
    Int.ofNat 1420724475188, Int.negSucc 1435654015595, Int.ofNat 1273677548868, Int.negSucc 95382899996, Int.negSucc 386986157630, Int.ofNat 1258970872843, Int.negSucc 1637199957245, Int.ofNat 1184722565040,
    Int.negSucc 582870657108, Int.negSucc 441801844933, Int.ofNat 1721909454637, Int.negSucc 1842454289398, Int.ofNat 1047558970562, Int.ofNat 99717072315, Int.negSucc 1928587810279, Int.ofNat 2372748159796,
    Int.negSucc 246082156337, Int.negSucc 976641653020, Int.ofNat 1446489673392, Int.negSucc 980490894175, Int.negSucc 362371858514, Int.ofNat 785469483166, Int.ofNat 248921325950, Int.ofNat 1047797180525,
    Int.negSucc 175674918211, Int.negSucc 1440470976622, Int.negSucc 583285397188, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1097042313262, Int.negSucc 2512759526987, Int.ofNat 2208603275502, Int.negSucc 2533283493900, Int.ofNat 2228658609720, Int.negSucc 2522705250647, Int.ofNat 2185359885153, Int.negSucc 2382343197274,
    Int.ofNat 1974240999873, Int.negSucc 1985999337836, Int.ofNat 1486095866572, Int.negSucc 1230339608106, Int.ofNat 670882764566, Int.negSucc 123434179898, Int.negSucc 372664078187, Int.ofNat 1114729204922,
    Int.negSucc 1332240308394, Int.ofNat 2021482611735, Int.negSucc 1738366220575, Int.ofNat 2047042120363, Int.negSucc 1222125974130, Int.ofNat 940308203710, Int.ofNat 98181412446, Int.negSucc 826995560868,
    Int.ofNat 1423402686927, Int.negSucc 2054893187594, Int.ofNat 1670960223789, Int.negSucc 1599453871105, Int.ofNat 430717343883, Int.ofNat 402819799407, Int.negSucc 1331420317907, Int.ofNat 2119790674742,
    Int.negSucc 1836528834064, Int.ofNat 1516407578145, Int.negSucc 260261234547, Int.negSucc 1057236021391, Int.ofNat 1878486544380, Int.negSucc 2318508773078, Int.ofNat 1702977770243, Int.negSucc 24491309520,
    Int.negSucc 1197796294679, Int.ofNat 2421310444416, Int.negSucc 2350545249991, Int.ofNat 379738352861, Int.ofNat 1016696014282, Int.negSucc 2066207239595, Int.ofNat 2192609073893, Int.ofNat 251815444785,
    Int.negSucc 1364550495826, Int.ofNat 841916020542, Int.negSucc 345901282775, Int.ofNat 292922704506, Int.negSucc 70367544985, Int.negSucc 272444971469, Int.ofNat 1828583747475, Int.ofNat 179799314150,
    Int.negSucc 1746152086301, Int.negSucc 735446805150, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 672274641483, Int.ofNat 1438482452909, Int.negSucc 1240567906135, Int.ofNat 1254230776431, Int.negSucc 919204077167, Int.ofNat 867693797873, Int.negSucc 362537331694, Int.ofNat 261812931328,
    Int.ofNat 424339136854, Int.negSucc 541063186386, Int.ofNat 1363084093311, Int.negSucc 1427622888691, Int.ofNat 2249421551511, Int.negSucc 2153758717866, Int.ofNat 2740070178314, Int.negSucc 2366984198643,
    Int.ofNat 2444083811608, Int.negSucc 1749852813905, Int.ofNat 1162932169710, Int.negSucc 289436876242, Int.negSucc 788615313491, Int.ofNat 1465181013998, Int.negSucc 2440688986670, Int.ofNat 2457334157276,
    Int.negSucc 2568523555203, Int.ofNat 1750217877676, Int.negSucc 710740446819, Int.negSucc 475007111816, Int.ofNat 1892865485331, Int.negSucc 2471925505726, Int.ofNat 2774876171485, Int.negSucc 2094092892170,
    Int.ofNat 655093272399, Int.ofNat 732297208152, Int.negSucc 2297536626048, Int.ofNat 2882699905603, Int.negSucc 2168276310499, Int.ofNat 1185466235903, Int.ofNat 1119301787813, Int.negSucc 2337088141103,
    Int.ofNat 2381909699669, Int.negSucc 1916680604028, Int.negSucc 436989642622, Int.ofNat 1823758204934, Int.negSucc 1622707796798, Int.ofNat 1449901029235, Int.ofNat 312810611368, Int.negSucc 1171580057871,
    Int.ofNat 394979978048, Int.negSucc 58739045118, Int.ofNat 997036591973, Int.negSucc 774340442278, Int.negSucc 899548943297, Int.ofNat 2552202145107, Int.ofNat 583689346956, Int.negSucc 2036241677709,
    Int.negSucc 891924848799, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1041508039964, Int.ofNat 2416945794347, Int.negSucc 2161159921578, Int.ofNat 2557336728833, Int.negSucc 2374974312033, Int.ofNat 2791328500633, Int.negSucc 2656885404051, Int.ofNat 3016272286736,
    Int.negSucc 2880043379553, Int.ofNat 3066193658976, Int.negSucc 2855070103753, Int.ofNat 2728261230207, Int.negSucc 2362714817690, Int.ofNat 1812932901741, Int.negSucc 1251343498646, Int.ofNat 294768645021,
    Int.ofNat 398787886781, Int.negSucc 1513703330578, Int.ofNat 2116747545073, Int.negSucc 2890036171562, Int.ofNat 3061121714291, Int.negSucc 2939150547297, Int.ofNat 2416972248756, Int.negSucc 1238377289275,
    Int.ofNat 147585978206, Int.ofNat 1428107297360, Int.negSucc 2425234674600, Int.ofNat 3081699745784, Int.negSucc 3128702381004, Int.ofNat 2016003962865, Int.negSucc 887681865581, Int.negSucc 1055235484299,
    Int.ofNat 2389649008486, Int.negSucc 2838530174273, Int.ofNat 2928074310851, Int.negSucc 1043428732918, Int.negSucc 261973202554, Int.ofNat 1890615409997, Int.negSucc 2818796636647, Int.ofNat 1662247106739,
    Int.negSucc 834905401512, Int.negSucc 766067374944, Int.ofNat 1936191595547, Int.negSucc 1035476267006, Int.ofNat 713496898408, Int.negSucc 106782246686, Int.negSucc 523213908335, Int.ofNat 400334274372,
    Int.negSucc 304074377928, Int.ofNat 1482352961267, Int.negSucc 1102811421326, Int.negSucc 1486916753077, Int.ofNat 3101303264547, Int.ofNat 980264549149, Int.negSucc 2284527054633, Int.negSucc 1040578990265,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1191589675521, Int.negSucc 2511290239780, Int.ofNat 2309054255867, Int.negSucc 2365262633414, Int.ofNat 2067516494025, Int.negSucc 2032783466130, Int.ofNat 1608172720436, Int.negSucc 1447474660300,
    Int.ofNat 873734901206, Int.negSucc 552180989476, Int.negSucc 152242681041, Int.ofNat 638833076493, Int.negSucc 1374880899105, Int.ofNat 1958262770643, Int.negSucc 2519094003548, Int.ofNat 3025990363671,
    Int.negSucc 3125595864651, Int.ofNat 3296148172255, Int.negSucc 2702020094774, Int.ofNat 2305324402550, Int.negSucc 1071296899183, Int.ofNat 113452340426, Int.ofNat 1225513842253, Int.negSucc 2325959690342,
    Int.ofNat 2877699994792, Int.negSucc 3385791669132, Int.ofNat 2542917832919, Int.negSucc 1926675784597, Int.ofNat 197286865229, Int.ofNat 1208184400484, Int.negSucc 2195656931543, Int.ofNat 3153086410302,
    Int.negSucc 2206222063386, Int.ofNat 1697770108790, Int.ofNat 126598382903, Int.negSucc 1514739978282, Int.ofNat 1831411899488, Int.negSucc 2302712030523, Int.ofNat 983748013593, Int.ofNat 41228150688,
    Int.negSucc 522395439538, Int.ofNat 1418662599851, Int.negSucc 858722216300, Int.ofNat 521217287519, Int.negSucc 663522004604, Int.ofNat 137894366252, Int.ofNat 901377397053, Int.negSucc 1004802360770,
    Int.ofNat 1551263483985, Int.negSucc 936730910649, Int.negSucc 1887988297149, Int.ofNat 3379346351303, Int.ofNat 1307752684062, Int.negSucc 2466154853192, Int.negSucc 1167996825808, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 638884207216, Int.negSucc 1164565766121, Int.ofNat 1382304306404, Int.negSucc 1350342059921, Int.ofNat 1685315761233, Int.negSucc 1699847209333, Int.ofNat 2147079682198, Int.negSucc 2155570350898,
    Int.ofNat 2677586241041, Int.negSucc 2603370699737, Int.ofNat 3112352748956, Int.negSucc 2858330679550, Int.ofNat 3207850519201, Int.negSucc 2684399741573, Int.ofNat 2692265177633, Int.negSucc 1879891811674,
    Int.ofNat 1404179651100, Int.negSucc 438267383697, Int.negSucc 495855113896, Int.ofNat 1278194291626, Int.negSucc 2363344960193, Int.ofNat 2518205434257, Int.negSucc 3193453179448, Int.ofNat 2472349288474,
    Int.negSucc 2217811353445, Int.ofNat 941345580557, Int.ofNat 236005031645, Int.negSucc 1147877109566, Int.ofNat 2449893091207, Int.negSucc 2163111077660, Int.ofNat 2475201538672, Int.negSucc 1245219295440,
    Int.ofNat 256611953777, Int.ofNat 584428963704, Int.negSucc 1780564970327, Int.ofNat 1463245685319, Int.negSucc 1465896295992, Int.ofNat 893431973259, Int.ofNat 174106366134, Int.negSucc 243929103597,
    Int.ofNat 911651282357, Int.negSucc 1275557158238, Int.ofNat 960273270464, Int.negSucc 866287318571, Int.ofNat 323125742366, Int.ofNat 1659618877648, Int.negSucc 1849518521570, Int.ofNat 1162554192018,
    Int.negSucc 306013281215, Int.negSucc 2001720865467, Int.ofNat 3334113349217, Int.ofNat 1511951256551, Int.negSucc 2561687957474, Int.negSucc 1261436571873, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1244361065996, Int.ofNat 2873958039521, Int.negSucc 2486917254990, Int.ofNat 2849497928965, Int.negSucc 2463470722376, Int.ofNat 2759168040706, Int.negSucc 2365371011764, Int.ofNat 2524209108417,
    Int.negSucc 2110923253037, Int.ofNat 2043489689391, Int.negSucc 1609488505526, Int.ofNat 1230571474213, Int.negSucc 804074253650, Int.ofNat 80450807866, Int.ofNat 262516206820, Int.negSucc 1245951751217,
    Int.ofNat 1381650050742, Int.negSucc 2370263954386, Int.ofNat 2172007142046, Int.negSucc 2768381609241, Int.ofNat 2207112193936, Int.negSucc 2040184644501, Int.ofNat 1294316130078, Int.negSucc 311012510417,
    Int.negSucc 237900997404, Int.ofNat 1548735091390, Int.negSucc 1546895009642, Int.ofNat 2309799651508, Int.negSucc 1780737795264, Int.ofNat 1389430241919, Int.negSucc 790854630582, Int.negSucc 395134613230,
    Int.ofNat 671540325743, Int.negSucc 1471401095407, Int.ofNat 1549516348123, Int.negSucc 1167167728577, Int.ofNat 1139753226624, Int.negSucc 123241890492, Int.negSucc 543094650167, Int.ofNat 1038463500515,
    Int.negSucc 1922711394217, Int.ofNat 1587867781200, Int.negSucc 423108382685, Int.negSucc 196038197846, Int.ofNat 2285128675558, Int.negSucc 2435116336826, Int.ofNat 448562373834, Int.ofNat 618226461117,
    Int.negSucc 1805272653004, Int.ofNat 2971082661125, Int.ofNat 1559061655920, Int.negSucc 2560509106730, Int.negSucc 1310904672731, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 481167618104, Int.negSucc 1227360965776, Int.ofNat 885675542518, Int.negSucc 1100689632300, Int.ofNat 650617590548, Int.negSucc 834302574025, Int.ofNat 247459999471, Int.negSucc 411388526088,
    Int.negSucc 321273935996, Int.ofNat 169221622930, Int.negSucc 1013667866072, Int.ofNat 864644001062, Int.negSucc 1717943494379, Int.ofNat 1558798938633, Int.negSucc 2237483542487, Int.ofNat 2052704796628,
    Int.negSucc 2322274099858, Int.ofNat 2103861659958, Int.negSucc 1774168569668, Int.ofNat 1535377957911, Int.negSucc 612004240177, Int.ofNat 391670878839, Int.ofNat 799258888058, Int.negSucc 952398606950,
    Int.ofNat 1815141201250, Int.negSucc 1860615715725, Int.ofNat 1859482765749, Int.negSucc 1743584570111, Int.ofNat 872872140523, Int.negSucc 491624846631, Int.negSucc 552512369352, Int.ofNat 1224855064882,
    Int.negSucc 1544891391544, Int.ofNat 2077051167322, Int.negSucc 1436859273114, Int.ofNat 944701672108, Int.negSucc 28754739365, Int.negSucc 1480384230652, Int.ofNat 1824694605700, Int.negSucc 2170457828384,
    Int.ofNat 1750392840642, Int.ofNat 553043977890, Int.negSucc 1239234013296, Int.ofNat 2448158578003, Int.negSucc 2452248382227, Int.negSucc 344486579010, Int.ofNat 1580990719247, Int.negSucc 1360006425716,
    Int.ofNat 2352348391735, Int.ofNat 1443854336118, Int.negSucc 2462751755759, Int.negSucc 1310904672731, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 367231356828, Int.negSucc 1110821493025, Int.ofNat 806104693565, Int.negSucc 1232606579682, Int.ofNat 1015746659724, Int.negSucc 1459861529981, Int.ofNat 1343324177938, Int.negSucc 1753515119279,
    Int.ofNat 1742469133586, Int.negSucc 2042002644503, Int.ofNat 2125930054008, Int.negSucc 2215562941208, Int.ofNat 2357404147022, Int.negSucc 2136520881096, Int.ofNat 2265435342545, Int.negSucc 1678739296719,
    Int.ofNat 1697013067842, Int.negSucc 800280628232, Int.ofNat 616869469589, Int.ofNat 371657431786, Int.negSucc 775335379487, Int.ofNat 1498521799867, Int.negSucc 1988940182627, Int.ofNat 2101325446342,
    Int.negSucc 2362378393002, Int.ofNat 1776126382027, Int.negSucc 1434450650318, Int.ofNat 490582822094, Int.ofNat 534389768951, Int.negSucc 1195391235128, Int.ofNat 2292762864412, Int.negSucc 2187993632447,
    Int.ofNat 2195824887964, Int.negSucc 1430371434280, Int.negSucc 136276732420, Int.ofNat 926797016805, Int.negSucc 2456122246857, Int.ofNat 2636007365233, Int.negSucc 1615182872263, Int.ofNat 1057998654543,
    Int.ofNat 1615764943842, Int.negSucc 2312930831137, Int.ofNat 2046803269521, Int.negSucc 1821709349116, Int.negSucc 962129553636, Int.ofNat 2327434232982, Int.negSucc 788850976264, Int.ofNat 1581377035139,
    Int.ofNat 1190618743617, Int.negSucc 2279275361063, Int.negSucc 1261436571873, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2079937300496, Int.ofNat 4360416422838, Int.negSucc 4094254359952, Int.ofNat 4253919135320, Int.negSucc 3873370184417, Int.ofNat 3989826658825, Int.negSucc 3429724863535, Int.ofNat 3473670869584,
    Int.negSucc 2669125012575, Int.ofNat 2589740535607, Int.negSucc 1507324112712, Int.ofNat 1248300018463, Int.ofNat 66680047008, Int.negSucc 534844169917, Int.ofNat 1905888994858, Int.negSucc 2537181639595,
    Int.ofNat 3631748764448, Int.negSucc 4254748784891, Int.ofNat 4641719323389, Int.negSucc 4948360115611, Int.ofNat 4287014094393, Int.negSucc 3920684189632, Int.ofNat 2258328064790, Int.negSucc 1045350612454,
    Int.negSucc 947937234806, Int.ofNat 2680441650667, Int.negSucc 3845600938392, Int.ofNat 5118934497168, Int.negSucc 4515537691352, Int.ofNat 4126980301507, Int.negSucc 2005188414690, Int.negSucc 301460501444,
    Int.ofNat 2238773984940, Int.negSucc 4684966113374, Int.ofNat 4595387397004, Int.negSucc 4277605772455, Int.ofNat 2299282806637, Int.ofNat 1176267598786, Int.negSucc 2647486270928, Int.ofNat 4919697722119,
    Int.negSucc 4143542326027, Int.ofNat 1445424322653, Int.ofNat 183760619529, Int.negSucc 3232278827848, Int.ofNat 3678851675445, Int.negSucc 875475078320, Int.ofNat 740702590439, Int.ofNat 1738585584441,
    Int.negSucc 2029691383547, Int.negSucc 1167996825808, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_4_r3_e0_M : List (List Int) := c2_LHA_4_r3_e0_p0 ++ c2_LHA_4_r3_e0_p1 ++ c2_LHA_4_r3_e0_p2 ++ c2_LHA_4_r3_e0_p3 ++ c2_LHA_4_r3_e0_p4 ++ c2_LHA_4_r3_e0_p5 ++ c2_LHA_4_r3_e0_p6
private def c2_LHA_4_r3_e0 : List (List Int) × Nat := (c2_LHA_4_r3_e0_M, 245538030425226394)
private def c2_LHA_4_r3 : List (List (List Int) × Nat) := [c2_LHA_4_r3_e0]

private def c2_LHA_4_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x46fb756bf5fb9131e 0x1636590b841803fcb57b true 0x6610d922a730263f5e7fffd4a839e27f103316d09b72ccc53cb68bb48adac6c668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1b0728e1e51118acc21cd699388db837c2051105eb648c4fbc9056d0c9b34405c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000453f78efd40d90f079514492c82ffd485267886f8c056f34a18644faca5f9bf6c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037b190a7b7409c1b09e5a30c9d9e89829426872510f3a348759e31dc0effc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008cdbd9f61539775f2aa95533095c01063699576f65feb8cbc5723fa91f9aaa0bc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f53eb22a1feca9a695a706db4892863f43640dca5beb1f2e7b3cf7df62ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093623922e7e07e55d87c1e60b1375fcaf492c5c4b13fd8170103f4d28ac493f098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b29f600b54bf65ce0239a5b012a4bff3d367b17a9f3d0cab914b3e0d9068e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005be58601934538337b17a98b5280d70de862857aa151c8ed2e71b8e77ee6a572c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b7edb6c5c1efbffc3a9ec50cb97b0840923eccfd67f1bc543860d2810240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254f410d1adf3a1731192847992d5684ed8ed7bca853bccde08fd93b72a08dd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001124ae94419732cb5c576d649faf348b1d615f015057e47d9688b724e512400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7563fd280b23e9347904b47fd89ccdedecf9e7f015cf1c5ecfc90105d2b580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a20a9c4f29ffae967fb8c530a01af868eb48b5bbe86efd7a495742bc9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021be717f9f413d0ad84a16aaf46246f90570278f4212052b5fa826c4a4321100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039339a44cce173c19bc96f0c5159793094b9a5c7719c9398110ca8fee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050aeb70f83b802387092aa0aec60c3feabd1ad93f3be9b6b2fce6e0b503b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebdf650b3ac0e6a5580c54345eab7037a4dc5aabcee748bb934a1d7fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092208026fb03e549039e23e3e07b91c02eb19d2a1a1b6bdd56ed8170c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bbc815f4863c34573b68e562d89999dec69f83ffdb640aa018f2f9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbbaeb4be531eaca4134b8f6cb176daa51d48b075b88c375bf294075e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fc5dcc551933f8b31726c844d0e58e9ffb9c68c2b2a37bbaa484dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd372717d5c0c5d5cfd7b9797b4589132abb94229a5e0b543e8336d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009dac159faa20cfe43882dbc8dccaa86849105383791ca98325f25e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc924540553835424c4549d528e2cd62d9ee538033f4a3eb03469c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5b11b310ece554f75797899671f11bdedf961aca2ecb3dc7ecf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eccfd3e8696a6c52cc382810d699c222c44277f56a610377435c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be5e625db655c4e2ed06394656204c3192b5e613295bce7bf600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436387de985048b727ad318df227b13085548f9cdb80f25428a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d6c69291b629b6bb3e7d4d608c6de0420f655a46996a83c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c4870ba0692d3574be31bed4909632bb781bda853aadaea3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000511eae35cb4509050dcd691e59fcf392b5ff28676545520c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095788e270b350e785ea8961c4bee76675b844a46a147b19800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023d39393fdaf51148aea004a772f4aaef9c1d124f274560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000269eeebfd89198f455db823e05350330f2a32d7cb5da64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1a619e905443325ec24e2c561d01bc91c67360eb1a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bd6dd96691ba1410ee4a183b7a951d368b7211c25b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000318085f90583f7abdfa4e6421fb0ef5639cbe58af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130ae7ce93a03985a49826eddfde211b2f57467820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096cbbd63907b543b303bea48964b430f0e611ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000237b7d0f17bdb62cfb1f6db6e96ecf7a8fb3ccd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014e9a1a68275bb76ecd0d145fe2831c8850c9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003147af1b28d42d9d088b0076f2c20f17fd3fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c2fb767e1f4bbbd03a719a3797903a65e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031de1aaaf8dad3e8a99c7a69397118cc2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a3affaac28b9914d0ec6dcf171fdff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000234c6bf1e48138c5520d6d04cea3a2ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001712841e5328b80ffe6eb8bc54a37780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010192a452e6a2d35c010ac49994350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089ec5734b84a99e61b3dac4cc080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd976dc9c36f62675fdedcd5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016dda51ff919b3b7f6fb6f86000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057c947c552609e6b2efe22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002032ad3baf18802a3f39 0x33f36fb1209042aaf93334d994a134b4c31d7c13c0545a1923cf1bd0fc9a04e76400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f2a6f850cc6932b593989170a4735840e69635ae517c70236742887904fd226b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f5ceab6fd6b97ec8c3b794f2dc8ac0ffa48962254248305c13e8550e9b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cb963e95969fccbdfd2a18a368b5b2bbc689c67ee033e959ac349080f0d515d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe2bab061a1e289e311495741960a82638c21fa3b9b7126f2e7226909b698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ad73eb9376df78dcf3d363a1ddb7a95d7d1d253866beef1a8bc5036f725c6720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067bb5ee41fac8827bdc359f78c1f1ae9103de8aa601cb4e48c601b90f99180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b5c065290c21e3a88df252110114b8e886c1fd49c2b99c35ae35c5bd1c5653940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbecd42d0b7c234ba2c43391c8df8ac00c038d8484835cfbd12d45a8efdfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d85d8009883dd1669aa54ce16c756b4e3c5febc066be0ad15ab1ca4894f7cf700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001327a159e4c26993aacddb1e9b364818c8eced2a58f7f2140e35146e4b7ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a14ffd7afb1f36988c3255cea960aa36239f417fa25c639030fd3bd30551c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9667c4c7be5558acd19ea7e58fa6143f3a819b1e636b5d3952f3bd1d4b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e23e277c0f77eb0a799cf5ef2bfcb8fd4794aeed36702ad1e3da2895d8ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628a9d2d0dddc312871e00fac1f29fa1f9b1a7ef8b07d573b8c82559b120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8592fa0007a5106aed3648d932c8003ab924631e94499dc603fdc27730300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e5160440b50096e104c4508747a864199abe090e5a308938c815884f1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c12a06c5775f815449ca9bc5efbd306fbf74304c926240b2e5456bbf48a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069a58a93956bc870ab771a2050a2d2c9d5d6757ca9491c350b87e9eb60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c885f2d51f56e9f35429a7ba206c0aa1cf632f624f9a6b00c8a65f02900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c8ce37838de6e665e80659d78885ad54d616c47f19e2e2cf15892e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036b9e6639baa60228bebfa50ce673900885ed97cf877f034e0f5d8c7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fce9fee08684abfa08b4af3e55475b8bd0e7005089c97771057f0e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349bf8f5c3750ae147c1294a145d239164c5cafda74ee83064b81248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002da35221b75e4261d568875a3ba7a3c8351e22e665f3ad04514594000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027d05e3f9de0a60ac54d0ef726e1a02f74946be95ca6f8544d3f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321b76965547d83093979ffa9bd4f85218e7abad626bd41cd78e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017cc96725fc0bb8de964784b61e72aed0fcacb945a2ab31a81280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a5ddfe3a5df505527091cd6c6fee8ea7eacc2d130b3022007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3e305c31872123556aca9dafaba0e0d58a3c49d69f7445d1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba8ce132a6388b1dcff3faf47d631bcf311991e89e6adbf2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043043adce8a79c68baddc8c939b9dfcfded4fbae55c60c378000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dedf28a6ebecf1985cb328560c3e58bd0d380c488841bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013989194110fd2c577d59ed087fda7cb237a31436b461be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000562e017cfb04cbc0d5ceb7f769d88cf4d616dde65ee8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476f1bce848c23a9c31f72d6e72f9d4428b893b0e6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195dee73d14e16b003b708727c2eb4db0155b249fc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8f05bdc1627a29d657475dd0b753828f93b69d22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059bfcccbd2a3bbd50eefcfb78111ee47c8221f7320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aefe550d866840688a311c6979f5f5b83e4480f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea1971db29b10758d926dd1111493ba6de8c470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b6e897b49aa5d1c8ddce25d27ea009576a3d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b67b4b22c7d2d97e2a3c395b51cc816b708c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033ac6aec0018bd5b62cee0df4e9a9f438b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002382dad6fdeb3fb671fd4c19704aadee60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c09e15d5f2e06e3855b5da6a62ef729c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e1f738d2ffd8f168a29086eb7414aea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019614d4739baa2a63f96d96ec12f518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5148180f4a9c3482281fb603325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008cb4b91857ea1e482a958873f280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fabff3dea59a566544438d670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a01db7eab97ce125fa6a7e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005be573d2068a8deb66c938000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eda6950785920712c79 0x7371ad344bd568dd724ecb3ec60d45e97e894fcd4664fc00efa1845263588ec4a2feafae465f50700a2d3f77a107b0590c93de37b 0x36296f6c81609e4782e7dbc68f4bcc0a8f450a83fe7abf823a602d5f19879f6774f6c17af643bcb75eee5048492c7a64a2d78fc91,
  BSMonomPM.mk 56 0x1c64fb18d3bdf0292 0x13ce1037139f8024d4f2 true 0x33b79c205dbf428481dd9dc316a9230d75bef0fd09c83d963e273cfa73774c66c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b081672298aa4a0f04c34aae21998c506b6e8552f7e5d5bff17cdd6a9a142b53400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a2195ecebf77e5b42c8d84af95458b28fc022258eb9e7f1983428f0370b53b4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa9ea16173f193efd390bc6f6dbd55012a23e7f28933bee105c8fae385000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000492247262ece5564e8c7484df0fc19ddcaeb7fe50067f2ddbd4a878c80db78e71800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b6b8f8830d54b091f66aa6812f006dabe719cd316efbf2452254e06858e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d48e4903a66cf430b32b9d494bb5b960ee852180d85d8637e1b278a4fb45d95c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001521e2e6089482651521b85bb787001db243f953d5ec1f5a46248d99877bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b8ee987e3bcd9f0bc1b2659e18ff21de442b07165554d8e1e847c18f2b5b93400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002df224793dfea927c285a8ac796559ccbd11628d6d1cc47793c6edd723ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014065415d214c4b435defbabf7d574d2e26f1a3fa5710b51a4790a8ab74595e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032fa89d5f2b90b9ca7db20a3e0a67873ff2f5b50e565cf9d345cf6bdb2d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b0afa52ce73982e5b7f3e59cb0eef8832ec50b861567801522a3a0f44b16a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000216c078f47aaa3b6c2623f79beb7c6e7655c8f97cb212b17803d7d5f19c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a375375612daa0a0e9070dd376fe0a593967cdc83fe3723235daeff727500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2324693fcda31e57bba2f1c8c4c6a1915140082408769d13c3768a91000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d516f3e600ec152b71591b4ed2d055f866f921ddff5ebcfb78497a8a8e18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041673fcab83ee43d3c4db17e3b71a1bfc1d86b76b6a271a3209a32544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000539d105993c73756adcce7e878a3ae71b2bd1035300064687e0284ce2e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d745d6f530d4bf061b6af62b65b971e0eab2008e61591a12fa726150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076fc03f1080431a17224fb3739dadf52f0f1a6e2a29aaf56e1dc77e1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000206adf3b2ebf3a427be715a591f3e54297677240dcf82cfbab1eaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842326f38856351b65760dfcd5ae18faf39b0c2352d744444c739fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a5a40158f8c319d462923a01e39efa788c028168b3a26b2aaad8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007372da605f15007440a38720231c426e76cd81df2b3453c018973180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f99dd4dbe968179b2daae3463cd0bda6a0364a8724a8b6a44a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fbe1eea2a647bf2144853e5854ce452af854066f60a9ea234da2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005311b0d13d9b1905bff046e0880fd50662f59d2cce5a48760cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba0c2b755c08de1eeba97dcc1d6c0de2a37b95aacb472e2595800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a98af6aeb19599732230effc516c737ddd83b72023d66e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e3c1cab19871e5bf8555a6d33ea6630320f0b0b9c3332eda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000293143874a893db4cf048ba6e02401f156b36a13d217d0d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000672dfc95c981bc389abe9bcdd79cddd575d9826b3103bb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138d136481fc657cedb64c177a192d138f16659e31904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9837b7de28a4768e6614781eed68eda3834b402c4236000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000714ce0ea788776063dbd4805621766e1da6bb38498d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ba65612aaf2c70b9cea466fc60989493431d43dbd1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef8c2b2a3ef2c647724274f41eac8a485651305a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e97181310a5eec795e2158ebdc614f109b774b9f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006491b86fb96cc06252aae1c5a003ddddf777194800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c153e2a0bba62b57f7385afb641aef226897538000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecd3b8699e4b17fd4a026ee09a0da40e38e960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000281aaae994410c68a77dbab2d8b14110869e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001873b0aac9745d5f277d06f7dceb0f1bf358000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296900fc14bd92696141314754915eec1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aff48975a8a9d1070b5ff0ba4a54858c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d92b8404209ac6dbdaf75135043199a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127e192a72afe9625dfda806a95bf18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6415278560adf064abeede11e76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f2646b142866abe2111086e98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033cdb6af8fb23d35c7f9c68a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012191b270c4d7d3bb0fda412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048932782adaed1335ee9fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce132d8801d1d43b93e 0x1a6b01592bfae8b3a261c51dfceb1b60629416b24b15799945d2dafb5e17d7efb200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e8ac82df6ea6595bc4ffd8822266aaad4006f2b46e025c655117b68e27203cda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003830edf87423754fdb76d37150f08e1986d3b8e5dcaad40ee8f2fdb85a81394c7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e25befa5850c70a0f023cb3a91483ebcd73b37aec898d7a0112fee4454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c865bd335c0f263486248c15df21407702d1f588c82b28c8f2ae8b2cc8c328800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49598e9dc4085cfd45f710c3ec79df8e926b6d34b16cfca401fc6be5a2c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004108eeb93f2c50cbf6200596528b3aa0344a4d16346b73d865f3c7a46c94c7dde00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002255f0d9c97255a9add1b837f1be9053052450ac014b0b0c613cf0227a89400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d047a0731fab1f909875b48c0c67b94b2d1365ada41c7896d40e3771d8cb1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003410295d10d049b17490efffde5e6925f5acac37d95abd5ec1894314f62800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b256914425e43d3573a5213e59081dd9b57ae2bb0a516156697388e578d3d98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bcd1b90490d62f475e1c8ea53dc0e91537b82895ee79bb29722ace39880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ad3ddbb81db94d784fca26488b8e251f86b7b4a3438dd203761d3405e010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ddc0936a425edcf73db82b8207482e3d7305ef9817e9a662388c051490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000787ad6aea497471deaba259eedd79ade8cf4fafbcdcd9c42fd45881b2182c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f31c77241ae533c6bea4f52d6c99851dc5c8516c55a09e6500e83b39800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe9461435c1b19d38ea2c17446c0082e87ce668e5a2c4d1b3246e63be90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee45b908693ce2c93d60a460ea76c213fd9f452b15cf62433c1c1bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019bcbb1b129b296c8034fbdf9bbdf0c95e90e864b37f3a6fb4a70b6cfd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056bc3d8d90422a4c4d21c71a5955fab437915a4edc6bfd9cfed3e22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002050a218a49b8a2bb578b33a87968c394f70b9f41ed98cbae3383c58800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b43ef7c86203ee70f60b45bf4839400a25d75507960fd7cd4c92310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fce466c8f666065d69024c1cec0345fd4be7bbaa0734b0c0c9e094a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a08ad0e769dcf78893565972db2c61063d60ce71198904d809b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018b29bd32025a7d7f0bb387adf0918d88dfe72e92e8ff0c98b62780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150339d56ecadff692969f94f7dabe059c89fa0b81b6e91270040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2e7c9362c54a37a84ec5470b51dac3a1f6fb83dd21f8dd74278000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001338ae4e7a998cd5b956666e21c543972ddb0246bc3309b29d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007641de49cb64302008780cb90ebbf5f716d7b4a7e9190da89e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d895518a94f1d83d858b322b42c11637b3d3fcfb2d647bcb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7e8e274e44f24c09e96d3c4c5223e22a76285f3ab4e64d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000755b88fa4167da29743b2f995a40db09451a04215806a38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc29c4655b0d336eb3d5beafdb9387361617da156755c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b6073f9dd802945bebd7681e2091a56c24d88b8c86c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033f18b015babcaad79d24963164657e4856a62a6566d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5a6c948b3bac5c74d6cf1daf050b8344906c6bccd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009755619ea7f21b87f390eea6f8958bd14ec86576a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a006025fc7572369630e4e46da453d86fe5e530900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014fc3562701cd244297951040451f3f8f0169317400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0f16b8c473298fb85cd151b4ab0425d1304fc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022e1f2d15ff9a0b1db67b6bc6aa538f686bb62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f0162feed611eeb8c29be23240fb5546920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a87421d009413e31cef489ecf9bf5bda9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1ff2ddd2804de25b05d5176c540768300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024cb472428d22d6377a94ea37dfb6197c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017dd3ebe2791368dc9829041d48fb0d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153cb4a2031053575f7f3de1d8c48c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c59a721d574e53cc439ca393ea750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073c4fc68cf470410717a9fef22c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032f453e0534be8b1d7f95858640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123ac34ecbfedadace0c823b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000493a952ac45f5ce057b3aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5d11036eabd56f2637 0x3a8c0910a1e5c51f0cef972a8ac07cc2e0b656f34ed4f48415871a972e76d013fcd639ba9a1539dbc09573ba1c9cbe517d601e55c 0x1b8d1440d35e52e915b9bd03a7f866af2cf2dbce19f10a126c719abbcc4726b615a33b4730c2517f0d9c6d55df28a63efc6d07fd1,
  BSMonomPM.mk 56 0x428dee55c95a85be5 0x11972b44399930701293 true 0x650796c536aa2a497c175628eca0028f17f79cd6d827bc7494b619bdbbc11263e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00cf1beb8bfffe50017100f675a194eee4f67002a3e7f4349cede26ac8be0dcd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044e3d251ae950495c8d7325169b67a6fc6bc15a64acf04bdfc974e493fc6339b8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042fa689d1eb2295cebb1d05e59038edad1d86b6a9c892800bdf666ddd338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c8dd0d35aed04035eeb918927c233eb1559bd353f089453982243d1aa1ded8ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008dedf90cb15897d1a443838a821c650ce382adfb25d5b11e0aa8c5fb0da80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009391f3ddcc69794ad561585aba839f38c5ee5e711f8b505a82e5cf1558e797ef20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302587efc863fadab52a17416d7a69d29429f65c7ec87b65b9eeb097cd9c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c5f960ab6ecdd7b308554de5d4d8a09f826ab36c18f138e96ac940b7ba0a5e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000642198f720d39ac88f980dd84c5281144f519c9620b8149e6c2d5d616c2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025abc7fd76408835a671ef71819fe8f41196233426bd09c0cb018c2e3daab7a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a8bd79df3f2c34d0a7b5a9a52471891cf63fe6dc203a80e89dd40fe73a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9d28455cf3aa59506f97cc7ddb09599836299662583fa77348cff24959ec7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432615f1a07a312033e836b8c7c217cf4ffd0c3f8a2bfee9df8c5caadb200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022720023df6ffd5b2d0fb53d5caf6e413e7d76d9d759cc6b490c103c50c18b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5d2598bd1f7c2f5d9abbe6f030b93d2a529a3a40843f553bad66785bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052e8bc8b53c940dc31910fac2edbabeeac236d6170496c2a60f560ce1199000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a35115024b6c135034db6cb2a45e9aef0ef16f1674f97836c4500d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000974d110012e633d1ee901ab3cf0f735b51e659489884c14c36b27bd84e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000185094ee8f47eb17d4887345a9136ed93924feec07f1dff33b84715780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4c3a612a1ee065769b420f38e463bb62b86decdf0147c562eb57d003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c2aa0b3d9b4e352e316959351b8d6b4109f4e5864435b50926fc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e947432f36e8cbbe43fb67619719ce30128c275163edd31916cfd9e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006326deeec1a077d1fcbe4f3884b3b62fa1588675f7451f57b0e0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c90870291e02f16b187866e8440b2a5acbc46eae4200401b9ac5f6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083759853ba29df0e54259c48a58941b672d8b161ead140c1832300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088d4435819cd7b52bb1ef60e99d188ea30c75323e1672455445ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000858501b0def9e3c3e62c02ed0bc7775e0dbfa6e60ee61b82a98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b162b1fed9344c3c713cfa3b7dbf2ca41ff242640db502cb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000686974bfdbca88450c752c69655a8633a9ebe35a870b7578a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f5ff6751f01c8650c16efd925326180e1ae125e31496d6652000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eef4b8b6d2f95816cff9f6f6f0ba8cb069435b245509c2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a84c86e79e6f48bed0dbe46cec94f0144d09600d71c884800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d283e174cd2f6511219594781f066e9f85a29dd21b14200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c200afc631fed1fadcf406064958eb70edb55e0b3c426000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4f709a108ad184a86e7f8bcd09fa5c84eb01e15da900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f4cfb6817d22d33751a58aff3cae100f4050f08fb3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0034aed703e0bbb9a92fd302326c097331b165800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016375283f3210cbbd5b46d7d2e2aa9b692a334f79c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b2b30dd04427ac1c9ed24f317da0d93880980080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296070886c342193f0fa53b6f0f0eaee3402bf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e274e4459250b9843cce2fabb69346ab290e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a3313ae6d75983b84e5afebaf791c0a7790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb8abc912e2f06974de7869d33f09702db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000376231909db12ff5708691d0911983a71f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002194eedddffd6e057ed2e4b40e94257cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250243a6c123097db918cc826df52c3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ddc4e691a91c87eefa22fb7e11db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8bb09e7856fa9498b939ff6c85d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b5e68d6c32ddfc9e5e1b515860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000372138593d8bef042798675408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012672d0925e4675969212be400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004591cca076a3423c9a70d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182b1debabc0818acdb5 0x337b7da71da3def86fa6fc1ac34b04ac621d8632e1b4d669662e75b74ec305fbc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b831d8b03bd899b40f7563243ec8e679214b5e4f2389816c1ef840a1cd23d52000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c51f7537b28e22663bcb3c3b91c0509f8ee1bea533025991d9270d406f59e7a94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a3ce4261e4ece528501ddc72be06a777348bf47a478f5c78580b23fb698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ac329734db3c03ab4a3e47f3a606ed92ab627e06e5e781cec210afbd911da054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017fcd1284fa6e18c361c70b90c4494ffb11a3137b5bc1cef5e1e55bd06c320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bbfd267cb46caec7297f3f8f896b1a32500fc510a1413cb7fd41ef19fa9ea9b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c7bdf96707ab2ea09ee998bb4b0961bfa096e6c54bec82a216cc16c333100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003df9c5a290e8cc3a7f42ce77f76918ac7445d9a2a2a6d7945c2fe3ed09546b9f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f14447b9974962eefce0f6aa38fe44c7aa4460e5e5b727c2890eb1f5518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014e1a483622356ca995eaa77f8ffe77f2a3ef25e1badcf297e5b8efbd1c406440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059bb055e390b9c313af94ee6abd2cd26cd7f10e1ed4d744d9cebc13ef3e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f86493cc77463a12176483fb9d285716831e8999775c414053ad2219501f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d149cd6dc6aa31b6c83a47630c35508a3ddedc92e14b6c4e5722dc71490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd8e8f9fc792bf91e7ccac1e056dac52d93a5eacfed15e379424e79a7cc9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1d5685589cbe0e2afab47a4729322f53522806e1ee1c018b2bf033f2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf412b7b0b762ab05ce9ba7c2e6cc815d8e7790428546c264e0e7ca00e20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c109dc1cbb93ea8cee0ed218b02f139a8f3c398e06451fbb5fb33ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e4d46d5c26d8aa6e079d7fc6fe5dd41ce2945bfa88b341a457e93a86380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a41258379a0c383b154fdb6154afcdd8d69b076700b017a2c1d76500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000396c34bacfd412c619e9187fc8fe7eaf5443d74415ca2ab5a8691ef8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136d67a2f6ed815fe178f6a1cb2f876cba2c1735d23e85c70ff6f5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c5cd49e68bbcbc64522e0adcc26bd24c368dc80fd4df515f093e9e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d85de917e9e4b960b048cd02a54fb8c535596cbddf5de4aa1e7e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ab250d866f24ee6109877aca12af4fde2f47bb8e22724bd4dc5d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223ab1aabdd18b4861c14bb7b896518895c6692089e5cb24202f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d967e5e6bd1ca71c05ff5949aa52cfa4e64e356e1f0ec582934000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7e69648b03a0cc504183bd017df772f361333ee50d8c9680800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c61b7709856e2543612ba119fc67e16b04649cbec06d5a37c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f00d2594dc163b46a6e830a29a4344171848ce1c88fa25300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ae56898334c21411515146049fcc756af8fc3311902b4658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b12309ea09e83586ece7fbe5ab0ee5d91569bf770d0195000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163a834398b58e5f376fcdc071af21a17ab49784c358ab80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047c7a37a7c0e9bff516c6f75f29c6ebbfe91be83eab1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000522a903ef3f9b1aedf1f023f2df792fa129608d133bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016159bb0dfd67f208c1dd991b14721bdbbcf55e1f1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9a73b50392f70ba86331f2649ab7f8518c652a1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005159a0ab6d220bb5a8c25643ceea290a4590c56700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f76809f958299c6ccc68efe7723b678d5abad99000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db8e60f074112a5af80b8198ba76ba22af21d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326324f5dc019b60fddc6525dfc607533c2ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a576ef72bfc496d786fa1518f9d68d0a1660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a8ab45f159868a0bcf24c46f9260de2fd20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000227db014a252d19215699e4cf13b3d99a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002faa4be86773747722f3d41ac94dc231c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cfa15696673d688d70e3fc8228c6fca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199e96974e6894ff588cbde0c29f160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2d9234538228fc7db3167b0b044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008108d7984d0e7db0236a69560c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000365f2ebf629e529ee52cf882cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012548418d2b76d0a26fc133f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000447e6ca5c8d4cff0279c940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c17f7976658cfedd95 0x724dd6d537f1e19bf793bc89e7f8276a73d6f520f6bb749675ad44f2a11b935894df21546635be84f08bd9e0282c0bd221e626d49 0x35adcf9812971bccbf58385794b8cb5eafc153c8c98bd4ca7eeeccb6d82680eb61cdb3ee10916b46a4515679deb17bf7a6474e2d9,
  BSMonomPM.mk 56 0x2ae473d5cea8baf55 0xde6f8411b2cad828ec2 true 0x25c11c6b9fa77636612f1fc823d14671de372c32323d7339b3b8c46f3289b2b82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019947e7837b954161b2ef1a2274923e0d57f101fba6a83982afecfc21a0b17777800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005038a3635c9f5351db4bfac252d0806ce3f1f6af1f75af191e5068240776e68918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5f3a185f57b488f18a8c4b1d5377d7748cb8a8a0df34f8480a0d36e5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000734867a7e689c0f045ec42076a2886c49e65885d6c767035e39c9858a73deb848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001593a56dc2699f036fd38f03b45bc1a0eb09bf7a0e2723815c155e985b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cc86e9e186438a41237e43a271c4fdded0a844e3f3ae2c54d96b1ce85004d3740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072dda77fa41e8531933237433c98eca612ed22ee5ba986d6e3d5b31c59100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ecef344bb5f6f48367d991bc0ba42f79990a5f2b2f04a759e8ef476971dc0a5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea126640b0c1eac42cec4d01877f8dff712d07cde4b0974030d3bcdebd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe6ccf5a56197feaf0b333919651925473ca9f24eaae3bc6d6906075855b1c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3c52f0accf2b42c6306755d9a9d587f70f12ba525dd59ca53b3a863b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d1fbe8075cb8324f2e3cb8fc84a23e2afbeb10d3a71808a4157c9901d2a120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000962bf58540df1153282b952b6a83affa3bc5a7e752dc45f09dff22607b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac150a81de2c1e906f6e7e7aa72fdd5f1aff3e62b3c5c4b9dd7f546613af800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bbb445c83efbcf9f258c6de59569c043a61dc513067fed41fa7c483b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c108884c50f84596f4e45b53cb525ee897933d3935634d691e6072a7ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103f12c1d3c03b1134a93693333e3badb6118b9f39c8e6bbb23a2371e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024df1fbeff34c3860a736e8797d5847a5780cdb5b8448e419a9414d67d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000324cd4bed4e1106ab213561069b63376a169c89df7dce70eedc05b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e687e85ec3b2a9607788ff285c3265ea73dd38b93629c113a213474c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071f1d9a0aecb2a2b11bba06cce61ba46796c410b3891c52471b33c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd2bc699af64b88d8b1a001c354418260eca131b5f54c7f0c0422a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0a5aa1383d9dff968f60779a305aab1318ce9e5535dec57d12b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023b9e739428c74853dc4c860386c9989d7e0089b97cdd921f95a3500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f671f203478b43c10cbb6b84b9a58f7a8167e4c22f0fb1c8ce900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016118e23cfcf28d8e6d9f8195faaca1dce446abdcba3183b78ca8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f09e5856a4e69dbb57d095fbd7666b41cb263ec8f81dcb2d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ace2bbb8458966db64f39dac3423ec01648c93d8e8a2e5e94a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4115a60bd255e113c64947719b1af55fe2d00c8b6ca2218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042ed2748634deb2bfecac20c5351a47b06bf98cb997e1f19c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000674b20b13cf2a808405cc37dbac6012395f388996590f5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145e1a1dfd2578fc3a246497e20ded6942ab7604cf53504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d3a6fb94e629e35fcb87a300d29e1f1e54fe97b42a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d41f83a52833d4ac85c40f54919f008bd2429497e5700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efb486baff52d6f8ad58270e5015391aefe6c4b6b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e158b6a8ce5a46c949816386e6db76eede3e13fea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b32797b35d9fbde804eb5465c3ac1c1d27fe036b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0c54410dc5640260aabfc85ca893b2adf974ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaa6018713c82f836a39a4523a128d9544700d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003297e4b4ccd916e06492ec287609783253f516000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015be2cc935b0e515fc3eeaf434afcbb1a5204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b3e8d89d374c4af7c66f1d822a2ac1477800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dfbcbade4156e9e45be73c5713fa309260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030006563a25a65471edf7713831718e8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a3815eb8ceff17e0ef600aec6b0ee3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019594c1977a02639c69fcb272be9150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2791fa1966df4db0b87d69efb29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c682cdd986cb17e626c8401ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ae436388c572e75e11b741580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111641dca4f3d7206d920d240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408c528b8aa0f624ea920c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128a3c52455b6452ce7e 0x49ee42bf76de4e88878d13bbd6c8a48f47ce7af4f2c645b8f13c8cb68f2a38410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098eb1ef3bedb67db39b64acc7b8919b4b82e1a599c7073f247282bd01491ca0ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032e239399f0e23ff87e485f09ec988e893a65a94da91ab29eb236b188ec678938c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068631bf50628808c9def043f238a979ded723a472bae251b19dd827024988a46c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000550c402ae8d3cd22f6f557b6135eeddd9c327cad5996ea95e3c87b9468c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e45ed29abcee592994569a6b26b7f3230815b56dd47f5068e64eb594a99c71b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039caba019b9ee76af0c6470059aad4949689bfb16924794dc390de23709a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000458131a2e281954dce0d841c3995614b658c48a13e76d2097efeb1ce5c5bd0f2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4a593086c4120e731a7241055eeadebb1382dd21473f1c83f2d74d16a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c90d3d42fa0eebc53794b00b7eeebe0701f8cc1a6ef4789875da2465302ba8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100ed2d87d4b0c51da7a858500c25bda4995ce050c02d3f845acd8c9880c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081e7fd3aea8a6c26cb2ef3250c158afc3664db94baf2b84b5b5613446a11d88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb01b9ca18aae3ef5b254f12e55faf9735c9cf7581de71ec5dca271b3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9c23418edae2bd9eb53623aa292402df3d6c01d0f89219cca9855290ce850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000639f96145dd69b90f7028517b427a883e09fbd69a7a7588ae968a47a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c388fb83bd6179640f80e7d43b9ee2b8e3da79b7c06f2ac7d5736388ed0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020936dbd662ca6a23610ab3080d6a4994584a008c648054ec72e9ea3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077ab916aecba22607ec8b59156f5e62a5531a4112c3e3a14ec559ad166c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007715219cedcb15b6aa897ab6897b879e8788b3e888b27baed026cdc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaa6fa54d2cf57a92f62fb2db183f6b0cbba178e399ba366dec708e98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a717cad68072bb165bd9633e0029b64f06a7e50d799651ef103f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be0cb8817476f0bb7d2b8d9c606b898370556d2720e2e34fa173848d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002661b103081d6f92323a5502ed61dbe70c558d2a7e2b5bb3f5c5380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6a5938e7dadbe98b368af193b5504ef81b7994d549be60fb28be08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000385e62ae1e9abb6ec0333ef9a13f045052ebc38818c9d31dae08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000739f0d631b3f1c7765f9db6732e9a27a1846593b61d9fdabdcad5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ef26cb127f84abc75dc775f8590a87b3b35e6b63acc393b9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f98365def6d18dca39829671b1a2527b8fb461f2957d6b3e5e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035cab23a5d174b3092bfd941f2b46471d512451ba1f6e98ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb368bf055e21399407c868a1ad1c0325fad999dd94768e05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002340cba012d3434c9a82b46c623a7af02f86f130ef6f9ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009843f38992f044677eb9e91f715278fe0040d24ca2ebc44800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011aea1d27936d8267f31b5906a0ae1f94ad9b55c4f3a16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028f48655d8b422095547035ed9ee8cf5d125110f7e056a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006be69fedd63eef3c1627ea95ab90e2668f6597820488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000887bd29c42d10c1e0258ce401f998a1ef067acc5d7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eee03ce86f7a340e78d54f80ed86a1000064324b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015af05e21bcc2390e4a7c3c88c5b4df95bec171348000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068b9c2e5727b210dc0e71129cc5af118b4ac184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002939baff19e8a3121427e4ed71a50aa2f4dd2f48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0c7524e680c24fd6ee2a1571f258117c3340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000392cb6e8ba6aef90430a4e9f53c469f3fc944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae7798bdce1e2a1de0202241743b336bc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038018fdffdde310a158034214105ef3db3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd57b078ce4cf4aa71b0efc973cc207c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024feaff2111128b8a9b859f4cc1952a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141372405cdd751c1a0726cefe1e720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f313014845dda989ad1409570b8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000731c512375839f749621e9786c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346c985c1a8beda6fdc40f39e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001109104d52a80c8b70b76e4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00f9fd62d831588125b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ec6e79b2b84ede7d76 0x275f6f17af53eb465a0372ab5c7479a9b4d8f48fc1d3a57a5d488933b5831aafe78a4d17482d3dd90f2f50fd5e3a082f053b4784a 0x53b03fb993f098d9cea635c3216107163095939152be865c7ae68bdcbd4c4852175242e4010b3366d038bfc15546d5f14e7e34e6e
]

private theorem c2_LHA_4_hne :
    (bsSlice 16 4 raw_sep_bpL_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LHA_4_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 16 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_4_r0) = true := by decide +kernel

private theorem c2_LHA_4_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (16 + 1) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_4_r1) = true := by decide +kernel

private theorem c2_LHA_4_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (16 + 2) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_4_r2) = true := by decide +kernel

private theorem c2_LHA_4_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((16 + 2) + 1) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_4_r3) = true := by decide +kernel

private theorem c2_LHA_4_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 16 4 raw_sep_bpL_cH_2a_uvs) c2_LHA_4_pms = true := by decide +kernel

private theorem c2_LHA_4_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 8080098792893 = true := by decide +kernel

private theorem c2_LHA_4_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 1590786495402 = true := by decide +kernel

private theorem c2_LHA_4_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 67208152439 = true := by decide +kernel

private theorem c2_LHA_4_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 2398534517 = true := by decide +kernel

private theorem c2_LHA_4_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 1144124375 = true := by decide +kernel

private theorem c2_LHA_4_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 578372434 = true := by decide +kernel

private theorem c2_LHA_4_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 244076317 = true := by decide +kernel

private theorem c2_LHA_4_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 93560994 = true := by decide +kernel

private theorem c2_LHA_4_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 35469306 = true := by decide +kernel

private theorem c2_LHA_4_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4.1 6936222 = true := by decide +kernel

private theorem c2_LHA_4_hj :
    bsCheckConv80JoinFast c2_LHA_4_pms ((c2_LHA_4_r0 ++ c2_LHA_4_r1) ++ (c2_LHA_4_r2 ++ c2_LHA_4_r3)) st_LHA_ccc4 (8080098792893 + 1590786495402) (67208152439 + 2398534517) (1144124375 + 578372434) (244076317 + 93560994) (35469306 + 6936222) = true := by decide +kernel

theorem cert_LHA_ccc4 :
    bTube2DEq (fStageC2Chunk false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_ccc4 = true :=
  cert_fStageC2Chunk_v10 false 16 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a
    c2_LHA_4_r0 c2_LHA_4_r1 c2_LHA_4_r2 c2_LHA_4_r3 c2_LHA_4_pms st_LHA_ccc4 8080098792893 1590786495402 67208152439 2398534517 1144124375 578372434 244076317 93560994 35469306 6936222
    eq_pURev_bpH_cH_2a c2_LHA_4_hne c2_LHA_4_hp0 c2_LHA_4_hp1 c2_LHA_4_hp2 c2_LHA_4_hp3 c2_LHA_4_hpm c2_LHA_4_hs0 c2_LHA_4_hs1 c2_LHA_4_hs2 c2_LHA_4_hs3 c2_LHA_4_hs4 c2_LHA_4_hs5 c2_LHA_4_hs6 c2_LHA_4_hs7 c2_LHA_4_hs8 c2_LHA_4_hs9 c2_LHA_4_hj

end TruthMines.UnconditionalPrimeGaps
