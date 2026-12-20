import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_ccc5_p0 : List (List Int) := [
  [
    Int.negSucc 2399417221710, Int.ofNat 4670178120654, Int.negSucc 4289797461595, Int.ofNat 3680910548430, Int.negSucc 2897546280415, Int.ofNat 2030646824308, Int.negSucc 1196166838495, Int.ofNat 505854042477,
    Int.negSucc 33545421381, Int.negSucc 205977055645, Int.ofNat 254918330196, Int.negSucc 189257986689, Int.ofNat 86969288522, Int.negSucc 2902571526, Int.negSucc 40588761057, Int.ofNat 47547964662,
    Int.negSucc 34511315737, Int.ofNat 17518308871, Int.negSucc 5496935127, Int.ofNat 88738893, Int.ofNat 971799095, Int.negSucc 471344845, Int.negSucc 6364579, Int.ofNat 106013726,
    Int.negSucc 26293583, Int.negSucc 26010003, Int.ofNat 19379118, Int.ofNat 5458207, Int.negSucc 9018781, Int.ofNat 1233999, Int.ofNat 5730865, Int.negSucc 3669747,
    Int.negSucc 301056, Int.ofNat 3678737, Int.negSucc 3386899, Int.ofNat 2861176, Int.negSucc 2235348, Int.negSucc 2520426, Int.ofNat 2604307, Int.negSucc 7595275,
    Int.ofNat 4097144, Int.ofNat 1249651, Int.negSucc 2768033, Int.ofNat 9291587, Int.negSucc 2658659, Int.negSucc 3367977, Int.ofNat 3711611, Int.negSucc 4677884,
    Int.negSucc 1367816, Int.ofNat 9103879, Int.ofNat 452209, Int.negSucc 9588605, Int.negSucc 1646697, Int.ofNat 4561351, Int.negSucc 389711, Int.negSucc 2400433,
    Int.ofNat 865986, Int.ofNat 2057938, Int.ofNat 1325084, Int.ofNat 559898, Int.negSucc 549096, Int.negSucc 1268997, Int.negSucc 1140765, Int.negSucc 623720,
    Int.negSucc 5691, Int.ofNat 429688, Int.ofNat 511774, Int.ofNat 364404, Int.ofNat 178290, Int.ofNat 45057, Int.negSucc 36506, Int.negSucc 60085,
    Int.negSucc 49046, Int.negSucc 34838, Int.negSucc 18726, Int.negSucc 8770, Int.negSucc 3985, Int.negSucc 1233, Int.negSucc 529, Int.negSucc 102
],
  [
    Int.ofNat 854729599324, Int.negSucc 1675749382957, Int.ofNat 1568434408337, Int.negSucc 1376061197856, Int.ofNat 1098158089349, Int.negSucc 758822154173, Int.ofNat 407222340336, Int.negSucc 102932531110,
    Int.negSucc 106363957429, Int.ofNat 202579704613, Int.negSucc 201273417702, Int.ofNat 141003058271, Int.negSucc 65034308370, Int.ofNat 5044342719, Int.ofNat 26079318074, Int.negSucc 31732681840,
    Int.ofNat 23259795979, Int.negSucc 11774395892, Int.ofNat 3560505412, Int.ofNat 86597316, Int.negSucc 721639581, Int.ofNat 296330778, Int.ofNat 53392540, Int.negSucc 95190661,
    Int.ofNat 12480487, Int.ofNat 38431336, Int.negSucc 20448757, Int.negSucc 3919263, Int.ofNat 14095109, Int.negSucc 4160325, Int.negSucc 957541, Int.ofNat 1182590,
    Int.ofNat 1928843, Int.ofNat 1792958, Int.negSucc 5634761, Int.ofNat 8203946, Int.negSucc 6214285, Int.negSucc 5617913, Int.ofNat 6415670, Int.negSucc 15357207,
    Int.ofNat 7558684, Int.ofNat 2890992, Int.negSucc 5226245, Int.ofNat 18207574, Int.negSucc 5364710, Int.negSucc 6468244, Int.ofNat 7279560, Int.negSucc 9524578,
    Int.negSucc 2474668, Int.ofNat 18258284, Int.ofNat 590401, Int.negSucc 19134947, Int.negSucc 3117668, Int.ofNat 9028106, Int.negSucc 774196, Int.negSucc 4745951,
    Int.ofNat 1697263, Int.ofNat 4119562, Int.ofNat 2664885, Int.ofNat 1132815, Int.negSucc 1155362, Int.negSucc 2571276, Int.negSucc 2202163, Int.negSucc 1268026,
    Int.negSucc 44087, Int.ofNat 920018, Int.ofNat 1003988, Int.ofNat 706747, Int.ofNat 382053, Int.ofNat 74733, Int.negSucc 75200, Int.negSucc 112732,
    Int.negSucc 104054, Int.negSucc 66848, Int.negSucc 37454, Int.negSucc 18151, Int.negSucc 7223, Int.negSucc 2876, Int.negSucc 841, Int.negSucc 286
],
  [
    Int.ofNat 4770668188273, Int.negSucc 9266696849370, Int.ofNat 8465682393653, Int.negSucc 7212712674726, Int.ofNat 5643100282030, Int.negSucc 3949065026957, Int.ofNat 2350255623341, Int.negSucc 1042830316275,
    Int.ofNat 147239509614, Int.ofNat 320584088922, Int.negSucc 440681407823, Int.ofNat 348031324045, Int.negSucc 179614387850, Int.ofNat 33007104716, Int.ofNat 49114687002, Int.negSucc 69545441510,
    Int.ofNat 53776732087, Int.negSucc 28414031331, Int.ofNat 9256761524, Int.negSucc 238151812, Int.negSucc 1681296382, Int.ofNat 870752464, Int.negSucc 22908426, Int.negSucc 178667254,
    Int.ofNat 50102079, Int.ofNat 56056998, Int.negSucc 40350395, Int.negSucc 3769325, Int.ofNat 22379178, Int.negSucc 7431188, Int.negSucc 3526566, Int.ofNat 3709686,
    Int.ofNat 2211549, Int.ofNat 202907, Int.negSucc 4998995, Int.ofNat 8651172, Int.negSucc 6839416, Int.negSucc 5519738, Int.ofNat 6555874, Int.negSucc 15337626,
    Int.ofNat 7594460, Int.ofNat 2900167, Int.negSucc 4996759, Int.ofNat 18132865, Int.negSucc 5657874, Int.negSucc 6274441, Int.ofNat 7262996, Int.negSucc 9743025,
    Int.negSucc 2080194, Int.ofNat 18302691, Int.negSucc 8141, Int.negSucc 19160620, Int.negSucc 2700255, Int.ofNat 9021948, Int.negSucc 938140, Int.negSucc 4701412,
    Int.ofNat 1790495, Int.ofNat 4137921, Int.ofNat 2631418, Int.ofNat 1090905, Int.negSucc 1212218, Int.negSucc 2592369, Int.negSucc 2163378, Int.negSucc 1252624,
    Int.negSucc 30357, Int.ofNat 950348, Int.ofNat 993910, Int.ofNat 694531, Int.ofNat 384135, Int.ofNat 64532, Int.negSucc 76903, Int.negSucc 110906,
    Int.negSucc 105604, Int.negSucc 65128, Int.negSucc 37189, Int.negSucc 17977, Int.negSucc 6895, Int.negSucc 2938, Int.negSucc 753, Int.negSucc 305
],
  [
    Int.negSucc 3524024490934, Int.ofNat 6764810986395, Int.negSucc 5959544149921, Int.ofNat 4759606933819, Int.negSucc 3355687452869, Int.ofNat 1966669619584, Int.negSucc 792603021712, Int.negSucc 31959686481,
    Int.ofNat 467176799808, Int.negSucc 567090609601, Int.ofNat 448605672047, Int.negSucc 244116571683, Int.ofNat 58068750305, Int.ofNat 56002725638, Int.negSucc 93657078094, Int.ofNat 80251848910,
    Int.negSucc 47859723708, Int.ofNat 19211951650, Int.negSucc 3045317004, Int.negSucc 2241686978, Int.ofNat 1993972019, Int.negSucc 586733130, Int.negSucc 148301821, Int.ofNat 182190585,
    Int.negSucc 13731570, Int.negSucc 50637317, Int.ofNat 23329038, Int.ofNat 15976677, Int.negSucc 13609641, Int.negSucc 1338744, Int.ofNat 10694330, Int.negSucc 5419139,
    Int.negSucc 784617, Int.ofNat 5869943, Int.negSucc 5710980, Int.ofNat 5650746, Int.negSucc 5288033, Int.negSucc 4429531, Int.ofNat 4886534, Int.negSucc 14970278,
    Int.ofNat 8694305, Int.ofNat 2263737, Int.negSucc 4984045, Int.ofNat 18574518, Int.negSucc 6245235, Int.negSucc 6257825, Int.ofNat 7455123, Int.negSucc 9947834,
    Int.negSucc 1619638, Int.ofNat 18272530, Int.negSucc 798911, Int.negSucc 19266837, Int.negSucc 2073871, Int.ofNat 9176248, Int.negSucc 1341871, Int.negSucc 4677717,
    Int.ofNat 2075803, Int.ofNat 4144003, Int.ofNat 2541617, Int.ofNat 973898, Int.negSucc 1244844, Int.negSucc 2570274, Int.negSucc 2226094, Int.negSucc 1176636,
    Int.ofNat 64118, Int.ofNat 899751, Int.ofNat 1012389, Int.ofNat 706874, Int.ofNat 338198, Int.ofNat 73949, Int.negSucc 78934, Int.negSucc 120236,
    Int.negSucc 97259, Int.negSucc 67376, Int.negSucc 35958, Int.negSucc 16768, Int.negSucc 7418, Int.negSucc 2349, Int.negSucc 953, Int.negSucc 196
],
  [
    Int.negSucc 3266375506371, Int.ofNat 6397238023559, Int.negSucc 5988663913910, Int.ofNat 5311420150917, Int.negSucc 4399773307993, Int.ofNat 3335647489171, Int.negSucc 2244370273286, Int.ofNat 1265414457457,
    Int.negSucc 510933467121, Int.ofNat 32509515152, Int.ofNat 187925515266, Int.negSucc 220649253706, Int.ofNat 154932043361, Int.negSucc 66975314026, Int.ofNat 1670748065, Int.ofNat 28117880887,
    Int.negSucc 30463046593, Int.ofNat 20185620347, Int.negSucc 9013231447, Int.ofNat 2104441781, Int.ofNat 450061230, Int.negSucc 635310686, Int.ofNat 208923034, Int.ofNat 46827983,
    Int.negSucc 62468780, Int.ofNat 12397735, Int.ofNat 16173701, Int.negSucc 6027970, Int.negSucc 1311070, Int.ofNat 3099072, Int.ofNat 2872542, Int.negSucc 4154817,
    Int.ofNat 2628799, Int.ofNat 3210650, Int.negSucc 6008536, Int.ofNat 6867241, Int.negSucc 5878395, Int.negSucc 4661451, Int.ofNat 4935746, Int.negSucc 14470972,
    Int.ofNat 8714343, Int.ofNat 2065195, Int.negSucc 4314678, Int.ofNat 18387817, Int.negSucc 6996045, Int.negSucc 5758056, Int.ofNat 7437006, Int.negSucc 10432322,
    Int.negSucc 718010, Int.ofNat 18290426, Int.negSucc 2181039, Int.negSucc 19247628, Int.negSucc 1081816, Int.ofNat 9111712, Int.negSucc 1755461, Int.negSucc 4526743,
    Int.ofNat 2308313, Int.ofNat 4153513, Int.ofNat 2453464, Int.ofNat 879091, Int.negSucc 1362552, Int.negSucc 2620090, Int.negSucc 2145093, Int.negSucc 1122485,
    Int.ofNat 93216, Int.ofNat 955058, Int.ofNat 999086, Int.ofNat 676636, Int.ofNat 337261, Int.ofNat 56535, Int.negSucc 84727, Int.negSucc 116609,
    Int.negSucc 99106, Int.negSucc 64558, Int.negSucc 34911, Int.negSucc 16404, Int.negSucc 6796, Int.negSucc 2388, Int.negSucc 819, Int.negSucc 211
],
  [
    Int.ofNat 5016067318785, Int.negSucc 9673947380787, Int.ofNat 8645725312894, Int.negSucc 7084631082305, Int.ofNat 5207964251648, Int.negSucc 3283733724189, Int.ofNat 1579193038864, Int.negSucc 298811523863,
    Int.negSucc 465175373235, Int.ofNat 747232084437, Int.negSucc 680650193761, Int.ofNat 439883325554, Int.negSucc 179288988091, Int.negSucc 7024696521, Int.ofNat 92647448419, Int.negSucc 99545354917,
    Int.ofNat 67901820543, Int.negSucc 31688777115, Int.ofNat 7853981092, Int.ofNat 1761345395, Int.negSucc 2757489219, Int.ofNat 1091370978, Int.ofNat 93084613, Int.negSucc 280481451,
    Int.ofNat 61937197, Int.ofNat 82110378, Int.negSucc 54589794, Int.negSucc 7196847, Int.ofNat 28835310, Int.negSucc 8440648, Int.negSucc 6449782, Int.ofNat 5047089,
    Int.ofNat 3486822, Int.negSucc 2389965, Int.negSucc 3677408, Int.ofNat 8352419, Int.negSucc 8001704, Int.negSucc 4326916, Int.ofNat 5454920, Int.negSucc 14322637,
    Int.ofNat 8661087, Int.ofNat 2164942, Int.negSucc 3561899, Int.ofNat 17907043, Int.negSucc 7767240, Int.negSucc 5063383, Int.ofNat 7255743, Int.negSucc 10954814,
    Int.ofNat 524249, Int.ofNat 18130006, Int.negSucc 3964500, Int.negSucc 19060071, Int.ofNat 154972, Int.ofNat 8962235, Int.negSucc 2252690, Int.negSucc 4317262,
    Int.ofNat 2592134, Int.ofNat 4154471, Int.ofNat 2351564, Int.ofNat 748353, Int.negSucc 1530211, Int.negSucc 2654584, Int.negSucc 2034606, Int.negSucc 1073557,
    Int.ofNat 142322, Int.ofNat 1027886, Int.ofNat 969590, Int.ofNat 642881, Int.ofNat 337646, Int.ofNat 31220, Int.negSucc 90063, Int.negSucc 111548,
    Int.negSucc 102275, Int.negSucc 60355, Int.negSucc 33717, Int.negSucc 16101, Int.negSucc 5831, Int.negSucc 2579, Int.negSucc 579, Int.negSucc 265
],
  [
    Int.ofNat 908070963214, Int.negSucc 1900467547588, Int.ofNat 2111163235369, Int.negSucc 2339768062006, Int.ofNat 2458253379201, Int.negSucc 2372675810793, Int.ofNat 2060182250845, Int.negSucc 1574648822183,
    Int.ofNat 1021195384856, Int.negSucc 513743271237, Int.ofNat 135274202475, Int.ofNat 83292768046, Int.negSucc 160778185818, Int.ofNat 145830992649, Int.negSucc 91980158430, Int.ofNat 38770542124,
    Int.negSucc 4867531352, Int.negSucc 8503289932, Int.ofNat 8890557757, Int.negSucc 4750804273, Int.ofNat 1204691992, Int.ofNat 299984699, Int.negSucc 399956858, Int.ofNat 104693261,
    Int.ofNat 63440631, Int.negSucc 47233863, Int.negSucc 4602597, Int.ofNat 24639043, Int.negSucc 6262900, Int.negSucc 7265641, Int.ofNat 8954231, Int.negSucc 2454228,
    Int.negSucc 499050, Int.ofNat 2467411, Int.negSucc 3326135, Int.ofNat 4931468, Int.negSucc 6908456, Int.negSucc 2685141, Int.ofNat 3429644, Int.negSucc 13537335,
    Int.ofNat 9915205, Int.ofNat 1377106, Int.negSucc 3063359, Int.ofNat 17947519, Int.negSucc 8771731, Int.negSucc 4591670, Int.ofNat 7275447, Int.negSucc 11302621,
    Int.ofNat 1754005, Int.ofNat 17703014, Int.negSucc 5872852, Int.negSucc 18786572, Int.ofNat 1585499, Int.ofNat 8870082, Int.negSucc 2977109, Int.negSucc 4083795,
    Int.ofNat 3062680, Int.ofNat 4131910, Int.ofNat 2164729, Int.ofNat 535830, Int.negSucc 1643738, Int.negSucc 2642779, Int.negSucc 2031586, Int.negSucc 952060,
    Int.ofNat 270260, Int.ofNat 1008652, Int.ofNat 968888, Int.ofNat 635225, Int.ofNat 287767, Int.ofNat 26795, Int.negSucc 93762, Int.negSucc 118782,
    Int.negSucc 94753, Int.negSucc 60072, Int.negSucc 31994, Int.negSucc 14440, Int.negSucc 5988, Int.negSucc 2012, Int.negSucc 686, Int.negSucc 173
],
  [
    Int.negSucc 5066661149776, Int.ofNat 9816443512287, Int.negSucc 8894862242370, Int.ofNat 7461586568179, Int.negSucc 5682245202643, Int.ofNat 3787104117781, Int.negSucc 2033349506857, Int.ofNat 643599373515,
    Int.ofNat 254544011311, Int.negSucc 659076982904, Int.ofNat 678834489644, Int.negSucc 481336921990, Int.ofNat 228677486771, Int.negSucc 30025104388, Int.negSucc 73700655099, Int.ofNat 95066639816,
    Int.negSucc 71043601290, Int.ofNat 36609928258, Int.negSucc 11487297047, Int.negSucc 93844356, Int.ofNat 2439133743, Int.negSucc 1293907907, Int.ofNat 109776374, Int.ofNat 234313409,
    Int.negSucc 102369516, Int.negSucc 29964443, Int.ofNat 44087398, Int.ofNat 931676, Int.negSucc 16594015, Int.ofNat 6686799, Int.ofNat 7484609, Int.negSucc 8176265,
    Int.ofNat 2761404, Int.ofNat 2966891, Int.negSucc 4543672, Int.ofNat 4321934, Int.negSucc 6269012, Int.negSucc 2304634, Int.ofNat 2138183, Int.negSucc 12087584,
    Int.ofNat 10403754, Int.ofNat 636557, Int.negSucc 1976589, Int.ofNat 17456881, Int.negSucc 9922846, Int.negSucc 3711534, Int.ofNat 7125572, Int.negSucc 11726216,
    Int.ofNat 3306224, Int.ofNat 17022836, Int.negSucc 8183660, Int.negSucc 18191772, Int.ofNat 3285045, Int.ofNat 8532347, Int.negSucc 3764268, Int.negSucc 3685372,
    Int.ofNat 3548592, Int.ofNat 4047981, Int.ofNat 1956439, Int.ofNat 323101, Int.negSucc 1800773, Int.negSucc 2651095, Int.negSucc 1960543, Int.negSucc 819847,
    Int.ofNat 376180, Int.ofNat 1022221, Int.ofNat 958752, Int.ofNat 605374, Int.ofNat 249989, Int.ofNat 15586, Int.negSucc 101142, Int.negSucc 120572,
    Int.negSucc 89810, Int.negSucc 58555, Int.negSucc 29681, Int.negSucc 13241, Int.negSucc 5674, Int.negSucc 1650, Int.negSucc 694, Int.negSucc 113
]
]

private def st_HH_ccc5_p1 : List (List Int) := [
  [
    Int.ofNat 543574156287, Int.negSucc 915132801534, Int.ofNat 445582469706, Int.ofNat 195885600322, Int.negSucc 842117698547, Int.ofNat 1334072364539, Int.negSucc 1566733491719, Int.ofNat 1515825103470,
    Int.negSucc 1236658837441, Int.ofNat 836674344946, Int.negSucc 433926962397, Int.ofNat 118360913434, Int.ofNat 69607911994, Int.negSucc 138316702271, Int.ofNat 126743380473, Int.negSucc 80874415565,
    Int.ofNat 35364724240, Int.negSucc 6515094410, Int.negSucc 4835201354, Int.ofNat 5434319433, Int.negSucc 2524711056, Int.ofNat 241570687, Int.ofNat 471713438, Int.negSucc 276162818,
    Int.negSucc 15394343, Int.ofNat 102419642, Int.negSucc 37251572, Int.negSucc 18493554, Int.ofNat 24536072, Int.negSucc 1609675, Int.negSucc 8090856, Int.ofNat 2210095,
    Int.ofNat 6100033, Int.negSucc 4670060, Int.negSucc 2293236, Int.ofNat 6313005, Int.negSucc 8525657, Int.negSucc 2055690, Int.ofNat 2417936, Int.negSucc 10892528,
    Int.ofNat 9970833, Int.ofNat 563614, Int.negSucc 474066, Int.ofNat 16043987, Int.negSucc 10861826, Int.negSucc 2372259, Int.ofNat 6554267, Int.negSucc 12080149,
    Int.ofNat 5239161, Int.ofNat 15933155, Int.negSucc 10894065, Int.negSucc 17096666, Int.ofNat 5203076, Int.ofNat 7798248, Int.negSucc 4481241, Int.negSucc 3088852,
    Int.ofNat 3944663, Int.ofNat 3930289, Int.ofNat 1743836, Int.ofNat 111668, Int.negSucc 2022874, Int.negSucc 2685346, Int.negSucc 1759627, Int.negSucc 714925,
    Int.ofNat 431892, Int.ofNat 1120337, Int.ofNat 909467, Int.ofNat 542063, Int.ofNat 252146, Int.negSucc 20358, Int.negSucc 109041, Int.negSucc 110763,
    Int.negSucc 94081, Int.negSucc 52084, Int.negSucc 27841, Int.negSucc 12821, Int.negSucc 4341, Int.negSucc 1919, Int.negSucc 380, Int.negSucc 184
],
  [
    Int.ofNat 4954492449891, Int.negSucc 9626133427950, Int.ofNat 8800604649848, Int.negSucc 7507007867660, Int.ofNat 5880709241159, Int.negSucc 4114710805098, Int.ofNat 2432065646539, Int.negSucc 1036834450932,
    Int.ofNat 61675908130, Int.ofNat 464017828472, Int.negSucc 610634168501, Int.ofNat 511557100834, Int.negSucc 311250987523, Int.ofNat 120762095144, Int.ofNat 3251006452, Int.negSucc 54123965910,
    Int.ofNat 54592964381, Int.negSucc 34072784565, Int.ofNat 13626027761, Int.negSucc 1824972139, Int.negSucc 1895655624, Int.ofNat 1518444377, Int.negSucc 368642381, Int.negSucc 176082195,
    Int.ofNat 162820342, Int.negSucc 1146965, Int.negSucc 54448888, Int.ofNat 27087236, Int.ofNat 11194382, Int.negSucc 14521618, Int.ofNat 3063182, Int.ofNat 3034459,
    Int.ofNat 726611, Int.negSucc 3705954, Int.ofNat 697050, Int.ofNat 3139958, Int.negSucc 8819190, Int.ofNat 156654, Int.ofNat 591585, Int.negSucc 9467881,
    Int.ofNat 10646977, Int.ofNat 27127, Int.ofNat 616620, Int.ofNat 14732284, Int.negSucc 11624501, Int.negSucc 1227700, Int.ofNat 5940635, Int.negSucc 11958787,
    Int.ofNat 7118372, Int.ofNat 14145378, Int.negSucc 13499836, Int.negSucc 15533794, Int.ofNat 7079960, Int.ofNat 6967941, Int.negSucc 5290277, Int.negSucc 2431059,
    Int.ofNat 4480945, Int.ofNat 3746337, Int.ofNat 1457426, Int.negSucc 187340, Int.negSucc 2201028, Int.negSucc 2611919, Int.negSucc 1667811, Int.negSucc 569944,
    Int.ofNat 591889, Int.ofNat 1112506, Int.ofNat 870723, Int.ofNat 520199, Int.ofNat 199986, Int.negSucc 36234, Int.negSucc 110478, Int.negSucc 114873,
    Int.negSucc 87167, Int.negSucc 49360, Int.negSucc 25788, Int.negSucc 11098, Int.negSucc 4107, Int.negSucc 1528, Int.negSucc 371, Int.negSucc 138
],
  [
    Int.negSucc 2148468082340, Int.ofNat 3992154446995, Int.negSucc 3142615920809, Int.ofNat 1928235365265, Int.negSucc 602479202420, Int.negSucc 569581093718, Int.ofNat 1378974454594, Int.negSucc 1725921718936,
    Int.ofNat 1638672626081, Int.negSucc 1250297409127, Int.ofNat 742548216046, Int.negSucc 280786374600, Int.negSucc 33873093145, Int.ofNat 178772133887, Int.negSucc 191790531352, Int.ofNat 136256501262,
    Int.negSucc 68368053994, Int.ofNat 19719652967, Int.ofNat 2851998219, Int.negSucc 7136187238, Int.ofNat 4024060349, Int.negSucc 694814609, Int.negSucc 581044062, Int.ofNat 438986036,
    Int.negSucc 18741143, Int.negSucc 122226903, Int.ofNat 54405779, Int.ofNat 29957313, Int.negSucc 34179903, Int.ofNat 3270869, Int.ofNat 15279665, Int.negSucc 10260625,
    Int.ofNat 800754, Int.ofNat 1611795, Int.negSucc 840734, Int.negSucc 565983, Int.negSucc 6413858, Int.ofNat 1491074, Int.negSucc 2356574, Int.negSucc 6574288,
    Int.ofNat 11170408, Int.negSucc 1156369, Int.ofNat 2103197, Int.ofNat 13126342, Int.negSucc 12386226, Int.ofNat 70633, Int.ofNat 5266838, Int.negSucc 11533033,
    Int.ofNat 8871563, Int.ofNat 11800533, Int.negSucc 16003034, Int.negSucc 13462715, Int.ofNat 8983861, Int.ofNat 5798379, Int.negSucc 6102869, Int.negSucc 1529385,
    Int.ofNat 5009676, Int.ofNat 3448792, Int.ofNat 1110732, Int.negSucc 497719, Int.negSucc 2329606, Int.negSucc 2553559, Int.negSucc 1568749, Int.negSucc 355197,
    Int.ofNat 727821, Int.ofNat 1078896, Int.ofNat 853282, Int.ofNat 479738, Int.ofNat 140431, Int.negSucc 41762, Int.negSucc 117114, Int.negSucc 117840,
    Int.negSucc 77623, Int.negSucc 48102, Int.negSucc 22889, Int.negSucc 9356, Int.negSucc 4097, Int.negSucc 935, Int.negSucc 487, Int.negSucc 37
],
  [
    Int.negSucc 4117797763081, Int.ofNat 8086298727175, Int.negSucc 7626277416771, Int.ofNat 6835926145049, Int.negSucc 5727445036576, Int.ofNat 4379575475509, Int.negSucc 2942660338179, Int.ofNat 1605599408150,
    Int.negSucc 538936170376, Int.negSucc 158654170136, Int.ofNat 485040931155, Int.negSucc 521565848308, Int.ofNat 391814448775, Int.negSucc 214131853150, Int.ofNat 68071180370, Int.ofNat 15135214678,
    Int.negSucc 41725112079, Int.ofNat 35176586504, Int.negSucc 18529428391, Int.ofNat 5327998307, Int.ofNat 752927599, Int.negSucc 1718837234, Int.ofNat 797880334, Int.ofNat 18881108,
    Int.negSucc 220417711, Int.ofNat 101688110, Int.ofNat 25699354, Int.negSucc 41771782, Int.ofNat 9107575, Int.ofNat 14413536, Int.negSucc 9409593, Int.negSucc 4006107,
    Int.ofNat 9795732, Int.negSucc 6848515, Int.negSucc 706859, Int.ofNat 2002544, Int.negSucc 7587294, Int.ofNat 1050715, Int.negSucc 2468134, Int.negSucc 3513733,
    Int.ofNat 9674419, Int.negSucc 1325623, Int.ofNat 4295867, Int.ofNat 10020223, Int.negSucc 12613775, Int.ofNat 1973472, Int.ofNat 3984499, Int.negSucc 10851287,
    Int.ofNat 10816047, Int.ofNat 8773009, Int.negSucc 18504822, Int.negSucc 10565447, Int.ofNat 10740164, Int.ofNat 4054726, Int.negSucc 6596000, Int.negSucc 375019,
    Int.ofNat 5325131, Int.ofNat 3055528, Int.ofNat 788305, Int.negSucc 767862, Int.negSucc 2542139, Int.negSucc 2495065, Int.negSucc 1300264, Int.negSucc 203310,
    Int.ofNat 800562, Int.ofNat 1140457, Int.ofNat 780865, Int.ofNat 406509, Int.ofNat 129093, Int.negSucc 74330, Int.negSucc 122872, Int.negSucc 107375,
    Int.negSucc 78437, Int.negSucc 41703, Int.negSucc 20415, Int.negSucc 8786, Int.negSucc 2896, Int.negSucc 1110, Int.negSucc 241, Int.negSucc 86
],
  [
    Int.ofNat 3480240000755, Int.negSucc 6587769018043, Int.ofNat 5538273185232, Int.negSucc 4005219190516, Int.ofNat 2268319401041, Int.negSucc 633760496694, Int.negSucc 637019855386, Int.ofNat 1389760807492,
    Int.negSucc 1609282433004, Int.ofNat 1407384533245, Int.negSucc 971469744399, Int.ofNat 495036772961, Int.negSucc 118704112354, Int.negSucc 97590654663, Int.ofNat 166564476592, Int.negSucc 142118159125,
    Int.ofNat 83565702226, Int.negSucc 31767742578, Int.ofNat 2555638639, Int.ofNat 6556602736, Int.negSucc 5196812924, Int.ofNat 1635797505, Int.ofNat 374960092, Int.negSucc 615553437,
    Int.ofNat 190772101, Int.ofNat 108939519, Int.negSucc 112950223, Int.ofNat 16529287, Int.ofNat 35375268, Int.negSucc 20122151, Int.negSucc 5340165, Int.ofNat 9293504,
    Int.ofNat 2073283, Int.negSucc 10758850, Int.ofNat 5494986, Int.negSucc 846123, Int.negSucc 9201049, Int.ofNat 3683455, Int.negSucc 3742209, Int.negSucc 1161886,
    Int.ofNat 8988835, Int.negSucc 1277208, Int.ofNat 5728449, Int.ofNat 6569236, Int.negSucc 11985867, Int.ofNat 3561353, Int.ofNat 2409076, Int.negSucc 9310103,
    Int.ofNat 12311862, Int.ofNat 4831772, Int.negSucc 20284874, Int.negSucc 7011764, Int.ofNat 12016863, Int.ofNat 2057585, Int.negSucc 6857909, Int.ofNat 896471,
    Int.ofNat 5560448, Int.ofNat 2589692, Int.ofNat 426564, Int.negSucc 1107640, Int.negSucc 2684849, Int.negSucc 2343381, Int.negSucc 1089559, Int.negSucc 26259,
    Int.ofNat 920133, Int.ofNat 1134965, Int.ofNat 706234, Int.ofNat 354153, Int.ofNat 93549, Int.negSucc 98301, Int.negSucc 122706, Int.negSucc 102755,
    Int.negSucc 74673, Int.negSucc 36155, Int.negSucc 18380, Int.negSucc 7545, Int.negSucc 2204, Int.negSucc 1063, Int.negSucc 94, Int.negSucc 108
],
  [
    Int.ofNat 2737380123530, Int.negSucc 5453992389597, Int.ofNat 5364514288697, Int.negSucc 5139189133791, Int.ofNat 4707264326511, Int.negSucc 4036330751000, Int.ofNat 3160098571749, Int.negSucc 2178880461575,
    Int.ofNat 1231388144489, Int.negSucc 450174306082, Int.negSucc 80278078531, Int.ofNat 345079324792, Int.negSucc 393225290175, Int.ofNat 309970031840, Int.negSucc 182172017409, Int.ofNat 71581602226,
    Int.negSucc 5034313554, Int.negSucc 19505797084, Int.ofNat 18482056901, Int.negSucc 9019932112, Int.ofNat 1429669751, Int.ofNat 1503432435, Int.negSucc 1300900568, Int.ofNat 308496114,
    Int.ofNat 229993029, Int.negSucc 207873423, Int.ofNat 22178430, Int.ofNat 70163392, Int.negSucc 41889641, Int.negSucc 6503733, Int.ofNat 21093419, Int.negSucc 8401680,
    Int.negSucc 2090965, Int.negSucc 1690666, Int.ofNat 4105906, Int.negSucc 6925174, Int.negSucc 5362597, Int.ofNat 5556072, Int.negSucc 7395490, Int.ofNat 3059261,
    Int.ofNat 8542530, Int.negSucc 2218870, Int.ofNat 7126675, Int.ofNat 3150002, Int.negSucc 11019216, Int.ofNat 4841462, Int.ofNat 948657, Int.negSucc 7136289,
    Int.ofNat 13025888, Int.ofNat 272831, Int.negSucc 21075464, Int.negSucc 2965562, Int.ofNat 12662486, Int.negSucc 115087, Int.negSucc 6847819, Int.ofNat 2270817,
    Int.ofNat 5724971, Int.ofNat 1992750, Int.ofNat 7719, Int.negSucc 1452398, Int.negSucc 2740841, Int.negSucc 2128672, Int.negSucc 939902, Int.ofNat 201182,
    Int.ofNat 1071466, Int.ofNat 1037709, Int.ofNat 653505, Int.ofNat 322204, Int.ofNat 19655, Int.negSucc 98701, Int.negSucc 120666, Int.negSucc 107354,
    Int.negSucc 61240, Int.negSucc 34877, Int.negSucc 15739, Int.negSucc 5502, Int.negSucc 2527, Int.negSucc 400, Int.negSucc 274, Int.negSucc 1
],
  [
    Int.negSucc 3840755360163, Int.ofNat 7361346303841, Int.negSucc 6441353944135, Int.ofNat 5043607136145, Int.negSucc 3367274846729, Int.ofNat 1665349552424, Int.negSucc 196268333320, Int.negSucc 839827018209,
    Int.ofNat 1355108270313, Int.negSucc 1393052726041, Int.ofNat 1101463667739, Int.negSucc 671637114512, Int.ofNat 271067420393, Int.ofNat 1740990928, Int.negSucc 126516773278, Int.ofNat 139105415026,
    Int.negSucc 96091274010, Int.ofNat 44929627417, Int.negSucc 10279431014, Int.negSucc 4103785875, Int.ofNat 5478629686, Int.negSucc 2443322202, Int.ofNat 28138730, Int.ofNat 640042798,
    Int.negSucc 333693130, Int.negSucc 22004137, Int.ofNat 115571889, Int.negSucc 40910290, Int.negSucc 22881527, Int.ofNat 27688835, Int.negSucc 2901164, Int.negSucc 11258091,
    Int.ofNat 9498202, Int.negSucc 6873323, Int.ofNat 1523153, Int.negSucc 5352405, Int.negSucc 4212161, Int.ofNat 4684768, Int.negSucc 8035837, Int.ofNat 7652055,
    Int.ofNat 5868589, Int.negSucc 2274199, Int.ofNat 8997608, Int.negSucc 1514289, Int.negSucc 9253564, Int.ofNat 6366387, Int.negSucc 919096, Int.negSucc 4543740,
    Int.ofNat 13143618, Int.negSucc 4654990, Int.negSucc 20900211, Int.ofNat 1536710, Int.ofNat 12612436, Int.negSucc 2661500, Int.negSucc 6277037, Int.ofNat 3847357,
    Int.ofNat 5506871, Int.ofNat 1288364, Int.negSucc 360898, Int.negSucc 1734788, Int.negSucc 2783595, Int.negSucc 1951977, Int.negSucc 653302, Int.ofNat 423477,
    Int.ofNat 1102553, Int.ofNat 1011893, Int.ofNat 586633, Int.ofNat 237235, Int.negSucc 3632, Int.negSucc 112926, Int.negSucc 125843, Int.negSucc 95575,
    Int.negSucc 57585, Int.negSucc 30199, Int.negSucc 12783, Int.negSucc 4971, Int.negSucc 1746, Int.negSucc 402, Int.negSucc 176, Int.negSucc 3
],
  [
    Int.negSucc 1084620133062, Int.ofNat 2306109898454, Int.negSucc 2657987932636, Int.ofNat 3071018294457, Int.negSucc 3354862331979, Int.ofNat 3354446327059, Int.negSucc 3007102387080, Int.ofNat 2362801364852,
    Int.negSucc 1561260333457, Int.ofNat 777156480664, Int.negSucc 158087845158, Int.negSucc 219509362856, Int.ofNat 361044334684, Int.negSucc 332622487718, Int.ofNat 222698733753, Int.negSucc 106219068924,
    Int.ofNat 24972406698, Int.ofNat 12616359825, Int.negSucc 18849875011, Int.ofNat 11424018868, Int.negSucc 3125785928, Int.negSucc 1019871131, Int.ofNat 1505473492, Int.negSucc 582265555,
    Int.negSucc 127606810, Int.ofNat 255906422, Int.negSucc 88044834, Int.negSucc 41444195, Int.ofNat 51589061, Int.negSucc 5507659, Int.negSucc 17924512, Int.ofNat 9307138,
    Int.ofNat 6784092, Int.negSucc 15840780, Int.ofNat 6788127, Int.negSucc 5200902, Int.negSucc 6019615, Int.ofNat 5740363, Int.negSucc 7602935, Int.ofNat 10787376,
    Int.ofNat 2893899, Int.negSucc 1301549, Int.ofNat 10026152, Int.negSucc 6692925, Int.negSucc 6256412, Int.ofNat 7408240, Int.negSucc 3048264, Int.negSucc 1277179,
    Int.ofNat 12372051, Int.negSucc 9855557, Int.negSucc 19344931, Int.ofNat 6285018, Int.ofNat 11463294, Int.negSucc 5211512, Int.negSucc 4996384, Int.ofNat 5292923,
    Int.ofNat 4950316, Int.ofNat 577860, Int.negSucc 687861, Int.negSucc 2001838, Int.negSucc 2825653, Int.negSucc 1676087, Int.negSucc 315738, Int.ofNat 558043,
    Int.ofNat 1143688, Int.ofNat 997042, Int.ofNat 466689, Int.ofNat 172690, Int.negSucc 15834, Int.negSucc 140847, Int.negSucc 119256, Int.negSucc 83935,
    Int.negSucc 56544, Int.negSucc 22925, Int.negSucc 11211, Int.negSucc 4363, Int.negSucc 803, Int.negSucc 664, Int.ofNat 59, Int.negSucc 78
]
]

private def st_HH_ccc5_p2 : List (List Int) := [
  [
    Int.ofNat 3769115296348, Int.negSucc 7260747494762, Int.ofNat 6461505057014, Int.negSucc 5240042003914, Int.ofNat 3757458173973, Int.negSucc 2218649047040, Int.ofNat 836610199254, Int.ofNat 214647793763,
    Int.negSucc 842616582606, Int.ofNat 1055680054952, Int.negSucc 950163118302, Int.ofNat 669879773783, Int.negSucc 355912916230, Int.ofNat 106835375775, Int.ofNat 37127762890, Int.negSucc 85491219016,
    Int.ofNat 74256639571, Int.negSucc 41734815646, Int.ofNat 13406343851, Int.ofNat 1469594938, Int.negSucc 4921175324, Int.ofNat 3005404017, Int.negSucc 537488023, Int.negSucc 555799533,
    Int.ofNat 491972980, Int.negSucc 93101173, Int.negSucc 114874434, Int.ofNat 96036128, Int.negSucc 6231039, Int.negSucc 31230975, Int.ofNat 17999717, Int.ofNat 3804493,
    Int.negSucc 7120488, Int.negSucc 7600824, Int.ofNat 9599638, Int.negSucc 12241064, Int.negSucc 3327801, Int.ofNat 8608645, Int.negSucc 9906331, Int.ofNat 13851213,
    Int.ofNat 1408088, Int.negSucc 1023667, Int.ofNat 9721404, Int.negSucc 10855905, Int.negSucc 2556314, Int.ofNat 7298558, Int.negSucc 4716261, Int.ofNat 2661990,
    Int.ofNat 10047891, Int.negSucc 14856489, Int.negSucc 15820962, Int.ofNat 10533482, Int.ofNat 9123343, Int.negSucc 7199158, Int.negSucc 3304427, Int.ofNat 6467673,
    Int.ofNat 4241458, Int.negSucc 150813, Int.negSucc 1036687, Int.negSucc 2317112, Int.negSucc 2670069, Int.negSucc 1300380, Int.negSucc 160908, Int.ofNat 773905,
    Int.ofNat 1235494, Int.ofNat 827028, Int.ofNat 401032, Int.ofNat 144009, Int.negSucc 84847, Int.negSucc 131765, Int.negSucc 110937, Int.negSucc 85804,
    Int.negSucc 42928, Int.negSucc 21400, Int.negSucc 9231, Int.negSucc 2617, Int.negSucc 1205, Int.negSucc 153, Int.negSucc 93, Int.negSucc 4
],
  [
    Int.negSucc 43943345171, Int.negSucc 91510174614, Int.ofNat 581677808144, Int.negSucc 1250164776202, Int.ofNat 1913374965348, Int.negSucc 2386513365875, Int.ofNat 2537749960956, Int.negSucc 2329017785242,
    Int.ofNat 1826216925117, Int.negSucc 1172754189789, Int.ofNat 535918221823, Int.negSucc 49035134246, Int.negSucc 226514683163, Int.ofNat 305797446426, Int.negSucc 255085013988, Int.ofNat 153528834483,
    Int.negSucc 61259132797, Int.ofNat 5693566987, Int.ofNat 13947413363, Int.negSucc 12410739886, Int.ofNat 4810957218, Int.ofNat 443609842, Int.negSucc 1737413449, Int.ofNat 913514493,
    Int.ofNat 36719156, Int.negSucc 324909958, Int.ofNat 161331423, Int.ofNat 37026846, Int.negSucc 78396766, Int.ofNat 25932092, Int.ofNat 20429806, Int.negSucc 21143897,
    Int.ofNat 2510758, Int.negSucc 1019665, Int.ofNat 1561135, Int.negSucc 12890689, Int.ofNat 2135486, Int.ofNat 6911383, Int.negSucc 10981674, Int.ofNat 18311204,
    Int.negSucc 1665308, Int.negSucc 1120963, Int.ofNat 9781981, Int.negSucc 14668898, Int.ofNat 1193261, Int.ofNat 6823178, Int.negSucc 5865575, Int.ofNat 6243040,
    Int.ofNat 6526212, Int.negSucc 18595655, Int.negSucc 10917108, Int.ofNat 13890524, Int.ofNat 5883341, Int.negSucc 8747763, Int.negSucc 1003223, Int.ofNat 7391282,
    Int.ofNat 3137032, Int.negSucc 884301, Int.negSucc 1334623, Int.negSucc 2474163, Int.negSucc 2474540, Int.negSucc 1004983, Int.ofNat 124906, Int.ofNat 966724,
    Int.ofNat 1190519, Int.ofNat 720406, Int.ofNat 334084, Int.ofNat 74147, Int.negSucc 113362, Int.negSucc 127370, Int.negSucc 109286, Int.negSucc 76740,
    Int.negSucc 34786, Int.negSucc 19110, Int.negSucc 6660, Int.negSucc 1956, Int.negSucc 1080, Int.ofNat 77, Int.negSucc 165, Int.ofNat 44
],
  [
    Int.negSucc 2973598454092, Int.ofNat 5817173784812, Int.negSucc 5419855167666, Int.ofNat 4746418063624, Int.negSucc 3816783436185, Int.ofNat 2706127025703, Int.negSucc 1547619975344, Int.ofNat 504007853982,
    Int.ofNat 281014159107, Int.negSucc 729210537476, Int.ofNat 849769608254, Int.negSucc 727551665015, Int.ofNat 484830394034, Int.negSucc 235739573886, Int.ofNat 53250894803, Int.ofNat 40450776990,
    Int.negSucc 62107053501, Int.ofNat 45148121667, Int.negSucc 19617370571, Int.ofNat 2062621729, Int.ofNat 4312610156, Int.negSucc 3621349864, Int.ofNat 1058775342, Int.ofNat 494345873,
    Int.negSucc 654528787, Int.ofNat 219676756, Int.ofNat 106475802, Int.negSucc 136989907, Int.ofNat 34421295, Int.ofNat 37898882, Int.negSucc 32171365, Int.negSucc 716156,
    Int.ofNat 15386502, Int.negSucc 16689695, Int.ofNat 2018162, Int.negSucc 5589348, Int.negSucc 330550, Int.ofNat 4802797, Int.negSucc 7035095, Int.ofNat 19574739,
    Int.negSucc 6113612, Int.ofNat 850519, Int.ofNat 8954120, Int.negSucc 18492290, Int.ofNat 5711759, Int.ofNat 5856648, Int.negSucc 7024489, Int.ofNat 9494801,
    Int.ofNat 2322045, Int.negSucc 20947988, Int.negSucc 4808634, Int.ofNat 16007192, Int.ofNat 1728682, Int.negSucc 9407951, Int.ofNat 1853245, Int.ofNat 7736110,
    Int.ofNat 1651922, Int.negSucc 1461573, Int.negSucc 1495868, Int.negSucc 2606214, Int.negSucc 2265631, Int.negSucc 632618, Int.ofNat 452060, Int.ofNat 1052021,
    Int.ofNat 1108899, Int.ofNat 659216, Int.ofNat 226909, Int.ofNat 2659, Int.negSucc 105434, Int.negSucc 141644, Int.negSucc 102834, Int.negSucc 59271,
    Int.negSucc 35412, Int.negSucc 12709, Int.negSucc 5173, Int.negSucc 2175, Int.negSucc 67, Int.negSucc 346, Int.ofNat 78, Int.negSucc 41
],
  [
    Int.ofNat 1121867906837, Int.negSucc 1998912519465, Int.ofNat 1320403617944, Int.negSucc 363638570238, Int.negSucc 652837866549, Int.ofNat 1501949576289, Int.negSucc 2008705181034, Int.ofNat 2097954186795,
    Int.negSucc 1811209358500, Int.ofNat 1284204002478, Int.negSucc 693575557049, Int.ofNat 194765597871, Int.ofNat 123285885658, Int.negSucc 250737217368, Int.ofNat 237446958515, Int.negSucc 156514830545,
    Int.ofNat 70338474372, Int.negSucc 12589719724, Int.negSucc 11382169794, Int.ofNat 12794567472, Int.negSucc 5973577652, Int.ofNat 217742602, Int.ofNat 1759172554, Int.negSucc 1209059569,
    Int.ofNat 162391695, Int.ofNat 323958501, Int.negSucc 250246410, Int.ofNat 27232226, Int.ofNat 80610830, Int.negSucc 52828822, Int.negSucc 2517899, Int.ofNat 21906720,
    Int.negSucc 10156947, Int.negSucc 13486646, Int.ofNat 11290890, Int.negSucc 11159392, Int.negSucc 859770, Int.ofNat 8501959, Int.negSucc 6551120, Int.ofNat 18064747,
    Int.negSucc 7058766, Int.ofNat 2063018, Int.ofNat 5851033, Int.negSucc 19559082, Int.ofNat 10125034, Int.ofNat 3217373, Int.negSucc 7054479, Int.ofNat 12270660,
    Int.negSucc 3010477, Int.negSucc 21166399, Int.ofNat 2395463, Int.ofNat 16062570, Int.negSucc 2945433, Int.negSucc 8610490, Int.ofNat 4758846, Int.ofNat 7233600,
    Int.ofNat 157863, Int.negSucc 1826227, Int.negSucc 1697699, Int.negSucc 2703454, Int.negSucc 1885036, Int.negSucc 210549, Int.ofNat 638365, Int.ofNat 1132222,
    Int.ofNat 1069242, Int.ofNat 501303, Int.ofNat 140090, Int.negSucc 18120, Int.negSucc 138570, Int.negSucc 135668, Int.negSucc 86428, Int.negSucc 56764,
    Int.negSucc 26517, Int.negSucc 9848, Int.negSucc 4537, Int.negSucc 993, Int.negSucc 283, Int.negSucc 150, Int.ofNat 42, Int.negSucc 30
],
  [
    Int.ofNat 2104037657354, Int.negSucc 4171296138293, Int.ofNat 4040433818935, Int.negSucc 3766811329305, Int.ofNat 3305696373142, Int.negSucc 2651515191817, Int.ofNat 1857797382465, Int.negSucc 1030725185967,
    Int.ofNat 297653666774, Int.ofNat 235567650575, Int.negSucc 519325278402, Int.ofNat 571931869427, Int.negSucc 464727657264, Int.ofNat 289654039398, Int.negSucc 125261051521, Int.ofNat 15595975347,
    Int.ofNat 32308415586, Int.negSucc 36083691235, Int.ofNat 20671903262, Int.negSucc 4972007939, Int.negSucc 3002427506, Int.ofNat 3878070872, Int.negSucc 1697446761, Int.negSucc 222622139,
    Int.ofNat 772575026, Int.negSucc 420333581, Int.negSucc 27796717, Int.ofNat 181018577, Int.negSucc 94385623, Int.negSucc 17665843, Int.ofNat 50539766, Int.negSucc 21636801,
    Int.negSucc 11481856, Int.ofNat 7389347, Int.ofNat 291850, Int.negSucc 13817531, Int.ofNat 7015301, Int.ofNat 6602248, Int.negSucc 7162400, Int.ofNat 18364185,
    Int.negSucc 8044993, Int.ofNat 1565618, Int.ofNat 3220187, Int.negSucc 18289599, Int.ofNat 12754453, Int.ofNat 219343, Int.negSucc 5832696, Int.ofNat 13282205,
    Int.negSucc 8454404, Int.negSucc 18516000, Int.ofNat 9504341, Int.ofNat 13716591, Int.negSucc 7294853, Int.negSucc 6356048, Int.ofNat 7270298, Int.ofNat 6009480,
    Int.negSucc 1271983, Int.negSucc 2060514, Int.negSucc 1851962, Int.negSucc 2689949, Int.negSucc 1396482, Int.ofNat 173358, Int.ofNat 755427, Int.ofNat 1233006,
    Int.ofNat 970860, Int.ofNat 306255, Int.ofNat 109449, Int.negSucc 50754, Int.negSucc 177159, Int.negSucc 106676, Int.negSucc 80172, Int.negSucc 53474,
    Int.negSucc 14550, Int.negSucc 10730, Int.negSucc 2590, Int.negSucc 196, Int.negSucc 769, Int.ofNat 295, Int.negSucc 162, Int.ofNat 58
],
  [
    Int.negSucc 1500831598167, Int.ofNat 2805198897438, Int.negSucc 2248507022374, Int.ofNat 1426627730628, Int.negSucc 485253171522, Int.negSucc 404208744886, Int.ofNat 1082580211732, Int.negSucc 1444604601271,
    Int.ofNat 1468344121309, Int.negSucc 1218080590663, Int.ofNat 817411428671, Int.negSucc 403280689603, Int.ofNat 80807343227, Int.ofNat 102869457097, Int.negSucc 157923790451, Int.ofNat 130177201244,
    Int.negSucc 72333266065, Int.ofNat 22303618302, Int.ofNat 4579583399, Int.negSucc 10838704937, Int.ofNat 6671490994, Int.negSucc 1154779617, Int.negSucc 1544771526, Int.ofNat 1497138355,
    Int.negSucc 444920891, Int.negSucc 271995716, Int.ofNat 347575808, Int.negSucc 111918296, Int.negSucc 66838753, Int.ofNat 84643026, Int.negSucc 19796628, Int.negSucc 26596516,
    Int.ofNat 20788649, Int.negSucc 6337531, Int.negSucc 8219115, Int.negSucc 297651, Int.ofNat 5598417, Int.ofNat 1345019, Int.negSucc 1396691, Int.ofNat 15549890,
    Int.negSucc 10522080, Int.ofNat 2566325, Int.ofNat 818071, Int.negSucc 16134907, Int.ofNat 14166138, Int.negSucc 2489125, Int.negSucc 4235304, Int.ofNat 12293906,
    Int.negSucc 12761197, Int.negSucc 13014100, Int.ofNat 15090025, Int.ofNat 9261864, Int.negSucc 10469203, Int.negSucc 3075783, Int.ofNat 9248157, Int.ofNat 4129519,
    Int.negSucc 2697237, Int.negSucc 2041981, Int.negSucc 1944587, Int.negSucc 2483880, Int.negSucc 924749, Int.ofNat 419226, Int.ofNat 1031274, Int.ofNat 1217091,
    Int.ofNat 722974, Int.ofNat 268770, Int.ofNat 40629, Int.negSucc 127587, Int.negSucc 138596, Int.negSucc 109473, Int.negSucc 76420, Int.negSucc 33167,
    Int.negSucc 17154, Int.negSucc 6220, Int.negSucc 1288, Int.negSucc 956, Int.ofNat 101, Int.negSucc 101, Int.ofNat 15, Int.negSucc 2
],
  [
    Int.negSucc 1136724106186, Int.ofNat 2322156110351, Int.negSucc 2439605195162, Int.ofNat 2549847835100, Int.negSucc 2557205881497, Int.ofNat 2383222654604, Int.negSucc 2000260797940, Int.ofNat 1447957420257,
    Int.negSucc 823733047255, Int.ofNat 249488047404, Int.ofNat 171972876071, Int.negSucc 391396387246, Int.ofNat 423650053394, Int.negSucc 331593004142, Int.ofNat 193920397484, Int.negSucc 73687762067,
    Int.ofNat 1403999532, Int.ofNat 23686431746, Int.negSucc 19887550597, Int.ofNat 7385065936, Int.ofNat 1501270398, Int.negSucc 3826255877, Int.ofNat 2198145228, Int.negSucc 82676353,
    Int.negSucc 804477555, Int.ofNat 579213771, Int.negSucc 64390584, Int.negSucc 187920432, Int.ofNat 143136123, Int.negSucc 10511107, Int.negSucc 51273121, Int.ofNat 29554212,
    Int.ofNat 2765820, Int.negSucc 19145287, Int.ofNat 5706506, Int.ofNat 2066376, Int.negSucc 752598, Int.ofNat 3657935, Int.ofNat 2812141, Int.ofNat 7984243,
    Int.negSucc 9336408, Int.ofNat 3689421, Int.negSucc 3112793, Int.negSucc 11457419, Int.ofNat 14063775, Int.negSucc 5541772, Int.negSucc 2096480, Int.ofNat 9741033,
    Int.negSucc 15256680, Int.negSucc 5608381, Int.ofNat 18501623, Int.ofNat 3170712, Int.negSucc 12086261, Int.ofNat 1400863, Int.ofNat 10061413, Int.ofNat 1442581,
    Int.negSucc 3612008, Int.negSucc 1773887, Int.negSucc 1997634, Int.negSucc 2271022, Int.negSucc 439307, Int.ofNat 810932, Int.ofNat 1119808, Int.ofNat 1079803,
    Int.ofNat 616519, Int.ofNat 157920, Int.negSucc 46172, Int.negSucc 125434, Int.negSucc 137883, Int.negSucc 106505, Int.negSucc 57147, Int.negSucc 27647,
    Int.negSucc 14217, Int.negSucc 2716, Int.negSucc 1561, Int.negSucc 550, Int.ofNat 269, Int.negSucc 243, Int.ofNat 118, Int.negSucc 50
],
  [
    Int.ofNat 1527139385557, Int.negSucc 2922053074631, Int.ofNat 2535128177007, Int.negSucc 1928201141326, Int.ofNat 1171453869175, Int.negSucc 372853275015, Int.negSucc 338077922047, Int.ofNat 844023780483,
    Int.negSucc 1077363842777, Int.ofNat 1042898034955, Int.negSucc 813271948271, Int.ofNat 498752838223, Int.negSucc 205624577928, Int.ofNat 2464576229, Int.ofNat 92675821763, Int.negSucc 102638794331,
    Int.ofNat 68633928255, Int.negSucc 27847136431, Int.ofNat 971870016, Int.ofNat 8390012929, Int.negSucc 6624400556, Int.ofNat 1820879977, Int.ofNat 1197457368, Int.negSucc 1593190675,
    Int.ofNat 671532330, Int.ofNat 163229415, Int.negSucc 382829921, Int.ofNat 191185511, Int.ofNat 30955368, Int.negSucc 99048714, Int.ofNat 47281844, Int.ofNat 9494130,
    Int.negSucc 28850488, Int.ofNat 8864015, Int.ofNat 5140159, Int.negSucc 6374485, Int.ofNat 4591749, Int.ofNat 5336568, Int.ofNat 1030192, Int.ofNat 2257926,
    Int.negSucc 5086611, Int.ofNat 1808221, Int.negSucc 6395619, Int.negSucc 4012717, Int.ofNat 10985568, Int.negSucc 8239251, Int.ofNat 985746, Int.ofNat 5529120,
    Int.negSucc 15745866, Int.ofNat 3257821, Int.ofNat 18858012, Int.negSucc 4023636, Int.negSucc 11081122, Int.ofNat 6246489, Int.ofNat 9066875, Int.negSucc 1404914,
    Int.negSucc 3803481, Int.negSucc 1426434, Int.negSucc 2185282, Int.negSucc 1905493, Int.ofNat 241798, Int.ofNat 1004155, Int.ofNat 1054267, Int.ofNat 1060369,
    Int.ofNat 454330, Int.negSucc 10780, Int.negSucc 40794, Int.negSucc 131723, Int.negSucc 161310, Int.negSucc 72119, Int.negSucc 47677, Int.negSucc 28608,
    Int.negSucc 3507, Int.negSucc 4558, Int.negSucc 858, Int.ofNat 440, Int.negSucc 522, Int.ofNat 256, Int.negSucc 109, Int.ofNat 37
]
]

private def st_HH_ccc5_p3 : List (List Int) := [
  [
    Int.ofNat 125782654763, Int.negSucc 393065515081, Int.ofNat 769523171603, Int.negSucc 1252949044886, Int.ofNat 1678693316376, Int.negSucc 1901146627519, Int.ofNat 1842451946567, Int.negSucc 1516156402619,
    Int.ofNat 1017159958747, Int.negSucc 482509295541, Int.ofNat 40188213511, Int.ofNat 232743421565, Int.negSucc 326488037169, Int.ofNat 286482605720, Int.negSucc 182904102874, Int.ofNat 78590859619,
    Int.negSucc 9226605456, Int.negSucc 19037315383, Int.ofNat 19081126157, Int.negSucc 8527436708, Int.negSucc 335945524, Int.ofNat 3440733908, Int.negSucc 2401767565, Int.ofNat 365692297,
    Int.ofNat 727052685, Int.negSucc 678164073, Int.ofNat 176726865, Int.ofNat 159745102, Int.negSucc 181348233, Int.ofNat 48304412, Int.ofNat 43616171, Int.negSucc 50972383,
    Int.ofNat 7409226, Int.ofNat 17335427, Int.negSucc 14888454, Int.ofNat 4415273, Int.ofNat 9253400, Int.negSucc 2382339, Int.ofNat 3312965, Int.negSucc 1108581,
    Int.negSucc 3770496, Int.negSucc 202249, Int.negSucc 6543715, Int.ofNat 2767953, Int.ofNat 5216115, Int.negSucc 8534882, Int.ofNat 3653059, Int.negSucc 543299,
    Int.negSucc 12604089, Int.ofNat 12054079, Int.ofNat 14892049, Int.negSucc 10336083, Int.negSucc 7293226, Int.ofNat 10087284, Int.ofNat 6610026, Int.negSucc 3859013,
    Int.negSucc 3518833, Int.negSucc 1197045, Int.negSucc 2208969, Int.negSucc 1266227, Int.ofNat 676319, Int.ofNat 1077229, Int.ofNat 1141901, Int.ofNat 887242,
    Int.ofNat 216194, Int.negSucc 28629, Int.negSucc 68146, Int.negSucc 172338, Int.negSucc 124963, Int.negSucc 59485, Int.negSucc 46561, Int.negSucc 14687,
    Int.negSucc 3851, Int.negSucc 3739, Int.ofNat 577, Int.negSucc 333, Int.negSucc 84, Int.ofNat 113, Int.negSucc 75, Int.ofNat 36
],
  [
    Int.negSucc 1272495306758, Int.ofNat 2477413490417, Int.negSucc 2272787180945, Int.ofNat 1931084947669, Int.negSucc 1467227116008, Int.ofNat 922786312355, Int.negSucc 366870103648, Int.negSucc 117579572991,
    Int.ofNat 458151452036, Int.negSucc 617146413497, Int.ofNat 604112515090, Int.negSucc 470182455623, Int.ofNat 286981974890, Int.negSucc 119999482748, Int.ofNat 8606665304, Int.ofNat 39842452373,
    Int.negSucc 41956788304, Int.ofNat 23195523580, Int.negSucc 4267664773, Int.negSucc 5272636600, Int.ofNat 5805633997, Int.negSucc 2313242388, Int.negSucc 715983032, Int.ofNat 1578159887,
    Int.negSucc 894161549, Int.negSucc 25523018, Int.ofNat 411537605, Int.negSucc 283218405, Int.ofNat 12620353, Int.ofNat 111792435, Int.negSucc 81688864, Int.negSucc 2183449,
    Int.ofNat 33849907, Int.negSucc 16622247, Int.negSucc 6756617, Int.ofNat 19290786, Int.negSucc 1892729, Int.negSucc 4686906, Int.ofNat 9664062, Int.negSucc 9012314,
    Int.negSucc 1942897, Int.ofNat 426928, Int.negSucc 6651763, Int.ofNat 7692097, Int.negSucc 580500, Int.negSucc 7238450, Int.ofNat 4644045, Int.negSucc 5927510,
    Int.negSucc 6324525, Int.ofNat 18023298, Int.ofNat 7635830, Int.negSucc 14169816, Int.negSucc 1424841, Int.ofNat 12206567, Int.ofNat 2902839, Int.negSucc 5665265,
    Int.negSucc 2753837, Int.negSucc 921824, Int.negSucc 2153510, Int.negSucc 651453, Int.ofNat 1076544, Int.ofNat 1133484, Int.ofNat 1122944, Int.ofNat 644045,
    Int.ofNat 41691, Int.negSucc 12081, Int.negSucc 129566, Int.negSucc 183547, Int.negSucc 73930, Int.negSucc 69147, Int.negSucc 33817, Int.negSucc 2396,
    Int.negSucc 9701, Int.ofNat 1159, Int.negSucc 189, Int.negSucc 737, Int.ofNat 592, Int.negSucc 339, Int.ofNat 151, Int.negSucc 56
],
  [
    Int.ofNat 188234178684, Int.negSucc 290743561222, Int.ofNat 47708360263, Int.ofNat 308991526199, Int.negSucc 706310740850, Int.ofNat 1051582165346, Int.negSucc 1255618087392, Int.ofNat 1263058572824,
    Int.negSucc 1075279019890, Int.ofNat 752265509784, Int.negSucc 389807271324, Int.ofNat 82265024294, Int.ofNat 111178642227, Int.negSucc 181235800535, Int.ofNat 160059149990, Int.negSucc 97581296492,
    Int.ofNat 36903560695, Int.negSucc 260007137, Int.negSucc 11080388986, Int.ofNat 7599185670, Int.negSucc 867739500, Int.negSucc 2717916270, Int.ofNat 2493930907, Int.negSucc 683969918,
    Int.negSucc 616766812, Int.ofNat 777707226, Int.negSucc 299378843, Int.negSucc 134243626, Int.ofNat 222331896, Int.negSucc 95886489, Int.negSucc 40738692, Int.ofNat 65706994,
    Int.negSucc 25474529, Int.negSucc 9567343, Int.ofNat 18452361, Int.ofNat 3963345, Int.negSucc 5623119, Int.ofNat 3450134, Int.ofNat 5800853, Int.negSucc 15649799,
    Int.ofNat 4948297, Int.negSucc 1264874, Int.negSucc 7229534, Int.ofNat 12769615, Int.negSucc 6633361, Int.negSucc 5496805, Int.ofNat 5298247, Int.negSucc 9649443,
    Int.ofNat 1148528, Int.ofNat 19953121, Int.negSucc 1237475, Int.negSucc 14462575, Int.ofNat 5341449, Int.ofNat 12017687, Int.negSucc 1685370, Int.negSucc 6397842,
    Int.negSucc 1358465, Int.negSucc 960468, Int.negSucc 2057522, Int.ofNat 76442, Int.ofNat 1383425, Int.ofNat 1169449, Int.ofNat 902020, Int.ofNat 423567,
    Int.ofNat 24228, Int.negSucc 123592, Int.negSucc 147061, Int.negSucc 121828, Int.negSucc 100590, Int.negSucc 43888, Int.negSucc 16056, Int.negSucc 12420,
    Int.ofNat 171, Int.negSucc 845, Int.negSucc 602, Int.ofNat 458, Int.negSucc 254, Int.ofNat 93, Int.negSucc 22, Int.ofNat 1
],
  [
    Int.ofNat 769078858304, Int.negSucc 1553826979831, Int.ofNat 1581226962384, Int.negSucc 1570614176248, Int.ofNat 1465849643636, Int.negSucc 1232785092485, Int.ofNat 879961404445, Int.negSucc 461467717529,
    Int.ofNat 59639138712, Int.ofNat 245469775153, Int.negSucc 405857378335, Int.ofNat 420966045457, Int.negSucc 332225776621, Int.ofNat 201107183510, Int.negSucc 82704185858, Int.ofNat 7624454332,
    Int.ofNat 21298833391, Int.negSucc 19625141324, Int.ofNat 7230120125, Int.ofNat 2272570753, Int.negSucc 4726109470, Int.ofNat 2527644781, Int.ofNat 307235314, Int.negSucc 1485814761,
    Int.ofNat 1038394515, Int.negSucc 107027180, Int.negSucc 408678476, Int.ofNat 350989685, Int.negSucc 72565815, Int.negSucc 113573922, Int.ofNat 104033824, Int.negSucc 18222379,
    Int.negSucc 37620636, Int.ofNat 38694460, Int.negSucc 2895890, Int.negSucc 5805231, Int.ofNat 9558446, Int.negSucc 2076206, Int.negSucc 766628, Int.negSucc 11583220,
    Int.ofNat 7419220, Int.negSucc 5273696, Int.negSucc 3324938, Int.ofNat 14374629, Int.negSucc 12875273, Int.negSucc 1285887, Int.ofNat 4792088, Int.negSucc 11623584,
    Int.ofNat 8820256, Int.ofNat 17303819, Int.negSucc 10097302, Int.negSucc 10647557, Int.ofNat 11758214, Int.ofNat 8657641, Int.negSucc 6025649, Int.negSucc 5405102,
    Int.negSucc 178651, Int.negSucc 1301206, Int.negSucc 1684076, Int.ofNat 855273, Int.ofNat 1574831, Int.ofNat 937226, Int.ofNat 746673, Int.ofNat 322350,
    Int.negSucc 154190, Int.negSucc 133014, Int.negSucc 102331, Int.negSucc 152773, Int.negSucc 70354, Int.negSucc 21763, Int.negSucc 22510, Int.negSucc 3509,
    Int.ofNat 833, Int.negSucc 2042, Int.ofNat 541, Int.ofNat 135, Int.negSucc 310, Int.ofNat 230, Int.negSucc 120, Int.ofNat 50
],
  [
    Int.negSucc 636626560660, Int.ofNat 1165996990728, Int.negSucc 863758315383, Int.ofNat 423007566262, Int.ofNat 70731079521, Int.negSucc 518773485707, Int.ofNat 832653430483, Int.negSucc 958775499442,
    Int.ofNat 894574044992, Int.negSucc 687781555776, Int.ofNat 417645871450, Int.negSucc 165599978702, Int.negSucc 11778889512, Int.ofNat 96326167739, Int.negSucc 104494977838, Int.ofNat 71021120183,
    Int.negSucc 29927975940, Int.ofNat 1875955972, Int.ofNat 8379064769, Int.negSucc 6618976357, Int.ofNat 1292565824, Int.ofNat 2071416224, Int.negSucc 2272694128, Int.ofNat 819722100,
    Int.ofNat 457871175, Int.negSucc 776109068, Int.ofNat 393733886, Int.ofNat 59673482, Int.negSucc 238462874, Int.ofNat 144450628, Int.ofNat 1373266, Int.negSucc 67234860,
    Int.ofNat 44672036, Int.ofNat 10470506, Int.negSucc 23204361, Int.ofNat 19009307, Int.ofNat 3484378, Int.negSucc 12868686, Int.ofNat 6062209, Int.negSucc 9545214,
    Int.ofNat 3545718, Int.negSucc 3328664, Int.ofNat 802120, Int.ofNat 9824340, Int.negSucc 14602012, Int.ofNat 3898830, Int.ofNat 1954057, Int.negSucc 10230618,
    Int.ofNat 15055162, Int.ofNat 9503689, Int.negSucc 16351551, Int.negSucc 2573837, Int.ofNat 15244173, Int.ofNat 2657143, Int.negSucc 8517061, Int.negSucc 3362791,
    Int.ofNat 452937, Int.negSucc 1716837, Int.negSucc 947012, Int.ofNat 1593372, Int.ofNat 1324311, Int.ofNat 790079, Int.ofNat 728970, Int.negSucc 9096,
    Int.negSucc 211491, Int.negSucc 33734, Int.negSucc 176560, Int.negSucc 133086, Int.negSucc 16939, Int.negSucc 38900, Int.negSucc 12653, Int.ofNat 5473,
    Int.negSucc 5681, Int.ofNat 1237, Int.ofNat 468, Int.negSucc 798, Int.ofNat 544, Int.negSucc 264, Int.ofNat 101, Int.negSucc 32
],
  [
    Int.negSucc 242514502755, Int.ofNat 560827917190, Int.negSucc 756161285072, Int.ofNat 987479503160, Int.negSucc 1152622062381, Int.ofNat 1170884198339, Int.negSucc 1014056874906, Int.ofNat 715900234798,
    Int.negSucc 356587195259, Int.ofNat 29669829836, Int.ofNat 193391285033, Int.negSucc 285781296637, Int.ofNat 266776676250, Int.negSucc 184542642013, Int.ofNat 91074234711, Int.negSucc 21948050435,
    Int.negSucc 11306565631, Int.ofNat 16257932358, Int.negSucc 8183680593, Int.negSucc 217232368, Int.ofNat 3495306584, Int.negSucc 2382194802, Int.ofNat 27364336, Int.ofNat 1252971120,
    Int.negSucc 1062175852, Int.ofNat 228094740, Int.ofNat 350590330, Int.negSucc 400438173, Int.ofNat 134581201, Int.ofNat 89168609, Int.negSucc 135103946, Int.ofNat 58284228,
    Int.ofNat 24827303, Int.negSucc 35538246, Int.ofNat 16487623, Int.ofNat 13083529, Int.negSucc 14057067, Int.negSucc 1225249, Int.ofNat 6009741, Int.negSucc 12594274,
    Int.ofNat 5882941, Int.negSucc 1080323, Int.ofNat 418623, Int.ofNat 5014351, Int.negSucc 11782630, Int.ofNat 6632216, Int.negSucc 996175, Int.negSucc 4897928,
    Int.ofNat 16311781, Int.negSucc 1534713, Int.negSucc 16544446, Int.ofNat 6895043, Int.ofNat 14227674, Int.negSucc 3960606, Int.negSucc 8893956, Int.negSucc 854501,
    Int.ofNat 503274, Int.negSucc 1919743, Int.negSucc 11736, Int.ofNat 1854918, Int.ofNat 1163427, Int.ofNat 728801, Int.ofNat 383701, Int.negSucc 143239,
    Int.negSucc 134980, Int.negSucc 101317, Int.negSucc 173958, Int.negSucc 74876, Int.negSucc 23161, Int.negSucc 32608, Int.ofNat 1113, Int.negSucc 29,
    Int.negSucc 3943, Int.ofNat 2685, Int.negSucc 1163, Int.ofNat 197, Int.ofNat 137, Int.negSucc 155, Int.ofNat 93, Int.negSucc 41
],
  [
    Int.ofNat 599722557255, Int.negSucc 1148003276391, Int.ofNat 996431023439, Int.negSucc 755524721342, Int.ofNat 449476886000, Int.negSucc 118710675922, Int.negSucc 184598696168, Int.ofNat 409104613192,
    Int.negSucc 520518763775, Int.ofNat 513852029844, Int.negSucc 415095176840, Int.ofNat 270790322425, Int.negSucc 130137894849, Int.ofNat 28000052532, Int.ofNat 23750347630, Int.negSucc 33922874033,
    Int.ofNat 21904393400, Int.negSucc 6138800200, Int.negSucc 3057895862, Int.ofNat 4326266833, Int.negSucc 1468010677, Int.negSucc 1255708493, Int.ofNat 1902527146, Int.negSucc 935309619,
    Int.negSucc 253478605, Int.ofNat 723757364, Int.negSucc 477953400, Int.ofNat 8512141, Int.ofNat 236195786, Int.negSucc 190775932, Int.ofNat 26279309, Int.ofNat 80343340,
    Int.negSucc 67569840, Int.ofNat 15944970, Int.ofNat 25571348, Int.negSucc 21411776, Int.ofNat 943923, Int.ofNat 5439944, Int.negSucc 6166481, Int.negSucc 4257793,
    Int.ofNat 7166509, Int.negSucc 3736327, Int.ofNat 1558507, Int.ofNat 620018, Int.negSucc 7508945, Int.ofNat 7844893, Int.negSucc 2367114, Int.ofNat 1087917,
    Int.ofNat 11970124, Int.negSucc 11253900, Int.negSucc 10828423, Int.ofNat 14722218, Int.ofNat 8804180, Int.negSucc 9695933, Int.negSucc 6814613, Int.ofNat 1462390,
    Int.negSucc 32250, Int.negSucc 1932011, Int.ofNat 921889, Int.ofNat 2060192, Int.ofNat 857410, Int.ofNat 506029, Int.ofNat 160487, Int.negSucc 197053,
    Int.negSucc 97964, Int.negSucc 164784, Int.negSucc 132290, Int.negSucc 26045, Int.negSucc 52902, Int.negSucc 3493, Int.ofNat 4043, Int.negSucc 10380,
    Int.ofNat 6261, Int.negSucc 2224, Int.negSucc 116, Int.ofNat 763, Int.negSucc 625, Int.ofNat 343, Int.negSucc 148, Int.ofNat 53
],
  [
    Int.ofNat 25387008362, Int.negSucc 103919132710, Int.ofNat 252862369578, Int.negSucc 465606071272, Int.ofNat 689974546375, Int.negSucc 862418722840, Int.ofNat 926243610622, Int.negSucc 853406410114,
    Int.ofNat 658512527749, Int.negSucc 395526349096, Int.ofNat 136781713235, Int.ofNat 55825726930, Int.negSucc 152947475744, Int.ofNat 162959858140, Int.negSucc 119891911276, Int.ofNat 63014029404,
    Int.negSucc 19674661364, Int.negSucc 1131313158, Int.ofNat 4610061023, Int.negSucc 1006168807, Int.negSucc 2003000526, Int.ofNat 2017069638, Int.negSucc 354164524, Int.negSucc 953089791,
    Int.ofNat 1036540176, Int.negSucc 351825541, Int.negSucc 280574489, Int.ofNat 418519805, Int.negSucc 190998268, Int.negSucc 64384837, Int.ofNat 148988706, Int.negSucc 72902162,
    Int.negSucc 16822674, Int.ofNat 52839894, Int.negSucc 26657218, Int.negSucc 8436948, Int.ofNat 16128407, Int.negSucc 10124811, Int.negSucc 3753898, Int.ofNat 6682101,
    Int.negSucc 1087836, Int.negSucc 2879465, Int.ofNat 4008518, Int.negSucc 5554739, Int.negSucc 1044173, Int.ofNat 8327578, Int.negSucc 3619516, Int.ofNat 5796622,
    Int.ofNat 4197536, Int.negSucc 16708632, Int.negSucc 779339, Int.ofNat 18087815, Int.ofNat 79253, Int.negSucc 12693833, Int.negSucc 2609651, Int.ofNat 2852819,
    Int.negSucc 1409753, Int.negSucc 1377830, Int.ofNat 2053985, Int.ofNat 1810953, Int.ofNat 421131, Int.ofNat 316773, Int.ofNat 75661, Int.negSucc 219727,
    Int.negSucc 188720, Int.negSucc 88856, Int.negSucc 89491, Int.negSucc 74829, Int.ofNat 6121, Int.negSucc 7626, Int.negSucc 10636, Int.ofNat 8301,
    Int.negSucc 3709, Int.ofNat 332, Int.ofNat 738, Int.negSucc 635, Int.ofNat 309, Int.negSucc 101, Int.ofNat 19, Int.ofNat 1
]
]

private def st_HH_ccc5_p4 : List (List Int) := [
  [
    Int.negSucc 242720787314, Int.ofNat 527690756251, Int.negSucc 628495813577, Int.ofNat 722727943571, Int.negSucc 737961840418, Int.ofNat 630067022925, Int.negSucc 405262693928, Int.ofNat 118300436213,
    Int.ofNat 151675305614, Int.negSucc 335050033411, Int.ofNat 398835518525, Int.negSucc 354827546461, Int.ofNat 247347066894, Int.negSucc 129248261017, Int.ofNat 39522067674, Int.ofNat 7490796633,
    Int.negSucc 19020202750, Int.ofNat 12334945726, Int.negSucc 2916267280, Int.negSucc 1694975456, Int.ofNat 1417155006, Int.ofNat 505980522, Int.negSucc 1462742724, Int.ofNat 949654614,
    Int.ofNat 75411803, Int.negSucc 645212371, Int.ofNat 515312088, Int.negSucc 76541401, Int.negSucc 215391284, Int.ofNat 218358026, Int.negSucc 53731646, Int.negSucc 65466725,
    Int.ofNat 79443133, Int.negSucc 22560353, Int.negSucc 24709218, Int.ofNat 24663943, Int.negSucc 7477913, Int.negSucc 10074798, Int.ofNat 8892267, Int.ofNat 2465433,
    Int.negSucc 6152584, Int.ofNat 3050828, Int.ofNat 1069428, Int.negSucc 8992739, Int.ofNat 7601059, Int.ofNat 5221488, Int.negSucc 4102794, Int.ofNat 8763673,
    Int.negSucc 5154182, Int.negSucc 15819790, Int.ofNat 10640442, Int.ofNat 15024678, Int.negSucc 9588874, Int.negSucc 11114079, Int.ofNat 2258703, Int.ofNat 1994997,
    Int.negSucc 2462546, Int.ofNat 61129, Int.ofNat 2639260, Int.ofNat 1167446, Int.ofNat 45080, Int.ofNat 351564, Int.negSucc 48021, Int.negSucc 389223,
    Int.negSucc 41161, Int.negSucc 61728, Int.negSucc 164786, Int.ofNat 14249, Int.ofNat 3119, Int.negSucc 29828, Int.ofNat 14162, Int.negSucc 1464,
    Int.negSucc 3508, Int.ofNat 2836, Int.negSucc 984, Int.negSucc 89, Int.ofNat 352, Int.negSucc 266, Int.ofNat 136, Int.negSucc 55
],
  [
    Int.ofNat 199161134370, Int.negSucc 345272191654, Int.ofNat 194500315151, Int.ofNat 28162678305, Int.negSucc 279555564078, Int.ofNat 504804379277, Int.negSucc 650613634507, Int.ofNat 682793954076,
    Int.negSucc 599723544293, Int.ofNat 433862655414, Int.negSucc 239066218609, Int.ofNat 69382006888, Int.ofNat 40446892829, Int.negSucc 83717455403, Int.ofNat 77226948063, Int.negSucc 47913450485,
    Int.ofNat 18948071679, Int.negSucc 1928034501, Int.negSucc 2916570720, Int.ofNat 1306096133, Int.ofNat 1012841259, Int.negSucc 1461706697, Int.ofNat 412585607, Int.ofNat 656565120,
    Int.negSucc 878596606, Int.ofNat 384117434, Int.ofNat 187746680, Int.negSucc 388241869, Int.ofNat 233117465, Int.ofNat 24199559, Int.negSucc 139267084, Int.ofNat 101683970,
    Int.negSucc 3326294, Int.negSucc 51571141, Int.ofNat 36071736, Int.negSucc 3714652, Int.negSucc 19201826, Int.ofNat 13813969, Int.ofNat 1387760, Int.negSucc 4194002,
    Int.ofNat 582167, Int.ofNat 2470724, Int.negSucc 4609778, Int.negSucc 3754188, Int.ofNat 12006262, Int.negSucc 982857, Int.negSucc 1517381, Int.ofNat 7740854,
    Int.negSucc 13388155, Int.negSucc 7479276, Int.ofNat 19108390, Int.ofNat 4938497, Int.negSucc 15927661, Int.negSucc 5088285, Int.ofNat 4918979, Int.negSucc 105897,
    Int.negSucc 2309390, Int.ofNat 1570416, Int.ofNat 2537837, Int.ofNat 303139, Int.ofNat 135189, Int.ofNat 312630, Int.negSucc 477126, Int.negSucc 134295,
    Int.ofNat 48187, Int.negSucc 261031, Int.negSucc 12539, Int.ofNat 37460, Int.negSucc 61619, Int.ofNat 19989, Int.ofNat 4717, Int.negSucc 10976,
    Int.ofNat 6804, Int.negSucc 1864, Int.negSucc 518, Int.ofNat 929, Int.negSucc 624, Int.ofNat 295, Int.negSucc 110, Int.ofNat 33
],
  [
    Int.ofNat 279835201316, Int.negSucc 571957467417, Int.ofNat 601215566710, Int.negSucc 627000341684, Int.ofNat 622975176937, Int.negSucc 567081795988, Int.ofNat 451878607954, Int.negSucc 290345146143,
    Int.ofNat 113465200119, Int.ofNat 40654107998, Int.negSucc 141492684385, Int.ofNat 177587630582, Int.negSucc 159011654486, Int.ofNat 110218324807, Int.negSucc 57722288662, Int.ofNat 19443801235,
    Int.negSucc 565895885, Int.negSucc 3665500876, Int.ofNat 1528583485, Int.ofNat 689224057, Int.negSucc 850376267, Int.negSucc 206947723, Int.ofNat 940780579, Int.negSucc 742800700,
    Int.ofNat 27259288, Int.ofNat 487415917, Int.negSucc 473980182, Int.ofNat 135996581, Int.ofNat 171290218, Int.negSucc 223796833, Int.ofNat 97868747, Int.ofNat 44774120,
    Int.negSucc 89305144, Int.ofNat 40932460, Int.ofNat 12499801, Int.negSucc 34266473, Int.ofNat 15670189, Int.ofNat 8373527, Int.negSucc 12285332, Int.ofNat 5648402,
    Int.ofNat 587872, Int.negSucc 3963843, Int.negSucc 1441403, Int.ofNat 3069549, Int.ofNat 8442103, Int.negSucc 4249618, Int.ofNat 1816612, Int.ofNat 1000088,
    Int.negSucc 14840851, Int.ofNat 6136430, Int.ofNat 18377151, Int.negSucc 7956502, Int.negSucc 15444756, Int.ofNat 1894053, Int.ofNat 5034864, Int.negSucc 2285517,
    Int.negSucc 1336750, Int.ofNat 2805384, Int.ofNat 1787379, Int.negSucc 59020, Int.ofNat 104865, Int.negSucc 118239, Int.negSucc 230064, Int.negSucc 52200,
    Int.negSucc 183619, Int.negSucc 74847, Int.ofNat 12291, Int.negSucc 37234, Int.ofNat 634, Int.ofNat 8784, Int.negSucc 7261, Int.ofNat 1494,
    Int.ofNat 1732, Int.negSucc 1913, Int.ofNat 958, Int.negSucc 194, Int.negSucc 105, Int.ofNat 132, Int.negSucc 80, Int.ofNat 36
],
  [
    Int.negSucc 442121878238, Int.ofNat 812937488621, Int.negSucc 617245012231, Int.ofNat 345656528377, Int.negSucc 60960902704, Int.negSucc 178800415470, Int.ofNat 335393019638, Int.negSucc 396944179386,
    Int.ofNat 375650754475, Int.negSucc 299332771693, Int.ofNat 200811756407, Int.negSucc 108491175805, Int.ofNat 40296599423, Int.negSucc 1848671263, Int.negSucc 11450936875, Int.ofNat 9663496427,
    Int.negSucc 3054858161, Int.negSucc 1732316230, Int.ofNat 2710220733, Int.negSucc 1246456988, Int.negSucc 403569162, Int.ofNat 899357651, Int.negSucc 345670713, Int.negSucc 401493769,
    Int.ofNat 656610640, Int.negSucc 351311383, Int.negSucc 103845501, Int.ofNat 337484013, Int.negSucc 242921385, Int.ofNat 16716932, Int.ofNat 132392302, Int.negSucc 125700685,
    Int.ofNat 26864076, Int.ofNat 43569870, Int.negSucc 51673212, Int.ofNat 14086874, Int.ofNat 17660857, Int.negSucc 18346023, Int.ofNat 4139906, Int.ofNat 5626583,
    Int.negSucc 8767019, Int.ofNat 1785823, Int.ofNat 2113574, Int.ofNat 4315411, Int.ofNat 4272491, Int.negSucc 4811789, Int.ofNat 1465830, Int.negSucc 5386471,
    Int.negSucc 7356701, Int.ofNat 15809574, Int.ofNat 8788705, Int.negSucc 17297899, Int.negSucc 9084114, Int.ofNat 7769299, Int.ofNat 2226654, Int.negSucc 3913065,
    Int.ofNat 740014, Int.ofNat 3367449, Int.ofNat 896449, Int.negSucc 598932, Int.ofNat 17738, Int.ofNat 99619, Int.negSucc 330681, Int.negSucc 160424,
    Int.negSucc 16834, Int.negSucc 80686, Int.negSucc 17219, Int.ofNat 1425, Int.ofNat 35, Int.negSucc 518, Int.negSucc 3673, Int.ofNat 5187,
    Int.negSucc 3312, Int.ofNat 808, Int.ofNat 569, Int.negSucc 816, Int.ofNat 572, Int.negSucc 291, Int.ofNat 118, Int.negSucc 40
],
  [
    Int.ofNat 100343619441, Int.negSucc 132666591956, Int.negSucc 50361017334, Int.ofNat 291744930214, Int.negSucc 516913574838, Int.ofNat 657311333074, Int.negSucc 672878126892, Int.ofNat 564722655846,
    Int.negSucc 372624727141, Int.ofNat 158024635039, Int.ofNat 20105471743, Int.negSucc 125901521447, Int.ofNat 155017222071, Int.negSucc 128849207116, Int.ofNat 79446886844, Int.negSucc 34039603352,
    Int.ofNat 6189137861, Int.ofNat 4009517166, Int.negSucc 3860555512, Int.ofNat 1017187328, Int.ofNat 442972828, Int.negSucc 177891764, Int.negSucc 493781962, Int.ofNat 589736322,
    Int.negSucc 113387356, Int.negSucc 351778910, Int.ofNat 426978944, Int.negSucc 154188530, Int.negSucc 136587120, Int.ofNat 222687906, Int.negSucc 115512525, Int.negSucc 36594500,
    Int.ofNat 94561738, Int.negSucc 60368244, Int.negSucc 4873974, Int.ofNat 37385703, Int.negSucc 24357998, Int.negSucc 1412809, Int.ofNat 13015831, Int.negSucc 12476859,
    Int.negSucc 58799, Int.ofNat 7200262, Int.negSucc 2364860, Int.ofNat 8278535, Int.negSucc 242461, Int.negSucc 7010215, Int.ofNat 1771473, Int.negSucc 7201341,
    Int.ofNat 1999289, Int.ofNat 18042761, Int.negSucc 4959702, Int.negSucc 19784791, Int.ofNat 1553941, Int.ofNat 9120515, Int.negSucc 2570175, Int.negSucc 3189936,
    Int.ofNat 3271945, Int.ofNat 2888845, Int.negSucc 685080, Int.negSucc 529270, Int.ofNat 524201, Int.negSucc 340179, Int.negSucc 354523, Int.ofNat 97045,
    Int.negSucc 126822, Int.negSucc 62434, Int.ofNat 28718, Int.negSucc 9989, Int.negSucc 612, Int.negSucc 3608, Int.ofNat 5694, Int.negSucc 2925,
    Int.negSucc 343, Int.ofNat 1621, Int.negSucc 1345, Int.ofNat 678, Int.negSucc 222, Int.ofNat 31, Int.ofNat 14, Int.negSucc 14
],
  [
    Int.negSucc 87706029382, Int.ofNat 101807118767, Int.ofNat 82401221523, Int.negSucc 285803793898, Int.ofNat 407515909095, Int.negSucc 385725350420, Int.ofNat 224709404546, Int.ofNat 11662815897,
    Int.negSucc 234026854090, Int.ofNat 369440492394, Int.negSucc 389914478043, Int.ofNat 315675301218, Int.negSucc 196270227164, Int.ofNat 82851077145, Int.negSucc 7075031208, Int.negSucc 25246364511,
    Int.ofNat 26773298451, Int.negSucc 15672152177, Int.ofNat 5207122850, Int.negSucc 253573342, Int.negSucc 412410486, Int.negSucc 209005282, Int.ofNat 337805676, Int.ofNat 109696498,
    Int.negSucc 452388400, Int.ofNat 347025160, Int.ofNat 31132902, Int.negSucc 284445974, Int.ofNat 245361269, Int.negSucc 38919712, Int.negSucc 125540514, Int.ofNat 130224168,
    Int.negSucc 39094539, Int.negSucc 44474335, Int.ofNat 60213754, Int.negSucc 22074499, Int.negSucc 14800726, Int.ofNat 21798724, Int.negSucc 11337054, Int.negSucc 7369794,
    Int.ofNat 11568542, Int.negSucc 836590, Int.ofNat 514875, Int.ofNat 10244942, Int.negSucc 9089861, Int.negSucc 4480892, Int.ofNat 3118598, Int.negSucc 7186615,
    Int.ofNat 11405692, Int.ofNat 11199809, Int.negSucc 18186311, Int.negSucc 12333683, Int.ofNat 10776579, Int.ofNat 4848477, Int.negSucc 6065185, Int.ofNat 31436,
    Int.ofNat 4755297, Int.ofNat 689870, Int.negSucc 1191168, Int.ofNat 176089, Int.ofNat 110527, Int.negSucc 359866, Int.negSucc 169488, Int.ofNat 1798,
    Int.negSucc 38734, Int.negSucc 90304, Int.ofNat 50490, Int.ofNat 12713, Int.negSucc 44380, Int.ofNat 31455, Int.negSucc 6034, Int.negSucc 8003,
    Int.ofNat 9023, Int.negSucc 4874, Int.ofNat 1316, Int.ofNat 242, Int.negSucc 511, Int.ofNat 346, Int.negSucc 165, Int.ofNat 63
],
  [
    Int.negSucc 54286395953, Int.ofNat 83101964583, Int.negSucc 6442592636, Int.negSucc 117752053400, Int.ofNat 272809088028, Int.negSucc 424862364463, Int.ofNat 530233187096, Int.negSucc 552955888341,
    Int.ofNat 482473869770, Int.negSucc 340568462702, Int.ofNat 172347691993, Int.negSucc 26340470217, Int.negSucc 65446918642, Int.ofNat 97011413494, Int.negSucc 84397514022, Int.ofNat 52737888573,
    Int.negSucc 23040438051, Int.ofNat 5211108270, Int.ofNat 1121685003, Int.negSucc 1248344614, Int.ofNat 96434500, Int.ofNat 224112743, Int.ofNat 134149303, Int.negSucc 347460873,
    Int.ofNat 138480037, Int.ofNat 215528408, Int.negSucc 335336493, Int.ofNat 160240326, Int.ofNat 89348962, Int.negSucc 200569419, Int.ofNat 122732589, Int.ofNat 15421111,
    Int.negSucc 89809266, Int.ofNat 68810546, Int.negSucc 2438290, Int.negSucc 38031961, Int.ofNat 30669444, Int.negSucc 6148226, Int.negSucc 16798058, Int.ofNat 15483165,
    Int.ofNat 1246090, Int.negSucc 3032948, Int.ofNat 9551712, Int.negSucc 1132234, Int.negSucc 11400488, Int.ofNat 2815125, Int.ofNat 528866, Int.negSucc 1502850,
    Int.ofNat 15126609, Int.negSucc 3836231, Int.negSucc 22322732, Int.ofNat 1544701, Int.ofNat 13674996, Int.negSucc 3127954, Int.negSucc 5531695, Int.ofNat 4336849,
    Int.ofNat 3384353, Int.negSucc 1003009, Int.negSucc 919450, Int.ofNat 396040, Int.ofNat 110428, Int.negSucc 659693, Int.ofNat 79551, Int.ofNat 145372,
    Int.negSucc 340523, Int.ofNat 144084, Int.ofNat 59535, Int.negSucc 131604, Int.ofNat 83395, Int.negSucc 13097, Int.negSucc 21823, Int.ofNat 22792,
    Int.negSucc 11719, Int.ofNat 2906, Int.ofNat 718, Int.negSucc 1225, Int.ofNat 776, Int.negSucc 346, Int.ofNat 122, Int.negSucc 35
],
  [
    Int.negSucc 88301576798, Int.ofNat 199620405007, Int.negSucc 259288197819, Int.ofNat 330322712506, Int.negSucc 379945159125, Int.ofNat 379653405105, Int.negSucc 316841630640, Int.ofNat 201021572819,
    Int.negSucc 61241849176, Int.negSucc 65277184591, Int.ofNat 148060225186, Int.negSucc 174808788116, Int.ofNat 153716248868, Int.negSucc 106527757866, Int.ofNat 56875377030, Int.negSucc 20532931762,
    Int.ofNat 1883776285, Int.ofNat 3335344083, Int.negSucc 2295558312, Int.ofNat 426625613, Int.ofNat 256729198, Int.negSucc 68190222, Int.negSucc 107356830, Int.negSucc 28632434,
    Int.ofNat 236805156, Int.negSucc 227526414, Int.ofNat 5774653, Int.ofNat 193302723, Int.negSucc 207860676, Int.ofNat 58877893, Int.ofNat 91819898, Int.negSucc 126390261,
    Int.ofNat 59055962, Int.ofNat 28438839, Int.negSucc 59990294, Int.ofNat 29651157, Int.ofNat 6470065, Int.negSucc 25970793, Int.ofNat 12690491, Int.ofNat 11319958,
    Int.negSucc 9709722, Int.ofNat 8415096, Int.ofNat 5086019, Int.negSucc 14154519, Int.negSucc 1575921, Int.ofNat 5338380, Int.negSucc 1781641, Int.ofNat 7171859,
    Int.ofNat 8678496, Int.negSucc 18540067, Int.negSucc 13588801, Int.ofNat 14754149, Int.ofNat 6622826, Int.negSucc 8746660, Int.negSucc 409147, Int.ofNat 5933313,
    Int.ofNat 1011650, Int.negSucc 2113968, Int.negSucc 96942, Int.ofNat 737637, Int.negSucc 738226, Int.negSucc 127496, Int.ofNat 289063, Int.negSucc 422803,
    Int.ofNat 122045, Int.ofNat 119747, Int.negSucc 178644, Int.ofNat 93799, Int.negSucc 235, Int.negSucc 35938, Int.ofNat 28300, Int.negSucc 10627,
    Int.ofNat 256, Int.ofNat 2227, Int.negSucc 1430, Int.ofNat 405, Int.ofNat 55, Int.negSucc 130, Int.ofNat 84, Int.negSucc 38
]
]

private def st_HH_ccc5_p5 : List (List Int) := [
  [
    Int.ofNat 165853070225, Int.negSucc 302366448178, Int.ofNat 221426347237, Int.negSucc 107724916338, Int.negSucc 14332617201, Int.ofNat 121734891006, Int.negSucc 198100646598, Int.ofNat 235841702013,
    Int.negSucc 235868997047, Int.ofNat 205795709523, Int.negSucc 157509312041, Int.ofNat 104249276832, Int.negSucc 57460497619, Int.ofNat 24152708535, Int.negSucc 5742663180, Int.negSucc 954272685,
    Int.ofNat 1247234812, Int.ofNat 222901238, Int.negSucc 984472708, Int.ofNat 743198456, Int.negSucc 194283728, Int.negSucc 56412658, Int.negSucc 19587552, Int.ofNat 123280840,
    Int.negSucc 58513494, Int.negSucc 120481713, Int.ofNat 208086381, Int.negSucc 126178476, Int.negSucc 44909077, Int.ofNat 151760745, Int.negSucc 116533615, Int.ofNat 8088777,
    Int.ofNat 78386812, Int.negSucc 80289888, Int.ofNat 19088950, Int.ofNat 26953362, Int.negSucc 41077242, Int.ofNat 16625751, Int.ofNat 11069329, Int.negSucc 6348930,
    Int.ofNat 4256567, Int.ofNat 5556457, Int.negSucc 6757329, Int.negSucc 12421775, Int.ofNat 7553907, Int.ofNat 2662578, Int.negSucc 370016, Int.ofNat 12075972,
    Int.negSucc 6033171, Int.negSucc 21894720, Int.ofNat 4574807, Int.ofNat 16218781, Int.negSucc 4242602, Int.negSucc 7681544, Int.ofNat 4914933, Int.ofNat 5113356,
    Int.negSucc 2116666, Int.negSucc 1602118, Int.ofNat 909930, Int.negSucc 225139, Int.negSucc 200805, Int.ofNat 18456, Int.negSucc 351628, Int.ofNat 212967,
    Int.ofNat 31809, Int.negSucc 174955, Int.ofNat 123662, Int.negSucc 14771, Int.negSucc 38867, Int.ofNat 32963, Int.negSucc 10089, Int.negSucc 2860,
    Int.ofNat 4311, Int.negSucc 1666, Int.negSucc 311, Int.ofNat 829, Int.negSucc 625, Int.ofNat 322, Int.negSucc 130, Int.ofNat 43
],
  [
    Int.ofNat 157872833457, Int.negSucc 307140368825, Int.ofNat 287874564547, Int.negSucc 272450791614, Int.ofNat 271697884719, Int.negSucc 283267287431, Int.ofNat 291379856447, Int.negSucc 276258261917,
    Int.ofNat 226949776961, Int.negSucc 148921914463, Int.ofNat 61791556322, Int.ofNat 11019104738, Int.negSucc 53729065311, Int.ofNat 64255520455, Int.negSucc 52195180910, Int.ofNat 31673003219,
    Int.negSucc 13886268725, Int.ofNat 3591175122, Int.ofNat 89978879, Int.negSucc 370228065, Int.negSucc 70365690, Int.ofNat 179078302, Int.negSucc 61942019, Int.ofNat 14207398,
    Int.negSucc 88531307, Int.ofNat 111489723, Int.negSucc 14402393, Int.negSucc 118858188, Int.ofNat 158323629, Int.negSucc 64250229, Int.negSucc 55731129, Int.ofNat 108575321,
    Int.negSucc 63430487, Int.negSucc 21809235, Int.ofNat 57846615, Int.negSucc 44312833, Int.negSucc 2530773, Int.ofNat 34158802, Int.negSucc 22300796, Int.ofNat 9818446,
    Int.ofNat 7367689, Int.negSucc 12303392, Int.negSucc 1995609, Int.negSucc 5770641, Int.ofNat 7839574, Int.ofNat 1915549, Int.ofNat 2249596, Int.ofNat 5572588,
    Int.negSucc 16058738, Int.negSucc 9021659, Int.ofNat 16428251, Int.ofNat 7221432, Int.negSucc 11407678, Int.negSucc 1678752, Int.ofNat 8957899, Int.ofNat 781195,
    Int.negSucc 3733571, Int.negSucc 38700, Int.ofNat 817424, Int.ofNat 145023, Int.negSucc 667663, Int.negSucc 332822, Int.ofNat 579930, Int.negSucc 221022,
    Int.negSucc 200198, Int.ofNat 257639, Int.negSucc 97263, Int.negSucc 31005, Int.ofNat 53854, Int.negSucc 25755, Int.ofNat 2178, Int.ofNat 4008,
    Int.negSucc 1905, Int.negSucc 387, Int.ofNat 948, Int.negSucc 629, Int.ofNat 257, Int.negSucc 65, Int.ofNat 4, Int.ofNat 5
],
  [
    Int.negSucc 144054631510, Int.ofNat 282955474733, Int.negSucc 265169364385, Int.ofNat 229414512288, Int.negSucc 171315088762, Int.ofNat 92050401591, Int.negSucc 868823053, Int.negSucc 86089189019,
    Int.ofNat 150981475796, Int.negSucc 181078820575, Int.ofNat 174062389822, Int.negSucc 138706264130, Int.ofNat 90785412069, Int.negSucc 46174731187, Int.ofNat 15024830536, Int.ofNat 513563629,
    Int.negSucc 4414346800, Int.ofNat 2827173264, Int.negSucc 533633696, Int.negSucc 479502779, Int.ofNat 369362474, Int.negSucc 13223849, Int.negSucc 105788770, Int.ofNat 20369175,
    Int.ofNat 22265189, Int.ofNat 47477461, Int.negSucc 123281656, Int.ofNat 97974411, Int.ofNat 22810410, Int.negSucc 115099091, Int.ofNat 108577100, Int.negSucc 22484376,
    Int.negSucc 62021626, Int.ofNat 69738376, Int.negSucc 26675569, Int.negSucc 24313732, Int.ofNat 41071362, Int.negSucc 12329515, Int.negSucc 9467064, Int.ofNat 20446933,
    Int.negSucc 14495220, Int.negSucc 7827412, Int.ofNat 5984658, Int.negSucc 5131490, Int.ofNat 7816343, Int.ofNat 2477648, Int.negSucc 2771116, Int.negSucc 2588344,
    Int.negSucc 11791746, Int.ofNat 5830224, Int.ofNat 17213056, Int.negSucc 6200017, Int.negSucc 10898670, Int.ofNat 8195012, Int.ofNat 6579131, Int.negSucc 4392530,
    Int.negSucc 2734037, Int.ofNat 1764702, Int.ofNat 1149959, Int.negSucc 1463267, Int.negSucc 508972, Int.ofNat 1007843, Int.negSucc 385964, Int.negSucc 305036,
    Int.ofNat 387458, Int.negSucc 131435, Int.negSucc 55847, Int.ofNat 74808, Int.negSucc 26947, Int.negSucc 2522, Int.ofNat 4341, Int.ofNat 1350,
    Int.negSucc 3316, Int.ofNat 1975, Int.negSucc 341, Int.negSucc 378, Int.ofNat 421, Int.negSucc 255, Int.ofNat 115, Int.negSucc 42
],
  [
    Int.ofNat 297108001718, Int.negSucc 512516449586, Int.ofNat 292483627827, Int.negSucc 544644960, Int.negSucc 278349247145, Int.ofNat 469422373998, Int.negSucc 531741891163, Int.ofNat 468458404755,
    Int.negSucc 320250114337, Int.ofNat 146008816323, Int.ofNat 536352333, Int.negSucc 88185562790, Int.ofNat 113652324292, Int.negSucc 94851821400, Int.ofNat 57672475638, Int.negSucc 23488292945,
    Int.ofNat 2699556971, Int.ofNat 4679037850, Int.negSucc 4160332305, Int.ofNat 1489077662, Int.ofNat 186838829, Int.negSucc 448539081, Int.ofNat 116355226, Int.ofNat 82845036,
    Int.negSucc 25538829, Int.negSucc 63002002, Int.ofNat 31760797, Int.ofNat 78521978, Int.negSucc 125295035, Int.ofNat 60188262, Int.ofNat 43663320, Int.negSucc 99404404,
    Int.ofNat 61316463, Int.ofNat 9559338, Int.negSucc 51786151, Int.ofNat 46963177, Int.negSucc 1552993, Int.negSucc 22208223, Int.ofNat 23237062, Int.negSucc 11198358,
    Int.negSucc 12545289, Int.ofNat 8450290, Int.negSucc 3255730, Int.ofNat 3162228, Int.ofNat 7571429, Int.negSucc 6300534, Int.negSucc 4273245, Int.negSucc 4413116,
    Int.negSucc 3760492, Int.ofNat 17156100, Int.ofNat 6091603, Int.negSucc 15799934, Int.ofNat 664395, Int.ofNat 12040696, Int.negSucc 1154771, Int.negSucc 6337663,
    Int.ofNat 1176560, Int.ofNat 2882221, Int.negSucc 1847956, Int.negSucc 949892, Int.ofNat 1263192, Int.negSucc 403711, Int.negSucc 337087, Int.ofNat 370900,
    Int.negSucc 98399, Int.negSucc 54461, Int.ofNat 37799, Int.ofNat 9993, Int.negSucc 14253, Int.negSucc 5084, Int.ofNat 15315, Int.negSucc 11550,
    Int.ofNat 3890, Int.ofNat 708, Int.negSucc 1781, Int.ofNat 1280, Int.negSucc 618, Int.ofNat 227, Int.negSucc 65, Int.ofNat 14
],
  [
    Int.negSucc 338161382453, Int.ofNat 566917402767, Int.negSucc 284506937256, Int.negSucc 55061634718, Int.ofNat 319564273493, Int.negSucc 418641315976, Int.ofNat 338364203385, Int.negSucc 137571683101,
    Int.negSucc 87863570841, Int.ofNat 251640335655, Int.negSucc 310778949405, Int.ofNat 273140422015, Int.negSucc 180764181744, Int.ofNat 82553070872, Int.negSucc 11996998552, Int.negSucc 21116634308,
    Int.ofNat 25396360715, Int.negSucc 16325697117, Int.ofNat 6311148201, Int.negSucc 746635930, Int.negSucc 643321365, Int.ofNat 232419654, Int.ofNat 194876726, Int.negSucc 177410785,
    Int.ofNat 18023616, Int.ofNat 24091232, Int.ofNat 42342208, Int.negSucc 66231734, Int.negSucc 5598266, Int.ofNat 84189223, Int.negSucc 98696478, Int.ofNat 26082829,
    Int.ofNat 48039582, Int.negSucc 64614979, Int.ofNat 33538438, Int.ofNat 22846440, Int.negSucc 34747137, Int.ofNat 17069236, Int.ofNat 5669004, Int.negSucc 28664291,
    Int.ofNat 13618108, Int.ofNat 2258521, Int.negSucc 7696632, Int.ofNat 18153804, Int.negSucc 7849738, Int.negSucc 9182317, Int.ofNat 2099622, Int.negSucc 8216909,
    Int.ofNat 8948694, Int.ofNat 16110416, Int.negSucc 11237273, Int.negSucc 10313505, Int.ofNat 12234042, Int.ofNat 6354776, Int.negSucc 8268819, Int.negSucc 2163079,
    Int.ofNat 4460065, Int.negSucc 907505, Int.negSucc 1564617, Int.ofNat 929986, Int.negSucc 218963, Int.negSucc 91168, Int.ofNat 102493, Int.negSucc 87597,
    Int.ofNat 117126, Int.negSucc 121898, Int.ofNat 55434, Int.ofNat 31186, Int.negSucc 68718, Int.ofNat 50613, Int.negSucc 15530, Int.negSucc 6114,
    Int.ofNat 10458, Int.negSucc 6706, Int.ofNat 2534, Int.negSucc 367, Int.negSucc 257, Int.ofNat 255, Int.negSucc 136, Int.ofNat 55
],
  [
    Int.ofNat 17474119701, Int.negSucc 27481356086, Int.ofNat 14898785761, Int.negSucc 19570951219, Int.ofNat 59892810374, Int.negSucc 135420267500, Int.ofNat 223546780651, Int.negSucc 290076863835,
    Int.ofNat 307024107625, Int.negSucc 266914231481, Int.ofNat 185448790815, Int.negSucc 92193185764, Int.ofNat 15599205637, Int.ofNat 28712179110, Int.negSucc 41185875956, Int.ofNat 33198457173,
    Int.negSucc 18550624695, Int.ofNat 6717958983, Int.negSucc 811270092, Int.negSucc 578314273, Int.ofNat 173163408, Int.ofNat 231684914, Int.negSucc 187939208, Int.ofNat 623359,
    Int.ofNat 76673934, Int.negSucc 35456421, Int.ofNat 3914490, Int.negSucc 37135432, Int.ofNat 62087201, Int.negSucc 41722380, Int.negSucc 32907224, Int.ofNat 80457440,
    Int.negSucc 62192303, Int.ofNat 10849794, Int.ofNat 45155640, Int.negSucc 43537363, Int.ofNat 13841849, Int.ofNat 10214907, Int.negSucc 24491066, Int.ofNat 2172446,
    Int.ofNat 13411521, Int.negSucc 9596567, Int.ofNat 7814128, Int.ofNat 9052397, Int.negSucc 19206091, Int.ofNat 2242841, Int.ofNat 1323940, Int.negSucc 3753910,
    Int.ofNat 15442336, Int.negSucc 239679, Int.negSucc 17337722, Int.ofNat 5021808, Int.ofNat 14695243, Int.negSucc 5813600, Int.negSucc 7469051, Int.ofNat 4178128,
    Int.ofNat 1582689, Int.negSucc 1644969, Int.negSucc 369531, Int.ofNat 125783, Int.ofNat 479953, Int.negSucc 417664, Int.negSucc 22130, Int.ofNat 345539,
    Int.negSucc 364559, Int.ofNat 149993, Int.ofNat 80894, Int.negSucc 164538, Int.ofNat 111089, Int.negSucc 24999, Int.negSucc 22657, Int.ofNat 27898,
    Int.negSucc 15745, Int.ofNat 4757, Int.ofNat 252, Int.negSucc 1280, Int.ofNat 917, Int.negSucc 443, Int.ofNat 169, Int.negSucc 53
],
  [
    Int.negSucc 69846160460, Int.ofNat 138988810356, Int.negSucc 141941458134, Int.ofNat 158648190284, Int.negSucc 193275350050, Int.ofNat 235980629208, Int.negSucc 264987467116, Int.ofNat 258130441409,
    Int.negSucc 206553743654, Int.ofNat 121114421800, Int.negSucc 27512747386, Int.negSucc 46741065125, Int.ofNat 85089212073, Int.negSucc 87450466041, Int.ofNat 66518829630, Int.negSucc 38840747643,
    Int.ofNat 16594293533, Int.negSucc 4180161343, Int.negSucc 158440899, Int.ofNat 491563942, Int.ofNat 33140290, Int.negSucc 163295058, Int.negSucc 6939650, Int.ofNat 128466287,
    Int.negSucc 93871983, Int.ofNat 9347304, Int.ofNat 13979979, Int.negSucc 11870114, Int.ofNat 15250121, Int.negSucc 46575668, Int.ofNat 56893634, Int.negSucc 15364650,
    Int.negSucc 33348707, Int.ofNat 65499085, Int.negSucc 39374045, Int.negSucc 10683973, Int.ofNat 34812870, Int.negSucc 36502783, Int.ofNat 5169980, Int.ofNat 18671308,
    Int.negSucc 12296590, Int.ofNat 7008858, Int.ofNat 5876037, Int.negSucc 12682740, Int.negSucc 4804439, Int.ofNat 7410309, Int.negSucc 50993, Int.ofNat 4932209,
    Int.ofNat 5842381, Int.negSucc 15865808, Int.negSucc 5687819, Int.ofNat 18360609, Int.ofNat 1668860, Int.negSucc 11998549, Int.ofNat 571881, Int.ofNat 4693735,
    Int.negSucc 143698, Int.negSucc 2381354, Int.negSucc 81392, Int.ofNat 1499892, Int.negSucc 857402, Int.negSucc 96513, Int.ofNat 546118, Int.negSucc 556019,
    Int.ofNat 268484, Int.ofNat 79640, Int.negSucc 237619, Int.ofNat 176717, Int.negSucc 46486, Int.negSucc 30830, Int.ofNat 40868, Int.negSucc 22555,
    Int.ofNat 6225, Int.ofNat 633, Int.negSucc 1643, Int.ofNat 946, Int.negSucc 329, Int.ofNat 63, Int.ofNat 5, Int.negSucc 10
],
  [
    Int.negSucc 31884842875, Int.ofNat 43931795182, Int.ofNat 8743581032, Int.negSucc 75592089536, Int.ofNat 131491477551, Int.negSucc 153316376148, Int.ofNat 128955805898, Int.negSucc 63115089630,
    Int.negSucc 23754049222, Int.ofNat 103711804084, Int.negSucc 153161032802, Int.ofNat 162209705441, Int.negSucc 136877756167, Int.ofNat 93758631392, Int.negSucc 50805113486, Int.ofNat 19762957596,
    Int.negSucc 3478823131, Int.negSucc 1704989140, Int.ofNat 1564446286, Int.negSucc 376501342, Int.negSucc 137650200, Int.ofNat 53223518, Int.ofNat 91459476, Int.negSucc 74686811,
    Int.negSucc 33504785, Int.ofNat 73958793, Int.negSucc 54154107, Int.ofNat 19282007, Int.negSucc 6155807, Int.ofNat 5131586, Int.ofNat 25958442, Int.negSucc 45305668,
    Int.ofNat 44858707, Int.negSucc 8343635, Int.negSucc 40473754, Int.ofNat 42911604, Int.negSucc 22854701, Int.negSucc 13365030, Int.ofNat 35024413, Int.negSucc 13032408,
    Int.negSucc 2739050, Int.ofNat 12665291, Int.negSucc 15886460, Int.negSucc 7225947, Int.ofNat 11281386, Int.ofNat 2879521, Int.ofNat 1267307, Int.ofNat 6087424,
    Int.negSucc 11398076, Int.negSucc 12767331, Int.ofNat 15258985, Int.ofNat 10339448, Int.negSucc 12269530, Int.negSucc 5948929, Int.ofNat 6413415, Int.ofNat 3449918,
    Int.negSucc 4161526, Int.negSucc 1436660, Int.ofNat 2611196, Int.negSucc 710762, Int.negSucc 368084, Int.ofNat 536099, Int.negSucc 614990, Int.ofNat 441170,
    Int.ofNat 17326, Int.negSucc 325598, Int.ofNat 278445, Int.negSucc 75779, Int.negSucc 52640, Int.ofNat 65462, Int.negSucc 30893, Int.ofNat 3982,
    Int.ofNat 4308, Int.negSucc 3167, Int.ofNat 762, Int.ofNat 352, Int.negSucc 479, Int.ofNat 297, Int.negSucc 134, Int.ofNat 49
]
]

private def st_HH_ccc5_p6 : List (List Int) := [
  [
    Int.ofNat 221998043158, Int.negSucc 398221800078, Int.ofNat 283635138493, Int.negSucc 155805280643, Int.ofNat 72899368330, Int.negSucc 65366577500, Int.ofNat 122681472042, Int.negSucc 202950622444,
    Int.ofNat 258026191350, Int.negSucc 258359649030, Int.ofNat 204518774733, Int.negSucc 121216063573, Int.ofNat 40649827132, Int.ofNat 14090366344, Int.negSucc 36664309674, Int.ofNat 34933576235,
    Int.negSucc 22350222560, Int.ofNat 9921128034, Int.negSucc 2540223466, Int.negSucc 62504187, Int.ofNat 238389501, Int.ofNat 34004420, Int.negSucc 70966159, Int.negSucc 51094938,
    Int.ofNat 88591686, Int.negSucc 29140448, Int.negSucc 30772327, Int.ofNat 49049637, Int.negSucc 24434893, Int.ofNat 23322052, Int.negSucc 18296403, Int.ofNat 1368445,
    Int.ofNat 24494735, Int.negSucc 53049740, Int.ofNat 30720210, Int.ofNat 5704289, Int.negSucc 34011935, Int.ofNat 42358809, Int.negSucc 7105344, Int.negSucc 14490867,
    Int.ofNat 15986639, Int.negSucc 14222487, Int.negSucc 8113532, Int.ofNat 10193826, Int.ofNat 7461361, Int.negSucc 2018936, Int.ofNat 2311538, Int.negSucc 4664873,
    Int.negSucc 13311303, Int.ofNat 9188265, Int.ofNat 14660152, Int.negSucc 7562151, Int.negSucc 12233961, Int.ofNat 4535605, Int.ofNat 8675503, Int.negSucc 4429611,
    Int.negSucc 4178964, Int.ofNat 3164195, Int.ofNat 384635, Int.negSucc 503574, Int.negSucc 133572, Int.negSucc 489290, Int.ofNat 900572, Int.negSucc 279255,
    Int.negSucc 431441, Int.ofNat 492954, Int.negSucc 157906, Int.negSucc 90378, Int.ofNat 120466, Int.negSucc 53115, Int.ofNat 672, Int.ofNat 13264,
    Int.negSucc 8320, Int.ofNat 1932, Int.ofNat 843, Int.negSucc 1137, Int.ofNat 693, Int.negSucc 306, Int.ofNat 108, Int.negSucc 32
],
  [
    Int.negSucc 45936975279, Int.ofNat 100584599713, Int.negSucc 124048655105, Int.ofNat 154417890963, Int.negSucc 179484474020, Int.ofNat 185842797609, Int.negSucc 164009890988, Int.ofNat 113657761745,
    Int.negSucc 45312616937, Int.negSucc 23037662824, Int.ofNat 73486125078, Int.negSucc 95690839613, Int.ofNat 90443201977, Int.negSucc 67551519627, Int.ofNat 39931792616, Int.negSucc 17591634243,
    Int.ofNat 4548330128, Int.ofNat 418367811, Int.negSucc 959609910, Int.ofNat 259565838, Int.ofNat 123046771, Int.negSucc 75455065, Int.negSucc 53689970, Int.ofNat 53721128,
    Int.ofNat 32305617, Int.negSucc 66889847, Int.ofNat 47922953, Int.ofNat 1138143, Int.negSucc 16623145, Int.ofNat 13850361, Int.negSucc 23018908, Int.ofNat 24927288,
    Int.negSucc 28054542, Int.negSucc 1965737, Int.ofNat 35620567, Int.negSucc 36946890, Int.ofNat 23221825, Int.ofNat 15872519, Int.negSucc 33949827, Int.ofNat 16413341,
    Int.negSucc 3858893, Int.negSucc 15748416, Int.ofNat 17290610, Int.ofNat 5679405, Int.negSucc 4579304, Int.ofNat 651621, Int.negSucc 5603011, Int.negSucc 7846615,
    Int.ofNat 6816311, Int.ofNat 12819778, Int.negSucc 1556131, Int.negSucc 14327345, Int.negSucc 794916, Int.ofNat 13158435, Int.negSucc 2080628, Int.negSucc 7768085,
    Int.ofNat 2539111, Int.ofNat 2358176, Int.negSucc 162400, Int.negSucc 1542070, Int.negSucc 366665, Int.ofNat 1823290, Int.negSucc 838695, Int.negSucc 608227,
    Int.ofNat 864178, Int.negSucc 310624, Int.negSucc 133155, Int.ofNat 195182, Int.negSucc 85008, Int.ofNat 896, Int.ofNat 19137, Int.negSucc 10645,
    Int.ofNat 1785, Int.ofNat 1152, Int.negSucc 965, Int.ofNat 308, Int.ofNat 14, Int.negSucc 74, Int.ofNat 49, Int.negSucc 22
],
  [
    Int.ofNat 219400424733, Int.negSucc 388761438976, Int.ofNat 253782238303, Int.negSucc 73731528445, Int.negSucc 101120217504, Int.ofNat 227280474168, Int.negSucc 281324477467, Int.ofNat 264561561964,
    Int.negSucc 198418060978, Int.ofNat 113499450496, Int.negSucc 37650457994, Int.negSucc 12461761792, Int.ofNat 33570796890, Int.negSucc 32704562020, Int.ofNat 21067423945, Int.negSucc 8509275354,
    Int.ofNat 349110804, Int.ofNat 2601895306, Int.negSucc 2244517327, Int.ofNat 910100246, Int.negSucc 7601744, Int.negSucc 182450856, Int.ofNat 37107430, Int.ofNat 93620151,
    Int.negSucc 66555238, Int.negSucc 11566747, Int.ofNat 53955904, Int.negSucc 43486530, Int.ofNat 9100416, Int.negSucc 7620756, Int.ofNat 2658036, Int.ofNat 3379692,
    Int.negSucc 21941032, Int.ofNat 41179013, Int.negSucc 18991867, Int.negSucc 5657788, Int.ofNat 30725019, Int.negSucc 34957498, Int.ofNat 2433457, Int.ofNat 11865204,
    Int.negSucc 18094476, Int.ofNat 14111012, Int.ofNat 11196624, Int.negSucc 9728252, Int.negSucc 911177, Int.negSucc 3693666, Int.negSucc 6726226, Int.ofNat 7386126,
    Int.ofNat 9017744, Int.ofNat 1287537, Int.negSucc 11220182, Int.negSucc 6457819, Int.ofNat 14037548, Int.ofNat 2636572, Int.negSucc 10547268, Int.ofNat 83300,
    Int.ofNat 4826897, Int.ofNat 913662, Int.negSucc 3453503, Int.negSucc 485303, Int.ofNat 3088231, Int.negSucc 1361116, Int.negSucc 1002721, Int.ofNat 1314102,
    Int.negSucc 388789, Int.negSucc 252498, Int.ofNat 276394, Int.negSucc 86581, Int.negSucc 19652, Int.ofNat 25409, Int.negSucc 4602, Int.negSucc 4858,
    Int.ofNat 3555, Int.negSucc 309, Int.negSucc 1140, Int.ofNat 1107, Int.negSucc 648, Int.ofNat 287, Int.negSucc 103, Int.ofNat 31
],
  [
    Int.negSucc 345557363893, Int.ofNat 592000253227, Int.negSucc 334605754411, Int.ofNat 19992826925, Int.ofNat 235870007423, Int.negSucc 352392273856, Int.ofNat 313925011611, Int.negSucc 166926138483,
    Int.negSucc 10137347619, Int.ofNat 145501538767, Int.negSucc 202092746664, Int.ofNat 183652714088, Int.negSucc 121494794244, Int.ofNat 52811920457, Int.negSucc 3280578993, Int.negSucc 19341743295,
    Int.ofNat 21185524468, Int.negSucc 13527755072, Int.ofNat 5460094435, Int.negSucc 881322503, Int.negSucc 404422620, Int.ofNat 210426481, Int.ofNat 98794731, Int.negSucc 98042160,
    Int.negSucc 35386131, Int.ofNat 83017080, Int.negSucc 41376598, Int.negSucc 24870081, Int.ofNat 32929459, Int.negSucc 17754848, Int.ofNat 10166731, Int.negSucc 9107239,
    Int.ofNat 16816670, Int.ofNat 6589933, Int.negSucc 26792797, Int.ofNat 27803487, Int.negSucc 15746905, Int.negSucc 19884663, Int.ofNat 29343667, Int.negSucc 16172126,
    Int.ofNat 2983679, Int.ofNat 20390062, Int.negSucc 18152148, Int.ofNat 460261, Int.ofNat 202223, Int.negSucc 7524136, Int.ofNat 10604151, Int.ofNat 3689817,
    Int.negSucc 684969, Int.negSucc 5586777, Int.negSucc 8896327, Int.ofNat 10811435, Int.ofNat 7247620, Int.negSucc 10495613, Int.negSucc 3937936, Int.ofNat 6623282,
    Int.ofNat 3118601, Int.negSucc 5584253, Int.negSucc 940082, Int.ofNat 4437514, Int.negSucc 1691363, Int.negSucc 1440161, Int.ofNat 1571863, Int.negSucc 302223,
    Int.negSucc 349641, Int.ofNat 237102, Int.negSucc 10580, Int.negSucc 38160, Int.negSucc 4966, Int.ofNat 28258, Int.negSucc 17892, Int.ofNat 1379,
    Int.ofNat 5989, Int.negSucc 5615, Int.ofNat 3006, Int.negSucc 1082, Int.ofNat 230, Int.ofNat 12, Int.negSucc 38, Int.ofNat 21
],
  [
    Int.negSucc 47554890938, Int.ofNat 90243437199, Int.negSucc 72700340918, Int.ofNat 36596642256, Int.ofNat 20080063582, Int.negSucc 89979857194, Int.ofNat 156454625414, Int.negSucc 199956497034,
    Int.ofNat 207149968120, Int.negSucc 177414823853, Int.ofNat 122981675817, Int.negSucc 62834225771, Int.ofNat 14156621159, Int.ofNat 14122470415, Int.negSucc 22671344702, Int.ofNat 18604465531,
    Int.negSucc 10292389911, Int.ofNat 3516101987, Int.negSucc 175748745, Int.negSucc 518805589, Int.ofNat 186071182, Int.ofNat 96518671, Int.negSucc 89954215, Int.negSucc 28477943,
    Int.ofNat 55347281, Int.negSucc 8198139, Int.negSucc 44194422, Int.ofNat 43901486, Int.negSucc 9601833, Int.negSucc 5203910, Int.ofNat 12588550, Int.negSucc 5279079,
    Int.ofNat 11712735, Int.negSucc 21021877, Int.ofNat 6720712, Int.ofNat 6110658, Int.negSucc 25817419, Int.ofNat 24169890, Int.ofNat 2544405, Int.negSucc 14312406,
    Int.ofNat 23061008, Int.negSucc 13603910, Int.negSucc 10545638, Int.ofNat 11294775, Int.negSucc 8322294, Int.ofNat 8209272, Int.ofNat 6749103, Int.negSucc 6541762,
    Int.negSucc 2554233, Int.negSucc 6550469, Int.ofNat 5350236, Int.ofNat 9165726, Int.negSucc 7182530, Int.negSucc 8012135, Int.ofNat 6457710, Int.ofNat 6442228,
    Int.negSucc 7292411, Int.negSucc 2074313, Int.ofNat 5777579, Int.negSucc 1699772, Int.negSucc 1843651, Int.ofNat 1490745, Int.negSucc 45622, Int.negSucc 287259,
    Int.negSucc 51132, Int.ofNat 164310, Int.ofNat 3960, Int.negSucc 135253, Int.ofNat 115082, Int.negSucc 33381, Int.negSucc 19399, Int.ofNat 28429,
    Int.negSucc 17393, Int.ofNat 6171, Int.negSucc 607, Int.negSucc 863, Int.ofNat 751, Int.negSucc 389, Int.ofNat 155, Int.negSucc 51
],
  [
    Int.ofNat 156862451425, Int.negSucc 267319367340, Int.ofNat 142198182959, Int.ofNat 23953041021, Int.negSucc 182047089040, Int.ofNat 287759914292, Int.negSucc 315884041884, Int.ofNat 267741247016,
    Int.negSucc 168425910428, Int.ofNat 55404820790, Int.ofNat 36646208686, Int.negSucc 87735925004, Int.ofNat 96686438469, Int.negSucc 76657755425, Int.ofNat 45981010734, Int.negSucc 19343202218,
    Int.ofNat 3432247029, Int.ofNat 2398481566, Int.negSucc 2446038968, Int.ofNat 881038753, Int.ofNat 99126986, Int.negSucc 229787153, Int.ofNat 22380892, Int.ofNat 76926872,
    Int.negSucc 25642496, Int.negSucc 40101139, Int.ofNat 42750199, Int.ofNat 8435263, Int.negSucc 30574731, Int.ofNat 26057729, Int.negSucc 5279825, Int.negSucc 6954603,
    Int.ofNat 1000023, Int.negSucc 10930044, Int.ofNat 15340271, Int.negSucc 17128798, Int.ofNat 7929762, Int.ofNat 19737876, Int.negSucc 25481632, Int.ofNat 18471662,
    Int.negSucc 3063228, Int.negSucc 19811111, Int.ofNat 17644523, Int.negSucc 6136574, Int.ofNat 2287334, Int.ofNat 9253993, Int.negSucc 8528288, Int.negSucc 1831042,
    Int.negSucc 1476227, Int.ofNat 841012, Int.ofNat 7031515, Int.negSucc 1996004, Int.negSucc 10136581, Int.ofNat 3887595, Int.ofNat 9931544, Int.negSucc 7705107,
    Int.negSucc 4021304, Int.ofNat 6900000, Int.negSucc 1255889, Int.negSucc 2281796, Int.ofNat 1202106, Int.ofNat 241788, Int.negSucc 51611, Int.negSucc 464809,
    Int.ofNat 294121, Int.ofNat 165448, Int.negSucc 332563, Int.ofNat 191461, Int.negSucc 7958, Int.negSucc 68825, Int.ofNat 57855, Int.negSucc 24421,
    Int.ofNat 3122, Int.ofNat 3500, Int.negSucc 3201, Int.ofNat 1596, Int.negSucc 556, Int.ofNat 133, Int.negSucc 13, Int.negSucc 5
],
  [
    Int.negSucc 212481756894, Int.ofNat 368549612133, Int.negSucc 221072171709, Int.ofNat 38516283836, Int.ofNat 112718183990, Int.negSucc 183057564519, Int.ofNat 158365910946, Int.negSucc 61997902555,
    Int.negSucc 59218269920, Int.ofNat 157295720176, Int.negSucc 202509435529, Int.ofNat 191561077651, Int.negSucc 142669536467, Int.ofNat 82478614113, Int.negSucc 32813311218, Int.ofNat 3460772717,
    Int.ofNat 7237165429, Int.negSucc 6948873135, Int.ofNat 3293130957, Int.negSucc 590157631, Int.negSucc 281499263, Int.ofNat 150286840, Int.ofNat 76405615, Int.negSucc 81742948,
    Int.negSucc 2574103, Int.ofNat 38547583, Int.ofNat 504295, Int.negSucc 30755420, Int.ofNat 20398530, Int.ofNat 5448998, Int.negSucc 24140898, Int.ofNat 13674924,
    Int.negSucc 6026505, Int.ofNat 2209952, Int.ofNat 3801466, Int.negSucc 6843540, Int.ofNat 19199225, Int.negSucc 16177541, Int.negSucc 1310717, Int.ofNat 13066395,
    Int.negSucc 22442423, Int.ofNat 12258583, Int.ofNat 7291429, Int.negSucc 10642481, Int.ofNat 10532307, Int.negSucc 4973887, Int.negSucc 7770881, Int.ofNat 5977341,
    Int.ofNat 912037, Int.ofNat 1049328, Int.ofNat 2999141, Int.negSucc 9075142, Int.negSucc 548407, Int.ofNat 12513148, Int.negSucc 6482609, Int.negSucc 6438197,
    Int.ofNat 7400331, Int.negSucc 195358, Int.negSucc 2698166, Int.ofNat 557042, Int.ofNat 657605, Int.ofNat 361888, Int.negSucc 1042505, Int.ofNat 382050,
    Int.ofNat 467436, Int.negSucc 598995, Int.ofNat 232673, Int.ofNat 84577, Int.negSucc 154771, Int.ofNat 85766, Int.negSucc 14128, Int.negSucc 14267,
    Int.ofNat 13696, Int.negSucc 6009, Int.ofNat 971, Int.ofNat 688, Int.negSucc 731, Int.ofNat 414, Int.negSucc 176, Int.ofNat 62
],
  [
    Int.ofNat 273280326410, Int.negSucc 484568768678, Int.ofNat 328348154514, Int.negSucc 150897673716, Int.ofNat 29224994165, Int.negSucc 5204170240, Int.ofNat 68142559799, Int.negSucc 166831659699,
    Int.ofNat 241020745372, Int.negSucc 252775219273, Int.ofNat 200767625597, Int.negSucc 113220711609, Int.ofNat 27526805199, Int.ofNat 29475049809, Int.negSucc 50617013033, Int.ofNat 45058460373,
    Int.negSucc 28251435523, Int.ofNat 12582449354, Int.negSucc 3355854432, Int.ofNat 24209911, Int.ofNat 299456443, Int.ofNat 41768461, Int.negSucc 125018531, Int.ofNat 17989040,
    Int.ofNat 50533942, Int.negSucc 23499688, Int.negSucc 18397907, Int.ofNat 10269160, Int.ofNat 13638434, Int.negSucc 27633780, Int.ofNat 11857891, Int.ofNat 7762127,
    Int.negSucc 11286647, Int.ofNat 13988695, Int.negSucc 8955620, Int.ofNat 9449277, Int.negSucc 5312914, Int.negSucc 10736441, Int.ofNat 14895492, Int.negSucc 13779023,
    Int.ofNat 2960895, Int.ofNat 13173558, Int.negSucc 10713579, Int.ofNat 2719191, Int.ofNat 2507097, Int.negSucc 10494511, Int.ofNat 4795718, Int.ofNat 5620713,
    Int.negSucc 4922894, Int.ofNat 5368976, Int.negSucc 4584644, Int.negSucc 5532165, Int.ofNat 13175605, Int.negSucc 3906543, Int.negSucc 8542892, Int.ofNat 7060114,
    Int.ofNat 1216003, Int.negSucc 2905716, Int.negSucc 488430, Int.ofNat 1295722, Int.ofNat 866547, Int.negSucc 1862997, Int.ofNat 621577, Int.ofNat 787021,
    Int.negSucc 963066, Int.ofNat 346829, Int.ofNat 159894, Int.negSucc 256323, Int.ofNat 133920, Int.negSucc 16337, Int.negSucc 27106, Int.ofNat 23803,
    Int.negSucc 10320, Int.ofNat 1944, Int.ofNat 769, Int.negSucc 907, Int.ofNat 494, Int.negSucc 195, Int.ofNat 61, Int.negSucc 15
]
]

private def st_HH_ccc5_p7 : List (List Int) := [
  [
    Int.ofNat 57945191508, Int.negSucc 95221583114, Int.ofNat 38502165678, Int.ofNat 39159088834, Int.negSucc 115774439750, Int.ofNat 168146956499, Int.negSucc 179613314647, Int.ofNat 146721141298,
    Int.negSucc 81249494915, Int.ofNat 5583731043, Int.ofNat 56653573507, Int.negSucc 90116391273, Int.ofNat 92537313857, Int.negSucc 72952475655, Int.ofNat 45238060089, Int.negSucc 21083020946,
    Int.ofNat 6060781686, Int.ofNat 223781825, Int.negSucc 1241841733, Int.ofNat 508159989, Int.ofNat 75037160, Int.negSucc 133881126, Int.negSucc 7168257, Int.ofNat 67366483,
    Int.negSucc 30958070, Int.negSucc 15040829, Int.ofNat 9535949, Int.ofNat 10584323, Int.negSucc 14983013, Int.negSucc 591967, Int.ofNat 18338237, Int.negSucc 15140320,
    Int.ofNat 8189212, Int.ofNat 495724, Int.negSucc 4617422, Int.ofNat 4360063, Int.negSucc 10333128, Int.ofNat 7536318, Int.ofNat 451940, Int.negSucc 7475533,
    Int.ofNat 13497413, Int.negSucc 5093244, Int.negSucc 7635977, Int.ofNat 10875100, Int.negSucc 9789978, Int.ofNat 58756, Int.ofNat 11345509, Int.negSucc 10355835,
    Int.ofNat 3807672, Int.ofNat 2135214, Int.negSucc 9269154, Int.ofNat 11184223, Int.negSucc 369404, Int.negSucc 9672476, Int.ofNat 5713243, Int.ofNat 2689050,
    Int.negSucc 2698934, Int.negSucc 1823892, Int.ofNat 1956343, Int.ofNat 1507677, Int.negSucc 2824656, Int.ofNat 908274, Int.ofNat 1143489, Int.negSucc 1378521,
    Int.ofNat 485354, Int.ofNat 231990, Int.negSucc 358760, Int.ofNat 182510, Int.negSucc 21290, Int.negSucc 34632, Int.ofNat 28852, Int.negSucc 11993,
    Int.ofNat 2667, Int.negSucc 86, Int.negSucc 13, Int.negSucc 173, Int.ofNat 189, Int.negSucc 118, Int.ofNat 55, Int.negSucc 20
],
  [
    Int.negSucc 153835134441, Int.ofNat 269300180934, Int.negSucc 170999151481, Int.ofNat 54749488678, Int.ofNat 33004300347, Int.negSucc 63024112676, Int.ofNat 34762157070, Int.ofNat 27291273353,
    Int.negSucc 88684508764, Int.ofNat 122367791893, Int.negSucc 119207897718, Int.ofNat 87844726176, Int.negSucc 46193297423, Int.ofNat 10934561809, Int.ofNat 9371785938, Int.negSucc 15110307723,
    Int.ofNat 12010560031, Int.negSucc 6389090051, Int.ofNat 2131394048, Int.negSucc 201835509, Int.negSucc 167427404, Int.ofNat 19906444, Int.ofNat 67836046, Int.negSucc 33403989,
    Int.negSucc 17926069, Int.ofNat 20985204, Int.negSucc 509557, Int.negSucc 3037319, Int.negSucc 5981761, Int.ofNat 16957898, Int.negSucc 10969619, Int.negSucc 339351,
    Int.ofNat 5708828, Int.negSucc 8464761, Int.ofNat 3886532, Int.negSucc 3594070, Int.ofNat 1763402, Int.ofNat 4476620, Int.negSucc 4466886, Int.ofNat 3804580,
    Int.ofNat 2847464, Int.negSucc 10926074, Int.ofNat 7309006, Int.ofNat 8426, Int.negSucc 7510860, Int.ofNat 13859220, Int.negSucc 7807810, Int.negSucc 2595791,
    Int.ofNat 7401052, Int.negSucc 10197552, Int.ofNat 6889307, Int.ofNat 3073140, Int.negSucc 9249576, Int.ofNat 3573406, Int.ofNat 3714059, Int.negSucc 1902214,
    Int.negSucc 3235041, Int.ofNat 2401710, Int.ofNat 2346635, Int.negSucc 3882107, Int.ofNat 1172177, Int.ofNat 1616457, Int.negSucc 1905883, Int.ofNat 647457,
    Int.ofNat 357142, Int.negSucc 522577, Int.ofNat 255885, Int.negSucc 17165, Int.negSucc 61586, Int.ofNat 47264, Int.negSucc 17948, Int.ofNat 2340,
    Int.ofNat 1508, Int.negSucc 1073, Int.ofNat 267, Int.ofNat 62, Int.negSucc 98, Int.ofNat 57, Int.negSucc 24, Int.ofNat 8
],
  [
    Int.ofNat 28198730569, Int.negSucc 53615364329, Int.ofNat 47323519490, Int.negSucc 42193930981, Int.ofNat 42176820015, Int.negSucc 47548965086, Int.ofNat 54466984888, Int.negSucc 57216025488,
    Int.ofNat 51707659129, Int.negSucc 37875452003, Int.ofNat 19641315871, Int.negSucc 2629208126, Int.negSucc 8723652128, Int.ofNat 12985194082, Int.negSucc 11657571380, Int.ofNat 7691384892,
    Int.negSucc 3754080983, Int.ofNat 1206817736, Int.negSucc 128993933, Int.negSucc 78349466, Int.ofNat 10245946, Int.ofNat 28550688, Int.negSucc 7495135, Int.negSucc 16703219,
    Int.ofNat 17762786, Int.negSucc 4323729, Int.ofNat 1887039, Int.negSucc 3685940, Int.ofNat 5908120, Int.negSucc 1271170, Int.negSucc 5993765, Int.ofNat 5542205,
    Int.negSucc 4083462, Int.negSucc 1436433, Int.ofNat 3664702, Int.negSucc 2790592, Int.ofNat 3488251, Int.ofNat 1156780, Int.negSucc 5368784, Int.ofNat 8689978,
    Int.negSucc 9774794, Int.ofNat 1734717, Int.ofNat 7805684, Int.negSucc 12631270, Int.ofNat 12583616, Int.negSucc 3193713, Int.negSucc 7297109, Int.ofNat 10721029,
    Int.negSucc 8589914, Int.ofNat 1817645, Int.ofNat 5081052, Int.negSucc 7051497, Int.ofNat 1108131, Int.ofNat 3765627, Int.negSucc 333459, Int.negSucc 4526138,
    Int.ofNat 2390696, Int.ofNat 3392720, Int.negSucc 4898554, Int.ofNat 1353044, Int.ofNat 2144388, Int.negSucc 2472923, Int.ofNat 828601, Int.ofNat 492698,
    Int.negSucc 711260, Int.ofNat 346857, Int.negSucc 16446, Int.negSucc 93062, Int.ofNat 70584, Int.negSucc 26292, Int.ofNat 2417, Int.ofNat 3428,
    Int.negSucc 2476, Int.ofNat 896, Int.negSucc 136, Int.negSucc 56, Int.ofNat 54, Int.negSucc 26, Int.ofNat 9, Int.negSucc 2
],
  [
    Int.negSucc 10172686248, Int.ofNat 20011620312, Int.negSucc 19123320882, Int.ofNat 17880961189, Int.negSucc 16303976406, Int.ofNat 14097697179, Int.negSucc 10847909560, Int.ofNat 6420618789,
    Int.negSucc 1284313613, Int.negSucc 3554283554, Int.ofNat 6972870087, Int.negSucc 8298932963, Int.ofNat 7608908934, Int.negSucc 5645022017, Int.ofNat 3375581812, Int.negSucc 1558085917,
    Int.ofNat 484040267, Int.negSucc 49066249, Int.negSucc 33901963, Int.ofNat 10755471, Int.ofNat 3761036, Int.ofNat 4830332, Int.negSucc 10932942, Int.ofNat 9240394,
    Int.negSucc 1617927, Int.negSucc 1043989, Int.ofNat 585407, Int.negSucc 1295819, Int.ofNat 1940835, Int.negSucc 4343599, Int.ofNat 2152305, Int.ofNat 344784,
    Int.negSucc 1869223, Int.ofNat 2564480, Int.ofNat 760933, Int.negSucc 2456438, Int.ofNat 4797338, Int.negSucc 6539609, Int.ofNat 3910201, Int.negSucc 483003,
    Int.negSucc 5926623, Int.ofNat 11209630, Int.negSucc 9502756, Int.ofNat 4145933, Int.ofNat 3691993, Int.negSucc 10171900, Int.ofNat 8921150, Int.negSucc 3404329,
    Int.negSucc 1617721, Int.ofNat 4862511, Int.negSucc 3741024, Int.negSucc 768385, Int.ofNat 2496142, Int.ofNat 1833375, Int.negSucc 5338593, Int.ofNat 1677371,
    Int.ofNat 4637886, Int.negSucc 5706764, Int.ofNat 1323287, Int.ofNat 2732264, Int.negSucc 3023229, Int.ofNat 989749, Int.ofNat 642304, Int.negSucc 914148,
    Int.ofNat 448157, Int.negSucc 17858, Int.negSucc 128060, Int.ofNat 98062, Int.negSucc 36870, Int.ofNat 2969, Int.ofNat 5617, Int.negSucc 4214,
    Int.ofNat 1723, Int.negSucc 418, Int.ofNat 12, Int.ofNat 45, Int.negSucc 27, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 255855486, Int.ofNat 623294108, Int.negSucc 951205741, Int.ofNat 1464923953, Int.negSucc 2135830457, Int.ofNat 2912621999, Int.negSucc 3711989944, Int.ofNat 4384379500,
    Int.negSucc 4753553250, Int.ofNat 4670673129, Int.negSucc 4109241823, Int.ofNat 3186919213, Int.negSucc 2136314286, Int.ofNat 1197891970, Int.negSucc 528860760, Int.ofNat 158200928,
    Int.negSucc 12167080, Int.negSucc 14036711, Int.ofNat 7112506, Int.negSucc 829127, Int.ofNat 2901915, Int.negSucc 3042072, Int.ofNat 1216632, Int.ofNat 1248743,
    Int.negSucc 2584279, Int.ofNat 484447, Int.negSucc 550246, Int.negSucc 1383872, Int.ofNat 1261736, Int.negSucc 2330522, Int.ofNat 3079166, Int.negSucc 570988,
    Int.negSucc 1008109, Int.ofNat 5666075, Int.negSucc 7489210, Int.ofNat 7376397, Int.negSucc 6041290, Int.negSucc 120222, Int.ofNat 5054018, Int.negSucc 9952709,
    Int.ofNat 11638620, Int.negSucc 6648658, Int.ofNat 52873, Int.ofNat 6394022, Int.negSucc 10060650, Int.ofNat 6318687, Int.negSucc 1317983, Int.negSucc 2302574,
    Int.ofNat 3718323, Int.negSucc 630014, Int.negSucc 1160099, Int.negSucc 14915, Int.ofNat 4069800, Int.negSucc 5285239, Int.ofNat 169616, Int.ofNat 5966734,
    Int.negSucc 6128378, Int.ofNat 976219, Int.ofNat 3371442, Int.negSucc 3492371, Int.ofNat 1085401, Int.ofNat 811717, Int.negSucc 1118143, Int.ofNat 549178,
    Int.negSucc 18522, Int.negSucc 165541, Int.ofNat 128398, Int.negSucc 49156, Int.ofNat 3949, Int.ofNat 8012, Int.negSucc 6250, Int.ofNat 2741,
    Int.negSucc 785, Int.ofNat 110, Int.ofNat 28, Int.negSucc 26, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1416476812, Int.negSucc 2832707486, Int.ofNat 2828400849, Int.negSucc 2809862510, Int.ofNat 2761768131, Int.negSucc 2664369345, Int.ofNat 2497427087, Int.negSucc 2244276233,
    Int.ofNat 1904349763, Int.negSucc 1497490124, Int.ofNat 1069724707, Int.negSucc 675068984, Int.ofNat 363861637, Int.negSucc 156324362, Int.ofNat 47311975, Int.negSucc 5024471,
    Int.negSucc 1807245, Int.negSucc 243665, Int.ofNat 1998890, Int.negSucc 1518899, Int.ofNat 617610, Int.negSucc 833907, Int.negSucc 90021, Int.ofNat 541361,
    Int.negSucc 2436890, Int.ofNat 3069219, Int.negSucc 3352871, Int.ofNat 3093105, Int.negSucc 1511468, Int.ofNat 317830, Int.ofNat 2535394, Int.negSucc 4611148,
    Int.ofNat 5916804, Int.negSucc 6158072, Int.ofNat 3493707, Int.negSucc 685629, Int.negSucc 3229906, Int.ofNat 6399235, Int.negSucc 6649614, Int.ofNat 5582561,
    Int.negSucc 1554710, Int.negSucc 2717065, Int.ofNat 4496846, Int.negSucc 4691387, Int.ofNat 2418346, Int.ofNat 239055, Int.negSucc 399534, Int.negSucc 294795,
    Int.ofNat 544961, Int.ofNat 323940, Int.negSucc 3154035, Int.ofNat 5621367, Int.negSucc 4088879, Int.negSucc 1998436, Int.ofNat 7145202, Int.negSucc 6003285,
    Int.ofNat 261789, Int.ofNat 4025057, Int.negSucc 3813499, Int.ofNat 1073054, Int.ofNat 1004940, Int.negSucc 1308287, Int.ofNat 637246, Int.negSucc 14438,
    Int.negSucc 204451, Int.ofNat 159823, Int.negSucc 62265, Int.ofNat 5180, Int.ofNat 10555, Int.negSucc 8521, Int.ofNat 3921, Int.negSucc 1231,
    Int.ofNat 237, Int.ofNat 2, Int.negSucc 23, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 595234736, Int.ofNat 1178072909, Int.negSucc 1138677653, Int.ofNat 1074385425, Int.negSucc 983518945, Int.ofNat 870038566, Int.negSucc 735683830, Int.ofNat 589686780,
    Int.negSucc 440104422, Int.ofNat 301573005, Int.negSucc 184022459, Int.ofNat 97417636, Int.negSucc 41731024, Int.ofNat 13280629, Int.negSucc 2276244, Int.negSucc 77990,
    Int.negSucc 195086, Int.negSucc 465356, Int.ofNat 882207, Int.negSucc 2371323, Int.ofNat 2591196, Int.negSucc 3580301, Int.ofNat 3653212, Int.negSucc 3540663,
    Int.ofNat 2960695, Int.negSucc 868497, Int.negSucc 561028, Int.ofNat 3575957, Int.negSucc 5101725, Int.ofNat 6779742, Int.negSucc 7151993, Int.ofNat 5277526,
    Int.negSucc 3234106, Int.negSucc 1338145, Int.ofNat 4547793, Int.negSucc 7110994, Int.ofNat 8145309, Int.negSucc 5558458, Int.ofNat 2779494, Int.ofNat 1564736,
    Int.negSucc 4709094, Int.ofNat 4835212, Int.negSucc 4110161, Int.ofNat 1979861, Int.negSucc 59389, Int.ofNat 792350, Int.negSucc 526062, Int.negSucc 526804,
    Int.ofNat 2400530, Int.negSucc 5891448, Int.ofNat 5779211, Int.negSucc 1740010, Int.negSucc 4452276, Int.ofNat 7862979, Int.negSucc 5232284, Int.negSucc 786655,
    Int.ofNat 4621457, Int.negSucc 3925470, Int.ofNat 923413, Int.ofNat 1219856, Int.negSucc 1468421, Int.ofNat 699405, Int.negSucc 1367, Int.negSucc 243642,
    Int.ofNat 190235, Int.negSucc 75029, Int.ofNat 6369, Int.ofNat 13191, Int.negSucc 10937, Int.ofNat 5219, Int.negSucc 1741, Int.ofNat 390,
    Int.negSucc 32, Int.negSucc 18, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 152465251, Int.negSucc 299477021, Int.ofNat 283667502, Int.negSucc 258331710, Int.ofNat 225309950, Int.negSucc 186929438, Int.ofNat 146081890, Int.negSucc 106242642,
    Int.ofNat 70263113, Int.negSucc 41220139, Int.ofNat 19742489, Int.negSucc 6573220, Int.negSucc 867257, Int.ofNat 3531693, Int.negSucc 4847810, Int.ofNat 4804890,
    Int.negSucc 5294878, Int.ofNat 5107129, Int.negSucc 5019913, Int.ofNat 4316995, Int.negSucc 3188006, Int.ofNat 1894009, Int.ofNat 169612, Int.negSucc 1969737,
    Int.ofNat 4342139, Int.negSucc 6030505, Int.ofNat 7321423, Int.negSucc 7801163, Int.ofNat 6835971, Int.negSucc 5273490, Int.ofNat 2178378, Int.ofNat 1057763,
    Int.negSucc 4212618, Int.ofNat 6868664, Int.negSucc 7447134, Int.ofNat 7070274, Int.negSucc 4764323, Int.ofNat 1539589, Int.ofNat 1172784, Int.negSucc 3969780,
    Int.ofNat 4913345, Int.negSucc 4897128, Int.ofNat 4545865, Int.negSucc 3043033, Int.ofNat 1435849, Int.ofNat 670835, Int.negSucc 4052607, Int.ofNat 6383771,
    Int.negSucc 6586416, Int.ofNat 4195466, Int.ofNat 1406746, Int.negSucc 6644915, Int.ofNat 7824263, Int.negSucc 3822215, Int.negSucc 2044204, Int.ofNat 5061059,
    Int.negSucc 3783724, Int.ofNat 629113, Int.ofNat 1444979, Int.negSucc 1582233, Int.ofNat 724453, Int.ofNat 24051, Int.negSucc 281714, Int.ofNat 217371,
    Int.negSucc 86132, Int.ofNat 7146, Int.ofNat 15876, Int.negSucc 13391, Int.ofNat 6570, Int.negSucc 2291, Int.ofNat 563, Int.negSucc 74,
    Int.negSucc 10, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc5_p8 : List (List Int) := [
  [
    Int.negSucc 25715104, Int.ofNat 49926063, Int.negSucc 46097952, Int.ofNat 39808607, Int.negSucc 32254657, Int.ofNat 23654695, Int.negSucc 15445674, Int.ofNat 7795647,
    Int.negSucc 1913663, Int.negSucc 2542494, Int.ofNat 4962703, Int.negSucc 6262024, Int.ofNat 6264587, Int.negSucc 5902217, Int.ofNat 4966959, Int.negSucc 3914777,
    Int.ofNat 2531909, Int.negSucc 883907, Int.negSucc 879281, Int.ofNat 2933762, Int.negSucc 4707277, Int.ofNat 6587261, Int.negSucc 7753189, Int.ofNat 8635736,
    Int.negSucc 8486328, Int.ofNat 7633655, Int.negSucc 5826306, Int.ofNat 3252051, Int.negSucc 325879, Int.negSucc 2846852, Int.ofNat 5438576, Int.negSucc 7365106,
    Int.ofNat 7996859, Int.negSucc 7405818, Int.ofNat 5634632, Int.negSucc 2985044, Int.ofNat 35353, Int.ofNat 2903144, Int.negSucc 5174640, Int.ofNat 6665981,
    Int.negSucc 6955766, Int.ofNat 5912418, Int.negSucc 3487672, Int.negSucc 184124, Int.ofNat 4438860, Int.negSucc 7580357, Int.ofNat 8599097, Int.negSucc 6132904,
    Int.ofNat 710458, Int.ofNat 4668126, Int.negSucc 8002761, Int.ofNat 6858248, Int.negSucc 1914744, Int.negSucc 3311147, Int.ofNat 5237288, Int.negSucc 3372269,
    Int.ofNat 209672, Int.ofNat 1658789, Int.negSucc 1634932, Int.ofNat 704936, Int.ofNat 63252, Int.negSucc 316868, Int.ofNat 239016, Int.negSucc 94290,
    Int.ofNat 7134, Int.ofNat 18563, Int.negSucc 15762, Int.ofNat 7897, Int.negSucc 2849, Int.ofNat 747, Int.negSucc 122, Int.negSucc 0,
    Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 38922, Int.negSucc 5038, Int.negSucc 923658, Int.ofNat 1544588, Int.negSucc 2915216, Int.ofNat 3647732, Int.negSucc 4760143, Int.ofNat 4950444,
    Int.negSucc 5247941, Int.ofNat 4604933, Int.negSucc 3972637, Int.ofNat 2672574, Int.negSucc 1330097, Int.negSucc 267599, Int.ofNat 2060116, Int.negSucc 3648256,
    Int.ofNat 5591453, Int.negSucc 6836207, Int.ofNat 8402199, Int.negSucc 8905734, Int.ofNat 9396828, Int.negSucc 8879731, Int.ofNat 7750116, Int.negSucc 6254970,
    Int.ofNat 3565836, Int.negSucc 1557268, Int.negSucc 1697390, Int.ofNat 3508463, Int.negSucc 5709696, Int.ofNat 6767276, Int.negSucc 6716695, Int.ofNat 6824757,
    Int.negSucc 4805589, Int.ofNat 3849703, Int.negSucc 1376732, Int.negSucc 922426, Int.ofNat 2718059, Int.negSucc 5772442, Int.ofNat 6666930, Int.negSucc 7606742,
    Int.ofNat 6546554, Int.negSucc 2662401, Int.negSucc 1645771, Int.ofNat 6721608, Int.negSucc 10269064, Int.ofNat 8543767, Int.negSucc 4486285, Int.negSucc 2026835,
    Int.ofNat 8178504, Int.negSucc 8109025, Int.ofNat 5006253, Int.ofNat 219792, Int.negSucc 4354369, Int.ofNat 5066581, Int.negSucc 2713303, Int.negSucc 289122,
    Int.ofNat 1832389, Int.negSucc 1615553, Int.ofNat 638724, Int.ofNat 115018, Int.negSucc 346868, Int.ofNat 253222, Int.negSucc 98434, Int.ofNat 6027,
    Int.ofNat 21194, Int.negSucc 17924, Int.ofNat 9119, Int.negSucc 3378, Int.ofNat 930, Int.negSucc 173, Int.ofNat 10, Int.ofNat 6,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 271671, Int.ofNat 766103, Int.negSucc 572702, Int.ofNat 871911, Int.negSucc 754304, Int.ofNat 1243510, Int.negSucc 1283648, Int.ofNat 2048313,
    Int.negSucc 2274556, Int.ofNat 3285366, Int.negSucc 3632859, Int.ofNat 4731166, Int.negSucc 5073132, Int.ofNat 6008661, Int.negSucc 6191257, Int.ofNat 6654291,
    Int.negSucc 6496769, Int.ofNat 6180433, Int.negSucc 5507690, Int.ofNat 4271076, Int.negSucc 3016630, Int.ofNat 1089636, Int.ofNat 578560, Int.negSucc 2511704,
    Int.ofNat 4118334, Int.negSucc 5146686, Int.ofNat 6009489, Int.negSucc 5576559, Int.ofNat 5143286, Int.negSucc 3595803, Int.ofNat 1886123, Int.negSucc 314634,
    Int.negSucc 1875410, Int.ofNat 2679558, Int.negSucc 4133777, Int.ofNat 4415504, Int.negSucc 4225905, Int.ofNat 4218559, Int.negSucc 2292756, Int.ofNat 876278,
    Int.ofNat 1884073, Int.negSucc 4919571, Int.ofNat 6340769, Int.negSucc 6835983, Int.ofNat 4492021, Int.ofNat 444545, Int.negSucc 4764714, Int.ofNat 7741044,
    Int.negSucc 7322299, Int.ofNat 2545373, Int.ofNat 2231626, Int.negSucc 4964422, Int.ofNat 4517877, Int.negSucc 1870267, Int.negSucc 802057, Int.ofNat 1935185,
    Int.negSucc 1519490, Int.ofNat 529836, Int.ofNat 175321, Int.negSucc 369175, Int.ofNat 258540, Int.negSucc 97882, Int.ofNat 3661, Int.ofNat 23690,
    Int.negSucc 19757, Int.ofNat 10153, Int.negSucc 3843, Int.ofNat 1099, Int.negSucc 223, Int.ofNat 23, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4738285, Int.negSucc 9173048, Int.ofNat 9459448, Int.negSucc 9138369, Int.ofNat 9382151, Int.negSucc 9020268, Int.ofNat 9155668, Int.negSucc 8703247,
    Int.ofNat 8613524, Int.negSucc 8001184, Int.ofNat 7532569, Int.negSucc 6698284, Int.ofNat 5707171, Int.negSucc 4633257, Int.ofNat 3061147, Int.negSucc 1804216,
    Int.negSucc 230054, Int.ofNat 1527682, Int.negSucc 3652047, Int.ofNat 4785097, Int.negSucc 6393622, Int.ofNat 7156133, Int.negSucc 7604516, Int.ofNat 7850925,
    Int.negSucc 6815653, Int.ofNat 6451754, Int.negSucc 4253974, Int.ofNat 3153994, Int.negSucc 707688, Int.negSucc 1253105, Int.ofNat 3001670, Int.negSucc 5509803,
    Int.ofNat 6164498, Int.negSucc 7819362, Int.ofNat 7324594, Int.negSucc 5995173, Int.ofNat 3929585, Int.ofNat 744985, Int.negSucc 4360009, Int.ofNat 8465857,
    Int.negSucc 10696054, Int.ofNat 9023793, Int.negSucc 5549229, Int.negSucc 391189, Int.ofNat 7001981, Int.negSucc 8976432, Int.ofNat 8967646, Int.negSucc 5071225,
    Int.negSucc 1349265, Int.ofNat 3774739, Int.negSucc 5012073, Int.ofNat 3630771, Int.negSucc 941242, Int.negSucc 1256634, Int.ofNat 1942188, Int.negSucc 1350544,
    Int.ofNat 388246, Int.ofNat 237812, Int.negSucc 381273, Int.ofNat 254219, Int.negSucc 92455, Int.ofNat 62, Int.ofNat 25944, Int.negSucc 21154,
    Int.ofNat 10931, Int.negSucc 4208, Int.ofNat 1241, Int.negSucc 270, Int.ofNat 36, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4876793, Int.ofNat 9281575, Int.negSucc 9608260, Int.ofNat 8952929, Int.negSucc 9134599, Int.ofNat 8232200, Int.negSucc 8227002, Int.ofNat 7010370,
    Int.negSucc 6740282, Int.ofNat 5176771, Int.negSucc 4550623, Int.ofNat 2694152, Int.negSucc 1652664, Int.negSucc 306895, Int.ofNat 1725561, Int.negSucc 3451159,
    Int.ofNat 5041433, Int.negSucc 6123063, Int.ofNat 7479469, Int.negSucc 7620161, Int.ofNat 8205975, Int.negSucc 7458850, Int.ofNat 6822416, Int.negSucc 5683851,
    Int.ofNat 3778944, Int.negSucc 2897420, Int.ofNat 311099, Int.ofNat 160810, Int.negSucc 2357183, Int.ofNat 3128946, Int.negSucc 3988777, Int.ofNat 5773847,
    Int.negSucc 5098290, Int.ofNat 6776397, Int.negSucc 5022919, Int.ofNat 3549180, Int.negSucc 1179466, Int.negSucc 4198425, Int.ofNat 6415461, Int.negSucc 9986069,
    Int.ofNat 9700406, Int.negSucc 5278119, Int.ofNat 626562, Int.ofNat 6070709, Int.negSucc 10498449, Int.ofNat 8082301, Int.negSucc 4916280, Int.negSucc 1117936,
    Int.ofNat 6648635, Int.negSucc 4485879, Int.ofNat 2514480, Int.negSucc 42509, Int.negSucc 1587871, Int.ofNat 1840889, Int.negSucc 1121699, Int.ofNat 228589,
    Int.ofNat 294896, Int.negSucc 381134, Int.ofNat 240351, Int.negSucc 82527, Int.negSucc 4537, Int.ofNat 27824, Int.negSucc 22029, Int.ofNat 11400,
    Int.negSucc 4448, Int.ofNat 1345, Int.negSucc 308, Int.ofNat 48, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 885884, Int.negSucc 1671379, Int.ofNat 1668589, Int.negSucc 1432701, Int.ofNat 1353516, Int.negSucc 948468, Int.ofNat 815225, Int.negSucc 217424,
    Int.ofNat 52744, Int.ofNat 731580, Int.negSucc 898259, Int.ofNat 1807775, Int.negSucc 1934874, Int.ofNat 2832693, Int.negSucc 2866396, Int.ofNat 3544258,
    Int.negSucc 3427216, Int.ofNat 3658474, Int.negSucc 3347437, Int.ofNat 2998316, Int.negSucc 2484494, Int.ofNat 1646279, Int.negSucc 968616, Int.ofNat 7187,
    Int.ofNat 743479, Int.negSucc 1344669, Int.ofNat 2017185, Int.negSucc 2016390, Int.ofNat 2380224, Int.negSucc 2047796, Int.ofNat 1818597, Int.negSucc 1667349,
    Int.ofNat 693480, Int.negSucc 700038, Int.negSucc 689288, Int.ofNat 1286088, Int.negSucc 2129247, Int.ofNat 3399062, Int.negSucc 2691928, Int.ofNat 2707369,
    Int.negSucc 638617, Int.negSucc 1866463, Int.ofNat 3365061, Int.negSucc 4860586, Int.ofNat 3817014, Int.negSucc 735255, Int.negSucc 1754151, Int.ofNat 4078119,
    Int.negSucc 4275193, Int.ofNat 1326148, Int.ofNat 714332, Int.negSucc 1752071, Int.ofNat 1635542, Int.negSucc 854066, Int.ofNat 67921, Int.ofNat 339148,
    Int.negSucc 367700, Int.ofNat 217918, Int.negSucc 68974, Int.negSucc 9732, Int.ofNat 29188, Int.negSucc 22329, Int.ofNat 11533, Int.negSucc 4547,
    Int.ofNat 1405, Int.negSucc 335, Int.ofNat 58, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2667882, Int.negSucc 5070052, Int.ofNat 5312030, Int.negSucc 5019085, Int.ofNat 5218906, Int.negSucc 4879324, Int.ofNat 4993248, Int.negSucc 4580607,
    Int.ofNat 4540777, Int.negSucc 4034684, Int.ofNat 3759496, Int.negSucc 3162755, Int.ofNat 2582094, Int.negSucc 1937398, Int.ofNat 1035117, Int.negSucc 429494,
    Int.negSucc 705495, Int.ofNat 1164893, Int.negSucc 2306222, Int.ofNat 2552113, Int.negSucc 3365802, Int.ofNat 3438899, Int.negSucc 3608673, Int.ofNat 3656269,
    Int.negSucc 3074609, Int.ofNat 3197073, Int.negSucc 2090934, Int.ofNat 2088446, Int.negSucc 911239, Int.ofNat 249107, Int.ofNat 651223, Int.negSucc 2264499,
    Int.ofNat 2833993, Int.negSucc 4499622, Int.ofNat 4617958, Int.negSucc 4334848, Int.ofNat 3365044, Int.negSucc 346140, Int.negSucc 2002606, Int.ofNat 4951547,
    Int.negSucc 6696061, Int.ofNat 5690599, Int.negSucc 3725572, Int.ofNat 99384, Int.ofNat 4038763, Int.negSucc 4773742, Int.ofNat 4877497, Int.negSucc 2758657,
    Int.negSucc 795485, Int.ofNat 1245519, Int.negSucc 1735775, Int.ofNat 1347452, Int.negSucc 573946, Int.negSucc 77052, Int.ofNat 364754, Int.negSucc 341249,
    Int.ofNat 188716, Int.negSucc 53061, Int.negSucc 15002, Int.ofNat 29905, Int.negSucc 22039, Int.ofNat 11327, Int.negSucc 4501, Int.ofNat 1417,
    Int.negSucc 351, Int.ofNat 66, Int.negSucc 10, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3066143, Int.ofNat 5859239, Int.negSucc 6046530, Int.ofNat 5660529, Int.negSucc 5765977, Int.ofNat 5224533, Int.negSucc 5226619, Int.ofNat 4487427,
    Int.negSucc 4343200, Int.ofNat 3388883, Int.negSucc 3046551, Int.ofNat 1916745, Int.negSucc 1339736, Int.ofNat 159486, Int.ofNat 638282, Int.negSucc 1657585,
    Int.ofNat 2573961, Int.negSucc 3191567, Int.ofNat 4017291, Int.negSucc 4089443, Int.ofNat 4538991, Int.negSucc 4163196, Int.ofNat 3977747, Int.negSucc 3515513,
    Int.ofNat 2618966, Int.negSucc 2444100, Int.ofNat 1064604, Int.negSucc 1097920, Int.negSucc 272574, Int.ofNat 747311, Int.negSucc 1598001, Int.ofNat 3178904,
    Int.negSucc 3244029, Int.ofNat 4990640, Int.negSucc 4234902, Int.ofNat 3647070, Int.negSucc 2099810, Int.negSucc 1676568, Int.ofNat 3505174, Int.negSucc 6492182,
    Int.ofNat 6825127, Int.negSucc 4367402, Int.ofNat 1631334, Int.ofNat 2780463, Int.negSucc 5974215, Int.ofNat 4777669, Int.negSucc 3518526, Int.ofNat 213704,
    Int.ofNat 3087049, Int.negSucc 1557452, Int.ofNat 1011030, Int.negSucc 308551, Int.negSucc 192694, Int.ofNat 368608, Int.negSucc 303520, Int.ofNat 155156,
    Int.negSucc 36254, Int.negSucc 19802, Int.ofNat 29879, Int.negSucc 21181, Int.ofNat 10808, Int.negSucc 4320, Int.ofNat 1382, Int.negSucc 353,
    Int.ofNat 72, Int.negSucc 12, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc5_p9 : List (List Int) := [
  [
    Int.ofNat 1246480, Int.negSucc 2433181, Int.ofNat 2438132, Int.negSucc 2301592, Int.ofNat 2265328, Int.negSucc 2024883, Int.ofNat 1952850, Int.negSucc 1583798,
    Int.ofNat 1475862, Int.negSucc 969070, Int.ofNat 824127, Int.negSucc 203396, Int.ofNat 25519, Int.ofNat 636895, Int.negSucc 831911, Int.ofNat 1414244,
    Int.negSucc 1593882, Int.ofNat 1954256, Int.negSucc 2068207, Int.ofNat 2111099, Int.negSucc 2096496, Int.ofNat 1852124, Int.negSucc 1648198, Int.ofNat 1297242,
    Int.negSucc 874488, Int.ofNat 640336, Int.negSucc 46563, Int.negSucc 28278, Int.ofNat 623270, Int.negSucc 798200, Int.ofNat 1115860, Int.negSucc 1658823,
    Int.ofNat 1447175, Int.negSucc 2014140, Int.ofNat 1276115, Int.negSucc 873417, Int.ofNat 8579, Int.ofNat 1612948, Int.negSucc 1947051, Int.ofNat 2943572,
    Int.negSucc 2284431, Int.ofNat 797780, Int.ofNat 482396, Int.negSucc 2323613, Int.ofNat 2841399, Int.negSucc 1595529, Int.ofNat 542836, Int.ofNat 1104125,
    Int.negSucc 2023165, Int.ofNat 666694, Int.negSucc 81415, Int.negSucc 270510, Int.ofNat 350834, Int.negSucc 257547, Int.ofNat 119957, Int.negSucc 20016,
    Int.negSucc 23647, Int.ofNat 29068, Int.negSucc 19820, Int.ofNat 10022, Int.negSucc 4022, Int.ofNat 1306, Int.negSucc 343, Int.ofNat 74,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 567767, Int.negSucc 1031767, Int.ofNat 1131809, Int.negSucc 1027359, Int.ofNat 1115492, Int.negSucc 1010198, Int.ofNat 1071787, Int.negSucc 964721,
    Int.ofNat 978735, Int.negSucc 871240, Int.ofNat 813153, Int.negSucc 712146, Int.ofNat 561385, Int.negSucc 481374, Int.ofNat 233852, Int.negSucc 194390,
    Int.negSucc 122964, Int.ofNat 108184, Int.negSucc 429821, Int.ofNat 371939, Int.negSucc 606068, Int.ofNat 556298, Int.negSucc 624763, Int.ofNat 659809,
    Int.negSucc 550514, Int.ofNat 705595, Int.negSucc 492299, Int.ofNat 668929, Int.negSucc 453119, Int.ofNat 414658, Int.negSucc 218832, Int.negSucc 201150,
    Int.ofNat 443978, Int.negSucc 1013672, Int.ofNat 1258480, Int.negSucc 1349770, Int.ofNat 1252092, Int.negSucc 527879, Int.negSucc 194357, Int.ofNat 1051340,
    Int.negSucc 1814118, Int.ofNat 1721084, Int.negSucc 1340056, Int.ofNat 481974, Int.ofNat 818704, Int.negSucc 1130873, Int.ofNat 1382042, Int.negSucc 1009582,
    Int.ofNat 47103, Int.ofNat 91372, Int.negSucc 308115, Int.ofNat 314606, Int.negSucc 207224, Int.ofNat 85796, Int.negSucc 5605, Int.negSucc 26190,
    Int.ofNat 27501, Int.negSucc 18052, Int.ofNat 9033, Int.negSucc 3635, Int.ofNat 1195, Int.negSucc 322, Int.ofNat 73, Int.negSucc 16,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1220361, Int.ofNat 2318297, Int.negSucc 2406685, Int.ofNat 2240366, Int.negSucc 2295334, Int.ofNat 2069551, Int.negSucc 2081371, Int.ofNat 1781397,
    Int.negSucc 1731473, Int.ofNat 1353629, Int.negSucc 1219580, Int.ofNat 784007, Int.negSucc 549574, Int.ofNat 110594, Int.ofNat 219770, Int.negSucc 575957,
    Int.ofNat 961586, Int.negSucc 1144341, Int.ofNat 1500874, Int.negSucc 1470742, Int.ofNat 1683233, Int.negSucc 1510234, Int.ofNat 1474988, Int.negSucc 1336039,
    Int.ofNat 1021291, Int.negSucc 1071745, Int.ofNat 560166, Int.negSucc 716949, Int.ofNat 182084, Int.negSucc 53729, Int.negSucc 334197, Int.ofNat 1071312,
    Int.negSucc 1220761, Int.ofNat 2140962, Int.negSucc 1984565, Int.ofNat 1886982, Int.negSucc 1306915, Int.negSucc 312523, Int.ofNat 1209181, Int.negSucc 2649652,
    Int.ofNat 3038692, Int.negSucc 2159599, Int.ofNat 1111724, Int.ofNat 741042, Int.negSucc 2280742, Int.ofNat 1901653, Int.negSucc 1631387, Int.ofNat 410335,
    Int.ofNat 978086, Int.negSucc 308946, Int.ofNat 265363, Int.negSucc 156699, Int.ofNat 54965, Int.ofNat 6070, Int.negSucc 27264, Int.ofNat 25277,
    Int.negSucc 15998, Int.ofNat 7916, Int.negSucc 3190, Int.ofNat 1061, Int.negSucc 293, Int.ofNat 70, Int.negSucc 16, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 918401, Int.negSucc 1776278, Int.ofNat 1806752, Int.negSucc 1705091, Int.ofNat 1710124, Int.negSucc 1552140, Int.ofNat 1529458, Int.negSucc 1300894,
    Int.ofNat 1242707, Int.negSucc 938455, Int.ofNat 834883, Int.negSucc 469581, Int.ofNat 314491, Int.ofNat 68442, Int.negSucc 269531, Int.ofNat 598537,
    Int.negSucc 820459, Int.ofNat 1016185, Int.negSucc 1210244, Int.ofNat 1228727, Int.negSucc 1328633, Int.ofNat 1208987, Int.negSucc 1151091, Int.ofNat 1020156,
    Int.negSucc 776324, Int.ofNat 759432, Int.negSucc 369430, Int.ofNat 429714, Int.negSucc 8930, Int.negSucc 115238, Int.ofNat 412348, Int.negSucc 945989,
    Int.ofNat 992139, Int.negSucc 1627463, Int.ofNat 1368856, Int.negSucc 1239458, Int.ofNat 719762, Int.ofNat 509731, Int.negSucc 1050490, Int.ofNat 2066725,
    Int.negSucc 2100665, Int.ofNat 1328791, Int.negSucc 507861, Int.negSucc 880606, Int.ofNat 1767087, Int.negSucc 1297780, Int.ofNat 957673, Int.ofNat 19659,
    Int.negSucc 897479, Int.ofNat 209645, Int.negSucc 109743, Int.ofNat 29117, Int.ofNat 14535, Int.negSucc 26894, Int.ofNat 22550, Int.negSucc 13790,
    Int.ofNat 6745, Int.negSucc 2720, Int.ofNat 915, Int.negSucc 259, Int.ofNat 64, Int.negSucc 16, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 344714, Int.ofNat 687977, Int.negSucc 676941, Int.ofNat 657069, Int.negSucc 637300, Int.ofNat 591553, Int.negSucc 564726, Int.ofNat 485900,
    Int.negSucc 452228, Int.ofNat 336497, Int.negSucc 295750, Int.ofNat 146931, Int.negSucc 99706, Int.negSucc 66761, Int.ofNat 117698, Int.negSucc 274003,
    Int.ofNat 322573, Int.negSucc 434860, Int.ofNat 470907, Int.negSucc 514388, Int.ofNat 523570, Int.negSucc 500966, Int.ofNat 466325, Int.negSucc 413813,
    Int.ofNat 321636, Int.negSucc 283833, Int.ofNat 136530, Int.negSucc 114389, Int.negSucc 52944, Int.ofNat 128229, Int.negSucc 243757, Int.ofNat 433314,
    Int.negSucc 418600, Int.ofNat 615501, Int.negSucc 448305, Int.ofNat 367287, Int.negSucc 131932, Int.negSucc 319644, Int.ofNat 451912, Int.negSucc 789840,
    Int.ofNat 672185, Int.negSucc 348689, Int.ofNat 34238, Int.ofNat 467622, Int.negSucc 652987, Int.ofNat 414372, Int.negSucc 227172, Int.negSucc 151949,
    Int.ofNat 386294, Int.negSucc 69243, Int.ofNat 9131, Int.ofNat 19741, Int.negSucc 25272, Int.ofNat 19514, Int.negSucc 11558, Int.ofNat 5588,
    Int.negSucc 2254, Int.ofNat 766, Int.negSucc 222, Int.ofNat 57, Int.negSucc 15, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 54911, Int.ofNat 86439, Int.negSucc 108546, Int.ofNat 84656, Int.negSucc 104121, Int.ofNat 80286, Int.negSucc 94897, Int.ofNat 71952,
    Int.negSucc 78649, Int.ofNat 58268, Int.negSucc 53596, Int.ofNat 38789, Int.negSucc 20042, Int.ofNat 15195, Int.ofNat 17728, Int.negSucc 7979,
    Int.ofNat 50572, Int.negSucc 24299, Int.ofNat 66696, Int.negSucc 29121, Int.ofNat 58521, Int.negSucc 25089, Int.ofNat 32051, Int.negSucc 24512,
    Int.ofNat 10226, Int.negSucc 41285, Int.ofNat 18614, Int.negSucc 71288, Int.ofNat 53516, Int.negSucc 78361, Int.ofNat 62287, Int.negSucc 16949,
    Int.negSucc 15748, Int.ofNat 103003, Int.negSucc 149202, Int.ofNat 175703, Int.negSucc 177493, Int.ofNat 83340, Int.ofNat 14948, Int.negSucc 127428,
    Int.ofNat 245753, Int.negSucc 221547, Int.ofNat 174369, Int.negSucc 62663, Int.negSucc 126784, Int.ofNat 140093, Int.negSucc 174887, Int.ofNat 121753,
    Int.ofNat 16879, Int.negSucc 4877, Int.ofNat 22008, Int.negSucc 22703, Int.ofNat 16371, Int.negSucc 9416, Int.ofNat 4500, Int.negSucc 1815,
    Int.ofNat 623, Int.negSucc 185, Int.ofNat 49, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 197564, Int.negSucc 372358, Int.ofNat 388573, Int.negSucc 357472, Int.ofNat 367423, Int.negSucc 325392, Int.ofNat 327692, Int.negSucc 272525,
    Int.ofNat 264360, Int.negSucc 196122, Int.ofNat 174117, Int.negSucc 97423, Int.ofNat 59267, Int.ofNat 15008, Int.negSucc 68231, Int.ofNat 123785,
    Int.negSucc 185194, Int.ofNat 205932, Int.negSucc 261825, Int.ofNat 242669, Int.negSucc 274788, Int.ofNat 232497, Int.negSucc 224714, Int.ofNat 196409,
    Int.negSucc 144116, Int.ofNat 161245, Int.negSucc 77677, Int.ofNat 123163, Int.negSucc 35471, Int.ofNat 29729, Int.ofNat 35484, Int.negSucc 161954,
    Int.ofNat 189511, Int.negSucc 363477, Int.ofNat 340001, Int.negSucc 335866, Int.ofNat 238741, Int.ofNat 46265, Int.negSucc 200231, Int.ofNat 459555,
    Int.negSucc 529150, Int.ofNat 371957, Int.negSucc 194931, Int.negSucc 128007, Int.ofNat 394704, Int.negSucc 307934, Int.ofNat 269517, Int.negSucc 60570,
    Int.negSucc 172499, Int.ofNat 21900, Int.negSucc 19549, Int.ofNat 13311, Int.negSucc 7453, Int.ofNat 3523, Int.negSucc 1421, Int.ofNat 493,
    Int.negSucc 149, Int.ofNat 42, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 182067, Int.ofNat 350320, Int.negSucc 357942, Int.ofNat 335819, Int.negSucc 338071, Int.ofNat 304753, Int.negSucc 301059, Int.ofNat 253942,
    Int.negSucc 242589, Int.ofNat 181056, Int.negSucc 159903, Int.ofNat 87463, Int.negSucc 55168, Int.negSucc 18811, Int.ofNat 61104, Int.negSucc 121800,
    Int.ofNat 168759, Int.negSucc 200496, Int.ofNat 241822, Int.negSucc 237400, Int.ofNat 259221, Int.negSucc 229790, Int.ofNat 219134, Int.negSucc 194189,
    Int.ofNat 145885, Int.negSucc 152517, Int.ofNat 75299, Int.negSucc 102201, Int.ofNat 18871, Int.negSucc 3051, Int.negSucc 58058, Int.ofNat 171896,
    Int.negSucc 188496, Int.ofNat 335762, Int.negSucc 295132, Int.ofNat 282318, Int.negSucc 182303, Int.negSucc 75003, Int.ofNat 196927, Int.negSucc 423402,
    Int.ofNat 452102, Int.negSucc 302849, Int.ofNat 140047, Int.ofNat 149494, Int.negSucc 353206, Int.ofNat 262213, Int.negSucc 212920, Int.ofNat 20691,
    Int.ofNat 165549, Int.negSucc 16165, Int.ofNat 10487, Int.negSucc 5731, Int.ofNat 2682, Int.negSucc 1082, Int.ofNat 379, Int.negSucc 117,
    Int.ofNat 34, Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_HH_ccc5_M : List (List Int) := st_HH_ccc5_p0 ++ st_HH_ccc5_p1 ++ st_HH_ccc5_p2 ++ st_HH_ccc5_p3 ++ st_HH_ccc5_p4 ++ st_HH_ccc5_p5 ++ st_HH_ccc5_p6 ++ st_HH_ccc5_p7 ++ st_HH_ccc5_p8 ++ st_HH_ccc5_p9
def st_HH_ccc5 : List (List Int) × Nat := (st_HH_ccc5_M, 201146515684805550)
private def c2_HH_5_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 1516714150635225458, Int.ofNat 2872614405112842171, Int.negSucc 2429630931742577413, Int.ofNat 1809440114127637795, Int.negSucc 1147793383470273366, Int.ofNat 569198146216139023, Int.negSucc 153556641013276445, Int.negSucc 77529373725437937,
    Int.ofNat 152966496627201174, Int.negSucc 129800123358170164, Int.ofNat 67599677290166836, Int.negSucc 9728946514960951, Int.negSucc 23609432970918032, Int.ofNat 31725826871519171, Int.negSucc 24296601988932143, Int.ofNat 12370500268982538,
    Int.negSucc 3071648394828103, Int.negSucc 1433750293948524, Int.ofNat 2248070956850247, Int.negSucc 1437303572950260, Int.ofNat 512036653239033, Int.negSucc 35471141628660, Int.negSucc 61245662545458, Int.ofNat 18075677840877,
    Int.ofNat 14611884627878, Int.negSucc 11293549329893, Int.negSucc 1502735635123, Int.ofNat 5072092196328, Int.negSucc 1030331789989, Int.negSucc 1934516009413, Int.ofNat 1481650758697, Int.ofNat 642199412808,
    Int.negSucc 1129899469104, Int.ofNat 577153606572, Int.ofNat 276455453776, Int.negSucc 472191446579, Int.ofNat 195317039043, Int.negSucc 238245981818, Int.negSucc 46818962696, Int.negSucc 44873596530,
    Int.negSucc 357932072500, Int.ofNat 281272197210, Int.negSucc 48037804568, Int.negSucc 176799971812, Int.ofNat 498455155213, Int.ofNat 6569920418, Int.negSucc 149460836990, Int.ofNat 398810097188,
    Int.negSucc 150746463875, Int.negSucc 432997813590, Int.ofNat 176638872448, Int.negSucc 103619334877, Int.negSucc 421972796022, Int.ofNat 278304666700, Int.ofNat 381354488004, Int.negSucc 178797363523,
    Int.ofNat 1182107949, Int.ofNat 342591562428, Int.negSucc 121712922986, Int.negSucc 565318155663, Int.negSucc 119430503782, Int.ofNat 399228361227, Int.ofNat 152462602565, Int.negSucc 237247094284,
    Int.negSucc 122199771286, Int.ofNat 193727576262, Int.ofNat 214236051150, Int.negSucc 120520234323, Int.negSucc 412506956472, Int.negSucc 361896913253, Int.negSucc 97932478948, Int.ofNat 153783585741,
    Int.ofNat 268210030573, Int.ofNat 247532987883, Int.ofNat 172073937450, Int.ofNat 97132747131, Int.ofNat 46409496322, Int.ofNat 19349383610, Int.ofNat 7027758862, Int.ofNat 2297177462
],
  [
    Int.ofNat 2550594162613070666, Int.negSucc 4819018748013485321, Int.ofNat 4043383020193686542, Int.negSucc 2962438481193496499, Int.ofNat 1818434818918950496, Int.negSucc 831520511713921896, Int.ofNat 139874313709499097, Int.ofNat 223909529004545208,
    Int.negSucc 317243975034176175, Int.ofNat 245889126410321673, Int.negSucc 117218140732154104, Int.ofNat 6886102689112105, Int.ofNat 52533447620037059, Int.negSucc 63607985922623971, Int.ofNat 46544008693731758, Int.negSucc 22614521005417821,
    Int.ofNat 4836214369273425, Int.ofNat 3346949318804369, Int.negSucc 4502246575213873, Int.ofNat 2739364448775962, Int.negSucc 920107451292854, Int.ofNat 30424244306240, Int.ofNat 125113671166719, Int.negSucc 30908432700725,
    Int.negSucc 31106012807404, Int.ofNat 20838634451950, Int.ofNat 5263706453274, Int.negSucc 11363927060161, Int.ofNat 3100951626598, Int.ofNat 3815239243575, Int.negSucc 2780727298315, Int.ofNat 26780368469,
    Int.ofNat 1161977760166, Int.ofNat 281643969229, Int.negSucc 896530171899, Int.ofNat 199441644362, Int.ofNat 676434394103, Int.negSucc 1246503999879, Int.ofNat 111201418349, Int.ofNat 263194960921,
    Int.negSucc 1006724665627, Int.ofNat 457901829395, Int.ofNat 148186280190, Int.negSucc 412170819530, Int.ofNat 893964533564, Int.ofNat 109920020366, Int.negSucc 283796677970, Int.ofNat 720888147452,
    Int.negSucc 313648343365, Int.negSucc 775031500922, Int.ofNat 306122229096, Int.negSucc 240763011753, Int.negSucc 770360772179, Int.ofNat 493821596297, Int.ofNat 773364611964, Int.negSucc 309975809437,
    Int.negSucc 41022995866, Int.ofNat 691428890638, Int.negSucc 258897986814, Int.negSucc 1107697234297, Int.negSucc 220402099898, Int.ofNat 741360348016, Int.ofNat 348959554462, Int.negSucc 463541361309,
    Int.negSucc 296456056177, Int.ofNat 431264399575, Int.ofNat 426351639347, Int.negSucc 271787131222, Int.negSucc 802703184887, Int.negSucc 730428937272, Int.negSucc 195231029518, Int.ofNat 316837722800,
    Int.ofNat 532023213254, Int.ofNat 496693871785, Int.ofNat 342642381287, Int.ofNat 193225811277, Int.ofNat 92596959561, Int.ofNat 38253809420, Int.ofNat 14039252639, Int.ofNat 4517018363
],
  [
    Int.negSucc 1299615402674851308, Int.ofNat 2422023461105027755, Int.negSucc 1939507305679961630, Int.ofNat 1281023061890582195, Int.negSucc 610006798245010045, Int.ofNat 69277393365698719, Int.ofNat 260272571526795131, Int.negSucc 373242012132062415,
    Int.ofNat 324495580014029522, Int.negSucc 196179657018772236, Int.ofNat 63384514467449917, Int.ofNat 27989506717946468, Int.negSucc 65877009608205431, Int.ofNat 62635919910993543, Int.negSucc 39971948046472460, Int.ofNat 16349967482156761,
    Int.negSucc 1172581678762049, Int.negSucc 4591992387445949, Int.ofNat 4429027292475309, Int.negSucc 2314799416686601, Int.ofNat 612996042898935, Int.ofNat 83200901337351, Int.negSucc 132934915679689, Int.ofNat 15970726886324,
    Int.ofNat 35983460449376, Int.negSucc 18388351497891, Int.negSucc 6741486888580, Int.ofNat 9948987454004, Int.negSucc 475965400729, Int.negSucc 4447905223902, Int.ofNat 2538956564239, Int.ofNat 1707254005377,
    Int.negSucc 2239804600271, Int.ofNat 944315524967, Int.ofNat 609801656276, Int.negSucc 849862722829, Int.ofNat 297306794252, Int.negSucc 493956664934, Int.negSucc 24357579313, Int.negSucc 131122217377,
    Int.negSucc 722436091264, Int.ofNat 603764720171, Int.negSucc 115694679608, Int.negSucc 344330860202, Int.ofNat 1012306717139, Int.negSucc 10408835576, Int.negSucc 289411763097, Int.ofNat 796404618269,
    Int.negSucc 329164250149, Int.negSucc 854061535909, Int.ofNat 361473345315, Int.negSucc 225978722021, Int.negSucc 830381722564, Int.ofNat 584548884350, Int.ofNat 749868406545, Int.negSucc 373384371692,
    Int.ofNat 19507636404, Int.ofNat 681850494682, Int.negSucc 274157446208, Int.negSucc 1129408736148, Int.negSucc 209377305383, Int.ofNat 808209789603, Int.ofNat 286588874363, Int.negSucc 486264132594,
    Int.negSucc 229904821000, Int.ofNat 399343517851, Int.ofNat 416690171385, Int.negSucc 259019925859, Int.negSucc 831404063742, Int.negSucc 715304038744, Int.negSucc 180676781865, Int.ofNat 317739332984,
    Int.ofNat 538811915227, Int.ofNat 492511325387, Int.ofNat 340010906798, Int.ofNat 190948668114, Int.ofNat 90787712688, Int.ofNat 37681209571, Int.ofNat 13627707856, Int.ofNat 4433560788
],
  [
    Int.negSucc 220950593536984706, Int.ofNat 483357100116394222, Int.negSucc 587872136433174993, Int.ofNat 704919192606148480, Int.negSucc 775954401170248797, Int.ofNat 759766009215740537, Int.negSucc 648771242592729492, Int.ofNat 469616940180260774,
    Int.negSucc 269408178626319531, Int.ofNat 95431514863893714, Int.ofNat 21847448501745263, Int.negSucc 75814439988480450, Int.ofNat 79853194584668194, Int.negSucc 56814160960948487, Int.ofNat 28004334384732050, Int.negSucc 6463614676067422,
    Int.negSucc 4061118217171239, Int.ofNat 6059960348571627, Int.negSucc 4055599792195463, Int.ofNat 1577025469628931, Int.negSucc 149330140010128, Int.negSucc 230280505799664, Int.ofNat 126389510693988, Int.ofNat 11305027763714,
    Int.negSucc 42160588799052, Int.ofNat 11512893609501, Int.ofNat 12269415027596, Int.negSucc 10472561067303, Int.negSucc 26270768140, Int.ofNat 4706000927786, Int.negSucc 1740866422231, Int.negSucc 858535569146,
    Int.ofNat 1070457939691, Int.ofNat 750690771639, Int.negSucc 1111730766015, Int.ofNat 78136200147, Int.ofNat 799420516095, Int.negSucc 1255120193734, Int.ofNat 70565897076, Int.ofNat 250871638165,
    Int.negSucc 945036199047, Int.ofNat 461077216693, Int.ofNat 100084237778, Int.negSucc 342742131087, Int.ofNat 901335537623, Int.ofNat 46687464766, Int.negSucc 240688320124, Int.ofNat 719566330768,
    Int.negSucc 389131155601, Int.negSucc 744681657777, Int.ofNat 335611597512, Int.negSucc 292132081126, Int.negSucc 737163433599, Int.ofNat 555330165865, Int.ofNat 732986667202, Int.negSucc 334024024980,
    Int.negSucc 1635977100, Int.ofNat 679305463834, Int.negSucc 321852208862, Int.negSucc 1105630904008, Int.negSucc 153004875791, Int.ofNat 755999060200, Int.ofNat 304660050285, Int.negSucc 476366355158,
    Int.negSucc 269437919135, Int.ofNat 449218880052, Int.ofNat 408207959185, Int.negSucc 309692490508, Int.negSucc 816443215540, Int.negSucc 710626234520, Int.negSucc 166145918189, Int.ofNat 337066492163,
    Int.ofNat 536913525525, Int.ofNat 491078617709, Int.ofNat 334553836256, Int.ofNat 186573709662, Int.ofNat 88578208259, Int.ofNat 36265133114, Int.ofNat 13188306787, Int.ofNat 4208524182
],
  [
    Int.ofNat 1443782089097581607, Int.negSucc 2804512684791933129, Int.ofNat 2564371836319185641, Int.negSucc 2193944129080177327, Int.ofNat 1736292821322560437, Int.negSucc 1246206726747587234, Int.ofNat 781732180889077022, Int.negSucc 392995814114510233,
    Int.ofNat 111699865337150620, Int.ofNat 54712559301620119, Int.negSucc 121762540333727244, Int.ofNat 120032000327905967, Int.negSucc 83976129130905322, Int.ofNat 41881296546394090, Int.negSucc 10352542829566504, Int.negSucc 5765101783187153,
    Int.ofNat 9546772171992208, Int.negSucc 6974198554204944, Int.ofNat 3112683479178486, Int.negSucc 530931629162467, Int.negSucc 399342447568310, Int.ofNat 360903158311726, Int.negSucc 93342029761391, Int.negSucc 48211517136511,
    Int.ofNat 45641052482646, Int.negSucc 2062807936697, Int.negSucc 16039675453490, Int.ofNat 7468094731697, Int.ofNat 4305448254811, Int.negSucc 5471200034023, Int.ofNat 962329462874, Int.ofNat 2801167887611,
    Int.negSucc 1970973314709, Int.ofNat 297112705397, Int.ofNat 693108234694, Int.negSucc 519068413859, Int.ofNat 36067352327, Int.negSucc 572829196744, Int.ofNat 184351672884, Int.negSucc 240862661196,
    Int.negSucc 744731826551, Int.ofNat 717350873336, Int.negSucc 166720565089, Int.negSucc 312991953387, Int.ofNat 1047927540537, Int.negSucc 77616589113, Int.negSucc 256469492294, Int.ofNat 784247204549,
    Int.negSucc 410086815170, Int.negSucc 811154060525, Int.ofNat 380749599309, Int.negSucc 282118577987, Int.negSucc 782802588175, Int.ofNat 663811079543, Int.ofNat 706628758354, Int.negSucc 416042544283,
    Int.ofNat 71344775167, Int.ofNat 666350587982, Int.negSucc 365530891439, Int.negSucc 1118929821130, Int.negSucc 120372223113, Int.ofNat 831712485355, Int.ofNat 230502320739, Int.negSucc 518088116095,
    Int.negSucc 185236261302, Int.ofNat 433037937462, Int.ofNat 378864019336, Int.negSucc 312856341707, Int.negSucc 847958431456, Int.negSucc 687977517275, Int.negSucc 135135974930, Int.ofNat 347253189986,
    Int.ofNat 544905220936, Int.ofNat 484315075827, Int.ofNat 327564556026, Int.ofNat 181159093648, Int.ofNat 84878809191, Int.ofNat 34751449374, Int.ofNat 12408473138, Int.ofNat 3979546223
],
  [
    Int.negSucc 1982471684983163916, Int.ofNat 3801989637915056068, Int.negSucc 3343767796663178502, Int.ofNat 2674366515424483461, Int.negSucc 1910158859517285635, Int.ofNat 1171562752326550799, Int.negSucc 555938114439273803, Int.ofNat 119165677901735437,
    Int.ofNat 129658913106549076, Int.negSucc 220438565245194169, Int.ofNat 205405032845590517, Int.negSucc 140134792854807633, Int.ofNat 68556234036326797, Int.negSucc 15719521357362741, Int.negSucc 11438706480612769, Int.ofNat 18009165909542291,
    Int.negSucc 13592867930788675, Int.ofNat 6550436714500207, Int.negSucc 1447563486269361, Int.negSucc 719873387861693, Int.ofNat 905236449782806, Int.negSucc 408866506086284, Int.ofNat 15778337952307, Int.ofNat 91044454927163,
    Int.negSucc 42186544261878, Int.negSucc 12794395232789, Int.ofNat 21709280668983, Int.negSucc 5134844383884, Int.negSucc 6034089775052, Int.ofNat 5034647970049, Int.ofNat 843519566277, Int.negSucc 2244187037319,
    Int.ofNat 510944678207, Int.ofNat 1669288449864, Int.negSucc 1354626013235, Int.negSucc 237312447326, Int.ofNat 979123382960, Int.negSucc 1195606787202, Int.negSucc 15200819817, Int.ofNat 189416654050,
    Int.negSucc 792453493016, Int.ofNat 468961726478, Int.negSucc 9826848864, Int.negSucc 195575383767, Int.ofNat 910163259977, Int.negSucc 81794401243, Int.negSucc 150694140920, Int.ofNat 709064759693,
    Int.negSucc 535406555215, Int.negSucc 677310202984, Int.ofNat 387340874837, Int.negSucc 392135578093, Int.negSucc 661193091417, Int.ofNat 672057724149, Int.ofNat 643300824638, Int.negSucc 375832492472,
    Int.ofNat 79359466973, Int.ofNat 645247286383, Int.negSucc 445931777101, Int.negSucc 1089610022284, Int.negSucc 17402100380, Int.ofNat 776261980373, Int.ofNat 212137993619, Int.negSucc 495762829579,
    Int.negSucc 210875217297, Int.ofNat 479767432132, Int.ofNat 366529654613, Int.negSucc 383966740382, Int.negSucc 839263456148, Int.negSucc 667449757766, Int.negSucc 107807596699, Int.ofNat 375247351594,
    Int.ofNat 544616520931, Int.ofNat 478844419282, Int.ofNat 318286812340, Int.ofNat 173624884259, Int.ofNat 80899541040, Int.ofNat 32530848074, Int.ofNat 11613019278, Int.ofNat 3645425782
],
  [
    Int.ofNat 1775112149431889958, Int.negSucc 3365668808399631722, Int.ofNat 2853250962645105033, Int.negSucc 2124252592603351779, Int.ofNat 1327094686772140852, Int.negSucc 605674960024873348, Int.ofNat 63107434627344472, Int.ofNat 257953336538180543,
    Int.negSucc 374179768724866309, Int.ofNat 343259250679776341, Int.negSucc 237542028935454823, Int.ofNat 120012938717222554, Int.negSucc 30009208779219449, Int.negSucc 19144026457008652, Int.ofNat 33335707222398777, Int.negSucc 27119683948555487,
    Int.ofNat 14554792792903027, Int.negSucc 4313524297270306, Int.negSucc 844911706694501, Int.ofNat 1954426272331979, Int.negSucc 1226831754707494, Int.ofNat 329072614904906, Int.ofNat 97820131150107, Int.negSucc 124943989802265,
    Int.ofNat 25475884055461, Int.ofNat 30177791536663, Int.negSucc 22612232898776, Int.negSucc 1774246082806, Int.ofNat 11106091184097, Int.negSucc 4722733294487, Int.negSucc 2250586734944, Int.ofNat 3838582011876,
    Int.negSucc 912438572712, Int.negSucc 718490412235, Int.ofNat 527528518945, Int.ofNat 140133768759, Int.negSucc 307831303091, Int.negSucc 781561312872, Int.ofNat 515014185940, Int.negSucc 370452972914,
    Int.negSucc 783516756628, Int.ofNat 866290598900, Int.negSucc 225339267533, Int.negSucc 247045096755, Int.ofNat 1070663727000, Int.negSucc 177542178745, Int.negSucc 187099620484, Int.ofNat 735831191488,
    Int.negSucc 536820864959, Int.negSucc 717117478098, Int.ofNat 394983405923, Int.negSucc 373916264548, Int.negSucc 681408530626, Int.ofNat 779069512503, Int.ofNat 619890486637, Int.negSucc 470406805800,
    Int.ofNat 157736082341, Int.ofNat 622121494130, Int.negSucc 513261410775, Int.negSucc 1078905718697, Int.ofNat 28144317065, Int.ofNat 851283404453, Int.ofNat 134612269920, Int.negSucc 558775689478,
    Int.negSucc 107758967343, Int.ofNat 481823694204, Int.ofNat 308116750080, Int.negSucc 401495912983, Int.negSucc 866700861892, Int.negSucc 636556855967, Int.negSucc 59733228163, Int.ofNat 392940898068,
    Int.ofNat 551546226413, Int.ofNat 469015024305, Int.ofNat 306793942691, Int.ofNat 165409507473, Int.ofNat 75639224438, Int.ofNat 30263265080, Int.ofNat 10578270349, Int.ofNat 3310723678
],
  [
    Int.negSucc 1062341796520789467, Int.ofNat 1969034701204627789, Int.negSucc 1542936412683263305, Int.ofNat 955122251438598644, Int.negSucc 346253631052461457, Int.negSucc 155174571336468552, Int.ofNat 468654928196144710, Int.negSucc 577300946076981618,
    Int.ofNat 520379100468997526, Int.negSucc 369046516903123038, Int.ofNat 197033612029685058, Int.negSucc 57812590711706699, Int.negSucc 25113825501178982, Int.ofNat 54800774718622256, Int.negSucc 49478017487807173, Int.ofNat 30024878287765701,
    Int.negSucc 11487876003022748, Int.ofNat 406426356441718, Int.ofNat 3331943565035203, Int.negSucc 2850612373139417, Int.ofNat 1226053353177596, Int.negSucc 104905926789882, Int.negSucc 228950749727209, Int.ofNat 135678264179036,
    Int.ofNat 5916002029168, Int.negSucc 48276335464398, Int.ofNat 20857758885781, Int.ofNat 8739155201137, Int.negSucc 12119069885267, Int.ofNat 2010791297136, Int.ofNat 5083564667931, Int.negSucc 3022351562120,
    Int.negSucc 1055265220666, Int.ofNat 2764209351613, Int.negSucc 1236576718716, Int.negSucc 796872377644, Int.ofNat 1037326401408, Int.negSucc 938695708585, Int.negSucc 124340908012, Int.ofNat 6219086517,
    Int.negSucc 509283930629, Int.ofNat 491674415556, Int.negSucc 200053344291, Int.ofNat 35035466509, Int.ofNat 908828081608, Int.negSucc 271819323523, Int.negSucc 12302051091, Int.ofNat 672653147893,
    Int.negSucc 736092099964, Int.negSucc 562905568750, Int.ofNat 443969208110, Int.negSucc 530315919392, Int.negSucc 525516501883, Int.ofNat 827121343737, Int.ofNat 490448446454, Int.negSucc 421301799330,
    Int.ofNat 202468467210, Int.ofNat 570210635881, Int.negSucc 623142977153, Int.negSucc 1036346687400, Int.ofNat 183661557318, Int.ofNat 783960504652, Int.ofNat 66761707384, Int.negSucc 508863375316,
    Int.negSucc 113566312309, Int.ofNat 511300898615, Int.ofNat 291243985378, Int.negSucc 490056956075, Int.negSucc 861393947336, Int.negSucc 594600899163, Int.negSucc 20677876100, Int.ofNat 426582920309,
    Int.ofNat 551127003709, Int.ofNat 458273445866, Int.ofNat 293839631649, Int.ofNat 155139375594, Int.ofNat 70265443668, Int.ofNat 27505100347, Int.ofNat 9543100542, Int.ofNat 2922642489
]
]

private def c2_HH_5_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 231103303043423540, Int.negSucc 363603109916052833, Int.ofNat 100310319091773116, Int.ofNat 242551962609730995, Int.negSucc 559182146519719681, Int.ofNat 760928806291119494, Int.negSucc 804630527192879886, Int.ofNat 701185297862864544,
    Int.negSucc 503329330574958806, Int.ofNat 280358845830211620, Int.negSucc 91806623147693186, Int.negSucc 29537936104581602, Int.ofNat 80754358889242631, Int.negSucc 80294242216450141, Int.ofNat 54368914022122708, Int.negSucc 25134292344725786,
    Int.ofNat 4767499790501729, Int.ofNat 4275193945875005, Int.negSucc 5330894146256714, Int.ofNat 3097969366297818, Int.negSucc 855704493919238, Int.negSucc 213781935531992, Int.ofNat 326848787203056, Int.negSucc 103612026072494,
    Int.negSucc 51627824337787, Int.ofNat 60823470571542, Int.negSucc 10362105837615, Int.negSucc 19175023806866, Int.ofNat 14742166033940, Int.ofNat 743802234646, Int.negSucc 6405917381340, Int.ofNat 3248362720624,
    Int.ofNat 1388368988327, Int.negSucc 1639188784472, Int.negSucc 302154097016, Int.ofNat 1100105866243, Int.negSucc 525563823085, Int.negSucc 1178448365278, Int.ofNat 877176907310, Int.negSucc 432696402658,
    Int.negSucc 815002306731, Int.ofNat 971986010705, Int.negSucc 254631583312, Int.negSucc 120654403315, Int.ofNat 1024105184227, Int.negSucc 291025207555, Int.negSucc 61955914172, Int.ofNat 611840109387,
    Int.negSucc 693410592732, Int.negSucc 543776973168, Int.ofNat 377889537901, Int.negSucc 493340734283, Int.negSucc 497384601115, Int.ofNat 900123150896, Int.ofNat 472099036375, Int.negSucc 508839532677,
    Int.ofNat 273818885344, Int.ofNat 522423424973, Int.negSucc 704284601248, Int.negSucc 976889987225, Int.ofNat 230637378569, Int.ofNat 836980633695, Int.negSucc 541871415, Int.negSucc 587809752374,
    Int.ofNat 3749488759, Int.ofNat 532103473393, Int.ofNat 195107557596, Int.negSucc 520707063283, Int.negSucc 874153550993, Int.negSucc 553455471983, Int.ofNat 43379327321, Int.ofNat 449081897118,
    Int.ofNat 553839838575, Int.ofNat 444626266281, Int.ofNat 277955986268, Int.ofNat 144636788202, Int.ofNat 63946934784, Int.ofNat 24755460659, Int.ofNat 8399184343, Int.ofNat 2537037620
],
  [
    Int.ofNat 380290212642875355, Int.negSucc 799614498084723027, Int.ofNat 895964707938008410, Int.negSucc 996794137347358825, Int.ofNat 1040925866359922402, Int.negSucc 985695151765822362, Int.ofNat 824651252633473578, Int.negSucc 588810649801893245,
    Int.ofNat 332289725662749419, Int.negSucc 110187063585834344, Int.negSucc 40868541784540675, Int.ofNat 111753212578028195, Int.negSucc 117637940038377989, Int.ofNat 86439132345460018, Int.negSucc 45669497840361115, Int.ofNat 13474694738877182,
    Int.ofNat 3735333563595001, Int.negSucc 8297975888025844, Int.ofNat 6143634138281778, Int.negSucc 2539346751321486, Int.ofNat 188349940470786, Int.ofNat 529041714726625, Int.negSucc 347296027100658, Int.ofNat 27516344217555,
    Int.ofNat 98694371753072, Int.negSucc 60480334193627, Int.negSucc 5926733768166, Int.ofNat 27179839377705, Int.negSucc 10794457201196, Int.negSucc 6459776763664, Int.ofNat 8983634888269, Int.negSucc 1357435561340,
    Int.negSucc 3645716471189, Int.ofNat 3190890246383, Int.negSucc 310212882727, Int.negSucc 1424480726953, Int.ofNat 661783141698, Int.negSucc 388979934096, Int.negSucc 160681091639, Int.negSucc 381262382766,
    Int.negSucc 88926538163, Int.ofNat 554240467868, Int.negSucc 470132395666, Int.ofNat 331014993144, Int.ofNat 878694215782, Int.negSucc 498365865420, Int.ofNat 162393866095, Int.ofNat 583328647009,
    Int.negSucc 950625414751, Int.negSucc 394979358901, Int.ofNat 474052357055, Int.negSucc 679408734189, Int.negSucc 311736613213, Int.ofNat 985711902089, Int.ofNat 264699100225, Int.negSucc 446730913086,
    Int.ofNat 358357829031, Int.ofNat 428564844591, Int.negSucc 830967453051, Int.negSucc 913699282851, Int.ofNat 435279808158, Int.ofNat 752656515582, Int.negSucc 130020550544, Int.negSucc 496390358080,
    Int.ofNat 28053429641, Int.ofNat 524883956436, Int.ofNat 169655572435, Int.negSucc 617699202395, Int.negSucc 867500072012, Int.negSucc 484918336303, Int.ofNat 92637271825, Int.ofNat 483469722387,
    Int.ofNat 550917314822, Int.ofNat 427502218916, Int.ofNat 261613943148, Int.ofNat 132345073647, Int.ofNat 57684870172, Int.ofNat 21788699408, Int.ofNat 7267564055, Int.ofNat 2153584426
],
  [
    Int.negSucc 614972311111577321, Int.ofNat 1225614906930357200, Int.negSucc 1202946244002434189, Int.ofNat 1138856459708585245, Int.negSucc 1011454703535832509, Int.ofNat 815272426325151371, Int.negSucc 568853441523291001, Int.ofNat 310622588247519880,
    Int.negSucc 85183618527208380, Int.negSucc 73047687762859474, Int.ofNat 151108059476039830, Int.negSucc 159082567419754900, Int.ofNat 122575561334044843, Int.negSucc 70779806927108728, Int.ofNat 26022913877265372, Int.ofNat 1205118832043686,
    Int.negSucc 11196978665792566, Int.ofNat 10238081377963665, Int.negSucc 5401155868947552, Int.ofNat 1301097722808960, Int.ofNat 557080196171193, Int.negSucc 708614658375091, Int.ofNat 252282049173131, Int.ofNat 83270229008612,
    Int.negSucc 133111123545173, Int.ofNat 42733428272323, Int.ofNat 28599782011119, Int.negSucc 32910053584523, Int.ofNat 6383111238329, Int.ofNat 10929692260540, Int.negSucc 8020809754175, Int.negSucc 730537441669,
    Int.ofNat 4331020162024, Int.negSucc 1413706822054, Int.negSucc 2022007555898, Int.ofNat 1960745420174, Int.negSucc 305433665934, Int.negSucc 1685068388972, Int.ofNat 1052923387033, Int.negSucc 330540804234,
    Int.negSucc 755664564199, Int.ofNat 912115970317, Int.negSucc 219808190160, Int.ofNat 105213127892, Int.ofNat 838638954251, Int.negSucc 392599358673, Int.ofNat 135891697833, Int.ofNat 370305555837,
    Int.negSucc 851218937049, Int.negSucc 267909741537, Int.ofNat 297981587344, Int.negSucc 618459854306, Int.negSucc 203367305957, Int.ofNat 978339056637, Int.ofNat 249937883776, Int.negSucc 491617214724,
    Int.ofNat 403140207100, Int.ofNat 335297685966, Int.negSucc 908836593623, Int.negSucc 773996265150, Int.ofNat 468363333242, Int.ofNat 749083666422, Int.negSucc 166082217343, Int.negSucc 574714843847,
    Int.ofNat 144194367519, Int.ofNat 560913152644, Int.ofNat 31915586523, Int.negSucc 659578014046, Int.negSucc 851891988081, Int.negSucc 430904649529, Int.ofNat 168659067547, Int.ofNat 507068672628,
    Int.ofNat 545843076760, Int.ofNat 409312278397, Int.ofNat 241918190996, Int.ofNat 120266368947, Int.ofNat 50938915712, Int.ofNat 18874364009, Int.ofNat 6163437355, Int.ofNat 1774159691
],
  [
    Int.ofNat 516654222287236702, Int.negSucc 1008776093285146503, Int.ofNat 933331254261926766, Int.negSucc 804399896943569606, Int.ofNat 625540302734665004, Int.negSucc 412355377334581036, Int.ofNat 192862133106799116, Int.negSucc 894249159246360,
    Int.negSucc 134779029683213718, Int.ofNat 200324172058060036, Int.negSucc 200869371099768628, Int.ofNat 156933056112052094, Int.negSucc 95390998853299996, Int.ofNat 39514575176084821, Int.negSucc 2457877517074217, Int.negSucc 13810060887358184,
    Int.ofNat 15023638456757770, Int.negSucc 9377307122303365, Int.ofNat 3311796576913344, Int.ofNat 199541899210437, Int.negSucc 1102421172851629, Int.ofNat 660162658638760, Int.negSucc 59159707382180, Int.negSucc 188557289518834,
    Int.ofNat 132266077819265, Int.negSucc 4716247216437, Int.negSucc 49919272072849, Int.ofNat 30421344489994, Int.ofNat 5176035993154, Int.negSucc 16653197624104, Int.ofNat 7683734024247, Int.ofNat 3745184542971,
    Int.negSucc 5686125667462, Int.ofNat 1656339308527, Int.ofNat 1415405484326, Int.negSucc 1523455109883, Int.negSucc 442234392056, Int.ofNat 343645865703, Int.ofNat 57297266604, Int.negSucc 978813648773,
    Int.ofNat 380566902432, Int.ofNat 683495221777, Int.negSucc 758806623685, Int.ofNat 626857496358, Int.ofNat 788910804378, Int.negSucc 695916661370, Int.ofNat 335100822764, Int.ofNat 404387216932,
    Int.negSucc 1102126077067, Int.negSucc 180262346802, Int.ofNat 431330582757, Int.negSucc 785684704137, Int.negSucc 11797117782, Int.ofNat 1088587369831, Int.negSucc 24789034331, Int.negSucc 419689678548,
    Int.ofNat 516508471008, Int.ofNat 195579231587, Int.negSucc 1021938675880, Int.negSucc 688132372973, Int.ofNat 698965947398, Int.ofNat 652007516854, Int.negSucc 360515020782, Int.negSucc 435237103512,
    Int.ofNat 210453902093, Int.ofNat 494501208744, Int.negSucc 9062579284, Int.negSucc 747770467696, Int.negSucc 837149077005, Int.negSucc 333452341906, Int.ofNat 225426260360, Int.ofNat 535557093994,
    Int.ofNat 537760460467, Int.ofNat 385314827118, Int.ofNat 222776574014, Int.ofNat 106952764744, Int.ofNat 44380217557, Int.ofNat 16035137474, Int.ofNat 5077885820, Int.ofNat 1443831794
],
  [
    Int.negSucc 251628803975991452, Int.ofNat 478035622366705060, Int.negSucc 404468624774864963, Int.ofNat 289773034595554016, Int.negSucc 147999656196335617, Int.ofNat 187316409606631, Int.ofNat 128883177237605576, Int.negSucc 217103176183042781,
    Int.ofNat 252083708133037578, Int.negSucc 235387700625578857, Int.ofNat 181608157964852371, Int.negSucc 112539866982899826, Int.ofNat 49137209582484205, Int.negSucc 4914970609757061, Int.negSucc 16619513655231835, Int.ofNat 20143151711509877,
    Int.negSucc 14079676803084232, Int.ofNat 6118606883621893, Int.negSucc 653244120813935, Int.negSucc 1403395580939330, Int.ofNat 1219853193617780, Int.negSucc 374213970732424, Int.negSucc 174839515610701, Int.ofNat 248412161351637,
    Int.negSucc 89963608736275, Int.negSucc 42263700652816, Int.ofNat 62625388152939, Int.negSucc 19070312036184, Int.negSucc 15670838840436, Int.ofNat 17690598894792, Int.negSucc 2059624933986, Int.negSucc 7422571967100,
    Int.ofNat 5395971007147, Int.ofNat 970575157018, Int.negSucc 3976668947683, Int.ofNat 1864219417193, Int.ofNat 509497407397, Int.negSucc 1925272746053, Int.ofNat 738135399550, Int.negSucc 50888408256,
    Int.negSucc 446867569356, Int.ofNat 567013046967, Int.negSucc 120223921352, Int.ofNat 462827216225, Int.ofNat 465840495840, Int.negSucc 456614009103, Int.ofNat 399484540516, Int.negSucc 6725748381,
    Int.negSucc 965546033925, Int.ofNat 103991300188, Int.ofNat 132302975582, Int.negSucc 704922559774, Int.ofNat 205586565651, Int.ofNat 949498375856, Int.negSucc 40739370978, Int.negSucc 375487704281,
    Int.ofNat 509729940621, Int.ofNat 37245457406, Int.negSucc 1072834074497, Int.negSucc 439467330601, Int.ofNat 701167161704, Int.ofNat 547703459029, Int.negSucc 338186489634, Int.negSucc 482786886696,
    Int.ofNat 295817515622, Int.ofNat 535223487945, Int.negSucc 181664452931, Int.negSucc 796541168808, Int.negSucc 778862427351, Int.negSucc 264459577998, Int.ofNat 305439695159, Int.ofNat 555582237418,
    Int.ofNat 521740004024, Int.ofNat 362251305684, Int.ofNat 200461534001, Int.ofNat 94197747784, Int.ofNat 37881205541, Int.ofNat 13269389760, Int.ofNat 4135198833, Int.ofNat 1117236662
],
  [
    Int.negSucc 3871225336192149, Int.ofNat 23288069455572465, Int.negSucc 66972203770239757, Int.ofNat 130079220252216245, Int.negSucc 198957029686689463, Int.ofNat 257268760253479035, Int.negSucc 289902005979280062, Int.ofNat 287573697234243111,
    Int.negSucc 250235682040947804, Int.ofNat 187432455326117553, Int.negSucc 115058401799106370, Int.ofNat 49723209629187945, Int.negSucc 3207743477474090, Int.negSucc 20619967966501517, Int.ofNat 25363780696997287, Int.negSucc 18892557845741795,
    Int.ofNat 9281865024549710, Int.negSucc 1879879329663380, Int.negSucc 1548200828117932, Int.ofNat 1862355602430442, Int.negSucc 865915743949566, Int.negSucc 40828055921799, Int.ofNat 350095504470600, Int.negSucc 222497280932207,
    Int.ofNat 8269572050620, Int.ofNat 86753020134248, Int.negSucc 58833725557726, Int.negSucc 710910771449, Int.ofNat 27485215391982, Int.negSucc 16447802151639, Int.negSucc 2360364113736, Int.ofNat 9250901336713,
    Int.negSucc 3994124629176, Int.negSucc 2268215637058, Int.ofNat 2776520734880, Int.negSucc 291392996839, Int.negSucc 2106954031120, Int.ofNat 799191046692, Int.ofNat 665306339523, Int.negSucc 1570577384174,
    Int.ofNat 688165098176, Int.ofNat 854272100320, Int.negSucc 904124060442, Int.ofNat 806359959284, Int.ofNat 589425683094, Int.negSucc 751918171725, Int.ofNat 437846809916, Int.ofNat 98063915490,
    Int.negSucc 1079615105315, Int.ofNat 52053013959, Int.ofNat 265607119461, Int.negSucc 767429652286, Int.ofNat 353291181817, Int.ofNat 1054557176239, Int.negSucc 332400474493, Int.negSucc 307290532551,
    Int.ofNat 615601241117, Int.negSucc 137207200649, Int.negSucc 1117154682759, Int.negSucc 340100929497, Int.ofNat 903405771661, Int.ofNat 458200721802, Int.negSucc 579843340395, Int.negSucc 305708849598,
    Int.ofNat 410885722629, Int.ofNat 390922713367, Int.negSucc 246022801983, Int.negSucc 850276546437, Int.negSucc 747528020995, Int.negSucc 141612182042, Int.ofNat 365083317883, Int.ofNat 570638543518,
    Int.ofNat 506089577907, Int.ofNat 332013348121, Int.ofNat 179526246192, Int.ofNat 81054614780, Int.ofNat 31632073425, Int.ofNat 10838535041, Int.ofNat 3210085276, Int.ofNat 868431862
],
  [
    Int.ofNat 146034695979165202, Int.negSucc 296566268795692982, Int.ofNat 307928656092477283, Int.negSucc 320249052089056200, Int.ofNat 325300341218083306, Int.negSucc 314940521243036485, Int.ofNat 283992932858943675, Int.negSucc 232637640435617450,
    Int.ofNat 167151966043064834, Int.negSucc 98356998167442729, Int.ofNat 38136861695435595, Int.ofNat 4554414436037240, Int.negSucc 26456931312931872, Int.ofNat 30348601981115650, Int.negSucc 23025237067548165, Int.ofNat 12078407733850659,
    Int.negSucc 3093684238480549, Int.negSucc 1610006934451839, Int.ofNat 2520601169725122, Int.negSucc 1479048145364282, Int.ofNat 217169089482945, Int.ofNat 406897585559994, Int.negSucc 388389350064438, Int.ofNat 114877018927573,
    Int.ofNat 81202469235759, Int.negSucc 104171656032922, Int.ofNat 34256466334091, Int.ofNat 24921449757436, Int.negSucc 31406677492189, Int.ofNat 8239866866841, Int.ofNat 10769038849202, Int.negSucc 11020582046768,
    Int.ofNat 1549500616752, Int.ofNat 4643311787260, Int.negSucc 4234678203385, Int.ofNat 88705395059, Int.ofNat 1440432680174, Int.negSucc 1263881086428, Int.negSucc 200361313273, Int.ofNat 214849428763,
    Int.ofNat 264154454660, Int.negSucc 59836224078, Int.negSucc 18163963467, Int.ofNat 919520218383, Int.negSucc 60350458165, Int.negSucc 463990715037, Int.ofNat 663010729212, Int.negSucc 471887619963,
    Int.negSucc 976104194993, Int.ofNat 502481046600, Int.negSucc 109389756861, Int.negSucc 683301212336, Int.ofNat 681006840885, Int.ofNat 751278220555, Int.negSucc 356104130901, Int.negSucc 136483460348,
    Int.ofNat 534230588818, Int.negSucc 360964375279, Int.negSucc 1117003461962, Int.ofNat 22702242195, Int.ofNat 863979034177, Int.ofNat 213667996154, Int.negSucc 474182811998, Int.negSucc 281454014576,
    Int.ofNat 422744382627, Int.ofNat 416509352572, Int.negSucc 429949697830, Int.negSucc 896874654018, Int.negSucc 636509974532, Int.negSucc 57692751022, Int.ofNat 437096496599, Int.ofNat 581816154624,
    Int.ofNat 477474872908, Int.ofNat 304512376266, Int.ofNat 156387383395, Int.ofNat 68643870657, Int.ofNat 25981493691, Int.ofNat 8477499884, Int.ofNat 2499728497, Int.ofNat 621812053
],
  [
    Int.negSucc 163824567650851665, Int.ofNat 325021885455908162, Int.negSucc 316243454557943451, Int.ofNat 299020428899057753, Int.negSucc 270781416424746090, Int.ofNat 230206429726485824, Int.negSucc 178644685620542420, Int.ofNat 120734073632789847,
    Int.negSucc 63739598560335795, Int.ofNat 15612952611054608, Int.ofNat 17528918539214830, Int.negSucc 33434616813924091, Int.ofNat 34285954253600537, Int.negSucc 25550178728573295, Int.ofNat 13674933233609460, Int.negSucc 3761793576973021,
    Int.negSucc 1777507404528755, Int.ofNat 3157763364355845, Int.negSucc 2118090506354810, Int.ofNat 550426051402117, Int.ofNat 409317463367131, Int.negSucc 559617784222254, Int.ofNat 265448102578373, Int.ofNat 38949431077213,
    Int.negSucc 145176777238497, Int.ofNat 88283790921346, Int.ofNat 3644019952928, Int.negSucc 42818223157578, Int.ofNat 27540109760835, Int.ofNat 2468060602251, Int.negSucc 14539770958388, Int.ofNat 7755421104380,
    Int.ofNat 2875127130755, Int.negSucc 6108071598614, Int.ofNat 1722846925864, Int.ofNat 2241977198477, Int.negSucc 3237938990008, Int.ofNat 371724104526, Int.ofNat 1439164540702, Int.negSucc 1650621846249,
    Int.ofNat 601590799692, Int.ofNat 911798293917, Int.negSucc 670103043458, Int.ofNat 751755317637, Int.ofNat 218980237703, Int.negSucc 543842102846, Int.ofNat 393480001061, Int.negSucc 347333081989,
    Int.negSucc 776069461329, Int.ofNat 248326191410, Int.negSucc 45110665673, Int.negSucc 535949868068, Int.ofNat 712150395732, Int.ofNat 804004417342, Int.negSucc 566269005665, Int.negSucc 96639478610,
    Int.ofNat 567418204685, Int.negSucc 538323365300, Int.negSucc 1015739182950, Int.ofNat 112330563723, Int.ofNat 947995667937, Int.ofNat 171393282425, Int.negSucc 711488066705, Int.negSucc 104777330041,
    Int.ofNat 578162437856, Int.ofNat 191585871782, Int.negSucc 521906514909, Int.negSucc 886009729565, Int.negSucc 579708401495, Int.ofNat 78511326250, Int.ofNat 492564263464, Int.ofNat 576767313142,
    Int.ofNat 452812222632, Int.ofNat 270093752562, Int.ofNat 135093202416, Int.ofNat 56864246323, Int.ofNat 20570094242, Int.ofNat 6626654324, Int.ofNat 1800984387, Int.ofNat 459583273
]
]

private def c2_HH_5_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 107216106168669508, Int.negSucc 209638759151961209, Int.ofNat 195250163018516801, Int.negSucc 171448755147885681, Int.ofNat 139121456515416286, Int.negSucc 100439913876354572, Int.ofNat 59132237999758005, Int.negSucc 20148184783181176,
    Int.negSucc 11380315795233732, Int.ofNat 31584717555801317, Int.negSucc 39141733338327562, Int.ofNat 35747991999276024, Int.negSucc 25494341756370495, Int.ofNat 13343096502428272, Int.negSucc 3400558374791803, Int.negSucc 2260947430406942,
    Int.ofNat 3763408213931002, Int.negSucc 2674921353326544, Int.ofNat 867439028566367, Int.ofNat 385192483158925, Int.negSucc 720234461232469, Int.ofNat 441203052587301, Int.negSucc 40977944600847, Int.negSucc 166800320306514,
    Int.ofNat 148887026150698, Int.negSucc 34869038126375, Int.negSucc 44352888791492, Int.ofNat 49573820187448, Int.negSucc 13328716054630, Int.negSucc 14986126199790, Int.ofNat 17422176765758, Int.negSucc 4403025285259,
    Int.negSucc 5888040624602, Int.ofNat 5645870538512, Int.negSucc 993036816285, Int.negSucc 2604554319333, Int.ofNat 1251760034546, Int.ofNat 609621925372, Int.negSucc 1319852106951, Int.ofNat 106112483838,
    Int.ofNat 1286423972037, Int.negSucc 703148781726, Int.negSucc 10019596368, Int.ofNat 1292192489507, Int.negSucc 569795941461, Int.negSucc 401051413925, Int.ofNat 773496767842, Int.negSucc 878007333397,
    Int.negSucc 817205233985, Int.ofNat 774832939071, Int.negSucc 357943698083, Int.negSucc 475735256295, Int.ofNat 1093086111473, Int.ofNat 361507336895, Int.negSucc 602813455043, Int.ofNat 193108153381,
    Int.ofNat 404106588087, Int.negSucc 780840506458, Int.negSucc 952933980882, Int.ofNat 539296682262, Int.ofNat 876515109579, Int.negSucc 219981019461, Int.negSucc 517623826639, Int.ofNat 30224967503,
    Int.ofNat 471332276807, Int.ofNat 174521174308, Int.negSucc 673998131984, Int.negSucc 915023766152, Int.negSucc 416951628855, Int.ofNat 173100360452, Int.ofNat 542268573357, Int.ofNat 574122402447,
    Int.ofNat 412533810295, Int.ofNat 239614962413, Int.ofNat 113280391052, Int.ofNat 45798955155, Int.ofNat 16175521664, Int.ofNat 4824851962, Int.ofNat 1334507866, Int.ofNat 297805550
],
  [
    Int.negSucc 37685072915355968, Int.ofNat 71679067804837031, Int.negSucc 60960123347293835, Int.ofNat 44313639728571999, Int.negSucc 23663953422073612, Int.ofNat 1725325658336031, Int.ofNat 18273744117343925, Int.negSucc 33189981401355968,
    Int.ofNat 40763138960263902, Int.negSucc 40349302983176811, Int.ofNat 33218482931914810, Int.negSucc 22209634659465599, Int.ofNat 10781607176080771, Int.negSucc 1849286849350325, Int.negSucc 3109127940275103, Int.ofNat 4274445792241426,
    Int.negSucc 3019834826379625, Int.ofNat 1046228396362104, Int.ofNat 397250125853988, Int.negSucc 872063932409145, Int.ofNat 617299313159606, Int.negSucc 139961835454562, Int.negSucc 170877681294414, Int.ofNat 211016169673913,
    Int.negSucc 90631632700092, Int.negSucc 29082322718691, Int.ofNat 66872621010437, Int.negSucc 35546290112133, Int.negSucc 7091820103347, Int.ofNat 23406013940520, Int.negSucc 12728383455718, Int.negSucc 3780365411584,
    Int.ofNat 9585866220929, Int.negSucc 5077807868869, Int.negSucc 2205751503119, Int.ofNat 4041252445496, Int.negSucc 2258781543138, Int.negSucc 913615582288, Int.ofNat 1588326286564, Int.negSucc 706483338025,
    Int.ofNat 132232293508, Int.ofNat 583324157248, Int.ofNat 76043064276, Int.ofNat 447245094645, Int.negSucc 338017693662, Int.negSucc 45026454065, Int.ofNat 166534737670, Int.negSucc 864950102694,
    Int.negSucc 175853537763, Int.ofNat 344155304031, Int.negSucc 441347207530, Int.negSucc 51963635439, Int.ofNat 934541972836, Int.ofNat 312111824580, Int.negSucc 606074508616, Int.ofNat 173573665444,
    Int.ofNat 291458247720, Int.negSucc 912024306040, Int.negSucc 635817505158, Int.ofNat 588836504169, Int.ofNat 734112211411, Int.negSucc 164353344592, Int.negSucc 661803290710, Int.ofNat 136993859664,
    Int.ofNat 632732674007, Int.negSucc 102911831309, Int.negSucc 787079329342, Int.negSucc 814717869058, Int.negSucc 328657851087, Int.ofNat 301610399514, Int.ofNat 584434451425, Int.ofNat 545559381605,
    Int.ofNat 379141391791, Int.ofNat 204369599154, Int.ofNat 93334178397, Int.ofNat 36321077905, Int.ofNat 11956513083, Int.ofNat 3590149355, Int.ofNat 872630868, Int.ofNat 208189442
],
  [
    Int.negSucc 6864317685750401, Int.ofNat 15353723418302512, Int.negSucc 19896990847951638, Int.ofNat 26391521058418832, Int.negSucc 33360265035076393, Int.ofNat 39049245786723516, Int.negSucc 41802790184270849, Int.ofNat 40507413143490853,
    Int.negSucc 34992334989338149, Int.ofNat 26188631854844838, Int.negSucc 15934983083135302, Int.ofNat 6418201674303286, Int.ofNat 544407665262489, Int.negSucc 4098293943773573, Int.ofNat 4538254838815854, Int.negSucc 3026068474224011,
    Int.ofNat 985890512680509, Int.ofNat 499436635828108, Int.negSucc 1016099068675790, Int.ofNat 762723678786953, Int.negSucc 227316496694537, Int.negSucc 168849950975534, Int.ofNat 267963907404001, Int.negSucc 152240822556651,
    Int.negSucc 3274936319572, Int.ofNat 79956189219930, Int.negSucc 63339510555716, Int.ofNat 10227911253292, Int.ofNat 24615437993094, Int.negSucc 23517001884157, Int.ofNat 4590512109090, Int.ofNat 8810284886325,
    Int.negSucc 8618171179606, Int.ofNat 408817053975, Int.ofNat 4123406106549, Int.negSucc 3469046365148, Int.negSucc 865591324254, Int.ofNat 2723982120625, Int.negSucc 1569652306137, Int.negSucc 507655529262,
    Int.ofNat 2032722876507, Int.negSucc 873651709745, Int.negSucc 101863419779, Int.ofNat 1228104135306, Int.negSucc 791424065284, Int.negSucc 250281853738, Int.ofNat 524073238463, Int.negSucc 999188588974,
    Int.negSucc 447494044882, Int.ofNat 722065805689, Int.negSucc 479480433045, Int.negSucc 47340069512, Int.ofNat 1238232941643, Int.negSucc 149799884756, Int.negSucc 655964889448, Int.ofNat 491247559528,
    Int.ofNat 70245234616, Int.negSucc 1057079426882, Int.negSucc 525656479112, Int.ofNat 945849576650, Int.ofNat 674622186045, Int.negSucc 638964934762, Int.negSucc 419286998099, Int.ofNat 393786935205,
    Int.ofNat 383107988540, Int.negSucc 188466848632, Int.negSucc 850578087042, Int.negSucc 805609892994, Int.negSucc 132476139065, Int.ofNat 396725410065, Int.ofNat 599061418360, Int.ofNat 525875453429,
    Int.ofNat 331218145516, Int.ofNat 173375675688, Int.ofNat 74875719242, Int.ofNat 27390510020, Int.ofNat 8950046747, Int.ofNat 2379212945, Int.ofNat 611823249, Int.ofNat 117952117
],
  [
    Int.ofNat 19918654773745856, Int.negSucc 39951809083302951, Int.ofNat 40122683490159387, Int.negSucc 39881133395014780, Int.ofNat 38588704306922444, Int.negSucc 35644797445544867, Int.ofNat 30718816771957348, Int.negSucc 23955727015107866,
    Int.ofNat 16049409430192349, Int.negSucc 8133751752857148, Int.ofNat 1471384651631540, Int.ofNat 2949102222435629, Int.negSucc 4761129894020210, Int.ofNat 4332975476529974, Int.negSucc 2594226426246353, Int.ofNat 635151344442234,
    Int.ofNat 716002797178439, Int.negSucc 1149567405147365, Int.ofNat 853553587311593, Int.negSucc 275507977272243, Int.negSucc 174931922089023, Int.ofNat 317686204613412, Int.negSucc 210218555025880, Int.ofNat 28213139174538,
    Int.ofNat 85287302498235, Int.negSucc 88753904109726, Int.ofNat 30926136633846, Int.ofNat 21863061955609, Int.negSucc 34247277178539, Int.ofNat 15707282540955, Int.ofNat 6077827167800, Int.negSucc 13572288088295,
    Int.ofNat 6678904021831, Int.ofNat 1778157277854, Int.negSucc 5197913247528, Int.ofNat 2173189296296, Int.ofNat 924949059695, Int.negSucc 1725906409447, Int.ofNat 309521237337, Int.ofNat 1064916074596,
    Int.negSucc 271991798582, Int.negSucc 257298946369, Int.ofNat 1066841555648, Int.ofNat 52574742064, Int.negSucc 933791355550, Int.ofNat 539032600693, Int.negSucc 178563610070, Int.negSucc 1253087800108,
    Int.ofNat 538800273263, Int.ofNat 297827741671, Int.negSucc 738942765776, Int.ofNat 591225119051, Int.ofNat 863981120949, Int.negSucc 320724774408, Int.negSucc 368417687263, Int.ofNat 387407285818,
    Int.negSucc 210176475337, Int.negSucc 1094707220826, Int.ofNat 7067476355, Int.ofNat 940320391191, Int.ofNat 233296579993, Int.negSucc 452237011795, Int.negSucc 365884622516, Int.ofNat 344195069449,
    Int.ofNat 488123947453, Int.negSucc 450031923594, Int.negSucc 960720805297, Int.negSucc 611017105445, Int.negSucc 14521237123, Int.ofNat 491154776443, Int.ofNat 618456385528, Int.ofNat 475866737127,
    Int.ofNat 291616330232, Int.ofNat 141246947338, Int.ofNat 57921357131, Int.ofNat 20667784074, Int.ofNat 6038441931, Int.ofNat 1675160295, Int.ofNat 350760173, Int.ofNat 77516338
],
  [
    Int.negSucc 14139368734116318, Int.ofNat 27830036060131784, Int.negSucc 26451760861534436, Int.ofNat 24067879233385711, Int.negSucc 20635912921427977, Int.ofNat 16235233243482879, Int.negSucc 11152820559920147, Int.ofNat 5900243254179311,
    Int.negSucc 1151077542012583, Int.negSucc 2425309727226795, Int.ofNat 4368091840812886, Int.negSucc 4604230497622721, Int.ofNat 3495231366578495, Int.negSucc 1724135399970463, Int.ofNat 42735491971942, Int.ofNat 1000852035188180,
    Int.negSucc 1234996368434177, Int.ofNat 855067314961460, Int.negSucc 252565403033240, Int.negSucc 210695774472636, Int.ofNat 366271335141633, Int.negSucc 259163028617888, Int.ofNat 56981775423811, Int.ofNat 87042938689747,
    Int.negSucc 112193524246377, Int.ofNat 55294927438876, Int.ofNat 12105381354485, Int.negSucc 40079001959559, Int.ofNat 26885926795796, Int.ofNat 253396649846, Int.negSucc 15416616430654, Int.ofNat 11746527600868,
    Int.negSucc 580460412601, Int.negSucc 7081376320704, Int.ofNat 5409007916949, Int.negSucc 525432078210, Int.negSucc 3291000534218, Int.ofNat 2880121781862, Int.negSucc 267725950784, Int.negSucc 1007000649921,
    Int.ofNat 1620291081409, Int.negSucc 265011531793, Int.negSucc 94392312707, Int.ofNat 419630553060, Int.negSucc 545727781606, Int.negSucc 1718484645, Int.negSucc 186781077163, Int.negSucc 657207618160,
    Int.ofNat 93677884608, Int.ofNat 235768278670, Int.negSucc 326123921417, Int.ofNat 510639903529, Int.ofNat 924547356447, Int.negSucc 589592329027, Int.negSucc 429539344923, Int.ofNat 559421145475,
    Int.negSucc 427474487001, Int.negSucc 975895636651, Int.ofNat 120257596276, Int.ofNat 1016896526585, Int.ofNat 262221238233, Int.negSucc 852394057407, Int.negSucc 175118191868, Int.ofNat 674218839266,
    Int.ofNat 124859618435, Int.negSucc 609801500039, Int.negSucc 884681086710, Int.negSucc 544658052441, Int.ofNat 178139273290, Int.ofNat 570886698778, Int.ofNat 592036483557, Int.ofNat 439368988833,
    Int.ofNat 242564151278, Int.ofNat 112776126015, Int.ofNat 44162444810, Int.ofNat 14265207365, Int.ofNat 4275426769, Int.ofNat 975975582, Int.ofNat 231202749, Int.ofNat 36247806
],
  [
    Int.ofNat 4652365361944058, Int.negSucc 8924882016451861, Int.ofNat 7810888017501954, Int.negSucc 6050431088658096, Int.ofNat 3806472518898769, Int.negSucc 1333392109845693, Int.negSucc 1036406523644838, Int.ofNat 2935338763387796,
    Int.negSucc 4046980253260132, Int.ofNat 4202202165352301, Int.negSucc 3458286734621091, Int.ofNat 2106504232484024, Int.negSucc 595977293303246, Int.negSucc 617963909335302, Int.ofNat 1234428760651285, Int.negSucc 1208318701428773,
    Int.ofNat 737738639707256, Int.negSucc 145964878644454, Int.negSucc 279310921462280, Int.ofNat 407534230327410, Int.negSucc 285535607080619, Int.ofNat 68464037163496, Int.ofNat 94391310388885, Int.negSucc 134269572404028,
    Int.ofNat 78701098117328, Int.ofNat 1178398953691, Int.negSucc 44970567899089, Int.ofNat 40217012414557, Int.negSucc 10225753790750, Int.negSucc 13666617011025, Int.ofNat 16562404995711, Int.negSucc 6109219197943,
    Int.negSucc 5079993175245, Int.ofNat 6601566533507, Int.negSucc 2225120780741, Int.negSucc 2841529446198, Int.ofNat 3387383501829, Int.negSucc 465530788259, Int.negSucc 1818583179979, Int.ofNat 2312495119089,
    Int.negSucc 65012475901, Int.negSucc 1156411097500, Int.ofNat 1534494500332, Int.negSucc 196845565188, Int.negSucc 1181580555967, Int.ofNat 760068791864, Int.negSucc 468218838317, Int.negSucc 1195022215661,
    Int.ofNat 969898626803, Int.ofNat 134835215030, Int.negSucc 671230139107, Int.ofNat 1113965279268, Int.ofNat 417667187569, Int.negSucc 836007788186, Int.ofNat 88039361705, Int.ofNat 371810133163,
    Int.negSucc 764594495580, Int.negSucc 905491627210, Int.ofNat 714241891384, Int.ofNat 988821921706, Int.negSucc 426321397487, Int.negSucc 566174933041, Int.ofNat 138247350164, Int.ofNat 407758217387,
    Int.ofNat 101676801930, Int.negSucc 756075123842, Int.negSucc 949795394625, Int.negSucc 284643277533, Int.ofNat 311121198308, Int.ofNat 608086801112, Int.ofNat 582094797239, Int.ofNat 376147286608,
    Int.ofNat 201359125368, Int.ofNat 87148615481, Int.ofNat 31348763584, Int.ofNat 10172822029, Int.ofNat 2542784337, Int.ofNat 645839528, Int.ofNat 109689974, Int.ofNat 22236471
],
  [
    Int.ofNat 604494115535184, Int.negSucc 1348875019949068, Int.ofNat 1738504962766722, Int.negSucc 2294833108720079, Int.ofNat 2884964798025465, Int.negSucc 3349088905678419, Int.ofNat 3526947638076867, Int.negSucc 3305037483072459,
    Int.ofNat 2655998166002785, Int.negSucc 1670655236131485, Int.ofNat 547278311003049, Int.ofNat 455318283105170, Int.negSucc 1104628922857826, Int.ofNat 1278458722008291, Int.negSucc 1015422849071563, Int.ofNat 497382880493526,
    Int.ofNat 30884940096214, Int.negSucc 366705917606862, Int.ofNat 431825866748033, Int.negSucc 282108774613388, Int.ofNat 57853916214933, Int.ofNat 108244403103003, Int.negSucc 151365636883701, Int.ofNat 94764112715800,
    Int.negSucc 6580521694500, Int.negSucc 49001273462333, Int.ofNat 51338425793912, Int.negSucc 19721238575233, Int.negSucc 12104320655711, Int.ofNat 22233888339744, Int.negSucc 13080119593324, Int.negSucc 1982534690064,
    Int.ofNat 8738034021414, Int.negSucc 6553055547855, Int.negSucc 10407224723, Int.ofNat 3294284768410, Int.negSucc 2504060148129, Int.ofNat 76798865686, Int.ofNat 1525148039106, Int.negSucc 345582794378,
    Int.negSucc 142141829284, Int.ofNat 697763277604, Int.ofNat 250303345538, Int.negSucc 919996236143, Int.negSucc 1427578036, Int.ofNat 277555216909, Int.negSucc 1102914885925, Int.ofNat 71265191144,
    Int.ofNat 625567145965, Int.negSucc 500852810292, Int.ofNat 141431897624, Int.ofNat 923556517160, Int.ofNat 143864753238, Int.negSucc 696563267986, Int.ofNat 10360092871, Int.ofNat 234678069771,
    Int.negSucc 895764637983, Int.negSucc 411754912801, Int.ofNat 784427132586, Int.ofNat 588817315426, Int.negSucc 240268315956, Int.negSucc 671061656220, Int.ofNat 134172002324, Int.ofNat 688354522037,
    Int.negSucc 269954485320, Int.negSucc 954737710898, Int.negSucc 719709131880, Int.negSucc 155602747747, Int.ofNat 453017602613, Int.ofNat 654323749059, Int.ofNat 519805131731, Int.ofNat 327593240839,
    Int.ofNat 158331978943, Int.ofNat 63999658117, Int.ofNat 22556999029, Int.ofNat 6205704260, Int.ofNat 1690965694, Int.ofNat 312201123, Int.ofNat 67476858, Int.ofNat 7686511
],
  [
    Int.negSucc 1283271093578847, Int.ofNat 2556059764921870, Int.negSucc 2513386549728181, Int.ofNat 2405703333076828, Int.negSucc 2191181139003109, Int.ofNat 1832534933377621, Int.negSucc 1318208024207378, Int.ofNat 677289150638173,
    Int.ofNat 11951503591063, Int.negSucc 633195247100019, Int.ofNat 1060870023696500, Int.negSucc 1202833416647797, Int.ofNat 1040788600998511, Int.negSucc 646722586992927, Int.ofNat 166027087644148, Int.ofNat 237235568731099,
    Int.negSucc 442328037612046, Int.ofNat 421728947429816, Int.negSucc 240606831894265, Int.ofNat 19692042329841, Int.ofNat 132717773056016, Int.negSucc 166253459884943, Int.ofNat 104342410412027, Int.negSucc 10849294085712,
    Int.negSucc 51813756723827, Int.ofNat 59822698731107, Int.negSucc 28272340353108, Int.negSucc 8447672679937, Int.ofNat 24739326894072, Int.negSucc 17946425936643, Int.ofNat 698249044248, Int.ofNat 9844667922661,
    Int.negSucc 9739308393642, Int.ofNat 1706073010018, Int.ofNat 4300968116225, Int.negSucc 5092787195302, Int.ofNat 1864826376744, Int.ofNat 2028399010896, Int.negSucc 2404990328673, Int.ofNat 1567070779151,
    Int.ofNat 562891317887, Int.negSucc 1118786430176, Int.ofNat 760818885658, Int.negSucc 255156272918, Int.negSucc 664926883145, Int.ofNat 234862340788, Int.negSucc 505269610928, Int.negSucc 465677236968,
    Int.ofNat 717976752546, Int.negSucc 25639329272, Int.negSucc 91905641825, Int.ofNat 1129164395295, Int.negSucc 268231293982, Int.negSucc 911360692732, Int.ofNat 492119723825, Int.ofNat 7579646042,
    Int.negSucc 1017982805431, Int.negSucc 272770272771, Int.ofNat 1100062565895, Int.ofNat 630811961782, Int.negSucc 925117734011, Int.negSucc 421220411712, Int.ofNat 647428689979, Int.ofNat 234474595242,
    Int.negSucc 457693284659, Int.negSucc 893812771475, Int.negSucc 693422787658, Int.ofNat 105272264818, Int.ofNat 572756266036, Int.ofNat 625455332691, Int.ofNat 480703406505, Int.ofNat 263576612750,
    Int.ofNat 121110383465, Int.ofNat 46568483740, Int.ofNat 14186955206, Int.ofNat 4151813778, Int.ofNat 836584594, Int.ofNat 192703201, Int.ofNat 23724874, Int.ofNat 4365937
]
]

private def c2_HH_5_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 235118017578898, Int.negSucc 434230137391056, Int.ofNat 325942415760731, Int.negSucc 148105397843220, Int.negSucc 91234876299179, Int.ofNat 371582930333663, Int.negSucc 658054013197530, Int.ofNat 900710665906718,
    Int.negSucc 1044133385842931, Int.ofNat 1041511901602618, Int.negSucc 874465663832232, Int.ofNat 567200836252435, Int.negSucc 188677389769380, Int.negSucc 163624813487405, Int.ofNat 396721900047473, Int.negSucc 456708685241369,
    Int.ofNat 353575137956830, Int.negSucc 154336896803782, Int.negSucc 44230762794228, Int.ofNat 163963916416372, Int.negSucc 173663229977233, Int.ofNat 101313361173964, Int.negSucc 4652469586376, Int.negSucc 59406626136746,
    Int.ofNat 68811613057607, Int.negSucc 36393897633591, Int.negSucc 4729347184220, Int.ofNat 26720570167047, Int.negSucc 23744844660049, Int.ofNat 5911019814132, Int.ofNat 8065415324715, Int.negSucc 11237071894536,
    Int.ofNat 4293998742404, Int.ofNat 2986358280720, Int.negSucc 5253510777164, Int.ofNat 2378853570683, Int.ofNat 1889087671165, Int.negSucc 2899893879363, Int.ofNat 1586768545083, Int.ofNat 1328458783541,
    Int.negSucc 1833803260879, Int.ofNat 977007154127, Int.ofNat 708602150342, Int.negSucc 1780388966700, Int.ofNat 320760277394, Int.ofNat 373884802819, Int.negSucc 1525538904776, Int.ofNat 738857135709,
    Int.ofNat 847206348440, Int.negSucc 944541892113, Int.ofNat 714665105665, Int.ofNat 826382387724, Int.negSucc 766296719070, Int.negSucc 329798541560, Int.ofNat 376847068223, Int.negSucc 406020171292,
    Int.negSucc 1004938661803, Int.ofNat 466350330896, Int.ofNat 1134778706732, Int.negSucc 241696989347, Int.negSucc 603242568907, Int.negSucc 68403704440, Int.ofNat 339255499773, Int.ofNat 305930467485,
    Int.negSucc 672831800181, Int.negSucc 1049343996338, Int.negSucc 358507873738, Int.ofNat 275609451885, Int.ofNat 625100918148, Int.ofNat 625263470853, Int.ofNat 399104666019, Int.ofNat 211696749041,
    Int.ofNat 89363216216, Int.ofNat 30368326073, Int.ofNat 9561062676, Int.ofNat 2112104581, Int.ofNat 518452019, Int.ofNat 69208894, Int.ofNat 13507326, Int.ofNat 843801
],
  [
    Int.ofNat 393511814723227, Int.negSucc 796501579113487, Int.ofNat 821814491330291, Int.negSucc 854662132982083, Int.ofNat 880644388081422, Int.negSucc 881150882024999, Int.ofNat 835591321910102, Int.negSucc 726812527565193,
    Int.ofNat 548254823206437, Int.negSucc 310040107880000, Int.ofNat 43632362151213, Int.ofNat 203730898588166, Int.negSucc 378179848014005, Int.ofNat 440763175550875, Int.negSucc 380404616326353, Int.ofNat 227161680605837,
    Int.negSucc 38883920328198, Int.negSucc 114597778842985, Int.ofNat 186155820887131, Int.negSucc 164415931366705, Int.ofNat 81381672758909, Int.ofNat 12154297834747, Int.negSucc 69602940302783, Int.ofNat 73806939945563,
    Int.negSucc 38451639203065, Int.negSucc 5609190933230, Int.ofNat 30715183547064, Int.negSucc 29301731698430, Int.ofNat 10336589095895, Int.ofNat 7561021448382, Int.negSucc 14357226800859, Int.ofNat 8650441314508,
    Int.ofNat 221497707346, Int.negSucc 5706118235894, Int.ofNat 4698114543136, Int.negSucc 606789056441, Int.negSucc 1842282267961, Int.ofNat 2262012143209, Int.ofNat 48115362039, Int.negSucc 625455386582,
    Int.ofNat 557674015969, Int.ofNat 258421931629, Int.negSucc 886409432503, Int.negSucc 349704326952, Int.ofNat 481913755506, Int.negSucc 809134346576, Int.negSucc 219331730955, Int.ofNat 701412761591,
    Int.negSucc 178748735892, Int.negSucc 13193997361, Int.ofNat 728436928861, Int.ofNat 424314799911, Int.negSucc 777225113378, Int.negSucc 423289247948, Int.ofNat 464728057912, Int.negSucc 583847547336,
    Int.negSucc 629495132668, Int.ofNat 605088209540, Int.ofNat 787256270268, Int.negSucc 30275402748, Int.negSucc 875683149297, Int.negSucc 70460772593, Int.ofNat 825952361097, Int.negSucc 170638904823,
    Int.negSucc 972068839539, Int.negSucc 758098038418, Int.negSucc 219719394223, Int.ofNat 456838557400, Int.ofNat 697516744139, Int.ofNat 543282723752, Int.ofNat 339968159589, Int.ofNat 158986023533,
    Int.ofNat 60809848796, Int.ofNat 20646812220, Int.ofNat 5026509446, Int.ofNat 1315101192, Int.ofNat 191034784, Int.ofNat 39506714, Int.ofNat 2661750, Int.ofNat 439601
],
  [
    Int.negSucc 256683648947669, Int.ofNat 504140369491525, Int.negSucc 474911320789373, Int.ofNat 423759934266173, Int.negSucc 347029385145581, Int.ofNat 243624771913008, Int.negSucc 114730836959142, Int.negSucc 30984018338420,
    Int.ofNat 178877211144284, Int.negSucc 305846168860703, Int.ofNat 387661164224868, Int.negSucc 402453220878994, Int.ofNat 343111830660977, Int.negSucc 219853676826083, Int.ofNat 64970181238536, Int.ofNat 79176040741707,
    Int.negSucc 170568655052325, Int.ofNat 187960273841032, Int.negSucc 136235263439689, Int.ofNat 48015332400136, Int.ofNat 35166029752993, Int.negSucc 78920703717835, Int.ofNat 74129653252747, Int.negSucc 35384263237401,
    Int.negSucc 8530781432991, Int.ofNat 33313804268397, Int.negSucc 31577382641335, Int.ofNat 11752410753153, Int.ofNat 7794033270273, Int.negSucc 16506883904203, Int.ofNat 10918184743819, Int.negSucc 613675743796,
    Int.negSucc 7108421554821, Int.ofNat 7271256156346, Int.negSucc 2162129253048, Int.negSucc 2272017504661, Int.ofNat 4295575200312, Int.negSucc 1993047593293, Int.negSucc 282706738465, Int.ofNat 1843430422736,
    Int.negSucc 1456150389035, Int.ofNat 110265982512, Int.ofNat 469368718453, Int.negSucc 1065933010099, Int.ofNat 28535915759, Int.ofNat 69053404898, Int.negSucc 775203122382, Int.ofNat 755347960460,
    Int.ofNat 550224474949, Int.negSucc 537836638314, Int.ofNat 936452278285, Int.ofNat 95754824928, Int.negSucc 1192492642326, Int.ofNat 287471326134, Int.ofNat 294468118063, Int.negSucc 909699791471,
    Int.negSucc 483125419760, Int.ofNat 1098124058280, Int.ofNat 881989445719, Int.negSucc 990964103603, Int.negSucc 603661721340, Int.ofNat 661492047423, Int.ofNat 257587546659, Int.negSucc 400488716821,
    Int.negSucc 884163278762, Int.negSucc 772896638835, Int.ofNat 108126320712, Int.ofNat 617642290808, Int.ofNat 651657951243, Int.ofNat 497375543599, Int.ofNat 261214929973, Int.ofNat 113721571694,
    Int.ofNat 41783567239, Int.ofNat 11278814653, Int.ofNat 3146946531, Int.ofNat 499452016, Int.ofNat 109369497, Int.ofNat 7971267, Int.ofNat 1389142, Int.ofNat 0
],
  [
    Int.negSucc 65404432054733, Int.ofNat 138419981077010, Int.negSucc 160394294085003, Int.ofNat 195049129711695, Int.negSucc 238405943213537, Int.ofNat 284964718980095, Int.negSucc 326117992620490, Int.ofNat 352216632380592,
    Int.negSucc 352098272737906, Int.ofNat 318009925677812, Int.negSucc 246283090831670, Int.ofNat 143719042065930, Int.negSucc 25055540399897, Int.negSucc 84794036026002, Int.ofNat 161873280743260, Int.negSucc 186259837103743,
    Int.ofNat 156194076862832, Int.negSucc 84662281093148, Int.ofNat 1818706006287, Int.ofNat 62756619024537, Int.negSucc 86926960688835, Int.ofNat 69930606584296, Int.negSucc 27696549340483, Int.negSucc 14745879915596,
    Int.ofNat 36759950352763, Int.negSucc 33807072300107, Int.ofNat 13302503493548, Int.ofNat 6923537448255, Int.negSucc 16855677413897, Int.ofNat 12451356486154, Int.negSucc 2034572982696, Int.negSucc 6386792960953,
    Int.ofNat 7509409632514, Int.negSucc 2688328347677, Int.negSucc 2372222526282, Int.ofNat 4540896212457, Int.negSucc 2127008230481, Int.negSucc 759538716562, Int.ofNat 2819845532900, Int.negSucc 1639236535292,
    Int.negSucc 459538462098, Int.ofNat 1547870740777, Int.negSucc 1750804643625, Int.negSucc 577247008217, Int.ofNat 1220008861093, Int.negSucc 1360543964319, Int.ofNat 221269086568, Int.ofNat 1467061022148,
    Int.negSucc 966486578687, Int.ofNat 237255986476, Int.ofNat 1058793369083, Int.negSucc 680692968081, Int.negSucc 642685951971, Int.ofNat 279343085140, Int.negSucc 122837794902, Int.negSucc 939374874342,
    Int.ofNat 326293448652, Int.ofNat 1216474745988, Int.negSucc 195370107785, Int.negSucc 637332484766, Int.negSucc 147732876840, Int.ofNat 250348106451, Int.ofNat 406366188272, Int.negSucc 638501960226,
    Int.negSucc 1138144128156, Int.negSucc 344572997869, Int.ofNat 324298371932, Int.ofNat 662403051985, Int.ofNat 653716443660, Int.ofNat 394023874145, Int.ofNat 198118209254, Int.ofNat 79152098728,
    Int.ofNat 23860393446, Int.ofNat 7106338660, Int.ofNat 1237870781, Int.ofNat 286874133, Int.ofNat 22692994, Int.ofNat 4167427, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 149425357485940, Int.negSucc 297773802364944, Int.ofNat 295350105194619, Int.negSucc 288377256595650, Int.ofNat 275585306320885, Int.negSucc 252185564838823, Int.ofNat 216617447392822, Int.negSucc 165334126955921,
    Int.ofNat 100562613246759, Int.negSucc 24737989041935, Int.negSucc 51955486951241, Int.ofNat 119434824097093, Int.negSucc 162793942390745, Int.ofNat 173431669862132, Int.negSucc 146257679472643, Int.ofNat 89431650723054,
    Int.negSucc 17875565007121, Int.negSucc 45750258830415, Int.ofNat 83052166289642, Int.negSucc 84412288393546, Int.ofNat 54848200636936, Int.negSucc 11337864598446, Int.negSucc 26073583618012, Int.ofNat 41789040287559,
    Int.negSucc 34419941785543, Int.ofNat 12192743944609, Int.ofNat 8966921838066, Int.negSucc 19292994231245, Int.ofNat 15282605731038, Int.negSucc 4393953048448, Int.negSucc 5742401757971, Int.ofNat 8506344201338,
    Int.negSucc 5000073896386, Int.negSucc 383757759205, Int.ofNat 3844573879858, Int.negSucc 2610885298804, Int.ofNat 651469767600, Int.ofNat 1678634534187, Int.negSucc 1178636607317, Int.negSucc 249425431737,
    Int.ofNat 708809407140, Int.negSucc 886926128965, Int.negSucc 783099684404, Int.ofNat 839794742439, Int.negSucc 563142244281, Int.negSucc 447496747142, Int.ofNat 878333092923, Int.negSucc 12884740391,
    Int.negSucc 52957598258, Int.ofNat 566071206848, Int.ofNat 408840155131, Int.negSucc 776983367956, Int.negSucc 717917918726, Int.ofNat 560872340359, Int.negSucc 304139747744, Int.negSucc 678975439485,
    Int.ofNat 535360742009, Int.ofNat 829216329845, Int.ofNat 69205366733, Int.negSucc 990812728535, Int.negSucc 228837654966, Int.ofNat 947994734331, Int.negSucc 152460489759, Int.negSucc 1072150415317,
    Int.negSucc 734965913651, Int.negSucc 174796602625, Int.ofNat 518029806633, Int.ofNat 752555359979, Int.ofNat 540733462608, Int.ofNat 320289087480, Int.ofNat 140096894461, Int.ofNat 47569540006,
    Int.ofNat 15144825258, Int.ofNat 2910436812, Int.ofNat 713570699, Int.ofNat 61487023, Int.ofNat 11884887, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36506501539495, Int.ofNat 69595290028871, Int.negSucc 58226874163317, Int.ofNat 40025639013468, Int.negSucc 14179539198418, Int.negSucc 17341182966992, Int.ofNat 53740630863727, Int.negSucc 90730040900286,
    Int.ofNat 124705528313781, Int.negSucc 148857162605383, Int.ofNat 158278421056730, Int.negSucc 147477993502842, Int.ofNat 116230940718148, Int.negSucc 67333153918292, Int.ofNat 10664614093403, Int.ofNat 41846020822181,
    Int.negSucc 76420195730817, Int.ofNat 85115578951001, Int.negSucc 66819137849210, Int.ofNat 30694643081289, Int.ofNat 8674966757803, Int.negSucc 36068472932063, Int.ofNat 42465396289231, Int.negSucc 29578983215947,
    Int.ofNat 6237294207696, Int.ofNat 13247005093485, Int.negSucc 21629899202867, Int.ofNat 15711243517935, Int.negSucc 3780125257288, Int.negSucc 7398695127188, Int.ofNat 10769904673062, Int.negSucc 6807746584105,
    Int.ofNat 349409570623, Int.ofNat 4953726458248, Int.negSucc 4750303896980, Int.ofNat 2416208361896, Int.ofNat 1144451841181, Int.negSucc 2389461033900, Int.ofNat 1642462709678, Int.negSucc 329151179552,
    Int.negSucc 1015066534319, Int.ofNat 670958355316, Int.negSucc 621625674174, Int.negSucc 538325530842, Int.ofNat 500387610758, Int.negSucc 492092686916, Int.ofNat 439938911348, Int.ofNat 1003611226385,
    Int.negSucc 679663015010, Int.ofNat 481295355403, Int.ofNat 330100382480, Int.negSucc 1316081176948, Int.ofNat 108869188370, Int.ofNat 487368845296, Int.negSucc 776864235799, Int.negSucc 515136925687,
    Int.ofNat 1089765348296, Int.ofNat 1010263906872, Int.negSucc 1123617592466, Int.negSucc 762986904322, Int.ofNat 799194920033, Int.ofNat 236329247149, Int.negSucc 501235953911, Int.negSucc 872394635063,
    Int.negSucc 761319405933, Int.ofNat 201332825774, Int.ofNat 718555252857, Int.ofNat 665150816967, Int.ofNat 477676512790, Int.ofNat 231052148077, Int.ofNat 89300058515, Int.ofNat 30454648474,
    Int.ofNat 6494916616, Int.ofNat 1684415522, Int.ofNat 158738213, Int.ofNat 32258979, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59223653623233, Int.ofNat 120118292167256, Int.negSucc 123508712072631, Int.ofNat 129236393887960, Int.negSucc 134598343189112, Int.ofNat 139214919269602, Int.negSucc 139353995284808, Int.ofNat 134107746547514,
    Int.negSucc 119705928739340, Int.ofNat 96484441123757, Int.negSucc 63112896056639, Int.ofNat 23898886300040, Int.ofNat 17774578423920, Int.negSucc 53299266088162, Int.ofNat 76906324710005, Int.negSucc 81756020813370,
    Int.ofNat 67749656706589, Int.negSucc 38288090553340, Int.ofNat 2995406017589, Int.ofNat 26771585738509, Int.negSucc 42247928706346, Int.ofNat 38890963063588, Int.negSucc 22185023638378, Int.negSucc 429801323800,
    Int.ofNat 16339366360494, Int.negSucc 21444152828161, Int.ofNat 14045948456999, Int.negSucc 1931934246199, Int.negSucc 8186662404792, Int.ofNat 10932846692730, Int.negSucc 6345663345839, Int.negSucc 510508653262,
    Int.ofNat 5685283613503, Int.negSucc 5425385718754, Int.ofNat 2215067413504, Int.ofNat 2103198583582, Int.negSucc 3407574925815, Int.ofNat 2376866417257, Int.ofNat 255369283021, Int.negSucc 2297070657466,
    Int.ofNat 1584106659885, Int.negSucc 704606906123, Int.negSucc 1666018012350, Int.ofNat 1721786042537, Int.negSucc 601927468968, Int.negSucc 491361955161, Int.ofNat 1890220693824, Int.negSucc 799071252132,
    Int.negSucc 340565860977, Int.ofNat 1194714312743, Int.negSucc 666142248070, Int.negSucc 868250135903, Int.ofNat 265634725391, Int.ofNat 62280691361, Int.negSucc 826984847317, Int.ofNat 327066625427,
    Int.ofNat 1316231748592, Int.negSucc 350321661833, Int.negSucc 767000750518, Int.negSucc 23849600690, Int.ofNat 196355982185, Int.ofNat 356263712359, Int.negSucc 661078275105, Int.negSucc 1211752185015,
    Int.negSucc 229909748875, Int.ofNat 482791792367, Int.ofNat 713970542770, Int.ofNat 651100677226, Int.ofNat 353624137240, Int.ofNat 157630654588, Int.ofNat 57752862773, Int.ofNat 13761918071,
    Int.ofNat 3775541326, Int.ofNat 390863716, Int.ofNat 83428395, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46412447295417, Int.negSucc 91188744475625, Int.ofNat 87987405559205, Int.negSucc 81072406668061, Int.ofNat 71769928156082, Int.negSucc 57873757720715, Int.ofNat 40843677455193, Int.negSucc 19299458473576,
    Int.negSucc 4261164185017, Int.ofNat 29300963891846, Int.negSucc 51717716304276, Int.ofNat 68983604241216, Int.negSucc 76761514735428, Int.ofNat 73030627368600, Int.negSucc 57152426071258, Int.ofNat 31551600146333,
    Int.negSucc 2104575840282, Int.negSucc 24614362895131, Int.ofNat 40630053572585, Int.negSucc 43052833547904, Int.ofNat 31087768536266, Int.negSucc 11626725166147, Int.negSucc 8570344779393, Int.ofNat 20460259772896,
    Int.negSucc 21701898270470, Int.ofNat 12828807046090, Int.negSucc 790562286206, Int.negSucc 8665270772271, Int.ofNat 10822354558662, Int.negSucc 6709225596734, Int.ofNat 99917710280, Int.ofNat 4827993137312,
    Int.negSucc 4805946184400, Int.ofNat 2408424742254, Int.ofNat 1653779236272, Int.negSucc 2562125573358, Int.ofNat 1701412083532, Int.ofNat 358133428755, Int.negSucc 2086368796310, Int.ofNat 866700196197,
    Int.ofNat 43872294635, Int.negSucc 1700080885947, Int.ofNat 1246012477487, Int.ofNat 77431513779, Int.negSucc 990669625890, Int.ofNat 1230973175837, Int.ofNat 131110470585, Int.negSucc 348569009467,
    Int.ofNat 590914166950, Int.ofNat 223683007260, Int.negSucc 880486030595, Int.negSucc 779900433663, Int.ofNat 651144549408, Int.negSucc 121053517605, Int.negSucc 621830203477, Int.ofNat 637099969907,
    Int.ofNat 696611956116, Int.negSucc 30460028005, Int.negSucc 968969903110, Int.negSucc 311258353119, Int.ofNat 1036740698644, Int.negSucc 204604098853, Int.negSucc 1277340128574, Int.negSucc 636223220024,
    Int.ofNat 24174932452, Int.ofNat 631387192123, Int.ofNat 798439958902, Int.ofNat 499212316237, Int.ofNat 261075052412, Int.ofNat 103180867517, Int.ofNat 27691792761, Int.ofNat 8039158605,
    Int.ofNat 918794885, Int.ofNat 205790042, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 9818808190197, Int.negSucc 20678062299221, Int.ofNat 24350888076080, Int.negSucc 29851753523135, Int.ofNat 37385690052064, Int.negSucc 45763292617404, Int.ofNat 54587885951704, Int.negSucc 62117264831788,
    Int.ofNat 67277971060033, Int.negSucc 68052765375470, Int.ofNat 63369581433570, Int.negSucc 52168601431347, Int.ofNat 34996893945696, Int.negSucc 13485241255833, Int.negSucc 9031974992729, Int.ofNat 28270922215287,
    Int.negSucc 40112265670569, Int.ofNat 41420373129899, Int.negSucc 32414921427825, Int.ofNat 15392229306840, Int.ofNat 3194140047367, Int.negSucc 18276278946615, Int.ofNat 23690778830934, Int.negSucc 20164800910344,
    Int.ofNat 8710947135149, Int.ofNat 3080190511037, Int.negSucc 11484009663917, Int.ofNat 12328566119705, Int.negSucc 7229424619094, Int.ofNat 252721767843, Int.ofNat 5568780098798, Int.negSucc 5955609110449,
    Int.ofNat 3966963632867, Int.ofNat 334308229407, Int.negSucc 2445741170685, Int.ofNat 2466321755181, Int.negSucc 1148294744715, Int.negSucc 775690372390, Int.ofNat 845515562461, Int.negSucc 756996421951,
    Int.negSucc 373720815061, Int.ofNat 305819417003, Int.negSucc 503994442525, Int.ofNat 159163845589, Int.ofNat 269403432512, Int.ofNat 189333511155, Int.ofNat 906246535849, Int.negSucc 510275948313,
    Int.negSucc 25062919672, Int.ofNat 298724180331, Int.negSucc 1294368617400, Int.ofNat 86426195136, Int.ofNat 647753504825, Int.negSucc 695733921224, Int.negSucc 390542885411, Int.ofNat 1071983009622,
    Int.ofNat 977131921776, Int.negSucc 1304551445718, Int.negSucc 913335623158, Int.ofNat 1085779212591, Int.ofNat 199413907158, Int.negSucc 824379661841, Int.negSucc 841172050463, Int.negSucc 588362183966,
    Int.ofNat 386241358563, Int.ofNat 855029876851, Int.ofNat 643954952371, Int.ofNat 404416450074, Int.ofNat 173407406213, Int.ofNat 52914525461, Int.ofNat 16265013610, Int.ofNat 2063629714,
    Int.ofNat 484602358, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29860020900847, Int.ofNat 60020904999512, Int.negSucc 59493032670606, Int.ofNat 59223788447640, Int.negSucc 57494435507720, Int.ofNat 55081442898580, Int.negSucc 50173554724738, Int.ofNat 43443775672659,
    Int.negSucc 33477419856736, Int.ofNat 21318901363180, Int.negSucc 6734531730774, Int.negSucc 8368238939614, Int.ofNat 22512968043920, Int.negSucc 33297244774726, Int.ofNat 38327486337117, Int.negSucc 36756281911622,
    Int.ofNat 27566908345516, Int.negSucc 13966871143274, Int.negSucc 2408667078896, Int.ofNat 15107074335961, Int.negSucc 22768176263013, Int.ofNat 21095073053004, Int.negSucc 13523950731967, Int.ofNat 1574344111910,
    Int.ofNat 8349068250766, Int.negSucc 13259276086761, Int.ofNat 11676859701449, Int.negSucc 4822481811315, Int.negSucc 2271365667940, Int.ofNat 7442197612257, Int.negSucc 7106470966433, Int.ofNat 3820323910108,
    Int.ofNat 1130505682596, Int.negSucc 3891496354304, Int.ofNat 3998115375819, Int.negSucc 1661113959962, Int.negSucc 1096163379413, Int.ofNat 2217779778986, Int.negSucc 2258780776073, Int.negSucc 66388596493,
    Int.ofNat 953437025111, Int.negSucc 1935746824214, Int.ofNat 1238411244212, Int.ofNat 673115728748, Int.negSucc 1052867599521, Int.ofNat 1765149382952, Int.negSucc 416945321909, Int.negSucc 997770720548,
    Int.ofNat 1189256324545, Int.negSucc 636022655254, Int.negSucc 994526396048, Int.ofNat 423049655564, Int.ofNat 152758916932, Int.negSucc 730077083592, Int.ofNat 443195674308, Int.ofNat 1431938738895,
    Int.negSucc 722367448560, Int.negSucc 1047333485518, Int.ofNat 392140175922, Int.ofNat 221351012464, Int.ofNat 36422519866, Int.negSucc 724973206915, Int.negSucc 1180472109107, Int.ofNat 3086688906,
    Int.ofNat 746465237066, Int.ofNat 747341405933, Int.ofNat 583069346874, Int.ofNat 273523167003, Int.ofNat 95990210294, Int.ofNat 31270956856, Int.ofNat 4432058681, Int.ofNat 1090355307,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9357925909353, Int.negSucc 18057978751159, Int.ofNat 16088130953405, Int.negSucc 12804227040959, Int.ofNat 8125688568268, Int.negSucc 2282889334651, Int.negSucc 4837185922898, Int.ofNat 12433961574864,
    Int.negSucc 20536553690294, Int.ofNat 27495754693462, Int.negSucc 33308971942654, Int.ofNat 35625212678169, Int.negSucc 34977758246389, Int.ofNat 29211760493455, Int.negSucc 20452329904657, Int.ofNat 7955560091409,
    Int.ofNat 4120809173429, Int.negSucc 15141935851661, Int.ofNat 20715004100280, Int.negSucc 21101489446975, Int.ofNat 15043494872764, Int.negSucc 5774292863569, Int.negSucc 4185113619799, Int.ofNat 10864934874276,
    Int.negSucc 12329534081587, Int.ofNat 8652323585974, Int.negSucc 1891791296425, Int.negSucc 4193760847537, Int.ofNat 7387435803714, Int.negSucc 5886606058184, Int.ofNat 2255103338840, Int.ofNat 2484347072340,
    Int.negSucc 4069939842080, Int.ofNat 3564680255039, Int.negSucc 615800230626, Int.negSucc 2234250957438, Int.ofNat 2520947695161, Int.negSucc 2033198127051, Int.negSucc 1010551728899, Int.ofNat 2007350769126,
    Int.negSucc 2048557763910, Int.ofNat 679305867419, Int.ofNat 1507297364246, Int.negSucc 1690663312654, Int.ofNat 1196701494220, Int.ofNat 574346051646, Int.negSucc 1059331949102, Int.ofNat 686590929965,
    Int.ofNat 155312385399, Int.negSucc 1159878098577, Int.negSucc 591783831412, Int.ofNat 828838584936, Int.negSucc 74116107670, Int.negSucc 507697871210, Int.ofNat 920500918670, Int.ofNat 327485565093,
    Int.negSucc 424742669004, Int.negSucc 651032982250, Int.negSucc 253143575656, Int.ofNat 932845018768, Int.negSucc 323433723503, Int.negSucc 1511102063146, Int.negSucc 420772678446, Int.ofNat 416227676146,
    Int.ofNat 758479401828, Int.ofNat 776516603679, Int.ofNat 403585619645, Int.ofNat 165215083270, Int.ofNat 57122618801, Int.ofNat 9108619811, Int.ofNat 2345915964, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13416253119505, Int.negSucc 27305116639348, Int.ofNat 27956514550617, Int.negSucc 29400529457015, Int.ofNat 30688506513788, Int.negSucc 32285444811258, Int.ofNat 33032255583800, Int.negSucc 33279101602969,
    Int.ofNat 31732952549541, Int.negSucc 28814309683729, Int.ofNat 23398275622982, Int.negSucc 16388191943719, Int.ofNat 7304369136958, Int.ofNat 2040720963904, Int.negSucc 11299030354686, Int.ofNat 17940505012376,
    Int.negSucc 21613117337256, Int.ofNat 20335344241730, Int.negSucc 15439599301469, Int.ofNat 6863576413206, Int.ofNat 1785860879816, Int.negSucc 9368154946529, Int.ofNat 12429652841932, Int.negSucc 11417048573367,
    Int.ofNat 6384664407166, Int.ofNat 41003794404, Int.negSucc 4824417833683, Int.ofNat 7197242810904, Int.negSucc 4987506119975, Int.ofNat 2052042478895, Int.ofNat 2109985830178, Int.negSucc 3258124484400,
    Int.ofNat 2637203311709, Int.negSucc 677674544057, Int.negSucc 1702130147115, Int.ofNat 1518580387946, Int.negSucc 1122032244016, Int.negSucc 870826967305, Int.ofNat 1395334498205, Int.negSucc 1126613776993,
    Int.negSucc 29251897210, Int.ofNat 948671713095, Int.negSucc 760150077028, Int.ofNat 564994550936, Int.ofNat 615752627065, Int.ofNat 77655561733, Int.negSucc 287994501542, Int.negSucc 196531122356,
    Int.negSucc 96337270309, Int.negSucc 1137204348742, Int.ofNat 372796775346, Int.ofNat 755764723537, Int.negSucc 734579770920, Int.negSucc 85932526853, Int.ofNat 954669029305, Int.ofNat 642226265233,
    Int.negSucc 1348793935249, Int.negSucc 969795593712, Int.ofNat 1387700438267, Int.ofNat 139656050890, Int.negSucc 1371071897591, Int.negSucc 732471978563, Int.negSucc 137089907874, Int.ofNat 632398700018,
    Int.ofNat 943387559559, Int.ofNat 554316973527, Int.ofNat 269533575658, Int.ofNat 99101587537, Int.ofNat 17925042621, Int.ofNat 4829826986, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11668678450410, Int.ofNat 23017553550509, Int.negSucc 22391943767507, Int.ofNat 21017128185247, Int.negSucc 19220455564383, Int.ofNat 16404020037569, Int.negSucc 13062256979364, Int.ofNat 8463403770864,
    Int.negSucc 3525465845777, Int.negSucc 2541942224515, Int.ofNat 8119455917157, Int.negSucc 14032159910465, Int.ofNat 17880585875480, Int.negSucc 20771070354560, Int.ofNat 19955444821253, Int.negSucc 17434129618965,
    Int.ofNat 11050637739665, Int.negSucc 4158558185231, Int.negSucc 4123447592270, Int.ofNat 9929206476741, Int.negSucc 13437784354972, Int.ofNat 12719050868418, Int.negSucc 8532610612664, Int.ofNat 2709133694747,
    Int.ofNat 3779607792252, Int.negSucc 7011214245599, Int.ofNat 8213479249789, Int.negSucc 5089658951309, Int.ofNat 1493179687759, Int.ofNat 2473988346374, Int.negSucc 4125505370148, Int.ofNat 3441937543130,
    Int.negSucc 1559537693648, Int.negSucc 928820262472, Int.ofNat 1781517278789, Int.negSucc 1859767989274, Int.ofNat 341707632366, Int.ofNat 355022719941, Int.negSucc 1398093623570, Int.ofNat 874260324233,
    Int.negSucc 293748944417, Int.ofNat 15152811955, Int.ofNat 1314873905009, Int.negSucc 668987864223, Int.ofNat 828106390601, Int.negSucc 115582355125, Int.negSucc 1322340153008, Int.ofNat 884987999069,
    Int.negSucc 534046396657, Int.negSucc 817172925725, Int.ofNat 716383740352, Int.ofNat 49407423196, Int.negSucc 617677498026, Int.ofNat 614861698037, Int.ofNat 1404856636139, Int.negSucc 1197669327012,
    Int.negSucc 1411242949894, Int.ofNat 1099088205365, Int.ofNat 341093286814, Int.negSucc 708093561519, Int.negSucc 783387018771, Int.negSucc 828010404338, Int.ofNat 354187472347, Int.ofNat 1022034831330,
    Int.ofNat 703410086443, Int.ofNat 416152755585, Int.ofNat 163171329207, Int.ofNat 33798062480, Int.ofNat 9521658916, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2571956736717, Int.ofNat 4815919586145, Int.negSucc 6193297886161, Int.ofNat 6855712071249, Int.negSucc 9158380230634, Int.ofNat 10535809021743, Int.negSucc 13340528824113, Int.ofNat 14789308883589,
    Int.negSucc 17202494866839, Int.ofNat 17610397203758, Int.negSucc 18295157358811, Int.ofNat 16357270457017, Int.negSucc 14117028949268, Int.ofNat 9273874756359, Int.negSucc 4273986161662, Int.negSucc 2013593238991,
    Int.ofNat 7245846399394, Int.negSucc 11326947781456, Int.ofNat 12910362742367, Int.negSucc 11481057092417, Int.ofNat 7834408920606, Int.negSucc 1986243670073, Int.negSucc 3224182835128, Int.ofNat 7609294962679,
    Int.negSucc 8477773020366, Int.ofNat 7022319535577, Int.negSucc 2837008670292, Int.negSucc 1321528919732, Int.ofNat 4653826379050, Int.negSucc 5156021609710, Int.ofNat 3666209323430, Int.negSucc 574869845430,
    Int.negSucc 2185159487835, Int.ofNat 3091028894066, Int.negSucc 2916282897812, Int.ofNat 185536613716, Int.ofNat 1076857989956, Int.negSucc 2685593144950, Int.ofNat 2059587967334, Int.negSucc 187758827369,
    Int.negSucc 814742498984, Int.ofNat 2458398117703, Int.negSucc 1481017773315, Int.ofNat 212395704975, Int.ofNat 1073131326225, Int.negSucc 1683392131188, Int.ofNat 577160568583, Int.ofNat 364289145706,
    Int.negSucc 1385371069804, Int.negSucc 210185590538, Int.ofNat 993117630934, Int.negSucc 170903494979, Int.negSucc 339016425643, Int.ofNat 1287134737328, Int.negSucc 313135743643, Int.negSucc 1151044760443,
    Int.ofNat 176479300887, Int.ofNat 49859524948, Int.ofNat 290974447205, Int.negSucc 514388940446, Int.negSucc 1479273205419, Int.negSucc 37766197670, Int.ofNat 940486663777, Int.ofNat 814805364109,
    Int.ofNat 606700382706, Int.ofNat 254682829769, Int.ofNat 61092612027, Int.ofNat 17985355730, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7756936594455, Int.negSucc 15890630692653, Int.ofNat 15506481994135, Int.negSucc 15796127336556, Int.ofNat 15222655917560, Int.negSucc 15094173010735, Int.ofNat 13929098331124, Int.negSucc 12886009565417,
    Int.ofNat 10661762361618, Int.negSucc 8294306111136, Int.ofNat 4835245360511, Int.negSucc 1285947029026, Int.negSucc 2783924552318, Int.ofNat 6353905778452, Int.negSucc 9364660663020, Int.ofNat 10925661263375,
    Int.negSucc 10887230524047, Int.ofNat 8924829980026, Int.negSucc 5405875783191, Int.ofNat 963943565444, Int.ofNat 3436040792128, Int.negSucc 6498355919328, Int.ofNat 7770469017400, Int.negSucc 6261069965950,
    Int.ofNat 3537160047202, Int.ofNat 788851865891, Int.negSucc 3382076298278, Int.ofNat 5260270083178, Int.negSucc 3897548054132, Int.ofNat 1606761912900, Int.ofNat 1250337434235, Int.negSucc 3516902455536,
    Int.ofNat 2835563509171, Int.negSucc 1995880232225, Int.negSucc 1209973414375, Int.ofNat 2368876245252, Int.negSucc 2734550824018, Int.ofNat 1533321199818, Int.ofNat 913732386730, Int.negSucc 1874145752308,
    Int.ofNat 2253871681933, Int.negSucc 738882390083, Int.negSucc 566473049893, Int.ofNat 1544559883558, Int.negSucc 826334693915, Int.negSucc 445923947018, Int.ofNat 265371101188, Int.negSucc 675532711259,
    Int.negSucc 940964104352, Int.ofNat 993514957365, Int.ofNat 732523521635, Int.negSucc 932027054231, Int.ofNat 432842857604, Int.ofNat 595986143513, Int.negSucc 217883161135, Int.negSucc 858182188953,
    Int.negSucc 686143391779, Int.ofNat 1231759119071, Int.negSucc 22401472572, Int.negSucc 1861272663322, Int.negSucc 443276132163, Int.ofNat 637381883925, Int.ofNat 843535136116, Int.ofNat 832309322997,
    Int.ofNat 376182748359, Int.ofNat 105918410281, Int.ofNat 32568076593, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3076253301566, Int.ofNat 5658008374875, Int.negSucc 5532643472051, Int.ofNat 4398240463896, Int.negSucc 3636564481380, Int.ofNat 1832783022805, Int.negSucc 457822568962, Int.negSucc 1926546401395,
    Int.ofNat 3689728706148, Int.negSucc 6256129215640, Int.ofNat 7810397329795, Int.negSucc 9728488229585, Int.ofNat 10126816000867, Int.negSucc 10335652758468, Int.ofNat 8756806185422, Int.negSucc 6684467613462,
    Int.ofNat 3351640689399, Int.ofNat 159983067426, Int.negSucc 3364014920231, Int.ofNat 6015806284880, Int.negSucc 6500236061580, Int.ofNat 6323229669062, Int.negSucc 3404828694245, Int.ofNat 1178268340493,
    Int.ofNat 2340334560775, Int.negSucc 3449054610758, Int.ofNat 3912653265584, Int.negSucc 2428248202439, Int.ofNat 25677139512, Int.ofNat 1408215859764, Int.negSucc 2873015042786, Int.ofNat 1583148853782,
    Int.negSucc 602378774059, Int.negSucc 1420589402167, Int.ofNat 2005436634443, Int.negSucc 1634691821278, Int.ofNat 376802055119, Int.ofNat 937765791518, Int.negSucc 1383005824545, Int.ofNat 1247558421619,
    Int.ofNat 126059903398, Int.negSucc 55355812383, Int.ofNat 595523510486, Int.negSucc 98483124979, Int.negSucc 587819214130, Int.negSucc 803682122985, Int.ofNat 397314187491, Int.negSucc 579407420520,
    Int.negSucc 53208183535, Int.ofNat 1058547151678, Int.negSucc 496661810592, Int.negSucc 358966506453, Int.ofNat 765884200940, Int.ofNat 844753496026, Int.negSucc 1366081629442, Int.negSucc 1502095669265,
    Int.ofNat 1678884480041, Int.ofNat 443640543111, Int.negSucc 1775551211814, Int.negSucc 719566232178, Int.ofNat 90715009349, Int.ofNat 747611919868, Int.ofNat 1068796199166, Int.ofNat 524482471791,
    Int.ofNat 176214332788, Int.ofNat 56565606715, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 4133898549733, Int.ofNat 7788331555145, Int.negSucc 8601218551761, Int.ofNat 8441875868643, Int.negSucc 9460656728762, Int.ofNat 9466462147917, Int.negSucc 10398796172576, Int.ofNat 10259934309964,
    Int.negSucc 10641746806535, Int.ofNat 9932844297691, Int.negSucc 9228816780072, Int.ofNat 7595035300138, Int.negSucc 5495438442333, Int.ofNat 3018231084526, Int.ofNat 119001185778, Int.negSucc 2572911342077,
    Int.ofNat 5491179545429, Int.negSucc 6433636102592, Int.ofNat 7517398065995, Int.negSucc 5917021515391, Int.ofNat 4580278495850, Int.negSucc 1274965495204, Int.negSucc 1004288435655, Int.ofNat 3351439191170,
    Int.negSucc 4124522961934, Int.ofNat 3535466148609, Int.negSucc 2198094758297, Int.negSucc 97881004836, Int.ofNat 1383414049258, Int.negSucc 2387679840102, Int.ofNat 1703619738070, Int.negSucc 853023879856,
    Int.negSucc 743208078835, Int.ofNat 1140821402458, Int.negSucc 1633696096566, Int.ofNat 716111899398, Int.negSucc 34973560549, Int.negSucc 344249530944, Int.ofNat 1364626914803, Int.negSucc 490289077187,
    Int.ofNat 1060273655604, Int.negSucc 312304333023, Int.negSucc 672484057007, Int.ofNat 531052903896, Int.negSucc 1480290100187, Int.ofNat 447664944415, Int.ofNat 455553652317, Int.negSucc 1064927580057,
    Int.ofNat 378392730775, Int.ofNat 626433175949, Int.negSucc 336609051926, Int.ofNat 28852739441, Int.ofNat 1341120854400, Int.negSucc 1024943858744, Int.negSucc 1899718662613, Int.ofNat 1392378098878,
    Int.ofNat 582117087853, Int.negSucc 1155337279154, Int.negSucc 731228347347, Int.negSucc 654768482749, Int.ofNat 505691391902, Int.ofNat 1273893348666, Int.ofNat 687598783348, Int.ofNat 281436770836,
    Int.ofNat 94276011191, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4146504476650, Int.negSucc 8136434435948, Int.ofNat 8037125191951, Int.negSucc 7568417278484, Int.ofNat 7176911837134, Int.negSucc 6262157040751, Int.ofNat 5483045355446, Int.negSucc 3980208496501,
    Int.ofNat 2751383193749, Int.negSucc 648219759629, Int.negSucc 905521672582, Int.ofNat 3308022291069, Int.negSucc 4721772187254, Int.ofNat 6702456686665, Int.negSucc 7190555947703, Int.ofNat 7804973251777,
    Int.negSucc 6664306211783, Int.ofNat 5393745984005, Int.negSucc 2748262083945, Int.ofNat 286334221123, Int.ofNat 2455845506026, Int.negSucc 4202149528060, Int.ofNat 5105113379524, Int.negSucc 4504389159526,
    Int.ofNat 2989802282722, Int.negSucc 646402208200, Int.negSucc 1508889419596, Int.ofNat 2897931341835, Int.negSucc 3401574888242, Int.ofNat 2057075899454, Int.negSucc 1007352408528, Int.negSucc 1533496247109,
    Int.ofNat 1964067902975, Int.negSucc 2660715982420, Int.ofNat 1677718682760, Int.ofNat 122629952073, Int.negSucc 815037134955, Int.ofNat 2558874902341, Int.negSucc 1681676706620, Int.ofNat 1014112362772,
    Int.ofNat 264323770192, Int.negSucc 1779578970608, Int.ofNat 1485791870816, Int.negSucc 900954547777, Int.negSucc 620601722925, Int.ofNat 898388165897, Int.negSucc 955778250805, Int.negSucc 621575272621,
    Int.ofNat 1368852996749, Int.ofNat 483459322504, Int.negSucc 994855575148, Int.ofNat 969637515513, Int.negSucc 93630342613, Int.negSucc 1569960308359, Int.ofNat 499641501321, Int.ofNat 201234550711,
    Int.negSucc 134346614394, Int.negSucc 416907253992, Int.negSucc 1474974971665, Int.ofNat 135485955272, Int.ofNat 1388879233046, Int.ofNat 842662557788, Int.ofNat 431673862936, Int.ofNat 150841617907,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1088088433236, Int.negSucc 2167780250213, Int.ofNat 2501487204199, Int.negSucc 2807149657434, Int.ofNat 3431315671831, Int.negSucc 3984563896458, Int.ofNat 4791544766067, Int.negSucc 5429958668597,
    Int.ofNat 6194975764610, Int.negSucc 6617924419859, Int.ofNat 6985863744788, Int.negSucc 6776090351828, Int.ofNat 6359056429633, Int.negSucc 5152630086950, Int.ofNat 3798587682985, Int.negSucc 1621189211651,
    Int.negSucc 232861735045, Int.ofNat 2655917196785, Int.negSucc 3896317278078, Int.ofNat 5287442945373, Int.negSucc 4749609705677, Int.ofNat 4177610861833, Int.negSucc 1889879680013, Int.negSucc 119477769269,
    Int.ofNat 2276530286775, Int.negSucc 3819760316169, Int.ofNat 3498889085234, Int.negSucc 3194947444979, Int.ofNat 360020250035, Int.ofNat 861576189573, Int.negSucc 3193791153057, Int.ofNat 3211149228254,
    Int.negSucc 2359131720644, Int.ofNat 964108590576, Int.ofNat 1645105932451, Int.negSucc 2251083172221, Int.ofNat 2850426521966, Int.negSucc 1473857113961, Int.negSucc 193954017997, Int.ofNat 1534496543643,
    Int.negSucc 1837830985680, Int.ofNat 1014945884575, Int.ofNat 98989439776, Int.negSucc 1456544664494, Int.ofNat 196134762122, Int.ofNat 110494481681, Int.negSucc 861562015305, Int.ofNat 990543175387,
    Int.ofNat 1297467435481, Int.negSucc 1393597965182, Int.ofNat 103861654280, Int.ofNat 725404131458, Int.negSucc 640925677660, Int.negSucc 524858803760, Int.negSucc 642002155816, Int.ofNat 964758668139,
    Int.ofNat 157440047631, Int.negSucc 2181225674652, Int.negSucc 295206348721, Int.ofNat 1346480116726, Int.ofNat 956180980385, Int.ofNat 636084722577, Int.ofNat 231781022637, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2737927015315, Int.ofNat 5572671437649, Int.negSucc 5451679669973, Int.ofNat 5538638219423, Int.negSucc 5309661255646, Int.ofNat 5335907360542, Int.negSucc 4852967821860, Int.ofNat 4721262549134,
    Int.negSucc 3810711606072, Int.ofNat 3428325457294, Int.negSucc 1975347502111, Int.ofNat 1351626566804, Int.ofNat 555913541912, Int.negSucc 1192182643689, Int.ofNat 3126473286686, Int.negSucc 3300237914550,
    Int.ofNat 4526390371934, Int.negSucc 3747973388134, Int.ofNat 3602071964238, Int.negSucc 1893249754794, Int.ofNat 422627229576, Int.ofNat 1247136307448, Int.negSucc 2957677030484, Int.ofNat 3077101048734,
    Int.negSucc 3610945610308, Int.ofNat 1613374666217, Int.negSucc 719708053027, Int.negSucc 1807919946147, Int.ofNat 2650258146357, Int.negSucc 3159248790374, Int.ofNat 2470350309289, Int.negSucc 605825224449,
    Int.negSucc 848493981235, Int.ofNat 2386549868085, Int.negSucc 2392830652745, Int.ofNat 1721783670564, Int.negSucc 65145036473, Int.negSucc 786489030453, Int.ofNat 1655028060240, Int.negSucc 827255066720,
    Int.negSucc 189779880402, Int.ofNat 116146478123, Int.negSucc 979232023509, Int.negSucc 775647558194, Int.ofNat 870164138233, Int.negSucc 73064094581, Int.negSucc 137715707344, Int.ofNat 1276645807805,
    Int.negSucc 765152650446, Int.negSucc 473517525495, Int.ofNat 775958076163, Int.ofNat 351971496592, Int.negSucc 1098991871501, Int.negSucc 1623166397369, Int.ofNat 1740098062201, Int.ofNat 792790165442,
    Int.negSucc 2566865983604, Int.negSucc 673280776635, Int.ofNat 1085331950395, Int.ofNat 987861480205, Int.ofNat 900724013767, Int.ofNat 342152938179, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1151085333611, Int.negSucc 1475490408190, Int.ofNat 2134488417124, Int.negSucc 1123612687558, Int.ofNat 1619353366917, Int.negSucc 409847507704, Int.ofNat 743298383433, Int.ofNat 639990919336,
    Int.negSucc 442407915903, Int.ofNat 1881355670054, Int.negSucc 1730265864916, Int.ofNat 2969067737500, Int.negSucc 2699107166339, Int.ofNat 3367040793982, Int.negSucc 2801681267877, Int.ofNat 2571150328787,
    Int.negSucc 1694745699498, Int.ofNat 569890262868, Int.ofNat 281148427017, Int.negSucc 1737212965904, Int.ofNat 1917302136448, Int.negSucc 2770934801791, Int.ofNat 1824629581875, Int.negSucc 1523620537266,
    Int.negSucc 127536205762, Int.ofNat 1013709339698, Int.negSucc 2094893636151, Int.ofNat 2236270158920, Int.negSucc 1875419932039, Int.ofNat 780583211893, Int.ofNat 284610512011, Int.negSucc 1323235086475,
    Int.ofNat 1688925098776, Int.negSucc 1167310889307, Int.ofNat 978226592497, Int.ofNat 487943431745, Int.negSucc 79958089185, Int.ofNat 543615308481, Int.negSucc 332006301540, Int.negSucc 433636156691,
    Int.negSucc 878525061302, Int.ofNat 208823927233, Int.negSucc 782892620895, Int.ofNat 403180655990, Int.ofNat 868147932605, Int.negSucc 867215059616, Int.ofNat 395793531385, Int.ofNat 388342988274,
    Int.negSucc 209297197087, Int.negSucc 51497955108, Int.ofNat 797060061652, Int.negSucc 873284326225, Int.negSucc 2292618911816, Int.ofNat 1884494860315, Int.ofNat 1217104340926, Int.negSucc 2476420358848,
    Int.negSucc 865263431478, Int.ofNat 568800599667, Int.ofNat 898386673140, Int.ofNat 1226039020298, Int.ofNat 485379749510, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1006065335185, Int.negSucc 1649996511311, Int.ofNat 2117870248579, Int.negSucc 1883666702957, Int.ofNat 2403485304368, Int.negSucc 2287079035763, Int.ofNat 2766553083726, Int.negSucc 2717547382664,
    Int.ofNat 3021429065072, Int.negSucc 2945211892536, Int.ofNat 2913351071037, Int.negSucc 2692158314801, Int.ofNat 2203143862966, Int.negSucc 1762032392981, Int.ofNat 844357072555, Int.negSucc 252002911157,
    Int.negSucc 815575217166, Int.ofNat 1284751344019, Int.negSucc 2015463334994, Int.ofNat 1978260791673, Int.negSucc 1975348012585, Int.ofNat 1236489405437, Int.negSucc 627292608843, Int.negSucc 531136217892,
    Int.ofNat 989093232133, Int.negSucc 1904059268117, Int.ofNat 1463338635499, Int.negSucc 1631178399707, Int.ofNat 519208182940, Int.ofNat 12959388184, Int.negSucc 588985811036, Int.ofNat 1470581548421,
    Int.negSucc 749790089435, Int.ofNat 1583315621122, Int.negSucc 356355308335, Int.ofNat 415456643958, Int.ofNat 8511269409, Int.negSucc 1157877655434, Int.ofNat 590751673890, Int.negSucc 1476437179110,
    Int.ofNat 564253411720, Int.ofNat 218523796630, Int.negSucc 780904646917, Int.ofNat 898847207384, Int.negSucc 430469526124, Int.negSucc 508396810376, Int.ofNat 1065535877602, Int.ofNat 738815475949,
    Int.negSucc 1202131818938, Int.ofNat 429540161591, Int.ofNat 36562713341, Int.negSucc 2319603802743, Int.ofNat 1343937359730, Int.ofNat 1197278496836, Int.negSucc 1874027123880, Int.negSucc 758740619970,
    Int.negSucc 196663155103, Int.ofNat 660141509323, Int.ofNat 1604561406390, Int.ofNat 661881476605, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1647201520174, Int.ofNat 3400861383974, Int.negSucc 3244104915722, Int.ofNat 3294520703968, Int.negSucc 3060059336929, Int.ofNat 3019289600737, Int.negSucc 2652637787937, Int.ofNat 2470075746911,
    Int.negSucc 1911283983699, Int.ofNat 1549395293973, Int.negSucc 777756090468, Int.ofNat 255606479792, Int.ofNat 645215331974, Int.negSucc 1210407820192, Int.ofNat 1997439672007, Int.negSucc 2394328400398,
    Int.ofNat 2687001946078, Int.negSucc 2711740703397, Int.ofNat 2159572379298, Int.negSucc 1808728020984, Int.ofNat 386701243112, Int.ofNat 2837277624, Int.negSucc 1763766898794, Int.ofNat 1667687156166,
    Int.negSucc 2812961531574, Int.ofNat 2019900035959, Int.negSucc 1773223587239, Int.ofNat 800542259113, Int.ofNat 721194299979, Int.negSucc 946646160760, Int.ofNat 2563494383705, Int.negSucc 1690334426297,
    Int.ofNat 1961799576430, Int.negSucc 741714092020, Int.negSucc 544883373802, Int.ofNat 973753923033, Int.negSucc 2097489035971, Int.ofNat 1345949486837, Int.negSucc 759191786018, Int.negSucc 418280370700,
    Int.ofNat 1007291358896, Int.negSucc 1302457678100, Int.negSucc 37119611030, Int.ofNat 754610526620, Int.negSucc 543951143674, Int.ofNat 646006752156, Int.ofNat 1613428060140, Int.negSucc 1846839772746,
    Int.negSucc 462731049969, Int.ofNat 1091430288634, Int.negSucc 1699493301873, Int.ofNat 372468186341, Int.ofNat 656011295450, Int.negSucc 881389022156, Int.negSucc 307589617384, Int.negSucc 1150036330701,
    Int.ofNat 268338725085, Int.ofNat 2019471021206, Int.ofNat 867800158216, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3603949249, Int.ofNat 490204995011, Int.negSucc 143286614954, Int.ofNat 770601458188, Int.negSucc 588603115613, Int.ofNat 1308542874671, Int.negSucc 1296453810480, Int.ofNat 2032106643821,
    Int.negSucc 2170847332431, Int.ofNat 2777901732912, Int.negSucc 3006530388029, Int.ofNat 3260442915604, Int.negSucc 3472606263617, Int.ofNat 3105256621458, Int.negSucc 3183547443717, Int.ofNat 2004969560269,
    Int.negSucc 1903647301066, Int.ofNat 2601908925, Int.ofNat 159224477733, Int.negSucc 2242848848760, Int.ofNat 2180534282763, Int.negSucc 3525738145642, Int.ofNat 2982577365685, Int.negSucc 2774233943398,
    Int.ofNat 1847243188793, Int.negSucc 120870719105, Int.negSucc 600756694247, Int.ofNat 2608101381087, Int.negSucc 2426541515749, Int.ofNat 3044587664291, Int.negSucc 1895135463725, Int.ofNat 697195591741,
    Int.ofNat 525630898842, Int.negSucc 1887825669875, Int.ofNat 2026790002447, Int.negSucc 1696592038790, Int.ofNat 589000058569, Int.ofNat 432181370126, Int.negSucc 1532995008629, Int.ofNat 607150221450,
    Int.negSucc 496014271356, Int.negSucc 911030455758, Int.ofNat 1487999383575, Int.ofNat 352023459559, Int.negSucc 541623044873, Int.ofNat 1694404941035, Int.negSucc 1506151826632, Int.negSucc 1225083823092,
    Int.ofNat 1644855764217, Int.negSucc 787373111114, Int.negSucc 561954987902, Int.negSucc 266666109126, Int.ofNat 237836621349, Int.ofNat 437130677759, Int.negSucc 2176949177441, Int.negSucc 251076525893,
    Int.ofNat 2444692888843, Int.ofNat 1094182808185, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 1681990257915, Int.negSucc 3699661159983, Int.ofNat 3353901763934, Int.negSucc 3724127785823, Int.ofNat 3290976169500, Int.negSucc 3704905039494, Int.ofNat 3079775355766, Int.negSucc 3509573688567,
    Int.ofNat 2576935400580, Int.negSucc 2963055161839, Int.ofNat 1636273381703, Int.negSucc 1909533661368, Int.ofNat 202666657028, Int.negSucc 329626168732, Int.negSucc 1552527600744, Int.ofNat 1513066406871,
    Int.negSucc 3124751026235, Int.ofNat 2998850783303, Int.negSucc 3745452414560, Int.ofNat 3319943172766, Int.negSucc 2772093442883, Int.ofNat 1990160142726, Int.negSucc 328616589592, Int.negSucc 511380290759,
    Int.ofNat 2296014109963, Int.negSucc 2591919988689, Int.ofNat 3218547159861, Int.negSucc 2527214058988, Int.ofNat 1607224809365, Int.negSucc 239964289803, Int.negSucc 1001715677990, Int.ofNat 1957906984442,
    Int.negSucc 1857155959199, Int.ofNat 1494727326630, Int.negSucc 387579420774, Int.negSucc 882230882895, Int.ofNat 625631174846, Int.negSucc 1369309186768, Int.negSucc 503651385749, Int.ofNat 812665995669,
    Int.negSucc 748957241501, Int.ofNat 1003539544778, Int.ofNat 1341468195326, Int.negSucc 1494595854265, Int.ofNat 920546494619, Int.negSucc 428246495983, Int.negSucc 1299961502988, Int.ofNat 1347297917909,
    Int.negSucc 117379738602, Int.negSucc 989232304730, Int.negSucc 1248162770784, Int.ofNat 1150661946131, Int.ofNat 1326701868218, Int.negSucc 3126368739299, Int.negSucc 840280057524, Int.ofNat 2846946749636,
    Int.ofNat 1326987660991, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 507112147851, Int.ofNat 174121077096, Int.negSucc 891606974602, Int.negSucc 66721104544, Int.negSucc 517833689953, Int.negSucc 549256852461, Int.ofNat 113661308528, Int.negSucc 1254138179827,
    Int.ofNat 976681021770, Int.negSucc 2102298864881, Int.ofNat 1961384932491, Int.negSucc 2909527832883, Int.ofNat 2826350545361, Int.negSucc 3368433715805, Int.ofNat 3200614928314, Int.negSucc 3113327999477,
    Int.ofNat 2701513326459, Int.negSucc 1915181707367, Int.ofNat 1199959951045, Int.ofNat 32418938727, Int.negSucc 869284837670, Int.ofNat 1945241257144, Int.negSucc 2452858758860, Int.ofNat 2725769683580,
    Int.negSucc 2423888156123, Int.ofNat 1794794298547, Int.negSucc 642400242724, Int.negSucc 98990336493, Int.ofNat 1407199679059, Int.negSucc 1227384051055, Int.ofNat 1660596501328, Int.negSucc 711088435161,
    Int.negSucc 80625480128, Int.ofNat 150356219007, Int.negSucc 1297402339899, Int.negSucc 311779182376, Int.negSucc 76988487795, Int.negSucc 986252349790, Int.ofNat 1236868567429, Int.ofNat 291104546946,
    Int.negSucc 251853352091, Int.ofNat 1507252187984, Int.negSucc 1421734957268, Int.negSucc 49649114051, Int.ofNat 584803560097, Int.negSucc 635191051796, Int.ofNat 379089761080, Int.negSucc 102352244939,
    Int.negSucc 666230717116, Int.negSucc 1909193439676, Int.ofNat 1562861288681, Int.ofNat 2150410353373, Int.negSucc 3840543401211, Int.negSucc 1417177550490, Int.ofNat 3189721403249, Int.ofNat 1548152271156,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1228463438660, Int.ofNat 2273587473749, Int.negSucc 2493798124660, Int.ofNat 2356915208271, Int.negSucc 2585622835761, Int.ofNat 2482557023358, Int.negSucc 2674255242358, Int.ofNat 2564886530560,
    Int.negSucc 2660800890683, Int.ofNat 2475376619158, Int.negSucc 2416235726614, Int.ofNat 2066688412914, Int.negSucc 1820426984638, Int.ofNat 1237840247941, Int.negSucc 839415910648, Int.ofNat 41391893896,
    Int.ofNat 378787114851, Int.negSucc 1215755836989, Int.ofNat 1462221812658, Int.negSucc 1992922918242, Int.ofNat 1934791352997, Int.negSucc 1782499448387, Int.ofNat 1536547759861, Int.negSucc 585028569218,
    Int.ofNat 553223160948, Int.ofNat 789752954264, Int.negSucc 264734409203, Int.ofNat 1170538607326, Int.negSucc 402193048887, Int.ofNat 240615639604, Int.negSucc 253623286905, Int.negSucc 739189385094,
    Int.negSucc 585187430499, Int.negSucc 294022613240, Int.negSucc 1028793134806, Int.ofNat 837001706387, Int.negSucc 281056352479, Int.ofNat 390112976747, Int.ofNat 1105976575335, Int.negSucc 1075531181013,
    Int.ofNat 751342810733, Int.negSucc 445086628914, Int.negSucc 397783865182, Int.ofNat 780183834115, Int.ofNat 267786320375, Int.negSucc 646418632895, Int.negSucc 791887269053, Int.ofNat 295105042231,
    Int.negSucc 1976272011456, Int.ofNat 1322543080511, Int.ofNat 2698125341492, Int.negSucc 4190955623457, Int.negSucc 1891068828612, Int.ofNat 3438601559010, Int.ofNat 1737721937012, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 670678582436, Int.negSucc 1793929758201, Int.ofNat 1300737784939, Int.negSucc 1728411632968, Int.ofNat 1170269482657, Int.negSucc 1578417477188, Int.ofNat 928442098951, Int.negSucc 1312724374514,
    Int.ofNat 554827517519, Int.negSucc 903107192305, Int.ofNat 54885142553, Int.negSucc 348968520028, Int.negSucc 508784045795, Int.ofNat 294581033305, Int.negSucc 996339024108, Int.ofNat 903111674263,
    Int.negSucc 1214744330496, Int.ofNat 1310048887528, Int.negSucc 1016085950135, Int.ofNat 1386195382313, Int.negSucc 448816221216, Int.ofNat 1131140302207, Int.ofNat 160903223799, Int.ofNat 679462935378,
    Int.ofNat 378362760227, Int.ofNat 164944706210, Int.ofNat 91589242656, Int.negSucc 412653905709, Int.negSucc 211559950289, Int.negSucc 1027270693219, Int.ofNat 72908553683, Int.negSucc 1255554208633,
    Int.ofNat 649057515069, Int.negSucc 516323543808, Int.ofNat 387921404561, Int.ofNat 732257965475, Int.negSucc 702690884012, Int.ofNat 870644891268, Int.negSucc 726304683193, Int.negSucc 116723254105,
    Int.ofNat 511040568845, Int.ofNat 156859397770, Int.ofNat 26029748878, Int.ofNat 704825344010, Int.negSucc 1054771239051, Int.negSucc 1837410368522, Int.ofNat 1470884443680, Int.negSucc 1402904152579,
    Int.ofNat 477473276672, Int.ofNat 2827820588930, Int.negSucc 4109975860315, Int.negSucc 2182723602335, Int.ofNat 3566904159473, Int.ofNat 1876739691973, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 495999846496, Int.ofNat 322739432773, Int.negSucc 941142132368, Int.ofNat 257351549164, Int.negSucc 784689748419, Int.ofNat 128115272877, Int.negSucc 514004834115, Int.negSucc 57769417945,
    Int.negSucc 124683909416, Int.negSucc 280849548840, Int.ofNat 369212948569, Int.negSucc 504431757883, Int.ofNat 918958997326, Int.negSucc 677737289384, Int.ofNat 1430225469030, Int.negSucc 752722958686,
    Int.ofNat 1767575789080, Int.negSucc 710484315927, Int.ofNat 1782624977588, Int.negSucc 575439710230, Int.ofNat 1366717029413, Int.negSucc 387852061200, Int.ofNat 522278959207, Int.negSucc 141983101560,
    Int.negSucc 556971641487, Int.ofNat 219916792557, Int.negSucc 1436286618423, Int.ofNat 650897310698, Int.negSucc 1552229789858, Int.ofNat 801615403967, Int.negSucc 661974972986, Int.ofNat 247634548245,
    Int.ofNat 568041024044, Int.negSucc 697517312771, Int.ofNat 825484007336, Int.negSucc 780542203516, Int.negSucc 63726945460, Int.ofNat 336910219620, Int.negSucc 171895102719, Int.ofNat 536524790308,
    Int.ofNat 1116400913555, Int.negSucc 1083176027922, Int.ofNat 262367664217, Int.negSucc 522865328133, Int.negSucc 2685815651731, Int.ofNat 2320469342053, Int.negSucc 389573618822, Int.negSucc 738220349322,
    Int.ofNat 2512152128801, Int.negSucc 3608386965011, Int.negSucc 2243232198317, Int.ofNat 3560359639974, Int.ofNat 1950337326952, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 152704486903, Int.ofNat 821399999191, Int.negSucc 346743992196, Int.ofNat 960672437881, Int.negSucc 468117318232, Int.ofNat 1227010527847, Int.negSucc 659680555942, Int.ofNat 1588971565055,
    Int.negSucc 899087942121, Int.ofNat 1984165056241, Int.negSucc 1144855879171, Int.ofNat 2308795393194, Int.negSucc 1332146319666, Int.ofNat 2419341192526, Int.negSucc 1376531005582, Int.ofNat 2161179969734,
    Int.negSucc 1191938709134, Int.ofNat 1435984778755, Int.negSucc 727339734995, Int.ofNat 301362973917, Int.negSucc 21272327970, Int.negSucc 942994964506, Int.ofNat 740953229884, Int.negSucc 1777813185124,
    Int.ofNat 1215840184742, Int.negSucc 1702913918327, Int.ofNat 1030912100548, Int.negSucc 681992154763, Int.ofNat 126234632385, Int.ofNat 529209904240, Int.negSucc 877911797702, Int.ofNat 789824951959,
    Int.negSucc 914530795495, Int.negSucc 95020584002, Int.ofNat 240372387557, Int.negSucc 554735122533, Int.ofNat 917322062187, Int.ofNat 736993532348, Int.negSucc 469191821514, Int.ofNat 1608322094176,
    Int.negSucc 1658142803288, Int.negSucc 900522013301, Int.ofNat 725277371880, Int.negSucc 2882678171456, Int.ofNat 2434852366992, Int.ofNat 706448587211, Int.negSucc 1983282311893, Int.ofNat 1845759670328,
    Int.negSucc 2773088229336, Int.negSucc 2065898879560, Int.ofNat 3419708889514, Int.ofNat 1950337326952, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1396581002467, Int.negSucc 1930945725748, Int.ofNat 2799304457350, Int.negSucc 1956761863203, Int.ofNat 2801498744348, Int.negSucc 1985209573524, Int.ofNat 2751747283654, Int.negSucc 1969841313805,
    Int.ofNat 2574651781273, Int.negSucc 1843980557771, Int.ofNat 2181688523721, Int.negSucc 1532798880206, Int.ofNat 1503228859312, Int.negSucc 981126908801, Int.ofNat 541490652990, Int.negSucc 199267898774,
    Int.negSucc 568127928040, Int.ofNat 684512335045, Int.negSucc 1527360269257, Int.ofNat 1399726099345, Int.negSucc 1942244792549, Int.ofNat 1595513612355, Int.negSucc 1536901363774, Int.ofNat 1037124102720,
    Int.negSucc 456888440706, Int.negSucc 105471797712, Int.ofNat 590151356671, Int.negSucc 1108123144839, Int.ofNat 720387554001, Int.negSucc 1059034557777, Int.negSucc 183814990436, Int.ofNat 162042160803,
    Int.negSucc 867883285822, Int.ofNat 1168887728415, Int.ofNat 118360832910, Int.ofNat 255180136988, Int.ofNat 1836910690105, Int.negSucc 1702095873893, Int.ofNat 1077099547280, Int.negSucc 1150065588377,
    Int.negSucc 2166473802649, Int.ofNat 2051010108583, Int.negSucc 2304989169524, Int.ofNat 1714863783210, Int.ofNat 1525081495579, Int.negSucc 2922743591049, Int.ofNat 1010889315624, Int.negSucc 1745639627828,
    Int.negSucc 1687454262986, Int.ofNat 3160566049088, Int.ofNat 1876739691973, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 572046015295, Int.ofNat 1167851791549, Int.negSucc 1038198559417, Int.ofNat 911644990446, Int.negSucc 720152804234, Int.ofNat 403204287809, Int.negSucc 194619931691, Int.negSucc 334887549391,
    Int.ofNat 512239878266, Int.negSucc 1235172236120, Int.ofNat 1329341868025, Int.negSucc 2156808045604, Int.ofNat 2120105831755, Int.negSucc 2875118397448, Int.ofNat 2683149423544, Int.negSucc 3120251501238,
    Int.ofNat 2797805616046, Int.negSucc 2691956879134, Int.ofNat 2327180964494, Int.negSucc 1635874820245, Int.ofNat 1350965560370, Int.negSucc 376753354466, Int.ofNat 234200776595, Int.ofNat 388068033688,
    Int.negSucc 503057828062, Int.ofNat 182854348076, Int.negSucc 565617904851, Int.negSucc 576550003252, Int.negSucc 282869632229, Int.negSucc 519801359003, Int.negSucc 484665736937, Int.ofNat 1316281236415,
    Int.negSucc 1495526999555, Int.ofNat 3428195896528, Int.negSucc 2053791641401, Int.ofNat 2254859435133, Int.negSucc 216805669092, Int.negSucc 2811730114834, Int.ofNat 3225040634230, Int.negSucc 5572598692669,
    Int.ofNat 3549883783134, Int.negSucc 642131338455, Int.negSucc 1363510503479, Int.ofNat 4656667525877, Int.negSucc 4624146155187, Int.ofNat 855888407727, Int.negSucc 479139024088, Int.negSucc 2505272638339,
    Int.ofNat 2810582071537, Int.ofNat 1737721937012, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r0_e0_M : List (List Int) := c2_HH_5_r0_e0_p0 ++ c2_HH_5_r0_e0_p1 ++ c2_HH_5_r0_e0_p2 ++ c2_HH_5_r0_e0_p3 ++ c2_HH_5_r0_e0_p4 ++ c2_HH_5_r0_e0_p5 ++ c2_HH_5_r0_e0_p6
private def c2_HH_5_r0_e0 : List (List Int) × Nat := (c2_HH_5_r0_e0_M, 157587309486879523)
private def c2_HH_5_r0 : List (List (List Int) × Nat) := [c2_HH_5_r0_e0]

private def c2_HH_5_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1318468361377161346, Int.negSucc 2471349242087450685, Int.ofNat 2022058152306039967, Int.negSucc 1412791908507058957, Int.ofNat 796360775097122739, Int.negSucc 300796472086617640, Int.negSucc 7964041625213873, Int.ofNat 133750425156234611,
    Int.negSucc 130323712564810533, Int.ofNat 68085729645226036, Int.negSucc 4355189311677063, Int.negSucc 31529720252034826, Int.ofNat 36781408955479091, Int.negSucc 23702229296219350, Int.ofNat 6945125416708830, Int.ofNat 4361492962640170,
    Int.negSucc 8160736978120423, Int.ofNat 6872976680637923, Int.negSucc 3912064426414177, Int.ofNat 1509147808640791, Int.negSucc 299635419391927, Int.negSucc 42189135971169, Int.ofNat 34821917275578, Int.ofNat 9469553702845,
    Int.negSucc 12796296162380, Int.negSucc 748872759898, Int.ofNat 5379568585538, Int.negSucc 1737040880875, Int.negSucc 1709029601443, Int.ofNat 1299993932260, Int.ofNat 289967501424, Int.negSucc 582071992249,
    Int.ofNat 47362809875, Int.ofNat 542011810408, Int.negSucc 122816071176, Int.negSucc 110547268830, Int.ofNat 363992043372, Int.negSucc 113487761017, Int.negSucc 68383662942, Int.ofNat 73599435074,
    Int.negSucc 213300765479, Int.negSucc 21220593984, Int.negSucc 80538063436, Int.negSucc 183939808301, Int.ofNat 127190042308, Int.negSucc 5944786473, Int.negSucc 38046355926, Int.ofNat 260603914826,
    Int.ofNat 54853969798, Int.negSucc 84442849110, Int.ofNat 134896837630, Int.negSucc 33701128386, Int.negSucc 258978540711, Int.negSucc 10198150818, Int.ofNat 74367453014, Int.negSucc 148574056590,
    Int.negSucc 3691693996, Int.ofNat 250667941706, Int.ofNat 66749419159, Int.negSucc 155167560199, Int.negSucc 28523461718, Int.ofNat 113144502231, Int.negSucc 48299816757, Int.negSucc 220907099936,
    Int.negSucc 69811535027, Int.ofNat 181529824763, Int.ofNat 202331870017, Int.negSucc 842651476, Int.negSucc 204834114503, Int.negSucc 221896031169, Int.negSucc 90605478075, Int.ofNat 47637935711,
    Int.ofNat 121629156231, Int.ofNat 122653845324, Int.ofNat 87990196013, Int.ofNat 51419975018, Int.ofNat 24798172899, Int.ofNat 10590783858, Int.ofNat 3860004655, Int.ofNat 1287058257
],
  [
    Int.negSucc 2139612554892486048, Int.ofNat 3995521500670433386, Int.negSucc 3228148081206509988, Int.ofNat 2194753828635913552, Int.negSucc 1162335923186649731, Int.ofNat 351309039169974241, Int.ofNat 129885000338498881, Int.negSucc 296375014384556735,
    Int.ofNat 249327265641458631, Int.negSucc 115319187892239964, Int.negSucc 6394781063976776, Int.ofNat 68852192009053130, Int.negSucc 72687567501351418, Int.ofNat 43988083538115965, Int.negSucc 10868635689400216, Int.negSucc 10256475985416083,
    Int.ofNat 16572320704953482, Int.negSucc 13376471866499759, Int.ofNat 7376276793267736, Int.negSucc 2730533171812869, Int.ofNat 480409809939532, Int.ofNat 109324526464776, Int.negSucc 66982165086717, Int.negSucc 22278076975451,
    Int.ofNat 24802559955148, Int.ofNat 1814999308733, Int.negSucc 10515634542207, Int.ofNat 2235950734851, Int.ofNat 3877380395987, Int.negSucc 2650423794601, Int.negSucc 849674268622, Int.ofNat 1897991905032,
    Int.negSucc 380909446095, Int.negSucc 288851398475, Int.ofNat 538283580667, Int.ofNat 194694437978, Int.ofNat 142587978773, Int.negSucc 223596012769, Int.ofNat 200972260429, Int.ofNat 4318767066,
    Int.negSucc 570162310642, Int.ofNat 96510672244, Int.negSucc 142036468585, Int.negSucc 447941745271, Int.ofNat 268395989313, Int.ofNat 52305897071, Int.negSucc 113979417673, Int.ofNat 488786353919,
    Int.ofNat 152128230400, Int.negSucc 181490741655, Int.ofNat 266993667169, Int.negSucc 69349641407, Int.negSucc 513947185489, Int.negSucc 15479380136, Int.ofNat 120802778431, Int.negSucc 262616870573,
    Int.negSucc 5692559274, Int.ofNat 470664403252, Int.ofNat 154201107874, Int.negSucc 313669672278, Int.negSucc 54883862163, Int.ofNat 222623909203, Int.negSucc 106987399073, Int.negSucc 420691911162,
    Int.negSucc 152315371967, Int.ofNat 360752448499, Int.ofNat 421444131327, Int.negSucc 19932417602, Int.negSucc 408145753673, Int.negSucc 436878827631, Int.negSucc 187137478742, Int.ofNat 101594038095,
    Int.ofNat 242568776253, Int.ofNat 244220490607, Int.ofNat 176846547244, Int.ofNat 101363347392, Int.ofNat 49944020982, Int.ofNat 20751370033, Int.ofNat 7780903742, Int.ofNat 2509191945
],
  [
    Int.ofNat 885381220069490997, Int.negSucc 1610787286121411702, Int.ofNat 1184791298997168372, Int.negSucc 631244126861599590, Int.ofNat 115001437251055165, Int.ofNat 237025351925758810, Int.negSucc 376671733516222157, Int.ofNat 336587117810342481,
    Int.negSucc 198967294628789730, Int.ofNat 51351332632992322, Int.ofNat 48046987336356664, Int.negSucc 82592055904893433, Int.ofNat 68114218006499409, Int.negSucc 33303656230789243, Int.ofNat 2131924864504580, Int.ofNat 14395895097171402,
    Int.negSucc 17025408906126024, Int.ofNat 12164222012641495, Int.negSucc 6045265789863464, Int.ofNat 1912159197244693, Int.negSucc 160151374494894, Int.negSucc 168363920675076, Int.ofNat 52983716995317, Int.ofNat 31061102056109,
    Int.negSucc 22733300429182, Int.negSucc 5777270259417, Int.ofNat 10867530982392, Int.negSucc 1882851159885, Int.negSucc 3984017013072, Int.ofNat 2136122225384, Int.ofNat 1008633777792, Int.negSucc 1118249177139,
    Int.negSucc 112207324383, Int.ofNat 1150046160684, Int.negSucc 178802441428, Int.negSucc 271523321456, Int.ofNat 704909089046, Int.negSucc 200447955117, Int.negSucc 134618505688, Int.ofNat 115085153812,
    Int.negSucc 417250934245, Int.negSucc 28033229920, Int.negSucc 179253898453, Int.negSucc 358451507201, Int.ofNat 269027931004, Int.negSucc 21540195557, Int.negSucc 68704374654, Int.ofNat 528578354009,
    Int.ofNat 96156675779, Int.negSucc 167464368876, Int.ofNat 272249650441, Int.negSucc 82581294982, Int.negSucc 516789108972, Int.negSucc 9022566912, Int.ofNat 144706699191, Int.negSucc 298909429206,
    Int.ofNat 4546586133, Int.ofNat 504474569518, Int.ofNat 120447163365, Int.negSucc 314193157319, Int.negSucc 48114206135, Int.ofNat 225229096860, Int.negSucc 106575898618, Int.negSucc 442570271448,
    Int.negSucc 127779087712, Int.ofNat 372340144857, Int.ofNat 398654273675, Int.negSucc 14294971622, Int.negSucc 415429788723, Int.negSucc 440697000352, Int.negSucc 173526987611, Int.ofNat 101401832569,
    Int.ofNat 245136383100, Int.ofNat 244428696983, Int.ofNat 174044627894, Int.ofNat 101141003285, Int.ofNat 48549430373, Int.ofNat 20630270339, Int.ofNat 7490818222, Int.ofNat 2484390584
],
  [
    Int.ofNat 543569115598770970, Int.negSucc 1094303120808497148, Int.ofNat 1100491663298119741, Int.negSucc 1069375723262717977, Int.ofNat 966586298847059384, Int.negSucc 782313159389386242, Int.ofNat 540409533546585126, Int.negSucc 289302236644958955,
    Int.ofNat 80683715699120984, Int.ofNat 51839032753601917, Int.negSucc 103335163585053294, Int.ofNat 93857688501734023, Int.negSucc 54916867678366597, Int.ofNat 14660598143698473, Int.ofNat 11111022706933003, Int.negSucc 19760851911433264,
    Int.ofNat 16857816951489303, Int.negSucc 9857068203230838, Int.ofNat 3888736594403378, Int.negSucc 695168159875678, Int.negSucc 270788122037393, Int.ofNat 223758045410402, Int.negSucc 23127726249351, Int.negSucc 44276204333414,
    Int.ofNat 17338471520130, Int.ofNat 10126623817745, Int.negSucc 10174672303575, Int.negSucc 1005451866509, Int.ofNat 4873942497450, Int.negSucc 1670077039169, Int.negSucc 1603810183817, Int.ofNat 1743628603914,
    Int.ofNat 38676185960, Int.negSucc 360928039892, Int.ofNat 346021278379, Int.ofNat 320869924386, Int.ofNat 171585923666, Int.negSucc 318193384665, Int.ofNat 223733948832, Int.ofNat 14691527358,
    Int.negSucc 590246786134, Int.ofNat 99517131447, Int.negSucc 147460002524, Int.negSucc 426094378199, Int.ofNat 276719368720, Int.ofNat 39441032638, Int.negSucc 85490458160, Int.ofNat 491938875337,
    Int.ofNat 122176824039, Int.negSucc 172130868469, Int.ofNat 269630676421, Int.negSucc 100584647870, Int.negSucc 510871385165, Int.ofNat 10590044091, Int.ofNat 108726159588, Int.negSucc 268500651624,
    Int.ofNat 25415895103, Int.ofNat 473625747527, Int.ofNat 124907900404, Int.negSucc 318382552451, Int.negSucc 36845466756, Int.ofNat 220808651600, Int.negSucc 129324006629, Int.negSucc 420945515258,
    Int.negSucc 125960428545, Int.ofNat 375768877540, Int.ofNat 409879274210, Int.negSucc 43774274113, Int.negSucc 421196048165, Int.negSucc 429456376525, Int.negSucc 171588640155, Int.ofNat 113158078529,
    Int.ofNat 246650158301, Int.ofNat 242177905292, Int.ofNat 172973350821, Int.ofNat 98042486242, Int.ofNat 47812881161, Int.ofNat 19702981222, Int.ofNat 7312176380, Int.ofNat 2341529738
],
  [
    Int.negSucc 1533673376508723763, Int.ofNat 2946479922618016408, Int.negSucc 2604222070785996959, Int.ofNat 2097748318520247060, Int.negSucc 1509790851212482614, Int.ofNat 931371504091284424, Int.negSucc 441928690580592931, Int.ofNat 92200221141826966,
    Int.ofNat 104592416865659583, Int.negSucc 170147025254132973, Int.ofNat 148400493302897449, Int.negSucc 88166605643311642, Int.ofNat 28051854703678087, Int.ofNat 11264542117413140, Int.negSucc 26275322738440518, Int.ofNat 24155593903694890,
    Int.negSucc 14974438793394358, Int.ofNat 6239160801603095, Int.negSucc 1091306848886670, Int.negSucc 689152364713261, Int.ofNat 670805642643259, Int.negSucc 225474740828209, Int.negSucc 30539448034960, Int.ofNat 56804784790307,
    Int.negSucc 7737006148784, Int.negSucc 17146964523757, Int.ofNat 8963727065396, Int.ofNat 3037918523277, Int.negSucc 4931990804013, Int.ofNat 434452713599, Int.ofNat 2109451398647, Int.negSucc 788108315474,
    Int.negSucc 723978307608, Int.ofNat 1257358718847, Int.ofNat 51860518947, Int.negSucc 392385376105, Int.ofNat 606878425547, Int.negSucc 122902893872, Int.negSucc 114036174169, Int.ofNat 13980204586,
    Int.negSucc 392261857938, Int.ofNat 17963827222, Int.negSucc 231755705367, Int.negSucc 330415169285, Int.ofNat 310683027847, Int.negSucc 48376922529, Int.negSucc 45886596768, Int.ofNat 546607325768,
    Int.ofNat 56268046764, Int.negSucc 161193458711, Int.ofNat 277034000314, Int.negSucc 128033484710, Int.negSucc 509898418989, Int.ofNat 24151140692, Int.ofNat 130741657938, Int.negSucc 301632942173,
    Int.ofNat 40793303102, Int.ofNat 510528463811, Int.ofNat 81004147960, Int.negSucc 323303579489, Int.negSucc 21216150369, Int.ofNat 220021799511, Int.negSucc 136413743250, Int.negSucc 442439665396,
    Int.negSucc 91606406329, Int.ofNat 398397441546, Int.ofNat 378934165290, Int.negSucc 52220060662, Int.negSucc 431337294794, Int.negSucc 430143619094, Int.negSucc 150325016867, Int.ofNat 119297208538,
    Int.ofNat 250209253433, Int.ofNat 241460337297, Int.ofNat 168190400399, Int.ofNat 96113370087, Int.ofNat 45498086603, Int.ofNat 19041497705, Int.ofNat 6836575256, Int.ofNat 2230930211
],
  [
    Int.ofNat 1748021921744095207, Int.negSucc 3309240054189516828, Int.ofNat 2792603420382640875, Int.negSucc 2063586378989414293, Int.ofNat 1276938851211059736, Int.negSucc 579267857043211876, Int.ofNat 70694062401217116, Int.ofNat 214106645957318601,
    Int.negSucc 301557707443163072, Int.ofNat 256782126598265076, Int.negSucc 154294728596556992, Int.ofNat 53531638132631922, Int.ofNat 13375625465084124, Int.negSucc 40644531469118820, Int.ofNat 39204867368531336, Int.negSucc 24987350170333858,
    Int.ofNat 10445934457879254, Int.negSucc 1374507050523815, Int.negSucc 1971764887955163, Int.ofNat 1932012508649018, Int.negSucc 893933112675676, Int.ofNat 137468643572342, Int.ofNat 100183126444788, Int.negSucc 61544034677620,
    Int.negSucc 8530868188101, Int.ofNat 22635413219025, Int.negSucc 5245473622477, Int.negSucc 7384790429116, Int.ofNat 5309538452902, Int.ofNat 798892667470, Int.negSucc 2680807599980, Int.ofNat 1062449813484,
    Int.ofNat 838516603060, Int.negSucc 332062285401, Int.negSucc 87145345120, Int.ofNat 511052516851, Int.ofNat 271541192529, Int.negSucc 490340525593, Int.ofNat 238682809848, Int.ofNat 38383915333,
    Int.negSucc 610496629407, Int.ofNat 94693350647, Int.negSucc 161461005176, Int.negSucc 371327171730, Int.ofNat 288274773138, Int.ofNat 10560697901, Int.negSucc 23962215896, Int.ofNat 493614324473,
    Int.ofNat 60666632012, Int.negSucc 149856115929, Int.ofNat 271024172772, Int.negSucc 162890619312, Int.negSucc 498852988399, Int.ofNat 61235119017, Int.ofNat 82189315547, Int.negSucc 276983725986,
    Int.ofNat 88188103639, Int.ofNat 474590067881, Int.ofNat 65158212076, Int.negSucc 323418032417, Int.negSucc 493367470, Int.ofNat 213541440029, Int.negSucc 173612221001, Int.negSucc 417413203202,
    Int.negSucc 71545386173, Int.ofNat 402394384908, Int.ofNat 382748264196, Int.negSucc 91125423061, Int.negSucc 444420630285, Int.negSucc 412411551904, Int.negSucc 140041567352, Int.ofNat 135250715918,
    Int.ofNat 253644722652, Int.ofNat 237509992647, Int.ofNat 165111285422, Int.ofNat 91553019330, Int.ofNat 43732141090, Int.ofNat 17729299747, Int.ofNat 6443653444, Int.ofNat 2034748150
],
  [
    Int.negSucc 1256561247120450665, Int.ofNat 2330148364060090554, Int.negSucc 1832470208416864509, Int.ofNat 1155061055477295441, Int.negSucc 468448231478901319, Int.negSucc 78450248447567276, Int.ofNat 401575642090576827, Int.negSucc 496058275278668245,
    Int.ofNat 420460233090168519, Int.negSucc 262312107721979457, Int.ofNat 102003891118267654, Int.ofNat 10793645505080334, Int.negSucc 62470936300466810, Int.ofNat 65953819352871007, Int.negSucc 44896578603499206, Int.ofNat 20138695787343884,
    Int.negSucc 3067071336497754, Int.negSucc 4176153306485307, Int.ofNat 4716648958810089, Int.negSucc 2697736816066026, Int.ofNat 825139117341298, Int.ofNat 44655716375951, Int.negSucc 169633823122020, Int.ofNat 48686674171957,
    Int.ofNat 29933226869350, Int.negSucc 26863171243587, Int.negSucc 564185952154, Int.ofNat 10218846672700, Int.negSucc 3892883146947, Int.negSucc 2959266983015, Int.ofNat 3116904141105, Int.ofNat 300027123326,
    Int.negSucc 1593527208781, Int.ofNat 1130721594373, Int.ofNat 488246452113, Int.negSucc 473505884406, Int.ofNat 362481189795, Int.negSucc 14536674437, Int.negSucc 34695668318, Int.negSucc 161757149718,
    Int.negSucc 363266827670, Int.ofNat 100244491025, Int.negSucc 309213277091, Int.negSucc 284583983439, Int.ofNat 370433122477, Int.negSucc 84899494638, Int.negSucc 5604523720, Int.ofNat 562256068504,
    Int.negSucc 6893115290, Int.negSucc 144193862164, Int.ofNat 276065961997, Int.negSucc 202591439247, Int.negSucc 487276271405, Int.ofNat 75547085662, Int.ofNat 101599514596, Int.negSucc 297401728464,
    Int.ofNat 102055504944, Int.ofNat 509256304601, Int.ofNat 15072030568, Int.negSucc 330142173629, Int.ofNat 23293966538, Int.ofNat 204595471742, Int.negSucc 185240242655, Int.negSucc 434117643805,
    Int.negSucc 29750247928, Int.ofNat 435423989826, Int.ofNat 340717124480, Int.negSucc 115224549731, Int.negSucc 453134586915, Int.negSucc 408502773984, Int.negSucc 111382145529, Int.ofNat 147397818345,
    Int.ofNat 256826425841, Int.ofNat 235480891277, Int.ofNat 158325671994, Int.ofNat 87984812901, Int.ofNat 40708327533, Int.ofNat 16603290088, Int.ofNat 5851264704, Int.ofNat 1857232929
],
  [
    Int.ofNat 435658641703988095, Int.negSucc 742104187285531375, Int.ofNat 399353328373930601, Int.ofNat 40932738013343249, Int.negSucc 438730028444828898, Int.ofNat 683591487445035133, Int.negSucc 731103299572550122, Int.ofNat 608534436323473968,
    Int.negSucc 391559886735096082, Int.ofNat 166709155908680256, Int.ofNat 1975705460761394, Int.negSucc 89123374441630670, Int.ofNat 104683128013190001, Int.negSucc 77923233974379604, Int.ofNat 39392041821907881, Int.negSucc 9119064105556063,
    Int.negSucc 6195968697615109, Int.ofNat 9324056744847953, Int.negSucc 6469998825117129, Int.ofNat 2733794760572120, Int.negSucc 447337974034357, Int.negSucc 274897319668074, Int.ofNat 204375955694219, Int.negSucc 11594907911093,
    Int.negSucc 54206564802995, Int.ofNat 24338007479333, Int.ofNat 9647566734359, Int.negSucc 13865008654912, Int.ofNat 2144999967134, Int.ofNat 4782513288390, Int.negSucc 2892617431489, Int.negSucc 635225065221,
    Int.ofNat 1715465907415, Int.ofNat 123961743119, Int.negSucc 754623429535, Int.ofNat 608012719849, Int.ofNat 493916547725, Int.negSucc 677400570366, Int.ofNat 187877947069, Int.ofNat 68051631882,
    Int.negSucc 588010429014, Int.ofNat 65449695405, Int.negSucc 192524419424, Int.negSucc 264682359662, Int.ofNat 295009744421, Int.negSucc 39165873977, Int.ofNat 76240568626, Int.ofNat 484976118984,
    Int.negSucc 32818690857, Int.negSucc 109260943005, Int.ofNat 262773790026, Int.negSucc 253487650627, Int.negSucc 466792970066, Int.ofNat 131467470610, Int.ofNat 37932994465, Int.negSucc 280720629062,
    Int.ofNat 181441998349, Int.ofNat 463563913286, Int.negSucc 25251424821, Int.negSucc 320054908893, Int.ofNat 53179872410, Int.ofNat 193685556675, Int.negSucc 237605243884, Int.negSucc 401978124755,
    Int.ofNat 12942545860, Int.ofNat 433220855217, Int.ofNat 332652895782, Int.negSucc 160443882614, Int.negSucc 471712927651, Int.negSucc 381736696413, Int.negSucc 92099392724, Int.ofNat 165631868922,
    Int.ofNat 261272253265, Int.ofNat 229193013655, Int.ofNat 153134115964, Int.ofNat 82230403336, Int.ofNat 38061827291, Int.ofNat 15061619177, Int.ofNat 5300751091, Int.ofNat 1639343846
]
]

private def c2_HH_5_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 275313221833957540, Int.negSucc 609437713996075500, Int.ofNat 755209313330356481, Int.negSucc 910977051478882118, Int.ofNat 990649017134292687, Int.negSucc 939082953170690096, Int.ofNat 755290246876345038, Int.negSucc 488947457402310644,
    Int.ofNat 214728486690238310, Int.ofNat 650088268422639, Int.negSucc 122379690605769579, Int.ofNat 153383680199866247, Int.negSucc 123328272767159196, Int.ofNat 69812760239253411, Int.negSucc 22129628690950557, Int.negSucc 6100026798845688,
    Int.ofNat 15198001902376995, Int.negSucc 12714342957355720, Int.ofNat 6696548816965929, Int.negSucc 1987743404761854, Int.negSucc 139334720285604, Int.ofNat 468442952735988, Int.negSucc 177164194051639, Int.negSucc 47820057551998,
    Int.ofNat 71847010819481, Int.negSucc 14231925976241, Int.negSucc 20080843212549, Int.ofNat 13859656746208, Int.ofNat 2246284169814, Int.negSucc 7123991146995, Int.ofNat 2427199429375, Int.ofNat 2427137807251,
    Int.negSucc 2150883799949, Int.ofNat 391308281273, Int.ofNat 1033703078290, Int.negSucc 303051987219, Int.negSucc 81795839619, Int.ofNat 52680313692, Int.ofNat 153675385027, Int.negSucc 392705963842,
    Int.negSucc 353523210266, Int.ofNat 213248044551, Int.negSucc 386845072674, Int.negSucc 221496113911, Int.ofNat 427392567773, Int.negSucc 115847181366, Int.ofNat 55690816960, Int.ofNat 552193911573,
    Int.negSucc 86035837197, Int.negSucc 107655662976, Int.ofNat 255400313814, Int.negSucc 301273726515, Int.negSucc 433368335999, Int.ofNat 137054104754, Int.ofNat 50258634419, Int.negSucc 272749334792,
    Int.ofNat 187151012092, Int.ofNat 483642726613, Int.negSucc 74965625095, Int.negSucc 322173770750, Int.ofNat 82680925847, Int.ofNat 169222634171, Int.negSucc 249616171857, Int.negSucc 405396654131,
    Int.ofNat 58094632661, Int.ofNat 472443975846, Int.ofNat 277137332281, Int.negSucc 201192435618, Int.negSucc 473441313544, Int.negSucc 370399796340, Int.negSucc 57060727524, Int.ofNat 182763369914,
    Int.ofNat 262378124708, Int.ofNat 225200488520, Int.ofNat 144449040446, Int.ofNat 77191895139, Int.ofNat 34612090183, Int.ofNat 13603776845, Int.ofNat 4672263358, Int.ofNat 1424432454
],
  [
    Int.negSucc 602725715057184635, Int.ofNat 1206943987528333747, Int.negSucc 1196142436149296297, Int.ofNat 1137123242743810426, Int.negSucc 997077431717053029, Int.ofNat 769730480350586719, Int.negSucc 484671711827310320, Int.ofNat 197452852068511179,
    Int.ofNat 33600138233313787, Int.negSucc 171004155913824744, Int.ofNat 210320001712911319, Int.negSucc 176467291330774304, Int.ofNat 108462344743048292, Int.negSucc 41855922588593929, Int.negSucc 2688484099922956, Int.ofNat 21281032628820845,
    Int.negSucc 21265424456750245, Int.ofNat 13264760599617677, Int.negSucc 5283352901734647, Int.ofNat 687644153017043, Int.ofNat 719812100394516, Int.negSucc 528693207719674, Int.ofNat 72517571076111, Int.ofNat 114894681241418,
    Int.negSucc 74541570564612, Int.negSucc 6062273670577, Int.ofNat 30072152752315, Int.negSucc 11730679993681, Int.negSucc 6743013756021, Int.ofNat 7961117898725, Int.negSucc 421121704207, Int.negSucc 3199569588839,
    Int.ofNat 1842592970965, Int.ofNat 1282791598112, Int.negSucc 1398460542656, Int.ofNat 364751668444, Int.ofNat 812891103998, Int.negSucc 736968655309, Int.ofNat 11723649399, Int.ofNat 62587173848,
    Int.negSucc 461804685001, Int.ofNat 3007588120, Int.negSucc 255213808522, Int.negSucc 89320374606, Int.ofNat 290412556102, Int.negSucc 111727760852, Int.ofNat 214015266951, Int.ofNat 453976670717,
    Int.negSucc 151677396926, Int.negSucc 46891382103, Int.ofNat 231280981857, Int.negSucc 362184155691, Int.negSucc 400418574533, Int.ofNat 209224574555, Int.negSucc 24825376355, Int.negSucc 267316924146,
    Int.ofNat 297654273464, Int.ofNat 426033451384, Int.negSucc 141318276215, Int.negSucc 295999468689, Int.ofNat 118876420396, Int.ofNat 151429138883, Int.negSucc 314286664413, Int.negSucc 362878733807,
    Int.ofNat 126843908233, Int.ofNat 456041582984, Int.ofNat 250403655705, Int.negSucc 247332754236, Int.negSucc 493327129394, Int.negSucc 332519290235, Int.negSucc 28382526610, Int.ofNat 200620958846,
    Int.ofNat 266321956284, Int.ofNat 216046148163, Int.ofNat 137093815048, Int.ofNat 70637103972, Int.ofNat 31325093988, Int.ofNat 12008861010, Int.ofNat 4041960750, Int.ofNat 1216135208
],
  [
    Int.ofNat 530580746145979081, Int.negSucc 1033315861522121081, Int.ofNat 946213672741143611, Int.negSucc 794258232559353923, Int.ofNat 581329186462793588, Int.negSucc 329912784657882969, Int.ofNat 80220690390755363, Int.ofNat 121960723896008426,
    Int.negSucc 242604945794199841, Int.ofNat 272523554949140985, Int.negSucc 229273607922858537, Int.ofNat 147526083922795554, Int.negSucc 63681052188891330, Int.ofNat 2736388861448349, Int.ofNat 27092328867126998, Int.negSucc 31465189494221265,
    Int.ofNat 22363524323912013, Int.negSucc 10754426579638472, Int.ofNat 2694071360369599, Int.ofNat 699484321768533, Int.negSucc 1054988249958592, Int.ofNat 401393526047290, Int.ofNat 82968636820788, Int.negSucc 162462385065789,
    Int.ofNat 51579823744028, Int.ofNat 32274045371471, Int.negSucc 35122467083347, Int.ofNat 3878595736577, Int.ofNat 12921170881243, Int.negSucc 8078963780259, Int.negSucc 1535928704436, Int.ofNat 4687952142045,
    Int.negSucc 1322610701385, Int.negSucc 1074140573372, Int.ofNat 1264571921525, Int.ofNat 348924036790, Int.negSucc 637633649535, Int.negSucc 59734735781, Int.ofNat 458194270825, Int.negSucc 599694672758,
    Int.negSucc 388581899242, Int.ofNat 320389072029, Int.negSucc 418595891589, Int.negSucc 137417933167, Int.ofNat 443704953032, Int.negSucc 118082742207, Int.ofNat 142553770076, Int.ofNat 484278184992,
    Int.negSucc 167752705087, Int.negSucc 43093859695, Int.ofNat 196728038371, Int.negSucc 410976753072, Int.negSucc 330850767660, Int.ofNat 194038902218, Int.negSucc 28354088533, Int.negSucc 210097709855,
    Int.ofNat 289300311713, Int.ofNat 411970698039, Int.negSucc 180640923396, Int.negSucc 283424586840, Int.ofNat 148885393031, Int.ofNat 102336256356, Int.negSucc 320764005279, Int.negSucc 340285229871,
    Int.ofNat 168163388691, Int.ofNat 492221653804, Int.ofNat 181368417017, Int.negSucc 303726823277, Int.negSucc 481772948345, Int.negSucc 309992418026, Int.ofNat 10701615713, Int.ofNat 220775924985,
    Int.ofNat 263596640069, Int.ofNat 209336600557, Int.ofNat 126838657638, Int.ofNat 64431249670, Int.ofNat 27777780621, Int.ofNat 10391468516, Int.ofNat 3454352817, Int.ofNat 997072317
],
  [
    Int.negSucc 235750646288135328, Int.ofNat 440868071716003032, Int.negSucc 351612815402957342, Int.ofNat 213334652622980859, Int.negSucc 45593144102956221, Int.negSucc 122029227697116164, Int.ofNat 255795772630979527, Int.negSucc 328442071736881377,
    Int.ofNat 329500455433473283, Int.negSucc 269499442103261468, Int.ofNat 175346192567460657, Int.negSucc 79095435297818604, Int.ofNat 5832149519999071, Int.ofNat 33628184240936640, Int.negSucc 42704850241789624, Int.ofNat 33270703802197545,
    Int.negSucc 18200433389111177, Int.ofNat 6098525977262677, Int.ofNat 128907240565682, Int.negSucc 1642443347017384, Int.ofNat 984980748126132, Int.negSucc 112159518172597, Int.negSucc 235511255730639, Int.ofNat 163373961930419,
    Int.negSucc 5339171176079, Int.negSucc 57240861520918, Int.ofNat 31356192139703, Int.ofNat 6915517517571, Int.negSucc 16489285165520, Int.ofNat 5176333324128, Int.ofNat 5247025604432, Int.negSucc 4800506006377,
    Int.ofNat 154190798214, Int.ofNat 2824924717699, Int.negSucc 1384935524876, Int.negSucc 379608587235, Int.ofNat 999034217016, Int.negSucc 471992322397, Int.negSucc 280771885701, Int.negSucc 66392438925,
    Int.negSucc 185638883354, Int.negSucc 71875558966, Int.negSucc 360951102916, Int.ofNat 148701914598, Int.ofNat 274859898356, Int.negSucc 196688673915, Int.ofNat 369578523655, Int.ofNat 387021917770,
    Int.negSucc 274294631414, Int.ofNat 32892839275, Int.ofNat 158572176984, Int.negSucc 465362762811, Int.negSucc 287043026522, Int.ofNat 271715419654, Int.negSucc 99135518632, Int.negSucc 219531538151,
    Int.ofNat 416747036184, Int.ofNat 345404883754, Int.negSucc 267119038160, Int.negSucc 238030905928, Int.ofNat 183051922142, Int.ofNat 76816368175, Int.negSucc 388030755668, Int.negSucc 286605302276,
    Int.ofNat 262227312434, Int.ofNat 453705955662, Int.ofNat 128256996035, Int.negSucc 342475997917, Int.negSucc 496030992097, Int.negSucc 260509610189, Int.ofNat 48191898233, Int.ofNat 234995461960,
    Int.ofNat 265069676282, Int.ofNat 197140680830, Int.ofNat 117444316595, Int.ofNat 57586823898, Int.ofNat 24166462281, Int.ofNat 8911782693, Int.ofNat 2828074310, Int.ofNat 822493281
],
  [
    Int.negSucc 59280268024967207, Int.ofNat 136891404412638422, Int.negSucc 187757132230876169, Int.ofNat 258955583926430058, Int.negSucc 331469484333284646, Int.ofNat 383185030621596906, Int.negSucc 395262219316227816, Int.ofNat 359145000267876444,
    Int.negSucc 280708133609155344, Int.ofNat 178811161855235511, Int.negSucc 78312714534587326, Int.ofNat 714635620400386, Int.ofNat 43080491276902733, Int.negSucc 54707992401720636, Int.ofNat 44815554261429689, Int.negSucc 26688609911384198,
    Int.ofNat 10569204027024615, Int.negSucc 1063073669975202, Int.negSucc 2151879547413936, Int.ofNat 1794379484843576, Int.negSucc 536127458457895, Int.negSucc 224868357083922, Int.ofNat 310620125501108, Int.negSucc 103134461538968,
    Int.negSucc 54903825956200, Int.ofNat 69853582915533, Int.negSucc 16625064095817, Int.negSucc 20017712366578, Int.ofNat 18078576363139, Int.negSucc 786529792961, Int.negSucc 7364736968588, Int.ofNat 4379399667739,
    Int.ofNat 1604739416683, Int.negSucc 2470360731470, Int.ofNat 496728722342, Int.ofNat 1421506771418, Int.negSucc 956736034085, Int.negSucc 473230580838, Int.ofNat 750888731422, Int.negSucc 636853252354,
    Int.negSucc 459373794324, Int.ofNat 337372888242, Int.negSucc 347937963004, Int.negSucc 17523021981, Int.ofNat 369015102970, Int.negSucc 68093765656, Int.ofNat 257116066525, Int.ofNat 327419403103,
    Int.negSucc 232549998602, Int.ofNat 50075559576, Int.ofNat 83636577936, Int.negSucc 505750924313, Int.negSucc 169417102455, Int.ofNat 225460513852, Int.negSucc 130566038892, Int.negSucc 93347091122,
    Int.ofNat 391240633527, Int.ofNat 274426212895, Int.negSucc 283457179383, Int.negSucc 199566228051, Int.ofNat 205543472586, Int.negSucc 4687640451, Int.negSucc 381611098241, Int.negSucc 222853211196,
    Int.ofNat 288659625871, Int.ofNat 471652688174, Int.ofNat 50216292798, Int.negSucc 409475044459, Int.negSucc 465433698879, Int.negSucc 223118826181, Int.ofNat 87312561623, Int.ofNat 255113936741,
    Int.ofNat 257109874329, Int.ofNat 187114312300, Int.ofNat 106234177156, Int.ofNat 50669767812, Int.ofNat 20851431738, Int.ofNat 7320085718, Int.ofNat 2339764402, Int.ofNat 628502364
],
  [
    Int.ofNat 213166124308807679, Int.negSucc 430010172837866136, Int.ofNat 438108060943597211, Int.negSucc 442567118639902784, Int.ofNat 432541527652171710, Int.negSucc 398210320464376785, Int.ofNat 335170543171959682, Int.negSucc 247590642077766582,
    Int.ofNat 148239442869912157, Int.negSucc 54720624641660664, Int.negSucc 16736178120653352, Int.ofNat 57077035284099738, Int.negSucc 67034224687463394, Int.ofNat 55471474825718200, Int.negSucc 34665420779879263, Int.ofNat 15150231917995045,
    Int.negSucc 2567976036663263, Int.negSucc 2538749295396625, Int.ofNat 2738035802229412, Int.negSucc 1181258918932795, Int.negSucc 81249226205044, Int.ofNat 457092772239534, Int.negSucc 265986587905751, Int.negSucc 2479636526809,
    Int.ofNat 102923492832280, Int.negSucc 60237297571269, Int.negSucc 7401328089462, Int.ofNat 29800438691624, Int.negSucc 13339064521610, Int.negSucc 6026444304995, Int.ofNat 9988790191385, Int.negSucc 2373410146705,
    Int.negSucc 3172927380759, Int.ofNat 3318253898302, Int.negSucc 71535134863, Int.negSucc 1310915447995, Int.ofNat 608263742372, Int.ofNat 195586250345, Int.negSucc 522705711955, Int.negSucc 408261623720,
    Int.ofNat 200405727411, Int.negSucc 96285140751, Int.negSucc 488939319531, Int.ofNat 393423279467, Int.ofNat 256110531307, Int.negSucc 257955455374, Int.ofNat 493685294831, Int.ofNat 271446861417,
    Int.negSucc 358388186874, Int.ofNat 111949819573, Int.ofNat 27497631191, Int.negSucc 522468000985, Int.negSucc 123928027866, Int.ofNat 285277560948, Int.negSucc 164645206102, Int.negSucc 119149206163,
    Int.ofNat 501064163858, Int.ofNat 209094416069, Int.negSucc 371134844744, Int.negSucc 137843195587, Int.ofNat 221092082251, Int.negSucc 34911148112, Int.negSucc 431544455031, Int.negSucc 162511922625,
    Int.ofNat 398476220117, Int.ofNat 405975436771, Int.negSucc 34779971563, Int.negSucc 429956579319, Int.negSucc 464689436932, Int.negSucc 164369719572, Int.ofNat 131182047172, Int.ofNat 262293264931,
    Int.ofNat 254021123563, Int.ofNat 172272042236, Int.ofNat 95220180216, Int.ofNat 44111582642, Int.ofNat 17273123279, Int.ofNat 6086599840, Int.ofNat 1790310446, Int.ofNat 500173121
],
  [
    Int.negSucc 208459474520027872, Int.ofNat 411468463539894227, Int.negSucc 394023641865833259, Int.ofNat 361934908787163611, Int.negSucc 312724384062362747, Int.ofNat 246383349881788877, Int.negSucc 167264462603605012, Int.ofNat 84444933258637626,
    Int.negSucc 9883618349790143, Int.negSucc 45224220500550731, Int.ofNat 74380201191272608, Int.negSucc 78080324780513404, Int.ofNat 63269635929309135, Int.negSucc 40224440868350322, Int.ofNat 18470110991346230, Int.negSucc 3724513105410486,
    Int.negSucc 2923555721172326, Int.ofNat 3712569039488417, Int.negSucc 1958960888327655, Int.ofNat 191262560992358, Int.ofNat 566362386633786, Int.negSucc 473744439889429, Int.ofNat 109507236233750, Int.ofNat 112457296235740,
    Int.negSucc 117572271865515, Int.ofNat 27910774468275, Int.ofNat 32591843040166, Int.negSucc 31842939651799, Int.ofNat 4570021660555, Int.ofNat 12027058847641, Int.negSucc 8507578146082, Int.negSucc 808980249095,
    Int.ofNat 5067355478119, Int.negSucc 2017284645262, Int.negSucc 1463666618153, Int.ofNat 2167929973910, Int.negSucc 559051312163, Int.negSucc 1061071314122, Int.ofNat 722987830740, Int.negSucc 376761699151,
    Int.negSucc 468314447386, Int.ofNat 156293774596, Int.negSucc 149662535183, Int.ofNat 163736581462, Int.ofNat 167864913924, Int.ofNat 39732066656, Int.ofNat 388710975597, Int.ofNat 74582641151,
    Int.negSucc 258534377821, Int.ofNat 152252330192, Int.negSucc 85207692482, Int.negSucc 544793719689, Int.ofNat 39617200559, Int.ofNat 209206319800, Int.negSucc 234850025391, Int.ofNat 80085205545,
    Int.ofNat 461225596130, Int.ofNat 66307521590, Int.negSucc 353080052345, Int.negSucc 68055901957, Int.ofNat 227248531281, Int.negSucc 148625891395, Int.negSucc 405617271804, Int.negSucc 45466155651,
    Int.ofNat 396135529509, Int.ofNat 385714540183, Int.negSucc 110920274211, Int.negSucc 496485245499, Int.negSucc 411949747608, Int.negSucc 110238287189, Int.ofNat 164805872330, Int.ofNat 278344549393,
    Int.ofNat 240265468902, Int.ofNat 158793281363, Int.ofNat 83929442945, Int.ofNat 37072089112, Int.ofNat 14465872552, Int.ofNat 4685687786, Int.ofNat 1431151459, Int.ofNat 350118707
],
  [
    Int.ofNat 113677625401935598, Int.negSucc 219847876440002446, Int.ofNat 197531235120854797, Int.negSucc 161316287648985786, Int.ofNat 113548476012672554, Int.negSucc 58719238100804418, Int.ofNat 3566101674679156, Int.ofNat 43900776386136912,
    Int.negSucc 76409709533772335, Int.ofNat 89786962295142819, Int.negSucc 84556058355544815, Int.ofNat 65850628618543292, Int.negSucc 41509074908047481, Int.ofNat 19175059663237579, Int.negSucc 3773977398980112, Int.negSucc 3529575805924423,
    Int.ofNat 4630312312332647, Int.negSucc 2717858795484824, Int.ofNat 515688662038969, Int.ofNat 634933204034642, Int.negSucc 699483307254670, Int.ofNat 274079540930324, Int.ofNat 84133443938034, Int.negSucc 173691900937719,
    Int.ofNat 83871532114699, Int.ofNat 18848065776960, Int.negSucc 49535653558001, Int.ofNat 23418993462773, Int.ofNat 8316896664266, Int.negSucc 15951403309171, Int.ofNat 6174825483826, Int.ofNat 4288627624880,
    Int.negSucc 5067562111021, Int.ofNat 1024310403204, Int.ofNat 2101453944807, Int.negSucc 1436572475724, Int.negSucc 632670950114, Int.ofNat 936371677998, Int.negSucc 415371397173, Int.negSucc 904050533321,
    Int.ofNat 502835128020, Int.negSucc 385585160, Int.negSucc 544639910550, Int.ofNat 530849953853, Int.ofNat 237337708076, Int.negSucc 228812663522, Int.ofNat 511559655735, Int.ofNat 100165281203,
    Int.negSucc 348006290291, Int.ofNat 157334887669, Int.negSucc 165032190288, Int.negSucc 482341568609, Int.ofNat 70940502496, Int.ofNat 214633367676, Int.negSucc 186100810699, Int.ofNat 42502983756,
    Int.ofNat 497726669246, Int.ofNat 19301303332, Int.negSucc 408041328560, Int.negSucc 1359422048, Int.ofNat 199830935692, Int.negSucc 174983151163, Int.negSucc 407277204986, Int.ofNat 9093722170,
    Int.ofNat 498649671952, Int.ofNat 294914948515, Int.negSucc 226130995134, Int.negSucc 487339746718, Int.negSucc 386103583914, Int.negSucc 48238778732, Int.ofNat 210098713077, Int.ofNat 275766354607,
    Int.ofNat 230955477702, Int.ofNat 142364967563, Int.ofNat 72068922551, Int.ofNat 31345018154, Int.ofNat 11262684919, Int.ofNat 3768860494, Int.ofNat 1005709841, Int.ofNat 268302837
]
]

private def c2_HH_5_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 13423956895811594, Int.ofNat 21760909478660436, Int.negSucc 7162211607706562, Int.negSucc 14927186965686462, Int.ofNat 41114299327393992, Int.negSucc 66855534570592254, Int.ofNat 87126781508691351, Int.negSucc 97569628638927381,
    Int.ofNat 95825531013225082, Int.negSucc 82499799338970202, Int.ofNat 61189011979653353, Int.negSucc 37370792046372214, Int.ofNat 16520935114328944, Int.negSucc 2284353709595844, Int.negSucc 4476697145865361, Int.ofNat 5378692493059844,
    Int.negSucc 3267497816998279, Int.ofNat 756722917357901, Int.ofNat 700480016966270, Int.negSucc 920379505880315, Int.ofNat 463658986626797, Int.ofNat 23495032557056, Int.negSucc 219872818349194, Int.ofNat 155138073930832,
    Int.negSucc 15956365962191, Int.negSucc 58469847959528, Int.ofNat 47662190024552, Int.negSucc 4670489770306, Int.negSucc 19215095520264, Int.ofNat 14907813149289, Int.ofNat 538786117717, Int.negSucc 7580826549807,
    Int.ofNat 4838957936600, Int.ofNat 1179718535948, Int.negSucc 3194489109990, Int.ofNat 1379701306185, Int.ofNat 570496983522, Int.negSucc 1257443182186, Int.ofNat 74844821576, Int.ofNat 98626563973,
    Int.negSucc 236034839763, Int.negSucc 247340555591, Int.ofNat 110717225204, Int.ofNat 413274993971, Int.negSucc 126240912174, Int.ofNat 171890385123, Int.ofNat 495112801304, Int.negSucc 225779283546,
    Int.negSucc 228824198135, Int.ofNat 212598537800, Int.negSucc 278606309981, Int.negSucc 479071393357, Int.ofNat 247702506619, Int.ofNat 134930985742, Int.negSucc 295480728720, Int.ofNat 281891611241,
    Int.ofNat 454735648274, Int.negSucc 183868863832, Int.negSucc 351989018739, Int.ofNat 88176050184, Int.ofNat 184753185698, Int.negSucc 302668407867, Int.negSucc 360750545430, Int.ofNat 178445920951,
    Int.ofNat 455000963103, Int.ofNat 216956318872, Int.negSucc 282973376968, Int.negSucc 535713191155, Int.negSucc 313376395542, Int.ofNat 20544682276, Int.ofNat 232112906555, Int.ofNat 283388121541,
    Int.ofNat 212100716470, Int.ofNat 126035243435, Int.ofNat 61692934532, Int.ofNat 24826304036, Int.ofNat 9131024863, Int.ofNat 2671440438, Int.ofNat 775094108, Int.ofNat 167805715
],
  [
    Int.negSucc 42653621614421563, Int.ofNat 86980395185584373, Int.negSucc 91457893377103919, Int.ofNat 97193160897916968, Int.negSucc 101896011279299011, Int.ofNat 103011437621606216, Int.negSucc 98401708495036960, Int.ofNat 87089250377809424,
    Int.negSucc 69794646293618220, Int.ofNat 48965907014058500, Int.negSucc 28156423893748318, Int.ofNat 10895683298442805, Int.ofNat 490583102842568, Int.negSucc 5585672364467670, Int.ofNat 5773322800865669, Int.negSucc 3418351767786818,
    Int.ofNat 773664118109936, Int.ofNat 817451566250741, Int.negSucc 1119955198909243, Int.ofNat 639292897966158, Int.negSucc 47084113748937, Int.negSucc 254084034749207, Int.ofNat 230292203848323, Int.negSucc 65811247108794,
    Int.negSucc 56735004544066, Int.ofNat 73781282299037, Int.negSucc 26968228357073, Int.negSucc 15863758313169, Int.ofNat 24303642231725, Int.negSucc 8286399289456, Int.negSucc 6169753506904, Int.ofNat 8341425364081,
    Int.negSucc 1613263777176, Int.negSucc 3269734444988, Int.ofNat 2918963106910, Int.ofNat 86713765165, Int.negSucc 2084725861083, Int.ofNat 987232924118, Int.ofNat 161384104785, Int.negSucc 1185337844910,
    Int.ofNat 439802226437, Int.ofNat 189349588063, Int.negSucc 360549149778, Int.ofNat 442227781470, Int.ofNat 196470466136, Int.negSucc 40923862069, Int.ofNat 358316674785, Int.negSucc 117363267179,
    Int.negSucc 205783189698, Int.ofNat 131995649422, Int.negSucc 385910757141, Int.negSucc 307850805114, Int.ofNat 251233841680, Int.ofNat 46782411442, Int.negSucc 123831121099, Int.ofNat 246646816754,
    Int.ofNat 357024624205, Int.negSucc 193593737710, Int.negSucc 334382131425, Int.ofNat 141304035555, Int.ofNat 91074814699, Int.negSucc 312302559259, Int.negSucc 278659740770, Int.ofNat 206622152269,
    Int.ofNat 512536956069, Int.ofNat 114557891049, Int.negSucc 413880125768, Int.negSucc 489253107908, Int.negSucc 255209327155, Int.ofNat 76342748809, Int.ofNat 271426112199, Int.ofNat 270043732788,
    Int.ofNat 196028308656, Int.ofNat 109625141586, Int.ofNat 50050954457, Int.ofNat 20326272679, Int.ofNat 6562020919, Int.ofNat 2073387402, Int.ofNat 487797992, Int.ofNat 123559889
],
  [
    Int.ofNat 50525763846660822, Int.negSucc 100493532056871285, Int.ofNat 98581084968643769, Int.negSucc 94682788250256994, Int.ofNat 88009728357570458, Int.negSucc 77969273725767429, Int.ofNat 64542794776179277, Int.negSucc 48556908031522279,
    Int.ofNat 31688875142051095, Int.negSucc 16129830980765628, Int.ofNat 3956485768645587, Int.ofNat 3550059906343713, Int.negSucc 6342708469956356, Int.ofNat 5562903753609499, Int.negSucc 3027035647133238, Int.ofNat 477077364482440,
    Int.ofNat 1021332650796115, Int.negSucc 1282439220664544, Int.ofNat 760379856931385, Int.negSucc 95298985191124, Int.negSucc 284873542494736, Int.ofNat 301172734051389, Int.negSucc 122233587435207, Int.negSucc 44383578387568,
    Int.ofNat 95839616570973, Int.negSucc 53799852034923, Int.negSucc 5929095106429, Int.ofNat 31639461539937, Int.negSucc 19842305151266, Int.negSucc 1454187378204, Int.ofNat 11615740051022, Int.negSucc 6907192275514,
    Int.negSucc 1040112280897, Int.ofNat 4294320299738, Int.negSucc 2146827409259, Int.negSucc 1103345221025, Int.ofNat 1374001270479, Int.negSucc 416542348402, Int.negSucc 995732460649, Int.ofNat 388845446577,
    Int.ofNat 315869736819, Int.negSucc 661588992166, Int.ofNat 270936957878, Int.ofNat 652408353001, Int.negSucc 365316822880, Int.ofNat 255857971622, Int.ofNat 488769818732, Int.negSucc 455332704361,
    Int.negSucc 140544635831, Int.ofNat 156529043564, Int.negSucc 423573446108, Int.negSucc 273890881797, Int.ofNat 367282890215, Int.ofNat 21670284237, Int.negSucc 250306553912, Int.ofNat 439723215888,
    Int.ofNat 329174530699, Int.negSucc 401608763256, Int.negSucc 251357980891, Int.ofNat 211772899306, Int.ofNat 59716213733, Int.negSucc 408591261499, Int.negSucc 222313820295, Int.ofNat 401200239599,
    Int.ofNat 424246480031, Int.negSucc 29534663263, Int.negSucc 430961225602, Int.negSucc 497978500167, Int.negSucc 171850159324, Int.ofNat 151930943717, Int.ofNat 276917926012, Int.ofNat 265767879768,
    Int.ofNat 174141388111, Int.ofNat 91874944691, Int.ofNat 41474230581, Int.ofNat 14895323528, Int.ofNat 5135966640, Int.ofNat 1319186595, Int.ofNat 361577546, Int.ofNat 66493375
],
  [
    Int.negSucc 32539713404294151, Int.ofNat 63886022580063780, Int.negSucc 60296998091957728, Int.ofNat 54326874833982704, Int.negSucc 46129139423393052, Int.ofNat 36132598077133467, Int.negSucc 25137729714206685, Int.ofNat 14289175795299238,
    Int.negSucc 4890369154399038, Int.negSucc 1926710199344545, Int.ofNat 5555537057782085, Int.negSucc 6146312162271551, Int.ofNat 4566088561418064, Int.negSucc 2085112996749256, Int.negSucc 101593829760773, Int.ofNat 1278227276561651,
    Int.negSucc 1368788960508944, Int.ofNat 782730636288674, Int.negSucc 85125828794267, Int.negSucc 327570634645739, Int.ofNat 363395002480693, Int.negSucc 173276963496530, Int.negSucc 28856360433554, Int.ofNat 114186733115658,
    Int.negSucc 82923850776165, Int.ofNat 10817802259282, Int.ofNat 33893299394179, Int.negSucc 31581156343084, Int.ofNat 6804366681824, Int.ofNat 11873136652708, Int.negSucc 11832104059952, Int.ofNat 2262715004921,
    Int.ofNat 5111124627342, Int.negSucc 4824092490400, Int.ofNat 434463949354, Int.ofNat 2193666618866, Int.negSucc 2125520116843, Int.negSucc 99267407976, Int.ofNat 719888644909, Int.negSucc 722348222428,
    Int.negSucc 61183735360, Int.ofNat 270443272946, Int.ofNat 169993037849, Int.ofNat 129222143840, Int.ofNat 88617205415, Int.ofNat 293268229853, Int.ofNat 44319367674, Int.negSucc 334247558458,
    Int.ofNat 31252162085, Int.ofNat 19502113568, Int.negSucc 545254058103, Int.negSucc 18510062334, Int.ofNat 348764873846, Int.negSucc 174584035031, Int.ofNat 37306485319, Int.ofNat 428884894517,
    Int.ofNat 71350804724, Int.negSucc 363443764783, Int.negSucc 141692204430, Int.ofNat 233261776871, Int.negSucc 101298622873, Int.negSucc 391204681596, Int.negSucc 35018499690, Int.ofNat 379801053552,
    Int.ofNat 392400949550, Int.negSucc 116976045528, Int.negSucc 547125745081, Int.negSucc 415617007297, Int.negSucc 82061840707, Int.ofNat 190648670716, Int.ofNat 301794200293, Int.ofNat 243169339676,
    Int.ofNat 152450647770, Int.ofNat 77260595669, Int.ofNat 31196756995, Int.ofNat 11773920502, Int.ofNat 3320332219, Int.ofNat 985369042, Int.ofNat 196206717, Int.ofNat 46932544
],
  [
    Int.ofNat 12307899636074419, Int.negSucc 23748111438263071, Int.ofNat 21220034578908275, Int.negSucc 17268465191973652, Int.ofNat 12303909446498966, Int.negSucc 6912369521279230, Int.ofNat 1802444522929502, Int.ofNat 2304677610412746,
    Int.negSucc 4847578250919664, Int.ofNat 5592508998829507, Int.negSucc 4738864600652949, Int.ofNat 2876121550375030, Int.negSucc 798019869034828, Int.negSucc 782825601461510, Int.ofNat 1477006472854501, Int.negSucc 1320944449876988,
    Int.ofNat 674928557355102, Int.ofNat 1520835097118, Int.negSucc 386929591830263, Int.ofNat 408465012434200, Int.negSucc 204058026219020, Int.negSucc 21546147785713, Int.ofNat 131224823245828, Int.negSucc 110212225514072,
    Int.ofNat 29217826589217, Int.ofNat 33414624200473, Int.negSucc 43541039829786, Int.ofNat 18530814199136, Int.ofNat 8603178552471, Int.negSucc 16025538713355, Int.ofNat 7781106730404, Int.ofNat 3162327248265,
    Int.negSucc 6242951814389, Int.ofNat 2444212565092, Int.ofNat 1766932581599, Int.negSucc 2963029325252, Int.ofNat 465266867843, Int.ofNat 1119220194663, Int.negSucc 1521869205362, Int.ofNat 97029920291,
    Int.ofNat 866816809839, Int.negSucc 648544183824, Int.ofNat 205002681815, Int.ofNat 676022573849, Int.negSucc 336109806776, Int.ofNat 224632905312, Int.ofNat 267102837626, Int.negSucc 471633303280,
    Int.negSucc 13483255213, Int.negSucc 64479750755, Int.negSucc 425777790131, Int.ofNat 50982813785, Int.ofNat 306349172831, Int.negSucc 72589464017, Int.negSucc 56327893126, Int.ofNat 448977225879,
    Int.ofNat 76469478190, Int.negSucc 479651944606, Int.negSucc 58503095875, Int.ofNat 223139445104, Int.negSucc 131835680410, Int.negSucc 386556485307, Int.ofNat 4796071232, Int.ofNat 538178704830,
    Int.ofNat 274725684515, Int.negSucc 310755571121, Int.negSucc 508872643603, Int.negSucc 367044955790, Int.negSucc 4206850091, Int.ofNat 259453692400, Int.ofNat 289201856377, Int.ofNat 225965199713,
    Int.ofNat 130575232657, Int.ofNat 60124155080, Int.ofNat 24944819082, Int.ofNat 7777289273, Int.ofNat 2501795379, Int.ofNat 541657882, Int.ofNat 139521197, Int.ofNat 20435918
],
  [
    Int.negSucc 1131226038406390, Int.ofNat 1913260302754093, Int.negSucc 931991830913037, Int.negSucc 493172139777748, Int.ofNat 2071936353002595, Int.negSucc 3461383853275560, Int.ofNat 4332018654462323, Int.negSucc 4457836728677906,
    Int.ofNat 3790898145217202, Int.negSucc 2503572570621765, Int.ofNat 951190252057607, Int.ofNat 431959505463328, Int.negSucc 1289958806933966, Int.ofNat 1472714061279972, Int.negSucc 1088519585257705, Int.ofNat 432705852324117,
    Int.ofNat 155917099153484, Int.negSucc 453763817239372, Int.ofNat 426650555926230, Int.negSucc 204298956440253, Int.negSucc 30067927991645, Int.ofNat 148509313878924, Int.negSucc 131753002627142, Int.ofNat 44564869113646,
    Int.ofNat 31844734563536, Int.negSucc 53405773645428, Int.ofNat 30130580084048, Int.ofNat 4024816820124, Int.negSucc 19623479066130, Int.ofNat 14281730001122, Int.negSucc 332217554870, Int.negSucc 7468969456579,
    Int.ofNat 5856372183883, Int.negSucc 427691419026, Int.negSucc 3103778857106, Int.ofNat 1955788060793, Int.ofNat 18059492321, Int.negSucc 1378611027414, Int.ofNat 385987220623, Int.ofNat 495187905765,
    Int.negSucc 556801040121, Int.ofNat 19912738489, Int.ofNat 837687351705, Int.negSucc 192720617571, Int.negSucc 88916026393, Int.ofNat 588273395121, Int.negSucc 297423967961, Int.negSucc 448319675502,
    Int.ofNat 214976587707, Int.negSucc 147964545104, Int.negSucc 508239820299, Int.ofNat 273616379284, Int.ofNat 305768796184, Int.negSucc 329804841089, Int.ofNat 247315624900, Int.ofNat 481477112652,
    Int.negSucc 278857150760, Int.negSucc 402404060979, Int.ofNat 105096340445, Int.ofNat 208117268239, Int.negSucc 310480241914, Int.negSucc 346644228250, Int.ofNat 274928741452, Int.ofNat 454918968721,
    Int.ofNat 123646626652, Int.negSucc 349094297575, Int.negSucc 568572120865, Int.negSucc 263429179399, Int.ofNat 104254465005, Int.ofNat 272560582524, Int.ofNat 292969036998, Int.ofNat 198192540244,
    Int.ofNat 106169312537, Int.ofNat 48726334335, Int.ofNat 16941785588, Int.ofNat 5917566173, Int.ofNat 1400001040, Int.ofNat 388326107, Int.ofNat 61371807, Int.ofNat 13791117
],
  [
    Int.negSucc 1469161412493714, Int.ofNat 2975247077270261, Int.negSucc 3059089210237204, Int.ofNat 3111595958575814, Int.negSucc 3030876318336139, Int.ofNat 2720407825988642, Int.negSucc 2133648471856844, Int.ofNat 1300963862028916,
    Int.negSucc 346019568391716, Int.negSucc 542630218164773, Int.ofNat 1162516620395229, Int.negSucc 1377534608002607, Int.ofNat 1172744527906528, Int.negSucc 674717015431123, Int.ofNat 99329462856941, Int.ofNat 333785418531053,
    Int.negSucc 498245772050372, Int.ofNat 401593595359191, Int.negSucc 164252292829365, Int.negSucc 60767028907055, Int.ofNat 168983399395495, Int.negSucc 146508496692064, Int.ofNat 53601771726918, Int.ofNat 31627781171387,
    Int.negSucc 61652591922288, Int.ofNat 40833005684792, Int.negSucc 2059835895933, Int.negSucc 20921423854482, Int.ofNat 19641073752018, Int.negSucc 4337980729753, Int.negSucc 7516977601298, Int.ofNat 8690523384010,
    Int.negSucc 2573701313246, Int.negSucc 3313870911674, Int.ofNat 3825732818633, Int.negSucc 1469470906435, Int.negSucc 1561480493048, Int.ofNat 1596910425770, Int.negSucc 614231956948, Int.negSucc 488616655276,
    Int.ofNat 746885073143, Int.ofNat 43554062527, Int.ofNat 25137762303, Int.ofNat 284792972437, Int.ofNat 37002165420, Int.ofNat 82380307359, Int.negSucc 174503946672, Int.negSucc 231142538136,
    Int.ofNat 101620035137, Int.negSucc 381591809217, Int.negSucc 233420646679, Int.ofNat 382750526262, Int.ofNat 48900248060, Int.negSucc 71648545156, Int.ofNat 247699450447, Int.ofNat 231791353027,
    Int.negSucc 235632210237, Int.negSucc 337489930878, Int.ofNat 156510180754, Int.ofNat 69707616143, Int.negSucc 319136988046, Int.negSucc 177428399057, Int.ofNat 262661071154, Int.ofNat 491639458339,
    Int.ofNat 15073083949, Int.negSucc 541978560300, Int.negSucc 475075748255, Int.negSucc 155190470765, Int.ofNat 157936389460, Int.ofNat 318505345908, Int.ofNat 265564472654, Int.ofNat 170611016204,
    Int.ofNat 87422729306, Int.ofNat 34275081472, Int.ofNat 13032447922, Int.ofNat 3389154128, Int.ofNat 1012649217, Int.ofNat 173336497, Int.ofNat 41753708, Int.ofNat 4331984
],
  [
    Int.ofNat 509742442024064, Int.negSucc 978520155529239, Int.ofNat 850819667927878, Int.negSucc 630746559648164, Int.ofNat 316331787972399, Int.ofNat 73416099100236, Int.negSucc 494599797271425, Int.ofNat 873456247533859,
    Int.negSucc 1125333122727256, Int.ofNat 1176252699584497, Int.negSucc 999406913447402, Int.ofNat 632184817743545, Int.negSucc 179065225085570, Int.negSucc 224606991105435, Int.ofNat 460256839169351, Int.negSucc 479057130393551,
    Int.ofNat 318478595795046, Int.negSucc 83453097646263, Int.negSucc 109637695415851, Int.ofNat 187567360838595, Int.negSucc 148903771239741, Int.ofNat 50258380447789, Int.ofNat 37608480507850, Int.negSucc 70270599316083,
    Int.ofNat 49894624267826, Int.negSucc 7370143169090, Int.negSucc 21802165007198, Int.ofNat 25108156314458, Int.negSucc 9712893712510, Int.negSucc 5640653875620, Int.ofNat 10453920292250, Int.negSucc 5336934966508,
    Int.negSucc 2040237943811, Int.ofNat 4360209155118, Int.negSucc 2512849984819, Int.negSucc 1294031477455, Int.ofNat 2151439877563, Int.negSucc 1068591234294, Int.negSucc 797732769907, Int.ofNat 1400063365363,
    Int.negSucc 368508724326, Int.negSucc 396829905735, Int.ofNat 1048405314232, Int.negSucc 226123255469, Int.negSucc 212837340475, Int.ofNat 529752672864, Int.negSucc 463271245811, Int.negSucc 335643149262,
    Int.ofNat 152930992629, Int.negSucc 283306850764, Int.negSucc 180367119674, Int.ofNat 388388919918, Int.ofNat 130148431528, Int.negSucc 266532208455, Int.ofNat 373005998604, Int.ofNat 305206918069,
    Int.negSucc 516239265947, Int.negSucc 251612656866, Int.ofNat 262082549433, Int.ofNat 35253901784, Int.negSucc 402834905601, Int.negSucc 144468461566, Int.ofNat 523835107008, Int.ofNat 363042881852,
    Int.negSucc 239411393948, Int.negSucc 504298971336, Int.negSucc 441620100715, Int.negSucc 57137233306, Int.ofNat 259975916953, Int.ofNat 304084832688, Int.ofNat 246764557452, Int.ofNat 143219194370,
    Int.ofNat 64251668430, Int.ofNat 26691476288, Int.ofNat 7684539287, Int.ofNat 2475153836, Int.ofNat 460876058, Int.ofNat 118943838, Int.ofNat 13270018, Int.ofNat 2787561
]
]

private def c2_HH_5_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 350079915097940, Int.negSucc 717031741577694, Int.ofNat 763045695203085, Int.negSucc 829242417890150, Int.ofNat 895966503101805, Int.negSucc 938506780344480, Int.ofNat 925076699752357, Int.negSucc 829956662493164,
    Int.ofNat 639166595196220, Int.negSucc 366734489788553, Int.ofNat 54051650822502, Int.ofNat 231602495937285, Int.negSucc 421801884639734, Int.ofNat 468912742806346, Int.negSucc 372893549406476, Int.ofNat 182097882979593,
    Int.ofNat 21597012515928, Int.negSucc 160536413964530, Int.ofNat 193975841515242, Int.negSucc 133919466346498, Int.ofNat 33019925000366, Int.ofNat 49517668210600, Int.negSucc 77206696826276, Int.ofNat 54051328453554,
    Int.negSucc 8747454030355, Int.negSucc 23973627433429, Int.ofNat 29974300244560, Int.negSucc 14380259138463, Int.negSucc 4188052278124, Int.ofNat 12608005136457, Int.negSucc 8940187441494, Int.ofNat 234263228893,
    Int.ofNat 4717883149125, Int.negSucc 4373122158992, Int.ofNat 382763503059, Int.ofNat 1746390836152, Int.negSucc 1755844939062, Int.negSucc 88458672246, Int.ofNat 976110183315, Int.negSucc 396445070621,
    Int.negSucc 240153578463, Int.ofNat 920034350600, Int.ofNat 32585912026, Int.negSucc 379959534956, Int.ofNat 476613395715, Int.negSucc 91366572205, Int.negSucc 603297527223, Int.ofNat 94211942872,
    Int.ofNat 124012223367, Int.negSucc 553086422199, Int.ofNat 82144403525, Int.ofNat 530352731088, Int.negSucc 261257994606, Int.ofNat 53821555415, Int.ofNat 494119760047, Int.negSucc 164517565547,
    Int.negSucc 450367537202, Int.negSucc 16093373939, Int.ofNat 265660969956, Int.negSucc 197202059193, Int.negSucc 385168875019, Int.ofNat 185278449763, Int.ofNat 436830467653, Int.ofNat 210225644347,
    Int.negSucc 286278002761, Int.negSucc 619791339442, Int.negSucc 316354562451, Int.ofNat 88242349053, Int.ofNat 275993492424, Int.ofNat 315142213412, Int.ofNat 212246720151, Int.ofNat 111200052968,
    Int.ofNat 50733153089, Int.ofNat 16312583239, Int.ofNat 5670826480, Int.ofNat 1154450595, Int.ofNat 319126696, Int.ofNat 38415511, Int.ofNat 8613888, Int.ofNat 475135
],
  [
    Int.negSucc 292092503474987, Int.ofNat 575270533853337, Int.negSucc 548439136726291, Int.ofNat 498187429633621, Int.negSucc 420518675688905, Int.ofNat 309782713613286, Int.negSucc 167552266910195, Int.ofNat 964518637125,
    Int.ofNat 169740246525975, Int.negSucc 317142696034626, Int.ofNat 407951180389827, Int.negSucc 417754217341405, Int.ofNat 339092552214767, Int.negSucc 192252611309081, Int.ofNat 20460240003674, Int.ofNat 122173251412936,
    Int.negSucc 192774732718928, Int.ofNat 178142342168225, Int.negSucc 99650619920587, Int.ofNat 3469715067646, Int.ofNat 65316242921875, Int.negSucc 81596165751019, Int.ofNat 53039855936893, Int.negSucc 6529962571404,
    Int.negSucc 26627757871638, Int.ofNat 33065069662026, Int.negSucc 17130270531837, Int.negSucc 3214298941707, Int.ofNat 14053117413749, Int.negSucc 11384345637678, Int.ofNat 1788405742825, Int.ofNat 5267076271580,
    Int.negSucc 6264555656851, Int.ofNat 1820204158380, Int.ofNat 1771134947282, Int.negSucc 3105631336633, Int.ofNat 1209372313565, Int.ofNat 709131372238, Int.negSucc 1161476456668, Int.ofNat 770361907845,
    Int.ofNat 453038266440, Int.negSucc 346710288673, Int.ofNat 356569049437, Int.ofNat 51497826078, Int.negSucc 110537332312, Int.negSucc 18885314034, Int.negSucc 347504735040, Int.ofNat 14304348675,
    Int.negSucc 182608290596, Int.negSucc 282817420776, Int.ofNat 341333545864, Int.ofNat 206400091038, Int.negSucc 65876868419, Int.ofNat 65116754029, Int.ofNat 258433517883, Int.negSucc 83494677018,
    Int.negSucc 453993686453, Int.ofNat 41443288253, Int.ofNat 183679125041, Int.negSucc 221547103137, Int.negSucc 243334339792, Int.ofNat 163918523124, Int.ofNat 539809733409, Int.ofNat 90978365980,
    Int.negSucc 560434453564, Int.negSucc 506493969750, Int.negSucc 183092794867, Int.ofNat 150830152256, Int.ofNat 342203844295, Int.ofNat 280138991042, Int.ofNat 176688052040, Int.ofNat 89205893733,
    Int.ofNat 32388514909, Int.ofNat 12174042927, Int.ofNat 2725722756, Int.ofNat 807016227, Int.ofNat 105220987, Int.ofNat 25161537, Int.ofNat 1487434, Int.ofNat 290712
],
  [
    Int.negSucc 48335933245438, Int.ofNat 104945090021180, Int.negSucc 130198632592313, Int.ofNat 169527115708928, Int.negSucc 220083771481460, Int.ofNat 274458835384304, Int.negSucc 324074223742194, Int.ofNat 355916915624890,
    Int.negSucc 357991475214446, Int.ofNat 319532079148869, Int.negSucc 238721331242921, Int.ofNat 123818290278326, Int.ofNat 3471790962327, Int.negSucc 114176129845662, Int.ofNat 179640953670427, Int.negSucc 183854256598383,
    Int.ofNat 131263311650070, Int.negSucc 46488324382487, Int.negSucc 34305595613375, Int.ofNat 81080934901392, Int.negSucc 80833029484851, Int.ofNat 45448482808347, Int.ofNat 816267210950, Int.negSucc 31289107191805,
    Int.ofNat 35895630303632, Int.negSucc 18907439498230, Int.negSucc 2490521650526, Int.ofNat 14869380508942, Int.negSucc 13371603967672, Int.ofNat 3586813719151, Int.ofNat 4670023966822, Int.negSucc 6990437454592,
    Int.ofNat 2830059022647, Int.ofNat 1476585984653, Int.negSucc 3528366252043, Int.ofNat 1735310048317, Int.ofNat 769064062087, Int.negSucc 1833940743952, Int.ofNat 1195335627001, Int.ofNat 592315778689,
    Int.negSucc 1030821829764, Int.ofNat 961739334494, Int.ofNat 259030548624, Int.negSucc 702513960706, Int.ofNat 483578762560, Int.negSucc 231597556384, Int.negSucc 607515405881, Int.ofNat 191401292148,
    Int.negSucc 11553251789, Int.negSucc 295218140112, Int.ofNat 313218854643, Int.ofNat 349876345685, Int.negSucc 346647767786, Int.ofNat 209073694835, Int.ofNat 444142296521, Int.negSucc 507567154995,
    Int.negSucc 393646268409, Int.ofNat 270642764512, Int.ofNat 154353188539, Int.negSucc 382289808850, Int.negSucc 231016807682, Int.ofNat 520624756625, Int.ofNat 399522637859, Int.negSucc 235770850587,
    Int.negSucc 506265433085, Int.negSucc 477302152517, Int.negSucc 69196989396, Int.ofNat 287464782600, Int.ofNat 319952722268, Int.ofNat 255470861422, Int.ofNat 144395650989, Int.ofNat 60049973213,
    Int.ofNat 24467974321, Int.ofNat 6067467174, Int.ofNat 1924511321, Int.ofNat 272959658, Int.ofNat 69557704, Int.ofNat 4420319, Int.ofNat 918651, Int.ofNat 0
],
  [
    Int.ofNat 147112277169156, Int.negSucc 294028097115969, Int.ofNat 291665287217107, Int.negSucc 286184665668696, Int.ofNat 273392410581141, Int.negSucc 250492582185648, Int.ofNat 212887237762346, Int.negSucc 159301269092746,
    Int.ofNat 89777849814814, Int.negSucc 10369676087200, Int.negSucc 69170718631482, Int.ofNat 134267008621215, Int.negSucc 170665356601623, Int.ofNat 168481792116194, Int.negSucc 127437742858588, Int.ofNat 59869678998105,
    Int.ofNat 13317614894189, Int.negSucc 67398793822808, Int.ofNat 87087869999741, Int.negSucc 69269423354494, Int.ofNat 28986330099083, Int.ofNat 13420530277285, Int.negSucc 37270655995487, Int.ofNat 36859171860809,
    Int.negSucc 17746433816923, Int.negSucc 4340574537454, Int.ofNat 16921831890328, Int.negSucc 15626453843516, Int.ofNat 5354153959451, Int.ofNat 4284117301322, Int.negSucc 8020194194454, Int.ofNat 4654676081359,
    Int.ofNat 182165411591, Int.negSucc 3387713316097, Int.ofNat 2410661697638, Int.negSucc 164598683874, Int.negSucc 1449299642538, Int.ofNat 1227828626837, Int.ofNat 381889125063, Int.negSucc 766037351160,
    Int.ofNat 822824099998, Int.ofNat 404529922760, Int.negSucc 712205211360, Int.ofNat 254337103322, Int.ofNat 133077927068, Int.negSucc 659693445707, Int.negSucc 77688577785, Int.ofNat 343678676570,
    Int.negSucc 469327130812, Int.negSucc 105105071256, Int.ofNat 693434522750, Int.negSucc 154093106862, Int.negSucc 118803857954, Int.ofNat 459577463809, Int.negSucc 115958968415, Int.negSucc 462600435882,
    Int.negSucc 81961758939, Int.ofNat 282779655302, Int.negSucc 117788074129, Int.negSucc 386515506937, Int.ofNat 163011397839, Int.ofNat 415785704565, Int.ofNat 219484576650, Int.negSucc 270360669289,
    Int.negSucc 666395167140, Int.negSucc 328105498392, Int.ofNat 121635786265, Int.ofNat 296595204603, Int.ofNat 331179559437, Int.ofNat 213543387399, Int.ofNat 103699716673, Int.ofNat 45972365584,
    Int.ofNat 12732970311, Int.ofNat 4329014981, Int.ofNat 671222458, Int.ofNat 182163297, Int.ofNat 12486365, Int.ofNat 2755955, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34135097606134, Int.ofNat 64415089060765, Int.negSucc 53219695177039, Int.ofNat 34309538332666, Int.negSucc 8327025399071, Int.negSucc 24047097905674, Int.ofNat 60454400354579, Int.negSucc 97387889407695,
    Int.ofNat 129528883028557, Int.negSucc 150441642710577, Int.ofNat 154098812785598, Int.negSucc 136114009141814, Int.ofNat 97242486008689, Int.negSucc 43018052308825, Int.negSucc 14110516047629, Int.ofNat 60563246921037,
    Int.negSucc 82914594312309, Int.ofNat 77073074042037, Int.negSucc 46774426910939, Int.ofNat 6976443639042, Int.ofNat 26722253306127, Int.negSucc 40709317660573, Int.ofNat 33755970704005, Int.negSucc 12779880827635,
    Int.negSucc 8154494034916, Int.ofNat 18940510339214, Int.negSucc 16218936395400, Int.ofNat 5210348744336, Int.ofNat 5164210283437, Int.negSucc 9441685424918, Int.ofNat 6010102787348, Int.negSucc 453297091309,
    Int.negSucc 4038890706657, Int.ofNat 3758359948284, Int.negSucc 1323325023169, Int.negSucc 1224098595061, Int.ofNat 2032088654114, Int.negSucc 678852198126, Int.negSucc 220972963095, Int.ofNat 1018259726901,
    Int.negSucc 350320849199, Int.negSucc 51318224703, Int.ofNat 237049301701, Int.negSucc 224385023429, Int.negSucc 74126161931, Int.negSucc 328096454643, Int.negSucc 36692636241, Int.negSucc 54288474735,
    Int.negSucc 240072552109, Int.ofNat 357204795275, Int.ofNat 256231820717, Int.negSucc 59029284266, Int.negSucc 30976360799, Int.ofNat 189130126843, Int.ofNat 8590293242, Int.negSucc 491966709912,
    Int.negSucc 45573007694, Int.ofNat 252058144802, Int.negSucc 148724075682, Int.negSucc 247353009972, Int.ofNat 113259089002, Int.ofNat 553097495598, Int.ofNat 104977009969, Int.negSucc 627595856585,
    Int.negSucc 519916247058, Int.negSucc 148127888680, Int.ofNat 180783415256, Int.ofNat 374475378619, Int.ofNat 285016729020, Int.ofNat 166148169711, Int.ofNat 80562403270, Int.ofNat 25181236366,
    Int.ofNat 9184956867, Int.ofNat 1565707245, Int.ofNat 452328712, Int.ofNat 33566574, Int.ofNat 7859576, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57622266975104, Int.ofNat 116425459714709, Int.negSucc 119879526941049, Int.ofNat 124630455382878, Int.negSucc 129451405589412, Int.ofNat 132318721817778, Int.negSucc 130959521858282, Int.ofNat 122905808926912,
    Int.negSucc 106034686883117, Int.ofNat 79589066144521, Int.negSucc 44385345068703, Int.ofNat 4408938609173, Int.ofNat 34677874937524, Int.negSucc 64623908675594, Int.ofNat 79166779473449, Int.negSucc 73593089061547,
    Int.ofNat 50608314179395, Int.negSucc 16484222401211, Int.negSucc 16078779231065, Int.ofNat 37506841006688, Int.negSucc 40216366855023, Int.ofNat 27259100559522, Int.negSucc 5694070882777, Int.negSucc 12422824102754,
    Int.ofNat 19999437916784, Int.negSucc 15488281177518, Int.ofNat 4049956319468, Int.ofNat 5860415976033, Int.negSucc 9868593903892, Int.ofNat 6167714052699, Int.negSucc 350346683126, Int.negSucc 4403737235762,
    Int.ofNat 4333487947594, Int.negSucc 1527296120382, Int.negSucc 1579388864155, Int.ofNat 2707610010836, Int.negSucc 1267456023741, Int.negSucc 406391782270, Int.ofNat 1729137988789, Int.negSucc 994206410876,
    Int.ofNat 127747832568, Int.ofNat 859611196124, Int.negSucc 902698975590, Int.ofNat 77447076599, Int.ofNat 82318629286, Int.negSucc 660846922586, Int.ofNat 91230100325, Int.ofNat 247227593691,
    Int.negSucc 235288509934, Int.ofNat 153178724060, Int.ofNat 483532012025, Int.negSucc 322584244797, Int.ofNat 10756615050, Int.ofNat 502566316616, Int.negSucc 490192773617, Int.negSucc 490688304253,
    Int.ofNat 301332893872, Int.ofNat 232542079105, Int.negSucc 364445253127, Int.negSucc 268938779594, Int.ofNat 553283770498, Int.ofNat 403446118987, Int.negSucc 325968391160, Int.negSucc 531786104441,
    Int.negSucc 458944267034, Int.negSucc 29447531526, Int.ofNat 347378306303, Int.ofNat 336016014579, Int.ofNat 245515018778, Int.ofNat 131218957970, Int.ofNat 46891712475, Int.ofNat 18375167910,
    Int.ofNat 3466300819, Int.ofNat 1065683669, Int.ofNat 85969617, Int.ofNat 21333135, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40011306743429, Int.negSucc 78724756543999, Int.ofNat 74975119174325, Int.negSucc 68190341200821, Int.ofNat 58271494424426, Int.negSucc 44487400452610, Int.ofNat 27203033761788, Int.negSucc 6344098648444,
    Int.negSucc 16152783104710, Int.ofNat 38807210376871, Int.negSucc 57542332747561, Int.ofNat 69814586071164, Int.negSucc 71216960868152, Int.ofNat 61482731602741, Int.negSucc 40170776406260, Int.ofNat 13061743516160,
    Int.ofNat 14734164657301, Int.negSucc 34125513995846, Int.ofNat 41232382395207, Int.negSucc 33469150346242, Int.ofNat 16177561835002, Int.ofNat 3813028671955, Int.negSucc 17655293744112, Int.ofNat 20816146267927,
    Int.negSucc 14046747049371, Int.ofNat 2239241313177, Int.ofNat 7027806542568, Int.negSucc 10358430200111, Int.ofNat 6587458851427, Int.negSucc 691264444275, Int.negSucc 4141646512193, Int.ofNat 4385510244634,
    Int.negSucc 1939964069836, Int.negSucc 1255573335257, Int.ofNat 2446749164101, Int.negSucc 1240474304085, Int.negSucc 335821661236, Int.ofNat 1740912986961, Int.negSucc 826443323728, Int.negSucc 74958331623,
    Int.ofNat 1013153506147, Int.negSucc 873580233932, Int.negSucc 242402818624, Int.ofNat 444337343485, Int.negSucc 590390241839, Int.negSucc 298541881658, Int.ofNat 547324575775, Int.negSucc 283088796883,
    Int.negSucc 301426752125, Int.ofNat 812489035165, Int.negSucc 44089852826, Int.negSucc 320692711235, Int.ofNat 444363568933, Int.negSucc 117258386358, Int.negSucc 509532442638, Int.negSucc 58726825188,
    Int.ofNat 317303456959, Int.negSucc 96974862258, Int.negSucc 393938050821, Int.ofNat 221602739892, Int.ofNat 419381893140, Int.ofNat 129352147017, Int.negSucc 316274654667, Int.negSucc 697303662956,
    Int.negSucc 289620392151, Int.ofNat 216422884186, Int.ofNat 334952934616, Int.ofNat 331448611119, Int.ofNat 197611470580, Int.ofNat 82110773280, Int.ofNat 34635823151, Int.ofNat 7286132595,
    Int.ofNat 2383517839, Int.ofNat 209985184, Int.ofNat 55171902, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12930004219738, Int.negSucc 26686822112676, Int.ofNat 30079035881222, Int.negSucc 34811321550636, Int.ofNat 41465730430022, Int.negSucc 48310882849317, Int.ofNat 55438643898660, Int.negSucc 60442973769026,
    Int.ofNat 62999701984875, Int.negSucc 60425838956795, Int.ofNat 52874308017794, Int.negSucc 38805412200525, Int.ofNat 20536720773147, Int.ofNat 730772437804, Int.negSucc 19929223131540, Int.ofNat 34069490659124,
    Int.negSucc 38525239564140, Int.ofNat 33197079423858, Int.negSucc 18969085839494, Int.ofNat 1502335474227, Int.ofNat 13768865468274, Int.negSucc 21177256998229, Int.ofNat 19171864244039, Int.negSucc 9876103636374,
    Int.negSucc 1679844555869, Int.ofNat 9482014913531, Int.negSucc 11226182642058, Int.ofNat 6489558450870, Int.negSucc 281610879827, Int.negSucc 4861718793143, Int.ofNat 5180715259056, Int.negSucc 2810301817729,
    Int.negSucc 713352431290, Int.ofNat 2590502603251, Int.negSucc 1848126532587, Int.ofNat 508969261176, Int.ofNat 1245758619815, Int.negSucc 969525594016, Int.ofNat 420113073707, Int.ofNat 411539272057,
    Int.negSucc 556986172166, Int.ofNat 28830359100, Int.ofNat 28059086478, Int.negSucc 200743131782, Int.negSucc 394632926183, Int.ofNat 98902516319, Int.ofNat 70367933610, Int.negSucc 278308515059,
    Int.ofNat 478764532661, Int.ofNat 271454045256, Int.negSucc 185146259759, Int.negSucc 23580720587, Int.ofNat 101006681295, Int.negSucc 13636853982, Int.negSucc 453489500478, Int.negSucc 54934887571,
    Int.ofNat 278898600378, Int.negSucc 132289385012, Int.negSucc 191051250004, Int.ofNat 124975486207, Int.ofNat 513277779379, Int.ofNat 49742065789, Int.negSucc 740407571123, Int.negSucc 508063097855,
    Int.negSucc 26880700019, Int.ofNat 251214083041, Int.ofNat 402281163093, Int.ofNat 272926999455, Int.ofNat 134923357247, Int.ofNat 61434649376, Int.ofNat 14544149980, Int.ofNat 5062764764,
    Int.ofNat 489599174, Int.ofNat 136090694, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 26482201458884, Int.ofNat 53019068355678, Int.negSucc 52226412179223, Int.ofNat 51241138337546, Int.negSucc 48795811559928, Int.ofNat 45371778570465, Int.negSucc 39540324846799, Int.ofNat 31952565423269,
    Int.negSucc 21445137507011, Int.ofNat 9454388079378, Int.ofNat 4304769299459, Int.negSucc 17095336512394, Int.ofNat 28218704033079, Int.negSucc 34223553784129, Int.ofNat 34827392525258, Int.negSucc 28122785204505,
    Int.ofNat 16595991689794, Int.negSucc 1792390315744, Int.negSucc 11166047693566, Int.ofNat 19431389165307, Int.negSucc 20035858867840, Int.ofNat 13760964754952, Int.negSucc 3669987149902, Int.negSucc 6191740609305,
    Int.ofNat 10996266669500, Int.negSucc 10503885361542, Int.ofNat 4569673169843, Int.ofNat 1510805597211, Int.negSucc 5959990775823, Int.ofNat 5636457398094, Int.negSucc 2576981481322, Int.negSucc 1232485665745,
    Int.ofNat 3395448735752, Int.negSucc 2618768648509, Int.ofNat 769275213640, Int.ofNat 1481302758205, Int.negSucc 1761580858289, Int.ofNat 1205433672013, Int.ofNat 259787051232, Int.negSucc 914521137675,
    Int.ofNat 812719501343, Int.negSucc 474255132071, Int.negSucc 438083308387, Int.ofNat 173276861671, Int.negSucc 385139522502, Int.ofNat 5569951085, Int.ofNat 315521230628, Int.negSucc 3193057057,
    Int.ofNat 12940185683, Int.ofNat 412940749116, Int.negSucc 221479244093, Int.negSucc 162401267900, Int.ofNat 473686563320, Int.negSucc 457788463916, Int.negSucc 539275008387, Int.ofNat 367604491144,
    Int.ofNat 275728161291, Int.negSucc 357834607576, Int.negSucc 266104013575, Int.ofNat 609464869263, Int.ofNat 374675606813, Int.negSucc 524353162120, Int.negSucc 576396502541, Int.negSucc 346330899887,
    Int.ofNat 71986972955, Int.ofNat 425696748015, Int.ofNat 341119159741, Int.ofNat 207398040510, Int.ofNat 102342065936, Int.ofNat 27570032483, Int.ofNat 10214601539, Int.ofNat 1090613490,
    Int.ofNat 320471635, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4257349873806, Int.negSucc 7506129388097, Int.ofNat 6077230366201, Int.negSucc 2639248788748, Int.negSucc 1135891404150, Int.ofNat 6753631246082, Int.negSucc 12284124400878, Int.ofNat 18970779987752,
    Int.negSucc 24448669610508, Int.ofNat 29591995074152, Int.negSucc 31725604913261, Int.ofNat 31652894825766, Int.negSucc 27161080029534, Int.ofNat 19830011909387, Int.negSucc 9106898508258, Int.negSucc 2047095323428,
    Int.ofNat 12283601795312, Int.negSucc 18516202368689, Int.ofNat 19515033381822, Int.negSucc 15112163485635, Int.ofNat 6606697185345, Int.ofNat 2311175012339, Int.negSucc 9331836721298, Int.ofNat 10976788112295,
    Int.negSucc 8454409121686, Int.ofNat 2286432465278, Int.ofNat 3028531798321, Int.negSucc 6088631322011, Int.ofNat 4966131322735, Int.negSucc 1689127156718, Int.negSucc 1888370166624, Int.ofNat 3461505913716,
    Int.negSucc 2415115418185, Int.ofNat 295911575028, Int.ofNat 1972181422559, Int.negSucc 1947141966874, Int.ofNat 1186558775197, Int.ofNat 699353035283, Int.negSucc 1416816320660, Int.ofNat 967353192915,
    Int.negSucc 280364397457, Int.negSucc 949156571096, Int.ofNat 568533649266, Int.negSucc 183952776612, Int.negSucc 521359977481, Int.ofNat 618609142402, Int.ofNat 49877578537, Int.negSucc 509976095557,
    Int.ofNat 794091186793, Int.ofNat 106652026094, Int.negSucc 564503459230, Int.ofNat 436266265025, Int.negSucc 110036725983, Int.negSucc 617684461699, Int.ofNat 57716519146, Int.ofNat 407220116552,
    Int.negSucc 148456910756, Int.negSucc 432463977975, Int.ofNat 364542796755, Int.ofNat 453648922165, Int.negSucc 103232561764, Int.negSucc 427633610708, Int.negSucc 655437662857, Int.negSucc 179631720852,
    Int.ofNat 365499869368, Int.ofNat 376651266246, Int.ofNat 296835091676, Int.ofNat 159658491393, Int.ofNat 49617838843, Int.ofNat 19575643171, Int.ofNat 2322837803, Int.ofNat 721061179,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13171851420655, Int.negSucc 26157870442085, Int.ofNat 26954448243696, Int.negSucc 27230108088937, Int.ofNat 28157752375431, Int.negSucc 28116702281288, Int.ofNat 28080351728353, Int.negSucc 26410292561225,
    Int.ofNat 23962960997995, Int.negSucc 19359966984129, Int.ofNat 13607595151507, Int.negSucc 6051296012417, Int.negSucc 1829558045962, Int.ofNat 9655015588975, Int.negSucc 15616204951409, Int.ofNat 18800706406183,
    Int.negSucc 18194562043862, Int.ofNat 13758859303693, Int.negSucc 6668251029526, Int.negSucc 1525036984446, Int.ofNat 7956827025595, Int.negSucc 11373568663704, Int.ofNat 10110849229367, Int.negSucc 5980005975874,
    Int.negSucc 110359569596, Int.ofNat 4339520798347, Int.negSucc 6311839310785, Int.ofNat 4439321352107, Int.negSucc 1297791998124, Int.negSucc 1956126048975, Int.ofNat 3231580258217, Int.negSucc 2109583778601,
    Int.ofNat 390806098238, Int.ofNat 1729056119102, Int.negSucc 1555785883169, Int.ofNat 932622322252, Int.ofNat 559532553033, Int.negSucc 1162157067124, Int.ofNat 607069241894, Int.negSucc 40071690780,
    Int.negSucc 751729418433, Int.ofNat 261967078294, Int.ofNat 118833100693, Int.negSucc 667121073661, Int.ofNat 243591870120, Int.ofNat 400142441707, Int.negSucc 504065617408, Int.ofNat 567267082747,
    Int.ofNat 403144867543, Int.negSucc 513261727393, Int.ofNat 25303587298, Int.ofNat 103281333942, Int.negSucc 180487871422, Int.negSucc 338612523908, Int.ofNat 68665958420, Int.ofNat 237362244171,
    Int.negSucc 208306886042, Int.negSucc 46340845585, Int.ofNat 214752325645, Int.ofNat 347906789956, Int.negSucc 94013470219, Int.negSucc 838095663118, Int.negSucc 436354243319, Int.ofNat 195265720507,
    Int.ofNat 349082632417, Int.ofNat 392697954792, Int.ofNat 232246833010, Int.ofNat 84734063433, Int.ofNat 35625744805, Int.ofNat 4733655621, Int.ofNat 1551374052, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7513898426689, Int.ofNat 15047878287914, Int.negSucc 13997699287053, Int.ofNat 12930580290897, Int.negSucc 10704114243921, Int.ofNat 8351616389228, Int.negSucc 4792617653425, Int.ofNat 1137334790716,
    Int.ofNat 3473266629881, Int.negSucc 7738064786246, Int.ofNat 12146796840841, Int.negSucc 15230742549867, Int.ofNat 17169569776560, Int.negSucc 16725390772160, Int.ofNat 14196109479278, Int.negSucc 9353686168892,
    Int.ofNat 3106900901752, Int.ofNat 3275294851289, Int.negSucc 8649825828172, Int.ofNat 11044840224223, Int.negSucc 10743577550031, Int.ofNat 6748455674777, Int.negSucc 1927477042721, Int.negSucc 3568191076619,
    Int.ofNat 6114386133793, Int.negSucc 6540880954665, Int.ofNat 3736620363118, Int.negSucc 221041864892, Int.negSucc 2662371945981, Int.ofNat 3806352197677, Int.negSucc 2381957315597, Int.ofNat 587541328211,
    Int.ofNat 1622445268755, Int.negSucc 1862131993960, Int.ofNat 1366274983175, Int.negSucc 1426658020, Int.negSucc 818705707212, Int.ofNat 860343262060, Int.negSucc 504914479315, Int.negSucc 194057576259,
    Int.ofNat 15160634050, Int.negSucc 279661082326, Int.negSucc 179610471599, Int.negSucc 53090634906, Int.ofNat 282549640040, Int.ofNat 48738645759, Int.ofNat 211521705307, Int.ofNat 101844667562,
    Int.ofNat 27086328640, Int.negSucc 124277609258, Int.negSucc 168753034772, Int.ofNat 314509828057, Int.negSucc 401875912008, Int.negSucc 471039875506, Int.ofNat 430443392835, Int.ofNat 241251466922,
    Int.negSucc 321555777108, Int.negSucc 196184704010, Int.ofNat 610484389405, Int.ofNat 278332182355, Int.negSucc 796395599890, Int.negSucc 599997507965, Int.negSucc 84129778494, Int.ofNat 233696923544,
    Int.ofNat 474516456581, Int.ofNat 312934276926, Int.ofNat 137184615485, Int.ofNat 61536047906, Int.ofNat 9236139143, Int.ofNat 3194005401, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4011141745695, Int.ofNat 8526232548287, Int.negSucc 8773907222429, Int.ofNat 9959428798091, Int.negSucc 10799101986698, Int.ofNat 12337243756422, Int.negSucc 13311591149829, Int.ofNat 14522858363983,
    Int.negSucc 14815680333204, Int.ofNat 14694538949659, Int.negSucc 13319832344984, Int.ofNat 10959047742245, Int.negSucc 7451795615107, Int.ofNat 2979347610378, Int.ofNat 1594298681446, Int.negSucc 6179188937812,
    Int.ofNat 8998536496223, Int.negSucc 10554631963592, Int.ofNat 9015222398078, Int.negSucc 6247697861035, Int.ofNat 1323532301194, Int.ofNat 2687357863744, Int.negSucc 6084952010660, Int.ofNat 6487024690814,
    Int.negSucc 4948840327591, Int.ofNat 1556898250147, Int.ofNat 1857288490030, Int.negSucc 3831977801668, Int.ofNat 3971297771193, Int.negSucc 1949391225677, Int.negSucc 306209138756, Int.ofNat 2390604863593,
    Int.negSucc 2444039681638, Int.ofNat 1661049213323, Int.ofNat 247269873797, Int.negSucc 1266058599722, Int.ofNat 1506352515262, Int.negSucc 975439322638, Int.negSucc 329296093140, Int.ofNat 451655701225,
    Int.negSucc 875115620913, Int.ofNat 122149719469, Int.ofNat 331182628525, Int.negSucc 315313368619, Int.ofNat 323444755125, Int.ofNat 364908433041, Int.negSucc 504254745499, Int.ofNat 451154243955,
    Int.ofNat 257694461107, Int.negSucc 680678608998, Int.ofNat 352398538190, Int.negSucc 72678733370, Int.negSucc 712923428423, Int.ofNat 235225368374, Int.ofNat 522784560178, Int.negSucc 255070451385,
    Int.negSucc 483599164612, Int.ofNat 550965845014, Int.ofNat 487651765444, Int.negSucc 507911230880, Int.negSucc 580149595476, Int.negSucc 430578912452, Int.ofNat 26433439963, Int.ofNat 512582812014,
    Int.ofNat 386438052284, Int.ofNat 210268364730, Int.ofNat 100789056784, Int.ofNat 17264849322, Int.ofNat 6296753506, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6245809177133, Int.negSucc 12422985495871, Int.ofNat 12250720851140, Int.negSucc 11909061533285, Int.ofNat 11326335318597, Int.negSucc 10496572640275, Int.ofNat 9196352913145, Int.negSucc 7597421013413,
    Int.ofNat 5325482467742, Int.negSucc 2876303749277, Int.negSucc 222197526409, Int.ofNat 3021789951823, Int.negSucc 6047104690717, Int.ofNat 7920110965272, Int.negSucc 9316386708717, Int.ofNat 8754456342493,
    Int.negSucc 7367824967559, Int.ofNat 4111649033351, Int.negSucc 804349007203, Int.negSucc 2957766905918, Int.ofNat 5115716531154, Int.negSucc 6091828104582, Int.ofNat 4714764336127, Int.negSucc 2319592166129,
    Int.negSucc 859055364802, Int.ofNat 3081050795493, Int.negSucc 3836887624811, Int.ofNat 2889242655314, Int.negSucc 553350949618, Int.negSucc 1329129461312, Int.ofNat 2860508272750, Int.negSucc 2072326095229,
    Int.ofNat 1010964423198, Int.ofNat 959470785800, Int.negSucc 1761457469695, Int.ofNat 1405731814270, Int.negSucc 652939821252, Int.negSucc 873674394922, Int.ofNat 877579470983, Int.negSucc 750214934243,
    Int.negSucc 239009176749, Int.ofNat 787249389598, Int.negSucc 593929976741, Int.negSucc 46127584600, Int.ofNat 853387714221, Int.negSucc 650245818997, Int.ofNat 320334740900, Int.ofNat 684368524180,
    Int.negSucc 860087701823, Int.negSucc 21238023654, Int.ofNat 252447379675, Int.negSucc 437825998565, Int.negSucc 163983396480, Int.ofNat 351726985851, Int.ofNat 88861093141, Int.negSucc 408209830162,
    Int.ofNat 220709950658, Int.ofNat 392923518960, Int.negSucc 59740527491, Int.negSucc 346232339013, Int.negSucc 760291369450, Int.negSucc 242586221930, Int.ofNat 473124384620, Int.ofNat 429302731219,
    Int.ofNat 304480340861, Int.ofNat 156313168053, Int.ofNat 30935272669, Int.ofNat 11893867734, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 356408139364, Int.ofNat 536160626899, Int.negSucc 176837699914, Int.negSucc 537085039750, Int.ofNat 1394973819773, Int.negSucc 2589857637419, Int.ofNat 3810150464503, Int.negSucc 5276128452380,
    Int.ofNat 6508513395912, Int.negSucc 7773573219538, Int.ofNat 8387698860501, Int.negSucc 8744865368353, Int.ofNat 8002103343478, Int.negSucc 6867647688951, Int.ofNat 4475105237138, Int.negSucc 2074420137119,
    Int.negSucc 1124686612569, Int.ofNat 3314666387197, Int.negSucc 5379982873047, Int.ofNat 5426137535773, Int.negSucc 4854130539086, Int.ofNat 2454635246628, Int.negSucc 166588634571, Int.negSucc 2241628120888,
    Int.ofNat 3385851467603, Int.negSucc 3062758190555, Int.ofNat 1896205280252, Int.ofNat 419393918791, Int.negSucc 1509423592032, Int.ofNat 2496914867856, Int.negSucc 1426728359249, Int.ofNat 369609858523,
    Int.ofNat 969748467657, Int.negSucc 1498620157036, Int.ofNat 860565433293, Int.negSucc 210600983665, Int.negSucc 782906738792, Int.ofNat 594038653556, Int.negSucc 273900955518, Int.negSucc 569983148121,
    Int.ofNat 551327563500, Int.negSucc 243944939513, Int.negSucc 373058178301, Int.ofNat 950450248227, Int.negSucc 228046270168, Int.negSucc 30007002379, Int.ofNat 555061532445, Int.negSucc 518344731646,
    Int.negSucc 239031480742, Int.ofNat 146709882843, Int.ofNat 40191175748, Int.negSucc 361727971951, Int.negSucc 166591771472, Int.ofNat 409776812803, Int.ofNat 11812180239, Int.negSucc 154939586700,
    Int.ofNat 21533994061, Int.ofNat 371272786643, Int.ofNat 34624608905, Int.negSucc 967990431998, Int.negSucc 505500766013, Int.ofNat 328406603072, Int.ofNat 413412189365, Int.ofNat 415257762568,
    Int.ofNat 229058401515, Int.ofNat 53159820775, Int.ofNat 21537544276, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3966213222474, Int.ofNat 7797940886674, Int.negSucc 8024007844481, Int.ofNat 7928375669979, Int.negSucc 8169873278062, Int.ofNat 7933033263211, Int.negSucc 7991239237252, Int.ofNat 7327968415867,
    Int.negSucc 6928726812661, Int.ofNat 5544225456533, Int.negSucc 4484630788309, Int.ofNat 2295259146152, Int.negSucc 705083150902, Int.negSucc 1867284411958, Int.ofNat 3300828742834, Int.negSucc 5233223088658,
    Int.ofNat 5444980098687, Int.negSucc 5620673998956, Int.ofNat 4026878540627, Int.negSucc 2335254912971, Int.negSucc 142360249991, Int.ofNat 2158982858013, Int.negSucc 3356043474002, Int.ofNat 3708523895633,
    Int.negSucc 2427119080770, Int.ofNat 1088780729515, Int.ofNat 1081843247200, Int.negSucc 1903321869299, Int.ofNat 2397439014140, Int.negSucc 1426330517473, Int.ofNat 323695020411, Int.ofNat 815733995824,
    Int.negSucc 1268957566403, Int.ofNat 965645414207, Int.negSucc 424807594298, Int.negSucc 340833783710, Int.ofNat 228606163934, Int.negSucc 417478855761, Int.negSucc 255508026664, Int.ofNat 65955220830,
    Int.ofNat 36152783688, Int.negSucc 37587481419, Int.ofNat 505068955102, Int.ofNat 31339061154, Int.ofNat 41558530151, Int.negSucc 3079333301, Int.negSucc 108526212849, Int.ofNat 90785894412,
    Int.negSucc 352209796576, Int.ofNat 190984638323, Int.negSucc 131870126559, Int.negSucc 600856032204, Int.ofNat 414927139730, Int.ofNat 480197347896, Int.negSucc 314641803903, Int.negSucc 415145974671,
    Int.ofNat 597060419286, Int.ofNat 404446696023, Int.negSucc 966038826367, Int.negSucc 670639916410, Int.ofNat 69905544132, Int.ofNat 313847482322, Int.ofNat 530906885762, Int.ofNat 316135982229,
    Int.ofNat 87649929069, Int.ofNat 37407313742, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 1571295815516, Int.negSucc 3516814320901, Int.ofNat 2851541828795, Int.negSucc 2933719281288, Int.ofNat 1949611820319, Int.negSucc 1718084043417, Int.ofNat 398640273681, Int.ofNat 132757182020,
    Int.negSucc 1706674168463, Int.ofNat 2394086815082, Int.negSucc 3939514069737, Int.ofNat 4428471925176, Int.negSucc 5426975545218, Int.ofNat 5207251212499, Int.negSucc 5091262189429, Int.ofNat 3818176347030,
    Int.negSucc 2443856367073, Int.ofNat 448752715971, Int.ofNat 1429967131158, Int.negSucc 2949691050237, Int.ofNat 3895142549112, Int.negSucc 3658474691843, Int.ofNat 2823305398586, Int.negSucc 939428551792,
    Int.negSucc 678232284025, Int.ofNat 2339175242896, Int.negSucc 2670390049713, Int.ofNat 2494016310186, Int.negSucc 1033501799061, Int.negSucc 160712908265, Int.ofNat 1475828065977, Int.negSucc 1713174776950,
    Int.ofNat 1276918774746, Int.negSucc 604000039604, Int.negSucc 611450868633, Int.ofNat 545338327519, Int.negSucc 922623176890, Int.ofNat 123482205129, Int.ofNat 234674868488, Int.negSucc 304104902738,
    Int.ofNat 474208243776, Int.ofNat 204169356135, Int.negSucc 354207499446, Int.ofNat 566588802540, Int.negSucc 271981950886, Int.negSucc 166693510816, Int.ofNat 672751032405, Int.negSucc 757289438837,
    Int.negSucc 150764167394, Int.ofNat 325197937006, Int.negSucc 585207866986, Int.ofNat 80143661774, Int.ofNat 635032543085, Int.negSucc 144765464941, Int.negSucc 634837509463, Int.ofNat 521592849427,
    Int.ofNat 578282894033, Int.negSucc 728664725102, Int.negSucc 654873705790, Int.negSucc 279970380906, Int.ofNat 120072091185, Int.ofNat 631642292496, Int.ofNat 408936670443, Int.ofNat 138720250952,
    Int.ofNat 62345522904, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1612969611318, Int.negSucc 3562219239522, Int.ofNat 3379321821667, Int.negSucc 3848995696352, Int.ofNat 3779997045273, Int.negSucc 4299088303055, Int.ofNat 4235608627547, Int.negSucc 4644120074749,
    Int.ofNat 4402996064323, Int.negSucc 4475744247735, Int.ofNat 3837489113864, Int.negSucc 3365633626765, Int.ofNat 2203437035461, Int.negSucc 1173806425000, Int.negSucc 336928059084, Int.ofNat 1542273109791,
    Int.negSucc 2790194113350, Int.ofNat 3418116391167, Int.negSucc 3588086416198, Int.ofNat 3021685151595, Int.negSucc 1805588038610, Int.ofNat 364222049630, Int.ofNat 1397855727913, Int.negSucc 2300802544955,
    Int.ofNat 3089986140433, Int.negSucc 2246668701147, Int.ofNat 1519538000392, Int.ofNat 359280088211, Int.negSucc 1318419442656, Int.ofNat 2061650800195, Int.negSucc 1860610908507, Int.ofNat 683161236479,
    Int.ofNat 23022068061, Int.negSucc 1303079443789, Int.ofNat 972992929133, Int.negSucc 751868575629, Int.negSucc 193027780076, Int.ofNat 838290582333, Int.negSucc 741993758884, Int.ofNat 336076441607,
    Int.ofNat 535887651621, Int.negSucc 879512288248, Int.ofNat 902370798161, Int.ofNat 83987747372, Int.negSucc 627516558151, Int.ofNat 867625665822, Int.negSucc 675075590977, Int.negSucc 585675768043,
    Int.ofNat 563471529203, Int.negSucc 180141869362, Int.negSucc 309214499114, Int.ofNat 345667489598, Int.ofNat 225971176106, Int.negSucc 470699846294, Int.ofNat 207890193789, Int.ofNat 442551062374,
    Int.negSucc 318903464064, Int.negSucc 424689334819, Int.negSucc 663727117886, Int.negSucc 152919903858, Int.ofNat 690776699621, Int.ofNat 491947837677, Int.ofNat 210820457800, Int.ofNat 99752836647,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1650354603230, Int.ofNat 2934472677301, Int.negSucc 3203740158340, Int.ofNat 2728015105351, Int.negSucc 2873787304163, Int.ofNat 2243596750176, Int.negSucc 2212962027627, Int.ofNat 1379561258481,
    Int.negSucc 1130441992440, Int.ofNat 99384511691, Int.ofNat 334932565526, Int.negSucc 1423470287060, Int.ofNat 1866932158393, Int.negSucc 2686420089472, Int.ofNat 2825167520202, Int.negSucc 2943209665242,
    Int.ofNat 2502436357871, Int.negSucc 1674294161713, Int.ofNat 756631035531, Int.ofNat 693725367242, Int.negSucc 1404430277528, Int.ofNat 2552618941470, Int.negSucc 2198240781083, Int.ofNat 2222485180269,
    Int.negSucc 772872112195, Int.negSucc 71494316181, Int.ofNat 1333786380838, Int.negSucc 1818791974458, Int.ofNat 1538254171439, Int.negSucc 1059321013149, Int.negSucc 287951823597, Int.ofNat 721176132650,
    Int.negSucc 1270195041429, Int.ofNat 642069063034, Int.negSucc 9985133814, Int.negSucc 789586589386, Int.ofNat 897185652155, Int.negSucc 535583107024, Int.negSucc 272757586590, Int.ofNat 1041487232317,
    Int.negSucc 806327388103, Int.ofNat 633510703672, Int.ofNat 548523036206, Int.negSucc 905791803940, Int.ofNat 495156372735, Int.negSucc 263018355058, Int.negSucc 588349620232, Int.ofNat 342616612032,
    Int.ofNat 167917661043, Int.negSucc 397473871093, Int.negSucc 157325967584, Int.ofNat 507486303737, Int.negSucc 4066955778, Int.negSucc 142629276536, Int.ofNat 34195537741, Int.ofNat 121829668862,
    Int.negSucc 26898617057, Int.negSucc 997348007480, Int.negSucc 458678594890, Int.ofNat 678784969548, Int.ofNat 543156592481, Int.ofNat 307764173773, Int.ofNat 153278748995, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 306347215193, Int.ofNat 291466792656, Int.negSucc 739763124738, Int.ofNat 560930474970, Int.negSucc 1105027215404, Int.ofNat 1067220939748, Int.negSucc 1645255239590, Int.ofNat 1715341417939,
    Int.negSucc 2212306990615, Int.ofNat 2306827830569, Int.negSucc 2544790672155, Int.ofNat 2533026708850, Int.negSucc 2309950120907, Int.ofNat 2072904628968, Int.negSucc 1281841366319, Int.ofNat 836453645335,
    Int.ofNat 363331780879, Int.negSucc 752090906121, Int.ofNat 1861226910662, Int.negSucc 1759926074202, Int.ofNat 2175679768689, Int.negSucc 1370495440438, Int.ofNat 928641202356, Int.ofNat 144938908326,
    Int.negSucc 835197556191, Int.ofNat 1274736441885, Int.negSucc 1365247958297, Int.ofNat 793340864481, Int.negSucc 291886848313, Int.negSucc 495414074943, Int.ofNat 617228805093, Int.negSucc 683161908735,
    Int.negSucc 18965090893, Int.ofNat 244422982976, Int.negSucc 790612756499, Int.ofNat 364985353512, Int.ofNat 57399948102, Int.negSucc 455784603306, Int.ofNat 1021371826790, Int.negSucc 287163002289,
    Int.ofNat 162259785351, Int.ofNat 469631586334, Int.negSucc 658693223264, Int.ofNat 79850661254, Int.negSucc 54091812682, Int.negSucc 113674356837, Int.negSucc 111578281160, Int.ofNat 60404944961,
    Int.negSucc 80263108133, Int.negSucc 455284697258, Int.ofNat 461816839007, Int.ofNat 467296700900, Int.negSucc 300499774790, Int.negSucc 455438903969, Int.ofNat 425926979898, Int.ofNat 411427061656,
    Int.negSucc 1192547952446, Int.negSucc 723716319102, Int.ofNat 570155275536, Int.ofNat 536783487336, Int.ofNat 431705789043, Int.ofNat 226268629469, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1299500211620, Int.negSucc 2534504933398, Int.ofNat 2611165573984, Int.negSucc 2529762055319, Int.ofNat 2615143928535, Int.negSucc 2457951837870, Int.ofNat 2516542819653, Int.negSucc 2203751034561,
    Int.ofNat 2177130504671, Int.negSucc 1633068134512, Int.ofNat 1468782741099, Int.negSucc 672588116996, Int.ofNat 378126530290, Int.ofNat 568748474718, Int.negSucc 867934593019, Int.ofNat 1706319187288,
    Int.negSucc 1767991075074, Int.ofNat 2162346517605, Int.negSucc 1762457108463, Int.ofNat 1540200378184, Int.negSucc 718218863381, Int.ofNat 124673214187, Int.ofNat 686593159769, Int.negSucc 1056681923087,
    Int.ofNat 1304725422849, Int.negSucc 1070868238342, Int.ofNat 648548901255, Int.negSucc 193183556138, Int.negSucc 401382277226, Int.ofNat 295214308655, Int.negSucc 607808927499, Int.negSucc 114581475507,
    Int.negSucc 54134589316, Int.negSucc 368581578107, Int.ofNat 183234156358, Int.ofNat 222318373678, Int.negSucc 67123612779, Int.ofNat 608413426553, Int.negSucc 139301215483, Int.ofNat 134539709923,
    Int.negSucc 18401416208, Int.negSucc 241805487555, Int.ofNat 198592688211, Int.negSucc 333877302397, Int.ofNat 327154595633, Int.negSucc 325121672945, Int.negSucc 445531214182, Int.ofNat 385574753186,
    Int.negSucc 293223827990, Int.ofNat 92291995586, Int.ofNat 625581668034, Int.negSucc 148619604093, Int.negSucc 770963416526, Int.ofNat 474780336621, Int.ofNat 723286885871, Int.negSucc 1187369191692,
    Int.negSucc 864550440880, Int.ofNat 351783589787, Int.ofNat 448532865850, Int.ofNat 582021667787, Int.ofNat 320985730177, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 446868455297, Int.ofNat 970991024031, Int.negSucc 789216771684, Int.ofNat 764685684573, Int.negSucc 470043621624, Int.ofNat 343444144697, Int.ofNat 68589285275, Int.negSucc 285593105769,
    Int.ofNat 795515491356, Int.negSucc 1054048854941, Int.ofNat 1593554519876, Int.negSucc 1782966946117, Int.ofNat 2223440446540, Int.negSucc 2173970308779, Int.ofNat 2358385086408, Int.negSucc 1906759841202,
    Int.ofNat 1746406632763, Int.negSucc 873400764948, Int.ofNat 473334313915, Int.ofNat 561901076214, Int.negSucc 877663433548, Int.ofNat 1573684632357, Int.negSucc 1479499035278, Int.ofNat 1412572271666,
    Int.negSucc 962248748613, Int.ofNat 202507949639, Int.ofNat 61420153911, Int.negSucc 912480013553, Int.ofNat 499542331063, Int.negSucc 853616356032, Int.ofNat 59545265440, Int.ofNat 94376395770,
    Int.negSucc 374758016916, Int.ofNat 596661248358, Int.negSucc 52828593940, Int.ofNat 48807075649, Int.ofNat 546763079509, Int.negSucc 593326358958, Int.ofNat 513120455533, Int.negSucc 165913294590,
    Int.negSucc 254420215652, Int.ofNat 742135785782, Int.negSucc 797192173395, Int.ofNat 233018603393, Int.negSucc 61863840911, Int.negSucc 877910886011, Int.ofNat 599791787822, Int.ofNat 191256796269,
    Int.negSucc 345302641292, Int.ofNat 363390356491, Int.ofNat 237057138129, Int.negSucc 736633206655, Int.ofNat 260590953797, Int.ofNat 771513507492, Int.negSucc 974059890783, Int.negSucc 814440020740,
    Int.ofNat 30565535209, Int.ofNat 262630756931, Int.ofNat 754352528251, Int.ofNat 437707813879, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 969216145264, Int.ofNat 2116998707030, Int.negSucc 1982431707888, Int.ofNat 2217494117889, Int.negSucc 2092157536236, Int.ofNat 2373278164285, Int.negSucc 2198148201752, Int.ofNat 2489165765643,
    Int.negSucc 2181891947273, Int.ofNat 2422346493031, Int.negSucc 1892521595022, Int.ofNat 2013999679951, Int.negSucc 1205987473714, Int.ofNat 1171533037976, Int.negSucc 136216606531, Int.negSucc 7363165908,
    Int.ofNat 1045414867500, Int.negSucc 1147129864907, Int.ofNat 1807191082637, Int.negSucc 1689187395642, Int.ofNat 1618843115390, Int.negSucc 1261293557853, Int.ofNat 448849784012, Int.negSucc 134176134294,
    Int.negSucc 912930483446, Int.ofNat 756287417405, Int.negSucc 1299234786804, Int.ofNat 586955080204, Int.negSucc 346067298312, Int.negSucc 350590685440, Int.ofNat 816089540949, Int.negSucc 768569923450,
    Int.ofNat 682380174432, Int.ofNat 37228929871, Int.negSucc 548449830254, Int.ofNat 1018949020276, Int.negSucc 915821486361, Int.ofNat 620247138446, Int.ofNat 350119396452, Int.negSucc 758714600487,
    Int.ofNat 1037963939934, Int.negSucc 895694164225, Int.negSucc 314776895658, Int.ofNat 428146972052, Int.negSucc 817943022643, Int.ofNat 377129725110, Int.ofNat 576613058326, Int.negSucc 530918079675,
    Int.negSucc 125955436636, Int.ofNat 626620741479, Int.negSucc 368864284907, Int.negSucc 100942306643, Int.ofNat 517579437607, Int.negSucc 611439543663, Int.negSucc 551287206709, Int.negSucc 362670026652,
    Int.negSucc 21077761098, Int.ofNat 940116932514, Int.ofNat 573883578197, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 843807281902, Int.negSucc 1149599120278, Int.ofNat 1627305197318, Int.negSucc 1020402265214, Int.ofNat 1434063449662, Int.negSucc 744128532579, Int.ofNat 1078126680559, Int.negSucc 300110330541,
    Int.ofNat 535468096262, Int.ofNat 303216940925, Int.negSucc 171610766654, Int.ofNat 983362027358, Int.negSucc 925785560281, Int.ofNat 1547613967333, Int.negSucc 1491251543593, Int.ofNat 1714230999933,
    Int.negSucc 1573326528421, Int.ofNat 1247152092984, Int.negSucc 1003170706818, Int.ofNat 196749094831, Int.ofNat 16748929999, Int.negSucc 919893978978, Int.ofNat 843952296698, Int.negSucc 1303179602227,
    Int.ofNat 780780356046, Int.negSucc 549242527978, Int.negSucc 183799628375, Int.ofNat 680575711355, Int.negSucc 1037010149791, Int.ofNat 1008102450406, Int.negSucc 628797973247, Int.negSucc 70786274029,
    Int.ofNat 762885957458, Int.negSucc 1132910338691, Int.ofNat 1326951294139, Int.negSucc 487378833957, Int.ofNat 90103742847, Int.ofNat 962919551781, Int.negSucc 1186958758972, Int.ofNat 690338554574,
    Int.negSucc 472882570777, Int.negSucc 737165425683, Int.ofNat 664257824284, Int.negSucc 326548958009, Int.negSucc 82191407638, Int.ofNat 523326237485, Int.negSucc 327458328264, Int.negSucc 479588118619,
    Int.ofNat 778641493271, Int.ofNat 119002721330, Int.negSucc 420426909733, Int.ofNat 52911904670, Int.negSucc 213238721825, Int.negSucc 115122639477, Int.negSucc 775222611957, Int.negSucc 382350773282,
    Int.ofNat 1126773235756, Int.ofNat 723592337727, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 461551763271, Int.negSucc 637234521229, Int.ofNat 962917588981, Int.negSucc 735173320041, Int.ofNat 1071590706046, Int.negSucc 910058131467, Int.ofNat 1213617029456, Int.negSucc 1112899951685,
    Int.ofNat 1322260668180, Int.negSucc 1259154810471, Int.ofNat 1299779447524, Int.negSucc 1234725169453, Int.ofNat 1040996385599, Int.negSucc 934872636271, Int.ofNat 495369194185, Int.negSucc 346099536398,
    Int.negSucc 241682533097, Int.ofNat 358635460576, Int.negSucc 872522385208, Int.ofNat 806516377381, Int.negSucc 992751490272, Int.ofNat 615907038700, Int.negSucc 405393632319, Int.negSucc 214614051138,
    Int.ofNat 521533719828, Int.negSucc 1039303421109, Int.ofNat 923343469095, Int.negSucc 934306868626, Int.ofNat 245189611845, Int.ofNat 266698861256, Int.negSucc 848758036474, Int.ofNat 1357363945724,
    Int.negSucc 915295259453, Int.ofNat 908854636609, Int.ofNat 282444290357, Int.negSucc 613448126884, Int.ofNat 976191678995, Int.negSucc 1053070673934, Int.ofNat 72904765751, Int.ofNat 57563332143,
    Int.negSucc 610680490456, Int.ofNat 430177812149, Int.ofNat 111450287158, Int.negSucc 372100323441, Int.ofNat 77344391158, Int.ofNat 108830633914, Int.negSucc 430963788813, Int.ofNat 596888732242,
    Int.ofNat 433883913582, Int.negSucc 526668797163, Int.negSucc 429634164347, Int.ofNat 86669455221, Int.ofNat 394523848134, Int.negSucc 1141298221610, Int.negSucc 780352673631, Int.ofNat 1298972103029,
    Int.ofNat 877548154264, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 380213599910, Int.ofNat 781292309029, Int.negSucc 746017003978, Int.ofNat 744219287395, Int.negSucc 694875807291, Int.ofNat 656447456843, Int.negSucc 586040533469, Int.ofNat 496418732474,
    Int.negSucc 395363718320, Int.ofNat 248361854832, Int.negSucc 115539170621, Int.negSucc 74495899696, Int.ofNat 214594194135, Int.negSucc 403454790086, Int.ofNat 485324469502, Int.negSucc 606431558838,
    Int.ofNat 529169942933, Int.negSucc 534141759544, Int.ofNat 211410928159, Int.negSucc 139740091586, Int.negSucc 406928413866, Int.ofNat 385376372462, Int.negSucc 953016653859, Int.ofNat 625672705280,
    Int.negSucc 892378585275, Int.ofNat 259068247766, Int.negSucc 32667496542, Int.negSucc 482503932052, Int.ofNat 1011572610073, Int.negSucc 810072428933, Int.ofNat 1163173198006, Int.negSucc 236812501701,
    Int.ofNat 146978168810, Int.ofNat 560198603903, Int.negSucc 824483596866, Int.ofNat 490693589884, Int.negSucc 547125507552, Int.negSucc 147706793478, Int.ofNat 192422725052, Int.negSucc 142559195933,
    Int.negSucc 9414979676, Int.ofNat 75812994916, Int.negSucc 248237718792, Int.negSucc 363693606060, Int.ofNat 446609267269, Int.negSucc 12583097262, Int.ofNat 197092137075, Int.ofNat 376820584526,
    Int.negSucc 354513279930, Int.negSucc 716881869756, Int.ofNat 180610905717, Int.ofNat 844013853696, Int.negSucc 1395952463036, Int.negSucc 1159230159880, Int.ofNat 1440523442971, Int.ofNat 1023806179975,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 64002460802, Int.ofNat 23644776157, Int.ofNat 107852477353, Int.ofNat 55103906158, Int.ofNat 48485546833, Int.ofNat 112766057382, Int.negSucc 44716051294, Int.ofNat 182012667790,
    Int.negSucc 156510297865, Int.ofNat 232879166078, Int.negSucc 255761608371, Int.ofNat 218029514640, Int.negSucc 295622990476, Int.ofNat 84814257448, Int.negSucc 229528443450, Int.negSucc 188714145011,
    Int.negSucc 48114328044, Int.negSucc 538742674419, Int.ofNat 177923006908, Int.negSucc 781612069848, Int.ofNat 295785067816, Int.negSucc 675010583018, Int.ofNat 163408291802, Int.negSucc 117488576900,
    Int.negSucc 184083308196, Int.ofNat 627210309234, Int.negSucc 464087548283, Int.ofNat 982060702190, Int.negSucc 372362988715, Int.ofNat 573304427686, Int.ofNat 23412636656, Int.negSucc 216513082724,
    Int.ofNat 287194333940, Int.negSucc 550294592129, Int.ofNat 227306222976, Int.negSucc 263691072676, Int.ofNat 152802071630, Int.negSucc 90473336572, Int.ofNat 73975338645, Int.negSucc 192113078329,
    Int.negSucc 363360828988, Int.ofNat 153760601112, Int.negSucc 397063751230, Int.ofNat 435727398821, Int.ofNat 461254635242, Int.negSucc 163400941745, Int.negSucc 33581325656, Int.ofNat 18513458080,
    Int.negSucc 672384783970, Int.ofNat 26988439224, Int.ofNat 1106761700896, Int.negSucc 1490564686961, Int.negSucc 1458852439306, Int.ofNat 1536858332328, Int.ofNat 1149170202013, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12094142437, Int.negSucc 215672244730, Int.ofNat 21503403450, Int.negSucc 237036610665, Int.ofNat 10159813396, Int.negSucc 272214404223, Int.negSucc 19341059201, Int.negSucc 305496665277,
    Int.negSucc 80660091539, Int.negSucc 313698626860, Int.negSucc 185448558799, Int.negSucc 271480490974, Int.negSucc 330786834412, Int.negSucc 164228213344, Int.negSucc 482123137543, Int.negSucc 6703442871,
    Int.negSucc 563244801724, Int.ofNat 144146456244, Int.negSucc 475426636454, Int.ofNat 202634497174, Int.negSucc 163351666820, Int.ofNat 106605846735, Int.ofNat 294901707802, Int.negSucc 115428608435,
    Int.ofNat 662514660759, Int.negSucc 328008841987, Int.ofNat 681759882737, Int.negSucc 369187145258, Int.ofNat 323058858851, Int.negSucc 169733681058, Int.negSucc 134471359254, Int.ofNat 197564693202,
    Int.negSucc 391959046790, Int.ofNat 513758183803, Int.negSucc 437564975980, Int.ofNat 412750151918, Int.negSucc 329544618523, Int.negSucc 259543271846, Int.ofNat 61443148280, Int.negSucc 713199564340,
    Int.ofNat 446300929162, Int.ofNat 30709705663, Int.ofNat 100371315698, Int.ofNat 622127347051, Int.negSucc 248715543784, Int.negSucc 567317216161, Int.ofNat 407731654723, Int.negSucc 301315553872,
    Int.negSucc 332942369196, Int.ofNat 1105428886495, Int.negSucc 1405229253720, Int.negSucc 1628190491386, Int.ofNat 1577478850022, Int.ofNat 1241103818174, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 227691044062, Int.negSucc 106474272502, Int.negSucc 444392759390, Int.negSucc 129922288554, Int.negSucc 407500037609, Int.negSucc 178756818223, Int.negSucc 334347803037, Int.negSucc 254144472097,
    Int.negSucc 212969372917, Int.negSucc 350873075827, Int.negSucc 39081205630, Int.negSucc 449603899086, Int.ofNat 170555607599, Int.negSucc 510631931484, Int.ofNat 365661759598, Int.negSucc 477044586484,
    Int.ofNat 462600217429, Int.negSucc 296891242750, Int.ofNat 372581557760, Int.ofNat 34073310100, Int.ofNat 63707472365, Int.ofNat 429603440598, Int.negSucc 367565222999, Int.ofNat 714429482628,
    Int.negSucc 679140167736, Int.ofNat 705509150134, Int.negSucc 592115024304, Int.ofNat 344375403423, Int.negSucc 28759141504, Int.negSucc 218708999436, Int.ofNat 667672442296, Int.negSucc 665859844884,
    Int.ofNat 828843035492, Int.negSucc 664642831276, Int.ofNat 98950978420, Int.negSucc 129566058373, Int.negSucc 800100733139, Int.ofNat 466467302809, Int.negSucc 546899678154, Int.ofNat 342197351407,
    Int.ofNat 571700570493, Int.negSucc 280155209388, Int.ofNat 315519843800, Int.ofNat 5838637432, Int.negSucc 916338871314, Int.ofNat 611073004672, Int.ofNat 250255070402, Int.negSucc 788806120568,
    Int.ofNat 838668992276, Int.negSucc 1154112934104, Int.negSucc 1637564356324, Int.ofNat 1557830413507, Int.ofNat 1289774556142, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 283822272453, Int.ofNat 362637155574, Int.negSucc 581732933570, Int.ofNat 410701167961, Int.negSucc 620634539746, Int.ofNat 499713431865, Int.negSucc 672985758800, Int.ofNat 611675500252,
    Int.negSucc 716290276083, Int.ofNat 711903559843, Int.negSucc 714311645380, Int.ofNat 745592679161, Int.negSucc 619621418790, Int.ofNat 644588044776, Int.negSucc 387572782835, Int.ofNat 353737335663,
    Int.negSucc 5795461341, Int.negSucc 120062663597, Int.ofNat 466888332002, Int.negSucc 653397095628, Int.ofNat 876809148356, Int.negSucc 995378849415, Int.ofNat 1007423289379, Int.negSucc 866165121148,
    Int.ofNat 694996966138, Int.negSucc 183323934856, Int.negSucc 5558938903, Int.ofNat 710083731070, Int.negSucc 730216421987, Int.ofNat 1106223299036, Int.negSucc 956533701419, Int.ofNat 507158457380,
    Int.negSucc 437539740488, Int.negSucc 613244349302, Int.ofNat 376339308860, Int.negSucc 928481229235, Int.ofNat 567110879424, Int.ofNat 74571338889, Int.negSucc 87921888840, Int.ofNat 766046473165,
    Int.negSucc 383491025870, Int.negSucc 288400317685, Int.ofNat 452753338547, Int.negSucc 872236330519, Int.ofNat 506268719660, Int.ofNat 761583033785, Int.negSucc 1199876709232, Int.ofNat 381583528251,
    Int.negSucc 781996960008, Int.negSucc 1486014876953, Int.ofNat 1480137374087, Int.ofNat 1289774556142, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 437531796929, Int.negSucc 885100895238, Int.ofNat 858647502770, Int.negSucc 850712708039, Int.ofNat 802319624951, Int.negSucc 769925027467, Int.ofNat 686160454110, Int.negSucc 621051494362,
    Int.ofNat 482555365093, Int.negSucc 379237197024, Int.ofNat 168175926652, Int.negSucc 29881640983, Int.negSucc 254499800447, Int.ofNat 409862586823, Int.negSucc 728387430620, Int.ofNat 866503748980,
    Int.negSucc 1119685337307, Int.ofNat 1198728065175, Int.negSucc 1232003807045, Int.ofNat 1226059941218, Int.negSucc 891202245265, Int.ofNat 820076524921, Int.negSucc 102647283214, Int.ofNat 40759750273,
    Int.ofNat 805814489490, Int.negSucc 774845219289, Int.ofNat 1242365061865, Int.negSucc 1120093771558, Int.ofNat 762881572347, Int.negSucc 691325369718, Int.negSucc 348738367782, Int.ofNat 193752008459,
    Int.negSucc 1014316391647, Int.ofNat 666146785288, Int.negSucc 413008485781, Int.ofNat 195951823379, Int.ofNat 652203216109, Int.negSucc 474634218254, Int.ofNat 418304562371, Int.negSucc 83513319906,
    Int.negSucc 815510157139, Int.ofNat 821685999746, Int.negSucc 440230238693, Int.ofNat 106365945449, Int.ofNat 1035340465277, Int.negSucc 1443061959333, Int.negSucc 140262841425, Int.negSucc 353096341549,
    Int.negSucc 1201463112150, Int.ofNat 1352991100006, Int.ofNat 1241103818174, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 892557628910, Int.negSucc 2007895917986, Int.ofNat 1826245615436, Int.negSucc 2097707472108, Int.ofNat 1940894185120, Int.negSucc 2256605124540, Int.ofNat 2100537927535, Int.negSucc 2437674672863,
    Int.ofNat 2251303154531, Int.negSucc 2560171671365, Int.ofNat 2309580963550, Int.negSucc 2507539763978, Int.ofNat 2167299969471, Int.negSucc 2144320396101, Int.ofNat 1718397204302, Int.negSucc 1367153626804,
    Int.ofNat 914815206119, Int.negSucc 194174291672, Int.negSucc 157004110365, Int.ofNat 1137322390267, Int.negSucc 1222564395814, Int.ofNat 2149432959995, Int.negSucc 1866031673971, Int.ofNat 2293912544449,
    Int.negSucc 1738373580184, Int.ofNat 1347919244873, Int.negSucc 866020745717, Int.negSucc 186869766909, Int.ofNat 198600439354, Int.negSucc 1185674238382, Int.ofNat 701178655284, Int.negSucc 843669165201,
    Int.ofNat 422800399496, Int.ofNat 194002340108, Int.ofNat 61351672537, Int.ofNat 226684761580, Int.ofNat 398225130982, Int.negSucc 1010491366138, Int.ofNat 895199034111, Int.negSucc 1077973695246,
    Int.ofNat 115814603134, Int.ofNat 1254692678369, Int.negSucc 1532207641334, Int.ofNat 2087577479765, Int.negSucc 1394166214986, Int.negSucc 950696547306, Int.ofNat 692619377334, Int.negSucc 1711169467375,
    Int.ofNat 1189795398895, Int.ofNat 1149170202013, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r1_e0_M : List (List Int) := c2_HH_5_r1_e0_p0 ++ c2_HH_5_r1_e0_p1 ++ c2_HH_5_r1_e0_p2 ++ c2_HH_5_r1_e0_p3 ++ c2_HH_5_r1_e0_p4 ++ c2_HH_5_r1_e0_p5 ++ c2_HH_5_r1_e0_p6
private def c2_HH_5_r1_e0 : List (List Int) × Nat := (c2_HH_5_r1_e0_M, 202957887603140973)
private def c2_HH_5_r1 : List (List (List Int) × Nat) := [c2_HH_5_r1_e0]

private def c2_HH_5_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 715972414657270644, Int.ofNat 1356923440456678476, Int.negSucc 1150032959886988968, Int.ofNat 859702222830847751, Int.negSucc 548808129581900051, Int.ofNat 275428994823618198, Int.negSucc 77388794826062095, Int.negSucc 34342591845143640,
    Int.ofNat 72413947721376324, Int.negSucc 63011610453594448, Int.ofNat 34037126546364819, Int.negSucc 6231037746506395, Int.negSucc 10359118617241756, Int.ofNat 14946423456967666, Int.negSucc 11860072657380986, Int.ofNat 6314876202792415,
    Int.negSucc 1808774800931126, Int.negSucc 483834940116518, Int.ofNat 992058974983218, Int.negSucc 668636424506502, Int.ofNat 247032392022274, Int.negSucc 19618132444707, Int.negSucc 29283812412813, Int.ofNat 9422675648756,
    Int.ofNat 6870476576076, Int.negSucc 5660218347756, Int.negSucc 700957834943, Int.ofNat 2569059698969, Int.negSucc 820029712336, Int.negSucc 926939243962, Int.ofNat 653135709385, Int.ofNat 100608798131,
    Int.negSucc 483788598439, Int.ofNat 118227478194, Int.ofNat 192258388594, Int.negSucc 156999943923, Int.ofNat 50174819051, Int.ofNat 135098162192, Int.ofNat 9369988302, Int.ofNat 41543170461,
    Int.ofNat 36978886872, Int.ofNat 20165354317, Int.negSucc 14176909768, Int.negSucc 67206641829, Int.negSucc 20730949811, Int.negSucc 38118738627, Int.negSucc 82621057824, Int.ofNat 15357189305,
    Int.ofNat 27512396979, Int.negSucc 16341997778, Int.ofNat 62613558826, Int.ofNat 65895982113, Int.negSucc 11973405272, Int.negSucc 191845224, Int.ofNat 19837332655, Int.negSucc 45213228039,
    Int.negSucc 68928690988, Int.ofNat 4178048984, Int.ofNat 20002319622, Int.negSucc 20644022555, Int.ofNat 6271700600, Int.ofNat 63589037733, Int.ofNat 49389267442, Int.negSucc 32192002810,
    Int.negSucc 69949031353, Int.negSucc 27035423018, Int.ofNat 20516850138, Int.ofNat 30564343709, Int.ofNat 6180212051, Int.negSucc 17834076711, Int.negSucc 15791523276, Int.negSucc 4186194297,
    Int.ofNat 7486205269, Int.ofNat 12255650737, Int.ofNat 10110626840, Int.ofNat 6899931289, Int.ofNat 3490145465, Int.ofNat 1642467390, Int.ofNat 612991463, Int.ofNat 219651219
],
  [
    Int.ofNat 1206702750730187720, Int.negSucc 2281536409748548746, Int.ofNat 1918622948185864052, Int.negSucc 1411618811077183612, Int.ofNat 872920487356024056, Int.negSucc 405422431572020145, Int.ofNat 74728452250720680, Int.ofNat 102284646820328386,
    Int.negSucc 150927828807414256, Int.ofNat 119882575296675202, Int.negSucc 59578365433387515, Int.ofNat 6348092491997678, Int.ofNat 23427999148807046, Int.negSucc 30102973437668330, Int.ofNat 22808118910551834, Int.negSucc 11622860017278941,
    Int.ofNat 2974526664263496, Int.ofNat 1219903016779771, Int.negSucc 2001757456919724, Int.ofNat 1279324465053014, Int.negSucc 445113544591828, Int.ofNat 19410295309097, Int.ofNat 60781585261101, Int.negSucc 16551668856873,
    Int.negSucc 14588063071894, Int.ofNat 10633237131124, Int.ofNat 1885119935008, Int.negSucc 5425222043137, Int.ofNat 1244274614250, Int.ofNat 1775862709619, Int.negSucc 1622641511239, Int.negSucc 294343648715,
    Int.ofNat 723089646129, Int.negSucc 258862078711, Int.negSucc 288215734787, Int.ofNat 255427768106, Int.ofNat 217320395473, Int.negSucc 104077765043, Int.ofNat 123144966852, Int.ofNat 260544498268,
    Int.negSucc 77587377617, Int.ofNat 6845466676, Int.ofNat 74942119793, Int.negSucc 165252946090, Int.negSucc 87000149749, Int.negSucc 42910637093, Int.negSucc 137781768014, Int.negSucc 13867347074,
    Int.ofNat 60324522047, Int.ofNat 617987515, Int.ofNat 93567710963, Int.ofNat 139976393226, Int.negSucc 14041968567, Int.negSucc 12047997453, Int.ofNat 41641385698, Int.negSucc 92092933182,
    Int.negSucc 128561169972, Int.negSucc 190022199, Int.ofNat 38444756182, Int.negSucc 32532271537, Int.ofNat 6128085391, Int.ofNat 131478210461, Int.ofNat 94461195049, Int.negSucc 64040128786,
    Int.negSucc 135199267065, Int.negSucc 62278471711, Int.ofNat 48316642799, Int.ofNat 60463764815, Int.ofNat 7439083100, Int.negSucc 30219205188, Int.negSucc 35048058901, Int.negSucc 7298318113,
    Int.ofNat 15846013151, Int.ofNat 23288707882, Int.ofNat 21216263197, Int.ofNat 13114619347, Int.ofNat 7272983658, Int.ofNat 3123538744, Int.ofNat 1271276299, Int.ofNat 417500031
],
  [
    Int.negSucc 621949145997840619, Int.ofNat 1160458035509229530, Int.negSucc 932927103476782077, Int.ofNat 621452918238409562, Int.negSucc 302381455407603592, Int.ofNat 43013441702779863, Int.ofNat 117715298701579265, Int.negSucc 175959190434736810,
    Int.ofNat 156394632213952055, Int.negSucc 97195157674069286, Int.ofNat 34011241990376523, Int.ofNat 10702035369860144, Int.negSucc 30322991756673525, Int.ofNat 30028396729609797, Int.negSucc 19847050932681310, Int.ofNat 8645100391886405,
    Int.negSucc 1162365329741296, Int.negSucc 1882624926950397, Int.ofNat 2011253831373461, Int.negSucc 1094991744245758, Int.ofNat 303171537863978, Int.ofNat 35260052661824, Int.negSucc 64476967758301, Int.ofNat 9147617617349,
    Int.ofNat 17263269817529, Int.negSucc 9396867302078, Int.negSucc 3270203148424, Int.ofNat 5099469513243, Int.negSucc 875982017836, Int.negSucc 2153194456698, Int.ofNat 1099754458743, Int.ofNat 425905045630,
    Int.negSucc 966460766257, Int.ofNat 134191176514, Int.ofNat 430958969478, Int.negSucc 276993047858, Int.ofNat 64149435921, Int.ofNat 267311427201, Int.ofNat 42854568976, Int.ofNat 71376533587,
    Int.ofNat 62341712973, Int.ofNat 50266576636, Int.negSucc 32388410804, Int.negSucc 141640643170, Int.negSucc 37223062995, Int.negSucc 75743766599, Int.negSucc 166304404252, Int.ofNat 34457903515,
    Int.ofNat 56949149029, Int.negSucc 32759831187, Int.ofNat 127511934685, Int.ofNat 130496955779, Int.negSucc 27252062982, Int.ofNat 517162997, Int.ofNat 38377496683, Int.negSucc 93387784517,
    Int.negSucc 136339109335, Int.ofNat 11095568689, Int.ofNat 39745322770, Int.negSucc 41918080764, Int.ofNat 15202648592, Int.ofNat 128660552279, Int.ofNat 95561202668, Int.negSucc 67886296519,
    Int.negSucc 140004154042, Int.negSucc 51207768240, Int.ofNat 43007714512, Int.ofNat 60336421101, Int.ofNat 11116760881, Int.negSucc 36262802891, Int.negSucc 31318103562, Int.negSucc 7594463425,
    Int.ofNat 15365332232, Int.ofNat 24586529652, Int.ofNat 20091027488, Int.ofNat 13604587963, Int.ofNat 6855722070, Int.ofNat 3203777551, Int.ofNat 1193079785, Int.ofNat 424368193
],
  [
    Int.negSucc 92101322509734837, Int.ofNat 204766001212276158, Int.negSucc 257023544017561758, Int.ofNat 316878364415280814, Int.negSucc 356143923801894727, Int.ofNat 354480168837946101, Int.negSucc 307250752171741112, Int.ofNat 226135510784366255,
    Int.negSucc 132958053293363341, Int.ofNat 50260048655697082, Int.ofNat 6853803582144429, Int.negSucc 34361718483707086, Int.ofNat 37864344010934471, Int.negSucc 27820998447806129, Int.ofNat 14352889598959015, Int.negSucc 3901270882992512,
    Int.negSucc 1454606105139359, Int.ofNat 2694908503693854, Int.negSucc 1897621141209310, Int.ofNat 767346156047429, Int.negSucc 84682528875119, Int.negSucc 107607237331039, Int.ofNat 63130141596804, Int.ofNat 3807834941877,
    Int.negSucc 20428440352199, Int.ofNat 6245650981775, Int.ofNat 5426061661468, Int.negSucc 5120547588378, Int.negSucc 296873932221, Int.ofNat 2279565210451, Int.negSucc 1158214600977, Int.negSucc 718987410179,
    Int.ofNat 694625040278, Int.negSucc 29560141041, Int.negSucc 370938888052, Int.ofNat 186980110955, Int.ofNat 298879303910, Int.negSucc 102919478694, Int.ofNat 83561830249, Int.ofNat 273753316680,
    Int.negSucc 67554563616, Int.negSucc 10021873797, Int.ofNat 65269052503, Int.negSucc 158362887894, Int.negSucc 86746017519, Int.negSucc 52009770499, Int.negSucc 129532413966, Int.negSucc 3360645173,
    Int.ofNat 54199058559, Int.ofNat 5013993696, Int.ofNat 101078301148, Int.ofNat 132167637107, Int.negSucc 18235550330, Int.negSucc 9233970164, Int.ofNat 37721612796, Int.negSucc 98661601437,
    Int.negSucc 124482120120, Int.ofNat 6338108769, Int.ofNat 35961987341, Int.negSucc 33150168469, Int.ofNat 11997769653, Int.ofNat 133947793684, Int.ofNat 88168195872, Int.negSucc 71755235825,
    Int.negSucc 134311369717, Int.negSucc 56694847881, Int.ofNat 51412818987, Int.ofNat 59828077984, Int.ofNat 4421015853, Int.negSucc 31469549825, Int.negSucc 34084358770, Int.negSucc 6103703741,
    Int.ofNat 16793966170, Int.ofNat 23407686359, Int.ofNat 20901275535, Int.ofNat 12780481749, Int.ofNat 6986994213, Int.ofNat 2984073547, Int.ofNat 1197279082, Int.ofNat 391824536
],
  [
    Int.ofNat 671835870707865199, Int.negSucc 1306156782925064552, Int.ofNat 1197441556497243060, Int.negSucc 1029022880943439327, Int.ofNat 819674891039073055, Int.negSucc 593755270581226920, Int.ofNat 377635959065401716, Int.negSucc 194688607395076983,
    Int.ofNat 60332629730649994, Int.ofNat 20967817553403895, Int.negSucc 55479914576524145, Int.ofNat 56839839797211284, Int.negSucc 40968566493521493, Int.ofNat 21317969676369934, Int.negSucc 6084992055264843, Int.negSucc 2046175223296922,
    Int.ofNat 4257829453905851, Int.negSucc 3275185765815364, Int.ofNat 1522527726336321, Int.negSucc 291241216512420, Int.negSucc 175737566683044, Int.ofNat 172925307981267, Int.negSucc 47755167091857, Int.negSucc 22189890104017,
    Int.ofNat 22737262899507, Int.negSucc 1693899749181, Int.negSucc 8002239392779, Int.ofNat 4035627604997, Int.ofNat 1463301786684, Int.negSucc 2707573722995, Int.ofNat 321490515808, Int.ofNat 1022972785805,
    Int.negSucc 860933810174, Int.negSucc 181923972598, Int.ofNat 527063792849, Int.negSucc 142475012585, Int.negSucc 34500969280, Int.ofNat 242300039188, Int.ofNat 116931292103, Int.ofNat 43168268214,
    Int.ofNat 23403631000, Int.ofNat 77781827859, Int.negSucc 41412278662, Int.negSucc 162784071884, Int.negSucc 26311073721, Int.negSucc 73316342682, Int.negSucc 167927711094, Int.ofNat 44337998282,
    Int.ofNat 62372129618, Int.negSucc 31888903571, Int.ofNat 133438771712, Int.ofNat 125913174574, Int.negSucc 36435139332, Int.ofNat 3164611410, Int.ofNat 33934020093, Int.negSucc 101792416947,
    Int.negSucc 131052405722, Int.ofNat 18915873895, Int.ofNat 38590733708, Int.negSucc 43340854085, Int.ofNat 23315805691, Int.ofNat 132503104449, Int.ofNat 85412928187, Int.negSucc 78036008829,
    Int.negSucc 139690175139, Int.negSucc 42546644018, Int.ofNat 48663597306, Int.ofNat 57690642765, Int.ofNat 7343802610, Int.negSucc 37859651920, Int.negSucc 30422779066, Int.negSucc 5265180112,
    Int.ofNat 16503859124, Int.ofNat 24757344774, Int.ofNat 19683167039, Int.ofNat 13020159819, Int.ofNat 6489258315, Int.ofNat 2968937517, Int.ofNat 1098507702, Int.ofNat 382084184
],
  [
    Int.negSucc 934963515909337564, Int.ofNat 1794588097057949377, Int.negSucc 1582445085834519179, Int.ofNat 1271662801310624382, Int.negSucc 915314855084473222, Int.ofNat 568767217800342992, Int.negSucc 277397412564965231, Int.ofNat 68017606470848847,
    Int.ofNat 53920349250571976, Int.negSucc 101173927436760006, Int.ofNat 97356617843067959, Int.negSucc 68265175522640650, Int.ofNat 34799259536748703, Int.negSucc 9310958827848394, Int.negSucc 4336402804793668, Int.ofNat 8129945808034597,
    Int.negSucc 6434344259987724, Int.ofNat 3230849418441907, Int.negSucc 794195144437621, Int.negSucc 292480647497931, Int.ofNat 422772867457478, Int.negSucc 200723095560016, Int.ofNat 12192620663062, Int.ofNat 43203820317975,
    Int.negSucc 21429284106928, Int.negSucc 5536856868484, Int.ofNat 10385607122384, Int.negSucc 2727748839022, Int.negSucc 3311721345395, Int.ofNat 2577677659787, Int.ofNat 41903585381, Int.negSucc 1387230709947,
    Int.ofNat 443922170016, Int.ofNat 432278043175, Int.negSucc 448504731892, Int.ofNat 10513863489, Int.ofNat 434865155766, Int.negSucc 69083053934, Int.ofNat 3108442277, Int.ofNat 282221297610,
    Int.negSucc 38478546212, Int.negSucc 38962303461, Int.ofNat 38590264958, Int.negSucc 142533973490, Int.negSucc 82656986774, Int.negSucc 72073993965, Int.negSucc 113005412440, Int.ofNat 19077603646,
    Int.ofNat 41184718981, Int.ofNat 13308202725, Int.ofNat 116017817673, Int.ofNat 115418138739, Int.negSucc 26293743795, Int.negSucc 3131227569, Int.ofNat 29134711528, Int.negSucc 111154052550,
    Int.negSucc 115241308115, Int.ofNat 19028398513, Int.ofNat 30387952363, Int.negSucc 33834226935, Int.ofNat 24108207837, Int.ofNat 137692560611, Int.ofNat 74701928009, Int.negSucc 86533692527,
    Int.negSucc 131382104871, Int.negSucc 45152629955, Int.ofNat 56881667795, Int.ofNat 57987549159, Int.negSucc 1517007185, Int.negSucc 33725507429, Int.negSucc 31926768250, Int.negSucc 3695101971,
    Int.ofNat 18560097676, Int.ofNat 23567161077, Int.ofNat 20228861201, Int.ofNat 12114268476, Int.ofNat 6434393127, Int.ofNat 2718482629, Int.ofNat 1059559309, Int.ofNat 344389785
],
  [
    Int.ofNat 848043285473807233, Int.negSucc 1609777757621264100, Int.ofNat 1369788064044663335, Int.negSucc 1027313521796860987, Int.ofNat 650953154827888771, Int.negSucc 307764747704417025, Int.ofNat 46566339722206658, Int.ofNat 111428808759721578,
    Int.negSucc 172568263888311633, Int.ofNat 162755124605133592, Int.negSucc 115475871015833845, Int.ofNat 60578741782607795, Int.negSucc 17306841202149935, Int.negSucc 7204627692394283, Int.ofNat 15072371285366225, Int.negSucc 12848004194567516,
    Int.ofNat 7169966985934750, Int.negSucc 2303186121116827, Int.negSucc 258017534198155, Int.ofNat 884744123470440, Int.negSucc 586040718760215, Int.ofNat 167015724210579, Int.ofNat 43101258433343, Int.negSucc 61162142377761,
    Int.ofNat 14114936151975, Int.ofNat 14035441721040, Int.negSucc 11652429844491, Int.negSucc 349295117258, Int.ofNat 4892540450175, Int.negSucc 2429951145708, Int.negSucc 1298554693617, Int.ofNat 1654597973633,
    Int.negSucc 382032119801, Int.negSucc 679839993250, Int.ofNat 533681454392, Int.ofNat 137291950296, Int.negSucc 151688386392, Int.ofNat 150727303705, Int.ofNat 237132858926, Int.ofNat 21107853585,
    Int.negSucc 51253909590, Int.ofNat 113257992597, Int.negSucc 46712722531, Int.negSucc 194477635022, Int.negSucc 14691852994, Int.negSucc 66739685130, Int.negSucc 164892264609, Int.ofNat 56283585858,
    Int.ofNat 69901112715, Int.negSucc 26668857122, Int.ofNat 140220572199, Int.ofNat 115927553295, Int.negSucc 49137366778, Int.ofNat 7319948253, Int.ofNat 24687439232, Int.negSucc 114049336657,
    Int.negSucc 119878582390, Int.ofNat 30483566277, Int.ofNat 35476045640, Int.negSucc 44072104961, Int.ofNat 37150244188, Int.ofNat 136788725859, Int.ofNat 66992504782, Int.negSucc 93603798274,
    Int.negSucc 137076401393, Int.negSucc 28017416508, Int.ofNat 57127368727, Int.ofNat 52451299441, Int.ofNat 974042949, Int.negSucc 39890046655, Int.negSucc 28609428900, Int.negSucc 1424470471,
    Int.ofNat 18260521408, Int.ofNat 24865685192, Int.ofNat 18951136637, Int.ofNat 12055059297, Int.ofNat 5903328059, Int.ofNat 2605680970, Int.ofNat 954110590, Int.ofNat 319459354
],
  [
    Int.negSucc 518853669082543923, Int.ofNat 964047307370114796, Int.negSucc 762017359491178548, Int.ofNat 482178961658300000, Int.negSucc 190278347721793394, Int.negSucc 53030892208815466, Int.ofNat 208898281766728768, Int.negSucc 267909977971303887,
    Int.ofNat 247136002280464689, Int.negSucc 179251031768786542, Int.ofNat 98992607072257344, Int.negSucc 32281007010718039, Int.negSucc 8751359050109982, Int.ofNat 24604856852180719, Int.negSucc 23332338786259070, Int.ofNat 14684535051518754,
    Int.negSucc 5957897982280120, Int.ofNat 527361822053374, Int.ofNat 1443138529894162, Int.negSucc 1333112842446793, Int.ofNat 600222590181281, Int.negSucc 63305280685651, Int.negSucc 106915504980612, Int.ofNat 67506860633044,
    Int.ofNat 1002225138344, Int.negSucc 23390678221027, Int.ofNat 10595154276010, Int.ofNat 3917376779216, Int.negSucc 6503205944740, Int.ofNat 1268221762381, Int.ofNat 2086355806690, Int.negSucc 1760025821799,
    Int.negSucc 318199231471, Int.ofNat 1016263379334, Int.negSucc 336508661491, Int.negSucc 305370508959, Int.ofNat 545820900771, Int.ofNat 49374056231, Int.negSucc 103990986247, Int.ofNat 248254652404,
    Int.ofNat 20186908599, Int.negSucc 66144235172, Int.negSucc 17262531016, Int.negSucc 116906524774, Int.negSucc 67548808243, Int.negSucc 104712797828, Int.negSucc 89393700504, Int.ofNat 55223806856,
    Int.ofNat 21077721205, Int.ofNat 24242617729, Int.ofNat 137368309526, Int.ofNat 88251763572, Int.negSucc 37330952898, Int.ofNat 6647161311, Int.ofNat 14646546199, Int.negSucc 127796518838,
    Int.negSucc 99049772076, Int.ofNat 36758941887, Int.ofNat 20858843871, Int.negSucc 33330087725, Int.ofNat 42809318771, Int.ofNat 140149081905, Int.ofNat 52644082357, Int.negSucc 106724926491,
    Int.negSucc 124236051700, Int.negSucc 27182142365, Int.ofNat 63203377103, Int.ofNat 53873639045, Int.negSucc 10047860009, Int.negSucc 36459219175, Int.negSucc 28177537629, Int.negSucc 70500121,
    Int.ofNat 20873992917, Int.ofNat 23616483135, Int.ofNat 19130000364, Int.ofNat 11125868566, Int.ofNat 5655470861, Int.ofNat 2352598169, Int.ofNat 877034335, Int.ofNat 282262058
]
]

private def c2_HH_5_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 126341683100462673, Int.negSucc 205209673056910787, Int.ofNat 78047544415071302, Int.ofNat 88749500545866195, Int.negSucc 245067092653467038, Int.ofNat 348329154380694782, Int.negSucc 376906838572689732, Int.ofNat 334531928352916587,
    Int.negSucc 245046023312304493, Int.ofNat 140867207014574592, Int.negSucc 50624031849831325, Int.negSucc 9142388539362003, Int.ofNat 35924616012057056, Int.negSucc 37639810714855082, Int.ofNat 26384060344248635, Int.negSucc 12770359775740057,
    Int.ofNat 2910189741447795, Int.ofNat 1698440857432277, Int.negSucc 2436692658144662, Int.ofNat 1484142453129126, Int.negSucc 434999516594526, Int.negSucc 89992322822232, Int.ofNat 157918829422830, Int.negSucc 54229955321315,
    Int.negSucc 22949589357403, Int.ofNat 29805527198342, Int.negSucc 6225794082330, Int.negSucc 8996718153744, Int.ofNat 6955577896774, Int.ofNat 181608830748, Int.negSucc 3469781417483, Int.ofNat 1554688974640,
    Int.ofNat 709405649644, Int.negSucc 1129519498172, Int.ofNat 230879166680, Int.ofNat 556941674008, Int.negSucc 181945984493, Int.negSucc 55686262395, Int.ofNat 369046695839, Int.ofNat 43574224847,
    Int.negSucc 161280374541, Int.ofNat 133686519878, Int.negSucc 37164127863, Int.negSucc 225737313276, Int.negSucc 13067314138, Int.negSucc 54673352292, Int.negSucc 147316820188, Int.ofNat 63919047762,
    Int.ofNat 76203699492, Int.negSucc 11441598575, Int.ofNat 143371184722, Int.ofNat 97125618770, Int.negSucc 61097750816, Int.ofNat 12351823954, Int.ofNat 8020125566, Int.negSucc 127086882266,
    Int.negSucc 99657471992, Int.ofNat 43209901285, Int.ofNat 28910488735, Int.negSucc 41458027358, Int.ofNat 56651425107, Int.ofNat 138068096560, Int.ofNat 38615597404, Int.negSucc 112069478648,
    Int.negSucc 129155670473, Int.negSucc 7979684390, Int.ofNat 66726717465, Int.ofNat 43628246484, Int.negSucc 7912304170, Int.negSucc 41402056361, Int.negSucc 25452407615, Int.ofNat 3778561423,
    Int.ofNat 20404218450, Int.ofNat 24672543075, Int.ofNat 17834077934, Int.ofNat 10736322154, Int.ofNat 5137078551, Int.ofNat 2153726735, Int.ofNat 777740730, Int.ofNat 246453668
],
  [
    Int.ofNat 169265577292010689, Int.negSucc 358103301223469133, Int.ofNat 406934404215465519, Int.negSucc 459749948351271900, Int.ofNat 486981340087253534, Int.negSucc 467424381562301528, Int.ofNat 396796535257469445, Int.negSucc 288702574646515655,
    Int.ofNat 168235159850710814, Int.negSucc 61703386187892605, Int.negSucc 12685853237447010, Int.ofNat 49483217313323712, Int.negSucc 54912950964487404, Int.ofNat 41705356841782262, Int.negSucc 22908090155994092, Int.ofNat 7472344592602372,
    Int.ofNat 1131639657316755, Int.negSucc 3692837069630225, Int.ofNat 2894506230189036, Int.negSucc 1250524717596324, Int.ofNat 121763007365823, Int.ofNat 245771173165486, Int.negSucc 171426977996444, Int.ofNat 17952526258845,
    Int.ofNat 46855671879077, Int.negSucc 30837894406263, Int.negSucc 1961169107970, Int.ofNat 13158954870792, Int.negSucc 6183742935645, Int.negSucc 2801643845790, Int.ofNat 4063857056887, Int.negSucc 912202197800,
    Int.negSucc 1644016408684, Int.ofNat 1332106674354, Int.ofNat 179480309158, Int.negSucc 679918775156, Int.ofNat 482045608970, Int.ofNat 284437968301, Int.negSucc 180993560996, Int.ofNat 122509402569,
    Int.ofNat 103328806795, Int.negSucc 64808138492, Int.negSucc 111082274160, Int.negSucc 87620017214, Int.negSucc 32520210496, Int.negSucc 146541684176, Int.negSucc 62904987782, Int.ofNat 104492881280,
    Int.negSucc 3227635401, Int.ofNat 35591908101, Int.ofNat 161440893626, Int.ofNat 50418090364, Int.negSucc 49458872070, Int.ofNat 19236528667, Int.negSucc 6864111187, Int.negSucc 144782178460,
    Int.negSucc 74270814326, Int.ofNat 56954770778, Int.ofNat 7035684647, Int.negSucc 29480245382, Int.ofNat 67584973405, Int.ofNat 137176041239, Int.ofNat 20819663489, Int.negSucc 129072297152,
    Int.negSucc 110062019290, Int.negSucc 2795596571, Int.ofNat 68010180885, Int.ofNat 46110742489, Int.negSucc 20386069873, Int.negSucc 38811542754, Int.negSucc 22406589280, Int.ofNat 4684479503,
    Int.ofNat 23315958854, Int.ofNat 23349416758, Int.ofNat 17539360747, Int.ofNat 9843003423, Int.ofNat 4712733775, Int.ofNat 1922673708, Int.ofNat 674077602, Int.ofNat 214252047
],
  [
    Int.negSucc 289845537228753712, Int.ofNat 578522679350136220, Int.negSucc 570280347320867165, Int.ofNat 543567376968142015, Int.negSucc 487248469279138010, Int.ofNat 397777389787700894, Int.negSucc 283032177569528516, Int.ofNat 160669089707429836,
    Int.negSucc 51852826480321050, Int.negSucc 26486681971237797, Int.ofNat 67234315073333729, Int.negSucc 74218471248602415, Int.ofNat 58981161264445640, Int.negSucc 35258409288281689, Int.ofNat 13942385576984105, Int.negSucc 486155722590168,
    Int.negSucc 4827486160031557, Int.ofNat 4753962627443855, Int.negSucc 2614558431205261, Int.ofNat 679681684205964, Int.ofNat 240660840018861, Int.negSucc 341043606744853, Int.ofNat 130255307140479, Int.ofNat 35182968935214,
    Int.negSucc 64622028973697, Int.ofNat 22408669665779, Int.ofNat 12805636044187, Int.negSucc 16384819742468, Int.ofNat 3230482806450, Int.ofNat 5268663567386, Int.negSucc 4497083418109, Int.negSucc 190696752127,
    Int.ofNat 2149398745978, Int.negSucc 994293647808, Int.negSucc 529669400729, Int.ofNat 935372138488, Int.ofNat 30584081745, Int.negSucc 365708091691, Int.ofNat 421721316731, Int.ofNat 147035735843,
    Int.negSucc 275482006372, Int.ofNat 101245616300, Int.negSucc 8679756608, Int.negSucc 232830836354, Int.negSucc 34272478765, Int.negSucc 40479895171, Int.negSucc 101186131714, Int.ofNat 60637572520,
    Int.ofNat 75164592429, Int.ofNat 20410288336, Int.ofNat 137463247503, Int.ofNat 65542033043, Int.negSucc 66378142810, Int.ofNat 16927980061, Int.negSucc 18918439543, Int.negSucc 136061408359,
    Int.negSucc 67124876577, Int.ofNat 53067418267, Int.ofNat 17612515852, Int.negSucc 31753980851, Int.ofNat 80596532701, Int.ofNat 131305007830, Int.negSucc 744603250, Int.negSucc 129138230257,
    Int.negSucc 112214147170, Int.ofNat 16124519313, Int.ofNat 74803533481, Int.ofNat 30399566039, Int.negSucc 18815785076, Int.negSucc 41121992466, Int.negSucc 20491576721, Int.ofNat 9984453119,
    Int.ofNat 22585964238, Int.ofNat 23901842812, Int.ofNat 16281235391, Int.ofNat 9123917093, Int.ofNat 4247164781, Int.ofNat 1662846956, Int.ofNat 590503514, Int.ofNat 173762808
],
  [
    Int.ofNat 251153795256015220, Int.negSucc 491091658075920168, Int.ofNat 456421544339224784, Int.negSucc 396659109629106113, Int.ofNat 312891385544652170, Int.negSucc 211892462935821296, Int.ofNat 106519066661525785, Int.negSucc 12770899039998463,
    Int.negSucc 55298034580817574, Int.ofNat 90382775285135337, Int.negSucc 94099885564740091, Int.ofNat 75595529684919385, Int.negSucc 47441346400942956, Int.ofNat 20909521100275762, Int.negSucc 2707080300931876, Int.negSucc 5755242833926551,
    Int.ofNat 6889306093328200, Int.negSucc 4486880157284891, Int.ofNat 1668005805508215, Int.ofNat 39486904004714, Int.negSucc 516777902965789, Int.ofNat 327299564489996, Int.negSucc 38493312203748, Int.negSucc 88738202269501,
    Int.ofNat 66409750775178, Int.negSucc 4994253381687, Int.negSucc 23867737283499, Int.ofNat 15394935117424, Int.ofNat 1487906678811, Int.negSucc 7992920255873, Int.ofNat 3593244713155, Int.ofNat 1718613079946,
    Int.negSucc 2799168719868, Int.ofNat 745917918806, Int.ofNat 1090914760485, Int.negSucc 813111790900, Int.ofNat 86264748723, Int.ofNat 567384019897, Int.negSucc 119332561440, Int.negSucc 119276662575,
    Int.ofNat 167474647539, Int.negSucc 2622451993, Int.negSucc 231407978963, Int.negSucc 72457271681, Int.ofNat 26059659069, Int.negSucc 182493550203, Int.negSucc 41197226944, Int.ofNat 159205777472,
    Int.negSucc 22890776493, Int.ofNat 44610091352, Int.ofNat 179650003843, Int.ofNat 4953569836, Int.negSucc 59259385390, Int.ofNat 30939897523, Int.negSucc 35389118849, Int.negSucc 155253551141,
    Int.negSucc 40833540333, Int.ofNat 74861522366, Int.negSucc 9675230739, Int.negSucc 19231436036, Int.ofNat 95754851952, Int.ofNat 123137900873, Int.negSucc 20382431438, Int.negSucc 148086378010,
    Int.negSucc 86251919939, Int.ofNat 26665924164, Int.ofNat 68240580421, Int.ofNat 33414310840, Int.negSucc 31043109931, Int.negSucc 39593024959, Int.negSucc 14365433324, Int.ofNat 10304409435,
    Int.ofNat 25334362852, Int.ofNat 22537037540, Int.ofNat 15435331809, Int.ofNat 8322237918, Int.ofNat 3689036898, Int.ofNat 1471572665, Int.ofNat 476093037, Int.ofNat 149134965
],
  [
    Int.negSucc 128788938941351976, Int.ofNat 245575026358681709, Int.negSucc 210471057482716027, Int.ofNat 155451537192873234, Int.negSucc 86886045812674715, Int.ofNat 14541230919014428, Int.ofNat 49825968697654220, Int.negSucc 95432736628409229,
    Int.ofNat 115860636300406953, Int.negSucc 111221503202507649, Int.ofNat 87945042330739510, Int.negSucc 56183139466964195, Int.ofNat 26043594586498114, Int.negSucc 4350095699622947, Int.negSucc 6760544643735544, Int.ofNat 9156617777137419,
    Int.negSucc 6686314016667620, Int.ofNat 3033931956604216, Int.negSucc 407620437283648, Int.negSucc 637721045851439, Int.ofNat 592562965713776, Int.negSucc 196583174581790, Int.negSucc 75697177742824, Int.ofNat 120349381407886,
    Int.negSucc 47094495651929, Int.negSucc 18894206220524, Int.ofNat 30694083347219, Int.negSucc 10543342640652, Int.negSucc 7504485189823, Int.ofNat 8932904128885, Int.negSucc 1779665835904, Int.negSucc 3366370795020,
    Int.ofNat 2713778744824, Int.ofNat 275815969674, Int.negSucc 1480555747345, Int.ofNat 868178902836, Int.ofNat 561260154714, Int.negSucc 620192862397, Int.ofNat 264659429230, Int.ofNat 316177098419,
    Int.negSucc 314934360839, Int.negSucc 19119857274, Int.ofNat 20105331285, Int.negSucc 181498764283, Int.negSucc 83517731778, Int.negSucc 35845929338, Int.negSucc 13971085131, Int.ofNat 44367951281,
    Int.ofNat 58636196206, Int.ofNat 72436538955, Int.ofNat 117860286170, Int.ofNat 18820569578, Int.negSucc 58994755347, Int.ofNat 18688394749, Int.negSucc 57267985210, Int.negSucc 134666235517,
    Int.negSucc 20856073395, Int.ofNat 55099899083, Int.ofNat 1693981361, Int.negSucc 10951652164, Int.ofNat 105359369838, Int.ofNat 110495318290, Int.negSucc 49843806538, Int.negSucc 138594939197,
    Int.negSucc 82830615705, Int.ofNat 41079446734, Int.ofNat 77746710622, Int.ofNat 12738114833, Int.negSucc 30508481139, Int.negSucc 37658626283, Int.negSucc 13408058062, Int.ofNat 16534881255,
    Int.ofNat 24346005301, Int.ofNat 22309688714, Int.ofNat 14282846397, Int.ofNat 7321186938, Int.ofNat 3305629892, Int.ofNat 1185827509, Int.ofNat 413218722, Int.ofNat 110453164
],
  [
    Int.ofNat 6144728625995895, Int.negSucc 4615801612679200, Int.negSucc 17027682842611170, Int.ofNat 48557918067766300, Int.negSucc 83512916578640201, Int.ofNat 114050295893467635, Int.negSucc 132746736132036823, Int.ofNat 134799451069033733,
    Int.negSucc 119726150138038258, Int.ofNat 91681904133638310, Int.negSucc 58047985566155335, Int.ofNat 26820795263538728, Int.negSucc 3922989462245430, Int.negSucc 8391957795531192, Int.ofNat 11491538195206460, Int.negSucc 8936092194021885,
    Int.ofNat 4566178393682073, Int.negSucc 1036848683281031, Int.negSucc 676033211692703, Int.ofNat 891339484284564, Int.negSucc 438034082092790, Int.negSucc 3091151354752, Int.ofNat 165629425419138, Int.negSucc 112127854004309,
    Int.ofNat 8351919524610, Int.ofNat 40647688360702, Int.negSucc 29738757220015, Int.ofNat 552533891221, Int.ofNat 12912612327622, Int.negSucc 8364883853773, Int.negSucc 1216680890802, Int.ofNat 4716566000879,
    Int.negSucc 2187877583414, Int.negSucc 997692110635, Int.ofNat 1809754666925, Int.negSucc 274572652130, Int.negSucc 598407847580, Int.ofNat 662090884309, Int.ofNat 177366238320, Int.negSucc 408075645179,
    Int.ofNat 127119044050, Int.ofNat 126686673596, Int.negSucc 327080542762, Int.negSucc 95241051647, Int.ofNat 93330459105, Int.negSucc 181982237231, Int.negSucc 31460670814, Int.ofNat 199453253221,
    Int.negSucc 22634572383, Int.ofNat 49631207526, Int.ofNat 177381508835, Int.negSucc 40250641836, Int.negSucc 61678445850, Int.ofNat 34106854102, Int.negSucc 68438548740, Int.negSucc 149032166914,
    Int.negSucc 1957513427, Int.ofNat 83438406600, Int.negSucc 24784278148, Int.ofNat 677267092, Int.ofNat 121033747898, Int.ofNat 91832604728, Int.negSucc 67257681960, Int.negSucc 155891945326,
    Int.negSucc 51834044546, Int.ofNat 57594538987, Int.ofNat 60737502554, Int.ofNat 15252562100, Int.negSucc 39721457877, Int.negSucc 37417517721, Int.negSucc 4256238526, Int.ofNat 16258217715,
    Int.ofNat 26315971484, Int.ofNat 20981090595, Int.ofNat 12879686757, Int.ofNat 6656077890, Int.ofNat 2679699088, Int.ofNat 1042997518, Int.ofNat 304605475, Int.ofNat 93894449
],
  [
    Int.ofNat 65353460687065819, Int.negSucc 133165767029133529, Int.ofNat 139515017050291816, Int.negSucc 146884871815316520, Int.ofNat 151238236447460614, Int.negSucc 148489790737061383, Int.ofNat 135887526397261017, Int.negSucc 113193151373690002,
    Int.ofNat 83123490681300319, Int.negSucc 50695879791008504, Int.ofNat 21629790023113139, Int.negSucc 423494112121419, Int.negSucc 11042684134384841, Int.ofNat 13794295170934486, Int.negSucc 10890879806624287, Int.ofNat 5928233782326469,
    Int.negSucc 1660694746739821, Int.negSucc 670530876342183, Int.ofNat 1192332542078720, Int.negSucc 735152297322319, Int.ofNat 130343529091563, Int.ofNat 186208852079359, Int.negSucc 190740629966045, Int.ofNat 61684442728627,
    Int.ofNat 36262424315207, Int.negSucc 51639952180278, Int.ofNat 18508462391651, Int.ofNat 10852203761826, Int.negSucc 15736517051669, Int.ofNat 4655312824549, Int.ofNat 4625202228126, Int.negSucc 5208480596874,
    Int.ofNat 854501384945, Int.ofNat 2317279698841, Int.negSucc 1709993751318, Int.ofNat 8088327482, Int.ofNat 1155410531368, Int.negSucc 509542180260, Int.negSucc 155256787473, Int.ofNat 423463455112,
    Int.negSucc 179618608595, Int.negSucc 213632826817, Int.negSucc 725822307, Int.negSucc 48345209143, Int.negSucc 141974791218, Int.negSucc 58180857994, Int.ofNat 111563001197, Int.ofNat 23742719633,
    Int.ofNat 21114280112, Int.ofNat 137858078427, Int.ofNat 83166350093, Int.negSucc 39744725067, Int.negSucc 36584329117, Int.ofNat 14094136870, Int.negSucc 102937948415, Int.negSucc 116682792028,
    Int.ofNat 35661033802, Int.ofNat 45268206012, Int.negSucc 15700816346, Int.ofNat 23067977552, Int.ofNat 123615330591, Int.ofNat 70598729875, Int.negSucc 103099790423, Int.negSucc 133121498501,
    Int.negSucc 39666787572, Int.ofNat 61571635741, Int.ofNat 71544601711, Int.negSucc 7864801432, Int.negSucc 40826387161, Int.negSucc 29912137511, Int.negSucc 4265983159, Int.ofNat 22458617160,
    Int.ofNat 25164995314, Int.ofNat 19772447520, Int.ofNat 11900333376, Int.ofNat 5473357513, Int.ofNat 2392966663, Int.ofNat 769365859, Int.ofNat 262699095, Int.ofNat 62106359
],
  [
    Int.negSucc 77739920417515225, Int.ofNat 154440745782303168, Int.negSucc 150864725189318440, Int.ofNat 143569489117683916, Int.negSucc 131178511318214760, Int.ofNat 112868020470792767, Int.negSucc 89068385072082972, Int.ofNat 61815079555539121,
    Int.negSucc 34482940704496951, Int.ofNat 10904332387671096, Int.ofNat 5842514615682165, Int.negSucc 14446773647263215, Int.ofNat 15722772803387488, Int.negSucc 12132395065640087, Int.ofNat 6727549528737449, Int.negSucc 2017810980545979,
    Int.negSucc 721350110691947, Int.ofNat 1484606506593652, Int.negSucc 1044378596828121, Int.ofNat 300673596828685, Int.ofNat 178547835197092, Int.negSucc 270278430193091, Int.ofNat 136295306185284, Int.ofNat 12524725696012,
    Int.negSucc 69444976078086, Int.ofNat 44457532328904, Int.negSucc 5425283763, Int.negSucc 20911836847486, Int.ofNat 14003130725215, Int.ofNat 598027125592, Int.negSucc 7320865723684, Int.ofNat 4358196029860,
    Int.ofNat 1056253123262, Int.negSucc 2751150992527, Int.ofNat 1275650404184, Int.ofNat 987892610829, Int.negSucc 1096016423646, Int.ofNat 271690992663, Int.ofNat 627626828096, Int.negSucc 540192608233,
    Int.negSucc 86679118283, Int.ofNat 253711759054, Int.negSucc 310626018640, Int.negSucc 160343502397, Int.ofNat 124777769460, Int.negSucc 108412345748, Int.negSucc 30775636495, Int.ofNat 193465343696,
    Int.ofNat 13092881911, Int.ofNat 52188729776, Int.ofNat 137222960015, Int.negSucc 73155536296, Int.negSucc 51399008998, Int.ofNat 18391196431, Int.negSucc 99793070455, Int.negSucc 114710934820,
    Int.ofNat 34720233888, Int.ofNat 74948188638, Int.negSucc 30253913216, Int.ofNat 31734900369, Int.ofNat 132891542754, Int.ofNat 38938636200, Int.negSucc 111235537209, Int.negSucc 143324454408,
    Int.negSucc 9337953532, Int.ofNat 83548956202, Int.ofNat 43460061764, Int.negSucc 7294855338, Int.negSucc 43561654782, Int.negSucc 31048228345, Int.ofNat 7025545788, Int.ofNat 21719428250,
    Int.ofNat 25724508277, Int.ofNat 18584011983, Int.ofNat 10040760556, Int.ofNat 4970435945, Int.ofNat 1777667063, Int.ofNat 674327520, Int.ofNat 173097804, Int.ofNat 52457446
]
]

private def c2_HH_5_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 53044355981727546, Int.negSucc 103875220302641448, Int.ofNat 97207824969855626, Int.negSucc 86102684831616389, Int.ofNat 70881970103799775, Int.negSucc 52466957457283744, Int.ofNat 32544051517268769, Int.negSucc 13432401921068638,
    Int.negSucc 2383146766119603, Int.ofNat 12947156017895656, Int.negSucc 17468378432066051, Int.ofNat 16602435431027016, Int.negSucc 12200003234543023, Int.ofNat 6615492738465425, Int.negSucc 1871566332326597, Int.negSucc 936046661307587,
    Int.ofNat 1767754959605550, Int.negSucc 1314286126424970, Int.ofNat 461622092270736, Int.ofNat 158722313479368, Int.negSucc 344115262704649, Int.ofNat 222437343682563, Int.negSucc 29314093792819, Int.negSucc 77785737430723,
    Int.ofNat 73963810430841, Int.negSucc 20240543840361, Int.negSucc 20206095682095, Int.ofNat 24129617588700, Int.negSucc 7412812542668, Int.negSucc 6944894449471, Int.ofNat 8460499994000, Int.negSucc 2107698026183,
    Int.negSucc 2886962712790, Int.ofNat 3166857360226, Int.negSucc 299265670164, Int.negSucc 1274274466059, Int.ofNat 1147785149342, Int.ofNat 165712221735, Int.negSucc 628176965525, Int.ofNat 254411217739,
    Int.ofNat 144685009027, Int.negSucc 371329721640, Int.negSucc 123755231036, Int.ofNat 136064776809, Int.negSucc 157444031770, Int.negSucc 113814376008, Int.ofNat 239031217753, Int.ofNat 19646861507,
    Int.negSucc 30799135815, Int.ofNat 192295620656, Int.ofNat 37038004860, Int.negSucc 96540033235, Int.negSucc 5235825031, Int.negSucc 1075149500, Int.negSucc 142504429954, Int.negSucc 79113121606,
    Int.ofNat 90767374876, Int.ofNat 23805960717, Int.negSucc 27128001663, Int.ofNat 66949957931, Int.ofNat 123976861627, Int.ofNat 11143028688, Int.negSucc 148873103216, Int.negSucc 106720888214,
    Int.ofNat 14102516959, Int.ofNat 70855930918, Int.ofNat 53122426320, Int.negSucc 27902015635, Int.negSucc 46790151097, Int.negSucc 17662869478, Int.ofNat 6239408470, Int.ofNat 26600028032,
    Int.ofNat 24574696499, Int.ofNat 16369792314, Int.ofNat 9283781380, Int.ofNat 3748262617, Int.ofNat 1585924657, Int.ofNat 444963305, Int.ofNat 148767091, Int.ofNat 30066758
],
  [
    Int.negSucc 20285562455384611, Int.ofNat 38786739204588278, Int.negSucc 33589778257504018, Int.ofNat 25476455958151129, Int.negSucc 15325543897759200, Int.ofNat 4404617485978716, Int.ofNat 5749468358260236, Int.negSucc 13597976992996249,
    Int.ofNat 17986449819453055, Int.negSucc 18504543847742172, Int.ofNat 15663109624276630, Int.negSucc 10755794737160198, Int.ofNat 5432031434310399, Int.negSucc 1134338672203434, Int.negSucc 1346906274476221, Int.ofNat 2018727263810408,
    Int.negSucc 1487063947477359, Int.ofNat 556205430170657, Int.ofNat 156669783072318, Int.negSucc 413020223774506, Int.ofNat 307497983750776, Int.negSucc 79836232970781, Int.negSucc 77156148009687, Int.ofNat 103097532816887,
    Int.negSucc 47757712864694, Int.negSucc 12091263722989, Int.ofNat 32521501090929, Int.negSucc 18870524841176, Int.negSucc 2432309820422, Int.ofNat 11208936566468, Int.negSucc 6660340027703, Int.negSucc 1182173707222,
    Int.ofNat 4489485447734, Int.negSucc 2174594967319, Int.negSucc 816037400495, Int.ofNat 2024441928428, Int.negSucc 686920179449, Int.negSucc 567356664152, Int.ofNat 841113125083, Int.negSucc 290669337062,
    Int.negSucc 399056106592, Int.ofNat 223634490802, Int.negSucc 120241066737, Int.negSucc 216312943678, Int.ofNat 60226341721, Int.ofNat 48606318010, Int.negSucc 17045403268, Int.ofNat 113030207078,
    Int.ofNat 84947054311, Int.ofNat 56752258668, Int.ofNat 50050788424, Int.negSucc 82230084488, Int.negSucc 26890642282, Int.negSucc 23252406708, Int.negSucc 119302058608, Int.negSucc 45938660825,
    Int.ofNat 58271966527, Int.ofNat 45290092517, Int.negSucc 16611867264, Int.ofNat 70104090490, Int.ofNat 118398920126, Int.negSucc 33674982642, Int.negSucc 138935931770, Int.negSucc 103103608910,
    Int.ofNat 33690143088, Int.ofNat 95841748308, Int.ofNat 17174684836, Int.negSucc 30792235877, Int.negSucc 39928504632, Int.negSucc 19968172890, Int.ofNat 17823246301, Int.ofNat 25655276128,
    Int.ofNat 23289670494, Int.ofNat 15417927119, Int.ofNat 7182230533, Int.ofNat 3408239199, Int.ofNat 1054424776, Int.ofNat 389695682, Int.ofNat 84985933, Int.ofNat 25311982
],
  [
    Int.negSucc 1699037272255852, Int.ofNat 4229721129855119, Int.negSucc 6565655147205197, Int.ofNat 9946480156106043, Int.negSucc 13660292787684225, Int.ofNat 16852733889607265, Int.negSucc 18695196509461572, Int.ofNat 18603182063273180,
    Int.negSucc 16430641577689882, Int.ofNat 12567299086378664, Int.negSucc 7858305921915922, Int.ofNat 3353840206692477, Int.ofNat 39243866267221, Int.negSucc 1851357903041440, Int.ofNat 2165896317433786, Int.negSucc 1501452821333194,
    Int.ofNat 533532234998696, Int.ofNat 202068722931671, Int.negSucc 481144908321252, Int.ofNat 379197570271057, Int.negSucc 125413546882584, Int.negSucc 72850417254551, Int.ofNat 129112886196639, Int.negSucc 77995918640085,
    Int.ofNat 1850695806517, Int.ofNat 37607342591819, Int.negSucc 31828186621844, Int.ofNat 5893144496725, Int.ofNat 11712364601721, Int.negSucc 11969764431073, Int.ofNat 2783906345449, Int.ofNat 4416056161094,
    Int.negSucc 4405984158687, Int.ofNat 872605709904, Int.ofNat 2056118803021, Int.negSucc 1624256004474, Int.ofNat 42784062101, Int.ofNat 1028142790944, Int.negSucc 675588082836, Int.negSucc 270243247068,
    Int.ofNat 453845867608, Int.negSucc 317055694450, Int.negSucc 321476762556, Int.ofNat 255826807422, Int.negSucc 69702617255, Int.negSucc 169583321255, Int.ofNat 294030301178, Int.ofNat 53026869038,
    Int.negSucc 69804801635, Int.ofNat 195679526951, Int.negSucc 12474163253, Int.negSucc 127054763495, Int.ofNat 18209105486, Int.negSucc 29666160844, Int.negSucc 152234740982, Int.negSucc 26150676967,
    Int.ofNat 124106781434, Int.negSucc 1208568712, Int.negSucc 21911221378, Int.ofNat 108186990224, Int.ofNat 93384030004, Int.negSucc 59272480448, Int.negSucc 169844870371, Int.negSucc 58816278949,
    Int.ofNat 68647369039, Int.ofNat 62994221765, Int.ofNat 22426274253, Int.negSucc 42114277958, Int.negSucc 45299472921, Int.negSucc 2149085653, Int.ofNat 16658358601, Int.ofNat 27923686576,
    Int.ofNat 22318897921, Int.ofNat 12422210793, Int.ofNat 6662617780, Int.ofNat 2300214636, Int.ofNat 942281774, Int.ofNat 223007315, Int.ofNat 73002619, Int.ofNat 12040078
],
  [
    Int.ofNat 8851252872416942, Int.negSucc 17800687226841397, Int.ofNat 18010646637443386, Int.negSucc 18096164167299453, Int.ofNat 17734070339165949, Int.negSucc 16607668784404009, Int.ofNat 14524883657666065, Int.negSucc 11516668536945611,
    Int.ofNat 7885588851407015, Int.negSucc 4157916434349353, Int.ofNat 945463819653904, Int.ofNat 1252454572267073, Int.negSucc 2220171253636197, Int.ofNat 2097388371732569, Int.negSucc 1305993815045306, Int.ofNat 366970734883687,
    Int.ofNat 307568777304271, Int.negSucc 547156832967406, Int.ofNat 424872207904623, Int.negSucc 150750897503563, Int.negSucc 74102127577636, Int.ofNat 152667533696707, Int.negSucc 106984231350166, Int.ofNat 18629163804839,
    Int.ofNat 39082119208302, Int.negSucc 44156403869124, Int.ofNat 16795978888456, Int.ofNat 9292225979172, Int.negSucc 16490482932878, Int.ofNat 8051420679598, Int.ofNat 2785347849918, Int.negSucc 6357886345197,
    Int.ofNat 3408372558189, Int.ofNat 1267886704237, Int.negSucc 2590709586658, Int.ofNat 1340495337108, Int.ofNat 666047564225, Int.negSucc 1137909878803, Int.ofNat 355831150583, Int.ofNat 275434803429,
    Int.negSucc 524731346532, Int.negSucc 81129520179, Int.ofNat 169042573922, Int.negSucc 157675269731, Int.negSucc 114880624108, Int.ofNat 230476986154, Int.ofNat 42311509842, Int.negSucc 32711239434,
    Int.ofNat 161660081084, Int.ofNat 64203900844, Int.negSucc 67550423641, Int.negSucc 64422820606, Int.ofNat 3395702101, Int.negSucc 83661692422, Int.negSucc 115056671140, Int.ofNat 48220227773,
    Int.ofNat 59460419082, Int.ofNat 611930822, Int.ofNat 20853069474, Int.ofNat 102609132342, Int.ofNat 68288499867, Int.negSucc 112746469202, Int.negSucc 135741425772, Int.negSucc 35240444420,
    Int.ofNat 65044122712, Int.ofNat 86127332338, Int.negSucc 13086818273, Int.negSucc 49422365015, Int.negSucc 27705599549, Int.negSucc 5029394195, Int.ofNat 25995122695, Int.ofNat 27078280038,
    Int.ofNat 19179835406, Int.ofNat 11760188612, Int.ofNat 4607813948, Int.ofNat 2099870163, Int.ofNat 543282983, Int.ofNat 195712379, Int.ofNat 34615575, Int.ofNat 10134427
],
  [
    Int.negSucc 6662642470296042, Int.ofNat 13131095167685423, Int.negSucc 12528397723600306, Int.ofNat 11472311663659213, Int.negSucc 9925851742751968, Int.ofNat 7909600779947480, Int.negSucc 5541007825285981, Int.ofNat 3052093280785071,
    Int.negSucc 759151679054042, Int.negSucc 1009638825559143, Int.ofNat 2017201800473139, Int.negSucc 2204805017888301, Int.ofNat 1725638897866595, Int.negSucc 895651066850566, Int.ofNat 77843404578768, Int.ofNat 451707870633195,
    Int.negSucc 593768308815382, Int.ofNat 428757878750202, Int.negSucc 141607937928756, Int.negSucc 90021943641352, Int.ofNat 175364206249331, Int.negSucc 130625265498411, Int.ofNat 33111836746599, Int.ofNat 39423310134454,
    Int.negSucc 55424799288850, Int.ofNat 28941930430791, Int.ofNat 4275459786373, Int.negSucc 19511823569033, Int.ofNat 14038910651174, Int.negSucc 752495947675, Int.negSucc 6982687879807, Int.ofNat 6050877044070,
    Int.negSucc 441221165439, Int.negSucc 2876721190377, Int.ofNat 2625071092506, Int.negSucc 57210772523, Int.negSucc 1434553814799, Int.ofNat 1100948580276, Int.negSucc 27297397852, Int.negSucc 795600535886,
    Int.ofNat 381343655607, Int.ofNat 4659382293, Int.negSucc 415329747483, Int.ofNat 164670447648, Int.ofNat 117474187897, Int.negSucc 144180605124, Int.ofNat 202512708136, Int.ofNat 117955010807,
    Int.negSucc 55613703614, Int.ofNat 114562798203, Int.negSucc 56053298519, Int.negSucc 106812261036, Int.ofNat 12361776654, Int.negSucc 68626551636, Int.negSucc 106528246416, Int.ofNat 28565846897,
    Int.ofNat 113487077118, Int.negSucc 13626074384, Int.ofNat 7859506232, Int.ofNat 124982420936, Int.ofNat 24262399724, Int.negSucc 120454925351, Int.negSucc 147912345383, Int.ofNat 1417049254,
    Int.ofNat 107576733905, Int.ofNat 36579754179, Int.negSucc 15461289944, Int.negSucc 45032108932, Int.negSucc 34474323804, Int.ofNat 13742535372, Int.ofNat 24963490958, Int.ofNat 25936223830,
    Int.ofNat 18513636943, Int.ofNat 8441631608, Int.ofNat 4300814046, Int.ofNat 1228099253, Int.ofNat 487690932, Int.ofNat 92950439, Int.ofNat 29808848, Int.ofNat 3740547
],
  [
    Int.ofNat 2299702977796707, Int.negSucc 4420893640873369, Int.ofNat 3896869957440791, Int.negSucc 3063631598578887, Int.ofNat 1993626377776588, Int.negSucc 801263274786659, Int.negSucc 357580531202761, Int.ofNat 1307516325286468,
    Int.negSucc 1890755595540809, Int.ofNat 2016929532978991, Int.negSucc 1701225094716820, Int.ofNat 1074349590124283, Int.negSucc 348146171721291, Int.negSucc 254357807874329, Int.ofNat 578274828086792, Int.negSucc 590171245015019,
    Int.ofNat 376353942939439, Int.negSucc 91091309996202, Int.negSucc 123501953147507, Int.ofNat 196093721096170, Int.negSucc 144436780579220, Int.ofNat 40005352061380, Int.ofNat 41668155837898, Int.negSucc 65315066999787,
    Int.ofNat 40097231307493, Int.negSucc 1388795115198, Int.negSucc 21440494316953, Int.ofNat 20100014614442, Int.negSucc 5545193816039, Int.negSucc 6424075909327, Int.ofNat 8668718954521, Int.negSucc 3199634784605,
    Int.negSucc 2125629436107, Int.ofNat 3696263871476, Int.negSucc 1379759694774, Int.negSucc 987421161627, Int.ofNat 1579775788970, Int.negSucc 562918659748, Int.negSucc 671073407013, Int.ofNat 614416122364,
    Int.negSucc 192546623110, Int.negSucc 506313155379, Int.ofNat 310095770290, Int.ofNat 74836091866, Int.negSucc 290674054313, Int.ofNat 307635766382, Int.ofNat 150513013187, Int.negSucc 167264495340,
    Int.ofNat 182328067655, Int.ofNat 60932454530, Int.negSucc 163254432979, Int.negSucc 31454600673, Int.ofNat 18004573331, Int.negSucc 132037777156, Int.negSucc 79005481766, Int.ofNat 134624238784,
    Int.ofNat 38955486041, Int.negSucc 38077778969, Int.ofNat 72922480296, Int.ofNat 106123845873, Int.negSucc 13099621516, Int.negSucc 171042849033, Int.negSucc 93892984426, Int.ofNat 47056553372,
    Int.ofNat 71787207614, Int.ofNat 51154793176, Int.negSucc 38134764343, Int.negSucc 56391276936, Int.negSucc 8628675060, Int.ofNat 11177638552, Int.ofNat 29604355964, Int.ofNat 25430220170,
    Int.ofNat 14052984130, Int.ofNat 8059046330, Int.ofNat 2572726986, Int.ofNat 1128823643, Int.ofNat 233229545, Int.ofNat 81983059, Int.ofNat 10965617, Int.ofNat 3157945
],
  [
    Int.ofNat 247435086587509, Int.negSucc 563633254796596, Int.ofNat 756818133392600, Int.negSucc 1034549277226033, Int.ofNat 1334741301863912, Int.negSucc 1579708242808258, Int.ofNat 1691541149836688, Int.negSucc 1611317958165612,
    Int.ofNat 1321465336480705, Int.negSucc 859997334093685, Int.ofNat 319399075138107, Int.ofNat 175849160288789, Int.negSucc 509522657902688, Int.ofNat 615568006857034, Int.negSucc 505573510332167, Int.ofNat 261991048683194,
    Int.negSucc 3571679160732, Int.negSucc 168824271695529, Int.ofNat 210169226378523, Int.negSucc 144134744562876, Int.ofNat 35428497548441, Int.ofNat 48299467595235, Int.negSucc 74000836001523, Int.ofNat 48725957272017,
    Int.negSucc 6138587759233, Int.negSucc 22606679975476, Int.ofNat 25286259455452, Int.negSucc 10497309335736, Int.negSucc 5017191562704, Int.ofNat 10733197498618, Int.negSucc 6192665931509, Int.negSucc 758593775256,
    Int.ofNat 4532949703210, Int.negSucc 3042410866394, Int.negSucc 40889763762, Int.ofNat 1927188794886, Int.negSucc 1477613074417, Int.negSucc 89740216878, Int.ofNat 732947475516, Int.negSucc 665562130166,
    Int.negSucc 187118709438, Int.ofNat 330363456424, Int.negSucc 179585475251, Int.negSucc 139786527181, Int.ofNat 276299955299, Int.ofNat 30257222860, Int.negSucc 24541600756, Int.ofNat 163051444904,
    Int.ofNat 26965827684, Int.negSucc 37495700729, Int.negSucc 85122115982, Int.negSucc 36102352202, Int.negSucc 30849044652, Int.negSucc 103139743327, Int.ofNat 257970189, Int.ofNat 65351516593,
    Int.ofNat 51829672749, Int.ofNat 2964513070, Int.ofNat 55893494680, Int.ofNat 94673957177, Int.negSucc 73699093348, Int.negSucc 144925334717, Int.negSucc 75022813013, Int.ofNat 54028888466,
    Int.ofNat 112681346961, Int.negSucc 1617027215, Int.negSucc 49756358141, Int.negSucc 33766386251, Int.negSucc 15268389725, Int.ofNat 26092678900, Int.ofNat 29143355923, Int.ofNat 21039531491,
    Int.ofNat 13716001042, Int.ofNat 4983742489, Int.ofNat 2423441361, Int.ofNat 546902003, Int.ofNat 210924366, Int.ofNat 30191888, Int.ofNat 9495466, Int.ofNat 801587
],
  [
    Int.negSucc 625742944049861, Int.ofNat 1247917903560500, Int.negSucc 1231259734545818, Int.ofNat 1185683102825063, Int.negSucc 1089789099975948, Int.ofNat 924497412726448, Int.negSucc 682034748284862, Int.ofNat 374463993673073,
    Int.negSucc 37792797637463, Int.negSucc 272369068975352, Int.ofNat 493864681988490, Int.negSucc 579361078964418, Int.ofNat 515297509972774, Int.negSucc 333326851560110, Int.ofNat 101081830082575, Int.ofNat 100053871201376,
    Int.negSucc 209289790986105, Int.ofNat 207603952547407, Int.negSucc 124636909349316, Int.ofNat 16641610874211, Int.ofNat 60709903068708, Int.negSucc 81527759284970, Int.ofNat 53480868647048, Int.negSucc 8121487225849,
    Int.negSucc 24277531013814, Int.ofNat 29840494229024, Int.negSucc 15209304781923, Int.negSucc 2954253818831, Int.ofNat 12004474351938, Int.negSucc 9039343668424, Int.ofNat 1217951112732, Int.ofNat 4603455124592,
    Int.negSucc 4431357178961, Int.ofNat 1126168307684, Int.ofNat 1892880324653, Int.negSucc 2224790056755, Int.ofNat 570076236562, Int.ofNat 785227130076, Int.negSucc 1160192184681, Int.ofNat 187172932646,
    Int.ofNat 388208315352, Int.negSucc 582599857453, Int.ofNat 93626148582, Int.ofNat 343710936710, Int.negSucc 254795282140, Int.ofNat 175517617525, Int.ofNat 237486058440, Int.negSucc 173616845533,
    Int.ofNat 98735091519, Int.ofNat 19324163319, Int.negSucc 170499497274, Int.negSucc 6606455255, Int.negSucc 7121596237, Int.negSucc 120632882835, Int.negSucc 15263192871, Int.ofNat 162299814816,
    Int.ofNat 13310364765, Int.negSucc 41110335030, Int.ofNat 110980728250, Int.ofNat 56753130634, Int.negSucc 99373421971, Int.negSucc 173561174264, Int.negSucc 22622271935, Int.ofNat 115568516068,
    Int.ofNat 47965543548, Int.negSucc 1948527836, Int.negSucc 47632978875, Int.negSucc 47010058436, Int.ofNat 12285049805, Int.ofNat 24713448218, Int.ofNat 27836337313, Int.ofNat 20948650552,
    Int.ofNat 8896361365, Int.ofNat 4813729756, Int.ofNat 1198048522, Int.ofNat 507649698, Int.ofNat 78138949, Int.ofNat 26843645, Int.ofNat 2401060, Int.ofNat 680916
]
]

private def c2_HH_5_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 131806679910359, Int.negSucc 246109949367564, Int.ofNat 193511981044871, Int.negSucc 106636722771848, Int.negSucc 11041930281919, Int.ofNat 150311319281504, Int.negSucc 294772313045454, Int.ofNat 420336478456635,
    Int.negSucc 499780011179109, Int.ofNat 508899937063804, Int.negSucc 437193887337762, Int.ofNat 293835418265319, Int.negSucc 111389903293706, Int.negSucc 63789427794402, Int.ofNat 184192432288124, Int.negSucc 222026097603082,
    Int.ofNat 177952068786783, Int.negSucc 83976700379886, Int.negSucc 14507824662499, Int.ofNat 76305165269654, Int.negSucc 85465507524489, Int.ofNat 52141491766869, Int.negSucc 5326875509248, Int.negSucc 27645638970297,
    Int.ofNat 33782098425390, Int.negSucc 18733600476747, Int.negSucc 1436359683960, Int.ofNat 13177634202402, Int.negSucc 11859770904567, Int.ofNat 3570481827168, Int.ofNat 4128087052980, Int.negSucc 5669602093214,
    Int.ofNat 2731957367324, Int.ofNat 1216505039225, Int.negSucc 2609453543769, Int.ofNat 1395458043215, Int.ofNat 362222679017, Int.negSucc 1305579805655, Int.ofNat 526130439569, Int.ofNat 219122652289,
    Int.negSucc 706876389000, Int.ofNat 238070302777, Int.ofNat 331129608460, Int.negSucc 380487425416, Int.ofNat 229836616999, Int.ofNat 284532693867, Int.negSucc 233048307975, Int.ofNat 121566194910,
    Int.ofNat 119289932031, Int.negSucc 175795102337, Int.negSucc 89738542221, Int.ofNat 38280955768, Int.negSucc 85423249613, Int.negSucc 105905977413, Int.ofNat 127787925775, Int.ofNat 69835415780,
    Int.negSucc 33096110801, Int.ofNat 48618630257, Int.ofNat 91535617454, Int.ofNat 12350707094, Int.negSucc 163410767016, Int.negSucc 112665542470, Int.ofNat 33015365702, Int.ofNat 74975575470,
    Int.ofNat 74175303479, Int.negSucc 36291496130, Int.negSucc 66873496248, Int.negSucc 10874768556, Int.ofNat 7617951994, Int.ofNat 31482630956, Int.ofNat 28104642580, Int.ofNat 14555835261,
    Int.ofNat 8811378416, Int.ofNat 2449562329, Int.ofNat 1142449938, Int.ofNat 190200126, Int.ofNat 71406309, Int.ofNat 6789532, Int.ofNat 2097180, Int.ofNat 88870
],
  [
    Int.ofNat 186006787562213, Int.negSucc 377164493078807, Int.ofNat 390878942158549, Int.negSucc 409394059173343, Int.ofNat 425398099460958, Int.negSucc 430054915740208, Int.ofNat 412594341297944, Int.negSucc 364600377106115,
    Int.ofNat 281422435886585, Int.negSucc 167808823710104, Int.ofNat 37413925492202, Int.ofNat 85981919127747, Int.negSucc 176824257019392, Int.ofNat 213477770165279, Int.negSucc 190222744285166, Int.ofNat 118458700751354,
    Int.negSucc 27229993921585, Int.negSucc 50722085840160, Int.ofNat 89255426382163, Int.negSucc 82551572555855, Int.ofNat 43413009088056, Int.ofNat 2460075738848, Int.negSucc 32454013805610, Int.ofNat 36382263617639,
    Int.negSucc 20116360767356, Int.negSucc 1271004294991, Int.ofNat 14447791662334, Int.negSucc 14106313637347, Int.ofNat 5488097048376, Int.ofNat 3723128474617, Int.negSucc 6798152690530, Int.ofNat 4379365876141,
    Int.ofNat 358771667518, Int.negSucc 2963112679686, Int.ofNat 2424760018838, Int.negSucc 401910287039, Int.negSucc 1306025297747, Int.ofNat 1083006955244, Int.negSucc 296523330178, Int.negSucc 614444150156,
    Int.ofNat 496433241914, Int.negSucc 15444697279, Int.negSucc 300067643064, Int.ofNat 347258433493, Int.ofNat 85423737068, Int.negSucc 95245267518, Int.ofNat 190446664328, Int.negSucc 9664899199,
    Int.negSucc 60033392752, Int.negSucc 69904451598, Int.negSucc 70254514155, Int.negSucc 8397682089, Int.negSucc 70109982358, Int.negSucc 20674870282, Int.ofNat 53837484471, Int.ofNat 96116231149,
    Int.ofNat 8853238767, Int.ofNat 5595919767, Int.ofNat 96826504882, Int.negSucc 47388889056, Int.negSucc 146200430753, Int.negSucc 97637710466, Int.ofNat 47595696700, Int.ofNat 135604851049,
    Int.ofNat 2611403343, Int.negSucc 53880020252, Int.negSucc 35908802645, Int.negSucc 22431783039, Int.ofNat 28175945353, Int.ofNat 31704591668, Int.ofNat 21646544356, Int.ofNat 14770218966,
    Int.ofNat 4667302314, Int.ofNat 2401525060, Int.ofNat 435555941, Int.ofNat 178830224, Int.ofNat 18143875, Int.ofNat 6103640, Int.ofNat 272467, Int.ofNat 76199
],
  [
    Int.negSucc 130816676316542, Int.ofNat 257140278314409, Int.negSucc 243668949037730, Int.ofNat 219359815675367, Int.negSucc 183073455596670, Int.ofNat 133124344588229, Int.negSucc 70668625042527, Int.negSucc 1405807588375,
    Int.ofNat 75197247329488, Int.negSucc 140631466190662, Int.ofNat 184464407300424, Int.negSucc 196662226398501, Int.ofNat 171525252665315, Int.negSucc 114437661098868, Int.ofNat 39072777344314, Int.ofNat 32521282775090,
    Int.negSucc 80580497980604, Int.ofNat 92116595570267, Int.negSucc 69571479542235, Int.ofNat 26870477359061, Int.ofNat 14558304711074, Int.negSucc 38006060346703, Int.ofNat 37284046847671, Int.negSucc 19093503748946,
    Int.negSucc 2629408503432, Int.ofNat 15923635113543, Int.negSucc 15699596331326, Int.ofNat 6822637797332, Int.ofNat 3320927480448, Int.negSucc 7527223425803, Int.ofNat 5628865598604, Int.negSucc 478769278982,
    Int.negSucc 3074545804325, Int.ofNat 3210732880511, Int.negSucc 1061710258523, Int.negSucc 1246046443847, Int.ofNat 1585101373752, Int.negSucc 792091261918, Int.negSucc 576106104609, Int.ofNat 822219576561,
    Int.negSucc 414856772163, Int.negSucc 251886932222, Int.ofNat 610619915623, Int.negSucc 205127083133, Int.negSucc 24237708636, Int.ofNat 379389864117, Int.negSucc 219120650816, Int.negSucc 8528346401,
    Int.ofNat 102943037156, Int.negSucc 190105345873, Int.negSucc 59525018467, Int.ofNat 42091977832, Int.negSucc 92348447264, Int.negSucc 52533967862, Int.ofNat 189772816592, Int.ofNat 47474940729,
    Int.negSucc 79380309142, Int.ofNat 92330527546, Int.ofNat 67555922508, Int.negSucc 89989767609, Int.negSucc 186281143178, Int.negSucc 31925065837, Int.ofNat 130217595649, Int.ofNat 51400937975,
    Int.ofNat 2564610860, Int.negSucc 49677661399, Int.negSucc 57351628513, Int.ofNat 14987355413, Int.ofNat 26753026023, Int.ofNat 28860030370, Int.ofNat 22442864234, Int.ofNat 8266585595,
    Int.ofNat 4706683036, Int.ofNat 938331948, Int.ofNat 421761487, Int.ofNat 45863372, Int.ofNat 16804872, Int.ofNat 792309, Int.ofNat 240789, Int.ofNat 0
],
  [
    Int.negSucc 26887926641009, Int.ofNat 57392985132677, Int.negSucc 68731166520351, Int.ofNat 86122101768252, Int.negSucc 108624944463662, Int.ofNat 132660104762970, Int.negSucc 155076876963335, Int.ofNat 170035169534867,
    Int.negSucc 173066760216698, Int.ofNat 158834698405484, Int.negSucc 126429638896301, Int.ofNat 77291058752820, Int.negSucc 19742438979177, Int.negSucc 35703267918375, Int.ofNat 75427897705977, Int.negSucc 90676174629944,
    Int.ofNat 78098483300391, Int.negSucc 44880465018200, Int.ofNat 4010588324163, Int.ofNat 28529755343201, Int.negSucc 42180151096644, Int.ofNat 35121270149569, Int.negSucc 14848048106601, Int.negSucc 6150724715090,
    Int.ofNat 18036159469136, Int.negSucc 16862456406905, Int.ofNat 7412014780689, Int.ofNat 3305033589312, Int.negSucc 8247588562979, Int.ofNat 6801672881259, Int.negSucc 1430332582795, Int.negSucc 2851012850538,
    Int.ofNat 3771433369370, Int.negSucc 1807938091629, Int.negSucc 854282805645, Int.ofNat 1723167527835, Int.negSucc 1198492777845, Int.negSucc 352766850496, Int.ofNat 880649164246, Int.negSucc 617933646061,
    Int.negSucc 161208596625, Int.ofNat 683582033591, Int.negSucc 342239115370, Int.negSucc 11575460693, Int.ofNat 456813261602, Int.negSucc 251019975204, Int.negSucc 6521489448, Int.ofNat 177540242224,
    Int.negSucc 175943336280, Int.negSucc 150123685930, Int.ofNat 54441766255, Int.negSucc 29517798552, Int.negSucc 117983881830, Int.ofNat 125802428243, Int.ofNat 93764204141, Int.negSucc 33282499103,
    Int.ofNat 37969818731, Int.ofNat 68526770572, Int.ofNat 14008210500, Int.negSucc 160069553823, Int.negSucc 117300467356, Int.ofNat 37959075314, Int.ofNat 76968040614, Int.ofNat 87334192832,
    Int.negSucc 39477264886, Int.negSucc 79604984319, Int.negSucc 7541077243, Int.ofNat 8554744101, Int.ofNat 33656095101, Int.ofNat 30369511207, Int.ofNat 13559066219, Int.ofNat 8575261571,
    Int.ofNat 1901004607, Int.ofNat 936662362, Int.ofNat 109739964, Int.ofNat 43810736, Int.ofNat 2187988, Int.ofNat 722369, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 73528970858435, Int.negSucc 147055880686537, Int.ofNat 145893009551185, Int.negSucc 143535827394961, Int.ofNat 137743914996368, Int.negSucc 127697345142405, Int.ofNat 110877261418416, Int.negSucc 87051343057042,
    Int.ofNat 55404611347784, Int.negSucc 18661833167973, Int.negSucc 20091119858125, Int.ofNat 54188882322044, Int.negSucc 77908816566788, Int.ofNat 85009341920117, Int.negSucc 74096992580754, Int.ofNat 47219125724428,
    Int.negSucc 12648807139565, Int.negSucc 19562413391406, Int.ofNat 39247426006824, Int.negSucc 41584329353148, Int.ofNat 28283913492484, Int.negSucc 7169995846179, Int.negSucc 11358370727089, Int.ofNat 20088242337829,
    Int.negSucc 16802762731949, Int.ofNat 6545857346503, Int.ofNat 4304056972964, Int.negSucc 9216701960007, Int.ofNat 7740876291665, Int.negSucc 2033987818686, Int.negSucc 2874416069791, Int.ofNat 4431098531163,
    Int.negSucc 2692093530027, Int.negSucc 344416381952, Int.ofNat 1848258278786, Int.negSucc 1755912499142, Int.ofNat 178199880377, Int.ofNat 756811933539, Int.negSucc 886618054662, Int.ofNat 181073585460,
    Int.ofNat 482529474145, Int.negSucc 449253597976, Int.ofNat 217186301912, Int.ofNat 304916716837, Int.negSucc 215889113284, Int.ofNat 138599092161, Int.ofNat 27885129592, Int.negSucc 125355179569,
    Int.negSucc 66855664631, Int.negSucc 61129346635, Int.negSucc 583340094, Int.negSucc 47542883475, Int.negSucc 6333822640, Int.ofNat 45931714813, Int.ofNat 113658036720, Int.ofNat 26126926711,
    Int.negSucc 37567438726, Int.ofNat 82074777807, Int.negSucc 38568963488, Int.negSucc 147183164236, Int.negSucc 98574120572, Int.ofNat 51363176150, Int.ofNat 156742886989, Int.negSucc 2737819264,
    Int.negSucc 67866438793, Int.negSucc 33240277797, Int.negSucc 23823932458, Int.ofNat 32599890795, Int.ofNat 35355675582, Int.ofNat 20478141940, Int.ofNat 14457840811, Int.ofNat 3618863341,
    Int.ofNat 1957881868, Int.ofNat 248695348, Int.ofNat 108232059, Int.ofNat 5744583, Int.ofNat 2060092, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20494369811469, Int.ofNat 38967967132064, Int.negSucc 33773836118939, Int.ofNat 24497088633323, Int.negSucc 12116299260002, Int.negSucc 3894845256816, Int.ofNat 21791527333196, Int.negSucc 40954125944434,
    Int.ofNat 58236317942385, Int.negSucc 71669495799548, Int.ofNat 77379500086372, Int.negSucc 73818777850083, Int.ofNat 59353366494014, Int.negSucc 36306297905901, Int.ofNat 8225393047062, Int.ofNat 18054822637334,
    Int.negSucc 36456719069014, Int.ofNat 42016514053084, Int.negSucc 34251085752343, Int.ofNat 17042399536626, Int.ofNat 2563992955326, Int.negSucc 16619154571263, Int.ofNat 20949689507027, Int.negSucc 15023686939769,
    Int.ofNat 4241422500334, Int.ofNat 5950121741850, Int.negSucc 10005464676953, Int.ofNat 7956153839501, Int.negSucc 1981418385305, Int.negSucc 3194832484391, Int.ofNat 4956871589561, Int.negSucc 3227549421668,
    Int.negSucc 91331053325, Int.ofNat 2092713652808, Int.negSucc 2267917263320, Int.ofNat 593572073671, Int.ofNat 733261901950, Int.negSucc 1275238414108, Int.ofNat 570351935903, Int.ofNat 346724564340,
    Int.negSucc 669596859150, Int.ofNat 578467102220, Int.ofNat 141595552583, Int.negSucc 330545429022, Int.ofNat 397356291411, Int.negSucc 120834769557, Int.negSucc 177703535662, Int.ofNat 142187265816,
    Int.negSucc 144826154845, Int.negSucc 117632132565, Int.ofNat 66095297951, Int.negSucc 31056091050, Int.negSucc 74208328625, Int.ofNat 196869088148, Int.ofNat 82646632792, Int.negSucc 118047081606,
    Int.ofNat 72398532124, Int.ofNat 67343116238, Int.negSucc 96970088908, Int.negSucc 190235058549, Int.negSucc 23231019482, Int.ofNat 158854020647, Int.ofNat 45843139409, Int.negSucc 9975437081,
    Int.negSucc 50686682473, Int.negSucc 63618159267, Int.ofNat 22590587735, Int.ofNat 32544225348, Int.ofNat 28224816542, Int.ofNat 22395458197, Int.ofNat 6464524359, Int.ofNat 3848217469,
    Int.ofNat 533993952, Int.ofNat 253521904, Int.ofNat 14354332, Int.ofNat 5591679, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27941566493795, Int.ofNat 56363073960531, Int.negSucc 58606778895046, Int.ofNat 61322703335978, Int.negSucc 64794479178593, Int.ofNat 67224635115634, Int.negSucc 68380536932073, Int.ofNat 66163976189201,
    Int.negSucc 60266507892366, Int.ofNat 49165774565954, Int.negSucc 33651173169358, Int.ofNat 14220371751801, Int.ofNat 6122611916139, Int.negSucc 24458393922023, Int.ofNat 36712496293408, Int.negSucc 40269361980863,
    Int.ofNat 34140719376401, Int.negSucc 20143669259593, Int.ofNat 2852701946624, Int.ofNat 12452369787265, Int.negSucc 20493211486916, Int.ofNat 19867058523347, Int.negSucc 11527178344668, Int.ofNat 776570026332,
    Int.ofNat 7974051973636, Int.negSucc 10567620133690, Int.ofNat 7667377263444, Int.negSucc 1515395900775, Int.negSucc 3546590596762, Int.ofNat 5256855667194, Int.negSucc 3475759464562, Int.ofNat 81074756712,
    Int.ofNat 2129076817049, Int.negSucc 2508949564630, Int.ofNat 818226779453, Int.ofNat 657791475052, Int.negSucc 1426353548057, Int.ofNat 770165031545, Int.ofNat 295099014610, Int.negSucc 789520024270,
    Int.ofNat 739253791260, Int.ofNat 74678570022, Int.negSucc 431119257406, Int.ofNat 530393335272, Int.negSucc 115506144964, Int.negSucc 228694785809, Int.ofNat 215673604598, Int.negSucc 123442203576,
    Int.negSucc 224232939029, Int.ofNat 72032086661, Int.ofNat 47045443225, Int.negSucc 131580509136, Int.ofNat 129920807419, Int.ofNat 124778810480, Int.negSucc 60080213622, Int.ofNat 31063675449,
    Int.ofNat 54294882076, Int.negSucc 6357353815, Int.negSucc 167544279231, Int.negSucc 106983204570, Int.ofNat 71246824325, Int.ofNat 77448295915, Int.ofNat 82616004193, Int.negSucc 47655910820,
    Int.negSucc 94670271924, Int.ofNat 2887755262, Int.ofNat 16689191813, Int.ofNat 34981697329, Int.ofNat 31496509530, Int.ofNat 10813784743, Int.ofNat 7100700615, Int.ofNat 1086544012,
    Int.ofNat 563289707, Int.ofNat 34168225, Int.ofNat 14461239, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23618638620660, Int.negSucc 46866712534111, Int.ofNat 45007908664362, Int.negSucc 42164001010866, Int.ofNat 37418528976314, Int.negSucc 31166554664517, Int.ofNat 22625944688224, Int.negSucc 12456725578082,
    Int.ofNat 535611399559, Int.ofNat 11734504960404, Int.negSucc 23409185067767, Int.ofNat 32354786998743, Int.negSucc 37069086776538, Int.ofNat 35984757873213, Int.negSucc 28871855442345, Int.ofNat 16821695430801,
    Int.negSucc 2319755959958, Int.negSucc 10824042282040, Int.ofNat 19432638529625, Int.negSucc 20831200268258, Int.ofNat 15707709724606, Int.negSucc 5906374138060, Int.negSucc 3751141499283, Int.ofNat 10231753357814,
    Int.negSucc 10718861033391, Int.ofNat 6726808942844, Int.negSucc 415406123025, Int.negSucc 4299215460479, Int.ofNat 5652912129483, Int.negSucc 3710921335979, Int.ofNat 179372235375, Int.ofNat 2167643731140,
    Int.negSucc 2766357271535, Int.ofNat 1179041834112, Int.ofNat 414849765845, Int.negSucc 1407245429816, Int.ofNat 981062180202, Int.ofNat 30423363382, Int.negSucc 688609168466, Int.ofNat 780144630857,
    Int.negSucc 94347489172, Int.negSucc 276396211634, Int.ofNat 520253655901, Int.negSucc 161945136459, Int.negSucc 104386524374, Int.ofNat 116790154599, Int.negSucc 134460553284, Int.negSucc 130290309955,
    Int.negSucc 12766383724, Int.ofNat 41358077570, Int.negSucc 59290711513, Int.ofNat 26327313940, Int.ofNat 65095578345, Int.ofNat 89756091866, Int.ofNat 39295587967, Int.negSucc 63735082198,
    Int.ofNat 52516097616, Int.negSucc 48072741426, Int.negSucc 146125639845, Int.negSucc 69973693567, Int.ofNat 65145881161, Int.ofNat 170252852109, Int.negSucc 18827642717, Int.negSucc 95195592707,
    Int.negSucc 22869452039, Int.negSucc 15070700917, Int.ofNat 37948053968, Int.ofNat 39368168900, Int.ofNat 16887353617, Int.ofNat 12269116011, Int.ofNat 2094990226, Int.ofNat 1187373566,
    Int.ofNat 77542708, Int.ofNat 35671058, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 3689515615802, Int.negSucc 8127772152157, Int.ofNat 9769486637542, Int.negSucc 12784026433298, Int.ofNat 16439268758391, Int.negSucc 20975329890625, Int.ofNat 25444282696120, Int.negSucc 29702541760834,
    Int.ofNat 32580639920140, Int.negSucc 33614757303688, Int.ofNat 31780746346422, Int.negSucc 26832928297136, Int.ofNat 18751303806866, Int.negSucc 8332676652293, Int.negSucc 2742831778864, Int.ofNat 12636142081880,
    Int.negSucc 18809901101037, Int.ofNat 20268894028656, Int.negSucc 16105684735348, Int.ofNat 8419168995664, Int.ofNat 994092219437, Int.negSucc 8115639911726, Int.ofNat 11482557818670, Int.negSucc 9584580960844,
    Int.ofNat 4553513177372, Int.ofNat 1488372286760, Int.negSucc 5396461219401, Int.ofNat 5887422144920, Int.negSucc 3494467273866, Int.negSucc 195992508031, Int.ofNat 2568954414419, Int.negSucc 3111637494626,
    Int.ofNat 1468291597014, Int.ofNat 337569954244, Int.negSucc 1597649140739, Int.ofNat 1316493771730, Int.negSucc 305702867402, Int.negSucc 630290228109, Int.ofNat 995118380573, Int.negSucc 405071827703,
    Int.negSucc 54684271848, Int.ofNat 581405743171, Int.negSucc 407916346489, Int.ofNat 109799891360, Int.ofNat 88645166333, Int.negSucc 274278736361, Int.ofNat 66903448720, Int.negSucc 39540720130,
    Int.negSucc 123761401447, Int.ofNat 43211153997, Int.ofNat 44716458406, Int.negSucc 63792407516, Int.ofNat 172619615110, Int.ofNat 112351631245, Int.negSucc 158015400018, Int.ofNat 44750477569,
    Int.ofNat 63748478299, Int.negSucc 115325202759, Int.negSucc 180784937611, Int.ofNat 4715272403, Int.ofNat 200132639944, Int.ofNat 27402799732, Int.negSucc 48235346413, Int.negSucc 46096706080,
    Int.negSucc 59522457769, Int.ofNat 33964675998, Int.ofNat 41828212764, Int.ofNat 24508049337, Int.ofNat 19774573079, Int.ofNat 3826589435, Int.ofNat 2374438470, Int.ofNat 167905705,
    Int.ofNat 83999589, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14841589959610, Int.ofNat 29628104665766, Int.negSucc 29655879658391, Int.ofNat 29416535207267, Int.negSucc 28912624885999, Int.ofNat 27710996602209, Int.negSucc 25649394793945, Int.ofNat 22379762333772,
    Int.negSucc 17732311007892, Int.ofNat 11766105501992, Int.negSucc 4600222746908, Int.negSucc 2934517958543, Int.ofNat 10252840542225, Int.negSucc 15786308189078, Int.ofNat 18946268698170, Int.negSucc 18327162175952,
    Int.ofNat 14537657196127, Int.negSucc 7600665878804, Int.negSucc 12067325918, Int.ofNat 7020146594784, Int.negSucc 10674789483646, Int.ofNat 10759839918820, Int.negSucc 6957751741922, Int.ofNat 1562901771683,
    Int.ofNat 3545807959616, Int.negSucc 6099003788909, Int.ofNat 5509505945186, Int.negSucc 2634798403289, Int.negSucc 938634758141, Int.ofNat 2979399904426, Int.negSucc 3193986061740, Int.ofNat 1337976686296,
    Int.ofNat 524608851683, Int.negSucc 1841412024898, Int.ofNat 1498839452483, Int.negSucc 362502027898, Int.negSucc 726083172639, Int.ofNat 1237282966905, Int.negSucc 601158922912, Int.negSucc 35473749071,
    Int.ofNat 721028938038, Int.negSucc 617723972854, Int.ofNat 208254057972, Int.ofNat 203934924077, Int.negSucc 406550017106, Int.ofNat 126380826295, Int.ofNat 21569180831, Int.negSucc 270385728906,
    Int.ofNat 50934234359, Int.ofNat 155159409039, Int.negSucc 136602535470, Int.ofNat 114468484223, Int.ofNat 170774013287, Int.negSucc 118287581930, Int.ofNat 10646083747, Int.ofNat 62847629753,
    Int.negSucc 42877270530, Int.negSucc 185225152990, Int.negSucc 75914169117, Int.ofNat 138809620806, Int.ofNat 68851478412, Int.ofNat 44636884913, Int.negSucc 55539792696, Int.negSucc 104591764978,
    Int.ofNat 20822926966, Int.ofNat 33376952313, Int.ofNat 32825660513, Int.ofNat 29549412115, Int.ofNat 6617234723, Int.ofNat 4503045465, Int.ofNat 347126136, Int.ofNat 188999076,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4968003605614, Int.negSucc 9590262899769, Int.ofNat 8664652808129, Int.negSucc 7019926648876, Int.ofNat 4790742683432, Int.negSucc 1831830117473, Int.negSucc 1581300005605, Int.ofNat 5519244994515,
    Int.negSucc 9419314436032, Int.ofNat 13208564386745, Int.negSucc 15986665819943, Int.ofNat 17646506942361, Int.negSucc 17191712415903, Int.ofNat 14919801267266, Int.negSucc 10300645547544, Int.ofNat 4586870351510,
    Int.ofNat 1914947271194, Int.negSucc 7122713340060, Int.ofNat 10548251569044, Int.negSucc 10613202486555, Int.ofNat 8105116272095, Int.negSucc 3280819835522, Int.negSucc 1594153280748, Int.ofNat 5272124797985,
    Int.negSucc 6262957414986, Int.ofNat 4646846026890, Int.negSucc 1546237567843, Int.negSucc 1713104971586, Int.ofNat 3179111335932, Int.negSucc 3048930023799, Int.ofNat 1069199911505, Int.ofNat 695825670117,
    Int.negSucc 1859355315753, Int.ofNat 1481650405885, Int.negSucc 310180643847, Int.negSucc 745307766780, Int.ofNat 1235953202892, Int.negSucc 632477313309, Int.negSucc 47383389470, Int.ofNat 728764630361,
    Int.negSucc 600453271848, Int.ofNat 230427644973, Int.ofNat 221145658333, Int.negSucc 384218114645, Int.ofNat 60279641247, Int.ofNat 24620802695, Int.negSucc 224195510911, Int.negSucc 3960163631,
    Int.ofNat 167409705220, Int.negSucc 94129698264, Int.ofNat 28016245349, Int.ofNat 130729177408, Int.ofNat 19763467714, Int.ofNat 24281435733, Int.negSucc 54125869256, Int.ofNat 10074787115,
    Int.negSucc 80087094687, Int.negSucc 130870869182, Int.ofNat 3114575095, Int.ofNat 79499363457, Int.ofNat 154784381473, Int.negSucc 42533869051, Int.negSucc 130108015410, Int.negSucc 1042882753,
    Int.ofNat 8860776229, Int.ofNat 40131849339, Int.ofNat 40537094199, Int.ofNat 10823085121, Int.ofNat 8093196046, Int.ofNat 685589475, Int.ofNat 406634376, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6230816834185, Int.negSucc 12533200348572, Int.ofNat 13044727225673, Int.negSucc 13615131793091, Int.ofNat 14487436998278, Int.negSucc 15152129405066, Int.ofNat 15824209962708, Int.negSucc 15839713551757,
    Int.ofNat 15453788362167, Int.negSucc 13905046642375, Int.ofNat 11657993290400, Int.negSucc 8039280980433, Int.ofNat 3971524597872, Int.ofNat 913293997729, Int.negSucc 5135911078249, Int.ofNat 8820121593783,
    Int.negSucc 10348912907121, Int.ofNat 10177674767518, Int.negSucc 7460510351003, Int.ofNat 3593736790663, Int.ofNat 1029365421461, Int.negSucc 4576371900926, Int.ofNat 6348552151334, Int.negSucc 5784857650150,
    Int.ofNat 3234539596669, Int.negSucc 140536321510, Int.negSucc 2638552806636, Int.ofNat 3448940162315, Int.negSucc 2865768045814, Int.ofNat 797229090192, Int.ofNat 923798651403, Int.negSucc 1937370211497,
    Int.ofNat 1532362858005, Int.negSucc 397719969195, Int.negSucc 689170695566, Int.ofNat 1211218385811, Int.negSucc 736011862234, Int.ofNat 133545599633, Int.ofNat 623323192320, Int.negSucc 580782882334,
    Int.ofNat 364952896797, Int.ofNat 34404525202, Int.negSucc 306986920299, Int.ofNat 109486860302, Int.negSucc 109374697068, Int.negSucc 89336845906, Int.ofNat 14910236378, Int.ofNat 5647848158,
    Int.negSucc 22288732680, Int.ofNat 70460511708, Int.ofNat 11456698674, Int.ofNat 107146945240, Int.ofNat 108748139999, Int.negSucc 175693245649, Int.ofNat 4887924694, Int.ofNat 49861679716,
    Int.negSucc 128888608583, Int.negSucc 137137772750, Int.ofNat 45911678587, Int.ofNat 232516105078, Int.negSucc 7211774557, Int.negSucc 114143734277, Int.negSucc 27266031378, Int.negSucc 33653290898,
    Int.ofNat 43941483226, Int.ofNat 50175295933, Int.ofNat 16718475532, Int.ofNat 13768614231, Int.ofNat 1294257632, Int.ofNat 837188421, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5764633509402, Int.ofNat 11607714875174, Int.negSucc 11100171937535, Int.ofNat 10711246251081, Int.negSucc 9640501324544, Int.ofNat 8600579486050, Int.negSucc 6749496526470, Int.ofNat 4883056048105,
    Int.negSucc 2180970220924, Int.negSucc 383752163630, Int.ofNat 3517084959272, Int.negSucc 6019585544627, Int.ofNat 8448887856425, Int.negSucc 9507683818355, Int.ofNat 9757182317302, Int.negSucc 8197313606291,
    Int.ofNat 5704995651480, Int.negSucc 2025669642307, Int.negSucc 1570411461487, Int.ofNat 4655947475957, Int.negSucc 6206802903669, Int.ofNat 5932288509535, Int.negSucc 4048562358835, Int.ofNat 1047058637308,
    Int.ofNat 1655034630664, Int.negSucc 3542804303042, Int.ofNat 3499620048131, Int.negSucc 2324370751481, Int.ofNat 122536576481, Int.ofNat 1436596793669, Int.negSucc 2210872700356, Int.ofNat 1560398017526,
    Int.negSucc 324621040725, Int.negSucc 836358127259, Int.ofNat 1419951888974, Int.negSucc 909424324994, Int.ofNat 271637021991, Int.ofNat 649258821962, Int.negSucc 766466589171, Int.ofNat 567595898052,
    Int.negSucc 101836576768, Int.negSucc 350409846241, Int.ofNat 317806969847, Int.negSucc 247782574767, Int.negSucc 92940432230, Int.ofNat 131151310071, Int.negSucc 163704455641, Int.negSucc 33529714181,
    Int.ofNat 227250614862, Int.negSucc 78515467197, Int.ofNat 54778101292, Int.ofNat 201386995328, Int.negSucc 181576473369, Int.negSucc 34866030188, Int.ofNat 93320399218, Int.negSucc 80078819886,
    Int.negSucc 197346952111, Int.negSucc 20388680281, Int.ofNat 230422473578, Int.ofNat 38210833377, Int.negSucc 44266547050, Int.negSucc 49710665315, Int.negSucc 89561478188, Int.ofNat 41501828085,
    Int.ofNat 54126521298, Int.ofNat 24337970581, Int.ofNat 22131707052, Int.ofNat 2336413103, Int.ofNat 1650457175, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 820389849995, Int.ofNat 1970520831728, Int.negSucc 2167952131226, Int.ofNat 3007010290027, Int.negSucc 3669466272055, Int.ofNat 4898952655284, Int.negSucc 5828631548338, Int.ofNat 7145209521336,
    Int.negSucc 7921209467347, Int.ofNat 8772937599913, Int.negSucc 8754737747901, Int.ofNat 8457427110984, Int.negSucc 7058416246989, Int.ofNat 5244939242144, Int.negSucc 2528322077941, Int.negSucc 207225702887,
    Int.ofNat 3017765873492, Int.negSucc 4977273416810, Int.ofNat 5956260577457, Int.negSucc 5511766176949, Int.ofNat 3813330733644, Int.negSucc 1374849342437, Int.negSucc 1280766986306, Int.ofNat 3012237282394,
    Int.negSucc 3763369266447, Int.ofNat 2791694757776, Int.negSucc 1256554966542, Int.negSucc 853772079384, Int.ofNat 1940721810721, Int.negSucc 2222465849263, Int.ofNat 1257346897441, Int.ofNat 116847584022,
    Int.negSucc 1137742326987, Int.ofNat 1587472126903, Int.negSucc 889878088561, Int.ofNat 115899237022, Int.ofNat 812482143871, Int.negSucc 937175448020, Int.ofNat 623756482242, Int.negSucc 14313626664,
    Int.negSucc 459909815347, Int.ofNat 436726344309, Int.negSucc 252457554718, Int.negSucc 224130965320, Int.ofNat 208857824771, Int.negSucc 160146933928, Int.negSucc 107835564523, Int.ofNat 316080646807,
    Int.negSucc 70897190258, Int.negSucc 51972869074, Int.ofNat 216769439802, Int.negSucc 70122838510, Int.negSucc 42949004194, Int.ofNat 8736049808, Int.negSucc 31521413343, Int.negSucc 138222788382,
    Int.negSucc 85726005061, Int.ofNat 134321766670, Int.ofNat 72679880994, Int.ofNat 70928513630, Int.negSucc 58819679195, Int.negSucc 145618695128, Int.ofNat 30760614152, Int.ofNat 46619640764,
    Int.ofNat 33286819793, Int.ofNat 33517014865, Int.ofNat 4034698974, Int.ofNat 3117530219, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4052806078487, Int.negSucc 7910230847715, Int.ofNat 8117606205386, Int.negSucc 7900584464313, Int.ofNat 8021520221725, Int.negSucc 7623125087528, Int.ofNat 7444085081561, Int.negSucc 6618944200451,
    Int.ofNat 5883450055482, Int.negSucc 4421974556381, Int.ofNat 3005459306157, Int.negSucc 964173778317, Int.negSucc 867669515080, Int.ofNat 2924815902962, Int.negSucc 4373214575074, Int.ofNat 5425020947092,
    Int.negSucc 5490075278487, Int.ofNat 4718899118304, Int.negSucc 3123522709171, Int.ofNat 934869678240, Int.ofNat 1102970578483, Int.negSucc 2890057586522, Int.ofNat 3386495243152, Int.negSucc 3172340295793,
    Int.ofNat 1610201041793, Int.negSucc 82258062020, Int.negSucc 1570168773022, Int.ofNat 2100511713489, Int.negSucc 1840256822021, Int.ofNat 744651340229, Int.ofNat 563144163601, Int.negSucc 1300096630936,
    Int.ofNat 1470398755577, Int.negSucc 685826174884, Int.negSucc 99255033799, Int.ofNat 885856780595, Int.negSucc 873049425451, Int.ofNat 544163611979, Int.ofNat 80746091293, Int.negSucc 458290508241,
    Int.ofNat 348259081544, Int.negSucc 202226542530, Int.negSucc 249118187739, Int.ofNat 159180026387, Int.negSucc 54489336745, Int.negSucc 120507259964, Int.ofNat 227145958720, Int.negSucc 22960689644,
    Int.negSucc 48318739206, Int.ofNat 143811668021, Int.ofNat 31603107159, Int.ofNat 22936955843, Int.negSucc 131268139502, Int.negSucc 29566288045, Int.negSucc 2990327385, Int.negSucc 114414929638,
    Int.negSucc 18262270307, Int.ofNat 76421141160, Int.ofNat 197482536044, Int.negSucc 47847321092, Int.negSucc 181092748863, Int.ofNat 11579517787, Int.ofNat 21726296166, Int.ofNat 42579305889,
    Int.ofNat 47615016032, Int.ofNat 6667034885, Int.ofNat 5645257424, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1424295851005, Int.ofNat 2978026918110, Int.negSucc 2540815548437, Int.ofNat 2351553527891, Int.negSucc 1598777607351, Int.ofNat 1072673146345, Int.negSucc 17496194053, Int.negSucc 809586101732,
    Int.ofNat 2049373624679, Int.negSucc 2994246376631, Int.ofNat 4106473179521, Int.negSucc 4778389200363, Int.ofNat 5259893982154, Int.negSucc 5159319498714, Int.ofNat 4547079007286, Int.negSucc 3422787001701,
    Int.ofNat 1759057489462, Int.negSucc 69997498243, Int.negSucc 1758344148609, Int.ofNat 2824457086096, Int.negSucc 3508600612674, Int.ofNat 2955589325233, Int.negSucc 2037365823186, Int.ofNat 333846826885,
    Int.ofNat 972034165379, Int.negSucc 2020415802495, Int.ofNat 2039819051035, Int.negSucc 1405746023225, Int.ofNat 255246270911, Int.ofNat 853312071804, Int.negSucc 1367666209087, Int.ofNat 1337333103700,
    Int.negSucc 529667394237, Int.negSucc 147707861907, Int.ofNat 874005635036, Int.negSucc 790610808762, Int.ofNat 533926306936, Int.negSucc 10353174944, Int.negSucc 378000543480, Int.ofNat 278778418259,
    Int.negSucc 254407133215, Int.negSucc 97540669631, Int.ofNat 83610294325, Int.negSucc 68352197861, Int.negSucc 25147339750, Int.ofNat 82240847408, Int.negSucc 43283606081, Int.ofNat 105227755341,
    Int.ofNat 64134567502, Int.ofNat 658173064, Int.ofNat 132594180442, Int.negSucc 199552065765, Int.negSucc 78040155987, Int.ofNat 105591551876, Int.negSucc 94462820017, Int.negSucc 150195243644,
    Int.ofNat 43300219261, Int.ofNat 285172635503, Int.negSucc 17287545908, Int.negSucc 173495031528, Int.negSucc 13294357364, Int.negSucc 24370627137, Int.ofNat 50594966057, Int.ofNat 63012059433,
    Int.ofNat 10544057848, Int.ofNat 9804920790, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 1850711350752, Int.ofNat 3837089000029, Int.negSucc 3860540088843, Int.ofNat 4130317713830, Int.negSucc 4271473023167, Int.ofNat 4580385690580, Int.negSucc 4722996456268, Int.ofNat 4897465248958,
    Int.negSucc 4849449807217, Int.ofNat 4656134361120, Int.negSucc 4198460037356, Int.ofNat 3438103052991, Int.negSucc 2464695888117, Int.ofNat 1158477242708, Int.ofNat 120590519219, Int.negSucc 1549064870042,
    Int.ofNat 2517700135118, Int.negSucc 3313883886040, Int.ofNat 3244920577518, Int.negSucc 2855564475298, Int.ofNat 1611050963264, Int.negSucc 394791293608, Int.negSucc 1098458655283, Int.ofNat 1882272511556,
    Int.negSucc 2285096661932, Int.ofNat 1731360989373, Int.negSucc 814647680421, Int.negSucc 361446528519, Int.ofNat 1280771931738, Int.negSucc 1503218399182, Int.ofNat 1311662814886, Int.negSucc 356441102317,
    Int.negSucc 283727169373, Int.ofNat 990860812834, Int.negSucc 909134302144, Int.ofNat 585693523091, Int.negSucc 78725307575, Int.negSucc 414730009666, Int.ofNat 410778413857, Int.negSucc 370825705733,
    Int.ofNat 3296479804, Int.ofNat 122717011364, Int.negSucc 239005514860, Int.ofNat 69702703666, Int.ofNat 81227014499, Int.negSucc 147449368435, Int.ofNat 261043987652, Int.ofNat 62456736289,
    Int.negSucc 141938123165, Int.ofNat 207415173498, Int.negSucc 133837111554, Int.negSucc 130998710700, Int.ofNat 101190794632, Int.negSucc 49263818657, Int.negSucc 187657653301, Int.negSucc 12525025593,
    Int.ofNat 289776680110, Int.ofNat 23097416681, Int.negSucc 108147274720, Int.negSucc 38128148811, Int.negSucc 90555250456, Int.ofNat 55247476076, Int.ofNat 76767744626, Int.ofNat 15962225421,
    Int.ofNat 16341534651, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1830372330251, Int.negSucc 3597611974765, Int.ofNat 3545524964556, Int.negSucc 3362951498905, Int.ofNat 3158048774545, Int.negSucc 2815591042128, Int.ofNat 2395320421534, Int.negSucc 1846500447867,
    Int.ofNat 1168316381438, Int.negSucc 421203777657, Int.negSucc 463278570474, Int.ofNat 1266090388226, Int.negSucc 2138080441390, Int.ofNat 2677001750450, Int.negSucc 3162511211028, Int.ofNat 3040410587068,
    Int.negSucc 2808191581924, Int.ofNat 1854242911489, Int.negSucc 972322432781, Int.negSucc 411340329777, Int.ofNat 1277055279368, Int.negSucc 2167437556247, Int.ofNat 2162742669547, Int.negSucc 1864025054689,
    Int.ofNat 881942188858, Int.ofNat 200534501986, Int.negSucc 1117534988540, Int.ofNat 1726524754109, Int.negSucc 1471798164491, Int.ofNat 1018280154978, Int.ofNat 64170752408, Int.negSucc 689129985896,
    Int.ofNat 1187202962843, Int.negSucc 985065071786, Int.ofNat 476762231030, Int.ofNat 113088286156, Int.negSucc 576163776440, Int.ofNat 554389967320, Int.negSucc 371530839649, Int.negSucc 116640479278,
    Int.ofNat 238933620052, Int.negSucc 351501773153, Int.ofNat 48154176485, Int.ofNat 230351720413, Int.negSucc 233152309992, Int.ofNat 257701128739, Int.ofNat 128897773578, Int.negSucc 244878520535,
    Int.ofNat 198788363939, Int.negSucc 3075806540, Int.negSucc 131624767395, Int.negSucc 13615627274, Int.negSucc 23064704659, Int.negSucc 109934457104, Int.negSucc 61899340661, Int.ofNat 199002182536,
    Int.ofNat 56770189217, Int.ofNat 11878513936, Int.negSucc 55444278807, Int.negSucc 168417353650, Int.ofNat 54420277349, Int.ofNat 84224317663, Int.ofNat 23131691998, Int.ofNat 26146455442,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 278341168039, Int.negSucc 632077443129, Int.ofNat 698949310352, Int.negSucc 921972065718, Int.ofNat 1107148164400, Int.negSucc 1460151064432, Int.ofNat 1708838217429, Int.negSucc 2132170457913,
    Int.ofNat 2337926876418, Int.negSucc 2710062344048, Int.ofNat 2707605107649, Int.negSucc 2854092604521, Int.ofNat 2462684419790, Int.negSucc 2231684194045, Int.ofNat 1377968504725, Int.negSucc 787682495982,
    Int.negSucc 330487293384, Int.ofNat 965881675846, Int.negSucc 1834436644660, Int.ofNat 1998809201332, Int.negSucc 2063901400070, Int.ofNat 1467663933783, Int.negSucc 682711990429, Int.negSucc 270833974186,
    Int.ofNat 1172743315224, Int.negSucc 1554810561980, Int.ofNat 1668556258821, Int.negSucc 1018076139770, Int.ofNat 355124362878, Int.ofNat 597863136699, Int.negSucc 1019737857912, Int.ofNat 1184445969606,
    Int.negSucc 746988117591, Int.ofNat 184903207130, Int.ofNat 379900770497, Int.negSucc 656203901130, Int.ofNat 462424576670, Int.negSucc 231223733523, Int.negSucc 292296840071, Int.ofNat 274534522045,
    Int.negSucc 255444482862, Int.negSucc 49236871010, Int.ofNat 329076525113, Int.negSucc 213322232912, Int.ofNat 122862537871, Int.ofNat 170845138299, Int.negSucc 192050591687, Int.ofNat 140629022237,
    Int.ofNat 52764185375, Int.negSucc 65614358392, Int.negSucc 142434442807, Int.negSucc 47805522205, Int.ofNat 29720534395, Int.negSucc 77061284799, Int.ofNat 46596493164, Int.ofNat 67442262005,
    Int.ofNat 160772445290, Int.negSucc 58556565181, Int.negSucc 241718533079, Int.ofNat 46631466611, Int.ofNat 79273440925, Int.ofNat 32086567726, Int.ofNat 40176260802, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1274783833724, Int.ofNat 2380246524210, Int.negSucc 2553489303108, Int.ofNat 2373839321866, Int.negSucc 2532392081427, Int.ofNat 2297653344836, Int.negSucc 2392049277040, Int.ofNat 2036085363673,
    Int.negSucc 1998745839115, Int.ofNat 1459700246002, Int.negSucc 1239497171976, Int.ofNat 510680189867, Int.negSucc 132126071015, Int.negSucc 672837976895, Int.ofNat 1053569837853, Int.negSucc 1673692730626,
    Int.ofNat 1787280369424, Int.negSucc 1909937717409, Int.ofNat 1539954453021, Int.negSucc 1049496953600, Int.ofNat 297850864531, Int.ofNat 485280560250, Int.negSucc 1099318085322, Int.ofNat 1530497036077,
    Int.negSucc 1435423246970, Int.ofNat 1140340832489, Int.negSucc 365385457017, Int.negSucc 233441877734, Int.ofNat 923692437331, Int.negSucc 1002812374626, Int.ofNat 959793297872, Int.negSucc 402612952944,
    Int.negSucc 62590533375, Int.ofNat 428122622261, Int.negSucc 584080822125, Int.ofNat 253028092280, Int.negSucc 119363259197, Int.negSucc 285000185803, Int.ofNat 197501970215, Int.negSucc 95251226337,
    Int.negSucc 85240958690, Int.ofNat 247360050690, Int.negSucc 133773835371, Int.ofNat 45482217212, Int.ofNat 125511559707, Int.negSucc 39688071954, Int.ofNat 116721071141, Int.negSucc 39589976097,
    Int.ofNat 20828621914, Int.negSucc 171068035165, Int.negSucc 116143693609, Int.ofNat 133486606374, Int.negSucc 49878117205, Int.negSucc 97754334604, Int.ofNat 47756107284, Int.ofNat 294604842873,
    Int.negSucc 44634438694, Int.negSucc 288848044391, Int.ofNat 31769232372, Int.ofNat 55250778865, Int.ofNat 42595522641, Int.ofNat 59307813565, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 401377342937, Int.negSucc 949541965954, Int.ofNat 714165363349, Int.negSucc 770619296505, Int.ofNat 443208536228, Int.negSucc 404520337962, Int.negSucc 14089801307, Int.ofNat 142098914435,
    Int.negSucc 626824966653, Int.ofNat 805005725024, Int.negSucc 1282388605780, Int.ofNat 1417915797480, Int.negSucc 1756274492925, Int.ofNat 1710253031192, Int.negSucc 1754793940127, Int.ofNat 1408859199487,
    Int.negSucc 1082124768071, Int.ofNat 462752673916, Int.ofNat 109365478011, Int.negSucc 734645378282, Int.ofNat 1202965746760, Int.negSucc 1415847896918, Int.ofNat 1429853796698, Int.negSucc 1000789090200,
    Int.ofNat 581362373658, Int.ofNat 201782845333, Int.negSucc 562067424212, Int.ofNat 1048139366803, Int.negSucc 883180222087, Int.ofNat 729958659800, Int.negSucc 233404713269, Int.negSucc 192462973726,
    Int.ofNat 364402630114, Int.negSucc 523530798835, Int.ofNat 199874683718, Int.negSucc 115256598055, Int.negSucc 167960867346, Int.ofNat 148666203592, Int.negSucc 95933789545, Int.negSucc 27104531569,
    Int.ofNat 113736822729, Int.negSucc 115661749658, Int.ofNat 139334905755, Int.ofNat 40239919277, Int.ofNat 37002520361, Int.ofNat 172718343244, Int.negSucc 206711814051, Int.ofNat 59130650001,
    Int.negSucc 65963847700, Int.negSucc 183947142798, Int.ofNat 124695813633, Int.ofNat 661644678, Int.negSucc 162198508237, Int.ofNat 4868407551, Int.ofNat 366356771664, Int.negSucc 16959852621,
    Int.negSucc 288499336695, Int.ofNat 11637210932, Int.ofNat 6465499307, Int.ofNat 54099396909, Int.ofNat 84134340174, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 636963839707, Int.negSucc 1453517164305, Int.ofNat 1322503457244, Int.negSucc 1546504750629, Int.ofNat 1450208071530, Int.negSucc 1694782862612, Int.ofNat 1599547266549, Int.negSucc 1817375158351,
    Int.ofNat 1668834945748, Int.negSucc 1790025572057, Int.ofNat 1522707631734, Int.negSucc 1471808092234, Int.ofNat 1040783884451, Int.negSucc 778940352255, Int.ofNat 215002133887, Int.ofNat 202162578470,
    Int.negSucc 742149849358, Int.ofNat 1136095554213, Int.negSucc 1389647684595, Int.ofNat 1528360856391, Int.negSucc 1278689170144, Int.ofNat 1060643169682, Int.negSucc 367486677582, Int.negSucc 13397014254,
    Int.ofNat 728006717441, Int.negSucc 876762723870, Int.ofNat 1110898596660, Int.negSucc 829613100667, Int.ofNat 496579426418, Int.negSucc 74351551538, Int.negSucc 369893106705, Int.ofNat 456915652964,
    Int.negSucc 549204967683, Int.ofNat 248485424733, Int.negSucc 79985065466, Int.negSucc 203189558075, Int.ofNat 213226029115, Int.negSucc 217604767882, Int.ofNat 2711899039, Int.ofNat 143823071849,
    Int.negSucc 194307293753, Int.ofNat 292163780939, Int.ofNat 21127452939, Int.negSucc 61916464034, Int.ofNat 265561962068, Int.negSucc 293480067305, Int.ofNat 20353463726, Int.ofNat 90975962483,
    Int.negSucc 203372077446, Int.ofNat 4955514711, Int.ofNat 38699857571, Int.negSucc 113550958062, Int.negSucc 41090135952, Int.ofNat 346459841425, Int.ofNat 14973861124, Int.negSucc 227337184450,
    Int.negSucc 9972538942, Int.negSucc 69877402873, Int.ofNat 65705009395, Int.ofNat 114728645692, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 748685149533, Int.ofNat 1309366634096, Int.negSucc 1453704489322, Int.ofNat 1224147672959, Int.negSucc 1309026100202, Int.ofNat 1029070760856, Int.negSucc 1028122636708, Int.ofNat 686933884070,
    Int.negSucc 574021523413, Int.ofNat 175721217849, Int.ofNat 54720309253, Int.negSucc 467376422436, Int.ofNat 774350308998, Int.negSucc 1100744343881, Int.ofNat 1381688053125, Int.negSucc 1473943898336,
    Int.ofNat 1589701468505, Int.negSucc 1321564117669, Int.ofNat 1180972485384, Int.negSucc 568876702959, Int.ofNat 239169686938, Int.ofNat 469337151038, Int.negSucc 736446691598, Int.ofNat 1147781698411,
    Int.negSucc 1082243816351, Int.ofNat 956708207118, Int.negSucc 555189435945, Int.ofNat 86290880856, Int.ofNat 296084962354, Int.negSucc 609446633789, Int.ofNat 588753730158, Int.negSucc 488850606716,
    Int.ofNat 106526221349, Int.ofNat 95785604965, Int.negSucc 398963972227, Int.ofNat 274411956728, Int.negSucc 203728466220, Int.negSucc 96742339680, Int.ofNat 337475729412, Int.negSucc 267385151311,
    Int.ofNat 298195963798, Int.ofNat 108088566874, Int.negSucc 243754942187, Int.ofNat 306794294663, Int.negSucc 215669552907, Int.negSucc 57029823704, Int.ofNat 167932022948, Int.negSucc 161631295830,
    Int.negSucc 141956600173, Int.ofNat 34594091981, Int.ofNat 19589864729, Int.negSucc 66159527012, Int.ofNat 239424810125, Int.ofNat 38141418338, Int.negSucc 107032803985, Int.negSucc 27860499162,
    Int.negSucc 171860813494, Int.ofNat 76257011024, Int.ofNat 150422002129, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 250797900141, Int.ofNat 477201518049, Int.negSucc 557999175931, Int.ofNat 598357385620, Int.negSucc 720770241064, Int.ofNat 826303511596, Int.negSucc 965502268294, Int.ofNat 1122277044815,
    Int.negSucc 1236920186922, Int.ofNat 1408288303859, Int.negSucc 1436803281418, Int.ofNat 1560571864733, Int.negSucc 1430016896541, Int.ofNat 1432862941986, Int.negSucc 1090897724186, Int.ofNat 929095226962,
    Int.negSucc 398044796929, Int.ofNat 114520171848, Int.ofNat 462966518431, Int.negSucc 710173971092, Int.ofNat 1095930535811, Int.negSucc 1098878074392, Int.ofNat 1100137703136, Int.negSucc 772870215142,
    Int.ofNat 434590186041, Int.ofNat 33063856935, Int.negSucc 389634426735, Int.ofNat 612970690073, Int.negSucc 663691294691, Int.ofNat 424731005131, Int.negSucc 223925874446, Int.negSucc 232322997821,
    Int.ofNat 280764313169, Int.negSucc 465145021506, Int.ofNat 181257687222, Int.ofNat 37923514107, Int.negSucc 253187515420, Int.ofNat 464938247591, Int.negSucc 223260440930, Int.ofNat 114488474495,
    Int.ofNat 225589964044, Int.negSucc 321649065516, Int.ofNat 255637263436, Int.negSucc 47653823192, Int.negSucc 101959876190, Int.ofNat 97159213825, Int.negSucc 93425240212, Int.negSucc 207595902285,
    Int.negSucc 14094043199, Int.ofNat 158737728731, Int.negSucc 55188291420, Int.ofNat 87024776735, Int.ofNat 40798461242, Int.ofNat 52494528906, Int.negSucc 36620993987, Int.negSucc 291792138815,
    Int.ofNat 84491676572, Int.ofNat 189662524424, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 708896313204, Int.negSucc 1363752640922, Int.ofNat 1417112339972, Int.negSucc 1354875668635, Int.ofNat 1402690462940, Int.negSucc 1313311903297, Int.ofNat 1338688587988, Int.negSucc 1194648318513,
    Int.ofNat 1172229916035, Int.negSucc 944926665385, Int.ofNat 851252933314, Int.negSucc 526202155528, Int.ofNat 359185693581, Int.ofNat 41907651015, Int.negSucc 239185679630, Int.ofNat 640293066531,
    Int.negSucc 769560616137, Int.ofNat 1049172376276, Int.negSucc 989107562045, Int.ofNat 1038139540534, Int.negSucc 732358695443, Int.ofNat 547868252134, Int.negSucc 105053714326, Int.negSucc 158273423938,
    Int.ofNat 464778063029, Int.negSucc 586931745485, Int.ofNat 509449291637, Int.negSucc 424714455750, Int.ofNat 15509503597, Int.ofNat 73499593087, Int.negSucc 427605866214, Int.ofNat 281836144367,
    Int.negSucc 250531422355, Int.negSucc 24625668685, Int.ofNat 286424908579, Int.negSucc 311494599927, Int.ofNat 368095185782, Int.negSucc 82239723290, Int.negSucc 81302341985, Int.ofNat 269057907225,
    Int.negSucc 222658409054, Int.ofNat 162254574340, Int.ofNat 47771661175, Int.negSucc 77254862097, Int.negSucc 62262704415, Int.negSucc 54963917269, Int.negSucc 138622138742, Int.negSucc 78742209440,
    Int.ofNat 219060297671, Int.negSucc 11084713753, Int.negSucc 46044677287, Int.ofNat 17577221925, Int.ofNat 215922571487, Int.negSucc 32171127368, Int.negSucc 416472140322, Int.ofNat 89251687185,
    Int.ofNat 230016253025, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 232494758818, Int.ofNat 522431477886, Int.negSucc 424745230091, Int.ofNat 446000403638, Int.negSucc 301950230085, Int.ofNat 289933150719, Int.negSucc 94097129249, Int.ofNat 55045078447,
    Int.ofNat 190938238547, Int.negSucc 240229868477, Int.ofNat 518918572834, Int.negSucc 544158860587, Int.ofNat 815378558396, Int.negSucc 765228695917, Int.ofNat 969088184943, Int.negSucc 792950886909,
    Int.ofNat 871506890353, Int.negSucc 559232783440, Int.ofNat 495461036600, Int.negSucc 122609200746, Int.negSucc 27725175975, Int.ofNat 295518146971, Int.negSucc 422372574230, Int.ofNat 416079311732,
    Int.negSucc 442902128349, Int.ofNat 147686130100, Int.negSucc 122566941957, Int.negSucc 239344919242, Int.ofNat 179507838557, Int.negSucc 309368455869, Int.ofNat 125233951155, Int.ofNat 25777231078,
    Int.negSucc 166129353411, Int.ofNat 313858840696, Int.negSucc 236937811014, Int.ofNat 167183335374, Int.ofNat 32660129675, Int.negSucc 107505812964, Int.ofNat 224278007648, Int.negSucc 70142498336,
    Int.ofNat 114052083099, Int.negSucc 18906555585, Int.negSucc 15226988463, Int.negSucc 171538441704, Int.negSucc 79147270152, Int.ofNat 20670662344, Int.negSucc 116955244988, Int.ofNat 160061276151,
    Int.ofNat 45025815528, Int.negSucc 99266714332, Int.negSucc 27440968272, Int.ofNat 341558337846, Int.negSucc 13123540804, Int.negSucc 529053978580, Int.ofNat 89717068236, Int.ofNat 268352295196,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 198238606012, Int.ofNat 571258314011, Int.negSucc 418309613328, Int.ofNat 618121906610, Int.negSucc 478595966790, Int.ofNat 699971841399, Int.negSucc 560585739197, Int.ofNat 790899477566,
    Int.negSucc 633982215579, Int.ofNat 849491343233, Int.negSucc 656108685168, Int.ofNat 823604843488, Int.negSucc 582237332933, Int.ofNat 667847503252, Int.negSucc 389314090210, Int.ofNat 375226730714,
    Int.negSucc 107660257707, Int.ofNat 9925381842, Int.ofNat 162433245051, Int.negSucc 291115434997, Int.ofNat 284477857897, Int.negSucc 382196340670, Int.ofNat 182883811340, Int.negSucc 227413566909,
    Int.negSucc 56337964008, Int.ofNat 23098263913, Int.negSucc 208669725818, Int.ofNat 127177782747, Int.negSucc 116443791648, Int.negSucc 4129109749, Int.ofNat 108204383434, Int.negSucc 177737193142,
    Int.ofNat 196373971332, Int.negSucc 146159086229, Int.ofNat 92367023448, Int.ofNat 54057009177, Int.ofNat 39812494, Int.ofNat 178291096550, Int.negSucc 45178833575, Int.ofNat 142021408784,
    Int.negSucc 172569515810, Int.ofNat 11859862523, Int.negSucc 131091177842, Int.negSucc 147966273053, Int.ofNat 157154907940, Int.negSucc 100237413681, Int.ofNat 12124191214, Int.ofNat 83603325681,
    Int.negSucc 43944919951, Int.negSucc 81310332181, Int.ofNat 393975271282, Int.ofNat 18501152303, Int.negSucc 612247507968, Int.ofNat 85593964966, Int.ofNat 301211759914, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 388369129626, Int.negSucc 594306141472, Int.ofNat 771352552541, Int.negSucc 587145180348, Int.ofNat 750115833187, Int.negSucc 564256504497, Int.ofNat 698957527163, Int.negSucc 510720237817,
    Int.ofNat 599023832245, Int.negSucc 410802755225, Int.ofNat 435399880489, Int.negSucc 257827834975, Int.ofNat 210553547587, Int.negSucc 66772590221, Int.negSucc 41806587834, Int.ofNat 117478336729,
    Int.negSucc 253637207199, Int.ofNat 228518191028, Int.negSucc 344699197694, Int.ofNat 212505619600, Int.negSucc 273312404260, Int.ofNat 76803144982, Int.negSucc 88452946699, Int.negSucc 88073116624,
    Int.ofNat 73765175923, Int.negSucc 158057115520, Int.ofNat 85189194422, Int.negSucc 80010783392, Int.negSucc 47745340318, Int.ofNat 73498534344, Int.negSucc 169476941144, Int.ofNat 179260580318,
    Int.negSucc 130584724779, Int.ofNat 171660127724, Int.ofNat 50372915595, Int.ofNat 36832108967, Int.ofNat 210461595624, Int.negSucc 181779681638, Int.ofNat 186672526238, Int.negSucc 245356491494,
    Int.negSucc 40509650326, Int.ofNat 31732053824, Int.negSucc 204875183925, Int.ofNat 169693361203, Int.negSucc 33560136546, Int.negSucc 138752493358, Int.ofNat 81572928756, Int.ofNat 102302256675,
    Int.negSucc 126517718813, Int.ofNat 355765519002, Int.ofNat 57538847423, Int.negSucc 652113145929, Int.ofNat 77206966677, Int.ofNat 325308700707, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 148197097013, Int.ofNat 338151520369, Int.negSucc 280064388074, Int.ofNat 298487248592, Int.negSucc 230447542829, Int.ofNat 218615344385, Int.negSucc 147083722362, Int.ofNat 100524868332,
    Int.negSucc 33728995213, Int.negSucc 45784936811, Int.ofNat 96035743728, Int.negSucc 196572823162, Int.ofNat 214484599176, Int.negSucc 312876921558, Int.ofNat 281768564503, Int.negSucc 349479453881,
    Int.ofNat 259627985399, Int.negSucc 277863349714, Int.ofNat 136834938265, Int.negSucc 116109240185, Int.negSucc 45909566720, Int.ofNat 57213114263, Int.negSucc 195999892974, Int.ofNat 133846486850,
    Int.negSucc 213175611292, Int.ofNat 54033214863, Int.negSucc 64183335525, Int.negSucc 120805428370, Int.ofNat 166111058296, Int.negSucc 225695502166, Int.ofNat 302676285881, Int.negSucc 126617153414,
    Int.ofNat 196832583445, Int.ofNat 126750440474, Int.negSucc 112604535526, Int.ofNat 292996179150, Int.negSucc 324437843183, Int.ofNat 159247525616, Int.negSucc 141342005140, Int.negSucc 145729126542,
    Int.ofNat 182759432360, Int.negSucc 197670678271, Int.ofNat 42902430485, Int.ofNat 46440079087, Int.negSucc 199806551301, Int.ofNat 34306059268, Int.ofNat 281923044221, Int.negSucc 147320636134,
    Int.ofNat 233834456175, Int.ofNat 96902961315, Int.negSucc 641383101147, Int.ofNat 65463342312, Int.ofNat 338065904656, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 113757397526, Int.ofNat 234995031986, Int.negSucc 238971846695, Int.ofNat 255108421103, Int.negSucc 270226873373, Int.ofNat 289173429225, Int.negSucc 311541472481, Int.ofNat 324099484699,
    Int.negSucc 346047580992, Int.ofNat 339621699944, Int.negSucc 351045744818, Int.ofNat 311029167461, Int.negSucc 303781299295, Int.ofNat 217647480072, Int.negSucc 193416947234, Int.ofNat 57852410605,
    Int.negSucc 36697560565, Int.negSucc 134347843461, Int.ofNat 112695733180, Int.negSucc 284401580084, Int.ofNat 177123073105, Int.negSucc 301264139161, Int.ofNat 100328742468, Int.negSucc 136263906893,
    Int.negSucc 91451483461, Int.ofNat 149719595152, Int.negSucc 265609945295, Int.ofNat 373856729042, Int.negSucc 254718333991, Int.ofNat 334767582646, Int.negSucc 12640350838, Int.ofNat 9911333787,
    Int.ofNat 276721033308, Int.negSucc 324045922821, Int.ofNat 316215745508, Int.negSucc 294185098270, Int.ofNat 34404024427, Int.ofNat 67388914888, Int.negSucc 226180172123, Int.ofNat 191580386380,
    Int.negSucc 118300472888, Int.negSucc 139973936585, Int.ofNat 93415386529, Int.negSucc 124662378512, Int.negSucc 41721308633, Int.ofNat 422000074308, Int.negSucc 135475431960, Int.ofNat 57625632429,
    Int.ofNat 129390692167, Int.negSucc 581298840337, Int.ofNat 51692558779, Int.ofNat 338065904656, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 135639965176, Int.negSucc 277010338306, Int.ofNat 261882587020, Int.negSucc 262870463886, Int.ofNat 231405994742, Int.negSucc 230701290949, Int.ofNat 173980730093, Int.negSucc 174614679178,
    Int.ofNat 83392363134, Int.negSucc 90864854271, Int.negSucc 40936526761, Int.ofNat 15767600408, Int.negSucc 185690565373, Int.ofNat 125099719149, Int.negSucc 316311283217, Int.ofNat 199058295297,
    Int.negSucc 377711186675, Int.ofNat 191166947036, Int.negSucc 312417892148, Int.ofNat 73382517482, Int.negSucc 99901949745, Int.negSucc 126695815562, Int.ofNat 197869078966, Int.negSucc 306314628726,
    Int.ofNat 425900724724, Int.negSucc 325981530804, Int.ofNat 409178666694, Int.negSucc 117889196532, Int.ofNat 106648063792, Int.ofNat 203967783912, Int.negSucc 270468359489, Int.ofNat 372650993751,
    Int.negSucc 370221442410, Int.ofNat 208863199847, Int.negSucc 81652741965, Int.negSucc 119453231580, Int.ofNat 204503488582, Int.negSucc 217857797221, Int.ofNat 38682540601, Int.negSucc 9469156435,
    Int.negSucc 253273559533, Int.ofNat 78912124649, Int.ofNat 60718354343, Int.negSucc 116774869799, Int.ofNat 465194108095, Int.negSucc 92991248133, Int.negSucc 130141232605, Int.ofNat 149489024549,
    Int.negSucc 481376414378, Int.ofNat 37400083379, Int.ofNat 325308700707, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 79600818106, Int.negSucc 229790759638, Int.ofNat 157835402395, Int.negSucc 234278117502, Int.ofNat 151119242531, Int.negSucc 237611181361, Int.ofNat 130929726619, Int.negSucc 227659505961,
    Int.ofNat 83442793824, Int.negSucc 185379720655, Int.negSucc 9111820623, Int.negSucc 87437894358, Int.negSucc 161908611790, Int.ofNat 84654661695, Int.negSucc 373903594168, Int.ofNat 326848994169,
    Int.negSucc 609009334267, Int.ofNat 590439001196, Int.negSucc 783048048384, Int.ofNat 771121000654, Int.negSucc 777810168517, Int.ofNat 735102783758, Int.negSucc 502152403196, Int.ofNat 400163026009,
    Int.ofNat 11162787937, Int.negSucc 155029844547, Int.ofNat 544966847928, Int.negSucc 650181153257, Int.ofNat 782594664521, Int.negSucc 749096285641, Int.ofNat 562150376342, Int.negSucc 373157329767,
    Int.ofNat 95989706762, Int.ofNat 112663471363, Int.negSucc 184975306233, Int.ofNat 223310846078, Int.negSucc 157035101795, Int.ofNat 23922116957, Int.negSucc 198776122228, Int.ofNat 141809940835,
    Int.negSucc 479697066751, Int.ofNat 604876488178, Int.negSucc 393950885193, Int.ofNat 364506299385, Int.ofNat 301904079453, Int.negSucc 635877391872, Int.ofNat 530150196514, Int.negSucc 587176803467,
    Int.ofNat 23998138800, Int.ofNat 301211759914, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r2_e0_M : List (List Int) := c2_HH_5_r2_e0_p0 ++ c2_HH_5_r2_e0_p1 ++ c2_HH_5_r2_e0_p2 ++ c2_HH_5_r2_e0_p3 ++ c2_HH_5_r2_e0_p4 ++ c2_HH_5_r2_e0_p5 ++ c2_HH_5_r2_e0_p6
private def c2_HH_5_r2_e0 : List (List Int) × Nat := (c2_HH_5_r2_e0_M, 209385546229809939)
private def c2_HH_5_r2 : List (List (List Int) × Nat) := [c2_HH_5_r2_e0]

private def c2_HH_5_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1058035684016534706, Int.negSucc 1985501019391525602, Int.ofNat 1630703231870426905, Int.negSucc 1148056571102447402, Int.ofNat 657071545910264295, Int.negSucc 258724401585612883, Int.ofNat 6251426400602787, Int.ofNat 101390106380875617,
    Int.negSucc 104781537166164481, Int.ofNat 58565461437201604, Int.negSucc 8257818306722603, Int.negSucc 21840299485721207, Int.ofNat 28167242089586218, Int.negSucc 19447694681253471, Int.ofNat 6891967342643029, Int.ofNat 2122473783702806,
    Int.negSucc 5570778556269048, Int.ofNat 5010504348023718, Int.negSucc 2964695394061803, Int.ofNat 1188182450484928, Int.negSucc 253310003748448, Int.negSucc 27484369100694, Int.ofNat 29762196789776, Int.ofNat 5432094840759,
    Int.negSucc 10233001850573, Int.ofNat 491910334856, Int.ofNat 3940580243615, Int.negSucc 1471812681858, Int.negSucc 1178444019760, Int.ofNat 1127243201238, Int.ofNat 125246453403, Int.negSucc 592210334439,
    Int.ofNat 176137706213, Int.ofNat 189201869283, Int.negSucc 177905744306, Int.negSucc 59563565840, Int.ofNat 76875938936, Int.negSucc 8723595447, Int.negSucc 75543875546, Int.ofNat 24242115699,
    Int.ofNat 41680286664, Int.negSucc 38280704878, Int.ofNat 17245943371, Int.ofNat 47667388237, Int.negSucc 14741772644, Int.ofNat 13357946447, Int.ofNat 29261774519, Int.negSucc 25161146677,
    Int.negSucc 3385531115, Int.ofNat 4348750158, Int.negSucc 39182995691, Int.negSucc 13541575939, Int.ofNat 13023602345, Int.negSucc 10983089683, Int.negSucc 3741288, Int.ofNat 40929016663,
    Int.ofNat 24097027292, Int.negSucc 16882180563, Int.negSucc 4809370362, Int.ofNat 10872656059, Int.negSucc 17076057673, Int.negSucc 38768795030, Int.negSucc 5177642448, Int.ofNat 38480848345,
    Int.ofNat 29536020384, Int.negSucc 4558331000, Int.negSucc 19395993378, Int.negSucc 7146408461, Int.ofNat 13737358896, Int.ofNat 17416298324, Int.ofNat 6882372898, Int.negSucc 5407613025,
    Int.negSucc 12367438016, Int.negSucc 12071709433, Int.negSucc 8715960723, Int.negSucc 5013340664, Int.negSucc 2432531038, Int.negSucc 1024195895, Int.negSucc 374921982, Int.negSucc 123286663
],
  [
    Int.negSucc 1723929233354024638, Int.ofNat 3223631027828494390, Int.negSucc 2616164107904641642, Int.ofNat 1795269771564674859, Int.negSucc 970160954439639476, Int.ofNat 315126028505328256, Int.ofNat 81750866873306601, Int.negSucc 228711862758473904,
    Int.ofNat 202357523421748770, Int.negSucc 101185182447702090, Int.ofNat 4340155127187760, Int.ofNat 48788981970028510, Int.negSucc 56119918034394930, Int.ofNat 36465357846348896, Int.negSucc 11464500068567694, Int.negSucc 5507963479006100,
    Int.ofNat 11424349599926041, Int.negSucc 9795932904704782, Int.ofNat 5611083083908096, Int.negSucc 2160908353584062, Int.ofNat 414338286707829, Int.ofNat 75753977308185, Int.negSucc 57277609616131, Int.negSucc 13452345236888,
    Int.ofNat 20272796044464, Int.negSucc 17565873750, Int.negSucc 7993408313222, Int.ofNat 2817239521374, Int.ofNat 2461885113220, Int.negSucc 2107912723244, Int.negSucc 327158325385, Int.ofNat 1115140572668,
    Int.negSucc 261695169239, Int.negSucc 532877234078, Int.ofNat 321830206003, Int.ofNat 88573364000, Int.negSucc 295743855057, Int.ofNat 51669499812, Int.ofNat 71296313194, Int.negSucc 83268403373,
    Int.ofNat 14417077771, Int.ofNat 25040753270, Int.ofNat 38062622492, Int.ofNat 30419606301, Int.negSucc 7501917001, Int.ofNat 62563912430, Int.ofNat 22987836105, Int.negSucc 50628667474,
    Int.ofNat 11423759443, Int.ofNat 1182582099, Int.negSucc 84050543884, Int.negSucc 27122214608, Int.ofNat 38082798496, Int.negSucc 29902893463, Int.negSucc 5447675798, Int.ofNat 91773044159,
    Int.ofNat 45718483889, Int.negSucc 37835734477, Int.negSucc 8214065436, Int.ofNat 25890639447, Int.negSucc 39783202567, Int.negSucc 76690883057, Int.negSucc 4951689714, Int.ofNat 70600000908,
    Int.ofNat 62573298589, Int.negSucc 8760034675, Int.negSucc 42402464929, Int.negSucc 10492518554, Int.ofNat 25861516981, Int.ofNat 34831451017, Int.ofNat 14403485918, Int.negSucc 11798064756,
    Int.negSucc 24233904211, Int.negSucc 24367285944, Int.negSucc 17310169768, Int.negSucc 9988974399, Int.negSucc 4850556603, Int.negSucc 2025560439, Int.negSucc 749027882, Int.negSucc 242399967
],
  [
    Int.ofNat 732362961048915863, Int.negSucc 1336877048850950920, Int.ofNat 995600759187956079, Int.negSucc 549689915921451619, Int.ofNat 129405135532438029, Int.ofNat 163643973157817268, Int.negSucc 288814613608891311, Int.ofNat 268962961366096788,
    Int.negSucc 166975243018717507, Int.ofNat 51677347951291456, Int.ofNat 29560348454685476, Int.negSucc 61296077800149963, Int.ofNat 53881779357814544, Int.negSucc 28752205868234568, Int.ofNat 4706293286670163, Int.ofNat 8958493643059721,
    Int.negSucc 12038557111290546, Int.ofNat 9030496969197415, Int.negSucc 4656352293828105, Int.ofNat 1543930144389475, Int.negSucc 161387092449108, Int.negSucc 126843795045406, Int.ofNat 48422322080778, Int.ofNat 21085546577252,
    Int.negSucc 18934756712059, Int.negSucc 2411362246435, Int.ofNat 8250278057372, Int.negSucc 1789972201506, Int.negSucc 2894331477215, Int.ofNat 1972228891320, Int.ofNat 579993362247, Int.negSucc 1183480546082,
    Int.ofNat 200436036773, Int.ofNat 435226091643, Int.negSucc 304622310189, Int.negSucc 168976031355, Int.ofNat 148877220395, Int.ofNat 10631727091, Int.negSucc 159924783426, Int.ofNat 39555852032,
    Int.ofNat 91902172190, Int.negSucc 74216049364, Int.ofNat 30655256262, Int.ofNat 94703296312, Int.negSucc 26462920382, Int.ofNat 26115279825, Int.ofNat 55276875700, Int.negSucc 49425134675,
    Int.negSucc 5841839199, Int.ofNat 6261710981, Int.negSucc 78782570206, Int.negSucc 24340926610, Int.ofNat 25841852186, Int.negSucc 23117240900, Int.ofNat 2576363026, Int.ofNat 82842229367,
    Int.ofNat 45629855249, Int.negSucc 34642471710, Int.negSucc 8378342887, Int.ofNat 21090991786, Int.negSucc 35916784393, Int.negSucc 76785685219, Int.negSucc 8095890039, Int.ofNat 78003326071,
    Int.ofNat 57937014013, Int.negSucc 10841085069, Int.negSucc 38766059677, Int.negSucc 13244141411, Int.ofNat 28085343168, Int.ofNat 34699175052, Int.ofNat 13084585670, Int.negSucc 11361355043,
    Int.negSucc 24898907276, Int.negSucc 24053767986, Int.negSucc 17234085156, Int.negSucc 9861983103, Int.negSucc 4760476045, Int.negSucc 1995302968, Int.negSucc 727222137, Int.negSucc 238003727
],
  [
    Int.ofNat 404765543204514617, Int.negSucc 817869450833232837, Int.ofNat 830422296042505039, Int.negSucc 817349078374286372, Int.ofNat 749577418657902750, Int.negSucc 616898597308512383, Int.ofNat 435727827387543247, Int.negSucc 242677738252744970,
    Int.ofNat 78287587077585314, Int.ofNat 29780256299877323, Int.negSucc 75627857666375347, Int.ofNat 73037578317771258, Int.negSucc 45531245230058190, Int.ofNat 14973985258735512, Int.ofNat 5694005511039834, Int.negSucc 13570479634252351,
    Int.ofNat 12334850222329308, Int.negSucc 7502679151243741, Int.ofNat 3090283452144605, Int.negSucc 618742249417523, Int.negSucc 181510719255189, Int.ofNat 177601807656472, Int.negSucc 26003355168811, Int.negSucc 32459408062123,
    Int.ofNat 15804435452416, Int.ofNat 6639821214732, Int.negSucc 8290827032025, Int.ofNat 425296410878, Int.ofNat 3402421525146, Int.negSucc 1466242297660, Int.negSucc 972229724564, Int.ofNat 1077469095794,
    Int.ofNat 41897953701, Int.negSucc 635613982333, Int.ofNat 217329075551, Int.ofNat 177293652010, Int.negSucc 275901884377, Int.negSucc 1447418482, Int.ofNat 82416829076, Int.negSucc 54968719729,
    Int.negSucc 2657413693, Int.ofNat 18213911225, Int.ofNat 53964920520, Int.ofNat 27066097394, Int.negSucc 15198997575, Int.ofNat 68613845238, Int.ofNat 21307960671, Int.negSucc 55427020721,
    Int.ofNat 13974964266, Int.negSucc 847387604, Int.negSucc 85470123315, Int.negSucc 23710062088, Int.ofNat 38358748253, Int.negSucc 30068746410, Int.negSucc 2144884164, Int.ofNat 93137220421,
    Int.ofNat 41988859954, Int.negSucc 39800160636, Int.negSucc 6571697921, Int.ofNat 25144700042, Int.negSucc 42912367371, Int.negSucc 76074547191, Int.ofNat 278706296, Int.ofNat 72702795531,
    Int.ofNat 59543743575, Int.negSucc 11498830391, Int.negSucc 42537621840, Int.negSucc 8547847669, Int.ofNat 27366037920, Int.ofNat 34312665766, Int.ofNat 13109623326, Int.negSucc 12856872086,
    Int.negSucc 24598723507, Int.negSucc 24141944135, Int.negSucc 16932663428, Int.negSucc 9654728261, Int.negSucc 4644615787, Int.negSucc 1921509499, Int.negSucc 704061276, Int.negSucc 225953425
],
  [
    Int.negSucc 1205850493151167787, Int.ofNat 2319063105434803880, Int.negSucc 2056351333376548025, Int.ofNat 1666403889619533877, Int.negSucc 1211549284229512985, Int.ofNat 760944976127104436, Int.negSucc 375757836717903096, Int.ofNat 96082895338988150,
    Int.ofNat 66162988924906429, Int.negSucc 125857667185447920, Int.ofNat 115533947480262015, Int.negSucc 72389412270765647, Int.ofNat 26650564861458839, Int.ofNat 4718052634244024, Int.negSucc 17914152297270021, Int.ofNat 17675578361452451,
    Int.negSucc 11427607405058055, Int.ofNat 4996298376720116, Int.negSucc 1021709285259229, Int.negSucc 450457616841282, Int.ofNat 510192027956965, Int.negSucc 189080250590103, Int.negSucc 14320819696165, Int.ofNat 44434960867360,
    Int.negSucc 8928895774856, Int.negSucc 11836589941651, Int.ofNat 7615515654234, Int.ofNat 1921540712474, Int.negSucc 3970723379903, Int.ofNat 846962598172, Int.ofNat 1459035965974, Int.negSucc 1027197669609,
    Int.negSucc 266707888504, Int.ofNat 543922419911, Int.negSucc 122255638136, Int.negSucc 301108442483, Int.ofNat 114164235172, Int.ofNat 94139803495, Int.negSucc 175917959308, Int.ofNat 8987706453,
    Int.ofNat 113450629217, Int.negSucc 63358904371, Int.ofNat 19617912766, Int.ofNat 90294622684, Int.negSucc 16547590377, Int.ofNat 25126849885, Int.ofNat 44528405952, Int.negSucc 46551264417,
    Int.negSucc 2684598644, Int.negSucc 1314871994, Int.negSucc 79804057486, Int.negSucc 15989551508, Int.ofNat 25100305283, Int.negSucc 26447237366, Int.ofNat 10362151717, Int.ofNat 85470570717,
    Int.ofNat 37766010876, Int.negSucc 37033316247, Int.negSucc 4580832709, Int.ofNat 18906403745, Int.negSucc 41166847356, Int.negSucc 74113739298, Int.negSucc 1231150854, Int.ofNat 80711532292,
    Int.ofNat 54315773483, Int.negSucc 15871959127, Int.negSucc 38488465272, Int.negSucc 10017677342, Int.ofNat 29807077674, Int.ofNat 34174099204, Int.ofNat 11025038526, Int.negSucc 12961940393,
    Int.negSucc 25337319941, Int.negSucc 23754054145, Int.negSucc 16636717868, Int.negSucc 9374551912, Int.negSucc 4455896399, Int.negSucc 1842269857, Int.negSucc 662707672, Int.negSucc 213790382
],
  [
    Int.ofNat 1400576545181369799, Int.negSucc 2655278921223098280, Int.ofNat 2251246721527780600, Int.negSucc 1679336053593281663, Int.ofNat 1058933437087203960, Int.negSucc 503947989274333464, Int.ofNat 93359602858380598, Int.ofNat 143734277430668205,
    Int.negSucc 225448997805655593, Int.ofNat 200540149579822990, Int.negSucc 126215864831031964, Int.ofNat 49201486586443164, Int.ofNat 4150814133545588, Int.negSucc 27755741267700638, Int.ofNat 28864358155699048, Int.negSucc 19239936760402494,
    Int.ofNat 8520100581244038, Int.negSucc 1495518378847341, Int.negSucc 1292465454432858, Int.ofNat 1434378049880676, Int.negSucc 708111092391069, Int.ofNat 129764477006269, Int.ofNat 70714951419501, Int.negSucc 51001204924013,
    Int.negSucc 2666396130258, Int.ofNat 17446310197010, Int.negSucc 5488310641851, Int.negSucc 4565649764449, Int.ofNat 4151814571098, Int.ofNat 293489313762, Int.negSucc 1994051613358, Int.ofNat 708268028486,
    Int.ofNat 647461700585, Int.negSucc 711791416797, Int.negSucc 41488744833, Int.ofNat 315015704473, Int.negSucc 196223368906, Int.negSucc 104787212332, Int.ofNat 84388871072, Int.ofNat 8335181159,
    Int.negSucc 29590065525, Int.negSucc 1324182885, Int.ofNat 83715883246, Int.ofNat 24052553537, Int.negSucc 30631222314, Int.ofNat 78011028470, Int.ofNat 18872249910, Int.negSucc 63635593443,
    Int.ofNat 17803999302, Int.negSucc 5199120329, Int.negSucc 86830610966, Int.negSucc 16920661562, Int.ofNat 37850183657, Int.negSucc 29657580749, Int.ofNat 4995271108, Int.ofNat 94605002417,
    Int.ofNat 34167093667, Int.negSucc 42827830725, Int.negSucc 3307340490, Int.ofNat 22996891268, Int.negSucc 48787957903, Int.negSucc 74056974591, Int.ofNat 10699145230, Int.ofNat 76284505123,
    Int.ofNat 52988098026, Int.negSucc 16747709019, Int.negSucc 42282286331, Int.negSucc 4590953018, Int.ofNat 30154302085, Int.ofNat 33063494876, Int.ofNat 10454609417, Int.negSucc 14879223158,
    Int.negSucc 25223237410, Int.negSucc 23635697284, Int.negSucc 16166896352, Int.negSucc 9002423417, Int.negSucc 4250144805, Int.negSucc 1725879588, Int.negSucc 620710234, Int.negSucc 195907979
],
  [
    Int.negSucc 1033957381997904836, Int.ofNat 1923083321592277982, Int.negSucc 1528335979695278737, Int.ofNat 988566345104410927, Int.negSucc 436917391299713975, Int.negSucc 9219364474696582, Int.ofNat 281861614122203078, Int.negSucc 374198995638109106,
    Int.ofNat 329276266973349899, Int.negSucc 214005152297192639, Int.ofNat 91359233323295419, Int.negSucc 1685145454796119, Int.negSucc 42233242202964422, Int.ofNat 48569864749659728, Int.negSucc 34658261782971082, Int.ofNat 16504641436262985,
    Int.negSucc 3336065868026915, Int.negSucc 2637786034185983, Int.ofNat 3429879098634006, Int.negSucc 2077165804986887, Int.ofNat 684614934168200, Int.ofNat 6348400055530, Int.negSucc 128495874339446, Int.ofNat 44537091923397,
    Int.ofNat 19619870736949, Int.negSucc 21335009035220, Int.ofNat 1320792809968, Int.ofNat 7767377042442, Int.negSucc 3794005707056, Int.negSucc 1622628291496, Int.ofNat 2376397570934, Int.negSucc 313743430680,
    Int.negSucc 991240272986, Int.ofNat 507968159787, Int.ofNat 243201892260, Int.negSucc 445091869931, Int.negSucc 2544079266, Int.ofNat 219464106977, Int.negSucc 166751104730, Int.negSucc 49592293256,
    Int.ofNat 133508380630, Int.negSucc 34105260423, Int.ofNat 4467450034, Int.ofNat 74829581824, Int.ofNat 1799350979, Int.ofNat 26401862705, Int.ofNat 23813810749, Int.negSucc 41492660151,
    Int.ofNat 3618199984, Int.negSucc 14497140047, Int.negSucc 80730635554, Int.negSucc 1939778386, Int.ofNat 23535897328, Int.negSucc 31412062196, Int.ofNat 23246606134, Int.ofNat 88679925318,
    Int.ofNat 24300122524, Int.negSucc 40179104678, Int.ofNat 1857697651, Int.ofNat 14568759157, Int.negSucc 49647650562, Int.negSucc 68316070778, Int.ofNat 10389131067, Int.ofNat 83802433649,
    Int.ofNat 47622297794, Int.negSucc 23700542383, Int.negSucc 37372537428, Int.negSucc 4429703943, Int.ofNat 32290901994, Int.ofNat 32893642943, Int.ofNat 7550560621, Int.negSucc 15491056312,
    Int.negSucc 25892183622, Int.negSucc 23158385208, Int.negSucc 15633050486, Int.negSucc 8586283774, Int.negSucc 3978576471, Int.negSucc 1607300110, Int.negSucc 565734764, Int.negSucc 178073794
],
  [
    Int.ofNat 393061612306440686, Int.negSucc 681873122616691833, Int.ofNat 404307685398609856, Int.negSucc 44606182075943121, Int.negSucc 286435383287084992, Int.ofNat 500047891535092741, Int.negSucc 558281239869039075, Int.ofNat 479254478022320173,
    Int.negSucc 319989726856219761, Int.ofNat 147744667619135836, Int.negSucc 13952611081739734, Int.negSucc 59110108668208972, Int.ofNat 76697634532520159, Int.negSucc 59924550380918862, Int.ofNat 32008942986786921, Int.negSucc 8877110428093753,
    Int.negSucc 3510148378719735, Int.ofNat 6615704304053985, Int.negSucc 4874946765031330, Int.ofNat 2172695095758203, Int.negSucc 414226741412339, Int.negSucc 188353291939898, Int.ofNat 164174465851597, Int.negSucc 18786604443714,
    Int.negSucc 39019939568157, Int.ofNat 21369481149170, Int.ofNat 5255214613867, Int.negSucc 10309378270987, Int.ofNat 2321758290224, Int.ofNat 3404782210607, Int.negSucc 2550702922165, Int.negSucc 424780134689,
    Int.ofNat 1374236064820, Int.negSucc 497494933187, Int.negSucc 482363678847, Int.ofNat 392165980579, Int.ofNat 3059394731, Int.negSucc 230841251445, Int.ofNat 37566615764, Int.ofNat 109117761668,
    Int.negSucc 47903522597, Int.negSucc 41554966323, Int.ofNat 119438985060, Int.ofNat 28446312637, Int.negSucc 51777257628, Int.ofNat 84560795812, Int.ofNat 16937972338, Int.negSucc 71792969577,
    Int.ofNat 20307753446, Int.negSucc 12608286763, Int.negSucc 85083725565, Int.negSucc 6880456083, Int.ofNat 34467405777, Int.negSucc 27210580231, Int.ofNat 16882932345, Int.ofNat 93651318816,
    Int.ofNat 21708972330, Int.negSucc 45067914413, Int.ofNat 1401265955, Int.ofNat 18140300142, Int.negSucc 56447309247, Int.negSucc 69064382718, Int.ofNat 25952983467, Int.ofNat 80015635167,
    Int.ofNat 42108922327, Int.negSucc 23935208594, Int.negSucc 40617564280, Int.ofNat 1423915816, Int.ofNat 33727554526, Int.ofNat 30692050264, Int.ofNat 6351033510, Int.negSucc 17657298747,
    Int.negSucc 25900279267, Int.negSucc 22751375863, Int.negSucc 15001133930, Int.negSucc 8067380564, Int.negSucc 3701687614, Int.negSucc 1462048942, Int.negSucc 510959160, Int.negSucc 157288265
]
]

private def c2_HH_5_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 178672681355697093, Int.negSucc 406952869225645928, Int.ofNat 531378377377219217, Int.negSucc 669114062248839275, Int.ofNat 750527439322762316, Int.negSucc 729389610393332266, Int.ofNat 601628212863082225, Int.negSucc 403518429321434130,
    Int.ofNat 192428337708802523, Int.negSucc 21352808342553505, Int.negSucc 80227838034674398, Int.ofNat 111830048643745102, Int.negSucc 94383436158555651, Int.ofNat 56151394611654937, Int.negSucc 20084746395800587, Int.negSucc 2360968319334584,
    Int.ofNat 10458581873495426, Int.negSucc 9401282967510143, Int.ofNat 5193417491434101, Int.negSucc 1659722884200050, Int.negSucc 32810220629166, Int.ofNat 351211674505187, Int.negSucc 151615526984779, Int.negSucc 26154748468904,
    Int.ofNat 55635421672763, Int.negSucc 14749946234528, Int.negSucc 13573461098555, Int.ofNat 11694748394377, Int.ofNat 277595473211, Int.negSucc 5014185785208, Int.ofNat 2129979731131, Int.ofNat 1289024818826,
    Int.negSucc 1607800900836, Int.ofNat 30623581537, Int.ofNat 753252919260, Int.negSucc 446394868009, Int.negSucc 247973453228, Int.ofNat 330789028278, Int.negSucc 83760688798, Int.negSucc 129412404023,
    Int.ofNat 123623171209, Int.ofNat 23041020776, Int.negSucc 4953641234, Int.ofNat 38271393962, Int.ofNat 27644869697, Int.ofNat 34514187332, Int.negSucc 8823710318, Int.negSucc 34910173485,
    Int.ofNat 13790592986, Int.negSucc 32901769732, Int.negSucc 80305331880, Int.ofNat 16995343882, Int.ofNat 20957090356, Int.negSucc 36540614477, Int.ofNat 40384039897, Int.ofNat 90431352589,
    Int.ofNat 5435940007, Int.negSucc 42757859157, Int.ofNat 10587109061, Int.ofNat 7216615661, Int.negSucc 60522659427, Int.negSucc 57581019211, Int.ofNat 26639045495, Int.ofNat 85077864629,
    Int.ofNat 37108948020, Int.negSucc 33232828484, Int.negSucc 34503514214, Int.ofNat 3631220469, Int.ofNat 34905323230, Int.ofNat 30298219801, Int.ofNat 2672446695, Int.negSucc 18702054293,
    Int.negSucc 26313603728, Int.negSucc 22145599392, Int.negSucc 14226752509, Int.negSucc 7539087418, Int.negSucc 3372591934, Int.negSucc 1318013402, Int.negSucc 450047158, Int.negSucc 136678805
],
  [
    Int.negSucc 459737698753256063, Int.ofNat 923566964908028250, Int.negSucc 923331218656012024, Int.ofNat 889035273742546678, Int.negSucc 792519086818116718, Int.ofNat 625984501927959363, Int.negSucc 410034480514843586, Int.ofNat 186709654803987849,
    Int.negSucc 1837831792819934, Int.negSucc 113539108229326866, Int.ofNat 153386165791491946, Int.negSucc 134761567260329458, Int.ofNat 86681617107688818, Int.negSucc 36694075735960522, Int.ofNat 1697811409476780, Int.ofNat 14106859742878761,
    Int.negSucc 15455167585285426, Int.ofNat 10110067722294528, Int.negSucc 4248708185608306, Int.ofNat 688319055663184, Int.ofNat 499804448492953, Int.negSucc 418875638466551, Int.ofNat 79162405688306, Int.ofNat 79996197052907,
    Int.negSucc 60719668267860, Int.ofNat 495257554489, Int.ofNat 21992895258516, Int.negSucc 10271609948697, Int.negSucc 4181823058854, Int.ofNat 6363122154214, Int.negSucc 1179234370210, Int.negSucc 2353044892770,
    Int.ofNat 1623237319963, Int.ofNat 286209824422, Int.negSucc 961685310650, Int.ofNat 219226152629, Int.ofNat 338950204094, Int.negSucc 296626761771, Int.negSucc 100741137325, Int.ofNat 223646434227,
    Int.negSucc 26317201793, Int.negSucc 102436278402, Int.ofNat 142123910434, Int.ofNat 47936806133, Int.negSucc 70739320906, Int.ofNat 78316785845, Int.ofNat 15598496890, Int.negSucc 73614872915,
    Int.ofNat 17910021500, Int.negSucc 24391661118, Int.negSucc 75840209106, Int.ofNat 6119099847, Int.ofNat 25434590246, Int.negSucc 20773807096, Int.ofNat 34336592987, Int.ofNat 86707588652,
    Int.ofNat 4304970828, Int.negSucc 43813470755, Int.ofNat 6965295247, Int.ofNat 8762284865, Int.negSucc 64012413898, Int.negSucc 58834563784, Int.ofNat 44838715199, Int.ofNat 81774565392,
    Int.ofNat 26239439279, Int.negSucc 31954785259, Int.negSucc 36154296781, Int.ofNat 9344338416, Int.ofNat 37225071536, Int.ofNat 26702618116, Int.ofNat 784882279, Int.negSucc 20846051899,
    Int.negSucc 26333808724, Int.negSucc 21378181775, Int.negSucc 13440370022, Int.negSucc 6908121945, Int.negSucc 3049492469, Int.negSucc 1161111315, Int.negSucc 389972721, Int.negSucc 116116525
],
  [
    Int.ofNat 426464795461312480, Int.negSucc 832720065584589771, Int.ofNat 768794650023256521, Int.negSucc 655367267401410827, Int.ofNat 493502004064463020, Int.negSucc 298815925223204749, Int.ofNat 101439752886148703, Int.ofNat 62964588345509422,
    Int.negSucc 166639592789720152, Int.ofNat 200336161465773682, Int.negSucc 175561074048499644, Int.ofNat 117832900535392858, Int.negSucc 55123723982136126, Int.ofNat 7555748532632371, Int.ofNat 17256586200899995, Int.negSucc 22526704627810431,
    Int.ofNat 16825468408619165, Int.negSucc 8471620307965867, Int.ofNat 2343480796280923, Int.ofNat 398418016767059, Int.negSucc 796611662052493, Int.ofNat 341826517577755, Int.ofNat 40085323831964, Int.negSucc 122679467311564,
    Int.ofNat 47536159566485, Int.ofNat 19830815594732, Int.negSucc 27332519152032, Int.ofNat 5553654621298, Int.ofNat 8544919028433, Int.negSucc 6490023084268, Int.negSucc 676128695542, Int.ofNat 3277297721358,
    Int.negSucc 1307310327513, Int.negSucc 1035561465935, Int.ofNat 1114663790335, Int.negSucc 102090167488, Int.negSucc 576037647869, Int.ofNat 308806320680, Int.ofNat 106687115183, Int.negSucc 187635272085,
    Int.ofNat 47195521587, Int.ofNat 103053392251, Int.ofNat 10702944288, Int.negSucc 25415442252, Int.ofNat 52913736400, Int.ofNat 54271488807, Int.negSucc 51077432986, Int.negSucc 29228368673,
    Int.ofNat 26736052938, Int.negSucc 53693370482, Int.negSucc 76461100240, Int.ofNat 37752355583, Int.ofNat 17611429388, Int.negSucc 38731940928, Int.ofNat 59293670495, Int.ofNat 87466847829,
    Int.negSucc 17116041996, Int.negSucc 42912979523, Int.ofNat 20119267354, Int.negSucc 3872241448, Int.negSucc 71783420286, Int.negSucc 39964227892, Int.ofNat 46538853742, Int.ofNat 81529990888,
    Int.ofNat 22267987970, Int.negSucc 42524399455, Int.negSucc 28799515358, Int.ofNat 13914611977, Int.ofNat 36705626696, Int.ofNat 25736463132, Int.negSucc 3454096629, Int.negSucc 22190614704,
    Int.negSucc 26288770305, Int.negSucc 20593555869, Int.negSucc 12450405848, Int.negSucc 6299840709, Int.negSucc 2695607811, Int.negSucc 1007872966, Int.negSucc 331042699, Int.negSucc 95764965
],
  [
    Int.negSucc 208387208683249440, Int.ofNat 393003242177920080, Int.negSucc 323433865956491429, Int.ofNat 214714461947262873, Int.negSucc 81079004198925338, Int.negSucc 55150765749222637, Int.ofNat 167718458172770564, Int.negSucc 234530450385579732,
    Int.ofNat 245867248712751381, Int.negSucc 208155223945662873, Int.ofNat 140987847557096212, Int.negSucc 68839468128379606, Int.ofNat 11712843278318138, Int.ofNat 20848721606731354, Int.negSucc 30250628396806414, Int.ofNat 24808187539808822,
    Int.negSucc 14157579660808143, Int.ofNat 5083335148732386, Int.negSucc 165636366065603, Int.negSucc 1188396369980636, Int.ofNat 789602687710269, Int.negSucc 131465219525221, Int.negSucc 163383497384202, Int.ofNat 131429724653409,
    Int.negSucc 13803506329001, Int.negSucc 40559702582479, Int.ofNat 26398733668405, Int.ofNat 2730745803869, Int.negSucc 12427810826145, Int.ofNat 5169620989322, Int.ofNat 2883913805997, Int.negSucc 3842066970472,
    Int.ofNat 500015080307, Int.ofNat 1533071667393, Int.negSucc 1036851625591, Int.negSucc 359153739385, Int.ofNat 677932122475, Int.negSucc 166740225465, Int.negSucc 325364519003, Int.ofNat 280356070359,
    Int.ofNat 64833287994, Int.negSucc 159372782863, Int.ofNat 121463217690, Int.ofNat 82819290313, Int.negSucc 70562822169, Int.ofNat 48488366127, Int.ofNat 11461965160, Int.negSucc 60691559811,
    Int.ofNat 7561867267, Int.negSucc 42072928322, Int.negSucc 54684659258, Int.ofNat 21538484631, Int.ofNat 8463510499, Int.negSucc 8587750944, Int.ofNat 57057292803, Int.ofNat 70021914963,
    Int.negSucc 17399236028, Int.negSucc 36099210069, Int.ofNat 12089243227, Int.negSucc 6907353570, Int.negSucc 68381430374, Int.negSucc 40838993675, Int.ofNat 64637446307, Int.ofNat 78722856103,
    Int.ofNat 5542382158, Int.negSucc 38984636213, Int.negSucc 27445839347, Int.ofNat 18577238088, Int.ofNat 39379276898, Int.ofNat 20637150573, Int.negSucc 6054106057, Int.negSucc 23950884988,
    Int.negSucc 26173772590, Int.negSucc 19432012714, Int.negSucc 11527644447, Int.negSucc 5608304670, Int.negSucc 2355585405, Int.negSucc 857142997, Int.negSucc 273167612, Int.negSucc 78026788
],
  [
    Int.negSucc 22834657979547049, Int.ofNat 60715805971291856, Int.negSucc 102747792235902068, Int.ofNat 162495053547756837, Int.negSucc 225293241743221216, Int.ofNat 273721200025081649, Int.negSucc 292401784721108380, Int.ofNat 273500604306069875,
    Int.negSucc 220238813875118887, Int.ofNat 146191594382456637, Int.negSucc 70236783670706732, Int.ofNat 9423174062709803, Int.ofNat 26825375580275149, Int.negSucc 38613115614226392, Int.ofNat 33260134060964931, Int.negSucc 20612264111310374,
    Int.ofNat 8640226120747123, Int.negSucc 1235156497588060, Int.negSucc 1485726206703998, Int.ofNat 1391030101374550, Int.negSucc 477717385631746, Int.negSucc 131563013181362, Int.ofNat 236003293547187, Int.negSucc 93155716030628,
    Int.negSucc 31933359900456, Int.ofNat 53230126591790, Int.negSucc 16700244797487, Int.negSucc 12745797068690, Int.ofNat 13964956898415, Int.negSucc 1822340330758, Int.negSucc 5413755813980, Int.ofNat 3660274012092,
    Int.ofNat 618597254915, Int.negSucc 2180745533455, Int.ofNat 769081187766, Int.ofNat 629463782611, Int.negSucc 748157606235, Int.ofNat 19594464637, Int.ofNat 354920528835, Int.negSucc 138012873817,
    Int.negSucc 110468674690, Int.ofNat 168553944533, Int.ofNat 73032336259, Int.negSucc 105051771765, Int.ofNat 59673857875, Int.ofNat 85174951268, Int.negSucc 91759549702, Int.negSucc 28246996700,
    Int.ofNat 37151677203, Int.negSucc 70210729745, Int.negSucc 65889680287, Int.ofNat 53792398323, Int.ofNat 14392634221, Int.negSucc 32837514862, Int.ofNat 75074916785, Int.ofNat 75404053183,
    Int.negSucc 39105977043, Int.negSucc 38539879942, Int.ofNat 27093059386, Int.negSucc 18588573724, Int.negSucc 79614529798, Int.negSucc 14334765436, Int.ofNat 67517383381, Int.ofNat 69858230943,
    Int.ofNat 3449741640, Int.negSucc 48655566778, Int.negSucc 19345948632, Int.ofNat 25449588028, Int.ofNat 36479592072, Int.ofNat 18662247989, Int.negSucc 10420824395, Int.negSucc 25380824735,
    Int.negSucc 25496028706, Int.negSucc 18426042494, Int.negSucc 10383024221, Int.negSucc 4961552774, Int.negSucc 2012651061, Int.negSucc 710930901, Int.negSucc 222740545, Int.negSucc 60436969
],
  [
    Int.ofNat 152605563473056473, Int.negSucc 309047306876390641, Int.ofNat 318229784396403504, Int.negSucc 326328601008400796, Int.ofNat 324538148418850759, Int.negSucc 304575177996623855, Int.ofNat 262115897328240312, Int.negSucc 199408391146472818,
    Int.ofNat 125558361722174679, Int.negSucc 53873725628922904, Int.negSucc 2819633419084317, Int.ofNat 36757351751120150, Int.negSucc 47535411988181549, Int.ofNat 41172750638030245, Int.negSucc 26710909909108285, Int.ofNat 12285192632452177,
    Int.negSucc 2556470181209493, Int.negSucc 1665949091612430, Int.ofNat 2075965670218412, Int.negSucc 988560811867179, Int.ofNat 9488462055887, Int.ofNat 329948453061582, Int.negSucc 217108544156431, Int.ofNat 15498295795631,
    Int.ofNat 73296083210130, Int.negSucc 49956897727030, Int.negSucc 571330060092, Int.ofNat 21414722571682, Int.negSucc 11905216930140, Int.negSucc 2905165865558, Int.ofNat 6993444486406, Int.negSucc 2464346401891,
    Int.negSucc 2119075868167, Int.ofNat 2271820100612, Int.negSucc 173314110049, Int.negSucc 1164315313524, Int.ofNat 683269692105, Int.ofNat 238878369527, Int.negSucc 509859312698, Int.ofNat 175654657324,
    Int.ofNat 212199486931, Int.negSucc 152877909796, Int.ofNat 32111121431, Int.ofNat 113759791509, Int.negSucc 28922076426, Int.negSucc 7934794671, Int.negSucc 3644713405, Int.negSucc 26846443042,
    Int.negSucc 10340053138, Int.negSucc 65596444827, Int.negSucc 20292983321, Int.ofNat 38344555347, Int.negSucc 15768679471, Int.ofNat 9570794617, Int.ofNat 81891547322, Int.ofNat 41558947644,
    Int.negSucc 40810772069, Int.negSucc 20200866384, Int.ofNat 14620374398, Int.negSucc 29341960199, Int.negSucc 65283935751, Int.negSucc 13306101407, Int.ofNat 80596456195, Int.ofNat 67794140110,
    Int.negSucc 18104282347, Int.negSucc 42487717946, Int.negSucc 13581440080, Int.ofNat 27847981315, Int.ofNat 38610660115, Int.ofNat 12290507113, Int.negSucc 13636525448, Int.negSucc 26354679483,
    Int.negSucc 25083168468, Int.negSucc 16901850202, Int.negSucc 9361574091, Int.negSucc 4272786719, Int.negSucc 1686309245, Int.negSucc 581448507, Int.negSucc 173167417, Int.negSucc 47057029
],
  [
    Int.negSucc 160352803248523651, Int.ofNat 317164320284782698, Int.negSucc 305594639842310686, Int.ofNat 283643833748004153, Int.negSucc 248901511007134789, Int.ofNat 200724514667421856, Int.negSucc 141814480044413960, Int.ofNat 78662428041386612,
    Int.negSucc 20294150873798037, Int.negSucc 24453192793071359, Int.ofNat 50008943285812555, Int.negSucc 56022477471931821, Int.ofNat 47191664010978434, Int.negSucc 31065962153631952, Int.ofNat 14976383748551321, Int.negSucc 3599724614074584,
    Int.negSucc 1846370882973967, Int.ofNat 2776988114405483, Int.negSucc 1595578881597890, Int.ofNat 252111181025273, Int.ofNat 387927112467016, Int.negSucc 370187667482652, Int.ofNat 108827343361905, Int.ofNat 71400130010097,
    Int.negSucc 90121634459199, Int.ofNat 27964140950323, Int.ofNat 20787800620112, Int.negSucc 24813373744864, Int.ofNat 5573776787977, Int.ofNat 8025392041200, Int.negSucc 7307278818966, Int.ofNat 307734049764,
    Int.ofNat 3301910579454, Int.negSucc 2043857970461, Int.negSucc 600150248985, Int.ofNat 1300412399497, Int.negSucc 394157701837, Int.negSucc 509536200125, Int.ofNat 470499199007, Int.ofNat 94625512448,
    Int.negSucc 288515397073, Int.ofNat 149797461794, Int.ofNat 179605026305, Int.negSucc 159280831850, Int.ofNat 26868788196, Int.ofNat 112445125377, Int.negSucc 109531229938, Int.negSucc 33915757305,
    Int.ofNat 34134824932, Int.negSucc 72662640893, Int.negSucc 43897188000, Int.ofNat 55544086696, Int.ofNat 12552483899, Int.negSucc 12604583381, Int.ofNat 80583095431, Int.ofNat 49797524073,
    Int.negSucc 53516238515, Int.negSucc 28048303428, Int.ofNat 26139325714, Int.negSucc 35008947148, Int.negSucc 78190459183, Int.ofNat 18145072331, Int.ofNat 84808798355, Int.ofNat 47667035845,
    Int.negSucc 17397309286, Int.negSucc 48036066603, Int.negSucc 5939794982, Int.ofNat 36250044062, Int.ofNat 32947247395, Int.ofNat 8931135230, Int.negSucc 17488496609, Int.negSucc 27569709813,
    Int.negSucc 23686046514, Int.negSucc 15663802669, Int.negSucc 8158334094, Int.negSucc 3636699890, Int.negSucc 1386722280, Int.negSucc 455807192, Int.negSucc 135087997, Int.negSucc 33714828
],
  [
    Int.ofNat 94086784159562576, Int.negSucc 182607431965345560, Int.ofNat 165985218184912112, Int.negSucc 138778280942979605, Int.ofNat 102459240165911540, Int.negSucc 60130802368266649, Int.ofNat 16706949786759856, Int.ofNat 21731858016274909,
    Int.negSucc 49426092067429995, Int.ofNat 62772224957610752, Int.negSucc 61661994537842633, Int.ofNat 49580409471972811, Int.negSucc 32290657384099903, Int.ofNat 15676737255318301, Int.negSucc 3759811951950123, Int.negSucc 2226549713989868,
    Int.ofNat 3444938712413204, Int.negSucc 2186851924913267, Int.ofNat 533346420458964, Int.ofNat 411140393378061, Int.negSucc 531774613466562, Int.ofNat 239732125880753, Int.ofNat 39631727628842, Int.negSucc 127291425850216,
    Int.ofNat 71609267845182, Int.ofNat 6398390592317, Int.negSucc 35567193817818, Int.ofNat 19992780732203, Int.ofNat 3655349806872, Int.negSucc 11595377448055, Int.ofNat 5204466281140, Int.ofNat 2494245067579,
    Int.negSucc 4128635513748, Int.ofNat 1068818254916, Int.ofNat 1458577049636, Int.negSucc 1453295535179, Int.ofNat 42855765548, Int.ofNat 731584857399, Int.negSucc 406918479130, Int.negSucc 126740481393,
    Int.ofNat 312375920182, Int.negSucc 15566647430, Int.negSucc 108664473114, Int.ofNat 97676248202, Int.ofNat 63327409712, Int.negSucc 73931011353, Int.negSucc 38532881446, Int.ofNat 22963737695,
    Int.negSucc 29119102434, Int.negSucc 89469336868, Int.ofNat 21122382710, Int.ofNat 54260253732, Int.negSucc 40226897993, Int.ofNat 30703559259, Int.ofNat 100825765864, Int.ofNat 3821515993,
    Int.negSucc 60486317399, Int.ofNat 1939262734, Int.ofNat 11882680802, Int.negSucc 55697832458, Int.negSucc 50212329737, Int.ofNat 22993627487, Int.ofNat 86144272688, Int.ofNat 46850407000,
    Int.negSucc 40365494443, Int.negSucc 39628190093, Int.ofNat 4956649469, Int.ofNat 35101418387, Int.ofNat 33371338279, Int.ofNat 1970860641, Int.negSucc 21015352018, Int.negSucc 27409779825,
    Int.negSucc 22837281792, Int.negSucc 13889092509, Int.negSucc 7100381738, Int.negSucc 3015274865, Int.negSucc 1101587382, Int.negSucc 356933045, Int.negSucc 97434284, Int.negSucc 24977914
]
]

private def c2_HH_5_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 18080994359358270, Int.ofNat 32153409737904968, Int.negSucc 20600027940952195, Int.ofNat 2958522533675466, Int.ofNat 18279524532763788, Int.negSucc 39700909671146585, Int.ofNat 57427040832767623, Int.negSucc 67958448328365491,
    Int.ofNat 69208152942484121, Int.negSucc 61302945096456625, Int.ofNat 46704329545031564, Int.negSucc 29453102112144472, Int.ofNat 13778238046182301, Int.negSucc 2670342347624317, Int.negSucc 2931250172512907, Int.ofNat 4017364427033095,
    Int.negSucc 2627002895630009, Int.ofNat 749350909272269, Int.ofNat 432844643645919, Int.negSucc 687398372639158, Int.ofNat 387569322461469, Int.negSucc 17390175579916, Int.negSucc 153900903891085, Int.ofNat 123985674777123,
    Int.negSucc 22836102206608, Int.negSucc 39311176592102, Int.ofNat 37760685577868, Int.negSucc 7473713824745, Int.negSucc 12790596222795, Int.ofNat 11796022268456, Int.negSucc 1348153734984, Int.negSucc 5018927308053,
    Int.ofNat 3643422560486, Int.ofNat 330919943247, Int.negSucc 2140226874321, Int.ofNat 1018717265938, Int.ofNat 563721627112, Int.negSucc 892941288102, Int.ofNat 212845124460, Int.ofNat 439110923986,
    Int.negSucc 326291413202, Int.negSucc 3393819810, Int.ofNat 267853680678, Int.negSucc 125376380872, Int.negSucc 47500668599, Int.ofNat 102819899963, Int.negSucc 82303398639, Int.negSucc 40783827883,
    Int.ofNat 4942235069, Int.negSucc 53086736726, Int.negSucc 5985335865, Int.ofNat 34770687202, Int.ofNat 12725321218, Int.ofNat 25531342007, Int.ofNat 68706556604, Int.ofNat 8911598025,
    Int.negSucc 52449832644, Int.negSucc 11707269281, Int.ofNat 11416986699, Int.negSucc 48480318488, Int.negSucc 60760971657, Int.ofNat 52348556335, Int.ofNat 91607659247, Int.ofNat 15391155091,
    Int.negSucc 36195439149, Int.negSucc 37447871555, Int.ofNat 10240193867, Int.ofNat 43327451348, Int.ofNat 25168411309, Int.negSucc 2863011294, Int.negSucc 23603973368, Int.negSucc 28059947853,
    Int.negSucc 20777658331, Int.negSucc 12462167727, Int.negSucc 5955561334, Int.negSucc 2440722901, Int.negSucc 867693167, Int.negSucc 260352586, Int.negSucc 72379043, Int.negSucc 16185057
],
  [
    Int.negSucc 27417187589413430, Int.ofNat 56319909924543446, Int.negSucc 60361877795835458, Int.ofNat 65769930200403649, Int.negSucc 70758207232985409, Int.ofNat 73289764328690116, Int.negSucc 71584723055278326, Int.ofNat 64697922944101659,
    Int.negSucc 52964809368568087, Int.ofNat 38081129222943755, Int.negSucc 22681189403624101, Int.ofNat 9506958173272801, Int.negSucc 489272672330477, Int.negSucc 3844225909744843, Int.ofNat 4365321797604220, Int.negSucc 2774391221224490,
    Int.ofNat 788041927890395, Int.ofNat 502850932004148, Int.negSucc 831346290141273, Int.ofNat 525314424142860, Int.negSucc 81895643208774, Int.negSucc 170460845672351, Int.ofNat 178044508147110, Int.negSucc 63538397066595,
    Int.negSucc 33359141202466, Int.ofNat 54860705296905, Int.negSucc 24403219967747, Int.negSucc 8837848812567, Int.ofNat 17925126355531, Int.negSucc 7910519643155, Int.negSucc 3707973055567, Int.ofNat 6343273260705,
    Int.negSucc 2251665373067, Int.negSucc 1915082825590, Int.ofNat 2304034893337, Int.negSucc 424542500272, Int.negSucc 968075505695, Int.ofNat 783591567791, Int.ofNat 130428565481, Int.negSucc 448025881390,
    Int.ofNat 200998262084, Int.ofNat 240207587584, Int.negSucc 208539389372, Int.negSucc 4905820872, Int.ofNat 171261301518, Int.negSucc 109143352314, Int.negSucc 89341949413, Int.ofNat 64192844002,
    Int.negSucc 37076772867, Int.negSucc 98481729073, Int.ofNat 53326340079, Int.ofNat 64429559905, Int.negSucc 49762477445, Int.ofNat 47783073408, Int.ofNat 100500744442, Int.negSucc 33802154011,
    Int.negSucc 68282585588, Int.ofNat 22421069001, Int.ofNat 1914310003, Int.negSucc 77757909247, Int.negSucc 20712295408, Int.ofNat 62548490357, Int.ofNat 74598945538, Int.ofNat 16526455808,
    Int.negSucc 54519924147, Int.negSucc 28309988586, Int.ofNat 25434160741, Int.ofNat 37749165428, Int.ofNat 22781561521, Int.negSucc 9286358103, Int.negSucc 26895259373, Int.negSucc 26602072224,
    Int.negSucc 19433838245, Int.negSucc 10620970605, Int.negSucc 4943721944, Int.negSucc 1938226789, Int.negSucc 643207537, Int.negSucc 194225528, Int.negSucc 47345548, Int.negSucc 11351631
],
  [
    Int.ofNat 36554431801029338, Int.negSucc 72839567591673637, Int.ofNat 71835596490815945, Int.negSucc 69569902864027574, Int.ofNat 65363354740867148, Int.negSucc 58654384428346348, Int.ofNat 49299342877993167, Int.negSucc 37799494969544845,
    Int.ofNat 25338152930846051, Int.negSucc 13550981760989249, Int.ofNat 4064780997873545, Int.ofNat 2035179066605197, Int.negSucc 4571473084463398, Int.ofNat 4292188292700092, Int.negSucc 2515482063979571, Int.ofNat 576717367494024,
    Int.ofNat 653028638374244, Int.negSucc 955132820317564, Int.ofNat 622709778125345, Int.negSucc 127310201981945, Int.negSucc 186001242835577, Int.ofNat 228844192597837, Int.negSucc 108439055761207, Int.negSucc 19736643703246,
    Int.ofNat 68871101507900, Int.negSucc 44967155337008, Int.ofNat 865479710098, Int.ofNat 21491767824065, Int.negSucc 16141159684045, Int.ofNat 602228184844, Int.ofNat 7709086555784, Int.negSucc 5607078639338,
    Int.negSucc 371131979688, Int.ofNat 3170816880517, Int.negSucc 1893135138724, Int.negSucc 534000330712, Int.ofNat 1382195534872, Int.negSucc 552787843322, Int.negSucc 382089575518, Int.ofNat 585606746390,
    Int.negSucc 71147972989, Int.negSucc 221594916241, Int.ofNat 219114792933, Int.ofNat 26184692779, Int.negSucc 120283000255, Int.ofNat 22190030538, Int.negSucc 10494425976, Int.negSucc 34152132414,
    Int.negSucc 51947718414, Int.negSucc 14210212501, Int.ofNat 46815997975, Int.negSucc 6279773072, Int.ofNat 13833459616, Int.ofNat 75328366061, Int.ofNat 37219906669, Int.negSucc 41745564320,
    Int.negSucc 32104725086, Int.ofNat 6785422886, Int.negSucc 19214941579, Int.negSucc 51673602254, Int.negSucc 22961867398, Int.ofNat 78386018065, Int.ofNat 80850443807, Int.negSucc 21605308483,
    Int.negSucc 47035406301, Int.negSucc 15909026550, Int.ofNat 26136843441, Int.ofNat 43309203944, Int.ofNat 13118535666, Int.negSucc 15167655539, Int.negSucc 27576021764, Int.negSucc 26378918752,
    Int.negSucc 16936288946, Int.negSucc 9111747872, Int.negSucc 3968828411, Int.negSucc 1468073885, Int.negSucc 482683835, Int.negSucc 128836368, Int.negSucc 33310817, Int.negSucc 6425052
],
  [
    Int.negSucc 24761205382606478, Int.ofNat 48680770268372561, Int.negSucc 46135525108084365, Int.ofNat 41860400850297905, Int.negSucc 35913988358457075, Int.ofNat 28555143375631416, Int.negSucc 20328118839868331, Int.ofNat 12061256726933677,
    Int.negSucc 4738177928926286, Int.negSucc 743739366676270, Int.ofNat 3853391036489842, Int.negSucc 4619337538540864, Int.ofNat 3632457622275279, Int.negSucc 1826961095596338, Int.ofNat 129797077457339, Int.ofNat 863937533601332,
    Int.negSucc 1033819550911480, Int.ofNat 649318789050700, Int.negSucc 127431112254247, Int.negSucc 212368433216329, Int.ofNat 273401381086896, Int.negSucc 148470262606905, Int.negSucc 4339008711334, Int.ofNat 79594121349419,
    Int.negSucc 66107765051369, Int.ofNat 14564201065701, Int.ofNat 21859011834977, Int.negSucc 24687501102721, Int.ofNat 7630547444118, Int.ofNat 6973794715601, Int.negSucc 9095751452928, Int.ofNat 2730675261216,
    Int.ofNat 2845586588875, Int.negSucc 3422460240412, Int.ofNat 688034869261, Int.ofNat 1410389851058, Int.negSucc 1259516570415, Int.ofNat 12482664671, Int.ofNat 775984792239, Int.negSucc 414085662930,
    Int.negSucc 162272580288, Int.ofNat 433101126190, Int.negSucc 141086262672, Int.negSucc 165112173975, Int.ofNat 204414108500, Int.negSucc 74817240748, Int.negSucc 124131834142, Int.ofNat 58595835094,
    Int.negSucc 26518000442, Int.negSucc 69542734553, Int.ofNat 55670185694, Int.ofNat 60850818037, Int.negSucc 26174253157, Int.ofNat 51732352076, Int.ofNat 66621314451, Int.negSucc 56194105917,
    Int.negSucc 56098044483, Int.ofNat 27929363081, Int.negSucc 14239712229, Int.negSucc 81907291196, Int.ofNat 20089186661, Int.ofNat 93845680563, Int.ofNat 42837003603, Int.negSucc 17837922952,
    Int.negSucc 53197984395, Int.negSucc 8779016616, Int.ofNat 42599523950, Int.ofNat 33442197380, Int.ofNat 7425132654, Int.negSucc 19706724373, Int.negSucc 29924145649, Int.negSucc 23754401866,
    Int.negSucc 15167237177, Int.negSucc 7420382090, Int.negSucc 3090539910, Int.negSucc 1110276106, Int.negSucc 326249328, Int.negSucc 91042017, Int.negSucc 19083038, Int.negSucc 4240820
],
  [
    Int.ofNat 9881166878972360, Int.negSucc 19108255684057382, Int.ofNat 17197699807309827, Int.negSucc 14192831766116420, Int.ofNat 10383801844651584, Int.negSucc 6193925734704203, Int.ofNat 2151969966861630, Int.ofNat 1188398264385985,
    Int.negSucc 3372878174639976, Int.ofNat 4183226433940771, Int.negSucc 3724522379059025, Int.ofNat 2412839534417109, Int.negSucc 841812903860511, Int.negSucc 425181409766392, Int.ofNat 1052540288699473, Int.negSucc 1022121429155900,
    Int.ofNat 579025861938017, Int.negSucc 65580198016269, Int.negSucc 256803173852518, Int.ofNat 308718050666043, Int.negSucc 174668861129009, Int.ofNat 5127389737137, Int.ofNat 89190527552150, Int.negSucc 85525790520384,
    Int.ofNat 29556512713123, Int.ofNat 19458947580767, Int.negSucc 32136457847634, Int.ofNat 16093932798751, Int.ofNat 4085695745214, Int.negSucc 11836285893352, Int.ofNat 6749511449851, Int.ofNat 1278520835408,
    Int.negSucc 4650836635225, Int.ofNat 2586524959101, Int.ofNat 713309274719, Int.negSucc 1890944320398, Int.ofNat 888149615089, Int.ofNat 507974583485, Int.negSucc 742873658248, Int.ofNat 206047548250,
    Int.ofNat 372655557325, Int.negSucc 283800811603, Int.negSucc 32910063527, Int.ofNat 212908370051, Int.negSucc 113936048000, Int.negSucc 116680816363, Int.ofNat 61479040201, Int.negSucc 2011066005,
    Int.negSucc 108834798222, Int.ofNat 24661954230, Int.ofNat 99325922802, Int.negSucc 45791069031, Int.ofNat 13417716983, Int.ofNat 113897595924, Int.negSucc 5730033273, Int.negSucc 85406447297,
    Int.ofNat 487450995, Int.ofNat 19808584327, Int.negSucc 58070169571, Int.negSucc 36966928121, Int.ofNat 31671200208, Int.ofNat 83478428340, Int.ofNat 49168440232, Int.negSucc 52237107689,
    Int.negSucc 44013362936, Int.ofNat 13173515518, Int.ofNat 37018968086, Int.ofNat 33813200975, Int.negSucc 1776286146, Int.negSucc 25599362347, Int.negSucc 28426350124, Int.negSucc 22522171823,
    Int.negSucc 12588691397, Int.negSucc 5983832628, Int.negSucc 2360597236, Int.negSucc 768687643, Int.negSucc 231856259, Int.negSucc 53024202, Int.negSucc 12637219, Int.negSucc 1978648
],
  [
    Int.negSucc 1167301885449125, Int.ofNat 2056087225738190, Int.negSucc 1269002048870060, Int.ofNat 115264511542787, Int.ofNat 1186162566673430, Int.negSucc 2369878937809053, Int.ofNat 3175728121985648, Int.negSucc 3412761446222429,
    Int.ofNat 3023035911018671, Int.negSucc 2115312774418483, Int.ofNat 948805215066453, Int.ofNat 144829041220558, Int.negSucc 875174546231947, Int.ofNat 1100679932796051, Int.negSucc 873908495337533, Int.ofNat 403516178742635,
    Int.ofNat 54197503776050, Int.negSucc 313023118884185, Int.ofNat 327075907585952, Int.negSucc 177880609688829, Int.ofNat 807158953458, Int.ofNat 101042737679328, Int.negSucc 101903040851697, Int.ofNat 42594054003941,
    Int.ofNat 16296029369127, Int.negSucc 38347917764941, Int.ofNat 24968797490634, Int.negSucc 602522876875, Int.negSucc 13190281835298, Int.ofNat 10959438092093, Int.negSucc 1501683309492, Int.negSucc 4944060504955,
    Int.ofNat 4522530230918, Int.negSucc 601467314274, Int.negSucc 2125337580152, Int.ofNat 1870640161704, Int.negSucc 65054883225, Int.negSucc 983751767875, Int.ofNat 767855779264, Int.ofNat 133101248583,
    Int.negSucc 482012444422, Int.ofNat 296879599093, Int.ofNat 102916055972, Int.negSucc 246778618520, Int.ofNat 77702062686, Int.ofNat 14495603591, Int.negSucc 91550949827, Int.negSucc 12258882384,
    Int.negSucc 6013437898, Int.ofNat 10988414878, Int.ofNat 20511670029, Int.ofNat 36101874358, Int.ofNat 35574750565, Int.ofNat 37091753564, Int.negSucc 3911359523, Int.negSucc 50321973689,
    Int.negSucc 22194897241, Int.ofNat 6550762142, Int.negSucc 30028372831, Int.negSucc 54198898457, Int.ofNat 60337885344, Int.ofNat 101489380869, Int.negSucc 3873430239, Int.negSucc 45705292801,
    Int.negSucc 32209349614, Int.ofNat 14846658262, Int.ofNat 49799448495, Int.ofNat 21328657331, Int.negSucc 10096875258, Int.negSucc 27129196594, Int.negSucc 29191491487, Int.negSucc 19185582799,
    Int.negSucc 10607647517, Int.negSucc 4628153113, Int.negSucc 1683906863, Int.negSucc 550185135, Int.negSucc 137930247, Int.negSucc 35262065, Int.negSucc 5982557, Int.negSucc 1220527
],
  [
    Int.negSucc 1097074030907286, Int.ofNat 2231620181134189, Int.negSucc 2321345887614772, Int.ofNat 2402157989788757, Int.negSucc 2389834402706016, Int.ofNat 2204223886508201, Int.negSucc 1798420195389127, Int.ofNat 1186510247570088,
    Int.negSucc 453391264431466, Int.negSucc 257901846640431, Int.ofNat 788640327675296, Int.negSucc 1020061110780043, Int.ofNat 924679404244574, Int.negSucc 582009839826719, Int.ofNat 150569935953217, Int.ofNat 199737117171542,
    Int.negSucc 358340015008080, Int.ofNat 315736604259653, Int.negSucc 151043419955953, Int.negSucc 21420326975571, Int.ofNat 116329915226941, Int.negSucc 113256849157258, Int.ofNat 50014493067449, Int.ofNat 15271375212773,
    Int.negSucc 43931171498770, Int.ofNat 33116444732161, Int.negSucc 5766881707940, Int.negSucc 13593964942146, Int.ofNat 15038274530607, Int.negSucc 5209458029988, Int.negSucc 4201078069871, Int.ofNat 6241194803921,
    Int.negSucc 2565620010233, Int.negSucc 1577932195964, Int.ofNat 2624165493575, Int.negSucc 961246465346, Int.negSucc 784566607570, Int.ofNat 1161900702015, Int.negSucc 239109048099, Int.negSucc 502730281858,
    Int.ofNat 549795543309, Int.negSucc 21660254933, Int.negSucc 336983961604, Int.ofNat 245872452799, Int.ofNat 1090505645, Int.negSucc 214675429579, Int.ofNat 63466124698, Int.ofNat 40032211736,
    Int.negSucc 108126279010, Int.ofNat 36755418553, Int.ofNat 118762211798, Int.negSucc 46549343759, Int.ofNat 10435289733, Int.ofNat 105283445816, Int.negSucc 40935855980, Int.negSucc 96444136411,
    Int.ofNat 24625121418, Int.ofNat 18644531691, Int.negSucc 83923358447, Int.negSucc 2079664831, Int.ofNat 86649233492, Int.ofNat 58126508651, Int.ofNat 2058261085, Int.negSucc 62367269370,
    Int.negSucc 24768485773, Int.ofNat 40991038298, Int.ofNat 37921437529, Int.ofNat 15257652174, Int.negSucc 16532388374, Int.negSucc 31603452049, Int.negSucc 25827202522, Int.negSucc 17094370001,
    Int.negSucc 8335893587, Int.negSucc 3424608407, Int.negSucc 1215837712, Int.negSucc 336011092, Int.negSucc 92202801, Int.negSucc 17011803, Int.negSucc 3702068, Int.negSucc 420359
],
  [
    Int.ofNat 463848788457463, Int.negSucc 897304192294205, Int.ofNat 803001303628041, Int.negSucc 637039756438654, Int.ofNat 395960473408626, Int.negSucc 89260984114900, Int.negSucc 251392359737610, Int.ofNat 572243883834419,
    Int.negSucc 805514090535215, Int.ofNat 890494694986185, Int.negSucc 797040167910896, Int.ofNat 545848189610926, Int.negSucc 208983765717340, Int.negSucc 110122156590770, Int.ofNat 316412209543845, Int.negSucc 361196293574018,
    Int.ofNat 262638521377782, Int.negSucc 92846405724994, Int.negSucc 59337137116340, Int.ofNat 132479438297875, Int.negSucc 116880270543274, Int.ofNat 48976562013178, Int.ofNat 18508243042231, Int.negSucc 49366976103414,
    Int.ofNat 39433595396365, Int.negSucc 9956053811565, Int.negSucc 13686606523972, Int.ofNat 18542301048020, Int.negSucc 8997043536441, Int.negSucc 2865084229715, Int.ofNat 7625407651528, Int.negSucc 4806740725730,
    Int.negSucc 468563181066, Int.ofNat 3151102276130, Int.negSucc 2164843171838, Int.negSucc 121777247286, Int.ofNat 1378343179926, Int.negSucc 848387694035, Int.negSucc 155631259830, Int.ofNat 666172440965,
    Int.negSucc 300647989669, Int.negSucc 177391655261, Int.ofNat 294611095134, Int.negSucc 110639611013, Int.negSucc 159304419424, Int.ofNat 69147527651, Int.ofNat 22183401127, Int.negSucc 101873969631,
    Int.ofNat 1394286681, Int.ofNat 116220204580, Int.negSucc 27199425838, Int.negSucc 6086078300, Int.ofNat 106094711361, Int.ofNat 8512346065, Int.negSucc 87001998601, Int.negSucc 18516435015,
    Int.ofNat 21247683817, Int.negSucc 38834036953, Int.negSucc 33341558645, Int.ofNat 8040868390, Int.ofNat 80334978338, Int.ofNat 73893453394, Int.negSucc 48944708639, Int.negSucc 54364552791,
    Int.ofNat 4612649749, Int.ofNat 34445200070, Int.ofNat 41893526030, Int.ofNat 3311602090, Int.negSucc 25443162378, Int.negSucc 29758049646, Int.negSucc 24753765331, Int.negSucc 13712300326,
    Int.negSucc 6449985460, Int.negSucc 2499211604, Int.negSucc 766543444, Int.negSucc 226019883, Int.negSucc 45538376, Int.negSucc 10567052, Int.negSucc 1296760, Int.negSucc 240342
]
]

private def c2_HH_5_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 232155651498673, Int.negSucc 478853301522877, Int.ofNat 520470981026699, Int.negSucc 581283989623824, Int.ofNat 647886282278392, Int.negSucc 699747995556964, Int.ofNat 712722021848014, Int.negSucc 663254223776991,
    Int.ofNat 538329423275109, Int.negSucc 343038474131133, Int.ofNat 106799643058835, Int.ofNat 121662855429601, Int.negSucc 286862344505110, Int.ofNat 348269524340867, Int.negSucc 297543139687763, Int.ofNat 165937757076680,
    Int.negSucc 12006874033131, Int.negSucc 102921715238613, Int.ofNat 142454330335734, Int.negSucc 108948541457309, Int.ofNat 37385544891267, Int.ofNat 27223634161405, Int.negSucc 54994618236823, Int.ofNat 43291079259634,
    Int.negSucc 12043379404695, Int.negSucc 14212809640442, Int.ofNat 21467057440113, Int.negSucc 12388500248143, Int.negSucc 1215770965046, Int.ofNat 8439630633241, Int.negSucc 6866037243967, Int.ofNat 945465968893,
    Int.ofNat 3262553559470, Int.negSucc 3261569186325, Int.ofNat 734297314114, Int.ofNat 1415545181309, Int.negSucc 1473869120928, Int.ofNat 341110201006, Int.ofNat 721014637802, Int.negSucc 700247758767,
    Int.ofNat 114854394955, Int.ofNat 346851205082, Int.negSucc 356768621613, Int.ofNat 21491386287, Int.ofNat 116355755893, Int.negSucc 143425227119, Int.negSucc 23217258151, Int.ofNat 42362634629,
    Int.negSucc 7920513503, Int.ofNat 14756469800, Int.ofNat 72778291712, Int.ofNat 13760058496, Int.ofNat 7970151359, Int.ofNat 26068228805, Int.negSucc 48307623805, Int.negSucc 55981076840,
    Int.ofNat 15633247210, Int.ofNat 1052841378, Int.negSucc 68717248474, Int.ofNat 42634149988, Int.ofNat 114065335219, Int.ofNat 5736814683, Int.negSucc 43331129657, Int.negSucc 42247455137,
    Int.ofNat 5627616888, Int.ofNat 55411410645, Int.ofNat 26318156052, Int.negSucc 7913514461, Int.negSucc 27329554641, Int.negSucc 31563665199, Int.negSucc 20410804296, Int.negSucc 11206973536,
    Int.negSucc 4768845606, Int.negSucc 1636785782, Int.negSucc 519455929, Int.negSucc 114836949, Int.negSucc 28412397, Int.negSucc 3780658, Int.negSucc 743489, Int.negSucc 46216
],
  [
    Int.negSucc 239575914861217, Int.ofNat 473843228785190, Int.negSucc 456290371864204, Int.ofNat 423230311795658, Int.negSucc 369377000877257, Int.ofNat 290537129954931, Int.negSucc 184959345410695, Int.ofNat 57652206342936,
    Int.ofNat 78629170068875, Int.negSucc 202348478375536, Int.ofNat 288331528781833, Int.negSucc 314449307584211, Int.ofNat 272042908561035, Int.negSucc 171809861052223, Int.ofNat 44387771239388, Int.ofNat 69628766635007,
    Int.negSucc 134806449297404, Int.ofNat 136286362146856, Int.negSucc 85807225572710, Int.ofNat 15130359542547, Int.ofNat 40426155402627, Int.negSucc 59644720320777, Int.ofNat 43432276568807, Int.negSucc 10684996559225,
    Int.negSucc 16227402201095, Int.ofNat 24137859715948, Int.negSucc 15052409452089, Int.ofNat 155342857598, Int.ofNat 9033458956515, Int.negSucc 8774956714934, Int.ofNat 2621348174923, Int.ofNat 2913098166357,
    Int.negSucc 4112465902006, Int.ofNat 1788540298887, Int.ofNat 1046334115731, Int.negSucc 1848684926433, Int.ofNat 877470572838, Int.ofNat 543339463556, Int.negSucc 924008262161, Int.ofNat 393321350499,
    Int.ofNat 324769758166, Int.negSucc 514070811584, Int.ofNat 155694552848, Int.ofNat 156577923344, Int.negSucc 278378721594, Int.ofNat 9084140770, Int.ofNat 128045557966, Int.negSucc 105798901070,
    Int.negSucc 13229859827, Int.ofNat 166554019761, Int.negSucc 35528475872, Int.negSucc 40664745074, Int.ofNat 120653495769, Int.negSucc 18971908589, Int.negSucc 128627746052, Int.ofNat 13384410660,
    Int.ofNat 47719213612, Int.negSucc 79307710259, Int.negSucc 12844554260, Int.ofNat 83165162147, Int.ofNat 61690934736, Int.ofNat 15150938584, Int.negSucc 68414719213, Int.negSucc 36353723400,
    Int.ofNat 42892894079, Int.ofNat 40600870141, Int.ofNat 19132227456, Int.negSucc 15645588173, Int.negSucc 34039909443, Int.negSucc 27071235139, Int.negSucc 17856966748, Int.negSucc 8420371094,
    Int.negSucc 3267830029, Int.negSucc 1118945650, Int.negSucc 272939568, Int.negSucc 72018029, Int.negSucc 10429182, Int.negSucc 2174323, Int.negSucc 145740, Int.negSucc 24252
],
  [
    Int.negSucc 14584259123291, Int.ofNat 36069776386812, Int.negSucc 56158177505861, Int.ofNat 88545800291713, Int.negSucc 130449959516006, Int.ofNat 177670100819591, Int.negSucc 222986202974318, Int.ofNat 257376258756205,
    Int.negSucc 270195782432173, Int.ofNat 252813186070878, Int.negSucc 201221151586758, Int.ofNat 120348549014606, Int.negSucc 24507435884253, Int.negSucc 64249837317975, Int.ofNat 123322275244671, Int.negSucc 137668344725682,
    Int.ofNat 107271197895577, Int.negSucc 48137570326584, Int.negSucc 13779640693564, Int.ofNat 53952423620967, Int.negSucc 60530482915434, Int.ofNat 38388506894151, Int.negSucc 5259376533416, Int.negSucc 19881037453185,
    Int.ofNat 26234485628296, Int.negSucc 16255128811766, Int.ofNat 464155664605, Int.ofNat 9869847768391, Int.negSucc 10429872694217, Int.ofNat 4119468472372, Int.ofNat 2522143553757, Int.negSucc 4907327036778,
    Int.ofNat 2968946495278, Int.ofNat 403383906613, Int.negSucc 2094357191184, Int.ofNat 1565930571280, Int.ofNat 68132085960, Int.negSucc 952133801429, Int.ofNat 756452060810, Int.ofNat 47642894340,
    Int.negSucc 498286354020, Int.ofNat 311742929226, Int.ofNat 19138189144, Int.negSucc 255122530694, Int.ofNat 62068229532, Int.ofNat 80123758551, Int.negSucc 101119377329, Int.negSucc 24379151712,
    Int.ofNat 141000177808, Int.negSucc 9530233078, Int.negSucc 27104765168, Int.ofNat 98733706340, Int.ofNat 9701783599, Int.negSucc 93158858354, Int.negSucc 26049834304, Int.ofNat 22221004475,
    Int.negSucc 30449265171, Int.negSucc 20135228568, Int.ofNat 107553702, Int.ofNat 71610231467, Int.ofNat 89092570077, Int.negSucc 50321747470, Int.negSucc 63260464528, Int.ofNat 3552018903,
    Int.ofNat 33706331076, Int.ofNat 47072741629, Int.ofNat 4853981994, Int.negSucc 28006666069, Int.negSucc 31100752988, Int.negSucc 25846309156, Int.negSucc 13691511831, Int.negSucc 6089288618,
    Int.negSucc 2257231872, Int.negSucc 611529618, Int.negSucc 172182219, Int.negSucc 27248518, Int.negSucc 6018551, Int.negSucc 436317, Int.negSucc 76636, Int.ofNat 0
],
  [
    Int.ofNat 110472085693834, Int.negSucc 221125660527529, Int.ofNat 221410105510139, Int.negSucc 219918548315605, Int.ofNat 214389178435948, Int.negSucc 201371934857010, Int.ofNat 177886895678420, Int.negSucc 141340315312032,
    Int.ofNat 91751951307763, Int.negSucc 32069956140083, Int.negSucc 30344186725329, Int.ofNat 85078038709740, Int.negSucc 120379476244154, Int.ofNat 127454031742114, Int.negSucc 104175689086942, Int.ofNat 57632176350132,
    Int.negSucc 3014946159860, Int.negSucc 41579622324830, Int.ofNat 62020399572170, Int.negSucc 54753321145327, Int.ofNat 27600799792138, Int.ofNat 3688825056133, Int.negSucc 24404980002820, Int.ofNat 27204597887882,
    Int.negSucc 15603263737317, Int.negSucc 523784434467, Int.ofNat 10942567825875, Int.negSucc 11587372710110, Int.ofNat 5048009588068, Int.ofNat 2297404754110, Int.negSucc 5540504676002, Int.ofNat 3941766706699,
    Int.negSucc 181364879928, Int.negSucc 2267261251892, Int.ofNat 2230734342744, Int.negSucc 446656446305, Int.negSucc 958395986921, Int.ofNat 1170344203315, Int.negSucc 343826314842, Int.negSucc 454755577289,
    Int.ofNat 571742733439, Int.negSucc 237190395780, Int.negSucc 201397919328, Int.ofNat 217874456694, Int.negSucc 98823035510, Int.negSucc 95617793252, Int.ofNat 84670034072, Int.ofNat 27892203606,
    Int.negSucc 17621573992, Int.ofNat 87289697222, Int.ofNat 23352101174, Int.negSucc 32655174563, Int.ofNat 29297417930, Int.negSucc 30839981564, Int.negSucc 78815017804, Int.ofNat 9974009317,
    Int.ofNat 33654776097, Int.negSucc 69145891528, Int.ofNat 28269891126, Int.ofNat 125230558262, Int.ofNat 4588619931, Int.negSucc 47414558754, Int.negSucc 44961516528, Int.ofNat 1806900976,
    Int.ofNat 62032457370, Int.ofNat 28181548017, Int.negSucc 10571159203, Int.negSucc 29088393733, Int.negSucc 33443503605, Int.negSucc 20347429792, Int.negSucc 10561112191, Int.negSucc 4258269531,
    Int.negSucc 1291475656, Int.negSucc 388397544, Int.negSucc 67485540, Int.negSucc 15784216, Int.negSucc 1241732, Int.negSucc 229907, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36022398583422, Int.ofNat 69343339646703, Int.negSucc 61008785101990, Int.ofNat 47067824292659, Int.negSucc 27362966319818, Int.ofNat 2485164897818, Int.ofNat 26424105215690, Int.negSucc 56776637992367,
    Int.ofNat 84868091289113, Int.negSucc 105723791030268, Int.ofNat 114307356859231, Int.negSucc 106737453094298, Int.ofNat 82212294470264, Int.negSucc 44325359448848, Int.ofNat 1137547273275, Int.ofNat 36409836774588,
    Int.negSucc 58249117924559, Int.ofNat 58829515072649, Int.negSucc 40308027965399, Int.ofNat 11598217498967, Int.ofNat 14658981468581, Int.negSucc 28487142040302, Int.ofNat 26291654156644, Int.negSucc 12823040183904,
    Int.negSucc 2962444043411, Int.ofNat 12367516725732, Int.negSucc 12325285352359, Int.ofNat 5412624831316, Int.ofNat 2306086909863, Int.negSucc 6010754830970, Int.ofNat 4696404636140, Int.negSucc 735157260084,
    Int.negSucc 2246061066042, Int.ofNat 2669978974766, Int.negSucc 924622089576, Int.negSucc 842766974620, Int.ofNat 1413010003266, Int.negSucc 648977725257, Int.negSucc 363424003947, Int.ofNat 748731949851,
    Int.negSucc 427901180434, Int.negSucc 177633210928, Int.ofNat 342187313019, Int.negSucc 224666790636, Int.negSucc 126501678537, Int.ofNat 208339376503, Int.negSucc 39358915274, Int.negSucc 90222940375,
    Int.ofNat 187774241704, Int.ofNat 7379790077, Int.negSucc 99022500704, Int.ofNat 112030657170, Int.ofNat 9779232334, Int.negSucc 155270759873, Int.negSucc 1283149303, Int.ofNat 80889014138,
    Int.negSucc 74853810688, Int.negSucc 19540140410, Int.ofNat 92375472023, Int.ofNat 56011781383, Int.ofNat 14822172384, Int.negSucc 72940343344, Int.negSucc 42761327990, Int.ofNat 51423158959,
    Int.ofNat 43105958181, Int.ofNat 17119602351, Int.negSucc 18178139852, Int.negSucc 37538398088, Int.negSucc 27303689516, Int.negSucc 16976810323, Int.negSucc 7495623520, Int.negSucc 2569603957,
    Int.negSucc 826636375, Int.negSucc 158543963, Int.negSucc 39255157, Int.negSucc 3363421, Int.negSucc 655662, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 38279062220723, Int.ofNat 77759413277566, Int.negSucc 81041800772340, Int.ofNat 85954307934786, Int.negSucc 91369107891973, Int.ofNat 95966145631575, Int.negSucc 97818441785911, Int.ofNat 95007873221133,
    Int.negSucc 85616684867081, Int.ofNat 68604700146953, Int.negSucc 44227528547462, Int.ofNat 14739101112324, Int.ofNat 15544671281308, Int.negSucc 40921923252024, Int.ofNat 55577071047890, Int.negSucc 55914936792343,
    Int.ofNat 41921863728698, Int.negSucc 18475496085920, Int.negSucc 6574757543203, Int.ofNat 24397394413756, Int.negSucc 29737645861917, Int.ofNat 22240532718438, Int.negSucc 7516508535563, Int.negSucc 6789235246552,
    Int.ofNat 13993174684324, Int.negSucc 12399661064628, Int.ofNat 4911041146502, Int.ofNat 2908786575908, Int.negSucc 6626299878032, Int.ofNat 5324795064219, Int.negSucc 1189907747620, Int.negSucc 2230205349523,
    Int.ofNat 3074712177869, Int.negSucc 1472149953166, Int.negSucc 542939217303, Int.ofNat 1529868017341, Int.negSucc 979332095292, Int.negSucc 93292271104, Int.ofNat 730812546820, Int.negSucc 593409834409,
    Int.negSucc 28839813731, Int.ofNat 306598167256, Int.negSucc 275215796706, Int.negSucc 66651836290, Int.ofNat 189891880477, Int.negSucc 61656523563, Int.negSucc 95504499095, Int.ofNat 177295135730,
    Int.ofNat 26746320802, Int.negSucc 77616039720, Int.ofNat 93596006295, Int.ofNat 18946472525, Int.negSucc 118944378424, Int.negSucc 27817370547, Int.ofNat 42896023292, Int.negSucc 34318264685,
    Int.negSucc 10682873099, Int.ofNat 12884321881, Int.ofNat 60912204298, Int.ofNat 92273775453, Int.negSucc 58280726701, Int.negSucc 73291455647, Int.ofNat 13350629510, Int.ofNat 37618215211,
    Int.ofNat 47803731538, Int.ofNat 1751104619, Int.negSucc 34116317633, Int.negSucc 32382361634, Int.negSucc 25129521375, Int.negSucc 12269449051, Int.negSucc 4812326911, Int.negSucc 1659486909,
    Int.negSucc 353495995, Int.negSucc 92646236, Int.negSucc 8680409, Int.negSucc 1779655, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33432612053883, Int.negSucc 66079698334160, Int.ofNat 63647083759206, Int.negSucc 59265734114520, Int.ofNat 52551151818838, Int.negSucc 43098732662644, Int.ofNat 30659967621983, Int.negSucc 15404779161630,
    Int.negSucc 1971813067134, Int.ofNat 19883203791779, Int.negSucc 36142985995402, Int.ofNat 47837785445029, Int.negSucc 52437203263810, Int.ofNat 48047043135964, Int.negSucc 35039506302756, Int.ofNat 15750537922578,
    Int.ofNat 4846230639403, Int.negSucc 21362211710950, Int.ofNat 28895000288912, Int.negSucc 26014466209799, Int.ofNat 14646899201646, Int.negSucc 338074351735, Int.negSucc 10958739530021, Int.ofNat 14885134045970,
    Int.negSucc 11232538214306, Int.ofNat 3232964496842, Int.ofNat 4147447021892, Int.negSucc 7271429997518, Int.ofNat 5553575081948, Int.negSucc 1188822985152, Int.negSucc 2461154892187, Int.ofNat 3517202660839,
    Int.negSucc 1918377491600, Int.negSucc 332728975190, Int.ofNat 1708357308171, Int.negSucc 1390026290635, Int.ofNat 226654474954, Int.ofNat 704945805070, Int.negSucc 839783014854, Int.ofNat 258400192056,
    Int.ofNat 222390884459, Int.negSucc 394565436551, Int.ofNat 119162172337, Int.ofNat 90060142896, Int.negSucc 146102369648, Int.ofNat 36399511724, Int.ofNat 121410557525, Int.negSucc 31112684513,
    Int.ofNat 38988398132, Int.ofNat 55183047831, Int.negSucc 54817430249, Int.negSucc 6993828144, Int.negSucc 7749231931, Int.negSucc 72321149243, Int.negSucc 8525911248, Int.ofNat 59839929065,
    Int.negSucc 53650261060, Int.ofNat 15325136620, Int.ofNat 135967391534, Int.negSucc 7128503948, Int.negSucc 63119552661, Int.negSucc 37322689463, Int.ofNat 6750795131, Int.ofNat 68818349286,
    Int.ofNat 26050162979, Int.negSucc 19715679205, Int.negSucc 32508284445, Int.negSucc 33897951877, Int.negSucc 18580168111, Int.negSucc 8470245906, Int.negSucc 3140216856, Int.negSucc 748279813,
    Int.negSucc 207618259, Int.negSucc 21367046, Int.negSucc 4602556, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5619900151362, Int.negSucc 12122836811986, Int.ofNat 14647300971960, Int.negSucc 18758296825078, Int.ofNat 24093899098923, Int.negSucc 30291568634516, Int.ofNat 36559184314310, Int.negSucc 42069129557516,
    Int.ofNat 45553047674000, Int.negSucc 45936737322535, Int.ofNat 42058340135283, Int.negSucc 33608786528371, Int.ofNat 20859027866818, Int.negSucc 5583879740147, Int.negSucc 9745592572070, Int.ofNat 21685164744303,
    Int.negSucc 27560416013987, Int.ofNat 25693081493065, Int.negSucc 17098838879367, Int.ofNat 4628393563088, Int.ofNat 7053237411569, Int.negSucc 14079151900786, Int.ofNat 14237792301517, Int.negSucc 8680741174511,
    Int.ofNat 667053066507, Int.ofNat 5634083294786, Int.negSucc 7600141050447, Int.ofNat 5242634781586, Int.negSucc 723464655259, Int.negSucc 2815676421139, Int.ofNat 3779211228739, Int.negSucc 2087873098450,
    Int.negSucc 319294197163, Int.ofNat 1867968291580, Int.negSucc 1667674897539, Int.ofNat 415647664402, Int.ofNat 748569179975, Int.negSucc 1046553969132, Int.ofNat 474376668885, Int.ofNat 195822558854,
    Int.negSucc 555174639629, Int.ofNat 277222646559, Int.ofNat 56675840726, Int.negSucc 269755184716, Int.ofNat 174865053180, Int.ofNat 116990054868, Int.negSucc 156322485441, Int.ofNat 136651603612,
    Int.ofNat 82566639167, Int.negSucc 146566021678, Int.ofNat 64916279592, Int.ofNat 49892200500, Int.negSucc 165541578775, Int.negSucc 25720675719, Int.ofNat 122638199899, Int.negSucc 65979433124,
    Int.negSucc 32927246690, Int.ofNat 116313946561, Int.ofNat 43645144139, Int.negSucc 5757080537, Int.negSucc 73203105353, Int.negSucc 40521261077, Int.ofNat 66997264217, Int.ofNat 45032029011,
    Int.ofNat 6283995805, Int.negSucc 24630125316, Int.negSucc 40928408009, Int.negSucc 25822779463, Int.negSucc 13979212819, Int.negSucc 5594565150, Int.negSucc 1504020877, Int.negSucc 441968487,
    Int.negSucc 50210852, Int.negSucc 11352972, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 19783618057681, Int.ofNat 39516503062634, Int.negSucc 39406897009795, Int.ofNat 38949908576063, Int.negSucc 37967269121467, Int.ofNat 35967938640163, Int.negSucc 32677208146001, Int.ofNat 27598221834973,
    Int.negSucc 20693038462180, Int.ofNat 11891901688079, Int.negSucc 1911125342399, Int.negSucc 8442535402885, Int.ofNat 17487231005705, Int.negSucc 23815203620056, Int.ofNat 25712498196792, Int.negSucc 22742095535316,
    Int.ofNat 15077485168839, Int.negSucc 4814037046194, Int.negSucc 5524551387469, Int.ofNat 12684614102936, Int.negSucc 14845288619848, Int.ofNat 11569335660819, Int.negSucc 4793850059182, Int.negSucc 2449612954964,
    Int.ofNat 7100311157380, Int.negSucc 7542005458285, Int.ofNat 4460406420424, Int.ofNat 55142477828, Int.negSucc 3258915681132, Int.ofNat 3905388467033, Int.negSucc 2104792199887, Int.negSucc 348085364810,
    Int.ofNat 1942469728311, Int.negSucc 1793237317471, Int.ofNat 564390570241, Int.ofNat 705634871365, Int.negSucc 1113365175248, Int.ofNat 585211623116, Int.ofNat 122079866191, Int.negSucc 585770631781,
    Int.ofNat 340445699782, Int.ofNat 39336491946, Int.negSucc 294852055497, Int.ofNat 202218911809, Int.ofNat 114826488618, Int.negSucc 205360985548, Int.ofNat 153344106239, Int.ofNat 121322536223,
    Int.negSucc 153506665467, Int.ofNat 57088529188, Int.ofNat 63532970582, Int.negSucc 155776295660, Int.negSucc 44115576791, Int.ofNat 99152518521, Int.negSucc 41149735373, Int.negSucc 22802546774,
    Int.ofNat 49709454835, Int.ofNat 51355659866, Int.ofNat 74658099216, Int.negSucc 70329264319, Int.negSucc 81331926630, Int.ofNat 36671901412, Int.ofNat 46907312145, Int.ofNat 39449885937,
    Int.negSucc 7378160111, Int.negSucc 42703555383, Int.negSucc 32506055285, Int.negSucc 21557688976, Int.negSucc 9367148267, Int.negSucc 2870278669, Int.negSucc 893949891, Int.negSucc 112737951,
    Int.negSucc 26734419, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5289731674251, Int.negSucc 10202827648028, Int.ofNat 8820572516160, Int.negSucc 6672051474420, Int.ofNat 3511529497266, Int.ofNat 347873793070, Int.negSucc 5024886961250, Int.ofNat 9969798068280,
    Int.negSucc 15017826655711, Int.ofNat 19272554424640, Int.negSucc 22293310535412, Int.ofNat 23050297177135, Int.negSucc 21277977029356, Int.ofNat 16531844257350, Int.negSucc 9534461262337, Int.ofNat 1151122656870,
    Int.ofNat 6699793994318, Int.negSucc 12385675072846, Int.ofNat 14293760020462, Int.negSucc 12124478325455, Int.ofNat 6643897607760, Int.ofNat 72205667630, Int.negSucc 5594050920804, Int.ofNat 8018577265391,
    Int.negSucc 6774305410621, Int.ofNat 3003746056786, Int.ofNat 1277762108548, Int.negSucc 3877913156564, Int.ofNat 3992911163608, Int.negSucc 1938634376737, Int.negSucc 528169355901, Int.ofNat 2119494954731,
    Int.negSucc 1961853065103, Int.ofNat 724596839086, Int.ofNat 620208411457, Int.negSucc 1190831134048, Int.ofNat 759699491336, Int.negSucc 47254624076, Int.negSucc 523568279844, Int.ofNat 432801927641,
    Int.negSucc 96466012097, Int.negSucc 220321026170, Int.ofNat 207970661827, Int.ofNat 14948100544, Int.negSucc 128058792025, Int.ofNat 166205112648, Int.ofNat 58926632818, Int.negSucc 78749611339,
    Int.ofNat 53889807124, Int.negSucc 13108294823, Int.negSucc 76049972331, Int.negSucc 6543720501, Int.negSucc 11016299659, Int.negSucc 32227058069, Int.ofNat 58367952229, Int.negSucc 13675323115,
    Int.ofNat 5070576873, Int.ofNat 135028633657, Int.negSucc 27420275803, Int.negSucc 89219342839, Int.negSucc 13522180501, Int.ofNat 23810475369, Int.ofNat 69716105139, Int.ofNat 17054164791,
    Int.negSucc 35302184125, Int.negSucc 36189828447, Int.negSucc 30899819487, Int.negSucc 14699463450, Int.negSucc 5199130169, Int.negSucc 1718136667, Int.negSucc 242048648, Int.negSucc 60152443,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8504554471606, Int.negSucc 17235282128383, Int.ofNat 17660811855481, Int.negSucc 18429336142669, Int.ofNat 19174198250636, Int.negSucc 19920757657447, Int.ofNat 20187563862267, Int.negSucc 19905089992710,
    Int.ofNat 18552559812850, Int.negSucc 16109295080942, Int.ofNat 12248095704785, Int.negSucc 7295220381380, Int.ofNat 1442559734799, Int.ofNat 4396981536472, Int.negSucc 9475646240754, Int.ofNat 12610564876102,
    Int.negSucc 13212806692439, Int.ofNat 10884231969320, Int.negSucc 6287212785390, Int.ofNat 540739873816, Int.ofNat 4569732386926, Int.negSucc 7558005459528, Int.ofNat 7564776219255, Int.negSucc 4862394653143,
    Int.ofNat 859651772196, Int.ofNat 2765661731961, Int.negSucc 4358451632203, Int.ofNat 3731841627970, Int.negSucc 1357680636446, Int.negSucc 1038512534082, Int.ofNat 2406545334178, Int.negSucc 2080618783756,
    Int.ofNat 702958394239, Int.ofNat 715880689655, Int.negSucc 1360537245597, Int.ofNat 961607058550, Int.negSucc 148148802073, Int.negSucc 558204152630, Int.ofNat 594274100620, Int.negSucc 276831591730,
    Int.negSucc 188959417601, Int.ofNat 308992762232, Int.negSucc 135468178406, Int.negSucc 52832433064, Int.ofNat 247472188221, Int.negSucc 86763807974, Int.negSucc 22802217251, Int.ofNat 130689155504,
    Int.negSucc 119818363769, Int.negSucc 29220703462, Int.ofNat 76986941639, Int.negSucc 121418023633, Int.negSucc 63457014324, Int.ofNat 151904290458, Int.negSucc 35210006885, Int.negSucc 56842581611,
    Int.ofNat 143048040845, Int.ofNat 26829025135, Int.negSucc 50770685163, Int.negSucc 60818791187, Int.negSucc 21678685536, Int.ofNat 83906035684, Int.ofNat 41872389943, Int.negSucc 15960685953,
    Int.negSucc 33870924728, Int.negSucc 40825149986, Int.negSucc 21531700343, Int.negSucc 8932802686, Int.negSucc 3137306944, Int.negSucc 497288002, Int.negSucc 129418892, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6647104887233, Int.ofNat 13074052837415, Int.negSucc 12650662821418, Int.ofNat 11733575652917, Int.negSucc 10520473989221, Int.ofNat 8697064037594, Int.negSucc 6481334790761, Int.ofNat 3616079617059,
    Int.negSucc 445796766313, Int.negSucc 3111996354417, Int.ofNat 6485506673853, Int.negSucc 9524571185799, Int.ofNat 11486408715858, Int.negSucc 12168395099162, Int.ofNat 11031706437473, Int.negSucc 8288500927611,
    Int.ofNat 4140137162577, Int.ofNat 469155887125, Int.negSucc 4591574549733, Int.ofNat 7135052947065, Int.negSucc 7429233343432, Int.ofNat 5542983988811, Int.negSucc 2105846774160, Int.negSucc 1414184485179,
    Int.ofNat 3904161258032, Int.negSucc 4302619475081, Int.ofNat 2927512527833, Int.negSucc 446769543247, Int.negSucc 1654947978126, Int.ofNat 2559519463950, Int.negSucc 1926626227687, Int.ofNat 448692193279,
    Int.ofNat 941431452369, Int.negSucc 1469259960292, Int.ofNat 995334102914, Int.negSucc 106880176105, Int.negSucc 666598661622, Int.ofNat 688599879143, Int.negSucc 332345427787, Int.negSucc 228596101380,
    Int.ofNat 423037051953, Int.negSucc 206704932129, Int.negSucc 73681543371, Int.ofNat 331626661900, Int.negSucc 177690258321, Int.negSucc 29638078181, Int.ofNat 230123011835, Int.negSucc 163791625307,
    Int.negSucc 52638555726, Int.ofNat 128917524495, Int.negSucc 149840739942, Int.negSucc 96479657885, Int.ofNat 176486949241, Int.negSucc 24432767349, Int.negSucc 71877054110, Int.ofNat 102792269161,
    Int.ofNat 49000434665, Int.ofNat 22303291265, Int.negSucc 78605436582, Int.negSucc 73933900096, Int.ofNat 71529963790, Int.ofNat 56706058840, Int.ofNat 14887524183, Int.negSucc 22957505697,
    Int.negSucc 49029169895, Int.negSucc 29256718124, Int.negSucc 14541995104, Int.negSucc 5440382171, Int.negSucc 978302801, Int.negSucc 266450661, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2038129542087, Int.ofNat 4161723800759, Int.negSucc 4698433363647, Int.ofNat 5374553063062, Int.negSucc 6426630297705, Int.ofNat 7500067363704, Int.negSucc 8755722675376, Int.ofNat 9780662065560,
    Int.negSucc 10638157937147, Int.ofNat 10884101062547, Int.negSucc 10529544388900, Int.ofNat 9229628572705, Int.negSucc 7099742476410, Int.ofNat 4122599414894, Int.negSucc 704353913163, Int.negSucc 2711330792870,
    Int.ofNat 5491016352221, Int.negSucc 7017482679511, Int.ofNat 6966847062928, Int.negSucc 5238608550634, Int.ofNat 2414209413240, Int.ofNat 803519217419, Int.negSucc 3264469220702, Int.ofNat 4356940245513,
    Int.negSucc 3662889851794, Int.ofNat 1777756598534, Int.ofNat 556972337524, Int.negSucc 2141640331811, Int.ofNat 2533204109266, Int.negSucc 1590492580065, Int.ofNat 125692606517, Int.ofNat 1107335831374,
    Int.negSucc 1474132214045, Int.ofNat 905044740702, Int.negSucc 54644042810, Int.negSucc 688651353307, Int.ofNat 680469129218, Int.negSucc 306678325930, Int.negSucc 221521403782, Int.ofNat 419106518557,
    Int.negSucc 205455337306, Int.negSucc 97712564449, Int.ofNat 323319882512, Int.negSucc 162703590686, Int.negSucc 23925118550, Int.ofNat 237128768300, Int.negSucc 142989463696, Int.negSucc 68969878768,
    Int.ofNat 96303833394, Int.negSucc 110118023868, Int.negSucc 72358493375, Int.ofNat 107991369902, Int.negSucc 27627101217, Int.negSucc 7002318660, Int.ofNat 52284157530, Int.ofNat 12764465584,
    Int.ofNat 96681751240, Int.negSucc 53249655688, Int.negSucc 109187538654, Int.ofNat 31775603377, Int.ofNat 51251800313, Int.ofNat 51962217213, Int.negSucc 2710160349, Int.negSucc 52147910242,
    Int.negSucc 36507985215, Int.negSucc 22393141891, Int.negSucc 8952622375, Int.negSucc 1844004784, Int.negSucc 525288446, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4723344950533, Int.negSucc 9462805028572, Int.ofNat 9357811613839, Int.negSucc 9242602307955, Int.ofNat 8931013109804, Int.negSucc 8492898028799, Int.ofNat 7733374025295, Int.negSucc 6704216991832,
    Int.ofNat 5254003465975, Int.negSucc 3473946025587, Int.ofNat 1338844128424, Int.ofNat 944519877412, Int.negSucc 3208796730709, Int.ofNat 5119025435879, Int.negSucc 6378087022587, Int.ofNat 6694417706214,
    Int.negSucc 5911641388624, Int.ofNat 4119549246401, Int.negSucc 1597920908810, Int.negSucc 1029177156072, Int.ofNat 3197708772121, Int.negSucc 4205015264357, Int.ofNat 3947619116881, Int.negSucc 2390097221045,
    Int.ofNat 358511857234, Int.ofNat 1602439425465, Int.negSucc 2523249470373, Int.ofNat 2364376059194, Int.negSucc 1167036543148, Int.negSucc 278672424093, Int.ofNat 1289277300656, Int.negSucc 1503119106977,
    Int.ofNat 846798823894, Int.negSucc 11340603635, Int.negSucc 682495653284, Int.ofNat 706048903490, Int.negSucc 351346484820, Int.negSucc 157764860275, Int.ofNat 369486284728, Int.negSucc 250753473956,
    Int.negSucc 19917186258, Int.ofNat 265274806559, Int.negSucc 153931360809, Int.ofNat 60466160276, Int.ofNat 150770596626, Int.negSucc 143302423015, Int.ofNat 4943507328, Int.ofNat 19696317374,
    Int.negSucc 93143466961, Int.ofNat 15011164210, Int.ofNat 7635562445, Int.negSucc 75885072165, Int.ofNat 105942186161, Int.ofNat 30933095726, Int.negSucc 65722658185, Int.ofNat 137776959886,
    Int.ofNat 2881943279, Int.negSucc 107368262096, Int.negSucc 22363236900, Int.ofNat 20604911346, Int.ofNat 85077199870, Int.ofNat 24347656144, Int.negSucc 46346633752, Int.negSucc 41114521390,
    Int.negSucc 32536590558, Int.negSucc 13963920557, Int.negSucc 3332080719, Int.negSucc 992211509, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 840338100697, Int.ofNat 1545106970553, Int.negSucc 1298544016883, Int.ofNat 782319075482, Int.negSucc 157676614141, Int.negSucc 715674255868, Int.ofNat 1661350836851, Int.negSucc 2770657813573,
    Int.ofNat 3833374532046, Int.negSucc 4862236003862, Int.ofNat 5616634873483, Int.negSucc 6036488464141, Int.ofNat 5919228861686, Int.negSucc 5210546610741, Int.ofNat 3896678761251, Int.negSucc 2056723201423,
    Int.ofNat 7775059340, Int.ofNat 2013032967546, Int.negSucc 3437418177070, Int.ofNat 4130443138624, Int.negSucc 3673101513960, Int.ofNat 2444034704535, Int.negSucc 529906855873, Int.negSucc 1203268668829,
    Int.ofNat 2442966420802, Int.negSucc 2599772454931, Int.ofNat 1845222778793, Int.negSucc 482259888123, Int.negSucc 852767006205, Int.ofNat 1560700117232, Int.negSucc 1493710240131, Int.ofNat 710500330449,
    Int.ofNat 170731506725, Int.negSucc 808362620183, Int.ofNat 784404477517, Int.negSucc 406933877971, Int.negSucc 175223799386, Int.ofNat 426766861807, Int.negSucc 347855689002, Int.ofNat 76263389315,
    Int.ofNat 275509069764, Int.negSucc 242507082144, Int.ofNat 164107450495, Int.ofNat 95087128272, Int.negSucc 210319464419, Int.ofNat 135044635945, Int.negSucc 16059970333, Int.negSucc 153565047509,
    Int.ofNat 103095809238, Int.negSucc 38529588470, Int.negSucc 146239359769, Int.ofNat 191342870981, Int.ofNat 43577494173, Int.negSucc 132677050207, Int.ofNat 134127989134, Int.ofNat 53432331868,
    Int.negSucc 64807126656, Int.negSucc 66819189925, Int.negSucc 30276899404, Int.ofNat 101611596359, Int.ofNat 51850494009, Int.negSucc 28511745679, Int.negSucc 40369828336, Int.negSucc 44437596597,
    Int.negSucc 20607756367, Int.negSucc 5775030637, Int.negSucc 1796707328, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2421364007447, Int.ofNat 4857348657411, Int.negSucc 4952792715709, Int.ofNat 5059325866835, Int.negSucc 5196037042037, Int.ofNat 5288256300055, Int.negSucc 5309006390206, Int.ofNat 5197329169746,
    Int.negSucc 4877753332781, Int.ofNat 4339215170179, Int.negSucc 3480442478241, Int.ofNat 2400281878903, Int.negSucc 1019940369856, Int.negSucc 391975032680, Int.ofNat 1857539924100, Int.negSucc 2951869988689,
    Int.ofNat 3698176531543, Int.negSucc 3679707515166, Int.ofNat 3096613563575, Int.negSucc 1795543667710, Int.ofNat 280014657934, Int.ofNat 1277391347418, Int.negSucc 2282751520764, Int.ofNat 2593337625603,
    Int.negSucc 2027858098010, Int.ofNat 897752085640, Int.ofNat 419758123732, Int.negSucc 1383816837634, Int.ofNat 1666280815555, Int.negSucc 1242606078155, Int.ofNat 334084405026, Int.ofNat 473845521819,
    Int.negSucc 970928301701, Int.ofNat 758995383992, Int.negSucc 301492902942, Int.negSucc 304358078549, Int.ofNat 543708481445, Int.negSucc 371822588317, Int.ofNat 47998845746, Int.ofNat 356005056217,
    Int.negSucc 347257350538, Int.ofNat 186430947782, Int.ofNat 143211141207, Int.negSucc 281821749705, Int.ofNat 205862074331, Int.ofNat 10478266108, Int.negSucc 239112573007, Int.ofNat 128034982475,
    Int.negSucc 9982997209, Int.negSucc 180985975935, Int.ofNat 195371657021, Int.ofNat 55310402393, Int.negSucc 134326310812, Int.ofNat 106636787783, Int.ofNat 58075084483, Int.ofNat 950841545,
    Int.negSucc 76969131346, Int.negSucc 86117107220, Int.ofNat 91412932626, Int.ofNat 70613394073, Int.ofNat 2143980726, Int.negSucc 31700521650, Int.negSucc 56715136362, Int.negSucc 28699718181,
    Int.negSucc 9604605306, Int.negSucc 3120596938, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 1554032952586, Int.negSucc 3038743921022, Int.ofNat 2940028442310, Int.negSucc 2692168816550, Int.ofNat 2402239554898, Int.negSucc 1939780232728, Int.ofNat 1425151777782, Int.negSucc 727204115254,
    Int.ofNat 1012202877, Int.ofNat 866054668670, Int.negSucc 1664545787981, Int.ofNat 2472846070632, Int.negSucc 3030496489798, Int.ofNat 3397750630299, Int.negSucc 3317829049408, Int.ofNat 2905299648612,
    Int.negSucc 2010325536276, Int.ofNat 898485701710, Int.ofNat 407532363219, Int.negSucc 1491834543978, Int.ofNat 2270607027420, Int.negSucc 2381821659564, Int.ofNat 1958992250540, Int.negSucc 960962291688,
    Int.negSucc 149582860796, Int.ofNat 1136440249509, Int.negSucc 1594507582973, Int.ofNat 1415388031965, Int.negSucc 784728987147, Int.negSucc 130633679617, Int.ofNat 701505051765, Int.negSucc 963759899489,
    Int.ofNat 588710673368, Int.negSucc 79204187518, Int.negSucc 410753421054, Int.ofNat 554953364926, Int.negSucc 288380238400, Int.negSucc 67709608630, Int.ofNat 398486415748, Int.negSucc 344488776167,
    Int.ofNat 138412439509, Int.ofNat 214309453630, Int.negSucc 281585578048, Int.ofNat 173473677162, Int.ofNat 33916976432, Int.negSucc 254544600120, Int.ofNat 98076770151, Int.ofNat 26903667731,
    Int.negSucc 148908959512, Int.ofNat 136830509142, Int.ofNat 25167268312, Int.negSucc 60728978430, Int.ofNat 92775189831, Int.ofNat 42354440, Int.ofNat 59563751786, Int.negSucc 41784602834,
    Int.negSucc 126599342334, Int.ofNat 52506865151, Int.ofNat 71484157695, Int.ofNat 42585409909, Int.negSucc 13668291588, Int.negSucc 66996627070, Int.negSucc 37569460326, Int.negSucc 15334655280,
    Int.negSucc 5200994896, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 806579939780, Int.negSucc 1630795059282, Int.ofNat 1750991445806, Int.negSucc 1897062502605, Int.ofNat 2130868888684, Int.negSucc 2358324541521, Int.ofNat 2637257646308, Int.negSucc 2846425441277,
    Int.ofNat 3044018766064, Int.negSucc 3076860519322, Int.ofNat 3020636424416, Int.negSucc 2700407079131, Int.ofNat 2247728673806, Int.negSucc 1495378717845, Int.ofNat 681583550654, Int.ofNat 322896169356,
    Int.negSucc 1154797737160, Int.ofNat 1921473932818, Int.negSucc 2215276080595, Int.ofNat 2213855215833, Int.negSucc 1649590941650, Int.ofNat 857470538058, Int.ofNat 149312675270, Int.negSucc 986604816762,
    Int.ofNat 1463076753195, Int.negSucc 1487760506120, Int.ofNat 964766946892, Int.negSucc 297435694086, Int.negSucc 473931536168, Int.ofNat 804318477151, Int.negSucc 825564694060, Int.ofNat 399233094663,
    Int.ofNat 83044998949, Int.negSucc 441056464384, Int.ofNat 469930527208, Int.negSucc 205246661574, Int.negSucc 123491559735, Int.ofNat 374669197351, Int.negSucc 269145768916, Int.ofNat 118224696453,
    Int.ofNat 201512062245, Int.negSucc 235803052223, Int.ofNat 125383471187, Int.negSucc 4014340631, Int.negSucc 184768656695, Int.ofNat 82767834253, Int.negSucc 5281178625, Int.negSucc 82635669700,
    Int.ofNat 91276023172, Int.negSucc 51435824536, Int.ofNat 41551496659, Int.ofNat 116076408757, Int.negSucc 98100404690, Int.ofNat 86173686180, Int.ofNat 26510225435, Int.negSucc 135911624850,
    Int.negSucc 5223913270, Int.ofNat 49292661074, Int.ofNat 85323933876, Int.ofNat 12970587426, Int.negSucc 72017105570, Int.negSucc 45946695466, Int.negSucc 23512740255, Int.negSucc 8321591834,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1320492978076, Int.ofNat 2684864526256, Int.negSucc 2597157491802, Int.ofNat 2591248216823, Int.negSucc 2432129092181, Int.ofNat 2339181511384, Int.negSucc 2056073793443, Int.ofNat 1822625296971,
    Int.negSucc 1363407484064, Int.ofNat 955594803428, Int.negSucc 318033774192, Int.negSucc 220483416467, Int.ofNat 925373549960, Int.negSucc 1420696838164, Int.ofNat 1941124250945, Int.negSucc 2111824981171,
    Int.ofNat 2147306365940, Int.negSucc 1775850590036, Int.ofNat 1222617802099, Int.negSucc 426565651758, Int.negSucc 383670071713, Int.ofNat 1057193226576, Int.negSucc 1474783288920, Int.ofNat 1442617625923,
    Int.negSucc 1109261038932, Int.ofNat 430709800084, Int.ofNat 201737656220, Int.negSucc 739288335704, Int.ofNat 854727237446, Int.negSucc 688091514714, Int.ofNat 210970529534, Int.ofNat 199969506665,
    Int.negSucc 490090399568, Int.ofNat 432062585233, Int.negSucc 163466372870, Int.negSucc 119905867137, Int.ofNat 380836750173, Int.negSucc 255544023321, Int.ofNat 148129541684, Int.ofNat 140079887070,
    Int.negSucc 237257835333, Int.ofNat 159047758290, Int.negSucc 69888131728, Int.negSucc 121119539962, Int.ofNat 128005401349, Int.negSucc 103707367511, Int.negSucc 48156031183, Int.ofNat 118913873494,
    Int.negSucc 133552556729, Int.ofNat 103209802063, Int.ofNat 165601304334, Int.negSucc 184802257686, Int.ofNat 77975584357, Int.ofNat 94814897205, Int.negSucc 111812766889, Int.negSucc 61162036372,
    Int.ofNat 6225926381, Int.ofNat 119347378984, Int.ofNat 44599641831, Int.negSucc 68064481388, Int.negSucc 51977627351, Int.negSucc 34635080099, Int.negSucc 12786836233, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27177918474, Int.ofNat 43483110253, Int.negSucc 49922139362, Int.ofNat 249960096977, Int.negSucc 357099936859, Int.ofNat 647899344498, Int.negSucc 837508984129, Int.ofNat 1183044588423,
    Int.negSucc 1404025840011, Int.ofNat 1724241107986, Int.negSucc 1877198174166, Int.ofNat 2042941036529, Int.negSucc 1992144922744, Int.ofNat 1863951459563, Int.negSucc 1505049368358, Int.ofNat 1034059427954,
    Int.negSucc 413054054547, Int.negSucc 238351068525, Int.ofNat 842666461999, Int.negSucc 1295780677236, Int.ofNat 1481998390352, Int.negSucc 1389245474893, Int.ofNat 983553441053, Int.negSucc 422009957571,
    Int.negSucc 225506072227, Int.ofNat 675592008881, Int.negSucc 935206267593, Int.ofNat 765781883594, Int.negSucc 460829541043, Int.negSucc 77770748297, Int.ofNat 397743448828, Int.negSucc 564536060878,
    Int.ofNat 423359197402, Int.negSucc 57770077186, Int.negSucc 198010972139, Int.ofNat 460131165151, Int.negSucc 310369836055, Int.ofNat 134596089547, Int.ofNat 158949213330, Int.negSucc 308532273586,
    Int.ofNat 243545049971, Int.negSucc 79279073647, Int.negSucc 152400769448, Int.ofNat 199958802239, Int.negSucc 182947754092, Int.negSucc 76857008936, Int.ofNat 205224953255, Int.negSucc 170598269645,
    Int.ofNat 87851260702, Int.ofNat 204116208364, Int.negSucc 212563124111, Int.ofNat 56738275994, Int.ofNat 124918984575, Int.negSucc 68532326369, Int.negSucc 90824748205, Int.negSucc 47328768359,
    Int.ofNat 132845037610, Int.ofNat 74943088472, Int.negSucc 51784532017, Int.negSucc 53438235729, Int.negSucc 49028220810, Int.negSucc 18875805868, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 906109675999, Int.negSucc 1780677562603, Int.ofNat 1827115457936, Int.negSucc 1805660617895, Int.ofNat 1849487725335, Int.negSucc 1810988540961, Int.ofNat 1813290493967, Int.negSucc 1710762300484,
    Int.ofNat 1617686700194, Int.negSucc 1396535779216, Int.ofNat 1160159808404, Int.negSucc 789100318236, Int.ofNat 408222840172, Int.ofNat 72125533146, Int.negSucc 504493062478, Int.ofNat 943762461730,
    Int.negSucc 1232631804708, Int.ofNat 1403943329578, Int.negSucc 1346781424599, Int.ofNat 1097428242427, Int.negSucc 679176257976, Int.ofNat 129279731211, Int.ofNat 343737905997, Int.negSucc 783377508694,
    Int.ofNat 862916189180, Int.negSucc 831677198711, Int.ofNat 409342829167, Int.negSucc 37870772700, Int.negSucc 408990691345, Int.ofNat 586521384184, Int.negSucc 512576675921, Int.ofNat 272886882981,
    Int.ofNat 163767886471, Int.negSucc 373911752427, Int.ofNat 509091247525, Int.negSucc 288922607220, Int.ofNat 15362033990, Int.ofNat 284773479750, Int.negSucc 366204062978, Int.ofNat 257127481585,
    Int.negSucc 7670235126, Int.negSucc 255023981424, Int.ofNat 226934378208, Int.negSucc 167660879767, Int.negSucc 134406333554, Int.ofNat 274961484332, Int.negSucc 149904436758, Int.ofNat 22499877275,
    Int.ofNat 199946582901, Int.negSucc 171789672228, Int.ofNat 53853455625, Int.ofNat 95252703767, Int.negSucc 30574634782, Int.negSucc 76404498613, Int.negSucc 95627751106, Int.ofNat 117183416227,
    Int.ofNat 96386399255, Int.negSucc 21221973504, Int.negSucc 48165418830, Int.negSucc 66713121681, Int.negSucc 26777305999, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 379219533185, Int.ofNat 799674961140, Int.negSucc 700297111944, Int.ofNat 681963777718, Int.negSucc 520293789918, Int.ofNat 436858317464, Int.negSucc 209159760473, Int.ofNat 59878090622,
    Int.ofNat 223685885564, Int.negSucc 419400327707, Int.ofNat 716607517526, Int.negSucc 903435426315, Int.ofNat 1128139210351, Int.negSucc 1214578783677, Int.ofNat 1252581977828, Int.negSucc 1148357362967,
    Int.ofNat 921065253665, Int.negSucc 617937411675, Int.ofNat 178442217159, Int.ofNat 174655612200, Int.negSucc 597105648699, Int.ofNat 733737044672, Int.negSucc 855226120603, Int.ofNat 611920967718,
    Int.negSucc 367441777827, Int.negSucc 70749368560, Int.ofNat 376775632860, Int.negSucc 561605527853, Int.ofNat 541046834903, Int.negSucc 269669982758, Int.negSucc 30632535131, Int.ofNat 379042264346,
    Int.negSucc 474929316084, Int.ofNat 428264991583, Int.negSucc 118322600992, Int.negSucc 140477434579, Int.ofNat 392434067302, Int.negSucc 337047745671, Int.ofNat 150770681965, Int.ofNat 79216218880,
    Int.negSucc 321497086185, Int.ofNat 186682499833, Int.negSucc 76382080294, Int.negSucc 161483704103, Int.ofNat 267912669791, Int.negSucc 108729437127, Int.negSucc 25589799154, Int.ofNat 155892339287,
    Int.negSucc 99919163330, Int.ofNat 87450480827, Int.ofNat 15725399803, Int.negSucc 19885616900, Int.negSucc 16260400253, Int.negSucc 123513440199, Int.ofNat 70805154607, Int.ofNat 102230647595,
    Int.ofNat 23169840611, Int.negSucc 34650256200, Int.negSucc 87280114191, Int.negSucc 36514508181, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 365736348257, Int.ofNat 778193045323, Int.negSucc 767002476964, Int.ofNat 843055805157, Int.negSucc 863306387489, Int.ofNat 951189367195, Int.negSucc 986952412054, Int.ofNat 1055252280965,
    Int.negSucc 1076908378964, Int.ofNat 1080521070173, Int.negSucc 1048234854671, Int.ofNat 938836893331, Int.negSucc 818718195354, Int.ofNat 572008352540, Int.negSucc 367369174251, Int.ofNat 22196904158,
    Int.ofNat 194942329384, Int.negSucc 514652288126, Int.ofNat 610727839727, Int.negSucc 739754345156, Int.ofNat 604295776647, Int.negSucc 464571010103, Int.ofNat 143981065113, Int.ofNat 128897911430,
    Int.negSucc 390136527698, Int.ofNat 503878035174, Int.negSucc 458243187017, Int.ofNat 266114191040, Int.ofNat 27629283436, Int.negSucc 281974152333, Int.ofNat 460948635208, Int.negSucc 391815175821,
    Int.ofNat 263678404032, Int.ofNat 87108130910, Int.negSucc 232585898906, Int.ofNat 376384579928, Int.negSucc 253366940768, Int.ofNat 12529263747, Int.ofNat 114589322289, Int.negSucc 292348260555,
    Int.ofNat 130395301390, Int.ofNat 70265688, Int.negSucc 140966025465, Int.ofNat 200756228857, Int.negSucc 97551804319, Int.negSucc 8000132128, Int.ofNat 109535372426, Int.negSucc 56662155203,
    Int.ofNat 148075837813, Int.negSucc 74763833850, Int.negSucc 43527834841, Int.ofNat 71842190973, Int.negSucc 123013318686, Int.ofNat 1364002418, Int.ofNat 89196204908, Int.ofNat 77903709757,
    Int.negSucc 12651856121, Int.negSucc 109811542842, Int.negSucc 47874577393, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 423201641631, Int.negSucc 870849333214, Int.ofNat 828449643767, Int.negSucc 835465187168, Int.ofNat 766909614065, Int.negSucc 749612762488, Int.ofNat 641720973237, Int.negSucc 589382493555,
    Int.ofNat 430703800504, Int.negSucc 336878571755, Int.ofNat 129332115567, Int.negSucc 4583776774, Int.negSucc 222523849214, Int.ofNat 338529609302, Int.negSucc 522213022019, Int.ofNat 562668515120,
    Int.negSucc 624848516710, Int.ofNat 528099698963, Int.negSucc 429383915493, Int.ofNat 199921722804, Int.negSucc 3917694510, Int.negSucc 243464223815, Int.ofNat 368763989648, Int.negSucc 458659486320,
    Int.ofNat 368384731540, Int.negSucc 224522479154, Int.negSucc 16121877232, Int.ofNat 247888730673, Int.negSucc 356822716821, Int.ofNat 433726148648, Int.negSucc 224797487305, Int.ofNat 114042412594,
    Int.ofNat 196260023068, Int.negSucc 264079945513, Int.ofNat 287217085222, Int.negSucc 191596494943, Int.negSucc 54122889840, Int.ofNat 115216886786, Int.negSucc 225118208616, Int.ofNat 114925274332,
    Int.ofNat 2242054683, Int.negSucc 116434237598, Int.ofNat 151349925658, Int.negSucc 130146454644, Int.ofNat 60822658297, Int.ofNat 103543038742, Int.negSucc 81633019693, Int.ofNat 204009900478,
    Int.negSucc 128511348838, Int.negSucc 89514374632, Int.ofNat 156460587603, Int.negSucc 97322024559, Int.negSucc 75208237257, Int.ofNat 59184700709, Int.ofNat 136538719110, Int.ofNat 16368305259,
    Int.negSucc 132887915426, Int.negSucc 60363597582, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 7842991159, Int.negSucc 11897476431, Int.ofNat 12882368694, Int.negSucc 68714363051, Int.ofNat 96221877615, Int.negSucc 176964725882, Int.ofNat 224480858979, Int.negSucc 320750392306,
    Int.ofNat 373234176186, Int.negSucc 465948717311, Int.ofNat 496476767404, Int.negSucc 556454450777, Int.ofNat 528791380552, Int.negSucc 525282682365, Int.ofNat 408650990032, Int.negSucc 330328046031,
    Int.ofNat 127261297990, Int.negSucc 8180644420, Int.negSucc 219342439954, Int.ofNat 294607742585, Int.negSucc 433855945560, Int.ofNat 378085440316, Int.negSucc 335612278374, Int.ofNat 153674188700,
    Int.ofNat 45398709285, Int.negSucc 203193529849, Int.ofNat 395283749448, Int.negSucc 339282998221, Int.ofNat 363220999838, Int.negSucc 94453668343, Int.negSucc 21141925535, Int.ofNat 238784678996,
    Int.negSucc 301208572190, Int.ofNat 235030199858, Int.negSucc 152930119440, Int.negSucc 67338236473, Int.ofNat 147455380123, Int.negSucc 214052759621, Int.ofNat 129070686781, Int.negSucc 29991631444,
    Int.negSucc 142004411770, Int.ofNat 179916712834, Int.negSucc 169348461790, Int.ofNat 113798772845, Int.ofNat 150971376223, Int.negSucc 165138154442, Int.ofNat 222809426115, Int.negSucc 115755011213,
    Int.negSucc 133826575519, Int.ofNat 205394647726, Int.negSucc 59812944233, Int.negSucc 138896898746, Int.ofNat 19411524625, Int.ofNat 190614587310, Int.ofNat 49186711678, Int.negSucc 154700151617,
    Int.negSucc 73206916217, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 263546998880, Int.ofNat 493222971272, Int.negSucc 529613565023, Int.ofNat 493903171330, Int.negSucc 531382711894, Int.ofNat 483743852337, Int.negSucc 515529845104, Int.ofNat 441209122207,
    Int.negSucc 456880944956, Int.ofNat 340234489346, Int.negSucc 330301543579, Int.ofNat 163256809543, Int.negSucc 127480724142, Int.negSucc 77454823834, Int.ofNat 120564445696, Int.negSucc 318761712411,
    Int.ofNat 330023585666, Int.negSucc 448502033171, Int.ofNat 386266589741, Int.negSucc 357583291753, Int.ofNat 218966709910, Int.negSucc 40535095026, Int.negSucc 101421457970, Int.ofNat 327524780862,
    Int.negSucc 346992833749, Int.ofNat 460831604445, Int.negSucc 290320671319, Int.ofNat 214644684676, Int.ofNat 41341223592, Int.negSucc 193815810706, Int.ofNat 311400645478, Int.negSucc 334448416704,
    Int.ofNat 211847063332, Int.negSucc 65042346469, Int.negSucc 130139125247, Int.ofNat 224047767909, Int.negSucc 262600657249, Int.ofNat 104862838871, Int.negSucc 2610596588, Int.negSucc 219844373167,
    Int.ofNat 265716050865, Int.negSucc 161668401478, Int.ofNat 87576622851, Int.ofNat 224983507509, Int.negSucc 254023084549, Int.ofNat 193283355659, Int.negSucc 41836428642, Int.negSucc 154590163102,
    Int.ofNat 199937244348, Int.negSucc 28134549894, Int.negSucc 171843056482, Int.negSucc 19421502871, Int.ofNat 231316384414, Int.ofNat 81242496167, Int.negSucc 173266165402, Int.negSucc 85408068920,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35838414660, Int.negSucc 159235646484, Int.ofNat 52753743370, Int.negSucc 121916196300, Int.negSucc 4419047093, Int.negSucc 46158247988, Int.negSucc 99045460754, Int.ofNat 66350979955,
    Int.negSucc 223312693135, Int.ofNat 203757316704, Int.negSucc 354154919758, Int.ofNat 335689307431, Int.negSucc 447127457311, Int.ofNat 410367915192, Int.negSucc 441446229196, Int.ofNat 367611613004,
    Int.negSucc 286741314526, Int.ofNat 175584294793, Int.ofNat 8173235931, Int.negSucc 118788756279, Int.ofNat 332052731501, Int.negSucc 367793975918, Int.ofNat 491648849632, Int.negSucc 387773224955,
    Int.ofNat 339632874880, Int.negSucc 117419413083, Int.negSucc 49961725770, Int.ofNat 252336807550, Int.negSucc 353373164322, Int.ofNat 375774966933, Int.negSucc 269654324147, Int.ofNat 102088040549,
    Int.ofNat 98636981054, Int.negSucc 270983827965, Int.ofNat 271578714888, Int.negSucc 268838445628, Int.negSucc 1145436906, Int.ofNat 124285678724, Int.negSucc 293028703606, Int.ofNat 322106291461,
    Int.negSucc 86116138813, Int.negSucc 23437946496, Int.ofNat 280735609348, Int.negSucc 288423119153, Int.ofNat 131838865092, Int.ofNat 55915331757, Int.negSucc 144653865073, Int.ofNat 143415085829,
    Int.negSucc 16091530569, Int.negSucc 164360164176, Int.negSucc 46430306808, Int.ofNat 251467718412, Int.ofNat 107506899041, Int.negSucc 186720447758, Int.negSucc 95866199808, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 196106462768, Int.negSucc 445455470762, Int.ofNat 398485841383, Int.negSucc 453138783245, Int.ofNat 413260225868, Int.negSucc 460064523711, Int.ofNat 424047071119, Int.negSucc 449103913526,
    Int.ofNat 409783523977, Int.negSucc 395820688187, Int.ofNat 343690433231, Int.negSucc 274905137960, Int.ofNat 202975663194, Int.negSucc 74958437848, Int.negSucc 12431339596, Int.ofNat 179564586334,
    Int.negSucc 257281840890, Int.ofNat 411280455202, Int.negSucc 432856087070, Int.ofNat 502521630385, Int.negSucc 420989605086, Int.ofNat 360619081511, Int.negSucc 171958388622, Int.ofNat 19396509746,
    Int.ofNat 199888498050, Int.negSucc 310904945781, Int.ofNat 425716923261, Int.negSucc 360464469627, Int.ofNat 282551185972, Int.negSucc 69819856347, Int.negSucc 130366900356, Int.ofNat 253999338590,
    Int.negSucc 378472675006, Int.ofNat 210810813893, Int.negSucc 143302665774, Int.negSucc 153511602298, Int.ofNat 284012763898, Int.negSucc 298516780285, Int.ofNat 274828400949, Int.ofNat 28883854754,
    Int.negSucc 160929959461, Int.ofNat 289460565450, Int.negSucc 242387261956, Int.ofNat 69286331780, Int.ofNat 129647010846, Int.negSucc 114796125094, Int.ofNat 59639005091, Int.negSucc 27338656670,
    Int.negSucc 118353390524, Int.negSucc 54149779381, Int.ofNat 247283271475, Int.ofNat 123595265487, Int.negSucc 193619846171, Int.negSucc 103535495792, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 88440334440, Int.ofNat 178403207949, Int.negSucc 160785258095, Int.ofNat 147392845104, Int.negSucc 111061744105, Int.ofNat 82494464799, Int.negSucc 24805060490, Int.negSucc 19164389744,
    Int.ofNat 97977615219, Int.negSucc 154421930574, Int.ofNat 247080719174, Int.negSucc 305496234341, Int.ofNat 393789504195, Int.negSucc 432342622144, Int.ofNat 487273731114, Int.negSucc 474160368971,
    Int.ofNat 465557023831, Int.negSucc 371201007045, Int.ofNat 289532668682, Int.negSucc 111148818097, Int.negSucc 7000368687, Int.ofNat 220091516332, Int.negSucc 288839534921, Int.ofNat 437192235034,
    Int.negSucc 370929244660, Int.ofNat 360434844307, Int.negSucc 168270106079, Int.ofNat 1083783037, Int.ofNat 161202219738, Int.negSucc 347169860548, Int.ofNat 286377846486, Int.negSucc 320399273677,
    Int.ofNat 47509068096, Int.ofNat 80526206762, Int.negSucc 269364859511, Int.ofNat 361775750434, Int.negSucc 222125168110, Int.ofNat 128209434593, Int.ofNat 132638694807, Int.negSucc 247666015087,
    Int.ofNat 255987903920, Int.negSucc 139446037081, Int.ofNat 28953455798, Int.ofNat 147502933718, Int.negSucc 85915404460, Int.negSucc 17973189208, Int.negSucc 54058074730, Int.negSucc 46731105311,
    Int.negSucc 41033513012, Int.ofNat 219338869151, Int.ofNat 126809536834, Int.negSucc 193196874084, Int.negSucc 107595711314, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 196277278497, Int.ofNat 383608238685, Int.negSucc 401832584605, Int.ofNat 402240663937, Int.negSucc 426572372001, Int.ofNat 433472062333, Int.negSucc 456841459399, Int.ofNat 464169235535,
    Int.negSucc 474567834012, Int.ofNat 473226333790, Int.negSucc 453661264526, Int.ofNat 433537413289, Int.negSucc 365068260638, Int.ofNat 320391629271, Int.negSucc 190450540817, Int.ofNat 128435864931,
    Int.ofNat 55584797343, Int.negSucc 107110897779, Int.ofNat 304941412029, Int.negSucc 301061827871, Int.ofNat 441094009160, Int.negSucc 345643314891, Int.ofNat 356039518793, Int.negSucc 186369397310,
    Int.ofNat 52816680717, Int.ofNat 92535021041, Int.negSucc 283804790260, Int.ofNat 272408792067, Int.negSucc 372210356875, Int.ofNat 169966484968, Int.negSucc 99405709288, Int.negSucc 132072508059,
    Int.ofNat 269205995090, Int.negSucc 293299757245, Int.ofNat 300291055830, Int.negSucc 102140794709, Int.negSucc 40265105979, Int.ofNat 193323425661, Int.negSucc 244296025913, Int.ofNat 207620009058,
    Int.negSucc 33921642965, Int.ofNat 12646927370, Int.ofNat 109384981329, Int.negSucc 75624278152, Int.negSucc 61106841394, Int.negSucc 81173422174, Int.ofNat 30971559698, Int.negSucc 11858806163,
    Int.ofNat 172445935899, Int.ofNat 116794345287, Int.negSucc 185499415128, Int.negSucc 107595711314, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 180373243443, Int.negSucc 330808042482, Int.ofNat 351844397176, Int.negSucc 308003037350, Int.ofNat 322940383206, Int.negSucc 258130092276, Int.ofNat 268257765230, Int.negSucc 174624362793,
    Int.ofNat 181197563631, Int.negSucc 53111946561, Int.ofNat 59633297021, Int.ofNat 101167600409, Int.negSucc 86419748214, Int.ofNat 264388267912, Int.negSucc 227443950702, Int.ofNat 388858765048,
    Int.negSucc 314096972412, Int.ofNat 411191233018, Int.negSucc 293303085343, Int.ofNat 283437552747, Int.negSucc 144791145089, Int.ofNat 23175819510, Int.ofNat 77386566895, Int.negSucc 250981355858,
    Int.ofNat 240568058667, Int.negSucc 356682857122, Int.ofNat 209954665544, Int.negSucc 186263996453, Int.negSucc 15922680492, Int.ofNat 141161313096, Int.negSucc 242743534349, Int.ofNat 314792712927,
    Int.negSucc 233265600551, Int.ofNat 145788989174, Int.ofNat 12521145476, Int.negSucc 146189585051, Int.ofNat 214463418216, Int.negSucc 172406789398, Int.ofNat 167614899822, Int.ofNat 26188249684,
    Int.ofNat 3746399104, Int.ofNat 43704207284, Int.negSucc 87872301473, Int.negSucc 57932277285, Int.negSucc 93773735095, Int.ofNat 95003162877, Int.ofNat 24094925951, Int.ofNat 114467107212,
    Int.ofNat 95601303813, Int.negSucc 171381855789, Int.negSucc 103535495792, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 150594523956, Int.negSucc 219334755873, Int.ofNat 315578876353, Int.negSucc 243562175071, Int.ofNat 355675030468, Int.negSucc 286484592711, Int.ofNat 411499430898, Int.negSucc 335907812314,
    Int.ofNat 464501763708, Int.negSucc 371848970024, Int.ofNat 486947946633, Int.negSucc 367819557088, Int.ofNat 445792290273, Int.negSucc 297882000306, Int.ofNat 314981152951, Int.negSucc 151902162016,
    Int.ofNat 97291968933, Int.ofNat 43847976804, Int.negSucc 152091486124, Int.ofNat 214063773472, Int.negSucc 321802958202, Int.ofNat 252999215064, Int.negSucc 288750778828, Int.ofNat 90678213789,
    Int.negSucc 16640517383, Int.negSucc 217666956509, Int.ofNat 350115505672, Int.negSucc 464171880187, Int.ofNat 519361255533, Int.negSucc 414055751907, Int.ofNat 283009742201, Int.negSucc 40809785612,
    Int.negSucc 210710837326, Int.ofNat 375476631343, Int.negSucc 509225119362, Int.ofNat 494078437272, Int.negSucc 345224270969, Int.ofNat 274183193364, Int.ofNat 6689145827, Int.negSucc 46568832148,
    Int.ofNat 146425286041, Int.negSucc 270287193819, Int.ofNat 148836077330, Int.negSucc 261521800477, Int.ofNat 188725238699, Int.ofNat 22810404425, Int.ofNat 40920402246, Int.ofNat 140352415504,
    Int.negSucc 152349903626, Int.negSucc 95866199808, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_5_r3_e0_M : List (List Int) := c2_HH_5_r3_e0_p0 ++ c2_HH_5_r3_e0_p1 ++ c2_HH_5_r3_e0_p2 ++ c2_HH_5_r3_e0_p3 ++ c2_HH_5_r3_e0_p4 ++ c2_HH_5_r3_e0_p5 ++ c2_HH_5_r3_e0_p6
private def c2_HH_5_r3_e0 : List (List Int) × Nat := (c2_HH_5_r3_e0_M, 236484858290640210)
private def c2_HH_5_r3 : List (List (List Int) × Nat) := [c2_HH_5_r3_e0]

private def c2_HH_5_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x2624aa77af41ef07af5f 0x5bebe5385b8cc1edce64 true 0xdab7791d54d0a7fa981e3c6a002f702cbae55375c6c057063f065aea329b4f4d22800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c5cdecf60655edaa98600600aa867f33b0720487c94cd37abe5d9b5482175a46d680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097422d20ab484c223879d02e3df8b7e806ab25d6436c3e15b5aab6eaf3f87d037e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da124af6f937233c57293132767847a2a98239ad99e3d95dc9871746c153f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136526ae01008527a1074d3c94c0579c216bc43b72cee4e43c298bc60189e9c6ee100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091b7a4a2ef05b08ff753014864e8bcea68c47517bdea979c26ecebfa8cc2d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001473b081279f49e380c7b0da6671de1f1edcb3de13c2fcc4099d57b29926d8e0b8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c058015d5d4f5a7205be352e02dc66d32b10dccb18d2755bc2da39ddb6705200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd7319966f27b2644d8c89eb1bf9712e1ef91f2e2606bb8aef71fc2f8712d9e3a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274781648c1afe72e136ccfedcdc6da66d0914f454cee0acc351161522aaa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053e9380d3e92ffa51195c0acc02f5189e39ade6eb8be679d4706b43d60eb3c67b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea38e299437303c843ab8c4cb569457e59048e4124eaea95689ae42a1b08400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a375b7d6531b91b66a3422162955204c869fd0ecf56d2aa009df401fdc31df80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000edfc82b29ed397fbf9489ba9c3b1654bd8d0ac75e07b0579bccce3e21520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c901f801fd22c9676f29e828c7970557e238ed64265bbe2a08d1d895707e71000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d2ee153d3bc27a8bc53cc6974173cbdcae4a37132e93ac1efd878088478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b78eaa4aff3c2f8e4f79bbc79dfbe5da7d000eca0e6f2299ef684ee695a0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118be5f8823e5864211a2631af1d9c6220a9fa912179fd3132f1164c41c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ceed3b70be08fb58f328feeeb1d1f91ddba3d830023f20320d0220ef28600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e494d57a76932eaf1e962eeb230e0d2f19ced08e5425ee70bf4a14518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0400801acfc031b8d0f13d8c27127f7d6ddb7a1ed13d867bb561b0cb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ac0b9ba6afd97548a366f4e45ef1fedb2caa67ae0f74725f9c81c9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f77c91f26f305ac66fcd78fd4c8096a28debb139decb292364b6f0e340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000869f4214845e1f2e90f834e21e0e3419a9bb7224a4211210417a594000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac0b9a3c26d3fccbdaafc82177e96a99519d094d786ad1c39c4fe9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098fb8bdfbf43763899e08f74ceb9f031db99e63061efba0c748b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e9a4bc31c59fa0d86b4dc13bc3e636276775b5fb60709a9554b14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086453c9dced9239a85b08fad41e23901d2761e1829528a543c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097623e36f71546a59e6cced6b9a0ad8cddb5a5f6f0d8c97d474a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b6a6d7f52584a32b6131dac3d63751e15a3ccfc66dc62c96c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eff1e6481f6be19cf81439071232dce68d2b4c74cd4e8dca9f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003050b6aeb584885221c7167a69214642fc0c419efc9dfd36c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148fd8d4326fb98425b7e07020ad9f712da22040aabe8708980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c3b88c53eec3d0d617aadafa5a2308025ed0cb9ec9b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000538eba4b800f488f48feec90ce72dfb026c668464467b2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000636c4537d30504ee2c658e41dad656c55b83db9b73ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010509c9f4e6b8559d5a2089d267102baec63b468e316f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017bd4c1bbeb5f8c6d679c6b1ef326dadafc63370dbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002682c9ababec3bcbea34e6c4e67f89c8cbcadf1132500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043a42b94431904491364aa99e2cbf6ca6fb044564000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000430ca2b6d504db555190f9b83aee6872cad794fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008bfbc70e3cd02ed92b80cd7f62b25760021cb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000534594d94e5c748aafa3f562260bad1c47bdee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca75b642833a7753091412895db27001eaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046649c4a4b039ea2208911ba26fa7f1f8bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c16bc2cd7cf7bdc55e4e425a820d35e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025d924363f55569cddb8fcad890bbc1b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007046cb5bbc0e11b8e1e1ffebc5d567800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba6aeb9892726a63e2dafcfdce047000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f6ba78bcfacc46de5a1afdfe14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b142db8d84895b9761252faaac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bd279dd283128a4c385dd1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c7c3cba34907f60e8ce40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d44d5e9015509ddc8d7 0x6fe2926c76fdac27f31dc02236c89c488589ff7d5cb7529e6a0e72b11ff1b83ed78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bfd910fb7e46dc9ab9ee759189272dfa9273914fe4c3a3345e36cc49989639e82e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad3a81b3364753c54a172e71f1be7f3e42b2c5d44f6e4cfd72baf525c684b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee86dafc0028c34664d6704919b44227cc0b19d6dca77d5526eb888f9858c6a9a900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036db4f5c85128d514b135921d5ecb0b96934111a1be66fb6666b50cdc1879b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001567d2ae23fdc8854915f13b1aed92fb6ccab2ff228581de2dc80cf53263f30f6d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011f4df58e2bc564f38d298cb67783541d3509fc60469f94e143dc142d768e7f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112de9e6a12689bd04843784e87cc88e6ae20b71a42594600af13595cbf4530776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240a1b32cab54c2829b058e55ebfabb5a9bb8530bce6dd3ed0ca0b4ad65f35c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089f8e648b144af60b36522ab86423a801a0056668a2ce06892d53c833af31ba4f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025052fa427394e6f8e1be718dacd641b046e3f6f558e975318b07f6325e26e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e84edf27ed1ad4544b687d636c72f464ee1338567a7cf1248e5e80958d6aa48400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016893eeec3954a0dc5e9fc7c20bb748f4daafdab1f2ccafa57ee38d8c7aef80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0fa9ba2d9063d4b1a0b9314b813d005a724dbcd396f974c7f30ba3d5843f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e0df7a236fe4cc42fb0ca26565cd424c9fc54d56449b345b6d526d2eafe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eb9ddcee766d25488af5789960d3fe0fc4e586d5ed35c33c39d7db5020a7540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026614ef1b40f918b7dcb186f9e79067614c88f246f2148922b7623b454280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fec83e2ab567cbf874f97216dc57dda0e41529c050565414b368c4b9991a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007675ff940c8b6a9ae5b8ac4ae7728985699d6c0b70e3b3feb6d6d9fbfa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000657cd20160575cb0912fa90d64247aa0b63826f362d87116826c45b6fab8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010cb57b336175273608124d76448d2bbee5fe325f14e5ec155257911300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ca76b1b4a8a7c814e3b2ed7ae84ec407af92c626c0abc37b02e17ee400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c968f6b8168a1d9022ca5c0ae20bc056cc66e61e259b12a3039d6eb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000779a13343ea30d9d2eb03b4bdf7da033320ddfefa3ebe91d3099c251000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002511f04652830f80dc96bbd49a5a4fedeec0fffa3dbe4c170dc91600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a33989177a4b8fa5518040001604085e829e1f65ed15ce5feb45e700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024fe349f172ff4c61a11709bde97f207c47795798907129c313370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035a427c806c54e389bdb95c55cac80bd76f2e623619ee52d054df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9651535479c646b37349499b887b215a37450d1a08166a3c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019285d9baa19774221272de90e1dda4893d41da95ab026a6652e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112692b4b840f9d150ff33df5a0a68a64dc077e53ac9844da4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000947625e946174203c8b6a34b3c581d8ea43f2d6efbad2d1628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fac5a4819b9b59286e704405d1058e3a65831cb1210b2e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002acc50a9750078cc7bccb04adaca151584ce2a9314ada1cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd70f18642c8a2db8208c8bfdf30dc30e641aa681fc26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098c46f78619d5020ec149deeebd6652fb57e2ec58b5a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c952e63ca0690b73c93f238bdf89dc82f38206106ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019fe7806b914395de0712243ca981e08fb94cb9f75e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029a0a84f2812785220e555b26b13b3cd0e339683390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e1d0a9d3e11c55339fce4cd743da26bce55c46bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000657c3d6b7e385daf6d8ec39732e3dbd46526537800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e24b8ff1e7600ef01ce60d94b9b232a45e66760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0974332419376c94fa2c660b64f7bf03ab98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050a0129dd80137bc2680d216b55f4a912c288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d158b3373aa402d96fbf78563d7f4a5878000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036ea4670fcd24730a103432f2973ac31040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009de06828ab2d8b62bd00695a858c6a0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b79bcb2dfd668c47ca601e1d094f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044673b5633d9adfea09407df7410e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f8852e0b07381147706c2369100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e957922b058c3d161b3d5fc05800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d88b7f41d33daf0befa2e7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011226a3d77bae0835b898d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571246d2394ed2777c5 0xf7acd1b52cda7e41d8a15b6bfb14635bc57671b387a04da033cb98fa398a8d6ead1802c6da4bb56b9500a9c17797f78a75794116f7 0x74b1696610add98cedb171904557c24167152e062ad0d001ecb2b1491f257ee04d6948a93cbb7ce29f4c1008e53c9e09a1225fdd9d,
  BSMonomPM.mk 56 0x207b86e77bcca9d6777b 0x46bbbedf6f901874df0a true 0xffe41a2cbb45a9f277b523710d06f6638e2d95bf1d147b28636c4ae766ec110befc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a71a4b692a07303b28e4cd4fb656e6123ccef5a8d29b9423cc7ffe7ef3105a372d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000374a3d3dcf285b089717320f661af42db18a6eb6f8d7cae0d9094766a83ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f7ad008de3c6c896bebc46f1991e3d60afd353267daff2f9647d1eee0f9fe2a977000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002625ab60f0d4f7ae5374f6ae8fb9e5bc9b13a5ccb3b65820f71ec207ff7aabd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b58c8302679bcc3ee90ea1c917063c7bbf62a777f2c1bccaae4f249e7341a1c694000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007960bd49723109348f04fcd1cdc4a33aa3ef3942b4e964946515defd7bbc44f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002151014dcdd82d82f059b8f1f3e2b6e546372b2cf4535277b3869bd5db76c966caa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b04157f368f86b9aaaf1c41bb954d0f170dd65a91a527c9ac0a545a5e74f24800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffe2beb13d333a03c4636a5e087d2494e07f1064efd22600c48c40ee6f386a5f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008eb2bd6dc098061f7c2699e181f766ca5e4b123d990bd0f4258cd2a8cadc14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000526282acbb651cf6723f707fbabecd8d58dc7057af4ce9ed9817db35c05c83be8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480ea1b13d44108797c01a6ea70641c35ad7545cd4444cda03d6aafb34e0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ad54981a81a53f145b2cdfba40af5954ee9209c82520bf4bf32ddd0051ea200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000185daca20beb629c6fe2150515c797b19e8ac26fee7f9f33a5b1acea0a7ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000316319e054721be0554cc3c133a6830d24cbaa0bf1443a71e70322a73a4a1c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ca6edb82d7a6ec2d4f60dd8792fb7e960d54478dbcf7d646f35718a501000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061a524d0dccb6ea2df3d75130affa5a9175b20efc9f6e676ea988fac7832400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010041e65708c2f4c253caed19c807f29fd92e71d8c342dfe3fe86b4849a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009312b17b62826da3058b19b98ed02c7a26e6cc30770acd6433239d90bad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210822b3c8092421e0b71b42d4a833fb3d563c6d79b651d4dab4d04310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab12d92c6978c23e6d5e1c90b3d8e00c956d53eec9ed3a4c826dc6bc7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033ba0c0f642fc9d2fafedcdf302d813be093fa0c4fb45cd9b169f034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b27ae76b6e0433975444d4f4ac848c3d66da3f77a564aedf994e7ae800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e4cf422a36e362e00ab176856a873f63eac8ee20b20d74c08dd4180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e659237415502b790f3cba605be3998c942569f899799432638a680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a3599299018cbef5d0bf11ebb981c5e0ae9837634d1cbd28dc14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dd06e3761913f9a76ddcf7d18718ac39a1a01563a0bd5af5bcf0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a654fc74939751bdc434ae2c0308e700be8a2382627162b5b500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b3d7a9c21860e371c02f20cf8e27bec5cf3e48c4cc0a5057e4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181a39f0f821899fb1165dba68d3e21244d09d227dc338c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096b90b41d6e36ce0b46fd44bd37ce7b4d116294a79e22a084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aac12c602ddd0627d0d3766ac1a7fa43e1fe4446204abb10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a6cd2399d5d14b86317109798f22e174571e958d42091c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a88315d27413fc06d3554c26da1e5399cef858b34dbb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087784c5d74de4ca2d853232613ef4708e8c4356ea70b48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5edcb371608f2fcc68b94ba15cf783e5e554dc8040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157a46617a8164a240a56364e66292e9bbe409ee6b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b09e4bbd2e3ab86fbabe702afcacfb08b6ba60cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a6721a8aa4e9374ff98ca6b3d15843cf93868fc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000719eadec29365b8731da5f32249034e1b8367ac8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037dc936997cfb5f38e8dc804c3b3e91d104de380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcf40e7a9226b230675c2b1e1f9f7afb16e78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b71ba29344794259feaf9766abad2ae5958000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d59183415dcfab6293dc1ab287fe88e3b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000225cac7a26f2e2a42a810f9b3816a67f94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000992848baee6c59401c81430d3e4bfe840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9a5a8c42a825f8a88a840a08966638000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003efffd3143d8953ba135534c4d0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f3bd8f87b819af55501a59fa7c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cba50d0fdd4b706d238408a5d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043ab2aab043d0a47b9f9de480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd970004e7885a414e91c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff4a0a9dd1e2e082f1e 0x1fde91de5eddd5386a728c34405ad5492ff34a472501026afbb11c9dd63538d873b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f9dd4b017810bd40c0ee7b9d162464eaa34edf45bd1af5607ebac2dc2b114e2cea4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b27e3a6b0a0c3679120ae7090dc450d634ca3fd655b91ccc4c8546c44349e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145fe601ab998d6ebac535b6d24fa953e42dd0e3a41bc3326bd551b10ec340d767c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e215634c9b513e525b7d7c3252e99264c753bb64babd8bbd2e08d37c1bdae5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000281cfd574e67e695499832124dadfab7dc3abc20cedd542746905e15004b32293b1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c786912cdf1ee9f29cbf8d2d02e9685e86cdf43db8eb0a19ffe2fba0de069800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002889745795ad1130f7fb8c27afde62590b5d0b9c49e459e6e7ee6f8614649190a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009eda1a81936c12cc1bb95b693af067e1b93debed4bb22f9c416fabc851468620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000185b4bbe733cbfb87332cabf1688066bd57e3948e17b4cdcf57cb390b5f001c3dac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9324082bd196286dc575382f94213a78b1bc0fa6ceabb8bda3dbe2d0d4648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000981a20f63ee003308c530edf2806bbf17440a04e5b5c989d22ed16e6e9b8a41440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b044697e0b57218bdfe010acd739e46d88886010adf81681de9fd33b4fcfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028e29b77aedd67df04a785a3d77c10af6e9d15f37da783141e7aff9d8985d13c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be79ddf6847cb130579b8ad0c0aa94811313f20c4474cf26a05e0a4f55bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e2867a947a5a6da3402cef7dadc736b01d04302fa7bbf2b1391c354978593600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6247f60a723843484db60e12e084c573554fdefb46b2dd0c5ab832422640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011fae359ae6cbb7e6c78fe3843f52151fdfa8f842325c7d048989c90957e0980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028040f4cdfa990c9d2b2f2bf29294aa58429aba9658ebdfa34d161b36ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef74e2e422d12d0aa72700706a9391aec861cc8fed98bb21db5645a6bd6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f51f390d22f46ed3d923a7b73a20e68ce27cf55967b57df402c6070e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028edc84a56a76a500caa719c8661f4c809f6a41fe1e144155813007254a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaf9f57637403b829ce84f5045b566147af713040eb40fa26b2eb6d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029ff5921d2ae4e5ff5c8b155d35894dfd2d71c7cbe482d2af35908f6d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea7fc86acba4aa55c8bcefeb7e1cd71ff930f7a6811030b139a7e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021b7ccb24be07dfe0b25a6248fc4b17ea8894609b79ffe91a3ca3077000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f88d9880502bcf07623c01997d873d30aa0f1a1f321983347407f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015473d6df026744cbea9154176346e367a6ebc72111223422b4df900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccf58c31f1d1b368fcccf3f57ca7f82d25b36a768521dd51ad64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a924f22ee5f7776705c642b41494ad3283a5fae1b73aebc3164b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083e4bc8ed17fba444944c1efd3ada0b73c62e40b084ba7b8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000421131385e825dcaff302c2d4ce69f29343e9105c98628236fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000423523fab7022c422fec0868a3408f852788f6d612eae12040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001432776b9c51fd6d56116acbd26105f1d7863cae54f2cd8dc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d1e40368760c5968c1eee82c87c6fcf3ad4d0ad488b860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cb4d8c6dc593f1ad223380a8dec05508ad17f62de6bfe4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c25c3519845865519dd1ae60c543c891af114fa27ae800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df7e7dfd0a0b42307d192b86664eb1c03b99a70d6f3600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c601bf350f0ee8d482a7396d43cd63ab6faad3bf5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eb21e3728b3a45eee8cf3c8153399857f51c0ad6340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d69eb495a44e142179d0d5fca3cf0fce6cca170c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b326f6a781e5d848c9a53b6c78b72c19aaaea380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099408e5928c777fdabe74aa7825082a9e85264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000396ffb6f8d5b95f5393bd5b5b2ae0f7321efa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d399774975964879a5880dd0ccc8c0b1c9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d61e08c348949680c0a900f1f015308d9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c079ecde85ea9116069ce4879489420180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017174e112704c9b60c48bcb8ce132051400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a23a7b9c480be0940075820fd87988000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e8bbfe3128ee27026bd424243b7b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f5da08518ca6a06fbd7f210a6bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104ed56b0967ac8965f5314f0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401485e7d7876c9fcb2767bb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b59a6dd8bb47fd55fdecea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000378b4026153514335705 0x10a75656734322da0883dc0205aa56b1cd1b70beb050028af53d46ee6e3ec613555bb67405b0fdcaaf61d142acc68cee8c0255d4a60 0x23ecf75c9a9711f42988e7892c1347af8cf3cbfc171b6a80ec69c3d382d3506dd43a8a019609aae0125e7983a4c447a1577ba81ad9f,
  BSMonomPM.mk 56 0x1beaec57db628835f37f 0x3976ad7bfa40f07c50e1 true 0x8cecd8f2286ed50f68800a327358788e753b8caebcda30a34e70a14ccf73caf1c280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c23a4a9ce2bc75ef73e898d7361cff2431dbd7054a8952063478ea328dedf740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001173d9ae9501dfb82162d1dafd197998c0e385ddefaf2b5b55dcc3621ae06a05a4d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084eca1e55543e571b832856a704fd24a7ec84d9f1540f03f87372d807a8d4b856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058c15ad60d63ada1fd40b7e309f1308e50e6662762fe3c6b250366d6f8e7900ccfe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bdc7592944983adb9b2d74dc9150aabf4a6bee601ba94e01b6bc0921d94f803c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad600b59d5f1642ed628dab57dddc370a35e99cbc8f2772eee28091f1dc115a374000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000592a8e6138f77e14257357908e680447b2d7483e4fa03a9d4bf8c2cb998be0d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adcb789616512ad45aec6a0fbee969b898da0df93e331a6d3bd166c5a120af5b0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d46f1cbabf0c2446b5a1fc6b2e10665c0c99d6cbe3f72aa140800014fbbfb3b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000678e74f7de2e51354cdd966529bc74bd9d7a5c542a7722b0e8a46cf421ba7437180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a2df8ce941a7223b1adcbdaf93c20d2b28ba209f4ab5d6272307407c2307f820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002812342ba22430d34b818fd656bbff19bd6cd39bee9d91f4fc78135ade8425d45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a5281466e031af5c3799591007cf807e638ca920366d9568c485fbd8d4c2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aacf7525c536b49955b02dcc2aa7171e4b83745a3be645a8bcdefa45d1973670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a40211d2695a4c29a6783a9c3824ea43d971b31c6fd2a7ab142c03bfb8c880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a3bb4d040e8fa5e875e731fe4c3f5652e3922ee093ada19c2f32bef9072af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157c9ca1f54adeb324a97fa09f6a5e805a5579adf783fd0b82bfc9c3575fa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b93ed1f2f329aa7884c530ea071944817bfeedf391ff8f3a0ea97522d6900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000339346f188cc8f3be2c968bfbb7ee9ddd457ce7eb697d1073b02c54ac952000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007db9eedce2c0313e370a3a7a855610098006e92d7b79f7c6193abf1bc8b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ddf320cc80bca86076482e7dc0cf7ebf01ce82135c48a6f9c538d2e060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a47e5a9d6e1ab3d0fa25850a26c082229273ea22605dfb66afa3ae15520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a6b6e20075338aa3d2d24fc7a45ceb7127a2811d43a9b29b7c1356c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a705de96f588211bfec6a5b6b3bd0340a46505b517fd7e0d98dcce6240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fe885867d57452cef7c5c7f1affc857ba88836ec34e006b39879aa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084a6a74930a93118ac54ab1e1c8e1439032ccbc06d54d79962b6d52000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b8b9548f038c14d46800e790f3c8f9fbdeed2c80d2cc824574d070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052c9b9baf1f964579071147a6321821da749e3ad9bf6fc259f67d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053a6cdaf83c97bbb1e66d4d6cfdc9726ffb749f530c12d10c67c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028abe2431e0cf8730b2e236eefb0ee25cdde10d37ca822908afc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb73ff65092bf28af77242ca86887976b03b5fb44d26a50018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb5e449c06c052d89ffcdcafd1d94f7e54671bc0df9daba8c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d40cfe4c36ed1ea442be6d329eee267da2ee4b2b1cea996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0b3732c76cfa63ec52c628ea5c976ee1635e6dc22e446a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063592e93c1304a9d1b1841645c2542eff43e35c0a17817c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e445fb2f3e4bc46d5ec50c5b2ad931a8dc5960ebda36e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001969ce99ba46f52662263dae4315ac567ee189300b42c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033dba7d5bdcfca0df827a324c3b43027111f58a8f03400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f84501af1af34978fbad6e583dfe1d92df6bd267100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072329cacd5304320b8caca50fcf448261f2bb2a98a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba52a96f52955c8294803a4bf1c51b7e01bb766840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbef45fda2e07799ebe25bbb77adfdc7b770d940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d9cfd1d4215e05580a046e8d61812cc2f7d2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e29c4cae163c0b999173e0e6edc1ec3ecdbc2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a2079adf10f5fcb6298e1aa3ed626109440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c34309a4f7046a750629f1b8b35346c4ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012896fb7d7e671bce7185f991c14aa5d880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007370e22e066f287a2252349a3d66a03e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008cc57b2a04d09e57d58c55071324470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ad067f4e82c4604cecdea2425e880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000239796477cc01c1bbb150fad79100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008010b444c13a10467ca7511ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d58d273dfbf29d6cbb0be6300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cafdbe733d68846e75182000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bb83a2a6ad1949ba271 0x46766c7914376a87b440051939ac3c473a9dc6575e6d1851a73850a667b9e578e140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020f26e56eadd1bf1d8c7a07389d7f646f92edcc9f8b88737bc9b5ab11fdff2b0b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dab92288d1a6fb6c56bdd60f13b7c670e49d125aa3d3a6dcff05a32f760c8e14fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001624f54b00287284c47e34f0d1313036e4d5a725561fa787d0670cb2b79325f30c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088993f3eb5856acd6c6974bb88b7f4e8af38a8ec292d8f36360a1c918eae0438c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044d7990d9408d700d122c79581ed9a317d4e38aebcc3da5f29fc4130dc7eac2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba99ca2fb169e63c8622fb1ef8d7f56587072b4dfb82d8851c504e4a8d0cf254ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062004e6e95bfaea3a69dd221a5b48848205f2e6adfe23b19f1e8c2d7c9565db30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e3f763a4b157d26c3bd8176e0d5a239445d2f5b5c51f24925a282a6760d668ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e145b08d28b90a41ce7333f681462391bce4d7be08281f56d9da1dca858f98580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043b4d333596f3c67503dc8f65ebb451891197a82ac00228cbca09fb649bf65e9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026f766e70f93460d91802a5f1fe768dda769bca6a0058c0e6b92a3af66e171f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159bc8d215071d563bc2498ab8b15455061cff077f4af44a727fbc72f890859b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d15d47c781f935e6b0479573f631fcfba36b06e697eea198bc8fb373e1cb2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dac8034db8451523ebbd3482609a5ee8a2c26f43ca6efa044b3603a8852ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031adf14ef637292da362482a22c52587f30ab35659e743db5732b0af39a61d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb79fb915277106e1595264c4cdd5cb057822430cec6baf57f2ae56b3913d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a02f19006dba0bb5238bba9266a780a86cb87b0058c1f67f61d3dc34a2d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018e6cd71b3760407489b9a8d0b12541076c713175e4db3b6834af8c5f1c140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011fcb7b4777ab5cbf47b48b57971f20fe1e2efb6f0b1d7713f5e9efdd05400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252213949661c01c8e8ccbec411a47373668f77807d9cff83cd7a44321b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb06bb8329021598858bae5928f9b12558822d6839fbd168abb4957cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002abf86dee9318f484058b178d7408c94755acc77cf44d42959cbf2335000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000237ad2beed3f5b3f90bfe0d017f5cc8e34c420b8c129dd39dc061344900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000265bcfa65775d31b6783eeb588f9456e5696abd3901ab41bb9095b810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000225851b8dbe08424535cb312f9eddde2cd46d7d5a0311145b7624ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afecc20eeb14e27f251f6c087b4a3991517ac42f576fd8873b259e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a2d4577d35794d9be77f6eab037823a2e71721124b4b9e9df64c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef2804d840c75e5c0b35b333a95228681776d9f2a15fa011e3a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbfe1290ce298ec6b47a70222e761187631301daed417acfd17800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006837146492f87cfb7c9942bceb395635f397d3ebfb9af71c082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000779c44ac0f5a25fd097f7057ab5182290732490ceebacaa7ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a6443603feb1018be949301132383e2ebdeac1a21aefd84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c9d2aee640b2ad2412108563a922e4cb8e1fc4b9f4092d280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098562db8a08a0f12e217c7c2a94e701756089e933c37d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfa29b7a9eeee99ef21e2c3bc9a2b0a4c00c91cf59e0be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f7ef710f0e55b086395c4b052bca00bcd25c4d6ff6008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e8a417af17c09b8a8b8aa7fb061df2c32ce982232c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fb85c8ed2e126b2a7d20e2ee9897ec0dee17e97864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e668bfc66959922d0264b172ebb64b9a1810cb51c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000981afcab70f32e79cb7037dfd02cc1a6d2bda912c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fdb2db3f263e75374d1d1805e1f7845ec39eb71000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6d8dff1200c84b910b154fe7505aa0005cfc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b991dea41b6efa8463e0ca7ba499f91f4da600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbcda93ae5497c60ef65d2a914abaafcf348000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001626cfe8cba3bc538a23339cc67aaeccc36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009dfa708f982c76de4361e272e98e72428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db0a0713d07734343e986385d6b77ebe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b36783816cbde3275b84d6924c1f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d60e96f00b306a992c70f329ca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a1135a40f0328e03557cbc6c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4b943af750871d0a2eb2446d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024de20badcbcf59b0ea396a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c220414ec51c059c49583c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c6b379db7c49addbc7 0x9f035f44389b7a457d0c26a3a556b76438d7f567b97b9036d72c7134ddfffb148a37b857b704973f0b212f48d9174c42a3c80769a3 0x497c13f35fdfc5982742dee2cbee2654a92f06f397ed0b2bd08a7b47e167a02409ab100b19f82dea68f8d4983103ce62913cb88bb3,
  BSMonomPM.mk 56 0x16412135be29169093b1 0x2e751d28cf3697cdf6f9 true 0x263636803973fa718a8374c818515dfd519c42a752f92cf7405e2c8afdb8e95431000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000570c16ae4e710c4c489fc5d3356f3f483478a67cbcb2fc0cd63407672239a569e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8a8e5a78bae4038f5a02d67f1d39f6f6ddddafb27081f5efdc38e38d8584978d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcb30cf2bf80e09b90574d246c26e9a0844d0e87399db15c24a9611a07a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045c4bef62ce28ef4d3b0c6fd33f3c12f3b64efd298624f820efb609026b1484db400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c57b2a46fdd6a9380af65ca37b35eae341f07e09ca13c28847bd82a937ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec4c8c7cde5ae36165e7060bb66ffceba9c8caf43fb2c0a37d980595b2c6b8224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094f91a2350167f9baca03f88019f727f74427b2c5027c6ec0b5e6467995260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034a1ef610eb4b448e3e65f72807f1f3dc40be0ff5359d1f23b49cfb90954e23f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012bad32d8b008655d6e3b69720a52621fed33510e644e271e96109a47d16900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c26fe782f9958445dfc28123ed5bb43191530067b0d8856c657f8eec6b9dcb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001341cf272285a495cd698c026dac9d15ff66eafe497e4069109a2cb02195400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c1f155eb0ee1452616441921a7d151c8be9ec10118df4b75ba48ac9e9c6e4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb77b51d6e389096ff534241b8220858cee5084cd3c9f1936bbb0cf34680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016fa14d96759b2782ebefac70c02c74d0975141b396bf4d8afd9d448a90e93300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b511f7afef5e88780f6ab98c22cb4d86acb6fb177f9cdcef0ba2b534800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a06f59c998f1840060e9f4a4bd703fc790664d9432edbf9afedb829abf6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d7dca9087533219587896e7e35ba0ac2b673639f6d9f7fa05d42db96000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d0158cd983e5f7ca9fd55d64762c15ef93bd5a337ecac75397e4f958cfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cedc39b1bc398fc3423756c3f3259d007b7632fbd49e85e5306961d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e1694e17372fdc3a9ba523ff78fc81b57c754b95a8d9f2a4b2229550100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008941500921abfd4161b35f379a1fdd6dca0657b8ee1c70208cdcb8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1e4238f7301a0624f4191b5147636800fcf0ee0bb052fabbcc2103cf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e79e1a447281dc7a8f601ac7288e7179db1ee7b567ae1fbb4aec9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c979da15627426c3971f58da23dfcf87d1cb26564f32491e6d48c54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001292b34fe579963e5539ca5c714ab06927047534c1f4835da8236000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c5dc49618bb47862b99f9d71487c8ae7e15c01944078c243b53970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124d314b9d88d1d53c95c1b7d9791397c7762fcef6ccf8b0ee740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b11cff98ea848c51f7c5c84fe983029a3ed7261ef2918c763750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000def19e5200816dd0ee95587507d5c51daa7995ad06689db84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001955c8e94402f3120eb989073dfd7c7537cdcb714b607f38c6a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008371503372e28b702130da73fb1f2f246bc33892ff2e53ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000883a8876b98a42bbf2e50f82952ef0df726c0ac862a5420100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003beaa4d90549626c1dc5e642fb1819433ee9c12e6be7560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002398b528579abd6ef123c5747df30100ae7876b409d3f660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014fef836e45f6dddaa744856259e09384420961add780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007257274c10f4186cc0538b084a6744fc1d2b98b3917800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000598878174605ba95d9ebdbe3a06a8d2c5fba9bfd7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001155c5ef5ae3c8d723ffd444bb32d6881ca3720588700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d7bc80e7864affd69cd254fcae7f2a9d4526f640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001efe9df54e31867c5b2a522279776a88119db404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000297658fa927864ccf648cce2a8ada2303d431a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000277a619bdff5ed2a98f01e0ef2a724e9cd47960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043922fbda43968c7d1e87cce018b48214ea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022202962a17a6f462659fbc94093314e42d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048d68be662beeab3c73694a509e0863300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a8ea9ccfae341c3f4632817364972da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f499f097381cd1bc46aea71b6b9d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d029dba9f5b6f16ccfb2fe8e2f3100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000faf0786a16a3e19eaa07ef7b5ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e01259db07d856fa61e0f5bf3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e23a2a8e7af1b4ec76fdc3d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b129407414718b8c1c046c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1a09f9e408c8ff4ddb 0x148286f95789f33f4b1fce3bbc469d43549b5b4d4fb0eff31bf41eed3e0cf0b156a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f37058650eff8cf77f2e6b7ef81646f21ffa58801b407696728eb905518551ba6d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033b1fc8f06106ef34d7b6d4ba6a61b3205095e320c39383479b0823bf862faf83240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000706a5d90af2e22925cfdfd20d4239ad0fe894f54f01162c5045718649cfd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fbd270fa1f00746b5232e01c96c1c94371744e388514ccb90b67c864d6626491800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b6f24479ae343122634a61a37df8eea7ebaababbbafdd07b6f2a32b255b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444e1a9fa50c07041c74a1f3209a9adb33fc11d23883b98ba1df4fea2252a948680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8c75c5a075a20a6ecf685e9a6b17cb8569a4e70cf766ea49cdb4c2255c980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024643f85ef7b9df1979e602473e95f407c00bbbb5c0a6970890046aab871c45210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146d29b0a4a839c839fd5a0d6daf72d5484cbae65dc4fc49c9a7123e53fca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf5e104fd2ec769e8f7829281793416d077e6a4ccc07512fd8337cd239872a1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fefba33aa09a5bf7a8421638d9a985e9065c321a1274bab8fbe1357bc470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033dc908dc61a50c850947e6ce8d1e30dada379cd1370a8ab66139ee3e8a77ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ba1732dc35d3c322ff5c7de91ea9c6ee12687731fafecf7ff9f0e2852800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096f6395ba6348c4467de5f17171d2c31539a83532ceb9637a19cb8a9e2ad0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027fbfb40643c0958cdbe3d2c0dc9545185f06f278e0b0af1e1790f64ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148075a276e00fc6f1434fc5a763d69dc2f948a15de9e255e498c080b83e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090cd85fdeaf25aa027cf8d6d44b8418537992da13fdb14273056ae2440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e5d085fd2780c0d054f114832cb54ea8218fc2f321baa91e16389bf6c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017bad659635f7b82099bfc7fbea102d6efb00473555bf86eae4a1b9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b3ff41fb7d8d9b9ff7143c2196e8dd6f441f3e5af69372924db7b6c8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e2a56c2cbb6f7a6e25845c4e2138d229353328a86e3a447362bfe2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b027cd7c9e64496b5a3faf3a73a68718cea5772cd427928865d45f1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043d308f0e49ea55c073d3034fd4d574a92efbf0ec45f46f6ffde44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218df623110741ed80473285952aa53f6ef757d2f93d42f6491968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c2f709ee8a1be968334c6743d61d1bd9a1da1bf660e3fc4944e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149b7fdfc664b6a1c9794b94d87e426febce4cd99e4d8c42c913c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041f45fc85797172a853c8b9f66df20781641067d78efda2cda800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f7a0fea00c9b0d73269261b766c540c456480655e2520283de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c2fbeb395c3aaf590d5bc1da304380a162bd47d03ed3672e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c974b8f379b319c8f2ac4b1594d3e4775d226fdcc698d63c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016eac24153e85f54e96245d0fa8419b2dfbccc9fb8abdf10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011fa176060bde83460f35ba630132cea8e6515fd029e24c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092b1c0c3a1fa5977e237dabb923babc3a8a5c36104442000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041ff022552c4bee7d2e3eaf82d2a21af22ca1c7670fe280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce7f72a03a8f8f8a770f7d4e7c2a8a69b7826d061e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8b06d150f9702204639b3edef63e8104f558307c48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a604bf73fa0a0c6969ad2d0841c1bf668a3965d0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182014c37964c6510c2c48f86ac540387741de0b0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c5aaf2161e4e73faa0a8440119957044492d420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024973bd5f5e1ec1396af6e71e00964db8eec0f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037802e578043e6e9a8c094bc470e7ee51ef50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026ac124fd8c74a1eb0a4693b797d313ca59100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a3a74b0b851cf57a1179005fd22017dbf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001adea9121dcf16bc67613c8b4bcbbc01bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0713845cce6a8437cf59a740fde98c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4489616a3a411ee8627917354de208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e10c144f025c36b86ebcb32368f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002817b413e6d0c6834e445d369dd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006652542a9b923cad57489c1c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c41d3b8c91f34414fd3b654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058c0b8ef88ed0bb70c191800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241dd3c75cc29133b915 0x2bc6c88d32451444b2069db4fe98080f0234d9dee63d4a4dfbc3c1eec94a5140a019789dd47144e2e14b6b84427540d4d34acf0517 0x157937719f983b67a0611a7eecdebc67d9f16ca30caa6ffa68236269a7aa664813a96680479d5f607940acfbb5de429e5deed6a66d
]

private theorem c2_HH_5_hne :
    (bsSlice 20 4 raw_sep_bpH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_HH_5_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 20 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_5_r0) = true := by decide +kernel

private theorem c2_HH_5_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (20 + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_5_r1) = true := by decide +kernel

private theorem c2_HH_5_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (20 + 2) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_5_r2) = true := by decide +kernel

private theorem c2_HH_5_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((20 + 2) + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_5_r3) = true := by decide +kernel

private theorem c2_HH_5_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 20 4 raw_sep_bpH_cH_2a_uvs) c2_HH_5_pms = true := by decide +kernel

private theorem c2_HH_5_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 179764769266565546 = true := by decide +kernel

private theorem c2_HH_5_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 19573304482307947 = true := by decide +kernel

private theorem c2_HH_5_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 624726496061427 = true := by decide +kernel

private theorem c2_HH_5_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 8382165935214 = true := by decide +kernel

private theorem c2_HH_5_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 924619787468 = true := by decide +kernel

private theorem c2_HH_5_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 341740148027 = true := by decide +kernel

private theorem c2_HH_5_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 308337532730 = true := by decide +kernel

private theorem c2_HH_5_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 213850271801 = true := by decide +kernel

private theorem c2_HH_5_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 121937764302 = true := by decide +kernel

private theorem c2_HH_5_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5.1 24751992251 = true := by decide +kernel

private theorem c2_HH_5_hj :
    bsCheckConv80JoinFast c2_HH_5_pms ((c2_HH_5_r0 ++ c2_HH_5_r1) ++ (c2_HH_5_r2 ++ c2_HH_5_r3)) st_HH_ccc5 (179764769266565546 + 19573304482307947) (624726496061427 + 8382165935214) (924619787468 + 341740148027) (308337532730 + 213850271801) (121937764302 + 24751992251) = true := by decide +kernel

theorem cert_HH_ccc5 :
    bTube2DEq (fStageC2Chunk false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_HH_ccc5 = true :=
  cert_fStageC2Chunk_v10 false 20 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a
    c2_HH_5_r0 c2_HH_5_r1 c2_HH_5_r2 c2_HH_5_r3 c2_HH_5_pms st_HH_ccc5 179764769266565546 19573304482307947 624726496061427 8382165935214 924619787468 341740148027 308337532730 213850271801 121937764302 24751992251
    eq_pURev_bpH_cH_2a c2_HH_5_hne c2_HH_5_hp0 c2_HH_5_hp1 c2_HH_5_hp2 c2_HH_5_hp3 c2_HH_5_hpm c2_HH_5_hs0 c2_HH_5_hs1 c2_HH_5_hs2 c2_HH_5_hs3 c2_HH_5_hs4 c2_HH_5_hs5 c2_HH_5_hs6 c2_HH_5_hs7 c2_HH_5_hs8 c2_HH_5_hs9 c2_HH_5_hj

end TruthMines.UnconditionalPrimeGaps
