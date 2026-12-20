import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l3b_c7_fst_p0 : List (List Int) := [
  [
    Int.negSucc 119407935923, Int.ofNat 83008682650, Int.ofNat 183364790580, Int.negSucc 236433825610, Int.ofNat 50048752338, Int.ofNat 130972546411, Int.negSucc 143103238273, Int.ofNat 50853034063,
    Int.ofNat 18013196609, Int.negSucc 27493555304, Int.ofNat 12279883946, Int.negSucc 1592765598, Int.negSucc 992970100, Int.ofNat 647315405, Int.negSucc 197656218, Int.ofNat 38198629,
    Int.negSucc 4808323, Int.ofNat 356671, Int.negSucc 25998, Int.ofNat 1298, Int.ofNat 2307, Int.ofNat 7050, Int.ofNat 3893, Int.ofNat 45,
    Int.negSucc 10678, Int.ofNat 2732, Int.ofNat 12590, Int.negSucc 7741, Int.negSucc 4222, Int.ofNat 4243, Int.negSucc 1021, Int.negSucc 4762,
    Int.negSucc 73, Int.ofNat 8413, Int.ofNat 1128, Int.negSucc 13596, Int.negSucc 9336, Int.ofNat 27842, Int.ofNat 42621, Int.negSucc 36054,
    Int.negSucc 113510, Int.negSucc 17931, Int.ofNat 231543, Int.negSucc 593207, Int.ofNat 5321736, Int.negSucc 24944312, Int.ofNat 75795196, Int.negSucc 135577483,
    Int.ofNat 23909928, Int.ofNat 557454019, Int.negSucc 1565786374, Int.ofNat 2270853180, Int.negSucc 1875896217, Int.ofNat 537673682, Int.ofNat 770620856, Int.negSucc 1409387235
],
  [
    Int.negSucc 138622505351, Int.ofNat 65467110387, Int.ofNat 268880222488, Int.negSucc 278204600209, Int.negSucc 6014094759, Int.ofNat 212262440808, Int.negSucc 171922117029, Int.ofNat 32014171133,
    Int.ofNat 41140362823, Int.negSucc 34828791379, Int.ofNat 9657756650, Int.ofNat 2027637570, Int.negSucc 2796670852, Int.ofNat 1205749479, Int.negSucc 316362995, Int.ofNat 55812076,
    Int.negSucc 6568666, Int.ofNat 463900, Int.negSucc 26156, Int.ofNat 1664, Int.negSucc 222, Int.ofNat 5081, Int.ofNat 4641, Int.ofNat 10,
    Int.negSucc 7721, Int.ofNat 579, Int.ofNat 8643, Int.negSucc 3802, Int.negSucc 3787, Int.ofNat 2639, Int.negSucc 240, Int.negSucc 3634,
    Int.ofNat 886, Int.ofNat 6509, Int.negSucc 1245, Int.negSucc 11616, Int.negSucc 3066, Int.ofNat 26579, Int.ofNat 26150, Int.negSucc 42294,
    Int.negSucc 83564, Int.ofNat 4542, Int.ofNat 222352, Int.negSucc 868662, Int.ofNat 7283814, Int.negSucc 35507420, Int.ofNat 115516914, Int.negSucc 239008658,
    Int.ofNat 194479308, Int.ofNat 443840743, Int.negSucc 1764293489, Int.ofNat 2937773408, Int.negSucc 2839097829, Int.ofNat 1449031301, Int.ofNat 73536195, Int.negSucc 847417305
],
  [
    Int.negSucc 124882832729, Int.negSucc 20015429560, Int.ofNat 385418571871, Int.negSucc 260153031447, Int.negSucc 169332915238, Int.ofNat 345163120485, Int.negSucc 169687676863, Int.negSucc 40240914485,
    Int.ofNat 88777408635, Int.negSucc 38818993500, Int.negSucc 3054732067, Int.ofNat 11737531066, Int.negSucc 6722179932, Int.ofNat 2247593150, Int.negSucc 507170092, Int.ofNat 79595055,
    Int.negSucc 8439897, Int.ofNat 545325, Int.negSucc 13272, Int.ofNat 1901, Int.negSucc 7618, Int.negSucc 3356, Int.ofNat 4491, Int.negSucc 99,
    Int.ofNat 4999, Int.negSucc 6104, Int.negSucc 7483, Int.ofNat 9828, Int.negSucc 561, Int.negSucc 3470, Int.ofNat 2201, Int.ofNat 1566,
    Int.ofNat 3280, Int.negSucc 2465, Int.negSucc 7655, Int.ofNat 190, Int.ofNat 17110, Int.ofNat 9261, Int.negSucc 36083, Int.negSucc 39224,
    Int.ofNat 47972, Int.ofNat 68923, Int.ofNat 81564, Int.negSucc 1242734, Int.ofNat 9388688, Int.negSucc 48731186, Int.ofNat 174435816, Int.negSucc 423968567,
    Int.ofNat 601430978, Int.negSucc 119932435, Int.negSucc 1452773353, Int.ofNat 3417397170, Int.negSucc 4248429322, Int.ofNat 3414122219, Int.negSucc 2032882563, Int.ofNat 1253059614
],
  [
    Int.negSucc 137127687031, Int.negSucc 32630467117, Int.ofNat 442518507897, Int.negSucc 286945415224, Int.negSucc 208040488263, Int.ofNat 399765728500, Int.negSucc 188322273261, Int.negSucc 53502451542,
    Int.ofNat 104455962553, Int.negSucc 43628836025, Int.negSucc 4939477464, Int.ofNat 14224910695, Int.negSucc 7948040189, Int.ofNat 2624582740, Int.negSucc 586857846, Int.ofNat 91352591,
    Int.negSucc 9607572, Int.ofNat 615975, Int.negSucc 13186, Int.ofNat 2142, Int.negSucc 9365, Int.negSucc 4755, Int.ofNat 4974, Int.negSucc 124,
    Int.ofNat 7101, Int.negSucc 7596, Int.negSucc 10276, Int.ofNat 12579, Int.negSucc 232, Int.negSucc 4599, Int.ofNat 2744, Int.ofNat 2372,
    Int.ofNat 3937, Int.negSucc 3830, Int.negSucc 9286, Int.ofNat 1646, Int.ofNat 21467, Int.ofNat 8189, Int.negSucc 47664, Int.negSucc 43221,
    Int.ofNat 69297, Int.ofNat 84424, Int.ofNat 73548, Int.negSucc 1426640, Int.ofNat 10690460, Int.negSucc 55767168, Int.ofNat 201028746, Int.negSucc 493675922,
    Int.ofNat 717879644, Int.negSucc 201785806, Int.negSucc 1576791128, Int.ofNat 3856420347, Int.negSucc 4892990440, Int.ofNat 4033244868, Int.negSucc 2515281405, Int.ofNat 1647851257
],
  [
    Int.negSucc 165714332469, Int.ofNat 43503327118, Int.ofNat 384434218720, Int.negSucc 336766004886, Int.negSucc 79314468611, Int.ofNat 321481716153, Int.negSucc 212036636643, Int.ofNat 7873793311,
    Int.ofNat 71935910484, Int.negSucc 44910306525, Int.ofNat 6372743474, Int.ofNat 6784838879, Int.negSucc 5192493015, Int.ofNat 1952408696, Int.negSucc 475947028, Int.ofNat 79618729,
    Int.negSucc 8962265, Int.ofNat 610623, Int.negSucc 26740, Int.ofNat 2166, Int.negSucc 3530, Int.ofNat 2583, Int.ofNat 5685, Int.negSucc 35,
    Int.negSucc 3969, Int.negSucc 2222, Int.ofNat 3613, Int.ofNat 1286, Int.negSucc 3273, Int.ofNat 581, Int.ofNat 776, Int.negSucc 2215,
    Int.ofNat 2151, Int.ofNat 4116, Int.negSucc 4363, Int.negSucc 9197, Int.ofNat 5078, Int.ofNat 25313, Int.ofNat 5017, Int.negSucc 51053,
    Int.negSucc 45662, Int.ofNat 33957, Int.ofNat 213556, Int.negSucc 1240912, Int.ofNat 9951174, Int.negSucc 49814066, Int.ofNat 169056242, Int.negSucc 377528411,
    Int.ofNat 420034073, Int.ofNat 301871563, Int.negSucc 2048971520, Int.ofNat 3851085035, Int.negSucc 4137906469, Int.ofNat 2660089192, Int.negSucc 835740730, Int.negSucc 125749916
],
  [
    Int.negSucc 172331680018, Int.ofNat 109802633452, Int.ofNat 282756488185, Int.negSucc 342430709771, Int.ofNat 51487132588, Int.ofNat 208503595521, Int.negSucc 208402896570, Int.ofNat 64649396140,
    Int.ofNat 32541684058, Int.negSucc 40621045866, Int.ofNat 16234872222, Int.negSucc 1044446077, Int.negSucc 1964942198, Int.ofNat 1081191302, Int.negSucc 313376758, Int.ofNat 58838865,
    Int.negSucc 7258664, Int.ofNat 530878, Int.negSucc 36219, Int.ofNat 1924, Int.ofNat 2391, Int.ofNat 9170, Int.ofNat 5659, Int.ofNat 51,
    Int.negSucc 13899, Int.ofNat 3104, Int.ofNat 16238, Int.negSucc 9494, Int.negSucc 5733, Int.ofNat 5384, Int.negSucc 1168, Int.negSucc 6260,
    Int.ofNat 208, Int.ofNat 11088, Int.ofNat 801, Int.negSucc 18273, Int.negSucc 10960, Int.ofNat 38324, Int.ofNat 53964, Int.negSucc 52175,
    Int.negSucc 148222, Int.negSucc 17673, Int.ofNat 319138, Int.negSucc 914364, Int.ofNat 8038171, Int.negSucc 38118992, Int.ofNat 118294415, Int.negSucc 222073330,
    Int.ofNat 88448150, Int.ofNat 738747103, Int.negSucc 2242477299, Int.ofNat 3374884569, Int.negSucc 2921296293, Int.ofNat 1042846856, Int.ofNat 846520058, Int.negSucc 1778858337
],
  [
    Int.negSucc 141672140813, Int.ofNat 75742395377, Int.ofNat 258780569825, Int.negSucc 283259896301, Int.ofNat 12186628435, Int.ofNat 199714820719, Int.negSucc 174048383658, Int.ofNat 40444929113,
    Int.ofNat 36261412390, Int.negSucc 34762629067, Int.ofNat 11184987071, Int.ofNat 963766080, Int.negSucc 2388145906, Int.ofNat 1102384217, Int.negSucc 298474996, Int.ofNat 53761206,
    Int.negSucc 6431069, Int.ofNat 459856, Int.negSucc 27883, Int.ofNat 1655, Int.ofNat 601, Int.ofNat 6080, Int.ofNat 4709, Int.ofNat 22,
    Int.negSucc 9228, Int.ofNat 1333, Int.ofNat 10541, Int.negSucc 5368, Int.negSucc 4189, Int.ofNat 3351, Int.negSucc 515, Int.negSucc 4256,
    Int.ofNat 627, Int.ofNat 7583, Int.negSucc 542, Int.negSucc 13063, Int.negSucc 5356, Int.ofNat 28806, Int.ofNat 33396, Int.negSucc 43099,
    Int.negSucc 99188, Int.negSucc 2608, Int.ofNat 240525, Int.negSucc 836304, Int.ofNat 7127890, Int.negSucc 34415938, Int.ofNat 110187892, Int.negSucc 220930392,
    Int.ofNat 151086425, Int.ofNat 511739915, Int.negSucc 1818390877, Int.ofNat 2916192811, Int.negSucc 2712457312, Int.ofNat 1245060810, Int.ofNat 309930755, Int.negSucc 1091593431
],
  [
    Int.negSucc 101279222174, Int.negSucc 28419531161, Int.ofNat 334663248358, Int.negSucc 212451724886, Int.negSucc 162616737821, Int.ofNat 303674924222, Int.negSucc 139899908397, Int.negSucc 43293095186,
    Int.ofNat 79976478094, Int.negSucc 32630163372, Int.negSucc 4290967866, Int.ofNat 11048113344, Int.negSucc 6100039680, Int.ofNat 2001957728, Int.negSucc 445587252, Int.ofNat 69073796,
    Int.negSucc 7233843, Int.ofNat 461911, Int.negSucc 9176, Int.ofNat 1604, Int.negSucc 7322, Int.negSucc 3946, Int.ofNat 3690, Int.negSucc 97,
    Int.ofNat 5898, Int.negSucc 5973, Int.negSucc 8425, Int.ofNat 10015, Int.negSucc 15, Int.negSucc 3716, Int.ofNat 2158, Int.ofNat 2017,
    Int.ofNat 3043, Int.negSucc 3284, Int.negSucc 7216, Int.ofNat 1798, Int.ofNat 16942, Int.ofNat 5245, Int.negSucc 38465, Int.negSucc 31983,
    Int.ofNat 57920, Int.ofNat 65898, Int.ofNat 47827, Int.negSucc 1078845, Int.ofNat 8050290, Int.negSucc 42103822, Int.ofNat 152322825, Int.negSucc 376026346,
    Int.ofNat 553515220, Int.negSucc 177456302, Int.negSucc 1157107928, Int.ofNat 2890407864, Int.negSucc 3706296176, Int.ofNat 3094164352, Int.negSucc 1972508946, Int.ofNat 1327326693
]
]

private def cd_LL_l3b_c7_fst_p1 : List (List Int) := [
  [
    Int.negSucc 83453043283, Int.negSucc 88779888708, Int.ofNat 394238940128, Int.negSucc 182937656825, Int.negSucc 269624124079, Int.ofNat 377600357854, Int.negSucc 127526947644, Int.negSucc 92834191698,
    Int.ofNat 108690563909, Int.negSucc 33044956854, Int.negSucc 13262468731, Int.ofNat 17304168316, Int.negSucc 8503850947, Int.ofNat 2610541015, Int.negSucc 550986213, Int.ofNat 81172340,
    Int.negSucc 8047653, Int.ofNat 486029, Int.ofNat 954, Int.ofNat 1654, Int.negSucc 12171, Int.negSucc 9816, Int.ofNat 3297, Int.negSucc 170,
    Int.ofNat 14752, Int.negSucc 10405, Int.negSucc 19577, Int.ofNat 19219, Int.ofNat 2345, Int.negSucc 7901, Int.ofNat 3779, Int.ofNat 5667,
    Int.ofNat 4561, Int.negSucc 9598, Int.negSucc 11351, Int.ofNat 10298, Int.ofNat 30403, Int.negSucc 7826, Int.negSucc 81045, Int.negSucc 27282,
    Int.ofNat 149711, Int.ofNat 107943, Int.negSucc 58847, Int.negSucc 1269720, Int.ofNat 8972374, Int.negSucc 48547022, Int.ofNat 183738049, Int.negSucc 482486545,
    Int.ofNat 808768257, Int.negSucc 576309737, Int.negSucc 840374830, Int.ofNat 3019459298, Int.negSucc 4452926779, Int.ofNat 4294390993, Int.negSucc 3362229418, Int.ofNat 2762221612
],
  [
    Int.negSucc 82444089117, Int.negSucc 48040507054, Int.ofNat 317571612232, Int.negSucc 175944088638, Int.negSucc 184055864148, Int.ofNat 295735860795, Int.negSucc 118550555521, Int.negSucc 57022890018,
    Int.ofNat 81408386553, Int.negSucc 28908361020, Int.negSucc 7199323857, Int.ofNat 12118303091, Int.negSucc 6290686946, Int.ofNat 1995816093, Int.negSucc 432767152, Int.ofNat 65470764,
    Int.negSucc 6683810, Int.ofNat 416178, Int.negSucc 4225, Int.ofNat 1432, Int.negSucc 8299, Int.negSucc 5713, Int.ofNat 3102, Int.negSucc 114,
    Int.ofNat 8571, Int.negSucc 6951, Int.negSucc 11673, Int.ofNat 12331, Int.ofNat 885, Int.negSucc 4869, Int.ofNat 2519, Int.ofNat 3168,
    Int.ofNat 3260, Int.negSucc 5299, Int.negSucc 7933, Int.ofNat 4823, Int.ofNat 20056, Int.negSucc 359, Int.negSucc 50116, Int.negSucc 26389,
    Int.ofNat 86010, Int.ofNat 74084, Int.ofNat 1492, Int.negSucc 1023298, Int.ofNat 7444436, Int.negSucc 39552673, Int.ofNat 146181722, Int.negSucc 371881702,
    Int.ofNat 584963594, Int.negSucc 308338199, Int.negSucc 898832707, Int.ofNat 2595901422, Int.negSucc 3550104412, Int.ofNat 3183599248, Int.negSucc 2267519389, Int.ofNat 1716265534
],
  [
    Int.negSucc 62993673894, Int.ofNat 24779660861, Int.ofNat 131195621424, Int.negSucc 127022591845, Int.negSucc 13046514430, Int.ofNat 106143458608, Int.negSucc 79057464134, Int.ofNat 10201423098,
    Int.ofNat 21949149149, Int.negSucc 16295378888, Int.ofNat 3649093497, Int.ofNat 1545004493, Int.negSucc 1535314791, Int.ofNat 620996427, Int.negSucc 157742151, Int.ofNat 27206954,
    Int.negSucc 3143676, Int.ofNat 218824, Int.negSucc 11238, Int.ofNat 781, Int.negSucc 567, Int.ofNat 1809, Int.ofNat 2128, Int.negSucc 2,
    Int.negSucc 2756, Int.negSucc 153, Int.ofNat 2966, Int.negSucc 893, Int.negSucc 1541, Int.ofNat 831, Int.ofNat 43, Int.negSucc 1347,
    Int.ofNat 558, Int.ofNat 2433, Int.negSucc 977, Int.negSucc 4608, Int.negSucc 142, Int.ofNat 11154, Int.ofNat 8130, Int.negSucc 19290,
    Int.negSucc 30218, Int.ofNat 6143, Int.ofNat 93570, Int.negSucc 423696, Int.ofNat 3487818, Int.negSucc 17188975, Int.ofNat 56921486, Int.negSucc 121740010,
    Int.ofNat 115194771, Int.ofNat 168988041, Int.negSucc 793142779, Int.ofNat 1383499762, Int.negSucc 1396540996, Int.ofNat 791158084, Int.negSucc 98660854, Int.negSucc 258210937
],
  [
    Int.negSucc 6381917017, Int.ofNat 20788582145, Int.negSucc 19840540685, Int.negSucc 10665239924, Int.ofNat 36606081674, Int.negSucc 24866142655, Int.negSucc 4583484538, Int.ofNat 17018203281,
    Int.negSucc 9742447865, Int.ofNat 71157907, Int.ofNat 3089707596, Int.negSucc 2136723097, Int.ofNat 816908745, Int.negSucc 205808785, Int.ofNat 35424921, Int.negSucc 4026731,
    Int.ofNat 265138, Int.negSucc 7310, Int.negSucc 3519, Int.negSucc 13, Int.ofNat 1658, Int.ofNat 2019, Int.ofNat 143, Int.ofNat 25,
    Int.negSucc 3045, Int.ofNat 1517, Int.ofNat 3834, Int.negSucc 3157, Int.negSucc 815, Int.ofNat 1437, Int.negSucc 555, Int.negSucc 1256,
    Int.negSucc 517, Int.ofNat 2173, Int.ofNat 1412, Int.negSucc 2932, Int.negSucc 4612, Int.ofNat 4527, Int.ofNat 14624, Int.negSucc 1694,
    Int.negSucc 31580, Int.negSucc 14378, Int.ofNat 36956, Int.ofNat 63552, Int.negSucc 300736, Int.ofNat 2132720, Int.negSucc 10515624, Int.ofNat 35945294,
    Int.negSucc 86953229, Int.ofNat 137391111, Int.negSucc 111972924, Int.negSucc 38191137, Int.ofNat 249729453, Int.negSucc 407776781, Int.ofNat 475716697, Int.negSucc 492748385
],
  [
    Int.ofNat 64863383816, Int.negSucc 72658292016, Int.negSucc 49635213235, Int.ofNat 125109516322, Int.negSucc 84390043451, Int.negSucc 17423552444, Int.ofNat 72567948350, Int.negSucc 51732069581,
    Int.ofNat 8262516549, Int.ofNat 12337514330, Int.negSucc 10772891804, Int.ofNat 4323904136, Int.negSucc 927272793, Int.ofNat 53662501, Int.ofNat 29837669, Int.negSucc 10519500,
    Int.ofNat 1731691, Int.negSucc 149285, Int.ofNat 17714, Int.negSucc 564, Int.negSucc 3841, Int.negSucc 6598, Int.negSucc 2007, Int.negSucc 62,
    Int.ofNat 9972, Int.negSucc 3796, Int.negSucc 12168, Int.ofNat 8830, Int.ofNat 3288, Int.negSucc 4346, Int.ofNat 1398, Int.ofNat 4276,
    Int.ofNat 906, Int.negSucc 7476, Int.negSucc 2892, Int.ofNat 11104, Int.ofNat 12006, Int.negSucc 20248, Int.negSucc 43966, Int.ofNat 19193,
    Int.ofNat 104673, Int.ofNat 32365, Int.negSucc 167217, Int.ofNat 161644, Int.negSucc 1904307, Int.ofNat 7706935, Int.negSucc 16615349, Int.ofNat 832186,
    Int.ofNat 135757156, Int.negSucc 484207410, Int.ofNat 898236701, Int.negSucc 964550817, Int.ofNat 428969969, Int.ofNat 443831284, Int.negSucc 1151163626, Int.ofNat 1469305099
],
  [
    Int.ofNat 116203721858, Int.negSucc 154711052266, Int.negSucc 44434816331, Int.ofNat 221176893901, Int.negSucc 202112909092, Int.ofNat 16612975223, Int.ofNat 125406551994, Int.negSucc 114141923270,
    Int.ofNat 30869713799, Int.ofNat 19790590977, Int.negSucc 22952047796, Int.ofNat 10825555044, Int.negSucc 2966965043, Int.ofNat 456958896, Int.negSucc 15569611, Int.negSucc 9737988,
    Int.ofNat 2318698, Int.negSucc 227863, Int.ofNat 34933, Int.negSucc 886, Int.negSucc 9187, Int.negSucc 14286, Int.negSucc 3499, Int.negSucc 146,
    Int.ofNat 21581, Int.negSucc 8861, Int.negSucc 26544, Int.ofNat 19937, Int.ofNat 6777, Int.negSucc 9603, Int.ofNat 3257, Int.ofNat 9165,
    Int.ofNat 2394, Int.negSucc 15982, Int.negSucc 7212, Int.ofNat 23203, Int.ofNat 27684, Int.negSucc 40837, Int.negSucc 97297, Int.ofNat 34037,
    Int.ofNat 225818, Int.ofNat 78125, Int.negSucc 336466, Int.ofNat 146618, Int.negSucc 2533329, Int.ofNat 8605156, Int.negSucc 7903805, Int.negSucc 63334620,
    Int.ofNat 375636055, Int.negSucc 1028956261, Int.ofNat 1651660675, Int.negSucc 1488525561, Int.ofNat 243211309, Int.ofNat 1450288406, Int.negSucc 2714507654, Int.ofNat 3258785605
],
  [
    Int.ofNat 137264937473, Int.negSucc 131830544771, Int.negSucc 144790618771, Int.ofNat 267402501167, Int.negSucc 133081787614, Int.negSucc 79608351534, Int.ofNat 157679807876, Int.negSucc 90297816766,
    Int.ofNat 3128321823, Int.ofNat 28174960764, Int.negSucc 19534293622, Int.ofNat 6398878137, Int.negSucc 795562246, Int.negSucc 208851252, Int.ofNat 124819654, Int.negSucc 30399872,
    Int.ofNat 4364866, Int.negSucc 351289, Int.ofNat 34630, Int.negSucc 1306, Int.negSucc 6071, Int.negSucc 11761, Int.negSucc 4333, Int.negSucc 102,
    Int.ofNat 17785, Int.negSucc 6195, Int.negSucc 21511, Int.ofNat 15007, Int.ofNat 6167, Int.negSucc 7573, Int.ofNat 2289, Int.ofNat 7705,
    Int.ofNat 1228, Int.negSucc 13510, Int.negSucc 4307, Int.ofNat 20540, Int.ofNat 19892, Int.negSucc 38774, Int.negSucc 76484, Int.ofNat 40929,
    Int.ofNat 187293, Int.ofNat 50493, Int.negSucc 320900, Int.ofNat 469826, Int.negSucc 4814701, Int.ofNat 20957734, Int.negSucc 54697239, Int.ofNat 59685990,
    Int.ofNat 168962884, Int.negSucc 880386636, Int.ofNat 1862926189, Int.negSucc 2255187103, Int.ofNat 1377170987, Int.ofNat 353825639, Int.negSucc 1853354029, Int.ofNat 2549554082
],
  [
    Int.ofNat 156230583581, Int.negSucc 33207143555, Int.negSucc 376583773452, Int.ofNat 318434147735, Int.ofNat 90974139881, Int.negSucc 318296434973, Int.ofNat 201365055040, Int.negSucc 596192523,
    Int.negSucc 72929730532, Int.ofNat 43075591496, Int.negSucc 4846328274, Int.negSucc 7375981506, Int.ofNat 5310658997, Int.negSucc 1955443317, Int.ofNat 470664014, Int.negSucc 77959210,
    Int.ofNat 8698623, Int.negSucc 588268, Int.ofNat 24193, Int.negSucc 2082, Int.ofNat 4061, Int.negSucc 1651, Int.negSucc 5390, Int.ofNat 44,
    Int.ofNat 2560, Int.ofNat 2750, Int.negSucc 1897, Int.negSucc 2522, Int.ofNat 2804, Int.ofNat 29, Int.negSucc 971, Int.ofNat 1609,
    Int.negSucc 2273, Int.negSucc 3057, Int.ofNat 4759, Int.ofNat 7618, Int.negSucc 6751, Int.negSucc 22413, Int.ofNat 1163, Int.ofNat 48243,
    Int.ofNat 30868, Int.negSucc 38420, Int.negSucc 189599, Int.ofNat 1215371, Int.negSucc 9661032, Int.ofNat 48617860, Int.negSucc 166335360, Int.ofNat 376542310,
    Int.negSucc 438117437, Int.negSucc 233228482, Int.ofNat 1918205452, Int.negSucc 3706863560, Int.ofNat 4068181656, Int.negSucc 2716245958, Int.ofNat 995357060, Int.negSucc 80724636
]
]

private def cd_LL_l3b_c7_fst_p2 : List (List Int) := [
  [
    Int.ofNat 169288812341, Int.ofNat 34107289162, Int.negSucc 535108984319, Int.ofNat 353499365378, Int.ofNat 244017372905, Int.negSucc 481488679484, Int.ofNat 231332687422, Int.ofNat 60649417798,
    Int.negSucc 124911130261, Int.ofNat 53279411770, Int.ofNat 5178867233, Int.negSucc 16786255470, Int.ofNat 9483537992, Int.negSucc 3149336490, Int.ofNat 707126150, Int.negSucc 110485909,
    Int.ofNat 11663670, Int.negSucc 750482, Int.ofNat 17083, Int.negSucc 2613, Int.ofNat 10982, Int.ofNat 5250, Int.negSucc 6116, Int.ofNat 144,
    Int.negSucc 7832, Int.ofNat 8860, Int.ofNat 11493, Int.negSucc 14493, Int.ofNat 509, Int.ofNat 5220, Int.negSucc 3198, Int.negSucc 2550,
    Int.negSucc 4666, Int.ofNat 4077, Int.ofNat 10954, Int.negSucc 1199, Int.negSucc 24948, Int.negSucc 11258, Int.ofNat 54180, Int.ofNat 53270,
    Int.negSucc 75913, Int.negSucc 99155, Int.negSucc 100082, Int.ofNat 1725258, Int.negSucc 12976723, Int.ofNat 67537410, Int.negSucc 242675084, Int.ofNat 593146494,
    Int.negSucc 852922258, Int.ofNat 208472262, Int.ofNat 1957286564, Int.negSucc 4700617223, Int.ofNat 5908373725, Int.negSucc 4814308470, Int.ofNat 2941079954, Int.negSucc 1876669478
],
  [
    Int.ofNat 189162899685, Int.ofNat 2435365192, Int.negSucc 533260995841, Int.ofNat 390698481749, Int.ofNat 198635304660, Int.negSucc 468490485046, Int.ofNat 251803832855, Int.ofNat 36569926579,
    Int.negSucc 116219409269, Int.ofNat 56173114584, Int.ofNat 477813320, Int.negSucc 14280863840, Int.ofNat 8698809594, Int.negSucc 2994557697, Int.ofNat 689804952, Int.negSucc 110217184,
    Int.ofNat 11893812, Int.negSucc 781046, Int.ofNat 23737, Int.negSucc 2738, Int.ofNat 8921, Int.ofNat 2283, Int.negSucc 6694, Int.ofNat 112,
    Int.negSucc 3352, Int.ofNat 6907, Int.ofNat 5945, Int.negSucc 10208, Int.ofNat 1856, Int.ofNat 3192, Int.negSucc 2481, Int.negSucc 664,
    Int.negSucc 4093, Int.ofNat 794, Int.ofNat 9289, Int.ofNat 3472, Int.negSucc 18902, Int.negSucc 19211, Int.ofNat 33604, Int.ofNat 59017,
    Int.negSucc 29159, Int.negSucc 81516, Int.negSucc 165462, Int.ofNat 1719972, Int.negSucc 13223480, Int.ofNat 67904422, Int.negSucc 239383945, Int.ofNat 568547812,
    Int.negSucc 760555483, Int.negSucc 1803234, Int.ofNat 2248782971, Int.negSucc 4904339129, Int.ofNat 5838415240, Int.negSucc 4427135706, Int.ofNat 2338322588, Int.negSucc 1186278315
],
  [
    Int.ofNat 102801724590, Int.negSucc 40373877702, Int.negSucc 214220801720, Int.ofNat 207300735389, Int.ofNat 21425917833, Int.negSucc 173346086055, Int.ofNat 129029000823, Int.negSucc 16591260761,
    Int.negSucc 35862171470, Int.ofNat 26599157724, Int.negSucc 5945422677, Int.negSucc 2529502388, Int.ofNat 2508994280, Int.negSucc 1014382463, Int.ofNat 257608033, Int.negSucc 44424155,
    Int.ofNat 5132356, Int.negSucc 357213, Int.ofNat 18332, Int.negSucc 1275, Int.ofNat 932, Int.negSucc 2946, Int.negSucc 3474, Int.ofNat 3,
    Int.ofNat 4488, Int.ofNat 255, Int.negSucc 4829, Int.ofNat 1447, Int.ofNat 2513, Int.negSucc 1352, Int.negSucc 72, Int.ofNat 2194,
    Int.negSucc 914, Int.negSucc 3964, Int.ofNat 1599, Int.ofNat 7511, Int.ofNat 216, Int.negSucc 18191, Int.negSucc 13219, Int.ofNat 31481,
    Int.ofNat 49213, Int.negSucc 10079, Int.negSucc 152604, Int.ofNat 691825, Int.negSucc 5694226, Int.ofNat 28065100, Int.negSucc 92950175, Int.ofNat 198843681,
    Int.negSucc 188341226, Int.negSucc 275350349, Int.ofNat 1294246867, Int.negSucc 2258418841, Int.ofNat 2280457984, Int.negSucc 1292854845, Int.ofNat 162734920, Int.ofNat 419725439
],
  [
    Int.ofNat 71637473384, Int.negSucc 37716720014, Int.negSucc 131910798508, Int.ofNat 143302550763, Int.negSucc 4952643167, Int.negSucc 102123138174, Int.ofNat 88117997713, Int.negSucc 19941461715,
    Int.negSucc 18717455602, Int.ofNat 17632878036, Int.negSucc 5569016423, Int.negSucc 560471895, Int.ofNat 1238595868, Int.negSucc 565998196, Int.ofNat 152565348, Int.negSucc 27401045,
    Int.ofNat 3270527, Int.negSucc 233469, Int.ofNat 14023, Int.negSucc 840, Int.negSucc 249, Int.negSucc 3016, Int.negSucc 2383, Int.negSucc 10,
    Int.ofNat 4577, Int.negSucc 625, Int.negSucc 5217, Int.ofNat 2616, Int.ofNat 2097, Int.negSucc 1651, Int.ofNat 243, Int.ofNat 2116,
    Int.negSucc 335, Int.negSucc 3773, Int.ofNat 322, Int.ofNat 6526, Int.ofNat 2561, Int.negSucc 14457, Int.negSucc 16447, Int.ofNat 21801,
    Int.ofNat 49245, Int.ofNat 840, Int.negSucc 120747, Int.ofNat 426279, Int.negSucc 3625126, Int.ofNat 17526206, Int.negSucc 56236533, Int.ofNat 113254668,
    Int.negSucc 79543210, Int.negSucc 254929018, Int.ofNat 918473196, Int.negSucc 1480280693, Int.ofNat 1384049054, Int.negSucc 645134609, Int.negSucc 141228076, Int.ofNat 537090961
],
  [
    Int.negSucc 176015480256, Int.ofNat 105665662097, Int.ofNat 300554277444, Int.negSucc 350532263245, Int.ofNat 39132907267, Int.ofNat 225596594330, Int.negSucc 214073081250, Int.ofNat 60360816603,
    Int.ofNat 37482262781, Int.negSucc 42100264316, Int.ofNat 15616991824, Int.negSucc 253246944, Int.negSucc 2351920800, Int.ofNat 1199631781, Int.negSucc 338311697, Int.ofNat 62502902,
    Int.negSucc 7620867, Int.ofNat 552684, Int.negSucc 36149, Int.ofNat 1998, Int.ofNat 1833, Int.ofNat 8715, Int.ofNat 5805, Int.ofNat 44,
    Int.negSucc 13214, Int.ofNat 2627, Int.ofNat 15332, Int.negSucc 8609, Int.negSucc 5622, Int.ofNat 5019, Int.negSucc 995, Int.negSucc 5996,
    Int.ofNat 416, Int.ofNat 10641, Int.ofNat 282, Int.negSucc 17789, Int.negSucc 9563, Int.ofNat 37938, Int.ofNat 50222, Int.negSucc 53383,
    Int.negSucc 141273, Int.negSucc 12729, Int.ofNat 316213, Int.negSucc 971682, Int.ofNat 8442034, Int.negSucc 40308177, Int.ofNat 126599241, Int.negSucc 243947242,
    Int.ofNat 125325395, Int.ofNat 711872866, Int.negSucc 2279196113, Int.ofNat 3510297634, Int.negSucc 3122524868, Int.ofNat 1238230996, Int.ofNat 692310022, Int.negSucc 1651362073
],
  [
    Int.negSucc 16190568203, Int.ofNat 116419983258, Int.negSucc 165765341991, Int.negSucc 19380278290, Int.ofNat 225007019415, Int.negSucc 187181586224, Int.ofNat 307556567, Int.ofNat 98864426610,
    Int.negSucc 66405673629, Int.ofNat 6180094364, Int.ofNat 17314871901, Int.negSucc 13410355841, Int.ofNat 5460446361, Int.negSucc 1458345594, Int.ofNat 268967495, Int.negSucc 33847645,
    Int.ofNat 2705975, Int.negSucc 121253, Int.negSucc 17226, Int.negSucc 359, Int.ofNat 10187, Int.ofNat 11518, Int.ofNat 115, Int.ofNat 151,
    Int.negSucc 17363, Int.ofNat 9192, Int.ofNat 22036, Int.negSucc 18694, Int.negSucc 4367, Int.ofNat 8360, Int.negSucc 3358, Int.negSucc 7090,
    Int.negSucc 3314, Int.ofNat 12229, Int.ofNat 8850, Int.negSucc 16029, Int.negSucc 27722, Int.ofNat 23323, Int.ofNat 85181, Int.negSucc 3395,
    Int.negSucc 179480, Int.negSucc 88741, Int.ofNat 189486, Int.ofNat 532194, Int.negSucc 3041779, Int.ofNat 18907993, Int.negSucc 83404828, Int.ofNat 259393214,
    Int.negSucc 564197404, Int.ofNat 767573683, Int.negSucc 394229698, Int.negSucc 718269196, Int.ofNat 1996526378, Int.negSucc 2734438324, Int.ofNat 2899073156, Int.negSucc 2875657108
],
  [
    Int.negSucc 449141875925, Int.ofNat 191924552107, Int.ofNat 907781332763, Int.negSucc 903826958254, Int.negSucc 61383431811, Int.ofNat 727085611439, Int.negSucc 560818239275, Int.ofNat 86069327711,
    Int.ofNat 146514808726, Int.negSucc 114748818393, Int.ofNat 28286769932, Int.ofNat 9102889480, Int.negSucc 10135547563, Int.ofNat 4203519486, Int.negSucc 1081813669, Int.ofNat 188326157,
    Int.negSucc 21927426, Int.ofNat 1535620, Int.negSucc 82119, Int.ofNat 5495, Int.negSucc 2617, Int.ofNat 14435, Int.ofNat 15119, Int.ofNat 5,
    Int.negSucc 21960, Int.ofNat 184, Int.ofNat 24101, Int.negSucc 8932, Int.negSucc 11542, Int.ofNat 7056, Int.negSucc 160, Int.negSucc 10539,
    Int.ofNat 3505, Int.ofNat 18960, Int.negSucc 5705, Int.negSucc 34913, Int.negSucc 4855, Int.ofNat 82365, Int.ofNat 69484, Int.negSucc 137322,
    Int.negSucc 239247, Int.ofNat 31289, Int.ofNat 690076, Int.negSucc 2932119, Int.ofNat 24322368, Int.negSucc 119324942, Int.ofNat 392265496, Int.negSucc 827728541,
    Int.ofNat 739066035, Int.ofNat 1305200866, Int.negSucc 5681445303, Int.ofNat 9715512491, Int.negSucc 9630938576, Int.ofNat 5233911778, Int.negSucc 298289269, Int.negSucc 2230237887
],
  [
    Int.ofNat 200947183710, Int.negSucc 124836515911, Int.negSucc 335506135139, Int.ofNat 399676603212, Int.negSucc 53399024440, Int.negSucc 249358954202, Int.ofNat 243607526986, Int.negSucc 72586990056,
    Int.negSucc 40039309718, Int.ofNat 47667494460, Int.negSucc 18454644754, Int.ofNat 816549318, Int.ofNat 2461401225, Int.negSucc 1307749312, Int.ofNat 374408850, Int.negSucc 69796061,
    Int.ofNat 8566095, Int.negSucc 624189, Int.ofNat 41817, Int.negSucc 2260, Int.negSucc 2488, Int.negSucc 10372, Int.negSucc 6611, Int.negSucc 56,
    Int.ofNat 15722, Int.negSucc 3351, Int.negSucc 18316, Int.ofNat 10534, Int.ofNat 6570, Int.negSucc 6042, Int.ofNat 1264, Int.ofNat 7103,
    Int.negSucc 343, Int.negSucc 12592, Int.negSucc 670, Int.ofNat 20876, Int.ofNat 11975, Int.negSucc 44094, Int.negSucc 60510, Int.ofNat 60885,
    Int.ofNat 167843, Int.ofNat 17983, Int.negSucc 367323, Int.ofNat 1084827, Int.negSucc 9487369, Int.ofNat 45126601, Int.negSucc 140786552, Int.ofNat 267397340,
    Int.negSucc 120394344, Int.negSucc 840367526, Int.ofNat 2609304942, Int.negSucc 3966493345, Int.ofNat 3474838307, Int.negSucc 1301399782, Int.negSucc 902082657, Int.ofNat 1992581392
]
]

private def cd_LL_l3b_c7_fst_p3 : List (List Int) := [
  [
    Int.negSucc 694445973162, Int.ofNat 57761967143, Int.ofNat 1836773826172, Int.negSucc 1426272799873, Int.negSucc 590810311175, Int.ofNat 1589913504563, Int.negSucc 911908407330, Int.negSucc 75920743349,
    Int.ofNat 382991177134, Int.negSucc 199935816264, Int.ofNat 8172049887, Int.ofNat 44058470478, Int.negSucc 28385885236, Int.ofNat 10012829941, Int.negSucc 2344783873, Int.ofNat 379870618,
    Int.negSucc 41534178, Int.ofNat 2759761, Int.negSucc 95833, Int.ofNat 9713, Int.negSucc 26488, Int.negSucc 1684, Int.ofNat 24314, Int.negSucc 321,
    Int.ofNat 2213, Int.negSucc 19763, Int.negSucc 8933, Int.ofNat 26287, Int.negSucc 9222, Int.negSucc 6781, Int.ofNat 7068, Int.negSucc 1650,
    Int.ofNat 12930, Int.ofNat 4117, Int.negSucc 28586, Int.negSucc 21744, Int.ofNat 52614, Int.ofNat 82928, Int.negSucc 73006, Int.negSucc 215716,
    Int.ofNat 2973, Int.ofNat 244516, Int.ofNat 707711, Int.negSucc 5925711, Int.ofNat 46158448, Int.negSucc 235149593, Int.ofNat 819395768, Int.negSucc 1911041796,
    Int.ofNat 2432207585, Int.ofNat 445525286, Int.negSucc 8371015135, Int.ofNat 17353711008, Int.negSucc 20006057595, Int.ofNat 14472088918, Int.negSucc 6811827637, Int.ofNat 2652282947
],
  [
    Int.ofNat 826422842270, Int.negSucc 338063582029, Int.negSucc 1697653182440, Int.ofNat 1664862939650, Int.ofNat 144233916419, Int.negSucc 1367224417735, Int.ofNat 1034733924382, Int.negSucc 145181505096,
    Int.negSucc 279459159606, Int.ofNat 212558869988, Int.negSucc 49803921105, Int.negSucc 18641143475, Int.ofNat 19451661929, Int.negSucc 7956172122, Int.ofNat 2032948169, Int.negSucc 352116509,
    Int.ofNat 40828008, Int.negSucc 2849866, Int.ofNat 149134, Int.negSucc 10188, Int.ofNat 6232, Int.negSucc 25046, Int.negSucc 27878, Int.ofNat 11,
    Int.ofNat 38125, Int.ofNat 924, Int.negSucc 41432, Int.ofNat 13905, Int.ofNat 20693, Int.negSucc 11868, Int.negSucc 167, Int.ofNat 18469,
    Int.negSucc 6923, Int.negSucc 33297, Int.ofNat 11745, Int.ofNat 62206, Int.ofNat 5140, Int.negSucc 148750, Int.negSucc 116466, Int.ofNat 252888,
    Int.ofNat 416690, Int.negSucc 69948, Int.negSucc 1247076, Int.ofNat 5482948, Int.negSucc 45292838, Int.ofNat 222754302, Int.negSucc 735202040, Int.ofNat 1562850919,
    Int.negSucc 1441242986, Int.negSucc 2302358640, Int.ofNat 10427798023, Int.negSucc 18023713032, Int.ofNat 18043692881, Int.negSucc 10032930637, Int.ofNat 949536419, Int.ofNat 3718739068
],
  [
    Int.negSucc 852689767678, Int.ofNat 279529942096, Int.ofNat 1877189635237, Int.negSucc 1726130452480, Int.negSucc 292573934780, Int.ofNat 1545687005483, Int.negSucc 1080606635830, Int.ofNat 89210062063,
    Int.ofNat 333695985382, Int.negSucc 225841804269, Int.ofNat 41077359264, Int.ofNat 27925600049, Int.negSucc 23755741598, Int.ofNat 9227572716, Int.negSucc 2292403827, Int.ofNat 389017664,
    Int.negSucc 44337763, Int.ofNat 3052181, Int.negSucc 144849, Int.ofNat 10864, Int.negSucc 12935, Int.ofNat 18883, Int.ofNat 29036, Int.negSucc 107,
    Int.negSucc 28852, Int.negSucc 6766, Int.ofNat 29357, Int.negSucc 2723, Int.negSucc 18851, Int.ofNat 7116, Int.ofNat 2293, Int.negSucc 14810,
    Int.ofNat 9321, Int.ofNat 27051, Int.negSucc 17848, Int.negSucc 54838, Int.ofNat 12124, Int.ofNat 140600, Int.ofNat 67861, Int.negSucc 261909,
    Int.negSucc 321838, Int.ofNat 129029, Int.ofNat 1182569, Int.negSucc 6060794, Int.ofNat 49211577, Int.negSucc 244518245, Int.ofNat 820283741, Int.negSucc 1795512899,
    Int.ofNat 1860858965, Int.ofNat 1919680714, Int.negSucc 10639389158, Int.ofNat 19272582070, Int.negSucc 20099986370, Int.ofNat 12201187114, Int.negSucc 2820683324, Int.negSucc 2068449476
],
  [
    Int.ofNat 1606258894750, Int.negSucc 366241238269, Int.negSucc 3826780009286, Int.ofNat 3270934986463, Int.ofNat 883817606354, Int.negSucc 3224129496819, Int.ofNat 2065648093198, Int.negSucc 27841910852,
    Int.negSucc 733561182765, Int.ofNat 440535479365, Int.negSucc 53521362652, Int.negSucc 72719978802, Int.ofNat 53279764892, Int.negSucc 19739557363, Int.ofNat 4769228821, Int.negSucc 792311164,
    Int.ofNat 88640707, Int.negSucc 6008142, Int.ofNat 251972, Int.negSucc 21282, Int.ofNat 39422, Int.negSucc 19469, Int.negSucc 55326, Int.ofNat 423,
    Int.ofNat 30087, Int.ofNat 26195, Int.negSucc 24308, Int.negSucc 21769, Int.ofNat 29726, Int.negSucc 1537, Int.negSucc 9228, Int.ofNat 18073,
    Int.negSucc 22596, Int.negSucc 34052, Int.ofNat 46881, Int.ofNat 81676, Int.negSucc 63172, Int.negSucc 235055, Int.negSucc 6784, Int.ofNat 495650,
    Int.ofNat 356109, Int.negSucc 374640, Int.negSucc 1986659, Int.ofNat 12351009, Int.negSucc 98439845, Int.ofNat 494594180, Int.negSucc 1688032893, Int.ofNat 3805779575,
    Int.negSucc 4370469893, Int.negSucc 2561265828, Int.ofNat 19764660924, Int.negSucc 37869243189, Int.ofNat 41294945009, Int.negSucc 27263871361, Int.ofNat 9573848674, Int.negSucc 196182021
],
  [
    Int.negSucc 1314656870061, Int.ofNat 441780202908, Int.ofNat 2874616058393, Int.negSucc 2660004133744, Int.negSucc 428657457189, Int.ofNat 2362042311441, Int.negSucc 1664028038650, Int.ofNat 146993443770,
    Int.ofNat 507409186986, Int.negSucc 347179320330, Int.ofNat 64940399491, Int.ofNat 41699068355, Int.negSucc 36051044331, Int.ofNat 14067961859, Int.negSucc 3503978447, Int.ofNat 595767490,
    Int.negSucc 68013824, Int.ofNat 4688350, Int.negSucc 224732, Int.ofNat 16695, Int.negSucc 18929, Int.ofNat 30200, Int.ofNat 44725, Int.negSucc 150,
    Int.negSucc 46120, Int.negSucc 9525, Int.ofNat 47351, Int.negSucc 6011, Int.negSucc 29455, Int.ofNat 11772, Int.ofNat 3204, Int.negSucc 23496,
    Int.ofNat 14031, Int.ofNat 42846, Int.negSucc 26624, Int.negSucc 86006, Int.ofNat 15975, Int.ofNat 218783, Int.ofNat 112786, Int.negSucc 403652,
    Int.negSucc 513065, Int.ofNat 190064, Int.ofNat 1839503, Int.negSucc 9281430, Int.ofNat 75486491, Int.negSucc 374701716, Int.ofNat 1255066533, Int.negSucc 2739732749,
    Int.ofNat 2810713695, Int.ofNat 3030832391, Int.negSucc 16422253945, Int.ofNat 29608552321, Int.negSucc 30758364330, Int.ofNat 18522996477, Int.negSucc 4061669151, Int.negSucc 3464972695
],
  [
    Int.ofNat 1554408120835, Int.negSucc 449592964340, Int.negSucc 3530731570773, Int.ofNat 3153874225695, Int.ofNat 657797634925, Int.negSucc 2934582205990, Int.ofNat 1981129585782, Int.negSucc 110175339074,
    Int.negSucc 647573960935, Int.ofNat 417348090400, Int.negSucc 65956773666, Int.negSucc 58431617922, Int.ofNat 46496318289, Int.negSucc 17703120812, Int.ofNat 4347606049, Int.negSucc 731415545,
    Int.ofNat 82740410, Int.negSucc 5660695, Int.ofNat 256238, Int.negSucc 20111, Int.ofNat 29213, Int.negSucc 28400, Int.negSucc 53166, Int.ofNat 277,
    Int.ofNat 43520, Int.ofNat 17365, Int.negSucc 41922, Int.negSucc 5098, Int.ofNat 32201, Int.negSucc 8533, Int.negSucc 6016, Int.ofNat 23323,
    Int.negSucc 18876, Int.negSucc 42988, Int.ofNat 37497, Int.ofNat 91877, Int.negSucc 37190, Int.negSucc 245158, Int.negSucc 78424, Int.ofNat 478299,
    Int.ofNat 493114, Int.negSucc 284436, Int.negSucc 2065601, Int.ofNat 11397885, Int.negSucc 91856324, Int.ofNat 458455817, Int.negSucc 1548760259, Int.ofNat 3431539752,
    Int.negSucc 3715856425, Int.negSucc 3104836474, Int.ofNat 19291289954, Int.negSucc 35718118087, Int.ofNat 37924878665, Int.negSucc 23843136477, Int.ofNat 6735701222, Int.ofNat 2239675936
],
  [
    Int.negSucc 1851593324993, Int.ofNat 449745329172, Int.ofNat 4361302018878, Int.negSucc 3767203178341, Int.negSucc 961609057928, Int.ofNat 3662853212414, Int.negSucc 2375981423282, Int.ofNat 56201254359,
    Int.ofNat 827556404145, Int.negSucc 505224284006, Int.ofNat 65798146948, Int.ofNat 80368478942, Int.negSucc 59950955484, Int.ofNat 22349243238, Int.negSucc 5420138053, Int.ofNat 903096319,
    Int.negSucc 101299203, Int.ofNat 6881346, Int.negSucc 294049, Int.ofNat 24393, Int.negSucc 42855, Int.ofNat 25211, Int.ofNat 63668, Int.negSucc 449,
    Int.negSucc 38855, Int.negSucc 27884, Int.ofNat 33350, Int.ofNat 20469, Int.negSucc 35261, Int.ofNat 3812, Int.ofNat 9793, Int.negSucc 22523,
    Int.ofNat 25182, Int.ofNat 42160, Int.negSucc 51762, Int.negSucc 97869, Int.ofNat 65887, Int.ofNat 276081, Int.ofNat 28633, Int.negSucc 570962,
    Int.negSucc 453510, Int.ofNat 409238, Int.ofNat 2331533, Int.negSucc 14076878, Int.ofNat 112488760, Int.negSucc 564294105, Int.ofNat 1921301408, Int.negSucc 4314250826,
    Int.ofNat 4889263840, Int.ofNat 3133847841, Int.negSucc 22831132629, Int.ofNat 43384280711, Int.negSucc 47012194248, Int.ofNat 30692203822, Int.negSucc 10303612166, Int.negSucc 477526823
],
  [
    Int.ofNat 1040041121411, Int.negSucc 244346392421, Int.negSucc 2464747321105, Int.ofNat 2117038039252, Int.ofNat 557309078957, Int.negSucc 2073554489175, Int.ofNat 1336141377874, Int.negSucc 24330852323,
    Int.negSucc 470256877738, Int.ofNat 284564490969, Int.negSucc 35727311794, Int.negSucc 46181343992, Int.ofNat 34114788429, Int.negSucc 12675253808, Int.ofNat 3067770061, Int.negSucc 510340955,
    Int.ofNat 57164075, Int.negSucc 3878604, Int.ofNat 164089, Int.negSucc 13743, Int.ofNat 24848, Int.negSucc 13330, Int.negSucc 35795, Int.ofNat 263,
    Int.ofNat 20572, Int.ofNat 16357, Int.negSucc 17132, Int.negSucc 12886, Int.ofNat 19508, Int.negSucc 1528, Int.negSucc 5754, Int.ofNat 12144,
    Int.negSucc 14404, Int.negSucc 22808, Int.ofNat 29759, Int.ofNat 53857, Int.negSucc 39090, Int.negSucc 153536, Int.negSucc 9834, Int.ofNat 320827,
    Int.ofNat 241824, Int.negSucc 236661, Int.negSucc 1297182, Int.ofNat 7955201, Int.negSucc 63481160, Int.ofNat 318718454, Int.negSucc 1086568400, Int.ofNat 2445176690,
    Int.negSucc 2790956607, Int.negSucc 1705828958, Int.ofNat 12809945052, Int.negSucc 24449731252, Int.ofNat 26583909455, Int.negSucc 17460750894, Int.ofNat 6007462364, Int.ofNat 56968541
]
]

private def cd_LL_l3b_c7_fst_p4 : List (List Int) := [
  [
    Int.negSucc 885806138314, Int.ofNat 180198630572, Int.ofNat 2149827453617, Int.negSucc 1806452490140, Int.negSucc 532580094454, Int.ofNat 1820446008410, Int.negSucc 1143227129796, Int.negSucc 3687013697,
    Int.ofNat 418792250026, Int.negSucc 244994112494, Int.ofNat 26275415234, Int.ofNat 42834729325, Int.negSucc 30540665700, Int.ofNat 11205908064, Int.negSucc 2691329050, Int.ofNat 445017128,
    Int.negSucc 49578048, Int.ofNat 3348436, Int.negSucc 136119, Int.ofNat 11847, Int.negSucc 23784, Int.ofNat 8549, Int.ofNat 30596, Int.negSucc 263,
    Int.negSucc 13297, Int.negSucc 16272, Int.ofNat 9196, Int.ofNat 15658, Int.negSucc 15607, Int.negSucc 764, Int.ofNat 5755, Int.negSucc 8632,
    Int.ofNat 13145, Int.ofNat 16483, Int.negSucc 27654, Int.negSucc 42105, Int.ofNat 40315, Int.ofNat 125579, Int.negSucc 12697, Int.negSucc 273646,
    Int.negSucc 162411, Int.ofNat 224473, Int.ofNat 1062855, Int.negSucc 6938067, Int.ofNat 55065931, Int.negSucc 277369533, Int.ofNat 950297800, Int.negSucc 2156289249,
    Int.ofNat 2527670901, Int.ofNat 1269198148, Int.negSucc 10861983859, Int.ofNat 21096267762, Int.negSucc 23239004185, Int.ofNat 15616473953, Int.negSucc 5858287867, Int.ofNat 663991593
],
  [
    Int.ofNat 417376941482, Int.ofNat 7576087088, Int.negSucc 1180601939641, Int.ofNat 862319015650, Int.ofNat 442847719920, Int.negSucc 1037989334187, Int.ofNat 556003350203, Int.ofNat 82615641651,
    Int.negSucc 257873340249, Int.ofNat 124150226267, Int.ofNat 1382041043, Int.negSucc 31786242192, Int.ofNat 19310602371, Int.negSucc 6639699664, Int.ofNat 1528209154, Int.negSucc 244005201,
    Int.ofNat 26313335, Int.negSucc 1726887, Int.ofNat 52088, Int.negSucc 6053, Int.ofNat 19891, Int.ofNat 5260, Int.negSucc 14779, Int.ofNat 251,
    Int.negSucc 7730, Int.ofNat 15426, Int.ofNat 13544, Int.negSucc 22895, Int.ofNat 4017, Int.ofNat 7206, Int.negSucc 5543, Int.negSucc 1600,
    Int.negSucc 9100, Int.ofNat 1984, Int.ofNat 20678, Int.ofNat 7364, Int.negSucc 42261, Int.negSucc 41980, Int.ofNat 75810, Int.ofNat 130250,
    Int.negSucc 67775, Int.negSucc 181669, Int.negSucc 361772, Int.ofNat 3807849, Int.negSucc 29255661, Int.ofNat 150294011, Int.negSucc 530148855, Int.ofNat 1260285504,
    Int.negSucc 1690006039, Int.ofNat 10514425, Int.ofNat 4957998638, Int.negSucc 10842631624, Int.ofNat 12929266756, Int.negSucc 9827015169, Int.ofNat 5217903263, Int.negSucc 2673680124
],
  [
    Int.ofNat 786367603200, Int.negSucc 375845180691, Int.negSucc 1517184822623, Int.ofNat 1577640049293, Int.ofNat 24844742613, Int.negSucc 1195399523579, Int.ofNat 974429740793, Int.negSucc 185515154020,
    Int.negSucc 230452883277, Int.ofNat 197153258396, Int.negSucc 55450731427, Int.negSucc 10941642485, Int.ofNat 15627030829, Int.negSucc 6774197435, Int.ofNat 1782074533, Int.negSucc 314948519,
    Int.ofNat 37119584, Int.negSucc 2624375, Int.ofNat 148963, Int.negSucc 9418, Int.ofNat 844, Int.negSucc 29272, Int.negSucc 26314, Int.negSucc 64,
    Int.ofNat 44475, Int.negSucc 3664, Int.negSucc 49895, Int.ofNat 22319, Int.ofNat 21645, Int.negSucc 15303, Int.ofNat 1499, Int.ofNat 20893,
    Int.negSucc 4886, Int.negSucc 37395, Int.ofNat 6696, Int.ofNat 66497, Int.ofNat 18517, Int.negSucc 151608, Int.negSucc 151719, Int.ofNat 239862,
    Int.ofNat 481011, Int.negSucc 22102, Int.negSucc 1268060, Int.ofNat 4901655, Int.negSucc 41159194, Int.ofNat 200476848, Int.negSucc 651315626, Int.ofNat 1344028919,
    Int.negSucc 1079119134, Int.negSucc 2547187865, Int.ofNat 10016084417, Int.negSucc 16621586783, Int.ofNat 16009793016, Int.negSucc 8100682895, Int.negSucc 535884547, Int.ofNat 4921225957
],
  [
    Int.negSucc 1186298857295, Int.ofNat 411544184746, Int.ofNat 2570570555149, Int.negSucc 2398736768348, Int.negSucc 360041808068, Int.ofNat 2106287220628, Int.negSucc 1499141368841, Int.ofNat 143920926077,
    Int.ofNat 449424002601, Int.negSucc 312066935897, Int.ofNat 60519207911, Int.ofNat 36009537090, Int.negSucc 31844963788, Int.ofNat 12504800752, Int.negSucc 3125589792, Int.ofNat 532812679,
    Int.negSucc 60961391, Int.ofNat 4209796, Int.negSucc 204471, Int.ofNat 15000, Int.negSucc 15870, Int.ofNat 28546, Int.ofNat 40307, Int.negSucc 117,
    Int.negSucc 43569, Int.negSucc 7513, Int.ofNat 45221, Int.negSucc 7589, Int.negSucc 27044, Int.ofNat 11578, Int.ofNat 2497, Int.negSucc 21993,
    Int.ofNat 12256, Int.ofNat 40023, Int.negSucc 22958, Int.negSucc 79349, Int.ofNat 11170, Int.ofNat 199819, Int.ofNat 111512, Int.negSucc 364058,
    Int.negSucc 483096, Int.ofNat 160922, Int.ofNat 1679290, Int.negSucc 8300092, Int.ofNat 67654734, Int.negSucc 335383560, Int.ofNat 1121037288, Int.negSucc 2438168621,
    Int.ofNat 2466694201, Int.ofNat 2819780928, Int.negSucc 14841160238, Int.ofNat 26591834925, Int.negSucc 27479182666, Int.ofNat 16370182849, Int.negSucc 3322368192, Int.negSucc 3455907492
],
  [
    Int.ofNat 1541997736003, Int.negSucc 457022594493, Int.negSucc 3482568229011, Int.ofNat 3127365324425, Int.ofNat 629680578232, Int.negSucc 2889678866749, Int.ofNat 1963246941157, Int.negSucc 118932245506,
    Int.negSucc 635189825382, Int.ofNat 412977829288, Int.negSucc 67069966592, Int.negSucc 56582590651, Int.ofNat 45538838612, Int.negSucc 17399777100, Int.ofNat 4281904215, Int.negSucc 721486674,
    Int.ofNat 81727966, Int.negSucc 5597728, Int.ofNat 255628, Int.negSucc 19894, Int.ofNat 27945, Int.negSucc 29280, Int.negSucc 52699, Int.ofNat 260,
    Int.ofNat 44840, Int.ofNat 16302, Int.negSucc 43717, Int.negSucc 3208, Int.ofNat 32342, Int.negSucc 9281, Int.negSucc 5631, Int.ofNat 23812,
    Int.negSucc 18379, Int.negSucc 43807, Int.ofNat 36286, Int.ofNat 92630, Int.negSucc 34121, Int.negSucc 245249, Int.negSucc 86117, Int.ofNat 474323,
    Int.ofNat 506370, Int.negSucc 273122, Int.negSucc 2065674, Int.ofNat 11242693, Int.negSucc 90728619, Int.ofNat 452459939, Int.negSucc 1526578966, Int.ofNat 3375036943,
    Int.negSucc 3626732703, Int.negSucc 3152554073, Int.ofNat 19156330440, Int.negSucc 35325422138, Int.ofNat 37386239272, Int.negSucc 23358619506, Int.ofNat 6389106623, Int.ofNat 2503082579
],
  [
    Int.negSucc 1962831781686, Int.ofNat 567409962351, Int.ofNat 4459007839440, Int.negSucc 3982598519241, Int.negSucc 831287593916, Int.ofNat 3706261894588, Int.negSucc 2501734042921, Int.ofNat 138849166248,
    Int.ofNat 817931066407, Int.negSucc 527036707819, Int.ofNat 83240253499, Int.ofNat 73824081431, Int.negSucc 58730040501, Int.ofNat 22359271398, Int.negSucc 5490831951, Int.ofNat 923713032,
    Int.negSucc 104490648, Int.ofNat 7148561, Int.negSucc 323524, Int.ofNat 25397, Int.negSucc 36918, Int.ofNat 35830, Int.ofNat 67137, Int.negSucc 351,
    Int.negSucc 54907, Int.negSucc 21955, Int.ofNat 52876, Int.ofNat 6490, Int.negSucc 40651, Int.ofNat 10752, Int.ofNat 7607, Int.negSucc 29431,
    Int.ofNat 23846, Int.ofNat 54251, Int.negSucc 47375, Int.negSucc 115976, Int.ofNat 47041, Int.ofNat 309516, Int.ofNat 98793, Int.negSucc 603977,
    Int.negSucc 622190, Int.ofNat 359430, Int.ofNat 2607869, Int.negSucc 14394532, Int.ofNat 116002997, Int.negSucc 578982585, Int.ofNat 1955980005, Int.negSucc 4334013722,
    Int.ofNat 4693901111, Int.ofNat 3918569341, Int.negSucc 24359568838, Int.ofNat 45106188721, Int.negSucc 47896441166, Int.ofNat 30116358295, Int.negSucc 8513874073, Int.negSucc 2820129270
],
  [
    Int.ofNat 1376227274057, Int.negSucc 268563727451, Int.negSucc 3360731937089, Int.ofNat 2807958222970, Int.ofNat 851096819784, Int.negSucc 2850542057819, Int.ofNat 1778304658542, Int.ofNat 15698563738,
    Int.negSucc 658117736197, Int.ofNat 381707708017, Int.negSucc 39126060646, Int.negSucc 67980300162, Int.ofNat 48055873164, Int.negSucc 17577602546, Int.ofNat 4213430645, Int.negSucc 695628996,
    Int.ofNat 77390660, Int.negSucc 5220665, Int.ofNat 209995, Int.negSucc 18465, Int.ofNat 38023, Int.negSucc 12138, Int.negSucc 47580, Int.ofNat 424,
    Int.ofNat 18934, Int.ofNat 26238, Int.negSucc 12084, Int.negSucc 26240, Int.ofNat 23837, Int.ofNat 2031, Int.negSucc 9291, Int.ofNat 12713,
    Int.negSucc 20782, Int.negSucc 24407, Int.ofNat 43908, Int.ofNat 63878, Int.negSucc 65503, Int.negSucc 192986, Int.ofNat 28336, Int.ofNat 425310,
    Int.ofNat 234540, Int.negSucc 358108, Int.negSucc 1634160, Int.ofNat 10845699, Int.negSucc 85960826, Int.ofNat 433349924, Int.negSucc 1486580276, Int.ofNat 3380218899,
    Int.negSucc 3988615704, Int.negSucc 1896864435, Int.ofNat 16855932465, Int.negSucc 32887333231, Int.ofNat 36349151074, Int.negSucc 24566778980, Int.ofNat 9404650011, Int.negSucc 1322635629
],
  [
    Int.negSucc 523395303798, Int.negSucc 80833825847, Int.ofNat 1609790842098, Int.negSucc 1089956997137, Int.negSucc 703355259170, Int.ofNat 1440661135808, Int.negSucc 710604320187, Int.negSucc 165983704205,
    Int.ofNat 370075709699, Int.negSucc 162406328379, Int.negSucc 12348385965, Int.ofNat 48810060990, Int.negSucc 28010856518, Int.ofNat 9374987519, Int.negSucc 2117010595, Int.ofNat 332457261,
    Int.negSucc 35274904, Int.ofNat 2280585, Int.negSucc 56025, Int.ofNat 7954, Int.negSucc 31642, Int.negSucc 13761, Int.ofNat 18813, Int.negSucc 414,
    Int.ofNat 20490, Int.negSucc 25328, Int.negSucc 30775, Int.ofNat 40679, Int.negSucc 2463, Int.negSucc 14318, Int.ofNat 9135, Int.ofNat 6378,
    Int.ofNat 13653, Int.negSucc 10010, Int.negSucc 31831, Int.ofNat 387, Int.ofNat 70941, Int.ofNat 39384, Int.negSucc 148925, Int.negSucc 164348,
    Int.ofNat 196293, Int.ofNat 286360, Int.ofNat 346433, Int.negSucc 5190630, Int.ofNat 39239608, Int.negSucc 203589807, Int.ofNat 728357022, Int.negSucc 1768827690,
    Int.ofNat 2504180623, Int.negSucc 482561133, Int.negSucc 6093985960, Int.ofNat 14292835008, Int.negSucc 17740216325, Int.ofNat 14227406788, Int.negSucc 8438876146, Int.ofNat 5173761066
]
]

private def cd_LL_l3b_c7_fst_p5 : List (List Int) := [
  [
    Int.negSucc 128094006377, Int.ofNat 217460704560, Int.negSucc 36066949074, Int.negSucc 238152098311, Int.ofNat 320152730613, Int.negSucc 109746766213, Int.negSucc 129444457712, Int.ofNat 166853242381,
    Int.negSucc 64744907211, Int.negSucc 17395192105, Int.ofNat 32282726838, Int.negSucc 17819922949, Int.ofNat 5766795053, Int.negSucc 1193514290, Int.ofNat 149119290, Int.negSucc 6677463,
    Int.negSucc 1057812, Int.ofNat 175505, Int.negSucc 44620, Int.ofNat 738, Int.ofNat 14533, Int.ofNat 20460, Int.ofNat 3673, Int.ofNat 226,
    Int.negSucc 30890, Int.ofNat 13703, Int.ofNat 38330, Int.negSucc 29849, Int.negSucc 9163, Int.ofNat 14059, Int.negSucc 5027, Int.negSucc 12978,
    Int.negSucc 4113, Int.ofNat 22565, Int.ofNat 11830, Int.negSucc 31906, Int.negSucc 42320, Int.ofNat 53737, Int.ofNat 142678, Int.negSucc 36853,
    Int.negSucc 322132, Int.negSucc 124626, Int.ofNat 441426, Int.ofNat 111702, Int.ofNat 1113528, Int.ofNat 459096, Int.negSucc 33083571, Int.ofNat 193744826,
    Int.negSucc 667234779, Int.ofNat 1442971904, Int.negSucc 1901828437, Int.ofNat 1183008423, Int.ofNat 736130865, Int.negSucc 2851179127, Int.ofNat 4239065094, Int.negSucc 4789946771
],
  [
    Int.ofNat 1135772816291, Int.negSucc 484083436544, Int.negSucc 2297825019225, Int.ofNat 2285713535242, Int.ofNat 157813803236, Int.negSucc 1841058433902, Int.ofNat 1418409656433, Int.negSucc 216557386990,
    Int.negSucc 371318102117, Int.ofNat 290290010153, Int.negSucc 71344779400, Int.negSucc 23175622962, Int.ofNat 25696784837, Int.negSucc 10648047931, Int.ofNat 2739159086, Int.negSucc 476695142,
    Int.ofNat 55489088, Int.negSucc 3885230, Int.ofNat 207496, Int.negSucc 13902, Int.ofNat 6736, Int.negSucc 36377, Int.negSucc 38237, Int.negSucc 11,
    Int.ofNat 55344, Int.negSucc 362, Int.negSucc 60706, Int.ofNat 22377, Int.ofNat 29142, Int.negSucc 17752, Int.ofNat 366, Int.ofNat 26576,
    Int.negSucc 8903, Int.negSucc 47815, Int.ofNat 14531, Int.ofNat 88118, Int.ofNat 11963, Int.negSucc 208050, Int.negSucc 174766, Int.ofNat 347273,
    Int.ofNat 603053, Int.negSucc 80148, Int.negSucc 1743163, Int.ofNat 7421901, Int.negSucc 61550136, Int.ofNat 302008883, Int.negSucc 993057767, Int.ofNat 2096424807,
    Int.negSucc 1875656013, Int.negSucc 3292329947, Int.ofNat 14364862847, Int.negSucc 24580394890, Int.ofNat 24381061731, Int.negSucc 13268632136, Int.ofNat 787467105, Int.ofNat 5607881500
],
  [
    Int.negSucc 1858510788933, Int.ofNat 660964875765, Int.ofNat 3997772466882, Int.negSucc 3756016788993, Int.negSucc 530399681247, Int.ofNat 3268197123905, Int.negSucc 2345584139340, Int.ofNat 239658580954,
    Int.ofNat 693469312184, Int.negSucc 487370321308, Int.ofNat 97226036289, Int.ofNat 54379100130, Int.negSucc 49026807964, Int.ofNat 19352126943, Int.negSucc 4851074495, Int.ofNat 828709498,
    Int.negSucc 94987011, Int.ofNat 6569100, Int.negSucc 322447, Int.ofNat 23417, Int.negSucc 23339, Int.ofNat 46352, Int.ofNat 63084, Int.negSucc 161,
    Int.negSucc 70712, Int.negSucc 10409, Int.ofNat 73981, Int.negSucc 14610, Int.negSucc 42954, Int.ofNat 19339, Int.ofNat 3415, Int.negSucc 35449,
    Int.ofNat 18691, Int.ofNat 64412, Int.negSucc 34626, Int.negSucc 126499, Int.ofNat 13419, Int.ofNat 316061, Int.ofNat 186948, Int.negSucc 570120,
    Int.negSucc 782150, Int.ofNat 238795, Int.ofNat 2655238, Int.negSucc 12908818, Int.ofNat 105410581, Int.negSucc 521989381, Int.ofNat 1741819438, Int.negSucc 3776903647,
    Int.ofNat 3776915344, Int.ofNat 4524332177, Int.negSucc 23278909767, Int.ofNat 41501723648, Int.negSucc 42702984630, Int.ofNat 25213281508, Int.negSucc 4773937842, Int.negSucc 5828252532
],
  [
    Int.ofNat 1530640527175, Int.negSucc 365685279902, Int.negSucc 3616379985497, Int.ofNat 3114936624158, Int.ofNat 807586393659, Int.negSucc 3039829812315, Int.ofNat 1965275521238, Int.negSucc 41123247694,
    Int.negSucc 688103484557, Int.ofNat 418224228711, Int.negSucc 53484760762, Int.negSucc 67203063224, Int.ofNat 49883766939, Int.negSucc 18564961515, Int.ofNat 4497779079, Int.negSucc 748819157,
    Int.ofNat 83934961, Int.negSucc 5698383, Int.ofNat 242284, Int.negSucc 20195, Int.ofNat 35999, Int.negSucc 20228, Int.negSucc 52656, Int.ofNat 380,
    Int.ofNat 31196, Int.ofNat 23562, Int.negSucc 26389, Int.negSucc 17945, Int.ofNat 28929, Int.negSucc 2700, Int.negSucc 8283, Int.ofNat 18245,
    Int.negSucc 21008, Int.negSucc 34208, Int.ofNat 43294, Int.ofNat 80082, Int.negSucc 56001, Int.negSucc 227091, Int.negSucc 19062, Int.ofNat 472079,
    Int.ofNat 365379, Int.negSucc 343309, Int.negSucc 1918215, Int.ofNat 11672356, Int.negSucc 93208457, Int.ofNat 467773394, Int.negSucc 1593701026, Int.ofNat 3582541027,
    Int.negSucc 4074688593, Int.negSucc 2550480801, Int.ofNat 18863058127, Int.negSucc 35923645244, Int.ofNat 38993759612, Int.negSucc 25534941778, Int.ofNat 8679742098, Int.ofNat 238992032
],
  [
    Int.negSucc 768416389848, Int.negSucc 43258177185, Int.ofNat 2226689396814, Int.negSucc 1591115278457, Int.negSucc 876129277048, Int.ofNat 1968119848439, Int.negSucc 1029129640930, Int.negSucc 177732879670,
    Int.ofNat 493948963993, Int.negSucc 231329548052, Int.negSucc 6906136957, Int.ofNat 62197775305, Int.negSucc 37111383482, Int.ofNat 12655004553, Int.negSucc 2895958674, Int.ofNat 460105540,
    Int.negSucc 49380333, Int.ofNat 3226576, Int.negSucc 92078, Int.ofNat 11293, Int.negSucc 39373, Int.negSucc 12628, Int.ofNat 27324, Int.negSucc 504,
    Int.ofNat 18668, Int.negSucc 30859, Int.negSucc 30603, Int.ofNat 47068, Int.negSucc 6338, Int.negSucc 15437, Int.ofNat 11102, Int.ofNat 4742,
    Int.ofNat 17675, Int.negSucc 6744, Int.negSucc 40495, Int.negSucc 9604, Int.ofNat 85179, Int.ofNat 71840, Int.negSucc 161700, Int.negSucc 240215,
    Int.ofNat 170512, Int.ofNat 358520, Int.ofNat 621984, Int.negSucc 7181226, Int.ofNat 54910327, Int.negSucc 282912865, Int.ofNat 1002146142, Int.negSucc 2397680534,
    Int.ofNat 3269553301, Int.negSucc 212219492, Int.negSucc 9077274223, Int.ofNat 20247947615, Int.negSucc 24430903560, Int.ofNat 18874558956, Int.negSucc 10385347442, Int.ofNat 5670612402
],
  [
    Int.ofNat 118473675720, Int.ofNat 228961423124, Int.negSucc 746248033189, Int.ofNat 272114410450, Int.ofNat 596344765816, Int.negSucc 736634762111, Int.ofNat 200334235272, Int.ofNat 221802507676,
    Int.negSucc 221684090330, Int.ofNat 56609084948, Int.ofNat 34144598388, Int.negSucc 37479214529, Int.ofNat 17548394337, Int.negSucc 5219234629, Int.ofNat 1071674656, Int.negSucc 153431893,
    Int.ofNat 14711245, Int.negSucc 855992, Int.negSucc 14764, Int.negSucc 2873, Int.ofNat 26943, Int.ofNat 24274, Int.negSucc 5085, Int.ofNat 384,
    Int.negSucc 36520, Int.ofNat 23406, Int.ofNat 47690, Int.negSucc 44553, Int.negSucc 7043, Int.ofNat 18836, Int.negSucc 8517, Int.negSucc 14354,
    Int.negSucc 9710, Int.ofNat 24478, Int.ofNat 24627, Int.negSucc 28503, Int.negSucc 69054, Int.ofNat 30243, Int.ofNat 192767, Int.ofNat 40192,
    Int.negSucc 373133, Int.negSucc 237714, Int.ofNat 238268, Int.ofNat 2402134, Int.negSucc 16420807, Int.ofNat 90735101, Int.negSucc 352529908, Int.ofNat 956820997,
    Int.negSucc 1703520437, Int.ofNat 1495408802, Int.ofNat 1014983336, Int.negSucc 5290884184, Int.ofNat 8524525837, Int.negSucc 8844074376, Int.ofNat 7508250393, Int.negSucc 6548768633
],
  [
    Int.ofNat 652605879797, Int.negSucc 401949510104, Int.negSucc 1095906263795, Int.ofNat 1298428238581, Int.negSucc 166209172477, Int.negSucc 816603492338, Int.ofNat 791803131674, Int.negSucc 232697507712,
    Int.negSucc 132309015417, Int.ofNat 155134734750, Int.negSucc 59416984568, Int.ofNat 2215796516, Int.ofNat 8178681801, Int.negSucc 4298208920, Int.ofNat 1225723448, Int.negSucc 227962921,
    Int.ofNat 27930647, Int.negSucc 2032753, Int.ofNat 135354, Int.negSucc 7358, Int.negSucc 7753, Int.negSucc 33336, Int.negSucc 21485, Int.negSucc 177,
    Int.ofNat 50536, Int.negSucc 10594, Int.negSucc 58813, Int.ofNat 33629, Int.ofNat 21212, Int.negSucc 19365, Int.ofNat 4000, Int.ofNat 22857,
    Int.negSucc 1225, Int.negSucc 40527, Int.negSucc 1888, Int.ofNat 67331, Int.ofNat 38017, Int.negSucc 142555, Int.negSucc 193891, Int.ofNat 197783,
    Int.ofNat 539674, Int.ofNat 55550, Int.negSucc 1187711, Int.ofNat 3543385, Int.negSucc 30936021, Int.ofNat 147292033, Int.negSucc 460321425, Int.ofNat 877593034,
    Int.negSucc 409752169, Int.negSucc 2706348678, Int.ofNat 8468093549, Int.negSucc 12915691987, Int.ofNat 11359445050, Int.negSucc 4319270859, Int.negSucc 2837287866, Int.ofNat 6382481103
],
  [
    Int.negSucc 1380491619156, Int.ofNat 585024728389, Int.ofNat 2799018221617, Int.negSucc 2778609063739, Int.negSucc 198792403894, Int.ofNat 2244292106967, Int.negSucc 1724656736091, Int.ofNat 260278082483,
    Int.ofNat 453524691152, Int.negSucc 353153925384, Int.ofNat 86216812782, Int.ofNat 28590900507, Int.negSucc 31412375499, Int.ofNat 12991745785, Int.negSucc 3338804888, Int.ofNat 580653535,
    Int.negSucc 67552356, Int.ofNat 4727781, Int.negSucc 251767, Int.ofNat 16915, Int.negSucc 8503, Int.ofNat 43877, Int.ofNat 46489, Int.ofNat 9,
    Int.negSucc 66760, Int.ofNat 158, Int.ofNat 73136, Int.negSucc 26635, Int.negSucc 35300, Int.ofNat 21328, Int.negSucc 342, Int.negSucc 32096,
    Int.ofNat 10927, Int.ofNat 57763, Int.negSucc 17941, Int.negSucc 106651, Int.negSucc 13695, Int.ofNat 252253, Int.ofNat 209884, Int.negSucc 422146,
    Int.negSucc 727745, Int.ofNat 100176, Int.ofNat 2113699, Int.negSucc 9040640, Int.ofNat 74932304, Int.negSucc 367793592, Int.ofNat 1210021027, Int.negSucc 2557009052,
    Int.ofNat 2297931336, Int.ofNat 3979591362, Int.negSucc 17454166751, Int.ofNat 29909400287, Int.negSucc 29706264947, Int.ofNat 16217287487, Int.negSucc 1046465802, Int.negSucc 6730370792
]
]

private def cd_LL_l3b_c7_fst_p6 : List (List Int) := [
  [
    Int.ofNat 1377552831244, Int.negSucc 412153027241, Int.negSucc 3104159501183, Int.ofNat 2793383938517, Int.ofNat 554500190965, Int.negSucc 2573971695488, Int.ofNat 1753153111217, Int.negSucc 109632521452,
    Int.negSucc 564917571103, Int.ofNat 368571665988, Int.negSucc 60493135077, Int.negSucc 50062950701, Int.ofNat 40476539836, Int.negSucc 15487310135, Int.ofNat 3814382785, Int.negSucc 643108538,
    Int.ofNat 72888620, Int.negSucc 4994523, Int.ofNat 228871, Int.negSucc 17753, Int.ofNat 24601, Int.negSucc 26546, Int.negSucc 47064, Int.ofNat 227,
    Int.ofNat 40644, Int.ofNat 14239, Int.negSucc 39803, Int.negSucc 2217, Int.ofNat 29032, Int.negSucc 8577, Int.negSucc 4912, Int.ofNat 21509,
    Int.negSucc 16297, Int.negSucc 39543, Int.ofNat 32096, Int.ofNat 83274, Int.negSucc 29509, Int.negSucc 219814, Int.negSucc 79855, Int.ofNat 423685,
    Int.ofNat 458406, Int.negSucc 240819, Int.negSucc 1851199, Int.ofNat 10021187, Int.negSucc 80914490, Int.ofNat 403387681, Int.negSucc 1360331675, Int.ofNat 3004889462,
    Int.negSucc 3219086198, Int.negSucc 2841812238, Int.ofNat 17120114792, Int.negSucc 31520420967, Int.ofNat 33316405361, Int.negSucc 20764274859, Int.ofNat 5604929151, Int.ofNat 2334912805
],
  [
    Int.negSucc 543782563062, Int.negSucc 148798640335, Int.ofNat 1789984890337, Int.negSucc 1140226679878, Int.negSucc 865248298610, Int.ofNat 1623088385653, Int.negSucc 750432192923, Int.negSucc 229132457126,
    Int.ofNat 426923989432, Int.negSucc 174838935519, Int.negSucc 22474837554, Int.ofNat 58843401579, Int.negSucc 32550349116, Int.ofNat 10693078050, Int.negSucc 2381762686, Int.ofNat 369460616,
    Int.negSucc 38718526, Int.ofNat 2473956, Int.negSucc 49763, Int.ofNat 8594, Int.negSucc 38960, Int.negSucc 20807, Int.ofNat 19800, Int.negSucc 519,
    Int.ofNat 31097, Int.negSucc 31752, Int.negSucc 44503, Int.ofNat 53138, Int.negSucc 220, Int.negSucc 19674, Int.ofNat 11475, Int.ofNat 10598,
    Int.ofNat 16222, Int.negSucc 17235, Int.negSucc 38431, Int.ofNat 9145, Int.ofNat 90010, Int.ofNat 28870, Int.negSucc 203664, Int.negSucc 171670,
    Int.ofNat 305072, Int.ofNat 350709, Int.ofNat 262491, Int.negSucc 5770396, Int.ofNat 43087534, Int.negSucc 225258135, Int.ofNat 814466881, Int.negSucc 2008928652,
    Int.ofNat 2951452971, Int.negSucc 927850675, Int.negSucc 6219233281, Int.ofNat 15482030626, Int.negSucc 19818515931, Int.ofNat 16511839565, Int.negSucc 10489971740, Int.ofNat 7029861446
],
  [
    Int.negSucc 407043898266, Int.ofNat 602753813492, Int.ofNat 45394140264, Int.negSucc 767416338117, Int.ofNat 834184011281, Int.negSucc 176724854465, Int.negSucc 427879683960, Int.ofNat 453014375711,
    Int.negSucc 147951857753, Int.negSucc 63592912228, Int.ofNat 89448982858, Int.negSucc 45551563457, Int.ofNat 13628877912, Int.negSucc 2494890566, Int.ofNat 225602439, Int.ofNat 11538468,
    Int.negSucc 6179901, Int.ofNat 700069, Int.negSucc 130289, Int.ofNat 2796, Int.ofNat 37894, Int.ofNat 56152, Int.ofNat 12018, Int.ofNat 597,
    Int.negSucc 84800, Int.ofNat 36141, Int.ofNat 104739, Int.negSucc 80043, Int.negSucc 25933, Int.ofNat 38141, Int.negSucc 13273, Int.negSucc 35831,
    Int.negSucc 10298, Int.ofNat 62399, Int.ofNat 30293, Int.negSucc 89483, Int.negSucc 112276, Int.ofNat 154353, Int.ofNat 386741, Int.negSucc 118362,
    Int.negSucc 885911, Int.negSucc 323579, Int.ofNat 1270026, Int.negSucc 159252, Int.ofNat 6697237, Int.negSucc 17250469, Int.negSucc 26497391, Int.ofNat 382510120,
    Int.negSucc 1643988077, Int.ofNat 4004504911, Int.negSucc 5890735433, Int.ofNat 4620564570, Int.ofNat 449918881, Int.negSucc 6703833061, Int.ofNat 11124821583, Int.negSucc 12967707587
],
  [
    Int.ofNat 810330525742, Int.negSucc 560951318746, Int.negSucc 1248644285281, Int.ofNat 1604781059144, Int.negSucc 334734689294, Int.negSucc 893420009789, Int.ofNat 971575776486, Int.negSucc 343032254468,
    Int.negSucc 123790275907, Int.ofNat 186800615334, Int.negSucc 82982220347, Int.ofNat 10512130112, Int.ofNat 6864368934, Int.negSucc 4427609206, Int.ofNat 1347993992, Int.negSucc 260102697,
    Int.ofNat 32705943, Int.negSucc 2424272, Int.ofNat 176127, Int.negSucc 8821, Int.negSucc 15436, Int.negSucc 47606, Int.negSucc 26434, Int.negSucc 306,
    Int.ofNat 72111, Int.negSucc 18343, Int.negSucc 84985, Int.ofNat 52135, Int.ofNat 28571, Int.negSucc 28625, Int.ofNat 6861, Int.ofNat 32172,
    Int.ofNat 422, Int.negSucc 56845, Int.negSucc 7460, Int.ofNat 91948, Int.ofNat 62767, Int.negSucc 188507, Int.negSucc 287455, Int.ofNat 244705,
    Int.ofNat 766620, Int.ofNat 119743, Int.negSucc 1567750, Int.ofNat 4039424, Int.negSucc 36199206, Int.ofNat 169779341, Int.negSucc 516471145, Int.ofNat 926308352,
    Int.negSucc 175020680, Int.negSucc 3767451495, Int.ofNat 10621705426, Int.negSucc 15433627007, Int.ofNat 12780900310, Int.negSucc 3711920685, Int.negSucc 5166762747, Int.ofNat 9504057238
],
  [
    Int.negSucc 630736802244, Int.ofNat 157547246669, Int.ofNat 1477784213868, Int.negSucc 1282756915875, Int.negSucc 318554688954, Int.ofNat 1239269686222, Int.negSucc 808553100586, Int.ofNat 22943248577,
    Int.ofNat 279059716574, Int.negSucc 171693120771, Int.ofNat 23060213445, Int.ofNat 26832195246, Int.negSucc 20190928702, Int.ofNat 7549309312, Int.negSucc 1834129339, Int.ofNat 306023724,
    Int.negSucc 34368419, Int.ofNat 2337093, Int.negSucc 100732, Int.ofNat 8287, Int.negSucc 14190, Int.ofNat 9024, Int.ofNat 21671, Int.negSucc 147,
    Int.negSucc 13893, Int.negSucc 9134, Int.ofNat 12200, Int.ofNat 6244, Int.negSucc 12168, Int.ofNat 1620, Int.ofNat 3203, Int.negSucc 7938,
    Int.ofNat 8441, Int.ofNat 14819, Int.negSucc 17273, Int.negSucc 33924, Int.ofNat 21351, Int.ofNat 94853, Int.ofNat 13033, Int.negSucc 194434,
    Int.negSucc 161263, Int.ofNat 135840, Int.ofNat 800755, Int.negSucc 4769921, Int.ofNat 38163346, Int.negSucc 191303569, Int.ofNat 650613255, Int.negSucc 1458157005,
    Int.ofNat 1642068784, Int.ofNat 1096111701, Int.negSucc 7784834863, Int.ofNat 14736273441, Int.negSucc 15921522386, Int.ofNat 10339209054, Int.negSucc 3394455413, Int.negSucc 273545939
],
  [
    Int.ofNat 238914583033, Int.ofNat 213779231174, Int.negSucc 1055446967619, Int.ofNat 518856789890, Int.ofNat 688095613057, Int.negSucc 1002316764482, Int.ofNat 357522699793, Int.ofNat 230453500492,
    Int.negSucc 284727096229, Int.ofNat 90798313436, Int.ofNat 31958774464, Int.negSucc 44472544352, Int.ofNat 22196732031, Int.negSucc 6879880759, Int.ofNat 1463817021, Int.negSucc 217398094,
    Int.ofNat 21749809, Int.negSucc 1326301, Int.ofNat 2529, Int.negSucc 4531, Int.ofNat 31052, Int.ofNat 24047, Int.negSucc 9282, Int.ofNat 433,
    Int.negSucc 36122, Int.ofNat 26400, Int.ofNat 48241, Int.negSucc 48246, Int.negSucc 5258, Int.ofNat 19630, Int.negSucc 9585, Int.negSucc 13751,
    Int.negSucc 11790, Int.ofNat 23220, Int.ofNat 29158, Int.negSucc 24035, Int.negSucc 76880, Int.ofNat 14900, Int.ofNat 201530, Int.ofNat 77531,
    Int.negSucc 365590, Int.negSucc 275883, Int.ofNat 107763, Int.ofNat 3399773, Int.negSucc 24241470, Int.ofNat 130423565, Int.negSucc 490041035, Int.ofNat 1274621012,
    Int.negSucc 2097484258, Int.ofNat 1384158232, Int.ofNat 2475740019, Int.negSucc 8250224967, Int.ofNat 11883734156, Int.negSucc 11216175589, Int.ofNat 8552424299, Int.negSucc 6876936903
],
  [
    Int.ofNat 47780126821, Int.negSucc 326942001772, Int.ofNat 459054244251, Int.ofNat 59197616170, Int.negSucc 629520553287, Int.ofNat 519993197302, Int.ofNat 2208573581, Int.negSucc 277219797067,
    Int.ofNat 185085826239, Int.negSucc 16671732440, Int.negSucc 48623908909, Int.ofNat 37489451111, Int.negSucc 15229816339, Int.ofNat 4059303351, Int.negSucc 746992925, Int.ofNat 93718106,
    Int.negSucc 7454753, Int.ofNat 331016, Int.ofNat 48670, Int.ofNat 976, Int.negSucc 28504, Int.negSucc 32322, Int.negSucc 405, Int.negSucc 423,
    Int.ofNat 48726, Int.negSucc 25734, Int.negSucc 61819, Int.ofNat 52379, Int.ofNat 12288, Int.negSucc 23443, Int.ofNat 9401, Int.ofNat 19906,
    Int.ofNat 9259, Int.negSucc 34337, Int.negSucc 24743, Int.ofNat 45060, Int.ofNat 77628, Int.negSucc 65738, Int.negSucc 238826, Int.ofNat 10256,
    Int.ofNat 503724, Int.ofNat 248240, Int.negSucc 534201, Int.negSucc 1473709, Int.ofNat 8381655, Int.negSucc 52275575, Int.ofNat 231326074, Int.negSucc 721582555,
    Int.ofNat 1575298575, Int.negSucc 2155793528, Int.ofNat 1134653410, Int.ofNat 1957457383, Int.negSucc 5536113635, Int.ofNat 7625798198, Int.negSucc 8113670355, Int.ofNat 8061961705
],
  [
    Int.negSucc 147352601591, Int.ofNat 228385782738, Int.negSucc 2028740943, Int.negSucc 276582011106, Int.ofNat 323114190477, Int.negSucc 83823404198, Int.negSucc 152986346809, Int.ofNat 172901159689,
    Int.negSucc 60227283992, Int.negSucc 22061502518, Int.ofNat 33896766188, Int.negSucc 17767805692, Int.ofNat 5475611235, Int.negSucc 1052903525, Int.ofNat 110313787, Int.ofNat 397356,
    Int.negSucc 1911959, Int.ofNat 237003, Int.negSucc 48492, Int.ofNat 960, Int.ofNat 14674, Int.ofNat 21350, Int.ofNat 4310, Int.ofNat 230,
    Int.negSucc 32239, Int.ofNat 13938, Int.ofNat 39885, Int.negSucc 30684, Int.negSucc 9755, Int.ofNat 14561, Int.negSucc 5116, Int.negSucc 13595,
    Int.negSucc 4048, Int.ofNat 23662, Int.ofNat 11808, Int.negSucc 33767, Int.negSucc 43207, Int.ofNat 57770, Int.ofNat 147692, Int.negSucc 42703,
    Int.negSucc 336597, Int.negSucc 125496, Int.ofNat 475068, Int.ofNat 1680, Int.ofNat 2059975, Int.negSucc 4086046, Int.negSucc 18665039, Int.ofNat 165372985,
    Int.negSucc 650089392, Int.ofNat 1516674384, Int.negSucc 2150104244, Int.ofNat 1573293235, Int.ofNat 380864441, Int.negSucc 2698714640, Int.ofNat 4297906414, Int.negSucc 4954387678
]
]

def cd_LL_l3b_c7_fst_M : List (List Int) := cd_LL_l3b_c7_fst_p0 ++ cd_LL_l3b_c7_fst_p1 ++ cd_LL_l3b_c7_fst_p2 ++ cd_LL_l3b_c7_fst_p3 ++ cd_LL_l3b_c7_fst_p4 ++ cd_LL_l3b_c7_fst_p5 ++ cd_LL_l3b_c7_fst_p6
def cd_LL_l3b_c7_fst : List (List Int) × Nat := (cd_LL_l3b_c7_fst_M, 111718844858366)

private def cd_LL_l3b_c7_snd_p0 : List (List Int) := [
  [
    Int.ofNat 3593, Int.ofNat 16001, Int.ofNat 11816, Int.ofNat 6353, Int.ofNat 14201, Int.negSucc 8907, Int.negSucc 14789, Int.negSucc 8505,
    Int.ofNat 9068, Int.ofNat 4562, Int.negSucc 3236, Int.negSucc 661, Int.ofNat 610, Int.ofNat 3, Int.negSucc 58, Int.ofNat 6,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1985, Int.ofNat 7687, Int.ofNat 6639, Int.ofNat 3214, Int.ofNat 8307, Int.negSucc 3536, Int.negSucc 6956, Int.negSucc 5544,
    Int.ofNat 4137, Int.ofNat 2891, Int.negSucc 1588, Int.negSucc 460, Int.ofNat 321, Int.ofNat 14, Int.negSucc 32, Int.ofNat 2,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5919, Int.ofNat 29156, Int.ofNat 19196, Int.ofNat 11182, Int.ofNat 22277, Int.negSucc 18032, Int.negSucc 27306, Int.negSucc 11963,
    Int.ofNat 17054, Int.ofNat 6617, Int.negSucc 5814, Int.negSucc 858, Int.ofNat 1045, Int.negSucc 25, Int.negSucc 94, Int.ofNat 12,
    Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4274, Int.negSucc 7448, Int.ofNat 16587, Int.ofNat 772, Int.ofNat 27459, Int.ofNat 21200, Int.ofNat 10285, Int.negSucc 29501,
    Int.negSucc 9246, Int.ofNat 13930, Int.ofNat 726, Int.negSucc 2971, Int.ofNat 352, Int.ofNat 291, Int.negSucc 76, Int.negSucc 8,
    Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 925, Int.ofNat 11418, Int.ofNat 2346, Int.ofNat 3506, Int.ofNat 747, Int.negSucc 11054, Int.negSucc 11490, Int.ofNat 3149,
    Int.ofNat 7855, Int.negSucc 1167, Int.negSucc 2094, Int.ofNat 431, Int.ofNat 260, Int.negSucc 78, Int.negSucc 12, Int.ofNat 6,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7273, Int.negSucc 28154, Int.ofNat 29708, Int.negSucc 2651, Int.ofNat 52903, Int.ofNat 54661, Int.ofNat 33797, Int.negSucc 61534,
    Int.negSucc 27443, Int.ofNat 28677, Int.ofNat 3911, Int.negSucc 6334, Int.ofNat 381, Int.ofNat 664, Int.negSucc 134, Int.negSucc 24,
    Int.ofNat 9, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7841, Int.negSucc 35089, Int.negSucc 25768, Int.negSucc 13908, Int.negSucc 30921, Int.ofNat 19644, Int.ofNat 32452, Int.ofNat 18434,
    Int.negSucc 19917, Int.negSucc 9900, Int.ofNat 7091, Int.ofNat 1429, Int.negSucc 1334, Int.negSucc 4, Int.ofNat 126, Int.negSucc 14,
    Int.negSucc 5, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3703, Int.negSucc 22462, Int.ofNat 15903, Int.negSucc 3432, Int.ofNat 30179, Int.ofNat 37589, Int.ofNat 25763, Int.negSucc 37279,
    Int.negSucc 20121, Int.ofNat 17211, Int.ofNat 3396, Int.negSucc 3895, Int.ofNat 79, Int.ofNat 426, Int.negSucc 70, Int.negSucc 17,
    Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c7_snd_p1 : List (List Int) := [
  [
    Int.negSucc 8629, Int.negSucc 56498, Int.negSucc 26650, Int.negSucc 19888, Int.negSucc 26897, Int.ofNat 43087, Int.ofNat 54538, Int.ofNat 7201,
    Int.negSucc 35446, Int.negSucc 5155, Int.ofNat 10894, Int.ofNat 97, Int.negSucc 1721, Int.ofNat 189, Int.ofNat 134, Int.negSucc 27,
    Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 10299, Int.ofNat 18131, Int.negSucc 39988, Int.negSucc 1814, Int.negSucc 66239, Int.negSucc 51304, Int.negSucc 24977, Int.ofNat 71223,
    Int.ofNat 22418, Int.negSucc 33627, Int.negSucc 1782, Int.ofNat 7176, Int.negSucc 846, Int.negSucc 704, Int.ofNat 184, Int.ofNat 21,
    Int.negSucc 11, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 10450, Int.ofNat 71636, Int.ofNat 31966, Int.ofNat 24909, Int.ofNat 31289, Int.negSucc 56039, Int.negSucc 69431, Int.negSucc 6367,
    Int.ofNat 45358, Int.ofNat 5210, Int.negSucc 13748, Int.ofNat 146, Int.ofNat 2129, Int.negSucc 263, Int.negSucc 162, Int.ofNat 35,
    Int.ofNat 5, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5923, Int.negSucc 5018, Int.ofNat 22481, Int.ofNat 2429, Int.ofNat 35938, Int.ofNat 23011, Int.ofNat 8670, Int.negSucc 37003,
    Int.negSucc 8801, Int.ofNat 17603, Int.ofNat 90, Int.negSucc 3681, Int.ofNat 563, Int.ofNat 346, Int.negSucc 104, Int.negSucc 8,
    Int.ofNat 6, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4412, Int.negSucc 32230, Int.negSucc 13307, Int.negSucc 11025, Int.negSucc 12420, Int.ofNat 26043, Int.ofNat 31404, Int.ofNat 1236,
    Int.negSucc 20652, Int.negSucc 1563, Int.ofNat 6147, Int.negSucc 225, Int.negSucc 927, Int.ofNat 132, Int.ofNat 67, Int.negSucc 16,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1801, Int.ofNat 823, Int.negSucc 6770, Int.negSucc 918, Int.negSucc 10650, Int.negSucc 6155, Int.negSucc 1897, Int.ofNat 10740,
    Int.ofNat 2145, Int.negSucc 5128, Int.ofNat 93, Int.ofNat 1061, Int.negSucc 181, Int.negSucc 97, Int.ofNat 31, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1068, Int.ofNat 8197, Int.ofNat 3184, Int.ofNat 2770, Int.ofNat 2849, Int.negSucc 6778, Int.negSucc 8018, Int.negSucc 10,
    Int.ofNat 5298, Int.ofNat 251, Int.negSucc 1556, Int.ofNat 87, Int.ofNat 230, Int.negSucc 36, Int.negSucc 16, Int.ofNat 4,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 353, Int.negSucc 106, Int.ofNat 1324, Int.ofNat 194, Int.ofNat 2069, Int.ofNat 1142, Int.ofNat 314, Int.negSucc 2068,
    Int.negSucc 379, Int.ofNat 989, Int.negSucc 27, Int.negSucc 203, Int.ofNat 36, Int.ofNat 18, Int.negSucc 6, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c7_snd_p2 : List (List Int) := [
  [
    Int.negSucc 172, Int.negSucc 1375, Int.negSucc 510, Int.negSucc 460, Int.negSucc 441, Int.ofNat 1155, Int.ofNat 1349, Int.negSucc 34,
    Int.negSucc 894, Int.negSucc 25, Int.ofNat 260, Int.negSucc 18, Int.negSucc 37, Int.ofNat 6, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 49, Int.ofNat 13, Int.negSucc 184, Int.negSucc 27, Int.negSucc 287, Int.negSucc 157, Int.negSucc 42, Int.ofNat 286,
    Int.ofNat 51, Int.negSucc 137, Int.ofNat 4, Int.ofNat 28, Int.negSucc 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 20, Int.ofNat 165, Int.ofNat 59, Int.ofNat 54, Int.ofNat 49, Int.negSucc 140, Int.negSucc 162, Int.ofNat 7,
    Int.ofNat 107, Int.ofNat 1, Int.negSucc 31, Int.ofNat 2, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 19, Int.ofNat 2, Int.ofNat 30, Int.ofNat 16, Int.ofNat 4, Int.negSucc 30,
    Int.negSucc 5, Int.ofNat 14, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1, Int.negSucc 14, Int.negSucc 5, Int.negSucc 4, Int.negSucc 4, Int.ofNat 12, Int.ofNat 14, Int.negSucc 0,
    Int.negSucc 9, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c7_snd_p3 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c7_snd_p4 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c7_snd_p5 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c7_snd_p6 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l3b_c7_snd_M : List (List Int) := cd_LL_l3b_c7_snd_p0 ++ cd_LL_l3b_c7_snd_p1 ++ cd_LL_l3b_c7_snd_p2 ++ cd_LL_l3b_c7_snd_p3 ++ cd_LL_l3b_c7_snd_p4 ++ cd_LL_l3b_c7_snd_p5 ++ cd_LL_l3b_c7_snd_p6
def cd_LL_l3b_c7_snd : List (List Int) × Nat := (cd_LL_l3b_c7_snd_M, 135156536)

def cd_LL_l3b_c7 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l3b_c7_fst, cd_LL_l3b_c7_snd)
theorem cert_cd_LL_l3b_c7 :
    bTube2DPairEq (fBuildCdChunk true false 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      cd_LL_l3b_c7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
