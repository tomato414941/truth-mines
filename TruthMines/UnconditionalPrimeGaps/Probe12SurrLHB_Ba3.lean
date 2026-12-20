import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_bxc3_p0 : List (List Int) := [
  [
    Int.ofNat 1852250180771, Int.negSucc 3176810772888, Int.ofNat 1822590361512, Int.negSucc 209839230395, Int.negSucc 1040894004105, Int.ofNat 1548036664086, Int.negSucc 1309973333767, Int.ofNat 638883328184,
    Int.ofNat 47461431860, Int.negSucc 442758287353, Int.ofNat 464088781210, Int.negSucc 225423222222, Int.negSucc 77839113834, Int.ofNat 288540654423, Int.negSucc 348636330540, Int.ofNat 289387255068,
    Int.negSucc 181144909633, Int.ofNat 84098602210, Int.negSucc 25145728391, Int.ofNat 1687158417, Int.ofNat 1874497699, Int.ofNat 323652923, Int.negSucc 1444990134, Int.ofNat 678868575,
    Int.ofNat 472202310, Int.negSucc 866775985, Int.ofNat 461965635, Int.ofNat 156859870, Int.negSucc 460925061, Int.ofNat 329729041, Int.ofNat 3206444, Int.negSucc 228019888,
    Int.ofNat 207168994, Int.negSucc 31690126, Int.negSucc 111618633, Int.ofNat 116685893, Int.negSucc 22974606, Int.negSucc 58430822, Int.ofNat 61005952, Int.negSucc 8651837,
    Int.negSucc 33270541, Int.ofNat 29918029, Int.ofNat 466554, Int.negSucc 19774275, Int.ofNat 13136430, Int.ofNat 4094863, Int.negSucc 11431648, Int.ofNat 4705995,
    Int.ofNat 4671093, Int.negSucc 6031380, Int.ofNat 650927, Int.ofNat 3588538, Int.negSucc 2718492, Int.negSucc 699085, Int.ofNat 2363898, Int.negSucc 1060907,
    Int.negSucc 1081510, Int.ofNat 1525194, Int.negSucc 36230, Int.negSucc 1180409, Int.ofNat 536672, Int.ofNat 558525, Int.negSucc 496987, Int.negSucc 24727,
    Int.ofNat 237333, Int.negSucc 213498, Int.negSucc 3759, Int.ofNat 159993, Int.negSucc 91696, Int.negSucc 3257, Int.ofNat 36764, Int.negSucc 42045,
    Int.ofNat 19245, Int.negSucc 752, Int.negSucc 4188, Int.ofNat 5682, Int.negSucc 3263, Int.ofNat 1770, Int.negSucc 708, Int.ofNat 262
],
  [
    Int.ofNat 1029218524623, Int.negSucc 1904701257780, Int.ofNat 1493750996749, Int.negSucc 954917809772, Int.ofNat 442950399616, Int.negSucc 78229493480, Int.negSucc 91797179096, Int.ofNat 95415078935,
    Int.negSucc 8001622093, Int.negSucc 89499800724, Int.ofNat 143751785640, Int.negSucc 141071447094, Int.ofNat 98697390391, Int.negSucc 45488637487, Int.ofNat 4413796870, Int.ofNat 15570280492,
    Int.negSucc 17854890549, Int.ofNat 11367246324, Int.negSucc 4072874499, Int.negSucc 117835381, Int.ofNat 1029273916, Int.negSucc 260974515, Int.negSucc 612702535, Int.ofNat 856605834,
    Int.negSucc 517525135, Int.negSucc 3843998, Int.ofNat 343797285, Int.negSucc 366460030, Int.ofNat 162098605, Int.ofNat 72974401, Int.negSucc 181728144, Int.ofNat 133665417,
    Int.negSucc 11233463, Int.negSucc 76421915, Int.ofNat 77911536, Int.negSucc 21179214, Int.negSucc 31072381, Int.ofNat 39930218, Int.negSucc 13710489, Int.negSucc 13753291,
    Int.ofNat 19468964, Int.negSucc 6538210, Int.negSucc 7080336, Int.ofNat 9260644, Int.negSucc 2373243, Int.negSucc 4062472, Int.ofNat 4313491, Int.negSucc 421998,
    Int.negSucc 2472378, Int.ofNat 1926327, Int.ofNat 412475, Int.negSucc 1534874, Int.ofNat 670269, Int.ofNat 694825, Int.negSucc 920828, Int.negSucc 136355,
    Int.ofNat 753619, Int.negSucc 28631, Int.negSucc 447873, Int.negSucc 51911, Int.ofNat 109488, Int.ofNat 135236, Int.ofNat 146473, Int.negSucc 90019,
    Int.negSucc 187903, Int.ofNat 13242, Int.ofNat 80251, Int.ofNat 8108, Int.ofNat 11513, Int.negSucc 6044, Int.negSucc 22545, Int.ofNat 2230,
    Int.negSucc 298, Int.ofNat 1158, Int.ofNat 2925, Int.negSucc 74, Int.ofNat 745, Int.negSucc 70, Int.ofNat 78, Int.negSucc 9
],
  [
    Int.negSucc 2878694783354, Int.ofNat 4872184477785, Int.negSucc 2603844020333, Int.negSucc 87514314340, Int.ofNat 2155949343352, Int.negSucc 2963355296219, Int.ofNat 2515320744928, Int.negSucc 1344825097705,
    Int.ofNat 157164869390, Int.ofNat 536155181630, Int.negSucc 602181806355, Int.ofNat 236751299254, Int.ofNat 232813513014, Int.negSucc 548070678616, Int.ofNat 618032896025, Int.negSucc 498889446343,
    Int.ofNat 308157741091, Int.negSucc 143173620279, Int.ofNat 44773813761, Int.negSucc 5696015428, Int.negSucc 1133158109, Int.negSucc 1052551030, Int.ofNat 1654859963, Int.ofNat 139239750,
    Int.negSucc 1796549635, Int.ofNat 1772414800, Int.negSucc 463104897, Int.negSucc 835288121, Int.ofNat 1200697208, Int.negSucc 633185428, Int.negSucc 204589770, Int.ofNat 637486687,
    Int.negSucc 469485834, Int.ofNat 6696122, Int.ofNat 305776456, Int.negSucc 271236375, Int.ofNat 30009717, Int.ofNat 150606829, Int.negSucc 138315221, Int.ofNat 10102818,
    Int.ofNat 80846707, Int.negSucc 65171208, Int.negSucc 6019707, Int.ofNat 46194369, Int.negSucc 27400406, Int.negSucc 11955380, Int.ofNat 26229108, Int.negSucc 9156635,
    Int.negSucc 12015227, Int.ofNat 13896400, Int.negSucc 517378, Int.negSucc 9137469, Int.ofNat 6200386, Int.ofNat 2454574, Int.negSucc 6077063, Int.ofNat 1862178,
    Int.ofNat 3335779, Int.negSucc 3004348, Int.negSucc 608792, Int.ofNat 2091067, Int.negSucc 946198, Int.negSucc 671099, Int.ofNat 1261424, Int.negSucc 244671,
    Int.negSucc 764744, Int.ofNat 474147, Int.ofNat 98953, Int.negSucc 262348, Int.ofNat 213524, Int.negSucc 37109, Int.negSucc 92560, Int.ofNat 78915,
    Int.negSucc 41385, Int.ofNat 10396, Int.ofNat 8384, Int.negSucc 7876, Int.ofNat 6187, Int.negSucc 2912, Int.ofNat 1291, Int.negSucc 453
],
  [
    Int.negSucc 2887741084254, Int.ofNat 5282339237571, Int.negSucc 3972988584029, Int.ofNat 2280533544207, Int.negSucc 710939056612, Int.negSucc 361230789918, Int.ofNat 812543874338, Int.negSucc 761564581191,
    Int.ofNat 458252515897, Int.negSucc 145325496407, Int.negSucc 36652345055, Int.ofNat 68210934289, Int.negSucc 8755303694, Int.negSucc 65588426450, Int.ofNat 106347220015, Int.negSucc 104239795588,
    Int.ofNat 75741789088, Int.negSucc 42594668466, Int.ofNat 18324044815, Int.negSucc 5695307032, Int.ofNat 1117680099, Int.negSucc 25310305, Int.negSucc 279638068, Int.ofNat 520394814,
    Int.negSucc 552137793, Int.ofNat 276790605, Int.ofNat 114859880, Int.negSucc 345586368, Int.ofNat 296674119, Int.negSucc 68046080, Int.negSucc 139215515, Int.ofNat 188595233,
    Int.negSucc 90124567, Int.negSucc 42103176, Int.ofNat 100006257, Int.negSucc 62689270, Int.negSucc 10890329, Int.ofNat 50420694, Int.negSucc 34816465, Int.negSucc 4308316,
    Int.ofNat 25758439, Int.negSucc 16954334, Int.negSucc 3812039, Int.ofNat 13516367, Int.negSucc 7146017, Int.negSucc 3681368, Int.ofNat 7092056, Int.negSucc 2328862,
    Int.negSucc 3177783, Int.ofNat 3566541, Int.negSucc 32168, Int.negSucc 2377955, Int.ofNat 1465781, Int.ofNat 818562, Int.negSucc 1596469, Int.ofNat 173221,
    Int.ofNat 1116595, Int.negSucc 465499, Int.negSucc 508289, Int.ofNat 289535, Int.negSucc 10435, Int.negSucc 19112, Int.ofNat 307095, Int.negSucc 94230,
    Int.negSucc 293962, Int.ofNat 85640, Int.ofNat 103305, Int.negSucc 48209, Int.ofNat 39022, Int.ofNat 429, Int.negSucc 43763, Int.ofNat 18791,
    Int.negSucc 5285, Int.negSucc 1021, Int.ofNat 7248, Int.negSucc 3714, Int.ofNat 2887, Int.negSucc 1127, Int.ofNat 509, Int.negSucc 165
],
  [
    Int.ofNat 375156812920, Int.negSucc 211160262784, Int.negSucc 1124706240785, Int.ofNat 2569302875173, Int.negSucc 3403838131241, Int.ofNat 3250412102098, Int.negSucc 2231692838476, Int.ofNat 850649193521,
    Int.ofNat 309493580835, Int.negSucc 876317584220, Int.ofNat 816863099528, Int.negSucc 369369905616, Int.negSucc 140538788745, Int.ofNat 474097790929, Int.negSucc 557283569006, Int.ofNat 452875756567,
    Int.negSucc 277213864440, Int.ofNat 124502668661, Int.negSucc 34214981573, Int.negSucc 123547412, Int.ofNat 4047792139, Int.ofNat 230016551, Int.negSucc 2318653488, Int.ofNat 1219296209,
    Int.ofNat 590697298, Int.negSucc 1275667384, Int.ofNat 726070907, Int.ofNat 187162304, Int.negSucc 659578247, Int.ofNat 489878558, Int.negSucc 9142950, Int.negSucc 325819736,
    Int.ofNat 303748141, Int.negSucc 50655403, Int.negSucc 160538003, Int.ofNat 170852214, Int.negSucc 34994126, Int.negSucc 84621332, Int.ofNat 89259447, Int.negSucc 12997930,
    Int.negSucc 48399523, Int.ofNat 43595674, Int.ofNat 763321, Int.negSucc 28803953, Int.ofNat 18918334, Int.ofNat 6176289, Int.negSucc 16602124, Int.ofNat 6568623,
    Int.ofNat 6994465, Int.negSucc 8642081, Int.ofNat 691203, Int.ofNat 5278712, Int.negSucc 3796949, Int.negSucc 1156581, Int.ofNat 3395398, Int.negSucc 1452145,
    Int.negSucc 1573746, Int.ofNat 2234384, Int.negSucc 71602, Int.negSucc 1824422, Int.ofNat 817500, Int.ofNat 942850, Int.negSucc 744969, Int.negSucc 112961,
    Int.ofNat 349775, Int.negSucc 302230, Int.negSucc 5447, Int.ofNat 252847, Int.negSucc 136464, Int.negSucc 15462, Int.ofNat 56940, Int.negSucc 64283,
    Int.ofNat 28530, Int.ofNat 720, Int.negSucc 6911, Int.ofNat 9186, Int.negSucc 5089, Int.ofNat 2755, Int.negSucc 1090, Int.ofNat 401
],
  [
    Int.ofNat 3255469782889, Int.negSucc 5697342652481, Int.ofNat 3581482883346, Int.negSucc 979687472977, Int.negSucc 1187633680599, Int.ofNat 2301914974444, Int.negSucc 2264819596397, Int.ofNat 1443275077678,
    Int.negSucc 410743044689, Int.negSucc 350124506628, Int.ofNat 629367153539, Int.negSucc 495377841406, Int.ofNat 169648961174, Int.ofNat 128587087889, Int.negSucc 281298666485, Int.ofNat 284798932239,
    Int.negSucc 202670426779, Int.ofNat 106166386934, Int.negSucc 37605158722, Int.ofNat 5218658741, Int.ofNat 2655021111, Int.negSucc 953393501, Int.negSucc 1187376630, Int.ofNat 1262598617,
    Int.negSucc 230681451, Int.negSucc 541863210, Int.ofNat 576356731, Int.negSucc 166230846, Int.negSucc 205207519, Int.ofNat 281601663, Int.negSucc 116589774, Int.negSucc 79435485,
    Int.ofNat 144361391, Int.negSucc 70729605, Int.negSucc 35498614, Int.ofNat 75053438, Int.negSucc 36373733, Int.negSucc 20647269, Int.ofNat 38885779, Int.negSucc 15001206,
    Int.negSucc 14392073, Int.ofNat 19645912, Int.negSucc 3784574, Int.negSucc 10303614, Int.ofNat 9059306, Int.ofNat 1007398, Int.negSucc 6752882, Int.ofNat 3513893,
    Int.ofNat 2483236, Int.negSucc 3851595, Int.ofNat 685847, Int.ofNat 2153532, Int.negSucc 1843811, Int.negSucc 247766, Int.ofNat 1446100, Int.negSucc 928241,
    Int.negSucc 449020, Int.ofNat 1241648, Int.negSucc 359279, Int.negSucc 1005198, Int.ofNat 607282, Int.ofNat 538959, Int.negSucc 401649, Int.negSucc 71978,
    Int.ofNat 112261, Int.negSucc 172017, Int.ofNat 52371, Int.ofNat 139215, Int.negSucc 81686, Int.negSucc 4705, Int.ofNat 20053, Int.negSucc 35222,
    Int.ofNat 17798, Int.negSucc 72, Int.negSucc 2412, Int.ofNat 5175, Int.negSucc 2751, Int.ofNat 1637, Int.negSucc 652, Int.ofNat 250
],
  [
    Int.ofNat 2373834002072, Int.negSucc 4833597418631, Int.ofNat 4956576804295, Int.negSucc 4808019922115, Int.ofNat 4127715558178, Int.negSucc 2902129136690, Int.ofNat 1407994175216, Int.negSucc 76621058829,
    Int.negSucc 729458939217, Int.ofNat 888398713004, Int.negSucc 546236206122, Int.ofNat 4378017319, Int.ofNat 447477657971, Int.negSucc 653310655225, Int.ofNat 615556626503, Int.negSucc 437403747301,
    Int.ofNat 237960342648, Int.negSucc 92619826787, Int.ofNat 19112415560, Int.ofNat 2581482091, Int.negSucc 1624865099, Int.negSucc 2161253002, Int.ofNat 2125824352, Int.ofNat 325122308,
    Int.negSucc 2116449208, Int.ofNat 1931563923, Int.negSucc 456037138, Int.negSucc 903942183, Int.ofNat 1251460709, Int.negSucc 645958372, Int.negSucc 213561488, Int.ofNat 647446200,
    Int.negSucc 472316633, Int.ofNat 5903767, Int.ofNat 305049839, Int.negSucc 268852694, Int.ofNat 29290505, Int.ofNat 148277043, Int.negSucc 135373357, Int.ofNat 9598852,
    Int.ofNat 78798738, Int.negSucc 63130216, Int.negSucc 5994122, Int.ofNat 44651592, Int.negSucc 26351906, Int.negSucc 11553604, Int.ofNat 25200417, Int.negSucc 8788621,
    Int.negSucc 11471139, Int.ofNat 13315293, Int.negSucc 585351, Int.negSucc 8692403, Int.ofNat 5995687, Int.ofNat 2250180, Int.negSucc 5827736, Int.ofNat 1875148,
    Int.ofNat 3196445, Int.negSucc 2928712, Int.negSucc 625086, Int.ofNat 2006616, Int.negSucc 824397, Int.negSucc 611207, Int.ofNat 1130622, Int.negSucc 268673,
    Int.negSucc 693224, Int.ofNat 464383, Int.ofNat 90140, Int.negSucc 242336, Int.ofNat 194365, Int.negSucc 42505, Int.negSucc 80157, Int.ofNat 72124,
    Int.negSucc 38276, Int.ofNat 11666, Int.ofNat 5856, Int.negSucc 6038, Int.ofNat 4922, Int.negSucc 2346, Int.ofNat 1034, Int.negSucc 363
],
  [
    Int.negSucc 1400095224706, Int.ofNat 2018742522644, Int.negSucc 38849098668, Int.negSucc 2238242454824, Int.ofNat 3838422644813, Int.negSucc 4184963451884, Int.ofNat 3322219735325, Int.negSucc 1801255318206,
    Int.ofNat 334485485843, Int.ofNat 562372418648, Int.negSucc 754049056500, Int.ofNat 440367139964, Int.ofNat 37156849686, Int.negSucc 397043585771, Int.ofNat 523094957608, Int.negSucc 452034820514,
    Int.ofNat 292225905213, Int.negSucc 141511254355, Int.ofNat 46583407955, Int.negSucc 6583073365, Int.negSucc 1478544828, Int.negSucc 514015293, Int.ofNat 1638769862, Int.negSucc 349720006,
    Int.negSucc 1230207195, Int.ofNat 1513762159, Int.negSucc 604890975, Int.negSucc 476781396, Int.ofNat 901811559, Int.negSucc 563768349, Int.negSucc 68343240, Int.ofNat 450300913,
    Int.negSucc 376342743, Int.ofNat 41270577, Int.ofNat 214506483, Int.negSucc 213415466, Int.ofNat 38456470, Int.ofNat 108356030, Int.negSucc 111215720, Int.ofNat 16037253,
    Int.ofNat 59946016, Int.negSucc 54656242, Int.ofNat 439358, Int.ofNat 35054716, Int.negSucc 24491648, Int.negSucc 6163402, Int.ofNat 20269919, Int.negSucc 9310875,
    Int.negSucc 7555827, Int.ofNat 11029657, Int.negSucc 1795134, Int.negSucc 6264431, Int.ofNat 5153791, Int.ofNat 1119947, Int.negSucc 4449059, Int.ofNat 1758731,
    Int.ofNat 2314937, Int.negSucc 2296059, Int.negSucc 448134, Int.ofNat 1476033, Int.negSucc 588138, Int.negSucc 402345, Int.ofNat 847297, Int.negSucc 235365,
    Int.negSucc 559942, Int.ofNat 361702, Int.ofNat 106119, Int.negSucc 197741, Int.ofNat 140597, Int.negSucc 16791, Int.negSucc 81264, Int.ofNat 62733,
    Int.negSucc 26540, Int.ofNat 2873, Int.ofNat 11203, Int.negSucc 8986, Int.ofNat 6278, Int.negSucc 2949, Int.ofNat 1262, Int.negSucc 445
]
]

private def st_LHB_bxc3_p1 : List (List Int) := [
  [
    Int.negSucc 3310248104929, Int.ofNat 6264095546636, Int.negSucc 5257587463489, Int.ofNat 3782335943447, Int.negSucc 2112655770243, Int.ofNat 562140109242, Int.ofNat 594513721678, Int.negSucc 1200185628354,
    Int.ofNat 1259387307003, Int.negSucc 923294797459, Int.ofNat 420122316286, Int.ofNat 36159661456, Int.negSucc 316091706971, Int.ofNat 396202639985, Int.negSucc 332397450428, Int.ofNat 209397360374,
    Int.negSucc 96046924916, Int.ofNat 24727461657, Int.ofNat 4755594956, Int.negSucc 8703168922, Int.ofNat 3871627831, Int.ofNat 203428329, Int.negSucc 1192696153, Int.ofNat 421450366,
    Int.ofNat 384686021, Int.negSucc 504192740, Int.ofNat 131720831, Int.ofNat 244816623, Int.negSucc 325482753, Int.ofNat 134836967, Int.ofNat 106399458, Int.negSucc 200594925,
    Int.ofNat 114372684, Int.ofNat 35851312, Int.negSucc 112565269, Int.ofNat 74538961, Int.ofNat 13140659, Int.negSucc 61420182, Int.ofNat 40842073, Int.ofNat 8740666,
    Int.negSucc 33776777, Int.ofNat 19483096, Int.ofNat 8156131, Int.negSucc 18590817, Int.ofNat 7538543, Int.ofNat 7050239, Int.negSucc 9798067, Int.ofNat 1735983,
    Int.ofNat 5459025, Int.negSucc 4505698, Int.negSucc 771485, Int.ofNat 3384261, Int.negSucc 1615271, Int.negSucc 1207537, Int.ofNat 1795565, Int.negSucc 400847,
    Int.negSucc 903319, Int.ofNat 1058712, Int.negSucc 44339, Int.negSucc 1039068, Int.ofNat 497039, Int.ofNat 675571, Int.negSucc 435099, Int.negSucc 205924,
    Int.ofNat 187245, Int.negSucc 109311, Int.ofNat 1654, Int.ofNat 144120, Int.negSucc 72530, Int.negSucc 22946, Int.ofNat 28263, Int.negSucc 31586,
    Int.ofNat 14733, Int.ofNat 1679, Int.negSucc 2549, Int.ofNat 4194, Int.negSucc 2035, Int.ofNat 1114, Int.negSucc 415, Int.ofNat 148
],
  [
    Int.negSucc 1538166337980, Int.ofNat 3529864925114, Int.negSucc 4599263365838, Int.ofNat 5581873451440, Int.negSucc 5770932078185, Int.ofNat 4852229502952, Int.negSucc 3060971738169, Int.ofNat 1028037234686,
    Int.ofNat 567045892329, Int.negSucc 1321914211566, Int.ofNat 1244623250971, Int.negSucc 659871881508, Int.negSucc 14450833207, Int.ofNat 474547363781, Int.negSucc 621757716517, Int.ofNat 527555162676,
    Int.negSucc 332548703774, Int.ofNat 154005216583, Int.negSucc 44526060293, Int.ofNat 617959063, Int.ofNat 6004565832, Int.negSucc 1403038188, Int.negSucc 1548942563, Int.ofNat 1003951539,
    Int.ofNat 542818941, Int.negSucc 1092162783, Int.ofNat 491336856, Int.ofNat 369596997, Int.negSucc 712025781, Int.ofNat 416711692, Int.ofNat 111036708, Int.negSucc 404524649,
    Int.ofNat 303785074, Int.ofNat 1605938, Int.negSucc 210869818, Int.ofNat 183951107, Int.negSucc 14508089, Int.negSucc 110824564, Int.ofNat 98313319, Int.negSucc 3734803,
    Int.negSucc 61538666, Int.ofNat 47786396, Int.ofNat 6164784, Int.negSucc 35551154, Int.ofNat 20192196, Int.ofNat 9809496, Int.negSucc 20064382, Int.ofNat 6490798,
    Int.ofNat 9524843, Int.negSucc 10299397, Int.negSucc 5834, Int.ofNat 6879834, Int.negSucc 4357629, Int.negSucc 1915451, Int.ofNat 4241444, Int.negSucc 1427601,
    Int.negSucc 2066633, Int.ofNat 2495730, Int.negSucc 67631, Int.negSucc 2038938, Int.ofNat 1107447, Int.ofNat 1022860, Int.negSucc 1043625, Int.negSucc 100463,
    Int.ofNat 489037, Int.negSucc 348384, Int.ofNat 1769, Int.ofNat 278769, Int.negSucc 183506, Int.negSucc 5347, Int.ofNat 66982, Int.negSucc 72584,
    Int.ofNat 36797, Int.negSucc 2286, Int.negSucc 6886, Int.ofNat 9394, Int.negSucc 5673, Int.ofNat 2988, Int.negSucc 1229, Int.ofNat 447
],
  [
    Int.ofNat 1674802262326, Int.negSucc 2797705772339, Int.ofNat 1340942599941, Int.ofNat 507394677275, Int.negSucc 2130754650774, Int.ofNat 3050074348747, Int.negSucc 3087594247571, Int.ofNat 2390577075238,
    Int.negSucc 1322008210465, Int.ofNat 284775779996, Int.ofNat 434207784017, Int.negSucc 737855094709, Int.ofNat 698343533762, Int.negSucc 475359402238, Int.ofNat 225669424427, Int.negSucc 45650601756,
    Int.negSucc 39642178825, Int.ofNat 53451975388, Int.negSucc 34223573140, Int.ofNat 11698020099, Int.ofNat 1086558807, Int.negSucc 3955672776, Int.ofNat 1905409991, Int.ofNat 585494376,
    Int.negSucc 1564961052, Int.ofNat 1117815819, Int.negSucc 146579907, Int.negSucc 545261904, Int.ofNat 640240831, Int.negSucc 290658148, Int.negSucc 126331307, Int.ofNat 309082246,
    Int.negSucc 208820846, Int.negSucc 6796642, Int.ofNat 137525383, Int.negSucc 112907843, Int.ofNat 7785742, Int.ofNat 63160993, Int.negSucc 53173442, Int.ofNat 1048026,
    Int.ofNat 31793383, Int.negSucc 22883089, Int.negSucc 4189308, Int.ofNat 17121240, Int.negSucc 8630899, Int.negSucc 5454730, Int.ofNat 9278884, Int.negSucc 2378646,
    Int.negSucc 4771611, Int.ofNat 4761003, Int.ofNat 209561, Int.negSucc 3459626, Int.ofNat 2171623, Int.ofNat 1050598, Int.negSucc 2405930, Int.ofNat 671657,
    Int.ofNat 1551320, Int.negSucc 1179930, Int.negSucc 598929, Int.ofNat 793445, Int.negSucc 32530, Int.negSucc 163885, Int.ofNat 307089, Int.negSucc 189754,
    Int.negSucc 263111, Int.ofNat 206582, Int.ofNat 62365, Int.negSucc 76709, Int.ofNat 59220, Int.negSucc 33380, Int.negSucc 23039, Int.ofNat 22290,
    Int.negSucc 12615, Int.ofNat 8878, Int.negSucc 1060, Int.ofNat 775, Int.ofNat 212, Int.negSucc 51, Int.ofNat 41, Int.negSucc 8
],
  [
    Int.ofNat 2747837561311, Int.negSucc 5579942957859, Int.ofNat 5658662207532, Int.negSucc 5338339743748, Int.ofNat 4303224791485, Int.negSucc 2576455763869, Int.ofNat 568222421643, Int.ofNat 1119631648715,
    Int.negSucc 2003848562496, Int.ofNat 1952168803246, Int.negSucc 1210494357864, Int.ofNat 234884135813, Int.ofNat 549777244358, Int.negSucc 923086462976, Int.ofNat 901031313463, Int.negSucc 648460239632,
    Int.ofNat 352461869802, Int.negSucc 133014269519, Int.ofNat 21400863998, Int.ofNat 10400262186, Int.negSucc 6391131857, Int.negSucc 2321404291, Int.ofNat 4447164234, Int.negSucc 1504868434,
    Int.negSucc 1697456585, Int.ofNat 2513750987, Int.negSucc 1239961299, Int.negSucc 464405277, Int.ofNat 1264843314, Int.negSucc 909940703, Int.ofNat 28645452, Int.ofNat 576708680,
    Int.negSucc 548414804, Int.ofNat 110586510, Int.ofNat 263359680, Int.negSucc 295609752, Int.ofNat 72357047, Int.ofNat 133569236, Int.negSucc 150603871, Int.ofNat 28377852,
    Int.ofNat 76148549, Int.negSucc 73583284, Int.ofNat 2655342, Int.ofNat 45880096, Int.negSucc 33086486, Int.negSucc 7666983, Int.ofNat 27056522, Int.negSucc 12741437,
    Int.negSucc 9915360, Int.ofNat 14874090, Int.negSucc 2724711, Int.negSucc 8245803, Int.ofNat 7126010, Int.ofNat 1138808, Int.negSucc 5919541, Int.ofNat 2780411,
    Int.ofNat 2865229, Int.negSucc 3437667, Int.negSucc 370491, Int.ofNat 2230473, Int.negSucc 852259, Int.negSucc 662072, Int.ofNat 1043485, Int.negSucc 309713,
    Int.negSucc 634468, Int.ofNat 520016, Int.ofNat 89352, Int.negSucc 276878, Int.ofNat 185067, Int.negSucc 29958, Int.negSucc 90488, Int.ofNat 83020,
    Int.negSucc 36887, Int.ofNat 6395, Int.ofNat 10830, Int.negSucc 10254, Int.ofNat 7015, Int.negSucc 3441, Int.ofNat 1448, Int.negSucc 517
],
  [
    Int.ofNat 783285879134, Int.negSucc 2054980136225, Int.ofNat 3248118995563, Int.negSucc 4478652087788, Int.ofNat 5043428232554, Int.negSucc 4566490512675, Int.ofNat 3167246849878, Int.negSucc 1360314534285,
    Int.negSucc 229827523155, Int.ofNat 1165287652574, Int.negSucc 1348918716786, Int.ofNat 986432753972, Int.negSucc 418473751492, Int.negSucc 61821669091, Int.ofNat 312905500102, Int.negSucc 344882323559,
    Int.ofNat 251398016711, Int.negSucc 131751643612, Int.ofNat 44878273473, Int.negSucc 3787788204, Int.negSucc 5548467102, Int.ofNat 2314271165, Int.ofNat 1370685753, Int.negSucc 1971451671,
    Int.ofNat 674249199, Int.ofNat 575878916, Int.negSucc 897404288, Int.ofNat 480280374, Int.ofNat 84752845, Int.negSucc 363478298, Int.ofNat 281456193, Int.negSucc 32702658,
    Int.negSucc 143299781, Int.ofNat 142746701, Int.negSucc 30650238, Int.negSucc 63236914, Int.ofNat 68534126, Int.negSucc 13021637, Int.negSucc 32745886, Int.ofNat 31781068,
    Int.negSucc 2038637, Int.negSucc 18527707, Int.ofNat 13784091, Int.ofNat 2525368, Int.negSucc 10378735, Int.ofNat 5084932, Int.ofNat 3438867, Int.negSucc 5487850,
    Int.ofNat 1123033, Int.ofNat 3012064, Int.negSucc 2518801, Int.negSucc 561296, Int.ofNat 2078347, Int.negSucc 862476, Int.negSucc 1132849, Int.ofNat 1279830,
    Int.ofNat 378745, Int.negSucc 1034101, Int.negSucc 10106, Int.ofNat 468961, Int.negSucc 108807, Int.ofNat 63402, Int.ofNat 153539, Int.negSucc 279207,
    Int.negSucc 120957, Int.ofNat 207742, Int.ofNat 18120, Int.negSucc 59074, Int.ofNat 45783, Int.negSucc 28840, Int.negSucc 24352, Int.ofNat 25840,
    Int.negSucc 10509, Int.ofNat 3406, Int.ofNat 4623, Int.negSucc 4000, Int.ofNat 3037, Int.negSucc 1541, Int.ofNat 684, Int.negSucc 256
],
  [
    Int.negSucc 1656085401426, Int.ofNat 3048719465303, Int.negSucc 2294837958868, Int.ofNat 1170350056897, Int.ofNat 109077283542, Int.negSucc 1255353241794, Int.ofNat 1985927585045, Int.negSucc 2130522214646,
    Int.ofNat 1708014498293, Int.negSucc 922676853597, Int.ofNat 74820846259, Int.ofNat 567457922021, Int.negSucc 867531482410, Int.ofNat 844588355593, Int.negSucc 624250056058, Int.ofNat 355746713667,
    Int.negSucc 144382728478, Int.ofNat 26965423860, Int.ofNat 12885747010, Int.negSucc 12225714220, Int.ofNat 2060146289, Int.ofNat 3099691399, Int.negSucc 2126815097, Int.negSucc 781708263,
    Int.ofNat 2216960359, Int.negSucc 1527613245, Int.negSucc 74605287, Int.ofNat 1161573330, Int.negSucc 1134794809, Int.ofNat 341338190, Int.ofNat 445116346, Int.negSucc 673567366,
    Int.ofNat 343864003, Int.ofNat 133818691, Int.negSucc 352456254, Int.ofNat 223443387, Int.ofNat 39953253, Int.negSucc 179276050, Int.ofNat 119235456, Int.ofNat 21631025,
    Int.negSucc 93267656, Int.ofNat 55719486, Int.ofNat 19584924, Int.negSucc 49668930, Int.ofNat 21770929, Int.ofNat 17288516, Int.negSucc 25958940, Int.ofNat 5694707,
    Int.ofNat 13719634, Int.negSucc 12384947, Int.negSucc 1414127, Int.ofNat 9054539, Int.negSucc 4738988, Int.negSucc 3196338, Int.ofNat 5230421, Int.negSucc 955859,
    Int.negSucc 2928577, Int.ofNat 2440420, Int.ofNat 374516, Int.negSucc 2103009, Int.ofNat 1075166, Int.ofNat 1098955, Int.negSucc 1220981, Int.negSucc 161979,
    Int.ofNat 654240, Int.negSucc 327240, Int.negSucc 58223, Int.ofNat 290444, Int.negSucc 195543, Int.negSucc 11880, Int.ofNat 79628, Int.negSucc 72506,
    Int.ofNat 37067, Int.negSucc 2802, Int.negSucc 6554, Int.ofNat 8095, Int.negSucc 4924, Int.ofNat 2444, Int.negSucc 982, Int.ofNat 340
],
  [
    Int.negSucc 2044860289112, Int.ofNat 4407686378697, Int.negSucc 5095795582322, Int.ofNat 5527628716696, Int.negSucc 5117903172102, Int.ofNat 3697426232819, Int.negSucc 1629653418698, Int.negSucc 388673894559,
    Int.ofNat 1702063016156, Int.negSucc 2013542193996, Int.ofNat 1474492980274, Int.negSucc 533768359242, Int.negSucc 328181014107, Int.ofNat 815992379521, Int.negSucc 888138805597, Int.ofNat 685266846716,
    Int.negSucc 398902043262, Int.ofNat 167023603798, Int.negSucc 38272457393, Int.negSucc 5770056138, Int.ofNat 7239642816, Int.ofNat 497794547, Int.negSucc 3326805708, Int.ofNat 1116478651,
    Int.ofNat 1744317215, Int.negSucc 2452118685, Int.ofNat 1119211082, Int.ofNat 629550376, Int.negSucc 1418074660, Int.ofNat 983419122, Int.negSucc 1019012, Int.negSucc 664747566,
    Int.ofNat 628933578, Int.negSucc 137998343, Int.negSucc 288253683, Int.ofNat 338625609, Int.negSucc 98662825, Int.negSucc 135348892, Int.ofNat 168208298, Int.negSucc 42727459,
    Int.negSucc 74141854, Int.ofNat 80037675, Int.negSucc 8737765, Int.negSucc 44898475, Int.ofNat 35394914, Int.ofNat 5712154, Int.negSucc 26986530, Int.ofNat 13529434,
    Int.ofNat 9691310, Int.negSucc 15028103, Int.ofNat 2694391, Int.ofNat 8345684, Int.negSucc 7007959, Int.negSucc 1336762, Int.ofNat 5654913, Int.negSucc 2485913,
    Int.negSucc 2319514, Int.ofNat 3102333, Int.negSucc 441165, Int.negSucc 2045914, Int.ofNat 1632425, Int.ofNat 746665, Int.negSucc 1423349, Int.ofNat 135623,
    Int.ofNat 618808, Int.negSucc 440996, Int.ofNat 36247, Int.ofNat 274371, Int.negSucc 236264, Int.ofNat 21725, Int.ofNat 75154, Int.negSucc 80729,
    Int.ofNat 45854, Int.negSucc 6529, Int.negSucc 7167, Int.ofNat 9880, Int.negSucc 6538, Int.ofNat 3390, Int.negSucc 1434, Int.ofNat 520
],
  [
    Int.ofNat 102640350632, Int.ofNat 55840697537, Int.negSucc 751477102660, Int.ofNat 1645000843483, Int.negSucc 2425201576062, Int.ofNat 2810098879062, Int.negSucc 2647332013032, Int.ofNat 1971137892450,
    Int.negSucc 987501949002, Int.negSucc 10213552386, Int.ofNat 757966972419, Int.negSucc 1115628930461, Int.ofNat 1097866823910, Int.negSucc 835289977946, Int.ofNat 495758473544, Int.negSucc 210590411789,
    Int.ofNat 38310949668, Int.ofNat 28585790795, Int.negSucc 31530013281, Int.ofNat 12907578110, Int.ofNat 1972877055, Int.negSucc 6198659720, Int.ofNat 3397678581, Int.ofNat 670636316,
    Int.negSucc 2627351915, Int.ofNat 2088845399, Int.negSucc 368629689, Int.negSucc 1023550527, Int.ofNat 1308303524, Int.negSucc 645919935, Int.negSucc 235162882, Int.ofNat 666092421,
    Int.negSucc 482379131, Int.ofNat 12746873, Int.ofNat 297945956, Int.negSucc 265449279, Int.ofNat 35305244, Int.ofNat 134832156, Int.negSucc 124923237, Int.ofNat 10908200,
    Int.ofNat 67833087, Int.negSucc 53178503, Int.negSucc 6555106, Int.ofNat 37278021, Int.negSucc 19512980, Int.negSucc 11888640, Int.ofNat 20595138, Int.negSucc 4883109,
    Int.negSucc 11120994, Int.ofNat 10396727, Int.ofNat 1025358, Int.negSucc 7850121, Int.ofNat 4528219, Int.ofNat 2487986, Int.negSucc 5102369, Int.ofNat 1611181,
    Int.ofNat 3016120, Int.negSucc 3048992, Int.negSucc 746424, Int.ofNat 2398476, Int.negSucc 522629, Int.negSucc 961250, Int.ofNat 805615, Int.negSucc 126132,
    Int.negSucc 509514, Int.ofNat 454886, Int.ofNat 66073, Int.negSucc 253742, Int.ofNat 154271, Int.negSucc 38504, Int.negSucc 53530, Int.ofNat 63301,
    Int.negSucc 33402, Int.ofNat 13910, Int.negSucc 508, Int.negSucc 2047, Int.ofNat 1949, Int.negSucc 1035, Int.ofNat 436, Int.negSucc 152
]
]

private def st_LHB_bxc3_p2 : List (List Int) := [
  [
    Int.ofNat 1234938633203, Int.negSucc 2516210266311, Int.ofNat 2548436274488, Int.negSucc 2326542512158, Int.ofNat 1662601998699, Int.negSucc 583360440865, Int.negSucc 641140324919, Int.ofNat 1622903699118,
    Int.negSucc 2054788003526, Int.ofNat 1860434147284, Int.negSucc 1212502977978, Int.ofNat 423350202887, Int.ofNat 214754164933, Int.negSucc 547374079587, Int.ofNat 582866542343, Int.negSucc 435849265572,
    Int.ofNat 240989322639, Int.negSucc 89175911285, Int.ofNat 9201223070, Int.ofNat 14161106604, Int.negSucc 10318907551, Int.ofNat 1634767770, Int.ofNat 2726025231, Int.negSucc 2733539537,
    Int.ofNat 1185052437, Int.ofNat 7186094, Int.negSucc 436840794, Int.ofNat 415637282, Int.negSucc 265212686, Int.ofNat 119644995, Int.negSucc 4590169, Int.negSucc 74245092,
    Int.ofNat 108298745, Int.negSucc 93883463, Int.ofNat 40289500, Int.ofNat 25108740, Int.negSucc 65633551, Int.ofNat 58256670, Int.negSucc 13099339, Int.negSucc 31581506,
    Int.ofNat 42353459, Int.negSucc 18090807, Int.negSucc 13737175, Int.ofNat 25000145, Int.negSucc 12173549, Int.negSucc 6525297, Int.ofNat 13292460, Int.negSucc 6159489,
    Int.negSucc 3782578, Int.ofNat 6580799, Int.negSucc 2341562, Int.negSucc 2342062, Int.ofNat 3023703, Int.negSucc 687651, Int.negSucc 1544921, Int.ofNat 1568856,
    Int.ofNat 329343, Int.negSucc 1358556, Int.ofNat 80364, Int.ofNat 854883, Int.negSucc 73857, Int.negSucc 336916, Int.ofNat 82099, Int.negSucc 19383,
    Int.negSucc 134016, Int.ofNat 149012, Int.ofNat 93576, Int.negSucc 125435, Int.ofNat 12987, Int.ofNat 35508, Int.negSucc 57410, Int.ofNat 35486,
    Int.negSucc 22, Int.negSucc 12536, Int.ofNat 15948, Int.negSucc 11089, Int.ofNat 6253, Int.negSucc 2886, Int.ofNat 1147, Int.negSucc 398
],
  [
    Int.ofNat 1179759949727, Int.negSucc 2542469497868, Int.ofNat 2959471457294, Int.negSucc 3291932519019, Int.ofNat 3219073771787, Int.negSucc 2600770230459, Int.ofNat 1554833160055, Int.negSucc 392397618356,
    Int.negSucc 541189767080, Int.ofNat 1024976744291, Int.negSucc 1038474110743, Int.ofNat 730708988830, Int.negSucc 319016575242, Int.negSucc 16935261975, Int.ofNat 193858610046, Int.negSucc 222436476404,
    Int.ofNat 164926255013, Int.negSucc 87005946556, Int.ofNat 28731958166, Int.negSucc 307645333, Int.negSucc 6463487152, Int.ofNat 4084238498, Int.negSucc 923572223, Int.negSucc 303681452,
    Int.ofNat 191743071, Int.ofNat 60652282, Int.ofNat 37056642, Int.negSucc 295391148, Int.ofNat 385041200, Int.negSucc 212897915, Int.negSucc 63505104, Int.ofNat 233165050,
    Int.negSucc 209551777, Int.ofNat 62980327, Int.ofNat 72015079, Int.negSucc 110724483, Int.ofNat 62671527, Int.ofNat 6200636, Int.negSucc 40531368, Int.ofNat 32137395,
    Int.negSucc 6705869, Int.negSucc 9762536, Int.ofNat 10716499, Int.negSucc 4797002, Int.ofNat 300924, Int.ofNat 1318433, Int.negSucc 2008663, Int.ofNat 2493888,
    Int.negSucc 1521080, Int.negSucc 814071, Int.ofNat 2340090, Int.negSucc 1617714, Int.negSucc 398078, Int.ofNat 1591070, Int.negSucc 1215936, Int.negSucc 16597,
    Int.ofNat 1254052, Int.negSucc 1219804, Int.negSucc 478125, Int.ofNat 1315108, Int.negSucc 131609, Int.negSucc 620282, Int.ofNat 308487, Int.negSucc 59071,
    Int.negSucc 191717, Int.ofNat 274013, Int.negSucc 5721, Int.negSucc 134346, Int.ofNat 87426, Int.negSucc 40434, Int.negSucc 14812, Int.ofNat 34855,
    Int.negSucc 22216, Int.ofNat 12882, Int.negSucc 3517, Int.ofNat 317, Int.ofNat 618, Int.negSucc 513, Int.ofNat 272, Int.negSucc 114
],
  [
    Int.ofNat 60595240773, Int.negSucc 289943241525, Int.ofNat 751279051430, Int.negSucc 1374710154216, Int.ofNat 1964500801481, Int.negSucc 2308215095612, Int.ofNat 2249962663684, Int.negSucc 1759615174818,
    Int.ofNat 957953117632, Int.negSucc 74967751038, Int.negSucc 643811284992, Int.ofNat 1035979259126, Int.negSucc 1075615720432, Int.ofNat 858891377983, Int.negSucc 538761185599, Int.ofNat 250199383983,
    Int.negSucc 64152866398, Int.negSucc 15842077005, Int.ofNat 26456915695, Int.negSucc 10789851939, Int.negSucc 3164977392, Int.ofNat 6670969058, Int.negSucc 3100335813, Int.negSucc 1312092691,
    Int.ofNat 2983552086, Int.negSucc 1880463515, Int.negSucc 163390932, Int.ofNat 1421750873, Int.negSucc 1313333967, Int.ofNat 353590422, Int.ofNat 535794469, Int.negSucc 763228623,
    Int.ofNat 377440145, Int.ofNat 146027166, Int.negSucc 374495175, Int.ofNat 235364549, Int.ofNat 34740367, Int.negSucc 172315152, Int.ofNat 112430244, Int.ofNat 19963120,
    Int.negSucc 81718813, Int.ofNat 43457403, Int.ofNat 21899341, Int.negSucc 41027794, Int.ofNat 11268769, Int.ofNat 20419396, Int.negSucc 20696184, Int.negSucc 1408483,
    Int.ofNat 16112041, Int.negSucc 9386874, Int.negSucc 5696339, Int.ofNat 10607152, Int.negSucc 3061015, Int.negSucc 5820014, Int.ofNat 6329516, Int.ofNat 359239,
    Int.negSucc 4915316, Int.ofNat 2499115, Int.ofNat 1748183, Int.negSucc 2572994, Int.ofNat 704287, Int.ofNat 1336143, Int.negSucc 1463758, Int.negSucc 123392,
    Int.ofNat 950473, Int.negSucc 451839, Int.negSucc 142963, Int.ofNat 356585, Int.negSucc 248662, Int.ofNat 8765, Int.ofNat 101227, Int.negSucc 91255,
    Int.ofNat 50007, Int.negSucc 10747, Int.negSucc 4387, Int.ofNat 7101, Int.negSucc 4841, Int.ofNat 2438, Int.negSucc 1002, Int.ofNat 350
],
  [
    Int.negSucc 1343643015159, Int.ofNat 2952832469957, Int.negSucc 3488297609075, Int.ofNat 3690646107302, Int.negSucc 3034181663951, Int.ofNat 1447125658107, Int.ofNat 600721426843, Int.negSucc 2347384732024,
    Int.ofNat 3154996592856, Int.negSucc 2831597367136, Int.ofNat 1681148553707, Int.negSucc 289014488217, Int.negSucc 796745499078, Int.ofNat 1297800053978, Int.negSucc 1250116457882, Int.ofNat 887354076116,
    Int.negSucc 470125899593, Int.ofNat 164691672096, Int.negSucc 13538135846, Int.negSucc 24029091872, Int.ofNat 11534950103, Int.ofNat 5571036349, Int.negSucc 10428436049, Int.ofNat 5428211085,
    Int.ofNat 1351724349, Int.negSucc 4571614776, Int.ofNat 3579352142, Int.negSucc 634456985, Int.negSucc 1655091682, Int.ofNat 2026338606, Int.negSucc 890035812, Int.negSucc 460390792,
    Int.ofNat 993104017, Int.negSucc 596571512, Int.negSucc 107415919, Int.ofNat 463518158, Int.negSucc 311050703, Int.negSucc 41416642, Int.ofNat 223831100, Int.negSucc 141390655,
    Int.negSucc 35998102, Int.ofNat 113984143, Int.negSucc 56801832, Int.negSucc 33138535, Int.ofNat 58514472, Int.negSucc 18137795, Int.negSucc 25763184, Int.ofNat 28914876,
    Int.negSucc 1859285, Int.negSucc 17655558, Int.ofNat 12272771, Int.ofNat 3642000, Int.negSucc 10263573, Int.ofNat 3995071, Int.ofNat 4444504, Int.negSucc 5120566,
    Int.negSucc 91541, Int.ofNat 3078399, Int.negSucc 1672602, Int.negSucc 804433, Int.ofNat 1718722, Int.negSucc 396324, Int.negSucc 1037370, Int.ofNat 609688,
    Int.ofNat 299952, Int.negSucc 390313, Int.ofNat 118610, Int.ofNat 114666, Int.negSucc 169901, Int.ofNat 43209, Int.ofNat 47657, Int.negSucc 54151,
    Int.ofNat 30400, Int.negSucc 973, Int.negSucc 10549, Int.ofNat 11116, Int.negSucc 7312, Int.ofNat 3746, Int.negSucc 1597, Int.ofNat 584
],
  [
    Int.negSucc 685725524424, Int.ofNat 1517564574664, Int.negSucc 1906451695731, Int.ofNat 2392317056999, Int.negSucc 2753739238388, Int.ofNat 2754486817062, Int.negSucc 2241331509560, Int.ofNat 1235374263288,
    Int.ofNat 43679091427, Int.negSucc 1251604913263, Int.ofNat 2063420467734, Int.negSucc 2310810537117, Int.ofNat 2038778256729, Int.negSucc 1456963974182, Int.ofNat 823451517710, Int.negSucc 331313489825,
    Int.ofNat 53667744234, Int.ofNat 41373695263, Int.negSucc 34808650458, Int.ofNat 1457385100, Int.ofNat 18164419283, Int.negSucc 16879518512, Int.ofNat 4895192026, Int.ofNat 5805984030,
    Int.negSucc 9289230351, Int.ofNat 6162757438, Int.negSucc 512688258, Int.negSucc 3551773547, Int.ofNat 4119797904, Int.negSucc 1927280194, Int.negSucc 775476615, Int.ofNat 2042977802,
    Int.negSucc 1463123692, Int.ofNat 48648460, Int.ofNat 887275768, Int.negSucc 806928483, Int.ofNat 131037964, Int.ofNat 389342894, Int.negSucc 387608105, Int.ofNat 61078048,
    Int.ofNat 188956451, Int.negSucc 172929663, Int.ofNat 5959426, Int.ofNat 100820170, Int.negSucc 70387940, Int.negSucc 16332953, Int.ofNat 54775711, Int.negSucc 24037521,
    Int.negSucc 20427442, Int.ofNat 27727823, Int.negSucc 3572943, Int.negSucc 15676542, Int.ofNat 11984476, Int.ofNat 2997152, Int.negSucc 10056625, Int.ofNat 4160126,
    Int.ofNat 4626306, Int.negSucc 5835764, Int.negSucc 155805, Int.ofNat 4352925, Int.negSucc 1849690, Int.negSucc 1922929, Int.ofNat 1888718, Int.ofNat 25270,
    Int.negSucc 1038130, Int.ofNat 726122, Int.ofNat 141591, Int.negSucc 521993, Int.ofNat 283475, Int.ofNat 18771, Int.negSucc 148811, Int.ofNat 127691,
    Int.negSucc 48361, Int.negSucc 2095, Int.ofNat 19553, Int.negSucc 17201, Int.ofNat 10174, Int.negSucc 4753, Int.ofNat 1857, Int.negSucc 624
],
  [
    Int.ofNat 560273604716, Int.negSucc 1272801422247, Int.ofNat 1550032145620, Int.negSucc 1545318873765, Int.ofNat 927434229564, Int.ofNat 295094263791, Int.negSucc 1729743322346, Int.ofNat 2803894743336,
    Int.negSucc 3080734892093, Int.ofNat 2487310541286, Int.negSucc 1326232847673, Int.ofNat 87931789525, Int.ofNat 803902034855, Int.negSucc 1164524818865, Int.ofNat 1064909950969, Int.negSucc 723111500424,
    Int.ofNat 361125768592, Int.negSucc 110276009015, Int.negSucc 4786893950, Int.ofNat 26039447784, Int.negSucc 9654689466, Int.negSucc 6916361653, Int.ofNat 11315504912, Int.negSucc 6762496293,
    Int.ofNat 376763444, Int.ofNat 3327594174, Int.negSucc 3546596721, Int.ofNat 1703424334, Int.ofNat 313857569, Int.negSucc 1286069591, Int.ofNat 1051843378, Int.negSucc 240303555,
    Int.negSucc 376651618, Int.ofNat 446272778, Int.negSucc 147797570, Int.negSucc 128085022, Int.ofNat 164779481, Int.negSucc 34214896, Int.negSucc 71565914, Int.ofNat 59513186,
    Int.ofNat 13298146, Int.negSucc 49314832, Int.ofNat 20680720, Int.ofNat 23483676, Int.negSucc 31418816, Int.ofNat 4621843, Int.ofNat 19861179, Int.negSucc 17531714,
    Int.negSucc 2052118, Int.ofNat 13817185, Int.negSucc 7890267, Int.negSucc 4097385, Int.ofNat 8010606, Int.negSucc 2743159, Int.negSucc 3489961, Int.ofNat 4522855,
    Int.negSucc 707802, Int.negSucc 3192127, Int.ofNat 2503361, Int.ofNat 1185362, Int.negSucc 2158875, Int.ofNat 229093, Int.ofNat 976094, Int.negSucc 744156,
    Int.negSucc 26392, Int.ofNat 551089, Int.negSucc 339897, Int.negSucc 103660, Int.ofNat 236602, Int.negSucc 156870, Int.ofNat 26788, Int.ofNat 54128,
    Int.negSucc 58643, Int.ofNat 37904, Int.negSucc 16321, Int.ofNat 4549, Int.negSucc 223, Int.negSucc 628, Int.ofNat 465, Int.negSucc 219
],
  [
    Int.ofNat 786477797385, Int.negSucc 1754802026824, Int.ofNat 2176384142819, Int.negSucc 2535483772563, Int.ofNat 2520481998317, Int.negSucc 1982440146455, Int.ofNat 1015914937574, Int.ofNat 90163956719,
    Int.negSucc 996103654974, Int.ofNat 1466311034846, Int.negSucc 1455829701110, Int.ofNat 1095933166897, Int.negSucc 603766320102, Int.ofNat 175059522948, Int.ofNat 85383763650, Int.negSucc 173156616340,
    Int.ofNat 147493547051, Int.negSucc 80919584845, Int.ofNat 23804201142, Int.ofNat 5523347320, Int.negSucc 11534761157, Int.ofNat 6574508616, Int.negSucc 438630964, Int.negSucc 2741864327,
    Int.ofNat 2921033608, Int.negSucc 1559849194, Int.ofNat 39428497, Int.ofNat 842271740, Int.negSucc 890020112, Int.ofNat 384364973, Int.ofNat 171028262, Int.negSucc 390786079,
    Int.ofNat 233951374, Int.ofNat 51848599, Int.negSucc 193817473, Int.ofNat 119663010, Int.ofNat 38789969, Int.negSucc 115657289, Int.ofNat 65238862, Int.ofNat 30488709,
    Int.negSucc 71805663, Int.ofNat 36606575, Int.ofNat 21369314, Int.negSucc 42860706, Int.ofNat 19160010, Int.ofNat 14382466, Int.negSucc 24166315, Int.ofNat 8855981,
    Int.ofNat 9605506, Int.negSucc 13143252, Int.ofNat 3162751, Int.ofNat 6438029, Int.negSucc 6761090, Int.ofNat 539231, Int.ofNat 4409904, Int.negSucc 3362307,
    Int.negSucc 1106120, Int.ofNat 2735024, Int.negSucc 736299, Int.negSucc 923803, Int.ofNat 1096216, Int.negSucc 363023, Int.negSucc 681458, Int.ofNat 674250,
    Int.ofNat 106832, Int.negSucc 396698, Int.ofNat 221632, Int.ofNat 17275, Int.negSucc 180826, Int.ofNat 158063, Int.negSucc 54325, Int.negSucc 17234,
    Int.ofNat 48931, Int.negSucc 44790, Int.ofNat 29927, Int.negSucc 16205, Int.ofNat 7490, Int.negSucc 3034, Int.ofNat 1092, Int.negSucc 353
],
  [
    Int.negSucc 178237264321, Int.ofNat 374767321007, Int.negSucc 372323629899, Int.ofNat 230827250944, Int.ofNat 111248401083, Int.negSucc 572219791605, Int.ofNat 945209020199, Int.negSucc 1014748226263,
    Int.ofNat 692336859263, Int.negSucc 77869284704, Int.negSucc 592386337586, Int.ofNat 1073014993770, Int.negSucc 1229021451785, Int.ofNat 1080043594061, Int.negSucc 757779565518, Int.ofNat 418384796031,
    Int.negSucc 167836311115, Int.ofNat 35449363214, Int.ofNat 6721628189, Int.negSucc 5485757912, Int.negSucc 3512815452, Int.ofNat 5707736440, Int.negSucc 1843365340, Int.negSucc 2459729542,
    Int.ofNat 3681455924, Int.negSucc 1969323237, Int.negSucc 548445617, Int.ofNat 1945490496, Int.negSucc 1648366207, Int.ofNat 356821934, Int.ofNat 775082492, Int.negSucc 1022985509,
    Int.ofNat 474886744, Int.ofNat 234412964, Int.negSucc 529926917, Int.ofNat 320218851, Int.ofNat 64966323, Int.negSucc 257206541, Int.ofNat 165039360, Int.ofNat 32308967,
    Int.negSucc 126460825, Int.ofNat 70833960, Int.ofNat 29637746, Int.negSucc 64013883, Int.ofNat 23303514, Int.ofNat 26045577, Int.negSucc 32074280, Int.ofNat 2798812,
    Int.ofNat 20081628, Int.negSucc 14334533, Int.negSucc 4774555, Int.ofNat 12796708, Int.negSucc 5069157, Int.negSucc 5717646, Int.ofNat 7731440, Int.negSucc 717998,
    Int.negSucc 5730566, Int.ofNat 3706031, Int.ofNat 2385232, Int.negSucc 3491846, Int.ofNat 199710, Int.ofNat 1839075, Int.negSucc 1274242, Int.negSucc 315900,
    Int.ofNat 1066972, Int.negSucc 431037, Int.negSucc 340259, Int.ofNat 432353, Int.negSucc 164894, Int.negSucc 88695, Int.ofNat 163070, Int.negSucc 97603,
    Int.ofNat 21321, Int.ofNat 20622, Int.negSucc 27965, Int.ofNat 20258, Int.negSucc 11011, Int.ofNat 4903, Int.negSucc 1860, Int.ofNat 613
]
]

private def st_LHB_bxc3_p3 : List (List Int) := [
  [
    Int.negSucc 168043455649, Int.ofNat 522903172111, Int.negSucc 931189735482, Int.ofNat 1206670953081, Int.negSucc 1031010992601, Int.ofNat 337631121390, Int.ofNat 633778804833, Int.negSucc 1472606156765,
    Int.ofNat 1828499906400, Int.negSucc 1592309406727, Int.ofNat 926611402013, Int.negSucc 148552585087, Int.negSucc 446142415714, Int.ofNat 711485103716, Int.negSucc 674742059143, Int.ofNat 470081737163,
    Int.negSucc 242724741705, Int.ofNat 82027709156, Int.negSucc 7098861870, Int.negSucc 8225511362, Int.ofNat 319032877, Int.ofNat 6889468777, Int.negSucc 6425183258, Int.ofNat 1538632604,
    Int.ofNat 2650014081, Int.negSucc 3677225524, Int.ofNat 2100017959, Int.ofNat 157227256, Int.negSucc 1485621716, Int.ofNat 1399564248, Int.negSucc 441089070, Int.negSucc 469003243,
    Int.ofNat 729743155, Int.negSucc 372222593, Int.negSucc 136268942, Int.ofNat 360816067, Int.negSucc 221222294, Int.negSucc 49234486, Int.ofNat 184191483, Int.negSucc 116519226,
    Int.negSucc 27422064, Int.ofNat 97569238, Int.negSucc 57162107, Int.negSucc 19976122, Int.ofNat 51720137, Int.negSucc 25523217, Int.negSucc 14465705, Int.ofNat 26880331,
    Int.negSucc 9706820, Int.negSucc 10300079, Int.ofNat 12921784, Int.negSucc 2363407, Int.negSucc 6433369, Int.ofNat 5952487, Int.ofNat 469229, Int.negSucc 4400816,
    Int.ofNat 1817264, Int.ofNat 1924877, Int.negSucc 1610052, Int.negSucc 254198, Int.ofNat 821435, Int.negSucc 423543, Int.negSucc 322730, Int.ofNat 455248,
    Int.ofNat 89908, Int.negSucc 266156, Int.ofNat 35320, Int.ofNat 98117, Int.negSucc 90230, Int.ofNat 5907, Int.ofNat 57548, Int.negSucc 49062,
    Int.ofNat 18024, Int.ofNat 6999, Int.negSucc 15343, Int.ofNat 13122, Int.negSucc 8014, Int.ofNat 3930, Int.negSucc 1623, Int.ofNat 579
],
  [
    Int.negSucc 119938569987, Int.ofNat 244987274045, Int.negSucc 267317156631, Int.ofNat 314135360011, Int.negSucc 366193224246, Int.ofNat 367935377937, Int.negSucc 252546905212, Int.negSucc 10537748680,
    Int.ofNat 380383714422, Int.negSucc 751188355620, Int.ofNat 1001225340231, Int.negSucc 1054133348147, Int.ofNat 914287443095, Int.negSucc 656769007078, Int.ofNat 382758627092, Int.negSucc 170563797051,
    Int.ofNat 49548834909, Int.negSucc 4869841489, Int.ofNat 1379216481, Int.negSucc 7834161202, Int.ofNat 8820029993, Int.negSucc 3332553962, Int.negSucc 3233164260, Int.ofNat 6277802765,
    Int.negSucc 4922429291, Int.ofNat 1227536238, Int.ofNat 2015954184, Int.negSucc 3096219055, Int.ofNat 2022318970, Int.negSucc 59987181, Int.negSucc 1321025958, Int.ofNat 1406238021,
    Int.negSucc 521211422, Int.negSucc 434861000, Int.ofNat 762423640, Int.negSucc 421685702, Int.negSucc 117244786, Int.ofNat 376532282, Int.negSucc 247767454, Int.negSucc 31430067,
    Int.ofNat 181477487, Int.negSucc 124952238, Int.negSucc 15450974, Int.ofNat 87881252, Int.negSucc 55195341, Int.negSucc 12940779, Int.ofNat 42180724, Int.negSucc 20851980,
    Int.negSucc 11544113, Int.ofNat 19164309, Int.negSucc 4715248, Int.negSucc 8163080, Int.ofNat 7365356, Int.ofNat 979648, Int.negSucc 5118841, Int.ofNat 1542715,
    Int.ofNat 2613460, Int.negSucc 1957093, Int.negSucc 742134, Int.ofNat 1811700, Int.negSucc 464263, Int.negSucc 1337970, Int.ofNat 963877, Int.ofNat 554975,
    Int.negSucc 849918, Int.ofNat 157856, Int.ofNat 376079, Int.negSucc 400508, Int.ofNat 85989, Int.ofNat 160825, Int.negSucc 181218, Int.ofNat 92741,
    Int.negSucc 3963, Int.negSucc 35658, Int.ofNat 37359, Int.negSucc 24898, Int.ofNat 12889, Int.negSucc 5538, Int.ofNat 2038, Int.negSucc 654
],
  [
    Int.negSucc 236807186533, Int.ofNat 468872535406, Int.negSucc 471975509876, Int.ofNat 517746845133, Int.negSucc 620926217933, Int.ofNat 749065839820, Int.negSucc 829709284634, Int.ofNat 790117730423,
    Int.negSucc 603361060935, Int.ofNat 309468584422, Int.ofNat 2467888065, Int.negSucc 239227515073, Int.ofNat 347209841650, Int.negSucc 330452249137, Int.ofNat 237036800160, Int.negSucc 127280349103,
    Int.ofNat 44585243086, Int.negSucc 3247348205, Int.negSucc 5795138863, Int.ofNat 394463845, Int.ofNat 5372569329, Int.negSucc 6086889231, Int.ofNat 3007668270, Int.ofNat 476269961,
    Int.negSucc 2178128987, Int.ofNat 1944946776, Int.negSucc 798948367, Int.negSucc 211332353, Int.ofNat 613533237, Int.negSucc 490552137, Int.ofNat 166522217, Int.ofNat 82894016,
    Int.negSucc 157447560, Int.ofNat 104545832, Int.negSucc 22464618, Int.negSucc 23809127, Int.ofNat 28482837, Int.negSucc 16814196, Int.ofNat 8574732, Int.negSucc 4487813,
    Int.negSucc 2505306, Int.ofNat 10835013, Int.negSucc 12328235, Int.ofNat 3890623, Int.ofNat 7767407, Int.negSucc 11575802, Int.ofNat 4585340, Int.ofNat 5168087,
    Int.negSucc 8599945, Int.ofNat 3673700, Int.ofNat 3730802, Int.negSucc 6085670, Int.ofNat 2104124, Int.ofNat 3032272, Int.negSucc 3912306, Int.ofNat 498364,
    Int.ofNat 2211187, Int.negSucc 1711933, Int.ofNat 206218, Int.ofNat 1056166, Int.negSucc 1340294, Int.negSucc 10905, Int.ofNat 1026756, Int.negSucc 531799,
    Int.negSucc 214206, Int.ofNat 447258, Int.negSucc 265819, Int.negSucc 70521, Int.ofNat 211201, Int.negSucc 142864, Int.ofNat 35748, Int.ofNat 33727,
    Int.negSucc 47247, Int.ofNat 33920, Int.negSucc 17430, Int.ofNat 6836, Int.negSucc 2014, Int.ofNat 377, Int.ofNat 9, Int.negSucc 45
],
  [
    Int.ofNat 333220873468, Int.negSucc 789496641741, Int.ofNat 1046157509714, Int.negSucc 1179098643794, Int.ofNat 970483428642, Int.negSucc 402260033241, Int.negSucc 316297134257, Int.ofNat 868696260484,
    Int.negSucc 1015101285365, Int.ofNat 720858741713, Int.negSucc 157093287677, Int.negSucc 411244740690, Int.ofNat 768729743775, Int.negSucc 838786963262, Int.ofNat 682448050075, Int.negSucc 430115904659,
    Int.ofNat 201155225736, Int.negSucc 56561666279, Int.negSucc 2889115895, Int.ofNat 9608894106, Int.ofNat 1156387116, Int.negSucc 8415913105, Int.ofNat 7113279953, Int.negSucc 1287234055,
    Int.negSucc 3522060649, Int.ofNat 4534996919, Int.negSucc 2345702274, Int.negSucc 644640650, Int.ofNat 2271371424, Int.negSucc 1888312312, Int.ofNat 366812559, Int.ofNat 900010105,
    Int.negSucc 1105360391, Int.ofNat 447652496, Int.ofNat 300708108, Int.negSucc 547094231, Int.ofNat 280227385, Int.ofNat 103581110, Int.negSucc 252816799, Int.ofNat 134388591,
    Int.ofNat 49711236, Int.negSucc 116175944, Int.ofNat 52660045, Int.ofNat 32687696, Int.negSucc 53392069, Int.ofNat 15520779, Int.ofNat 22637342, Int.negSucc 23951180,
    Int.ofNat 741646, Int.ofNat 14442234, Int.negSucc 9304915, Int.negSucc 3392788, Int.ofNat 8183140, Int.negSucc 2600755, Int.negSucc 4098187, Int.ofNat 3602135,
    Int.ofNat 889811, Int.negSucc 2240959, Int.ofNat 662976, Int.ofNat 797741, Int.negSucc 1008838, Int.negSucc 61803, Int.ofNat 727926, Int.negSucc 174766,
    Int.negSucc 306418, Int.ofNat 203996, Int.ofNat 15880, Int.negSucc 135259, Int.ofNat 93040, Int.ofNat 10432, Int.negSucc 52209, Int.ofNat 43503,
    Int.negSucc 16437, Int.negSucc 2605, Int.ofNat 8864, Int.negSucc 7737, Int.ofNat 4683, Int.negSucc 2266, Int.ofNat 924, Int.negSucc 326
],
  [
    Int.ofNat 51831839347, Int.negSucc 211910893105, Int.ofNat 474355052792, Int.negSucc 732516129911, Int.ofNat 805105759731, Int.negSucc 574744311072, Int.ofNat 48599602427, Int.ofNat 636946950912,
    Int.negSucc 1271971332782, Int.ofNat 1663086423889, Int.negSucc 1713598777263, Int.ofNat 1454920933752, Int.negSucc 1017589506617, Int.ofNat 562767991327, Int.negSucc 213226534382, Int.ofNat 16855713206,
    Int.ofNat 47560595753, Int.negSucc 36652963381, Int.ofNat 5519874374, Int.ofNat 13848383794, Int.negSucc 14552240672, Int.ofNat 4519081991, Int.ofNat 5550368238, Int.negSucc 9446021327,
    Int.ofNat 6878695355, Int.negSucc 1290218204, Int.negSucc 3278545238, Int.ofNat 4538073591, Int.negSucc 2730659681, Int.negSucc 145615447, Int.ofNat 1972740785, Int.negSucc 1895454542,
    Int.ofNat 573411656, Int.ofNat 667489734, Int.negSucc 968064680, Int.ofNat 437868972, Int.ofNat 221499950, Int.negSucc 445730115, Int.ofNat 216526921, Int.ofNat 103274880,
    Int.negSucc 206142363, Int.ofNat 83236647, Int.ofNat 69766789, Int.negSucc 98577745, Int.ofNat 21187254, Int.ofNat 49811912, Int.negSucc 47152971, Int.negSucc 2733552,
    Int.ofNat 33898488, Int.negSucc 19872855, Int.negSucc 10003226, Int.ofNat 19815265, Int.negSucc 6227664, Int.negSucc 9504595, Int.ofNat 10414078, Int.negSucc 126695,
    Int.negSucc 7130382, Int.ofNat 4698448, Int.ofNat 2357371, Int.negSucc 4732266, Int.ofNat 714131, Int.ofNat 2612871, Int.negSucc 1656172, Int.negSucc 516003,
    Int.ofNat 1223108, Int.negSucc 527731, Int.negSucc 352942, Int.ofNat 535572, Int.negSucc 220450, Int.negSucc 74213, Int.ofNat 168284, Int.negSucc 116233,
    Int.ofNat 38863, Int.ofNat 6152, Int.negSucc 18143, Int.ofNat 14490, Int.negSucc 8059, Int.ofNat 3583, Int.negSucc 1340, Int.ofNat 432
],
  [
    Int.negSucc 147573323577, Int.ofNat 574646612540, Int.negSucc 1173696283468, Int.ofNat 1544217149551, Int.negSucc 1220656946915, Int.ofNat 159481805095, Int.ofNat 1203755723352, Int.negSucc 2210412427783,
    Int.ofNat 2368212084350, Int.negSucc 1620529972980, Int.ofNat 342317203287, Int.ofNat 902090998670, Int.negSucc 1664254179742, Int.ofNat 1797572017526, Int.negSucc 1447953789997, Int.ofNat 902759096811,
    Int.negSucc 417545863864, Int.ofNat 117533645527, Int.ofNat 1772212152, Int.negSucc 13097533448, Int.negSucc 8486657378, Int.ofNat 20631857136, Int.negSucc 15016754642, Int.ofNat 1326906848,
    Int.ofNat 8925292631, Int.negSucc 10610699101, Int.ofNat 5511160506, Int.ofNat 1172934828, Int.negSucc 4907542593, Int.ofNat 4300252350, Int.negSucc 1109494557, Int.negSucc 1719092725,
    Int.ofNat 2355899467, Int.negSucc 1071569222, Int.negSucc 540395264, Int.ofNat 1146994322, Int.negSucc 627722617, Int.negSucc 205069478, Int.ofNat 556606291, Int.negSucc 305995898,
    Int.negSucc 114889402, Int.ofNat 278878350, Int.negSucc 132489893, Int.negSucc 80317206, Int.ofNat 140604059, Int.negSucc 48383830, Int.negSucc 55677249, Int.ofNat 69202769,
    Int.negSucc 10846054, Int.negSucc 36761708, Int.ofNat 30456443, Int.ofNat 3413758, Int.negSucc 21165858, Int.ofNat 11496716, Int.ofNat 6099525, Int.negSucc 11641873,
    Int.ofNat 3307568, Int.ofNat 6331374, Int.negSucc 5762984, Int.negSucc 1475601, Int.ofNat 4219225, Int.negSucc 1101055, Int.negSucc 1764710, Int.ofNat 1622240,
    Int.ofNat 36633, Int.negSucc 981855, Int.ofNat 595527, Int.ofNat 118090, Int.negSucc 387376, Int.ofNat 260625, Int.negSucc 40164, Int.negSucc 75915,
    Int.ofNat 84212, Int.negSucc 50050, Int.ofNat 19157, Int.negSucc 3565, Int.negSucc 1217, Int.ofNat 1539, Int.negSucc 885, Int.ofNat 377
],
  [
    Int.ofNat 180760497852, Int.negSucc 336128134255, Int.ofNat 250599474941, Int.negSucc 103450155017, Int.negSucc 48863667673, Int.ofNat 79355856978, Int.ofNat 150748601166, Int.negSucc 691694216003,
    Int.ofNat 1437584462725, Int.negSucc 2150913260482, Int.ofNat 2574228412013, Int.negSucc 2560657872479, Int.ofNat 2141918691206, Int.negSucc 1496924336349, Int.ofNat 849880122775, Int.negSucc 365319825970,
    Int.ofNat 96925010697, Int.negSucc 3105667178, Int.ofNat 1309832525, Int.negSucc 20245084450, Int.ofNat 24622866468, Int.negSucc 11672868904, Int.negSucc 6015703332, Int.ofNat 16312594720,
    Int.negSucc 15077422192, Int.ofNat 5943382623, Int.ofNat 3943650541, Int.negSucc 8763477267, Int.ofNat 7022836878, Int.negSucc 1530209830, Int.negSucc 3225550243, Int.ofNat 4356249524,
    Int.negSucc 2172189534, Int.negSucc 789427450, Int.ofNat 2155730264, Int.negSucc 1443078495, Int.negSucc 109667832, Int.ofNat 1007376178, Int.negSucc 764824295, Int.negSucc 12443443,
    Int.ofNat 485881367, Int.negSucc 364654518, Int.negSucc 29528962, Int.ofNat 247362429, Int.negSucc 158425427, Int.negSucc 42152251, Int.ofNat 128423760, Int.negSucc 60702774,
    Int.negSucc 40986107, Int.ofNat 64758677, Int.negSucc 15619378, Int.negSucc 30569437, Int.ofNat 29628154, Int.ofNat 596818, Int.negSucc 20572294, Int.ofNat 12436588,
    Int.ofNat 7346945, Int.negSucc 12389362, Int.ofNat 1393594, Int.ofNat 6987492, Int.negSucc 4498583, Int.negSucc 1758369, Int.ofNat 3787336, Int.negSucc 1099652,
    Int.negSucc 1605732, Int.ofNat 1597055, Int.negSucc 202101, Int.negSucc 703972, Int.ofNat 679656, Int.negSucc 230200, Int.negSucc 102783, Int.ofNat 189906,
    Int.negSucc 138207, Int.ofNat 65469, Int.negSucc 20179, Int.ofNat 2089, Int.ofNat 2042, Int.negSucc 1716, Int.ofNat 840, Int.negSucc 316
],
  [
    Int.negSucc 251454352123, Int.ofNat 183085087124, Int.ofNat 520506700089, Int.negSucc 1014462836995, Int.ofNat 772296482452, Int.ofNat 302783687063, Int.negSucc 1793883613231, Int.ofNat 3009882884333,
    Int.negSucc 3382002458673, Int.ofNat 2764854914534, Int.negSucc 1473541841886, Int.ofNat 68959678892, Int.ofNat 949130626403, Int.negSucc 1356322846738, Int.ofNat 1231009240006, Int.negSucc 827969153510,
    Int.ofNat 407589438584, Int.negSucc 122281738211, Int.negSucc 2503204029, Int.ofNat 19699486324, Int.ofNat 2553032836, Int.negSucc 20158368952, Int.ofNat 20145721182, Int.negSucc 8668536438,
    Int.negSucc 3567119646, Int.ofNat 9728473315, Int.negSucc 8712942932, Int.ofNat 3442475205, Int.ofNat 1900232918, Int.negSucc 4326719417, Int.ofNat 3348562745, Int.negSucc 654771656,
    Int.negSucc 1480207287, Int.ofNat 1836009841, Int.negSucc 792658822, Int.negSucc 407259446, Int.ofNat 833148759, Int.negSucc 459280111, Int.negSucc 117499525, Int.ofNat 362724895,
    Int.negSucc 211217845, Int.negSucc 53388829, Int.ofNat 162480470, Int.negSucc 84471853, Int.negSucc 35946446, Int.ofNat 74308499, Int.negSucc 29226673, Int.negSucc 25195628,
    Int.ofNat 34170486, Int.negSucc 6496779, Int.negSucc 16395095, Int.ofNat 14290527, Int.ofNat 828116, Int.negSucc 9858682, Int.ofNat 5619789, Int.ofNat 3517013,
    Int.negSucc 5379405, Int.ofNat 564040, Int.ofNat 2747133, Int.negSucc 1988138, Int.negSucc 501070, Int.ofNat 1623935, Int.negSucc 528568, Int.negSucc 630852,
    Int.ofNat 577943, Int.negSucc 85705, Int.negSucc 188284, Int.ofNat 186347, Int.negSucc 80587, Int.ofNat 22570, Int.negSucc 3104, Int.negSucc 9454,
    Int.ofNat 21750, Int.negSucc 27407, Int.ofNat 24378, Int.negSucc 16825, Int.ofNat 9482, Int.negSucc 4502, Int.ofNat 1838, Int.negSucc 654
]
]

private def st_LHB_bxc3_p4 : List (List Int) := [
  [
    Int.negSucc 94359160649, Int.ofNat 351989602644, Int.negSucc 691306238988, Int.ofNat 875351185293, Int.negSucc 660177918043, Int.ofNat 99920671760, Int.ofNat 460782780380, Int.negSucc 608795112313,
    Int.ofNat 138780421968, Int.ofNat 808439087697, Int.negSucc 1830807215210, Int.ofNat 2501482969761, Int.negSucc 2594257892204, Int.ofNat 2165076005821, Int.negSucc 1468386520061, Int.ofNat 790952743557,
    Int.negSucc 315131080346, Int.ofNat 76513226633, Int.negSucc 7477066017, Int.ofNat 12655849519, Int.negSucc 24495554143, Int.ofNat 18931080104, Int.negSucc 1731878642, Int.negSucc 12912230502,
    Int.ofNat 16565748360, Int.negSucc 10020881154, Int.negSucc 176513030, Int.ofNat 7172521300, Int.negSucc 7794537423, Int.ofNat 3498455901, Int.ofNat 1593686810, Int.negSucc 3947020877,
    Int.ofNat 2831182258, Int.negSucc 128665944, Int.negSucc 1698447020, Int.ofNat 1595966769, Int.negSucc 309974009, Int.negSucc 737321137, Int.ofNat 791737626, Int.negSucc 171085436,
    Int.negSucc 355820034, Int.ofNat 373228007, Int.negSucc 54548192, Int.negSucc 190599902, Int.ofNat 167272867, Int.ofNat 1880673, Int.negSucc 105261846, Int.ofNat 69263901,
    Int.ofNat 21017731, Int.negSucc 56811309, Int.ofNat 22456150, Int.ofNat 21523102, Int.negSucc 27725033, Int.ofNat 3203002, Int.ofNat 16297227, Int.negSucc 11431150,
    Int.negSucc 4035700, Int.ofNat 9521933, Int.negSucc 2856433, Int.negSucc 4653967, Int.ofNat 4374144, Int.ofNat 754647, Int.negSucc 2968220, Int.ofNat 1070455,
    Int.ofNat 1010623, Int.negSucc 1180028, Int.ofNat 209157, Int.ofNat 488371, Int.negSucc 454526, Int.ofNat 114348, Int.ofNat 115862, Int.negSucc 147975,
    Int.ofNat 83606, Int.negSucc 20795, Int.negSucc 8699, Int.ofNat 13646, Int.negSucc 9469, Int.ofNat 4796, Int.negSucc 1972, Int.ofNat 687
],
  [
    Int.ofNat 529745281848, Int.negSucc 904865756604, Int.ofNat 552621984238, Int.negSucc 270722695938, Int.ofNat 322375349786, Int.negSucc 805770162816, Int.ofNat 1587546196998, Int.negSucc 2365926556276,
    Int.ofNat 2823554707375, Int.negSucc 2781507461838, Int.ofNat 2272012167764, Int.negSucc 1500283662011, Int.ofNat 729864378751, Int.negSucc 161882102212, Int.negSucc 130554175876, Int.ofNat 193368577166,
    Int.negSucc 132207602448, Int.ofNat 46823303723, Int.ofNat 6924802745, Int.negSucc 19356306269, Int.ofNat 7160512765, Int.ofNat 8890710330, Int.negSucc 16546210597, Int.ofNat 13842172404,
    Int.negSucc 5126533524, Int.negSucc 3645003611, Int.ofNat 8129895456, Int.negSucc 7131455801, Int.ofNat 2546882815, Int.ofNat 2147671262, Int.negSucc 4149771948, Int.ofNat 2951562956,
    Int.negSucc 233616095, Int.negSucc 1736260642, Int.ofNat 1829683079, Int.negSucc 586267726, Int.negSucc 639785503, Int.ofNat 934442398, Int.negSucc 397489305, Int.negSucc 250475574,
    Int.ofNat 449175190, Int.negSucc 201026627, Int.negSucc 120893396, Int.ofNat 213896267, Int.negSucc 83971190, Int.negSucc 69744506, Int.ofNat 101116756, Int.negSucc 27488527,
    Int.negSucc 43448380, Int.ofNat 45631331, Int.negSucc 3322849, Int.negSucc 25582016, Int.ofNat 18319705, Int.ofNat 3913361, Int.negSucc 13713572, Int.ofNat 6485396,
    Int.ofNat 4882687, Int.negSucc 7364245, Int.ofNat 723460, Int.ofNat 4189234, Int.negSucc 2378426, Int.negSucc 1025061, Int.ofNat 1799517, Int.negSucc 553404,
    Int.negSucc 636409, Int.ofNat 701410, Int.negSucc 146467, Int.negSucc 232507, Int.ofNat 267859, Int.negSucc 132772, Int.ofNat 7843, Int.ofNat 48870,
    Int.negSucc 55565, Int.ofNat 42151, Int.negSucc 26316, Int.ofNat 14357, Int.negSucc 6975, Int.ofNat 3031, Int.negSucc 1179, Int.ofNat 410
],
  [
    Int.negSucc 353400287578, Int.ofNat 480575143035, Int.ofNat 16222332472, Int.negSucc 368523338324, Int.ofNat 226816952171, Int.ofNat 436873865326, Int.negSucc 1292343263247, Int.ofNat 1853276862558,
    Int.negSucc 1774946800161, Int.ofNat 1050845815767, Int.ofNat 5375750496, Int.negSucc 957483137834, Int.ofNat 1482294171415, Int.negSucc 1502255787043, Int.ofNat 1162426187188, Int.negSucc 701769597315,
    Int.ofNat 316692327930, Int.negSucc 91275084949, Int.ofNat 7793379999, Int.negSucc 1743051591, Int.ofNat 14523048870, Int.negSucc 17476749971, Int.ofNat 8441637480, Int.ofNat 3380979708,
    Int.negSucc 9977237731, Int.ofNat 9262416725, Int.negSucc 3939418881, Int.negSucc 1705540852, Int.ofNat 4537633470, Int.negSucc 3863350461, Int.ofNat 1166450287, Int.ofNat 1291790994,
    Int.negSucc 2051415184, Int.ofNat 1189057483, Int.ofNat 149497824, Int.negSucc 862379222, Int.ofNat 671829740, Int.negSucc 63648537, Int.negSucc 338265178, Int.ofNat 307228790,
    Int.negSucc 46608062, Int.negSucc 136860585, Int.ofNat 124605199, Int.negSucc 12980302, Int.negSucc 57792217, Int.ofNat 44679823, Int.ofNat 2257328, Int.negSucc 24201205,
    Int.ofNat 12183493, Int.ofNat 5382504, Int.negSucc 8085639, Int.ofNat 837900, Int.ofNat 3203669, Int.negSucc 1191595, Int.negSucc 1302279, Int.ofNat 1297792,
    Int.ofNat 724302, Int.negSucc 1924466, Int.negSucc 148748, Int.ofNat 2026283, Int.negSucc 564584, Int.negSucc 1308250, Int.ofNat 1006249, Int.ofNat 314385,
    Int.negSucc 891190, Int.ofNat 369970, Int.ofNat 339970, Int.negSucc 471761, Int.ofNat 162186, Int.ofNat 138994, Int.negSucc 213811, Int.ofNat 127134,
    Int.negSucc 18795, Int.negSucc 39189, Int.ofNat 48049, Int.negSucc 34602, Int.ofNat 19007, Int.negSucc 8602, Int.ofNat 3323, Int.negSucc 1117
],
  [
    Int.negSucc 237729488458, Int.ofNat 547784816913, Int.negSucc 701190594389, Int.ofNat 797869098522, Int.negSucc 742090409945, Int.ofNat 566749464471, Int.negSucc 420429370963, Int.ofNat 463047872881,
    Int.negSucc 747815421347, Int.ofNat 1175459600892, Int.negSucc 1550772288120, Int.ofNat 1697963709537, Int.negSucc 1555498783001, Int.ofNat 1194219826304, Int.negSucc 760143727537, Int.ofNat 389831912250,
    Int.negSucc 152380094791, Int.ofNat 42501277426, Int.negSucc 12335683122, Int.ofNat 11328823918, Int.negSucc 9962325457, Int.ofNat 1737644220, Int.ofNat 7592613832, Int.negSucc 11541831104,
    Int.ofNat 8564545112, Int.negSucc 1776446582, Int.negSucc 4180978050, Int.ofNat 6208871445, Int.negSucc 4162984540, Int.ofNat 305343529, Int.ofNat 2542807441, Int.negSucc 2886143060,
    Int.ofNat 1240142104, Int.ofNat 678011009, Int.negSucc 1448759073, Int.ofNat 902036414, Int.ofNat 108353371, Int.negSucc 653223464, Int.ofNat 477199231, Int.ofNat 11305395,
    Int.negSucc 296139238, Int.ofNat 217196660, Int.ofNat 17325847, Int.negSucc 140406397, Int.ofNat 86244569, Int.ofNat 25044054, Int.negSucc 67541955, Int.ofNat 27429811,
    Int.ofNat 24021012, Int.negSucc 30340652, Int.ofNat 2814078, Int.ofNat 16621218, Int.negSucc 11471523, Int.negSucc 3974381, Int.ofNat 10713474, Int.negSucc 3001171,
    Int.negSucc 6746182, Int.ofNat 5132695, Int.ofNat 2504745, Int.negSucc 4453342, Int.ofNat 523652, Int.ofNat 2619169, Int.negSucc 1771872, Int.negSucc 735675,
    Int.ofNat 1533248, Int.negSucc 487269, Int.negSucc 566790, Int.ofNat 691723, Int.negSucc 230961, Int.negSucc 165983, Int.ofNat 254802, Int.negSucc 152844,
    Int.ofNat 33634, Int.ofNat 27538, Int.negSucc 37850, Int.ofNat 26892, Int.negSucc 14235, Int.ofNat 6154, Int.negSucc 2261, Int.ofNat 721
],
  [
    Int.ofNat 517478149697, Int.negSucc 965671245234, Int.ofNat 807922736894, Int.negSucc 680769905925, Int.ofNat 697569547548, Int.negSucc 893447955464, Int.ofNat 1198497848948, Int.negSucc 1471940044642,
    Int.ofNat 1575811078219, Int.negSucc 1444748691458, Int.ofNat 1113623206579, Int.negSucc 692116301954, Int.ofNat 306198086247, Int.negSucc 41907979823, Int.negSucc 80402661439, Int.ofNat 95232219526,
    Int.negSucc 59355891398, Int.ofNat 20070915021, Int.ofNat 300952055, Int.negSucc 1907949027, Int.negSucc 4621213954, Int.ofNat 9458749074, Int.negSucc 8695656395, Int.ofNat 3713609417,
    Int.ofNat 1921960677, Int.negSucc 5223232321, Int.ofNat 5109524414, Int.negSucc 2449239299, Int.negSucc 770509410, Int.ofNat 2663318861, Int.negSucc 2478493671, Int.ofNat 866018566,
    Int.ofNat 782122023, Int.negSucc 1389223822, Int.ofNat 862676138, Int.ofNat 76226904, Int.negSucc 625431749, Int.ofNat 515393867, Int.negSucc 59934171, Int.negSucc 266470680,
    Int.ofNat 255760478, Int.negSucc 42874829, Int.negSucc 119910564, Int.ofNat 114951965, Int.negSucc 13334553, Int.negSucc 57930618, Int.ofNat 47866806, Int.ofNat 2393341,
    Int.negSucc 29460045, Int.ofNat 16520270, Int.ofNat 7004086, Int.negSucc 13967313, Int.ofNat 3987004, Int.ofNat 7138467, Int.negSucc 6141181, Int.negSucc 2234482,
    Int.ofNat 4762773, Int.negSucc 544491, Int.negSucc 2796125, Int.ofNat 1787377, Int.ofNat 1107335, Int.negSucc 1818505, Int.ofNat 111351, Int.ofNat 1090179,
    Int.negSucc 683829, Int.negSucc 194546, Int.ofNat 528014, Int.negSucc 291505, Int.negSucc 31326, Int.ofNat 156733, Int.negSucc 117292, Int.ofNat 40782,
    Int.ofNat 3858, Int.negSucc 14300, Int.ofNat 9949, Int.negSucc 4243, Int.ofNat 1117, Int.negSucc 49, Int.negSucc 133, Int.ofNat 90
],
  [
    Int.negSucc 288843969181, Int.ofNat 486249620022, Int.negSucc 281714369871, Int.ofNat 123392998297, Int.negSucc 145742811639, Int.ofNat 360622904679, Int.negSucc 643777408145, Int.ofNat 812621648740,
    Int.negSucc 739989231431, Int.ofNat 428293491955, Int.negSucc 933407849, Int.negSucc 374688072983, Int.ofNat 577540972381, Int.negSucc 582463336551, Int.ofNat 449313731113, Int.negSucc 271981863546,
    Int.ofNat 125649217836, Int.negSucc 40892887946, Int.ofNat 9177558129, Int.negSucc 5096737725, Int.ofNat 6835512219, Int.negSucc 4830645603, Int.negSucc 443590742, Int.ofNat 4930042124,
    Int.negSucc 5945287559, Int.ofNat 3660124551, Int.negSucc 113403064, Int.negSucc 2487661392, Int.ofNat 3006951438, Int.negSucc 1722932946, Int.negSucc 139419523, Int.ofNat 1322701778,
    Int.negSucc 1306143002, Int.ofNat 467683336, Int.ofNat 379584621, Int.negSucc 660497037, Int.ofNat 375996360, Int.ofNat 67565256, Int.negSucc 283930668, Int.ofNat 197633560,
    Int.ofNat 5188741, Int.negSucc 117578672, Int.ofNat 84723622, Int.ofNat 4436281, Int.negSucc 49120186, Int.ofNat 30233523, Int.ofNat 7871783, Int.negSucc 21245827,
    Int.ofNat 6827997, Int.ofNat 8354589, Int.negSucc 7756954, Int.negSucc 1487892, Int.ofNat 6194660, Int.negSucc 1734079, Int.negSucc 4108043, Int.ofNat 3301502,
    Int.ofNat 1282515, Int.negSucc 3414187, Int.ofNat 1192677, Int.ofNat 2191706, Int.negSucc 2178600, Int.negSucc 481804, Int.ofNat 1695552, Int.negSucc 663597,
    Int.negSucc 589645, Int.ofNat 763561, Int.negSucc 196531, Int.negSucc 244320, Int.ofNat 262234, Int.negSucc 80481, Int.negSucc 50294, Int.ofNat 69704,
    Int.negSucc 34299, Int.ofNat 912, Int.ofNat 12587, Int.negSucc 12275, Int.ofNat 7660, Int.negSucc 3719, Int.ofNat 1499, Int.negSucc 518
],
  [
    Int.negSucc 71244228718, Int.ofNat 187183839594, Int.negSucc 286271152888, Int.ofNat 361605052538, Int.negSucc 351946547953, Int.ofNat 260683339348, Int.negSucc 155648406441, Int.ofNat 121921553626,
    Int.negSucc 202728195828, Int.ofNat 370164119254, Int.negSucc 543638344284, Int.ofNat 639743912292, Int.negSucc 618334867770, Int.ofNat 497114961064, Int.negSucc 331765342139, Int.ofNat 180502893820,
    Int.negSucc 77000088038, Int.ofNat 24203567391, Int.negSucc 5622243594, Int.ofNat 1620067217, Int.ofNat 56596457, Int.negSucc 2719089032, Int.ofNat 4806513380, Int.negSucc 4500469498,
    Int.ofNat 1920905498, Int.ofNat 1224033689, Int.negSucc 3088292256, Int.ofNat 2883802881, Int.negSucc 1163167226, Int.negSucc 749786722, Int.ofNat 1687122921, Int.negSucc 1333669252,
    Int.ofNat 259784645, Int.ofNat 634818101, Int.negSucc 805486373, Int.ofNat 363942112, Int.ofNat 176293473, Int.negSucc 386987524, Int.ofNat 225662379, Int.ofNat 46297644,
    Int.negSucc 172759545, Int.ofNat 106239761, Int.ofNat 23288534, Int.negSucc 78165010, Int.ofNat 39642675, Int.ofNat 19572365, Int.negSucc 36271543, Int.ofNat 9855573,
    Int.ofNat 17264431, Int.negSucc 15821065, Int.negSucc 2723074, Int.ofNat 12141509, Int.negSucc 4980291, Int.negSucc 5345876, Int.ofNat 7072876, Int.negSucc 1062612,
    Int.negSucc 5289206, Int.ofNat 4497487, Int.ofNat 1866561, Int.negSucc 4442047, Int.ofNat 964549, Int.ofNat 2383909, Int.negSucc 1972049, Int.negSucc 262235,
    Int.ofNat 1332840, Int.negSucc 716882, Int.negSucc 220483, Int.ofNat 514136, Int.negSucc 270785, Int.negSucc 27274, Int.ofNat 137856, Int.negSucc 100998,
    Int.ofNat 31387, Int.ofNat 10121, Int.negSucc 20265, Int.ofNat 15542, Int.negSucc 8521, Int.ofNat 3762, Int.negSucc 1403, Int.ofNat 452
],
  [
    Int.ofNat 229118403839, Int.negSucc 459622136824, Int.ofNat 461277508219, Int.negSucc 458738020193, Int.ofNat 451529931169, Int.negSucc 445670985383, Int.ofNat 449179208333, Int.negSucc 463640134789,
    Int.ofNat 479056417464, Int.negSucc 477233170740, Int.ofNat 442224007318, Int.negSucc 370674473514, Int.ofNat 274794232054, Int.negSucc 176133924503, Int.ofNat 94725279621, Int.negSucc 40642657071,
    Int.ofNat 12387127325, Int.negSucc 1365525302, Int.negSucc 1714792975, Int.ofNat 2667432354, Int.negSucc 3273185758, Int.ofNat 3145091389, Int.negSucc 1824656459, Int.negSucc 257774008,
    Int.ofNat 2041682931, Int.negSucc 2623492786, Int.ofNat 1830453259, Int.negSucc 273990540, Int.negSucc 1086612149, Int.ofNat 1537759143, Int.negSucc 1007327508, Int.ofNat 29254997,
    Int.ofNat 690400540, Int.negSucc 759785681, Int.ofNat 311052453, Int.ofNat 200683329, Int.negSucc 399919508, Int.ofNat 241627939, Int.ofNat 38357328, Int.negSucc 184514422,
    Int.ofNat 130815223, Int.ofNat 8168319, Int.negSucc 86070133, Int.ofNat 58485989, Int.ofNat 9781200, Int.negSucc 41983597, Int.ofNat 22307407, Int.ofNat 12181510,
    Int.negSucc 21925065, Int.ofNat 4832431, Int.ofNat 11388007, Int.negSucc 9694506, Int.negSucc 992627, Int.ofNat 7715861, Int.negSucc 5481739, Int.negSucc 3078731,
    Int.ofNat 6859230, Int.negSucc 1182381, Int.negSucc 4504524, Int.ofNat 3220756, Int.ofNat 1187805, Int.negSucc 2820225, Int.ofNat 941428, Int.ofNat 1146931,
    Int.negSucc 1264061, Int.ofNat 216387, Int.ofNat 499088, Int.negSucc 464907, Int.ofNat 118269, Int.ofNat 109844, Int.negSucc 135727, Int.ofNat 69093,
    Int.negSucc 9082, Int.negSucc 15743, Int.ofNat 16925, Int.negSucc 10651, Int.ofNat 5108, Int.negSucc 2017, Int.ofNat 679, Int.negSucc 198
]
]

private def st_LHB_bxc3_p5 : List (List Int) := [
  [
    Int.negSucc 175026180496, Int.ofNat 335558771901, Int.negSucc 301655519392, Int.ofNat 270590148783, Int.negSucc 262154432450, Int.ofNat 280041332775, Int.negSucc 308615380808, Int.ofNat 322039429717,
    Int.negSucc 299613428054, Int.ofNat 237642825080, Int.negSucc 150962179188, Int.ofNat 64238798549, Int.ofNat 796108610, Int.negSucc 34505868943, Int.ofNat 40675607501, Int.negSucc 31051695010,
    Int.ofNat 17726967329, Int.negSucc 7952410649, Int.ofNat 3249853607, Int.negSucc 1704705415, Int.ofNat 925346114, Int.ofNat 211671567, Int.negSucc 1481071056, Int.ofNat 2144868029,
    Int.negSucc 1793607564, Int.ofNat 657004623, Int.ofNat 602018700, Int.negSucc 1321077069, Int.ofNat 1218104614, Int.negSucc 498652499, Int.negSucc 315664904, Int.ofNat 737338743,
    Int.negSucc 608223924, Int.ofNat 143450373, Int.ofNat 270432893, Int.negSucc 374871328, Int.ofNat 190833905, Int.ofNat 64507980, Int.negSucc 182428680, Int.ofNat 121188491,
    Int.ofNat 9963026, Int.negSucc 84129295, Int.ofNat 60662663, Int.ofNat 5522286, Int.negSucc 40657466, Int.ofNat 25936241, Int.ofNat 7242756, Int.negSucc 22064152,
    Int.ofNat 9340711, Int.ofNat 8875770, Int.negSucc 11447404, Int.ofNat 2042015, Int.ofNat 6795657, Int.negSucc 7327297, Int.negSucc 795874, Int.ofNat 6836361,
    Int.negSucc 3327337, Int.negSucc 3117523, Int.ofNat 4279277, Int.negSucc 442210, Int.negSucc 2742874, Int.ofNat 1938605, Int.ofNat 559346, Int.negSucc 1470776,
    Int.ofNat 644236, Int.ofNat 327309, Int.negSucc 541370, Int.ofNat 239802, Int.ofNat 53272, Int.negSucc 135606, Int.ofNat 85311, Int.negSucc 20581,
    Int.negSucc 10949, Int.ofNat 15258, Int.negSucc 9793, Int.ofNat 4454, Int.negSucc 1559, Int.ofNat 421, Int.negSucc 80, Int.ofNat 5
],
  [
    Int.ofNat 58498094888, Int.negSucc 104393246249, Int.ofNat 75312505829, Int.negSucc 49636070603, Int.ofNat 44069175986, Int.negSucc 60112386349, Int.ofNat 82791378370, Int.negSucc 90736332018,
    Int.ofNat 70280091951, Int.negSucc 24005929241, Int.negSucc 31338637778, Int.ofNat 75131019780, Int.negSucc 94054698941, Int.ofNat 87406433184, Int.negSucc 64654945574, Int.ofNat 38376333728,
    Int.negSucc 17707236144, Int.ofNat 5684307749, Int.negSucc 600169698, Int.negSucc 880883862, Int.ofNat 1255158600, Int.negSucc 1433141371, Int.ofNat 1325712889, Int.negSucc 731155113,
    Int.negSucc 181851608, Int.ofNat 956618597, Int.negSucc 1187243168, Int.ofNat 797817087, Int.negSucc 74832393, Int.negSucc 538669572, Int.ofNat 717905709, Int.negSucc 446475829,
    Int.negSucc 16245753, Int.ofNat 341470020, Int.negSucc 355292722, Int.ofNat 133324072, Int.ofNat 107702797, Int.negSucc 194231456, Int.ofNat 110476178, Int.ofNat 25412631,
    Int.negSucc 92889612, Int.ofNat 62676915, Int.ofNat 8501043, Int.negSucc 45950395, Int.ofNat 29199281, Int.ofNat 7242228, Int.negSucc 24774886, Int.ofNat 12944056,
    Int.ofNat 8402454, Int.negSucc 14557073, Int.ofNat 4301978, Int.ofNat 7387087, Int.negSucc 8942500, Int.ofNat 522716, Int.ofNat 6565894, Int.negSucc 4885569,
    Int.negSucc 1444766, Int.ofNat 4875930, Int.negSucc 2217296, Int.negSucc 2304760, Int.ofNat 2902927, Int.negSucc 219573, Int.negSucc 1587579, Int.ofNat 1121108,
    Int.ofNat 108557, Int.negSucc 624414, Int.ofNat 376450, Int.ofNat 3688, Int.negSucc 151873, Int.ofNat 108399, Int.negSucc 27391, Int.negSucc 14300,
    Int.ofNat 19018, Int.negSucc 10689, Int.ofNat 3501, Int.negSucc 300, Int.negSucc 450, Int.ofNat 366, Int.negSucc 180, Int.ofNat 68
],
  [
    Int.ofNat 16283553516, Int.negSucc 39049220849, Int.ofNat 53713464228, Int.negSucc 65767322330, Int.ofNat 66376390565, Int.negSucc 55130480356, Int.ofNat 40299278906, Int.negSucc 32914342400,
    Int.ofNat 39120792056, Int.negSucc 56198453277, Int.ofNat 74622298693, Int.negSucc 84199987558, Int.ofNat 79862479230, Int.negSucc 63594805138, Int.ofNat 42090066219, Int.negSucc 22434634777,
    Int.ofNat 8798671772, Int.negSucc 1651309548, Int.negSucc 899010631, Int.ofNat 1190683146, Int.negSucc 781400469, Int.ofNat 281205345, Int.ofNat 205078882, Int.negSucc 627303681,
    Int.ofNat 839386899, Int.negSucc 715087378, Int.ofNat 285876123, Int.ofNat 231451697, Int.negSucc 563205332, Int.ofNat 550459484, Int.negSucc 243688406, Int.negSucc 133361115,
    Int.ofNat 345763573, Int.negSucc 296177807, Int.ofNat 73419926, Int.ofNat 133553433, Int.negSucc 190231772, Int.ofNat 96953809, Int.ofNat 36895389, Int.negSucc 98821005,
    Int.ofNat 64782169, Int.ofNat 9164356, Int.negSucc 51003416, Int.ofNat 34886535, Int.ofNat 6018606, Int.negSucc 27763187, Int.ofNat 17575224, Int.ofNat 6405678,
    Int.negSucc 17583323, Int.ofNat 7942320, Int.ofNat 7261708, Int.negSucc 10790783, Int.ofNat 2331827, Int.ofNat 5577188, Int.negSucc 6200814, Int.ofNat 1049005,
    Int.ofNat 4670328, Int.negSucc 4323669, Int.negSucc 1034169, Int.ofNat 3704792, Int.negSucc 1481488, Int.negSucc 1376501, Int.ofNat 1716357, Int.negSucc 338757,
    Int.negSucc 654522, Int.ofNat 594129, Int.negSucc 112726, Int.negSucc 166622, Int.ofNat 159685, Int.negSucc 53555, Int.negSucc 15178, Int.ofNat 28231,
    Int.negSucc 16762, Int.ofNat 5007, Int.ofNat 428, Int.negSucc 1513, Int.ofNat 1076, Int.negSucc 527, Int.ofNat 206, Int.negSucc 68
],
  [
    Int.negSucc 35659075346, Int.ofNat 73560557138, Int.negSucc 78332076524, Int.ofNat 81258216455, Int.negSucc 78843990768, Int.ofNat 71088194908, Int.negSucc 61449626656, Int.ofNat 54319683231,
    Int.negSucc 51935035528, Int.ofNat 52990900778, Int.negSucc 53748213690, Int.ofNat 50645982977, Int.negSucc 42479445444, Int.ofNat 30833256809, Int.negSucc 18804065167, Int.ofNat 9157330140,
    Int.negSucc 3132465839, Int.ofNat 383552553, Int.ofNat 274922505, Int.negSucc 37054530, Int.negSucc 351586507, Int.ofNat 589745102, Int.negSucc 624754547, Int.ofNat 477291540,
    Int.negSucc 194017130, Int.negSucc 135366345, Int.ofNat 387416776, Int.negSucc 450297936, Int.ofNat 301869570, Int.negSucc 28723946, Int.negSucc 214146111, Int.ofNat 295895585,
    Int.negSucc 195450434, Int.ofNat 2109122, Int.ofNat 145694270, Int.negSucc 162346997, Int.ofNat 67983463, Int.ofNat 47120144, Int.negSucc 94684032, Int.ofNat 57757655,
    Int.ofNat 11131850, Int.negSucc 50471037, Int.ofNat 36413730, Int.ofNat 4572736, Int.negSucc 28420842, Int.ofNat 20053688, Int.ofNat 3670085, Int.negSucc 18034831,
    Int.ofNat 11330851, Int.ofNat 5317619, Int.negSucc 11678024, Int.ofNat 4455934, Int.ofNat 3706860, Int.negSucc 6653163, Int.ofNat 3731412, Int.ofNat 3273672,
    Int.negSucc 5894127, Int.ofNat 1027529, Int.ofNat 3694384, Int.negSucc 2924727, Int.negSucc 555327, Int.ofNat 2125459, Int.negSucc 1026952, Int.negSucc 466247,
    Int.ofNat 810665, Int.negSucc 327266, Int.negSucc 123851, Int.ofNat 216015, Int.negSucc 105433, Int.negSucc 476, Int.ofNat 35365, Int.negSucc 26406,
    Int.ofNat 9863, Int.negSucc 446, Int.negSucc 2167, Int.ofNat 1830, Int.negSucc 985, Int.ofNat 416, Int.negSucc 147, Int.ofNat 45
],
  [
    Int.ofNat 27143801623, Int.negSucc 54719486543, Int.ofNat 55381402971, Int.negSucc 54873857159, Int.ofNat 52126024736, Int.negSucc 47243701127, Int.ofNat 41454860421, Int.negSucc 36250080000,
    Int.ofNat 32381407369, Int.negSucc 29478484166, Int.ofNat 26471863406, Int.negSucc 22458481773, Int.ofNat 17327351881, Int.negSucc 11791008438, Int.ofNat 6877970131, Int.negSucc 3343634681,
    Int.ofNat 1351109967, Int.negSucc 557257832, Int.ofNat 415153395, Int.negSucc 461351653, Int.ofNat 445662093, Int.negSucc 302692138, Int.ofNat 77119642, Int.ofNat 155438229,
    Int.negSucc 316405768, Int.ofNat 353460561, Int.negSucc 255996318, Int.ofNat 66464562, Int.ofNat 126508226, Int.negSucc 235048171, Int.ofNat 211500433, Int.negSucc 83574891,
    Int.negSucc 64329251, Int.ofNat 145846774, Int.negSucc 121801265, Int.ofNat 28458540, Int.ofNat 59695234, Int.negSucc 85544579, Int.ofNat 43958789, Int.ofNat 17521748,
    Int.negSucc 48184760, Int.ofNat 33558521, Int.ofNat 4484851, Int.negSucc 27980868, Int.ofNat 20444944, Int.ofNat 1983298, Int.negSucc 16786201, Int.ofNat 13233641,
    Int.ofNat 2580610, Int.negSucc 11656007, Int.ofNat 6587072, Int.ofNat 1734555, Int.negSucc 6609282, Int.ofNat 5747723, Int.ofNat 1428003, Int.negSucc 6408693,
    Int.ofNat 3106916, Int.ofNat 2764784, Int.negSucc 3997035, Int.ofNat 726185, Int.ofNat 2095312, Int.negSucc 1763143, Int.negSucc 24139, Int.ofNat 916250,
    Int.negSucc 595885, Int.negSucc 2555, Int.ofNat 246724, Int.negSucc 170903, Int.ofNat 32299, Int.ofNat 34721, Int.negSucc 36247, Int.ofNat 17155,
    Int.negSucc 3077, Int.negSucc 2109, Int.ofNat 2445, Int.negSucc 1485, Int.ofNat 680, Int.negSucc 257, Int.ofNat 83, Int.negSucc 23
],
  [
    Int.negSucc 14521802555, Int.ofNat 28988633974, Int.negSucc 28661317198, Int.ofNat 27706427753, Int.negSucc 25883526148, Int.ofNat 23285714810, Int.negSucc 20317380052, Int.ofNat 17442680777,
    Int.negSucc 14919454325, Int.ofNat 12704093418, Int.negSucc 10580298601, Int.ofNat 8385368449, Int.negSucc 6153329526, Int.ofNat 4095795093, Int.negSucc 2449158801, Int.ofNat 1336459521,
    Int.negSucc 707395659, Int.ofNat 402425508, Int.negSucc 241373195, Int.ofNat 107727163, Int.ofNat 37724121, Int.negSucc 174799516, Int.ofNat 261552354, Int.negSucc 268197559,
    Int.ofNat 188076178, Int.negSucc 51457609, Int.negSucc 91791499, Int.ofNat 183440445, Int.negSucc 187103857, Int.ofNat 108108519, Int.ofNat 10828009, Int.negSucc 103690686,
    Int.ofNat 125879853, Int.negSucc 74725989, Int.negSucc 9650238, Int.ofNat 68541393, Int.negSucc 71284159, Int.ofNat 26576230, Int.ofNat 25810479, Int.negSucc 45515320,
    Int.ofNat 27313620, Int.ofNat 6834640, Int.negSucc 27589560, Int.ofNat 19815844, Int.ofNat 2065594, Int.negSucc 16177138, Int.ofNat 13981751, Int.ofNat 380212,
    Int.negSucc 11316457, Int.ofNat 8718290, Int.ofNat 91267, Int.negSucc 6786302, Int.ofNat 7019633, Int.negSucc 25923, Int.negSucc 6084537, Int.ofNat 4592488,
    Int.ofNat 1263033, Int.negSucc 4408716, Int.ofNat 2156957, Int.ofNat 1580860, Int.negSucc 2366409, Int.ofNat 613453, Int.ofNat 856144, Int.negSucc 865354,
    Int.ofNat 189921, Int.ofNat 236076, Int.negSucc 237628, Int.ofNat 80277, Int.ofNat 24509, Int.negSucc 44255, Int.ofNat 25905, Int.negSucc 7237,
    Int.negSucc 1307, Int.ofNat 2866, Int.negSucc 1998, Int.ofNat 990, Int.negSucc 398, Int.ofNat 136, Int.negSucc 40, Int.ofNat 10
],
  [
    Int.ofNat 6333239956, Int.negSucc 12572797653, Int.ofNat 12261612655, Int.negSucc 11664810123, Int.ofNat 10755252906, Int.negSucc 9585710810, Int.ofNat 8287286464, Int.negSucc 6997782352,
    Int.ofNat 5808044551, Int.negSucc 4732104053, Int.ofNat 3746598535, Int.negSucc 2830784456, Int.ofNat 2001991825, Int.negSucc 1299659335, Int.ofNat 758635004, Int.negSucc 381414243,
    Int.ofNat 137197559, Int.ofNat 16775533, Int.negSucc 117589603, Int.ofNat 178213973, Int.negSucc 199713602, Int.ofNat 174202345, Int.negSucc 105868124, Int.ofNat 10400599,
    Int.ofNat 83401266, Int.negSucc 142523192, Int.ofNat 147030299, Int.negSucc 93857232, Int.ofNat 8839579, Int.ofNat 70002150, Int.negSucc 106294191, Int.ofNat 84628753,
    Int.negSucc 23943094, Int.negSucc 39989865, Int.ofNat 69361452, Int.negSucc 51644438, Int.ofNat 6620397, Int.ofNat 33891114, Int.negSucc 42611543, Int.ofNat 19684800,
    Int.ofNat 11151831, Int.negSucc 27286088, Int.ofNat 18864130, Int.ofNat 2761524, Int.negSucc 16469925, Int.ofNat 13920780, Int.negSucc 723295, Int.negSucc 10762075,
    Int.ofNat 10450036, Int.negSucc 1125559, Int.negSucc 7364643, Int.ofNat 7809739, Int.negSucc 735899, Int.negSucc 5367029, Int.ofNat 5252677, Int.negSucc 390007,
    Int.negSucc 4112938, Int.ofNat 3457617, Int.ofNat 647921, Int.negSucc 2713775, Int.ofNat 1365734, Int.ofNat 609800, Int.negSucc 1092525, Int.ofNat 440224,
    Int.ofNat 175684, Int.negSucc 296644, Int.ofNat 140862, Int.ofNat 3822, Int.negSucc 49269, Int.ofNat 35628, Int.negSucc 12857, Int.ofNat 274,
    Int.ofNat 3072, Int.negSucc 2525, Int.ofNat 1354, Int.negSucc 574, Int.ofNat 205, Int.negSucc 64, Int.ofNat 17, Int.negSucc 4
],
  [
    Int.negSucc 2376101517, Int.ofNat 4699590903, Int.negSucc 4538584771, Int.ofNat 4262782011, Int.negSucc 3878868571, Int.ofNat 3411301133, Int.negSucc 2902070423, Int.ofNat 2392078769,
    Int.negSucc 1912864502, Int.ofNat 1476316565, Int.negSucc 1087258481, Int.ofNat 744932670, Int.negSucc 456003369, Int.ofNat 224349204, Int.negSucc 54916969, Int.negSucc 57234836,
    Int.ofNat 118503027, Int.negSucc 138909279, Int.ofNat 126125107, Int.negSucc 86703172, Int.ofNat 30408945, Int.ofNat 32490339, Int.negSucc 84506592, Int.ofNat 112687122,
    Int.negSucc 105712953, Int.ofNat 65654544, Int.negSucc 6232203, Int.negSucc 51173138, Int.ofNat 81626558, Int.negSucc 75087167, Int.ofNat 34876168, Int.ofNat 16663615,
    Int.negSucc 51819485, Int.ofNat 54970098, Int.negSucc 25964018, Int.negSucc 12918629, Int.ofNat 36844688, Int.negSucc 33897662, Int.ofNat 8220663, Int.ofNat 17803749,
    Int.negSucc 26098923, Int.ofNat 14861207, Int.ofNat 5927306, Int.negSucc 18231582, Int.ofNat 13370169, Int.ofNat 224567, Int.negSucc 11072535, Int.ofNat 11461895,
    Int.negSucc 1797120, Int.negSucc 8018138, Int.ofNat 8311462, Int.negSucc 798845, Int.negSucc 4642114, Int.ofNat 5169250, Int.negSucc 1839399, Int.negSucc 3242266,
    Int.ofNat 4420636, Int.negSucc 563665, Int.negSucc 2737172, Int.ofNat 2138246, Int.ofNat 182606, Int.negSucc 1239359, Int.ofNat 729207, Int.ofNat 60693,
    Int.negSucc 339062, Int.ofNat 210996, Int.negSucc 28285, Int.negSucc 49963, Int.ofNat 45832, Int.negSucc 19975, Int.ofNat 2762, Int.ofNat 3001,
    Int.negSucc 3058, Int.ofNat 1780, Int.negSucc 796, Int.ofNat 296, Int.negSucc 95, Int.ofNat 27, Int.negSucc 6, Int.ofNat 1
]
]

private def st_LHB_bxc3_p6 : List (List Int) := [
  [
    Int.ofNat 729715127, Int.negSucc 1437853804, Int.ofNat 1372062257, Int.negSucc 1265690909, Int.ofNat 1123248933, Int.negSucc 956387085, Int.ofNat 777432324, Int.negSucc 600689564,
    Int.ofNat 436064671, Int.negSucc 290652397, Int.ofNat 168215500, Int.negSucc 70501252, Int.negSucc 298288, Int.ofNat 45187718, Int.negSucc 63729950, Int.ofNat 61221435,
    Int.negSucc 40222079, Int.ofNat 9359176, Int.ofNat 26444085, Int.negSucc 57574193, Int.ofNat 77686244, Int.negSucc 80620924, Int.ofNat 63527451, Int.negSucc 31109566,
    Int.negSucc 10161592, Int.ofNat 45118214, Int.negSucc 63740265, Int.ofNat 57608450, Int.negSucc 29362266, Int.negSucc 7764550, Int.ofNat 38946590, Int.negSucc 47528817,
    Int.ofNat 32271540, Int.negSucc 2292733, Int.negSucc 25728139, Int.ofNat 34060553, Int.negSucc 21816639, Int.negSucc 2183607, Int.ofNat 21663846, Int.negSucc 22631172,
    Int.ofNat 8744579, Int.ofNat 8807723, Int.negSucc 17992104, Int.ofNat 11351054, Int.ofNat 2553974, Int.negSucc 11226377, Int.ofNat 10541203, Int.negSucc 1667564,
    Int.negSucc 8302085, Int.ofNat 8572872, Int.negSucc 578499, Int.negSucc 4129526, Int.ofNat 4659406, Int.negSucc 2881148, Int.negSucc 2069514, Int.ofNat 4959822,
    Int.negSucc 1864267, Int.negSucc 2445012, Int.ofNat 2837331, Int.negSucc 387413, Int.negSucc 1280244, Int.ofNat 1030772, Int.negSucc 106783, Int.negSucc 356753,
    Int.ofNat 285941, Int.negSucc 71843, Int.negSucc 44960, Int.ofNat 55758, Int.negSucc 28505, Int.ofNat 6289, Int.ofNat 2552, Int.negSucc 3562,
    Int.ofNat 2268, Int.negSucc 1068, Int.ofNat 414, Int.negSucc 138, Int.ofNat 40, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0
],
  [
    Int.negSucc 162835682, Int.ofNat 319368860, Int.negSucc 298442223, Int.ofNat 266968169, Int.negSucc 225171284, Int.ofNat 179436770, Int.negSucc 131605506, Int.ofNat 88443782,
    Int.negSucc 50822026, Int.ofNat 23381487, Int.negSucc 4926859, Int.negSucc 2471354, Int.ofNat 1374241, Int.ofNat 7683473, Int.negSucc 21404720, Int.ofNat 36532579,
    Int.negSucc 50108797, Int.ofNat 57240453, Int.negSucc 57210140, Int.ofNat 46189626, Int.negSucc 27699934, Int.ofNat 2366502, Int.ofNat 22290306, Int.negSucc 40933348,
    Int.ofNat 47842108, Int.negSucc 39162516, Int.ofNat 19351146, Int.ofNat 7356518, Int.negSucc 28344366, Int.ofNat 36611074, Int.negSucc 28583100, Int.ofNat 7142975,
    Int.ofNat 14364011, Int.negSucc 27372964, Int.ofNat 23721566, Int.negSucc 6532100, Int.negSucc 11360754, Int.ofNat 21559681, Int.negSucc 16251386, Int.ofNat 507791,
    Int.ofNat 12252600, Int.negSucc 16360134, Int.ofNat 8189373, Int.ofNat 5748806, Int.negSucc 11796950, Int.ofNat 8912842, Int.negSucc 917490, Int.negSucc 8293042,
    Int.ofNat 8572931, Int.negSucc 452589, Int.negSucc 3882835, Int.ofNat 4131223, Int.negSucc 3489947, Int.negSucc 924939, Int.ofNat 5130529, Int.negSucc 3063201,
    Int.negSucc 1926456, Int.ofNat 3395672, Int.negSucc 1034322, Int.negSucc 1211717, Int.ofNat 1317187, Int.negSucc 315951, Int.negSucc 345041, Int.ofNat 359915,
    Int.negSucc 125359, Int.negSucc 33376, Int.ofNat 64514, Int.negSucc 38165, Int.ofNat 10905, Int.ofNat 1630, Int.negSucc 3990, Int.ofNat 2806,
    Int.negSucc 1394, Int.ofNat 561, Int.negSucc 192, Int.ofNat 58, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 40287938, Int.negSucc 79186251, Int.ofNat 75002132, Int.negSucc 68809067, Int.ofNat 61071453, Int.negSucc 53362924, Int.ofNat 45949705, Int.negSucc 40743507,
    Int.ofNat 36851689, Int.negSucc 36071973, Int.ofNat 35871068, Int.negSucc 37953411, Int.ofNat 38407572, Int.negSucc 39100908, Int.ofNat 35682433, Int.negSucc 30461098,
    Int.ofNat 20279924, Int.negSucc 8007328, Int.negSucc 6517973, Int.ofNat 20427593, Int.negSucc 30379998, Int.ofNat 35354758, Int.negSucc 30946837, Int.ofNat 20491656,
    Int.negSucc 3049800, Int.negSucc 14049249, Int.ofNat 26819534, Int.negSucc 30668315, Int.ofNat 22216822, Int.negSucc 7226181, Int.negSucc 11353202, Int.ofNat 22875018,
    Int.negSucc 23113536, Int.ofNat 13235265, Int.ofNat 3911590, Int.negSucc 15743707, Int.ofNat 18232349, Int.negSucc 10477598, Int.negSucc 4016001, Int.ofNat 12591458,
    Int.negSucc 12585484, Int.ofNat 5018095, Int.ofNat 6560802, Int.negSucc 10551161, Int.ofNat 6314453, Int.ofNat 274810, Int.negSucc 7173162, Int.ofNat 7738230,
    Int.negSucc 578513, Int.negSucc 3882834, Int.ofNat 3913635, Int.negSucc 3752085, Int.negSucc 105027, Int.ofNat 5088735, Int.negSucc 4009814, Int.negSucc 1327301,
    Int.ofNat 3787259, Int.negSucc 1678104, Int.negSucc 1055119, Int.ofNat 1565545, Int.negSucc 548707, Int.negSucc 304464, Int.ofNat 427374, Int.negSucc 185890,
    Int.negSucc 15175, Int.ofNat 71294, Int.negSucc 48516, Int.ofNat 16551, Int.ofNat 172, Int.negSucc 4289, Int.ofNat 3375, Int.negSucc 1770,
    Int.ofNat 740, Int.negSucc 262, Int.ofNat 81, Int.negSucc 22, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 21161921, Int.ofNat 41249165, Int.negSucc 40998600, Int.ofNat 38739075, Int.negSucc 37495244, Int.ofNat 34560064, Int.negSucc 32777451, Int.ofNat 29539707,
    Int.negSucc 27198816, Int.ofNat 23410575, Int.negSucc 19796335, Int.ofNat 14761630, Int.negSucc 9080455, Int.ofNat 2597228, Int.ofNat 4795954, Int.negSucc 11286443,
    Int.ofNat 17881506, Int.negSucc 21020655, Int.ofNat 22682795, Int.negSucc 19069077, Int.ofNat 13149050, Int.negSucc 3381045, Int.negSucc 6921728, Int.ofNat 15505575,
    Int.negSucc 20840262, Int.ofNat 18845992, Int.negSucc 12436146, Int.ofNat 467785, Int.ofNat 10743184, Int.negSucc 17795798, Int.ofNat 18274264, Int.negSucc 9561267,
    Int.negSucc 1674668, Int.ofNat 12763503, Int.negSucc 16939029, Int.ofNat 11389662, Int.negSucc 1656732, Int.negSucc 9629102, Int.ofNat 14105832, Int.negSucc 9177254,
    Int.ofNat 870898, Int.ofNat 8386619, Int.negSucc 11125872, Int.ofNat 5108548, Int.ofNat 1667018, Int.negSucc 6821799, Int.ofNat 7793434, Int.negSucc 1198255,
    Int.negSucc 4129561, Int.ofNat 4131227, Int.negSucc 3752086, Int.ofNat 191362, Int.ofNat 5010838, Int.negSucc 4608702, Int.negSucc 810242, Int.ofNat 4025046,
    Int.negSucc 2239674, Int.negSucc 852027, Int.ofNat 1761927, Int.negSucc 782555, Int.negSucc 241153, Int.ofNat 484115, Int.negSucc 249417, Int.ofNat 8685,
    Int.ofNat 75566, Int.negSucc 59023, Int.ofNat 23042, Int.negSucc 1830, Int.negSucc 4418, Int.ofNat 3951, Int.negSucc 2191, Int.ofNat 950,
    Int.negSucc 346, Int.ofNat 109, Int.negSucc 30, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2181686, Int.negSucc 3804497, Int.ofNat 3414797, Int.negSucc 1893940, Int.ofNat 728152, Int.ofNat 1618087, Int.negSucc 3272741, Int.ofNat 6191621,
    Int.negSucc 7965192, Int.ofNat 11042427, Int.negSucc 12407067, Int.ofNat 14899637, Int.negSucc 15044783, Int.ofNat 15787045, Int.negSucc 13735607, Int.ofNat 11508013,
    Int.negSucc 6802952, Int.ofNat 1414256, Int.ofNat 4710171, Int.negSucc 11095362, Int.ofNat 15097250, Int.negSucc 17992497, Int.ofNat 15784723, Int.negSucc 11579628,
    Int.ofNat 3134289, Int.ofNat 5744890, Int.negSucc 13187911, Int.ofNat 17681727, Int.negSucc 15125088, Int.ofNat 9074615, Int.ofNat 1531548, Int.negSucc 10684742,
    Int.ofNat 14838008, Int.negSucc 13737616, Int.ofNat 4928931, Int.ofNat 4263678, Int.negSucc 11041671, Int.ofNat 12403494, Int.negSucc 5487632, Int.negSucc 2203382,
    Int.ofNat 8263520, Int.negSucc 9616828, Int.ofNat 3328044, Int.ofNat 2932552, Int.negSucc 6305221, Int.ofNat 6737923, Int.negSucc 1025391, Int.negSucc 4409988,
    Int.ofNat 4659438, Int.negSucc 3489951, Int.negSucc 105027, Int.ofNat 5010838, Int.negSucc 4812783, Int.negSucc 512682, Int.ofNat 4144281, Int.negSucc 2652774,
    Int.negSucc 654361, Int.ofNat 1902276, Int.negSucc 994032, Int.negSucc 165931, Int.ofNat 527963, Int.negSucc 311373, Int.ofNat 36294, Int.ofNat 77191,
    Int.negSucc 69130, Int.ofNat 30083, Int.negSucc 4322, Int.negSucc 4351, Int.ofNat 4509, Int.negSucc 2643, Int.ofNat 1188, Int.negSucc 445,
    Int.ofNat 144, Int.negSucc 41, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2909346, Int.negSucc 5262645, Int.ofNat 5955504, Int.negSucc 5528589, Int.ofNat 6243823, Int.negSucc 5831173, Int.ofNat 6339209, Int.negSucc 5752440,
    Int.ofNat 5738614, Int.negSucc 4768506, Int.ofNat 3906170, Int.negSucc 2421396, Int.ofNat 542413, Int.ofNat 1323357, Int.negSucc 3931299, Int.ofNat 5545053,
    Int.negSucc 7857353, Int.ofNat 8061835, Int.negSucc 8474214, Int.ofNat 6206662, Int.negSucc 3608340, Int.negSucc 719656, Int.ofNat 5220641, Int.negSucc 8657974,
    Int.ofNat 11204204, Int.negSucc 9794258, Int.ofNat 6827288, Int.negSucc 416878, Int.negSucc 5986011, Int.ofNat 10746192, Int.negSucc 12726133, Int.ofNat 8853636,
    Int.negSucc 2680265, Int.negSucc 5541882, Int.ofNat 11398857, Int.negSucc 11449620, Int.ofNat 7469366, Int.ofNat 992002, Int.negSucc 8219313, Int.ofNat 10248143,
    Int.negSucc 7972475, Int.ofNat 580234, Int.ofNat 6299597, Int.negSucc 7987623, Int.ofNat 6038664, Int.negSucc 269747, Int.negSucc 5699479, Int.ofNat 5887295,
    Int.negSucc 2881145, Int.negSucc 924940, Int.ofNat 5088735, Int.negSucc 4608702, Int.negSucc 512682, Int.ofNat 4179361, Int.negSucc 2871072, Int.negSucc 511851,
    Int.ofNat 1990015, Int.negSucc 1161902, Int.negSucc 92327, Int.ofNat 558864, Int.negSucc 367203, Int.ofNat 64988, Int.ofNat 76476, Int.negSucc 78332,
    Int.ofNat 37290, Int.negSucc 7175, Int.negSucc 4088, Int.ofNat 5023, Int.negSucc 3112, Int.ofNat 1449, Int.negSucc 558, Int.ofNat 185,
    Int.negSucc 54, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1675805, Int.negSucc 3818537, Int.ofNat 3647885, Int.negSucc 4442524, Int.ofNat 4523306, Int.negSucc 5648030, Int.ofNat 5902731, Int.negSucc 7280201,
    Int.ofNat 7554709, Int.negSucc 8955063, Int.ofNat 8973027, Int.negSucc 9954266, Int.ofNat 9315291, Int.negSucc 9252759, Int.ofNat 7552651, Int.negSucc 5874016,
    Int.ofNat 3025927, Int.ofNat 276810, Int.negSucc 3574961, Int.ofNat 7347644, Int.negSucc 9393142, Int.ofNat 11298135, Int.negSucc 10127800, Int.ofNat 8045614,
    Int.negSucc 3438071, Int.negSucc 1937413, Int.ofNat 6707966, Int.negSucc 10741428, Int.ofNat 10652759, Int.negSucc 8537442, Int.ofNat 2808233, Int.ofNat 3670341,
    Int.negSucc 8256324, Int.ofNat 10671586, Int.negSucc 7520017, Int.ofNat 2132813, Int.ofNat 4025977, Int.negSucc 8797775, Int.ofNat 7818700, Int.negSucc 4050310,
    Int.negSucc 1747483, Int.ofNat 6917708, Int.negSucc 6567739, Int.ofNat 3345468, Int.ofNat 1306073, Int.negSucc 6014577, Int.ofNat 5286034, Int.negSucc 1444737,
    Int.negSucc 2069539, Int.ofNat 5130532, Int.negSucc 4009814, Int.negSucc 810242, Int.ofNat 4144281, Int.negSucc 2871072, Int.negSucc 460057, Int.ofNat 2031546,
    Int.negSucc 1269587, Int.negSucc 33937, Int.ofNat 578392, Int.negSucc 412853, Int.ofNat 91706, Int.ofNat 74119, Int.negSucc 86221, Int.ofNat 44226,
    Int.negSucc 10204, Int.negSucc 3656, Int.ofNat 5474, Int.negSucc 3579, Int.ofNat 1723, Int.negSucc 682, Int.ofNat 231, Int.negSucc 69,
    Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 867862, Int.ofNat 1366396, Int.negSucc 1667857, Int.ofNat 1247263, Int.negSucc 1439024, Int.ofNat 964147, Int.negSucc 975292, Int.ofNat 431150,
    Int.negSucc 168390, Int.negSucc 454366, Int.ofNat 1072768, Int.negSucc 1739117, Int.ofNat 2705287, Int.negSucc 3272791, Int.ofNat 4372294, Int.negSucc 4533241,
    Int.ofNat 5258221, Int.negSucc 4579675, Int.ofNat 4235524, Int.negSucc 2436286, Int.ofNat 621846, Int.ofNat 1891443, Int.negSucc 4528622, Int.ofNat 6270676,
    Int.negSucc 7746461, Int.ofNat 6799949, Int.negSucc 5087690, Int.ofNat 1217140, Int.ofNat 3035783, Int.negSucc 6611087, Int.ofNat 9073965, Int.negSucc 7915488,
    Int.ofNat 4867418, Int.ofNat 527359, Int.negSucc 5908442, Int.ofNat 8501279, Int.negSucc 8458101, Int.ofNat 4114890, Int.ofNat 1757182, Int.negSucc 6232244,
    Int.ofNat 8299048, Int.negSucc 5510734, Int.ofNat 167711, Int.ofNat 4333594, Int.negSucc 6818487, Int.ofNat 4888774, Int.ofNat 74895, Int.negSucc 3735585,
    Int.ofNat 4959835, Int.negSucc 3063202, Int.negSucc 1327301, Int.ofNat 4025046, Int.negSucc 2652774, Int.negSucc 511851, Int.ofNat 2031546, Int.negSucc 1306663,
    Int.negSucc 1701, Int.ofNat 588815, Int.negSucc 445111, Int.ofNat 113422, Int.ofNat 71071, Int.negSucc 92521, Int.ofNat 50440, Int.negSucc 13174,
    Int.negSucc 3110, Int.ofNat 5849, Int.negSucc 4025, Int.ofNat 2000, Int.negSucc 811, Int.ofNat 282, Int.negSucc 86, Int.ofNat 23,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc3_p7 : List (List Int) := [
  [
    Int.negSucc 1438864, Int.ofNat 3298287, Int.negSucc 3119153, Int.ofNat 3790149, Int.negSucc 3821466, Int.ofNat 4719349, Int.negSucc 4900291, Int.ofNat 5939897,
    Int.negSucc 6157620, Int.ofNat 7151790, Int.negSucc 7217115, Int.ofNat 7847860, Int.negSucc 7496090, Int.ofNat 7344720, Int.negSucc 6306287, Int.ofNat 5007539,
    Int.negSucc 3189942, Int.ofNat 743020, Int.ofNat 1502391, Int.negSucc 4373854, Int.ofNat 6090163, Int.negSucc 7882698, Int.ofNat 7813688, Int.negSucc 6975756,
    Int.ofNat 4575933, Int.negSucc 1048347, Int.negSucc 2344018, Int.ofNat 6016318, Int.negSucc 7424098, Int.ofNat 7541269, Int.negSucc 5125326, Int.ofNat 1022602,
    Int.ofNat 2849754, Int.negSucc 6491836, Int.ofNat 6948499, Int.negSucc 5090898, Int.ofNat 1419375, Int.ofNat 3402502, Int.negSucc 5649155, Int.ofNat 5750585,
    Int.negSucc 3122857, Int.negSucc 1556509, Int.ofNat 4269460, Int.negSucc 4910502, Int.ofNat 3051762, Int.ofNat 1383362, Int.negSucc 3839949, Int.ofNat 3759724,
    Int.negSucc 1864257, Int.negSucc 1926457, Int.ofNat 3787260, Int.negSucc 2239674, Int.negSucc 654361, Int.ofNat 1990015, Int.negSucc 1269587, Int.negSucc 1701,
    Int.ofNat 592043, Int.negSucc 461790, Int.ofNat 127588, Int.ofNat 68334, Int.negSucc 97075, Int.ofNat 55517, Int.negSucc 15833, Int.negSucc 2524,
    Int.ofNat 6144, Int.negSucc 4430, Int.ofNat 2266, Int.negSucc 941, Int.ofNat 333, Int.negSucc 103, Int.ofNat 28, Int.negSucc 7,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 527511, Int.negSucc 921022, Int.ofNat 1008335, Int.negSucc 842098, Int.ofNat 854612, Int.negSucc 659049, Int.ofNat 554880, Int.negSucc 324902,
    Int.ofNat 54429, Int.ofNat 215343, Int.negSucc 689750, Int.ofNat 988046, Int.negSucc 1650913, Int.ofNat 1920460, Int.negSucc 2643453, Int.ofNat 2748816,
    Int.negSucc 3245148, Int.ofNat 2975483, Int.negSucc 2847148, Int.ofNat 2019828, Int.negSucc 992556, Int.negSucc 305496, Int.ofNat 1976996, Int.negSucc 3137886,
    Int.ofNat 4414521, Int.negSucc 4431291, Int.ofNat 3976071, Int.negSucc 2298828, Int.negSucc 99301, Int.ofNat 2424515, Int.negSucc 4726535, Int.ofNat 5281029,
    Int.negSucc 4629868, Int.ofNat 2268850, Int.ofNat 1144237, Int.negSucc 3841048, Int.ofNat 5603950, Int.negSucc 4838623, Int.ofNat 2047388, Int.ofNat 1291322,
    Int.negSucc 4423877, Int.ofNat 5107792, Int.negSucc 3222036, Int.ofNat 158362, Int.ofNat 3182557, Int.negSucc 4479456, Int.ofNat 2897051, Int.negSucc 181695,
    Int.negSucc 2445027, Int.ofNat 3395674, Int.negSucc 1678104, Int.negSucc 852027, Int.ofNat 1902276, Int.negSucc 1161902, Int.negSucc 33937, Int.ofNat 588815,
    Int.negSucc 461790, Int.ofNat 132508, Int.ofNat 66732, Int.negSucc 99817, Int.ofNat 59109, Int.negSucc 17938, Int.negSucc 1984, Int.ofNat 6361,
    Int.negSucc 4778, Int.ofNat 2508, Int.negSucc 1064, Int.ofNat 385, Int.negSucc 122, Int.ofNat 34, Int.negSucc 8, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 961897, Int.negSucc 2243396, Int.ofNat 2123309, Int.negSucc 2640152, Int.ofNat 2706895, Int.negSucc 3395981, Int.ofNat 3615802, Int.negSucc 4408529,
    Int.ofNat 4709003, Int.negSucc 5464912, Int.ofNat 5713561, Int.negSucc 6200588, Int.ofNat 6197447, Int.negSucc 6111738, Int.ofNat 5625895, Int.negSucc 4692800,
    Int.ofNat 3574760, Int.negSucc 1753653, Int.ofNat 121070, Int.ofNat 2145785, Int.negSucc 3744762, Int.ofNat 5446602, Int.negSucc 6109155, Int.ofNat 6053173,
    Int.negSucc 5052167, Int.ofNat 2827065, Int.negSucc 462635, Int.negSucc 2612182, Int.ofNat 4635600, Int.negSucc 5897520, Int.ofNat 5586610, Int.negSucc 3474429,
    Int.ofNat 842108, Int.ofNat 2587459, Int.negSucc 4688640, Int.ofNat 5200862, Int.negSucc 4072356, Int.ofNat 856890, Int.ofNat 2012913, Int.negSucc 4170227,
    Int.ofNat 4518558, Int.negSucc 2239828, Int.negSucc 421324, Int.ofNat 2844609, Int.negSucc 3861387, Int.ofNat 2001674, Int.ofNat 331121, Int.negSucc 2178072,
    Int.ofNat 2837332, Int.negSucc 1034322, Int.negSucc 1055119, Int.ofNat 1761927, Int.negSucc 994032, Int.negSucc 92327, Int.ofNat 578392, Int.negSucc 445111,
    Int.ofNat 127588, Int.ofNat 66732, Int.negSucc 100732, Int.ofNat 60969, Int.negSucc 19289, Int.negSucc 1570, Int.ofNat 6506, Int.negSucc 5052,
    Int.ofNat 2713, Int.negSucc 1173, Int.ofNat 432, Int.negSucc 139, Int.ofNat 40, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 743822, Int.ofNat 1535492, Int.negSucc 1523127, Int.ofNat 1613044, Int.negSucc 1615783, Int.ofNat 1739034, Int.negSucc 1721321, Int.ofNat 1849413,
    Int.negSucc 1759290, Int.ofNat 1840105, Int.negSucc 1614646, Int.ofNat 1577003, Int.negSucc 1163650, Int.ofNat 941430, Int.negSucc 342130, Int.negSucc 74860,
    Int.ofNat 745274, Int.negSucc 1247186, Int.ofNat 1730121, Int.negSucc 2062461, Int.ofNat 2028639, Int.negSucc 1890550, Int.ofNat 1173508, Int.negSucc 474726,
    Int.negSucc 625167, Int.ofNat 1497579, Int.negSucc 2166654, Int.ofNat 2437961, Int.negSucc 1921560, Int.ofNat 1122963, Int.ofNat 303617, Int.negSucc 1529356,
    Int.ofNat 2361584, Int.negSucc 2561282, Int.ofNat 1628889, Int.negSucc 322826, Int.negSucc 1289476, Int.ofNat 2439028, Int.negSucc 2376960, Int.ofNat 1550030,
    Int.ofNat 156551, Int.negSucc 1788363, Int.ofNat 2296207, Int.negSucc 1882938, Int.ofNat 391923, Int.ofNat 1415832, Int.negSucc 2015601, Int.ofNat 1633063,
    Int.negSucc 387404, Int.negSucc 1211718, Int.ofNat 1565545, Int.negSucc 782555, Int.negSucc 165931, Int.ofNat 558864, Int.negSucc 412853, Int.ofNat 113422,
    Int.ofNat 68334, Int.negSucc 99817, Int.ofNat 60969, Int.negSucc 19755, Int.negSucc 1345, Int.ofNat 6589, Int.negSucc 5241, Int.ofNat 2869,
    Int.negSucc 1263, Int.ofNat 473, Int.negSucc 155, Int.ofNat 45, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 238715, Int.ofNat 642449, Int.negSucc 596893, Int.ofNat 876552, Int.negSucc 951380, Int.ofNat 1332906, Int.negSucc 1521262, Int.ofNat 1972547,
    Int.negSucc 2248393, Int.ofNat 2701722, Int.negSucc 3003531, Int.ofNat 3341539, Int.negSucc 3559062, Int.ofNat 3617805, Int.negSucc 3598111, Int.ofNat 3209296,
    Int.negSucc 2804459, Int.ofNat 1894113, Int.negSucc 1063706, Int.negSucc 209698, Int.ofNat 1270095, Int.negSucc 2426888, Int.ofNat 3235042, Int.negSucc 3594579,
    Int.ofNat 3564161, Int.negSucc 2686886, Int.ofNat 1598420, Int.ofNat 130446, Int.negSucc 1654464, Int.ofNat 2914466, Int.negSucc 3569773, Int.ofNat 3077883,
    Int.negSucc 2042265, Int.ofNat 128828, Int.ofNat 1665059, Int.negSucc 2844488, Int.ofNat 3253149, Int.negSucc 2149385, Int.ofNat 517534, Int.ofNat 1326803,
    Int.negSucc 2692713, Int.ofNat 2510602, Int.negSucc 1441231, Int.negSucc 256379, Int.ofNat 1896116, Int.negSucc 2061344, Int.ofNat 1309246, Int.negSucc 15279,
    Int.negSucc 1280250, Int.ofNat 1317188, Int.negSucc 548707, Int.negSucc 241153, Int.ofNat 527963, Int.negSucc 367203, Int.ofNat 91706, Int.ofNat 71071,
    Int.negSucc 97075, Int.ofNat 59109, Int.negSucc 19289, Int.negSucc 1345, Int.ofNat 6615, Int.negSucc 5338, Int.ofNat 2966, Int.negSucc 1326,
    Int.ofNat 504, Int.negSucc 168, Int.ofNat 49, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 597958, Int.negSucc 1308908, Int.ofNat 1280536, Int.negSucc 1478356, Int.ofNat 1523935, Int.negSucc 1793405, Int.ofNat 1889026, Int.negSucc 2195313,
    Int.ofNat 2297254, Int.negSucc 2573659, Int.ofNat 2613052, Int.negSucc 2756954, Int.ofNat 2644911, Int.negSucc 2533578, Int.ofNat 2188804, Int.negSucc 1729813,
    Int.ofNat 1135345, Int.negSucc 352487, Int.negSucc 374082, Int.ofNat 1256643, Int.negSucc 1834089, Int.ofNat 2398238, Int.negSucc 2475755, Int.ofNat 2305976,
    Int.negSucc 1714938, Int.ofNat 768267, Int.ofNat 201424, Int.negSucc 1325157, Int.ofNat 1947524, Int.negSucc 2278866, Int.ofNat 1948085, Int.negSucc 1064918,
    Int.ofNat 38539, Int.ofNat 1186978, Int.negSucc 1802524, Int.ofNat 1889012, Int.negSucc 1345916, Int.ofNat 134491, Int.ofNat 836519, Int.negSucc 1587821,
    Int.ofNat 1599915, Int.negSucc 721615, Int.negSucc 195883, Int.ofNat 1090720, Int.negSucc 1400100, Int.ofNat 659543, Int.ofNat 95680, Int.negSucc 784053,
    Int.ofNat 1030769, Int.negSucc 315950, Int.negSucc 304464, Int.ofNat 484115, Int.negSucc 311373, Int.ofNat 64988, Int.ofNat 74119, Int.negSucc 92521,
    Int.ofNat 55517, Int.negSucc 17938, Int.negSucc 1570, Int.ofNat 6589, Int.negSucc 5338, Int.ofNat 2999, Int.negSucc 1359, Int.ofNat 524,
    Int.negSucc 177, Int.ofNat 53, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 291882, Int.ofNat 562925, Int.negSucc 564321, Int.ofNat 526212, Int.negSucc 501540, Int.ofNat 444407, Int.negSucc 383388, Int.ofNat 303313,
    Int.negSucc 194948, Int.ofNat 89453, Int.ofNat 71598, Int.negSucc 197443, Int.ofNat 400410, Int.negSucc 525945, Int.ofNat 731753, Int.negSucc 814654,
    Int.ofNat 950378, Int.negSucc 931482, Int.ofNat 906537, Int.negSucc 736946, Int.ofNat 494827, Int.negSucc 187304, Int.negSucc 216759, Int.ofNat 539605,
    Int.negSucc 893925, Int.ofNat 1019485, Int.negSucc 1040411, Int.ofNat 810850, Int.negSucc 390483, Int.negSucc 87007, Int.ofNat 646906, Int.negSucc 960646,
    Int.ofNat 1088232, Int.negSucc 869757, Int.ofNat 344487, Int.ofNat 223819, Int.negSucc 807537, Int.ofNat 1033822, Int.negSucc 867644, Int.ofNat 413778,
    Int.ofNat 287241, Int.negSucc 778472, Int.ofNat 897435, Int.negSucc 650450, Int.ofNat 21940, Int.ofNat 532440, Int.negSucc 722845, Int.ofNat 582838,
    Int.negSucc 106778, Int.negSucc 345042, Int.ofNat 427374, Int.negSucc 249417, Int.ofNat 36294, Int.ofNat 76476, Int.negSucc 86221, Int.ofNat 50440,
    Int.negSucc 15833, Int.negSucc 1984, Int.ofNat 6506, Int.negSucc 5241, Int.ofNat 2966, Int.negSucc 1359, Int.ofNat 531, Int.negSucc 182,
    Int.ofNat 55, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 66113, Int.ofNat 200876, Int.negSucc 190434, Int.ofNat 316007, Int.negSucc 363069, Int.ofNat 540474, Int.negSucc 640245, Int.ofNat 855089,
    Int.negSucc 993090, Int.ofNat 1213800, Int.negSucc 1358467, Int.ofNat 1529718, Int.negSucc 1627538, Int.ofNat 1672312, Int.negSucc 1653284, Int.ofNat 1493748,
    Int.negSucc 1296309, Int.ofNat 900068, Int.negSucc 517891, Int.negSucc 41060, Int.ofNat 508401, Int.negSucc 1016443, Int.ofNat 1355986, Int.negSucc 1521562,
    Int.ofNat 1499070, Int.negSucc 1145196, Int.ofNat 697240, Int.ofNat 6905, Int.negSucc 611877, Int.ofNat 1130382, Int.negSucc 1391031, Int.ofNat 1221580,
    Int.negSucc 845332, Int.ofNat 116200, Int.ofNat 551953, Int.negSucc 1024979, Int.ofNat 1218178, Int.negSucc 841070, Int.ofNat 292401, Int.ofNat 393327,
    Int.negSucc 924025, Int.ofNat 901345, Int.negSucc 602038, Int.ofNat 16359, Int.ofNat 591700, Int.negSucc 668288, Int.ofNat 508930, Int.negSucc 108008,
    Int.negSucc 356754, Int.ofNat 359915, Int.negSucc 185890, Int.ofNat 8685, Int.ofNat 77191, Int.negSucc 78332, Int.ofNat 44226, Int.negSucc 13174,
    Int.negSucc 2524, Int.ofNat 6361, Int.negSucc 5052, Int.ofNat 2869, Int.negSucc 1326, Int.ofNat 524, Int.negSucc 182, Int.ofNat 56,
    Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc3_p8 : List (List Int) := [
  [
    Int.ofNat 168683, Int.negSucc 374258, Int.ofNat 368700, Int.negSucc 436898, Int.ofNat 459475, Int.negSucc 554734, Int.ofNat 597932, Int.negSucc 708849,
    Int.ofNat 758288, Int.negSucc 862540, Int.ofNat 894644, Int.negSucc 957142, Int.ofNat 940193, Int.negSucc 917800, Int.ofNat 820607, Int.negSucc 678558,
    Int.ofNat 489414, Int.negSucc 230143, Int.negSucc 18487, Int.ofNat 325810, Int.negSucc 544326, Int.ofNat 762322, Int.negSucc 829994, Int.ofNat 812981,
    Int.negSucc 656870, Int.ofNat 370340, Int.negSucc 59643, Int.negSucc 322812, Int.ofNat 566243, Int.negSucc 729625, Int.ofNat 687166, Int.negSucc 453835,
    Int.ofNat 149856, Int.ofNat 256482, Int.negSucc 505836, Int.ofNat 609821, Int.negSucc 515859, Int.ofNat 176827, Int.ofNat 132259, Int.negSucc 427068,
    Int.ofNat 519527, Int.negSucc 321277, Int.ofNat 72041, Int.ofNat 237217, Int.negSucc 413016, Int.ofNat 260703, Int.negSucc 82861, Int.negSucc 144753,
    Int.ofNat 285938, Int.negSucc 125359, Int.negSucc 15175, Int.ofNat 75566, Int.negSucc 69130, Int.ofNat 37290, Int.negSucc 10204, Int.negSucc 3110,
    Int.ofNat 6144, Int.negSucc 4778, Int.ofNat 2713, Int.negSucc 1263, Int.ofNat 504, Int.negSucc 177, Int.ofNat 55, Int.negSucc 15,
    Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 99811, Int.ofNat 196529, Int.negSucc 196403, Int.ofNat 190532, Int.negSucc 185275, Int.ofNat 175678, Int.negSucc 162068, Int.ofNat 146732,
    Int.negSucc 120892, Int.ofNat 97537, Int.negSucc 56502, Int.ofNat 24177, Int.ofNat 31285, Int.negSucc 69727, Int.ofNat 131459, Int.negSucc 166777,
    Int.ofNat 216717, Int.negSucc 232881, Int.ofNat 245738, Int.negSucc 225213, Int.ofNat 180602, Int.negSucc 117284, Int.ofNat 20405, Int.ofNat 64812,
    Int.negSucc 167336, Int.ofNat 224015, Int.negSucc 258007, Int.ofNat 234606, Int.negSucc 155843, Int.ofNat 53626, Int.ofNat 85972, Int.negSucc 184137,
    Int.ofNat 248531, Int.negSucc 237560, Int.ofNat 142807, Int.negSucc 21194, Int.negSucc 128563, Int.ofNat 218083, Int.negSucc 221856, Int.ofNat 154298,
    Int.negSucc 3916, Int.negSucc 128970, Int.ofNat 195203, Int.negSucc 184610, Int.ofNat 66541, Int.ofNat 67836, Int.negSucc 141134, Int.ofNat 152364,
    Int.negSucc 71840, Int.negSucc 33376, Int.ofNat 71294, Int.negSucc 59023, Int.ofNat 30083, Int.negSucc 7175, Int.negSucc 3656, Int.ofNat 5849,
    Int.negSucc 4430, Int.ofNat 2508, Int.negSucc 1173, Int.ofNat 473, Int.negSucc 168, Int.ofNat 53, Int.negSucc 15, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 16870, Int.negSucc 16489, Int.ofNat 18052, Int.ofNat 14557, Int.negSucc 28912, Int.ofNat 75977, Int.negSucc 105779, Int.ofNat 164338,
    Int.negSucc 206816, Int.ofNat 269635, Int.negSucc 317462, Int.ofNat 370943, Int.negSucc 410382, Int.ofNat 434452, Int.negSucc 445968, Int.ofNat 418678,
    Int.negSucc 382708, Int.ofNat 291672, Int.negSucc 200877, Int.ofNat 59582, Int.ofNat 66146, Int.negSucc 207249, Int.ofNat 314814, Int.negSucc 379860,
    Int.ofNat 402119, Int.negSucc 335695, Int.ofNat 240246, Int.negSucc 69038, Int.negSucc 91884, Int.ofNat 241992, Int.negSucc 340349, Int.ofNat 330997,
    Int.negSucc 266184, Int.ofNat 98427, Int.ofNat 75398, Int.negSucc 217158, Int.ofNat 305049, Int.negSucc 248218, Int.ofNat 135233, Int.ofNat 34299,
    Int.negSucc 193189, Int.ofNat 226435, Int.negSucc 189782, Int.ofNat 63986, Int.ofNat 98860, Int.negSucc 148032, Int.ofNat 146485, Int.negSucc 72369,
    Int.negSucc 44960, Int.ofNat 64514, Int.negSucc 48516, Int.ofNat 23042, Int.negSucc 4322, Int.negSucc 4088, Int.ofNat 5474, Int.negSucc 4025,
    Int.ofNat 2266, Int.negSucc 1064, Int.ofNat 432, Int.negSucc 155, Int.ofNat 49, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 18685, Int.negSucc 49846, Int.ofNat 48773, Int.negSucc 72538, Int.ofNat 82414, Int.negSucc 116453, Int.ofNat 135842, Int.negSucc 177165,
    Int.ofNat 202589, Int.negSucc 244743, Int.ofNat 269415, Int.negSucc 301350, Int.ofNat 314632, Int.negSucc 321422, Int.ofNat 310522, Int.negSucc 277827,
    Int.ofNat 233176, Int.negSucc 156379, Int.ofNat 80424, Int.ofNat 24257, Int.negSucc 109210, Int.ofNat 200186, Int.negSucc 254005, Int.ofNat 278364,
    Int.negSucc 263267, Int.ofNat 193501, Int.negSucc 107800, Int.negSucc 19016, Int.ofNat 120333, Int.negSucc 206169, Int.ofNat 239414, Int.negSucc 201913,
    Int.ofNat 131319, Int.negSucc 3706, Int.negSucc 102383, Int.ofNat 175839, Int.negSucc 198235, Int.ofNat 126580, Int.negSucc 37964, Int.negSucc 73704,
    Int.ofNat 151110, Int.negSucc 136502, Int.ofNat 88609, Int.ofNat 6137, Int.negSucc 96410, Int.ofNat 93280, Int.negSucc 71377, Int.ofNat 10560,
    Int.ofNat 55757, Int.negSucc 38165, Int.ofNat 16551, Int.negSucc 1830, Int.negSucc 4351, Int.ofNat 5023, Int.negSucc 3579, Int.ofNat 2000,
    Int.negSucc 941, Int.ofNat 385, Int.negSucc 139, Int.ofNat 45, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 19295, Int.ofNat 42737, Int.negSucc 42410, Int.ofNat 50387, Int.negSucc 53478, Int.ofNat 64791, Int.negSucc 70372, Int.ofNat 83669,
    Int.negSucc 89975, Int.ofNat 102603, Int.negSucc 106760, Int.ofNat 114539, Int.negSucc 112714, Int.ofNat 110509, Int.negSucc 98976, Int.ofNat 82646,
    Int.negSucc 60071, Int.ofNat 29853, Int.negSucc 193, Int.negSucc 35870, Int.ofNat 61957, Int.negSucc 87910, Int.ofNat 96280, Int.negSucc 95215,
    Int.ofNat 77508, Int.negSucc 45250, Int.ofNat 9587, Int.ofNat 34333, Int.negSucc 62565, Int.ofNat 82422, Int.negSucc 78489, Int.ofNat 53539,
    Int.negSucc 20001, Int.negSucc 25766, Int.ofNat 54114, Int.negSucc 67603, Int.ofNat 58765, Int.negSucc 22319, Int.negSucc 10896, Int.ofNat 44829,
    Int.negSucc 56448, Int.ofNat 36405, Int.negSucc 11297, Int.negSucc 22937, Int.ofNat 43153, Int.negSucc 27396, Int.ofNat 11571, Int.ofNat 12648,
    Int.negSucc 28504, Int.ofNat 10905, Int.ofNat 172, Int.negSucc 4418, Int.ofNat 4509, Int.negSucc 3112, Int.ofNat 1723, Int.negSucc 811,
    Int.ofNat 333, Int.negSucc 122, Int.ofNat 40, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10049, Int.negSucc 19511, Int.ofNat 19547, Int.negSucc 18446, Int.ofNat 17753, Int.negSucc 16057, Int.ofNat 14344, Int.negSucc 11905,
    Int.ofNat 8858, Int.negSucc 5578, Int.ofNat 1039, Int.ofNat 2944, Int.negSucc 8687, Int.ofNat 12776, Int.negSucc 18669, Int.ofNat 21645,
    Int.negSucc 25741, Int.ofNat 25933, Int.negSucc 25840, Int.ofNat 21878, Int.negSucc 16076, Int.ofNat 8221, Int.ofNat 2032, Int.negSucc 10724,
    Int.ofNat 20324, Int.negSucc 24556, Int.ofNat 26504, Int.negSucc 22174, Int.ofNat 13270, Int.negSucc 2305, Int.negSucc 11306, Int.ofNat 19867,
    Int.negSucc 25092, Int.ofNat 22284, Int.negSucc 12289, Int.ofNat 256, Int.ofNat 13983, Int.negSucc 21219, Int.ofNat 20922, Int.negSucc 13764,
    Int.negSucc 770, Int.ofNat 12365, Int.negSucc 18288, Int.ofNat 16901, Int.negSucc 5561, Int.negSucc 5710, Int.ofNat 12251, Int.negSucc 13510,
    Int.ofNat 6288, Int.ofNat 1630, Int.negSucc 4289, Int.ofNat 3951, Int.negSucc 2643, Int.ofNat 1449, Int.negSucc 682, Int.ofNat 282,
    Int.negSucc 103, Int.ofNat 34, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3202, Int.ofNat 4646, Int.negSucc 4751, Int.ofNat 1370, Int.ofNat 211, Int.negSucc 5141, Int.ofNat 8383, Int.negSucc 14585,
    Int.ofNat 19226, Int.negSucc 25985, Int.ofNat 31290, Int.negSucc 37220, Int.ofNat 41769, Int.negSucc 44784, Int.ofNat 46516, Int.negSucc 44282,
    Int.ofNat 41082, Int.negSucc 32188, Int.ofNat 23150, Int.negSucc 8801, Int.negSucc 4192, Int.ofNat 18968, Int.negSucc 30556, Int.ofNat 37988,
    Int.negSucc 41181, Int.ofNat 35340, Int.negSucc 26437, Int.ofNat 9529, Int.ofNat 6705, Int.negSucc 22342, Int.ofNat 33187, Int.negSucc 33413,
    Int.ofNat 28162, Int.negSucc 12170, Int.negSucc 4929, Int.ofNat 19553, Int.negSucc 29541, Int.ofNat 25225, Int.negSucc 15379, Int.negSucc 871,
    Int.ofNat 17022, Int.negSucc 21329, Int.ofNat 19410, Int.negSucc 8272, Int.negSucc 7486, Int.ofNat 12573, Int.negSucc 13992, Int.ofNat 8216,
    Int.ofNat 2552, Int.negSucc 3990, Int.ofNat 3375, Int.negSucc 2191, Int.ofNat 1188, Int.negSucc 558, Int.ofNat 231, Int.negSucc 86,
    Int.ofNat 28, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 332, Int.ofNat 694, Int.negSucc 622, Int.ofNat 3255, Int.negSucc 4456, Int.ofNat 8278, Int.negSucc 10657, Int.ofNat 15395,
    Int.negSucc 18650, Int.ofNat 23665, Int.negSucc 27123, Int.ofNat 31259, Int.negSucc 33768, Int.ofNat 35378, Int.negSucc 35428, Int.ofNat 32803,
    Int.negSucc 29053, Int.ofNat 21389, Int.negSucc 13649, Int.ofNat 2311, Int.ofNat 7428, Int.negSucc 18197, Int.ofNat 25647, Int.negSucc 29933,
    Int.ofNat 30353, Int.negSucc 24359, Int.ofNat 16283, Int.negSucc 2878, Int.negSucc 8845, Int.ofNat 19589, Int.negSucc 25591, Int.ofNat 23766,
    Int.negSucc 18066, Int.ofNat 5114, Int.ofNat 7049, Int.negSucc 16660, Int.ofNat 21798, Int.negSucc 16427, Int.ofNat 8182, Int.ofNat 3940,
    Int.negSucc 14214, Int.ofNat 15137, Int.negSucc 12183, Int.ofNat 3080, Int.ofNat 7583, Int.negSucc 9186, Int.ofNat 8954, Int.negSucc 3809,
    Int.negSucc 3562, Int.ofNat 2806, Int.negSucc 1770, Int.ofNat 950, Int.negSucc 445, Int.ofNat 185, Int.negSucc 69, Int.ofNat 23,
    Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc3_p9 : List (List Int) := [
  [
    Int.ofNat 333, Int.negSucc 1400, Int.ofNat 1367, Int.negSucc 2794, Int.ofNat 3442, Int.negSucc 5512, Int.ofNat 6771, Int.negSucc 9321,
    Int.ofNat 11004, Int.negSucc 13668, Int.ofNat 15384, Int.negSucc 17515, Int.ofNat 18629, Int.negSucc 19329, Int.ofNat 19043, Int.negSucc 17410,
    Int.ofNat 15071, Int.negSucc 10740, Int.ofNat 6371, Int.negSucc 183, Int.negSucc 5009, Int.ofNat 10675, Int.negSucc 14339, Int.ofNat 16310,
    Int.negSucc 16046, Int.ofNat 12460, Int.negSucc 7814, Int.ofNat 498, Int.ofNat 5632, Int.negSucc 11116, Int.ofNat 13789, Int.negSucc 12338,
    Int.ofNat 8878, Int.negSucc 1755, Int.negSucc 4549, Int.ofNat 9337, Int.negSucc 11501, Int.ofNat 8131, Int.negSucc 3552, Int.negSucc 2878,
    Int.ofNat 7889, Int.negSucc 7822, Int.ofNat 5905, Int.negSucc 892, Int.negSucc 4484, Int.ofNat 4786, Int.negSucc 4379, Int.ofNat 1461,
    Int.ofNat 2267, Int.negSucc 1394, Int.ofNat 740, Int.negSucc 346, Int.ofNat 144, Int.negSucc 54, Int.ofNat 18, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 282, Int.ofNat 882, Int.negSucc 870, Int.ofNat 1492, Int.negSucc 1775, Int.ofNat 2677, Int.negSucc 3219, Int.ofNat 4327,
    Int.negSucc 5040, Int.ofNat 6188, Int.negSucc 6895, Int.ofNat 7795, Int.negSucc 8215, Int.ofNat 8475, Int.negSucc 8266, Int.ofNat 7498,
    Int.negSucc 6396, Int.ofNat 4461, Int.negSucc 2508, Int.negSucc 200, Int.ofNat 2442, Int.negSucc 4867, Int.ofNat 6366, Int.negSucc 7133,
    Int.ofNat 6888, Int.negSucc 5237, Int.ofNat 3142, Int.ofNat 59, Int.negSucc 2671, Int.ofNat 4973, Int.negSucc 5985, Int.ofNat 5233,
    Int.negSucc 3630, Int.ofNat 501, Int.ofNat 2167, Int.negSucc 4143, Int.ofNat 4925, Int.negSucc 3339, Int.ofNat 1320, Int.ofNat 1443,
    Int.negSucc 3478, Int.ofNat 3302, Int.negSucc 2390, Int.ofNat 189, Int.ofNat 2043, Int.negSucc 2023, Int.ofNat 1781, Int.negSucc 480,
    Int.negSucc 1068, Int.ofNat 561, Int.negSucc 262, Int.ofNat 109, Int.negSucc 41, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 140, Int.negSucc 398, Int.ofNat 394, Int.negSucc 624, Int.ofNat 729, Int.negSucc 1063, Int.ofNat 1263, Int.negSucc 1672,
    Int.ofNat 1931, Int.negSucc 2352, Int.ofNat 2603, Int.negSucc 2930, Int.ofNat 3068, Int.negSucc 3152, Int.ofNat 3053, Int.negSucc 2754,
    Int.ofNat 2324, Int.negSucc 1595, Int.ofNat 859, Int.ofNat 146, Int.negSucc 971, Int.ofNat 1858, Int.negSucc 2387, Int.ofNat 2647,
    Int.negSucc 2523, Int.ofNat 1889, Int.negSucc 1095, Int.negSucc 92, Int.ofNat 1044, Int.negSucc 1873, Int.ofNat 2208, Int.negSucc 1900,
    Int.ofNat 1282, Int.negSucc 118, Int.negSucc 848, Int.ofNat 1551, Int.negSucc 1799, Int.ofNat 1183, Int.negSucc 431, Int.negSucc 581,
    Int.ofNat 1295, Int.negSucc 1193, Int.ofNat 837, Int.negSucc 19, Int.negSucc 777, Int.ofNat 730, Int.negSucc 626, Int.ofNat 138,
    Int.ofNat 414, Int.negSucc 192, Int.ofNat 81, Int.negSucc 30, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 54, Int.ofNat 146, Int.negSucc 145, Int.ofNat 220, Int.negSucc 254, Int.ofNat 362, Int.negSucc 426, Int.ofNat 558,
    Int.negSucc 641, Int.ofNat 776, Int.negSucc 855, Int.ofNat 959, Int.negSucc 999, Int.ofNat 1024, Int.negSucc 986, Int.ofNat 886,
    Int.negSucc 741, Int.ofNat 502, Int.negSucc 261, Int.negSucc 65, Int.ofNat 330, Int.negSucc 614, Int.ofNat 779, Int.negSucc 858,
    Int.ofNat 809, Int.negSucc 599, Int.ofNat 338, Int.ofNat 47, Int.negSucc 350, Int.ofNat 613, Int.negSucc 712, Int.ofNat 605,
    Int.negSucc 400, Int.ofNat 22, Int.ofNat 285, Int.negSucc 506, Int.ofNat 576, Int.negSucc 369, Int.ofNat 125, Int.ofNat 199,
    Int.negSucc 420, Int.ofNat 378, Int.negSucc 259, Int.negSucc 5, Int.ofNat 255, Int.negSucc 231, Int.ofNat 194, Int.negSucc 35,
    Int.negSucc 138, Int.ofNat 58, Int.negSucc 22, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 17, Int.negSucc 46, Int.ofNat 46, Int.negSucc 67, Int.ofNat 77, Int.negSucc 108, Int.ofNat 126, Int.negSucc 164,
    Int.ofNat 188, Int.negSucc 226, Int.ofNat 249, Int.negSucc 278, Int.ofNat 289, Int.negSucc 295, Int.ofNat 283, Int.negSucc 253,
    Int.ofNat 210, Int.negSucc 141, Int.ofNat 71, Int.ofNat 22, Int.negSucc 98, Int.ofNat 179, Int.negSucc 225, Int.ofNat 247,
    Int.negSucc 231, Int.ofNat 169, Int.negSucc 93, Int.negSucc 17, Int.ofNat 103, Int.negSucc 178, Int.ofNat 204, Int.negSucc 172,
    Int.ofNat 111, Int.negSucc 2, Int.negSucc 84, Int.ofNat 146, Int.negSucc 164, Int.ofNat 103, Int.negSucc 33, Int.negSucc 59,
    Int.ofNat 121, Int.negSucc 107, Int.ofNat 72, Int.ofNat 4, Int.negSucc 74, Int.ofNat 65, Int.negSucc 54, Int.ofNat 8,
    Int.ofNat 40, Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5, Int.ofNat 12, Int.negSucc 12, Int.ofNat 18, Int.negSucc 20, Int.ofNat 28, Int.negSucc 33, Int.ofNat 43,
    Int.negSucc 49, Int.ofNat 59, Int.negSucc 65, Int.ofNat 72, Int.negSucc 75, Int.ofNat 76, Int.negSucc 73, Int.ofNat 65,
    Int.negSucc 53, Int.ofNat 35, Int.negSucc 17, Int.negSucc 6, Int.ofNat 26, Int.negSucc 47, Int.ofNat 58, Int.negSucc 64,
    Int.ofNat 59, Int.negSucc 43, Int.ofNat 23, Int.ofNat 5, Int.negSucc 27, Int.ofNat 46, Int.negSucc 52, Int.ofNat 44,
    Int.negSucc 28, Int.negSucc 0, Int.ofNat 22, Int.negSucc 38, Int.ofNat 42, Int.negSucc 26, Int.ofNat 7, Int.ofNat 15,
    Int.negSucc 31, Int.ofNat 27, Int.negSucc 18, Int.negSucc 1, Int.ofNat 19, Int.negSucc 16, Int.ofNat 13, Int.negSucc 1,
    Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 4, Int.ofNat 5, Int.negSucc 6, Int.ofNat 8, Int.negSucc 10,
    Int.ofNat 11, Int.negSucc 14, Int.ofNat 15, Int.negSucc 17, Int.ofNat 17, Int.negSucc 18, Int.ofNat 17, Int.negSucc 15,
    Int.ofNat 12, Int.negSucc 8, Int.ofNat 3, Int.ofNat 1, Int.negSucc 6, Int.ofNat 11, Int.negSucc 13, Int.ofNat 15,
    Int.negSucc 13, Int.ofNat 10, Int.negSucc 5, Int.negSucc 1, Int.ofNat 6, Int.negSucc 10, Int.ofNat 12, Int.negSucc 10,
    Int.ofNat 6, Int.ofNat 0, Int.negSucc 5, Int.ofNat 8, Int.negSucc 9, Int.ofNat 5, Int.negSucc 1, Int.negSucc 3,
    Int.ofNat 7, Int.negSucc 6, Int.ofNat 4, Int.ofNat 0, Int.negSucc 4, Int.ofNat 3, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LHB_bxc3_M : List (List Int) := st_LHB_bxc3_p0 ++ st_LHB_bxc3_p1 ++ st_LHB_bxc3_p2 ++ st_LHB_bxc3_p3 ++ st_LHB_bxc3_p4 ++ st_LHB_bxc3_p5 ++ st_LHB_bxc3_p6 ++ st_LHB_bxc3_p7 ++ st_LHB_bxc3_p8 ++ st_LHB_bxc3_p9
def st_LHB_bxc3 : List (List Int) × Nat := (st_LHB_bxc3_M, 561879765959)
private def bx_LHB_3_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 222142406190012263, Int.ofNat 135178836326636772, Int.ofNat 621879765809736503, Int.negSucc 1417334190733309432, Int.ofNat 1841022268165518441, Int.negSucc 1708057092911373927, Int.ofNat 1137619235064467662, Int.negSucc 451889836489473996,
    Int.negSucc 24358961993840652, Int.ofNat 133391150167572498, Int.ofNat 68281667693258270, Int.negSucc 387846249018658552, Int.ofNat 628047031750038807, Int.negSucc 686630212034105185, Int.ofNat 577595481802804112, Int.negSucc 385953392539007212,
    Int.ofNat 201917750787856321, Int.negSucc 76936870954214741, Int.ofNat 16648936670230440, Int.ofNat 538004941357833, Int.negSucc 152474514884133, Int.negSucc 1947925061677936, Int.ofNat 1138458285936831, Int.ofNat 1008552000729647,
    Int.negSucc 2075354992791781, Int.ofNat 1366640529180569, Int.ofNat 178536316127227, Int.negSucc 1238069726820350, Int.ofNat 1175602790334282, Int.negSucc 312499134270379, Int.negSucc 533480958349365, Int.ofNat 756670513727153,
    Int.negSucc 361805886591496, Int.negSucc 180986098137023, Int.ofNat 412916480927133, Int.negSucc 247401945099784, Int.negSucc 59026214691622, Int.ofNat 211132888568703, Int.negSucc 133864267483041, Int.negSucc 28923136435019,
    Int.ofNat 107090398556909, Int.negSucc 61485866068759, Int.negSucc 22776925914164, Int.ofNat 54295633471555, Int.negSucc 22868630120818, Int.negSucc 18764827410025, Int.ofNat 26739195102029, Int.negSucc 5011193750462,
    Int.negSucc 14085745355398, Int.ofNat 11740556564297, Int.ofNat 2049994034491, Int.negSucc 8875884543415, Int.ofNat 4048389120736, Int.ofNat 3609513267052, Int.negSucc 5019172404224, Int.ofNat 349791366201,
    Int.ofNat 3396787402765, Int.negSucc 2097247756090, Int.negSucc 1268456523762, Int.ofNat 2122574416533, Int.negSucc 221644264073, Int.negSucc 1296734933772, Int.ofNat 800962612293, Int.ofNat 371194040565,
    Int.negSucc 636092022697, Int.ofNat 208194907478, Int.ofNat 171584828699, Int.negSucc 321928667161, Int.ofNat 206704942663, Int.ofNat 111103361588, Int.negSucc 95171319163, Int.ofNat 76378013806,
    Int.negSucc 85129271503, Int.negSucc 27641643513, Int.negSucc 23342156259, Int.negSucc 21421169156, Int.negSucc 3386538387, Int.negSucc 5157944847, Int.negSucc 297478866, Int.negSucc 666806713
],
  [
    Int.ofNat 135178836326636772, Int.ofNat 291196368682097568, Int.negSucc 1655539903171486689, Int.ofNat 3054900600043046216, Int.negSucc 3728604564567261467, Int.ofNat 3350319278732911330, Int.negSucc 2171333206179630764, Int.ofNat 819743333201625943,
    Int.ofNat 86671567272731218, Int.negSucc 262561911440181540, Int.negSucc 162318590080091281, Int.ofNat 801263412866462380, Int.negSucc 1268823721077953754, Int.ofNat 1371549569016879111, Int.negSucc 1144555430709667475, Int.ofNat 759380549852240924,
    Int.negSucc 394125193993561031, Int.ofNat 148368913891295392, Int.negSucc 31109771990693305, Int.negSucc 1533790231554641, Int.ofNat 246386386872177, Int.ofNat 3927043639587555, Int.negSucc 2210153965876899, Int.negSucc 2087343377460719,
    Int.ofNat 4158751450203799, Int.negSucc 2688369988624163, Int.negSucc 407466516848102, Int.ofNat 2495145263748522, Int.negSucc 2335062244530804, Int.ofNat 595632466645294, Int.ofNat 1084976709824584, Int.negSucc 1510870733112631,
    Int.ofNat 709220466803919, Int.ofNat 373573923977786, Int.negSucc 826833667356286, Int.ofNat 488178799341598, Int.ofNat 124218553160681, Int.negSucc 423113486437438, Int.ofNat 264505937265905, Int.ofNat 60848936924488,
    Int.negSucc 214371038722011, Int.ofNat 121231468562068, Int.ofNat 46963547771939, Int.negSucc 108410739355909, Int.ofNat 44695513409769, Int.ofNat 38139413058797, Int.negSucc 53198393721423, Int.ofNat 9350074649411,
    Int.ofNat 28400877051033, Int.negSucc 23141962108820, Int.negSucc 4491622926494, Int.ofNat 17794554578913, Int.negSucc 7739141579562, Int.negSucc 7439832892836, Int.ofNat 9848625179059, Int.negSucc 440739821249,
    Int.negSucc 6779344178599, Int.ofNat 3943201489970, Int.ofNat 2635890539982, Int.negSucc 3965197838148, Int.ofNat 368664992609, Int.ofNat 2316249741195, Int.negSucc 1604355619972, Int.negSucc 471008403973,
    Int.ofNat 1417035301490, Int.negSucc 585400255899, Int.negSucc 573117316109, Int.ofNat 662369362881, Int.negSucc 162307403769, Int.ofNat 31345246731, Int.ofNat 284557996860, Int.negSucc 228254794794,
    Int.ofNat 11893338189, Int.negSucc 97564090977, Int.negSucc 61657119349, Int.negSucc 18904295454, Int.negSucc 22951571157, Int.negSucc 2107580666, Int.negSucc 3935735834, Int.negSucc 147109059
],
  [
    Int.ofNat 621879765809736503, Int.negSucc 1655539903171486689, Int.ofNat 2625611647299947331, Int.negSucc 3525689935265210457, Int.ofNat 3755899206003503161, Int.negSucc 3104659914145221713, Int.ofNat 1853475812540387759, Int.negSucc 581207562485753423,
    Int.negSucc 184006079567907241, Int.ofNat 239116727295942497, Int.ofNat 242945867817180933, Int.negSucc 876283873582577329, Int.ofNat 1303617909845945675, Int.negSucc 1363701324809111426, Int.ofNat 1111464605093848355, Int.negSucc 721878102630273995,
    Int.ofNat 365647274328153547, Int.negSucc 132519893555319615, Int.ofNat 24969945333635879, Int.ofNat 2726334007850691, Int.negSucc 31907336211157, Int.negSucc 4012828235391542, Int.ofNat 2003535343826013, Int.ofNat 2294012932593238,
    Int.negSucc 4175752761048707, Int.ofNat 2550632339679062, Int.ofNat 556438603499558, Int.negSucc 2547531887999318, Int.ofNat 2283365837914879, Int.negSucc 507065890804365, Int.negSucc 1137178690023994, Int.ofNat 1501219858324608,
    Int.negSucc 664722877648918, Int.negSucc 408519291248598, Int.ofNat 829203693482615, Int.negSucc 467630969613369, Int.negSucc 143366103988217, Int.ofNat 426057328059169, Int.negSucc 254992681719716, Int.negSucc 70125169690241,
    Int.ofNat 215690360404758, Int.negSucc 116597717832788, Int.negSucc 51021523445423, Int.ofNat 108538521957944, Int.negSucc 42406574959484, Int.negSucc 39705074978522, Int.ofNat 52852535021246, Int.negSucc 8286232803638,
    Int.negSucc 28848408143260, Int.ofNat 22809837618848, Int.ofNat 4918718402738, Int.negSucc 17815445923166, Int.ofNat 7611501559323, Int.ofNat 7550871189927, Int.negSucc 9908731973789, Int.ofNat 397256016808,
    Int.ofNat 6871859471802, Int.negSucc 4029315955713, Int.negSucc 2673264760079, Int.ofNat 4206721281417, Int.negSucc 338597735157, Int.negSucc 2625814467751, Int.ofNat 1556969448051, Int.ofNat 790346667185,
    Int.negSucc 1273971418081, Int.ofNat 385772082377, Int.ofNat 362075257682, Int.negSucc 637725843093, Int.ofNat 404130118913, Int.ofNat 228683033330, Int.negSucc 194051210348, Int.ofNat 148915680307,
    Int.negSucc 168443394343, Int.negSucc 56290827541, Int.negSucc 45621342308, Int.negSucc 42326264336, Int.negSucc 6552067368, Int.negSucc 10068930794, Int.negSucc 569823480, Int.negSucc 1288774024
],
  [
    Int.negSucc 1417334190733309432, Int.ofNat 3054900600043046216, Int.negSucc 3525689935265210457, Int.ofNat 3808425639178750103, Int.negSucc 3518089554007267095, Int.ofNat 2589349921347665169, Int.negSucc 1330182422293141333, Int.ofNat 237605649742113086,
    Int.ofNat 291752639718155199, Int.negSucc 167683700910161946, Int.negSucc 385398710255795247, Int.ofNat 994112875053510515, Int.negSucc 1350059962949042770, Int.ofNat 1341987522131941062, Int.negSucc 1052866398969833556, Int.ofNat 659938239083481616,
    Int.negSucc 320455417859191734, Int.ofNat 108289228127234490, Int.negSucc 16082413372563271, Int.negSucc 4165564196801698, Int.negSucc 427529837452046, Int.ofNat 4120895323400619, Int.negSucc 1636804768787373, Int.negSucc 2624672777884608,
    Int.ofNat 4180136400794285, Int.negSucc 2309794679460302, Int.negSucc 799632995900285, Int.ofNat 2623065799631138, Int.negSucc 2189314673302593, Int.ofNat 359732844028819, Int.ofNat 1218862426433182, Int.negSucc 1480389712959400,
    Int.ofNat 589861769955594, Int.ofNat 464114928288789, Int.negSucc 830310824907155, Int.ofNat 432603382343264, Int.ofNat 173867903031378, Int.negSucc 429147355504005, Int.ofNat 238391068963305, Int.ofNat 84986528828307,
    Int.negSucc 216694666129138, Int.ofNat 108221132764499, Int.ofNat 57684321095307, Int.negSucc 108010044077494, Int.ofNat 37957168094476, Int.ofNat 42373151280163, Int.negSucc 51832357105123, Int.ofNat 5873438770070,
    Int.ofNat 29696546651970, Int.negSucc 21763712045718, Int.negSucc 6116634268174, Int.ofNat 17900153918387, Int.negSucc 6763513998289, Int.negSucc 8100973780878, Int.ofNat 9583676468943, Int.ofNat 169463504045,
    Int.negSucc 6937436034761, Int.ofNat 3608284850255, Int.ofNat 2919891824021, Int.negSucc 3886056583066, Int.ofNat 140913800971, Int.ofNat 2378399484907, Int.negSucc 1494156873684, Int.negSucc 560879542580,
    Int.ofNat 1404392345714, Int.negSucc 535060358183, Int.negSucc 604132404760, Int.ofNat 663624731873, Int.negSucc 136824789756, Int.ofNat 14006657477, Int.ofNat 282278929630, Int.negSucc 227533447865,
    Int.ofNat 6193157415, Int.negSucc 94199103250, Int.negSucc 61279698722, Int.negSucc 17862448123, Int.negSucc 22102693958, Int.negSucc 1952197708, Int.negSucc 3710603609, Int.negSucc 133486168
],
  [
    Int.ofNat 1841022268165518441, Int.negSucc 3728604564567261467, Int.ofNat 3755899206003503161, Int.negSucc 3518089554007267095, Int.ofNat 2841592417630189461, Int.negSucc 1791915635116746256, Int.ofNat 677603676737611718, Int.ofNat 113907464090516519,
    Int.negSucc 335989586062510378, Int.ofNat 13399610637959015, Int.ofNat 591484840606282672, Int.negSucc 1139373306135281199, Int.ofNat 1390586571615553312, Int.negSucc 1295118194660063146, Int.ofNat 965311187297749902, Int.negSucc 575395906408145630,
    Int.ofNat 262213084773857210, Int.negSucc 78807010410620475, Int.ofNat 6227479946296514, Int.ofNat 5198157723920885, Int.ofNat 1211061591819189, Int.negSucc 4185581797010874, Int.ofNat 1083685148196210, Int.ofNat 3052744389495193,
    Int.negSucc 4136392998745669, Int.ofNat 1953060012075714, Int.ofNat 1125614812625493, Int.negSucc 2701940963266241, Int.ofNat 2040865878386059, Int.negSucc 154495846004112, Int.negSucc 1321190945722816, Int.ofNat 1440348827052583,
    Int.negSucc 482425567531900, Int.negSucc 537625890781576, Int.ofNat 826423262958010, Int.negSucc 381558507218638, Int.negSucc 215178665475490, Int.ofNat 431288936107703, Int.negSucc 214403164535586, Int.negSucc 105131764697352,
    Int.ofNat 217432955699973, Int.negSucc 96521206572463, Int.negSucc 66466607505565, Int.ofNat 107162208957886, Int.negSucc 32153175276007, Int.negSucc 45691043325162, Int.ofNat 50472118987979, Int.negSucc 3082260223398,
    Int.negSucc 30575730069247, Int.ofNat 20617193889044, Int.ofNat 7298550360584, Int.negSucc 17853497671996, Int.ofNat 6111436499750, Int.ofNat 8476183857884, Int.negSucc 9449263235738, Int.negSucc 503895574302,
    Int.ofNat 7056082043920, Int.negSucc 3510509226304, Int.negSucc 3060903110079, Int.ofNat 4065417314143, Int.negSucc 25374931758, Int.negSucc 2706227779619, Int.ofNat 1414746269302, Int.ofNat 928372820490,
    Int.negSucc 1272761143812, Int.ofNat 293070940048, Int.ofNat 416560943594, Int.negSucc 616801621525, Int.ofNat 375470497984, Int.ofNat 246904934173, Int.negSucc 204402929148, Int.ofNat 137250084298,
    Int.negSucc 162887796650, Int.negSucc 59063684642, Int.negSucc 42526613046, Int.negSucc 40759184145, Int.negSucc 5924031168, Int.negSucc 9352355846, Int.negSucc 499873036, Int.negSucc 1161677579
],
  [
    Int.negSucc 1708057092911373927, Int.ofNat 3350319278732911330, Int.negSucc 3104659914145221713, Int.ofNat 2589349921347665169, Int.negSucc 1791915635116746256, Int.ofNat 858158928633602974, Int.negSucc 59633689488299483, Int.negSucc 341590500429385254,
    Int.ofNat 241498712991876447, Int.ofNat 244527155387079409, Int.negSucc 846507876965091333, Int.ofNat 1284695322693245293, Int.negSucc 1401974925790636752, Int.ofNat 1211133557726463090, Int.negSucc 847231459469285694, Int.ofNat 472445411743776898,
    Int.negSucc 196308193859810445, Int.ofNat 48057321108984914, Int.ofNat 2585401768445919, Int.negSucc 5221652271428503, Int.negSucc 2304277741638398, Int.ofNat 4096633143662909, Int.negSucc 320745462149906, Int.negSucc 3532512455613630,
    Int.ofNat 3996855671224372, Int.negSucc 1467873429640916, Int.negSucc 1515786992106740, Int.ofNat 2758658550114185, Int.negSucc 1825393942265146, Int.negSucc 103999131710335, Int.ofNat 1431508382840742, Int.negSucc 1372161922225089,
    Int.ofNat 342614930226324, Int.ofNat 622763271378475, Int.negSucc 811949956252692, Int.ofNat 313563161950864, Int.ofNat 264184285623194, Int.negSucc 429063517564556, Int.ofNat 181925732036456, Int.ofNat 129277412955031,
    Int.negSucc 215833610316649, Int.ofNat 80523614402983, Int.ofNat 77082741622007, Int.negSucc 104818096893349, Int.ofNat 24061417886926, Int.ofNat 49717621881406, Int.negSucc 48127245531057, Int.negSucc 1024250511395,
    Int.ofNat 31671501161341, Int.negSucc 18671934051446, Int.negSucc 9194289593057, Int.ofNat 17807046948910, Int.negSucc 4738153880606, Int.negSucc 9275366213745, Int.ofNat 8918485399892, Int.ofNat 1369852251656,
    Int.negSucc 7152194152761, Int.ofNat 2898320979799, Int.ofNat 3442369516466, Int.negSucc 3680258062502, Int.negSucc 310529205279, Int.ofNat 2472833662026, Int.negSucc 1259666512387, Int.negSucc 731514933889,
    Int.ofNat 1364685978187, Int.negSucc 431102075881, Int.negSucc 659276196370, Int.ofNat 661171570941, Int.negSucc 86018521774, Int.negSucc 19609193370, Int.ofNat 276012938209, Int.negSucc 225194567161,
    Int.negSucc 4713163081, Int.negSucc 87603969901, Int.negSucc 60290266263, Int.negSucc 15910310423, Int.negSucc 20449702995, Int.negSucc 1670423260, Int.negSucc 3290568826, Int.negSucc 109539969
],
  [
    Int.ofNat 1137619235064467662, Int.negSucc 2171333206179630764, Int.ofNat 1853475812540387759, Int.negSucc 1330182422293141333, Int.ofNat 677603676737611718, Int.negSucc 59633689488299483, Int.negSucc 322187514148211806, Int.ofNat 329002037290642184,
    Int.ofNat 30333948822780036, Int.negSucc 591048494893689751, Int.ofNat 1111568924259365614, Int.negSucc 1391858328328710935, Int.ofNat 1359935836212727393, Int.negSucc 1081755322998005047, Int.ofNat 701493992303933405, Int.negSucc 358421484538320547,
    Int.ofNat 129591806450484715, Int.negSucc 20308894049368603, Int.negSucc 8572234881596101, Int.ofNat 3911399958109222, Int.ofNat 3540632945592042, Int.negSucc 3713312206656472, Int.negSucc 650211578912094, Int.ofNat 3991353331533080,
    Int.negSucc 3706259868334687, Int.ofNat 850531479409491, Int.ofNat 1938409424116859, Int.negSucc 2759275583665946, Int.ofNat 1529677006631680, Int.ofNat 407039037634833, Int.negSucc 1532551410808609, Int.ofNat 1264720850824451,
    Int.negSucc 170718506031343, Int.negSucc 712559964490517, Int.ofNat 780952658630420, Int.negSucc 227825044093511, Int.negSucc 318321259852632, Int.ofNat 420172915352739, Int.negSucc 140937252625114, Int.negSucc 156126552178519,
    Int.ofNat 211338730880967, Int.negSucc 60799700238480, Int.negSucc 88531096945605, Int.ofNat 100996938756132, Int.negSucc 14592298142512, Int.negSucc 53712005927160, Int.ofNat 44956698075718, Int.ofNat 5406968148132,
    Int.negSucc 32414030438002, Int.ofNat 16447215240636, Int.ofNat 10946448460620, Int.negSucc 17416621621756, Int.ofNat 3507358311033, Int.ofNat 9764546054157, Int.negSucc 8463594859312, Int.negSucc 1964866442725,
    Int.ofNat 7192552466076, Int.negSucc 2581161536021, Int.negSucc 3628021993036, Int.ofNat 3747375049588, Int.ofNat 487382711951, Int.negSucc 2784025919546, Int.ofNat 1156331059953, Int.ofNat 1136654764186,
    Int.negSucc 1249291389280, Int.ofNat 137381542005, Int.ofNat 499308947141, Int.negSucc 574021198048, Int.ofNat 325413088843, Int.ofNat 273139097940, Int.negSucc 219087598705, Int.ofNat 117480640545,
    Int.negSucc 153332894063, Int.negSucc 62870335545, Int.negSucc 37682446865, Int.negSucc 38103146594, Int.negSucc 4987196486, Int.negSucc 8238126354, Int.negSucc 399816415, Int.negSucc 973038335
],
  [
    Int.negSucc 451889836489473996, Int.ofNat 819743333201625943, Int.negSucc 581207562485753423, Int.ofNat 237605649742113086, Int.ofNat 113907464090516519, Int.negSucc 341590500429385254, Int.ofNat 329002037290642184, Int.negSucc 39429246454249389,
    Int.negSucc 448539186146372504, Int.ofNat 965350472344803128, Int.negSucc 1326993777026104043, Int.ofNat 1420168183758715355, Int.negSucc 1246923423125283808, Int.ofNat 907237322076250480, Int.negSucc 537231242986563766, Int.ofNat 243684537402397422,
    Int.negSucc 69515972426453466, Int.negSucc 706458184690667, Int.ofNat 10658833104271861, Int.negSucc 1396536115474352, Int.negSucc 4591691391068106, Int.ofNat 2899248993804584, Int.ofNat 1780526957356335, Int.negSucc 4329742444158654,
    Int.ofNat 3211650208193474, Int.negSucc 113152799452545, Int.negSucc 2348819391277995, Int.ofNat 2667829124006367, Int.negSucc 1146897951986407, Int.negSucc 737563631870395, Int.ofNat 1603044745478666, Int.negSucc 1108581360010134,
    Int.negSucc 28125222645232, Int.ofNat 795794392226068, Int.negSucc 726408499712044, Int.ofNat 125116204496627, Int.ofNat 372183945530902, Int.negSucc 400298543419553, Int.ofNat 90931079268363, Int.ofNat 183473718109813,
    Int.negSucc 201534582525644, Int.ofNat 36640224964948, Int.ofNat 100196547192666, Int.negSucc 94501055199894, Int.ofNat 2964743611931, Int.ofNat 57657488043837, Int.negSucc 40416074999497, Int.negSucc 10901364789742,
    Int.ofNat 33051532047904, Int.negSucc 13362487655696, Int.negSucc 13257950016544, Int.ofNat 16931859872488, Int.negSucc 1601865302616, Int.negSucc 10630568459444, Int.ofNat 7615217344683, Int.ofNat 3077795596244,
    Int.negSucc 7218225769900, Int.ofNat 1759313141998, Int.ofNat 4097045714977, Int.negSucc 3261742329791, Int.negSucc 963669302193, Int.ofNat 2538631860190, Int.negSucc 880245801058, Int.negSucc 960621833816,
    Int.ofNat 1271004113607, Int.negSucc 269692814058, Int.negSucc 723949172739, Int.ofNat 645598807511, Int.negSucc 11269083892, Int.negSucc 66957079244, Int.ofNat 262670784718, Int.negSucc 219637831557,
    Int.negSucc 19742411088, Int.negSucc 78098453693, Int.negSucc 58282115807, Int.negSucc 13294690392, Int.negSucc 18091938239, Int.negSucc 1312965073, Int.negSucc 2731715902, Int.negSucc 80721959
]
]

private def bx_LHB_3_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 24358961993840652, Int.ofNat 86671567272731218, Int.negSucc 184006079567907241, Int.ofNat 291752639718155199, Int.negSucc 335989586062510378, Int.ofNat 241498712991876447, Int.ofNat 30333948822780036, Int.negSucc 448539186146372504,
    Int.ofNat 909516202771950989, Int.negSucc 1274290954466814281, Int.ofNat 1429941322249104173, Int.negSucc 1340904466755461695, Int.ofNat 1060726166897956216, Int.negSucc 699613379846386562, Int.ofNat 369717599967006877, Int.negSucc 140154358276935740,
    Int.ofNat 22670745881133676, Int.ofNat 12704261169165355, Int.negSucc 8840598521345311, Int.negSucc 1707214329647607, Int.ofNat 5044157733839670, Int.negSucc 1589239423848325, Int.negSucc 2950345218264034, Int.ofNat 4426912581787862,
    Int.negSucc 2476421221962071, Int.negSucc 706400008442519, Int.ofNat 2687135326586566, Int.negSucc 2447666321627386, Int.ofNat 678328817662489, Int.ofNat 1070818309436747, Int.negSucc 1619122214041214, Int.ofNat 896392148344861,
    Int.ofNat 245863689770325, Int.negSucc 860680659625902, Int.ofNat 642871855274358, Int.negSucc 8106555044922, Int.negSucc 420485238614111, Int.ofNat 366962913627394, Int.negSucc 33400257080230, Int.negSucc 208620388910777,
    Int.ofNat 185642869580615, Int.negSucc 9284629310964, Int.negSucc 110387976973078, Int.ofNat 85168505615082, Int.ofNat 9614742828081, Int.negSucc 60460133266716, Int.ofNat 34523829166260, Int.ofNat 16348952176469,
    Int.negSucc 32772944189287, Int.ofNat 9831574945714, Int.ofNat 15187657114566, Int.negSucc 15816766857099, Int.negSucc 202968579803, Int.ofNat 10981896592480, Int.negSucc 6686584703945, Int.negSucc 3852759202763,
    Int.ofNat 7027742159295, Int.negSucc 1191566792264, Int.negSucc 4234011446527, Int.ofNat 3146951233992, Int.ofNat 1164093034116, Int.negSucc 2774452730891, Int.ofNat 761254029985, Int.ofNat 1375682532483,
    Int.negSucc 1173721027744, Int.negSucc 77459581139, Int.ofNat 596385331247, Int.negSucc 499562084288, Int.ofNat 252061747559, Int.ofNat 300930099104, Int.negSucc 234355673936, Int.ofNat 89637086029,
    Int.negSucc 139572121215, Int.negSucc 66565923669, Int.negSucc 31552361147, Int.negSucc 34352063355, Int.negSucc 3883616522, Int.negSucc 6841742505, Int.negSucc 289230495, Int.negSucc 752463731
],
  [
    Int.ofNat 133391150167572498, Int.negSucc 262561911440181540, Int.ofNat 239116727295942497, Int.negSucc 167683700910161946, Int.ofNat 13399610637959015, Int.ofNat 244527155387079409, Int.negSucc 591048494893689751, Int.ofNat 965350472344803128,
    Int.negSucc 1274290954466814281, Int.ofNat 1427950578546717069, Int.negSucc 1380284586857021974, Int.ofNat 1151648070776062296, Int.negSucc 819396031852567053, Int.ofNat 482001280887973963, Int.negSucc 217540373518306153, Int.ofNat 58592881889931715,
    Int.ofNat 6913337296597081, Int.negSucc 15535326138798426, Int.ofNat 4253732882577211, Int.ofNat 4449677044603534, Int.negSucc 4544501428748393, Int.negSucc 146275940330160, Int.ofNat 3968218595769494, Int.negSucc 4164899315010146,
    Int.ofNat 1500546011450014, Int.ofNat 1539185296083019, Int.negSucc 2884593641488723, Int.ofNat 2072627195436270, Int.negSucc 141616628825226, Int.negSucc 1371343226823141, Int.ofNat 1556531102520829, Int.negSucc 627294675155543,
    Int.negSucc 467393424637923, Int.ofNat 892038795984622, Int.negSucc 525802828045931, Int.negSucc 117936845535023, Int.ofNat 455532716346973, Int.negSucc 316604493358174, Int.negSucc 30244352844935, Int.ofNat 228405641527422,
    Int.negSucc 161667430605681, Int.negSucc 21121891435772, Int.ofNat 118187620511913, Int.negSucc 72174967795027, Int.negSucc 23513190730213, Int.ofNat 62085770059514, Int.negSucc 27057973183291, Int.negSucc 22356134722601,
    Int.ofNat 31965302509445, Int.negSucc 5532185402006, Int.negSucc 17361684704995, Int.ofNat 14517644077293, Int.ofNat 2521005997318, Int.negSucc 11609227497051, Int.ofNat 5417490560203, Int.ofNat 5072606776352,
    Int.negSucc 6838055425543, Int.ofNat 178716144689, Int.ofNat 4695461994461, Int.negSucc 2529795959534, Int.negSucc 1753189830844, Int.ofNat 2485800515386, Int.negSucc 344744476751, Int.negSucc 1206332952258,
    Int.ofNat 1089361349404, Int.negSucc 51833569874, Int.negSucc 775113112514, Int.ofNat 604485543787, Int.ofNat 82906467094, Int.negSucc 123353302026, Int.ofNat 238523011795, Int.negSucc 208957994631,
    Int.negSucc 37098301055, Int.negSucc 66260671768, Int.negSucc 54799536314, Int.negSucc 10343357632, Int.negSucc 15196114992, Int.negSucc 939522368, Int.negSucc 2107174489, Int.negSucc 52809432
],
  [
    Int.ofNat 68281667693258270, Int.negSucc 162318590080091281, Int.ofNat 242945867817180933, Int.negSucc 385398710255795247, Int.ofNat 591484840606282672, Int.negSucc 846507876965091333, Int.ofNat 1111568924259365614, Int.negSucc 1326993777026104043,
    Int.ofNat 1429941322249104173, Int.negSucc 1380284586857021974, Int.ofNat 1181269065255514877, Int.negSucc 881995649024544033, Int.ofNat 558491074481889967, Int.negSucc 282944077922667477, Int.ofNat 97526486325408289, Int.negSucc 5482131787993799,
    Int.negSucc 19026371135027029, Int.ofNat 11296235302919541, Int.ofNat 1151903070355668, Int.negSucc 5874799003433420, Int.ofNat 2975978890619507, Int.ofNat 2059069158087912, Int.negSucc 4594327507905846, Int.ofNat 3461301570532413,
    Int.negSucc 337389492802134, Int.negSucc 2285050283500465, Int.ofNat 2871788291747307, Int.negSucc 1533340650739554, Int.negSucc 428661675206606, Int.ofNat 1597829674337247, Int.negSucc 1395907648540935, Int.ofNat 308801156589094,
    Int.ofNat 673176228528497, Int.negSucc 876610496918995, Int.ofNat 375525361930923, Int.ofNat 244236870656110, Int.negSucc 470152150569899, Int.ofNat 248800923823956, Int.ofNat 95681090655831, Int.negSucc 238948791470949,
    Int.ofNat 129499174663896, Int.ofNat 52146967275824, Int.negSucc 121327921907204, Int.ofNat 55510196285335, Int.ofNat 37077166480146, Int.negSucc 61169089757332, Int.ofNat 18002586926281, Int.ofNat 27651281564440,
    Int.negSucc 29618453691675, Int.ofNat 771516069593, Int.ofNat 18796626420840, Int.negSucc 12308056733161, Int.negSucc 4724927121516, Int.ofNat 11473752461649, Int.negSucc 3906278991711, Int.negSucc 5858212182249,
    Int.ofNat 6241224022063, Int.ofNat 629514905631, Int.negSucc 4654297807528, Int.ofNat 2163258582674, Int.ofNat 1916432505354, Int.negSucc 2566649317992, Int.ofNat 225299171778, Int.ofNat 1580554793362,
    Int.negSucc 1011369552096, Int.negSucc 335617583559, Int.ofNat 685883392201, Int.negSucc 384305722848, Int.ofNat 155730135613, Int.ofNat 321227909282, Int.negSucc 245361991557, Int.ofNat 54699173132,
    Int.negSucc 121734955857, Int.negSucc 68748267742, Int.negSucc 24751606725, Int.negSucc 29599652796, Int.negSucc 2770004452, Int.negSucc 5311866343, Int.negSucc 186917463, Int.negSucc 532022918
],
  [
    Int.negSucc 387846249018658552, Int.ofNat 801263412866462380, Int.negSucc 876283873582577329, Int.ofNat 994112875053510515, Int.negSucc 1139373306135281199, Int.ofNat 1284695322693245293, Int.negSucc 1391858328328710935, Int.ofNat 1420168183758715355,
    Int.negSucc 1340904466755461695, Int.ofNat 1151648070776062296, Int.negSucc 881995649024544033, Int.ofNat 585486260981857832, Int.negSucc 320186389267669924, Int.ofNat 127413136152218826, Int.negSucc 19353269136396383, Int.negSucc 19109023083691829,
    Int.ofNat 17399816728417920, Int.negSucc 3665753076808604, Int.negSucc 5285730620952212, Int.ofNat 5409716950005555, Int.negSucc 577567347987726, Int.negSucc 3751183749151757, Int.ofNat 4605596965062449, Int.negSucc 2314056699747662,
    Int.negSucc 893767261063685, Int.ofNat 2822856409902796, Int.negSucc 2595474551965296, Int.ofNat 850238318786672, Int.ofNat 976658487273631, Int.negSucc 1704876321076358, Int.ofNat 1126854929938112, Int.ofNat 40151736802338,
    Int.negSucc 837834566359201, Int.ofNat 801841563682326, Int.negSucc 196141837582664, Int.negSucc 359558991963829, Int.ofNat 456800508893597, Int.negSucc 163676590324192, Int.negSucc 158599541080437, Int.ofNat 237076945119234,
    Int.negSucc 88893490918987, Int.negSucc 82299232062870, Int.ofNat 118988389323701, Int.negSucc 35336575146806, Int.negSucc 50031210285365, Int.ofNat 57846974603099, Int.negSucc 7749196808992, Int.negSucc 32488271024294,
    Int.ofNat 26365351364685, Int.ofNat 4348443192384, Int.negSucc 19977599265546, Int.ofNat 9905574755262, Int.ofNat 7094430842474, Int.negSucc 11454765585767, Int.ofNat 2207867477999, Int.ofNat 6917607324311,
    Int.negSucc 5679532731278, Int.negSucc 1732778913133, Int.ofNat 4959900559468, Int.negSucc 1416112855656, Int.negSucc 2541507814289, Int.ofNat 2208565542669, Int.ofNat 324159412176, Int.negSucc 1402629575095,
    Int.ofNat 789959415510, Int.ofNat 209282267709, Int.negSucc 782490103316, Int.ofNat 525358192058, Int.ofNat 186661412995, Int.negSucc 181482595819, Int.ofNat 200447478059, Int.negSucc 191545736081,
    Int.negSucc 54243778954, Int.negSucc 52975281476, Int.negSucc 49509182943, Int.negSucc 7412477329, Int.negSucc 12000353617, Int.negSucc 604056526, Int.negSucc 1494374050, Int.negSucc 30144483
],
  [
    Int.ofNat 628047031750038807, Int.negSucc 1268823721077953754, Int.ofNat 1303617909845945675, Int.negSucc 1350059962949042770, Int.ofNat 1390586571615553312, Int.negSucc 1401974925790636752, Int.ofNat 1359935836212727393, Int.negSucc 1246923423125283808,
    Int.ofNat 1060726166897956216, Int.negSucc 819396031852567053, Int.ofNat 558491074481889967, Int.negSucc 320186389267669924, Int.ofNat 138590710054720878, Int.negSucc 28392976273128327, Int.negSucc 17598067359950083, Int.ofNat 21470131179536689,
    Int.negSucc 8409123005294811, Int.negSucc 3382648276084661, Int.ofNat 6698023642297655, Int.negSucc 3149020266453981, Int.negSucc 2062516493917014, Int.ofNat 4774059988733242, Int.negSucc 3875763983203798, Int.ofNat 831170853689479,
    Int.ofNat 2017029015787659, Int.negSucc 3033801491497174, Int.ofNat 2037219099352024, Int.negSucc 78027190308879, Int.negSucc 1432456712295654, Int.ofNat 1654800738796188, Int.negSucc 756064027318746, Int.negSucc 388346729193823,
    Int.ofNat 935007106518493, Int.negSucc 662712920660149, Int.negSucc 221876660480, Int.ofNat 449447322405792, Int.negSucc 410299194513343, Int.ofNat 65844152210054, Int.ofNat 211688693021034, Int.negSucc 219288110656181,
    Int.ofNat 41670725938817, Int.ofNat 107920154658009, Int.negSucc 109028178429187, Int.ofNat 12272624292318, Int.ofNat 60373053917622, Int.negSucc 50833486463107, Int.negSucc 3599319636791, Int.ofNat 35635537519981,
    Int.negSucc 21176706683686, Int.negSucc 9632003459642, Int.ofNat 20019195364673, Int.negSucc 6468991415745, Int.negSucc 9243460655196, Int.ofNat 10459560065249, Int.negSucc 163758584102, Int.negSucc 7435692224104,
    Int.ofNat 4542041011137, Int.ofNat 2682738874021, Int.negSucc 4594240451799, Int.ofNat 764690919770, Int.ofNat 2580956878380, Int.negSucc 2049889654203, Int.negSucc 415396736211, Int.ofNat 1661884952674,
    Int.negSucc 734322204114, Int.negSucc 601724425207, Int.ofNat 738562712926, Int.negSucc 225191294797, Int.ofNat 41388243457, Int.ofNat 323425687771, Int.negSucc 246943342169, Int.ofNat 15239964299,
    Int.negSucc 100564469737, Int.negSucc 68034835466, Int.negSucc 17978757460, Int.negSucc 24098357828, Int.negSucc 1784575125, Int.negSucc 3811012119, Int.negSucc 105981150, Int.negSucc 339227850
],
  [
    Int.negSucc 686630212034105185, Int.ofNat 1371549569016879111, Int.negSucc 1363701324809111426, Int.ofNat 1341987522131941062, Int.negSucc 1295118194660063146, Int.ofNat 1211133557726463090, Int.negSucc 1081755322998005047, Int.ofNat 907237322076250480,
    Int.negSucc 699613379846386562, Int.ofNat 482001280887973963, Int.negSucc 282944077922667477, Int.ofNat 127413136152218826, Int.negSucc 28392976273128327, Int.negSucc 16761119922862061, Int.ofNat 23386537251602202, Int.negSucc 11757867599967612,
    Int.negSucc 1239767863298093, Int.ofNat 6998115145021372, Int.negSucc 5129978614531758, Int.negSucc 123255767603709, Int.ofNat 4176280805124607, Int.negSucc 4787325171601348, Int.ofNat 2454930164129487, Int.ofNat 760443995378315,
    Int.negSucc 2826253433657012, Int.ofNat 2832547650013691, Int.negSucc 1231271028339929, Int.negSucc 691839819723407, Int.ofNat 1719299028318661, Int.negSucc 1424989692810051, Int.ofNat 309595942742107, Int.ofNat 694759917642560,
    Int.negSucc 940721888159074, Int.ofNat 461758297071791, Int.ofNat 196385307028844, Int.negSucc 500156929513383, Int.ofNat 328932785495017, Int.ofNat 38049211038308, Int.negSucc 248641308301354, Int.ofNat 184763724478552,
    Int.ofNat 9268988675269, Int.negSucc 126406228463262, Int.ofNat 91660523504932, Int.ofNat 11938187368582, Int.negSucc 67241967764117, Int.ofNat 40787674988589, Int.ofNat 14807939882247, Int.negSucc 36976114525629,
    Int.ofNat 15048466119779, Int.ofNat 14437235530758, Int.negSucc 19218476375010, Int.ofNat 3020243927058, Int.ofNat 11001019645781, Int.negSucc 9398983984764, Int.negSucc 1768855252967, Int.ofNat 7944327235999,
    Int.negSucc 3511297495966, Int.negSucc 3656206589541, Int.ofNat 4563063051692, Int.ofNat 43249313194, Int.negSucc 3104423929083, Int.ofNat 1619118929962, Int.ofNat 1042567400604, Int.negSucc 1463377283267,
    Int.ofNat 365532657157, Int.ofNat 481199483163, Int.negSucc 714029534150, Int.ofNat 400491122899, Int.ofNat 283476174625, Int.negSucc 231627219406, Int.ofNat 147615639750, Int.negSucc 166805644966,
    Int.negSucc 68122912248, Int.negSucc 39399547951, Int.negSucc 42384348731, Int.negSucc 4821408155, Int.negSucc 8797088505, Int.negSucc 342457465, Int.negSucc 960253393, Int.negSucc 14630523
],
  [
    Int.ofNat 577595481802804112, Int.negSucc 1144555430709667475, Int.ofNat 1111464605093848355, Int.negSucc 1052866398969833556, Int.ofNat 965311187297749902, Int.negSucc 847231459469285694, Int.ofNat 701493992303933405, Int.negSucc 537231242986563766,
    Int.ofNat 369717599967006877, Int.negSucc 217540373518306153, Int.ofNat 97526486325408289, Int.negSucc 19353269136396383, Int.negSucc 17598067359950083, Int.ofNat 23386537251602202, Int.negSucc 12952190202976666, Int.ofNat 127333413289766,
    Int.ofNat 6830112975008738, Int.negSucc 6357515321145699, Int.ofNat 1554811316512873, Int.ofNat 3218420389100374, Int.negSucc 5094161606515479, Int.ofNat 3708461972879120, Int.negSucc 597536748170361, Int.negSucc 2153845962450715,
    Int.ofNat 3139418495381821, Int.negSucc 2204410640732291, Int.ofNat 275025364483475, Int.ofNat 1342617651785997, Int.negSucc 1772847724800168, Int.ofNat 1022864872848078, Int.ofNat 162494137210718, Int.negSucc 912673561507221,
    Int.ofNat 840350198161618, Int.negSucc 214761601343696, Int.negSucc 368012992707752, Int.ofNat 498679242978942, Int.negSucc 215946977091899, Int.negSucc 137087286150833, Int.ofNat 261880500250591, Int.negSucc 133318011663973,
    Int.negSucc 59459508767271, Int.ofNat 134044299847902, Int.negSucc 66207287814569, Int.negSucc 35767663765766, Int.ofNat 68896766168988, Int.negSucc 27130179809713, Int.negSucc 25576042760375, Int.ofNat 35702066053767,
    Int.negSucc 7252257710081, Int.negSucc 18723233101117, Int.ofNat 17050777547711, Int.ofNat 1234017373868, Int.negSucc 12348267633152, Int.ofNat 7327326599518, Int.ofNat 4011483006081, Int.negSucc 7847542208813,
    Int.ofNat 1849059944493, Int.ofNat 4524259700680, Int.negSucc 3765052059807, Int.negSucc 924755364129, Int.ofNat 2922395295347, Int.negSucc 1166104616729, Int.negSucc 1061726587372, Int.ofNat 1522179370693,
    Int.negSucc 339330048433, Int.negSucc 817636863468, Int.ofNat 722665611662, Int.negSucc 31645411004, Int.negSucc 79457910219, Int.ofNat 297828775403, Int.negSucc 234905049773, Int.negSucc 24261460714,
    Int.negSucc 77560591109, Int.negSucc 63451255662, Int.negSucc 11904219388, Int.negSucc 18276566056, Int.negSucc 1018438823, Int.negSucc 2487910087, Int.negSucc 51343326, Int.negSucc 191350356
],
  [
    Int.negSucc 385953392539007212, Int.ofNat 759380549852240924, Int.negSucc 721878102630273995, Int.ofNat 659938239083481616, Int.negSucc 575395906408145630, Int.ofNat 472445411743776898, Int.negSucc 358421484538320547, Int.ofNat 243684537402397422,
    Int.negSucc 140154358276935740, Int.ofNat 58592881889931715, Int.negSucc 5482131787993799, Int.negSucc 19109023083691829, Int.ofNat 21470131179536689, Int.negSucc 11757867599967612, Int.ofNat 127333413289766, Int.ofNat 6705615366152098,
    Int.negSucc 6914010505929126, Int.ofNat 2653749073318895, Int.ofNat 2317971382326298, Int.negSucc 5022498974045654, Int.ofNat 4519309913769730, Int.negSucc 1789575266037936, Int.negSucc 1275629431080408, Int.ofNat 3035112404497034,
    Int.negSucc 2855749495987931, Int.ofNat 1228487496710617, Int.ofNat 678667283016071, Int.negSucc 1753699940092703, Int.ofNat 1559422638849701, Int.negSucc 490686724942726, Int.negSucc 593655326623699, Int.ofNat 1000888461297805,
    Int.negSucc 635385405587531, Int.negSucc 50880632387942, Int.ofNat 490155066455813, Int.negSucc 439330523267041, Int.ofNat 81690246388993, Int.ofNat 218848797059791, Int.negSucc 247252628227248, Int.ofNat 69410900728550,
    Int.ofNat 102845797704426, Int.negSucc 128710348137949, Int.ofNat 35056535633709, Int.ofNat 55925553781834, Int.negSucc 64493677414464, Int.ofNat 11396134432787, Int.ofNat 33930797318959, Int.negSucc 31517965787244,
    Int.negSucc 825579467062, Int.ofNat 21380959890127, Int.negSucc 13630446242014, Int.negSucc 5050082201022, Int.ofNat 12641525975763, Int.negSucc 5077540419684, Int.negSucc 5703080499572, Int.ofNat 7393892274868,
    Int.negSucc 418347018592, Int.negSucc 5035111292352, Int.ofNat 3247783553290, Int.ofNat 1630101227976, Int.negSucc 3160738754690, Int.ofNat 704730301141, Int.ofNat 1649599268732, Int.negSucc 1302844719059,
    Int.negSucc 146302144065, Int.ofNat 709937009953, Int.negSucc 547304074537, Int.ofNat 232883222805, Int.ofNat 351309095356, Int.negSucc 263167218736, Int.ofNat 83197592526, Int.negSucc 135779977061,
    Int.negSucc 75743150155, Int.negSucc 26807915018, Int.negSucc 33837785833, Int.negSucc 2789395783, Int.negSucc 5888651879, Int.negSucc 166621920, Int.negSucc 548050365, Int.negSucc 5803001
]
]

private def bx_LHB_3_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 201917750787856321, Int.negSucc 394125193993561031, Int.ofNat 365647274328153547, Int.negSucc 320455417859191734, Int.ofNat 262213084773857210, Int.negSucc 196308193859810445, Int.ofNat 129591806450484715, Int.negSucc 69515972426453466,
    Int.ofNat 22670745881133676, Int.ofNat 6913337296597081, Int.negSucc 19026371135027029, Int.ofNat 17399816728417920, Int.negSucc 8409123005294811, Int.negSucc 1239767863298093, Int.ofNat 6830112975008738, Int.negSucc 6914010505929126,
    Int.ofNat 3031488325477610, Int.ofNat 1788351050844381, Int.negSucc 4842062056290918, Int.ofNat 4956319229713609, Int.negSucc 2669468825509691, Int.negSucc 430780416299549, Int.ofNat 2692023027194392, Int.negSucc 3184359048259969,
    Int.ofNat 2010277928015310, Int.negSucc 83760573329889, Int.negSucc 1445467387518440, Int.ofNat 1831926182804680, Int.negSucc 1096233502398394, Int.negSucc 90796143776094, Int.ofNat 908281730330984, Int.negSucc 932865535199398,
    Int.ofNat 347333435496424, Int.ofNat 296847704130551, Int.negSucc 539387944566178, Int.ofNat 323622891521734, Int.ofNat 58294406377614, Int.negSucc 270442505589850, Int.ofNat 202891856961943, Int.ofNat 1335229078978,
    Int.negSucc 133754977092209, Int.ofNat 109243350309835, Int.negSucc 265894271789, Int.negSucc 70494482270943, Int.ofNat 53716282299994, Int.ofNat 5677978434761, Int.negSucc 39569771092994, Int.ofNat 24609605377377,
    Int.ofNat 9278656564097, Int.negSucc 22643090277123, Int.ofNat 9121464920366, Int.ofNat 8961068026156, Int.negSucc 12356188273150, Int.ofNat 2135456842347, Int.ofNat 7475769865679, Int.negSucc 6406251259455,
    Int.negSucc 1480137439583, Int.ofNat 5489030903807, Int.negSucc 2041290201101, Int.negSucc 2554040696666, Int.ofNat 2691052563638, Int.ofNat 16765389030, Int.negSucc 1547430221292, Int.ofNat 1094583796218,
    Int.ofNat 132415669303, Int.negSucc 910175770500, Int.ofNat 614244296401, Int.ofNat 169536641956, Int.negSucc 188880801735, Int.ofNat 239543666092, Int.negSucc 207607783700, Int.negSucc 57840490858,
    Int.negSucc 54858078184, Int.negSucc 54840564363, Int.negSucc 7035600624, Int.negSucc 12686739265, Int.negSucc 500786086, Int.negSucc 1447533169, Int.negSucc 20416611, Int.negSucc 92922489
],
  [
    Int.negSucc 76936870954214741, Int.ofNat 148368913891295392, Int.negSucc 132519893555319615, Int.ofNat 108289228127234490, Int.negSucc 78807010410620475, Int.ofNat 48057321108984914, Int.negSucc 20308894049368603, Int.negSucc 706458184690667,
    Int.ofNat 12704261169165355, Int.negSucc 15535326138798426, Int.ofNat 11296235302919541, Int.negSucc 3665753076808604, Int.negSucc 3382648276084661, Int.ofNat 6998115145021372, Int.negSucc 6357515321145699, Int.ofNat 2653749073318895,
    Int.ofNat 1788351050844381, Int.negSucc 4756651285992660, Int.ofNat 5133943096876724, Int.negSucc 3192946779703568, Int.ofNat 209630196959202, Int.ofNat 2295370907450888, Int.negSucc 3278232072506168, Int.ofNat 2560854944198543,
    Int.negSucc 788683846034544, Int.negSucc 983189505230983, Int.ofNat 1857551440637345, Int.negSucc 1546746526688232, Int.ofNat 460724166517830, Int.ofNat 615252713804516, Int.negSucc 1042759002049461, Int.ofNat 711366760738032,
    Int.negSucc 20528785922557, Int.negSucc 480806149994052, Int.ofNat 502755154639899, Int.negSucc 166104305692736, Int.negSucc 182338818993932, Int.ofNat 281377424339501, Int.negSucc 132819897840373, Int.negSucc 68700620934692,
    Int.ofNat 146009046196769, Int.negSucc 76617047525102, Int.negSucc 33415019635159, Int.ofNat 76011945064358, Int.negSucc 36794600794207, Int.negSucc 21772240106942, Int.ofNat 40515711038129, Int.negSucc 14888713818873,
    Int.negSucc 16576478018562, Int.ofNat 21329632006460, Int.negSucc 3517115584965, Int.negSucc 11788169477419, Int.ofNat 10541337919207, Int.ofNat 909465810905, Int.negSucc 8233956974180, Int.ofNat 4788537422428,
    Int.ofNat 2980305028053, Int.negSucc 5192627856988, Int.ofNat 1029005180745, Int.ofNat 2913448418414, Int.negSucc 2475190465171, Int.negSucc 407002888348, Int.ofNat 1927745954458, Int.negSucc 876217191288,
    Int.negSucc 647492035745, Int.ofNat 828540979700, Int.negSucc 285555610911, Int.ofNat 41092154593, Int.ofNat 367781336329, Int.negSucc 267509707308, Int.ofNat 15224070938, Int.negSucc 101357508212,
    Int.negSucc 75076499822, Int.negSucc 16326276101, Int.negSucc 24723445271, Int.negSucc 1395302015, Int.negSucc 3522503227, Int.negSucc 66804886, Int.negSucc 270181507, Int.negSucc 1761998
],
  [
    Int.ofNat 16648936670230440, Int.negSucc 31109771990693305, Int.ofNat 24969945333635879, Int.negSucc 16082413372563271, Int.ofNat 6227479946296514, Int.ofNat 2585401768445919, Int.negSucc 8572234881596101, Int.ofNat 10658833104271861,
    Int.negSucc 8840598521345311, Int.ofNat 4253732882577211, Int.ofNat 1151903070355668, Int.negSucc 5285730620952212, Int.ofNat 6698023642297655, Int.negSucc 5129978614531758, Int.ofNat 1554811316512873, Int.ofNat 2317971382326298,
    Int.negSucc 4842062056290918, Int.ofNat 5133943096876724, Int.negSucc 3365230022573442, Int.ofNat 550355056103195, Int.ofNat 1995601208571597, Int.negSucc 3254287967771516, Int.ofNat 2897169782863034, Int.negSucc 1344258185215726,
    Int.negSucc 500086890330603, Int.ofNat 1715679421606995, Int.negSucc 1813946978471257, Int.ofNat 952442343544244, Int.ofNat 216408893615059, Int.negSucc 972148346039679, Int.ofNat 962746356926643, Int.negSucc 372287674742709,
    Int.negSucc 286008423329996, Int.ofNat 566418218965756, Int.negSucc 382037022415520, Int.negSucc 9137038528983, Int.ofNat 269605223337282, Int.negSucc 247690568843620, Int.ofNat 46277994602436, Int.ofNat 122876050838758,
    Int.negSucc 137119458393133, Int.ofNat 34848005940499, Int.ofNat 61512507490611, Int.negSucc 71830595752428, Int.ofNat 15936028938356, Int.ofNat 34884096238089, Int.negSucc 37025859203924, Int.ofNat 3959239122828,
    Int.ofNat 22105987377236, Int.negSucc 18112291065467, Int.negSucc 2138587584153, Int.ofNat 13647219194213, Int.negSucc 8205038275044, Int.negSucc 3886807557418, Int.ofNat 8696959076714, Int.negSucc 2940024822401,
    Int.negSucc 4510134042263, Int.ofNat 4907064282680, Int.ofNat 334628707206, Int.negSucc 3563724187863, Int.ofNat 1750258026722, Int.ofNat 1243813243681, Int.negSucc 1676085755969, Int.ofNat 399678306798,
    Int.ofNat 585242058472, Int.negSucc 815515474775, Int.ofNat 411416568722, Int.ofNat 335308703196, Int.negSucc 266031267211, Int.ofNat 152681731140, Int.negSucc 167256535348, Int.negSucc 79461754280,
    Int.negSucc 34781259491, Int.negSucc 43114510563, Int.negSucc 3605511983, Int.negSucc 7881192402, Int.negSucc 203622255, Int.negSucc 729488114, Int.negSucc 6240597, Int.negSucc 37315335
],
  [
    Int.ofNat 538004941357833, Int.negSucc 1533790231554641, Int.ofNat 2726334007850691, Int.negSucc 4165564196801698, Int.ofNat 5198157723920885, Int.negSucc 5221652271428503, Int.ofNat 3911399958109222, Int.negSucc 1396536115474352,
    Int.negSucc 1707214329647607, Int.ofNat 4449677044603534, Int.negSucc 5874799003433420, Int.ofNat 5409716950005555, Int.negSucc 3149020266453981, Int.negSucc 123255767603709, Int.ofNat 3218420389100374, Int.negSucc 5022498974045654,
    Int.ofNat 4956319229713609, Int.negSucc 3192946779703568, Int.ofNat 550355056103195, Int.ofNat 1885735439275943, Int.negSucc 3214548524528038, Int.ofNat 3068143971129263, Int.negSucc 1715480432233248, Int.negSucc 97867669605173,
    Int.ofNat 1506269359082497, Int.negSucc 1929168768692253, Int.ofNat 1329156540440056, Int.negSucc 193175945297353, Int.negSucc 776512705357549, Int.ofNat 1078496656549637, Int.negSucc 682842599271279, Int.negSucc 13716660056145,
    Int.ofNat 507493279288454, Int.negSucc 533185385858884, Int.ofNat 198049430083860, Int.ofNat 169025992122990, Int.negSucc 301615584151250, Int.ofNat 172731745495522, Int.ofNat 42711658851279, Int.negSucc 153345599240339,
    Int.ofNat 106396425992552, Int.ofNat 10587230179956, Int.negSucc 79134420360699, Int.ofNat 56933419158763, Int.ofNat 6861409565549, Int.negSucc 42956995363854, Int.ofNat 28414679993028, Int.ofNat 7757525297316,
    Int.negSucc 24853301839173, Int.ofNat 12423461612480, Int.ofNat 7916308108519, Int.negSucc 13929269721263, Int.ofNat 4471867120565, Int.ofNat 6649766798295, Int.negSucc 7918362729174, Int.ofNat 466216038035,
    Int.ofNat 5502583668972, Int.negSucc 3662702778208, Int.negSucc 1599860206664, Int.ofNat 3345335329453, Int.negSucc 1032929235707, Int.negSucc 1418055152093, Int.ofNat 1682674521169, Int.negSucc 230123530019,
    Int.negSucc 989265286812, Int.ofNat 780404690230, Int.ofNat 28305528535, Int.negSucc 140908756552, Int.ofNat 319438902550, Int.negSucc 241742385952, Int.negSucc 44469968170, Int.negSucc 67772227009,
    Int.negSucc 65989688893, Int.negSucc 8639105483, Int.negSucc 16153178691, Int.negSucc 578848480, Int.negSucc 1828678527, Int.negSucc 20663719, Int.negSucc 110449327, Int.negSucc 361657
],
  [
    Int.negSucc 152474514884133, Int.ofNat 246386386872177, Int.negSucc 31907336211157, Int.negSucc 427529837452046, Int.ofNat 1211061591819189, Int.negSucc 2304277741638398, Int.ofNat 3540632945592042, Int.negSucc 4591691391068106,
    Int.ofNat 5044157733839670, Int.negSucc 4544501428748393, Int.ofNat 2975978890619507, Int.negSucc 577567347987726, Int.negSucc 2062516493917014, Int.ofNat 4176280805124607, Int.negSucc 5094161606515479, Int.ofNat 4519309913769730,
    Int.negSucc 2669468825509691, Int.ofNat 209630196959202, Int.ofNat 1995601208571597, Int.negSucc 3214548524528038, Int.ofNat 3118889313832251, Int.negSucc 1897988265219087, Int.ofNat 162887002228748, Int.ofNat 1317187294566846,
    Int.negSucc 1949866927107875, Int.ofNat 1581073679438740, Int.negSucc 545336838298061, Int.negSucc 529324903498515, Int.ofNat 1079329587725518, Int.negSucc 910778276534881, Int.ofNat 271011256409647, Int.ofNat 357273025019708,
    Int.negSucc 594442979275372, Int.ofNat 388253578514626, Int.ofNat 10375218221409, Int.negSucc 280383760542330, Int.ofNat 271561037617229, Int.negSucc 70873876490969, Int.negSucc 116760677765494, Int.ofNat 153901963035788,
    Int.negSucc 59251364418493, Int.negSucc 51129703345154, Int.ofNat 82478640600071, Int.negSucc 33832438343155, Int.negSucc 27198468241865, Int.ofNat 43984365974135, Int.negSucc 16078557191702, Int.negSucc 17574625873167,
    Int.ofNat 23952920501988, Int.negSucc 5405707616361, Int.negSucc 12152625490975, Int.ofNat 12363996081054, Int.negSucc 685774931359, Int.negSucc 8328588069589, Int.ofNat 6521265290696, Int.ofNat 1696302115140,
    Int.negSucc 5911017212060, Int.ofNat 2539582990801, Int.ofNat 2630365328681, Int.negSucc 3381153197216, Int.ofNat 241851040899, Int.ofNat 2089657036807, Int.negSucc 1312042194365, Int.negSucc 406144809894,
    Int.ofNat 885242623859, Int.negSucc 518071697980, Int.ofNat 146189970405, Int.ofNat 417868913738, Int.negSucc 294205369543, Int.ofNat 52474940652, Int.negSucc 120036063635, Int.negSucc 85220552783,
    Int.negSucc 19176685755, Int.negSucc 30143364072, Int.negSucc 1535986536, Int.negSucc 4252319027, Int.negSucc 64076065, Int.negSucc 305509480, Int.negSucc 1295223, Int.negSucc 11620472
],
  [
    Int.negSucc 1947925061677936, Int.ofNat 3927043639587555, Int.negSucc 4012828235391542, Int.ofNat 4120895323400619, Int.negSucc 4185581797010874, Int.ofNat 4096633143662909, Int.negSucc 3713312206656472, Int.ofNat 2899248993804584,
    Int.negSucc 1589239423848325, Int.negSucc 146275940330160, Int.ofNat 2059069158087912, Int.negSucc 3751183749151757, Int.ofNat 4774059988733242, Int.negSucc 4787325171601348, Int.ofNat 3708461972879120, Int.negSucc 1789575266037936,
    Int.negSucc 430780416299549, Int.ofNat 2295370907450888, Int.negSucc 3254287967771516, Int.ofNat 3068143971129263, Int.negSucc 1897988265219087, Int.ofNat 252903674364021, Int.ofNat 1207406440299418, Int.negSucc 1935044999463107,
    Int.ofNat 1726174679809075, Int.negSucc 805544697644402, Int.negSucc 294226984896294, Int.ofNat 1010280666571964, Int.negSucc 1048979400383526, Int.ofNat 521035738400761, Int.ofNat 162524935098447, Int.negSucc 572074231465835,
    Int.ofNat 526856125222778, Int.negSucc 166628902527501, Int.negSucc 195266651714348, Int.ofNat 318275031777744, Int.negSucc 185221204122716, Int.negSucc 37171884441085, Int.ofNat 161014732286415, Int.negSucc 123853643677774,
    Int.ofNat 3880592802081, Int.ofNat 79723817993890, Int.negSucc 70897627502604, Int.ofNat 5920810395071, Int.ofNat 42232684255227, Int.negSucc 38014812674893, Int.ofNat 1649900928983, Int.ofNat 24792196656333,
    Int.negSucc 19782919232171, Int.negSucc 2313495935667, Int.ofNat 15024189587486, Int.negSucc 9432465580237, Int.negSucc 3486819091220, Int.ofNat 9369404617939, Int.negSucc 4205440438533, Int.negSucc 4054613962967,
    Int.ofNat 5803755410280, Int.negSucc 665726448123, Int.negSucc 3641493374946, Int.ofNat 2535669469187, Int.ofNat 790674175633, Int.negSucc 1927528343983, Int.ofNat 877577151265, Int.ofNat 467427205925,
    Int.negSucc 1024242439339, Int.ofNat 553003873783, Int.ofNat 311923895723, Int.negSucc 272370052060, Int.ofNat 211970086936, Int.negSucc 191258529167, Int.negSucc 83811537723, Int.negSucc 39361134648,
    Int.negSucc 50690469807, Int.negSucc 3806037204, Int.negSucc 9155598949, Int.negSucc 186339021, Int.negSucc 790044436, Int.negSucc 4357007, Int.negSucc 35093172, Int.negSucc 36105
],
  [
    Int.ofNat 1138458285936831, Int.negSucc 2210153965876899, Int.ofNat 2003535343826013, Int.negSucc 1636804768787373, Int.ofNat 1083685148196210, Int.negSucc 320745462149906, Int.negSucc 650211578912094, Int.ofNat 1780526957356335,
    Int.negSucc 2950345218264034, Int.ofNat 3968218595769494, Int.negSucc 4594327507905846, Int.ofNat 4605596965062449, Int.negSucc 3875763983203798, Int.ofNat 2454930164129487, Int.negSucc 597536748170361, Int.negSucc 1275629431080408,
    Int.ofNat 2692023027194392, Int.negSucc 3278232072506168, Int.ofNat 2897169782863034, Int.negSucc 1715480432233248, Int.ofNat 162887002228748, Int.ofNat 1207406440299418, Int.negSucc 1925609459151693, Int.ofNat 1790845252380011,
    Int.negSucc 961554163016508, Int.negSucc 116063718913769, Int.ofNat 921291340492080, Int.negSucc 1116354559988584, Int.ofNat 712395891597115, Int.negSucc 33482033599659, Int.negSucc 494165722496970, Int.ofNat 604078024781351,
    Int.negSucc 328369482159590, Int.negSucc 71279097718090, Int.ofNat 309874707057002, Int.negSucc 274356491987351, Int.ofNat 64217003156244, Int.ofNat 125638411741240, Int.negSucc 164663755238402, Int.ofNat 69291272544224,
    Int.ofNat 47626802959131, Int.negSucc 89430743013408, Int.ofNat 45577136800662, Int.ofNat 21417248794390, Int.negSucc 48167742888893, Int.ofNat 25045733755222, Int.ofNat 12594207937771, Int.negSucc 27150992328151,
    Int.ofNat 12094179992988, Int.ofNat 9511624734920, Int.negSucc 15142592741695, Int.ofNat 4741816036880, Int.ofNat 6907288033289, Int.negSucc 8613324829845, Int.ofNat 1300813620344, Int.ofNat 5517995075597,
    Int.negSucc 4640184393994, Int.negSucc 940245509019, Int.ofNat 3789491436674, Int.negSucc 1803602035145, Int.negSucc 1320268193711, Int.ofNat 2119574454647, Int.negSucc 500847572622, Int.negSucc 1040084673429,
    Int.ofNat 913322468000, Int.negSucc 86387189729, Int.negSucc 116429005999, Int.ofNat 386540107999, Int.negSucc 269156222768, Int.negSucc 37545553809, Int.negSucc 74466845279, Int.negSucc 75424180583,
    Int.negSucc 8806449000, Int.negSucc 18194976565, Int.negSucc 508774890, Int.negSucc 1909963763, Int.negSucc 13791561, Int.negSucc 99613681, Int.negSucc 131903, Int.negSucc 2494622
],
  [
    Int.ofNat 1008552000729647, Int.negSucc 2087343377460719, Int.ofNat 2294012932593238, Int.negSucc 2624672777884608, Int.ofNat 3052744389495193, Int.negSucc 3532512455613630, Int.ofNat 3991353331533080, Int.negSucc 4329742444158654,
    Int.ofNat 4426912581787862, Int.negSucc 4164899315010146, Int.ofNat 3461301570532413, Int.negSucc 2314056699747662, Int.ofNat 831170853689479, Int.ofNat 760443995378315, Int.negSucc 2153845962450715, Int.ofNat 3035112404497034,
    Int.negSucc 3184359048259969, Int.ofNat 2560854944198543, Int.negSucc 1344258185215726, Int.negSucc 97867669605173, Int.ofNat 1317187294566846, Int.negSucc 1935044999463107, Int.ofNat 1790845252380011, Int.negSucc 1012905150985974,
    Int.negSucc 21825210543557, Int.ofNat 851359345443156, Int.negSucc 1140626927344214, Int.ofNat 840069560064955, Int.negSucc 198150986792228, Int.negSucc 394286865394752, Int.ofNat 630068977911189, Int.negSucc 454412383484469,
    Int.ofNat 62548103504411, Int.ofNat 258867223616894, Int.negSucc 326669671535634, Int.ofNat 163861617897268, Int.ofNat 59220125933644, Int.negSucc 173263146189253, Int.ofNat 128392704330248, Int.negSucc 4099995463781,
    Int.negSucc 83416515754616, Int.ofNat 78623997128370, Int.negSucc 12834393698520, Int.negSucc 42041686190282, Int.ofNat 44046926735642, Int.negSucc 8308970048523, Int.negSucc 23313750676108, Int.ofNat 24558141022605,
    Int.negSucc 2979219744930, Int.negSucc 14542251041035, Int.ofNat 12925473760348, Int.ofNat 79247695245, Int.negSucc 9137070996374, Int.ofNat 7042188823886, Int.ofNat 1551763967387, Int.negSucc 6431013168702,
    Int.ofNat 3266589466323, Int.ofNat 2587832644415, Int.negSucc 3968973436580, Int.ofNat 630335369722, Int.ofNat 2229172221891, Int.negSucc 1631999595394, Int.negSucc 243592216761, Int.ofNat 961264362968,
    Int.negSucc 696408929317, Int.ofNat 204472605660, Int.ofNat 469566328299, Int.negSucc 322519287417, Int.ofNat 74765902233, Int.negSucc 129183655186, Int.negSucc 95716248995, Int.negSucc 19015659745,
    Int.negSucc 33203768579, Int.negSucc 1305368294, Int.negSucc 4314108657, Int.negSucc 41143911, Int.negSucc 265995728, Int.negSucc 454248, Int.negSucc 7700617, Int.ofNat 681
]
]

private def bx_LHB_3_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 2075354992791781, Int.ofNat 4158751450203799, Int.negSucc 4175752761048707, Int.ofNat 4180136400794285, Int.negSucc 4136392998745669, Int.ofNat 3996855671224372, Int.negSucc 3706259868334687, Int.ofNat 3211650208193474,
    Int.negSucc 2476421221962071, Int.ofNat 1500546011450014, Int.negSucc 337389492802134, Int.negSucc 893767261063685, Int.ofNat 2017029015787659, Int.negSucc 2826253433657012, Int.ofNat 3139418495381821, Int.negSucc 2855749495987931,
    Int.ofNat 2010277928015310, Int.negSucc 788683846034544, Int.negSucc 500086890330603, Int.ofNat 1506269359082497, Int.negSucc 1949866927107875, Int.ofNat 1726174679809075, Int.negSucc 961554163016508, Int.negSucc 21825210543557,
    Int.ofNat 825032646061408, Int.negSucc 1145361298370374, Int.ofNat 911304222657518, Int.negSucc 313504684703559, Int.negSucc 301539743601930, Int.ofNat 623382076337533, Int.negSucc 540261953032419, Int.ofNat 183014150221484,
    Int.ofNat 184300235444514, Int.negSucc 342552092442971, Int.ofNat 245606209070197, Int.negSucc 20771767936110, Int.negSucc 151168262787922, Int.ofNat 168637582095886, Int.negSucc 62275532430879, Int.negSucc 55621857249413,
    Int.ofNat 95193098699618, Int.negSucc 49835894055110, Int.negSucc 20501689778600, Int.ofNat 51842141119640, Int.negSucc 30534732178428, Int.negSucc 9383056921895, Int.ofNat 29027763473335, Int.negSucc 17200051659702,
    Int.negSucc 6641424537506, Int.ofNat 16977093114948, Int.negSucc 8416703323005, Int.negSucc 5207959049484, Int.ofNat 9987050455572, Int.negSucc 3974773807836, Int.negSucc 4437772413536, Int.ofNat 6235103920606,
    Int.negSucc 936015577892, Int.negSucc 3859858610190, Int.ofNat 3013242517399, Int.ofNat 612624238495, Int.negSucc 2187496597005, Int.ofNat 1187220649909, Int.ofNat 461169702253, Int.negSucc 1205398711347,
    Int.ofNat 641350430218, Int.ofNat 326188670657, Int.negSucc 300077696011, Int.ofNat 251011603528, Int.negSucc 203763288336, Int.negSucc 94372937552, Int.negSucc 38268789634, Int.negSucc 55173658758,
    Int.negSucc 3148994787, Int.negSucc 9092754946, Int.negSucc 115840285, Int.negSucc 668542465, Int.negSucc 1477583, Int.negSucc 22460595, Int.ofNat 2242, Int.negSucc 276851
],
  [
    Int.ofNat 1366640529180569, Int.negSucc 2688369988624163, Int.ofNat 2550632339679062, Int.negSucc 2309794679460302, Int.ofNat 1953060012075714, Int.negSucc 1467873429640916, Int.ofNat 850531479409491, Int.negSucc 113152799452545,
    Int.negSucc 706400008442519, Int.ofNat 1539185296083019, Int.negSucc 2285050283500465, Int.ofNat 2822856409902796, Int.negSucc 3033801491497174, Int.ofNat 2832547650013691, Int.negSucc 2204410640732291, Int.ofNat 1228487496710617,
    Int.negSucc 83760573329889, Int.negSucc 983189505230983, Int.ofNat 1715679421606995, Int.negSucc 1929168768692253, Int.ofNat 1581073679438740, Int.negSucc 805544697644402, Int.negSucc 116063718913769, Int.ofNat 851359345443156,
    Int.negSucc 1145361298370374, Int.ofNat 934180058975422, Int.negSucc 372759283959461, Int.negSucc 238013965498998, Int.ofNat 604894808385851, Int.negSucc 591850073199295, Int.ofNat 277774637018349, Int.ofNat 106538988239608,
    Int.negSucc 331626578493930, Int.ofNat 303453386253754, Int.negSucc 99530618942556, Int.negSucc 108212305662584, Int.ofNat 185493025954975, Int.negSucc 115602996768469, Int.negSucc 13244836308888, Int.ofNat 92803777539601,
    Int.negSucc 79944937838034, Int.ofNat 10900218506974, Int.ofNat 45267340687051, Int.negSucc 47641523808791, Int.ofNat 10651364167532, Int.ofNat 23457694299084, Int.negSucc 27392182713224, Int.ofNat 6344087570260,
    Int.ofNat 14109352642395, Int.negSucc 15411775344137, Int.ofNat 2276648721420, Int.ofNat 8739837708694, Int.negSucc 8567908577151, Int.ofNat 510193562403, Int.ofNat 6089487402250, Int.negSucc 4902973822239,
    Int.negSucc 1059823046875, Int.ofNat 4250678158222, Int.negSucc 2118290878503, Int.negSucc 1485219524273, Int.ofNat 2459010786456, Int.negSucc 589901379292, Int.negSucc 1169767453377, Int.ofNat 1029904640287,
    Int.negSucc 122063661065, Int.negSucc 143131625562, Int.ofNat 442229212980, Int.negSucc 288018604071, Int.negSucc 47134524029, Int.negSucc 71620351289, Int.negSucc 82276496265, Int.negSucc 7144179796,
    Int.negSucc 17843467308, Int.negSucc 308166813, Int.negSucc 1581931636, Int.negSucc 4547847, Int.negSucc 61969875, Int.ofNat 6996, Int.negSucc 874849, Int.ofNat 0
],
  [
    Int.ofNat 178536316127227, Int.negSucc 407466516848102, Int.ofNat 556438603499558, Int.negSucc 799632995900285, Int.ofNat 1125614812625493, Int.negSucc 1515786992106740, Int.ofNat 1938409424116859, Int.negSucc 2348819391277995,
    Int.ofNat 2687135326586566, Int.negSucc 2884593641488723, Int.ofNat 2871788291747307, Int.negSucc 2595474551965296, Int.ofNat 2037219099352024, Int.negSucc 1231271028339929, Int.ofNat 275025364483475, Int.ofNat 678667283016071,
    Int.negSucc 1445467387518440, Int.ofNat 1857551440637345, Int.negSucc 1813946978471257, Int.ofNat 1329156540440056, Int.negSucc 545336838298061, Int.negSucc 294226984896294, Int.ofNat 921291340492080, Int.negSucc 1140626927344214,
    Int.ofNat 911304222657518, Int.negSucc 372759283959461, Int.negSucc 215805416260193, Int.ofNat 591730585986545, Int.negSucc 617464839762909, Int.ofNat 341381928606928, Int.ofNat 41728931500000, Int.negSucc 308438442933580,
    Int.ofNat 338139608893065, Int.negSucc 166721820055566, Int.negSucc 57089152632993, Int.ofNat 182816549847841, Int.negSucc 156300687167008, Int.ofNat 34355242728410, Int.ofNat 74834187508641, Int.negSucc 98378332588609,
    Int.ofNat 44003374304226, Int.ofNat 26513056265064, Int.negSucc 55347964966556, Int.ofNat 31716573375733, Int.ofNat 9862550837409, Int.negSucc 30518360744538, Int.ofNat 19726890251149, Int.ofNat 4875233103925,
    Int.negSucc 17972603138755, Int.ofNat 10939999277716, Int.ofNat 3659103203410, Int.negSucc 10523918509569, Int.ofNat 6030490769855, Int.ofNat 2939092220184, Int.negSucc 6943868424945, Int.ofNat 2985417352822,
    Int.ofNat 3150436199099, Int.negSucc 4324098887220, Int.ofNat 540872826668, Int.ofNat 2552158842292, Int.negSucc 1814447369930, Int.negSucc 299983546743, Int.ofNat 1114317290794, Int.negSucc 789643238207,
    Int.ofNat 183133138870, Int.ofNat 543224391444, Int.negSucc 354959127264, Int.ofNat 68413194196, Int.negSucc 124205107167, Int.negSucc 107105536188, Int.negSucc 15241585530, Int.negSucc 32485972505,
    Int.negSucc 775379168, Int.negSucc 3523735880, Int.negSucc 13266310, Int.negSucc 161888544, Int.ofNat 20719, Int.negSucc 2624548, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1238069726820350, Int.ofNat 2495145263748522, Int.negSucc 2547531887999318, Int.ofNat 2623065799631138, Int.negSucc 2701940963266241, Int.ofNat 2758658550114185, Int.negSucc 2759275583665946, Int.ofNat 2667829124006367,
    Int.negSucc 2447666321627386, Int.ofNat 2072627195436270, Int.negSucc 1533340650739554, Int.ofNat 850238318786672, Int.negSucc 78027190308879, Int.negSucc 691839819723407, Int.ofNat 1342617651785997, Int.negSucc 1753699940092703,
    Int.ofNat 1831926182804680, Int.negSucc 1546746526688232, Int.ofNat 952442343544244, Int.negSucc 193175945297353, Int.negSucc 529324903498515, Int.ofNat 1010280666571964, Int.negSucc 1116354559988584, Int.ofNat 840069560064955,
    Int.negSucc 313504684703559, Int.negSucc 238013965498998, Int.ofNat 591730585986545, Int.negSucc 624797114057169, Int.ofNat 372428197961921, Int.negSucc 848761032548, Int.negSucc 285403018316758, Int.ofNat 355141491859599,
    Int.negSucc 216481822405544, Int.negSucc 7938971312231, Int.ofNat 167763428630638, Int.negSucc 181912302744996, Int.ofNat 78270970813164, Int.ofNat 46816104354960, Int.negSucc 104062545736323, Int.ofNat 72249902069991,
    Int.ofNat 1234464916853, Int.negSucc 52103069811083, Int.ofNat 48488565565085, Int.negSucc 8211909601742, Int.negSucc 26123824176264, Int.ofNat 29157090404800, Int.negSucc 7387107929310, Int.negSucc 14510951326282,
    Int.ofNat 17394434319865, Int.negSucc 3933727080947, Int.negSucc 8884588527967, Int.ofNat 9948780389627, Int.negSucc 1836403212275, Int.negSucc 5854586419951, Int.ofNat 6111792095743, Int.negSucc 131120727236,
    Int.negSucc 4453527015466, Int.ofNat 3060351005885, Int.ofNat 964169483002, Int.negSucc 2523157238028, Int.ofNat 1223082417874, Int.ofNat 658424541672, Int.negSucc 1375108614313, Int.ofNat 645606418858,
    Int.ofNat 419413813480, Int.negSucc 358368532016, Int.ofNat 255182377700, Int.negSucc 198472267914, Int.negSucc 114244626824, Int.negSucc 30561632991, Int.negSucc 54560658326, Int.negSucc 1846695777,
    Int.negSucc 7384881860, Int.negSucc 36729357, Int.negSucc 400742032, Int.ofNat 58322, Int.negSucc 7484823, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1175602790334282, Int.negSucc 2335062244530804, Int.ofNat 2283365837914879, Int.negSucc 2189314673302593, Int.ofNat 2040865878386059, Int.negSucc 1825393942265146, Int.ofNat 1529677006631680, Int.negSucc 1146897951986407,
    Int.ofNat 678328817662489, Int.negSucc 141616628825226, Int.negSucc 428661675206606, Int.ofNat 976658487273631, Int.negSucc 1432456712295654, Int.ofNat 1719299028318661, Int.negSucc 1772847724800168, Int.ofNat 1559422638849701,
    Int.negSucc 1096233502398394, Int.ofNat 460724166517830, Int.ofNat 216408893615059, Int.negSucc 776512705357549, Int.ofNat 1079329587725518, Int.negSucc 1048979400383526, Int.ofNat 712395891597115, Int.negSucc 198150986792228,
    Int.negSucc 301539743601930, Int.ofNat 604894808385851, Int.negSucc 617464839762909, Int.ofNat 372428197961921, Int.negSucc 15800356489168, Int.negSucc 271081617583566, Int.ofNat 362120159102933, Int.negSucc 248410304559297,
    Int.ofNat 31790468091833, Int.ofNat 147660658064946, Int.negSucc 195244445241365, Int.ofNat 113779510960075, Int.ofNat 15245618157958, Int.negSucc 98698945023918, Int.ofNat 92905570095637, Int.negSucc 25480402136410,
    Int.negSucc 39934881715499, Int.ofNat 57631610350484, Int.negSucc 27132219117694, Int.negSucc 15133066694415, Int.ofNat 32793528114151, Int.negSucc 19276330996366, Int.negSucc 5904351634486, Int.ofNat 19111438225792,
    Int.negSucc 12022914500754, Int.negSucc 3540278618028, Int.ofNat 11155657237520, Int.negSucc 6792526283614, Int.negSucc 2175103535117, Int.ofNat 6988172848797, Int.negSucc 4082135578588, Int.negSucc 2201193847226,
    Int.ofNat 4689181498997, Int.negSucc 1757821598471, Int.negSucc 2058346528256, Int.ofNat 2670644422657, Int.negSucc 382735569065, Int.negSucc 1450002528203, Int.ofNat 1108735205053, Int.negSucc 20562197724,
    Int.negSucc 240418793530, Int.ofNat 475005179659, Int.negSucc 289547019222, Int.negSucc 80460374790, Int.negSucc 57534708006, Int.negSucc 83750939819, Int.negSucc 4165824033, Int.negSucc 14545888497,
    Int.negSucc 96641760, Int.negSucc 940560875, Int.ofNat 156222, Int.negSucc 20315949, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 312499134270379, Int.ofNat 595632466645294, Int.negSucc 507065890804365, Int.ofNat 359732844028819, Int.negSucc 154495846004112, Int.negSucc 103999131710335, Int.ofNat 407039037634833, Int.negSucc 737563631870395,
    Int.ofNat 1070818309436747, Int.negSucc 1371343226823141, Int.ofNat 1597829674337247, Int.negSucc 1704876321076358, Int.ofNat 1654800738796188, Int.negSucc 1424989692810051, Int.ofNat 1022864872848078, Int.negSucc 490686724942726,
    Int.negSucc 90796143776094, Int.ofNat 615252713804516, Int.negSucc 972148346039679, Int.ofNat 1078496656549637, Int.negSucc 910778276534881, Int.ofNat 521035738400761, Int.negSucc 33482033599659, Int.negSucc 394286865394752,
    Int.ofNat 623382076337533, Int.negSucc 591850073199295, Int.ofNat 341381928606928, Int.negSucc 848761032548, Int.negSucc 271081617583566, Int.ofNat 364040012642583, Int.negSucc 264243126160774, Int.ofNat 56779190301186,
    Int.ofNat 130080269890668, Int.negSucc 200574655352521, Int.ofNat 139861307485450, Int.negSucc 13520252025537, Int.negSucc 86990050507720, Int.ofNat 105585797713203, Int.negSucc 50112040450790, Int.negSucc 23122729999542,
    Int.ofNat 59412873657680, Int.negSucc 43359788036972, Int.negSucc 21219131515, Int.ofNat 30809507200389, Int.negSucc 28760446913869, Int.ofNat 5078409672314, Int.ofNat 15979360292873, Int.negSucc 18156052608314,
    Int.ofNat 4180932827636, Int.ofNat 9311171055210, Int.negSucc 10705847220696, Int.ofNat 2629931337982, Int.ofNat 5583973243638, Int.negSucc 6862075046690, Int.ofNat 1346935290397, Int.ofNat 4334277057715,
    Int.negSucc 4231840891089, Int.negSucc 254224165397, Int.ofNat 3102049631134, Int.negSucc 1727952037056, Int.negSucc 699886159194, Int.ofNat 1343034077333, Int.negSucc 729554916677, Int.ofNat 45982419488,
    Int.ofNat 636224541085, Int.negSucc 379531460007, Int.ofNat 19530324297, Int.negSucc 101511899047, Int.negSucc 115599565365, Int.negSucc 8904694567, Int.negSucc 26878637797, Int.negSucc 241947838,
    Int.negSucc 2093921118, Int.ofNat 398635, Int.negSucc 52541249, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 533480958349365, Int.ofNat 1084976709824584, Int.negSucc 1137178690023994, Int.ofNat 1218862426433182, Int.negSucc 1321190945722816, Int.ofNat 1431508382840742, Int.negSucc 1532551410808609, Int.ofNat 1603044745478666,
    Int.negSucc 1619122214041214, Int.ofNat 1556531102520829, Int.negSucc 1395907648540935, Int.ofNat 1126854929938112, Int.negSucc 756064027318746, Int.ofNat 309595942742107, Int.ofNat 162494137210718, Int.negSucc 593655326623699,
    Int.ofNat 908281730330984, Int.negSucc 1042759002049461, Int.ofNat 962746356926643, Int.negSucc 682842599271279, Int.ofNat 271011256409647, Int.ofNat 162524935098447, Int.negSucc 494165722496970, Int.ofNat 630068977911189,
    Int.negSucc 540261953032419, Int.ofNat 277774637018349, Int.ofNat 41728931500000, Int.negSucc 285403018316758, Int.ofNat 362120159102933, Int.negSucc 264243126160774, Int.ofNat 65101364172915, Int.ofNat 120472872392052,
    Int.negSucc 201436454531839, Int.ofNat 156256115345209, Int.negSucc 35698042403643, Int.negSucc 74183042805694, Int.ofNat 111192158225277, Int.negSucc 69794558763082, Int.negSucc 5319358948300, Int.ofNat 55961200662196,
    Int.negSucc 54606748792636, Int.ofNat 15592861792273, Int.ofNat 24079913308103, Int.negSucc 34515336594142, Int.ofNat 15834395652465, Int.ofNat 9555989203534, Int.negSucc 20552164811404, Int.ofNat 11831557449370,
    Int.ofNat 4571866462625, Int.negSucc 12350821911939, Int.ofNat 7280538201528, Int.ofNat 2470312803948, Int.negSucc 7468722480416, Int.ofNat 4669793591363, Int.ofNat 1930720181185, Int.negSucc 5142730379283,
    Int.ofNat 2312993365599, Int.ofNat 1973456035641, Int.negSucc 2795210464086, Int.ofNat 801896322326, Int.ofNat 1101574386223, Int.negSucc 1464107347335, Int.ofNat 502049752190, Int.ofNat 608129933627,
    Int.negSucc 433229770176, Int.ofNat 199864682938, Int.negSucc 167386909103, Int.negSucc 138949431510, Int.negSucc 18040459037, Int.negSucc 46462434030, Int.negSucc 576971816, Int.negSucc 4422553516,
    Int.ofNat 970013, Int.negSucc 129601749, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 756670513727153, Int.negSucc 1510870733112631, Int.ofNat 1501219858324608, Int.negSucc 1480389712959400, Int.ofNat 1440348827052583, Int.negSucc 1372161922225089, Int.ofNat 1264720850824451, Int.negSucc 1108581360010134,
    Int.ofNat 896392148344861, Int.negSucc 627294675155543, Int.ofNat 308801156589094, Int.ofNat 40151736802338, Int.negSucc 388346729193823, Int.ofNat 694759917642560, Int.negSucc 912673561507221, Int.ofNat 1000888461297805,
    Int.negSucc 932865535199398, Int.ofNat 711366760738032, Int.negSucc 372287674742709, Int.negSucc 13716660056145, Int.ofNat 357273025019708, Int.negSucc 572074231465835, Int.ofNat 604078024781351, Int.negSucc 454412383484469,
    Int.ofNat 183014150221484, Int.ofNat 106538988239608, Int.negSucc 308438442933580, Int.ofNat 355141491859599, Int.negSucc 248410304559297, Int.ofNat 56779190301186, Int.ofNat 120472872392052, Int.negSucc 201160634251802,
    Int.ofNat 163627060159253, Int.negSucc 49903371599616, Int.negSucc 63467361471228, Int.ofNat 112385634227823, Int.negSucc 83332980472209, Int.ofNat 11117000004897, Int.ofNat 49168822253376, Int.negSucc 61036106802877,
    Int.ofNat 29136619505237, Int.ofNat 14215818378202, Int.negSucc 35812789407527, Int.ofNat 25056820463898, Int.ofNat 1288184311820, Int.negSucc 19179297303599, Int.ofNat 17463426540157, Int.negSucc 2119436901487,
    Int.negSucc 10933054273181, Int.ofNat 10969541507600, Int.negSucc 1813166391163, Int.negSucc 6046104357279, Int.ofNat 6852904467147, Int.negSucc 1541635804274, Int.negSucc 4104466915517, Int.ofNat 4542789703759,
    Int.negSucc 419598168808, Int.negSucc 2942752496811, Int.ofNat 2496070469074, Int.ofNat 253463988524, Int.negSucc 1832887994025, Int.ofNat 1048185896661, Int.ofNat 273140541852, Int.negSucc 399388781638,
    Int.ofNat 444850204825, Int.negSucc 256834754896, Int.negSucc 134476091361, Int.negSucc 34640354241, Int.negSucc 74796478242, Int.negSucc 1311874036, Int.negSucc 8861546148, Int.ofNat 2252934,
    Int.negSucc 305191215, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 361805886591496, Int.ofNat 709220466803919, Int.negSucc 664722877648918, Int.ofNat 589861769955594, Int.negSucc 482425567531900, Int.ofNat 342614930226324, Int.negSucc 170718506031343, Int.negSucc 28125222645232,
    Int.ofNat 245863689770325, Int.negSucc 467393424637923, Int.ofNat 673176228528497, Int.negSucc 837834566359201, Int.ofNat 935007106518493, Int.negSucc 940721888159074, Int.ofNat 840350198161618, Int.negSucc 635385405587531,
    Int.ofNat 347333435496424, Int.negSucc 20528785922557, Int.negSucc 286008423329996, Int.ofNat 507493279288454, Int.negSucc 594442979275372, Int.ofNat 526856125222778, Int.negSucc 328369482159590, Int.ofNat 62548103504411,
    Int.ofNat 184300235444514, Int.negSucc 331626578493930, Int.ofNat 338139608893065, Int.negSucc 216481822405544, Int.ofNat 31790468091833, Int.ofNat 130080269890668, Int.negSucc 201436454531839, Int.ofNat 163627060159253,
    Int.negSucc 54905981337533, Int.negSucc 57075008004637, Int.ofNat 112271345262551, Int.negSucc 91778305349420, Int.ofNat 23988612088868, Int.ofNat 41220465142138, Int.negSucc 64181103975695, Int.ofNat 40038167708547,
    Int.ofNat 3713493222700, Int.negSucc 33515227873475, Int.ofNat 32081605323735, Int.negSucc 7768122982520, Int.negSucc 15331960047362, Int.ofNat 20698933849722, Int.negSucc 9055302366502, Int.negSucc 6898036278576,
    Int.ofNat 13025165018493, Int.negSucc 6581096925356, Int.negSucc 3269162234696, Int.ofNat 7737924502137, Int.negSucc 4783366227663, Int.negSucc 1739234953213, Int.ofNat 5423631120983, Int.negSucc 3065804358410,
    Int.negSucc 1830788924002, Int.ofNat 3559170557999, Int.negSucc 1086887859855, Int.negSucc 1472641175234, Int.ofNat 1512180705426, Int.negSucc 393830550414, Int.negSucc 221737586959, Int.ofNat 692621990010,
    Int.negSucc 364180163473, Int.negSucc 76429396781, Int.negSucc 63022872432, Int.negSucc 111336476187, Int.negSucc 2846593061, Int.negSucc 16839493524, Int.ofNat 4998699, Int.negSucc 686680235,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 180986098137023, Int.ofNat 373573923977786, Int.negSucc 408519291248598, Int.ofNat 464114928288789, Int.negSucc 537625890781576, Int.ofNat 622763271378475, Int.negSucc 712559964490517, Int.ofNat 795794392226068,
    Int.negSucc 860680659625902, Int.ofNat 892038795984622, Int.negSucc 876610496918995, Int.ofNat 801841563682326, Int.negSucc 662712920660149, Int.ofNat 461758297071791, Int.negSucc 214761601343696, Int.negSucc 50880632387942,
    Int.ofNat 296847704130551, Int.negSucc 480806149994052, Int.ofNat 566418218965756, Int.negSucc 533185385858884, Int.ofNat 388253578514626, Int.negSucc 166628902527501, Int.negSucc 71279097718090, Int.ofNat 258867223616894,
    Int.negSucc 342552092442971, Int.ofNat 303453386253754, Int.negSucc 166721820055566, Int.negSucc 7938971312231, Int.ofNat 147660658064946, Int.negSucc 200574655352521, Int.ofNat 156256115345209, Int.negSucc 49903371599616,
    Int.negSucc 57075008004637, Int.ofNat 112207975406527, Int.negSucc 96129288383965, Int.ofNat 31669992469027, Int.ofNat 34888148853620, Int.negSucc 65137889564455, Int.ofNat 48173203361931, Int.negSucc 5327719358039,
    Int.negSucc 29706096960380, Int.ofNat 36356783920473, Int.negSucc 16195947585846, Int.negSucc 10227693300639, Int.ofNat 21991498371633, Int.negSucc 14715896286099, Int.negSucc 1734465723007, Int.ofNat 12914072807446,
    Int.negSucc 10721761371034, Int.ofNat 328348199394, Int.ofNat 7351007322432, Int.negSucc 6996193137180, Int.ofNat 1020806340777, Int.ofNat 4621079576040, Int.negSucc 4890582118596, Int.ofNat 322036223041,
    Int.ofNat 3366101783426, Int.negSucc 2525123829219, Int.negSucc 280101521674, Int.ofNat 1663128295118, Int.negSucc 1257522327454, Int.ofNat 138589415409, Int.ofNat 833890240136, Int.negSucc 471740566534,
    Int.ofNat 60324511429, Int.negSucc 108572703922, Int.negSucc 151400735921, Int.negSucc 5899444691, Int.negSucc 30327309930, Int.ofNat 10603301, Int.negSucc 1477402930, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 412916480927133, Int.negSucc 826833667356286, Int.ofNat 829203693482615, Int.negSucc 830310824907155, Int.ofNat 826423262958010, Int.negSucc 811949956252692, Int.ofNat 780952658630420, Int.negSucc 726408499712044,
    Int.ofNat 642871855274358, Int.negSucc 525802828045931, Int.ofNat 375525361930923, Int.negSucc 196141837582664, Int.negSucc 221876660480, Int.ofNat 196385307028844, Int.negSucc 368012992707752, Int.ofNat 490155066455813,
    Int.negSucc 539387944566178, Int.ofNat 502755154639899, Int.negSucc 382037022415520, Int.ofNat 198049430083860, Int.ofNat 10375218221409, Int.negSucc 195266651714348, Int.ofNat 309874707057002, Int.negSucc 326669671535634,
    Int.ofNat 245606209070197, Int.negSucc 99530618942556, Int.negSucc 57089152632993, Int.ofNat 167763428630638, Int.negSucc 195244445241365, Int.ofNat 139861307485450, Int.negSucc 35698042403643, Int.negSucc 63467361471228,
    Int.ofNat 112271345262551, Int.negSucc 96129288383965, Int.ofNat 34102126529096, Int.ofNat 31752421188875, Int.negSucc 64751946441824, Int.ofNat 53069297541442, Int.negSucc 12240693006965, Int.negSucc 25859701794947,
    Int.ofNat 38103208427474, Int.negSucc 22641205206167, Int.negSucc 4520483921425, Int.ofNat 21538521589499, Int.negSucc 18698112286457, Int.ofNat 3299893513652, Int.ofNat 10766197200606, Int.negSucc 13208265137830,
    Int.ofNat 4372479350457, Int.ofNat 5590359541672, Int.negSucc 8103359516835, Int.ofNat 3641912102242, Int.ofNat 2589133763418, Int.negSucc 5419910786409, Int.ofNat 2796437960816, Int.ofNat 1888205982802,
    Int.negSucc 3508579669084, Int.ofNat 1448210749782, Int.ofNat 1296083176406, Int.negSucc 2019334168297, Int.ofNat 673684321587, Int.ofNat 737589363200, Int.negSucc 546590641865, Int.ofNat 287420894021,
    Int.negSucc 176921734314, Int.negSucc 183920676205, Int.negSucc 11686242817, Int.negSucc 51703296221, Int.ofNat 21518464, Int.negSucc 3041711916, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 247401945099784, Int.ofNat 488178799341598, Int.negSucc 467630969613369, Int.ofNat 432603382343264, Int.negSucc 381558507218638, Int.ofNat 313563161950864, Int.negSucc 227825044093511, Int.ofNat 125116204496627,
    Int.negSucc 8106555044922, Int.negSucc 117936845535023, Int.ofNat 244236870656110, Int.negSucc 359558991963829, Int.ofNat 449447322405792, Int.negSucc 500156929513383, Int.ofNat 498679242978942, Int.negSucc 439330523267041,
    Int.ofNat 323622891521734, Int.negSucc 166104305692736, Int.negSucc 9137038528983, Int.ofNat 169025992122990, Int.negSucc 280383760542330, Int.ofNat 318275031777744, Int.negSucc 274356491987351, Int.ofNat 163861617897268,
    Int.negSucc 20771767936110, Int.negSucc 108212305662584, Int.ofNat 182816549847841, Int.negSucc 181912302744996, Int.ofNat 113779510960075, Int.negSucc 13520252025537, Int.negSucc 74183042805694, Int.ofNat 112385634227823,
    Int.negSucc 91778305349420, Int.ofNat 31669992469027, Int.ofNat 31752421188875, Int.negSucc 64359678417009, Int.ofNat 55020754297712, Int.negSucc 16884305327018, Int.negSucc 22447480254838, Int.ofNat 38561835738652,
    Int.negSucc 26970374859918, Int.ofNat 1010307338459, Int.ofNat 19568593153502, Int.negSucc 21437911077641, Int.ofNat 7898013040297, Int.ofNat 7546026437459, Int.negSucc 13936148204538, Int.ofNat 8288830107339,
    Int.ofNat 2593931110279, Int.negSucc 8328356320768, Int.ofNat 6026063063620, Int.ofNat 132135716322, Int.negSucc 4904231701802, Int.ofNat 4754067174371, Int.negSucc 289175263907, Int.negSucc 3575611039079,
    Int.ofNat 3098961820521, Int.ofNat 340815411950, Int.negSucc 2312800266756, Int.ofNat 1304457768612, Int.ofNat 304734340394, Int.negSucc 541563842908, Int.ofNat 587023660263, Int.negSucc 272236711665,
    Int.negSucc 190075697753, Int.negSucc 22141831447, Int.negSucc 83288752293, Int.ofNat 41807302, Int.negSucc 5996517777, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59026214691622, Int.ofNat 124218553160681, Int.negSucc 143366103988217, Int.ofNat 173867903031378, Int.negSucc 215178665475490, Int.ofNat 264184285623194, Int.negSucc 318321259852632, Int.ofNat 372183945530902,
    Int.negSucc 420485238614111, Int.ofNat 455532716346973, Int.negSucc 470152150569899, Int.ofNat 456800508893597, Int.negSucc 410299194513343, Int.ofNat 328932785495017, Int.negSucc 215946977091899, Int.ofNat 81690246388993,
    Int.ofNat 58294406377614, Int.negSucc 182338818993932, Int.ofNat 269605223337282, Int.negSucc 301615584151250, Int.ofNat 271561037617229, Int.negSucc 185221204122716, Int.ofNat 64217003156244, Int.ofNat 59220125933644,
    Int.negSucc 151168262787922, Int.ofNat 185493025954975, Int.negSucc 156300687167008, Int.ofNat 78270970813164, Int.ofNat 15245618157958, Int.negSucc 86990050507720, Int.ofNat 111192158225277, Int.negSucc 83332980472209,
    Int.ofNat 23988612088868, Int.ofNat 34888148853620, Int.negSucc 64751946441824, Int.ofNat 55020754297712, Int.negSucc 18595333715443, Int.negSucc 20211464873132, Int.ofNat 38828121132467, Int.negSucc 29918709773864,
    Int.ofNat 5245621077306, Int.ofNat 17087182122362, Int.negSucc 23227332601509, Int.ofNat 12039212195029, Int.ofNat 4357292555100, Int.negSucc 13682231898997, Int.ofNat 11331373905949, Int.negSucc 898631605518,
    Int.negSucc 7744219086704, Int.ofNat 8041882365487, Int.negSucc 2181015090871, Int.negSucc 3859270579910, Int.ofNat 5700049167874, Int.negSucc 2372232006667, Int.negSucc 2602427547901, Int.ofNat 4044293218348,
    Int.negSucc 1060813137190, Int.negSucc 1874801058194, Int.ofNat 1877591495081, Int.negSucc 466559401343, Int.negSucc 403161618466, Int.ofNat 899558645092, Int.negSucc 394551132292, Int.negSucc 144300971543,
    Int.negSucc 40151096694, Int.negSucc 126420013265, Int.ofNat 77808034, Int.negSucc 11326755802, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 211132888568703, Int.negSucc 423113486437438, Int.ofNat 426057328059169, Int.negSucc 429147355504005, Int.ofNat 431288936107703, Int.negSucc 429063517564556, Int.ofNat 420172915352739, Int.negSucc 400298543419553,
    Int.ofNat 366962913627394, Int.negSucc 316604493358174, Int.ofNat 248800923823956, Int.negSucc 163676590324192, Int.ofNat 65844152210054, Int.ofNat 38049211038308, Int.negSucc 137087286150833, Int.ofNat 218848797059791,
    Int.negSucc 270442505589850, Int.ofNat 281377424339501, Int.negSucc 247690568843620, Int.ofNat 172731745495522, Int.negSucc 70873876490969, Int.negSucc 37171884441085, Int.ofNat 125638411741240, Int.negSucc 173263146189253,
    Int.ofNat 168637582095886, Int.negSucc 115602996768469, Int.ofNat 34355242728410, Int.ofNat 46816104354960, Int.negSucc 98698945023918, Int.ofNat 105585797713203, Int.negSucc 69794558763082, Int.ofNat 11117000004897,
    Int.ofNat 41220465142138, Int.negSucc 65137889564455, Int.ofNat 53069297541442, Int.negSucc 16884305327018, Int.negSucc 20211464873132, Int.ofNat 38987164254733, Int.negSucc 31643817529216, Int.ofNat 7562604918503,
    Int.ofNat 15334927846686, Int.negSucc 23990334916110, Int.ofNat 15241761787217, Int.ofNat 1656193704636, Int.negSucc 13146804854815, Int.ofNat 13125291518138, Int.negSucc 3931591453120, Int.negSucc 6322262397671,
    Int.ofNat 9299316588534, Int.negSucc 4241104405462, Int.negSucc 2542767057066, Int.ofNat 5695239898967, Int.negSucc 3874743458788, Int.negSucc 885350972193, Int.ofNat 3988508219435, Int.negSucc 2566554333887,
    Int.negSucc 706170214399, Int.ofNat 2196649916543, Int.negSucc 1438719238366, Int.negSucc 87188198976, Int.ofNat 1124405168256, Int.negSucc 536482244510, Int.negSucc 19088375202, Int.negSucc 69722405609,
    Int.negSucc 180017658722, Int.ofNat 138792710, Int.negSucc 20510611859, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 133864267483041, Int.ofNat 264505937265905, Int.negSucc 254992681719716, Int.ofNat 238391068963305, Int.negSucc 214403164535586, Int.ofNat 181925732036456, Int.negSucc 140937252625114, Int.ofNat 90931079268363,
    Int.negSucc 33400257080230, Int.negSucc 30244352844935, Int.ofNat 95681090655831, Int.negSucc 158599541080437, Int.ofNat 211688693021034, Int.negSucc 248641308301354, Int.ofNat 261880500250591, Int.negSucc 247252628227248,
    Int.ofNat 202891856961943, Int.negSucc 132819897840373, Int.ofNat 46277994602436, Int.ofNat 42711658851279, Int.negSucc 116760677765494, Int.ofNat 161014732286415, Int.negSucc 164663755238402, Int.ofNat 128392704330248,
    Int.negSucc 62275532430879, Int.negSucc 13244836308888, Int.ofNat 74834187508641, Int.negSucc 104062545736323, Int.ofNat 92905570095637, Int.negSucc 50112040450790, Int.negSucc 5319358948300, Int.ofNat 49168822253376,
    Int.negSucc 64181103975695, Int.ofNat 48173203361931, Int.negSucc 12240693006965, Int.negSucc 22447480254838, Int.ofNat 38828121132467, Int.negSucc 31643817529216, Int.ofNat 8230523884032, Int.ofNat 14650869172504,
    Int.negSucc 23940848269711, Int.ofNat 17003105434549, Int.negSucc 633962149899, Int.negSucc 12388159101603, Int.ofNat 14001761171000, Int.negSucc 6105278657603, Int.negSucc 4311223808941, Int.ofNat 9517189618762,
    Int.negSucc 6139993134376, Int.negSucc 900099162823, Int.ofNat 5171879694406, Int.negSucc 4825606400767, Int.ofNat 1017705663394, Int.ofNat 3117207844168, Int.negSucc 3754363184617, Int.ofNat 886054999222,
    Int.ofNat 2086303956843, Int.negSucc 2350315336909, Int.ofNat 420660283457, Int.ofNat 1140823701114, Int.negSucc 680226279879, Int.ofNat 205964200699, Int.negSucc 116000905851, Int.negSucc 238814995198,
    Int.ofNat 237408584, Int.negSucc 35623694281, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28923136435019, Int.ofNat 60848936924488, Int.negSucc 70125169690241, Int.ofNat 84986528828307, Int.negSucc 105131764697352, Int.ofNat 129277412955031, Int.negSucc 156126552178519, Int.ofNat 183473718109813,
    Int.negSucc 208620388910777, Int.ofNat 228405641527422, Int.negSucc 238948791470949, Int.ofNat 237076945119234, Int.negSucc 219288110656181, Int.ofNat 184763724478552, Int.negSucc 133318011663973, Int.ofNat 69410900728550,
    Int.ofNat 1335229078978, Int.negSucc 68700620934692, Int.ofNat 122876050838758, Int.negSucc 153345599240339, Int.ofNat 153901963035788, Int.negSucc 123853643677774, Int.ofNat 69291272544224, Int.negSucc 4099995463781,
    Int.negSucc 55621857249413, Int.ofNat 92803777539601, Int.negSucc 98378332588609, Int.ofNat 72249902069991, Int.negSucc 25480402136410, Int.negSucc 23122729999542, Int.ofNat 55961200662196, Int.negSucc 61036106802877,
    Int.ofNat 40038167708547, Int.negSucc 5327719358039, Int.negSucc 25859701794947, Int.ofNat 38561835738652, Int.negSucc 29918709773864, Int.ofNat 7562604918503, Int.ofNat 14650869172504, Int.negSucc 23783860256939,
    Int.ofNat 17569552295628, Int.negSucc 2388830707503, Int.negSucc 11350334697872, Int.ofNat 14590088732408, Int.negSucc 7720680834997, Int.negSucc 2339006909367, Int.ofNat 8973925818660, Int.negSucc 7800841852278,
    Int.ofNat 1052296303112, Int.ofNat 4531368400532, Int.negSucc 5526152557903, Int.ofNat 2599972973899, Int.ofNat 1929620797126, Int.negSucc 4306834297183, Int.ofNat 2418437698918, Int.ofNat 1468815691122,
    Int.negSucc 2902278656775, Int.ofNat 1086220800952, Int.ofNat 848578752063, Int.negSucc 796233782142, Int.ofNat 532327484660, Int.negSucc 184997585280, Int.negSucc 291694979140, Int.ofNat 389593573,
    Int.negSucc 59372823802, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 107090398556909, Int.negSucc 214371038722011, Int.ofNat 215690360404758, Int.negSucc 216694666129138, Int.ofNat 217432955699973, Int.negSucc 215833610316649, Int.ofNat 211338730880967, Int.negSucc 201534582525644,
    Int.ofNat 185642869580615, Int.negSucc 161667430605681, Int.ofNat 129499174663896, Int.negSucc 88893490918987, Int.ofNat 41670725938817, Int.ofNat 9268988675269, Int.negSucc 59459508767271, Int.ofNat 102845797704426,
    Int.negSucc 133754977092209, Int.ofNat 146009046196769, Int.negSucc 137119458393133, Int.ofNat 106396425992552, Int.negSucc 59251364418493, Int.ofNat 3880592802081, Int.ofNat 47626802959131, Int.negSucc 83416515754616,
    Int.ofNat 95193098699618, Int.negSucc 79944937838034, Int.ofNat 44003374304226, Int.ofNat 1234464916853, Int.negSucc 39934881715499, Int.ofNat 59412873657680, Int.negSucc 54606748792636, Int.ofNat 29136619505237,
    Int.ofNat 3713493222700, Int.negSucc 29706096960380, Int.ofNat 38103208427474, Int.negSucc 26970374859918, Int.ofNat 5245621077306, Int.ofNat 15334927846686, Int.negSucc 23940848269711, Int.ofNat 17569552295628,
    Int.negSucc 3080694459011, Int.negSucc 10506055364147, Int.ofNat 15132177330019, Int.negSucc 9096147458530, Int.negSucc 1003573602392, Int.ofNat 8363380442233, Int.negSucc 8941909956192, Int.ofNat 2943922573946,
    Int.ofNat 3879927696032, Int.negSucc 6136007439958, Int.ofNat 3665391261633, Int.ofNat 875867341314, Int.negSucc 4162399789917, Int.ofNat 3476903300204, Int.ofNat 416939584714, Int.negSucc 2886816598450,
    Int.ofNat 1819853944046, Int.ofNat 216060784927, Int.negSucc 845128143106, Int.ofNat 931776253169, Int.negSucc 282922751919, Int.negSucc 320869833533, Int.ofNat 613609879, Int.negSucc 94996518084,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 61485866068759, Int.ofNat 121231468562068, Int.negSucc 116597717832788, Int.ofNat 108221132764499, Int.negSucc 96521206572463, Int.ofNat 80523614402983, Int.negSucc 60799700238480, Int.ofNat 36640224964948,
    Int.negSucc 9284629310964, Int.negSucc 21121891435772, Int.ofNat 52146967275824, Int.negSucc 82299232062870, Int.ofNat 107920154658009, Int.negSucc 126406228463262, Int.ofNat 134044299847902, Int.negSucc 128710348137949,
    Int.ofNat 109243350309835, Int.negSucc 76617047525102, Int.ofNat 34848005940499, Int.ofNat 10587230179956, Int.negSucc 51129703345154, Int.ofNat 79723817993890, Int.negSucc 89430743013408, Int.ofNat 78623997128370,
    Int.negSucc 49835894055110, Int.ofNat 10900218506974, Int.ofNat 26513056265064, Int.negSucc 52103069811083, Int.ofNat 57631610350484, Int.negSucc 43359788036972, Int.ofNat 15592861792273, Int.ofNat 14215818378202,
    Int.negSucc 33515227873475, Int.ofNat 36356783920473, Int.negSucc 22641205206167, Int.ofNat 1010307338459, Int.ofNat 17087182122362, Int.negSucc 23990334916110, Int.ofNat 17003105434549, Int.negSucc 2388830707503,
    Int.negSucc 10506055364147, Int.ofNat 15379824696428, Int.negSucc 10007565263951, Int.negSucc 419912134951, Int.ofNat 8151617256605, Int.negSucc 9395305890523, Int.ofNat 4261353759280, Int.ofNat 3111360404933,
    Int.negSucc 6514312041808, Int.ofNat 4356236617349, Int.ofNat 83347267114, Int.negSucc 3539470988101, Int.ofNat 3930417688580, Int.negSucc 850729108781, Int.negSucc 2295428892677, Int.ofNat 2489117043363,
    Int.negSucc 685937668647, Int.negSucc 783942067225, Int.ofNat 1342175626713, Int.negSucc 415077584727, Int.negSucc 302769906475, Int.ofNat 927897865, Int.negSucc 145970259495, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22776925914164, Int.ofNat 46963547771939, Int.negSucc 51021523445423, Int.ofNat 57684321095307, Int.negSucc 66466607505565, Int.ofNat 77082741622007, Int.negSucc 88531096945605, Int.ofNat 100196547192666,
    Int.negSucc 110387976973078, Int.ofNat 118187620511913, Int.negSucc 121327921907204, Int.ofNat 118988389323701, Int.negSucc 109028178429187, Int.ofNat 91660523504932, Int.negSucc 66207287814569, Int.ofNat 35056535633709,
    Int.negSucc 265894271789, Int.negSucc 33415019635159, Int.ofNat 61512507490611, Int.negSucc 79134420360699, Int.ofNat 82478640600071, Int.negSucc 70897627502604, Int.ofNat 45577136800662, Int.negSucc 12834393698520,
    Int.negSucc 20501689778600, Int.ofNat 45267340687051, Int.negSucc 55347964966556, Int.ofNat 48488565565085, Int.negSucc 27132219117694, Int.negSucc 21219131515, Int.ofNat 24079913308103, Int.negSucc 35812789407527,
    Int.ofNat 32081605323735, Int.negSucc 16195947585846, Int.negSucc 4520483921425, Int.ofNat 19568593153502, Int.negSucc 23227332601509, Int.ofNat 15241761787217, Int.negSucc 633962149899, Int.negSucc 11350334697872,
    Int.ofNat 15132177330019, Int.negSucc 10007565263951, Int.negSucc 291375291089, Int.ofNat 8218421921536, Int.negSucc 9367008692811, Int.ofNat 4818918144670, Int.ofNat 2205336089758, Int.negSucc 6456126316365,
    Int.ofNat 4943259460803, Int.negSucc 615516997798, Int.negSucc 2809088974835, Int.ofNat 3968610229159, Int.negSucc 2042430231223, Int.negSucc 1339317640014, Int.ofNat 2952748700232, Int.negSucc 1687014049628,
    Int.negSucc 576492904777, Int.ofNat 1674879120187, Int.negSucc 584379112374, Int.negSucc 211321490232, Int.ofNat 1347661186, Int.negSucc 215479906874, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 54295633471555, Int.negSucc 108410739355909, Int.ofNat 108538521957944, Int.negSucc 108010044077494, Int.ofNat 107162208957886, Int.negSucc 104818096893349, Int.ofNat 100996938756132, Int.negSucc 94501055199894,
    Int.ofNat 85168505615082, Int.negSucc 72174967795027, Int.ofNat 55510196285335, Int.negSucc 35336575146806, Int.ofNat 12272624292318, Int.ofNat 11938187368582, Int.negSucc 35767663765766, Int.ofNat 55925553781834,
    Int.negSucc 70494482270943, Int.ofNat 76011945064358, Int.negSucc 71830595752428, Int.ofNat 56933419158763, Int.negSucc 33832438343155, Int.ofNat 5920810395071, Int.ofNat 21417248794390, Int.negSucc 42041686190282,
    Int.ofNat 51842141119640, Int.negSucc 47641523808791, Int.ofNat 31716573375733, Int.negSucc 8211909601742, Int.negSucc 15133066694415, Int.ofNat 30809507200389, Int.negSucc 34515336594142, Int.ofNat 25056820463898,
    Int.negSucc 7768122982520, Int.negSucc 10227693300639, Int.ofNat 21538521589499, Int.negSucc 21437911077641, Int.ofNat 12039212195029, Int.ofNat 1656193704636, Int.negSucc 12388159101603, Int.ofNat 14590088732408,
    Int.negSucc 9096147458530, Int.negSucc 419912134951, Int.ofNat 8218421921536, Int.negSucc 9284484294772, Int.ofNat 4906636378688, Int.ofNat 1405549239875, Int.negSucc 6033252052969, Int.ofNat 5558015332250,
    Int.negSucc 1403778888062, Int.negSucc 2288633470342, Int.ofNat 3934014137759, Int.negSucc 2908104963949, Int.negSucc 356754821136, Int.ofNat 3107714572749, Int.negSucc 2565859433489, Int.negSucc 205940182280,
    Int.ofNat 1835482208714, Int.negSucc 789752957034, Int.negSucc 23693780831, Int.ofNat 1880457468, Int.negSucc 305680798124, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22868630120818, Int.ofNat 44695513409769, Int.negSucc 42406574959484, Int.ofNat 37957168094476, Int.negSucc 32153175276007, Int.ofNat 24061417886926, Int.negSucc 14592298142512, Int.ofNat 2964743611931,
    Int.ofNat 9614742828081, Int.negSucc 23513190730213, Int.ofNat 37077166480146, Int.negSucc 50031210285365, Int.ofNat 60373053917622, Int.negSucc 67241967764117, Int.ofNat 68896766168988, Int.negSucc 64493677414464,
    Int.ofNat 53716282299994, Int.negSucc 36794600794207, Int.ofNat 15936028938356, Int.ofNat 6861409565549, Int.negSucc 27198468241865, Int.ofNat 42232684255227, Int.negSucc 48167742888893, Int.ofNat 44046926735642,
    Int.negSucc 30534732178428, Int.ofNat 10651364167532, Int.ofNat 9862550837409, Int.negSucc 26123824176264, Int.ofNat 32793528114151, Int.negSucc 28760446913869, Int.ofNat 15834395652465, Int.ofNat 1288184311820,
    Int.negSucc 15331960047362, Int.ofNat 21991498371633, Int.negSucc 18698112286457, Int.ofNat 7898013040297, Int.ofNat 4357292555100, Int.negSucc 13146804854815, Int.ofNat 14001761171000, Int.negSucc 7720680834997,
    Int.negSucc 1003573602392, Int.ofNat 8151617256605, Int.negSucc 9367008692811, Int.ofNat 4906636378688, Int.ofNat 1080069534231, Int.negSucc 5634753023357, Int.ofNat 6086989176109, Int.negSucc 2220650867620,
    Int.negSucc 2086030091519, Int.ofNat 4068668718738, Int.negSucc 3341834459338, Int.ofNat 350903067737, Int.ofNat 2932189770277, Int.negSucc 3131610061356, Int.ofNat 314097691597, Int.ofNat 1754034870639,
    Int.negSucc 1024777713963, Int.ofNat 272342847371, Int.ofNat 2521522515, Int.negSucc 416837451988, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18764827410025, Int.ofNat 38139413058797, Int.negSucc 39705074978522, Int.ofNat 42373151280163, Int.negSucc 45691043325162, Int.ofNat 49717621881406, Int.negSucc 53712005927160, Int.ofNat 57657488043837,
    Int.negSucc 60460133266716, Int.ofNat 62085770059514, Int.negSucc 61169089757332, Int.ofNat 57846974603099, Int.negSucc 50833486463107, Int.ofNat 40787674988589, Int.negSucc 27130179809713, Int.ofNat 11396134432787,
    Int.ofNat 5677978434761, Int.negSucc 21772240106942, Int.ofNat 34884096238089, Int.negSucc 42956995363854, Int.ofNat 43984365974135, Int.negSucc 38014812674893, Int.ofNat 25045733755222, Int.negSucc 8308970048523,
    Int.negSucc 9383056921895, Int.ofNat 23457694299084, Int.negSucc 30518360744538, Int.ofNat 29157090404800, Int.negSucc 19276330996366, Int.ofNat 5078409672314, Int.ofNat 9555989203534, Int.negSucc 19179297303599,
    Int.ofNat 20698933849722, Int.negSucc 14715896286099, Int.ofNat 3299893513652, Int.ofNat 7546026437459, Int.negSucc 13682231898997, Int.ofNat 13125291518138, Int.negSucc 6105278657603, Int.negSucc 2339006909367,
    Int.ofNat 8363380442233, Int.negSucc 9395305890523, Int.ofNat 4818918144670, Int.ofNat 1405549239875, Int.negSucc 5634753023357, Int.ofNat 6301204000823, Int.negSucc 2767589121394, Int.negSucc 2093321854465,
    Int.ofNat 4361430732767, Int.negSucc 3416294535322, Int.ofNat 662380364877, Int.ofNat 2504778685130, Int.negSucc 3303496699600, Int.ofNat 934204167807, Int.ofNat 1415036437026, Int.negSucc 1277040506729,
    Int.ofNat 671295619004, Int.ofNat 3249962352, Int.negSucc 546520214829, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26739195102029, Int.negSucc 53198393721423, Int.ofNat 52852535021246, Int.negSucc 51832357105123, Int.ofNat 50472118987979, Int.negSucc 48127245531057, Int.ofNat 44956698075718, Int.negSucc 40416074999497,
    Int.ofNat 34523829166260, Int.negSucc 27057973183291, Int.ofNat 18002586926281, Int.negSucc 7749196808992, Int.negSucc 3599319636791, Int.ofNat 14807939882247, Int.negSucc 25576042760375, Int.ofNat 33930797318959,
    Int.negSucc 39569771092994, Int.ofNat 40515711038129, Int.negSucc 37025859203924, Int.ofNat 28414679993028, Int.negSucc 16078557191702, Int.ofNat 1649900928983, Int.ofNat 12594207937771, Int.negSucc 23313750676108,
    Int.ofNat 29027763473335, Int.negSucc 27392182713224, Int.ofNat 19726890251149, Int.negSucc 7387107929310, Int.negSucc 5904351634486, Int.ofNat 15979360292873, Int.negSucc 20552164811404, Int.ofNat 17463426540157,
    Int.negSucc 9055302366502, Int.negSucc 1734465723007, Int.ofNat 10766197200606, Int.negSucc 13936148204538, Int.ofNat 11331373905949, Int.negSucc 3931591453120, Int.negSucc 4311223808941, Int.ofNat 8973925818660,
    Int.negSucc 8941909956192, Int.ofNat 4261353759280, Int.ofNat 2205336089758, Int.negSucc 6033252052969, Int.ofNat 6086989176109, Int.negSucc 2767589121394, Int.negSucc 2125046986672, Int.ofNat 4605006439555,
    Int.negSucc 3326316979823, Int.ofNat 671581646187, Int.ofNat 1987131439069, Int.negSucc 3148400224449, Int.ofNat 1573038745671, Int.ofNat 874691658421, Int.negSucc 1528606203849, Int.ofNat 1145519655894,
    Int.ofNat 4027127263, Int.negSucc 689090705654, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5011193750462, Int.ofNat 9350074649411, Int.negSucc 8286232803638, Int.ofNat 5873438770070, Int.negSucc 3082260223398, Int.negSucc 1024250511395, Int.ofNat 5406968148132, Int.negSucc 10901364789742,
    Int.ofNat 16348952176469, Int.negSucc 22356134722601, Int.ofNat 27651281564440, Int.negSucc 32488271024294, Int.ofNat 35635537519981, Int.negSucc 36976114525629, Int.ofNat 35702066053767, Int.negSucc 31517965787244,
    Int.ofNat 24609605377377, Int.negSucc 14888713818873, Int.ofNat 3959239122828, Int.ofNat 7757525297316, Int.negSucc 17574625873167, Int.ofNat 24792196656333, Int.negSucc 27150992328151, Int.ofNat 24558141022605,
    Int.negSucc 17200051659702, Int.ofNat 6344087570260, Int.ofNat 4875233103925, Int.negSucc 14510951326282, Int.ofNat 19111438225792, Int.negSucc 18156052608314, Int.ofNat 11831557449370, Int.negSucc 2119436901487,
    Int.negSucc 6898036278576, Int.ofNat 12914072807446, Int.negSucc 13208265137830, Int.ofNat 8288830107339, Int.negSucc 898631605518, Int.negSucc 6322262397671, Int.ofNat 9517189618762, Int.negSucc 7800841852278,
    Int.ofNat 2943922573946, Int.ofNat 3111360404933, Int.negSucc 6456126316365, Int.ofNat 5558015332250, Int.negSucc 2220650867620, Int.negSucc 2093321854465, Int.ofNat 4605006439555, Int.negSucc 3269032911591,
    Int.ofNat 591898639122, Int.ofNat 1571840715066, Int.negSucc 2852002956108, Int.ofNat 2131283314614, Int.ofNat 255392273707, Int.negSucc 1757789561965, Int.ofNat 1645741768206, Int.ofNat 4798279292,
    Int.negSucc 835705749410, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 14085745355398, Int.ofNat 28400877051033, Int.negSucc 28848408143260, Int.ofNat 29696546651970, Int.negSucc 30575730069247, Int.ofNat 31671501161341, Int.negSucc 32414030438002, Int.ofNat 33051532047904,
    Int.negSucc 32772944189287, Int.ofNat 31965302509445, Int.negSucc 29618453691675, Int.ofNat 26365351364685, Int.negSucc 21176706683686, Int.ofNat 15048466119779, Int.negSucc 7252257710081, Int.negSucc 825579467062,
    Int.ofNat 9278656564097, Int.negSucc 16576478018562, Int.ofNat 22105987377236, Int.negSucc 24853301839173, Int.ofNat 23952920501988, Int.negSucc 19782919232171, Int.ofNat 12094179992988, Int.negSucc 2979219744930,
    Int.negSucc 6641424537506, Int.ofNat 14109352642395, Int.negSucc 17972603138755, Int.ofNat 17394434319865, Int.negSucc 12022914500754, Int.ofNat 4180932827636, Int.ofNat 4571866462625, Int.negSucc 10933054273181,
    Int.ofNat 13025165018493, Int.negSucc 10721761371034, Int.ofNat 4372479350457, Int.ofNat 2593931110279, Int.negSucc 7744219086704, Int.ofNat 9299316588534, Int.negSucc 6139993134376, Int.ofNat 1052296303112,
    Int.ofNat 3879927696032, Int.negSucc 6514312041808, Int.ofNat 4943259460803, Int.negSucc 1403778888062, Int.negSucc 2086030091519, Int.ofNat 4361430732767, Int.negSucc 3326316979823, Int.ofNat 591898639122,
    Int.ofNat 1413705112945, Int.negSucc 2631752536993, Int.ofNat 2513007482644, Int.negSucc 284722267560, Int.negSucc 1942084815852, Int.ofNat 2107643096939, Int.ofNat 5498028356, Int.negSucc 974990040979,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11740556564297, Int.negSucc 23141962108820, Int.ofNat 22809837618848, Int.negSucc 21763712045718, Int.ofNat 20617193889044, Int.negSucc 18671934051446, Int.ofNat 16447215240636, Int.negSucc 13362487655696,
    Int.ofNat 9831574945714, Int.negSucc 5532185402006, Int.ofNat 771516069593, Int.ofNat 4348443192384, Int.negSucc 9632003459642, Int.ofNat 14437235530758, Int.negSucc 18723233101117, Int.ofNat 21380959890127,
    Int.negSucc 22643090277123, Int.ofNat 21329632006460, Int.negSucc 18112291065467, Int.ofNat 12423461612480, Int.negSucc 5405707616361, Int.negSucc 2313495935667, Int.ofNat 9511624734920, Int.negSucc 14542251041035,
    Int.ofNat 16977093114948, Int.negSucc 15411775344137, Int.ofNat 10939999277716, Int.negSucc 3933727080947, Int.negSucc 3540278618028, Int.ofNat 9311171055210, Int.negSucc 12350821911939, Int.ofNat 10969541507600,
    Int.negSucc 6581096925356, Int.ofNat 328348199394, Int.ofNat 5590359541672, Int.negSucc 8328356320768, Int.ofNat 8041882365487, Int.negSucc 4241104405462, Int.negSucc 900099162823, Int.ofNat 4531368400532,
    Int.negSucc 6136007439958, Int.ofNat 4356236617349, Int.negSucc 615516997798, Int.negSucc 2288633470342, Int.ofNat 4068668718738, Int.negSucc 3416294535322, Int.ofNat 671581646187, Int.ofNat 1571840715066,
    Int.negSucc 2631752536993, Int.ofNat 2648708342526, Int.negSucc 598853897452, Int.negSucc 2061744731030, Int.ofNat 2463729533245, Int.ofNat 6059051657, Int.negSucc 1094376576609, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2049994034491, Int.negSucc 4491622926494, Int.ofNat 4918718402738, Int.negSucc 6116634268174, Int.ofNat 7298550360584, Int.negSucc 9194289593057, Int.ofNat 10946448460620, Int.negSucc 13257950016544,
    Int.ofNat 15187657114566, Int.negSucc 17361684704995, Int.ofNat 18796626420840, Int.negSucc 19977599265546, Int.ofNat 20019195364673, Int.negSucc 19218476375010, Int.ofNat 17050777547711, Int.negSucc 13630446242014,
    Int.ofNat 9121464920366, Int.negSucc 3517115584965, Int.negSucc 2138587584153, Int.ofNat 7916308108519, Int.negSucc 12152625490975, Int.ofNat 15024189587486, Int.negSucc 15142592741695, Int.ofNat 12925473760348,
    Int.negSucc 8416703323005, Int.ofNat 2276648721420, Int.ofNat 3659103203410, Int.negSucc 8884588527967, Int.ofNat 11155657237520, Int.negSucc 10705847220696, Int.ofNat 7280538201528, Int.negSucc 1813166391163,
    Int.negSucc 3269162234696, Int.ofNat 7351007322432, Int.negSucc 8103359516835, Int.ofNat 6026063063620, Int.negSucc 2181015090871, Int.negSucc 2542767057066, Int.ofNat 5171879694406, Int.negSucc 5526152557903,
    Int.ofNat 3665391261633, Int.ofNat 83347267114, Int.negSucc 2809088974835, Int.ofNat 3934014137759, Int.negSucc 3341834459338, Int.ofNat 662380364877, Int.ofNat 1987131439069, Int.negSucc 2852002956108,
    Int.ofNat 2513007482644, Int.negSucc 598853897452, Int.negSucc 2103236529441, Int.ofNat 2657759852129, Int.ofNat 6422594757, Int.negSucc 1181926702738, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8875884543415, Int.ofNat 17794554578913, Int.negSucc 17815445923166, Int.ofNat 17900153918387, Int.negSucc 17853497671996, Int.ofNat 17807046948910, Int.negSucc 17416621621756, Int.ofNat 16931859872488,
    Int.negSucc 15816766857099, Int.ofNat 14517644077293, Int.negSucc 12308056733161, Int.ofNat 9905574755262, Int.negSucc 6468991415745, Int.ofNat 3020243927058, Int.ofNat 1234017373868, Int.negSucc 5050082201022,
    Int.ofNat 8961068026156, Int.negSucc 11788169477419, Int.ofNat 13647219194213, Int.negSucc 13929269721263, Int.ofNat 12363996081054, Int.negSucc 9432465580237, Int.ofNat 4741816036880, Int.ofNat 79247695245,
    Int.negSucc 5207959049484, Int.ofNat 8739837708694, Int.negSucc 10523918509569, Int.ofNat 9948780389627, Int.negSucc 6792526283614, Int.ofNat 2629931337982, Int.ofNat 2470312803948, Int.negSucc 6046104357279,
    Int.ofNat 7737924502137, Int.negSucc 6996193137180, Int.ofNat 3641912102242, Int.ofNat 132135716322, Int.negSucc 3859270579910, Int.ofNat 5695239898967, Int.negSucc 4825606400767, Int.ofNat 2599972973899,
    Int.ofNat 875867341314, Int.negSucc 3539470988101, Int.ofNat 3968610229159, Int.negSucc 2908104963949, Int.ofNat 350903067737, Int.ofNat 2504778685130, Int.negSucc 3148400224449, Int.ofNat 2131283314614,
    Int.negSucc 284722267560, Int.negSucc 2061744731030, Int.ofNat 2657759852129, Int.ofNat 6548527987, Int.negSucc 1228276769512, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4048389120736, Int.negSucc 7739141579562, Int.ofNat 7611501559323, Int.negSucc 6763513998289, Int.ofNat 6111436499750, Int.negSucc 4738153880606, Int.ofNat 3507358311033, Int.negSucc 1601865302616,
    Int.negSucc 202968579803, Int.ofNat 2521005997318, Int.negSucc 4724927121516, Int.ofNat 7094430842474, Int.negSucc 9243460655196, Int.ofNat 11001019645781, Int.negSucc 12348267633152, Int.ofNat 12641525975763,
    Int.negSucc 12356188273150, Int.ofNat 10541337919207, Int.negSucc 8205038275044, Int.ofNat 4471867120565, Int.negSucc 685774931359, Int.negSucc 3486819091220, Int.ofNat 6907288033289, Int.negSucc 9137070996374,
    Int.ofNat 9987050455572, Int.negSucc 8567908577151, Int.ofNat 6030490769855, Int.negSucc 1836403212275, Int.negSucc 2175103535117, Int.ofNat 5583973243638, Int.negSucc 7468722480416, Int.ofNat 6852904467147,
    Int.negSucc 4783366227663, Int.ofNat 1020806340777, Int.ofNat 2589133763418, Int.negSucc 4904231701802, Int.ofNat 5700049167874, Int.negSucc 3874743458788, Int.ofNat 1017705663394, Int.ofNat 1929620797126,
    Int.negSucc 4162399789917, Int.ofNat 3930417688580, Int.negSucc 2042430231223, Int.negSucc 356754821136, Int.ofNat 2932189770277, Int.negSucc 3303496699600, Int.ofNat 1573038745671, Int.ofNat 255392273707,
    Int.negSucc 1942084815852, Int.ofNat 2463729533245, Int.ofNat 6422594757, Int.negSucc 1228276769512, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3609513267052, Int.negSucc 7439832892836, Int.ofNat 7550871189927, Int.negSucc 8100973780878, Int.ofNat 8476183857884, Int.negSucc 9275366213745, Int.ofNat 9764546054157, Int.negSucc 10630568459444,
    Int.ofNat 10981896592480, Int.negSucc 11609227497051, Int.ofNat 11473752461649, Int.negSucc 11454765585767, Int.ofNat 10459560065249, Int.negSucc 9398983984764, Int.ofNat 7327326599518, Int.negSucc 5077540419684,
    Int.ofNat 2135456842347, Int.ofNat 909465810905, Int.negSucc 3886807557418, Int.ofNat 6649766798295, Int.negSucc 8328588069589, Int.ofNat 9369404617939, Int.negSucc 8613324829845, Int.ofNat 7042188823886,
    Int.negSucc 3974773807836, Int.ofNat 510193562403, Int.ofNat 2939092220184, Int.negSucc 5854586419951, Int.ofNat 6988172848797, Int.negSucc 6862075046690, Int.ofNat 4669793591363, Int.negSucc 1541635804274,
    Int.negSucc 1739234953213, Int.ofNat 4621079576040, Int.negSucc 5419910786409, Int.ofNat 4754067174371, Int.negSucc 2372232006667, Int.negSucc 885350972193, Int.ofNat 3117207844168, Int.negSucc 4306834297183,
    Int.ofNat 3476903300204, Int.negSucc 850729108781, Int.negSucc 1339317640014, Int.ofNat 3107714572749, Int.negSucc 3131610061356, Int.ofNat 934204167807, Int.ofNat 874691658421, Int.negSucc 1757789561965,
    Int.ofNat 2107643096939, Int.ofNat 6059051657, Int.negSucc 1181926702738, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5019172404224, Int.ofNat 9848625179059, Int.negSucc 9908731973789, Int.ofNat 9583676468943, Int.negSucc 9449263235738, Int.ofNat 8918485399892, Int.negSucc 8463594859312, Int.ofNat 7615217344683,
    Int.negSucc 6686584703945, Int.ofNat 5417490560203, Int.negSucc 3906278991711, Int.ofNat 2207867477999, Int.negSucc 163758584102, Int.negSucc 1768855252967, Int.ofNat 4011483006081, Int.negSucc 5703080499572,
    Int.ofNat 7475769865679, Int.negSucc 8233956974180, Int.ofNat 8696959076714, Int.negSucc 7918362729174, Int.ofNat 6521265290696, Int.negSucc 4205440438533, Int.ofNat 1300813620344, Int.ofNat 1551763967387,
    Int.negSucc 4437772413536, Int.ofNat 6089487402250, Int.negSucc 6943868424945, Int.ofNat 6111792095743, Int.negSucc 4082135578588, Int.ofNat 1346935290397, Int.ofNat 1930720181185, Int.negSucc 4104466915517,
    Int.ofNat 5423631120983, Int.negSucc 4890582118596, Int.ofNat 2796437960816, Int.negSucc 289175263907, Int.negSucc 2602427547901, Int.ofNat 3988508219435, Int.negSucc 3754363184617, Int.ofNat 2418437698918,
    Int.ofNat 416939584714, Int.negSucc 2295428892677, Int.ofNat 2952748700232, Int.negSucc 2565859433489, Int.ofNat 314097691597, Int.ofNat 1415036437026, Int.negSucc 1528606203849, Int.ofNat 1645741768206,
    Int.ofNat 5498028356, Int.negSucc 1094376576609, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 349791366201, Int.negSucc 440739821249, Int.ofNat 397256016808, Int.ofNat 169463504045, Int.negSucc 503895574302, Int.ofNat 1369852251656, Int.negSucc 1964866442725, Int.ofNat 3077795596244,
    Int.negSucc 3852759202763, Int.ofNat 5072606776352, Int.negSucc 5858212182249, Int.ofNat 6917607324311, Int.negSucc 7435692224104, Int.ofNat 7944327235999, Int.negSucc 7847542208813, Int.ofNat 7393892274868,
    Int.negSucc 6406251259455, Int.ofNat 4788537422428, Int.negSucc 2940024822401, Int.ofNat 466216038035, Int.ofNat 1696302115140, Int.negSucc 4054613962967, Int.ofNat 5517995075597, Int.negSucc 6431013168702,
    Int.ofNat 6235103920606, Int.negSucc 4902973822239, Int.ofNat 2985417352822, Int.negSucc 131120727236, Int.negSucc 2201193847226, Int.ofNat 4334277057715, Int.negSucc 5142730379283, Int.ofNat 4542789703759,
    Int.negSucc 3065804358410, Int.ofNat 322036223041, Int.ofNat 1888205982802, Int.negSucc 3575611039079, Int.ofNat 4044293218348, Int.negSucc 2566554333887, Int.ofNat 886054999222, Int.ofNat 1468815691122,
    Int.negSucc 2886816598450, Int.ofNat 2489117043363, Int.negSucc 1687014049628, Int.negSucc 205940182280, Int.ofNat 1754034870639, Int.negSucc 1277040506729, Int.ofNat 1145519655894, Int.ofNat 4798279292,
    Int.negSucc 974990040979, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r0_e0_M : List (List Int) := bx_LHB_3_r0_e0_p0 ++ bx_LHB_3_r0_e0_p1 ++ bx_LHB_3_r0_e0_p2 ++ bx_LHB_3_r0_e0_p3 ++ bx_LHB_3_r0_e0_p4 ++ bx_LHB_3_r0_e0_p5 ++ bx_LHB_3_r0_e0_p6
private def bx_LHB_3_r0_e0 : List (List Int) × Nat := (bx_LHB_3_r0_e0_M, 1281178850192840)
private def bx_LHB_3_r0 : List (List (List Int) × Nat) := [bx_LHB_3_r0_e0]

private def bx_LHB_3_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 205111802832924640, Int.negSucc 210239682275020093, Int.negSucc 279772947759785105, Int.ofNat 795302062556296813, Int.negSucc 1071352551025090741, Int.ofNat 988490302649345315, Int.negSucc 624093520307839126, Int.ofNat 187282375457044926,
    Int.ofNat 110861180858704356, Int.negSucc 167710075657885766, Int.ofNat 20406991066416437, Int.ofNat 204373117428517895, Int.negSucc 376410292630124277, Int.ofNat 427429350994255318, Int.negSucc 365693190253068835, Int.ofNat 246739731769485303,
    Int.negSucc 130112723143757840, Int.ofNat 50145013676667448, Int.negSucc 11100503922324536, Int.negSucc 603166560914099, Int.ofNat 1028243518997139, Int.ofNat 81339983591800, Int.negSucc 4686954622656, Int.negSucc 466890790320479,
    Int.ofNat 370888543331337, Int.ofNat 215983074409949, Int.negSucc 642574058228533, Int.ofNat 510840019606616, Int.ofNat 9826924550463, Int.negSucc 448348875770638, Int.ofNat 478825285760499, Int.negSucc 152376647041535,
    Int.negSucc 215199225211764, Int.ofNat 338198794200734, Int.negSucc 178131837994630, Int.negSucc 74913998854593, Int.ofNat 201436544788137, Int.negSucc 134678649511085, Int.negSucc 19299655901421, Int.ofNat 110626505013229,
    Int.negSucc 82660603573831, Int.negSucc 5153492350347, Int.ofNat 59631288792136, Int.negSucc 44312924730393, Int.negSucc 4382927878298, Int.ofNat 32066220266689, Int.negSucc 21109293015874, Int.negSucc 5299636008745,
    Int.ofNat 17228162209356, Int.negSucc 8375985653288, Int.negSucc 5223291493743, Int.ofNat 8636930524065, Int.negSucc 2329403785669, Int.negSucc 4038452604469, Int.ofNat 4047155253736, Int.ofNat 240601418565,
    Int.negSucc 2824669873663, Int.ofNat 1376971610357, Int.ofNat 1138612565468, Int.negSucc 1471858032542, Int.negSucc 27671830978, Int.ofNat 946636672274, Int.negSucc 424380557726, Int.negSucc 364887693899,
    Int.ofNat 407737699935, Int.negSucc 44424850715, Int.negSucc 171007818784, Int.ofNat 198417724481, Int.negSucc 82029869491, Int.negSucc 128653609160, Int.ofNat 73589007429, Int.negSucc 35857914122,
    Int.ofNat 36274744604, Int.ofNat 42810115440, Int.ofNat 4972075221, Int.ofNat 23074338673, Int.negSucc 88461502, Int.ofNat 5066478464, Int.negSucc 97545389, Int.ofNat 626460394
],
  [
    Int.negSucc 210239682275020093, Int.ofNat 57096636896580624, Int.ofNat 826205920188761573, Int.negSucc 1733541486632953415, Int.ofNat 2173454300275382096, Int.negSucc 1935187083015875705, Int.ofNat 1181912687099900308, Int.negSucc 321387181187911784,
    Int.negSucc 244806070067104525, Int.ofNat 330998348499754886, Int.negSucc 22407158883430122, Int.negSucc 426871001230083749, Int.ofNat 762303513383168538, Int.negSucc 854602290108756926, Int.ofNat 725005209045654258, Int.negSucc 485627784197343887,
    Int.ofNat 254049033272387419, Int.negSucc 96754509789962468, Int.ofNat 20768434993892428, Int.ofNat 1535604847831952, Int.negSucc 2041942092248598, Int.negSucc 187225741554073, Int.negSucc 3002308982038, Int.ofNat 942128448602273,
    Int.negSucc 727670336084751, Int.negSucc 452385607989114, Int.ofNat 1291121897583594, Int.negSucc 1009883866421344, Int.negSucc 36682680064691, Int.ofNat 904822494389469, Int.negSucc 952866760585268, Int.ofNat 293704029952513,
    Int.ofNat 437935989476037, Int.negSucc 675760054806769, Int.ofNat 350187356057192, Int.ofNat 155186660672646, Int.negSucc 403557238450707, Int.ofNat 266250774679734, Int.ofNat 41883334055627, Int.negSucc 221989331508011,
    Int.ofNat 163706810988850, Int.ofNat 12160233799730, Int.negSucc 119742984248085, Int.ofNat 87728524317041, Int.ofNat 9786432414870, Int.negSucc 64355678127863, Int.ofNat 41698607628640, Int.ofNat 11187134756783,
    Int.negSucc 34510837190576, Int.ofNat 16387737142296, Int.ofNat 10758775014682, Int.negSucc 17246900342710, Int.ofNat 4346570911292, Int.ofNat 8219727066034, Int.negSucc 7929728263491, Int.negSucc 679231237244,
    Int.ofNat 5624502051595, Int.negSucc 2547003896676, Int.negSucc 2327106362095, Int.ofNat 2719913910001, Int.ofNat 81821015624, Int.negSucc 1686123238187, Int.ofNat 870449434679, Int.ofNat 536286594816,
    Int.negSucc 930456244067, Int.ofNat 204816709575, Int.ofNat 513119771160, Int.negSucc 403216297546, Int.negSucc 20831179403, Int.ofNat 63915641371, Int.negSucc 222326410832, Int.ofNat 125196029654,
    Int.ofNat 46400378897, Int.ofNat 31103933508, Int.ofNat 73428330172, Int.ofNat 1855992998, Int.ofNat 23365710612, Int.negSucc 355681548, Int.ofNat 3767674102, Int.negSucc 75876004
],
  [
    Int.negSucc 279772947759785105, Int.ofNat 826205920188761573, Int.negSucc 1454864957284337230, Int.ofNat 2039686918474800468, Int.negSucc 2193116501145912055, Int.ofNat 1778672282663594273, Int.negSucc 979220390311017599, Int.ofNat 170747785604517733,
    Int.ofNat 303270552928367047, Int.negSucc 310709161184252155, Int.negSucc 34972952840150989, Int.ofNat 480083568699453852, Int.negSucc 788464859333471320, Int.ofNat 851989601654855692, Int.negSucc 705031058655322454, Int.ofNat 462082385154086150,
    Int.negSucc 235920866637054343, Int.ofNat 86567639219305780, Int.negSucc 16740445920327161, Int.negSucc 2406879284256674, Int.ofNat 1970345508524977, Int.ofNat 259772337815342, Int.ofNat 41960372125430, Int.negSucc 965288886167163,
    Int.ofNat 683672334304700, Int.ofNat 512717838166633, Int.negSucc 1306590357165998, Int.ofNat 972502091892925, Int.ofNat 88036219129884, Int.negSucc 928290306041986, Int.ofNat 937279956039767, Int.negSucc 259888689242383,
    Int.negSucc 460694203072256, Int.ofNat 673738538903928, Int.negSucc 331824066710455, Int.negSucc 171363557552269, Int.ofNat 405958203854249, Int.negSucc 257318364630107, Int.negSucc 51447735649888, Int.ofNat 224376688922182,
    Int.negSucc 159467468014969, Int.negSucc 17220394340620, Int.ofNat 121061822596589, Int.negSucc 85613537445368, Int.negSucc 12222314903071, Int.ofNat 64841599982573, Int.negSucc 40576350969039, Int.negSucc 12220749566836,
    Int.ofNat 34564670301744, Int.negSucc 15828101669734, Int.negSucc 11119275737187, Int.ofNat 17148131555907, Int.negSucc 4169064736556, Int.negSucc 8308533495255, Int.ofNat 7929514983339, Int.ofNat 727643388314,
    Int.negSucc 5682692830531, Int.ofNat 2614441318719, Int.ofNat 2368034058638, Int.negSucc 2902886787495, Int.negSucc 128777614426, Int.ofNat 1906201679287, Int.negSucc 812915795564, Int.negSucc 758361192224,
    Int.ofNat 810296182913, Int.negSucc 66640839657, Int.negSucc 351228258889, Int.ofNat 388866031790, Int.negSucc 157190151645, Int.negSucc 260227439065, Int.ofNat 148053448978, Int.negSucc 67930943881,
    Int.ofNat 71242654540, Int.ofNat 85990476788, Int.ofNat 9548908004, Int.ofNat 45481175753, Int.negSucc 206023986, Int.ofNat 9878436974, Int.negSucc 191503527, Int.ofNat 1209838259
],
  [
    Int.ofNat 795302062556296813, Int.negSucc 1733541486632953415, Int.ofNat 2039686918474800468, Int.negSucc 2225709182540669965, Int.ofNat 2042946982369778998, Int.negSucc 1449628638681917922, Int.ofNat 645937854746874795, Int.ofNat 45038802594769543,
    Int.negSucc 365170306764296997, Int.ofNat 255833124995639767, Int.ofNat 135751387093311078, Int.negSucc 563869529683414719, Int.ofNat 824287852209068845, Int.negSucc 841766320773657101, Int.ofNat 669304178116972895, Int.negSucc 423079758594908139,
    Int.ofNat 207109690030539873, Int.negSucc 70968577940935741, Int.ofNat 10882377382385489, Int.ofNat 3505161840342703, Int.negSucc 1775276930041396, Int.negSucc 370881468830221, Int.negSucc 114371511162266, Int.ofNat 997929488791774,
    Int.negSucc 604503109056934, Int.negSucc 611606623306770, Int.ofNat 1326489917101001, Int.negSucc 906578194103130, Int.negSucc 172453565631470, Int.ofNat 963391027969461, Int.negSucc 908306652798628, Int.ofNat 203512148719479,
    Int.ofNat 496287691235182, Int.negSucc 667949743512115, Int.ofNat 300475468030357, Int.ofNat 197345647562057, Int.negSucc 408332505510587, Int.ofNat 241526129301132, Int.ofNat 67235705295222, Int.negSucc 227528804962630,
    Int.ofNat 151626956825710, Int.ofNat 25844589439318, Int.negSucc 122999800586406, Int.ofNat 81529262107754, Int.ofNat 16625302297958, Int.negSucc 65615857508573, Int.ofNat 38348070691709, Int.ofNat 14384625023625,
    Int.negSucc 34661143528197, Int.ofNat 14523086283564, Int.ofNat 12077824343708, Int.negSucc 16974343048567, Int.ofNat 3367468409324, Int.ofNat 8676277244143, Int.negSucc 7595055045581, Int.negSucc 1174220612294,
    Int.ofNat 5691887691967, Int.negSucc 2264522251442, Int.negSucc 2517359055413, Int.ofNat 2635276226169, Int.ofNat 242123964517, Int.negSucc 1708553998224, Int.ofNat 784495793662, Int.ofNat 587817133815,
    Int.negSucc 908839983049, Int.ofNat 169077495981, Int.ofNat 526923009689, Int.negSucc 397424115240, Int.negSucc 39922163840, Int.ofNat 72763281969, Int.negSucc 216832225255, Int.ofNat 123032345303,
    Int.ofNat 50675973916, Int.ofNat 29413693877, Int.ofNat 72333484198, Int.ofNat 1595861478, Int.ofNat 22428796434, Int.negSucc 355304393, Int.ofNat 3545402340, Int.negSucc 71623596
],
  [
    Int.negSucc 1071352551025090741, Int.ofNat 2173454300275382096, Int.negSucc 2193116501145912055, Int.ofNat 2042946982369778998, Int.negSucc 1611056093251848023, Int.ofNat 940466806089851751, Int.negSucc 231886669672673866, Int.negSucc 262584283614555891,
    Int.ofNat 382318423828693381, Int.negSucc 143735263231716129, Int.negSucc 280883749243867335, Int.ofNat 667866241003751424, Int.negSucc 857939057106031915, Int.ofNat 816224138402833549, Int.negSucc 615312509617019105, Int.ofNat 369643487536799546,
    Int.negSucc 169900020264434518, Int.ofNat 51939289928455006, Int.negSucc 4328155956780753, Int.negSucc 4405456280955656, Int.ofNat 1388939012149038, Int.ofNat 497044540512361, Int.ofNat 228616411801157, Int.negSucc 1029219094588207,
    Int.ofNat 482480320292382, Int.ofNat 744437001305586, Int.negSucc 1340625538411732, Int.ofNat 805952816033762, Int.ofNat 288390064351948, Int.negSucc 1004413039197209, Int.ofNat 861292068114769, Int.negSucc 123960204335886,
    Int.negSucc 542393755468968, Int.ofNat 655937427703489, Int.negSucc 255474473380381, Int.negSucc 232118526712921, Int.ofNat 409639910665839, Int.negSucc 218758779970176, Int.negSucc 88478388354922, Int.ofNat 230868323655297,
    Int.negSucc 140464463434823, Int.negSucc 37315035126873, Int.ofNat 125039299215763, Int.negSucc 75872251197622, Int.negSucc 22254936695093, Int.ofNat 66289784542157, Int.negSucc 35358928195200, Int.negSucc 16880912176617,
    Int.ofNat 34573324130490, Int.negSucc 12966532208189, Int.negSucc 13009121497115, Int.ofNat 16635757677413, Int.negSucc 2689221258130, Int.negSucc 8929053690815, Int.ofNat 7382265102425, Int.ofNat 1452385719453,
    Int.negSucc 5741101846914, Int.ofNat 2182375700436, Int.ofNat 2621471910928, Int.negSucc 2762574091566, Int.negSucc 345969125646, Int.ofNat 1932875703672, Int.negSucc 701801063369, Int.negSucc 838996229210,
    Int.ofNat 790667762389, Int.negSucc 374855377, Int.negSucc 376978332126, Int.ofNat 363484904617, Int.negSucc 136446590003, Int.negSucc 267919180866, Int.ofNat 150207837406, Int.negSucc 56627780536,
    Int.ofNat 67341877397, Int.ofNat 86880511457, Int.ofNat 8421158042, Int.ofNat 43484988242, Int.negSucc 283043691, Int.ofNat 9142720321, Int.negSucc 180592727, Int.ofNat 1087970540
],
  [
    Int.ofNat 988490302649345315, Int.negSucc 1935187083015875705, Int.ofNat 1778672282663594273, Int.negSucc 1449628638681917922, Int.ofNat 940466806089851751, Int.negSucc 346293099818578596, Int.negSucc 156096205056063633, Int.ofNat 396013141738407970,
    Int.negSucc 305745796572877116, Int.negSucc 38923396369942773, Int.ofNat 460391988787498100, Int.negSucc 773707823451474566, Int.ofNat 873740484675429553, Int.negSucc 767111998469345466, Int.ofNat 541709706440963179, Int.negSucc 304303094767552249,
    Int.ofNat 127683640628453738, Int.negSucc 32010492221487796, Int.negSucc 1638677330816880, Int.ofNat 4708760781170028, Int.negSucc 794776765747793, Int.negSucc 591895297467912, Int.negSucc 391873990271460, Int.ofNat 1042079733746770,
    Int.negSucc 308893759741302, Int.negSucc 903303560699428, Int.ofNat 1335953888597644, Int.negSucc 665242549249251, Int.negSucc 431077259235895, Int.ofNat 1042411994005712, Int.negSucc 790912941483785, Int.ofNat 22391397289319,
    Int.ofNat 593774895240104, Int.negSucc 633171648713498, Int.ofNat 195998296922544, Int.ofNat 273358720024483, Int.negSucc 406848089205837, Int.ofNat 187675502379968, Int.ofNat 114564874097903, Int.negSucc 232860710099031,
    Int.ofNat 124808620947493, Int.ofNat 51747395551570, Int.negSucc 126671916402668, Int.ofNat 67827472720698, Int.ofNat 29549123728847, Int.negSucc 66780656753027, Int.ofNat 31115836194425, Int.ofNat 20336306072620,
    Int.negSucc 34334945197494, Int.ofNat 10638805007841, Int.ofNat 14446007534556, Int.negSucc 16164939108255, Int.ofNat 1400944457922, Int.ofNat 9436389422299, Int.negSucc 6826059533709, Int.negSucc 2128647299519,
    Int.ofNat 5744029833466, Int.negSucc 1677674970190, Int.negSucc 2858390075551, Int.ofNat 2434093783011, Int.ofNat 555153950866, Int.negSucc 1731887240042, Int.ofNat 605665346380, Int.ofNat 682577059260,
    Int.negSucc 856426147184, Int.ofNat 97222351703, Int.ofNat 548975116356, Int.negSucc 383064011232, Int.negSucc 77063580633, Int.ofNat 89380929934, Int.negSucc 204758430951, Int.ofNat 118363840514,
    Int.ofNat 58648656805, Int.ofNat 26185161310, Int.ofNat 69987780241, Int.ofNat 1131637385, Int.ofNat 20621308649, Int.negSucc 349982265, Int.ofNat 3132338249, Int.negSucc 63546702
],
  [
    Int.negSucc 624093520307839126, Int.ofNat 1181912687099900308, Int.negSucc 979220390311017599, Int.ofNat 645937854746874795, Int.negSucc 231886669672673866, Int.negSucc 156096205056063633, Int.ofNat 386701864958148273, Int.negSucc 369476848983708379,
    Int.ofNat 110483087510974166, Int.ofNat 281896839746270101, Int.negSucc 648275962784633231, Int.ofNat 855751920952811176, Int.negSucc 855190796696811457, Int.ofNat 688519992928038790, Int.negSucc 450023615437807241, Int.ofNat 231634798932629732,
    Int.negSucc 84808581968789377, Int.ofNat 13903314058081295, Int.ofNat 5871636543957531, Int.negSucc 4183377184884843, Int.ofNat 63774992489553, Int.ofNat 592973772768630, Int.ofNat 599974373440858, Int.negSucc 1011179914038173,
    Int.ofNat 77192133949424, Int.ofNat 1073406530973375, Int.negSucc 1294844574671313, Int.ofNat 478724825694217, Int.ofNat 593328375647477, Int.negSucc 1066453674067535, Int.ofNat 691288635328704, Int.ofNat 99376543522805,
    Int.negSucc 644825481406908, Int.ofNat 595668246140222, Int.negSucc 122161183860089, Int.negSucc 318239439016976, Int.ofNat 397739463770767, Int.negSucc 148297568712914, Int.negSucc 143812100523211, Int.ofNat 232181624533450,
    Int.negSucc 104888450228498, Int.negSucc 67983393340307, Int.ofNat 126953594116850, Int.negSucc 57707013973027, Int.negSucc 37551315044380, Int.ofNat 66463863704999, Int.negSucc 25889693105456, Int.negSucc 23843761260864,
    Int.ofNat 33563167769576, Int.negSucc 7988883970224, Int.negSucc 15689495908724, Int.ofNat 15356829924802, Int.negSucc 227555053269, Int.negSucc 9705186142856, Int.ofNat 6311428368924, Int.ofNat 2595121116469,
    Int.negSucc 5700836460367, Int.ofNat 1427777462803, Int.ofNat 2975934734480, Int.negSucc 2473290699497, Int.negSucc 693134210900, Int.ofNat 1937015981992, Int.negSucc 507086200522, Int.negSucc 955035236636,
    Int.ofNat 744936925861, Int.ofNat 107732934125, Int.negSucc 413363662652, Int.ofNat 316765598872, Int.negSucc 101707991388, Int.negSucc 277172430889, Int.ofNat 152278045305, Int.negSucc 38077985624,
    Int.ofNat 60940580230, Int.ofNat 87657163748, Int.ofNat 6728352371, Int.ofNat 40193890136, Int.negSucc 380518668, Int.ofNat 8007072893, Int.negSucc 162231473, Int.ofNat 907813512
],
  [
    Int.ofNat 187282375457044926, Int.negSucc 321387181187911784, Int.ofNat 170747785604517733, Int.ofNat 45038802594769543, Int.negSucc 262584283614555891, Int.ofNat 396013141738407970, Int.negSucc 369476848983708379, Int.ofNat 159254189640830164,
    Int.ofNat 182784469974606744, Int.negSucc 544762763233681038, Int.ofNat 804705037511422745, Int.negSucc 886570460130844508, Int.ofNat 790124520663043360, Int.negSucc 580111760965189674, Int.ofNat 345901766157216440, Int.negSucc 158217081379945103,
    Int.ofNat 46034333800498074, Int.negSucc 5709216988888, Int.negSucc 7667574411805593, Int.ofNat 2874699238601193, Int.ofNat 638128521548249, Int.negSucc 438695474338968, Int.negSucc 829370450309679, Int.ofNat 905701758227266,
    Int.ofNat 212252851511584, Int.negSucc 1232592370768405, Int.ofNat 1198719648917838, Int.negSucc 245648560289520, Int.negSucc 762186937756270, Int.ofNat 1062679633939759, Int.negSucc 557746897965716, Int.negSucc 236211334982089,
    Int.ofNat 686829589480869, Int.negSucc 538141776432258, Int.ofNat 34720470130097, Int.ofNat 362484545332630, Int.negSucc 378524444155160, Int.ofNat 99856329791755, Int.ofNat 174640536189434, Int.negSucc 226872456207536,
    Int.ofNat 79783868266429, Int.ofNat 85675499602109, Int.negSucc 125203862207342, Int.ofNat 44873299349363, Int.ofNat 46481516139487, Int.negSucc 65225773827837, Int.ofNat 19336580764095, Int.ofNat 27926032992837,
    Int.negSucc 32353085536164, Int.ofNat 4607866598253, Int.ofNat 17247493201959, Int.negSucc 14345887242907, Int.negSucc 1490826626807, Int.ofNat 10176651696509, Int.negSucc 5459358727117, Int.negSucc 3439076189987,
    Int.ofNat 5618957299144, Int.negSucc 764330633890, Int.negSucc 3261948850962, Int.ofNat 2060968127549, Int.ofNat 996184619015, Int.negSucc 1713587435742, Int.ofNat 325789421996, Int.ofNat 801817357011,
    Int.negSucc 756791631176, Int.negSucc 9697702621, Int.ofNat 567978085878, Int.negSucc 355154548134, Int.negSucc 129469877377, Int.ofNat 111466672256, Int.negSucc 184264621356, Int.ofNat 110645181494,
    Int.ofNat 69126585919, Int.ofNat 21729361760, Int.ofNat 66139406704, Int.ofNat 562927702, Int.ofNat 18080244129, Int.negSucc 332972873, Int.ofNat 2586241374, Int.negSucc 52548285
]
]

private def bx_LHB_3_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 110861180858704356, Int.negSucc 244806070067104525, Int.ofNat 303270552928367047, Int.negSucc 365170306764296997, Int.ofNat 382318423828693381, Int.negSucc 305745796572877116, Int.ofNat 110483087510974166, Int.ofNat 182784469974606744,
    Int.negSucc 505531746254223136, Int.ofNat 765612836719349213, Int.negSucc 887541350612647660, Int.ofNat 846473410231115204, Int.negSucc 676423222183512805, Int.ofNat 449323125117208910, Int.negSucc 239076275645184956, Int.ofNat 91696663832827827,
    Int.negSucc 15591106647496032, Int.negSucc 8209236382279038, Int.ofNat 6991795387798118, Int.negSucc 1123381367333428, Int.negSucc 1095913157039503, Int.ofNat 103807448815988, Int.ofNat 1027737129257387, Int.negSucc 694164126527353,
    Int.negSucc 546476987007646, Int.ofNat 1349617234247126, Int.negSucc 1029128933388537, Int.negSucc 29658363443514, Int.ofNat 920410424204797, Int.negSucc 1017106078256022, Int.ofNat 388214075913606, Int.ofNat 380409943913970,
    Int.negSucc 710872765474133, Int.ofNat 457342069308240, Int.ofNat 63261882385622, Int.negSucc 400888421874027, Int.ofNat 346672866304486, Int.negSucc 43644734593666, Int.negSucc 203998982154660, Int.ofNat 215156068752397,
    Int.negSucc 50192557961810, Int.negSucc 102981298543147, Int.ofNat 120153227408059, Int.negSucc 29758231451450, Int.negSucc 55067076686208, Int.ofNat 62241318202160, Int.negSucc 11714418154484, Int.negSucc 31542222199201,
    Int.ofNat 30162601837032, Int.negSucc 903087007635, Int.negSucc 18343021446487, Int.ofNat 12784903673795, Int.ofNat 3073555957805, Int.negSucc 10229331891954, Int.ofNat 4546426605859, Int.ofNat 4005088610721,
    Int.negSucc 5366493265855, Int.ofNat 337139865421, Int.ofNat 3316919067757, Int.negSucc 1968088423398, Int.negSucc 1133499026618, Int.ofNat 1860085385613, Int.negSucc 223088885211, Int.negSucc 1075322020322,
    Int.ofNat 656177466214, Int.ofNat 250400442116, Int.negSucc 450003025055, Int.ofNat 243897901218, Int.negSucc 53673453995, Int.negSucc 282731317959, Int.ofNat 152195896229, Int.negSucc 13095753920,
    Int.ofNat 52295986645, Int.ofNat 87370721905, Int.ofNat 4726122122, Int.ofNat 35708368295, Int.negSucc 463035827, Int.ofNat 6598527188, Int.negSucc 137065164, Int.ofNat 698375157
],
  [
    Int.negSucc 167710075657885766, Int.ofNat 330998348499754886, Int.negSucc 310709161184252155, Int.ofNat 255833124995639767, Int.negSucc 143735263231716129, Int.negSucc 38923396369942773, Int.ofNat 281896839746270101, Int.negSucc 544762763233681038,
    Int.ofNat 765612836719349213, Int.negSucc 884326855996725059, Int.ofNat 869393496320835538, Int.negSucc 733030003091473704, Int.ofNat 525357663920439164, Int.negSucc 310975178480064844, Int.ofNat 141543788280427250, Int.negSucc 39024991247844344,
    Int.negSucc 3918616307055358, Int.ofNat 10621538799620124, Int.negSucc 4518305516274210, Int.negSucc 530651727646226, Int.ofNat 1129004048008015, Int.ofNat 370314158536037, Int.negSucc 1119541932252713, Int.ofNat 358149022135080,
    Int.ofNat 893513305103078, Int.negSucc 1387040993610290, Int.ofNat 774327157320718, Int.ofNat 331992730849245, Int.negSucc 1044314856274130, Int.ofNat 915866848204258, Int.negSucc 185075958720385, Int.negSucc 519846648888602,
    Int.ofNat 706062620829437, Int.negSucc 350472770890499, Int.negSucc 167216116030436, Int.ofNat 427264198799799, Int.negSucc 299136958092858, Int.negSucc 19207853658870, Int.ofNat 229124915841237, Int.negSucc 195322420475669,
    Int.ofNat 16156394807320, Int.ofNat 118913701625498, Int.negSucc 111256611332734, Int.ofNat 12274173006244, Int.ofNat 63208706985598, Int.negSucc 57518634533308, Int.ofNat 3026399824727, Int.ofNat 35054036395649,
    Int.negSucc 27246563004237, Int.negSucc 3311418835790, Int.ofNat 19437571710988, Int.negSucc 10986424120665, Int.negSucc 5031478252307, Int.ofNat 10398971794329, Int.negSucc 3350555689684, Int.negSucc 4880955444055,
    Int.ofNat 5094964621244, Int.ofNat 454393904160, Int.negSucc 3579911373557, Int.ofNat 1457521606277, Int.ofNat 1506607793550, Int.negSucc 1594189384410, Int.negSucc 52972823930, Int.ofNat 913470227033,
    Int.negSucc 591076323371, Int.negSucc 145842993854, Int.ofNat 567189899102, Int.negSucc 307831614276, Int.negSucc 191426256104, Int.ofNat 135335582427, Int.negSucc 153449128323, Int.ofNat 99388853653,
    Int.ofNat 80289527677, Int.ofNat 16516225921, Int.ofNat 60554287395, Int.ofNat 9417521, Int.ofNat 15016050329, Int.negSucc 299105792, Int.ofNat 1981097576, Int.negSucc 40000707
],
  [
    Int.ofNat 20406991066416437, Int.negSucc 22407158883430122, Int.negSucc 34972952840150989, Int.ofNat 135751387093311078, Int.negSucc 280883749243867335, Int.ofNat 460391988787498100, Int.negSucc 648275962784633231, Int.ofNat 804705037511422745,
    Int.negSucc 887541350612647660, Int.ofNat 869393496320835538, Int.negSucc 751374182997921440, Int.ofNat 564989547358063626, Int.negSucc 359882103724956160, Int.ofNat 183605826597200662, Int.negSucc 64251155281614634, Int.ofNat 4419221080338262,
    Int.ofNat 12335066504202730, Int.negSucc 8526718904806666, Int.ofNat 1415700124164943, Int.ofNat 1551660005221310, Int.negSucc 690478508257484, Int.negSucc 859855114152895, Int.ofNat 1022760482547904, Int.ofNat 93553140264042,
    Int.negSucc 1200923242912160, Int.ofNat 1306710221045477, Int.negSucc 434078797998697, Int.negSucc 635872367975130, Int.ofNat 1108084247640337, Int.negSucc 750445730739342, Int.negSucc 42499973214252, Int.ofNat 639127596041338,
    Int.negSucc 663236362287166, Int.ofNat 219175141073729, Int.ofNat 269133433185995, Int.negSucc 434810924118650, Int.ofNat 235054853189819, Int.ofNat 84851396903816, Int.negSucc 245710326927060, Int.ofNat 166009486975340,
    Int.ofNat 20510569510952, Int.negSucc 130950007208037, Int.ofNat 97301899846790, Int.ofNat 6757765405875, Int.negSucc 69342878228389, Int.ofNat 50204856769986, Int.ofNat 6397626157703, Int.negSucc 37339172528151,
    Int.ofNat 22969078981137, Int.ofNat 7671549980875, Int.negSucc 19724522397765, Int.ofNat 8466836033213, Int.ofNat 6774874481554, Int.negSucc 9943892211508, Int.ofNat 1999772066128, Int.ofNat 5387082843418,
    Int.negSucc 4509026406320, Int.negSucc 1032577396915, Int.ofNat 3472576814637, Int.negSucc 1192178719941, Int.negSucc 1591255675221, Int.ofNat 1629983327296, Int.ofNat 140926219675, Int.negSucc 1152193948813,
    Int.ofNat 507211544527, Int.ofNat 410775765227, Int.negSucc 472092382385, Int.ofNat 141994238578, Int.ofNat 4981027921, Int.negSucc 277777779553, Int.ofNat 147574173958, Int.ofNat 16533089797,
    Int.ofNat 41936908178, Int.ofNat 84937610089, Int.ofNat 2718537317, Int.ofNat 30243779847, Int.negSucc 499571482, Int.ofNat 5074961281, Int.negSucc 107168424, Int.ofNat 490604838
],
  [
    Int.ofNat 204373117428517895, Int.negSucc 426871001230083749, Int.ofNat 480083568699453852, Int.negSucc 563869529683414719, Int.ofNat 667866241003751424, Int.negSucc 773707823451474566, Int.ofNat 855751920952811176, Int.negSucc 886570460130844508,
    Int.ofNat 846473410231115204, Int.negSucc 733030003091473704, Int.ofNat 564989547358063626, Int.negSucc 377128112843323449, Int.ofNat 207537896619720028, Int.negSucc 83566756600571363, Int.ofNat 13553355768382679, Int.ofNat 12032489942700565,
    Int.negSucc 12009828797770939, Int.ofNat 4198382105480249, Int.ofNat 1080793878185776, Int.negSucc 1639166797342240, Int.negSucc 76753511679087, Int.ofNat 1186142249395746, Int.negSucc 686174543881377, Int.negSucc 608669988934513,
    Int.ofNat 1398995422095342, Int.negSucc 1080303215644905, Int.ofNat 27180007697408, Int.ofNat 903164229234073, Int.negSucc 1085233914404206, Int.ofNat 519113668599227, Int.ofNat 278115150206508, Int.negSucc 720084193750833,
    Int.ofNat 574827478652059, Int.negSucc 67936469231965, Int.negSucc 359564958734077, Int.ofNat 417527461658034, Int.negSucc 154786313364395, Int.negSucc 149144388825594, Int.ofNat 250482307965322, Int.negSucc 127060652158230,
    Int.negSucc 58083478738523, Int.ofNat 137643294390337, Int.negSucc 78469046424659, Int.negSucc 26480426546123, Int.ofNat 73083045931987, Int.negSucc 40687411336398, Int.negSucc 16004910892258, Int.ofNat 38579877421911,
    Int.negSucc 17869329148189, Int.negSucc 12024398709036, Int.ofNat 19596628921456, Int.negSucc 5790463948249, Int.negSucc 8572002914754, Int.ofNat 9498009074437, Int.negSucc 511486235067, Int.negSucc 6064373348137,
    Int.ofNat 3948596721185, Int.ofNat 1854675170995, Int.negSucc 3607428843045, Int.ofNat 599244913081, Int.ofNat 1976968134756, Int.negSucc 1310225139345, Int.negSucc 501711094270, Int.ofNat 971610754788,
    Int.negSucc 346862305552, Int.negSucc 296505136456, Int.ofNat 526465425368, Int.negSucc 236626627663, Int.negSucc 253157435241, Int.ofNat 156001255765, Int.negSucc 111404718416, Int.ofNat 84510365515,
    Int.ofNat 89790155496, Int.ofNat 11143846351, Int.ofNat 53163229255, Int.negSucc 419663652, Int.ofNat 11704363675, Int.negSucc 248144355, Int.ofNat 1393359570, Int.negSucc 27568287
],
  [
    Int.negSucc 376410292630124277, Int.ofNat 762303513383168538, Int.negSucc 788464859333471320, Int.ofNat 824287852209068845, Int.negSucc 857939057106031915, Int.ofNat 873740484675429553, Int.negSucc 855190796696811457, Int.ofNat 790124520663043360,
    Int.negSucc 676423222183512805, Int.ofNat 525357663920439164, Int.negSucc 359882103724956160, Int.ofNat 207537896619720028, Int.negSucc 90784193835766747, Int.ofNat 19465061261453674, Int.ofNat 10862538430956166, Int.negSucc 14327114268174391,
    Int.ofNat 6949117366113763, Int.negSucc 56315996834673, Int.negSucc 2151690872004356, Int.ofNat 881500990036389, Int.ofNat 863441467448408, Int.negSucc 1179075654830285, Int.ofNat 125354363382774, Int.ofNat 1090808341383343,
    Int.negSucc 1417088471821090, Int.ofNat 703111438710385, Int.ofNat 405080505603947, Int.negSucc 1089078039942454, Int.ofNat 957207241676648, Int.negSucc 233313326921485, Int.negSucc 496872522742607, Int.ofNat 744412615812340,
    Int.negSucc 439060581983806, Int.negSucc 92289004721649, Int.ofNat 426195293179819, Int.negSucc 370451921288179, Int.ofNat 61905121097599, Int.ofNat 205336662704543, Int.negSucc 239317666312823, Int.ofNat 78978111238357,
    Int.ofNat 93304154811809, Int.negSucc 136419305855537, Int.ofNat 54317115792002, Int.ofNat 45526905311063, Int.negSucc 72894624425958, Int.ofNat 28427800657392, Int.ofNat 25352847382516, Int.negSucc 37775525736986,
    Int.ofNat 11372265701129, Int.ofNat 16082275261816, Int.negSucc 18353056750392, Int.ofNat 2391248774423, Int.ofNat 10008974544046, Int.negSucc 8270954787422, Int.negSucc 1170342871802, Int.ofNat 6279099434669,
    Int.negSucc 2953499018633, Int.negSucc 2490757768959, Int.ofNat 3234477972619, Int.negSucc 151019961367, Int.negSucc 1941325184833, Int.ofNat 1183008384357, Int.ofNat 545768071860, Int.negSucc 1125156858720,
    Int.ofNat 289254125719, Int.ofNat 558569688922, Int.negSucc 462112630920, Int.ofNat 13996455493, Int.ofNat 68494362005, Int.negSucc 255179520349, Int.ofNat 136339891204, Int.ofNat 47704126601,
    Int.ofNat 30728134417, Int.ofNat 79418484218, Int.ofNat 999637181, Int.ofNat 24163146229, Int.negSucc 474746321, Int.ofNat 3601960695, Int.negSucc 76061542, Int.ofNat 310471769
],
  [
    Int.ofNat 427429350994255318, Int.negSucc 854602290108756926, Int.ofNat 851989601654855692, Int.negSucc 841766320773657101, Int.ofNat 816224138402833549, Int.negSucc 767111998469345466, Int.ofNat 688519992928038790, Int.negSucc 580111760965189674,
    Int.ofNat 449323125117208910, Int.negSucc 310975178480064844, Int.ofNat 183605826597200662, Int.negSucc 83566756600571363, Int.ofNat 19465061261453674, Int.ofNat 10260996261019019, Int.negSucc 15411366114155663, Int.ofNat 8901753090826642,
    Int.negSucc 1306730094266150, Int.negSucc 2225717827309011, Int.ofNat 1706005202766485, Int.ofNat 265127311785821, Int.negSucc 1313099498599092, Int.ofNat 764378189929670, Int.ofNat 551943999507874, Int.negSucc 1413422772519138,
    Int.ofNat 1205146970758863, Int.negSucc 205662106480887, Int.negSucc 799984367065441, Int.ofNat 1148553889710828, Int.negSucc 718477608823790, Int.negSucc 82574509781154, Int.ofNat 669205527300038, Int.negSucc 697705377973232,
    Int.ofNat 261064370951813, Int.ofNat 246702030827534, Int.negSucc 457740105757558, Int.ofNat 292627974086987, Int.ofNat 37143214633178, Int.negSucc 246838265823569, Int.ofNat 210579607502316, Int.negSucc 24715476427574,
    Int.negSucc 122702703866692, Int.ofNat 126232453701613, Int.negSucc 26484414662773, Int.negSucc 61981377304624, Int.ofNat 68419653753713, Int.negSucc 14488085520805, Int.negSucc 33275343864705, Int.ofNat 35010367205387,
    Int.negSucc 4404878898489, Int.negSucc 19304069513490, Int.ofNat 16310782564482, Int.ofNat 882955179853, Int.negSucc 11032511429026, Int.ofNat 6966842867075, Int.ofNat 2721859147619, Int.negSucc 6453425598354,
    Int.ofNat 2069341606121, Int.ofNat 3157407169154, Int.negSucc 3123345158715, Int.negSucc 453460813858, Int.ofNat 2243773803901, Int.negSucc 820960892127, Int.negSucc 948452754221, Int.ofNat 922750955523,
    Int.negSucc 31163577869, Int.negSucc 435218999220, Int.ofNat 427452110199, Int.negSucc 141592539378, Int.negSucc 300659078037, Int.ofNat 167800478235, Int.negSucc 59481807510, Int.ofNat 66660491129,
    Int.ofNat 95075881765, Int.ofNat 6256970093, Int.ofNat 44202904175, Int.negSucc 655565012, Int.ofNat 8457860696, Int.negSucc 186011663, Int.ofNat 886976658, Int.negSucc 16831352
],
  [
    Int.negSucc 365693190253068835, Int.ofNat 725005209045654258, Int.negSucc 705031058655322454, Int.ofNat 669304178116972895, Int.negSucc 615312509617019105, Int.ofNat 541709706440963179, Int.negSucc 450023615437807241, Int.ofNat 345901766157216440,
    Int.negSucc 239076275645184956, Int.ofNat 141543788280427250, Int.negSucc 64251155281614634, Int.ofNat 13553355768382679, Int.ofNat 10862538430956166, Int.negSucc 15411366114155663, Int.ofNat 9600384058634674, Int.negSucc 2103096384270147,
    Int.negSucc 2091952754871456, Int.ofNat 2247540406778518, Int.negSucc 352747160435865, Int.negSucc 1184202226687426, Int.ofNat 1187954538241910, Int.negSucc 24524917906924, Int.negSucc 1161528023518794, Int.ofNat 1460010020786076,
    Int.negSucc 762884777717037, Int.negSucc 339556856958252, Int.ofNat 1082188503699805, Int.negSucc 1049834045233511, Int.ofNat 385611913341084, Int.ofNat 388751527202989, Int.negSucc 763429232292508, Int.ofNat 573256647021149,
    Int.negSucc 55395072158494, Int.negSucc 375454404637462, Int.ofNat 443755212661375, Int.negSucc 186638116571619, Int.negSucc 132902132203435, Int.ofNat 266273773712618, Int.negSucc 163328290993140, Int.negSucc 32115992551311,
    Int.ofNat 142362232103795, Int.negSucc 105911067815270, Int.negSucc 3939546186118, Int.ofNat 74218832971862, Int.negSucc 58862515489830, Int.negSucc 950754210150, Int.ofNat 39341540544266, Int.negSucc 29790077980373,
    Int.negSucc 3337894243566, Int.ofNat 21578267078522, Int.negSucc 13104430330122, Int.negSucc 4578610478824, Int.ofNat 11529946465852, Int.negSucc 4897241249755, Int.negSucc 4401148243110, Int.ofNat 6124868015770,
    Int.negSucc 722412840462, Int.negSucc 3675054750414, Int.ofNat 2425145493668, Int.ofNat 1031565572768, Int.negSucc 2020950201791, Int.ofNat 502697806396, Int.ofNat 911385072174, Int.negSucc 935874965187,
    Int.ofNat 13416478662, Int.ofNat 650292826535, Int.negSucc 404277116102, Int.negSucc 127278849686, Int.ofNat 127643027137, Int.negSucc 209740324453, Int.ofNat 117556750742, Int.ofNat 76003421820,
    Int.ofNat 19821943119, Int.ofNat 70358912866, Int.negSucc 214727093, Int.ofNat 17967338693, Int.negSucc 394427985, Int.ofNat 2323759494, Int.negSucc 47864824, Int.ofNat 173657324
],
  [
    Int.ofNat 246739731769485303, Int.negSucc 485627784197343887, Int.ofNat 462082385154086150, Int.negSucc 423079758594908139, Int.ofNat 369643487536799546, Int.negSucc 304303094767552249, Int.ofNat 231634798932629732, Int.negSucc 158217081379945103,
    Int.ofNat 91696663832827827, Int.negSucc 39024991247844344, Int.ofNat 4419221080338262, Int.ofNat 12032489942700565, Int.negSucc 14327114268174391, Int.ofNat 8901753090826642, Int.negSucc 2103096384270147, Int.negSucc 2011094601779078,
    Int.ofNat 2500077097901431, Int.negSucc 793430867185584, Int.negSucc 963127956595916, Int.ofNat 1400381195022077, Int.negSucc 501325382452741, Int.negSucc 801943517910799, Int.ofNat 1496648051403421, Int.negSucc 1170770362031113,
    Int.ofNat 155399625408004, Int.ofNat 827578931112544, Int.negSucc 1182441314598273, Int.ofNat 787366028043343, Int.ofNat 815177394459, Int.negSucc 637284028362888, Int.ofNat 755307916548513, Int.negSucc 377948015332065,
    Int.negSucc 153996714148828, Int.ofNat 458462757720812, Int.negSucc 379992222436329, Int.ofNat 61965036141063, Int.ofNat 213275616410382, Int.negSucc 258350866446701, Int.ofNat 100646535720868, Int.ofNat 85019583145684,
    Int.negSucc 148530980209077, Int.ofNat 76275748919691, Int.ofNat 33558885599604, Int.negSucc 79863274287228, Int.ofNat 44502057832163, Int.ofNat 16064287467580, Int.negSucc 42052529359990, Int.ofNat 22297344077096,
    Int.ofNat 10577555077022, Int.negSucc 22094508395363, Int.ofNat 8986856848424, Int.ofNat 7645333123846, Int.negSucc 11118296636584, Int.ofNat 2758629170368, Int.ofNat 5579443031273, Int.negSucc 5517020223135,
    Int.negSucc 380639085424, Int.ofNat 3930491672273, Int.negSucc 1987264391051, Int.negSucc 1508466572102, Int.ofNat 2120371325081, Int.negSucc 147965911217, Int.negSucc 1273291767159, Int.ofNat 723202379186,
    Int.ofNat 315810626570, Int.negSucc 525183773477, Int.ofNat 262512663727, Int.negSucc 30445046761, Int.negSucc 317636440489, Int.ofNat 165753987372, Int.negSucc 2333058255, Int.ofNat 47388838921,
    Int.ofNat 93978338357, Int.ofNat 2414321011, Int.ofNat 34290984737, Int.negSucc 689109178, Int.ofNat 5576148738, Int.negSucc 123000179, Int.ofNat 501060884, Int.negSucc 8840121
]
]

private def bx_LHB_3_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 130112723143757840, Int.ofNat 254049033272387419, Int.negSucc 235920866637054343, Int.ofNat 207109690030539873, Int.negSucc 169900020264434518, Int.ofNat 127683640628453738, Int.negSucc 84808581968789377, Int.ofNat 46034333800498074,
    Int.negSucc 15591106647496032, Int.negSucc 3918616307055358, Int.ofNat 12335066504202730, Int.negSucc 12009828797770939, Int.ofNat 6949117366113763, Int.negSucc 1306730094266150, Int.negSucc 2091952754871456, Int.ofNat 2500077097901431,
    Int.negSucc 950393003690055, Int.negSucc 808228758954436, Int.ofNat 1475429558070519, Int.negSucc 819621247100709, Int.negSucc 463788996457747, Int.ofNat 1402598963418905, Int.negSucc 1413000871782644, Int.ofNat 585282786441239,
    Int.ofNat 486083530497748, Int.negSucc 1142261420962019, Int.ofNat 1058988751929112, Int.negSucc 392469327459771, Int.negSucc 377593474019397, Int.ofNat 779006392282672, Int.negSucc 633761225777096, Int.ofNat 133270535393403,
    Int.ofNat 336672477710041, Int.negSucc 478179635677235, Int.ofNat 268829747258544, Int.ofNat 67619528648399, Int.negSucc 266367091615003, Int.ofNat 220613335595248, Int.negSucc 27787324048777, Int.negSucc 127953498678214,
    Int.ofNat 139083294269047, Int.negSucc 39292824226728, Int.negSucc 59703483045732, Int.ofNat 78036218634383, Int.negSucc 26159937618872, Int.negSucc 29802283274202, Int.ofNat 41374059003891, Int.negSucc 12993242521752,
    Int.negSucc 17210348141210, Int.ofNat 21091318641197, Int.negSucc 4182477874359, Int.negSucc 10491890915591, Int.ofNat 10120320325425, Int.negSucc 171465872059, Int.negSucc 6699939741305, Int.ofNat 4499391074852,
    Int.ofNat 1808170702950, Int.negSucc 4097850883473, Int.ofNat 1018518361502, Int.ofNat 2075879737886, Int.negSucc 1680825036569, Int.negSucc 331809511367, Int.ofNat 1122151594046, Int.negSucc 557517252394,
    Int.negSucc 279174025868, Int.ofNat 637993296649, Int.negSucc 291836496394, Int.negSucc 257162977496, Int.ofNat 170922225843, Int.negSucc 141196110924, Int.ofNat 92192790359, Int.ofNat 96350899978,
    Int.ofNat 10452251888, Int.ofNat 58094388149, Int.negSucc 843800781, Int.ofNat 12224371493, Int.negSucc 282695946, Int.ofNat 1335106016, Int.negSucc 25910967, Int.ofNat 83559387
],
  [
    Int.ofNat 50145013676667448, Int.negSucc 96754509789962468, Int.ofNat 86567639219305780, Int.negSucc 70968577940935741, Int.ofNat 51939289928455006, Int.negSucc 32010492221487796, Int.ofNat 13903314058081295, Int.negSucc 5709216988888,
    Int.negSucc 8209236382279038, Int.ofNat 10621538799620124, Int.negSucc 8526718904806666, Int.ofNat 4198382105480249, Int.negSucc 56315996834673, Int.negSucc 2225717827309011, Int.ofNat 2247540406778518, Int.negSucc 793430867185584,
    Int.negSucc 808228758954436, Int.ofNat 1489696249765544, Int.negSucc 973254612725937, Int.negSucc 232644956159620, Int.ofNat 1276450785962950, Int.negSucc 1525152565777387, Int.ofNat 902236286328755, Int.ofNat 150331830859594,
    Int.negSucc 996296512860834, Int.ofNat 1194238272828618, Int.negSucc 721030795519966, Int.negSucc 63941957703921, Int.ofNat 670229874390142, Int.negSucc 778617960367136, Int.ofNat 410915459540902, Int.ofNat 122920992919361,
    Int.negSucc 459721799684148, Int.ofNat 425569312653419, Int.negSucc 123145556871324, Int.negSucc 182696375915415, Int.ofNat 281272863942315, Int.negSucc 155181237228874, Int.negSucc 46118447131115, Int.ofNat 153479323994023,
    Int.negSucc 113066710428483, Int.negSucc 1299578812905, Int.ofNat 78255663832408, Int.negSucc 67381955058629, Int.ofNat 5288057138132, Int.ofNat 40076375155674, Int.negSucc 36205906489573, Int.ofNat 2353716112806,
    Int.ofNat 21939075464672, Int.negSucc 17840509940881, Int.negSucc 1119770209747, Int.ofNat 12132485500249, Int.negSucc 7942781238574, Int.negSucc 2319185189399, Int.ofNat 6963400645173, Int.negSucc 3041933548442,
    Int.negSucc 2836993930660, Int.ofNat 3708834874674, Int.negSucc 284166288606, Int.negSucc 2240491900393, Int.ofNat 1478320858614, Int.ofNat 587241073862, Int.negSucc 1331538926134, Int.ofNat 367310158256,
    Int.ofNat 614688263831, Int.negSucc 528300689299, Int.ofNat 45505082116, Int.ofNat 80064498848, Int.negSucc 290350118942, Int.ofNat 147497886390, Int.ofNat 51963401379, Int.ofNat 28968435886,
    Int.ofNat 85476891284, Int.negSucc 61526148, Int.ofNat 24373143298, Int.negSucc 569406814, Int.ofNat 3283671796, Int.negSucc 69642261, Int.ofNat 244333371, Int.negSucc 3830665
],
  [
    Int.negSucc 11100503922324536, Int.ofNat 20768434993892428, Int.negSucc 16740445920327161, Int.ofNat 10882377382385489, Int.negSucc 4328155956780753, Int.negSucc 1638677330816880, Int.ofNat 5871636543957531, Int.negSucc 7667574411805593,
    Int.ofNat 6991795387798118, Int.negSucc 4518305516274210, Int.ofNat 1415700124164943, Int.ofNat 1080793878185776, Int.negSucc 2151690872004356, Int.ofNat 1706005202766485, Int.negSucc 352747160435865, Int.negSucc 963127956595916,
    Int.ofNat 1475429558070519, Int.negSucc 973254612725937, Int.negSucc 151226025303247, Int.ofNat 1193273056989348, Int.negSucc 1562420464632849, Int.ofNat 1099663416095985, Int.negSucc 118308383472248, Int.negSucc 817980586872804,
    Int.ofNat 1225517260225806, Int.negSucc 955080733170229, Int.ofNat 236332447350144, Int.ofNat 483509612854000, Int.negSucc 811503904207778, Int.ofNat 626994493922773, Int.negSucc 122889152248081, Int.negSucc 344175703536463,
    Int.ofNat 497454397568760, Int.negSucc 304791874228204, Int.negSucc 35303097025873, Int.ofNat 264051333043596, Int.negSucc 253373831679692, Int.ofNat 70190300777726, Int.ofNat 110297663866728, Int.negSucc 157136074987323,
    Int.ofNat 73302260576103, Int.ofNat 40035965100958, Int.negSucc 86451111526144, Int.ofNat 49188560173855, Int.ofNat 15358053600289, Int.negSucc 45477780644669, Int.ofNat 27433076314136, Int.ofNat 8037921163825,
    Int.negSucc 24362469868558, Int.ofNat 13091310958235, Int.ofNat 6008340575624, Int.negSucc 12766227925200, Int.ofNat 5395735676886, Int.ofNat 4609762279331, Int.negSucc 6927471632115, Int.ofNat 1470178205958,
    Int.ofNat 3857511117111, Int.negSucc 3336481235843, Int.negSucc 725249831190, Int.ofNat 2583715017594, Int.negSucc 879634027197, Int.negSucc 1114885189084, Int.ofNat 1061847955896, Int.negSucc 32344836054,
    Int.negSucc 517070657250, Int.ofNat 489130002970, Int.negSucc 135136372174, Int.negSucc 342379968810, Int.ofNat 187780572729, Int.negSucc 56857997221, Int.ofNat 63407066666, Int.ofNat 104375256716,
    Int.ofNat 3597955296, Int.ofNat 43864748207, Int.negSucc 960476069, Int.ofNat 7444091286, Int.negSucc 170906506, Int.ofNat 664083247, Int.negSucc 11567413, Int.ofNat 33229191
],
  [
    Int.negSucc 603166560914099, Int.ofNat 1535604847831952, Int.negSucc 2406879284256674, Int.ofNat 3505161840342703, Int.negSucc 4405456280955656, Int.ofNat 4708760781170028, Int.negSucc 4183377184884843, Int.ofNat 2874699238601193,
    Int.negSucc 1123381367333428, Int.negSucc 530651727646226, Int.ofNat 1551660005221310, Int.negSucc 1639166797342240, Int.ofNat 881500990036389, Int.ofNat 265127311785821, Int.negSucc 1184202226687426, Int.ofNat 1400381195022077,
    Int.negSucc 819621247100709, Int.negSucc 232644956159620, Int.ofNat 1193273056989348, Int.negSucc 1569566003945559, Int.ofNat 1192202109158923, Int.negSucc 287342210496872, Int.negSucc 666745170645709, Int.ofNat 1202021465058072,
    Int.negSucc 1099121622583903, Int.ofNat 482025207558141, Int.ofNat 274916367112192, Int.negSucc 762499525409203, Int.ofNat 762470155077210, Int.negSucc 351201907426635, Int.negSucc 171786658934639, Int.ofNat 483120473458172,
    Int.negSucc 437568395698252, Int.ofNat 134974315601801, Int.ofNat 178006729331393, Int.negSucc 294847039451665, Int.ofNat 184342347809380, Int.ofNat 21740030874790, Int.negSucc 153799361967191, Int.ofNat 136404522475273,
    Int.negSucc 24339292388756, Int.negSucc 71435205589502, Int.ofNat 82178204577935, Int.negSucc 24764165005703, Int.negSucc 33439082287627, Int.ofNat 44906384241212, Int.negSucc 15264979694945, Int.negSucc 17482876042268,
    Int.ofNat 23834096637575, Int.negSucc 6683885696079, Int.negSucc 10428484207784, Int.ofNat 11916272006577, Int.negSucc 1928015398544, Int.negSucc 6504425407551, Int.ofNat 5916872620715, Int.ofNat 487697169486,
    Int.negSucc 4381991608382, Int.ofNat 2261647206789, Int.ofNat 1553135996942, Int.negSucc 2287592163582, Int.ofNat 368740796610, Int.ofNat 1160137396742, Int.negSucc 1017253017190, Int.negSucc 83809445500,
    Int.ofNat 761353062306, Int.negSucc 422534271893, Int.negSucc 181270364732, Int.ofNat 166818304941, Int.negSucc 214770773522, Int.ofNat 115052623939, Int.ofNat 93423380963, Int.ofNat 13805562581,
    Int.ofNat 70349264157, Int.negSucc 1185522923, Int.ofNat 15514064587, Int.negSucc 379910119, Int.ofNat 1677880418, Int.negSucc 32394161, Int.ofNat 98751666, Int.negSucc 1282950
],
  [
    Int.ofNat 1028243518997139, Int.negSucc 2041942092248598, Int.ofNat 1970345508524977, Int.negSucc 1775276930041396, Int.ofNat 1388939012149038, Int.negSucc 794776765747793, Int.ofNat 63774992489553, Int.ofNat 638128521548249,
    Int.negSucc 1095913157039503, Int.ofNat 1129004048008015, Int.negSucc 690478508257484, Int.negSucc 76753511679087, Int.ofNat 863441467448408, Int.negSucc 1313099498599092, Int.ofNat 1187954538241910, Int.negSucc 501325382452741,
    Int.negSucc 463788996457747, Int.ofNat 1276450785962950, Int.negSucc 1562420464632849, Int.ofNat 1192202109158923, Int.negSucc 344307860856597, Int.negSucc 582241265632016, Int.ofNat 1167960245416113, Int.negSucc 1175161134126095,
    Int.ofNat 655520223038360, Int.ofNat 89188138998803, Int.negSucc 673127934433684, Int.ofNat 826603019199753, Int.negSucc 532409092005321, Int.ofNat 14895201983975, Int.ofNat 405515022312297, Int.negSucc 507074187359323,
    Int.ofNat 290742616341540, Int.ofNat 49630167455531, Int.negSucc 275497383673398, Int.ofNat 267490668788788, Int.negSucc 86286211229618, Int.negSucc 103450036675108, Int.ofNat 167629909666970, Int.negSucc 94065784679880,
    Int.negSucc 25421610254664, Int.ofNat 89397731987962, Int.negSucc 65338021738235, Int.negSucc 1898147976044, Int.ofNat 45443063502367, Int.negSucc 37804270661092, Int.ofNat 1663599240524, Int.ofNat 23843930745057,
    Int.negSucc 20087869523191, Int.negSucc 194179573639, Int.ofNat 13076400502634, Int.negSucc 9599386604111, Int.negSucc 1334903762891, Int.ofNat 7422080625859, Int.negSucc 4467280355009, Int.negSucc 2087611255002,
    Int.ofNat 4459387022624, Int.negSucc 1358105367401, Int.negSucc 2215517900794, Int.ofNat 2202299614097, Int.ofNat 212147000238, Int.negSucc 1546588180268, Int.ofNat 680638439725, Int.ofNat 504060172047,
    Int.negSucc 617629590086, Int.ofNat 213593924297, Int.ofNat 34525733277, Int.negSucc 351880084735, Int.ofNat 173316632449, Int.ofNat 28007059810, Int.ofNat 35925721440, Int.ofNat 98200493064,
    Int.negSucc 358025600, Int.ofNat 29592572977, Int.negSucc 753629538, Int.ofNat 3938924630, Int.negSucc 84027517, Int.ofNat 274428100, Int.negSucc 3989041, Int.ofNat 10242976
],
  [
    Int.ofNat 81339983591800, Int.negSucc 187225741554073, Int.ofNat 259772337815342, Int.negSucc 370881468830221, Int.ofNat 497044540512361, Int.negSucc 591895297467912, Int.ofNat 592973772768630, Int.negSucc 438695474338968,
    Int.ofNat 103807448815988, Int.ofNat 370314158536037, Int.negSucc 859855114152895, Int.ofNat 1186142249395746, Int.negSucc 1179075654830285, Int.ofNat 764378189929670, Int.negSucc 24524917906924, Int.negSucc 801943517910799,
    Int.ofNat 1402598963418905, Int.negSucc 1525152565777387, Int.ofNat 1099663416095985, Int.negSucc 287342210496872, Int.negSucc 582241265632016, Int.ofNat 1152913128810470, Int.negSucc 1205763232913053, Int.ofNat 756421445599157,
    Int.negSucc 45497228313154, Int.negSucc 580893318419494, Int.ofNat 842158582651385, Int.negSucc 658263345832637, Int.ofNat 182678857065940, Int.ofNat 295642309344136, Int.negSucc 519766251830172, Int.ofNat 409073759928652,
    Int.negSucc 89628173938968, Int.negSucc 208201441983010, Int.ofNat 306159965409780, Int.negSucc 186726369483791, Int.negSucc 21735821892784, Int.ofNat 158991988116189, Int.negSucc 148860281969703, Int.ofNat 37403743028280,
    Int.ofNat 67392465945164, Int.negSucc 90906625825390, Int.ofNat 38703976023647, Int.ofNat 26761921152716, Int.negSucc 49760047144467, Int.ofNat 25448844569282, Int.ofNat 11538586133815, Int.negSucc 26738820197041,
    Int.ofNat 13818217338118, Int.ofNat 6852551049155, Int.negSucc 14190567019973, Int.ofNat 6264780137743, Int.ofNat 4618702766828, Int.negSucc 7686454310237, Int.ofNat 2394764516692, Int.ofNat 3733758034080,
    Int.negSucc 4121453791382, Int.negSucc 80424696164, Int.ofNat 2780861852632, Int.negSucc 1464654908994, Int.negSucc 880888468178, Int.ofNat 1313741147393, Int.negSucc 355753548701, Int.negSucc 495958026392,
    Int.ofNat 670582359884, Int.negSucc 221871095474, Int.negSucc 352626125045, Int.ofNat 208248424097, Int.negSucc 103039260420, Int.ofNat 75229171472, Int.ofNat 113478647607, Int.ofNat 3584788767,
    Int.ofNat 51291508577, Int.negSucc 1293907564, Int.ofNat 8580646115, Int.negSucc 201349580, Int.ofNat 713539226, Int.negSucc 11604947, Int.ofNat 31011890, Int.negSucc 295033
],
  [
    Int.negSucc 4686954622656, Int.negSucc 3002308982038, Int.ofNat 41960372125430, Int.negSucc 114371511162266, Int.ofNat 228616411801157, Int.negSucc 391873990271460, Int.ofNat 599974373440858, Int.negSucc 829370450309679,
    Int.ofNat 1027737129257387, Int.negSucc 1119541932252713, Int.ofNat 1022760482547904, Int.negSucc 686174543881377, Int.ofNat 125354363382774, Int.ofNat 551943999507874, Int.negSucc 1161528023518794, Int.ofNat 1496648051403421,
    Int.negSucc 1413000871782644, Int.ofNat 902236286328755, Int.negSucc 118308383472248, Int.negSucc 666745170645709, Int.ofNat 1167960245416113, Int.negSucc 1205763232913053, Int.ofNat 789490911441677, Int.negSucc 115787825578360,
    Int.negSucc 514630195477959, Int.ofNat 834819020209016, Int.negSucc 735619110421223, Int.ofNat 313674343744407, Int.ofNat 183020149377259, Int.negSucc 493771945837346, Int.ofNat 484917037721458, Int.negSucc 215690328142701,
    Int.negSucc 114344234912988, Int.ofNat 301495347041098, Int.negSucc 262233368306234, Int.ofNat 70753196407249, Int.ofNat 115382830703703, Int.negSucc 175601757259305, Int.ofNat 100436405802599, Int.ofNat 22378002658894,
    Int.negSucc 92784553902842, Int.ofNat 74703627394014, Int.negSucc 6503748249182, Int.negSucc 45101508127914, Int.ofNat 44816367860273, Int.negSucc 9198241797893, Int.negSucc 22161204239753, Int.ofNat 24862489368257,
    Int.negSucc 5391644602980, Int.negSucc 12197944298535, Int.ofNat 12829536719841, Int.negSucc 1854393162486, Int.negSucc 6969056136114, Int.ofNat 6540897545616, Int.negSucc 26086665552, Int.negSucc 4575621881722,
    Int.ofNat 3029068498782, Int.ofNat 1184853027761, Int.negSucc 2716704701991, Int.ofNat 898964754148, Int.ofNat 1184585619974, Int.negSucc 1365804027661, Int.ofNat 67675816345, Int.ofNat 846172141576,
    Int.negSucc 527694815878, Int.negSucc 116981124680, Int.ofNat 171381944050, Int.negSucc 273651365972, Int.ofNat 132237157373, Int.ofNat 93903814427, Int.ofNat 14432406628, Int.ofNat 79807113914,
    Int.negSucc 1780978696, Int.ofNat 17305886515, Int.negSucc 443579299, Int.ofNat 1736134701, Int.negSucc 31598079, Int.ofNat 88284281, Int.negSucc 944065, Int.ofNat 2175938
],
  [
    Int.negSucc 466890790320479, Int.ofNat 942128448602273, Int.negSucc 965288886167163, Int.ofNat 997929488791774, Int.negSucc 1029219094588207, Int.ofNat 1042079733746770, Int.negSucc 1011179914038173, Int.ofNat 905701758227266,
    Int.negSucc 694164126527353, Int.ofNat 358149022135080, Int.ofNat 93553140264042, Int.negSucc 608669988934513, Int.ofNat 1090808341383343, Int.negSucc 1413422772519138, Int.ofNat 1460010020786076, Int.negSucc 1170770362031113,
    Int.ofNat 585282786441239, Int.ofNat 150331830859594, Int.negSucc 817980586872804, Int.ofNat 1202021465058072, Int.negSucc 1175161134126095, Int.ofNat 756421445599157, Int.negSucc 115787825578360, Int.negSucc 490998743628321,
    Int.ofNat 825892380325275, Int.negSucc 775363563569566, Int.ofNat 401190010258254, Int.ofNat 90257532521681, Int.negSucc 451743227605438, Int.ofNat 524667534984562, Int.negSucc 315839732187432, Int.negSucc 16208433553858,
    Int.ofNat 265936977749894, Int.negSucc 306794197578507, Int.ofNat 156856220881996, Int.ofNat 50632384179598, Int.negSucc 172286071355679, Int.ofNat 150104924661478, Int.negSucc 34240420964429, Int.negSucc 71592695779916,
    Int.ofNat 96171559549480, Int.negSucc 44609608157572, Int.negSucc 24051094964029, Int.ofNat 53018724743600, Int.negSucc 31808413979457, Int.negSucc 7295746235175, Int.ofNat 27828501039365, Int.negSucc 18889239090466,
    Int.negSucc 3167814759161, Int.ofNat 15033489602259, Int.negSucc 9639404520111, Int.negSucc 2275789329531, Int.ofNat 8170556527949, Int.negSucc 4804466982834, Int.negSucc 2134187842593, Int.ofNat 4955820099814,
    Int.negSucc 1858410076942, Int.negSucc 2298091545586, Int.ofNat 2672421472985, Int.negSucc 9936483854, Int.negSucc 1711303688175, Int.ofNat 910921218216, Int.ofNat 429141221028, Int.negSucc 703865231296,
    Int.ofNat 339498424608, Int.ofNat 14739500194, Int.negSucc 404849538809, Int.ofNat 195394912054, Int.ofNat 15875650885, Int.ofNat 37668236452, Int.ofNat 109048256017, Int.negSucc 1439077108,
    Int.ofNat 32193911317, Int.negSucc 890855691, Int.ofNat 3951800981, Int.negSucc 80501755, Int.ofNat 236529894, Int.negSucc 2846657, Int.ofNat 6724922, Int.negSucc 34926
]
]

private def bx_LHB_3_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 370888543331337, Int.negSucc 727670336084751, Int.ofNat 683672334304700, Int.negSucc 604503109056934, Int.ofNat 482480320292382, Int.negSucc 308893759741302, Int.ofNat 77192133949424, Int.ofNat 212252851511584,
    Int.negSucc 546476987007646, Int.ofNat 893513305103078, Int.negSucc 1200923242912160, Int.ofNat 1398995422095342, Int.negSucc 1417088471821090, Int.ofNat 1205146970758863, Int.negSucc 762884777717037, Int.ofNat 155399625408004,
    Int.ofNat 486083530497748, Int.negSucc 996296512860834, Int.ofNat 1225517260225806, Int.negSucc 1099121622583903, Int.ofNat 655520223038360, Int.negSucc 45497228313154, Int.negSucc 514630195477959, Int.ofNat 825892380325275,
    Int.negSucc 787146481254985, Int.ofNat 444092839747357, Int.ofNat 30122628428726, Int.negSucc 412898414435775, Int.ofNat 539856937114626, Int.negSucc 385986414988583, Int.ofNat 70245461842002, Int.ofNat 215950456649508,
    Int.negSucc 323202752805704, Int.ofNat 225469364981654, Int.negSucc 20444798293397, Int.negSucc 145540309920365, Int.ofNat 178934731567127, Int.negSucc 89789596205285, Int.negSucc 33748996043508, Int.ofNat 99287632192739,
    Int.negSucc 77269278519993, Int.ofNat 7261650471801, Int.ofNat 46959386434793, Int.negSucc 49250771787328, Int.ofNat 13288348939549, Int.ofNat 21282848100615, Int.negSucc 27957950667399, Int.ofNat 9694079509403,
    Int.ofNat 10862996228950, Int.negSucc 15235629288369, Int.ofNat 4867268411217, Int.ofNat 6177550055266, Int.negSucc 8087509713536, Int.ofNat 2069027347078, Int.ofNat 4131072647427, Int.negSucc 4460296634268,
    Int.ofNat 49783358707, Int.ofNat 3013083302293, Int.negSucc 1809332867166, Int.negSucc 809945054440, Int.ofNat 1537581072435, Int.negSucc 558751029109, Int.negSucc 531357866537, Int.ofNat 813445406375,
    Int.negSucc 269446240499, Int.negSucc 380365788659, Int.ofNat 234337617880, Int.negSucc 129223315778, Int.ofNat 78888428861, Int.ofNat 124961349471, Int.ofNat 1582860744, Int.ofNat 54910636054,
    Int.negSucc 1605852410, Int.ofNat 8407687368, Int.negSucc 191712535, Int.ofNat 596784901, Int.negSucc 8097194, Int.ofNat 19641237, Int.negSucc 114964, Int.ofNat 238916
],
  [
    Int.ofNat 215983074409949, Int.negSucc 452385607989114, Int.ofNat 512717838166633, Int.negSucc 611606623306770, Int.ofNat 744437001305586, Int.negSucc 903303560699428, Int.ofNat 1073406530973375, Int.negSucc 1232592370768405,
    Int.ofNat 1349617234247126, Int.negSucc 1387040993610290, Int.ofNat 1306710221045477, Int.negSucc 1080303215644905, Int.ofNat 703111438710385, Int.negSucc 205662106480887, Int.negSucc 339556856958252, Int.ofNat 827578931112544,
    Int.negSucc 1142261420962019, Int.ofNat 1194238272828618, Int.negSucc 955080733170229, Int.ofNat 482025207558141, Int.ofNat 89188138998803, Int.negSucc 580893318419494, Int.ofNat 834819020209016, Int.negSucc 775363563569566,
    Int.ofNat 444092839747357, Int.ofNat 9214781726797, Int.negSucc 389878839756945, Int.ofNat 543354695798036, Int.negSucc 428675799507845, Int.ofNat 136023555448597, Int.ofNat 165709765123041, Int.negSucc 320813502958534,
    Int.ofNat 273076158999004, Int.negSucc 86606594296829, Int.negSucc 105032961401783, Int.ofNat 187349776083958, Int.negSucc 135118928878958, Int.ofNat 12147912157282, Int.ofNat 85176775918532, Int.negSucc 98374408073138,
    Int.ofNat 40955970516917, Int.ofNat 28109610352547, Int.negSucc 56343907683532, Int.ofNat 34225587536953, Int.ofNat 6664469595785, Int.negSucc 29293772692214, Int.ofNat 21782186991776, Int.ofNat 934223154478,
    Int.negSucc 15632669158047, Int.ofNat 12096806589492, Int.ofNat 638921564833, Int.negSucc 8372155505886, Int.ofNat 6274315278016, Int.ofNat 728475973074, Int.negSucc 5036109612081, Int.ofNat 3174893864736,
    Int.ofNat 1344467038727, Int.negSucc 3080877324901, Int.ofNat 1090478704682, Int.ofNat 1351520033949, Int.negSucc 1610826078042, Int.ofNat 96912455341, Int.ofNat 960314034764, Int.negSucc 604089373757,
    Int.negSucc 108180773529, Int.ofNat 200752001749, Int.negSucc 313525003216, Int.ofNat 139711620465, Int.ofNat 105587885679, Int.ofNat 10779343194, Int.ofNat 85030868560, Int.negSucc 2516951977,
    Int.ofNat 16692928421, Int.negSucc 425932992, Int.ofNat 1418535316, Int.negSucc 21744846, Int.ofNat 54274000, Int.negSucc 358690, Int.ofNat 754977, Int.ofNat 0
],
  [
    Int.negSucc 642574058228533, Int.ofNat 1291121897583594, Int.negSucc 1306590357165998, Int.ofNat 1326489917101001, Int.negSucc 1340625538411732, Int.ofNat 1335953888597644, Int.negSucc 1294844574671313, Int.ofNat 1198719648917838,
    Int.negSucc 1029128933388537, Int.ofNat 774327157320718, Int.negSucc 434078797998697, Int.ofNat 27180007697408, Int.ofNat 405080505603947, Int.negSucc 799984367065441, Int.ofNat 1082188503699805, Int.negSucc 1182441314598273,
    Int.ofNat 1058988751929112, Int.negSucc 721030795519966, Int.ofNat 236332447350144, Int.ofNat 274916367112192, Int.negSucc 673127934433684, Int.ofNat 842158582651385, Int.negSucc 735619110421223, Int.ofNat 401190010258254,
    Int.ofNat 30122628428726, Int.negSucc 389878839756945, Int.ofNat 543718699651072, Int.negSucc 448821525316238, Int.ofNat 176168418945484, Int.ofNat 126414933831146, Int.negSucc 310452086830608, Int.ofNat 302536258162381,
    Int.negSucc 140228605413748, Int.negSucc 60976938352274, Int.ofNat 180993709339534, Int.negSucc 167030286689776, Int.ofNat 57266770506935, Int.ofNat 59058852982209, Int.negSucc 106461048826680, Int.ofNat 70940962063498,
    Int.ofNat 1783232996059, Int.negSucc 52067543552863, Int.ofNat 50599849044559, Int.negSucc 12617994299353, Int.negSucc 22802196645204, Int.ofNat 29681579987277, Int.negSucc 11529692055066, Int.negSucc 10207439719226,
    Int.ofNat 16676841768020, Int.negSucc 6933797286899, Int.negSucc 5367212636471, Int.ofNat 8939997953885, Int.negSucc 3712206117882, Int.negSucc 3266078733155, Int.ofNat 5263673523197, Int.negSucc 1560034520264,
    Int.negSucc 2742971636667, Int.ofNat 2901684910168, Int.ofNat 101183235786, Int.negSucc 1954565725086, Int.ofNat 1014827914681, Int.ofNat 494994918762, Int.negSucc 814019894400, Int.ofNat 389439530068,
    Int.ofNat 44944921808, Int.negSucc 459344338539, Int.ofNat 211216261333, Int.ofNat 27162090525, Int.ofNat 31486856335, Int.ofNat 117513154863, Int.negSucc 3165816102, Int.ofNat 30847981075,
    Int.negSucc 879804152, Int.ofNat 3176730825, Int.negSucc 55162486, Int.ofNat 142031129, Int.negSucc 1062274, Int.ofNat 2264931, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 510840019606616, Int.negSucc 1009883866421344, Int.ofNat 972502091892925, Int.negSucc 906578194103130, Int.ofNat 805952816033762, Int.negSucc 665242549249251, Int.ofNat 478724825694217, Int.negSucc 245648560289520,
    Int.negSucc 29658363443514, Int.ofNat 331992730849245, Int.negSucc 635872367975130, Int.ofNat 903164229234073, Int.negSucc 1089078039942454, Int.ofNat 1148553889710828, Int.negSucc 1049834045233511, Int.ofNat 787366028043343,
    Int.negSucc 392469327459771, Int.negSucc 63941957703921, Int.ofNat 483509612854000, Int.negSucc 762499525409203, Int.ofNat 826603019199753, Int.negSucc 658263345832637, Int.ofNat 313674343744407, Int.ofNat 90257532521681,
    Int.negSucc 412898414435775, Int.ofNat 543354695798036, Int.negSucc 448821525316238, Int.ofNat 189417388451915, Int.ofNat 105472341129011, Int.negSucc 300256898005830, Int.ofNat 318348246210111, Int.negSucc 178045421770200,
    Int.negSucc 22278313169154, Int.ofNat 166477653690605, Int.negSucc 186132580718696, Int.ofNat 95438335808313, Int.ofNat 28167671995253, Int.negSucc 102904068996069, Int.ofNat 93306640026783, Int.negSucc 26211553524645,
    Int.negSucc 38999558133717, Int.ofNat 59066488822327, Int.negSucc 31922758145644, Int.negSucc 10157044740578, Int.ofNat 31659672583340, Int.negSucc 22780770040134, Int.negSucc 763780668421, Int.ofNat 16537837609802,
    Int.negSucc 13859446173870, Int.ofNat 399961395271, Int.ofNat 8893295090041, Int.negSucc 7528426692487, Int.ofNat 171276934496, Int.ofNat 5131737683792, Int.negSucc 4214680916985, Int.negSucc 610065665380,
    Int.ofNat 3415979631428, Int.negSucc 1783543523431, Int.negSucc 1086461235259, Int.ofNat 1754143112785, Int.negSucc 549349799041, Int.negSucc 682596446890, Int.ofNat 916048871763, Int.negSucc 249595957544,
    Int.negSucc 452999220150, Int.ofNat 267260537559, Int.negSucc 121870955403, Int.ofNat 69965881212, Int.ofNat 140133880867, Int.negSucc 2278185550, Int.ofNat 52840946867, Int.negSucc 1679820840,
    Int.ofNat 6700532498, Int.negSucc 132225001, Int.ofNat 352289477, Int.negSucc 2990106, Int.ofNat 6459248, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9826924550463, Int.negSucc 36682680064691, Int.ofNat 88036219129884, Int.negSucc 172453565631470, Int.ofNat 288390064351948, Int.negSucc 431077259235895, Int.ofNat 593328375647477, Int.negSucc 762186937756270,
    Int.ofNat 920410424204797, Int.negSucc 1044314856274130, Int.ofNat 1108084247640337, Int.negSucc 1085233914404206, Int.ofNat 957207241676648, Int.negSucc 718477608823790, Int.ofNat 385611913341084, Int.ofNat 815177394459,
    Int.negSucc 377593474019397, Int.ofNat 670229874390142, Int.negSucc 811503904207778, Int.ofNat 762470155077210, Int.negSucc 532409092005321, Int.ofNat 182678857065940, Int.ofNat 183020149377259, Int.negSucc 451743227605438,
    Int.ofNat 539856937114626, Int.negSucc 428675799507845, Int.ofNat 176168418945484, Int.ofNat 105472341129011, Int.negSucc 296017500138770, Int.ofNat 324609742010101, Int.negSucc 200461758218541, Int.ofNat 5861512896569,
    Int.ofNat 150462739506306, Int.negSucc 195039520892809, Int.ofNat 124580133374185, Int.negSucc 1712948881872, Int.negSucc 91490033096351, Int.ofNat 106592694518731, Int.negSucc 51968998360142, Int.negSucc 20655636663002,
    Int.ofNat 59345911580266, Int.negSucc 47407211853401, Int.ofNat 6099006039833, Int.ofNat 27305857553730, Int.negSucc 30548573533568, Int.ofNat 10227508036220, Int.ofNat 11548621130766, Int.negSucc 17730481605335,
    Int.ofNat 7599286397346, Int.ofNat 5603427491174, Int.negSucc 9648542203862, Int.ofNat 4322458930361, Int.ofNat 2861340769801, Int.negSucc 5500434619759, Int.ofNat 2392771848610, Int.ofNat 2185926112593,
    Int.negSucc 3308755603941, Int.ofNat 768949762790, Int.ofNat 1748037359542, Int.negSucc 1708768966139, Int.negSucc 81704887172, Int.ofNat 1143614002561, Int.negSucc 625455165169, Int.negSucc 197295366466,
    Int.ofNat 262993755680, Int.negSucc 321798751643, Int.ofNat 130504811009, Int.ofNat 132746129022, Int.ofNat 2801712179, Int.ofNat 83355050254, Int.negSucc 2935018286, Int.ofNat 13301626315,
    Int.negSucc 299455712, Int.ofNat 828750530, Int.negSucc 8009213, Int.ofNat 17532247, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 448348875770638, Int.ofNat 904822494389469, Int.negSucc 928290306041986, Int.ofNat 963391027969461, Int.negSucc 1004413039197209, Int.ofNat 1042411994005712, Int.negSucc 1066453674067535, Int.ofNat 1062679633939759,
    Int.negSucc 1017106078256022, Int.ofNat 915866848204258, Int.negSucc 750445730739342, Int.ofNat 519113668599227, Int.negSucc 233313326921485, Int.negSucc 82574509781154, Int.ofNat 388751527202989, Int.negSucc 637284028362888,
    Int.ofNat 779006392282672, Int.negSucc 778617960367136, Int.ofNat 626994493922773, Int.negSucc 351201907426635, Int.ofNat 14895201983975, Int.ofNat 295642309344136, Int.negSucc 493771945837346, Int.ofNat 524667534984562,
    Int.negSucc 385986414988583, Int.ofNat 136023555448597, Int.ofNat 126414933831146, Int.negSucc 300256898005830, Int.ofNat 324609742010101, Int.negSucc 207996181669057, Int.ofNat 20849899037481, Int.ofNat 138918640690952,
    Int.negSucc 198066717734860, Int.ofNat 144516654548199, Int.negSucc 26922462592042, Int.negSucc 77417797368116, Int.ofNat 112405394640167, Int.negSucc 72996258925424, Int.negSucc 455288212388, Int.ofNat 53706843355648,
    Int.negSucc 57725660766996, Int.ofNat 22702748453251, Int.ofNat 17885954792442, Int.negSucc 34020584927910, Int.ofNat 20791631981288, Int.ofNat 3413039973229, Int.negSucc 17781687406760, Int.ofNat 14185042449467,
    Int.negSucc 247999200906, Int.negSucc 9455940662561, Int.ofNat 8175952695986, Int.negSucc 660255648123, Int.negSucc 5117973438645, Int.ofNat 4884191838635, Int.negSucc 229160537246, Int.negSucc 3512661459407,
    Int.ofNat 2707491456526, Int.ofNat 700495125297, Int.negSucc 2282601311294, Int.ofNat 885790860106, Int.ofNat 781762253018, Int.negSucc 932186738429, Int.ofNat 310476898654, Int.ofNat 145270229499,
    Int.negSucc 507469451166, Int.ofNat 210188376778, Int.ofNat 70966266697, Int.ofNat 16597422000, Int.ofNat 119796377845, Int.negSucc 4606134145, Int.ofNat 24819577292, Int.negSucc 640444051,
    Int.ofNat 1849969692, Int.negSucc 20437303, Int.ofNat 45342018, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 478825285760499, Int.negSucc 952866760585268, Int.ofNat 937279956039767, Int.negSucc 908306652798628, Int.ofNat 861292068114769, Int.negSucc 790912941483785, Int.ofNat 691288635328704, Int.negSucc 557746897965716,
    Int.ofNat 388214075913606, Int.negSucc 185075958720385, Int.negSucc 42499973214252, Int.ofNat 278115150206508, Int.negSucc 496872522742607, Int.ofNat 669205527300038, Int.negSucc 763429232292508, Int.ofNat 755307916548513,
    Int.negSucc 633761225777096, Int.ofNat 410915459540902, Int.negSucc 122889152248081, Int.negSucc 171786658934639, Int.ofNat 405515022312297, Int.negSucc 519766251830172, Int.ofNat 484917037721458, Int.negSucc 315839732187432,
    Int.ofNat 70245461842002, Int.ofNat 165709765123041, Int.negSucc 310452086830608, Int.ofNat 318348246210111, Int.negSucc 200461758218541, Int.ofNat 20849899037481, Int.ofNat 134889236729468, Int.negSucc 198931451180783,
    Int.ofNat 155535939564436, Int.negSucc 44640023949120, Int.negSucc 64716899142671, Int.ofNat 113730132824815, Int.negSucc 87928238239738, Int.ofNat 18134321472133, Int.ofNat 44725474433307, Int.negSucc 63241298306172,
    Int.ofNat 36867942776028, Int.ofNat 6074174761812, Int.negSucc 33067105104301, Int.ofNat 29265500308998, Int.negSucc 5876411666908, Int.negSucc 14630853347188, Int.ofNat 18339666170134, Int.negSucc 6911822925128,
    Int.negSucc 6683807566170, Int.ofNat 10589031675049, Int.negSucc 4547044895488, Int.negSucc 3236832401096, Int.ofNat 5953436483570, Int.negSucc 2825423786918, Int.negSucc 2116649367005, Int.ofNat 3734342618400,
    Int.negSucc 1126942372576, Int.negSucc 1769869364697, Int.ofNat 1840685226947, Int.negSucc 202556366730, Int.negSucc 960394059798, Int.ofNat 919560309503, Int.negSucc 121483357589, Int.negSucc 573810352891,
    Int.ofNat 292409791166, Int.negSucc 63727431366, Int.ofNat 45442118758, Int.ofNat 153881550265, Int.negSucc 6240980882, Int.ofNat 43437264514, Int.negSucc 1292089532, Int.ofNat 3919673915,
    Int.negSucc 49730772, Int.ofNat 111843645, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 152376647041535, Int.ofNat 293704029952513, Int.negSucc 259888689242383, Int.ofNat 203512148719479, Int.negSucc 123960204335886, Int.ofNat 22391397289319, Int.ofNat 99376543522805, Int.negSucc 236211334982089,
    Int.ofNat 380409943913970, Int.negSucc 519846648888602, Int.ofNat 639127596041338, Int.negSucc 720084193750833, Int.ofNat 744412615812340, Int.negSucc 697705377973232, Int.ofNat 573256647021149, Int.negSucc 377948015332065,
    Int.ofNat 133270535393403, Int.ofNat 122920992919361, Int.negSucc 344175703536463, Int.ofNat 483120473458172, Int.negSucc 507074187359323, Int.ofNat 409073759928652, Int.negSucc 215690328142701, Int.negSucc 16208433553858,
    Int.ofNat 215950456649508, Int.negSucc 320813502958534, Int.ofNat 302536258162381, Int.negSucc 178045421770200, Int.ofNat 5861512896569, Int.ofNat 138918640690952, Int.negSucc 198931451180783, Int.ofNat 158899320853824,
    Int.negSucc 53418504705177, Int.negSucc 55713198821899, Int.ofNat 112815911032019, Int.negSucc 97313230879887, Int.ofNat 32742218512932, Int.ofNat 34560805404072, Int.negSucc 64699198563682, Int.ofNat 47662588234664,
    Int.negSucc 5739055966008, Int.negSucc 28469237800648, Int.ofNat 34451187326147, Int.negSucc 15050333692519, Int.negSucc 9137700057020, Int.ofNat 19557091864590, Int.negSucc 12747537131503, Int.negSucc 1787387594982,
    Int.ofNat 10690034924205, Int.negSucc 8147718619286, Int.negSucc 119565749701, Int.ofNat 5516498104263, Int.negSucc 4880622315081, Int.ofNat 316218715667, Int.ofNat 3415154132375, Int.negSucc 2972821280628,
    Int.negSucc 241193534418, Int.ofNat 2262404388204, Int.negSucc 1471922174414, Int.negSucc 538486743323, Int.ofNat 1342820591135, Int.negSucc 519607704556, Int.negSucc 412121808955, Int.ofNat 342362205097,
    Int.negSucc 268368081701, Int.ofNat 96203297205, Int.ofNat 169879440166, Int.negSucc 6544264406, Int.ofNat 71070957660, Int.negSucc 2454442254, Int.ofNat 7883467035, Int.negSucc 115503729,
    Int.ofNat 263373747, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 215199225211764, Int.ofNat 437935989476037, Int.negSucc 460694203072256, Int.ofNat 496287691235182, Int.negSucc 542393755468968, Int.ofNat 593774895240104, Int.negSucc 644825481406908, Int.ofNat 686829589480869,
    Int.negSucc 710872765474133, Int.ofNat 706062620829437, Int.negSucc 663236362287166, Int.ofNat 574827478652059, Int.negSucc 439060581983806, Int.ofNat 261064370951813, Int.negSucc 55395072158494, Int.negSucc 153996714148828,
    Int.ofNat 336672477710041, Int.negSucc 459721799684148, Int.ofNat 497454397568760, Int.negSucc 437568395698252, Int.ofNat 290742616341540, Int.negSucc 89628173938968, Int.negSucc 114344234912988, Int.ofNat 265936977749894,
    Int.negSucc 323202752805704, Int.ofNat 273076158999004, Int.negSucc 140228605413748, Int.negSucc 22278313169154, Int.ofNat 150462739506306, Int.negSucc 198066717734860, Int.ofNat 155535939564436, Int.negSucc 53418504705177,
    Int.negSucc 52369938871420, Int.ofNat 111519578713093, Int.negSucc 102646340136720, Int.ofNat 42807719450767, Int.ofNat 25629959671449, Int.negSucc 63505784727192, Int.ofNat 55413770953000, Int.negSucc 16375543933662,
    Int.negSucc 22134222401338, Int.ofNat 36461919690027, Int.negSucc 23162675881635, Int.negSucc 2159046409099, Int.ofNat 18506092702874, Int.negSucc 17117629998498, Int.ofNat 3955343056073, Int.ofNat 8547001196722,
    Int.negSucc 10791521352700, Int.ofNat 3750304718088, Int.ofNat 3924769473113, Int.negSucc 6130807960445, Int.ofNat 2853269924984, Int.ofNat 2026822814424, Int.negSucc 4004801957471, Int.ofNat 1673492115298,
    Int.ofNat 1771128979813, Int.negSucc 2439213011011, Int.ofNat 343657208372, Int.ofNat 1276376272795, Int.negSucc 950639889768, Int.ofNat 27704335685, Int.ofNat 309501597238, Int.negSucc 503074391861,
    Int.ofNat 173176570155, Int.ofNat 145282925216, Int.negSucc 2818099574, Int.ofNat 108164192688, Int.negSucc 4376503136, Int.ofNat 15048681770, Int.negSucc 256273900, Int.ofNat 592590930,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 338198794200734, Int.negSucc 675760054806769, Int.ofNat 673738538903928, Int.negSucc 667949743512115, Int.ofNat 655937427703489, Int.negSucc 633171648713498, Int.ofNat 595668246140222, Int.negSucc 538141776432258,
    Int.ofNat 457342069308240, Int.negSucc 350472770890499, Int.ofNat 219175141073729, Int.negSucc 67936469231965, Int.negSucc 92289004721649, Int.ofNat 246702030827534, Int.negSucc 375454404637462, Int.ofNat 458462757720812,
    Int.negSucc 478179635677235, Int.ofNat 425569312653419, Int.negSucc 304791874228204, Int.ofNat 134974315601801, Int.ofNat 49630167455531, Int.negSucc 208201441983010, Int.ofNat 301495347041098, Int.negSucc 306794197578507,
    Int.ofNat 225469364981654, Int.negSucc 86606594296829, Int.negSucc 60976938352274, Int.ofNat 166477653690605, Int.negSucc 195039520892809, Int.ofNat 144516654548199, Int.negSucc 44640023949120, Int.negSucc 55713198821899,
    Int.ofNat 111519578713093, Int.negSucc 104466072776128, Int.ofNat 48145925843947, Int.ofNat 19967957516153, Int.negSucc 61758674089699, Int.ofNat 60319777323252, Int.negSucc 25010574737551, Int.negSucc 15966534517614,
    Int.ofNat 36530914932943, Int.negSucc 29271933199904, Int.ofNat 5025689345860, Int.ofNat 15958982463394, Int.negSucc 20016669940220, Int.ofNat 9209892115755, Int.ofNat 5106119352128, Int.negSucc 11827805915850,
    Int.ofNat 7492237271782, Int.ofNat 1462920287367, Int.negSucc 6443477863963, Int.ofNat 4844184662300, Int.ofNat 139458161760, Int.negSucc 3824503930343, Int.ofNat 3205772977337, Int.ofNat 387720355609,
    Int.negSucc 2591310749453, Int.ofNat 1461016727045, Int.ofNat 578058120099, Int.negSucc 1240478389772, Int.ofNat 676862224677, Int.ofNat 141450124692, Int.negSucc 686072119948, Int.ofNat 273117746897,
    Int.ofNat 55810576838, Int.ofNat 9559767492, Int.ofNat 151882478940, Int.negSucc 7288576555, Int.ofNat 27251893699, Int.negSucc 543611304, Int.ofNat 1274968366, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 178131837994630, Int.ofNat 350187356057192, Int.negSucc 331824066710455, Int.ofNat 300475468030357, Int.negSucc 255474473380381, Int.ofNat 195998296922544, Int.negSucc 122161183860089, Int.ofNat 34720470130097,
    Int.ofNat 63261882385622, Int.negSucc 167216116030436, Int.ofNat 269133433185995, Int.negSucc 359564958734077, Int.ofNat 426195293179819, Int.negSucc 457740105757558, Int.ofNat 443755212661375, Int.negSucc 379992222436329,
    Int.ofNat 268829747258544, Int.negSucc 123145556871324, Int.negSucc 35303097025873, Int.ofNat 178006729331393, Int.negSucc 275497383673398, Int.ofNat 306159965409780, Int.negSucc 262233368306234, Int.ofNat 156856220881996,
    Int.negSucc 20444798293397, Int.negSucc 105032961401783, Int.ofNat 180993709339534, Int.negSucc 186132580718696, Int.ofNat 124580133374185, Int.negSucc 26922462592042, Int.negSucc 64716899142671, Int.ofNat 112815911032019,
    Int.negSucc 102646340136720, Int.ofNat 48145925843947, Int.ofNat 18127865735200, Int.negSucc 60816617629527, Int.ofNat 62619127827957, Int.negSucc 30730452872574, Int.negSucc 10834868277225, Int.ofNat 35698024249064,
    Int.negSucc 33111176314228, Int.ofNat 11104055193106, Int.ofNat 12375900710956, Int.negSucc 21377601210044, Int.ofNat 13444274942144, Int.ofNat 1305748815890, Int.negSucc 11136918575295, Int.ofNat 10222360587117,
    Int.negSucc 1654147087988, Int.negSucc 5634972822311, Int.ofNat 6156403960569, Int.negSucc 1871261120270, Int.negSucc 2648013220347, Int.ofNat 3936037699594, Int.negSucc 1430664893833, Int.negSucc 1804758120775,
    Int.ofNat 2403607198694, Int.negSucc 604315244428, Int.negSucc 1193400358092, Int.ofNat 1331639585525, Int.negSucc 190579206812, Int.negSucc 709620801570, Int.ofNat 379582750992, Int.negSucc 114469169735,
    Int.ofNat 37279487025, Int.ofNat 194057890899, Int.negSucc 11242271598, Int.ofNat 46778979062, Int.negSucc 1103211176, Int.ofNat 2624934871, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 74913998854593, Int.ofNat 155186660672646, Int.negSucc 171363557552269, Int.ofNat 197345647562057, Int.negSucc 232118526712921, Int.ofNat 273358720024483, Int.negSucc 318239439016976, Int.ofNat 362484545332630,
    Int.negSucc 400888421874027, Int.ofNat 427264198799799, Int.negSucc 434810924118650, Int.ofNat 417527461658034, Int.negSucc 370451921288179, Int.ofNat 292627974086987, Int.negSucc 186638116571619, Int.ofNat 61965036141063,
    Int.ofNat 67619528648399, Int.negSucc 182696375915415, Int.ofNat 264051333043596, Int.negSucc 294847039451665, Int.ofNat 267490668788788, Int.negSucc 186726369483791, Int.ofNat 70753196407249, Int.ofNat 50632384179598,
    Int.negSucc 145540309920365, Int.ofNat 187349776083958, Int.negSucc 167030286689776, Int.ofNat 95438335808313, Int.negSucc 1712948881872, Int.negSucc 77417797368116, Int.ofNat 113730132824815, Int.negSucc 97313230879887,
    Int.ofNat 42807719450767, Int.ofNat 19967957516153, Int.negSucc 60816617629527, Int.ofNat 63188040691973, Int.negSucc 33343962930354, Int.negSucc 7178489367996, Int.ofNat 34425431108125, Int.negSucc 35386905626796,
    Int.ofNat 15626041235379, Int.ofNat 8449057503907, Int.negSucc 21268984885262, Int.ofNat 16803743483403, Int.negSucc 2488626738361, Int.negSucc 9362565208532, Int.ofNat 11696658487383, Int.negSucc 4967928669713,
    Int.negSucc 3740040559896, Int.ofNat 6882486321060, Int.negSucc 3884153906575, Int.negSucc 1025426791643, Int.ofNat 3936538159365, Int.negSucc 3043563494466, Int.negSucc 408802168821, Int.ofNat 2757997649172,
    Int.negSucc 1862470431670, Int.negSucc 684566727880, Int.ofNat 1712928192831, Int.negSucc 662581455136, Int.negSucc 479851994677, Int.ofNat 459245314289, Int.negSucc 359698644425, Int.ofNat 88382652057,
    Int.ofNat 219715577800, Int.negSucc 15820844710, Int.ofNat 76011524357, Int.negSucc 2143381714, Int.ofNat 5174871604, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 201436544788137, Int.negSucc 403557238450707, Int.ofNat 405958203854249, Int.negSucc 408332505510587, Int.ofNat 409639910665839, Int.negSucc 406848089205837, Int.ofNat 397739463770767, Int.negSucc 378524444155160,
    Int.ofNat 346672866304486, Int.negSucc 299136958092858, Int.ofNat 235054853189819, Int.negSucc 154786313364395, Int.ofNat 61905121097599, Int.ofNat 37143214633178, Int.negSucc 132902132203435, Int.ofNat 213275616410382,
    Int.negSucc 266367091615003, Int.ofNat 281272863942315, Int.negSucc 253373831679692, Int.ofNat 184342347809380, Int.negSucc 86286211229618, Int.negSucc 21735821892784, Int.ofNat 115382830703703, Int.negSucc 172286071355679,
    Int.ofNat 178934731567127, Int.negSucc 135118928878958, Int.ofNat 57266770506935, Int.ofNat 28167671995253, Int.negSucc 91490033096351, Int.ofNat 112405394640167, Int.negSucc 87928238239738, Int.ofNat 32742218512932,
    Int.ofNat 25629959671449, Int.negSucc 61758674089699, Int.ofNat 62619127827957, Int.negSucc 33343962930354, Int.negSucc 5792776397014, Int.ofNat 33375730677338, Int.negSucc 36816304305067, Int.ofNat 18826776927369,
    Int.ofNat 5245291425137, Int.negSucc 20391698812319, Int.ofNat 19338139027203, Int.negSucc 6091263183497, Int.negSucc 7369834244622, Int.ofNat 12338748435914, Int.negSucc 7793173382715, Int.negSucc 1273053597026,
    Int.ofNat 6986780509450, Int.negSucc 5737910927082, Int.ofNat 620864781676, Int.ofNat 3495880493610, Int.negSucc 4006374462631, Int.ofNat 1066473331924, Int.ofNat 2329606217784, Int.negSucc 2729819742589,
    Int.ofNat 252004463036, Int.ofNat 1591104963599, Int.negSucc 1180133383161, Int.ofNat 30837779376, Int.ofNat 463819742018, Int.negSucc 640680354704, Int.ofNat 170224796506, Int.ofNat 207427620390,
    Int.negSucc 19706800270, Int.ofNat 116678785199, Int.negSucc 3989071524, Int.ofNat 9774757474, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 134678649511085, Int.ofNat 266250774679734, Int.negSucc 257318364630107, Int.ofNat 241526129301132, Int.negSucc 218758779970176, Int.ofNat 187675502379968, Int.negSucc 148297568712914, Int.ofNat 99856329791755,
    Int.negSucc 43644734593666, Int.negSucc 19207853658870, Int.ofNat 84851396903816, Int.negSucc 149144388825594, Int.ofNat 205336662704543, Int.negSucc 246838265823569, Int.ofNat 266273773712618, Int.negSucc 258350866446701,
    Int.ofNat 220613335595248, Int.negSucc 155181237228874, Int.ofNat 70190300777726, Int.ofNat 21740030874790, Int.negSucc 103450036675108, Int.ofNat 158991988116189, Int.negSucc 175601757259305, Int.ofNat 150104924661478,
    Int.negSucc 89789596205285, Int.ofNat 12147912157282, Int.ofNat 59058852982209, Int.negSucc 102904068996069, Int.ofNat 106592694518731, Int.negSucc 72996258925424, Int.ofNat 18134321472133, Int.ofNat 34560805404072,
    Int.negSucc 63505784727192, Int.ofNat 60319777323252, Int.negSucc 30730452872574, Int.negSucc 7178489367996, Int.ofNat 33375730677338, Int.negSucc 37363543548805, Int.ofNat 20642211766049, Int.ofNat 3439182739546,
    Int.negSucc 19670586930340, Int.ofNat 20823265154502, Int.negSucc 9011468631986, Int.negSucc 5556420186032, Int.ofNat 12590473677520, Int.negSucc 9701236519006, Int.ofNat 1043943852908, Int.ofNat 6352887077477,
    Int.negSucc 7088683557437, Int.ofNat 2205487010859, Int.ofNat 2764175916323, Int.negSucc 4291713317037, Int.ofNat 2254640893582, Int.ofNat 1260121496004, Int.negSucc 2939664218497, Int.ofNat 1398112864246,
    Int.ofNat 915266879450, Int.negSucc 1589074841268, Int.ofNat 744486492279, Int.ofNat 340508587345, Int.negSucc 882762875126, Int.ofNat 285976166118, Int.ofNat 132751147565, Int.negSucc 20149688957,
    Int.ofNat 168669358005, Int.negSucc 7115641097, Int.ofNat 17700236507, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19299655901421, Int.ofNat 41883334055627, Int.negSucc 51447735649888, Int.ofNat 67235705295222, Int.negSucc 88478388354922, Int.ofNat 114564874097903, Int.negSucc 143812100523211, Int.ofNat 174640536189434,
    Int.negSucc 203998982154660, Int.ofNat 229124915841237, Int.negSucc 245710326927060, Int.ofNat 250482307965322, Int.negSucc 239317666312823, Int.ofNat 210579607502316, Int.negSucc 163328290993140, Int.ofNat 100646535720868,
    Int.negSucc 27787324048777, Int.negSucc 46118447131115, Int.ofNat 110297663866728, Int.negSucc 153799361967191, Int.ofNat 167629909666970, Int.negSucc 148860281969703, Int.ofNat 100436405802599, Int.negSucc 34240420964429,
    Int.negSucc 33748996043508, Int.ofNat 85176775918532, Int.negSucc 106461048826680, Int.ofNat 93306640026783, Int.negSucc 51968998360142, Int.negSucc 455288212388, Int.ofNat 44725474433307, Int.negSucc 64699198563682,
    Int.ofNat 55413770953000, Int.negSucc 25010574737551, Int.negSucc 10834868277225, Int.ofNat 34425431108125, Int.negSucc 36816304305067, Int.ofNat 20642211766049, Int.ofNat 2912666028327, Int.negSucc 19418698758948,
    Int.ofNat 21325567658971, Int.negSucc 10772494494292, Int.negSucc 3901107582314, Int.ofNat 12496454617706, Int.negSucc 10855247979169, Int.ofNat 2844935024565, Int.ofNat 5119926031848, Int.negSucc 7675334749852,
    Int.ofNat 3789826291432, Int.ofNat 1702003369431, Int.negSucc 4187063460967, Int.ofNat 3126217830053, Int.negSucc 56030461043, Int.negSucc 2559739670848, Int.ofNat 2424155858986, Int.negSucc 136502458515,
    Int.negSucc 1721673128107, Int.ofNat 1480247519295, Int.ofNat 50807769575, Int.negSucc 989640637470, Int.ofNat 430191415594, Int.negSucc 24712832744, Int.negSucc 12463213780, Int.ofNat 228522442395,
    Int.negSucc 12171491351, Int.ofNat 30742516039, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 110626505013229, Int.negSucc 221989331508011, Int.ofNat 224376688922182, Int.negSucc 227528804962630, Int.ofNat 230868323655297, Int.negSucc 232860710099031, Int.ofNat 232181624533450, Int.negSucc 226872456207536,
    Int.ofNat 215156068752397, Int.negSucc 195322420475669, Int.ofNat 166009486975340, Int.negSucc 127060652158230, Int.ofNat 78978111238357, Int.negSucc 24715476427574, Int.negSucc 32115992551311, Int.ofNat 85019583145684,
    Int.negSucc 127953498678214, Int.ofNat 153479323994023, Int.negSucc 157136074987323, Int.ofNat 136404522475273, Int.negSucc 94065784679880, Int.ofNat 37403743028280, Int.ofNat 22378002658894, Int.negSucc 71592695779916,
    Int.ofNat 99287632192739, Int.negSucc 98374408073138, Int.ofNat 70940962063498, Int.negSucc 26211553524645, Int.negSucc 20655636663002, Int.ofNat 53706843355648, Int.negSucc 63241298306172, Int.ofNat 47662588234664,
    Int.negSucc 16375543933662, Int.negSucc 15966534517614, Int.ofNat 35698024249064, Int.negSucc 35386905626796, Int.ofNat 18826776927369, Int.ofNat 3439182739546, Int.negSucc 19418698758948, Int.ofNat 21379958687352,
    Int.negSucc 11456692878917, Int.negSucc 2557555800836, Int.ofNat 12041390088393, Int.negSucc 11701939606508, Int.ofNat 4255070392535, Int.ofNat 3788910423630, Int.negSucc 7646713786828, Int.ofNat 5277487287354,
    Int.ofNat 335042453661, Int.negSucc 3980672388961, Int.ofNat 3846578906396, Int.negSucc 1213688728859, Int.negSucc 1900481895537, Int.ofNat 3038368291498, Int.negSucc 1234423217225, Int.negSucc 1466278072291,
    Int.ofNat 2012347221536, Int.negSucc 407420909479, Int.negSucc 873716093188, Int.ofNat 584857376307, Int.negSucc 271641932132, Int.ofNat 10224101917, Int.ofNat 287959864586, Int.negSucc 19973729397,
    Int.ofNat 51237526732, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 82660603573831, Int.ofNat 163706810988850, Int.negSucc 159467468014969, Int.ofNat 151626956825710, Int.negSucc 140464463434823, Int.ofNat 124808620947493, Int.negSucc 104888450228498, Int.ofNat 79783868266429,
    Int.negSucc 50192557961810, Int.ofNat 16156394807320, Int.ofNat 20510569510952, Int.negSucc 58083478738523, Int.ofNat 93304154811809, Int.negSucc 122702703866692, Int.ofNat 142362232103795, Int.negSucc 148530980209077,
    Int.ofNat 139083294269047, Int.negSucc 113066710428483, Int.ofNat 73302260576103, Int.negSucc 24339292388756, Int.negSucc 25421610254664, Int.ofNat 67392465945164, Int.negSucc 92784553902842, Int.ofNat 96171559549480,
    Int.negSucc 77269278519993, Int.ofNat 40955970516917, Int.ofNat 1783232996059, Int.negSucc 38999558133717, Int.ofNat 59345911580266, Int.negSucc 57725660766996, Int.ofNat 36867942776028, Int.negSucc 5739055966008,
    Int.negSucc 22134222401338, Int.ofNat 36530914932943, Int.negSucc 33111176314228, Int.ofNat 15626041235379, Int.ofNat 5245291425137, Int.negSucc 19670586930340, Int.ofNat 21325567658971, Int.negSucc 11456692878917,
    Int.negSucc 2013508967013, Int.ofNat 11579340523393, Int.negSucc 12392321116153, Int.ofNat 5434443730765, Int.ofNat 2875278183908, Int.negSucc 7469944597549, Int.ofNat 6381980329353, Int.negSucc 1052175316254,
    Int.negSucc 3732428445573, Int.ofNat 4496899729771, Int.negSucc 2028816206087, Int.negSucc 1268593371425, Int.ofNat 3133012304224, Int.negSucc 2069621020769, Int.negSucc 829199848195, Int.ofNat 2165752943515,
    Int.negSucc 984254746863, Int.negSucc 494427380252, Int.ofNat 718029375536, Int.negSucc 591659412366, Int.ofNat 56679787241, Int.ofNat 333065365157, Int.negSucc 31458623800, Int.ofNat 81980042771,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5153492350347, Int.ofNat 12160233799730, Int.negSucc 17220394340620, Int.ofNat 25844589439318, Int.negSucc 37315035126873, Int.ofNat 51747395551570, Int.negSucc 67983393340307, Int.ofNat 85675499602109,
    Int.negSucc 102981298543147, Int.ofNat 118913701625498, Int.negSucc 130950007208037, Int.ofNat 137643294390337, Int.negSucc 136419305855537, Int.ofNat 126232453701613, Int.negSucc 105911067815270, Int.ofNat 76275748919691,
    Int.negSucc 39292824226728, Int.negSucc 1299578812905, Int.ofNat 40035965100958, Int.negSucc 71435205589502, Int.ofNat 89397731987962, Int.negSucc 90906625825390, Int.ofNat 74703627394014, Int.negSucc 44609608157572,
    Int.ofNat 7261650471801, Int.ofNat 28109610352547, Int.negSucc 52067543552863, Int.ofNat 59066488822327, Int.negSucc 47407211853401, Int.ofNat 22702748453251, Int.ofNat 6074174761812, Int.negSucc 28469237800648,
    Int.ofNat 36461919690027, Int.negSucc 29271933199904, Int.ofNat 11104055193106, Int.ofNat 8449057503907, Int.negSucc 20391698812319, Int.ofNat 20823265154502, Int.negSucc 10772494494292, Int.negSucc 2557555800836,
    Int.ofNat 11579340523393, Int.negSucc 12683226190241, Int.ofNat 6189107428748, Int.ofNat 2500478347037, Int.negSucc 7476191724114, Int.ofNat 6905978997359, Int.negSucc 2066044846571, Int.negSucc 3330520180668,
    Int.ofNat 4959271658682, Int.negSucc 2589968519993, Int.negSucc 765815574560, Int.ofNat 2834804220405, Int.negSucc 2516657010418, Int.ofNat 48019497219, Int.ofNat 1902890830393, Int.negSucc 1579045271323,
    Int.ofNat 112218418844, Int.ofNat 787164439572, Int.negSucc 940772667059, Int.ofNat 136484774073, Int.ofNat 344841252883, Int.negSucc 47571577454, Int.ofNat 125969334014, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 59631288792136, Int.negSucc 119742984248085, Int.ofNat 121061822596589, Int.negSucc 122999800586406, Int.ofNat 125039299215763, Int.negSucc 126671916402668, Int.ofNat 126953594116850, Int.negSucc 125203862207342,
    Int.ofNat 120153227408059, Int.negSucc 111256611332734, Int.ofNat 97301899846790, Int.negSucc 78469046424659, Int.ofNat 54317115792002, Int.negSucc 26484414662773, Int.negSucc 3939546186118, Int.ofNat 33558885599604,
    Int.negSucc 59703483045732, Int.ofNat 78255663832408, Int.negSucc 86451111526144, Int.ofNat 82178204577935, Int.negSucc 65338021738235, Int.ofNat 38703976023647, Int.negSucc 6503748249182, Int.negSucc 24051094964029,
    Int.ofNat 46959386434793, Int.negSucc 56343907683532, Int.ofNat 50599849044559, Int.negSucc 31922758145644, Int.ofNat 6099006039833, Int.ofNat 17885954792442, Int.negSucc 33067105104301, Int.ofNat 34451187326147,
    Int.negSucc 23162675881635, Int.ofNat 5025689345860, Int.ofNat 12375900710956, Int.negSucc 21268984885262, Int.ofNat 19338139027203, Int.negSucc 9011468631986, Int.negSucc 3901107582314, Int.ofNat 12041390088393,
    Int.negSucc 12392321116153, Int.ofNat 6189107428748, Int.ofNat 2429866646427, Int.negSucc 7595260112662, Int.ofNat 6980403789890, Int.negSucc 2540699664677, Int.negSucc 2741855894541, Int.ofNat 5076292273435,
    Int.negSucc 3099873902079, Int.negSucc 293479383759, Int.ofNat 2419497441038, Int.negSucc 2676132564957, Int.ofNat 935739734020, Int.ofNat 1349274478725, Int.negSucc 2064563839125, Int.ofNat 830888054906,
    Int.ofNat 748148791471, Int.negSucc 1251842020990, Int.ofNat 258066163717, Int.ofNat 301733311661, Int.negSucc 69092052969, Int.ofNat 185954731164, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44312924730393, Int.ofNat 87728524317041, Int.negSucc 85613537445368, Int.ofNat 81529262107754, Int.negSucc 75872251197622, Int.ofNat 67827472720698, Int.negSucc 57707013973027, Int.ofNat 44873299349363,
    Int.negSucc 29758231451450, Int.ofNat 12274173006244, Int.ofNat 6757765405875, Int.negSucc 26480426546123, Int.ofNat 45526905311063, Int.negSucc 61981377304624, Int.ofNat 74218832971862, Int.negSucc 79863274287228,
    Int.ofNat 78036218634383, Int.negSucc 67381955058629, Int.ofNat 49188560173855, Int.negSucc 24764165005703, Int.negSucc 1898147976044, Int.ofNat 26761921152716, Int.negSucc 45101508127914, Int.ofNat 53018724743600,
    Int.negSucc 49250771787328, Int.ofNat 34225587536953, Int.negSucc 12617994299353, Int.negSucc 10157044740578, Int.ofNat 27305857553730, Int.negSucc 34020584927910, Int.ofNat 29265500308998, Int.negSucc 15050333692519,
    Int.negSucc 2159046409099, Int.ofNat 15958982463394, Int.negSucc 21377601210044, Int.ofNat 16803743483403, Int.negSucc 6091263183497, Int.negSucc 5556420186032, Int.ofNat 12496454617706, Int.negSucc 11701939606508,
    Int.ofNat 5434443730765, Int.ofNat 2500478347037, Int.negSucc 7595260112662, Int.ofNat 6945189045302, Int.negSucc 2651384023765, Int.negSucc 2168130041443, Int.ofNat 4888599966487, Int.negSucc 3650451166128,
    Int.ofNat 260721458637, Int.ofNat 2140921202679, Int.negSucc 2767244246767, Int.ofNat 1612886108743, Int.ofNat 734633294095, Int.negSucc 2329579560745, Int.ofNat 1499701389644, Int.ofNat 568844373859,
    Int.negSucc 1449829138078, Int.ofNat 426050924386, Int.ofNat 184230160033, Int.negSucc 96407515771, Int.ofNat 263796246535, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4382927878298, Int.ofNat 9786432414870, Int.negSucc 12222314903071, Int.ofNat 16625302297958, Int.negSucc 22254936695093, Int.ofNat 29549123728847, Int.negSucc 37551315044380, Int.ofNat 46481516139487,
    Int.negSucc 55067076686208, Int.ofNat 63208706985598, Int.negSucc 69342878228389, Int.ofNat 73083045931987, Int.negSucc 72894624425958, Int.ofNat 68419653753713, Int.negSucc 58862515489830, Int.ofNat 44502057832163,
    Int.negSucc 26159937618872, Int.ofNat 5288057138132, Int.ofNat 15358053600289, Int.negSucc 33439082287627, Int.ofNat 45443063502367, Int.negSucc 49760047144467, Int.ofNat 44816367860273, Int.negSucc 31808413979457,
    Int.ofNat 13288348939549, Int.ofNat 6664469595785, Int.negSucc 22802196645204, Int.ofNat 31659672583340, Int.negSucc 30548573533568, Int.ofNat 20791631981288, Int.negSucc 5876411666908, Int.negSucc 9137700057020,
    Int.ofNat 18506092702874, Int.negSucc 20016669940220, Int.ofNat 13444274942144, Int.negSucc 2488626738361, Int.negSucc 7369834244622, Int.ofNat 12590473677520, Int.negSucc 10855247979169, Int.ofNat 4255070392535,
    Int.ofNat 2875278183908, Int.negSucc 7476191724114, Int.ofNat 6980403789890, Int.negSucc 2651384023765, Int.negSucc 1925794408520, Int.ofNat 4664173926009, Int.negSucc 4127503902399, Int.ofNat 842275766252,
    Int.ofNat 2088230511644, Int.negSucc 2950673778298, Int.ofNat 1965387260253, Int.ofNat 276430851848, Int.negSucc 2324376108056, Int.ofNat 1969990103416, Int.ofNat 243440405096, Int.negSucc 1475108539495,
    Int.ofNat 638503821339, Int.negSucc 19130620660, Int.negSucc 129273714330, Int.ofNat 359722154365, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 32066220266689, Int.negSucc 64355678127863, Int.ofNat 64841599982573, Int.negSucc 65615857508573, Int.ofNat 66289784542157, Int.negSucc 66780656753027, Int.ofNat 66463863704999, Int.negSucc 65225773827837,
    Int.ofNat 62241318202160, Int.negSucc 57518634533308, Int.ofNat 50204856769986, Int.negSucc 40687411336398, Int.ofNat 28427800657392, Int.negSucc 14488085520805, Int.negSucc 950754210150, Int.ofNat 16064287467580,
    Int.negSucc 29802283274202, Int.ofNat 40076375155674, Int.negSucc 45477780644669, Int.ofNat 44906384241212, Int.negSucc 37804270661092, Int.ofNat 25448844569282, Int.negSucc 9198241797893, Int.negSucc 7295746235175,
    Int.ofNat 21282848100615, Int.negSucc 29293772692214, Int.ofNat 29681579987277, Int.negSucc 22780770040134, Int.ofNat 10227508036220, Int.ofNat 3413039973229, Int.negSucc 14630853347188, Int.ofNat 19557091864590,
    Int.negSucc 17117629998498, Int.ofNat 9209892115755, Int.ofNat 1305748815890, Int.negSucc 9362565208532, Int.ofNat 12338748435914, Int.negSucc 9701236519006, Int.ofNat 2844935024565, Int.ofNat 3788910423630,
    Int.negSucc 7469944597549, Int.ofNat 6905978997359, Int.negSucc 2540699664677, Int.negSucc 2168130041443, Int.ofNat 4664173926009, Int.negSucc 4320912657680, Int.ofNat 1232871291938, Int.ofNat 2168534242763,
    Int.negSucc 3216148957201, Int.ofNat 2030612976940, Int.ofNat 72607827761, Int.negSucc 2088086209014, Int.ofNat 2167644968499, Int.negSucc 197807361146, Int.negSucc 1307416023098, Int.ofNat 884895106853,
    Int.negSucc 305846487565, Int.negSucc 166619454025, Int.ofNat 471635713502, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21109293015874, Int.ofNat 41698607628640, Int.negSucc 40576350969039, Int.ofNat 38348070691709, Int.negSucc 35358928195200, Int.ofNat 31115836194425, Int.negSucc 25889693105456, Int.ofNat 19336580764095,
    Int.negSucc 11714418154484, Int.ofNat 3026399824727, Int.ofNat 6397626157703, Int.negSucc 16004910892258, Int.ofNat 25352847382516, Int.negSucc 33275343864705, Int.ofNat 39341540544266, Int.negSucc 42052529359990,
    Int.ofNat 41374059003891, Int.negSucc 36205906489573, Int.ofNat 27433076314136, Int.negSucc 15264979694945, Int.ofNat 1663599240524, Int.ofNat 11538586133815, Int.negSucc 22161204239753, Int.ofNat 27828501039365,
    Int.negSucc 27957950667399, Int.ofNat 21782186991776, Int.negSucc 11529692055066, Int.negSucc 763780668421, Int.ofNat 11548621130766, Int.negSucc 17781687406760, Int.ofNat 18339666170134, Int.negSucc 12747537131503,
    Int.ofNat 3955343056073, Int.ofNat 5106119352128, Int.negSucc 11136918575295, Int.ofNat 11696658487383, Int.negSucc 7793173382715, Int.ofNat 1043943852908, Int.ofNat 5119926031848, Int.negSucc 7646713786828,
    Int.ofNat 6381980329353, Int.negSucc 2066044846571, Int.negSucc 2741855894541, Int.ofNat 4888599966487, Int.negSucc 4127503902399, Int.ofNat 1232871291938, Int.ofNat 2220868065425, Int.negSucc 3417424472284,
    Int.ofNat 1958929324935, Int.ofNat 69613065034, Int.negSucc 1741442007106, Int.ofNat 2124993034852, Int.negSucc 688557874324, Int.negSucc 980533380015, Int.ofNat 1145692461763, Int.negSucc 655642555877,
    Int.negSucc 206463236510, Int.ofNat 594671117024, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5299636008745, Int.ofNat 11187134756783, Int.negSucc 12220749566836, Int.ofNat 14384625023625, Int.negSucc 16880912176617, Int.ofNat 20336306072620, Int.negSucc 23843761260864, Int.ofNat 27926032992837,
    Int.negSucc 31542222199201, Int.ofNat 35054036395649, Int.negSucc 37339172528151, Int.ofNat 38579877421911, Int.negSucc 37775525736986, Int.ofNat 35010367205387, Int.negSucc 29790077980373, Int.ofNat 22297344077096,
    Int.negSucc 12993242521752, Int.ofNat 2353716112806, Int.ofNat 8037921163825, Int.negSucc 17482876042268, Int.ofNat 23843930745057, Int.negSucc 26738820197041, Int.ofNat 24862489368257, Int.negSucc 18889239090466,
    Int.ofNat 9694079509403, Int.ofNat 934223154478, Int.negSucc 10207439719226, Int.ofNat 16537837609802, Int.negSucc 17730481605335, Int.ofNat 14185042449467, Int.negSucc 6911822925128, Int.negSucc 1787387594982,
    Int.ofNat 8547001196722, Int.negSucc 11827805915850, Int.ofNat 10222360587117, Int.negSucc 4967928669713, Int.negSucc 1273053597026, Int.ofNat 6352887077477, Int.negSucc 7675334749852, Int.ofNat 5277487287354,
    Int.negSucc 1052175316254, Int.negSucc 3330520180668, Int.ofNat 5076292273435, Int.negSucc 3650451166128, Int.ofNat 842275766252, Int.ofNat 2168534242763, Int.negSucc 3417424472284, Int.ofNat 1912168666964,
    Int.ofNat 125595349396, Int.negSucc 1443205008241, Int.ofNat 1963557399993, Int.negSucc 1138426010819, Int.negSucc 579551475422, Int.ofNat 1394183496590, Int.negSucc 1030657172907, Int.negSucc 245998749884,
    Int.ofNat 721196886603, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 17228162209356, Int.negSucc 34510837190576, Int.ofNat 34564670301744, Int.negSucc 34661143528197, Int.ofNat 34573324130490, Int.negSucc 34334945197494, Int.ofNat 33563167769576, Int.negSucc 32353085536164,
    Int.ofNat 30162601837032, Int.negSucc 27246563004237, Int.ofNat 22969078981137, Int.negSucc 17869329148189, Int.ofNat 11372265701129, Int.negSucc 4404878898489, Int.negSucc 3337894243566, Int.ofNat 10577555077022,
    Int.negSucc 17210348141210, Int.ofNat 21939075464672, Int.negSucc 24362469868558, Int.ofNat 23834096637575, Int.negSucc 20087869523191, Int.ofNat 13818217338118, Int.negSucc 5391644602980, Int.negSucc 3167814759161,
    Int.ofNat 10862996228950, Int.negSucc 15632669158047, Int.ofNat 16676841768020, Int.negSucc 13859446173870, Int.ofNat 7599286397346, Int.negSucc 247999200906, Int.negSucc 6683807566170, Int.ofNat 10690034924205,
    Int.negSucc 10791521352700, Int.ofNat 7492237271782, Int.negSucc 1654147087988, Int.negSucc 3740040559896, Int.ofNat 6986780509450, Int.negSucc 7088683557437, Int.ofNat 3789826291432, Int.ofNat 335042453661,
    Int.negSucc 3732428445573, Int.ofNat 4959271658682, Int.negSucc 3099873902079, Int.ofNat 260721458637, Int.ofNat 2088230511644, Int.negSucc 3216148957201, Int.ofNat 1958929324935, Int.ofNat 125595349396,
    Int.negSucc 1326540732036, Int.ofNat 1832556256423, Int.negSucc 1454949749529, Int.negSucc 218656320922, Int.ofNat 1600531488141, Int.negSucc 1380570507973, Int.negSucc 281873567575, Int.ofNat 841396367704,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8375985653288, Int.ofNat 16387737142296, Int.negSucc 15828101669734, Int.ofNat 14523086283564, Int.negSucc 12966532208189, Int.ofNat 10638805007841, Int.negSucc 7988883970224, Int.ofNat 4607866598253,
    Int.negSucc 903087007635, Int.negSucc 3311418835790, Int.ofNat 7671549980875, Int.negSucc 12024398709036, Int.ofNat 16082275261816, Int.negSucc 19304069513490, Int.ofNat 21578267078522, Int.negSucc 22094508395363,
    Int.ofNat 21091318641197, Int.negSucc 17840509940881, Int.ofNat 13091310958235, Int.negSucc 6683885696079, Int.negSucc 194179573639, Int.ofNat 6852551049155, Int.negSucc 12197944298535, Int.ofNat 15033489602259,
    Int.negSucc 15235629288369, Int.ofNat 12096806589492, Int.negSucc 6933797286899, Int.ofNat 399961395271, Int.ofNat 5603427491174, Int.negSucc 9455940662561, Int.ofNat 10589031675049, Int.negSucc 8147718619286,
    Int.ofNat 3750304718088, Int.ofNat 1462920287367, Int.negSucc 5634972822311, Int.ofNat 6882486321060, Int.negSucc 5737910927082, Int.ofNat 2205487010859, Int.ofNat 1702003369431, Int.negSucc 3980672388961,
    Int.ofNat 4496899729771, Int.negSucc 2589968519993, Int.negSucc 293479383759, Int.ofNat 2140921202679, Int.negSucc 2950673778298, Int.ofNat 2030612976940, Int.ofNat 69613065034, Int.negSucc 1443205008241,
    Int.ofNat 1832556256423, Int.negSucc 1568993433540, Int.negSucc 5606674259, Int.ofNat 1737321036400, Int.negSucc 1652087648084, Int.negSucc 310636176512, Int.ofNat 944424494362, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5223291493743, Int.ofNat 10758775014682, Int.negSucc 11119275737187, Int.ofNat 12077824343708, Int.negSucc 13009121497115, Int.ofNat 14446007534556, Int.negSucc 15689495908724, Int.ofNat 17247493201959,
    Int.negSucc 18343021446487, Int.ofNat 19437571710988, Int.negSucc 19724522397765, Int.ofNat 19596628921456, Int.negSucc 18353056750392, Int.ofNat 16310782564482, Int.negSucc 13104430330122, Int.ofNat 8986856848424,
    Int.negSucc 4182477874359, Int.negSucc 1119770209747, Int.ofNat 6008340575624, Int.negSucc 10428484207784, Int.ofNat 13076400502634, Int.negSucc 14190567019973, Int.ofNat 12829536719841, Int.negSucc 9639404520111,
    Int.ofNat 4867268411217, Int.ofNat 638921564833, Int.negSucc 5367212636471, Int.ofNat 8893295090041, Int.negSucc 9648542203862, Int.ofNat 8175952695986, Int.negSucc 4547044895488, Int.negSucc 119565749701,
    Int.ofNat 3924769473113, Int.negSucc 6443477863963, Int.ofNat 6156403960569, Int.negSucc 3884153906575, Int.ofNat 620864781676, Int.ofNat 2764175916323, Int.negSucc 4187063460967, Int.ofNat 3846578906396,
    Int.negSucc 2028816206087, Int.negSucc 765815574560, Int.ofNat 2419497441038, Int.negSucc 2767244246767, Int.ofNat 1965387260253, Int.ofNat 72607827761, Int.negSucc 1741442007106, Int.ofNat 1963557399993,
    Int.negSucc 1454949749529, Int.negSucc 5606674259, Int.ofNat 1785238431012, Int.negSucc 1800569413421, Int.negSucc 329274347102, Int.ofNat 1019978453911, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8636930524065, Int.negSucc 17246900342710, Int.ofNat 17148131555907, Int.negSucc 16974343048567, Int.ofNat 16635757677413, Int.negSucc 16164939108255, Int.ofNat 15356829924802, Int.negSucc 14345887242907,
    Int.ofNat 12784903673795, Int.negSucc 10986424120665, Int.ofNat 8466836033213, Int.negSucc 5790463948249, Int.ofNat 2391248774423, Int.ofNat 882955179853, Int.negSucc 4578610478824, Int.ofNat 7645333123846,
    Int.negSucc 10491890915591, Int.ofNat 12132485500249, Int.negSucc 12766227925200, Int.ofNat 11916272006577, Int.negSucc 9599386604111, Int.ofNat 6264780137743, Int.negSucc 1854393162486, Int.negSucc 2275789329531,
    Int.ofNat 6177550055266, Int.negSucc 8372155505886, Int.ofNat 8939997953885, Int.negSucc 7528426692487, Int.ofNat 4322458930361, Int.negSucc 660255648123, Int.negSucc 3236832401096, Int.ofNat 5516498104263,
    Int.negSucc 6130807960445, Int.ofNat 4844184662300, Int.negSucc 1871261120270, Int.negSucc 1025426791643, Int.ofNat 3495880493610, Int.negSucc 4291713317037, Int.ofNat 3126217830053, Int.negSucc 1213688728859,
    Int.negSucc 1268593371425, Int.ofNat 2834804220405, Int.negSucc 2676132564957, Int.ofNat 1612886108743, Int.ofNat 276430851848, Int.negSucc 2088086209014, Int.ofNat 2124993034852, Int.negSucc 1138426010819,
    Int.negSucc 218656320922, Int.ofNat 1737321036400, Int.negSucc 1800569413421, Int.negSucc 335730706849, Int.ofNat 1059977608966, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2329403785669, Int.ofNat 4346570911292, Int.negSucc 4169064736556, Int.ofNat 3367468409324, Int.negSucc 2689221258130, Int.ofNat 1400944457922, Int.negSucc 227555053269, Int.negSucc 1490826626807,
    Int.ofNat 3073555957805, Int.negSucc 5031478252307, Int.ofNat 6774874481554, Int.negSucc 8572002914754, Int.ofNat 10008974544046, Int.negSucc 11032511429026, Int.ofNat 11529946465852, Int.negSucc 11118296636584,
    Int.ofNat 10120320325425, Int.negSucc 7942781238574, Int.ofNat 5395735676886, Int.negSucc 1928015398544, Int.negSucc 1334903762891, Int.ofNat 4618702766828, Int.negSucc 6969056136114, Int.ofNat 8170556527949,
    Int.negSucc 8087509713536, Int.ofNat 6274315278016, Int.negSucc 3712206117882, Int.ofNat 171276934496, Int.ofNat 2861340769801, Int.negSucc 5117973438645, Int.ofNat 5953436483570, Int.negSucc 4880622315081,
    Int.ofNat 2853269924984, Int.ofNat 139458161760, Int.negSucc 2648013220347, Int.ofNat 3936538159365, Int.negSucc 4006374462631, Int.ofNat 2254640893582, Int.negSucc 56030461043, Int.negSucc 1900481895537,
    Int.ofNat 3133012304224, Int.negSucc 2516657010418, Int.ofNat 935739734020, Int.ofNat 734633294095, Int.negSucc 2324376108056, Int.ofNat 2167644968499, Int.negSucc 688557874324, Int.negSucc 579551475422,
    Int.ofNat 1600531488141, Int.negSucc 1652087648084, Int.negSucc 329274347102, Int.ofNat 1059977608966, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4038452604469, Int.ofNat 8219727066034, Int.negSucc 8308533495255, Int.ofNat 8676277244143, Int.negSucc 8929053690815, Int.ofNat 9436389422299, Int.negSucc 9705186142856, Int.ofNat 10176651696509,
    Int.negSucc 10229331891954, Int.ofNat 10398971794329, Int.negSucc 9943892211508, Int.ofNat 9498009074437, Int.negSucc 8270954787422, Int.ofNat 6966842867075, Int.negSucc 4897241249755, Int.ofNat 2758629170368,
    Int.negSucc 171465872059, Int.negSucc 2319185189399, Int.ofNat 4609762279331, Int.negSucc 6504425407551, Int.ofNat 7422080625859, Int.negSucc 7686454310237, Int.ofNat 6540897545616, Int.negSucc 4804466982834,
    Int.ofNat 2069027347078, Int.ofNat 728475973074, Int.negSucc 3266078733155, Int.ofNat 5131737683792, Int.negSucc 5500434619759, Int.ofNat 4884191838635, Int.negSucc 2825423786918, Int.ofNat 316218715667,
    Int.ofNat 2026822814424, Int.negSucc 3824503930343, Int.ofNat 3936037699594, Int.negSucc 3043563494466, Int.ofNat 1066473331924, Int.ofNat 1260121496004, Int.negSucc 2559739670848, Int.ofNat 3038368291498,
    Int.negSucc 2069621020769, Int.ofNat 48019497219, Int.ofNat 1349274478725, Int.negSucc 2329579560745, Int.ofNat 1969990103416, Int.negSucc 197807361146, Int.negSucc 980533380015, Int.ofNat 1394183496590,
    Int.negSucc 1380570507973, Int.negSucc 310636176512, Int.ofNat 1019978453911, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4047155253736, Int.negSucc 7929728263491, Int.ofNat 7929514983339, Int.negSucc 7595055045581, Int.ofNat 7382265102425, Int.negSucc 6826059533709, Int.ofNat 6311428368924, Int.negSucc 5459358727117,
    Int.ofNat 4546426605859, Int.negSucc 3350555689684, Int.ofNat 1999772066128, Int.negSucc 511486235067, Int.negSucc 1170342871802, Int.ofNat 2721859147619, Int.negSucc 4401148243110, Int.ofNat 5579443031273,
    Int.negSucc 6699939741305, Int.ofNat 6963400645173, Int.negSucc 6927471632115, Int.ofNat 5916872620715, Int.negSucc 4467280355009, Int.ofNat 2394764516692, Int.negSucc 26086665552, Int.negSucc 2134187842593,
    Int.ofNat 4131072647427, Int.negSucc 5036109612081, Int.ofNat 5263673523197, Int.negSucc 4214680916985, Int.ofNat 2392771848610, Int.negSucc 229160537246, Int.negSucc 2116649367005, Int.ofNat 3415154132375,
    Int.negSucc 4004801957471, Int.ofNat 3205772977337, Int.negSucc 1430664893833, Int.negSucc 408802168821, Int.ofNat 2329606217784, Int.negSucc 2939664218497, Int.ofNat 2424155858986, Int.negSucc 1234423217225,
    Int.negSucc 829199848195, Int.ofNat 1902890830393, Int.negSucc 2064563839125, Int.ofNat 1499701389644, Int.ofNat 243440405096, Int.negSucc 1307416023098, Int.ofNat 1145692461763, Int.negSucc 1030657172907,
    Int.negSucc 281873567575, Int.ofNat 944424494362, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 240601418565, Int.negSucc 679231237244, Int.ofNat 727643388314, Int.negSucc 1174220612294, Int.ofNat 1452385719453, Int.negSucc 2128647299519, Int.ofNat 2595121116469, Int.negSucc 3439076189987,
    Int.ofNat 4005088610721, Int.negSucc 4880955444055, Int.ofNat 5387082843418, Int.negSucc 6064373348137, Int.ofNat 6279099434669, Int.negSucc 6453425598354, Int.ofNat 6124868015770, Int.negSucc 5517020223135,
    Int.ofNat 4499391074852, Int.negSucc 3041933548442, Int.ofNat 1470178205958, Int.ofNat 487697169486, Int.negSucc 2087611255002, Int.ofNat 3733758034080, Int.negSucc 4575621881722, Int.ofNat 4955820099814,
    Int.negSucc 4460296634268, Int.ofNat 3174893864736, Int.negSucc 1560034520264, Int.negSucc 610065665380, Int.ofNat 2185926112593, Int.negSucc 3512661459407, Int.ofNat 3734342618400, Int.negSucc 2972821280628,
    Int.ofNat 1673492115298, Int.ofNat 387720355609, Int.negSucc 1804758120775, Int.ofNat 2757997649172, Int.negSucc 2729819742589, Int.ofNat 1398112864246, Int.negSucc 136502458515, Int.negSucc 1466278072291,
    Int.ofNat 2165752943515, Int.negSucc 1579045271323, Int.ofNat 830888054906, Int.ofNat 568844373859, Int.negSucc 1475108539495, Int.ofNat 884895106853, Int.negSucc 655642555877, Int.negSucc 245998749884,
    Int.ofNat 841396367704, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r1_e0_M : List (List Int) := bx_LHB_3_r1_e0_p0 ++ bx_LHB_3_r1_e0_p1 ++ bx_LHB_3_r1_e0_p2 ++ bx_LHB_3_r1_e0_p3 ++ bx_LHB_3_r1_e0_p4 ++ bx_LHB_3_r1_e0_p5 ++ bx_LHB_3_r1_e0_p6
private def bx_LHB_3_r1_e0 : List (List Int) × Nat := (bx_LHB_3_r1_e0_M, 1048670491428581)
private def bx_LHB_3_r1 : List (List (List Int) × Nat) := [bx_LHB_3_r1_e0]

private def bx_LHB_3_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 184669309116135298, Int.ofNat 213055609056129600, Int.ofNat 170083781504530521, Int.negSucc 573868105614983167, Int.ofNat 791725711955453064, Int.negSucc 730589766213819428, Int.ofNat 450832062515453628, Int.negSucc 115463212901942758,
    Int.negSucc 111144502799471814, Int.ofNat 149397274869128702, Int.negSucc 28836860824025650, Int.negSucc 151204634460676091, Int.ofNat 288855868659389689, Int.negSucc 330878981512931331, Int.ofNat 283990414419986652, Int.negSucc 191864365162833574,
    Int.ofNat 101224437322678509, Int.negSucc 39003890196434696, Int.ofNat 8609851715591422, Int.ofNat 477506851065437, Int.negSucc 718768535999124, Int.negSucc 291141588971435, Int.ofNat 343649805486218, Int.ofNat 62355149199439,
    Int.negSucc 212496601844125, Int.ofNat 56488579544507, Int.ofNat 93234321092720, Int.negSucc 58837297152521, Int.negSucc 70545239356244, Int.ofNat 121186340018993, Int.negSucc 36125971936008, Int.negSucc 91598413380343,
    Int.ofNat 135825293245614, Int.negSucc 59872216332479, Int.negSucc 60420264341948, Int.ofNat 117093529601697, Int.negSucc 70107009131005, Int.negSucc 26660149704607, Int.ofNat 84004022760384, Int.negSucc 60311345637453,
    Int.negSucc 8466349688997, Int.ofNat 54388949873001, Int.negSucc 42981900409863, Int.negSucc 2724933707636, Int.ofNat 33985220923141, Int.negSucc 26703919654524, Int.negSucc 2255469938893, Int.ofNat 20970968709394,
    Int.negSucc 15098279981905, Int.negSucc 3146522509172, Int.ofNat 12886851368267, Int.negSucc 7372805616432, Int.negSucc 3355726912143, Int.ofNat 7551243308254, Int.negSucc 3207206039458, Int.negSucc 3046948497312,
    Int.ofNat 4416838385983, Int.negSucc 810279312215, Int.negSucc 2553330104003, Int.ofNat 2161960250242, Int.ofNat 407053215325, Int.negSucc 1650790721028, Int.ofNat 689927054767, Int.ofNat 589185871492,
    Int.negSucc 703647698238, Int.ofNat 150082294620, Int.ofNat 237927184125, Int.negSucc 329285612849, Int.ofNat 167068122554, Int.ofNat 135172384488, Int.negSucc 101296988866, Int.ofNat 69141651858,
    Int.negSucc 66615983189, Int.negSucc 36508417624, Int.negSucc 14205269207, Int.negSucc 24034215627, Int.negSucc 1415733741, Int.negSucc 5554509054, Int.negSucc 54078107, Int.negSucc 703196429
],
  [
    Int.ofNat 213055609056129600, Int.negSucc 142067290891432009, Int.negSucc 548806521834973795, Int.ofNat 1259924204176843017, Int.negSucc 1608186844921542592, Int.ofNat 1429375587797797763, Int.negSucc 850787717421366277, Int.ofNat 190255257326158062,
    Int.ofNat 239539874070989387, Int.negSucc 294689343534487355, Int.ofNat 42793969683444475, Int.ofNat 316921499445733449, Int.negSucc 585348119933666208, Int.ofNat 661694073365907890, Int.negSucc 563073188275544772, Int.ofNat 377637803606373600,
    Int.negSucc 197646593105779859, Int.ofNat 75256471271670122, Int.negSucc 16105109685161379, Int.negSucc 1208455039947207, Int.ofNat 1420413506723620, Int.ofNat 607500627608085, Int.negSucc 679342155766368, Int.negSucc 136897039410623,
    Int.ofNat 424937950163925, Int.negSucc 106747942760758, Int.negSucc 188907416554162, Int.ofNat 114875721439590, Int.ofNat 144172799255723, Int.negSucc 241740488579466, Int.ofNat 68780577298174, Int.ofNat 185828126828866,
    Int.negSucc 270975006283912, Int.ofNat 116618629137205, Int.ofNat 123487487005312, Int.negSucc 234247640821344, Int.ofNat 138025108279979, Int.ofNat 55584959761309, Int.negSucc 168522782528862, Int.ofNat 119347586055800,
    Int.ofNat 18578394101547, Int.negSucc 109352307878798, Int.ofNat 85299393585331, Int.ofNat 6520019356152, Int.negSucc 68439409821069, Int.ofNat 53053097267815, Int.ofNat 5161661092375, Int.negSucc 42293036587859,
    Int.ofNat 29990799648765, Int.ofNat 6744728719651, Int.negSucc 25987608588873, Int.ofNat 14596920577281, Int.ofNat 7074305545900, Int.negSucc 15221284167127, Int.ofNat 6166359901161, Int.ofNat 6333449920645,
    Int.negSucc 8775027461112, Int.ofNat 1359956286800, Int.ofNat 5184265342251, Int.negSucc 4040309950356, Int.negSucc 880581018720, Int.ofNat 3030752717992, Int.negSucc 1390184082456, Int.negSucc 925371080135,
    Int.ofNat 1554304202385, Int.negSucc 446939713842, Int.negSucc 696096501454, Int.ofNat 661240340865, Int.negSucc 108637020871, Int.negSucc 33381332314, Int.ofNat 296612395771, Int.negSucc 201649146943,
    Int.negSucc 10127010751, Int.negSucc 67748744893, Int.negSucc 72265934797, Int.negSucc 9765223866, Int.negSucc 25119105045, Int.negSucc 644859746, Int.negSucc 4187915092, Int.negSucc 5288224
],
  [
    Int.ofNat 170083781504530521, Int.negSucc 548806521834973795, Int.ofNat 1041163310543198556, Int.negSucc 1500862985592155934, Int.ofNat 1625814269816144814, Int.negSucc 1309699706927603593, Int.ofNat 695144069952300639, Int.negSucc 75165341304977564,
    Int.negSucc 282907080706524306, Int.ofNat 276933893695196858, Int.ofNat 3487362649970778, Int.negSucc 359513095250180427, Int.ofNat 606442785145460582, Int.negSucc 660044506744468706, Int.ofNat 547691095285720856, Int.negSucc 359366957314349487,
    Int.ofNat 183550041374438050, Int.negSucc 67328869603421246, Int.ofNat 12971651969426326, Int.ofNat 1877409659598506, Int.negSucc 1346739288620484, Int.negSucc 682271542823347, Int.ofNat 653463353380677, Int.ofNat 172722476917587,
    Int.negSucc 423736991327840, Int.ofNat 88423344420290, Int.ofNat 194992629270069, Int.negSucc 105338290015788, Int.negSucc 153826771927454, Int.ofNat 239772948246347, Int.negSucc 57999656691738, Int.negSucc 194156684295593,
    Int.ofNat 269487789688364, Int.negSucc 107791023777407, Int.negSucc 131160124859148, Int.ofNat 234602419811243, Int.negSucc 132163112690269, Int.negSucc 61605377539183, Int.ofNat 169686009370624, Int.negSucc 115825225207460,
    Int.negSucc 22650196726360, Int.ofNat 110405241196826, Int.negSucc 83204935885561, Int.negSucc 9025188424724, Int.ofNat 69028011798821, Int.negSucc 51772259955416, Int.negSucc 6583681918127, Int.ofNat 42470216962541,
    Int.negSucc 29174939853237, Int.negSucc 7435461512991, Int.ofNat 25930746573688, Int.negSucc 14097338406693, Int.negSucc 7284880838603, Int.ofNat 15085355566608, Int.negSucc 6015250336551, Int.negSucc 6365558583030,
    Int.ofNat 8744864385648, Int.negSucc 1375658750687, Int.negSucc 5199768246578, Int.ofNat 4221126494366, Int.ofNat 931957475124, Int.negSucc 3309935590642, Int.ofNat 1316045661178, Int.ofNat 1225109652267,
    Int.negSucc 1399819906378, Int.ofNat 265543039951, Int.ofNat 492644975139, Int.negSucc 649803173749, Int.ofNat 323921220502, Int.ofNat 276217948927, Int.negSucc 204997803656, Int.ofNat 133963030385,
    Int.negSucc 131372238572, Int.negSucc 73868053387, Int.negSucc 27626977319, Int.negSucc 47439806858, Int.negSucc 2711462692, Int.negSucc 10837184473, Int.negSucc 99956579, Int.negSucc 1358594945
],
  [
    Int.negSucc 573868105614983167, Int.ofNat 1259924204176843017, Int.negSucc 1500862985592155934, Int.ofNat 1649691510358807189, Int.negSucc 1512605205589266422, Int.ofNat 1057107507852260093, Int.negSucc 439276262213824267, Int.negSucc 89187928576363350,
    Int.ofNat 327564682821032992, Int.negSucc 231046133899710669, Int.negSucc 84495428105630981, Int.ofNat 426549758081277049, Int.negSucc 635436688516047587, Int.ofNat 652655351849024855, Int.negSucc 520119252642670598, Int.ofNat 329085663084869226,
    Int.negSucc 161141832141913829, Int.ofNat 55188425459315801, Int.negSucc 8415523100381407, Int.negSucc 2715654119741609, Int.ofNat 1164445386481435, Int.ofNat 797996117322482, Int.negSucc 601615426699011, Int.negSucc 230566634602668,
    Int.ofNat 417913022455817, Int.negSucc 57249573112925, Int.negSucc 203812157664630, Int.ofNat 89037247276810, Int.ofNat 168823601988732, Int.negSucc 235131722011486, Int.ofNat 39851935128711, Int.ofNat 206956349175969,
    Int.negSucc 265577152501526, Int.ofNat 92336937346446, Int.ofNat 143628277804644, Int.negSucc 234304954411693, Int.ofNat 121569119538289, Int.ofNat 71901128521357, Int.negSucc 171376458721930, Int.ofNat 109484190871339,
    Int.ofNat 29889917421761, Int.negSucc 112306197593881, Int.ofNat 79612230270019, Int.ofNat 13600621574030, Int.negSucc 70382458527010, Int.ofNat 49692577547061, Int.ofNat 9259160088808, Int.negSucc 43254366712757,
    Int.ofNat 27911396378951, Int.ofNat 8993940410546, Int.negSucc 26254083664621, Int.ofNat 13294346953270, Int.ofNat 8196716852565, Int.negSucc 15173373582143, Int.ofNat 5371881599323, Int.ofNat 6870181365089,
    Int.negSucc 8596816752815, Int.ofNat 870670931284, Int.ofNat 5377257936908, Int.negSucc 3832454841146, Int.negSucc 1131616421554, Int.ofNat 3043345773272, Int.negSucc 1243892300427, Int.negSucc 1011589034660,
    Int.ofNat 1524317745750, Int.negSucc 388710025180, Int.negSucc 723834265506, Int.ofNat 656203810876, Int.negSucc 81401105499, Int.negSucc 48712318522, Int.ofNat 292547969527, Int.negSucc 199575187363,
    Int.negSucc 15900096412, Int.negSucc 64906408969, Int.negSucc 71551657864, Int.negSucc 9100810143, Int.negSucc 24155878140, Int.negSucc 577028419, Int.negSucc 3944874335, Int.negSucc 2646147
],
  [
    Int.ofNat 791725711955453064, Int.negSucc 1608186844921542592, Int.ofNat 1625814269816144814, Int.negSucc 1512605205589266422, Int.ofNat 1181376267936234493, Int.negSucc 665702340902338300, Int.ofNat 121996351737988917, Int.ofNat 253480777995675547,
    Int.negSucc 336103907702779550, Int.ofNat 139580523386308867, Int.ofNat 200766130244267094, Int.negSucc 509769802634839501, Int.ofNat 662969183587397533, Int.negSucc 633432790773689401, Int.ofNat 478354733407687507, Int.negSucc 287571473214198133,
    Int.ofNat 132194309319646783, Int.negSucc 40377168007856701, Int.ofNat 3320972039583424, Int.ofNat 3390036262787375, Int.negSucc 819691753060870, Int.negSucc 934565944706268, Int.ofNat 513204796299975, Int.ofNat 305704448546478,
    Int.negSucc 402072358641622, Int.ofNat 13816322805836, Int.ofNat 211871877776577, Int.negSucc 63934316720970, Int.negSucc 188559161494057, Int.ofNat 226431051674620, Int.negSucc 13790849572993, Int.negSucc 223714337937229,
    Int.ofNat 258742219829346, Int.negSucc 70590530113209, Int.negSucc 159981468249572, Int.ofNat 232711634816984, Int.negSucc 106645939112515, Int.negSucc 85357721722444, Int.ofNat 172653093240359, Int.negSucc 100343196273329,
    Int.negSucc 39284475861252, Int.ofNat 114043459210113, Int.negSucc 74211591659282, Int.negSucc 19489934154750, Int.ofNat 71488826978801, Int.negSucc 46462818714362, Int.negSucc 12645439152463, Int.ofNat 43660785236380,
    Int.negSucc 25909420658031, Int.negSucc 10751715393210, Int.ofNat 26188770966251, Int.negSucc 12070820729212, Int.negSucc 8927249331031, Int.ofNat 14925459231519, Int.negSucc 4790608395038, Int.negSucc 7127487584056,
    Int.ofNat 8423462040980, Int.negSucc 640181135439, Int.negSucc 5443033372738, Int.ofNat 3890166781224, Int.ofNat 1275747505845, Int.negSucc 3315457355177, Int.ofNat 1119839138213, Int.ofNat 1356929178276,
    Int.negSucc 1370622452808, Int.ofNat 161782177893, Int.ofNat 540141058597, Int.negSucc 621037509868, Int.ofNat 292821979499, Int.ofNat 292476604363, Int.negSucc 211463355178, Int.ofNat 120930013514,
    Int.negSucc 125761039473, Int.negSucc 76155103858, Int.negSucc 25364588177, Int.negSucc 45543975669, Int.negSucc 2374997624, Int.negSucc 10049742767, Int.negSucc 77864954, Int.negSucc 1223240646
],
  [
    Int.negSucc 730589766213819428, Int.ofNat 1429375587797797763, Int.negSucc 1309699706927603593, Int.ofNat 1057107507852260093, Int.negSucc 665702340902338300, Int.ofNat 209603574893663633, Int.ofNat 173512483718184964, Int.negSucc 350959505399659618,
    Int.ofNat 270614555516349653, Int.ofNat 7562771854532283, Int.negSucc 344235558514090329, Int.ofNat 594623595660597209, Int.negSucc 676657684562330887, Int.ofNat 595850905639883309, Int.negSucc 421301733339958807, Int.ofNat 236776216661391700,
    Int.negSucc 99343255840328471, Int.ofNat 24865287275771481, Int.ofNat 1310522293095054, Int.negSucc 3587372812929881, Int.ofNat 299524944982706, Int.ofNat 1051881174343595, Int.negSucc 376111718834875, Int.negSucc 389745270244685,
    Int.ofNat 369265001499044, Int.ofNat 40981504713986, Int.negSucc 215773794514908, Int.ofNat 29714130347827, Int.ofNat 210304368902388, Int.negSucc 211025747953408, Int.negSucc 20167450152868, Int.ofNat 242121906518207,
    Int.negSucc 246436676523523, Int.ofNat 41582550912638, Int.ofNat 179310885443491, Int.negSucc 228209465367458, Int.ofNat 86228079922796, Int.ofNat 102095618505452, Int.negSucc 172953877095707, Int.ofNat 87747004296815,
    Int.ofNat 51328582970105, Int.negSucc 115713721086372, Int.ofNat 66894764235270, Int.ofNat 27154148889200, Int.negSucc 72834538941520, Int.ofNat 42213976113171, Int.ofNat 17095995214959, Int.negSucc 44383216202593,
    Int.ofNat 23377021326485, Int.ofNat 13246854012529, Int.negSucc 26359612091501, Int.ofNat 10540149282895, Int.ofNat 10273353772621, Int.negSucc 14861174266219, Int.ofNat 3738329983354, Int.ofNat 7831204669527,
    Int.negSucc 8133437720770, Int.negSucc 102416466169, Int.ofNat 5689695724264, Int.negSucc 3376944273106, Int.negSucc 1611991363981, Int.ofNat 3033122273755, Int.negSucc 942448007946, Int.negSucc 1169713580122,
    Int.ofNat 1449621058226, Int.negSucc 271124578325, Int.negSucc 771277882946, Int.ofNat 641438492721, Int.negSucc 27664981132, Int.negSucc 77946250967, Int.ofNat 282745307193, Int.negSucc 194746887887,
    Int.negSucc 26849269599, Int.negSucc 59405233555, Int.negSucc 69897002286, Int.negSucc 7874698647, Int.negSucc 22287760619, Int.negSucc 457696852, Int.negSucc 3492233200, Int.ofNat 1528438
],
  [
    Int.ofNat 450832062515453628, Int.negSucc 850787717421366277, Int.ofNat 695144069952300639, Int.negSucc 439276262213824267, Int.ofNat 121996351737988917, Int.ofNat 173512483718184964, Int.negSucc 345139548506447125, Int.ofNat 322839400708650324,
    Int.negSucc 112027484418909612, Int.negSucc 202002873297268900, Int.ofNat 494296542147299557, Int.negSucc 660870769020403391, Int.ofNat 663480562745433408, Int.negSucc 535218963380469370, Int.ofNat 350113773058226218, Int.negSucc 180251980714321354,
    Int.ofNat 65972143886640465, Int.negSucc 10773115615673311, Int.negSucc 4582544651722509, Int.ofNat 3123984329073600, Int.ofNat 340121743757498, Int.negSucc 1095431817043787, Int.ofNat 185562422529911, Int.ofNat 467742866010373,
    Int.negSucc 312337613858565, Int.negSucc 103191436396953, Int.ofNat 209705075013854, Int.ofNat 14969046874825, Int.negSucc 231548425476421, Int.ofNat 186694531147852, Int.ofNat 61733759505609, Int.negSucc 260209374448625,
    Int.ofNat 227407945515976, Int.negSucc 6083323754571, Int.negSucc 199656764761351, Int.ofNat 219414091171170, Int.negSucc 60770233019055, Int.negSucc 120382310508728, Int.ofNat 170765117686591, Int.negSucc 71589034726430,
    Int.negSucc 64717066534150, Int.ofNat 115941773998548, Int.negSucc 57203511900285, Int.negSucc 35737527547400, Int.ofNat 73200170981524, Int.negSucc 36470537141420, Int.negSucc 22058177447654, Int.ofNat 44328979503564,
    Int.negSucc 19906288343956, Int.negSucc 15826882068515, Int.ofNat 25918100493288, Int.negSucc 8479353487631, Int.negSucc 11369684287676, Int.ofNat 14308947553286, Int.negSucc 2689462197283, Int.negSucc 8206739193522,
    Int.ofNat 7715103011007, Int.ofNat 572374429914, Int.negSucc 5725320252647, Int.ofNat 3271379739847, Int.ofNat 1809919718083, Int.negSucc 3260576752223, Int.ofNat 780900762900, Int.ofNat 1546775929559,
    Int.negSucc 1300420187043, Int.negSucc 9056202197, Int.ofNat 609274624585, Int.negSucc 565544009733, Int.ofNat 239926042463, Int.ofNat 314970103517, Int.negSucc 219806257815, Int.ofNat 99127578529,
    Int.negSucc 116362313477, Int.negSucc 79103578699, Int.negSucc 21882795278, Int.negSucc 42370026225, Int.negSucc 1887036979, Int.negSucc 8829253973, Int.negSucc 48427435, Int.negSucc 1022718287
],
  [
    Int.negSucc 115463212901942758, Int.ofNat 190255257326158062, Int.negSucc 75165341304977564, Int.negSucc 89187928576363350, Int.ofNat 253480777995675547, Int.negSucc 350959505399659618, Int.ofNat 322839400708650324, Int.negSucc 151149164753198892,
    Int.negSucc 123017149988089766, Int.ofNat 411778789565338396, Int.negSucc 619556295947971024, Int.ofNat 686905788714124764, Int.negSucc 613831781742363877, Int.ofNat 451220079630403067, Int.negSucc 269173026483038229, Int.ofNat 123119564992757399,
    Int.negSucc 35788681428335455, Int.negSucc 36367502474273, Int.ofNat 5942888941344025, Int.negSucc 2032846582778299, Int.negSucc 966299898852509, Int.ofNat 1007721368278570, Int.ofNat 50208649270804, Int.negSucc 519632236259071,
    Int.ofNat 226531425897212, Int.ofNat 166271750043367, Int.negSucc 188505990682959, Int.negSucc 68342203094455, Int.ofNat 247102686960894, Int.negSucc 150346675198505, Int.negSucc 109548231272164, Int.ofNat 274187878004084,
    Int.negSucc 198788042018388, Int.negSucc 36065578228693, Int.ofNat 219104546900974, Int.negSucc 204400345640208, Int.ofNat 29595346309480, Int.ofNat 139641891592854, Int.negSucc 165249675656397, Int.ofNat 51518975955162,
    Int.ofNat 79458204278852, Int.negSucc 114614176505806, Int.ofNat 45226292585848, Int.ofNat 45350011616895, Int.negSucc 72934494795250, Int.ofNat 29512862989281, Int.ofNat 27635062603435, Int.negSucc 44108506955312,
    Int.ofNat 15857538629975, Int.ofNat 18858003666069, Int.negSucc 25477908661795, Int.ofNat 6153351073369, Int.ofNat 12902773123496, Int.negSucc 13878507614477, Int.ofNat 1236587011486, Int.ofNat 8966248146795,
    Int.negSucc 7192818403974, Int.negSucc 1517197862344, Int.ofNat 5968903170119, Int.negSucc 2610648682862, Int.negSucc 2265187013188, Int.ofNat 2931907294557, Int.negSucc 477220329063, Int.negSucc 1367934622974,
    Int.ofNat 1303761795874, Int.negSucc 94845057251, Int.negSucc 821867683631, Int.ofNat 608362500292, Int.ofNat 50027440625, Int.negSucc 117922972730, Int.ofNat 264244519337, Int.negSucc 186005146112,
    Int.negSucc 41701866035, Int.negSucc 51639793703, Int.negSucc 66918606139, Int.negSucc 6275037983, Int.negSucc 19639804915, Int.negSucc 314428575, Int.negSucc 2891730455, Int.ofNat 5556299
]
]

private def bx_LHB_3_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 111144502799471814, Int.ofNat 239539874070989387, Int.negSucc 282907080706524306, Int.ofNat 327564682821032992, Int.negSucc 336103907702779550, Int.ofNat 270614555516349653, Int.negSucc 112027484418909612, Int.negSucc 123017149988089766,
    Int.ofNat 380534475609810516, Int.negSucc 588199986821620990, Int.ofNat 686885441551450015, Int.negSucc 657227896344107934, Int.ofNat 525997232446595752, Int.negSucc 349633479779294021, Int.ofNat 186063515739403384, Int.negSucc 71339286355460060,
    Int.ofNat 12091423419976608, Int.ofNat 6410472183606474, Int.negSucc 5358953182951853, Int.ofNat 578493703738034, Int.ofNat 1404320526627403, Int.negSucc 756595634336016, Int.negSucc 300413724368429, Int.ofNat 521406319766236,
    Int.negSucc 112282284520354, Int.negSucc 219401913039401, Int.ofNat 146539779938286, Int.ofNat 127904629967676, Int.negSucc 252049543502433, Int.ofNat 100606378470907, Int.ofNat 160791821919547, Int.negSucc 280360299455837,
    Int.ofNat 159540001965056, Int.ofNat 82560558743475, Int.negSucc 234313922757839, Int.ofNat 181512251052871, Int.ofNat 6126868665151, Int.negSucc 157244882232003, Int.ofNat 154531949016490, Int.negSucc 27667107558565,
    Int.negSucc 93790368214820, Int.ofNat 110097301270474, Int.negSucc 30542813879834, Int.negSucc 54973004562928, Int.ofNat 70680624608949, Int.negSucc 20826383768291, Int.negSucc 33261429395745, Int.ofNat 42574880188368,
    Int.negSucc 10723672211671, Int.negSucc 21731945967339, Int.ofNat 24139449130310, Int.negSucc 3211416772002, Int.negSucc 14066280649502, Int.ofNat 12768130519624, Int.ofNat 271895031029, Int.negSucc 9279572610035,
    Int.ofNat 6404672259864, Int.ofNat 2188726202171, Int.negSucc 5857288455123, Int.ofNat 2294453785896, Int.ofNat 2456551248782, Int.negSucc 3055400247488, Int.ofNat 295434739953, Int.ofNat 1744662832330,
    Int.negSucc 1161176015792, Int.negSucc 237970146143, Int.ofNat 683857244324, Int.negSucc 474450489288, Int.ofNat 165161361417, Int.ofNat 336702270923, Int.negSucc 226614475153, Int.ofNat 68963850393,
    Int.negSucc 103299015326, Int.negSucc 81521622271, Int.negSucc 17591534602, Int.negSucc 37957338110, Int.negSucc 1338033481, Int.negSucc 7306701750, Int.negSucc 19710844, Int.negSucc 788885523
],
  [
    Int.ofNat 149397274869128702, Int.negSucc 294689343534487355, Int.ofNat 276933893695196858, Int.negSucc 231046133899710669, Int.ofNat 139580523386308867, Int.ofNat 7562771854532283, Int.negSucc 202002873297268900, Int.ofNat 411778789565338396,
    Int.negSucc 588199986821620990, Int.ofNat 684090759291240173, Int.negSucc 674778623565960579, Int.ofNat 569896182092412573, Int.negSucc 408768837365821268, Int.ofNat 242030100118284687, Int.negSucc 110147773097990251, Int.ofNat 30334449089063118,
    Int.ofNat 3086197841197812, Int.negSucc 8248309433264138, Int.ofNat 3350898505846940, Int.ofNat 814847610728755, Int.negSucc 1500335634082130, Int.ofNat 358298796470634, Int.ofNat 514936632580715, Int.negSucc 454195213703219,
    Int.negSucc 20404651704667, Int.ofNat 249094810670132, Int.negSucc 81642438988473, Int.negSucc 186442743373187, Int.ofNat 239303186533246, Int.negSucc 36459401978649, Int.negSucc 211139345385962, Int.ofNat 273864827693248,
    Int.negSucc 108057827468560, Int.negSucc 131545317555456, Int.ofNat 242387298032597, Int.negSucc 149442450457810, Int.negSucc 45684016642714, Int.ofNat 171729476533684, Int.negSucc 137970144146199, Int.ofNat 581064728226,
    Int.ofNat 107011086044660, Int.negSucc 102273190294102, Int.ofNat 13784329569962, Int.ofNat 64182279242715, Int.negSucc 66726018287134, Int.ofNat 11034275610668, Int.ofNat 38661369378507, Int.negSucc 40272292966533,
    Int.ofNat 5139734270691, Int.ofNat 24549941844351, Int.negSucc 22514623990541, Int.ofNat 160295421634, Int.ofNat 15361165014516, Int.negSucc 11714254681566, Int.negSucc 2029739378092, Int.ofNat 9858288470989,
    Int.negSucc 5554490002230, Int.negSucc 3238174804798, Int.ofNat 5983486285116, Int.negSucc 1483348384028, Int.negSucc 2978500884306, Int.ofNat 2648482178645, Int.ofNat 142142648977, Int.negSucc 1552901068148,
    Int.ofNat 1055932673565, Int.ofNat 132235959378, Int.negSucc 850531967649, Int.ofNat 546428663527, Int.ofNat 145457177120, Int.negSucc 163346258130, Int.ofNat 233645842705, Int.negSucc 172110446413,
    Int.negSucc 58422474109, Int.negSucc 42247193076, Int.negSucc 62208953798, Int.negSucc 4541331196, Int.negSucc 16413422140, Int.negSucc 177459990, Int.negSucc 2223236483, Int.ofNat 7983626
],
  [
    Int.negSucc 28836860824025650, Int.ofNat 42793969683444475, Int.ofNat 3487362649970778, Int.negSucc 84495428105630981, Int.ofNat 200766130244267094, Int.negSucc 344235558514090329, Int.ofNat 494296542147299557, Int.negSucc 619556295947971024,
    Int.ofNat 686885441551450015, Int.negSucc 674778623565960579, Int.ofNat 584110322072505175, Int.negSucc 439583525816721225, Int.ofNat 280097670965999837, Int.negSucc 142895819901564855, Int.ofNat 49973454363475232, Int.negSucc 3398903791947222,
    Int.negSucc 9611378248832473, Int.ofNat 6550607829597189, Int.negSucc 827374660955406, Int.negSucc 1719459309912577, Int.ofNat 1198873560211249, Int.ofNat 107092479948060, Int.negSucc 632797637621369, Int.ofNat 311924947654565,
    Int.ofNat 151451474619652, Int.negSucc 241447516461572, Int.negSucc 4223219538247, Int.ofNat 234886505141582, Int.negSucc 203840612339903, Int.negSucc 39186131435054, Int.ofNat 253889090821116, Int.negSucc 250433407157237,
    Int.ofNat 45518398613857, Int.ofNat 178136502061973, Int.negSucc 239051399114345, Int.ofNat 107436770136363, Int.ofNat 86419850413024, Int.negSucc 179692859192310, Int.ofNat 113996798852040, Int.ofNat 28867022485479,
    Int.negSucc 116932575594844, Int.ofNat 89632891312613, Int.ofNat 5126215306626, Int.negSucc 71824007602785, Int.ofNat 59809442047849, Int.ofNat 251093764837, Int.negSucc 43299671073893, Int.ofNat 36155843678360,
    Int.ofNat 1430496815369, Int.negSucc 26811317892872, Int.ofNat 19749312774221, Int.ofNat 3472545993595, Int.negSucc 16121491244287, Int.ofNat 9814958075596, Int.ofNat 3867318889788, Int.negSucc 9856349984894,
    Int.ofNat 4299883519113, Int.ofNat 4010511931752, Int.negSucc 5584987803624, Int.ofNat 927370997340, Int.ofNat 3076325833183, Int.negSucc 2594977431102, Int.negSucc 314443473290, Int.ofNat 1875204264414,
    Int.negSucc 924203621296, Int.negSucc 501942173388, Int.ofNat 740338067618, Int.negSucc 340660902677, Int.ofNat 71220562962, Int.ofNat 348205140347, Int.negSucc 227741299361, Int.ofNat 31941106008,
    Int.negSucc 87066108659, Int.negSucc 81988448534, Int.negSucc 13005686535, Int.negSucc 32461874311, Int.negSucc 821259259, Int.negSucc 5648108621, Int.ofNat 1686496, Int.negSucc 556011654
],
  [
    Int.negSucc 151204634460676091, Int.ofNat 316921499445733449, Int.negSucc 359513095250180427, Int.ofNat 426549758081277049, Int.negSucc 509769802634839501, Int.ofNat 594623595660597209, Int.negSucc 660870769020403391, Int.ofNat 686905788714124764,
    Int.negSucc 657227896344107934, Int.ofNat 569896182092412573, Int.negSucc 439583525816721225, Int.ofNat 293521044722862266, Int.negSucc 161529082436524293, Int.ofNat 65011471962496529, Int.negSucc 10507118733977655, Int.negSucc 9388772652475352,
    Int.ofNat 9304642604663069, Int.negSucc 3081248499218804, Int.negSucc 1243583238325152, Int.ofNat 1881294042921732, Int.negSucc 587059739151811, Int.negSucc 513925583449660, Int.ofNat 608042299720035, Int.negSucc 113217338815818,
    Int.negSucc 250976511753057, Int.ofNat 186824933006973, Int.ofNat 101562953935816, Int.negSucc 260375111077504, Int.ofNat 141420102041590, Int.ofNat 121378426697564, Int.negSucc 281555103960023, Int.ofNat 206648475368326,
    Int.ofNat 25870269162443, Int.negSucc 217778589594306, Int.ofNat 221593259230947, Int.negSucc 56450664878561, Int.negSucc 125442247011790, Int.ofNat 179182705841526, Int.negSucc 83085964757307, Int.negSucc 58631595386358,
    Int.ofNat 122202553251444, Int.negSucc 72502753488865, Int.negSucc 24657789219418, Int.ofNat 76899308717418, Int.negSucc 50345313430856, Int.negSucc 11878860638607, Int.ofNat 46466749794490, Int.negSucc 30755235968818,
    Int.negSucc 7978424389982, Int.ofNat 28288475713505, Int.negSucc 16457851213248, Int.negSucc 6873195562386, Int.ofNat 16580859645670, Int.negSucc 7942781071363, Int.negSucc 5672574204109, Int.ofNat 9936936585412,
    Int.negSucc 3078264659971, Int.negSucc 4972362756155, Int.ofNat 5451910261941, Int.negSucc 15329123552, Int.negSucc 3565558955713, Int.ofNat 2092618357911, Int.ofNat 863139696641, Int.negSucc 1649688393228,
    Int.ofNat 684503542658, Int.ofNat 388319296134, Int.negSucc 826095411481, Int.ofNat 446560379250, Int.ofNat 246761006977, Int.negSucc 206674064264, Int.ofNat 188465266371, Int.negSucc 152297039272,
    Int.negSucc 74246023351, Int.negSucc 32101929771, Int.negSucc 55516173497, Int.negSucc 2916740893, Int.negSucc 12885295075, Int.negSucc 70583917, Int.negSucc 1570403539, Int.ofNat 8212721
],
  [
    Int.ofNat 288855868659389689, Int.negSucc 585348119933666208, Int.ofNat 606442785145460582, Int.negSucc 635436688516047587, Int.ofNat 662969183587397533, Int.negSucc 676657684562330887, Int.ofNat 663480562745433408, Int.negSucc 613831781742363877,
    Int.ofNat 525997232446595752, Int.negSucc 408768837365821268, Int.ofNat 280097670965999837, Int.negSucc 161529082436524293, Int.ofNat 70630562602331245, Int.negSucc 15108004460948469, Int.negSucc 8483880691145531, Int.ofNat 11129721189722642,
    Int.negSucc 5274955393468596, Int.negSucc 274714774689306, Int.ofNat 2205290225908254, Int.negSucc 1339366757759590, Int.negSucc 118497234293016, Int.ofNat 733098309833313, Int.negSucc 432443515304448, Int.negSucc 98910136093435,
    Int.ofNat 288970849205098, Int.negSucc 86330151558467, Int.negSucc 193423238189372, Int.ofNat 251124602518009, Int.negSucc 53866008213983, Int.negSucc 199625002677045, Int.ofNat 285154775333728, Int.negSucc 141346984436361,
    Int.negSucc 100378404967046, Int.ofNat 243377498751474, Int.negSucc 186857070529839, Int.negSucc 1631531825640, Int.ofNat 158418935910829, Int.negSucc 167100450954491, Int.ofNat 45155816917652, Int.ofNat 86768912180255,
    Int.negSucc 120747144073033, Int.ofNat 50231336015553, Int.ofNat 44255326836843, Int.negSucc 78395234726641, Int.ofNat 37614899708842, Int.ofNat 23916264775477, Int.negSucc 47813586913726, Int.ofNat 23413356103271,
    Int.ofNat 14961347409235, Int.negSucc 28714862689931, Int.ofNat 12013745093524, Int.ofNat 10598542453362, Int.negSucc 16347749717340, Int.ofNat 5196320861491, Int.ofNat 7509483597650, Int.negSucc 9337488076066,
    Int.ofNat 1371271148447, Int.ofNat 5656686039490, Int.negSucc 4644860735372, Int.negSucc 753852077137, Int.ofNat 3462782871452, Int.negSucc 1796359641333, Int.negSucc 978401122686, Int.ofNat 1844013824830,
    Int.negSucc 573921049687, Int.negSucc 757581996397, Int.ofNat 750044914804, Int.negSucc 164520296662, Int.negSucc 34449714664, Int.ofNat 338911616482, Int.negSucc 219196338291, Int.negSucc 8760643103,
    Int.negSucc 68702966930, Int.negSucc 79166142392, Int.negSucc 8667347648, Int.negSucc 26209345476, Int.negSucc 409315487, Int.negSucc 4031695544, Int.ofNat 12798842, Int.negSucc 353196190
],
  [
    Int.negSucc 330878981512931331, Int.ofNat 661694073365907890, Int.negSucc 660044506744468706, Int.ofNat 652655351849024855, Int.negSucc 633432790773689401, Int.ofNat 595850905639883309, Int.negSucc 535218963380469370, Int.ofNat 451220079630403067,
    Int.negSucc 349633479779294021, Int.ofNat 242030100118284687, Int.negSucc 142895819901564855, Int.ofNat 65011471962496529, Int.negSucc 15108004460948469, Int.negSucc 8017244923789726, Int.ofNat 11982360395169012, Int.negSucc 6821632414333804,
    Int.ofNat 751315631354107, Int.ofNat 2198924879164855, Int.negSucc 1953351227038675, Int.ofNat 413638804899876, Int.ofNat 656419301403931, Int.negSucc 693323458313335, Int.ofNat 154219511032718, Int.ofNat 263172764406553,
    Int.negSucc 244686519485573, Int.negSucc 44724228942372, Int.ofNat 257311301971113, Int.negSucc 198349675532887, Int.negSucc 51758300184861, Int.ofNat 261662888855238, Int.negSucc 258243896663750, Int.ofNat 57409824929316,
    Int.ofNat 170141950357881, Int.negSucc 249225377071685, Int.ofNat 135119483733142, Int.ofNat 61929680186810, Int.negSucc 180598553388073, Int.ofNat 142448721303198, Int.negSucc 2916692188440, Int.negSucc 109678660306570,
    Int.ofNat 111241280402033, Int.negSucc 24209347368901, Int.negSucc 61408238002902, Int.ofNat 75046166263093, Int.negSucc 22442177203005, Int.negSucc 34659790404626, Int.ofNat 46335556227828, Int.negSucc 14727593162955,
    Int.negSucc 21010479088283, Int.ofNat 27566613921902, Int.negSucc 7022633978857, Int.negSucc 13546488459060, Int.ofNat 15334193124469, Int.negSucc 2541143339667, Int.negSucc 8902309523566, Int.ofNat 8597690232858,
    Int.ofNat 134772650504, Int.negSucc 6238916836960, Int.ofNat 4125592030914, Int.ofNat 1633683135462, Int.negSucc 3774060468552, Int.ofNat 1218942818081, Int.ofNat 1567728109447, Int.negSucc 1572644569800,
    Int.ofNat 196704326178, Int.ofNat 632743781886, Int.negSucc 718266011529, Int.ofNat 306053878450, Int.ofNat 335601932826, Int.negSucc 238803911851, Int.ofNat 128864307585, Int.negSucc 126861539887,
    Int.negSucc 85980273232, Int.negSucc 22233060848, Int.negSucc 46928584808, Int.negSucc 1595455747, Int.negSucc 9383560876, Int.negSucc 4799866, Int.negSucc 1004480561, Int.ofNat 6644882
],
  [
    Int.ofNat 283990414419986652, Int.negSucc 563073188275544772, Int.ofNat 547691095285720856, Int.negSucc 520119252642670598, Int.ofNat 478354733407687507, Int.negSucc 421301733339958807, Int.ofNat 350113773058226218, Int.negSucc 269173026483038229,
    Int.ofNat 186063515739403384, Int.negSucc 110147773097990251, Int.ofNat 49973454363475232, Int.negSucc 10507118733977655, Int.negSucc 8483880691145531, Int.ofNat 11982360395169012, Int.negSucc 7373669075222176, Int.ofNat 1396149061083058,
    Int.ofNat 2054247407499064, Int.negSucc 2342989431107316, Int.ofNat 915916950050214, Int.ofNat 446265709069560, Int.negSucc 838022705381604, Int.ofNat 422212725317800, Int.ofNat 132758798120940, Int.negSucc 324378762038556,
    Int.ofNat 122193311141096, Int.ofNat 174708715599010, Int.negSucc 270235961484629, Int.ofNat 102313312591057, Int.ofNat 159711253823361, Int.negSucc 292187511443443, Int.ofNat 196645114299162, Int.ofNat 38298693346903,
    Int.negSucc 224948955779953, Int.ofNat 229580769475062, Int.negSucc 67886019225120, Int.negSucc 118898231327806, Int.ofNat 187495256313969, Int.negSucc 104671688911376, Int.negSucc 41098287317268, Int.ofNat 124821569710413,
    Int.negSucc 92969617368291, Int.negSucc 4511194210402, Int.ofNat 74977271532460, Int.negSucc 66614797740626, Int.ofNat 5201776147925, Int.ofNat 43785387766607, Int.negSucc 42180574649776, Int.ofNat 4785729313708,
    Int.ofNat 26416028494717, Int.negSucc 25003801742533, Int.ofNat 1324338474474, Int.ofNat 16297341518916, Int.negSucc 13596413437491, Int.negSucc 748481674819, Int.ofNat 10191054642888, Int.negSucc 7201450471286,
    Int.negSucc 2072941207045, Int.ofNat 6566872915724, Int.negSucc 2880312465691, Int.negSucc 2494453475325, Int.ofNat 3372922469352, Int.negSucc 657945682087, Int.negSucc 1563733962081, Int.ofNat 1561104155266,
    Int.negSucc 125951540750, Int.negSucc 940576063938, Int.ofNat 685696903521, Int.ofNat 39961543287, Int.negSucc 138613703987, Int.ofNat 299961049408, Int.negSucc 198407040640, Int.negSucc 48098383253,
    Int.negSucc 49811713770, Int.negSucc 72211732124, Int.negSucc 5041822428, Int.negSucc 19701541328, Int.negSucc 137229612, Int.negSucc 2617045621, Int.ofNat 14706300, Int.negSucc 198378618
],
  [
    Int.negSucc 191864365162833574, Int.ofNat 377637803606373600, Int.negSucc 359366957314349487, Int.ofNat 329085663084869226, Int.negSucc 287571473214198133, Int.ofNat 236776216661391700, Int.negSucc 180251980714321354, Int.ofNat 123119564992757399,
    Int.negSucc 71339286355460060, Int.ofNat 30334449089063118, Int.negSucc 3398903791947222, Int.negSucc 9388772652475352, Int.ofNat 11129721189722642, Int.negSucc 6821632414333804, Int.ofNat 1396149061083058, Int.ofNat 1977756302872686,
    Int.negSucc 2520430549312471, Int.ofNat 1261476267148155, Int.ofNat 216069437543340, Int.negSucc 878737783313042, Int.ofNat 639582212777699, Int.negSucc 46135789311638, Int.negSucc 320884162739509, Int.ofNat 256741598418822,
    Int.ofNat 46447842469673, Int.negSucc 264484621612779, Int.ofNat 218329161889908, Int.ofNat 24585917589774, Int.negSucc 249008712202112, Int.ofNat 279493028395280, Int.negSucc 104017001094921, Int.negSucc 132987497041897,
    Int.ofNat 253827858663951, Int.negSucc 182592616109028, Int.negSucc 8371869538626, Int.ofNat 164082190402446, Int.negSucc 175066009115018, Int.ofNat 55953866956243, Int.ofNat 81633455724850, Int.negSucc 128299137760783,
    Int.ofNat 65974813029748, Int.ofNat 33138370792331, Int.negSucc 82109439179643, Int.ofNat 52328563114639, Int.ofNat 12685154549296, Int.negSucc 49400966208355, Int.ofNat 34466094959554, Int.ofNat 5705437560936,
    Int.negSucc 29699092313020, Int.ofNat 20397559630404, Int.ofNat 4541686134348, Int.negSucc 17642381140777, Int.ofNat 10744933033848, Int.ofNat 3742338794772, Int.negSucc 10575301433761, Int.ofNat 5475945834693,
    Int.ofNat 3576853497257, Int.negSucc 6437218549609, Int.ofNat 1938375315833, Int.ofNat 3117501594625, Int.negSucc 3345541983463, Int.ofNat 85939702670, Int.ofNat 2068803879172, Int.negSucc 1253137365060,
    Int.negSucc 350538221772, Int.ofNat 807560369883, Int.negSucc 510273185754, Int.ofNat 133809870911, Int.ofNat 389131242910, Int.negSucc 250935893201, Int.ofNat 59252421053, Int.negSucc 97561052899,
    Int.negSucc 90668979958, Int.negSucc 13647054289, Int.negSucc 36994224387, Int.negSucc 679931755, Int.negSucc 6236416930, Int.ofNat 22824845, Int.negSucc 570360842, Int.ofNat 4299387
]
]

private def bx_LHB_3_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 101224437322678509, Int.negSucc 197646593105779859, Int.ofNat 183550041374438050, Int.negSucc 161141832141913829, Int.ofNat 132194309319646783, Int.negSucc 99343255840328471, Int.ofNat 65972143886640465, Int.negSucc 35788681428335455,
    Int.ofNat 12091423419976608, Int.ofNat 3086197841197812, Int.negSucc 9611378248832473, Int.ofNat 9304642604663069, Int.negSucc 5274955393468596, Int.ofNat 751315631354107, Int.ofNat 2054247407499064, Int.negSucc 2520430549312471,
    Int.ofNat 1382734874007316, Int.ofNat 71569380824282, Int.negSucc 867594758667450, Int.ofNat 780617900044054, Int.negSucc 213571209880551, Int.negSucc 263834685765919, Int.ofNat 339266107937164, Int.negSucc 84814410815176,
    Int.negSucc 203573076378654, Int.ofNat 277837507251151, Int.negSucc 103464496560079, Int.negSucc 157318839682287, Int.ofNat 296268634612025, Int.negSucc 217191798801793, Int.negSucc 9595148419426, Int.ofNat 211449431939906,
    Int.negSucc 248201355342671, Int.ofNat 110399074837526, Int.ofNat 85058748353471, Int.negSucc 190338576860545, Int.ofNat 142441788211385, Int.negSucc 604338300619, Int.negSucc 113829736547674, Int.ofNat 118799014827681,
    Int.negSucc 32430551660873, Int.negSucc 58688359652862, Int.ofNat 81830911647571, Int.negSucc 33546916207275, Int.negSucc 29478745212186, Int.ofNat 51045701236693, Int.negSucc 24211095159789, Int.negSucc 15692521943496,
    Int.ofNat 31007316641426, Int.negSucc 14521930789256, Int.negSucc 10087643756880, Int.ofNat 18121825901122, Int.negSucc 7427744225314, Int.negSucc 6782510297727, Int.ofNat 10672612153977, Int.negSucc 3341771853735,
    Int.negSucc 5263967381412, Int.ofNat 6135694446928, Int.negSucc 409264152526, Int.negSucc 3837822280231, Int.ofNat 2615031996363, Int.ofNat 673450841511, Int.negSucc 1887704220403, Int.ofNat 985070321708,
    Int.ofNat 357024490876, Int.negSucc 977437978703, Int.ofNat 532571790118, Int.ofNat 241320743734, Int.negSucc 223484093129, Int.ofNat 228248262048, Int.negSucc 165541003432, Int.negSucc 79771918677,
    Int.negSucc 32329630727, Int.negSucc 61182672761, Int.negSucc 2413351644, Int.negSucc 13549979836, Int.ofNat 1472347, Int.negSucc 1513268461, Int.ofNat 11143712, Int.negSucc 95878645
],
  [
    Int.negSucc 39003890196434696, Int.ofNat 75256471271670122, Int.negSucc 67328869603421246, Int.ofNat 55188425459315801, Int.negSucc 40377168007856701, Int.ofNat 24865287275771481, Int.negSucc 10773115615673311, Int.negSucc 36367502474273,
    Int.ofNat 6410472183606474, Int.negSucc 8248309433264138, Int.ofNat 6550607829597189, Int.negSucc 3081248499218804, Int.negSucc 274714774689306, Int.ofNat 2198924879164855, Int.negSucc 2342989431107316, Int.ofNat 1261476267148155,
    Int.ofNat 71569380824282, Int.negSucc 856481034192801, Int.ofNat 846334787960916, Int.negSucc 327981110650390, Int.negSucc 195979855870280, Int.ofNat 375073595692335, Int.negSucc 190687599138968, Int.negSucc 120885660235660,
    Int.ofNat 288215787847225, Int.negSucc 200415130528891, Int.negSucc 49459359299899, Int.ofNat 261464810136206, Int.negSucc 283221831698973, Int.ofNat 110740596377928, Int.ofNat 124591655300651, Int.negSucc 256139087711959,
    Int.ofNat 203302680112761, Int.negSucc 21011959771504, Int.negSucc 149895470337719, Int.ofNat 190314437194636, Int.negSucc 90739680866161, Int.negSucc 54866251858484, Int.ofNat 131908551778872, Int.negSucc 94904600371326,
    Int.negSucc 5020136762469, Int.ofNat 77728210132212, Int.negSucc 72531746438467, Int.ofNat 10911016376125, Int.ofNat 43446106347102, Int.negSucc 47528023967503, Int.ofNat 11252799940358, Int.ofNat 24503194769861,
    Int.negSucc 29308895261607, Int.ofNat 6978797051365, Int.ofNat 14987688275269, Int.negSucc 16807902856364, Int.ofNat 3082060357279, Int.ofNat 9206597324369, Int.negSucc 9555823376282, Int.ofNat 839849969852,
    Int.ofNat 6284701011732, Int.negSucc 5074494836238, Int.negSucc 812939643382, Int.ofNat 3937649702799, Int.negSucc 2142535817665, Int.negSucc 1095105862383, Int.ofNat 2149221809545, Int.negSucc 683047533624,
    Int.negSucc 841165296875, Int.ofNat 850772012773, Int.negSucc 214816525769, Int.negSucc 46740787775, Int.ofNat 386055364866, Int.negSucc 237499814431, Int.negSucc 11152191684, Int.negSucc 67541588627,
    Int.negSucc 86538036420, Int.negSucc 7090061614, Int.negSucc 26695263755, Int.negSucc 164769303, Int.negSucc 3702372430, Int.ofNat 24834479, Int.negSucc 279614213, Int.ofNat 2185001
],
  [
    Int.ofNat 8609851715591422, Int.negSucc 16105109685161379, Int.ofNat 12971651969426326, Int.negSucc 8415523100381407, Int.ofNat 3320972039583424, Int.ofNat 1310522293095054, Int.negSucc 4582544651722509, Int.ofNat 5942888941344025,
    Int.negSucc 5358953182951853, Int.ofNat 3350898505846940, Int.negSucc 827374660955406, Int.negSucc 1243583238325152, Int.ofNat 2205290225908254, Int.negSucc 1953351227038675, Int.ofNat 915916950050214, Int.ofNat 216069437543340,
    Int.negSucc 867594758667450, Int.ofNat 846334787960916, Int.negSucc 368455941988506, Int.negSucc 151979412857542, Int.ofNat 384025290510765, Int.negSucc 259550477935810, Int.negSucc 43975135279923, Int.ofNat 269157657826792,
    Int.negSucc 259906451169693, Int.ofNat 48218407191105, Int.ofNat 198533926182484, Int.negSucc 304502618600222, Int.ofNat 204757504830213, Int.ofNat 21871279784193, Int.negSucc 217493636070362, Int.ofNat 254613542320740,
    Int.negSucc 123290068624304, Int.negSucc 71551487515751, Int.ofNat 190721946836542, Int.negSucc 161605764831502, Int.ofNat 26662018380744, Int.ofNat 101693498320072, Int.negSucc 131741629303419, Int.ofNat 59112150591712,
    Int.ofNat 40938392803130, Int.negSucc 86680978299008, Int.ofNat 54785857032012, Int.ofNat 12304793033531, Int.negSucc 52057465344952, Int.ofNat 38883785483034, Int.ofNat 2409137851844, Int.negSucc 30363773399526,
    Int.ofNat 24800759116126, Int.ofNat 846271662312, Int.negSucc 18175121725508, Int.ofNat 14153283261792, Int.ofNat 1076996218387, Int.negSucc 10836171117926, Int.ofNat 8038636134963, Int.ofNat 1554390229832,
    Int.negSucc 7059393483262, Int.ofNat 4018854251543, Int.ofNat 2232226488225, Int.negSucc 4220926262652, Int.ofNat 1189084586228, Int.ofNat 1869514442537, Int.negSucc 1774720485098, Int.ofNat 178140467594,
    Int.ofNat 764445307888, Int.negSucc 813623684721, Int.ofNat 301394250583, Int.ofNat 393780775686, Int.negSucc 271173849793, Int.ofNat 130385530723, Int.negSucc 124265434309, Int.negSucc 97822050516,
    Int.negSucc 18056353515, Int.negSucc 47246684606, Int.negSucc 822406113, Int.negSucc 8338257802, Int.ofNat 43883720, Int.negSucc 757594569, Int.ofNat 6207288, Int.negSucc 38303771
],
  [
    Int.ofNat 477506851065437, Int.negSucc 1208455039947207, Int.ofNat 1877409659598506, Int.negSucc 2715654119741609, Int.ofNat 3390036262787375, Int.negSucc 3587372812929881, Int.ofNat 3123984329073600, Int.negSucc 2032846582778299,
    Int.ofNat 578493703738034, Int.ofNat 814847610728755, Int.negSucc 1719459309912577, Int.ofNat 1881294042921732, Int.negSucc 1339366757759590, Int.ofNat 413638804899876, Int.ofNat 446265709069560, Int.negSucc 878737783313042,
    Int.ofNat 780617900044054, Int.negSucc 327981110650390, Int.negSucc 151979412857542, Int.ofNat 384895846454182, Int.negSucc 292793814440721, Int.ofNat 8216087871745, Int.ofNat 241891784666797, Int.negSucc 289875385714611,
    Int.ofNat 122511349870460, Int.ofNat 129661941164677, Int.negSucc 293650838693896, Int.ofNat 265613862568025, Int.negSucc 73410039880419, Int.negSucc 151346318663808, Int.ofNat 264237012822579, Int.negSucc 201440242098119,
    Int.ofNat 19834850829734, Int.ofNat 150267321388957, Int.negSucc 197571264210764, Int.ofNat 105940759703083, Int.ofNat 40909950709625, Int.negSucc 131927485866997, Int.ofNat 111738439697017, Int.negSucc 15206128629842,
    Int.negSucc 70627044763293, Int.ofNat 83807584671721, Int.negSucc 30109273010236, Int.negSucc 33814095316557, Int.ofNat 54319330530990, Int.negSucc 25741382688784, Int.negSucc 15844070926730, Int.ofNat 33078709296607,
    Int.negSucc 17605128363417, Int.negSucc 8808261216989, Int.ofNat 19778212451082, Int.negSucc 10013037699695, Int.negSucc 5568135389546, Int.ofNat 11570927862074, Int.negSucc 5425636260362, Int.negSucc 4101323359748,
    Int.ofNat 7076850161568, Int.negSucc 2140299055768, Int.negSucc 3370112906409, Int.ofNat 3619403020834, Int.negSucc 315403606108, Int.negSucc 1969671293266, Int.ofNat 1658177752304, Int.ofNat 42428407229,
    Int.negSucc 1120098964714, Int.ofNat 722542489212, Int.ofNat 114475599796, Int.negSucc 200565053547, Int.ofNat 316333094140, Int.negSucc 199175879956, Int.negSucc 69834141146, Int.negSucc 40615342792,
    Int.negSucc 73894194943, Int.negSucc 2840595131, Int.negSucc 17231051830, Int.ofNat 43140256, Int.negSucc 1906952190, Int.ofNat 16027001, Int.negSucc 113624029, Int.ofNat 828816
],
  [
    Int.negSucc 718768535999124, Int.ofNat 1420413506723620, Int.negSucc 1346739288620484, Int.ofNat 1164445386481435, Int.negSucc 819691753060870, Int.ofNat 299524944982706, Int.ofNat 340121743757498, Int.negSucc 966299898852509,
    Int.ofNat 1404320526627403, Int.negSucc 1500335634082130, Int.ofNat 1198873560211249, Int.negSucc 587059739151811, Int.negSucc 118497234293016, Int.ofNat 656419301403931, Int.negSucc 838022705381604, Int.ofNat 639582212777699,
    Int.negSucc 213571209880551, Int.negSucc 195979855870280, Int.ofNat 384025290510765, Int.negSucc 292793814440721, Int.ofNat 26179519857449, Int.ofNat 224212683161468, Int.negSucc 301417771559048, Int.ofNat 170539037777644,
    Int.ofNat 72227265943076, Int.negSucc 268064856117805, Int.ofNat 297883407208008, Int.negSucc 149518352768517, Int.negSucc 78179761005674, Int.ofNat 243088314313745, Int.negSucc 249219787578759, Int.ofNat 104818668841255,
    Int.ofNat 85536297196146, Int.negSucc 196724705266342, Int.ofNat 165951221188553, Int.negSucc 32144533874719, Int.negSucc 98879555670130, Int.ofNat 138064884556841, Int.negSucc 73380950684842, Int.negSucc 29732572606901,
    Int.ofNat 87969906621372, Int.negSucc 67904449925640, Int.ofNat 1576049418267, Int.ofNat 49610455063376, Int.negSucc 48571521255686, Int.ofNat 9259238200885, Int.ofNat 26704393237115, Int.negSucc 31075690235633,
    Int.ofNat 8220499954494, Int.ofNat 15341852794465, Int.negSucc 18632936788936, Int.ofNat 4710526223126, Int.ofNat 8963445173649, Int.negSucc 10785086524445, Int.ofNat 2524325519877, Int.ofNat 5873430993772,
    Int.negSucc 6394045951554, Int.ofNat 536533228884, Int.ofNat 4119025444354, Int.negSucc 3237206318487, Int.negSucc 580788946569, Int.ofNat 2484236504993, Int.negSucc 1158109286558, Int.negSucc 659752510553,
    Int.ofNat 966354175977, Int.negSucc 452748042787, Int.ofNat 35651170091, Int.ofNat 451023945724, Int.negSucc 270785698349, Int.ofNat 24049625355, Int.negSucc 81227574221, Int.negSucc 98908543786,
    Int.negSucc 8088017327, Int.negSucc 32498743247, Int.negSucc 81987567, Int.negSucc 4456152560, Int.ofNat 37105406, Int.negSucc 315085023, Int.ofNat 2505166, Int.negSucc 11862343
],
  [
    Int.negSucc 291141588971435, Int.ofNat 607500627608085, Int.negSucc 682271542823347, Int.ofNat 797996117322482, Int.negSucc 934565944706268, Int.ofNat 1051881174343595, Int.negSucc 1095431817043787, Int.ofNat 1007721368278570,
    Int.negSucc 756595634336016, Int.ofNat 358298796470634, Int.ofNat 107092479948060, Int.negSucc 513925583449660, Int.ofNat 733098309833313, Int.negSucc 693323458313335, Int.ofNat 422212725317800, Int.negSucc 46135789311638,
    Int.negSucc 263834685765919, Int.ofNat 375073595692335, Int.negSucc 259550477935810, Int.ofNat 8216087871745, Int.ofNat 224212683161468, Int.negSucc 303781332524920, Int.ofNat 193097561590593, Int.ofNat 35033342548106,
    Int.negSucc 242991895042414, Int.ofNat 310186854176623, Int.negSucc 202461220732905, Int.negSucc 12951447219887, Int.ofNat 207023293749767, Int.negSucc 269304957679729, Int.ofNat 172057249174252, Int.ofNat 14531425498594,
    Int.negSucc 168629757987513, Int.ofNat 199003638960112, Int.negSucc 100759398686280, Int.negSucc 45391112787593, Int.ofNat 135470738727159, Int.negSucc 118144456145219, Int.ofNat 23423988558205, Int.ofNat 67537900757960,
    Int.negSucc 89712983422663, Int.ofNat 41664239694596, Int.ofNat 25850205555961, Int.negSucc 57138546792814, Int.ofNat 35977868320767, Int.ofNat 7714579308016, Int.negSucc 33380996333913, Int.ofNat 25213222793364,
    Int.ofNat 1735514565790, Int.negSucc 19768847642879, Int.ofNat 15525681822546, Int.ofNat 809072873867, Int.negSucc 11527986446305, Int.ofNat 9141071388953, Int.ofNat 744185042681, Int.negSucc 7344367531177,
    Int.ofNat 5170815245536, Int.ofNat 1548497925252, Int.negSucc 4671402405502, Int.ofNat 2026245600182, Int.ofNat 1591744001718, Int.negSucc 2158956650640, Int.ofNat 643987747288, Int.ofNat 716861252478,
    Int.negSucc 1055410068537, Int.ofNat 436172333555, Int.ofNat 388345899345, Int.negSucc 292038745619, Int.ofNat 190752411679, Int.negSucc 144231496151, Int.negSucc 104965046614, Int.negSucc 20012650709,
    Int.negSucc 55447028127, Int.negSucc 647162320, Int.negSucc 9651973266, Int.ofNat 74898382, Int.negSucc 817197575, Int.ofNat 7039926, Int.negSucc 35874624, Int.ofNat 210403
],
  [
    Int.ofNat 343649805486218, Int.negSucc 679342155766368, Int.ofNat 653463353380677, Int.negSucc 601615426699011, Int.ofNat 513204796299975, Int.negSucc 376111718834875, Int.ofNat 185562422529911, Int.ofNat 50208649270804,
    Int.negSucc 300413724368429, Int.ofNat 514936632580715, Int.negSucc 632797637621369, Int.ofNat 608042299720035, Int.negSucc 432443515304448, Int.ofNat 154219511032718, Int.ofNat 132758798120940, Int.negSucc 320884162739509,
    Int.ofNat 339266107937164, Int.negSucc 190687599138968, Int.negSucc 43975135279923, Int.ofNat 241891784666797, Int.negSucc 301417771559048, Int.ofNat 193097561590593, Int.ofNat 21996236465203, Int.negSucc 227629596539450,
    Int.ofNat 312986588618028, Int.negSucc 234019089697817, Int.ofNat 36887086849288, Int.ofNat 168969602940228, Int.negSucc 270444893850555, Int.ofNat 217768075138372, Int.negSucc 50534319353932, Int.negSucc 125969303752199,
    Int.ofNat 206596187280268, Int.negSucc 153534476620103, Int.ofNat 15001521579676, Int.ofNat 109593548573344, Int.negSucc 141319005962079, Int.ofNat 74470783109597, Int.ofNat 29232983393230, Int.negSucc 90652480596599,
    Int.ofNat 74386234563106, Int.negSucc 8713548253661, Int.negSucc 47825343825438, Int.ofNat 54556522925258, Int.negSucc 17618892889380, Int.negSucc 23108231971298, Int.ofNat 34692904393469, Int.negSucc 15385334301723,
    Int.negSucc 11459155861362, Int.ofNat 21251924475932, Int.negSucc 9990210171902, Int.negSucc 6429219534635, Int.ofNat 12328290727818, Int.negSucc 5922528009941, Int.negSucc 3886678504618, Int.ofNat 7563598889408,
    Int.negSucc 3059221405393, Int.negSucc 3089546958340, Int.ofNat 4292003050794, Int.negSucc 1007950817612, Int.negSucc 2045609734357, Int.ofNat 2157959761665, Int.negSucc 184041932276, Int.negSucc 1226218449162,
    Int.ofNat 874253124455, Int.ofNat 13696192990, Int.negSucc 196052355100, Int.ofNat 389091658545, Int.negSucc 225139341895, Int.negSucc 65951340212, Int.negSucc 43961920588, Int.negSucc 84262369303,
    Int.negSucc 2439749880, Int.negSucc 19324823356, Int.ofNat 122921550, Int.negSucc 1982415367, Int.ofNat 18355043, Int.negSucc 101996946, Int.ofNat 666448, Int.negSucc 2531647
],
  [
    Int.ofNat 62355149199439, Int.negSucc 136897039410623, Int.ofNat 172722476917587, Int.negSucc 230566634602668, Int.ofNat 305704448546478, Int.negSucc 389745270244685, Int.ofNat 467742866010373, Int.negSucc 519632236259071,
    Int.ofNat 521406319766236, Int.negSucc 454195213703219, Int.ofNat 311924947654565, Int.negSucc 113217338815818, Int.negSucc 98910136093435, Int.ofNat 263172764406553, Int.negSucc 324378762038556, Int.ofNat 256741598418822,
    Int.negSucc 84814410815176, Int.negSucc 120885660235660, Int.ofNat 269157657826792, Int.negSucc 289875385714611, Int.ofNat 170539037777644, Int.ofNat 35033342548106, Int.negSucc 227629596539450, Int.ofNat 313371940259503,
    Int.negSucc 248848930437584, Int.ofNat 67219292620131, Int.ofNat 138529211499287, Int.negSucc 263370098160501, Int.ofNat 245364950476880, Int.negSucc 102476245992636, Int.negSucc 80016828678833, Int.ofNat 197011139884156,
    Int.negSucc 187580814334197, Int.ofNat 71273861826384, Int.ofNat 69499911733008, Int.negSucc 143649730099553, Int.ofNat 114006826499313, Int.negSucc 16735165177197, Int.negSucc 72173690429592, Int.ofNat 93008965520454,
    Int.negSucc 44646570634047, Int.negSucc 23912704806574, Int.ofNat 58991671411586, Int.negSucc 41684083523204, Int.negSucc 2854509127510, Int.ofNat 33289235757409, Int.negSucc 29687436578898, Int.ofNat 3610130759187,
    Int.ofNat 18527591505549, Int.negSucc 19109321006795, Int.ofNat 3345978457896, Int.ofNat 10436661497276, Int.negSucc 11313616955088, Int.ofNat 2410329443413, Int.ofNat 6238533038712, Int.negSucc 7013384691487,
    Int.ofNat 985650805349, Int.ofNat 4385812627640, Int.negSucc 3881831455571, Int.negSucc 336932048518, Int.ofNat 2752577880787, Int.negSucc 1487571541692, Int.negSucc 556849682359, Int.ofNat 1086424605623,
    Int.negSucc 629189410297, Int.ofNat 73915094320, Int.ofNat 513477721197, Int.negSucc 301589696507, Int.ofNat 43532617963, Int.negSucc 86464782111, Int.negSucc 110719941472, Int.negSucc 7146625983,
    Int.negSucc 35605000198, Int.ofNat 125149617, Int.negSucc 4496122242, Int.ofNat 44225540, Int.negSucc 272865927, Int.ofNat 1986041, Int.negSucc 7820309, Int.ofNat 26969
]
]

private def bx_LHB_3_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 212496601844125, Int.ofNat 424937950163925, Int.negSucc 423736991327840, Int.ofNat 417913022455817, Int.negSucc 402072358641622, Int.ofNat 369265001499044, Int.negSucc 312337613858565, Int.ofNat 226531425897212,
    Int.negSucc 112282284520354, Int.negSucc 20404651704667, Int.ofNat 151451474619652, Int.negSucc 250976511753057, Int.ofNat 288970849205098, Int.negSucc 244686519485573, Int.ofNat 122193311141096, Int.ofNat 46447842469673,
    Int.negSucc 203573076378654, Int.ofNat 288215787847225, Int.negSucc 259906451169693, Int.ofNat 122511349870460, Int.ofNat 72227265943076, Int.negSucc 242991895042414, Int.ofNat 312986588618028, Int.negSucc 248848930437584,
    Int.ofNat 77090301296963, Int.ofNat 122368800884104, Int.negSucc 255557374225887, Int.ofNat 259977825032252, Int.negSucc 138282086712666, Int.negSucc 40293335916159, Int.ofNat 179072676484941, Int.negSucc 205774841496501,
    Int.ofNat 116222518676244, Int.ofNat 25642999123707, Int.negSucc 130387967076106, Int.ofNat 138840949705487, Int.negSucc 60234700595017, Int.negSucc 41263051738101, Int.ofNat 95657062499704, Int.negSucc 74418538153073,
    Int.ofNat 7156274125065, Int.ofNat 49424977771937, Int.negSucc 57557289313116, Int.ofNat 21476007753182, Int.ofNat 21571705825485, Int.negSucc 36822839335341, Int.ofNat 19853351894358, Int.ofNat 8209253909814,
    Int.negSucc 22345559832562, Int.ofNat 14125861208667, Int.ofNat 3600941779971, Int.negSucc 13040409622844, Int.ofNat 8778182319379, Int.ofNat 1694442742085, Int.negSucc 7900482673187, Int.ofNat 5366939046365,
    Int.ofNat 1622591779248, Int.negSucc 5053618747835, Int.ofNat 2419190506800, Int.ofNat 1578344347409, Int.negSucc 2486688206741, Int.ofNat 910142811626, Int.ofNat 770827606243, Int.negSucc 1252628191108,
    Int.ofNat 510382518831, Int.ofNat 418024562596, Int.negSucc 326910085237, Int.ofNat 227767220121, Int.negSucc 152376503203, Int.negSucc 117368860024, Int.negSucc 17900240717, Int.negSucc 59929360158,
    Int.negSucc 116821563, Int.negSucc 9523396055, Int.ofNat 97769472, Int.negSucc 687283430, Int.ofNat 5572037, Int.negSucc 22827475, Int.ofNat 88773, Int.negSucc 279237
],
  [
    Int.ofNat 56488579544507, Int.negSucc 106747942760758, Int.ofNat 88423344420290, Int.negSucc 57249573112925, Int.ofNat 13816322805836, Int.ofNat 40981504713986, Int.negSucc 103191436396953, Int.ofNat 166271750043367,
    Int.negSucc 219401913039401, Int.ofNat 249094810670132, Int.negSucc 241447516461572, Int.ofNat 186824933006973, Int.negSucc 86330151558467, Int.negSucc 44724228942372, Int.ofNat 174708715599010, Int.negSucc 264484621612779,
    Int.ofNat 277837507251151, Int.negSucc 200415130528891, Int.ofNat 48218407191105, Int.ofNat 129661941164677, Int.negSucc 268064856117805, Int.ofNat 310186854176623, Int.negSucc 234019089697817, Int.ofNat 67219292620131,
    Int.ofNat 122368800884104, Int.negSucc 252122475881804, Int.ofNat 265552926097577, Int.negSucc 159125398148749, Int.negSucc 12010330336043, Int.ofNat 160162178722625, Int.negSucc 212402033143107, Int.ofNat 148352953193552,
    Int.negSucc 14017433869040, Int.negSucc 108079218720779, Int.ofNat 149404347437795, Int.negSucc 95544633083950, Int.negSucc 6062507796412, Int.ofNat 84383816289649, Int.negSucc 93113997639048, Int.ofNat 38546941905292,
    Int.ofNat 29659538920959, Int.negSucc 61793815111851, Int.ofNat 43020831400869, Int.ofNat 2480937019271, Int.negSucc 34653880266705, Int.ofNat 32372780327475, Int.negSucc 6192431407513, Int.negSucc 17938249697112,
    Int.ofNat 21485895154975, Int.negSucc 6400830421064, Int.negSucc 9693831541229, Int.ofNat 12873009986409, Int.negSucc 4512915863582, Int.negSucc 5142273572088, Int.ofNat 7870753618393, Int.negSucc 2857861294061,
    Int.negSucc 3480302535022, Int.ofNat 4721222618188, Int.negSucc 1137570864435, Int.negSucc 2332543728603, Int.ofNat 2485297266474, Int.negSucc 205925975928, Int.negSucc 1394051360837, Int.ofNat 987207429466,
    Int.negSucc 2694627658, Int.negSucc 235239097950, Int.ofNat 444293233025, Int.negSucc 239070204435, Int.negSucc 78280116205, Int.negSucc 39690429943, Int.negSucc 91026398661, Int.negSucc 1135329367,
    Int.negSucc 18803012164, Int.ofNat 195700095, Int.negSucc 1630355986, Int.ofNat 14722361, Int.negSucc 63037731, Int.ofNat 276972, Int.negSucc 882390, Int.ofNat 0
],
  [
    Int.ofNat 93234321092720, Int.negSucc 188907416554162, Int.ofNat 194992629270069, Int.negSucc 203812157664630, Int.ofNat 211871877776577, Int.negSucc 215773794514908, Int.ofNat 209705075013854, Int.negSucc 188505990682959,
    Int.ofNat 146539779938286, Int.negSucc 81642438988473, Int.negSucc 4223219538247, Int.ofNat 101562953935816, Int.negSucc 193423238189372, Int.ofNat 257311301971113, Int.negSucc 270235961484629, Int.ofNat 218329161889908,
    Int.negSucc 103464496560079, Int.negSucc 49459359299899, Int.ofNat 198533926182484, Int.negSucc 293650838693896, Int.ofNat 297883407208008, Int.negSucc 202461220732905, Int.ofNat 36887086849288, Int.ofNat 138529211499287,
    Int.negSucc 255557374225887, Int.ofNat 265552926097577, Int.negSucc 166137107174872, Int.ofNat 2974809815936, Int.ofNat 146796106922490, Int.negSucc 213044803853283, Int.ofNat 169231655210714, Int.negSucc 45787261436770,
    Int.negSucc 84115115631827, Int.ofNat 149447378901612, Int.negSucc 121171359990202, Int.ofNat 27793195966768, Int.ofNat 64715611469982, Int.negSucc 100081625956098, Int.ofNat 65501224088942, Int.ofNat 4282446821290,
    Int.negSucc 55556699010649, Int.ofNat 57572107332858, Int.negSucc 19298508282686, Int.negSucc 23683708332616, Int.ofNat 38555707705146, Int.negSucc 21010923302456, Int.negSucc 7489599205961, Int.ofNat 22931768038798,
    Int.negSucc 16336487292954, Int.negSucc 1782162615927, Int.ofNat 13237861983708, Int.negSucc 10500745074978, Int.ofNat 116988300870, Int.ofNat 7535796271318, Int.negSucc 6842884396322, Int.ofNat 207368067540,
    Int.ofNat 5006111382931, Int.negSucc 4026104857227, Int.negSucc 621226021989, Int.ofNat 3113457962201, Int.negSucc 1600597476459, Int.negSucc 679754166780, Int.ofNat 1251929785838, Int.negSucc 700502503338,
    Int.ofNat 32864344058, Int.ofNat 589942970551, Int.negSucc 328361261936, Int.ofNat 32777164438, Int.negSucc 79075115522, Int.negSucc 121987078305, Int.negSucc 4130561940, Int.negSucc 34498590265,
    Int.ofNat 345341444, Int.negSucc 3642349418, Int.ofNat 36628346, Int.negSucc 164844012, Int.ofNat 820264, Int.negSucc 2647170, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 58837297152521, Int.ofNat 114875721439590, Int.negSucc 105338290015788, Int.ofNat 89037247276810, Int.negSucc 63934316720970, Int.ofNat 29714130347827, Int.ofNat 14969046874825, Int.negSucc 68342203094455,
    Int.ofNat 127904629967676, Int.negSucc 186442743373187, Int.ofNat 234886505141582, Int.negSucc 260375111077504, Int.ofNat 251124602518009, Int.negSucc 198349675532887, Int.ofNat 102313312591057, Int.ofNat 24585917589774,
    Int.negSucc 157318839682287, Int.ofNat 261464810136206, Int.negSucc 304502618600222, Int.ofNat 265613862568025, Int.negSucc 149518352768517, Int.negSucc 12951447219887, Int.ofNat 168969602940228, Int.negSucc 263370098160501,
    Int.ofNat 259977825032252, Int.negSucc 159125398148749, Int.ofNat 2974809815936, Int.ofNat 142217696907970, Int.negSucc 212599971600318, Int.ofNat 180276808222412, Int.negSucc 67445496382129, Int.negSucc 64131435255030,
    Int.ofNat 144610711405895, Int.negSucc 137275047609196, Int.ofNat 56374678134678, Int.ofNat 42542831429329, Int.negSucc 98416545851816, Int.ofNat 84935868400270, Int.negSucc 21707000475571, Int.negSucc 42158340161102,
    Int.ofNat 64297818253478, Int.negSucc 38800816113631, Int.negSucc 7280387820615, Int.ofNat 37462555988659, Int.negSucc 33074507294338, Int.ofNat 5768825223279, Int.ofNat 18644741959283, Int.negSucc 22832272894172,
    Int.ofNat 8099182716999, Int.ofNat 9291681440021, Int.negSucc 14227494419935, Int.ofNat 6183937128492, Int.ofNat 4505354809566, Int.negSucc 8556550744296, Int.ofNat 4342251149907, Int.ofNat 2743482165222,
    Int.negSucc 5445843535807, Int.ofNat 2154366959803, Int.ofNat 2062922813239, Int.negSucc 2764131149217, Int.ofNat 841572010582, Int.ofNat 1009905316198, Int.negSucc 1402752276169, Int.ofNat 484101056668,
    Int.ofNat 521548846109, Int.negSucc 379729340348, Int.ofNat 224803673041, Int.negSucc 142332296871, Int.negSucc 137454679607, Int.negSucc 11450453231, Int.negSucc 58530674532, Int.ofNat 503733843,
    Int.negSucc 7660480747, Int.ofNat 85747485, Int.negSucc 408529762, Int.ofNat 2308893, Int.negSucc 7549337, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 70545239356244, Int.ofNat 144172799255723, Int.negSucc 153826771927454, Int.ofNat 168823601988732, Int.negSucc 188559161494057, Int.ofNat 210304368902388, Int.negSucc 231548425476421, Int.ofNat 247102686960894,
    Int.negSucc 252049543502433, Int.ofNat 239303186533246, Int.negSucc 203840612339903, Int.ofNat 141420102041590, Int.negSucc 53866008213983, Int.negSucc 51758300184861, Int.ofNat 159711253823361, Int.negSucc 249008712202112,
    Int.ofNat 296268634612025, Int.negSucc 283221831698973, Int.ofNat 204757504830213, Int.negSucc 73410039880419, Int.negSucc 78179761005674, Int.ofNat 207023293749767, Int.negSucc 270444893850555, Int.ofNat 245364950476880,
    Int.negSucc 138282086712666, Int.negSucc 12010330336043, Int.ofNat 146796106922490, Int.negSucc 212599971600318, Int.ofNat 183495964261416, Int.negSucc 77900982098417, Int.negSucc 50735763918984, Int.ofNat 138906855023768,
    Int.negSucc 145830038555654, Int.ofNat 77254260770617, Int.ofNat 21625191010980, Int.negSucc 91617176822813, Int.ofNat 96510389198188, Int.negSucc 44104390141001, Int.negSucc 24802555678348, Int.ofNat 63824244402940,
    Int.negSucc 53290370278606, Int.ofNat 10435239918211, Int.ofNat 29727945211643, Int.negSucc 39880015909140, Int.ofNat 19107282008209, Int.ofNat 10020626249716, Int.negSucc 24277200274900, Int.ofNat 16873680814507,
    Int.ofNat 1733237020030, Int.negSucc 14084617364850, Int.ofNat 11559680055482, Int.negSucc 583354306418, Int.negSucc 7536726556154, Int.ofNat 7452705727718, Int.negSucc 1192867941563, Int.negSucc 4597696596355,
    Int.ofNat 4722073694604, Int.negSucc 469320797152, Int.negSucc 2910871693430, Int.ofNat 2554534713527, Int.ofNat 97718932977, Int.negSucc 1673143605178, Int.ofNat 1022950511526, Int.ofNat 124197977637,
    Int.negSucc 331564104682, Int.ofNat 466679590969, Int.negSucc 231244289605, Int.negSucc 113207544837, Int.negSucc 27107324664, Int.negSucc 91103771971, Int.ofNat 480338788, Int.negSucc 15153586995,
    Int.ofNat 188596559, Int.negSucc 960120972, Int.ofNat 6184535, Int.negSucc 20491059, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 121186340018993, Int.negSucc 241740488579466, Int.ofNat 239772948246347, Int.negSucc 235131722011486, Int.ofNat 226431051674620, Int.negSucc 211025747953408, Int.ofNat 186694531147852, Int.negSucc 150346675198505,
    Int.ofNat 100606378470907, Int.negSucc 36459401978649, Int.negSucc 39186131435054, Int.ofNat 121378426697564, Int.negSucc 199625002677045, Int.ofNat 261662888855238, Int.negSucc 292187511443443, Int.ofNat 279493028395280,
    Int.negSucc 217191798801793, Int.ofNat 110740596377928, Int.ofNat 21871279784193, Int.negSucc 151346318663808, Int.ofNat 243088314313745, Int.negSucc 269304957679729, Int.ofNat 217768075138372, Int.negSucc 102476245992636,
    Int.negSucc 40293335916159, Int.ofNat 160162178722625, Int.negSucc 213044803853283, Int.ofNat 180276808222412, Int.negSucc 77900982098417, Int.negSucc 45877963813836, Int.ofNat 134908484931909, Int.negSucc 150023038152667,
    Int.ofNat 90664691434388, Int.ofNat 4808177477645, Int.negSucc 82695917530499, Int.ofNat 102450989979095, Int.negSucc 61462156210406, Int.negSucc 6868522317108, Int.ofNat 57819361819964, Int.negSucc 62611130130518,
    Int.ofNat 26925515114167, Int.ofNat 17894618855319, Int.negSucc 40823891705516, Int.ofNat 30546775298051, Int.negSucc 1319553193247, Int.negSucc 21225963752877, Int.ofNat 22816166476982, Int.negSucc 7336693229107,
    Int.negSucc 9959824554293, Int.ofNat 14906791745994, Int.negSucc 6666787107213, Int.negSucc 4300364540641, Int.ofNat 8832464058717, Int.negSucc 5205078268663, Int.negSucc 1906105610723, Int.ofNat 5754725179999,
    Int.negSucc 3381655636205, Int.negSucc 1595150072915, Int.ofNat 3522715128740, Int.negSucc 1336325428210, Int.negSucc 1131344538147, Int.ofNat 1434601778483, Int.negSucc 591049625865, Int.negSucc 117905439424,
    Int.ofNat 671384551942, Int.negSucc 336514650776, Int.negSucc 21209051240, Int.negSucc 57021326449, Int.negSucc 128353126074, Int.negSucc 255459366, Int.negSucc 28150600541, Int.ofNat 388680570,
    Int.negSucc 2140799516, Int.ofNat 15781229, Int.negSucc 52994119, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36125971936008, Int.ofNat 68780577298174, Int.negSucc 57999656691738, Int.ofNat 39851935128711, Int.negSucc 13790849572993, Int.negSucc 20167450152868, Int.ofNat 61733759505609, Int.negSucc 109548231272164,
    Int.ofNat 160791821919547, Int.negSucc 211139345385962, Int.ofNat 253889090821116, Int.negSucc 281555103960023, Int.ofNat 285154775333728, Int.negSucc 258243896663750, Int.ofNat 196645114299162, Int.negSucc 104017001094921,
    Int.negSucc 9595148419426, Int.ofNat 124591655300651, Int.negSucc 217493636070362, Int.ofNat 264237012822579, Int.negSucc 249219787578759, Int.ofNat 172057249174252, Int.negSucc 50534319353932, Int.negSucc 80016828678833,
    Int.ofNat 179072676484941, Int.negSucc 212402033143107, Int.ofNat 169231655210714, Int.negSucc 67445496382129, Int.negSucc 50735763918984, Int.ofNat 134908484931909, Int.negSucc 151409335779854, Int.ofNat 97517499816409,
    Int.negSucc 5514249390683, Int.negSucc 75092941047011, Int.ofNat 104908766379864, Int.negSucc 74023488871879, Int.ofNat 8447448737356, Int.ofNat 49386529396316, Int.negSucc 67342966904371, Int.ofNat 40851896852476,
    Int.ofNat 5076297736126, Int.negSucc 37485072222541, Int.ofNat 38463957993529, Int.negSucc 13237555052029, Int.negSucc 15015659638993, Int.ofNat 25574756703864, Int.negSucc 15520921031654, Int.negSucc 3349803013300,
    Int.ofNat 15172009192487, Int.negSucc 12135676834946, Int.ofNat 419529409233, Int.ofNat 8229945376169, Int.negSucc 8041278442935, Int.ofNat 1576884587835, Int.ofNat 4692952429014, Int.negSucc 5375713882518,
    Int.ofNat 915888295773, Int.ofNat 3043429241153, Int.negSucc 2781459371077, Int.ofNat 266946063701, Int.ofNat 1437000416213, Int.negSucc 1416282089503, Int.ofNat 296777780569, Int.ofNat 705318472183,
    Int.negSucc 430621403576, Int.ofNat 157676291087, Int.negSucc 108436616794, Int.negSucc 159583338422, Int.negSucc 2898351938, Int.negSucc 48989667037, Int.ofNat 747196762, Int.negSucc 4529865449,
    Int.ofNat 38400991, Int.negSucc 130718828, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 91598413380343, Int.ofNat 185828126828866, Int.negSucc 194156684295593, Int.ofNat 206956349175969, Int.negSucc 223714337937229, Int.ofNat 242121906518207, Int.negSucc 260209374448625, Int.ofNat 274187878004084,
    Int.negSucc 280360299455837, Int.ofNat 273864827693248, Int.negSucc 250433407157237, Int.ofNat 206648475368326, Int.negSucc 141346984436361, Int.ofNat 57409824929316, Int.ofNat 38298693346903, Int.negSucc 132987497041897,
    Int.ofNat 211449431939906, Int.negSucc 256139087711959, Int.ofNat 254613542320740, Int.negSucc 201440242098119, Int.ofNat 104818668841255, Int.ofNat 14531425498594, Int.negSucc 125969303752199, Int.ofNat 197011139884156,
    Int.negSucc 205774841496501, Int.ofNat 148352953193552, Int.negSucc 45787261436770, Int.negSucc 64131435255030, Int.ofNat 138906855023768, Int.negSucc 150023038152667, Int.ofNat 97517499816409, Int.negSucc 8834244872825,
    Int.negSucc 71157596875068, Int.ofNat 105192737269052, Int.negSucc 81752283258323, Int.ofNat 19769860571231, Int.ofNat 41379525679756, Int.negSucc 68320210675266, Int.ofNat 51081494022195, Int.negSucc 6904003483981,
    Int.negSucc 31827211692095, Int.ofNat 42324614165614, Int.negSucc 23504236583722, Int.negSucc 6764585840918, Int.ofNat 25143386640316, Int.negSucc 21562804681318, Int.ofNat 3952323183178, Int.ofNat 12254538828855,
    Int.negSucc 15450995692822, Int.ofNat 5874661266451, Int.ofNat 5552586219456, Int.negSucc 9277310336035, Int.ofNat 4994159757755, Int.ofNat 2002976941874, Int.negSucc 5768660316476, Int.ofNat 3694508380049,
    Int.ofNat 1128599608618, Int.negSucc 3541122529153, Int.ofNat 2086603140403, Int.ofNat 808654124649, Int.negSucc 1972958614749, Int.ofNat 873836547839, Int.ofNat 435531291080, Int.negSucc 464286003303,
    Int.ofNat 414677279553, Int.negSucc 187813979954, Int.negSucc 165417973745, Int.negSucc 9765386961, Int.negSucc 79561800463, Int.ofNat 1329561807, Int.negSucc 9096399861, Int.ofNat 89189400,
    Int.negSucc 307821757, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 135825293245614, Int.negSucc 270975006283912, Int.ofNat 269487789688364, Int.negSucc 265577152501526, Int.ofNat 258742219829346, Int.negSucc 246436676523523, Int.ofNat 227407945515976, Int.negSucc 198788042018388,
    Int.ofNat 159540001965056, Int.negSucc 108057827468560, Int.ofNat 45518398613857, Int.ofNat 25870269162443, Int.negSucc 100378404967046, Int.ofNat 170141950357881, Int.negSucc 224948955779953, Int.ofNat 253827858663951,
    Int.negSucc 248201355342671, Int.ofNat 203302680112761, Int.negSucc 123290068624304, Int.ofNat 19834850829734, Int.ofNat 85536297196146, Int.negSucc 168629757987513, Int.ofNat 206596187280268, Int.negSucc 187580814334197,
    Int.ofNat 116222518676244, Int.negSucc 14017433869040, Int.negSucc 84115115631827, Int.ofNat 144610711405895, Int.negSucc 145830038555654, Int.ofNat 90664691434388, Int.negSucc 5514249390683, Int.negSucc 71157596875068,
    Int.ofNat 104949389559260, Int.negSucc 85045525225221, Int.ofNat 27023202331851, Int.ofNat 35036113330420, Int.negSucc 67407890391572, Int.ofNat 57515205575117, Int.negSucc 17240271564112, Int.negSucc 25049894869139,
    Int.ofNat 43228476414562, Int.negSucc 31192091043039, Int.ofNat 2231453226802, Int.ofNat 21833987272277, Int.negSucc 25441677458366, Int.ofNat 10976468544503, Int.ofNat 7269027855636, Int.negSucc 16147736740024,
    Int.ofNat 11051671600101, Int.ofNat 1152303558535, Int.negSucc 8974692984308, Int.ofNat 7890509683763, Int.negSucc 1316491796489, Int.negSucc 4718349795205, Int.ofNat 5664016773152, Int.negSucc 1488167379283,
    Int.negSucc 3089550243249, Int.ofNat 3564448705807, Int.negSucc 456578745769, Int.negSucc 1866044011039, Int.ofNat 1470678001527, Int.negSucc 192295416048, Int.negSucc 372283495002, Int.ofNat 695056974448,
    Int.negSucc 296705267266, Int.negSucc 118984522024, Int.negSucc 24807732206, Int.negSucc 119858840336, Int.ofNat 2159639412, Int.negSucc 17331298650, Int.ofNat 197888981, Int.negSucc 692598953,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59872216332479, Int.ofNat 116618629137205, Int.negSucc 107791023777407, Int.ofNat 92336937346446, Int.negSucc 70590530113209, Int.ofNat 41582550912638, Int.negSucc 6083323754571, Int.negSucc 36065578228693,
    Int.ofNat 82560558743475, Int.negSucc 131545317555456, Int.ofNat 178136502061973, Int.negSucc 217778589594306, Int.ofNat 243377498751474, Int.negSucc 249225377071685, Int.ofNat 229580769475062, Int.negSucc 182592616109028,
    Int.ofNat 110399074837526, Int.negSucc 21011959771504, Int.negSucc 71551487515751, Int.ofNat 150267321388957, Int.negSucc 196724705266342, Int.ofNat 199003638960112, Int.negSucc 153534476620103, Int.ofNat 71273861826384,
    Int.ofNat 25642999123707, Int.negSucc 108079218720779, Int.ofNat 149447378901612, Int.negSucc 137275047609196, Int.ofNat 77254260770617, Int.ofNat 4808177477645, Int.negSucc 75092941047011, Int.ofNat 105192737269052,
    Int.negSucc 85045525225221, Int.ofNat 29627949654595, Int.ofNat 31265729499927, Int.negSucc 66567138490184, Int.ofNat 61360941008376, Int.negSucc 24931999797463, Int.negSucc 18447011615072, Int.ofNat 42711379472880,
    Int.negSucc 36740968631215, Int.ofNat 10326937531264, Int.ofNat 16896584989852, Int.negSucc 27358543560113, Int.ofNat 17247009383752, Int.ofNat 1698141319750, Int.negSucc 14916689188666, Int.ofNat 14829955846363,
    Int.negSucc 3917635493782, Int.negSucc 7203780911122, Int.ofNat 9865038139602, Int.negSucc 4472164492698, Int.negSucc 2765138383148, Int.ofNat 6217623625431, Int.negSucc 3854478144078, Int.negSucc 1398476065856,
    Int.ofNat 4015808800099, Int.negSucc 2062963091971, Int.negSucc 909530772340, Int.ofNat 1853945919793, Int.negSucc 1080292697421, Int.negSucc 92962925750, Int.ofNat 893519621659, Int.negSucc 425897062231,
    Int.ofNat 7656531317, Int.negSucc 53956731924, Int.negSucc 165841885654, Int.ofNat 3114551722, Int.negSucc 31313545552, Int.ofNat 419764506, Int.negSucc 1490137142, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 60420264341948, Int.ofNat 123487487005312, Int.negSucc 131160124859148, Int.ofNat 143628277804644, Int.negSucc 159981468249572, Int.ofNat 179310885443491, Int.negSucc 199656764761351, Int.ofNat 219104546900974,
    Int.negSucc 234313922757839, Int.ofNat 242387298032597, Int.negSucc 239051399114345, Int.ofNat 221593259230947, Int.negSucc 186857070529839, Int.ofNat 135119483733142, Int.negSucc 67886019225120, Int.negSucc 8371869538626,
    Int.ofNat 85058748353471, Int.negSucc 149895470337719, Int.ofNat 190721946836542, Int.negSucc 197571264210764, Int.ofNat 165951221188553, Int.negSucc 100759398686280, Int.ofNat 15001521579676, Int.ofNat 69499911733008,
    Int.negSucc 130387967076106, Int.ofNat 149404347437795, Int.negSucc 121171359990202, Int.ofNat 56374678134678, Int.ofNat 21625191010980, Int.negSucc 82695917530499, Int.ofNat 104908766379864, Int.negSucc 81752283258323,
    Int.ofNat 27023202331851, Int.ofNat 31265729499927, Int.negSucc 66342618514552, Int.ofNat 63411598466958, Int.negSucc 29242346589911, Int.negSucc 13664860278229, Int.ofNat 41502663065396, Int.negSucc 40529396959721,
    Int.ofNat 16511311812729, Int.ofNat 11979598456844, Int.negSucc 27378567630709, Int.ofNat 22102917621084, Int.negSucc 3649163798468, Int.negSucc 12610243741937, Int.ofNat 16689677407337, Int.negSucc 8424996911701,
    Int.negSucc 4096522420669, Int.ofNat 10434512332039, Int.negSucc 7171826148148, Int.negSucc 281957478016, Int.ofNat 5467412201554, Int.negSucc 5396617948237, Int.ofNat 1009733628476, Int.ofNat 3234004787223,
    Int.negSucc 3481122955066, Int.ofNat 712936321763, Int.ofNat 1772007416096, Int.negSucc 1961554918288, Int.ofNat 399878136478, Int.ofNat 875504690995, Int.negSucc 549490374097, Int.ofNat 231033450935,
    Int.negSucc 104923534452, Int.negSucc 207068333717, Int.ofNat 3727909616, Int.negSucc 53598613122, Int.ofNat 851875028, Int.negSucc 3067929411, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 117093529601697, Int.negSucc 234247640821344, Int.ofNat 234602419811243, Int.negSucc 234304954411693, Int.ofNat 232711634816984, Int.negSucc 228209465367458, Int.ofNat 219414091171170, Int.negSucc 204400345640208,
    Int.ofNat 181512251052871, Int.negSucc 149442450457810, Int.ofNat 107436770136363, Int.negSucc 56450664878561, Int.negSucc 1631531825640, Int.ofNat 61929680186810, Int.negSucc 118898231327806, Int.ofNat 164082190402446,
    Int.negSucc 190338576860545, Int.ofNat 190314437194636, Int.negSucc 161605764831502, Int.ofNat 105940759703083, Int.negSucc 32144533874719, Int.negSucc 45391112787593, Int.ofNat 109593548573344, Int.negSucc 143649730099553,
    Int.ofNat 138840949705487, Int.negSucc 95544633083950, Int.ofNat 27793195966768, Int.ofNat 42542831429329, Int.negSucc 91617176822813, Int.ofNat 102450989979095, Int.negSucc 74023488871879, Int.ofNat 19769860571231,
    Int.ofNat 35036113330420, Int.negSucc 66567138490184, Int.ofNat 63411598466958, Int.negSucc 30526874334818, Int.negSucc 11433492250967, Int.ofNat 40076927993900, Int.negSucc 42483702330092, Int.ofNat 20924047611581,
    Int.ofNat 7891677472865, Int.negSucc 26069547860855, Int.ofNat 25091652884713, Int.negSucc 8595759134620, Int.negSucc 9576797124037, Int.ofNat 17065265786358, Int.negSucc 11823245879361, Int.negSucc 206869561131,
    Int.ofNat 9441183553867, Int.negSucc 9337665130189, Int.ofNat 2577838668764, Int.ofNat 3953994407103, Int.negSucc 6109339459831, Int.ofNat 3357980767230, Int.ofNat 1579617652322, Int.negSucc 4174641953864,
    Int.ofNat 2485160088927, Int.ofNat 1070483094336, Int.negSucc 2477335982025, Int.ofNat 1063227351878, Int.ofNat 527374414505, Int.negSucc 622119144759, Int.ofNat 540099909368, Int.negSucc 185972101153,
    Int.negSucc 225085041779, Int.ofNat 2876331126, Int.negSucc 86781726560, Int.ofNat 1655071483, Int.negSucc 6048203696, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 70107009131005, Int.ofNat 138025108279979, Int.negSucc 132163112690269, Int.ofNat 121569119538289, Int.negSucc 106645939112515, Int.ofNat 86228079922796, Int.negSucc 60770233019055, Int.ofNat 29595346309480,
    Int.ofNat 6126868665151, Int.negSucc 45684016642714, Int.ofNat 86419850413024, Int.negSucc 125442247011790, Int.ofNat 158418935910829, Int.negSucc 180598553388073, Int.ofNat 187495256313969, Int.negSucc 175066009115018,
    Int.ofNat 142441788211385, Int.negSucc 90739680866161, Int.ofNat 26662018380744, Int.ofNat 40909950709625, Int.negSucc 98879555670130, Int.ofNat 135470738727159, Int.negSucc 141319005962079, Int.ofNat 114006826499313,
    Int.negSucc 60234700595017, Int.negSucc 6062507796412, Int.ofNat 64715611469982, Int.negSucc 98416545851816, Int.ofNat 96510389198188, Int.negSucc 61462156210406, Int.ofNat 8447448737356, Int.ofNat 41379525679756,
    Int.negSucc 67407890391572, Int.ofNat 61360941008376, Int.negSucc 29242346589911, Int.negSucc 11433492250967, Int.ofNat 39400239007455, Int.negSucc 43036680623347, Int.ofNat 23861852186944, Int.ofNat 4679277222420,
    Int.negSucc 24608084225652, Int.ofNat 26662504296226, Int.negSucc 12817077025513, Int.negSucc 6115588199991, Int.ofNat 16763015115947, Int.negSucc 14357481662745, Int.ofNat 3547835295116, Int.ofNat 7410216496022,
    Int.negSucc 10754394189774, Int.ofNat 5532123128394, Int.ofNat 2132335527956, Int.negSucc 6243746389797, Int.ofNat 5066249174716, Int.negSucc 319004760965, Int.negSucc 3872521838900, Int.ofNat 3810259065062,
    Int.negSucc 202919799941, Int.negSucc 2334210388470, Int.ofNat 1767628950820, Int.negSucc 179099598311, Int.negSucc 583240653226, Int.ofNat 882806204440, Int.negSucc 303278333351, Int.negSucc 194069299702,
    Int.negSucc 1647048048, Int.negSucc 132597317830, Int.ofNat 3080271927, Int.negSucc 11424384760, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26660149704607, Int.ofNat 55584959761309, Int.negSucc 61605377539183, Int.ofNat 71901128521357, Int.negSucc 85357721722444, Int.ofNat 102095618505452, Int.negSucc 120382310508728, Int.ofNat 139641891592854,
    Int.negSucc 157244882232003, Int.ofNat 171729476533684, Int.negSucc 179692859192310, Int.ofNat 179182705841526, Int.negSucc 167100450954491, Int.ofNat 142448721303198, Int.negSucc 104671688911376, Int.ofNat 55953866956243,
    Int.negSucc 604338300619, Int.negSucc 54866251858484, Int.ofNat 101693498320072, Int.negSucc 131927485866997, Int.ofNat 138064884556841, Int.negSucc 118144456145219, Int.ofNat 74470783109597, Int.negSucc 16735165177197,
    Int.negSucc 41263051738101, Int.ofNat 84383816289649, Int.negSucc 100081625956098, Int.ofNat 84935868400270, Int.negSucc 44104390141001, Int.negSucc 6868522317108, Int.ofNat 49386529396316, Int.negSucc 68320210675266,
    Int.ofNat 57515205575117, Int.negSucc 24931999797463, Int.negSucc 13664860278229, Int.ofNat 40076927993900, Int.negSucc 43036680623347, Int.ofNat 24958497573944, Int.ofNat 2720889313266, Int.negSucc 23817432153892,
    Int.ofNat 27676581839291, Int.negSucc 15716468368050, Int.negSucc 3003854969187, Int.ofNat 16168969169858, Int.negSucc 16320164502653, Int.ofNat 6493121929694, Int.ofNat 5212343984022, Int.negSucc 11161768741047,
    Int.ofNat 8032613528146, Int.ofNat 130136295082, Int.negSucc 5900787384333, Int.ofNat 6024992275405, Int.negSucc 2007595255255, Int.negSucc 2713637279755, Int.ofNat 4332460203008, Int.negSucc 1772720619273,
    Int.negSucc 1464855988343, Int.ofNat 2315040200080, Int.negSucc 1139681008823, Int.negSucc 371201559065, Int.ofNat 1164517896157, Int.negSucc 456895480571, Int.negSucc 85182641424, Int.negSucc 13611366694,
    Int.negSucc 190507051976, Int.ofNat 5494539113, Int.negSucc 20687399431, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 84004022760384, Int.negSucc 168522782528862, Int.ofNat 169686009370624, Int.negSucc 171376458721930, Int.ofNat 172653093240359, Int.negSucc 172953877095707, Int.ofNat 170765117686591, Int.negSucc 165249675656397,
    Int.ofNat 154531949016490, Int.negSucc 137970144146199, Int.ofNat 113996798852040, Int.negSucc 83085964757307, Int.ofNat 45155816917652, Int.negSucc 2916692188440, Int.negSucc 41098287317268, Int.ofNat 81633455724850,
    Int.negSucc 113829736547674, Int.ofNat 131908551778872, Int.negSucc 131741629303419, Int.ofNat 111738439697017, Int.negSucc 73380950684842, Int.ofNat 23423988558205, Int.ofNat 29232983393230, Int.negSucc 72173690429592,
    Int.ofNat 95657062499704, Int.negSucc 93113997639048, Int.ofNat 65501224088942, Int.negSucc 21707000475571, Int.negSucc 24802555678348, Int.ofNat 57819361819964, Int.negSucc 67342966904371, Int.ofNat 51081494022195,
    Int.negSucc 17240271564112, Int.negSucc 18447011615072, Int.ofNat 41502663065396, Int.negSucc 42483702330092, Int.ofNat 23861852186944, Int.ofNat 2720889313266, Int.negSucc 23630500442791, Int.ofNat 28355190644546,
    Int.negSucc 17114692723748, Int.negSucc 1024719165083, Int.ofNat 15272475091215, Int.negSucc 17573808031113, Int.ofNat 8626507209445, Int.ofNat 3347025315187, Int.negSucc 10652837635697, Int.ofNat 9630428690332,
    Int.negSucc 2050217391090, Int.negSucc 4989016336131, Int.ofNat 6494528953394, Int.negSucc 3419273668701, Int.negSucc 1151621854916, Int.ofNat 4107071691029, Int.negSucc 3227819682644, Int.negSucc 89753645483,
    Int.ofNat 2497922169989, Int.negSucc 2123131892992, Int.ofNat 53991966537, Int.ofNat 1265906494642, Int.negSucc 636085238155, Int.ofNat 124791124268, Int.negSucc 38737813780, Int.negSucc 255926493201,
    Int.ofNat 9398553746, Int.negSucc 35930746381, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 60311345637453, Int.ofNat 119347586055800, Int.negSucc 115825225207460, Int.ofNat 109484190871339, Int.negSucc 100343196273329, Int.ofNat 87747004296815, Int.negSucc 71589034726430, Int.ofNat 51518975955162,
    Int.negSucc 27667107558565, Int.ofNat 581064728226, Int.ofNat 28867022485479, Int.negSucc 58631595386358, Int.ofNat 86768912180255, Int.negSucc 109678660306570, Int.ofNat 124821569710413, Int.negSucc 128299137760783,
    Int.ofNat 118799014827681, Int.negSucc 94904600371326, Int.ofNat 59112150591712, Int.negSucc 15206128629842, Int.negSucc 29732572606901, Int.ofNat 67537900757960, Int.negSucc 90652480596599, Int.ofNat 93008965520454,
    Int.negSucc 74418538153073, Int.ofNat 38546941905292, Int.ofNat 4282446821290, Int.negSucc 42158340161102, Int.ofNat 63824244402940, Int.negSucc 62611130130518, Int.ofNat 40851896852476, Int.negSucc 6904003483981,
    Int.negSucc 25049894869139, Int.ofNat 42711379472880, Int.negSucc 40529396959721, Int.ofNat 20924047611581, Int.ofNat 4679277222420, Int.negSucc 23817432153892, Int.ofNat 28355190644546, Int.negSucc 17468696427645,
    Int.negSucc 234332479857, Int.ofNat 14300906679965, Int.negSucc 17976840133690, Int.ofNat 10295788251084, Int.ofNat 1747827932788, Int.negSucc 9787213717315, Int.ofNat 10402981554793, Int.negSucc 4206458756046,
    Int.negSucc 3541113784471, Int.ofNat 6756674276520, Int.negSucc 4707782957087, Int.ofNat 327860300584, Int.ofNat 3492426353779, Int.negSucc 4202231948692, Int.ofNat 1379138669906, Int.ofNat 2183246478909,
    Int.negSucc 2844648370582, Int.ofNat 685753397779, Int.ofNat 1080723452040, Int.negSucc 815658063782, Int.ofNat 441811494920, Int.negSucc 84777412927, Int.negSucc 318525697292, Int.ofNat 15423267686,
    Int.negSucc 59884577302, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 8466349688997, Int.ofNat 18578394101547, Int.negSucc 22650196726360, Int.ofNat 29889917421761, Int.negSucc 39284475861252, Int.ofNat 51328582970105, Int.negSucc 64717066534150, Int.ofNat 79458204278852,
    Int.negSucc 93790368214820, Int.ofNat 107011086044660, Int.negSucc 116932575594844, Int.ofNat 122202553251444, Int.negSucc 120747144073033, Int.ofNat 111241280402033, Int.negSucc 92969617368291, Int.ofNat 65974813029748,
    Int.negSucc 32430551660873, Int.negSucc 5020136762469, Int.ofNat 40938392803130, Int.negSucc 70627044763293, Int.ofNat 87969906621372, Int.negSucc 89712983422663, Int.ofNat 74386234563106, Int.negSucc 44646570634047,
    Int.ofNat 7156274125065, Int.ofNat 29659538920959, Int.negSucc 55556699010649, Int.ofNat 64297818253478, Int.negSucc 53290370278606, Int.ofNat 26925515114167, Int.ofNat 5076297736126, Int.negSucc 31827211692095,
    Int.ofNat 43228476414562, Int.negSucc 36740968631215, Int.ofNat 16511311812729, Int.ofNat 7891677472865, Int.negSucc 24608084225652, Int.ofNat 27676581839291, Int.negSucc 17114692723748, Int.negSucc 234332479857,
    Int.ofNat 13860670306171, Int.negSucc 17901738640681, Int.ofNat 11553436550112, Int.ofNat 316007191972, Int.negSucc 9174335444364, Int.ofNat 10848158454259, Int.negSucc 5921327994621, Int.negSucc 1940203612461,
    Int.ofNat 6857328197870, Int.negSucc 5917589759233, Int.ofNat 1480054052165, Int.ofNat 2851474627843, Int.negSucc 4549191041874, Int.ofNat 2552010942519, Int.ofNat 1383914737290, Int.negSucc 3084802637830,
    Int.ofNat 1455025202773, Int.ofNat 562648827749, Int.negSucc 955577809340, Int.ofNat 843574861969, Int.negSucc 161012815099, Int.negSucc 361326096982, Int.ofNat 24291646606, Int.negSucc 95815323683,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 54388949873001, Int.negSucc 109352307878798, Int.ofNat 110405241196826, Int.negSucc 112306197593881, Int.ofNat 114043459210113, Int.negSucc 115713721086372, Int.ofNat 115941773998548, Int.negSucc 114614176505806,
    Int.ofNat 110097301270474, Int.negSucc 102273190294102, Int.ofNat 89632891312613, Int.negSucc 72502753488865, Int.ofNat 50231336015553, Int.negSucc 24209347368901, Int.negSucc 4511194210402, Int.ofNat 33138370792331,
    Int.negSucc 58688359652862, Int.ofNat 77728210132212, Int.negSucc 86680978299008, Int.ofNat 83807584671721, Int.negSucc 67904449925640, Int.ofNat 41664239694596, Int.negSucc 8713548253661, Int.negSucc 23912704806574,
    Int.ofNat 49424977771937, Int.negSucc 61793815111851, Int.ofNat 57572107332858, Int.negSucc 38800816113631, Int.ofNat 10435239918211, Int.ofNat 17894618855319, Int.negSucc 37485072222541, Int.ofNat 42324614165614,
    Int.negSucc 31192091043039, Int.ofNat 10326937531264, Int.ofNat 11979598456844, Int.negSucc 26069547860855, Int.ofNat 26662504296226, Int.negSucc 15716468368050, Int.negSucc 1024719165083, Int.ofNat 14300906679965,
    Int.negSucc 17901738640681, Int.ofNat 12049946917956, Int.negSucc 626606007353, Int.negSucc 8985860115870, Int.ofNat 11322510898503, Int.negSucc 6895651539766, Int.negSucc 717333285833, Int.ofNat 6668993322669,
    Int.negSucc 6855602240114, Int.ofNat 2367062729006, Int.ofNat 2307468552574, Int.negSucc 4400959381014, Int.ofNat 3262069672760, Int.ofNat 275583733696, Int.negSucc 2796278797019, Int.ofNat 2234963181079,
    Int.negSucc 239325895168, Int.negSucc 1005897838791, Int.ofNat 1274465544606, Int.negSucc 276969932093, Int.negSucc 361455811047, Int.ofNat 36733709502, Int.negSucc 147228424196, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42981900409863, Int.ofNat 85299393585331, Int.negSucc 83204935885561, Int.ofNat 79612230270019, Int.negSucc 74211591659282, Int.ofNat 66894764235270, Int.negSucc 57203511900285, Int.ofNat 45226292585848,
    Int.negSucc 30542813879834, Int.ofNat 13784329569962, Int.ofNat 5126215306626, Int.negSucc 24657789219418, Int.ofNat 44255326836843, Int.negSucc 61408238002902, Int.ofNat 74977271532460, Int.negSucc 82109439179643,
    Int.ofNat 81830911647571, Int.negSucc 72531746438467, Int.ofNat 54785857032012, Int.negSucc 30109273010236, Int.ofNat 1576049418267, Int.ofNat 25850205555961, Int.negSucc 47825343825438, Int.ofNat 58991671411586,
    Int.negSucc 57557289313116, Int.ofNat 43020831400869, Int.negSucc 19298508282686, Int.negSucc 7280387820615, Int.ofNat 29727945211643, Int.negSucc 40823891705516, Int.ofNat 38463957993529, Int.negSucc 23504236583722,
    Int.ofNat 2231453226802, Int.ofNat 16896584989852, Int.negSucc 27378567630709, Int.ofNat 25091652884713, Int.negSucc 12817077025513, Int.negSucc 3003854969187, Int.ofNat 15272475091215, Int.negSucc 17976840133690,
    Int.ofNat 11553436550112, Int.negSucc 626606007353, Int.negSucc 8981517935289, Int.ofNat 11709351218487, Int.negSucc 7226641089358, Int.negSucc 121477358136, Int.ofNat 6168898947985, Int.negSucc 7294863764069,
    Int.ofNat 3182762482449, Int.ofNat 1749469475465, Int.negSucc 4069724078051, Int.ofNat 3618899057797, Int.negSucc 861916662967, Int.negSucc 2134635986932, Int.ofNat 2871591725118, Int.negSucc 1178710474632,
    Int.negSucc 917748043918, Int.ofNat 1651516354605, Int.negSucc 440301185640, Int.negSucc 293251842806, Int.ofNat 53351339991, Int.negSucc 217337197623, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2724933707636, Int.ofNat 6520019356152, Int.negSucc 9025188424724, Int.ofNat 13600621574030, Int.negSucc 19489934154750, Int.ofNat 27154148889200, Int.negSucc 35737527547400, Int.ofNat 45350011616895,
    Int.negSucc 54973004562928, Int.ofNat 64182279242715, Int.negSucc 71824007602785, Int.ofNat 76899308717418, Int.negSucc 78395234726641, Int.ofNat 75046166263093, Int.negSucc 66614797740626, Int.ofNat 52328563114639,
    Int.negSucc 33546916207275, Int.ofNat 10911016376125, Int.ofNat 12304793033531, Int.negSucc 33814095316557, Int.ofNat 49610455063376, Int.negSucc 57138546792814, Int.ofNat 54556522925258, Int.negSucc 41684083523204,
    Int.ofNat 21476007753182, Int.ofNat 2480937019271, Int.negSucc 23683708332616, Int.ofNat 37462555988659, Int.negSucc 39880015909140, Int.ofNat 30546775298051, Int.negSucc 13237555052029, Int.negSucc 6764585840918,
    Int.ofNat 21833987272277, Int.negSucc 27358543560113, Int.ofNat 22102917621084, Int.negSucc 8595759134620, Int.negSucc 6115588199991, Int.ofNat 16168969169858, Int.negSucc 17573808031113, Int.ofNat 10295788251084,
    Int.ofNat 316007191972, Int.negSucc 8985860115870, Int.ofNat 11709351218487, Int.negSucc 7271794359379, Int.ofNat 29447257180, Int.ofNat 5606852495087, Int.negSucc 7266946960814, Int.ofNat 4000530949212,
    Int.ofNat 1058189344477, Int.negSucc 3849354322851, Int.ofNat 3877789401733, Int.negSucc 1759235627415, Int.negSucc 1385016324905, Int.ofNat 3234213022368, Int.negSucc 2052781176340, Int.negSucc 658714460730,
    Int.ofNat 1883344226759, Int.negSucc 654094890587, Int.negSucc 133814874209, Int.ofNat 74443730220, Int.negSucc 308315559419, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33985220923141, Int.negSucc 68439409821069, Int.ofNat 69028011798821, Int.negSucc 70382458527010, Int.ofNat 71488826978801, Int.negSucc 72834538941520, Int.ofNat 73200170981524, Int.negSucc 72934494795250,
    Int.ofNat 70680624608949, Int.negSucc 66726018287134, Int.ofNat 59809442047849, Int.negSucc 50345313430856, Int.ofNat 37614899708842, Int.negSucc 22442177203005, Int.ofNat 5201776147925, Int.ofNat 12685154549296,
    Int.negSucc 29478745212186, Int.ofNat 43446106347102, Int.negSucc 52057465344952, Int.ofNat 54319330530990, Int.negSucc 48571521255686, Int.ofNat 35977868320767, Int.negSucc 17618892889380, Int.negSucc 2854509127510,
    Int.ofNat 21571705825485, Int.negSucc 34653880266705, Int.ofNat 38555707705146, Int.negSucc 33074507294338, Int.ofNat 19107282008209, Int.negSucc 1319553193247, Int.negSucc 15015659638993, Int.ofNat 25143386640316,
    Int.negSucc 25441677458366, Int.ofNat 17247009383752, Int.negSucc 3649163798468, Int.negSucc 9576797124037, Int.ofNat 16763015115947, Int.negSucc 16320164502653, Int.ofNat 8626507209445, Int.ofNat 1747827932788,
    Int.negSucc 9174335444364, Int.ofNat 11322510898503, Int.negSucc 7226641089358, Int.ofNat 29447257180, Int.ofNat 5359309245688, Int.negSucc 7093587388665, Int.ofNat 4667337502928, Int.ofNat 321750302475,
    Int.negSucc 3849426407108, Int.ofNat 4223812382852, Int.negSucc 2272221999976, Int.negSucc 818368515643, Int.ofNat 3267281258968, Int.negSucc 2676407470172, Int.negSucc 228332011423, Int.ofNat 1898623931428,
    Int.negSucc 914200873986, Int.ofNat 129799839839, Int.ofNat 99822274613, Int.negSucc 420430308299, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26703919654524, Int.ofNat 53053097267815, Int.negSucc 51772259955416, Int.ofNat 49692577547061, Int.negSucc 46462818714362, Int.ofNat 42213976113171, Int.negSucc 36470537141420, Int.ofNat 29512862989281,
    Int.negSucc 20826383768291, Int.ofNat 11034275610668, Int.ofNat 251093764837, Int.negSucc 11878860638607, Int.ofNat 23916264775477, Int.negSucc 34659790404626, Int.ofNat 43785387766607, Int.negSucc 49400966208355,
    Int.ofNat 51045701236693, Int.negSucc 47528023967503, Int.ofNat 38883785483034, Int.negSucc 25741382688784, Int.ofNat 9259238200885, Int.ofNat 7714579308016, Int.negSucc 23108231971298, Int.ofNat 33289235757409,
    Int.negSucc 36822839335341, Int.ofNat 32372780327475, Int.negSucc 21010923302456, Int.ofNat 5768825223279, Int.ofNat 10020626249716, Int.negSucc 21225963752877, Int.ofNat 25574756703864, Int.negSucc 21562804681318,
    Int.ofNat 10976468544503, Int.ofNat 1698141319750, Int.negSucc 12610243741937, Int.ofNat 17065265786358, Int.negSucc 14357481662745, Int.ofNat 6493121929694, Int.ofNat 3347025315187, Int.negSucc 9787213717315,
    Int.ofNat 10848158454259, Int.negSucc 6895651539766, Int.negSucc 121477358136, Int.ofNat 5606852495087, Int.negSucc 7093587388665, Int.ofNat 4930257902165, Int.negSucc 174015256245, Int.negSucc 3972609732523,
    Int.ofNat 4635079584823, Int.negSucc 2433089140938, Int.negSucc 559329788943, Int.ofNat 3019943654811, Int.negSucc 2957203132584, Int.ofNat 332194458269, Int.ofNat 1675022187926, Int.negSucc 1207409550781,
    Int.ofNat 493553869082, Int.ofNat 128659820612, Int.negSucc 551230848659, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2255469938893, Int.ofNat 5161661092375, Int.negSucc 6583681918127, Int.ofNat 9259160088808, Int.negSucc 12645439152463, Int.ofNat 17095995214959, Int.negSucc 22058177447654, Int.ofNat 27635062603435,
    Int.negSucc 33261429395745, Int.ofNat 38661369378507, Int.negSucc 43299671073893, Int.ofNat 46466749794490, Int.negSucc 47813586913726, Int.ofNat 46335556227828, Int.negSucc 42180574649776, Int.ofNat 34466094959554,
    Int.negSucc 24211095159789, Int.ofNat 11252799940358, Int.ofNat 2409137851844, Int.negSucc 15844070926730, Int.ofNat 26704393237115, Int.negSucc 33380996333913, Int.ofNat 34692904393469, Int.negSucc 29687436578898,
    Int.ofNat 19853351894358, Int.negSucc 6192431407513, Int.negSucc 7489599205961, Int.ofNat 18644741959283, Int.negSucc 24277200274900, Int.ofNat 22816166476982, Int.negSucc 15520921031654, Int.ofNat 3952323183178,
    Int.ofNat 7269027855636, Int.negSucc 14916689188666, Int.ofNat 16689677407337, Int.negSucc 11823245879361, Int.ofNat 3547835295116, Int.ofNat 5212343984022, Int.negSucc 10652837635697, Int.ofNat 10402981554793,
    Int.negSucc 5921327994621, Int.negSucc 717333285833, Int.ofNat 6168898947985, Int.negSucc 7266946960814, Int.ofNat 4667337502928, Int.negSucc 174015256245, Int.negSucc 4041989531007, Int.ofNat 4926202809881,
    Int.negSucc 2406125852496, Int.negSucc 546563572647, Int.ofNat 2635507516198, Int.negSucc 2934139112973, Int.ofNat 941344454268, Int.ofNat 1256614028374, Int.negSucc 1511335352298, Int.ofNat 931968034192,
    Int.ofNat 159426299454, Int.negSucc 695030200483, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20970968709394, Int.negSucc 42293036587859, Int.ofNat 42470216962541, Int.negSucc 43254366712757, Int.ofNat 43660785236380, Int.negSucc 44383216202593, Int.ofNat 44328979503564, Int.negSucc 44108506955312,
    Int.ofNat 42574880188368, Int.negSucc 40272292966533, Int.ofNat 36155843678360, Int.negSucc 30755235968818, Int.ofNat 23413356103271, Int.negSucc 14727593162955, Int.ofNat 4785729313708, Int.ofNat 5705437560936,
    Int.negSucc 15692521943496, Int.ofNat 24503194769861, Int.negSucc 30363773399526, Int.ofNat 33078709296607, Int.negSucc 31075690235633, Int.ofNat 25213222793364, Int.negSucc 15385334301723, Int.ofNat 3610130759187,
    Int.ofNat 8209253909814, Int.negSucc 17938249697112, Int.ofNat 22931768038798, Int.negSucc 22832272894172, Int.ofNat 16873680814507, Int.negSucc 7336693229107, Int.negSucc 3349803013300, Int.ofNat 12254538828855,
    Int.negSucc 16147736740024, Int.ofNat 14829955846363, Int.negSucc 8424996911701, Int.negSucc 206869561131, Int.ofNat 7410216496022, Int.negSucc 11161768741047, Int.ofNat 9630428690332, Int.negSucc 4206458756046,
    Int.negSucc 1940203612461, Int.ofNat 6668993322669, Int.negSucc 7294863764069, Int.ofNat 4000530949212, Int.ofNat 321750302475, Int.negSucc 3972609732523, Int.ofNat 4926202809881, Int.negSucc 2371551664193,
    Int.negSucc 609654865100, Int.ofNat 2299872797020, Int.negSucc 2755899286043, Int.ofNat 1491875010718, Int.ofNat 750001569377, Int.negSucc 1796546505921, Int.ofNat 1398471896586, Int.ofNat 189954739775,
    Int.negSucc 842908966543, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 15098279981905, Int.ofNat 29990799648765, Int.negSucc 29174939853237, Int.ofNat 27911396378951, Int.negSucc 25909420658031, Int.ofNat 23377021326485, Int.negSucc 19906288343956, Int.ofNat 15857538629975,
    Int.negSucc 10723672211671, Int.ofNat 5139734270691, Int.ofNat 1430496815369, Int.negSucc 7978424389982, Int.ofNat 14961347409235, Int.negSucc 21010479088283, Int.ofNat 26416028494717, Int.negSucc 29699092313020,
    Int.ofNat 31007316641426, Int.negSucc 29308895261607, Int.ofNat 24800759116126, Int.negSucc 17605128363417, Int.ofNat 8220499954494, Int.ofNat 1735514565790, Int.negSucc 11459155861362, Int.ofNat 18527591505549,
    Int.negSucc 22345559832562, Int.ofNat 21485895154975, Int.negSucc 16336487292954, Int.ofNat 8099182716999, Int.ofNat 1733237020030, Int.negSucc 9959824554293, Int.ofNat 15172009192487, Int.negSucc 15450995692822,
    Int.ofNat 11051671600101, Int.negSucc 3917635493782, Int.negSucc 4096522420669, Int.ofNat 9441183553867, Int.negSucc 10754394189774, Int.ofNat 8032613528146, Int.negSucc 2050217391090, Int.negSucc 3541113784471,
    Int.ofNat 6857328197870, Int.negSucc 6855602240114, Int.ofNat 3182762482449, Int.ofNat 1058189344477, Int.negSucc 3849426407108, Int.ofNat 4635079584823, Int.negSucc 2406125852496, Int.negSucc 609654865100,
    Int.ofNat 2167977265775, Int.negSucc 2605206180490, Int.ofNat 1875989597074, Int.ofNat 296789126335, Int.negSucc 2030882685771, Int.ofNat 1831672620427, Int.ofNat 217656472659, Int.negSucc 983393794300,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3146522509172, Int.ofNat 6744728719651, Int.negSucc 7435461512991, Int.ofNat 8993940410546, Int.negSucc 10751715393210, Int.ofNat 13246854012529, Int.negSucc 15826882068515, Int.ofNat 18858003666069,
    Int.negSucc 21731945967339, Int.ofNat 24549941844351, Int.negSucc 26811317892872, Int.ofNat 28288475713505, Int.negSucc 28714862689931, Int.ofNat 27566613921902, Int.negSucc 25003801742533, Int.ofNat 20397559630404,
    Int.negSucc 14521930789256, Int.ofNat 6978797051365, Int.ofNat 846271662312, Int.negSucc 8808261216989, Int.ofNat 15341852794465, Int.negSucc 19768847642879, Int.ofNat 21251924475932, Int.negSucc 19109321006795,
    Int.ofNat 14125861208667, Int.negSucc 6400830421064, Int.negSucc 1782162615927, Int.ofNat 9291681440021, Int.negSucc 14084617364850, Int.ofNat 14906791745994, Int.negSucc 12135676834946, Int.ofNat 5874661266451,
    Int.ofNat 1152303558535, Int.negSucc 7203780911122, Int.ofNat 10434512332039, Int.negSucc 9337665130189, Int.ofNat 5532123128394, Int.ofNat 130136295082, Int.negSucc 4989016336131, Int.ofNat 6756674276520,
    Int.negSucc 5917589759233, Int.ofNat 2367062729006, Int.ofNat 1749469475465, Int.negSucc 3849354322851, Int.ofNat 4223812382852, Int.negSucc 2433089140938, Int.negSucc 546563572647, Int.ofNat 2299872797020,
    Int.negSucc 2605206180490, Int.ofNat 2013844060333, Int.ofNat 30016208509, Int.negSucc 2185181255489, Int.ofNat 2166817102385, Int.ofNat 239866316808, Int.negSucc 1103809360949, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12886851368267, Int.negSucc 25987608588873, Int.ofNat 25930746573688, Int.negSucc 26254083664621, Int.ofNat 26188770966251, Int.negSucc 26359612091501, Int.ofNat 25918100493288, Int.negSucc 25477908661795,
    Int.ofNat 24139449130310, Int.negSucc 22514623990541, Int.ofNat 19749312774221, Int.negSucc 16457851213248, Int.ofNat 12013745093524, Int.negSucc 7022633978857, Int.ofNat 1324338474474, Int.ofNat 4541686134348,
    Int.negSucc 10087643756880, Int.ofNat 14987688275269, Int.negSucc 18175121725508, Int.ofNat 19778212451082, Int.negSucc 18632936788936, Int.ofNat 15525681822546, Int.negSucc 9990210171902, Int.ofNat 3345978457896,
    Int.ofNat 3600941779971, Int.negSucc 9693831541229, Int.ofNat 13237861983708, Int.negSucc 14227494419935, Int.ofNat 11559680055482, Int.negSucc 6666787107213, Int.ofNat 419529409233, Int.ofNat 5552586219456,
    Int.negSucc 8974692984308, Int.ofNat 9865038139602, Int.negSucc 7171826148148, Int.ofNat 2577838668764, Int.ofNat 2132335527956, Int.negSucc 5900787384333, Int.ofNat 6494528953394, Int.negSucc 4707782957087,
    Int.ofNat 1480054052165, Int.ofNat 2307468552574, Int.negSucc 4069724078051, Int.ofNat 3877789401733, Int.negSucc 2272221999976, Int.negSucc 559329788943, Int.ofNat 2635507516198, Int.negSucc 2755899286043,
    Int.ofNat 1875989597074, Int.ofNat 30016208509, Int.negSucc 2239055212431, Int.ofNat 2349793906725, Int.ofNat 254258295817, Int.negSucc 1192114109825, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7372805616432, Int.ofNat 14596920577281, Int.negSucc 14097338406693, Int.ofNat 13294346953270, Int.negSucc 12070820729212, Int.ofNat 10540149282895, Int.negSucc 8479353487631, Int.ofNat 6153351073369,
    Int.negSucc 3211416772002, Int.ofNat 160295421634, Int.ofNat 3472545993595, Int.negSucc 6873195562386, Int.ofNat 10598542453362, Int.negSucc 13546488459060, Int.ofNat 16297341518916, Int.negSucc 17642381140777,
    Int.ofNat 18121825901122, Int.negSucc 16807902856364, Int.ofNat 14153283261792, Int.negSucc 10013037699695, Int.ofNat 4710526223126, Int.ofNat 809072873867, Int.negSucc 6429219534635, Int.ofNat 10436661497276,
    Int.negSucc 13040409622844, Int.ofNat 12873009986409, Int.negSucc 10500745074978, Int.ofNat 6183937128492, Int.negSucc 583354306418, Int.negSucc 4300364540641, Int.ofNat 8229945376169, Int.negSucc 9277310336035,
    Int.ofNat 7890509683763, Int.negSucc 4472164492698, Int.negSucc 281957478016, Int.ofNat 3953994407103, Int.negSucc 6243746389797, Int.ofNat 6024992275405, Int.negSucc 3419273668701, Int.ofNat 327860300584,
    Int.ofNat 2851474627843, Int.negSucc 4400959381014, Int.ofNat 3618899057797, Int.negSucc 1759235627415, Int.negSucc 818368515643, Int.ofNat 3019943654811, Int.negSucc 2934139112973, Int.ofNat 1491875010718,
    Int.ofNat 296789126335, Int.negSucc 2185181255489, Int.ofNat 2349793906725, Int.ofNat 259243752598, Int.negSucc 1238863682760, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3355726912143, Int.ofNat 7074305545900, Int.negSucc 7284880838603, Int.ofNat 8196716852565, Int.negSucc 8927249331031, Int.ofNat 10273353772621, Int.negSucc 11369684287676, Int.ofNat 12902773123496,
    Int.negSucc 14066280649502, Int.ofNat 15361165014516, Int.negSucc 16121491244287, Int.ofNat 16580859645670, Int.negSucc 16347749717340, Int.ofNat 15334193124469, Int.negSucc 13596413437491, Int.ofNat 10744933033848,
    Int.negSucc 7427744225314, Int.ofNat 3082060357279, Int.ofNat 1076996218387, Int.negSucc 5568135389546, Int.ofNat 8963445173649, Int.negSucc 11527986446305, Int.ofNat 12328290727818, Int.negSucc 11313616955088,
    Int.ofNat 8778182319379, Int.negSucc 4512915863582, Int.ofNat 116988300870, Int.ofNat 4505354809566, Int.negSucc 7536726556154, Int.ofNat 8832464058717, Int.negSucc 8041278442935, Int.ofNat 4994159757755,
    Int.negSucc 1316491796489, Int.negSucc 2765138383148, Int.ofNat 5467412201554, Int.negSucc 6109339459831, Int.ofNat 5066249174716, Int.negSucc 2007595255255, Int.negSucc 1151621854916, Int.ofNat 3492426353779,
    Int.negSucc 4549191041874, Int.ofNat 3262069672760, Int.negSucc 861916662967, Int.negSucc 1385016324905, Int.ofNat 3267281258968, Int.negSucc 2957203132584, Int.ofNat 941344454268, Int.ofNat 750001569377,
    Int.negSucc 2030882685771, Int.ofNat 2166817102385, Int.ofNat 254258295817, Int.negSucc 1238863682760, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7551243308254, Int.negSucc 15221284167127, Int.ofNat 15085355566608, Int.negSucc 15173373582143, Int.ofNat 14925459231519, Int.negSucc 14861174266219, Int.ofNat 14308947553286, Int.negSucc 13878507614477,
    Int.ofNat 12768130519624, Int.negSucc 11714254681566, Int.ofNat 9814958075596, Int.negSucc 7942781071363, Int.ofNat 5196320861491, Int.negSucc 2541143339667, Int.negSucc 748481674819, Int.ofNat 3742338794772,
    Int.negSucc 6782510297727, Int.ofNat 9206597324369, Int.negSucc 10836171117926, Int.ofNat 11570927862074, Int.negSucc 10785086524445, Int.ofNat 9141071388953, Int.negSucc 5922528009941, Int.ofNat 2410329443413,
    Int.ofNat 1694442742085, Int.negSucc 5142273572088, Int.ofNat 7535796271318, Int.negSucc 8556550744296, Int.ofNat 7452705727718, Int.negSucc 5205078268663, Int.ofNat 1576884587835, Int.ofNat 2002976941874,
    Int.negSucc 4718349795205, Int.ofNat 6217623625431, Int.negSucc 5396617948237, Int.ofNat 3357980767230, Int.negSucc 319004760965, Int.negSucc 2713637279755, Int.ofNat 4107071691029, Int.negSucc 4202231948692,
    Int.ofNat 2552010942519, Int.ofNat 275583733696, Int.negSucc 2134635986932, Int.ofNat 3234213022368, Int.negSucc 2676407470172, Int.ofNat 332194458269, Int.ofNat 1256614028374, Int.negSucc 1796546505921,
    Int.ofNat 1831672620427, Int.ofNat 239866316808, Int.negSucc 1192114109825, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3207206039458, Int.ofNat 6166359901161, Int.negSucc 6015250336551, Int.ofNat 5371881599323, Int.negSucc 4790608395038, Int.ofNat 3738329983354, Int.negSucc 2689462197283, Int.ofNat 1236587011486,
    Int.ofNat 271895031029, Int.negSucc 2029739378092, Int.ofNat 3867318889788, Int.negSucc 5672574204109, Int.ofNat 7509483597650, Int.negSucc 8902309523566, Int.ofNat 10191054642888, Int.negSucc 10575301433761,
    Int.ofNat 10672612153977, Int.negSucc 9555823376282, Int.ofNat 8038636134963, Int.negSucc 5425636260362, Int.ofNat 2524325519877, Int.ofNat 744185042681, Int.negSucc 3886678504618, Int.ofNat 6238533038712,
    Int.negSucc 7900482673187, Int.ofNat 7870753618393, Int.negSucc 6842884396322, Int.ofNat 4342251149907, Int.negSucc 1192867941563, Int.negSucc 1906105610723, Int.ofNat 4692952429014, Int.negSucc 5768660316476,
    Int.ofNat 5664016773152, Int.negSucc 3854478144078, Int.ofNat 1009733628476, Int.ofNat 1579617652322, Int.negSucc 3872521838900, Int.ofNat 4332460203008, Int.negSucc 3227819682644, Int.ofNat 1379138669906,
    Int.ofNat 1383914737290, Int.negSucc 2796278797019, Int.ofNat 2871591725118, Int.negSucc 2052781176340, Int.negSucc 228332011423, Int.ofNat 1675022187926, Int.negSucc 1511335352298, Int.ofNat 1398471896586,
    Int.ofNat 217656472659, Int.negSucc 1103809360949, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3046948497312, Int.ofNat 6333449920645, Int.negSucc 6365558583030, Int.ofNat 6870181365089, Int.negSucc 7127487584056, Int.ofNat 7831204669527, Int.negSucc 8206739193522, Int.ofNat 8966248146795,
    Int.negSucc 9279572610035, Int.ofNat 9858288470989, Int.negSucc 9856349984894, Int.ofNat 9936936585412, Int.negSucc 9337488076066, Int.ofNat 8597690232858, Int.negSucc 7201450471286, Int.ofNat 5475945834693,
    Int.negSucc 3341771853735, Int.ofNat 839849969852, Int.ofNat 1554390229832, Int.negSucc 4101323359748, Int.ofNat 5873430993772, Int.negSucc 7344367531177, Int.ofNat 7563598889408, Int.negSucc 7013384691487,
    Int.ofNat 5366939046365, Int.negSucc 2857861294061, Int.ofNat 207368067540, Int.ofNat 2743482165222, Int.negSucc 4597696596355, Int.ofNat 5754725179999, Int.negSucc 5375713882518, Int.ofNat 3694508380049,
    Int.negSucc 1488167379283, Int.negSucc 1398476065856, Int.ofNat 3234004787223, Int.negSucc 4174641953864, Int.ofNat 3810259065062, Int.negSucc 1772720619273, Int.negSucc 89753645483, Int.ofNat 2183246478909,
    Int.negSucc 3084802637830, Int.ofNat 2234963181079, Int.negSucc 1178710474632, Int.negSucc 658714460730, Int.ofNat 1898623931428, Int.negSucc 1207409550781, Int.ofNat 931968034192, Int.ofNat 189954739775,
    Int.negSucc 983393794300, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r2_e0_M : List (List Int) := bx_LHB_3_r2_e0_p0 ++ bx_LHB_3_r2_e0_p1 ++ bx_LHB_3_r2_e0_p2 ++ bx_LHB_3_r2_e0_p3 ++ bx_LHB_3_r2_e0_p4 ++ bx_LHB_3_r2_e0_p5 ++ bx_LHB_3_r2_e0_p6
private def bx_LHB_3_r2_e0 : List (List Int) × Nat := (bx_LHB_3_r2_e0_M, 1630736148985906)
private def bx_LHB_3_r2 : List (List (List Int) × Nat) := [bx_LHB_3_r2_e0]

private def bx_LHB_3_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 185454622187415675, Int.negSucc 244691069835940469, Int.negSucc 65184642697734806, Int.ofNat 393147294673141690, Int.negSucc 573080040099053027, Int.ofNat 529694271271322243, Int.negSucc 310833189185274914, Int.ofNat 47053684285454912,
    Int.ofNat 129510437438298216, Int.negSucc 154499924416209986, Int.ofNat 51320261468885341, Int.ofNat 100106059187841312, Int.negSucc 217339564904497274, Int.ofNat 256842545366614941, Int.negSucc 223467286808743133, Int.ofNat 152191101263427676,
    Int.negSucc 80813422936494300, Int.ofNat 31392395728445820, Int.negSucc 7055456884322754, Int.negSucc 364425153262250, Int.ofNat 693559061873956, Int.ofNat 64958059249935, Int.negSucc 152446463335110, Int.negSucc 81529397670492,
    Int.ofNat 131375069424568, Int.ofNat 12633333288702, Int.negSucc 120284553513148, Int.ofNat 85532540943171, Int.ofNat 12468252223979, Int.negSucc 59917525833739, Int.ofNat 32747555048698, Int.ofNat 12122532255720,
    Int.negSucc 21507362091180, Int.negSucc 3630521669241, Int.ofNat 24445131070118, Int.negSucc 14150251574290, Int.negSucc 15036826487743, Int.ofNat 31140570142795, Int.negSucc 16946074108112, Int.negSucc 12982780612577,
    Int.ofNat 28864080116819, Int.negSucc 17220221973589, Int.negSucc 8349861063049, Int.ofNat 22728065884180, Int.negSucc 14083468827089, Int.negSucc 5712646960197, Int.ofNat 16230412092032, Int.negSucc 9746580404300,
    Int.negSucc 4374796747597, Int.ofNat 11311234001840, Int.negSucc 5750557568011, Int.negSucc 3979144070465, Int.ofNat 7300013394533, Int.negSucc 2804350156947, Int.negSucc 3224552630706, Int.ofNat 4668798891186,
    Int.negSucc 1081758843524, Int.negSucc 2810186579958, Int.ofNat 2828656863427, Int.ofNat 178103990745, Int.negSucc 2221231821688, Int.ofNat 1276591877657, Int.ofNat 758778078293, Int.negSucc 1309054792940,
    Int.ofNat 318494091872, Int.ofNat 552925807850, Int.negSucc 558953576379, Int.ofNat 149849225528, Int.ofNat 218404110346, Int.negSucc 382263768360, Int.ofNat 132008773861, Int.ofNat 23505808207,
    Int.negSucc 68219352751, Int.ofNat 140752083624, Int.negSucc 48632306748, Int.ofNat 57319132456, Int.negSucc 11830859480, Int.ofNat 11229131247, Int.negSucc 1563970904, Int.ofNat 1299088077
],
  [
    Int.negSucc 244691069835940469, Int.ofNat 259833844555381888, Int.ofNat 299388747632768825, Int.negSucc 877838487105380735, Int.ofNat 1167368723449760550, Int.negSucc 1035008969874202055, Int.ofNat 581762929534241401, Int.negSucc 62233579112443263,
    Int.negSucc 272175714190184575, Int.ofNat 305030701275882256, Int.negSucc 90030266753439148, Int.negSucc 212483007182567420, Int.ofNat 441332566103644914, Int.negSucc 514022292036054957, Int.ofNat 443245131064901558, Int.negSucc 299629623790693795,
    Int.ofNat 157832377925737696, Int.negSucc 60593854951416127, Int.ofNat 13214519208581297, Int.ofNat 939211119115632, Int.negSucc 1378139003341741, Int.negSucc 149933928034370, Int.ofNat 301641597569875, Int.ofNat 169237537927579,
    Int.negSucc 260732335348941, Int.negSucc 30497395292030, Int.ofNat 242218435684181, Int.negSucc 168832495855957, Int.negSucc 27452532892304, Int.ofNat 120201210211769, Int.negSucc 64455904413898, Int.negSucc 24924429375485,
    Int.ofNat 42560095578862, Int.ofNat 8067235928469, Int.negSucc 49004659231480, Int.ofNat 27577983575286, Int.ofNat 30944511610467, Int.negSucc 62444130578128, Int.ofNat 33313810110688, Int.ofNat 26732806134589,
    Int.negSucc 58012453144847, Int.ofNat 34088354480558, Int.ofNat 17232110823318, Int.negSucc 45767909353432, Int.ofNat 28003819417481, Int.ofNat 11778724242305, Int.negSucc 32700183127843, Int.ofNat 19489064655601,
    Int.ofNat 9017471239222, Int.negSucc 22838048579568, Int.ofNat 11508420894806, Int.ofNat 8147976889952, Int.negSucc 14863753402399, Int.ofNat 5544992811810, Int.ofNat 6715984237597, Int.negSucc 9464184773768,
    Int.ofNat 2012063322662, Int.ofNat 5906321746003, Int.negSucc 5587357880932, Int.negSucc 713940252401, Int.ofNat 4347090693804, Int.negSucc 2260725646102, Int.negSucc 1387407348375, Int.ofNat 2416734878095,
    Int.negSucc 830718163284, Int.negSucc 1038328481906, Int.ofNat 1324623478459, Int.negSucc 245840858582, Int.negSucc 619197390956, Int.ofNat 528142545516, Int.negSucc 379681757220, Int.negSucc 9963699291,
    Int.ofNat 267095090825, Int.negSucc 141626774298, Int.ofNat 201267030127, Int.negSucc 52228546049, Int.ofNat 54309767814, Int.negSucc 9122697928, Int.ofNat 8044171710, Int.negSucc 934411975
],
  [
    Int.negSucc 65184642697734806, Int.ofNat 299388747632768825, Int.negSucc 699205451225850925, Int.ofNat 1075621247951947289, Int.negSucc 1185452700890311385, Int.ofNat 942267383759540656, Int.negSucc 459537146576923362, Int.negSucc 27883866246865314,
    Int.ofNat 304928909925137122, Int.negSucc 288761465783892702, Int.ofNat 50889152091925714, Int.ofNat 248517830453599357, Int.negSucc 459807403546785177, Int.ofNat 513832211114865008, Int.negSucc 431620811599960470, Int.ofNat 285354685650911096,
    Int.negSucc 146687110320533746, Int.ofNat 54277858591176558, Int.negSucc 10692410098060412, Int.negSucc 1496884949257293, Int.ofNat 1332660871390412, Int.ofNat 209905670924232, Int.negSucc 290385132762859, Int.negSucc 187509835902673,
    Int.ofNat 254427849964986, Int.ofNat 45384697418730, Int.negSucc 245889687817218, Int.ofNat 161077268235361, Int.ofNat 35259136807520, Int.negSucc 121111029995810, Int.ofNat 60657588777822, Int.ofNat 27697193543465,
    Int.negSucc 41983734641612, Int.negSucc 10035732878189, Int.ofNat 49464107659261, Int.negSucc 26016241124525, Int.negSucc 32574267257525, Int.ofNat 62345175380192, Int.negSucc 31545386723785, Int.negSucc 28307260282989,
    Int.ofNat 57912048942288, Int.negSucc 32605210679663, Int.negSucc 18601061741193, Int.ofNat 45706636619387, Int.negSucc 26859059617911, Int.negSucc 12774271754735, Int.ofNat 32628440280006, Int.negSucc 18605551141217,
    Int.negSucc 9631408354261, Int.ofNat 22673303710937, Int.negSucc 10881394626632, Int.negSucc 8475389597739, Int.ofNat 14549969402948, Int.negSucc 5201535452762, Int.negSucc 6727052994478, Int.ofNat 9252071947556,
    Int.negSucc 1889044356338, Int.negSucc 5753696338927, Int.ofNat 5543171278606, Int.ofNat 524588465807, Int.negSucc 4468243399938, Int.ofNat 2459175590689, Int.ofNat 1592999068268, Int.negSucc 2609273249608,
    Int.ofNat 583002818745, Int.ofNat 1139010717880, Int.negSucc 1105899764526, Int.ofNat 270686199273, Int.ofNat 448190329575, Int.negSucc 761056295652, Int.ofNat 256330315653, Int.ofNat 56121149485,
    Int.negSucc 138267359322, Int.ofNat 280602412992, Int.negSucc 96056529331, Int.ofNat 112678834749, Int.negSucc 23094536748, Int.ofNat 21857410597, Int.negSucc 3022963784, Int.ofNat 2505679651
],
  [
    Int.ofNat 393147294673141690, Int.negSucc 877838487105380735, Int.ofNat 1075621247951947289, Int.negSucc 1202003320215021042, Int.ofNat 1100691791353557234, Int.negSucc 744642748148846846, Int.ofNat 258379179532106077, Int.ofNat 156185294173859732,
    Int.negSucc 337395114074441422, Int.ofNat 248577421757390832, Int.ofNat 17425592494059263, Int.negSucc 305336926389605764, Int.ofNat 485551629547189190, Int.negSucc 509685893275005002, Int.ofNat 410605484570050999, Int.negSucc 261638463620103565,
    Int.ofNat 128947774543270879, Int.negSucc 44594478454654558, Int.ofNat 7017325481866424, Int.ofNat 2205008063268350, Int.negSucc 1207459941323588, Int.negSucc 304509737953729, Int.ofNat 265512915131065, Int.ofNat 216612579903914,
    Int.negSucc 241324457572157, Int.negSucc 70522798314606, Int.ofNat 251117864208537, Int.negSucc 148006656994865, Int.negSucc 47608839908816, Int.ofNat 121952827589031, Int.negSucc 54535356177947, Int.negSucc 31546450241255,
    Int.ofNat 40201787677509, Int.ofNat 13609529401249, Int.negSucc 49944689128323, Int.ofNat 22890076437183, Int.ofNat 35853479194063, Int.negSucc 62388515414143, Int.ofNat 28542629286310, Int.ofNat 31320366937977,
    Int.negSucc 58227350664681, Int.ofNat 30356007617949, Int.ofNat 20961246408987, Int.negSucc 46152002277931, Int.ofNat 25345596309566, Int.ofNat 14422613126657, Int.negSucc 32953717014212, Int.ofNat 17690773224356,
    Int.ofNat 10737423524729, Int.negSucc 22889068427420, Int.ofNat 10262473162459, Int.ofNat 9145285283269, Int.negSucc 14737835935285, Int.ofNat 4742086306247, Int.ofNat 7251303030201, Int.negSucc 9288257186927,
    Int.ofNat 1476143026716, Int.ofNat 6167101241966, Int.negSucc 5370865301458, Int.negSucc 1053310241505, Int.ofNat 4411576931300, Int.negSucc 2061996384849, Int.negSucc 1550905698062, Int.ofNat 2384671505094,
    Int.negSucc 713584289300, Int.negSucc 1090294715238, Int.ofNat 1298310614258, Int.negSucc 199450109505, Int.negSucc 649542758453, Int.ofNat 522581385692, Int.negSucc 356333830216, Int.negSucc 21079126755,
    Int.ofNat 273330681478, Int.negSucc 140470313203, Int.ofNat 196728555040, Int.negSucc 50282892913, Int.ofNat 51919730337, Int.negSucc 8601358370, Int.ofNat 7547973481, Int.negSucc 864038242
],
  [
    Int.negSucc 573080040099053027, Int.ofNat 1167368723449760550, Int.negSucc 1185452700890311385, Int.ofNat 1100691791353557234, Int.negSucc 842432271840680738, Int.ofNat 436879816666669962, Int.negSucc 9123125415570073, Int.negSucc 283215706363957100,
    Int.ofNat 339575957768961284, Int.negSucc 170487896927725806, Int.negSucc 115285152352173264, Int.ofNat 376188567831725700, Int.negSucc 510894645268134987, Int.ofNat 496536946889371580, Int.negSucc 378467790959624448, Int.ofNat 229023143645555072,
    Int.negSucc 105991363102012057, Int.ofNat 32760720521516949, Int.negSucc 2892495678406594, Int.negSucc 2795535279234663, Int.ofNat 956233201207100, Int.ofNat 420330364703468, Int.negSucc 219322998509544, Int.negSucc 253619058429180,
    Int.ofNat 218535927687671, Int.ofNat 104477776032413, Int.negSucc 254830133049555, Int.ofNat 127885412222322, Int.ofNat 64183367298651, Int.negSucc 121827566161582, Int.ofNat 45307660994793, Int.ofNat 36865304239154,
    Int.negSucc 37750361550127, Int.negSucc 18230867133265, Int.ofNat 50282979456549, Int.negSucc 18662112411178, Int.negSucc 39680816578469, Int.ofNat 61752403766050, Int.negSucc 24147317064407, Int.negSucc 34981874125373,
    Int.ofNat 57839721993286, Int.negSucc 26810923088907, Int.negSucc 24065919590898, Int.ofNat 46012521496172, Int.negSucc 22728972203962, Int.negSucc 16660892642987, Int.ofNat 32841581155943, Int.negSucc 15816754936604,
    Int.negSucc 12167648457497, Int.ofNat 22644225117329, Int.negSucc 8959333403991, Int.negSucc 9945996015253, Int.ofNat 14295938692735, Int.negSucc 3956867209433, Int.negSucc 7506516521877, Int.ofNat 8937063220093,
    Int.negSucc 1061078726219, Int.negSucc 6114065198305, Int.ofNat 5169701719116, Int.ofNat 1022000782727, Int.negSucc 4518677707105, Int.ofNat 2165938740064, Int.ofNat 1808160417781, Int.negSucc 2569400801572,
    Int.ofNat 420113777167, Int.ofNat 1231867405737, Int.negSucc 1065406827902, Int.ofNat 183468884077, Int.ofNat 480044660246, Int.negSucc 748308081381, Int.ofNat 233030579406, Int.ofNat 82726692233,
    Int.negSucc 143241992091, Int.ofNat 277454380399, Int.negSucc 92400282563, Int.ofNat 106886481761, Int.negSucc 21449213016, Int.ofNat 20128640849, Int.negSucc 2725374548, Int.ofNat 2244828232
],
  [
    Int.ofNat 529694271271322243, Int.negSucc 1035008969874202055, Int.ofNat 942267383759540656, Int.negSucc 744642748148846846, Int.ofNat 436879816666669962, Int.negSucc 77995431008758314, Int.negSucc 221684502488311964, Int.ofNat 355441913136449079,
    Int.negSucc 281031209356325775, Int.ofNat 46416928370219921, Int.ofNat 236096178397839866, Int.negSucc 449194923813591845, Int.ofNat 525667755899737816, Int.negSucc 468939168872386374, Int.ofNat 334172969357531997, Int.negSucc 188978082858073594,
    Int.ofNat 79882168762261348, Int.negSucc 20335921413806213, Int.negSucc 884064696078378, Int.ofNat 3015266774765970, Int.negSucc 564286812535961, Int.negSucc 528425204566423, Int.ofNat 142976656379674, Int.ofNat 292761958372995,
    Int.negSucc 181641651828558, Int.negSucc 146261368032562, Int.ofNat 254719039006985, Int.negSucc 100745397684020, Int.negSucc 83282122535089, Int.ofNat 119349281891947, Int.negSucc 33376306791182, Int.negSucc 42263614440600,
    Int.ofNat 33314766255957, Int.ofNat 24280237402058, Int.negSucc 49995423866901, Int.ofNat 12608499747467, Int.ofNat 44788425435977, Int.negSucc 60709218169379, Int.ofNat 18360073718792, Int.ofNat 39729294020817,
    Int.negSucc 57410255561035, Int.ofNat 22365213317053, Int.ofNat 27896812559947, Int.negSucc 46027635079146, Int.ofNat 19648013206006, Int.ofNat 19362217869760, Int.negSucc 32880313735396, Int.ofNat 13860200491297,
    Int.ofNat 13942505195890, Int.negSucc 22627165157746, Int.ofNat 7655255471853, Int.ofNat 10969228192816, Int.negSucc 14277133719452, Int.ofNat 3096617988163, Int.ofNat 8206408987944, Int.negSucc 8819498074515,
    Int.ofNat 401062425402, Int.ofNat 6604348992516, Int.negSucc 4878722820007, Int.negSucc 1710149524638, Int.ofNat 4487839461789, Int.negSucc 1647121753709, Int.negSucc 1856411474942, Int.ofNat 2296541559658,
    Int.negSucc 476005026344, Int.negSucc 1181711367857, Int.ofNat 1234771309915, Int.negSucc 107184349018, Int.negSucc 704353168186, Int.ofNat 508261728832, Int.negSucc 308846128867, Int.negSucc 42277581487,
    Int.ofNat 284148886376, Int.negSucc 137684466105, Int.ofNat 187508668627, Int.negSucc 46498835871, Int.ofNat 47353528184, Int.negSucc 7628691437, Int.ofNat 6630854885, Int.negSucc 736822404
],
  [
    Int.negSucc 310833189185274914, Int.ofNat 581762929534241401, Int.negSucc 459537146576923362, Int.ofNat 258379179532106077, Int.negSucc 9123125415570073, Int.negSucc 221684502488311964, Int.ofNat 352074661372102754, Int.negSucc 325606211269681251,
    Int.ofNat 146435342290068060, Int.ofNat 116805096269032883, Int.negSucc 363091078444079148, Int.ofNat 507812012150770223, Int.negSucc 519121414042632707, Int.ofNat 422885105911600110, Int.negSucc 278481688811655598, Int.ofNat 144259543447131522,
    Int.negSucc 53290687650678501, Int.ofNat 9005945974946441, Int.ofNat 3593945485085679, Int.negSucc 2711383204618238, Int.ofNat 70310206374001, Int.ofNat 588726428731001, Int.negSucc 32689552386948, Int.negSucc 324188255865753,
    Int.ofNat 127072734686513, Int.ofNat 191749914199522, Int.negSucc 246077061828682, Int.ofNat 65292604529345, Int.ofNat 103485988651503, Int.negSucc 113223115171253, Int.ofNat 18372178272702, Int.ofNat 47621928924177,
    Int.negSucc 27352884699711, Int.negSucc 30853623212486, Int.ofNat 48566547448521, Int.negSucc 5121562510767, Int.negSucc 49863832955809, Int.ofNat 58181004885349, Int.negSucc 10931723355171, Int.negSucc 44696018904838,
    Int.ofNat 55669211905315, Int.negSucc 16407622098543, Int.negSucc 32207925352351, Int.ofNat 45053358780597, Int.negSucc 15298307096132, Int.negSucc 22497373414254, Int.ofNat 32243535788719, Int.negSucc 10835603986467,
    Int.negSucc 15968415712606, Int.ofNat 22002669023039, Int.negSucc 5599694068935, Int.negSucc 12096230249695, Int.ofNat 13538956942288, Int.negSucc 1835778274772, Int.negSucc 8609860601754, Int.ofNat 8227486259862,
    Int.ofNat 316050476194, Int.negSucc 6577204254920, Int.ofNat 4452934605569, Int.ofNat 1815777247286, Int.negSucc 4513425392861, Int.ofNat 1645918171480, Int.ofNat 2126197781762, Int.negSucc 2459844734223,
    Int.ofNat 148375267204, Int.ofNat 1363465585449, Int.negSucc 984003265868, Int.ofNat 38758102129, Int.ofNat 525298048323, Int.negSucc 719648150996, Int.ofNat 193706342954, Int.ofNat 124486904574,
    Int.negSucc 149867470189, Int.ofNat 270835187402, Int.negSucc 86239091331, Int.ofNat 97542805731, Int.negSucc 18891966672, Int.ofNat 17484311414, Int.negSucc 2283588072, Int.ofNat 1861522314
],
  [
    Int.ofNat 47053684285454912, Int.negSucc 62233579112443263, Int.negSucc 27883866246865314, Int.ofNat 156185294173859732, Int.negSucc 283215706363957100, Int.ofNat 355441913136449079, Int.negSucc 325606211269681251, Int.ofNat 179179639637562199,
    Int.ofNat 50777271297709825, Int.negSucc 293267352119211550, Int.ofNat 470700327926882270, Int.negSucc 534302379594621060, Int.ofNat 483204302780152760, Int.negSucc 357874680304243093, Int.ofNat 214762014015616887, Int.negSucc 98901682393682755,
    Int.ofNat 29162069710191943, Int.negSucc 258992071771797, Int.negSucc 4789841089266604, Int.ofNat 1902539844646493, Int.ofNat 425746077468810, Int.negSucc 557853707069552, Int.negSucc 106000075783076, Int.ofNat 334439076739985,
    Int.negSucc 52657109312239, Int.negSucc 235817319196209, Int.ofNat 225536582929252, Int.negSucc 23064719799534, Int.negSucc 121535491042360, Int.ofNat 101739528020471, Int.negSucc 1207297972095, Int.negSucc 51113626628809,
    Int.ofNat 18600600230332, Int.ofNat 38083770519919, Int.negSucc 45454471978363, Int.negSucc 4265279750417, Int.ofNat 55338853335330, Int.negSucc 54395903099005, Int.ofNat 2116333120341, Int.ofNat 49975591753200,
    Int.negSucc 53166996040090, Int.ofNat 9505144450077, Int.ofNat 36676952685538, Int.negSucc 43668153461999, Int.ofNat 10436549724890, Int.ofNat 25701130254407, Int.negSucc 31359213375250, Int.ofNat 7705483278362,
    Int.ofNat 18047289322078, Int.negSucc 21357525772807, Int.ofNat 3563387559125, Int.ofNat 13220834194136, Int.negSucc 13093235414654, Int.ofNat 589204681290, Int.ofNat 9324549491793, Int.negSucc 7845762320557,
    Int.negSucc 1185154415467, Int.ofNat 7039810479818, Int.negSucc 4010483354262, Int.negSucc 2621982744818, Int.ofNat 4470853554208, Int.negSucc 994044064401, Int.negSucc 2253743369042, Int.ofNat 2108177510653,
    Int.negSucc 117569683874, Int.negSucc 1286238617064, Int.ofNat 1114343356886, Int.ofNat 27976962700, Int.negSucc 771271366992, Int.ofNat 479427667495, Int.negSucc 236491695532, Int.negSucc 71311988232,
    Int.ofNat 296344576612, Int.negSucc 132454736336, Int.ofNat 173457934978, Int.negSucc 41111065898, Int.ofNat 41033120738, Int.negSucc 6334532065, Int.ofNat 5429101877, Int.negSucc 576268091
]
]

private def bx_LHB_3_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 129510437438298216, Int.negSucc 272175714190184575, Int.ofNat 304928909925137122, Int.negSucc 337395114074441422, Int.ofNat 339575957768961284, Int.negSucc 281031209356325775, Int.ofNat 146435342290068060, Int.ofNat 50777271297709825,
    Int.negSucc 266955775497108970, Int.ofNat 443411918091722563, Int.negSucc 531815597676865804, Int.ofNat 515769087057396898, Int.negSucc 416205256123245560, Int.ofNat 278339258115311564, Int.negSucc 148995189856375429, Int.ofNat 57646236104599881,
    Int.negSucc 10134510634842456, Int.negSucc 4974252589536490, Int.ofNat 4434541230359459, Int.negSucc 789851090557822, Int.negSucc 790827536726614, Int.ofNat 411477710980372, Int.ofNat 251221787916085, Int.negSucc 307953439983324,
    Int.negSucc 39252047461543, Int.ofNat 269644148027139, Int.negSucc 188797515837269, Int.negSucc 24689044278109, Int.ofNat 134687050606504, Int.negSucc 84178378912914, Int.negSucc 17293557812129, Int.ofNat 52094680131177,
    Int.negSucc 7840954073427, Int.negSucc 44441062771906, Int.ofNat 39847625334040, Int.ofNat 15037102551971, Int.negSucc 59611454162479, Int.ofNat 48111879439270, Int.ofNat 8294604643919, Int.negSucc 54618667728505,
    Int.ofNat 48586883627269, Int.negSucc 1068411340509, Int.negSucc 41070141671030, Int.ofNat 40781665275375, Int.negSucc 4262284686704, Int.negSucc 28998936563165, Int.ofNat 29505067770625, Int.negSucc 3477188691120,
    Int.negSucc 20206771199235, Int.ofNat 19933540199760, Int.negSucc 758723673563, Int.negSucc 14382433402959, Int.ofNat 11838545277097, Int.ofNat 1125061241172, Int.negSucc 9703282250142, Int.ofNat 6889887580756,
    Int.ofNat 2176747076241, Int.negSucc 6924174475473, Int.ofNat 3286856112940, Int.ofNat 2822037558461, Int.negSucc 4323499213479, Int.ofNat 874243114713, Int.ofNat 2476448604752, Int.negSucc 2222492102538,
    Int.negSucc 222888996764, Int.ofNat 1496133143685, Int.negSucc 844616764984, Int.negSucc 158246421260, Int.ofNat 571770914993, Int.negSucc 665395140848, Int.ofNat 138632377381, Int.ofNat 177020058165,
    Int.negSucc 155811904033, Int.ofNat 259051536835, Int.negSucc 77598473857, Int.ofNat 85183156402, Int.negSucc 15688864871, Int.ofNat 14247582427, Int.negSucc 1766820792, Int.ofNat 1419845329
],
  [
    Int.negSucc 154499924416209986, Int.ofNat 305030701275882256, Int.negSucc 288761465783892702, Int.ofNat 248577421757390832, Int.negSucc 170487896927725806, Int.ofNat 46416928370219921, Int.ofNat 116805096269032883, Int.negSucc 293267352119211550,
    Int.ofNat 443411918091722563, Int.negSucc 528698305167884292, Int.ofNat 528586063099421739, Int.negSucc 450222131191988155, Int.ofNat 324917750152095870, Int.negSucc 193437716447707628, Int.ofNat 88651715723781640, Int.negSucc 24842653475531837,
    Int.negSucc 2148174636876242, Int.ofNat 6597032335382045, Int.negSucc 2930107089720530, Int.negSucc 297615425705537, Int.ofNat 906277598084088, Int.negSucc 160882535777095, Int.negSucc 367611403406239, Int.ofNat 233404699217331,
    Int.ofNat 139875420024581, Int.negSucc 283671869076442, Int.ofNat 134972523758406, Int.ofNat 72782559146769, Int.negSucc 138532443795161, Int.ofNat 59813842939469, Int.ofNat 35132184439661, Int.negSucc 48674245018821,
    Int.negSucc 5533335495438, Int.ofNat 49644638255063, Int.negSucc 31459609549215, Int.negSucc 26998783635336, Int.ofNat 62688803754730, Int.negSucc 39713512005730, Int.negSucc 19511150493927, Int.ofNat 58240674621580,
    Int.negSucc 42456944762491, Int.negSucc 7988909266663, Int.ofNat 44648395850469, Int.negSucc 36820180069566, Int.negSucc 2250832427571, Int.ofNat 31704215135710, Int.negSucc 26920648527937, Int.negSucc 756106333528,
    Int.ofNat 21949077470558, Int.negSucc 18182334340044, Int.negSucc 1927168217310, Int.ofNat 15196876382475, Int.negSucc 10707467007864, Int.negSucc 2662391926594, Int.ofNat 10178597838397, Int.negSucc 6117758054901,
    Int.negSucc 3158591852071, Int.ofNat 7195615256899, Int.negSucc 2666178246133, Int.negSucc 3653895331451, Int.ofNat 4211147628375, Int.negSucc 102247629223, Int.negSucc 2653322106752, Int.ofNat 1765404481888,
    Int.ofNat 347258471903, Int.negSucc 1362758957768, Int.ofNat 913812500529, Int.ofNat 197097879712, Int.negSucc 830935922237, Int.ofNat 429208706613, Int.negSucc 140215672788, Int.negSucc 104488808673,
    Int.ofNat 305459185353, Int.negSucc 123883401522, Int.ofNat 154661353309, Int.negSucc 34507374273, Int.ofNat 33566218214, Int.negSucc 4888085927, Int.ofNat 4113436534, Int.negSucc 409713095
],
  [
    Int.ofNat 51320261468885341, Int.negSucc 90030266753439148, Int.ofNat 50889152091925714, Int.ofNat 17425592494059263, Int.negSucc 115285152352173264, Int.ofNat 236096178397839866, Int.negSucc 363091078444079148, Int.ofNat 470700327926882270,
    Int.negSucc 531815597676865804, Int.ofNat 528586063099421739, Int.negSucc 461187041098559281, Int.ofNat 349131376464130279, Int.negSucc 223616945065035165, Int.ofNat 114770465049555558, Int.negSucc 40612649374262420, Int.ofNat 3166301888205151,
    Int.ofNat 7550312633796602, Int.negSucc 5388216829277583, Int.ofNat 987217349815667, Int.ofNat 1027383761560154, Int.negSucc 729297736258815, Int.negSucc 134474718229767, Int.ofNat 412521111322896, Int.negSucc 109371639510394,
    Int.negSucc 233155760571708, Int.ofNat 267879105371316, Int.negSucc 65409444529234, Int.negSucc 115857366795965, Int.ofNat 130518534682729, Int.negSucc 30282459805555, Int.negSucc 49839984199616, Int.ofNat 40288561440341,
    Int.ofNat 19811231847352, Int.negSucc 51511864786573, Int.ofNat 19559660715993, Int.ofNat 39246694544414, Int.negSucc 62790136255077, Int.ofNat 28117295973381, Int.ofNat 31494280424071, Int.negSucc 59913851021251,
    Int.ofNat 33685227252414, Int.ofNat 18052273184287, Int.negSucc 47248271128795, Int.ofNat 30965547728809, Int.ofNat 9754068878011, Int.negSucc 33932899783238, Int.ofNat 23154135309252, Int.ofNat 5880843946889,
    Int.negSucc 23474188950456, Int.ofNat 15548107318315, Int.ofNat 5249534256490, Int.negSucc 15931897895409, Int.ofNat 8747518069758, Int.ofNat 4671751498085, Int.negSucc 10279176604860, Int.ofNat 4707438358679,
    Int.ofNat 4316396358495, Int.negSucc 6846424958746, Int.ofNat 1603311366472, Int.ofNat 3871121166437, Int.negSucc 3790752058145, Int.negSucc 138547501944, Int.ofNat 2747559395075, Int.negSucc 1793837734158,
    Int.negSucc 662786980466, Int.ofNat 1574579086110, Int.negSucc 631909014419, Int.negSucc 392615612378, Int.ofNat 602491465613, Int.negSucc 575301195267, Int.ofNat 70014125416, Int.ofNat 233514054268,
    Int.negSucc 158236228139, Int.ofNat 240460023295, Int.negSucc 66728416489, Int.ofNat 70651740191, Int.negSucc 12181317567, Int.ofNat 10805049504, Int.negSucc 1250085465, Int.ofNat 986707069
],
  [
    Int.ofNat 100106059187841312, Int.negSucc 212483007182567420, Int.ofNat 248517830453599357, Int.negSucc 305336926389605764, Int.ofNat 376188567831725700, Int.negSucc 449194923813591845, Int.ofNat 507812012150770223, Int.negSucc 534302379594621060,
    Int.ofNat 515769087057396898, Int.negSucc 450222131191988155, Int.ofNat 349131376464130279, Int.negSucc 234249316616057140, Int.ofNat 129616990639950270, Int.negSucc 52665181300959363, Int.ofNat 8934456322817064, Int.ofNat 7265987863174178,
    Int.negSucc 7494748835302952, Int.ofNat 2736388050687378, Int.ofNat 634115460744879, Int.negSucc 1201044418376317, Int.ofNat 325348358189126, Int.ofNat 382840724976101, Int.negSucc 356200913079251, Int.negSucc 47324375519453,
    Int.ofNat 297063230391961, Int.negSucc 216573342659452, Int.negSucc 12618427075163, Int.ofNat 145348477373422, Int.negSucc 107969977012872, Int.negSucc 2378749778581, Int.ofNat 58655858188294, Int.negSucc 26206110810121,
    Int.negSucc 34220968691349, Int.ofNat 49568404578893, Int.negSucc 4765915628336, Int.negSucc 50527297055642, Int.ofNat 59597304151665, Int.negSucc 14231237227582, Int.negSucc 42677241808304, Int.ofNat 58802455859616,
    Int.negSucc 22965413711106, Int.negSucc 27728786920617, Int.ofNat 47722985027736, Int.negSucc 23563821928448, Int.negSucc 17000479589400, Int.ofNat 34682007675986, Int.negSucc 18265486847475, Int.negSucc 10677026388785,
    Int.ofNat 23963090672938, Int.negSucc 12320350012095, Int.negSucc 8223169260055, Int.ofNat 15882755561547, Int.negSucc 6745226739884, Int.negSucc 6252334318032, Int.ofNat 10185206516285, Int.negSucc 3464017516109,
    Int.negSucc 5221781730183, Int.ofNat 6719635433737, Int.negSucc 818325465929, Int.negSucc 4568143369522, Int.ofNat 3542869516978, Int.ofNat 969606707369, Int.negSucc 2920304402270, Int.ofNat 1224079660374,
    Int.ofNat 873573600070, Int.negSucc 1358008501453, Int.ofNat 615752697728, Int.ofNat 381336757329, Int.negSucc 857801449133, Int.ofNat 352038077599, Int.negSucc 24670637140, Int.negSucc 136636745794,
    Int.ofNat 306423903273, Int.negSucc 111348084858, Int.ofNat 131714288025, Int.negSucc 27234427750, Int.ofNat 25691653650, Int.negSucc 3468445395, Int.ofNat 2854674683, Int.negSucc 261400681
],
  [
    Int.negSucc 217339564904497274, Int.ofNat 441332566103644914, Int.negSucc 459807403546785177, Int.ofNat 485551629547189190, Int.negSucc 510894645268134987, Int.ofNat 525667755899737816, Int.negSucc 519121414042632707, Int.ofNat 483204302780152760,
    Int.negSucc 416205256123245560, Int.ofNat 324917750152095870, Int.negSucc 223616945065035165, Int.ofNat 129616990639950270, Int.negSucc 57164821026195536, Int.ofNat 12654474473519768, Int.ofNat 6476126397556790, Int.negSucc 8881781894416193,
    Int.ofNat 4436212762711927, Int.negSucc 128363461246633, Int.negSucc 1418991381278813, Int.ofNat 848623860080508, Int.ofNat 141839092585015, Int.negSucc 491476717465584, Int.ofNat 197438561075119, Int.ofNat 203059037801924,
    Int.negSucc 310728203844208, Int.ofNat 131619176085781, Int.ofNat 87711325484674, Int.negSucc 154704294548365, Int.ofNat 72482838301585, Int.ofNat 32920443201783, Int.negSucc 58576683244515, Int.ofNat 7332268031435,
    Int.ofNat 45858721512326, Int.negSucc 41693513765568, Int.negSucc 12824242754003, Int.ofNat 59475135046700, Int.negSucc 51699673529837, Int.negSucc 2288650122825, Int.ofNat 52635612633524, Int.negSucc 54354104634862,
    Int.ofNat 9889135487849, Int.ofNat 37017453333732, Int.negSucc 46157446964179, Int.ofNat 14408382361634, Int.ofNat 24315526279120, Int.negSucc 34242123779657, Int.ofNat 12307409772024, Int.ofNat 15764128047412,
    Int.negSucc 23850783947465, Int.ofNat 8322620394581, Int.ofNat 11454217482692, Int.negSucc 15613125979294, Int.ofNat 4065095210616, Int.ofNat 8185615004083, Int.negSucc 9711186145209, Int.ofNat 1626040709385,
    Int.ofNat 6316756759358, Int.negSucc 5996635153364, Int.negSucc 537474268628, Int.ofNat 4684225315793, Int.negSucc 2775497877382, Int.negSucc 1304037880825, Int.ofNat 2792707822221, Int.negSucc 1131414590892,
    Int.negSucc 1106583383280, Int.ofNat 1530947856483, Int.negSucc 342018137955, Int.negSucc 634542412609, Int.ofNat 597751973303, Int.negSucc 442483239732, Int.negSucc 6777632545, Int.ofNat 284810391515,
    Int.negSucc 154372682718, Int.ofNat 214133916888, Int.negSucc 54225035027, Int.ofNat 55101753816, Int.negSucc 8741504332, Int.ofNat 7542623937, Int.negSucc 797809929, Int.ofNat 616400643
],
  [
    Int.ofNat 256842545366614941, Int.negSucc 514022292036054957, Int.ofNat 513832211114865008, Int.negSucc 509685893275005002, Int.ofNat 496536946889371580, Int.negSucc 468939168872386374, Int.ofNat 422885105911600110, Int.negSucc 357874680304243093,
    Int.ofNat 278339258115311564, Int.negSucc 193437716447707628, Int.ofNat 114770465049555558, Int.negSucc 52665181300959363, Int.ofNat 12654474473519768, Int.ofNat 6080308628658168, Int.negSucc 9525191992556617, Int.ofNat 5634056955298287,
    Int.negSucc 929685010425781, Int.negSucc 1396697227423732, Int.ofNat 1285440341629640, Int.negSucc 215256750672847, Int.negSucc 478711988338528, Int.ofNat 414611849827589, Int.ofNat 22636771612117, Int.negSucc 312454861564319,
    Int.ofNat 261343299533889, Int.negSucc 25322368581589, Int.negSucc 144767721214000, Int.ofNat 138580260847605, Int.negSucc 27559375119951, Int.negSucc 56610275935588, Int.ofNat 48420588120154, Int.ofNat 14220497482849,
    Int.negSucc 52605636865226, Int.ofNat 28229144845682, Int.ofNat 30940666305405, Int.negSucc 63856016178785, Int.ofNat 39009375761822, Int.ofNat 19607233960535, Int.negSucc 59118964285789, Int.ofNat 45649693660947,
    Int.ofNat 4446053679471, Int.negSucc 44132664711455, Int.ofNat 41263250464279, Int.negSucc 3896945674504, Int.negSucc 30268799446116, Int.ofNat 31479843274093, Int.negSucc 5220377675196, Int.negSucc 19908905636315,
    Int.ofNat 22102713759731, Int.negSucc 3674227212873, Int.negSucc 13967748389785, Int.ofNat 14144138556353, Int.negSucc 1253209589874, Int.negSucc 9371492360860, Int.ofNat 8727523339686, Int.ofNat 32988208522,
    Int.negSucc 6855212272201, Int.ofNat 5276639427845, Int.ofNat 1391507734586, Int.negSucc 5023334611980, Int.ofNat 2345216877654, Int.ofNat 2064991435160, Int.negSucc 2886893442928, Int.ofNat 481357525993,
    Int.ofNat 1372766558953, Int.negSucc 1216857994624, Int.ofNat 222027194256, Int.ofNat 549653792181, Int.negSucc 823908653919, Int.ofNat 246902493973, Int.ofNat 100008271073, Int.negSucc 161582388076,
    Int.ofNat 294644490835, Int.negSucc 94885457840, Int.ofNat 105925288608, Int.negSucc 19957062839, Int.ofNat 18182317353, Int.negSucc 2230467046, Int.ofNat 1789101869, Int.negSucc 146921295
],
  [
    Int.negSucc 223467286808743133, Int.ofNat 443245131064901558, Int.negSucc 431620811599960470, Int.ofNat 410605484570050999, Int.negSucc 378467790959624448, Int.ofNat 334172969357531997, Int.negSucc 278481688811655598, Int.ofNat 214762014015616887,
    Int.negSucc 148995189856375429, Int.ofNat 88651715723781640, Int.negSucc 40612649374262420, Int.ofNat 8934456322817064, Int.ofNat 6476126397556790, Int.negSucc 9525191992556617, Int.ofNat 6061749843722615, Int.negSucc 1432342509902802,
    Int.negSucc 1276275010749714, Int.ofNat 1565555925619278, Int.negSucc 565728814736507, Int.negSucc 358427734108239, Int.ofNat 551253682910299, Int.negSucc 181117961305660, Int.negSucc 232191768383735, Int.ofNat 337980118801187,
    Int.negSucc 155198103478562, Int.negSucc 79558554703121, Int.ofNat 169662640199271, Int.negSucc 98270646429008, Int.negSucc 18141339490611, Int.ofNat 66980426723210, Int.negSucc 27883348096525, Int.negSucc 35033568252756,
    Int.ofNat 51549734503477, Int.negSucc 8781333728653, Int.negSucc 48033274910417, Int.ofNat 62472084273370, Int.negSucc 21560166535082, Int.negSucc 36766175004419, Int.ofNat 61544875162612, Int.negSucc 33165765313108,
    Int.negSucc 19290130983181, Int.ofNat 48691198655745, Int.negSucc 33703533928933, Int.negSucc 7217586215927, Int.ofNat 34767759377569, Int.negSucc 27005913045835, Int.negSucc 2215497528743, Int.ofNat 23321578869838,
    Int.negSucc 19453891874449, Int.negSucc 1247094053249, Int.ofNat 16086992582691, Int.negSucc 12372165108729, Int.negSucc 1813812518687, Int.ofNat 10633719307560, Int.negSucc 7447144526654, Int.negSucc 2057151344333,
    Int.ofNat 7534032935272, Int.negSucc 4115804274623, Int.negSucc 2846089139624, Int.ofNat 4894364618503, Int.negSucc 1239693900501, Int.negSucc 2419077785212, Int.ofNat 2460655550944, Int.negSucc 252437130186,
    Int.negSucc 1451533410905, Int.ofNat 1300799983544, Int.ofNat 5931153385, Int.negSucc 837485189121, Int.ofNat 539873048646, Int.negSucc 268411935023, Int.negSucc 82639110640, Int.ofNat 320448009218,
    Int.negSucc 142330181425, Int.ofNat 180526387724, Int.negSucc 41061938607, Int.ofNat 39892972131, Int.negSucc 5709323472, Int.ofNat 4774938206, Int.negSucc 450552304, Int.ofNat 339673211
],
  [
    Int.ofNat 152191101263427676, Int.negSucc 299629623790693795, Int.ofNat 285354685650911096, Int.negSucc 261638463620103565, Int.ofNat 229023143645555072, Int.negSucc 188978082858073594, Int.ofNat 144259543447131522, Int.negSucc 98901682393682755,
    Int.ofNat 57646236104599881, Int.negSucc 24842653475531837, Int.ofNat 3166301888205151, Int.ofNat 7265987863174178, Int.negSucc 8881781894416193, Int.ofNat 5634056955298287, Int.negSucc 1432342509902802, Int.negSucc 1214766242209219,
    Int.ofNat 1693476120656038, Int.negSucc 811541536589326, Int.negSucc 210991393713984, Int.ofNat 607782984435325, Int.negSucc 354595147376723, Int.negSucc 107685117701767, Int.ofNat 352971913498293, Int.negSucc 265589152491605,
    Int.ofNat 17779073323042, Int.ofNat 156599647877997, Int.negSucc 154843462912555, Int.ofNat 41200419526925, Int.ofNat 55066161456157, Int.negSucc 61313314572926, Int.ofNat 814057131370, Int.ofNat 50093502528011,
    Int.negSucc 41120284260931, Int.negSucc 14018192481424, Int.ofNat 60280309012121, Int.negSucc 53266772828651, Int.ofNat 416719376015, Int.ofNat 51052384873176, Int.negSucc 57792497557411, Int.ofNat 16631999147072,
    Int.ofNat 33095991068570, Int.negSucc 49054314497809, Int.ofNat 22626988840388, Int.ofNat 18396033541566, Int.negSucc 36565085255632, Int.ofNat 19973941125463, Int.ofNat 10096685081748, Int.negSucc 25043746505249,
    Int.ofNat 14936850823830, Int.ofNat 6480311203452, Int.negSucc 17082768285319, Int.ofNat 9230192057935, Int.ofNat 4940682368357, Int.negSucc 10859542325229, Int.ofNat 5437297615121, Int.ofNat 3846378835195,
    Int.negSucc 7369875504774, Int.ofNat 2727135760326, Int.ofNat 3566376088099, Int.negSucc 4642156080663, Int.ofNat 638746983454, Int.ofNat 2914251965000, Int.negSucc 2397652004697, Int.negSucc 388017798862,
    Int.ofNat 1712537177582, Int.negSucc 902942550008, Int.negSucc 231548448429, Int.ofNat 661223740445, Int.negSucc 706746513370, Int.ofNat 120595679045, Int.ofNat 217780259922, Int.negSucc 173352458372,
    Int.ofNat 267437508878, Int.negSucc 75464150998, Int.ofNat 79318966739, Int.negSucc 13357908013, Int.ofNat 11713205841, Int.negSucc 1274326834, Int.ofNat 993028665, Int.negSucc 70840130
]
]

private def bx_LHB_3_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 80813422936494300, Int.ofNat 157832377925737696, Int.negSucc 146687110320533746, Int.ofNat 128947774543270879, Int.negSucc 105991363102012057, Int.ofNat 79882168762261348, Int.negSucc 53290687650678501, Int.ofNat 29162069710191943,
    Int.negSucc 10134510634842456, Int.negSucc 2148174636876242, Int.ofNat 7550312633796602, Int.negSucc 7494748835302952, Int.ofNat 4436212762711927, Int.negSucc 929685010425781, Int.negSucc 1276275010749714, Int.ofNat 1693476120656038,
    Int.negSucc 898251849231064, Int.negSucc 114856587060153, Int.ofNat 617041619450703, Int.negSucc 471799118578823, Int.ofNat 14652606307479, Int.ofNat 324287082176494, Int.negSucc 339853610285898, Int.ofNat 119376092599936,
    Int.ofNat 108669896752439, Int.negSucc 183132076444480, Int.ofNat 103086162304422, Int.ofNat 18345811553610, Int.negSucc 73059411329817, Int.ofNat 38918993451768, Int.ofNat 27820060453943, Int.negSucc 55324378603869,
    Int.ofNat 21497377467804, Int.ofNat 37309845031825, Int.negSucc 65348825063606, Int.ofNat 36816260143610, Int.ofNat 21906149174012, Int.negSucc 60364506193646, Int.ofNat 47957880797045, Int.ofNat 1791345696884,
    Int.negSucc 43922498600012, Int.ofNat 44861075889337, Int.negSucc 9614123914870, Int.negSucc 27865984156399, Int.ofNat 35305682417534, Int.negSucc 11451989600042, Int.negSucc 16895178277888, Int.ofNat 24866312617312,
    Int.negSucc 9602623840480, Int.negSucc 11049018270336, Int.ofNat 16911956839036, Int.negSucc 5894679622353, Int.negSucc 7608928206138, Int.ofNat 10774270792493, Int.negSucc 3362166426536, Int.negSucc 5550016740668,
    Int.ofNat 7234235683075, Int.negSucc 1237843329130, Int.negSucc 4751940477811, Int.ofNat 4150052134271, Int.ofNat 649408110914, Int.negSucc 3165733274102, Int.ofNat 1661719317751, Int.ofNat 726179341784,
    Int.negSucc 1572218899455, Int.ofNat 852164839080, Int.ofNat 361423492124, Int.negSucc 943872815600, Int.ofNat 420616858631, Int.negSucc 67427853873, Int.negSucc 145627997230, Int.ofNat 330938977307,
    Int.negSucc 121936784056, Int.ofNat 141871892764, Int.negSucc 28472835300, Int.ofNat 26371819952, Int.negSucc 3324406134, Int.ofNat 2686592003, Int.negSucc 219112553, Int.ofNat 160730447
],
  [
    Int.ofNat 31392395728445820, Int.negSucc 60593854951416127, Int.ofNat 54277858591176558, Int.negSucc 44594478454654558, Int.ofNat 32760720521516949, Int.negSucc 20335921413806213, Int.ofNat 9005945974946441, Int.negSucc 258992071771797,
    Int.negSucc 4974252589536490, Int.ofNat 6597032335382045, Int.negSucc 5388216829277583, Int.ofNat 2736388050687378, Int.negSucc 128363461246633, Int.negSucc 1396697227423732, Int.ofNat 1565555925619278, Int.negSucc 811541536589326,
    Int.negSucc 114856587060153, Int.ofNat 614617022169984, Int.negSucc 528273643952801, Int.ofNat 100508025998926, Int.ofNat 282273813227530, Int.negSucc 377785092249102, Int.ofNat 203945739260797, Int.ofNat 46427200230716,
    Int.negSucc 183893039373235, Int.ofNat 153026057831266, Int.negSucc 30857070298345, Int.negSucc 63182142626698, Int.ofNat 66822265397962, Int.negSucc 5655674968092, Int.negSucc 49449074631636, Int.ofNat 46830182277101,
    Int.ofNat 5196827556916, Int.negSucc 56125442193623, Int.ofNat 60048033770608, Int.negSucc 13378784605739, Int.negSucc 42774732329431, Int.ofNat 62317998548001, Int.negSucc 31621612550872, Int.negSucc 21062515477360,
    Int.ofNat 50323883145551, Int.negSucc 35665680474339, Int.negSucc 5078557843701, Int.ofNat 35110380083856, Int.negSucc 30596359962411, Int.ofNat 1413635100423, Int.ofNat 22729138026914, Int.negSucc 22561174781876,
    Int.ofNat 2965073861281, Int.ofNat 15138133466151, Int.negSucc 15433379917965, Int.ofNat 1537365377096, Int.ofNat 10069590188310, Int.negSucc 9577501033273, Int.ofNat 600471679369, Int.ofNat 6928968539809,
    Int.negSucc 6137825958620, Int.negSucc 637404916413, Int.ofNat 5052692078003, Int.negSucc 3177383582025, Int.negSucc 1312129125444, Int.ofNat 3179776215974, Int.negSucc 1393287458662, Int.negSucc 1209335441328,
    Int.ofNat 1744033551906, Int.negSucc 426969038234, Int.negSucc 666951516231, Int.ofNat 675359469760, Int.negSucc 500524169434, Int.negSucc 10707475936, Int.ofNat 308835535620, Int.negSucc 168013593432,
    Int.ofNat 225422601202, Int.negSucc 54978901956, Int.ofNat 54345978023, Int.negSucc 7992909791, Int.ofNat 6726842062, Int.negSucc 629071024, Int.ofNat 474903218, Int.negSucc 28162370
],
  [
    Int.negSucc 7055456884322754, Int.ofNat 13214519208581297, Int.negSucc 10692410098060412, Int.ofNat 7017325481866424, Int.negSucc 2892495678406594, Int.negSucc 884064696078378, Int.ofNat 3593945485085679, Int.negSucc 4789841089266604,
    Int.ofNat 4434541230359459, Int.negSucc 2930107089720530, Int.ofNat 987217349815667, Int.ofNat 634115460744879, Int.negSucc 1418991381278813, Int.ofNat 1285440341629640, Int.negSucc 565728814736507, Int.negSucc 210991393713984,
    Int.ofNat 617041619450703, Int.negSucc 528273643952801, Int.ofNat 131494234178037, Int.ofNat 253427553635158, Int.negSucc 391896544203345, Int.ofNat 260878641346281, Int.negSucc 12053202460583, Int.negSucc 167287352477391,
    Int.ofNat 184177420886162, Int.negSucc 79067617473555, Int.negSucc 38280737995016, Int.ofNat 79847615510545, Int.negSucc 38132627394235, Int.negSucc 29240067944893, Int.ofNat 57562046226219, Int.negSucc 25357270952082,
    Int.negSucc 33197798032268, Int.ofNat 65566527020696, Int.negSucc 43975496269664, Int.negSucc 13126226247837, Int.ofNat 57651852329945, Int.negSucc 55240099808903, Int.ofNat 10656071890962, Int.ofNat 37511177154300,
    Int.negSucc 50128843723728, Int.ofNat 21889332064524, Int.ofNat 19033329168209, Int.negSucc 37954417552169, Int.ofNat 22286485492117, Int.ofNat 8693198529259, Int.negSucc 25755434103955, Int.ofNat 17717608557402,
    Int.ofNat 3749214497362, Int.negSucc 17432155295789, Int.ofNat 12287695688757, Int.ofNat 2606310413071, Int.negSucc 11242634532605, Int.ofNat 7737006365097, Int.ofNat 1834314735360, Int.negSucc 7632763283319,
    Int.ofNat 4937300883864, Int.ofNat 2099679594073, Int.negSucc 5496416983249, Int.ofNat 2316120601074, Int.ofNat 2450603387014, Int.negSucc 3188351170244, Int.ofNat 458253218168, Int.ofNat 1572758027175,
    Int.negSucc 1364402823633, Int.ofNat 221599513567, Int.ofNat 645356592668, Int.negSucc 901644981338, Int.ofNat 249100122207, Int.ofNat 131979609691, Int.negSucc 183830911478, Int.ofNat 310966866250,
    Int.negSucc 95248037458, Int.ofNat 102032131202, Int.negSucc 17678756019, Int.ofNat 15578149134, Int.negSucc 1677231673, Int.ofNat 1306293816, Int.negSucc 88145282, Int.ofNat 62752326
],
  [
    Int.negSucc 364425153262250, Int.ofNat 939211119115632, Int.negSucc 1496884949257293, Int.ofNat 2205008063268350, Int.negSucc 2795535279234663, Int.ofNat 3015266774765970, Int.negSucc 2711383204618238, Int.ofNat 1902539844646493,
    Int.negSucc 789851090557822, Int.negSucc 297615425705537, Int.ofNat 1027383761560154, Int.negSucc 1201044418376317, Int.ofNat 848623860080508, Int.negSucc 215256750672847, Int.negSucc 358427734108239, Int.ofNat 607782984435325,
    Int.negSucc 471799118578823, Int.ofNat 100508025998926, Int.ofNat 253427553635158, Int.negSucc 395335869309752, Int.ofNat 288979792167542, Int.negSucc 52205085041021, Int.negSucc 146371892049481, Int.ofNat 199998992415126,
    Int.negSucc 117728238120358, Int.negSucc 7143816563182, Int.ofNat 79161167921416, Int.negSucc 63083402226177, Int.negSucc 3305531109104, Int.ofNat 53741019003225, Int.negSucc 47119396435950, Int.negSucc 5869082131053,
    Int.ofNat 56341463916604, Int.negSucc 62004186686748, Int.ofNat 18387164393149, Int.ofNat 38886708959773, Int.negSucc 63831669109964, Int.ofNat 39455186442550, Int.ofNat 12313202852750, Int.negSucc 49117091914910,
    Int.ofNat 43294052855152, Int.negSucc 5301799692513, Int.negSucc 30725879107998, Int.ofNat 36472166452004, Int.negSucc 11513244292736, Int.negSucc 17803132738005, Int.ofNat 26260428907492, Int.negSucc 11261522126052,
    Int.negSucc 10216087583665, Int.ofNat 18274718393602, Int.negSucc 8219532262775, Int.negSucc 6767457053972, Int.ofNat 11845600325549, Int.negSucc 5136272980002, Int.negSucc 4522784870102, Int.ofNat 7944491279320,
    Int.negSucc 3009540748029, Int.negSucc 3932263190238, Int.ofNat 5119863425003, Int.negSucc 752868892792, Int.negSucc 2963470656840, Int.ofNat 2591869608774, Int.negSucc 11029949733, Int.negSucc 1730094310414,
    Int.ofNat 1364020219953, Int.ofNat 129579723203, Int.negSucc 973290923932, Int.ofNat 568902507546, Int.negSucc 226917660044, Int.negSucc 123646006463, Int.ofNat 354860830164, Int.negSucc 145555963398,
    Int.ofNat 173188917440, Int.negSucc 35852229820, Int.ofNat 33316631033, Int.negSucc 4152543949, Int.ofNat 3346665802, Int.negSucc 257596284, Int.ofNat 187932104, Int.negSucc 8661178
],
  [
    Int.ofNat 693559061873956, Int.negSucc 1378139003341741, Int.ofNat 1332660871390412, Int.negSucc 1207459941323588, Int.ofNat 956233201207100, Int.negSucc 564286812535961, Int.ofNat 70310206374001, Int.ofNat 425746077468810,
    Int.negSucc 790827536726614, Int.ofNat 906277598084088, Int.negSucc 729297736258815, Int.ofNat 325348358189126, Int.ofNat 141839092585015, Int.negSucc 478711988338528, Int.ofNat 551253682910299, Int.negSucc 354595147376723,
    Int.ofNat 14652606307479, Int.ofNat 282273813227530, Int.negSucc 391896544203345, Int.ofNat 288979792167542, Int.negSucc 65922299148051, Int.negSucc 133010977707215, Int.ofNat 205759409887907, Int.negSucc 143625203579420,
    Int.ofNat 20189363778334, Int.ofNat 70568331118193, Int.negSucc 79159665979513, Int.ofNat 21815493970548, Int.ofNat 41141087011430, Int.negSucc 57945703848688, Int.ofNat 19808982174510, Int.ofNat 38054224102709,
    Int.negSucc 66528016362212, Int.ofNat 43714051537495, Int.ofNat 12404710121039, Int.negSucc 57759307292385, Int.ofNat 57951882112522, Int.negSucc 16138679071292, Int.negSucc 33630067287768, Int.ofNat 52604411770855,
    Int.negSucc 29316579918089, Int.negSucc 12412587625716, Int.ofNat 37931075757395, Int.negSucc 29465113796588, Int.negSucc 1150575521750, Int.ofNat 24642082769355, Int.negSucc 23053464503366, Int.ofNat 2971782741827,
    Int.ofNat 15440643036392, Int.negSucc 16657980783607, Int.ofNat 2771669018678, Int.ofNat 10081555887153, Int.negSucc 10646624967116, Int.ofNat 1869094691184, Int.ofNat 6436805863640, Int.negSucc 7110006222967,
    Int.ofNat 907687760264, Int.ofNat 4809480985084, Int.negSucc 4454891265120, Int.negSucc 286986984604, Int.ofNat 3509770579177, Int.negSucc 2268738490981, Int.negSucc 866219595776, Int.ofNat 1987455697399,
    Int.negSucc 812312094903, Int.negSucc 461614513107, Int.ofNat 771828303313, Int.negSucc 689986891578, Int.ofNat 55593919763, Int.ofNat 292179483806, Int.negSucc 189777899789, Int.ofNat 262350438901,
    Int.negSucc 66298441097, Int.ofNat 65627015562, Int.negSucc 9539647484, Int.ofNat 7985757942, Int.negSucc 703494757, Int.ofNat 526866021, Int.negSucc 27507243, Int.ofNat 18961776
],
  [
    Int.ofNat 64958059249935, Int.negSucc 149933928034370, Int.ofNat 209905670924232, Int.negSucc 304509737953729, Int.ofNat 420330364703468, Int.negSucc 528425204566423, Int.ofNat 588726428731001, Int.negSucc 557853707069552,
    Int.ofNat 411477710980372, Int.negSucc 160882535777095, Int.negSucc 134474718229767, Int.ofNat 382840724976101, Int.negSucc 491476717465584, Int.ofNat 414611849827589, Int.negSucc 181117961305660, Int.negSucc 107685117701767,
    Int.ofNat 324287082176494, Int.negSucc 377785092249102, Int.ofNat 260878641346281, Int.negSucc 52205085041021, Int.negSucc 133010977707215, Int.ofNat 206539399755129, Int.negSucc 156021188296940, Int.ofNat 38633734928541,
    Int.ofNat 60766374127653, Int.negSucc 86623040369460, Int.ofNat 41658985500151, Int.ofNat 26028266656002, Int.negSucc 60277815265702, Int.ofNat 39029222563969, Int.ofNat 16880555531648, Int.negSucc 61570371509583,
    Int.ofNat 59878856063345, Int.negSucc 14166170636292, Int.negSucc 41303046683251, Int.ofNat 64913664383478, Int.negSucc 40709097876024, Int.negSucc 10048569990039, Int.ofNat 48493776980196, Int.negSucc 46905047109947,
    Int.ofNat 10785553156867, Int.ofNat 27501934783332, Int.negSucc 38846129665556, Int.ofNat 18294654229145, Int.ofNat 13080935964510, Int.negSucc 27537750063168, Int.ofNat 16838559330306, Int.ofNat 5118949167462,
    Int.negSucc 18395155719263, Int.ofNat 13103708590454, Int.ofNat 2476282405528, Int.negSucc 12029533126833, Int.ofNat 8686961404023, Int.ofNat 1310304691981, Int.negSucc 7848377801269, Int.ofNat 5933902878092,
    Int.ofNat 1247418969131, Int.negSucc 5813869865812, Int.ofNat 3362460676835, Int.ofNat 1947016478155, Int.negSucc 3624054492299, Int.ofNat 1157118731740, Int.ofNat 1361935917486, Int.negSucc 1712980818074,
    Int.ofNat 598685779170, Int.ofNat 617007538039, Int.negSucc 1042494674984, Int.ofNat 355101199024, Int.ofNat 61954803304, Int.negSucc 194768273001, Int.ofNat 346338245905, Int.negSucc 110773017287,
    Int.ofNat 118543522068, Int.negSucc 20301875406, Int.ofNat 17737912758, Int.negSucc 1796236555, Int.ofNat 1383799507, Int.negSucc 82015111, Int.ofNat 57700247, Int.negSucc 1832637
],
  [
    Int.negSucc 152446463335110, Int.ofNat 301641597569875, Int.negSucc 290385132762859, Int.ofNat 265512915131065, Int.negSucc 219322998509544, Int.ofNat 142976656379674, Int.negSucc 32689552386948, Int.negSucc 106000075783076,
    Int.ofNat 251221787916085, Int.negSucc 367611403406239, Int.ofNat 412521111322896, Int.negSucc 356200913079251, Int.ofNat 197438561075119, Int.ofNat 22636771612117, Int.negSucc 232191768383735, Int.ofNat 352971913498293,
    Int.negSucc 339853610285898, Int.ofNat 203945739260797, Int.negSucc 12053202460583, Int.negSucc 146371892049481, Int.ofNat 205759409887907, Int.negSucc 156021188296940, Int.ofNat 45485820735255, Int.ofNat 54311266460425,
    Int.negSucc 89410314607417, Int.ofNat 54518124671091, Int.ofNat 11827928156438, Int.negSucc 57468684402893, Int.ofNat 50891803942405, Int.negSucc 2072400857503, Int.negSucc 50610733676977, Int.ofNat 67182105108053,
    Int.negSucc 35419009539115, Int.negSucc 20674432028521, Int.ofNat 61248137633251, Int.negSucc 57402938008049, Int.ofNat 14223912061303, Int.ofNat 34489979630886, Int.negSucc 53998120432980, Int.ofNat 32299983558293,
    Int.ofNat 9747085575882, Int.negSucc 37833693461591, Int.ofNat 33327435480302, Int.negSucc 4105384070276, Int.negSucc 23025132115809, Int.ofNat 26395640340060, Int.negSucc 8144971376339, Int.negSucc 12770941003724,
    Int.ofNat 18933975283951, Int.negSucc 7713078730125, Int.negSucc 7784292502582, Int.ofNat 12638894298298, Int.negSucc 5259382771056, Int.negSucc 4682643484497, Int.ofNat 8234871824905, Int.negSucc 3637065637904,
    Int.negSucc 3497727018699, Int.ofNat 5588706877396, Int.negSucc 1644915175063, Int.negSucc 2773712722771, Int.ofNat 3233306367932, Int.negSucc 552249989252, Int.negSucc 1838350088455, Int.ofNat 1733038984627,
    Int.negSucc 47784665553, Int.negSucc 991842044449, Int.ofNat 688494468172, Int.negSucc 343816159577, Int.negSucc 114218711303, Int.ofNat 378730966337, Int.negSucc 164579323075, Int.ofNat 194974534667,
    Int.negSucc 39911024715, Int.ofNat 36628141651, Int.negSucc 4288047270, Int.ofNat 3406606232, Int.negSucc 229828306, Int.ofNat 165202586, Int.negSucc 5919654, Int.ofNat 3943101
],
  [
    Int.negSucc 81529397670492, Int.ofNat 169237537927579, Int.negSucc 187509835902673, Int.ofNat 216612579903914, Int.negSucc 253619058429180, Int.ofNat 292761958372995, Int.negSucc 324188255865753, Int.ofNat 334439076739985,
    Int.negSucc 307953439983324, Int.ofNat 233404699217331, Int.negSucc 109371639510394, Int.negSucc 47324375519453, Int.ofNat 203059037801924, Int.negSucc 312454861564319, Int.ofNat 337980118801187, Int.negSucc 265589152491605,
    Int.ofNat 119376092599936, Int.ofNat 46427200230716, Int.negSucc 167287352477391, Int.ofNat 199998992415126, Int.negSucc 143625203579420, Int.ofNat 38633734928541, Int.ofNat 54311266460425, Int.negSucc 90397351051405,
    Int.ofNat 60955994154097, Int.ofNat 2466613262732, Int.negSucc 53099083716297, Int.ofNat 57858091370494, Int.negSucc 16752163908610, Int.negSucc 37972702526596, Int.ofNat 67667193239723, Int.negSucc 50789147927875,
    Int.negSucc 522513218048, Int.ofNat 50278594145284, Int.negSucc 65068550552357, Int.ofNat 35355579738254, Int.ofNat 15447685125547, Int.negSucc 50613021743397, Int.ofNat 47225884517116, Int.negSucc 10946212951101,
    Int.negSucc 27787969204069, Int.ofNat 40154805463753, Int.negSucc 21178919984391, Int.negSucc 10536891982818, Int.ofNat 28331448169678, Int.negSucc 20263004812760, Int.negSucc 1893283921069, Int.ofNat 17794200795683,
    Int.negSucc 16076968843863, Int.ofNat 1107751625071, Int.ofNat 11431150538035, Int.negSucc 10940356379901, Int.ofNat 1358618495917, Int.ofNat 6911693392192, Int.negSucc 7422401641546, Int.ofNat 1240863340650,
    Int.ofNat 4871829600142, Int.negSucc 5098749505110, Int.ofNat 190508414702, Int.ofNat 3766014341645, Int.negSucc 2809518156676, Int.negSucc 672003268923, Int.ofNat 2172844908217, Int.negSucc 1087704003727,
    Int.negSucc 337992074574, Int.ofNat 866209706377, Int.negSucc 826486046694, Int.ofNat 91523737107, Int.ofNat 295720049924, Int.negSucc 210825279653, Int.ofNat 288586224524, Int.negSucc 72143403711,
    Int.ofNat 70159901979, Int.negSucc 9566183573, Int.ofNat 7861240066, Int.negSucc 605825659, Int.ofNat 445498452, Int.negSucc 18041211, Int.ofNat 12216802, Int.negSucc 200150
]
]

private def bx_LHB_3_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 131375069424568, Int.negSucc 260732335348941, Int.ofNat 254427849964986, Int.negSucc 241324457572157, Int.ofNat 218535927687671, Int.negSucc 181641651828558, Int.ofNat 127072734686513, Int.negSucc 52657109312239,
    Int.negSucc 39252047461543, Int.ofNat 139875420024581, Int.negSucc 233155760571708, Int.ofNat 297063230391961, Int.negSucc 310728203844208, Int.ofNat 261343299533889, Int.negSucc 155198103478562, Int.ofNat 17779073323042,
    Int.ofNat 108669896752439, Int.negSucc 183893039373235, Int.ofNat 184177420886162, Int.negSucc 117728238120358, Int.ofNat 20189363778334, Int.ofNat 60766374127653, Int.negSucc 89410314607417, Int.ofNat 60955994154097,
    Int.negSucc 415682139701, Int.negSucc 50412546969671, Int.ofNat 60828081867151, Int.negSucc 26506493455604, Int.negSucc 27826348187347, Int.ofNat 64880882398071, Int.negSucc 60436675151290, Int.ofNat 16589742252286,
    Int.ofNat 37223430075968, Int.negSucc 65661064110008, Int.ofNat 51153157299083, Int.negSucc 4492268848282, Int.negSucc 40700472218640, Int.ofNat 54243995468888, Int.negSucc 29989262479748, Int.negSucc 11938955815739,
    Int.ofNat 39130171164423, Int.negSucc 34126178045674, Int.ofNat 5567696402417, Int.ofNat 22376905872598, Int.negSucc 28109236549642, Int.ofNat 10947443938122, Int.ofNat 10883631427882, Int.negSucc 19711893199985,
    Int.ofNat 10938385056366, Int.ofNat 5198895673623, Int.negSucc 13326422184869, Int.ofNat 8096379847931, Int.ofNat 2636716166600, Int.negSucc 8493274864906, Int.ofNat 5819518284434, Int.ofNat 1504158335892,
    Int.negSucc 6101496580351, Int.ofNat 3699752714850, Int.ofNat 1870422212443, Int.negSucc 3943214606529, Int.ofNat 1532066283880, Int.ofNat 1326345920461, Int.negSucc 1992561651366, Int.ofNat 816384213131,
    Int.ofNat 654403074015, Int.negSucc 1164693757661, Int.ofNat 418528145547, Int.ofNat 41418769112, Int.negSucc 216483819913, Int.ofNat 376353024537, Int.negSucc 119012420980, Int.ofNat 124216711871,
    Int.negSucc 19921079393, Int.ofNat 16999796116, Int.negSucc 1503071161, Int.ofNat 1132445470, Int.negSucc 51946170, Int.ofNat 35780795, Int.negSucc 658828, Int.ofNat 423280
],
  [
    Int.ofNat 12633333288702, Int.negSucc 30497395292030, Int.ofNat 45384697418730, Int.negSucc 70522798314606, Int.ofNat 104477776032413, Int.negSucc 146261368032562, Int.ofNat 191749914199522, Int.negSucc 235817319196209,
    Int.ofNat 269644148027139, Int.negSucc 283671869076442, Int.ofNat 267879105371316, Int.negSucc 216573342659452, Int.ofNat 131619176085781, Int.negSucc 25322368581589, Int.negSucc 79558554703121, Int.ofNat 156599647877997,
    Int.negSucc 183132076444480, Int.ofNat 153026057831266, Int.negSucc 79067617473555, Int.negSucc 7143816563182, Int.ofNat 70568331118193, Int.negSucc 86623040369460, Int.ofNat 54518124671091, Int.ofNat 2466613262732,
    Int.negSucc 50412546969671, Int.ofNat 61260626709310, Int.negSucc 31031957395620, Int.negSucc 20945846455726, Int.ofNat 61579872537397, Int.negSucc 64960559324342, Int.ofNat 29034281123095, Int.ofNat 24818675473873,
    Int.negSucc 62210617989770, Int.ofNat 60409304853004, Int.negSucc 21890577426433, Int.negSucc 27629766216756, Int.ofNat 54605194670328, Int.negSucc 43665210020873, Int.ofNat 5426125811035, Int.ofNat 31588823137620,
    Int.negSucc 41100302542030, Int.ofNat 20508478773798, Int.ofNat 11108556540336, Int.negSucc 29333319676991, Int.ofNat 22097196205419, Int.ofNat 533191441919, Int.negSucc 17889459819212, Int.ofNat 17822160095334,
    Int.negSucc 3621574407058, Int.negSucc 10777051921656, Int.ofNat 12821942941703, Int.negSucc 3428291273327, Int.negSucc 6298145217700, Int.ofNat 8352962275739, Int.negSucc 2979097996747, Int.negSucc 3961034054892,
    Int.ofNat 5812798619696, Int.negSucc 1742152118670, Int.negSucc 2972098752764, Int.ofNat 3628378031721, Int.negSucc 701693945879, Int.negSucc 2058742128693, Int.ofNat 1975440376347, Int.negSucc 79336489296,
    Int.negSucc 1080896313622, Int.ofNat 779117425096, Int.negSucc 387899673321, Int.negSucc 135943235595, Int.ofNat 413932140074, Int.negSucc 176922184372, Int.ofNat 202139488752, Int.negSucc 38647738949,
    Int.ofNat 34420930061, Int.negSucc 3510947990, Int.ofNat 2715072289, Int.negSucc 141465661, Int.ofNat 99183291, Int.negSucc 2055546, Int.ofNat 1337567, Int.ofNat 0
],
  [
    Int.negSucc 120284553513148, Int.ofNat 242218435684181, Int.negSucc 245889687817218, Int.ofNat 251117864208537, Int.negSucc 254830133049555, Int.ofNat 254719039006985, Int.negSucc 246077061828682, Int.ofNat 225536582929252,
    Int.negSucc 188797515837269, Int.ofNat 134972523758406, Int.negSucc 65409444529234, Int.negSucc 12618427075163, Int.ofNat 87711325484674, Int.negSucc 144767721214000, Int.ofNat 169662640199271, Int.negSucc 154843462912555,
    Int.ofNat 103086162304422, Int.negSucc 30857070298345, Int.negSucc 38280737995016, Int.ofNat 79161167921416, Int.negSucc 79159665979513, Int.ofNat 41658985500151, Int.ofNat 11827928156438, Int.negSucc 53099083716297,
    Int.ofNat 60828081867151, Int.negSucc 31031957395620, Int.negSucc 18216603868461, Int.ofNat 59245200926819, Int.negSucc 67125198962897, Int.ofNat 36824338075397, Int.ofNat 14379353847222, Int.negSucc 56994853806475,
    Int.ofNat 65028609278414, Int.negSucc 35115578834753, Int.negSucc 13581453781623, Int.ofNat 50147568363689, Int.negSucc 51836197082610, Int.ofNat 21014894888285, Int.ofNat 19519969861365, Int.negSucc 41763589375397,
    Int.ofNat 32204955937035, Int.negSucc 2291507873499, Int.negSucc 24100040770671, Int.ofNat 28765649863925, Int.negSucc 11139627959352, Int.negSucc 11267364964450, Int.ofNat 20279810043869, Int.negSucc 12122592448840,
    Int.negSucc 3957037869149, Int.ofNat 13588445341358, Int.negSucc 9652041860705, Int.negSucc 1276212387070, Int.ofNat 8300780372882, Int.negSucc 6927686553136, Int.ofNat 118594057289, Int.ofNat 5500474979730,
    Int.negSucc 5110924287395, Int.negSucc 153272448509, Int.ofNat 4185305897957, Int.negSucc 2981178671408, Int.negSucc 837567116292, Int.ofNat 2423532118096, Int.negSucc 1194414216125, Int.negSucc 396447806697,
    Int.ofNat 989736634325, Int.negSucc 898156588315, Int.ofNat 71914258921, Int.ofNat 340609744259, Int.negSucc 231549609904, Int.ofNat 299616556667, Int.negSucc 69628690472, Int.ofNat 65160881346,
    Int.negSucc 7720804754, Int.ofNat 6141625646, Int.negSucc 364732536, Int.ofNat 260482471, Int.negSucc 6087579, Int.ofNat 4012702, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 85532540943171, Int.negSucc 168832495855957, Int.ofNat 161077268235361, Int.negSucc 148006656994865, Int.ofNat 127885412222322, Int.negSucc 100745397684020, Int.ofNat 65292604529345, Int.negSucc 23064719799534,
    Int.negSucc 24689044278109, Int.ofNat 72782559146769, Int.negSucc 115857366795965, Int.ofNat 145348477373422, Int.negSucc 154704294548365, Int.ofNat 138580260847605, Int.negSucc 98270646429008, Int.ofNat 41200419526925,
    Int.ofNat 18345811553610, Int.negSucc 63182142626698, Int.ofNat 79847615510545, Int.negSucc 63083402226177, Int.ofNat 21815493970548, Int.ofNat 26028266656002, Int.negSucc 57468684402893, Int.ofNat 57858091370494,
    Int.negSucc 26506493455604, Int.negSucc 20945846455726, Int.ofNat 59245200926819, Int.negSucc 68043012102220, Int.ofNat 40760499889648, Int.ofNat 8112488022662, Int.negSucc 52275685174528, Int.ofNat 67298696158099,
    Int.negSucc 44433707075246, Int.negSucc 1525896345813, Int.ofNat 43310652784141, Int.negSucc 56047575526061, Int.ofNat 33564930493647, Int.ofNat 6476961345163, Int.negSucc 37527573948326, Int.ofNat 40045480521400,
    Int.negSucc 15443449565797, Int.negSucc 15197128894503, Int.ofNat 30334416092076, Int.negSucc 21496791000379, Int.negSucc 1558676193166, Int.ofNat 18686644510447, Int.negSucc 18372849266910, Int.ofNat 4414542100898,
    Int.ofNat 10305237729298, Int.negSucc 13798890774318, Int.ofNat 5092320922919, Int.ofNat 5724127904580, Int.negSucc 9123882300733, Int.ofNat 4339059554883, Int.ofNat 3004831630188, Int.negSucc 6433169999652,
    Int.ofNat 3187844456584, Int.ofNat 2498233579911, Int.negSucc 4239780852684, Int.ofNat 1414908567814, Int.ofNat 1640347396238, Int.negSucc 2210840892556, Int.ofNat 792868149821, Int.ofNat 822059099778,
    Int.negSucc 1284715506154, Int.ofNat 411988474935, Int.ofNat 100099184965, Int.negSucc 253705333946, Int.ofNat 398258274230, Int.negSucc 115908504586, Int.ofNat 115055952205, Int.negSucc 15977245587,
    Int.ofNat 13108421058, Int.negSucc 890977063, Int.ofNat 648724687, Int.negSucc 17135410, Int.ofNat 11443634, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12468252223979, Int.negSucc 27452532892304, Int.ofNat 35259136807520, Int.negSucc 47608839908816, Int.ofNat 64183367298651, Int.negSucc 83282122535089, Int.ofNat 103485988651503, Int.negSucc 121535491042360,
    Int.ofNat 134687050606504, Int.negSucc 138532443795161, Int.ofNat 130518534682729, Int.negSucc 107969977012872, Int.ofNat 72482838301585, Int.negSucc 27559375119951, Int.negSucc 18141339490611, Int.ofNat 55066161456157,
    Int.negSucc 73059411329817, Int.ofNat 66822265397962, Int.negSucc 38132627394235, Int.negSucc 3305531109104, Int.ofNat 41141087011430, Int.negSucc 60277815265702, Int.ofNat 50891803942405, Int.negSucc 16752163908610,
    Int.negSucc 27826348187347, Int.ofNat 61579872537397, Int.negSucc 67125198962897, Int.ofNat 40760499889648, Int.ofNat 6310461871810, Int.negSucc 49795558363663, Int.ofNat 67646941169116, Int.negSucc 50164743849036,
    Int.ofNat 6957859353238, Int.ofNat 36675261050199, Int.negSucc 56878081365937, Int.ofNat 42629439739594, Int.negSucc 4942794429191, Int.negSucc 30863419163966, Int.ofNat 43371286118164, Int.negSucc 26474580187492,
    Int.negSucc 5083805418699, Int.ofNat 27854891462173, Int.negSucc 28149823553020, Int.ofNat 8739754708075, Int.ofNat 13518389285928, Int.negSucc 21355868808697, Int.ofNat 11902706455656, Int.ofNat 4352053272386,
    Int.negSucc 14202093861459, Int.ofNat 10716021794986, Int.ofNat 890388225900, Int.negSucc 8802437623122, Int.ofNat 7581610268231, Int.negSucc 748907758138, Int.negSucc 5267520719978, Int.ofNat 5590317639961,
    Int.negSucc 804711847248, Int.negSucc 3671621279216, Int.ofNat 3680999426809, Int.negSucc 290272523596, Int.negSucc 2469154373459, Int.ofNat 2048418353288, Int.ofNat 126364812794, Int.negSucc 1286840802115,
    Int.ofNat 816738089469, Int.negSucc 322925870465, Int.negSucc 200415026529, Int.ofNat 460763407097, Int.negSucc 176836162953, Int.ofNat 188798256744, Int.negSucc 31083776287, Int.ofNat 26392101896,
    Int.negSucc 2063454058, Int.ofNat 1533244796, Int.negSucc 45898420, Int.ofNat 31061292, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59917525833739, Int.ofNat 120201210211769, Int.negSucc 121111029995810, Int.ofNat 121952827589031, Int.negSucc 121827566161582, Int.ofNat 119349281891947, Int.negSucc 113223115171253, Int.ofNat 101739528020471,
    Int.negSucc 84178378912914, Int.ofNat 59813842939469, Int.negSucc 30282459805555, Int.negSucc 2378749778581, Int.ofNat 32920443201783, Int.negSucc 56610275935588, Int.ofNat 66980426723210, Int.negSucc 61313314572926,
    Int.ofNat 38918993451768, Int.negSucc 5655674968092, Int.negSucc 29240067944893, Int.ofNat 53741019003225, Int.negSucc 57945703848688, Int.ofNat 39029222563969, Int.negSucc 2072400857503, Int.negSucc 37972702526596,
    Int.ofNat 64880882398071, Int.negSucc 64960559324342, Int.ofNat 36824338075397, Int.ofNat 8112488022662, Int.negSucc 49795558363663, Int.ofNat 67333916309715, Int.negSucc 52620258294209, Int.ofNat 12482751292145,
    Int.ofNat 31551297211585, Int.negSucc 55689724834811, Int.ofNat 48214094057760, Int.negSucc 14499345976664, Int.negSucc 23596181986900, Int.ofNat 43038968245865, Int.negSucc 34293692597240, Int.ofNat 5257209674420,
    Int.ofNat 22587180588968, Int.negSucc 30949531522820, Int.ofNat 17590991589344, Int.ofNat 5635998755214, Int.negSucc 20710436612931, Int.ofNat 17681330749389, Int.negSucc 2724548869729, Int.negSucc 11137253832702,
    Int.ofNat 14017552700815, Int.negSucc 5174615295827, Int.negSucc 5838016351221, Int.ofNat 9397740006252, Int.negSucc 4787366219588, Int.negSucc 2449160589831, Int.ofNat 6291837392166, Int.negSucc 4161194573535,
    Int.negSucc 1443125003004, Int.ofNat 4701740872430, Int.negSucc 2607405591350, Int.negSucc 1503808489939, Int.ofNat 2731736472118, Int.negSucc 1019455036571, Int.negSucc 713377920361, Int.ofNat 1128891667189,
    Int.negSucc 863002723557, Int.negSucc 26169790417, Int.ofNat 432573423931, Int.negSucc 243851480511, Int.ofNat 286272624084, Int.negSucc 56762608547, Int.ofNat 50093490266, Int.negSucc 4532611469,
    Int.ofNat 3441087742, Int.negSucc 117120106, Int.ofNat 80330928, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 32747555048698, Int.negSucc 64455904413898, Int.ofNat 60657588777822, Int.negSucc 54535356177947, Int.ofNat 45307660994793, Int.negSucc 33376306791182, Int.ofNat 18372178272702, Int.negSucc 1207297972095,
    Int.negSucc 17293557812129, Int.ofNat 35132184439661, Int.negSucc 49839984199616, Int.ofNat 58655858188294, Int.negSucc 58576683244515, Int.ofNat 48420588120154, Int.negSucc 27883348096525, Int.ofNat 814057131370,
    Int.ofNat 27820060453943, Int.negSucc 49449074631636, Int.ofNat 57562046226219, Int.negSucc 47119396435950, Int.ofNat 19808982174510, Int.ofNat 16880555531648, Int.negSucc 50610733676977, Int.ofNat 67667193239723,
    Int.negSucc 60436675151290, Int.ofNat 29034281123095, Int.ofNat 14379353847222, Int.negSucc 52275685174528, Int.ofNat 67646941169116, Int.negSucc 52620258294209, Int.ofNat 14624148318797, Int.ofNat 28576388720901,
    Int.negSucc 54823447136815, Int.ofNat 51318324945323, Int.negSucc 21745111163400, Int.negSucc 16870503268838, Int.ofNat 41407514250068, Int.negSucc 39247954507206, Int.ofNat 14537838787324, Int.ofNat 15821453720201,
    Int.negSucc 31333692786699, Int.ofNat 24321001681951, Int.negSucc 2888385980091, Int.negSucc 17091441056249, Int.ofNat 21457358100270, Int.negSucc 9764963374189, Int.negSucc 6265531650445, Int.ofNat 14682286156340,
    Int.negSucc 10599666412097, Int.negSucc 1035233358259, Int.ofNat 9342354301106, Int.negSucc 8205009116899, Int.ofNat 974684935800, Int.ofNat 5313297991689, Int.negSucc 6186946377893, Int.ofNat 1511882922507,
    Int.ofNat 3785022580127, Int.negSucc 4263974561006, Int.ofNat 578224745623, Int.ofNat 2334051541498, Int.negSucc 2235050204331, Int.ofNat 410577084732, Int.ofNat 1131236658101, Int.negSucc 1355715711523,
    Int.ofNat 293350866491, Int.ofNat 255100410721, Int.negSucc 296063041873, Int.ofNat 397439180298, Int.negSucc 97048261674, Int.ofNat 89534562820, Int.negSucc 9445634640, Int.ofNat 7336895231,
    Int.negSucc 284992259, Int.ofNat 198149624, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12122532255720, Int.negSucc 24924429375485, Int.ofNat 27697193543465, Int.negSucc 31546450241255, Int.ofNat 36865304239154, Int.negSucc 42263614440600, Int.ofNat 47621928924177, Int.negSucc 51113626628809,
    Int.ofNat 52094680131177, Int.negSucc 48674245018821, Int.ofNat 40288561440341, Int.negSucc 26206110810121, Int.ofNat 7332268031435, Int.ofNat 14220497482849, Int.negSucc 35033568252756, Int.ofNat 50093502528011,
    Int.negSucc 55324378603869, Int.ofNat 46830182277101, Int.negSucc 25357270952082, Int.negSucc 5869082131053, Int.ofNat 38054224102709, Int.negSucc 61570371509583, Int.ofNat 67182105108053, Int.negSucc 50789147927875,
    Int.ofNat 16589742252286, Int.ofNat 24818675473873, Int.negSucc 56994853806475, Int.ofNat 67298696158099, Int.negSucc 50164743849036, Int.ofNat 12482751292145, Int.ofNat 28576388720901, Int.negSucc 54724599148771,
    Int.ofNat 52871862421981, Int.negSucc 25618510313524, Int.negSucc 11952519072381, Int.ofNat 39631475806309, Int.negSucc 42244058018873, Int.ofNat 21252744897695, Int.ofNat 9182156003344, Int.negSucc 30028583844059,
    Int.ofNat 28961841560281, Int.negSucc 10135892396034, Int.negSucc 11989324652227, Int.ofNat 22621401601979, Int.negSucc 15715110920617, Int.negSucc 800595751087, Int.ofNat 13219309519746, Int.negSucc 13903722829501,
    Int.ofNat 4194103004190, Int.ofNat 7034785140828, Int.negSucc 10139881806405, Int.ofNat 4475581556072, Int.ofNat 3011657112290, Int.negSucc 6502914163620, Int.ofNat 4179940131509, Int.ofNat 1278061221748,
    Int.negSucc 4537334369172, Int.ofNat 3013952538481, Int.ofNat 805366530634, Int.negSucc 2934287278052, Int.ofNat 1769999243735, Int.ofNat 636095879379, Int.negSucc 1568035725001, Int.ofNat 729898433089,
    Int.negSucc 107932666254, Int.negSucc 298206978894, Int.ofNat 497272864648, Int.negSucc 154740384899, Int.ofNat 150432351667, Int.negSucc 18674509837, Int.ofNat 14865918442, Int.negSucc 661917505,
    Int.ofNat 466610405, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 21507362091180, Int.ofNat 42560095578862, Int.negSucc 41983734641612, Int.ofNat 40201787677509, Int.negSucc 37750361550127, Int.ofNat 33314766255957, Int.negSucc 27352884699711, Int.ofNat 18600600230332,
    Int.negSucc 7840954073427, Int.negSucc 5533335495438, Int.ofNat 19811231847352, Int.negSucc 34220968691349, Int.ofNat 45858721512326, Int.negSucc 52605636865226, Int.ofNat 51549734503477, Int.negSucc 41120284260931,
    Int.ofNat 21497377467804, Int.ofNat 5196827556916, Int.negSucc 33197798032268, Int.ofNat 56341463916604, Int.negSucc 66528016362212, Int.ofNat 59878856063345, Int.negSucc 35419009539115, Int.negSucc 522513218048,
    Int.ofNat 37223430075968, Int.negSucc 62210617989770, Int.ofNat 65028609278414, Int.negSucc 44433707075246, Int.ofNat 6957859353238, Int.ofNat 31551297211585, Int.negSucc 54823447136815, Int.ofNat 52871862421981,
    Int.negSucc 26626923577670, Int.negSucc 9577306155442, Int.ofNat 37747523239977, Int.negSucc 43700152050016, Int.ofNat 25581384856539, Int.ofNat 3838873457354, Int.negSucc 27296929396738, Int.ofNat 31543767880843,
    Int.negSucc 15916856914479, Int.negSucc 6642075210433, Int.ofNat 21289616732727, Int.negSucc 19777473017181, Int.ofNat 4955496328791, Int.ofNat 10167637373616, Int.negSucc 15095899898941, Int.ofNat 8729490369484,
    Int.ofNat 2923119985406, Int.negSucc 10103672728228, Int.ofNat 7755648078557, Int.negSucc 210936440829, Int.negSucc 5570187512478, Int.ofNat 5996633342553, Int.negSucc 1720090138144, Int.negSucc 3401489977876,
    Int.ofNat 4745962416176, Int.negSucc 1358295124269, Int.negSucc 2601006880454, Int.ofNat 2840892458551, Int.negSucc 390352239658, Int.negSucc 1285801342002, Int.ofNat 1178137934956, Int.negSucc 637252301664,
    Int.negSucc 204637692438, Int.ofNat 543736894690, Int.negSucc 228677217421, Int.ofNat 236960733994, Int.negSucc 35018230396, Int.ofNat 28627904415, Int.negSucc 1468629465, Int.ofNat 1049873413,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3630521669241, Int.ofNat 8067235928469, Int.negSucc 10035732878189, Int.ofNat 13609529401249, Int.negSucc 18230867133265, Int.ofNat 24280237402058, Int.negSucc 30853623212486, Int.ofNat 38083770519919,
    Int.negSucc 44441062771906, Int.ofNat 49644638255063, Int.negSucc 51511864786573, Int.ofNat 49568404578893, Int.negSucc 41693513765568, Int.ofNat 28229144845682, Int.negSucc 8781333728653, Int.negSucc 14018192481424,
    Int.ofNat 37309845031825, Int.negSucc 56125442193623, Int.ofNat 65566527020696, Int.negSucc 62004186686748, Int.ofNat 43714051537495, Int.negSucc 14166170636292, Int.negSucc 20674432028521, Int.ofNat 50278594145284,
    Int.negSucc 65661064110008, Int.ofNat 60409304853004, Int.negSucc 35115578834753, Int.negSucc 1525896345813, Int.ofNat 36675261050199, Int.negSucc 55689724834811, Int.ofNat 51318324945323, Int.negSucc 25618510313524,
    Int.negSucc 9577306155442, Int.ofNat 36805195691467, Int.negSucc 44068138737863, Int.ofNat 28508149284309, Int.ofNat 12853543234, Int.negSucc 24479851213247, Int.ofNat 32512593412598, Int.negSucc 20691088474001,
    Int.negSucc 1586832912740, Int.ofNat 18903306548127, Int.negSucc 21997246790702, Int.ofNat 10465777115328, Int.ofNat 6063151181781, Int.negSucc 15059366401920, Int.ofNat 12218859429915, Int.negSucc 1635453972072,
    Int.negSucc 8361339060951, Int.ofNat 10190721854722, Int.negSucc 3808530582470, Int.negSucc 3885727050068, Int.ofNat 6831700055910, Int.negSucc 4178327069683, Int.negSucc 1389318132449, Int.ofNat 5040128162444,
    Int.negSucc 3369794452825, Int.negSucc 1110661803486, Int.ofNat 3122159679777, Int.negSucc 1735288150840, Int.negSucc 430904116560, Int.ofNat 1458910397210, Int.negSucc 1233300736439, Int.ofNat 27536209650,
    Int.ofNat 482561931922, Int.negSucc 310041821962, Int.ofNat 348532907946, Int.negSucc 62246540350, Int.ofNat 52393373042, Int.negSucc 3115274622, Int.ofNat 2258818555, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24445131070118, Int.negSucc 49004659231480, Int.ofNat 49464107659261, Int.negSucc 49944689128323, Int.ofNat 50282979456549, Int.negSucc 49995423866901, Int.ofNat 48566547448521, Int.negSucc 45454471978363,
    Int.ofNat 39847625334040, Int.negSucc 31459609549215, Int.ofNat 19559660715993, Int.negSucc 4765915628336, Int.negSucc 12824242754003, Int.ofNat 30940666305405, Int.negSucc 48033274910417, Int.ofNat 60280309012121,
    Int.negSucc 65348825063606, Int.ofNat 60048033770608, Int.negSucc 43975496269664, Int.ofNat 18387164393149, Int.ofNat 12404710121039, Int.negSucc 41303046683251, Int.ofNat 61248137633251, Int.negSucc 65068550552357,
    Int.ofNat 51153157299083, Int.negSucc 21890577426433, Int.negSucc 13581453781623, Int.ofNat 43310652784141, Int.negSucc 56878081365937, Int.ofNat 48214094057760, Int.negSucc 21745111163400, Int.negSucc 11952519072381,
    Int.ofNat 37747523239977, Int.negSucc 44068138737863, Int.ofNat 29694507609500, Int.negSucc 2138073613553, Int.negSucc 22990948932887, Int.ofNat 32825127935435, Int.negSucc 24006688070550, Int.ofNat 2690407144018,
    Int.ofNat 16748518978776, Int.negSucc 23069969307329, Int.ofNat 14660129321243, Int.ofNat 1757251008213, Int.negSucc 14188361309145, Int.ofNat 14681823422247, Int.negSucc 5465701851442, Int.negSucc 5720436230485,
    Int.ofNat 11053615866328, Int.negSucc 7037495589659, Int.negSucc 1534808198604, Int.ofNat 6673918678122, Int.negSucc 5755875986465, Int.ofNat 877886168669, Int.ofNat 3913410281488, Int.negSucc 4589775770102,
    Int.ofNat 1121389757681, Int.ofNat 2400204636711, Int.negSucc 2956397733259, Int.ofNat 853585589413, Int.ofNat 1366456961769, Int.negSucc 1719884759313, Int.ofNat 416277480287, Int.ofNat 261532905573,
    Int.negSucc 378701364988, Int.ofNat 475691390210, Int.negSucc 104779576615, Int.ofNat 91100963071, Int.negSucc 6322174969, Int.ofNat 4650508791, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14150251574290, Int.ofNat 27577983575286, Int.negSucc 26016241124525, Int.ofNat 22890076437183, Int.negSucc 18662112411178, Int.ofNat 12608499747467, Int.negSucc 5121562510767, Int.negSucc 4265279750417,
    Int.ofNat 15037102551971, Int.negSucc 26998783635336, Int.ofNat 39246694544414, Int.negSucc 50527297055642, Int.ofNat 59475135046700, Int.negSucc 63856016178785, Int.ofNat 62472084273370, Int.negSucc 53266772828651,
    Int.ofNat 36816260143610, Int.negSucc 13378784605739, Int.negSucc 13126226247837, Int.ofNat 38886708959773, Int.negSucc 57759307292385, Int.ofNat 64913664383478, Int.negSucc 57402938008049, Int.ofNat 35355579738254,
    Int.negSucc 4492268848282, Int.negSucc 27629766216756, Int.ofNat 50147568363689, Int.negSucc 56047575526061, Int.ofNat 42629439739594, Int.negSucc 14499345976664, Int.negSucc 16870503268838, Int.ofNat 39631475806309,
    Int.negSucc 43700152050016, Int.ofNat 28508149284309, Int.negSucc 2138073613553, Int.negSucc 22672008499724, Int.ofNat 33033655006168, Int.negSucc 25413233123532, Int.ofNat 5549948493961, Int.ofNat 14839092030540,
    Int.negSucc 23483152896386, Int.ofNat 17171471222368, Int.negSucc 1899020820977, Int.negSucc 12344657336605, Int.ofNat 16050320774444, Int.negSucc 8468912589433, Int.negSucc 2861071617757, Int.ofNat 10314690759931,
    Int.negSucc 9294256107032, Int.ofNat 1455896993340, Int.ofNat 5515231119621, Int.negSucc 6699772241975, Int.ofNat 3041986492037, Int.ofNat 2024611290890, Int.negSucc 4831920093898, Int.ofNat 3314151838635,
    Int.ofNat 874122222739, Int.negSucc 3543026271767, Int.ofNat 2215520927913, Int.ofNat 755848453074, Int.negSucc 1889203980839, Int.ofNat 929302161629, Int.negSucc 146716855694, Int.negSucc 401499992562,
    Int.ofNat 596333626886, Int.negSucc 166759655736, Int.ofNat 150410566693, Int.negSucc 12283082798, Int.ofNat 9168145902, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15036826487743, Int.ofNat 30944511610467, Int.negSucc 32574267257525, Int.ofNat 35853479194063, Int.negSucc 39680816578469, Int.ofNat 44788425435977, Int.negSucc 49863832955809, Int.ofNat 55338853335330,
    Int.negSucc 59611454162479, Int.ofNat 62688803754730, Int.negSucc 62790136255077, Int.ofNat 59597304151665, Int.negSucc 51699673529837, Int.ofNat 39009375761822, Int.negSucc 21560166535082, Int.ofNat 416719376015,
    Int.ofNat 21906149174012, Int.negSucc 42774732329431, Int.ofNat 57651852329945, Int.negSucc 63831669109964, Int.ofNat 57951882112522, Int.negSucc 40709097876024, Int.ofNat 14223912061303, Int.ofNat 15447685125547,
    Int.negSucc 40700472218640, Int.ofNat 54605194670328, Int.negSucc 51836197082610, Int.ofNat 33564930493647, Int.negSucc 4942794429191, Int.negSucc 23596181986900, Int.ofNat 41407514250068, Int.negSucc 42244058018873,
    Int.ofNat 25581384856539, Int.ofNat 12853543234, Int.negSucc 22990948932887, Int.ofNat 33033655006168, Int.negSucc 25656028428256, Int.ofNat 6827027180645, Int.ofNat 13067821939780, Int.negSucc 23364940257576,
    Int.ofNat 18789350771625, Int.negSucc 4644490706370, Int.negSucc 9936644477901, Int.ofNat 16367180213789, Int.negSucc 11105382532985, Int.negSucc 27037327242, Int.ofNat 8826170262205, Int.negSucc 10511105531009,
    Int.ofNat 4594078744856, Int.ofNat 3540709572236, Int.negSucc 7243776663325, Int.ofNat 4976593933702, Int.ofNat 116305237579, Int.negSucc 4321863463552, Int.ofNat 4749223599471, Int.negSucc 958657932241,
    Int.negSucc 3164346561320, Int.ofNat 3223870508308, Int.negSucc 362249192407, Int.negSucc 1581420712388, Int.ofNat 1467638291760, Int.negSucc 720097064559, Int.negSucc 334981800304, Int.ofNat 674338729229,
    Int.negSucc 250327743287, Int.ofNat 235578973183, Int.negSucc 22860181875, Int.ofNat 17317608926, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31140570142795, Int.negSucc 62444130578128, Int.ofNat 62345175380192, Int.negSucc 62388515414143, Int.ofNat 61752403766050, Int.negSucc 60709218169379, Int.ofNat 58181004885349, Int.negSucc 54395903099005,
    Int.ofNat 48111879439270, Int.negSucc 39713512005730, Int.ofNat 28117295973381, Int.negSucc 14231237227582, Int.negSucc 2288650122825, Int.ofNat 19607233960535, Int.negSucc 36766175004419, Int.ofNat 51052384873176,
    Int.negSucc 60364506193646, Int.ofNat 62317998548001, Int.negSucc 55240099808903, Int.ofNat 39455186442550, Int.negSucc 16138679071292, Int.negSucc 10048569990039, Int.ofNat 34489979630886, Int.negSucc 50613021743397,
    Int.ofNat 54243995468888, Int.negSucc 43665210020873, Int.ofNat 21014894888285, Int.ofNat 6476961345163, Int.negSucc 30863419163966, Int.ofNat 43038968245865, Int.negSucc 39247954507206, Int.ofNat 21252744897695,
    Int.ofNat 3838873457354, Int.negSucc 24479851213247, Int.ofNat 32825127935435, Int.negSucc 25413233123532, Int.ofNat 6827027180645, Int.ofNat 12264026694016, Int.negSucc 23052968026459, Int.ofNat 20120503259936,
    Int.negSucc 6634748300301, Int.negSucc 8051353874778, Int.ofNat 16110982824874, Int.negSucc 13323135708303, Int.ofNat 2636870059054, Int.ofNat 7476329646718, Int.negSucc 11065994559835, Int.ofNat 7073088746643,
    Int.ofNat 1244605220401, Int.negSucc 7241302898384, Int.ofNat 6549067859876, Int.negSucc 1504420311924, Int.negSucc 3395407090677, Int.ofNat 5171499234817, Int.negSucc 2589783073024, Int.negSucc 1865639539337,
    Int.ofNat 3562890505951, Int.negSucc 1773280565084, Int.negSucc 767073622864, Int.ofNat 1872389968837, Int.negSucc 1372409792141, Int.negSucc 134539204178, Int.ofNat 662955540698, Int.negSucc 353126245695,
    Int.ofNat 349531264110, Int.negSucc 40777621723, Int.ofNat 31358913462, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16946074108112, Int.ofNat 33313810110688, Int.negSucc 31545386723785, Int.ofNat 28542629286310, Int.negSucc 24147317064407, Int.ofNat 18360073718792, Int.negSucc 10931723355171, Int.ofNat 2116333120341,
    Int.ofNat 8294604643919, Int.negSucc 19511150493927, Int.ofNat 31494280424071, Int.negSucc 42677241808304, Int.ofNat 52635612633524, Int.negSucc 59118964285789, Int.ofNat 61544875162612, Int.negSucc 57792497557411,
    Int.ofNat 47957880797045, Int.negSucc 31621612550872, Int.ofNat 10656071890962, Int.ofNat 12313202852750, Int.negSucc 33630067287768, Int.ofNat 48493776980196, Int.negSucc 53998120432980, Int.ofNat 47225884517116,
    Int.negSucc 29989262479748, Int.ofNat 5426125811035, Int.ofNat 19519969861365, Int.negSucc 37527573948326, Int.ofNat 43371286118164, Int.negSucc 34293692597240, Int.ofNat 14537838787324, Int.ofNat 9182156003344,
    Int.negSucc 27296929396738, Int.ofNat 32512593412598, Int.negSucc 24006688070550, Int.ofNat 5549948493961, Int.ofNat 13067821939780, Int.negSucc 23052968026459, Int.ofNat 20717549122386, Int.negSucc 7788680517375,
    Int.negSucc 7269617077985, Int.ofNat 15882144699275, Int.negSucc 14580833236007, Int.ofNat 4773176205991, Int.ofNat 6385076970101, Int.negSucc 11293837124997, Int.ofNat 8501824320839, Int.negSucc 819782299758,
    Int.negSucc 6439931481519, Int.ofNat 7546120136738, Int.negSucc 2998483549345, Int.negSucc 2238025148072, Int.ofNat 4866478761223, Int.negSucc 3759446696511, Int.negSucc 72519634671, Int.ofNat 3180413384523,
    Int.negSucc 3103323667618, Int.ofNat 413192038726, Int.ofNat 1963437182681, Int.negSucc 1961038310070, Int.ofNat 230031968400, Int.ofNat 514468793065, Int.negSucc 465428905725, Int.ofNat 490264154090,
    Int.negSucc 69751195054, Int.ofNat 54465481276, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12982780612577, Int.ofNat 26732806134589, Int.negSucc 28307260282989, Int.ofNat 31320366937977, Int.negSucc 34981874125373, Int.ofNat 39729294020817, Int.negSucc 44696018904838, Int.ofNat 49975591753200,
    Int.negSucc 54618667728505, Int.ofNat 58240674621580, Int.negSucc 59913851021251, Int.ofNat 58802455859616, Int.negSucc 54354104634862, Int.ofNat 45649693660947, Int.negSucc 33165765313108, Int.ofNat 16631999147072,
    Int.ofNat 1791345696884, Int.negSucc 21062515477360, Int.ofNat 37511177154300, Int.negSucc 49117091914910, Int.ofNat 52604411770855, Int.negSucc 46905047109947, Int.ofNat 32299983558293, Int.negSucc 10946212951101,
    Int.negSucc 11938955815739, Int.ofNat 31588823137620, Int.negSucc 41763589375397, Int.ofNat 40045480521400, Int.negSucc 26474580187492, Int.ofNat 5257209674420, Int.ofNat 15821453720201, Int.negSucc 30028583844059,
    Int.ofNat 31543767880843, Int.negSucc 20691088474001, Int.ofNat 2690407144018, Int.ofNat 14839092030540, Int.negSucc 23364940257576, Int.ofNat 20120503259936, Int.negSucc 7788680517375, Int.negSucc 7149043294272,
    Int.ofNat 15852535655517, Int.negSucc 14827602996847, Int.ofNat 6060011330950, Int.ofNat 5204877962211, Int.negSucc 11239186908617, Int.ofNat 9263805187342, Int.negSucc 2413514486812, Int.negSucc 5007479774413,
    Int.ofNat 7867611315961, Int.negSucc 4572424910167, Int.negSucc 886882556579, Int.ofNat 4355747684184, Int.negSucc 4507215145305, Int.ofNat 1630330573610, Int.ofNat 2293822169185, Int.negSucc 3959649598464,
    Int.ofNat 1685133164160, Int.ofNat 1604560001781, Int.negSucc 2322603851387, Int.ofNat 755959491842, Int.ofNat 195411373177, Int.negSucc 567777125765, Int.ofNat 648120439391, Int.negSucc 114463499576,
    Int.ofNat 90775802126, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 28864080116819, Int.negSucc 58012453144847, Int.ofNat 57912048942288, Int.negSucc 58227350664681, Int.ofNat 57839721993286, Int.negSucc 57410255561035, Int.ofNat 55669211905315, Int.negSucc 53166996040090,
    Int.ofNat 48586883627269, Int.negSucc 42456944762491, Int.ofNat 33685227252414, Int.negSucc 22965413711106, Int.ofNat 9889135487849, Int.ofNat 4446053679471, Int.negSucc 19290130983181, Int.ofNat 33095991068570,
    Int.negSucc 43922498600012, Int.ofNat 50323883145551, Int.negSucc 50128843723728, Int.ofNat 43294052855152, Int.negSucc 29316579918089, Int.ofNat 10785553156867, Int.ofNat 9747085575882, Int.negSucc 27787969204069,
    Int.ofNat 39130171164423, Int.negSucc 41100302542030, Int.ofNat 32204955937035, Int.negSucc 15443449565797, Int.negSucc 5083805418699, Int.ofNat 22587180588968, Int.negSucc 31333692786699, Int.ofNat 28961841560281,
    Int.negSucc 15916856914479, Int.negSucc 1586832912740, Int.ofNat 16748518978776, Int.negSucc 23483152896386, Int.ofNat 18789350771625, Int.negSucc 6634748300301, Int.negSucc 7269617077985, Int.ofNat 15852535655517,
    Int.negSucc 14756212787996, Int.ofNat 6567304488102, Int.ofNat 4020756225976, Int.negSucc 10916794290360, Int.ofNat 9982762465103, Int.negSucc 3644921026100, Int.negSucc 3597743364126, Int.ofNat 7711364642969,
    Int.negSucc 6086449404319, Int.ofNat 578257666756, Int.ofNat 3965491074249, Int.negSucc 5006514774745, Int.ofNat 2822415928292, Int.ofNat 1245090195283, Int.negSucc 4109727536724, Int.ofNat 2748797544596,
    Int.ofNat 771750875410, Int.negSucc 2328943814016, Int.ofNat 1392826494964, Int.negSucc 296587568409, Int.negSucc 630396833045, Int.ofNat 803905737037, Int.negSucc 180280011832, Int.ofNat 145241283403,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17220221973589, Int.ofNat 34088354480558, Int.negSucc 32605210679663, Int.ofNat 30356007617949, Int.negSucc 26810923088907, Int.ofNat 22365213317053, Int.negSucc 16407622098543, Int.ofNat 9505144450077,
    Int.negSucc 1068411340509, Int.negSucc 7988909266663, Int.ofNat 18052273184287, Int.negSucc 27728786920617, Int.ofNat 37017453333732, Int.negSucc 44132664711455, Int.ofNat 48691198655745, Int.negSucc 49054314497809,
    Int.ofNat 44861075889337, Int.negSucc 35665680474339, Int.ofNat 21889332064524, Int.negSucc 5301799692513, Int.negSucc 12412587625716, Int.ofNat 27501934783332, Int.negSucc 37833693461591, Int.ofNat 40154805463753,
    Int.negSucc 34126178045674, Int.ofNat 20508478773798, Int.negSucc 2291507873499, Int.negSucc 15197128894503, Int.ofNat 27854891462173, Int.negSucc 30949531522820, Int.ofNat 24321001681951, Int.negSucc 10135892396034,
    Int.negSucc 6642075210433, Int.ofNat 18903306548127, Int.negSucc 23069969307329, Int.ofNat 17171471222368, Int.negSucc 4644490706370, Int.negSucc 8051353874778, Int.ofNat 15882144699275, Int.negSucc 14827602996847,
    Int.ofNat 6567304488102, Int.ofNat 3491391163125, Int.negSucc 10591511315204, Int.ofNat 10750930277679, Int.negSucc 4628393032016, Int.negSucc 2807755549751, Int.ofNat 7461516529769, Int.negSucc 7125527468194,
    Int.ofNat 1923355502451, Int.ofNat 3633240786623, Int.negSucc 5354700509781, Int.ofNat 3459218157943, Int.ofNat 301711754716, Int.negSucc 3601475815082, Int.ofNat 3407679464972, Int.negSucc 409483480547,
    Int.negSucc 1941824949134, Int.ofNat 2040402541819, Int.negSucc 920978854416, Int.negSucc 615717340705, Int.ofNat 929073576809, Int.negSucc 272618554478, Int.ofNat 223175630594, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8349861063049, Int.ofNat 17232110823318, Int.negSucc 18601061741193, Int.ofNat 20961246408987, Int.negSucc 24065919590898, Int.ofNat 27896812559947, Int.negSucc 32207925352351, Int.ofNat 36676952685538,
    Int.negSucc 41070141671030, Int.ofNat 44648395850469, Int.negSucc 47248271128795, Int.ofNat 47722985027736, Int.negSucc 46157446964179, Int.ofNat 41263250464279, Int.negSucc 33703533928933, Int.ofNat 22626988840388,
    Int.negSucc 9614123914870, Int.negSucc 5078557843701, Int.ofNat 19033329168209, Int.negSucc 30725879107998, Int.ofNat 37931075757395, Int.negSucc 38846129665556, Int.ofNat 33327435480302, Int.negSucc 21178919984391,
    Int.ofNat 5567696402417, Int.ofNat 11108556540336, Int.negSucc 24100040770671, Int.ofNat 30334416092076, Int.negSucc 28149823553020, Int.ofNat 17590991589344, Int.negSucc 2888385980091, Int.negSucc 11989324652227,
    Int.ofNat 21289616732727, Int.negSucc 21997246790702, Int.ofNat 14660129321243, Int.negSucc 1899020820977, Int.negSucc 9936644477901, Int.ofNat 16110982824874, Int.negSucc 14580833236007, Int.ofNat 6060011330950,
    Int.ofNat 4020756225976, Int.negSucc 10591511315204, Int.ofNat 11107449171135, Int.negSucc 5231030345925, Int.negSucc 2651467510456, Int.ofNat 7370329907971, Int.negSucc 7446192247956, Int.ofNat 2880202895734,
    Int.ofNat 3103331813337, Int.negSucc 5511544302662, Int.ofNat 3822792518731, Int.negSucc 459202954267, Int.negSucc 2744669704285, Int.ofNat 3647819933406, Int.negSucc 1686177801245, Int.negSucc 1239014836828,
    Int.ofNat 2565417427500, Int.negSucc 1594651009043, Int.negSucc 484775490958, Int.ofNat 989042087188, Int.negSucc 395945995789, Int.ofNat 329449740401, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22728065884180, Int.negSucc 45767909353432, Int.ofNat 45706636619387, Int.negSucc 46152002277931, Int.ofNat 46012521496172, Int.negSucc 46027635079146, Int.ofNat 45053358780597, Int.negSucc 43668153461999,
    Int.ofNat 40781665275375, Int.negSucc 36820180069566, Int.ofNat 30965547728809, Int.negSucc 23563821928448, Int.ofNat 14408382361634, Int.negSucc 3896945674504, Int.negSucc 7217586215927, Int.ofNat 18396033541566,
    Int.negSucc 27865984156399, Int.ofNat 35110380083856, Int.negSucc 37954417552169, Int.ofNat 36472166452004, Int.negSucc 29465113796588, Int.ofNat 18294654229145, Int.negSucc 4105384070276, Int.negSucc 10536891982818,
    Int.ofNat 22376905872598, Int.negSucc 29333319676991, Int.ofNat 28765649863925, Int.negSucc 21496791000379, Int.ofNat 8739754708075, Int.ofNat 5635998755214, Int.negSucc 17091441056249, Int.ofNat 22621401601979,
    Int.negSucc 19777473017181, Int.ofNat 10465777115328, Int.ofNat 1757251008213, Int.negSucc 12344657336605, Int.ofNat 16367180213789, Int.negSucc 13323135708303, Int.ofNat 4773176205991, Int.ofNat 5204877962211,
    Int.negSucc 10916794290360, Int.ofNat 10750930277679, Int.negSucc 5231030345925, Int.negSucc 2688011597364, Int.ofNat 7400178119430, Int.negSucc 7282831971417, Int.ofNat 3361835344683, Int.ofNat 2301706799344,
    Int.negSucc 5419423296145, Int.ofNat 4249921391247, Int.negSucc 1110733777128, Int.negSucc 1949280143365, Int.ofNat 3618922548606, Int.negSucc 2762670910785, Int.negSucc 393192022987, Int.ofNat 2837189239585,
    Int.negSucc 2208552078295, Int.negSucc 207108029676, Int.ofNat 949971318717, Int.negSucc 552482784822, Int.ofNat 467358934058, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14083468827089, Int.ofNat 28003819417481, Int.negSucc 26859059617911, Int.ofNat 25345596309566, Int.negSucc 22728972203962, Int.ofNat 19648013206006, Int.negSucc 15298307096132, Int.ofNat 10436549724890,
    Int.negSucc 4262284686704, Int.negSucc 2250832427571, Int.ofNat 9754068878011, Int.negSucc 17000479589400, Int.ofNat 24315526279120, Int.negSucc 30268799446116, Int.ofNat 34767759377569, Int.negSucc 36565085255632,
    Int.ofNat 35305682417534, Int.negSucc 30596359962411, Int.ofNat 22286485492117, Int.negSucc 11513244292736, Int.negSucc 1150575521750, Int.ofNat 13080935964510, Int.negSucc 23025132115809, Int.ofNat 28331448169678,
    Int.negSucc 28109236549642, Int.ofNat 22097196205419, Int.negSucc 11139627959352, Int.negSucc 1558676193166, Int.ofNat 13518389285928, Int.negSucc 20710436612931, Int.ofNat 21457358100270, Int.negSucc 15715110920617,
    Int.ofNat 4955496328791, Int.ofNat 6063151181781, Int.negSucc 14188361309145, Int.ofNat 16050320774444, Int.negSucc 11105382532985, Int.ofNat 2636870059054, Int.ofNat 6385076970101, Int.negSucc 11239186908617,
    Int.ofNat 9982762465103, Int.negSucc 4628393032016, Int.negSucc 2651467510456, Int.ofNat 7400178119430, Int.negSucc 7141860148736, Int.ofNat 3511469034324, Int.ofNat 1513267907321, Int.negSucc 5153714584172,
    Int.ofNat 4848607385250, Int.negSucc 1730449418627, Int.negSucc 1508520801034, Int.ofNat 3528546496843, Int.negSucc 3417281300421, Int.ofNat 392708111169, Int.ofNat 2772970096272, Int.negSucc 2658296334614,
    Int.ofNat 227832024317, Int.ofNat 788094711509, Int.negSucc 740829188739, Int.ofNat 637307637352, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5712646960197, Int.ofNat 11778724242305, Int.negSucc 12774271754735, Int.ofNat 14422613126657, Int.negSucc 16660892642987, Int.ofNat 19362217869760, Int.negSucc 22497373414254, Int.ofNat 25701130254407,
    Int.negSucc 28998936563165, Int.ofNat 31704215135710, Int.negSucc 33932899783238, Int.ofNat 34682007675986, Int.negSucc 34242123779657, Int.ofNat 31479843274093, Int.negSucc 27005913045835, Int.ofNat 19973941125463,
    Int.negSucc 11451989600042, Int.ofNat 1413635100423, Int.ofNat 8693198529259, Int.negSucc 17803132738005, Int.ofNat 24642082769355, Int.negSucc 27537750063168, Int.ofNat 26395640340060, Int.negSucc 20263004812760,
    Int.ofNat 10947443938122, Int.ofNat 533191441919, Int.negSucc 11267364964450, Int.ofNat 18686644510447, Int.negSucc 21355868808697, Int.ofNat 17681330749389, Int.negSucc 9764963374189, Int.negSucc 800595751087,
    Int.ofNat 10167637373616, Int.negSucc 15059366401920, Int.ofNat 14681823422247, Int.negSucc 8468912589433, Int.negSucc 27037327242, Int.ofNat 7476329646718, Int.negSucc 11293837124997, Int.ofNat 9263805187342,
    Int.negSucc 3644921026100, Int.negSucc 2807755549751, Int.ofNat 7370329907971, Int.negSucc 7282831971417, Int.ofNat 3511469034324, Int.ofNat 1179959905616, Int.negSucc 4926601159966, Int.ofNat 5424152268044,
    Int.negSucc 2281430227729, Int.negSucc 1458520245417, Int.ofNat 3517182628485, Int.negSucc 3596053907542, Int.ofNat 965520837651, Int.ofNat 2376405720432, Int.negSucc 2879195645478, Int.ofNat 801078782020,
    Int.ofNat 499326600802, Int.negSucc 954846509930, Int.ofNat 835581124528, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16230412092032, Int.negSucc 32700183127843, Int.ofNat 32628440280006, Int.negSucc 32953717014212, Int.ofNat 32841581155943, Int.negSucc 32880313735396, Int.ofNat 32243535788719, Int.negSucc 31359213375250,
    Int.ofNat 29505067770625, Int.negSucc 26920648527937, Int.ofNat 23154135309252, Int.negSucc 18265486847475, Int.ofNat 12307409772024, Int.negSucc 5220377675196, Int.negSucc 2215497528743, Int.ofNat 10096685081748,
    Int.negSucc 16895178277888, Int.ofNat 22729138026914, Int.negSucc 25755434103955, Int.ofNat 26260428907492, Int.negSucc 23053464503366, Int.ofNat 16838559330306, Int.negSucc 8144971376339, Int.negSucc 1893283921069,
    Int.ofNat 10883631427882, Int.negSucc 17889459819212, Int.ofNat 20279810043869, Int.negSucc 18372849266910, Int.ofNat 11902706455656, Int.negSucc 2724548869729, Int.negSucc 6265531650445, Int.ofNat 13219309519746,
    Int.negSucc 15095899898941, Int.ofNat 12218859429915, Int.negSucc 5465701851442, Int.negSucc 2861071617757, Int.ofNat 8826170262205, Int.negSucc 11065994559835, Int.ofNat 8501824320839, Int.negSucc 2413514486812,
    Int.negSucc 3597743364126, Int.ofNat 7461516529769, Int.negSucc 7446192247956, Int.ofNat 3361835344683, Int.ofNat 1513267907321, Int.negSucc 4926601159966, Int.ofNat 5665195218392, Int.negSucc 2621104117136,
    Int.negSucc 1603898096119, Int.ofNat 3594807286059, Int.negSucc 3432301096947, Int.ofNat 1277080210813, Int.ofNat 1751193377633, Int.negSucc 2871673808469, Int.ofNat 1460197647596, Int.ofNat 105949139614,
    Int.negSucc 1183179371001, Int.ofNat 1053558809188, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9746580404300, Int.ofNat 19489064655601, Int.negSucc 18605551141217, Int.ofNat 17690773224356, Int.negSucc 15816754936604, Int.ofNat 13860200491297, Int.negSucc 10835603986467, Int.ofNat 7705483278362,
    Int.negSucc 3477188691120, Int.negSucc 756106333528, Int.ofNat 5880843946889, Int.negSucc 10677026388785, Int.ofNat 15764128047412, Int.negSucc 19908905636315, Int.ofNat 23321578869838, Int.negSucc 25043746505249,
    Int.ofNat 24866312617312, Int.negSucc 22561174781876, Int.ofNat 17717608557402, Int.negSucc 11261522126052, Int.ofNat 2971782741827, Int.ofNat 5118949167462, Int.negSucc 12770941003724, Int.ofNat 17794200795683,
    Int.negSucc 19711893199985, Int.ofNat 17822160095334, Int.negSucc 12122592448840, Int.ofNat 4414542100898, Int.ofNat 4352053272386, Int.negSucc 11137253832702, Int.ofNat 14682286156340, Int.negSucc 13903722829501,
    Int.ofNat 8729490369484, Int.negSucc 1635453972072, Int.negSucc 5720436230485, Int.ofNat 10314690759931, Int.negSucc 10511105531009, Int.ofNat 7073088746643, Int.negSucc 819782299758, Int.negSucc 5007479774413,
    Int.ofNat 7711364642969, Int.negSucc 7125527468194, Int.ofNat 2880202895734, Int.ofNat 2301706799344, Int.negSucc 5153714584172, Int.ofNat 5424152268044, Int.negSucc 2621104117136, Int.negSucc 1690279486584,
    Int.ofNat 3675484867000, Int.negSucc 3174980205378, Int.ofNat 1384873719259, Int.ofNat 1079254834236, Int.negSucc 2704530794791, Int.ofNat 2123843388702, Int.negSucc 342702023036, Int.negSucc 1409745633533,
    Int.ofNat 1277720257952, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 4374796747597, Int.ofNat 9017471239222, Int.negSucc 9631408354261, Int.ofNat 10737423524729, Int.negSucc 12167648457497, Int.ofNat 13942505195890, Int.negSucc 15968415712606, Int.ofNat 18047289322078,
    Int.negSucc 20206771199235, Int.ofNat 21949077470558, Int.negSucc 23474188950456, Int.ofNat 23963090672938, Int.negSucc 23850783947465, Int.ofNat 22102713759731, Int.negSucc 19453891874449, Int.ofNat 14936850823830,
    Int.negSucc 9602623840480, Int.ofNat 2965073861281, Int.ofNat 3749214497362, Int.negSucc 10216087583665, Int.ofNat 15440643036392, Int.negSucc 18395155719263, Int.ofNat 18933975283951, Int.negSucc 16076968843863,
    Int.ofNat 10938385056366, Int.negSucc 3621574407058, Int.negSucc 3957037869149, Int.ofNat 10305237729298, Int.negSucc 14202093861459, Int.ofNat 14017552700815, Int.negSucc 10599666412097, Int.ofNat 4194103004190,
    Int.ofNat 2923119985406, Int.negSucc 8361339060951, Int.ofNat 11053615866328, Int.negSucc 9294256107032, Int.ofNat 4594078744856, Int.ofNat 1244605220401, Int.negSucc 6439931481519, Int.ofNat 7867611315961,
    Int.negSucc 6086449404319, Int.ofNat 1923355502451, Int.ofNat 3103331813337, Int.negSucc 5419423296145, Int.ofNat 4848607385250, Int.negSucc 2281430227729, Int.negSucc 1603898096119, Int.ofNat 3675484867000,
    Int.negSucc 3057667549938, Int.ofNat 1397690470878, Int.ofNat 566679840290, Int.negSucc 2491586694291, Int.ofNat 2695340724939, Int.negSucc 777221878799, Int.negSucc 1615333538423, Int.ofNat 1490673634277,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11311234001840, Int.negSucc 22838048579568, Int.ofNat 22673303710937, Int.negSucc 22889068427420, Int.ofNat 22644225117329, Int.negSucc 22627165157746, Int.ofNat 22002669023039, Int.negSucc 21357525772807,
    Int.ofNat 19933540199760, Int.negSucc 18182334340044, Int.ofNat 15548107318315, Int.negSucc 12320350012095, Int.ofNat 8322620394581, Int.negSucc 3674227212873, Int.negSucc 1247094053249, Int.ofNat 6480311203452,
    Int.negSucc 11049018270336, Int.ofNat 15138133466151, Int.negSucc 17432155295789, Int.ofNat 18274718393602, Int.negSucc 16657980783607, Int.ofNat 13103708590454, Int.negSucc 7713078730125, Int.ofNat 1107751625071,
    Int.ofNat 5198895673623, Int.negSucc 10777051921656, Int.ofNat 13588445341358, Int.negSucc 13798890774318, Int.ofNat 10716021794986, Int.negSucc 5174615295827, Int.negSucc 1035233358259, Int.ofNat 7034785140828,
    Int.negSucc 10103672728228, Int.ofNat 10190721854722, Int.negSucc 7037495589659, Int.ofNat 1455896993340, Int.ofNat 3540709572236, Int.negSucc 7241302898384, Int.ofNat 7546120136738, Int.negSucc 4572424910167,
    Int.ofNat 578257666756, Int.ofNat 3633240786623, Int.negSucc 5511544302662, Int.ofNat 4249921391247, Int.negSucc 1730449418627, Int.negSucc 1458520245417, Int.ofNat 3594807286059, Int.negSucc 3174980205378,
    Int.ofNat 1397690470878, Int.ofNat 375400911580, Int.negSucc 2348832359304, Int.ofNat 3082700372729, Int.negSucc 1122040195875, Int.negSucc 1780163491324, Int.ofNat 1673205099699, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5750557568011, Int.ofNat 11508420894806, Int.negSucc 10881394626632, Int.ofNat 10262473162459, Int.negSucc 8959333403991, Int.ofNat 7655255471853, Int.negSucc 5599694068935, Int.ofNat 3563387559125,
    Int.negSucc 758723673563, Int.negSucc 1927168217310, Int.ofNat 5249534256490, Int.negSucc 8223169260055, Int.ofNat 11454217482692, Int.negSucc 13967748389785, Int.ofNat 16086992582691, Int.negSucc 17082768285319,
    Int.ofNat 16911956839036, Int.negSucc 15433379917965, Int.ofNat 12287695688757, Int.negSucc 8219532262775, Int.ofNat 2771669018678, Int.ofNat 2476282405528, Int.negSucc 7784292502582, Int.ofNat 11431150538035,
    Int.negSucc 13326422184869, Int.ofNat 12821942941703, Int.negSucc 9652041860705, Int.ofNat 5092320922919, Int.ofNat 890388225900, Int.negSucc 5838016351221, Int.ofNat 9342354301106, Int.negSucc 10139881806405,
    Int.ofNat 7755648078557, Int.negSucc 3808530582470, Int.negSucc 1534808198604, Int.ofNat 5515231119621, Int.negSucc 7243776663325, Int.ofNat 6549067859876, Int.negSucc 2998483549345, Int.negSucc 886882556579,
    Int.ofNat 3965491074249, Int.negSucc 5354700509781, Int.ofNat 3822792518731, Int.negSucc 1110733777128, Int.negSucc 1508520801034, Int.ofNat 3517182628485, Int.negSucc 3432301096947, Int.ofNat 1384873719259,
    Int.ofNat 566679840290, Int.negSucc 2348832359304, Int.ofNat 3219833312215, Int.negSucc 1312904027468, Int.negSucc 1886973300803, Int.ofNat 1807061507675, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3979144070465, Int.ofNat 8147976889952, Int.negSucc 8475389597739, Int.ofNat 9145285283269, Int.negSucc 9945996015253, Int.ofNat 10969228192816, Int.negSucc 12096230249695, Int.ofNat 13220834194136,
    Int.negSucc 14382433402959, Int.ofNat 15196876382475, Int.negSucc 15931897895409, Int.ofNat 15882755561547, Int.negSucc 15613125979294, Int.ofNat 14144138556353, Int.negSucc 12372165108729, Int.ofNat 9230192057935,
    Int.negSucc 5894679622353, Int.ofNat 1537365377096, Int.ofNat 2606310413071, Int.negSucc 6767457053972, Int.ofNat 10081555887153, Int.negSucc 12029533126833, Int.ofNat 12638894298298, Int.negSucc 10940356379901,
    Int.ofNat 8096379847931, Int.negSucc 3428291273327, Int.negSucc 1276212387070, Int.ofNat 5724127904580, Int.negSucc 8802437623122, Int.ofNat 9397740006252, Int.negSucc 8205009116899, Int.ofNat 4475581556072,
    Int.negSucc 210936440829, Int.negSucc 3885727050068, Int.ofNat 6673918678122, Int.negSucc 6699772241975, Int.ofNat 4976593933702, Int.negSucc 1504420311924, Int.negSucc 2238025148072, Int.ofNat 4355747684184,
    Int.negSucc 5006514774745, Int.ofNat 3459218157943, Int.negSucc 459202954267, Int.negSucc 1949280143365, Int.ofNat 3528546496843, Int.negSucc 3596053907542, Int.ofNat 1277080210813, Int.ofNat 1079254834236,
    Int.negSucc 2491586694291, Int.ofNat 3082700372729, Int.negSucc 1312904027468, Int.negSucc 1923972777290, Int.ofNat 1877926664839, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7300013394533, Int.negSucc 14863753402399, Int.ofNat 14549969402948, Int.negSucc 14737835935285, Int.ofNat 14295938692735, Int.negSucc 14277133719452, Int.ofNat 13538956942288, Int.negSucc 13093235414654,
    Int.ofNat 11838545277097, Int.negSucc 10707467007864, Int.ofNat 8747518069758, Int.negSucc 6745226739884, Int.ofNat 4065095210616, Int.negSucc 1253209589874, Int.negSucc 1813812518687, Int.ofNat 4940682368357,
    Int.negSucc 7608928206138, Int.ofNat 10069590188310, Int.negSucc 11242634532605, Int.ofNat 11845600325549, Int.negSucc 10646624967116, Int.ofNat 8686961404023, Int.negSucc 5259382771056, Int.ofNat 1358618495917,
    Int.ofNat 2636716166600, Int.negSucc 6298145217700, Int.ofNat 8300780372882, Int.negSucc 9123882300733, Int.ofNat 7581610268231, Int.negSucc 4787366219588, Int.ofNat 974684935800, Int.ofNat 3011657112290,
    Int.negSucc 5570187512478, Int.ofNat 6831700055910, Int.negSucc 5755875986465, Int.ofNat 3041986492037, Int.ofNat 116305237579, Int.negSucc 3395407090677, Int.ofNat 4866478761223, Int.negSucc 4507215145305,
    Int.ofNat 2822415928292, Int.ofNat 301711754716, Int.negSucc 2744669704285, Int.ofNat 3618922548606, Int.negSucc 3417281300421, Int.ofNat 965520837651, Int.ofNat 1751193377633, Int.negSucc 2704530794791,
    Int.ofNat 2695340724939, Int.negSucc 1122040195875, Int.negSucc 1886973300803, Int.ofNat 1877926664839, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2804350156947, Int.ofNat 5544992811810, Int.negSucc 5201535452762, Int.ofNat 4742086306247, Int.negSucc 3956867209433, Int.ofNat 3096617988163, Int.negSucc 1835778274772, Int.ofNat 589204681290,
    Int.ofNat 1125061241172, Int.negSucc 2662391926594, Int.ofNat 4671751498085, Int.negSucc 6252334318032, Int.ofNat 8185615004083, Int.negSucc 9371492360860, Int.ofNat 10633719307560, Int.negSucc 10859542325229,
    Int.ofNat 10774270792493, Int.negSucc 9577501033273, Int.ofNat 7737006365097, Int.negSucc 5136272980002, Int.ofNat 1869094691184, Int.ofNat 1310304691981, Int.negSucc 4682643484497, Int.ofNat 6911693392192,
    Int.negSucc 8493274864906, Int.ofNat 8352962275739, Int.negSucc 6927686553136, Int.ofNat 4339059554883, Int.negSucc 748907758138, Int.negSucc 2449160589831, Int.ofNat 5313297991689, Int.negSucc 6502914163620,
    Int.ofNat 5996633342553, Int.negSucc 4178327069683, Int.ofNat 877886168669, Int.ofNat 2024611290890, Int.negSucc 4321863463552, Int.ofNat 5171499234817, Int.negSucc 3759446696511, Int.ofNat 1630330573610,
    Int.ofNat 1245090195283, Int.negSucc 3601475815082, Int.ofNat 3647819933406, Int.negSucc 2762670910785, Int.ofNat 392708111169, Int.ofNat 2376405720432, Int.negSucc 2871673808469, Int.ofNat 2123843388702,
    Int.negSucc 777221878799, Int.negSucc 1780163491324, Int.ofNat 1807061507675, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3224552630706, Int.ofNat 6715984237597, Int.negSucc 6727052994478, Int.ofNat 7251303030201, Int.negSucc 7506516521877, Int.ofNat 8206408987944, Int.negSucc 8609860601754, Int.ofNat 9324549491793,
    Int.negSucc 9703282250142, Int.ofNat 10178597838397, Int.negSucc 10279176604860, Int.ofNat 10185206516285, Int.negSucc 9711186145209, Int.ofNat 8727523339686, Int.negSucc 7447144526654, Int.ofNat 5437297615121,
    Int.negSucc 3362166426536, Int.ofNat 600471679369, Int.ofNat 1834314735360, Int.negSucc 4522784870102, Int.ofNat 6436805863640, Int.negSucc 7848377801269, Int.ofNat 8234871824905, Int.negSucc 7422401641546,
    Int.ofNat 5819518284434, Int.negSucc 2979097996747, Int.ofNat 118594057289, Int.ofNat 3004831630188, Int.negSucc 5267520719978, Int.ofNat 6291837392166, Int.negSucc 6186946377893, Int.ofNat 4179940131509,
    Int.negSucc 1720090138144, Int.negSucc 1389318132449, Int.ofNat 3913410281488, Int.negSucc 4831920093898, Int.ofNat 4749223599471, Int.negSucc 2589783073024, Int.negSucc 72519634671, Int.ofNat 2293822169185,
    Int.negSucc 4109727536724, Int.ofNat 3407679464972, Int.negSucc 1686177801245, Int.negSucc 393192022987, Int.ofNat 2772970096272, Int.negSucc 2879195645478, Int.ofNat 1460197647596, Int.negSucc 342702023036,
    Int.negSucc 1615333538423, Int.ofNat 1673205099699, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4668798891186, Int.negSucc 9464184773768, Int.ofNat 9252071947556, Int.negSucc 9288257186927, Int.ofNat 8937063220093, Int.negSucc 8819498074515, Int.ofNat 8227486259862, Int.negSucc 7845762320557,
    Int.ofNat 6889887580756, Int.negSucc 6117758054901, Int.ofNat 4707438358679, Int.negSucc 3464017516109, Int.ofNat 1626040709385, Int.ofNat 32988208522, Int.negSucc 2057151344333, Int.ofNat 3846378835195,
    Int.negSucc 5550016740668, Int.ofNat 6928968539809, Int.negSucc 7632763283319, Int.ofNat 7944491279320, Int.negSucc 7110006222967, Int.ofNat 5933902878092, Int.negSucc 3637065637904, Int.ofNat 1240863340650,
    Int.ofNat 1504158335892, Int.negSucc 3961034054892, Int.ofNat 5500474979730, Int.negSucc 6433169999652, Int.ofNat 5590317639961, Int.negSucc 4161194573535, Int.ofNat 1511882922507, Int.ofNat 1278061221748,
    Int.negSucc 3401489977876, Int.ofNat 5040128162444, Int.negSucc 4589775770102, Int.ofNat 3314151838635, Int.negSucc 958657932241, Int.negSucc 1865639539337, Int.ofNat 3180413384523, Int.negSucc 3959649598464,
    Int.ofNat 2748797544596, Int.negSucc 409483480547, Int.negSucc 1239014836828, Int.ofNat 2837189239585, Int.negSucc 2658296334614, Int.ofNat 801078782020, Int.ofNat 105949139614, Int.negSucc 1409745633533,
    Int.ofNat 1490673634277, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_3_r3_e0_M : List (List Int) := bx_LHB_3_r3_e0_p0 ++ bx_LHB_3_r3_e0_p1 ++ bx_LHB_3_r3_e0_p2 ++ bx_LHB_3_r3_e0_p3 ++ bx_LHB_3_r3_e0_p4 ++ bx_LHB_3_r3_e0_p5 ++ bx_LHB_3_r3_e0_p6
private def bx_LHB_3_r3_e0 : List (List Int) × Nat := (bx_LHB_3_r3_e0_M, 1450502199378688)
private def bx_LHB_3_r3 : List (List (List Int) × Nat) := [bx_LHB_3_r3_e0]

private def bx_LHB_3_pms : List BSMonomPM := [
  BSMonomPM.mk 56 219990443 0xa0d5609d3b3f9494368 true 0x40558ce71d7211348512b8848046439f915e60ff2f8e6aba1e591bdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008faf24f0a0276f507229d6c546ead233f8651c1419aac4224477b9c5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034eaf7eccdb827045ae23010428be273555b4181b74cd4bec80afdcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d290b106120e72ddbe2b3d4b22f338b3a8df24b79bb78b7de34caf580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a34c20920f1534088360d80a5dfe299d1b6bb7dc43436d36306efc32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e1cc579b66e77bbac14f788773b837075a463d03041d745052a8940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e82dd7a4984e26f72d5de8a762ef0996c070d9e9cef36d3a7f7df90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003426f6e6ea50bba3c1840fdbe34d9f87d164339e57586d9e368f998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186739e250e5392d0b0a296eedb9f5312204acfe0c49c4fd4658c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019caf8c30a11e8e50a8282aeb3945d28b7f9be73b5500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009891409eb3c5ed04f58bb521c70c465a7fcc16ed289cacb559ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d9f53dde7a8084f4c58095ee71ddd8d1496dca4fdb1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c4322e3c8b9c270ce94a4a7608f8976557d8103651e372c33e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e01c507be0e901d8dbea3ccd7964aee72cd920cbd8325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c96737d5fd6dae02c130b6f336d93a7c987ec8f64111b6372b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002abb21c3832c4e581465402b91f164104772c735d9a0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029b9fb75fc32e89d068dafd0a5e61488ac42a00b45c63567f480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a40d4de68b3627be931c7b57e303b4121683b63ae70cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ead68adcf4530ef0da16b1950108ce6aa4cd78d475ac78b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b2b3eb3148d2bcaec8d5c78b05f45c117e3068cbc3f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea43ba313617b23d331bb7c623d32b074e38ee87968f7f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135cde653145190787acf7255704623ba68784b856a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a36a7e6a4f252d02a3ccfaa3629cd53dbc6c8f1effd4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059ccfe3ef6477f76c7ed1cded631715b9b8832af7c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c89436ee62d8f1b0e165dc4cd694e09124cd12b86410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118959ea2693ef832e468af38840e58f0dba234c8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223c113715daad4eef7d6b3986973e61ebd9f21ce7e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025e3b5aa5468ed0dd8c17779ed35903dcf82b7f76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc884a91ad57e05815ab7b09bdbe192b32c2d70cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003972c0fb6bdc65bbe8be81892802ab2a235433d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114f307ae4e5dfe352a614c4a7439d71e8f848700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d7651a91e3451d59bd4442a0e0d4bfb8c0370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000828b04df55a31ed5e47771949adc1a41cfc6eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e453a7e1a824c00fcbbb71b274a05c2444b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd1d54793da8316c4ddd88757692c85fe9b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183dba4280304411ef0c3de841ffb8ed1d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcb9a90e342b596033cf032218c3ac0b66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a84b927a9c32b20f1a253800e4a18c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023300c9d3b77a9e9cd235dfcd9db6ed4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020948b4b0fbee75485b0b362c3c8424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ab8c49ca897fa4cd1dc796875b8dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c00a76b20220f4e21939e9072de800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a69df9bc14b765a3a2b0fe4e7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000618a8e83e62daca1a48865ef14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054576757bc7861513099c8648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003475d5eeef15b2cbb4128b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171cd34a2aa717c8ad7f9a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df0a9f0beeca0aa8c81 0x220e7bb5b2f7c057b6ddadcca24a59a42dc13718d116a3cc830f77c0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019304818e3645537f3cfce3a6a7fff59f3b77f7ebf4db147e5a1bd3c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058ff9d7ce63eed1364605e1d74a3d16346d2d0492bff0fe68d7ef1078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097f0d64caf794b78fbcbf54906ae231e09d3b183d74bcf2299f77938000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009eb823a674677534654d54ddb0c34f0c7321e861e25b0ed38cdd76c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000771138ec12c9432a5c197fd54d1cdb426b7e51dc54ed861e0e5b2e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047ac645c5372537719ba153f09381551fedc191b35acabda9adef80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000246fd87c620a35800074dc09962b5d1e88dd7c2a6ccd2ec3ff002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9fc8d53c70d3f0ace7c5556c00ee62b525858e93700830c15e880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290400916817e6107c82b9e492e9c7e8135bf334b769480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005889f150c605ede1d1fef655c7298b9e2180e073ff26886244bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000543dc128f0801df45ea53277d69f2d8eca0570672472e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001975a986f558e4bfa0b7490f68ff527d2b31c97f31c29b7cc2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8f0b8de6dd502168a36900c6b4d0fa7dbd5b3607e80d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e3f76ee136625674d9ac39f71d85b1219ec3eecc69f79ba2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003657be56dddd4d82f51732a63b162ff663f022499d93038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001178de16254f11ce3aab9d0f68543d45c10cb1349dc302ab98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035af4f9ef4eb443192254f9e0171dfce8edb033962f6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296a47fd77722d729c67b7394b3dfd78f945a5172876cc42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea30435f2d26f5b8b8ab4e93ef4a2e0f2940d20d49ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e34b9ba7d95c9ce57ff621ac66fe509c92f7c657af05dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af9de2528f246972a9fbdc044fd1743bfa9a950d36280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000751e17a00a7ba25bef559e009c49cb31b221986cb6da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299c90aac451fdbe6ac63fbb83b7ffb542896c429400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a33dfc2d2696a9f9b5154bb4045ab948ab270d89778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bd95a70e2f8ca4ba6d5b3a3e0c702f35b5f151ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f671d30f8de1cf52903e34933afc51a89110f4bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2f61bad050f63fd39fa0b91a43e15e4ab8caf720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005abe83c9aedd7b1865541a59c7507a908a499e36800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f845127bbdc5094df9a72f60d54204d2d6bea40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031453a4f0ee6ca79aea8f3f249859f7fc6fd5d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df0079b824eff6353b631fab1e99fab4797b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001414b529bcfc7c68a223d454f22e35daecaebc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c51eef455e9e54f3738f87ded2b4a215a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060bf3c175dbb14ec235a0389eb6f71b37e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ce56c1e292ddd04d817b2ceffebfb0a120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153a10ad9a34484e88429e1c664820f6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011bf2dd98517ca76d5e494d91218811b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000359bc07eff1359b552042041876f35800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000351dbb5009b41f4bc0ba18de25a44c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e6de601f44654d4c0ed4f8f26bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dd9416f4348838b1e49ef0980600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067fe2a65c36aac3df24838246c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000521b4ec10b588f76b8c9b516400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000350cd5c08aab150889318af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001658f61636385ae538f6f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9df336ceec938dc31b 0x4985e7faf9eeb017255706dd6c7b4a5a5cf9b09b23cddde84c9fc82f072ca4f076949e7dc935e085930833a934042fdb 0x23a719ba1958ff95e14e95f2944bb88332f9a1664a864581aa676cac4615aa299cf147c0b8473b15bb8da26ca8d9273f,
  BSMonomPM.mk 56 495509159 0x78124e0a9a3c26d6e23 true 0x48ab8afeab58cffc77307de5d06456e68d33aa0d1501a24d1307faa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034437a7ef18e123541a939178c3d3948e9fbcf809f143b6bdab0019390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0037c703b33fb6679ebee8b26e36edbd9afbdaa5b5a3e39921df4d5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001146440beff870808300ed82d1dfde39e26371413dc4beac01fa5e20e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa42a1b131c0029db7d2b051da7fd90cfe705224da7214517c6530660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095ed67f8315edcbf1d196ad14c57716bc1b3437e877d4f472d4daf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043039487260e7f20fe133498ac5070bfcfb58244a4a2e52d6d4d1c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193954d17d1a181698080d85fb0b389075106908efb95b4223233a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008befb988d0f44cfe2a014410ee649d014e2223a7420697f1654d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7beaa866765bb438f9b8d1b962094d6db8df89d0fe680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0c63d56b1f3c21d0d670f9c8ebcc4085d8a8cc2b5f0ed1eaa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e1416d102c7030f0986591938d5ed25f35ab6cdbff16200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc7d6a68136a9f645ba06ab6cf0e2ab794baff596c57e8496580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a902e69814108215c0f3a4ff05dc4a6be3a154d5990ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030980ca118064682b58f7f776d80044d53694fc8bbdcbb25d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000164fb04c3c8487f30096620092377752ef4c65210524e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000966f12cfc2c7c2bc3e5be81f4e6636a577f5326308e1a7c68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017955bec06774135bfdd1e0ba1da2bdd6e63db9aa3d608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017645ffbe874b97ccfca4aa7481338aa8d8258237ee4cb10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e63bfe704e53302157afc50fba3e6f2be0ebe88a79520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e749c176761c1701fcd689bb957cfb3451429322b14f440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005823f5c4b28e019f53b31b49106b61f83fee8172d3b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000493be1d49258a81b552847cd3886094c5a0adcde7db120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000164e2cdec4cda0eac73a3dcf7a681d81694917ccca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b0ab3d68183e9de3225938f7d46d8c05d1cc258c114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003db61f819642878c672021d5a2697441ec1a83d2e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000587ccb5e9444521b1a9ca50a09e50dadd030e5655e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076fe3cd762370507b3e9f0f1c37201def4b3434e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000427cc544a8bc65d0c0809d63a8177b4940de191c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a169c1378c07f72f63c6f60175ae22b2bfb5b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002611b6e6becc6184c85bdf804a0bcadaf7b98bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a0c4da4e5286e1e78e92aeb7086a0556bc1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105207d30394b06d7f5dd2a3b25fbd7d3bafcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000667fb91f5be109bc19bc14c31b3c58401cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000521fefd19a31af293fde12137f15f77f51000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ea423c6a0c7802b57dc1f5829d20a22e20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128a1f0c1a97c9d1676eb891efae10e338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0ff868d299dd302c30eb2ee6f6baac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002efa8307be67da71119219285969104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac8035c533283694ba9316244c0bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000509fd33da61800605b17602bc93d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b94f8324168bd0d1e92c949fda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000556ada889cfab96e63caeb0a74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041ebeb50e66ac0dc87ae912d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a911cdcdb35bc8a428cca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013311ca8f3ee355397b388000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a325aebbd5b3c0eca33 0x8a954fb4ae7f2f81139ead5b0bdc5d0fea867d5f09839cde859f690900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ee1a215e2af6364fe6e51832bfed5e4dc4b6d89e5fdf78b996898d3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b8c9a46542bddbb8c7bbe69c9504f3e8c4b5baed67b363fe85738f320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eec532ab8cccd4f8a891161ff8fd61283ba01b054f88bb66831150fa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011715ec13675612e9ad3550483dbc903023280bbb899d89481c1bbde200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca70aae814ec1ab4c826073909a3b93fdd48d9b5399d237eebadf7cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000672ef92ac335c750e97cfeeab6a9c80ea1e6f7dd30f32e17cec7aea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029b5ad642260654c829b34c727be2d203b95c63f6f0926009fdb1c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef77a64bd726142b60b2842258267b5868a79fda0cf0e9c44066800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505a2d022ed105c5187de84ea1e6111ef1098fe58d1a1e0775a38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072b4221aa3022807835440a544ceb89f09670dcc6cc7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001877865ebdb3053c34383f290556c4ec1f6e995f5ce76ec6ca2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052f17d66d144bc049ea683495b3c73bb1f67c5e9690880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006625d9e35d88644ce770b622705571bd45a22101e4fc956f09000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f4477b595ee2da30aaacc3513f18dc1e81cca7af4de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f441ca9a6bfba55f4e2d5e3dc437113e0d15fc8d85ab7230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018bdf9113cb83ee1b07478946e40b724a7ca4e6dcb2d2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cfe75f3dcfc2477b670c7e769fdd068d405124081efe8e700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139c451971657fc3b8376965b5c0266996ce0ee87c49f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087ac7f3591998a0dc9566d861dc153291984e0b49325788000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000966d242ef9f0d63339c019ae2ef28c49a9de3c444ea40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f03ba99147dc0c5daee5bf17a07d992b13b1d4b48c09d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e94bda23f1fb159caead7f855c7adfb4228cd9fcd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001509e9819460f4e239b54a3310e542066ba9aacb888a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b67fda8dc2ab87c2d5fea9258aa54e34b44a0bbe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172798c57e2a5fdd13af4f13afd541ac6b89652bf668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001664df61fcb3bf56c0f265b47b027cf373e5d2b4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d1a59a82a2106ee104f3c309e7f8ebc1bed1c6aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000243257f4026fba32b45c25ea788f15656a8d82e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d068898dff535641c6c56c98c9ee2b749339cd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029351c729a93d61549611ac190a01eff8bf2e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006780c507e179b3638fade3c4a386401723b73c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e4f193618de67cfb8ef9893966a7c8359e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000261b6b3cde7b22da16dbebc7665c0ffd9fcf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122801826012f17547ac027a8a54989fa220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2e87d17a77957bde17774263d87cedbdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c209d7e04d583eb702aa205ed37dd578000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee6210d73ae6c0110ff7c2460ab7b7d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a16aaf78c38a03f36c8cfc1da2a1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040d8b6dc5aafe2fe920e21ba9ab91e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d4f5102ebc6d7fcb001133c596b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005910b6739a25a37934f5904cd4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e549aa27472334b5074a81e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044616822aee2adde659c1999c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aad65bd463415776089d66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b689dcdecb5d927aaea4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1f70c10d5b5997a895 0x4bfad434530e77b7fb25964fb87061b830a505aea55752bfef624f82e55a593818c290ca985bbaf17f9cec6c540608fb 0x9defe64d666df56f33b2a2b8b0bd4b164e5a31ca81a2ac69b8885644c5f280a02a7d1f5c04acd004c16aa304b631f759,
  BSMonomPM.mk 56 61939221 0x5e3fdbc87cc2a39fd73 true 0x154e9462b5de46f27bce08bff0d3b34e142d68ac54d81436a7d3a58f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030ff9499370b8857ad31cbf7331e944701102d387d23813d646662ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012cc01b311d4438f3cdee159119543ea3f21a9cb2c0eadc41828180da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f10fb84c69041398424a8fc3ba92f4366d2dfd048239d7f260b160f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000424d3035db3c862dc79fadb9d3e5186e02d489f3bfe8590f06b5cebf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f4e8e4d47099c1a3ff3dd1969c78a3980aa88ad6c84e189240d8cf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e34b98efc24b0e3e6bcabae4a316187d632f571228d3233da8a0250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b71ca39396edc4b714493932864a882dd132164085e98304ec0d580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7880d15ac5a69931819b3d76fe8bae52812ab62155afc1753f3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056c8e4079f19906f20b164fc9380ced0170bdc551deb44de656f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013200ef758729a9bbdc28bb84031f993a2981019cdcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c61a1c1d589efe1fb52c849d2057794abdf8507c0f07a8092520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140b458e999e5c3d70b6ea5de01ca44c971042ac9c0aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077e309d1b0ca7f7706ed62d6bc4dbc434ddc985edb4595b98e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005452d2708f4e42d0610aec56a34a20cb618daf4e6f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000197ab544c6d24b3ae0e9f904c9f70963e90f47f880f9d9ce7f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000947cdfc2b7dd5e3fae0a853f3bd9546d2adb9ea752a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045a0854350a4a2a1d657bb5791dcb30060d14f00d7ad822b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008882f91a156be9c132697ca1ac80c1420e8a15655e5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098935ebb51afc40cb75cfa099795eabecd2090dc730bee300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049ec5a0b7a246e768a0f752d5cb3ecc16e824e7e9b8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b2ac24af09aed7834e5fc5f28d54f095f3a6e19755710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195f5fbe3ace199fc5fa56181e1c0e62e35f7fc9c0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173cd9c58950a7aebc2d9fc9347a9bf75ccc12a30b1d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c86609ef77f22f94c2e3a03dfe43f7fc1a90a5d7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001980bd3dd0ec4e56a80c3f590cc190060db30cb67b58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6b22b199fd60a134ff7500b950df7c96301ba680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015d7825ddb8cf604a608da4f036695377db9ec900c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018fd6c37359a305b65bf400f2c6e4c1d743fe5d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e65d32a9f6635111c2815a63f4cfea88ebd467c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e494669132c5a49743b7f0ebc13ae5a4623e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072cfe8988aa27e52ae1545ccaf8dc316ba72e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198ed45c36b9f6016045211ad73a0d9c5ba1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a4c16b6a8c532f865ec07fb2bfa46a9b3220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eca139f5827f6cb69180af506c54e585de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b335abad31180cfc35066dd491d3b09ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b364e378dc075784e95a8dd3013a9f280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020fd869563f8498e6e3b2d94f0911dfe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001656f5a83f0a9400afa8288c486c9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040e6794b1ade7601b78f660909e5d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033b2acdbfb2884a1a2214c3cb42080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505265cdc3f7487d96a99f8d2390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ef5459b9357b57cdae59d5b14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036dbadaf584b152a412285ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fdc6ac645a67368710abf500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed17609105b95c9d9764c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e4664e6c8f06e0862a 0xb6e88803731a31469281eeed6902a7a789877cb927f306619b990d1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c06371e9f1c6d70913a9107501799bf850b06c49675c63fb1ffab8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002073a6bae793cf066e23b9ff100587f6d2d8b0ac9554c01f7e9daac0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b38fd5662ec4b9c61a3c5f04932f1767f795ebd9a5e22592cd77f54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004369c57366c19f00b27dabe07886c470199c4661d9c6ced10f08f4b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037a3c916cb53036e1450f24a731379776c0fadbc6e17efc18f02ac40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002479315681869af4d13195ed444e51bcdfd475635d8d39b4001a9b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013b22585357fa53327e4053eb6fbdd06378f8177691e4267b0bfba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c4a79de701589d8808fdd6bafe62c6d217d8039c8bb5d5386ca8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5e49a0b99cfa7e2dfee76281bad43294477fbc7486000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032f60c144f15b543770b250d1f46fdbe80ed46dbd85c348798680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062a42e60879082f67d1f44162d8d7eb21baaa166f4b2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efb53cb03d8dd860faa51387240deb8ccd17183317763b7595800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ecd7d27c08a5ab1293d20cd13a9aa0815f97821f664400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038cb4ba9d6f4c38cdf011dacd80c5fd5d81218f0ed48c565d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007aa363c33516aa308ef1b123439d3b9251a32274b25200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad2a2cf9ce553ce3e4ae306afee78975e7732899272c4b4da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000990965a5f922d82d90e48dab6048a47a3efa178dfedc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7e457c196e1937d52a5bd3afee84a6231a366e4b80e6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ac088d173c94a3f83a08a031dc0944345f6e2f75bd900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033ecc8c3747c2ad83d595666e470a27b56a783f0e2ef5300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002db17938e68cc74075857bdc5f01422a5c26d33d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000511f788fa32102027c97ff07997f99f15c2c40e94526e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb8b3a83033f6aae446aabe6051516f1b6bc31c6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000645e58e73c2ea317c4392fb4e680f430024032847bf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002640c388f2e2c814ad4b906d3ef2bf6d92ef6624380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000617432adc335f54a62a27f727dfa9c71c2cae369b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f693ed788eb79034f2adfd7919ed02e542490d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000495e073ee3d6536dbd3c13b7c0c65aff852d823b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073142c23f1901182f5bef8faa4d30e43c7f2e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a287b8f7a52c4d0a9c92d20041e1a4cf5de1e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000748458da1779a26121db8ef3f2693f2cc41c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121f27b1ca562c86d282f57b0fafd90239468c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051a41e3bca07632c009682fc1d1663c8e5a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ae90aba541c04cd49c4fb66793fa3d67dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026bc91cf132dbab5ec741661e800c19f0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001429aec5da1d72c2f62fb331c8c4161f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfd461c02209e90b099a59b86057967000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030cf25c0df320cba53d67e878bc1384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002482fc7498e9be3856cc231ee580b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ceea9a6b3044edcba87a55ead59800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e6e187379e9b889d15bad6992f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000487771a62dd76a0301d2d5c1d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033563c2f2dd0e034c6ba5959c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021509bca16128901ae4610500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d168ccf080bf0b72983040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d7aa892c8f032f685e 0x187189018492aead21cbd6b45f6bffe8061c0fc132acf3d2792a9dc51ee23f4bb5cf09e437dbb920380f9daddfb9a9c6 0xbfc99a98b6d7b842be70cc2d49d79ca50c7f3ded9534e05346b723e83939749aae2275ad3b30ae5bdd8979a97989972,
  BSMonomPM.mk 56 319939665 0x475bc982c6dbd7d374c true 0x5d959a6bcb17713ac9f0808c55d83c65c3897fc91494c9e87970b0d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd1d75b52504a328623a43a6fcd4fbd52412bcf4a25b0213e0ab463cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048e8426411a65d5c1386e28f57956421b4dab9ef488a3a5ca132b31df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b415fb1106d419035226cfde009c0ecc54607a9a809be236444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a11f37a57089a4c4083e442e4eacd4d941bfc9c6f90486db452ece68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b62148da7c95111f32abfc37c328494d2bf541abc9bde69f9f304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8ddaadc4a988b3a92c989a0d794dd171a65843e93924da88f973d8e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b462406ef2560061bfefe38f2c9b71887aa6012f7c1335ac6f6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7fb26a17b33f7fa686332d51d40cc68a8df2e0edfab9104077116c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000339216078e93fe1093db633366aa01981edb346fa16e07480d9f91000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b1d59237e2ef94108d12ba58323169db80ca02d9e55f83e16ab5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c4fbc5a4e77510d938e1887e3ced00579b620e94cea6dcfdcb69c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001223b27e442db903eb867cb746b9f3a6169fe3edcfcf72acd2d23e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000467d27f2d6cff834c2c2d8c82bc18f144de770f646bbd26b9207200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041f54d68095ada270786e61499973b219bd583ead43fdb0c4d9dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c8154873533febe3e64f8b67d9640ebf43189f683aaf2e6947a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b25270bc90673350af69bcbc9abcc8bfd18a1a5f1dc500ff4ed8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145cb0606447da19b8af33d4bb0b8a9702ab282b18b262e6c9a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ddd2ec8bbf57122ed03e62ab0410f78cf7e4a801ffe451d6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000703b12f9ed245ab20b82bf203fc2a97c0ccb41ce703b1b925200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002422d353bb9b785ed752f1f7476804112289899ef002afc450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd72b26a465809203bfb75fe28a9c7d1f9d7c10f7157dbaac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c759814651f8ddc537cebeddccea6f0b5caf6545fd9ada28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000637e95c45d07c28849953921ca4cd47f54c84d33cc0839a320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b13428110bef7e80e6adbb4617237178d6c7ad1ba3f22c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010639829fb380543c140777fdf25cbd7c18cd91e5c8af68800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000233a68a8a938e21922d39524d77aeea9d287982c0bae4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000224312cad283b4f7fbfe0e185c90375a1130616d11ed8b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e573fb29d3aeefbd8c664ef1722b82e78ce3dc0998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c82cf39741423379220c1717a521cc04783aeec5dae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cb3fd6c3dadb077b1cc6b48676e3bb350bfdf17640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a4c412b55df6bdbf200c67eb9872d9223709e9d07700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014886bf9f49814cdd241b1b975eb93bbe51afbc99800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c2f6696d8e6683aa39044faa30b012d02237888ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002db539df5125b62b5124f97eec17edb075a80eee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c8b678f4e840f7c30875cd57a3ffbd92fc216e0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476add7ef6b309cff7598508b43ff132c362510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b8e2f37b3b4cb0dd9676d7b61ea9f3c2b687800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dedfecaeb587c6616abf4407eaf189d3c66b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a6f7ad83fc9ac208770795e89c4a5cba0e3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ace313776b33b9676ff719b774541fd5ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057e23b8b7d1e72ac882371071846fffd05a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e05ec711d1da1bfd131e559d17ff51562000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014565972e55cc93e088dae302fbd79e0780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f98f1dd2eed24985d9bf93aa4b4b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326895886f31510f2f29f941ee10eb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020573cc8335a9efdd1a9582a94de240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec10026e69a9f24457597ca304d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000397edc29bd87c359990df31378500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046e6d8f44f7f48dd3878d234f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f1c94395b563922b69840e9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0e0e88d5d969b757dc19700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c95fdb67edf735add5a6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f8d307909762dc5503 0x3125f89191741d993757268d09954753610c9797e851eae5ceaac3020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000236cdd6bd2d4a962401c75e42ae3bc73e80cf7badc52488c8e9d8bea30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000772c8f73163cabac6095dde3b30f45b02f32740ef4167acf9d57947b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009862a4ef543c44ad516fa29bfdaea4eeaf662dc393b5e2d1c9776800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b942a415e656a38728e968f815f6fa0f7c77cf989ed992173ce701b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000839c7a173f01a035c7a14d71e51aa23b1544af3e846bc50294831b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2914bef7a1cd9fb8bef235f54344931407a9e3264442c8afa5a22c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220506f7177af090dd20a37755d4a00ca1e572ce73bc55e152af6540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a094c6c8f970ee6e664dcc11d57c0e09af8f68e8f9c7c85065f8a900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000430a607b73da8a029467d28afa06a2de271e500e04031c1e19b56c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c33024cf684bd838824a409c5749c1672905468617f52e21b5b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d470f1b4f8f3971345bf09c9679aba72dbc4132835073ef4198c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fcd8db96e5b5ad6a14de29c73ec895a3df42ab9b7cf5a64ddb2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a7d9ad4dd19255eea0b9eb8f647f8b2f34951e3d68bea55884940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c18925b71282b7d3139118d5deae61c413de5dd15c3d3a52a8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f40dfafaa0a5ccab3bcffac810b4181de0aa70df5838896f79a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000420728bb8dc88f9a153cf17def7871326128001eb71e71a84da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5c36b0530153992a444f289fb279b821161dd3addfb854043e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076b501cb03da8d3cf4bd2d60b505d0e6fae26c02b1f5714ef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bb4e1ff44c9428474df435421dadcf2b67db219f2de52720b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a55519f218e3fb6f04975a16b66a6ed9d2182e517febad980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e08b15000d2f872a1425f1b45462cc4282447aaa4ffa4378f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b41ff3a885d0b9854305f6db7a5695915c03378455d18420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299275c156ef5bfb20d713e379b638d50b6815515962de4d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d21d0c40df50d1fa535efef6bbb2af57213131c9054e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006190def09bd4f529bdf6e9da206095f60cba728794d0b15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000872dcc8267b3bc7e9c8b346ef7cebf187035b46ddf940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5a88ce421a42ca30f450f05fb28250bfca07c372eed700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f51aa46d9ec0b91f9b145fa04f81ae1f7ae7e5927c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bb36bc030f71e8ddd3cd9e8fb059a4ed0f716587cc500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000309fddf74a5015143c16bfa2d26fbd5a1a42ad651800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013670ebd23e434600a5cde137d74c84f888f86de3d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffcd0d759311118fac6fff3b2c2578621cee5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118b2694f9a644fea37eb34bf06d88f4d8ab8715a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eef66c36d05fbde7a35021f6b3049ba72fc52580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3500518dd22a345471502609b121f5eca535d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013839c932110da77ed83e6f28acf2c93938f7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066bbfda5d11a8ff265a3a3c36f3c58de8916e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011bda36df7f04774795e485127c944ee80a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e387bafe91cf195fc8d19f38eae2edadee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0d480c154813eb337f69683d8cc4fa77c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b13cdc1e947c9cb44d92bece7ef961bcec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049483ad4ca57aad8f00aa7488242d12900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c7bcfd21315504c25d532b0aa82cf600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001335bff20fcd8f1f71ec2de82ec04a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000430c0d6f6bacdcb5ecd77842abd4020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ee69c4dacf63ecba3d86322e1fd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050b986122a92dff9dc610b606da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a2c0674211e1f42d7fac88ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000339a735f47f59cb1ba9ac567c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d39968a2cb85819077f73600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adb9d1b56a14928572fbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b2beee90974fca70f9 0x6ab0fbf593a2a9dec5e9a294fa9e86383695146c92ac8e77c37d388ef9304af884a03c70309a497928ab0498853576a1 0x336444d9aab6e9daedcaebb43dd141e30383ea1dc9e83abad8a07947066b5e26b248cfdccd5f2e6ccc00c8b389df43d5
]

private theorem bx_LHB_3_hne :
    (bsSlice 12 4 raw_sep_bL_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_LHB_3_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice 12 1 raw_sep_bL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_LHB_3_r0) = true := by decide +kernel

private theorem bx_LHB_3_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (12 + 1) 1 raw_sep_bL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_LHB_3_r1) = true := by decide +kernel

private theorem bx_LHB_3_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (12 + 2) 1 raw_sep_bL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_LHB_3_r2) = true := by decide +kernel

private theorem bx_LHB_3_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice ((12 + 2) + 1) 1 raw_sep_bL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_LHB_3_r3) = true := by decide +kernel

private theorem bx_LHB_3_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 12 4 raw_sep_bL_cH_2a_uvs) bx_LHB_3_pms = true := by decide +kernel

private theorem bx_LHB_3_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 683 = true := by decide +kernel

private theorem bx_LHB_3_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 523 = true := by decide +kernel

private theorem bx_LHB_3_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 352 = true := by decide +kernel

private theorem bx_LHB_3_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 354 = true := by decide +kernel

private theorem bx_LHB_3_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 356 = true := by decide +kernel

private theorem bx_LHB_3_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 366 = true := by decide +kernel

private theorem bx_LHB_3_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 353 = true := by decide +kernel

private theorem bx_LHB_3_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 347 = true := by decide +kernel

private theorem bx_LHB_3_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 352 = true := by decide +kernel

private theorem bx_LHB_3_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3.1 354 = true := by decide +kernel

private theorem bx_LHB_3_hj :
    bsCheckConv80JoinFast bx_LHB_3_pms ((bx_LHB_3_r0 ++ bx_LHB_3_r1) ++ (bx_LHB_3_r2 ++ bx_LHB_3_r3)) st_LHB_bxc3 (683 + 523) (352 + 354) (356 + 366) (353 + 347) (352 + 354) = true := by decide +kernel

theorem cert_LHB_bxc3 :
    bTube2DEq (fStageBCxChunk false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs)
      st_LHB_bxc3 = true :=
  cert_fStageBCxChunk_v10 false 12 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs lit_pURev_bpH_cH_2a
    bx_LHB_3_r0 bx_LHB_3_r1 bx_LHB_3_r2 bx_LHB_3_r3 bx_LHB_3_pms st_LHB_bxc3 683 523 352 354 356 366 353 347 352 354
    eq_pURev_bpH_cH_2a bx_LHB_3_hne bx_LHB_3_hp0 bx_LHB_3_hp1 bx_LHB_3_hp2 bx_LHB_3_hp3 bx_LHB_3_hpm bx_LHB_3_hs0 bx_LHB_3_hs1 bx_LHB_3_hs2 bx_LHB_3_hs3 bx_LHB_3_hs4 bx_LHB_3_hs5 bx_LHB_3_hs6 bx_LHB_3_hs7 bx_LHB_3_hs8 bx_LHB_3_hs9 bx_LHB_3_hj

end TruthMines.UnconditionalPrimeGaps
