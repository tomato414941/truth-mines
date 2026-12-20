import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_C2b0
import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_C2b1
import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_C2b2
import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_C2b3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_cc1_p0 : List (List Int) := [
  [
    Int.negSucc 57087772255246, Int.ofNat 109627903618686, Int.negSucc 96812056006136, Int.ofNat 78015826640169, Int.negSucc 56451031372771, Int.ofNat 35505032982105, Int.negSucc 17975768590887, Int.ofNat 5506800900008,
    Int.ofNat 1617113609914, Int.negSucc 4271845983587, Int.ofNat 3998559755092, Int.negSucc 2416167928982, Int.ofNat 759216505223, Int.ofNat 327448420788, Int.negSucc 732223480612, Int.ofNat 661292225468,
    Int.negSucc 400980976297, Int.ofNat 160032481079, Int.negSucc 22015170759, Int.negSucc 22885175318, Int.ofNat 19712909902, Int.negSucc 6420174264, Int.negSucc 841612073, Int.ofNat 1509287713,
    Int.negSucc 161070181, Int.negSucc 485751555, Int.ofNat 252122572, Int.ofNat 104479388, Int.negSucc 113270024, Int.ofNat 26557488, Int.ofNat 55348645, Int.ofNat 12612603,
    Int.negSucc 63770139, Int.ofNat 36357358, Int.ofNat 2280536, Int.negSucc 88249482, Int.ofNat 82993109, Int.negSucc 63304588, Int.ofNat 1375801, Int.ofNat 73077543,
    Int.negSucc 114650538, Int.ofNat 90118863, Int.negSucc 4120069, Int.negSucc 81880026, Int.ofNat 151738186, Int.negSucc 53198783, Int.negSucc 89311996, Int.ofNat 64708337,
    Int.negSucc 117731864, Int.negSucc 87467193, Int.ofNat 205120275, Int.ofNat 171946083, Int.negSucc 70743820, Int.negSucc 95249073, Int.negSucc 8759091, Int.negSucc 8489607,
    Int.negSucc 22607124, Int.ofNat 17539191, Int.ofNat 46349433, Int.ofNat 17319032, Int.negSucc 22601468, Int.negSucc 26369768, Int.negSucc 7639633, Int.ofNat 7067292,
    Int.ofNat 11057441, Int.ofNat 6209408, Int.negSucc 349387, Int.negSucc 2604084, Int.negSucc 2294866, Int.negSucc 1345896, Int.negSucc 185171, Int.ofNat 186213,
    Int.ofNat 172177, Int.ofNat 142238, Int.ofNat 36957, Int.ofNat 9490, Int.negSucc 893, Int.negSucc 5014, Int.negSucc 1170, Int.negSucc 1299
],
  [
    Int.ofNat 22002486638375, Int.negSucc 42008094442082, Int.ofNat 36405644023716, Int.negSucc 28267356022720, Int.ofNat 19084536745766, Int.negSucc 10406546670675, Int.ofNat 3474114821892, Int.ofNat 1045678229873,
    Int.negSucc 3140107410906, Int.ofNat 3332968370288, Int.negSucc 2423197275282, Int.ofNat 1191337983113, Int.negSucc 181239488912, Int.negSucc 378081324792, Int.ofNat 519116241288, Int.negSucc 408963790163,
    Int.ofNat 224223230273, Int.negSucc 76882694217, Int.ofNat 1403519706, Int.ofNat 17975654618, Int.negSucc 12096306262, Int.ofNat 2983259099, Int.ofNat 995262629, Int.negSucc 1015424703,
    Int.negSucc 16268341, Int.ofNat 350534287, Int.negSucc 100057383, Int.negSucc 106152498, Int.ofNat 172337630, Int.ofNat 23256899, Int.negSucc 62652262, Int.ofNat 115602572,
    Int.negSucc 80837886, Int.ofNat 6992996, Int.ofNat 5411800, Int.negSucc 136094620, Int.ofNat 142809297, Int.negSucc 139513951, Int.ofNat 25906735, Int.ofNat 138236955,
    Int.negSucc 236134452, Int.ofNat 188424676, Int.negSucc 8555504, Int.negSucc 166687167, Int.ofNat 302880811, Int.negSucc 103767052, Int.negSucc 180850842, Int.ofNat 126329533,
    Int.negSucc 230476768, Int.negSucc 174619839, Int.ofNat 408993002, Int.ofNat 348161536, Int.negSucc 146791023, Int.negSucc 193284043, Int.negSucc 11033964, Int.negSucc 20256592,
    Int.negSucc 47094063, Int.ofNat 41021253, Int.ofNat 89857794, Int.ofNat 31589241, Int.negSucc 41348670, Int.negSucc 53765092, Int.negSucc 17206038, Int.ofNat 16569207,
    Int.ofNat 21894645, Int.ofNat 11121604, Int.ofNat 237211, Int.negSucc 5331415, Int.negSucc 5001418, Int.negSucc 2287928, Int.negSucc 491621, Int.ofNat 325269,
    Int.ofNat 436518, Int.ofNat 222175, Int.ofNat 95584, Int.ofNat 17624, Int.negSucc 6981, Int.negSucc 5542, Int.negSucc 4835, Int.negSucc 1474
],
  [
    Int.ofNat 108992366594329, Int.negSucc 209113980673466, Int.ofNat 184214487452225, Int.negSucc 147971262274321, Int.ofNat 106822079313155, Int.negSucc 67340400532863, Int.ofNat 34711009803960, Int.negSucc 11739012094545,
    Int.negSucc 1358501861288, Int.ofNat 6413812313479, Int.negSucc 6305847165198, Int.ofNat 3904398975218, Int.negSucc 1316388825382, Int.negSucc 390730373159, Int.ofNat 1037727925111, Int.negSucc 950491958353,
    Int.ofNat 572565441441, Int.negSucc 221636410750, Int.ofNat 22432143924, Int.ofNat 40045252450, Int.negSucc 32886488021, Int.ofNat 11408361136, Int.ofNat 391120954, Int.negSucc 2150273957,
    Int.ofNat 338918914, Int.ofNat 617411972, Int.negSucc 306258773, Int.negSucc 146854984, Int.ofNat 285415462, Int.negSucc 15863049, Int.negSucc 89107949, Int.ofNat 138833557,
    Int.negSucc 78840943, Int.ofNat 61501, Int.negSucc 3287064, Int.negSucc 116472547, Int.ofNat 129909762, Int.negSucc 141913022, Int.ofNat 38261485, Int.ofNat 124601465,
    Int.negSucc 228670264, Int.ofNat 189226879, Int.negSucc 12428692, Int.negSucc 159817937, Int.ofNat 299078554, Int.negSucc 107747240, Int.negSucc 180375056, Int.ofNat 124317407,
    Int.negSucc 231465040, Int.negSucc 165293040, Int.ofNat 415803539, Int.ofNat 341808268, Int.negSucc 155580166, Int.negSucc 191957429, Int.negSucc 7041438, Int.negSucc 21924168,
    Int.negSucc 46516967, Int.ofNat 44238800, Int.ofNat 88618871, Int.ofNat 29573987, Int.negSucc 41229747, Int.negSucc 54062543, Int.negSucc 16758428, Int.ofNat 17721116,
    Int.ofNat 21592836, Int.ofNat 10621683, Int.ofNat 371377, Int.negSucc 5499006, Int.negSucc 5045126, Int.negSucc 2120487, Int.negSucc 529403, Int.ofNat 341981,
    Int.ofNat 454615, Int.ofNat 199091, Int.ofNat 104682, Int.ofNat 12448, Int.negSucc 6445, Int.negSucc 5259, Int.negSucc 5123, Int.negSucc 1247
],
  [
    Int.negSucc 70625539104919, Int.ofNat 134372921359553, Int.negSucc 115218220301593, Int.ofNat 87802259708525, Int.negSucc 57540939539108, Int.ofNat 29779598754659, Int.negSucc 8458725049647, Int.negSucc 4669962772727,
    Int.ofNat 10082124383495, Int.negSucc 9853059120508, Int.ofNat 6678332756760, Int.negSucc 2938442605889, Int.ofNat 123152775507, Int.ofNat 1274717079114, Int.negSucc 1492183238510, Int.ofNat 1077479586784,
    Int.negSucc 533953768628, Int.ofNat 143616733171, Int.ofNat 33170620652, Int.negSucc 62592300963, Int.ofNat 34725073000, Int.negSucc 7231852320, Int.negSucc 3361684491, Int.ofNat 2616717368,
    Int.ofNat 105268328, Int.negSucc 931586918, Int.ofNat 352131447, Int.ofNat 217599136, Int.negSucc 128946072, Int.negSucc 26314518, Int.ofNat 125960624, Int.ofNat 35760679,
    Int.negSucc 141573516, Int.ofNat 90106781, Int.negSucc 27869742, Int.negSucc 134656816, Int.ofNat 138264257, Int.negSucc 127499348, Int.ofNat 28028353, Int.ofNat 108515350,
    Int.negSucc 201731772, Int.ofNat 176565267, Int.negSucc 18069381, Int.negSucc 141183448, Int.ofNat 290965296, Int.negSucc 119687858, Int.negSucc 176429854, Int.ofNat 125263329,
    Int.negSucc 241871439, Int.negSucc 144445373, Int.ofNat 432534519, Int.ofNat 319001720, Int.negSucc 164556180, Int.negSucc 184361694, Int.negSucc 10093445, Int.negSucc 18764978,
    Int.negSucc 42810721, Int.ofNat 40847047, Int.ofNat 92017770, Int.ofNat 29321766, Int.negSucc 47988195, Int.negSucc 51768840, Int.negSucc 12961738, Int.ofNat 15654603,
    Int.ofNat 21940970, Int.ofNat 11533094, Int.negSucc 1188038, Int.negSucc 5348191, Int.negSucc 4538526, Int.negSucc 2518047, Int.negSucc 282948, Int.ofNat 383860,
    Int.ofNat 353283, Int.ofNat 269690, Int.ofNat 66675, Int.ofNat 18635, Int.negSucc 4635, Int.negSucc 8661, Int.negSucc 2832, Int.negSucc 2233
],
  [
    Int.negSucc 73055667470900, Int.ofNat 141435113550449, Int.negSucc 128069059056746, Int.ofNat 107902094968733, Int.negSucc 83746664302082, Int.ofNat 58845397132688, Int.negSucc 36252352547594, Int.ofNat 18234080080403,
    Int.negSucc 5867771989045, Int.negSucc 1025311545172, Int.ofNat 3597872390920, Int.negSucc 3465282973001, Int.ofNat 2170757381428, Int.negSucc 812499523152, Int.negSucc 75451333914, Int.ofNat 421149825878,
    Int.negSucc 401780683216, Int.ofNat 241307131471, Int.negSucc 92423024874, Int.ofNat 10639270019, Int.ofNat 13311523738, Int.negSucc 10068663306, Int.ofNat 2412695423, Int.ofNat 934194468,
    Int.negSucc 835785929, Int.negSucc 46383407, Int.ofNat 362259455, Int.negSucc 156987892, Int.ofNat 54362805, Int.ofNat 30113546, Int.ofNat 36047975, Int.ofNat 35329414,
    Int.negSucc 99116420, Int.ofNat 83387522, Int.negSucc 71211044, Int.negSucc 82026582, Int.ofNat 116618947, Int.negSucc 140334955, Int.ofNat 55027777, Int.ofNat 81439639,
    Int.negSucc 185063239, Int.ofNat 175162444, Int.negSucc 24044335, Int.negSucc 124348309, Int.ofNat 278600538, Int.negSucc 127520163, Int.negSucc 173699624, Int.ofNat 118384249,
    Int.negSucc 242778935, Int.negSucc 120159057, Int.ofNat 444809676, Int.ofNat 302215154, Int.negSucc 182275860, Int.negSucc 181325213, Int.negSucc 1243311, Int.negSucc 21650257,
    Int.negSucc 42365921, Int.ofNat 48267543, Int.ofNat 89885172, Int.ofNat 23600321, Int.negSucc 47729856, Int.negSucc 51410393, Int.negSucc 12348760, Int.ofNat 17974655,
    Int.ofNat 21632897, Int.ofNat 10212281, Int.negSucc 1012057, Int.negSucc 5534258, Int.negSucc 4690294, Int.negSucc 2172405, Int.negSucc 312909, Int.ofNat 389174,
    Int.ofNat 396351, Int.ofNat 225650, Int.ofNat 78983, Int.ofNat 11548, Int.negSucc 4973, Int.negSucc 7743, Int.negSucc 3364, Int.negSucc 1844
],
  [
    Int.ofNat 96997538328243, Int.negSucc 185110807212223, Int.ofNat 160277419042843, Int.negSucc 124456143321569, Int.ofNat 84414630246562, Int.negSucc 46963851391754, Int.ofNat 17313080327421, Int.ofNat 1966969988877,
    Int.negSucc 11101804519316, Int.ofNat 12444563353955, Int.negSucc 9316091439385, Int.ofNat 4827496432695, Int.negSucc 1085814513169, Int.negSucc 1035940734048, Int.ofNat 1644797474081, Int.negSucc 1336988459468,
    Int.ofNat 739752664339, Int.negSucc 251134034163, Int.negSucc 1652339850, Int.ofNat 66810181398, Int.negSucc 45796799888, Int.ofNat 13287742345, Int.ofNat 2267912458, Int.negSucc 3453413793,
    Int.ofNat 410453605, Int.ofNat 960011887, Int.negSucc 414450883, Int.negSucc 290470717, Int.ofNat 466706670, Int.negSucc 117373083, Int.negSucc 63257290, Int.ofNat 127011072,
    Int.negSucc 92100556, Int.ofNat 50859399, Int.negSucc 92541106, Int.negSucc 16349400, Int.ofNat 69812405, Int.negSucc 144763336, Int.ofNat 93554839, Int.ofNat 37349160,
    Int.negSucc 159704882, Int.ofNat 174896649, Int.negSucc 33604981, Int.negSucc 102919139, Int.ofNat 263199027, Int.negSucc 136803877, Int.negSucc 171877393, Int.ofNat 110911462,
    Int.negSucc 242839923, Int.negSucc 89934705, Int.ofNat 460717461, Int.ofNat 278298409, Int.negSucc 204993138, Int.negSucc 174526962, Int.ofNat 8877428, Int.negSucc 26047343,
    Int.negSucc 40192066, Int.ofNat 56848998, Int.ofNat 86386352, Int.ofNat 17119410, Int.negSucc 47585532, Int.negSucc 51098232, Int.negSucc 11100379, Int.ofNat 20735296,
    Int.ofNat 21024168, Int.ofNat 8680708, Int.negSucc 832138, Int.negSucc 5771961, Int.negSucc 4836339, Int.negSucc 1763687, Int.negSucc 331336, Int.ofNat 380619,
    Int.ofNat 454091, Int.ofNat 172723, Int.ofNat 88319, Int.ofNat 8897, Int.negSucc 9757, Int.negSucc 4026, Int.negSucc 5260, Int.negSucc 842
],
  [
    Int.ofNat 28437747513016, Int.negSucc 56681117079374, Int.ofNat 55800966309534, Int.negSucc 53511061473665, Int.ofNat 49078425328387, Int.negSucc 42215410231966, Int.ofNat 33344676365372, Int.negSucc 23543981022091,
    Int.ofNat 14204342488880, Int.negSucc 6565154160786, Int.ofNat 1337901135439, Int.ofNat 1435564930696, Int.negSucc 2264269675198, Int.ofNat 1923789021769, Int.negSucc 1152053775456, Int.ofNat 448641779572,
    Int.negSucc 24402658532, Int.negSucc 128996427166, Int.ofNat 120539047273, Int.negSucc 60880003864, Int.ofNat 13484201151, Int.ofNat 5524248144, Int.negSucc 6090085036, Int.ofNat 1566690748,
    Int.ofNat 900069752, Int.negSucc 844707232, Int.ofNat 129597570, Int.ofNat 172552132, Int.ofNat 81580551, Int.negSucc 200001203, Int.ofNat 183677539, Int.ofNat 27834108,
    Int.negSucc 170893047, Int.ofNat 156702004, Int.negSucc 136827580, Int.negSucc 7058082, Int.ofNat 57107295, Int.negSucc 127081635, Int.ofNat 98822395, Int.negSucc 7458339,
    Int.negSucc 108557272, Int.ofNat 155653620, Int.negSucc 45668676, Int.negSucc 64781186, Int.ofNat 239592920, Int.negSucc 154786071, Int.negSucc 162887336, Int.ofNat 104263752,
    Int.negSucc 251363007, Int.negSucc 45123168, Int.ofNat 482171872, Int.ofNat 234448932, Int.negSucc 224771085, Int.negSucc 159512231, Int.ofNat 10676648, Int.negSucc 25523455,
    Int.negSucc 34037016, Int.ofNat 57834106, Int.ofNat 86944865, Int.ofNat 13053754, Int.negSucc 54453812, Int.negSucc 48178222, Int.negSucc 5926212, Int.ofNat 19928186,
    Int.ofNat 20686114, Int.ofNat 8851910, Int.negSucc 2347195, Int.negSucc 5805550, Int.negSucc 4290386, Int.negSucc 1941239, Int.negSucc 124858, Int.ofNat 450327,
    Int.ofNat 363225, Int.ofNat 214451, Int.ofNat 61422, Int.ofNat 7054, Int.negSucc 6019, Int.negSucc 7631, Int.negSucc 3006, Int.negSucc 1635
],
  [
    Int.negSucc 95053143732990, Int.ofNat 182317731956926, Int.negSucc 160360381932837, Int.ofNat 128138411653624, Int.negSucc 91156540029145, Int.ofNat 55258315933271, Int.negSucc 25315455373421, Int.ofNat 4233808271435,
    Int.ofNat 7438509380309, Int.negSucc 11207750270108, Int.ofNat 9796123824639, Int.negSucc 6112596040544, Int.ofNat 2414926341775, Int.ofNat 89552581881, Int.negSucc 1175434602722, Int.ofNat 1227987187941,
    Int.negSucc 810266772660, Int.ofNat 358057186487, Int.negSucc 72329696114, Int.negSucc 36171845653, Int.ofNat 41414576111, Int.negSucc 17100958351, Int.ofNat 259029636, Int.ofNat 3391573411,
    Int.negSucc 1219494479, Int.negSucc 619534104, Int.ofNat 756549294, Int.negSucc 181878313, Int.ofNat 27792178, Int.negSucc 88082116, Int.ofNat 197247473, Int.negSucc 58215982,
    Int.negSucc 142728690, Int.ofNat 209555113, Int.negSucc 217568257, Int.ofNat 57979125, Int.ofNat 29999298, Int.negSucc 131156272, Int.ofNat 125447876, Int.negSucc 57851835,
    Int.negSucc 59695178, Int.ofNat 136608387, Int.negSucc 53959941, Int.negSucc 24294648, Int.ofNat 206176458, Int.negSucc 167916691, Int.negSucc 152745903, Int.ofNat 90008605,
    Int.negSucc 251514212, Int.ofNat 7037830, Int.ofNat 496615164, Int.ofNat 187031195, Int.negSucc 246224281, Int.negSucc 144146820, Int.ofNat 17315927, Int.negSucc 27271447,
    Int.negSucc 29202975, Int.ofNat 63776946, Int.ofNat 85035800, Int.ofNat 5095966, Int.negSucc 58257771, Int.negSucc 44738557, Int.negSucc 2282744, Int.ofNat 20664512,
    Int.ofNat 20348086, Int.ofNat 7819778, Int.negSucc 3296902, Int.negSucc 5759932, Int.negSucc 4054608, Int.negSucc 1840406, Int.ofNat 37982, Int.ofNat 463823,
    Int.ofNat 334380, Int.ofNat 218325, Int.ofNat 43491, Int.ofNat 6798, Int.negSucc 6179, Int.negSucc 8435, Int.negSucc 2080, Int.negSucc 1876
]
]

private def st_HH_cc1_p1 : List (List Int) := [
  [
    Int.ofNat 4253986754248, Int.negSucc 5664129620635, Int.negSucc 1958054676734, Int.ofNat 11957939432715, Int.negSucc 21293919383032, Int.ofNat 27324215463265, Int.negSucc 28637269920980, Int.ofNat 25377114379504,
    Int.negSucc 18985993963320, Int.ofNat 11529404229280, Int.negSucc 4915498365059, Int.ofNat 324076211432, Int.ofNat 1978236191663, Int.negSucc 2450901386402, Int.ofNat 1887468260927, Int.negSucc 1030503875530,
    Int.ofNat 343708357173, Int.ofNat 20730072538, Int.negSucc 121542561663, Int.ofNat 90286979518, Int.negSucc 33995630579, Int.ofNat 584764285, Int.ofNat 6999060810, Int.negSucc 3198081612,
    Int.negSucc 602639657, Int.ofNat 1185274312, Int.negSucc 99749852, Int.negSucc 582052388, Int.ofNat 591874111, Int.negSucc 210419430, Int.ofNat 35334994, Int.ofNat 34480009,
    Int.negSucc 105202891, Int.ofNat 172255703, Int.negSucc 269139611, Int.ofNat 167186332, Int.negSucc 40350147, Int.negSucc 137608387, Int.ofNat 180921067, Int.negSucc 128361676,
    Int.negSucc 10195268, Int.ofNat 125298456, Int.negSucc 65006191, Int.ofNat 17275636, Int.ofNat 166526306, Int.negSucc 176340128, Int.negSucc 142824653, Int.ofNat 68822232,
    Int.negSucc 240166033, Int.ofNat 63312684, Int.ofNat 501337959, Int.ofNat 139144124, Int.negSucc 270725477, Int.negSucc 128106875, Int.ofNat 31301820, Int.negSucc 34489457,
    Int.negSucc 24882540, Int.ofNat 77207592, Int.ofNat 76986487, Int.negSucc 6521644, Int.negSucc 55945639, Int.negSucc 42793774, Int.negSucc 772264, Int.ofNat 24677482,
    Int.ofNat 19050084, Int.ofNat 5107525, Int.negSucc 2775516, Int.negSucc 6001158, Int.negSucc 4292279, Int.negSucc 1138608, Int.negSucc 38814, Int.ofNat 441156,
    Int.ofNat 424856, Int.ofNat 125981, Int.ofNat 66536, Int.negSucc 1659, Int.negSucc 10236, Int.negSucc 4078, Int.negSucc 4310, Int.negSucc 618
],
  [
    Int.ofNat 88126218530120, Int.negSucc 169656372635721, Int.ofNat 150964680946391, Int.negSucc 123240551394926, Int.ofNat 90876186309555, Int.negSucc 58665211513041, Int.ofNat 30795447702894, Int.negSucc 10020573222318,
    Int.negSucc 2753924313025, Int.ofNat 8360873389697, Int.negSucc 8806774622509, Int.ofNat 6484187741491, Int.negSucc 3451944779862, Int.ofNat 1008843226958, Int.ofNat 366678612275, Int.negSucc 796002709990,
    Int.ofNat 669275626901, Int.negSucc 367450617889, Int.ofNat 119965200371, Int.ofNat 3990492201, Int.negSucc 32854004850, Int.ofNat 20443641625, Int.negSucc 4580054508, Int.negSucc 2119741169,
    Int.ofNat 1923209197, Int.negSucc 193589365, Int.negSucc 332276634, Int.negSucc 21613836, Int.ofNat 491942193, Int.negSucc 466549551, Int.ofNat 238711710, Int.ofNat 18904323,
    Int.negSucc 196633403, Int.ofNat 250297925, Int.negSucc 308950841, Int.ofNat 215900416, Int.negSucc 93913248, Int.negSucc 108179635, Int.ofNat 203205175, Int.negSucc 206601045,
    Int.ofNat 70050744, Int.ofNat 93170191, Int.negSucc 77911897, Int.ofNat 74948681, Int.ofNat 116301561, Int.negSucc 188860582, Int.negSucc 127547324, Int.ofNat 49207271,
    Int.negSucc 232348406, Int.ofNat 130437400, Int.ofNat 506419756, Int.ofNat 68429728, Int.negSucc 288099142, Int.negSucc 98807876, Int.ofNat 32949024, Int.negSucc 37296499,
    Int.negSucc 13242697, Int.ofNat 79955339, Int.ofNat 71668351, Int.negSucc 13363969, Int.negSucc 61248240, Int.negSucc 38307854, Int.ofNat 5752273, Int.ofNat 24156016,
    Int.ofNat 17595957, Int.ofNat 4721431, Int.negSucc 4172937, Int.negSucc 6046108, Int.negSucc 3631365, Int.negSucc 1175351, Int.ofNat 145666, Int.ofNat 500316,
    Int.ofNat 339961, Int.ofNat 149786, Int.ofNat 41044, Int.negSucc 1793, Int.negSucc 9279, Int.negSucc 5238, Int.negSucc 3217, Int.negSucc 823
],
  [
    Int.negSucc 33931615770411, Int.ofNat 62342327351829, Int.negSucc 47193296868437, Int.ofNat 26213924515271, Int.negSucc 4409151048465, Int.negSucc 13509092915257, Int.ofNat 24431022933834, Int.negSucc 27534117613459,
    Int.ofNat 24161632682887, Int.negSucc 17022245108741, Int.ofNat 9085667496927, Int.negSucc 2620209466173, Int.negSucc 1303616719220, Int.ofNat 2763633944212, Int.negSucc 2549877845720, Int.ofNat 1620133541703,
    Int.negSucc 696780532455, Int.ofNat 115102447218, Int.ofNat 109498236791, Int.negSucc 117141521377, Int.ofNat 55085331844, Int.negSucc 6872290876, Int.negSucc 8938283015, Int.ofNat 5890578628,
    Int.negSucc 107447607, Int.negSucc 1789613473, Int.ofNat 991602731, Int.negSucc 7657260, Int.ofNat 17864488, Int.negSucc 344607478, Int.ofNat 439018663, Int.negSucc 167485762,
    Int.negSucc 208585756, Int.ofNat 375466656, Int.negSucc 409609687, Int.ofNat 273253556, Int.negSucc 121578722, Int.negSucc 93286073, Int.ofNat 215970726, Int.negSucc 274126337,
    Int.ofNat 154371160, Int.ofNat 48437168, Int.negSucc 83063568, Int.ofNat 139106562, Int.ofNat 50797426, Int.negSucc 196305212, Int.negSucc 104512048, Int.ofNat 19819427,
    Int.negSucc 215449100, Int.ofNat 208021007, Int.ofNat 492766992, Int.negSucc 10155807, Int.negSucc 294391496, Int.negSucc 69254050, Int.ofNat 33693039, Int.negSucc 37720761,
    Int.negSucc 3437385, Int.ofNat 83636904, Int.ofNat 66253228, Int.negSucc 23858061, Int.negSucc 64987705, Int.negSucc 31139427, Int.ofNat 10925655, Int.ofNat 23330230,
    Int.ofNat 16705087, Int.ofNat 3589065, Int.negSucc 5549505, Int.negSucc 5722525, Int.negSucc 3134719, Int.negSucc 1152830, Int.ofNat 364787, Int.ofNat 513287,
    Int.ofNat 267519, Int.ofNat 169217, Int.ofNat 15945, Int.negSucc 3377, Int.negSucc 5810, Int.negSucc 8265, Int.negSucc 928, Int.negSucc 1597
],
  [
    Int.negSucc 67599493619688, Int.ofNat 131765847229501, Int.negSucc 121694009783355, Int.ofNat 105742116306981, Int.negSucc 85345559334058, Int.ofNat 62648381478604, Int.negSucc 40265065943826, Int.ofNat 20767744054646,
    Int.negSucc 6068428080738, Int.negSucc 3043181279919, Int.ofNat 7001116958412, Int.negSucc 7165707946210, Int.ofNat 5271265252014, Int.negSucc 2862413465708, Int.ofNat 930526322256, Int.ofNat 160031114920,
    Int.negSucc 511782016107, Int.ofNat 434708772186, Int.negSucc 226461594657, Int.ofNat 61090356134, Int.ofNat 13729213229, Int.negSucc 23757181296, Int.ofNat 10356179837, Int.ofNat 655811832,
    Int.negSucc 3122948916, Int.ofNat 1180171368, Int.ofNat 759261568, Int.negSucc 1064314630, Int.ofNat 633180244, Int.negSucc 245115029, Int.ofNat 159461167, Int.negSucc 124517498,
    Int.negSucc 93094146, Int.ofNat 327773069, Int.negSucc 494291805, Int.ofNat 418912302, Int.negSucc 204513055, Int.negSucc 98874665, Int.ofNat 271459078, Int.negSucc 355204491,
    Int.ofNat 226461869, Int.ofNat 14014291, Int.negSucc 83371053, Int.ofNat 195475245, Int.negSucc 23638894, Int.negSucc 187573963, Int.negSucc 85302585, Int.negSucc 18552235,
    Int.negSucc 175819528, Int.ofNat 279474702, Int.ofNat 457461698, Int.negSucc 82067178, Int.negSucc 298409433, Int.negSucc 39266854, Int.ofNat 41093385, Int.negSucc 45000439,
    Int.ofNat 6984039, Int.ofNat 94643625, Int.ofNat 52044038, Int.negSucc 37084566, Int.negSucc 60381554, Int.negSucc 26055161, Int.ofNat 13322643, Int.ofNat 25990522,
    Int.ofNat 14522553, Int.ofNat 723292, Int.negSucc 5150679, Int.negSucc 5697393, Int.negSucc 3147549, Int.negSucc 506631, Int.ofNat 324859, Int.ofNat 470593,
    Int.ofNat 325165, Int.ofNat 91841, Int.ofNat 28460, Int.negSucc 7603, Int.negSucc 9755, Int.negSucc 4212, Int.negSucc 2639, Int.negSucc 590
],
  [
    Int.ofNat 54824691539215, Int.negSucc 103074406984566, Int.ofNat 84798750963079, Int.negSucc 58775332675331, Int.ofNat 30389975466842, Int.negSucc 5027089043613, Int.negSucc 13296408116742, Int.ofNat 22811366538124,
    Int.negSucc 24134431157424, Int.ofNat 19673869935867, Int.negSucc 12580426771951, Int.ofNat 5667155161921, Int.negSucc 685183526719, Int.negSucc 1859905861085, Int.ofNat 2414343985200, Int.negSucc 1851134431757,
    Int.ofNat 985668919020, Int.negSucc 310641051655, Int.negSucc 29325982209, Int.ofNat 109938499361, Int.negSucc 72155800580, Int.ofNat 20196546420, Int.ofNat 5420471818, Int.negSucc 7624511423,
    Int.ofNat 2160221304, Int.ofNat 1213503175, Int.negSucc 942852388, Int.negSucc 353723202, Int.ofNat 990400951, Int.negSucc 752216724, Int.ofNat 276340293, Int.ofNat 1938436,
    Int.negSucc 201824928, Int.ofNat 344295309, Int.negSucc 489222359, Int.ofNat 482778262, Int.negSucc 291914920, Int.negSucc 51325645, Int.ofNat 294149868, Int.negSucc 444601913,
    Int.ofNat 321814576, Int.negSucc 32589805, Int.negSucc 86691892, Int.ofNat 258155315, Int.negSucc 102782941, Int.negSucc 178185919, Int.negSucc 62019217, Int.negSucc 54344591,
    Int.negSucc 132518100, Int.ofNat 351169136, Int.ofNat 408188106, Int.negSucc 165763125, Int.negSucc 286986523, Int.negSucc 1592231, Int.ofNat 37268305, Int.negSucc 47818409,
    Int.ofNat 22679889, Int.ofNat 97071340, Int.ofNat 37966109, Int.negSucc 46625548, Int.negSucc 58716976, Int.negSucc 19263819, Int.ofNat 18176589, Int.ofNat 25777901,
    Int.ofNat 11975460, Int.negSucc 838933, Int.negSucc 5585138, Int.negSucc 5550315, Int.negSucc 2687923, Int.negSucc 208997, Int.ofNat 371290, Int.ofNat 469505,
    Int.ofNat 302249, Int.ofNat 60816, Int.ofNat 25526, Int.negSucc 10444, Int.negSucc 10640, Int.negSucc 2415, Int.negSucc 3181, Int.negSucc 35
],
  [
    Int.ofNat 39500645672910, Int.negSucc 78640269958843, Int.ofNat 77143450087436, Int.negSucc 73505758891449, Int.ofNat 66721323069568, Int.negSucc 56432649616950, Int.ofNat 43314110787614, Int.negSucc 28997532447486,
    Int.ofNat 15571169766819, Int.negSucc 4885385505634, Int.negSucc 2025061634103, Int.ofNat 5166129713726, Int.negSucc 5405852663224, Int.ofNat 4022320039397, Int.negSucc 2211491172487, Int.ofNat 755211857985,
    Int.ofNat 59430268799, Int.negSucc 316696104364, Int.ofNat 260817402397, Int.negSucc 118975869531, Int.ofNat 16150766764, Int.ofNat 20976954413, Int.negSucc 17334803295, Int.ofNat 4181042866,
    Int.ofNat 2882306143, Int.negSucc 2839964562, Int.ofNat 742553848, Int.ofNat 288787854, Int.ofNat 77072694, Int.negSucc 644616292, Int.ofNat 635265536, Int.negSucc 246452457,
    Int.negSucc 246635039, Int.ofNat 502070310, Int.negSucc 568560538, Int.ofNat 506890313, Int.negSucc 310240328, Int.negSucc 13921018, Int.ofNat 277085072, Int.negSucc 501027669,
    Int.ofNat 419685901, Int.negSucc 101502355, Int.negSucc 76405853, Int.ofNat 322753714, Int.negSucc 195525233, Int.negSucc 158490060, Int.negSucc 32471936, Int.negSucc 94348238,
    Int.negSucc 79056577, Int.ofNat 418629455, Int.ofNat 336139490, Int.negSucc 252114405, Int.negSucc 256360401, Int.ofNat 37989767, Int.ofNat 23785554, Int.negSucc 44735553,
    Int.ofNat 40916001, Int.ofNat 91496635, Int.ofNat 25091164, Int.negSucc 53554387, Int.negSucc 59455610, Int.negSucc 9819539, Int.ofNat 24533869, Int.ofNat 22238003,
    Int.ofNat 9677386, Int.negSucc 1120202, Int.negSucc 7091882, Int.negSucc 5072330, Int.negSucc 1731994, Int.negSucc 406256, Int.ofNat 586164, Int.ofNat 508609,
    Int.ofNat 159202, Int.ofNat 112795, Int.negSucc 8968, Int.negSucc 9994, Int.negSucc 4744, Int.negSucc 6762, Int.negSucc 143, Int.negSucc 1109
],
  [
    Int.negSucc 59358233210568, Int.ofNat 112982617585938, Int.negSucc 96845591171225, Int.ofNat 73268013061785, Int.negSucc 46457660115495, Int.ofNat 20918716910064, Int.negSucc 427936125514, Int.negSucc 12785232288042,
    Int.ofNat 18402138136064, Int.negSucc 17811271234870, Int.ofNat 13429733574107, Int.negSucc 7824677176380, Int.ofNat 2963381882903, Int.ofNat 163659077033, Int.negSucc 1496118150216, Int.ofNat 1557821908358,
    Int.negSucc 1033786599499, Int.ofNat 455243566831, Int.negSucc 79818674978, Int.negSucc 66304552750, Int.ofNat 70812411744, Int.negSucc 30560557942, Int.ofNat 446805261, Int.ofNat 8057421141,
    Int.negSucc 4395824261, Int.negSucc 240359954, Int.ofNat 1848350296, Int.negSucc 1206470757, Int.ofNat 408495084, Int.negSucc 255146599, Int.ofNat 316941472, Int.negSucc 284733917,
    Int.negSucc 78088957, Int.ofNat 450080531, Int.negSucc 635450907, Int.ofNat 615340903, Int.negSucc 364524092, Int.negSucc 9989364, Int.ofNat 292699191, Int.negSucc 542040739,
    Int.ofNat 481090758, Int.negSucc 154069475, Int.negSucc 53580417, Int.ofNat 362102459, Int.negSucc 286432785, Int.negSucc 118873382, Int.negSucc 7232287, Int.negSucc 138621624,
    Int.negSucc 3021039, Int.ofNat 466303914, Int.ofNat 230852251, Int.negSucc 316319061, Int.negSucc 210839121, Int.ofNat 65736227, Int.ofNat 15721941, Int.negSucc 41749433,
    Int.ofNat 53627799, Int.ofNat 92176899, Int.ofNat 6896528, Int.negSucc 65398889, Int.negSucc 50088132, Int.negSucc 432093, Int.ofNat 24904511, Int.ofNat 21975025,
    Int.ofNat 7612838, Int.negSucc 4020483, Int.negSucc 6662080, Int.negSucc 4370000, Int.negSucc 1734491, Int.ofNat 113843, Int.ofNat 594560, Int.ofNat 395452,
    Int.ofNat 204201, Int.ofNat 51376, Int.negSucc 3444, Int.negSucc 10124, Int.negSucc 7222, Int.negSucc 4064, Int.negSucc 849, Int.negSucc 639
],
  [
    Int.negSucc 12385637776043, Int.ofNat 26921517765833, Int.negSucc 32484932857569, Int.ofNat 39142800991465, Int.negSucc 44036737727518, Int.ofNat 44848200573822, Int.negSucc 40636590021682, Int.ofNat 32113961105788,
    Int.negSucc 21281995971494, Int.ofNat 10622352210341, Int.negSucc 2207873555631, Int.negSucc 2905743905643, Int.ofNat 4806642700170, Int.negSucc 4412770315225, Int.ofNat 2933186342491, Int.negSucc 1379281940937,
    Int.ofNat 305444747856, Int.ofNat 183660982546, Int.negSucc 258047977052, Int.ofNat 154803904927, Int.negSucc 43009847466, Int.negSucc 12463799989, Int.ofNat 19228007245, Int.negSucc 7395664156,
    Int.negSucc 1587284871, Int.ofNat 3052002958, Int.negSucc 687202106, Int.negSucc 1123085843, Int.ofNat 1264567928, Int.negSucc 691360707, Int.ofNat 165744815, Int.negSucc 49085047,
    Int.negSucc 107273855, Int.ofNat 356595045, Int.negSucc 571128628, Int.ofNat 659438210, Int.negSucc 438002375, Int.ofNat 32310539, Int.ofNat 294629145, Int.negSucc 579650843,
    Int.ofNat 535074151, Int.negSucc 198284981, Int.negSucc 33384702, Int.ofNat 384886122, Int.negSucc 365071681, Int.negSucc 68737949, Int.ofNat 11511665, Int.negSucc 172862643,
    Int.ofNat 83492507, Int.ofNat 481750921, Int.ofNat 110968557, Int.negSucc 361577444, Int.negSucc 156285382, Int.ofNat 92586646, Int.ofNat 2966740, Int.negSucc 39012720,
    Int.ofNat 71911386, Int.ofNat 86543628, Int.negSucc 16941635, Int.negSucc 69751288, Int.negSucc 38643723, Int.ofNat 5620716, Int.ofNat 26785264, Int.ofNat 21371449,
    Int.ofNat 3601201, Int.negSucc 5686687, Int.negSucc 5825042, Int.negSucc 4225553, Int.negSucc 1334892, Int.ofNat 570303, Int.ofNat 456597, Int.ofNat 376148,
    Int.ofNat 208986, Int.negSucc 6825, Int.ofNat 10380, Int.negSucc 13507, Int.negSucc 9339, Int.negSucc 258, Int.negSucc 2587, Int.ofNat 394
]
]

private def st_HH_cc1_p2 : List (List Int) := [
  [
    Int.ofNat 52471425251791, Int.negSucc 100955189676397, Int.ofNat 89526913216405, Int.negSucc 72220783345450, Int.ofNat 51466314526548, Int.negSucc 30213622696051, Int.ofNat 11389676496537, Int.ofNat 2732926256453,
    Int.negSucc 11049424043447, Int.ofNat 13807778287665, Int.negSucc 12378931969220, Int.ofNat 8698932733756, Int.negSucc 4616987821513, Int.ofNat 1399050697331, Int.ofNat 453157305119, Int.negSucc 1075731486875,
    Int.ofNat 936379797074, Int.negSucc 526200165675, Int.ofNat 168791654228, Int.ofNat 18841675985, Int.negSucc 62656673722, Int.ofNat 38829232467, Int.negSucc 7724275543, Int.negSucc 6365550392,
    Int.ofNat 6129389974, Int.negSucc 1502677800, Int.negSucc 905137153, Int.ofNat 608423626, Int.ofNat 445306339, Int.negSucc 951965971, Int.ofNat 592608457, Int.negSucc 137447931,
    Int.negSucc 243547537, Int.ofNat 443983270, Int.negSucc 505606884, Int.ofNat 576028433, Int.negSucc 426624646, Int.ofNat 97648461, Int.ofNat 225670148, Int.negSucc 565707938,
    Int.ofNat 578832413, Int.negSucc 254746233, Int.negSucc 4712324, Int.ofNat 392310483, Int.negSucc 428463916, Int.negSucc 18285166, Int.ofNat 32641329, Int.negSucc 190613413,
    Int.ofNat 160296375, Int.ofNat 473271125, Int.negSucc 18249303, Int.negSucc 396895194, Int.negSucc 78536912, Int.ofNat 113018519, Int.negSucc 25145575, Int.negSucc 21031503,
    Int.ofNat 89515857, Int.ofNat 64514189, Int.negSucc 32183808, Int.negSucc 68272274, Int.negSucc 33968173, Int.ofNat 15867421, Int.ofNat 30381013, Int.ofNat 15000900,
    Int.ofNat 1200483, Int.negSucc 5287116, Int.negSucc 6921014, Int.negSucc 3358443, Int.negSucc 389264, Int.ofNat 262964, Int.ofNat 625215, Int.ofNat 372211,
    Int.ofNat 73708, Int.ofNat 44570, Int.negSucc 18588, Int.negSucc 10996, Int.negSucc 4075, Int.negSucc 3656, Int.negSucc 198, Int.negSucc 432
],
  [
    Int.negSucc 7166677843701, Int.ofNat 10914634948034, Int.negSucc 1669168873967, Int.negSucc 10699898781228, Int.ofNat 22669831473065, Int.negSucc 31018187925560, Int.ofNat 33799275381415, Int.negSucc 30842556386523,
    Int.ofNat 23614566358509, Int.negSucc 14540536114884, Int.ofNat 6083547990123, Int.ofNat 40209846011, Int.negSucc 3235561224246, Int.ofNat 3918750885624, Int.negSucc 3074728201512, Int.ofNat 1734971492897,
    Int.negSucc 610968850198, Int.negSucc 19641030564, Int.ofNat 212165319262, Int.negSucc 165481985994, Int.ofNat 61950238315, Int.ofNat 4695990449, Int.negSucc 20969194078, Int.ofNat 11447350813,
    Int.ofNat 25957572, Int.negSucc 3852093778, Int.ofNat 2358898777, Int.negSucc 225844537, Int.negSucc 400547706, Int.negSucc 165489543, Int.ofNat 495522125, Int.negSucc 397725222,
    Int.negSucc 62259620, Int.ofNat 445428033, Int.negSucc 526358916, Int.ofNat 539076320, Int.negSucc 362275102, Int.ofNat 89807949, Int.ofNat 166306937, Int.negSucc 487266559,
    Int.ofNat 554429668, Int.negSucc 289073576, Int.ofNat 39379552, Int.ofNat 360077159, Int.negSucc 471423272, Int.ofNat 49075391, Int.ofNat 48788832, Int.negSucc 204093267,
    Int.ofNat 246668313, Int.ofNat 422334261, Int.negSucc 165825489, Int.negSucc 382749250, Int.ofNat 4318946, Int.ofNat 108589095, Int.negSucc 41049870, Int.negSucc 1693863,
    Int.ofNat 96597414, Int.ofNat 47949089, Int.negSucc 50266751, Int.negSucc 68791157, Int.negSucc 19629104, Int.ofNat 23971223, Int.ofNat 27890225, Int.ofNat 11907455,
    Int.negSucc 971359, Int.negSucc 6769553, Int.negSucc 6251669, Int.negSucc 2480384, Int.negSucc 163273, Int.ofNat 458178, Int.ofNat 611727, Int.ofNat 288458,
    Int.ofNat 53808, Int.ofNat 30095, Int.negSucc 22464, Int.negSucc 10056, Int.negSucc 2138, Int.negSucc 4338, Int.ofNat 825, Int.negSucc 792
],
  [
    Int.negSucc 39822187390838, Int.ofNat 77679655923687, Int.negSucc 71822976485444, Int.ofNat 62285540924085, Int.negSucc 49677175564046, Int.ofNat 35176865920660, Int.negSucc 20481797950263, Int.ofNat 7477728638932,
    Int.ofNat 2260269613956, Int.negSucc 7925478587051, Int.ofNat 9681737070259, Int.negSucc 8522434636194, Int.ofNat 5854069878627, Int.negSucc 3001506210881, Int.ofNat 838278739509, Int.ofNat 332662954720,
    Int.negSucc 662895017464, Int.ofNat 515837914854, Int.negSucc 238066617705, Int.ofNat 33169177542, Int.ofNat 47803290125, Int.negSucc 44164982447, Int.ofNat 14820657698, Int.ofNat 4857924489,
    Int.negSucc 7885128889, Int.ofNat 2974669147, Int.ofNat 1308397640, Int.negSucc 2118759450, Int.ofNat 897785663, Int.ofNat 10466130, Int.negSucc 208953397, Int.negSucc 80423299,
    Int.ofNat 116325066, Int.ofNat 157381506, Int.negSucc 375996457, Int.ofNat 520848258, Int.negSucc 367780415, Int.ofNat 93204712, Int.ofNat 137848443, Int.negSucc 398922264,
    Int.ofNat 475319018, Int.negSucc 276002904, Int.ofNat 74636775, Int.ofNat 279831090, Int.negSucc 461312641, Int.ofNat 117153745, Int.ofNat 45883017, Int.negSucc 186247740,
    Int.ofNat 319411089, Int.ofNat 317640906, Int.negSucc 295610856, Int.negSucc 328232416, Int.ofNat 78502170, Int.ofNat 92234628, Int.negSucc 52402806, Int.ofNat 18522695,
    Int.ofNat 101044797, Int.ofNat 27044507, Int.negSucc 69226067, Int.negSucc 62564157, Int.negSucc 2534667, Int.ofNat 27887024, Int.ofNat 24101791, Int.ofNat 9919081,
    Int.negSucc 3818439, Int.negSucc 8184591, Int.negSucc 4632586, Int.negSucc 1882730, Int.negSucc 193721, Int.ofNat 910820, Int.ofNat 438653, Int.ofNat 172784,
    Int.ofNat 122627, Int.negSucc 43515, Int.negSucc 2100, Int.negSucc 8024, Int.negSucc 7898, Int.ofNat 1454, Int.negSucc 1881, Int.ofNat 486
],
  [
    Int.ofNat 19630968417078, Int.negSucc 35576953772570, Int.ofNat 25402227277904, Int.negSucc 11145267453380, Int.negSucc 3904943431819, Int.ofNat 16466408629490, Int.negSucc 24145861583138, Int.ofNat 26034537694990,
    Int.negSucc 22821625761058, Int.ofNat 16391046042233, Int.negSucc 9074559294858, Int.ofNat 2860257069654, Int.ofNat 1139464769527, Int.negSucc 2804028748287, Int.ofNat 2739748073775, Int.negSucc 1830283274361,
    Int.ofNat 828992010517, Int.negSucc 147464273472, Int.negSucc 140292243168, Int.ofNat 159800322207, Int.negSucc 78123408141, Int.ofNat 6723203021, Int.ofNat 19996817998, Int.negSucc 15084335118,
    Int.ofNat 2862734471, Int.ofNat 3429792304, Int.negSucc 2940389279, Int.ofNat 256314537, Int.ofNat 1080197501, Int.negSucc 924880788, Int.ofNat 133218380, Int.ofNat 197149321,
    Int.negSucc 165034364, Int.ofNat 109272180, Int.negSucc 97933107, Int.ofNat 268695422, Int.negSucc 282016317, Int.ofNat 155653773, Int.ofNat 27583707, Int.negSucc 267104552,
    Int.ofNat 383330001, Int.negSucc 254190055, Int.ofNat 91413487, Int.ofNat 186098519, Int.negSucc 405659525, Int.ofNat 161327910, Int.ofNat 47668845, Int.negSucc 140244658,
    Int.ofNat 351587502, Int.ofNat 181007430, Int.negSucc 393093627, Int.negSucc 247579330, Int.ofNat 146095539, Int.ofNat 64402538, Int.negSucc 64703525, Int.ofNat 47363836,
    Int.ofNat 100171206, Int.negSucc 5998646, Int.negSucc 79066178, Int.negSucc 47142080, Int.ofNat 7802604, Int.ofNat 30681333, Int.ofNat 23002339, Int.ofNat 4314629,
    Int.negSucc 6501600, Int.negSucc 6877646, Int.negSucc 4342937, Int.negSucc 1455402, Int.ofNat 594777, Int.ofNat 674926, Int.ofNat 375654, Int.ofNat 217296,
    Int.ofNat 11979, Int.negSucc 12709, Int.negSucc 8745, Int.negSucc 10954, Int.negSucc 2223, Int.negSucc 910, Int.negSucc 596, Int.ofNat 145
],
  [
    Int.ofNat 22507957224479, Int.negSucc 45325704216104, Int.ofNat 45753194156621, Int.negSucc 45052675243620, Int.ofNat 41884492040584, Int.negSucc 35540949667339, Int.ofNat 26393832601258, Int.negSucc 15854270231497,
    Int.ofNat 5868244267169, Int.ofNat 1803798079013, Int.negSucc 6193389650810, Int.ofNat 7359331073786, Int.negSucc 6197249486963, Int.ofNat 3964710889831, Int.negSucc 1774926184946, Int.ofNat 274623332277,
    Int.ofNat 404960032198, Int.negSucc 483230145033, Int.ofNat 290323978677, Int.negSucc 82007698178, Int.negSucc 29341383472, Int.ofNat 47367288079, Int.negSucc 22648308845, Int.negSucc 1290900398,
    Int.ofNat 9086765876, Int.negSucc 5414556625, Int.ofNat 26485429, Int.ofNat 1966407765, Int.negSucc 1198929963, Int.negSucc 178944965, Int.ofNat 559479474, Int.negSucc 279824804,
    Int.negSucc 73135495, Int.ofNat 190385536, Int.negSucc 48991906, Int.ofNat 42634215, Int.negSucc 71442979, Int.ofNat 119287008, Int.negSucc 89734859, Int.negSucc 52492878,
    Int.ofNat 217546326, Int.negSucc 211225976, Int.ofNat 118106758, Int.ofNat 57172566, Int.negSucc 307812208, Int.ofNat 195988478, Int.ofNat 44424250, Int.negSucc 74684064,
    Int.ofNat 346957413, Int.ofNat 16861980, Int.negSucc 449952232, Int.negSucc 134806351, Int.ofNat 194383235, Int.ofNat 19846949, Int.negSucc 64886171, Int.ofNat 80129157,
    Int.ofNat 84507357, Int.negSucc 39691639, Int.negSucc 78013950, Int.negSucc 31620912, Int.ofNat 16360589, Int.ofNat 34387965, Int.ofNat 18636799, Int.negSucc 2073696,
    Int.negSucc 6615966, Int.negSucc 6023377, Int.negSucc 4438489, Int.negSucc 268626, Int.ofNat 917382, Int.ofNat 329729, Int.ofNat 506799, Int.ofNat 128429,
    Int.negSucc 55245, Int.ofNat 32586, Int.negSucc 33095, Int.negSucc 3417, Int.ofNat 400, Int.negSucc 3571, Int.ofNat 1465, Int.negSucc 765
],
  [
    Int.negSucc 22707597430065, Int.ofNat 42642298177552, Int.negSucc 34815391732879, Int.ofNat 23334993269275, Int.negSucc 10276666544985, Int.negSucc 2014313451937, Int.ofNat 11449105559187, Int.negSucc 16711079223653,
    Int.ofNat 17574890130870, Int.negSucc 14890337344233, Int.ofNat 10217659966080, Int.negSucc 5259985855314, Int.ofNat 1323370212361, Int.ofNat 987631877608, Int.negSucc 1759755360101, Int.ofNat 1514888716006,
    Int.negSucc 871927322894, Int.ofNat 288033968984, Int.ofNat 39724196449, Int.negSucc 126357907839, Int.ofNat 84286076693, Int.negSucc 19516084849, Int.negSucc 15349102659, Int.ofNat 17755028983,
    Int.negSucc 6446059171, Int.negSucc 2382426946, Int.ofNat 3957609578, Int.negSucc 1554647730, Int.negSucc 768925174, Int.ofNat 1163989575, Int.negSucc 494375460, Int.negSucc 177863377,
    Int.ofNat 353662549, Int.negSucc 179812632, Int.ofNat 88438858, Int.negSucc 39120616, Int.ofNat 38398457, Int.ofNat 41773092, Int.negSucc 117202286, Int.ofNat 148272922,
    Int.negSucc 13894939, Int.negSucc 98202484, Int.ofNat 115984265, Int.negSucc 100727252, Int.negSucc 152013532, Int.ofNat 206333371, Int.ofNat 35148410, Int.ofNat 5657826,
    Int.ofNat 304214541, Int.negSucc 164202305, Int.negSucc 455234093, Int.ofNat 12527923, Int.ofNat 202099374, Int.negSucc 38693384, Int.negSucc 35493093, Int.ofNat 99612649,
    Int.ofNat 53138638, Int.negSucc 57390885, Int.negSucc 77425315, Int.negSucc 18512337, Int.ofNat 33584271, Int.ofNat 31005831, Int.ofNat 8664774, Int.negSucc 1706796,
    Int.negSucc 7512669, Int.negSucc 7454835, Int.negSucc 1771322, Int.ofNat 156766, Int.ofNat 350719, Int.ofNat 880086, Int.ofNat 222650, Int.ofNat 14170,
    Int.ofNat 57301, Int.negSucc 52601, Int.negSucc 143, Int.negSucc 5607, Int.negSucc 3296, Int.ofNat 722, Int.negSucc 645, Int.ofNat 149
],
  [
    Int.negSucc 9846318054092, Int.ofNat 20833837963987, Int.negSucc 23753843970824, Int.ofNat 27125920440070, Int.negSucc 29290921912718, Int.ofNat 28878548196502, Int.negSucc 25330235912976, Int.ofNat 19116462073001,
    Int.negSucc 11559408682336, Int.ofNat 4333243871213, Int.ofNat 1141519317331, Int.negSucc 4152561347633, Int.ofNat 4822406798575, Int.negSucc 3895608493425, Int.ofNat 2331513386522, Int.negSucc 912921930947,
    Int.ofNat 34787114010, Int.ofNat 286753714527, Int.negSucc 254861996322, Int.ofNat 106593238994, Int.ofNat 6868808260, Int.negSucc 43154737266, Int.ofNat 28697357847, Int.negSucc 3995945540,
    Int.negSucc 8359538347, Int.ofNat 7327924400, Int.negSucc 1770333493, Int.negSucc 1597485606, Int.ofNat 1425042872, Int.ofNat 6878100, Int.negSucc 794175274, Int.ofNat 551753017,
    Int.ofNat 90543697, Int.negSucc 448247834, Int.ofNat 473161437, Int.negSucc 301410735, Int.ofNat 123334733, Int.ofNat 67014792, Int.negSucc 175903254, Int.ofNat 306387810,
    Int.negSucc 212042412, Int.ofNat 25531952, Int.ofNat 73727567, Int.negSucc 238839942, Int.ofNat 44041468, Int.ofNat 172816582, Int.ofNat 23728451, Int.ofNat 109673351,
    Int.ofNat 197078590, Int.negSucc 334033257, Int.negSucc 370031664, Int.ofNat 139302897, Int.ofNat 166368301, Int.negSucc 73455127, Int.negSucc 6691288, Int.ofNat 109736047,
    Int.ofNat 25666543, Int.negSucc 84404735, Int.negSucc 66668797, Int.ofNat 7672058, Int.ofNat 36262342, Int.ofNat 23958466, Int.ofNat 6715357, Int.negSucc 5720671,
    Int.negSucc 9041285, Int.negSucc 4784924, Int.negSucc 1273298, Int.ofNat 201825, Int.ofNat 892114, Int.ofNat 564420, Int.ofNat 145207, Int.ofNat 43059,
    Int.negSucc 2361, Int.negSucc 30513, Int.negSucc 5397, Int.negSucc 1264, Int.negSucc 4980, Int.ofNat 2585, Int.negSucc 1630, Int.ofNat 672
],
  [
    Int.ofNat 21128589011416, Int.negSucc 40468328858237, Int.ofNat 35308324210221, Int.negSucc 27405677073925, Int.ofNat 17804279428484, Int.negSucc 7872291839842, Int.negSucc 922164059782, Int.ofNat 7340234339947,
    Int.negSucc 10698137201835, Int.ofNat 11048730357392, Int.negSucc 9124568480238, Int.ofNat 6053922009883, Int.negSucc 2965918117608, Int.ofNat 651252542532, Int.ofNat 595421455312, Int.negSucc 917458659728,
    Int.ofNat 694951321928, Int.negSucc 316728432236, Int.ofNat 31761814608, Int.ofNat 85324745074, Int.negSucc 78553555473, Int.ofNat 28175398137, Int.ofNat 9325033819, Int.negSucc 18257326677,
    Int.ofNat 9564447339, Int.ofNat 630991204, Int.negSucc 4619754528, Int.ofNat 3166790364, Int.negSucc 566064431, Int.negSucc 597453412, Int.ofNat 352982671, Int.ofNat 193636370,
    Int.negSucc 191270678, Int.negSucc 213753698, Int.ofNat 571090981, Int.negSucc 626474019, Int.ofNat 369720439, Int.ofNat 34910347, Int.negSucc 273424942, Int.ofNat 490816365,
    Int.negSucc 397989166, Int.ofNat 130477877, Int.ofNat 21910660, Int.negSucc 333538317, Int.ofNat 235089130, Int.ofNat 96374575, Int.ofNat 40329374, Int.ofNat 191863385,
    Int.ofNat 38713775, Int.negSucc 433142721, Int.negSucc 237757111, Int.ofNat 231997571, Int.ofNat 112912528, Int.negSucc 104367824, Int.ofNat 32676471, Int.ofNat 115271653,
    Int.negSucc 20495738, Int.negSucc 99223319, Int.negSucc 38835632, Int.ofNat 23168783, Int.ofNat 34023147, Int.ofNat 21394448, Int.ofNat 1147687, Int.negSucc 9932322,
    Int.negSucc 7118821, Int.negSucc 3216573, Int.negSucc 1292128, Int.ofNat 884587, Int.ofNat 1033246, Int.ofNat 181933, Int.ofNat 181627, Int.ofNat 55201,
    Int.negSucc 83104, Int.ofNat 16103, Int.negSucc 12523, Int.negSucc 7995, Int.ofNat 5463, Int.negSucc 4019, Int.ofNat 1760, Int.negSucc 688
]
]

private def st_HH_cc1_p3 : List (List Int) := [
  [
    Int.negSucc 3006101492940, Int.ofNat 3796266547905, Int.ofNat 2150155710742, Int.negSucc 9960720413464, Int.ofNat 17233985275747, Int.negSucc 21831687287902, Int.ofNat 22559630564056, Int.negSucc 19487381523738,
    Int.ofNat 13804605044650, Int.negSucc 7295079262526, Int.ofNat 1662709073061, Int.ofNat 2015132262388, Int.negSucc 3508037587471, Int.ofNat 3297099225329, Int.negSucc 2206124102215, Int.ofNat 1006879410844,
    Int.negSucc 164646817759, Int.negSucc 207108525474, Int.ofNat 235078339782, Int.negSucc 119353247508, Int.ofNat 10007876211, Int.ofNat 35640214865, Int.negSucc 29777743372, Int.ofNat 7429969621,
    Int.ofNat 6643304337, Int.negSucc 7764949002, Int.ofNat 2436910619, Int.ofNat 1885677495, Int.negSucc 2705447220, Int.ofNat 1432571860, Int.negSucc 48968727, Int.negSucc 396462911,
    Int.ofNat 344137428, Int.negSucc 314164353, Int.ofNat 423439184, Int.negSucc 596857664, Int.ofNat 501523683, Int.negSucc 107200520, Int.negSucc 230960149, Int.ofNat 604237342,
    Int.negSucc 582303796, Int.ofNat 249017852, Int.negSucc 30382027, Int.negSucc 398611194, Int.ofNat 398083624, Int.ofNat 20008539, Int.ofNat 47247630, Int.ofNat 237564691,
    Int.negSucc 117192118, Int.negSucc 476159089, Int.negSucc 64980085, Int.ofNat 294156618, Int.ofNat 18383827, Int.negSucc 108485481, Int.ofNat 87573656, Int.ofNat 87653273,
    Int.negSucc 64485273, Int.negSucc 90269794, Int.negSucc 16582851, Int.ofNat 34006830, Int.ofNat 35570684, Int.ofNat 12763260, Int.negSucc 5798718, Int.negSucc 8871788,
    Int.negSucc 5917372, Int.negSucc 3070894, Int.ofNat 10553, Int.ofNat 1260468, Int.ofNat 530697, Int.ofNat 249235, Int.ofNat 176841, Int.negSucc 83722,
    Int.negSucc 9702, Int.ofNat 1824, Int.negSucc 22063, Int.ofNat 8304, Int.negSucc 4404, Int.ofNat 912, Int.negSucc 50, Int.negSucc 126
],
  [
    Int.negSucc 13027045834068, Int.ofNat 25987250886134, Int.negSucc 25487618619470, Int.ofNat 23847283986179, Int.negSucc 20410763811218, Int.ofNat 15051952720129, Int.negSucc 8398322991243, Int.ofNat 1675125478341,
    Int.ofNat 3756859900278, Int.negSucc 6933332887234, Int.ofNat 7630878038197, Int.negSucc 6371706487977, Int.ofNat 4124410693913, Int.negSucc 1872617567984, Int.ofNat 268973913006, Int.ofNat 495488359667,
    Int.negSucc 597724942608, Int.ofNat 372164464154, Int.negSucc 110164326970, Int.negSucc 40542984298, Int.ofNat 69362328453, Int.negSucc 35170289261, Int.negSucc 2625451463, Int.ofNat 17013576226,
    Int.negSucc 11862448186, Int.ofNat 1595546740, Int.ofNat 3604269348, Int.negSucc 2839427450, Int.ofNat 2042279, Int.ofNat 1694300625, Int.negSucc 1362109860, Int.ofNat 314750859,
    Int.ofNat 480949408, Int.negSucc 730762386, Int.ofNat 591248530, Int.negSucc 527190050, Int.ofNat 407542809, Int.negSucc 117916558, Int.negSucc 138950175, Int.ofNat 555470576,
    Int.negSucc 652084885, Int.ofNat 355116266, Int.negSucc 120221907, Int.negSucc 385714320, Int.ofNat 523538116, Int.negSucc 90263598, Int.ofNat 61972413, Int.ofNat 251191432,
    Int.negSucc 279923680, Int.negSucc 419904564, Int.ofNat 127520961, Int.ofNat 276675811, Int.negSucc 77733489, Int.negSucc 74788077, Int.ofNat 127395380, Int.ofNat 42524436,
    Int.negSucc 98429882, Int.negSucc 70790654, Int.ofNat 7664227, Int.ofNat 41341978, Int.ofNat 31538895, Int.ofNat 2754696, Int.negSucc 9902118, Int.negSucc 6446025,
    Int.negSucc 5627266, Int.negSucc 2621935, Int.ofNat 1821939, Int.ofNat 752828, Int.ofNat 135863, Int.ofNat 638868, Int.negSucc 169463, Int.negSucc 45990,
    Int.ofNat 67775, Int.negSucc 78655, Int.ofNat 28207, Int.negSucc 9188, Int.negSucc 977, Int.ofNat 2130, Int.negSucc 1441, Int.ofNat 653
],
  [
    Int.ofNat 7060694695717, Int.negSucc 12537532532672, Int.ofNat 8118392321913, Int.negSucc 1805697836691, Int.negSucc 5023835257187, Int.ofNat 10862289651417, Int.negSucc 14458708293463, Int.ofNat 15181448621221,
    Int.negSucc 13203682490341, Int.ofNat 9415767384301, Int.negSucc 5078707129757, Int.ofNat 1366684159777, Int.ofNat 1007595562176, Int.negSucc 1930924433162, Int.ofNat 1772066741487, Int.negSucc 1103714454476,
    Int.ofNat 424882576651, Int.negSucc 1437565500, Int.negSucc 137822675717, Int.ofNat 102455131516, Int.negSucc 22201257569, Int.negSucc 26353131622, Int.ofNat 29996183830, Int.negSucc 11568904931,
    Int.negSucc 4705897855, Int.ofNat 8903380468, Int.negSucc 4856236537, Int.negSucc 23496756, Int.ofNat 1827918798, Int.negSucc 826676017, Int.negSucc 453968888, Int.ofNat 825744803,
    Int.negSucc 271302991, Int.negSucc 470174987, Int.ofNat 710528201, Int.negSucc 656124841, Int.ofNat 387325362, Int.negSucc 41202185, Int.negSucc 135590680, Int.ofNat 431099337,
    Int.negSucc 556594585, Int.ofNat 347937236, Int.negSucc 190139380, Int.negSucc 262870696, Int.ofNat 527908581, Int.negSucc 187927694, Int.ofNat 88976931, Int.ofNat 200209360,
    Int.negSucc 395514161, Int.negSucc 265917848, Int.ofNat 289453278, Int.ofNat 180175026, Int.negSucc 148450110, Int.negSucc 2390463, Int.ofNat 132693592, Int.negSucc 13765236,
    Int.negSucc 109020971, Int.negSucc 50533729, Int.ofNat 33464965, Int.ofNat 48666829, Int.ofNat 14054242, Int.negSucc 3916793, Int.negSucc 5881844, Int.negSucc 9803827,
    Int.negSucc 4719256, Int.ofNat 1545493, Int.ofNat 131759, Int.ofNat 600462, Int.ofNat 1067095, Int.negSucc 321876, Int.ofNat 75928, Int.ofNat 56351,
    Int.negSucc 119249, Int.ofNat 54525, Int.negSucc 27113, Int.ofNat 5957, Int.negSucc 688, Int.negSucc 444, Int.ofNat 263, Int.negSucc 84
],
  [
    Int.ofNat 6557252679863, Int.negSucc 13752482689210, Int.ofNat 15328063417517, Int.negSucc 16961817682655, Int.ofNat 17592528377261, Int.negSucc 16418749251657, Int.ofNat 13247996503630, Int.negSucc 8600448581707,
    Int.ofNat 3520167577075, Int.ofNat 829969491609, Int.negSucc 3603999182846, Int.ofNat 4548836699203, Int.negSucc 4006516286572, Int.ofNat 2676713147451, Int.negSucc 1277891934742, Int.ofNat 281234385880,
    Int.ofNat 181925453746, Int.negSucc 240020705600, Int.ofNat 118361121583, Int.ofNat 3067960100, Int.negSucc 50261437881, Int.ofNat 35427318172, Int.negSucc 3246156806, Int.negSucc 14815636253,
    Int.ofNat 13225794402, Int.negSucc 3189486260, Int.negSucc 3979075200, Int.ofNat 4751919545, Int.negSucc 1839376512, Int.negSucc 558314422, Int.ofNat 1098075736, Int.negSucc 371111948,
    Int.negSucc 240188087, Int.ofNat 140652458, Int.ofNat 202502837, Int.negSucc 494563518, Int.ofNat 444117002, Int.negSucc 133125391, Int.negSucc 83176789, Int.ofNat 304707050,
    Int.negSucc 422773352, Int.ofNat 273809040, Int.negSucc 186609937, Int.negSucc 105031423, Int.ofNat 416514586, Int.negSucc 234116744, Int.ofNat 107378841, Int.ofNat 82768619,
    Int.negSucc 416672028, Int.negSucc 36993328, Int.ofNat 351030777, Int.ofNat 47012361, Int.negSucc 159756866, Int.ofNat 61687542, Int.ofNat 117617556, Int.negSucc 67581612,
    Int.negSucc 116782174, Int.negSucc 7244270, Int.ofNat 55400734, Int.ofNat 31176570, Int.ofNat 6788548, Int.negSucc 3432121, Int.negSucc 12399496, Int.negSucc 7268129,
    Int.negSucc 155168, Int.negSucc 512697, Int.ofNat 891223, Int.ofNat 1370116, Int.negSucc 127304, Int.ofNat 97052, Int.ofNat 43432, Int.negSucc 93322,
    Int.ofNat 17931, Int.negSucc 16380, Int.ofNat 6126, Int.negSucc 7177, Int.ofNat 5457, Int.negSucc 3453, Int.ofNat 1736, Int.negSucc 731
],
  [
    Int.negSucc 7178320541964, Int.ofNat 13630382990497, Int.negSucc 11477558119802, Int.ofNat 8031873852909, Int.negSucc 3649235853409, Int.negSucc 1029064659452, Int.ofNat 5162901959579, Int.negSucc 7949533292726,
    Int.ofNat 8911886999621, Int.negSucc 8085992634749, Int.ofNat 6004412963332, Int.negSucc 3473731489608, Int.ofNat 1259018517118, Int.ofNat 175434521484, Int.negSucc 756977483367, Int.ofNat 717501264700,
    Int.negSucc 404544423970, Int.ofNat 102917081463, Int.ofNat 54326074242, Int.negSucc 73529845865, Int.ofNat 27803024966, Int.ofNat 14501981680, Int.negSucc 25837997900, Int.ofNat 13790360065,
    Int.ofNat 1659216716, Int.negSucc 8163825472, Int.ofNat 5630107480, Int.negSucc 289382580, Int.negSucc 2522487257, Int.ofNat 2140155310, Int.negSucc 376334932, Int.negSucc 704762879,
    Int.ofNat 638107606, Int.negSucc 145907299, Int.negSucc 195231468, Int.ofNat 107071634, Int.ofNat 127277025, Int.negSucc 200391060, Int.ofNat 137729387, Int.ofNat 11847950,
    Int.negSucc 209922978, Int.ofNat 192404656, Int.negSucc 163974777, Int.ofNat 68596736, Int.ofNat 218751894, Int.negSucc 210005400, Int.ofNat 80505619, Int.negSucc 59659677,
    Int.negSucc 311112282, Int.ofNat 171262566, Int.ofNat 323586538, Int.negSucc 78895847, Int.negSucc 142465617, Int.ofNat 134062473, Int.ofNat 74521141, Int.negSucc 133691772,
    Int.negSucc 80968956, Int.ofNat 38686889, Int.ofNat 45969874, Int.ofNat 23262280, Int.ofNat 4685182, Int.negSucc 14356892, Int.negSucc 10373727, Int.negSucc 1312738,
    Int.negSucc 2308946, Int.ofNat 404392, Int.ofNat 2222292, Int.ofNat 38643, Int.ofNat 30714, Int.ofNat 219184, Int.negSucc 138942, Int.negSucc 29471,
    Int.ofNat 24381, Int.negSucc 17857, Int.negSucc 4181, Int.ofNat 9526, Int.negSucc 7896, Int.ofNat 4399, Int.negSucc 1931, Int.ofNat 696
],
  [
    Int.negSucc 1695145806801, Int.ofNat 4242510852757, Int.negSucc 6504616529153, Int.ofNat 9387052938381, Int.negSucc 11859865048944, Int.ofNat 12996966856421, Int.negSucc 12294811202577, Int.ofNat 9848177069949,
    Int.negSucc 6303685387101, Int.ofNat 2605060230219, Int.ofNat 365081679438, Int.negSucc 2088768498661, Int.ofNat 2535976719063, Int.negSucc 2073651581536, Int.ofNat 1233593903347, Int.negSucc 469032121116,
    Int.ofNat 11039594955, Int.ofNat 135306706769, Int.negSucc 96413716676, Int.ofNat 12830283104, Int.ofNat 33629054114, Int.negSucc 31401798181, Int.ofNat 7199665442, Int.ofNat 10885489285,
    Int.negSucc 12950669515, Int.ofNat 5117422517, Int.ofNat 2520975885, Int.negSucc 4642881585, Int.ofNat 2526508514, Int.ofNat 268114872, Int.negSucc 1362744247, Int.ofNat 828465873,
    Int.ofNat 15991101, Int.negSucc 338736063, Int.ofNat 97721089, Int.ofNat 237028529, Int.negSucc 264101368, Int.ofNat 46715094, Int.ofNat 163336185, Int.negSucc 319373026,
    Int.ofNat 153551622, Int.ofNat 20349784, Int.negSucc 116684759, Int.ofNat 254862099, Int.negSucc 28216326, Int.negSucc 161295325, Int.ofNat 40653547, Int.negSucc 169609324,
    Int.negSucc 153645006, Int.ofNat 351386687, Int.ofNat 212266997, Int.negSucc 211738290, Int.negSucc 42294126, Int.ofNat 178612792, Int.negSucc 26845831, Int.negSucc 144501182,
    Int.negSucc 26637730, Int.ofNat 50838294, Int.ofNat 47840299, Int.ofNat 14381018, Int.negSucc 12903631, Int.negSucc 10712672, Int.negSucc 4755065, Int.negSucc 4526571,
    Int.ofNat 179923, Int.ofNat 2110596, Int.ofNat 477945, Int.ofNat 328318, Int.ofNat 130280, Int.negSucc 45426, Int.negSucc 65284, Int.negSucc 2523,
    Int.ofNat 9723, Int.negSucc 26399, Int.ofNat 18370, Int.negSucc 9171, Int.ofNat 2890, Int.negSucc 323, Int.negSucc 284, Int.ofNat 241
],
  [
    Int.ofNat 8528392262871, Int.negSucc 16326713016205, Int.ofNat 14229897545830, Int.negSucc 11038414967101, Int.ofNat 7177697058417, Int.negSucc 3176937221443, Int.negSucc 408756324301, Int.ofNat 3101703837245,
    Int.negSucc 4609352037501, Int.ofNat 4900211476252, Int.negSucc 4210164121792, Int.ofNat 2962781903902, Int.negSucc 1627225359853, Int.ofNat 568544116264, Int.ofNat 45091870051, Int.negSucc 246238136882,
    Int.ofNat 192000017455, Int.negSucc 59953929362, Int.negSucc 32571723867, Int.ofNat 52123870247, Int.negSucc 24991795472, Int.negSucc 7308650244, Int.ofNat 20208784405, Int.negSucc 13597558391,
    Int.ofNat 838299523, Int.ofNat 6609878536, Int.negSucc 5869274341, Int.ofNat 1213588548, Int.ofNat 2312563786, Int.negSucc 2730815572, Int.ofNat 1094043865, Int.ofNat 451098822,
    Int.negSucc 960085948, Int.ofNat 673016359, Int.negSucc 227578241, Int.ofNat 139613975, Int.negSucc 172120317, Int.ofNat 76706411, Int.ofNat 64523173, Int.negSucc 418213759,
    Int.ofNat 435061258, Int.negSucc 208421294, Int.ofNat 22965793, Int.ofNat 377139601, Int.negSucc 326028467, Int.negSucc 27571612, Int.negSucc 4792703, Int.negSucc 278905262,
    Int.ofNat 95608513, Int.ofNat 420531513, Int.negSucc 5773029, Int.negSucc 225013270, Int.ofNat 81057202, Int.ofNat 140788063, Int.negSucc 104075941, Int.negSucc 128008239,
    Int.ofNat 21308737, Int.ofNat 71001018, Int.ofNat 30756281, Int.negSucc 4545810, Int.negSucc 11644795, Int.negSucc 9005596, Int.negSucc 5188119, Int.negSucc 1557857,
    Int.ofNat 866058, Int.ofNat 1961102, Int.ofNat 314812, Int.negSucc 83807, Int.ofNat 444693, Int.negSucc 330888, Int.negSucc 2212, Int.ofNat 103221,
    Int.negSucc 119419, Int.ofNat 63393, Int.negSucc 19425, Int.negSucc 1486, Int.ofNat 5963, Int.negSucc 4409, Int.ofNat 2221, Int.negSucc 890
],
  [
    Int.negSucc 5553102400070, Int.ofNat 9427350638302, Int.negSucc 4913242512512, Int.negSucc 1056868127909, Int.ofNat 6735667572095, Int.negSucc 10605086269054, Int.ofNat 11851959930108, Int.negSucc 10553127940876,
    Int.ofNat 7525179811286, Int.negSucc 3934328436046, Int.ofNat 844577062096, Int.ofNat 1110943900409, Int.negSucc 1833139707531, Int.ofNat 1637473372704, Int.negSucc 1013661614128, Int.ofNat 389154443556,
    Int.ofNat 3919075508, Int.negSucc 137379695208, Int.ofNat 106125989570, Int.negSucc 28373942461, Int.negSucc 21441253336, Int.ofNat 27333545463, Int.negSucc 9196498032, Int.negSucc 7692207555,
    Int.ofNat 11955765288, Int.negSucc 6276965097, Int.negSucc 742063887, Int.ofNat 3597901157, Int.negSucc 2273684069, Int.negSucc 384541582, Int.ofNat 1652179126, Int.negSucc 1220921186,
    Int.ofNat 37045495, Int.ofNat 861397390, Int.negSucc 927696483, Int.ofNat 650165057, Int.negSucc 276004481, Int.negSucc 79605886, Int.ofNat 172405148, Int.negSucc 452352773,
    Int.ofNat 515314549, Int.negSucc 305684503, Int.ofNat 180067033, Int.ofNat 310428899, Int.negSucc 485760151, Int.ofNat 141172402, Int.negSucc 120943770, Int.negSucc 254825757,
    Int.ofNat 320767879, Int.ofNat 308642818, Int.negSucc 179153475, Int.negSucc 150126667, Int.ofNat 168801230, Int.ofNat 65108572, Int.negSucc 170780208, Int.negSucc 73967580,
    Int.ofNat 74862739, Int.ofNat 59656836, Int.ofNat 9000901, Int.negSucc 11758830, Int.negSucc 11623057, Int.negSucc 6126524, Int.negSucc 4643033, Int.negSucc 202853,
    Int.ofNat 3056628, Int.ofNat 82264, Int.ofNat 133832, Int.ofNat 899359, Int.negSucc 674771, Int.ofNat 80135, Int.ofNat 164048, Int.negSucc 217963,
    Int.ofNat 117114, Int.negSucc 33819, Int.negSucc 5543, Int.ofNat 12747, Int.negSucc 8709, Int.ofNat 4083, Int.negSucc 1489, Int.ofNat 433
]
]

private def st_HH_cc1_p4 : List (List Int) := [
  [
    Int.ofNat 17266834327, Int.ofNat 1165338668163, Int.negSucc 4211847362292, Int.ofNat 7702970233223, Int.negSucc 10034032924086, Int.ofNat 10113562623025, Int.negSucc 7810837357334, Int.ofNat 3940787804391,
    Int.ofNat 165381984693, Int.negSucc 3265553193335, Int.ofNat 4685550147884, Int.negSucc 4475755495819, Int.ofNat 3227482798577, Int.negSucc 1704471017204, Int.ofNat 495337682860, Int.ofNat 156452624608,
    Int.negSucc 320728132969, Int.ofNat 221902807497, Int.negSucc 73900173585, Int.negSucc 10899938668, Int.ofNat 22352424748, Int.negSucc 703133852, Int.negSucc 15460023070, Int.ofNat 13891755261,
    Int.negSucc 2539286671, Int.negSucc 6109209055, Int.ofNat 7041097309, Int.negSucc 3043165748, Int.negSucc 898489021, Int.ofNat 1919269157, Int.negSucc 880231308, Int.negSucc 398202858,
    Int.ofNat 703965877, Int.negSucc 50256034, Int.negSucc 565852487, Int.ofNat 822149602, Int.negSucc 604064321, Int.ofNat 71456006, Int.ofNat 198144572, Int.negSucc 487128921,
    Int.ofNat 555988976, Int.negSucc 302314317, Int.ofNat 205677079, Int.ofNat 203547812, Int.negSucc 490028820, Int.ofNat 219588313, Int.negSucc 170367546, Int.negSucc 150228441,
    Int.ofNat 421716793, Int.ofNat 108577316, Int.negSucc 287464811, Int.negSucc 214782, Int.ofNat 198533981, Int.negSucc 61593658, Int.negSucc 173423831, Int.ofNat 4504092,
    Int.ofNat 94669701, Int.ofNat 40730867, Int.negSucc 13919803, Int.negSucc 14734398, Int.negSucc 3427194, Int.negSucc 9786811, Int.negSucc 2832712, Int.ofNat 5528366,
    Int.negSucc 999772, Int.ofNat 53070, Int.ofNat 2185381, Int.negSucc 1313845, Int.ofNat 8213, Int.ofNat 491394, Int.negSucc 468611, Int.ofNat 182002,
    Int.negSucc 844, Int.negSucc 54895, Int.ofNat 43601, Int.negSucc 20890, Int.ofNat 6690, Int.negSucc 1104, Int.negSucc 252, Int.ofNat 292
],
  [
    Int.ofNat 974077662794, Int.negSucc 2058533524938, Int.ofNat 2158036428263, Int.negSucc 1722175657025, Int.ofNat 328701183277, Int.ofNat 1982195838316, Int.negSucc 4625061754119, Int.ofNat 6720386798059,
    Int.negSucc 7531796118778, Int.ofNat 6826267783351, Int.negSucc 4961301694120, Int.ofNat 2670126248556, Int.negSucc 696200039687, Int.negSucc 515686222382, Int.ofNat 923469544496, Int.negSucc 783505525240,
    Int.ofNat 440903763071, Int.negSucc 150747004014, Int.ofNat 8104293717, Int.ofNat 16677140164, Int.ofNat 3539449492, Int.negSucc 16304981336, Int.ofNat 9815950429, Int.ofNat 3510424798,
    Int.negSucc 9810183814, Int.ofNat 6528792073, Int.ofNat 337023020, Int.negSucc 4441581303, Int.ofNat 3874380083, Int.negSucc 1155799516, Int.negSucc 939964924, Int.ofNat 1257159413,
    Int.negSucc 482845601, Int.negSucc 70922214, Int.ofNat 115748922, Int.ofNat 222034684, Int.negSucc 483823868, Int.ofNat 295304242, Int.negSucc 48813708, Int.negSucc 270112378,
    Int.ofNat 486373531, Int.negSucc 320674891, Int.ofNat 239988045, Int.ofNat 24003984, Int.negSucc 372426112, Int.ofNat 266904053, Int.negSucc 203069399, Int.ofNat 30588615,
    Int.ofNat 368702713, Int.negSucc 154708906, Int.negSucc 226866117, Int.ofNat 135641866, Int.ofNat 131180307, Int.negSucc 147310465, Int.negSucc 144694909, Int.ofNat 89324317,
    Int.ofNat 100918786, Int.negSucc 16168581, Int.negSucc 13639002, Int.ofNat 627757, Int.negSucc 20374048, Int.negSucc 2239976, Int.ofNat 8622427, Int.negSucc 5475001,
    Int.ofNat 1450347, Int.ofNat 4413501, Int.negSucc 3221512, Int.ofNat 507040, Int.ofNat 973636, Int.negSucc 1085732, Int.ofNat 472746, Int.negSucc 20293,
    Int.negSucc 137884, Int.ofNat 118574, Int.negSucc 60854, Int.ofNat 21705, Int.negSucc 5004, Int.ofNat 238, Int.ofNat 424, Int.negSucc 255
],
  [
    Int.ofNat 773667602172, Int.negSucc 2093751588705, Int.ofNat 3582583276228, Int.negSucc 5586644570975, Int.ofNat 7484287930196, Int.negSucc 8621098788266, Int.ofNat 8525668007568, Int.negSucc 7102353485208,
    Int.ofNat 4694533026009, Int.negSucc 1965252238264, Int.negSucc 366548674971, Int.ofNat 1805341864218, Int.negSucc 2238433214839, Int.ofNat 1906154263347, Int.negSucc 1224509330453, Int.ofNat 572046974319,
    Int.negSucc 152990694041, Int.negSucc 16880617592, Int.ofNat 33050011458, Int.negSucc 3335154102, Int.negSucc 11573441306, Int.ofNat 4287937982, Int.ofNat 7802485365, Int.negSucc 10528830766,
    Int.ofNat 3991018003, Int.ofNat 3544662573, Int.negSucc 5864132985, Int.ofNat 2951770280, Int.ofNat 990247956, Int.negSucc 2708960171, Int.ofNat 1842614605, Int.negSucc 73287989,
    Int.negSucc 856959877, Int.ofNat 746971954, Int.negSucc 165113031, Int.negSucc 219700189, Int.ofNat 102956680, Int.ofNat 79613104, Int.negSucc 190135473, Int.ofNat 162843582,
    Int.ofNat 113080203, Int.negSucc 175481429, Int.ofNat 204463691, Int.negSucc 195986807, Int.negSucc 102487482, Int.ofNat 193887822, Int.negSucc 130069839, Int.ofNat 171490745,
    Int.ofNat 159568141, Int.negSucc 297078331, Int.negSucc 109788398, Int.ofNat 239053302, Int.ofNat 21605774, Int.negSucc 246326728, Int.negSucc 14957265, Int.ofNat 150982760,
    Int.ofNat 19860111, Int.negSucc 13982043, Int.negSucc 4120887, Int.negSucc 27752045, Int.ofNat 2361333, Int.ofNat 6998778, Int.negSucc 10320044, Int.ofNat 5263367,
    Int.ofNat 4895980, Int.negSucc 4867603, Int.ofNat 1799478, Int.ofNat 747588, Int.negSucc 1477688, Int.ofNat 863326, Int.negSucc 219911, Int.negSucc 98857,
    Int.ofNat 146229, Int.negSucc 98901, Int.ofNat 50657, Int.negSucc 22812, Int.ofNat 9808, Int.negSucc 4144, Int.ofNat 1682, Int.negSucc 634
],
  [
    Int.negSucc 2525974844300, Int.ofNat 5037063611469, Int.negSucc 4922612669615, Int.ofNat 4537697064776, Int.negSucc 3710850751113, Int.ofNat 2385605929564, Int.negSucc 695103072272, Int.negSucc 1050255507986,
    Int.ofNat 2466014399072, Int.negSucc 3245276924380, Int.ofNat 3283803045826, Int.negSucc 2714487167738, Int.ofNat 1834879984194, Int.negSucc 969306308972, Int.ofNat 341095251288, Int.negSucc 14645614385,
    Int.negSucc 76511046422, Int.ofNat 52413162225, Int.negSucc 11106180645, Int.negSucc 4837426405, Int.negSucc 740838187, Int.ofNat 8419443273, Int.negSucc 7077703109, Int.negSucc 639256813,
    Int.ofNat 6333334783, Int.negSucc 5776786322, Int.ofNat 1013438411, Int.ofNat 2996643203, Int.negSucc 3498709017, Int.ofNat 1389170862, Int.ofNat 915924019, Int.negSucc 1585753686,
    Int.ofNat 887483922, Int.ofNat 48553140, Int.negSucc 474669145, Int.ofNat 182114450, Int.ofNat 117341545, Int.negSucc 157758486, Int.ofNat 29306693, Int.ofNat 305777369,
    Int.negSucc 256110601, Int.ofNat 74014132, Int.ofNat 61106872, Int.negSucc 339125146, Int.ofNat 201264769, Int.ofNat 96834967, Int.negSucc 82766288, Int.ofNat 265799190,
    Int.negSucc 75701183, Int.negSucc 382599053, Int.ofNat 147659836, Int.ofNat 226909653, Int.negSucc 202689770, Int.negSucc 159150731, Int.ofNat 110367118, Int.ofNat 97688036,
    Int.ofNat 7773294, Int.negSucc 27174853, Int.negSucc 29827663, Int.ofNat 8580083, Int.ofNat 2174582, Int.negSucc 13929820, Int.ofNat 8835143, Int.ofNat 4496089,
    Int.negSucc 5558384, Int.ofNat 2958277, Int.ofNat 211270, Int.negSucc 1469333, Int.ofNat 994720, Int.negSucc 367171, Int.ofNat 13678, Int.ofNat 75525,
    Int.negSucc 73169, Int.ofNat 57334, Int.negSucc 42225, Int.ofNat 27788, Int.negSucc 15687, Int.ofNat 7524, Int.negSucc 3086, Int.ofNat 1088
],
  [
    Int.negSucc 258109053834, Int.ofNat 733939170337, Int.negSucc 1366652608215, Int.ofNat 2334142863069, Int.negSucc 3461489740575, Int.ofNat 4477057746013, Int.negSucc 5075498340793, Int.ofNat 5032373381412,
    Int.negSucc 4310340589712, Int.ofNat 3092678090943, Int.negSucc 1714655552972, Int.ofNat 526469956366, Int.ofNat 243140735944, Int.negSucc 551990979435, Int.ofNat 517955677858, Int.negSucc 326935564095,
    Int.ofNat 137188915874, Int.negSucc 25433814311, Int.negSucc 8764411101, Int.ofNat 3973519449, Int.ofNat 4238554533, Int.negSucc 2677099220, Int.negSucc 4002851165, Int.ofNat 6969531047,
    Int.negSucc 3888147824, Int.negSucc 1460986192, Int.ofNat 4121704896, Int.negSucc 2700720236, Int.negSucc 406890264, Int.ofNat 2422723763, Int.negSucc 2023271172, Int.ofNat 352643910,
    Int.ofNat 978220861, Int.negSucc 1303855666, Int.ofNat 674437678, Int.negSucc 112740135, Int.negSucc 132959940, Int.ofNat 192334878, Int.negSucc 46666262, Int.ofNat 265319596,
    Int.negSucc 371670298, Int.ofNat 247478742, Int.negSucc 165780006, Int.negSucc 284049246, Int.ofNat 473381552, Int.negSucc 173665627, Int.ofNat 76856904, Int.ofNat 278099767,
    Int.negSucc 401055266, Int.negSucc 143659659, Int.ofNat 320373791, Int.negSucc 26315780, Int.negSucc 224250014, Int.negSucc 31742363, Int.ofNat 137557729, Int.ofNat 93322082,
    Int.negSucc 56936313, Int.negSucc 46076508, Int.ofNat 25305694, Int.negSucc 7054822, Int.negSucc 17905396, Int.ofNat 14352731, Int.ofNat 2199505, Int.negSucc 6078889,
    Int.ofNat 5000880, Int.negSucc 715913, Int.negSucc 1601887, Int.ofNat 1348782, Int.negSucc 602531, Int.ofNat 107869, Int.ofNat 40166, Int.negSucc 65795,
    Int.ofNat 67791, Int.negSucc 59608, Int.ofNat 42623, Int.negSucc 24510, Int.ofNat 11444, Int.negSucc 4385, Int.ofNat 1375, Int.negSucc 351
],
  [
    Int.ofNat 3863259909672, Int.negSucc 7414506535914, Int.ofNat 6562011447285, Int.negSucc 5375387281983, Int.ofNat 4083300418686, Int.negSucc 2844796716762, Int.ofNat 1722956947264, Int.negSucc 725092838885,
    Int.negSucc 132642945825, Int.ofNat 794375325531, Int.negSucc 1186922815541, Int.ofNat 1275572690329, Int.negSucc 1102958730379, Int.ofNat 782446605849, Int.negSucc 447600967364, Int.ofNat 195613695145,
    Int.negSucc 57283311244, Int.ofNat 7854679852, Int.negSucc 1355341158, Int.ofNat 2603154433, Int.ofNat 517432097, Int.negSucc 4774742424, Int.ofNat 4474792719, Int.ofNat 60671994,
    Int.negSucc 4442063403, Int.ofNat 4971275724, Int.negSucc 1984297452, Int.negSucc 1273697063, Int.ofNat 2407779266, Int.negSucc 1103944221, Int.negSucc 722333868, Int.ofNat 1450101526,
    Int.negSucc 876421699, Int.negSucc 364809759, Int.ofNat 1003898366, Int.negSucc 934905711, Int.ofNat 452032195, Int.ofNat 157699806, Int.negSucc 276136993, Int.ofNat 360742669,
    Int.negSucc 371691200, Int.ofNat 189965075, Int.negSucc 227144553, Int.negSucc 33778873, Int.ofNat 353242057, Int.negSucc 244111670, Int.ofNat 242619401, Int.negSucc 1548378,
    Int.negSucc 362103642, Int.ofNat 136945130, Int.ofNat 210266507, Int.negSucc 147488498, Int.negSucc 202811745, Int.ofNat 82572055, Int.ofNat 197708692, Int.negSucc 35004646,
    Int.negSucc 82122017, Int.ofNat 30567136, Int.negSucc 9067009, Int.negSucc 19097396, Int.ofNat 17789905, Int.negSucc 3365814, Int.negSucc 3331419, Int.ofNat 6866426,
    Int.negSucc 3173249, Int.negSucc 341255, Int.ofNat 1319444, Int.negSucc 1192112, Int.ofNat 662219, Int.negSucc 220988, Int.negSucc 65067, Int.ofNat 175219,
    Int.negSucc 158126, Int.ofNat 93608, Int.negSucc 38243, Int.ofNat 8775, Int.ofNat 1311, Int.negSucc 2625, Int.ofNat 1637, Int.negSucc 726
],
  [
    Int.negSucc 5139789383920, Int.ofNat 9135753025047, Int.negSucc 6062021416910, Int.ofNat 1993760471860, Int.ofNat 1909944813590, Int.negSucc 4677443363832, Int.ofNat 5824601287231, Int.negSucc 5434611263719,
    Int.ofNat 4020774364377, Int.negSucc 2261041382301, Int.ofNat 735085398264, Int.ofNat 238115195022, Int.negSucc 623164929431, Int.ofNat 583124557475, Int.negSucc 349379367477, Int.ofNat 112555687407,
    Int.ofNat 30456448531, Int.negSucc 71520177483, Int.ofNat 51746627483, Int.negSucc 18611621387, Int.negSucc 794145933, Int.ofNat 2929859538, Int.ofNat 2308641944, Int.negSucc 5286514867,
    Int.ofNat 3057354127, Int.ofNat 1455231903, Int.negSucc 4044855021, Int.ofNat 3397130414, Int.negSucc 802953144, Int.negSucc 1227536990, Int.ofNat 1511837662, Int.negSucc 607692823,
    Int.negSucc 450593700, Int.ofNat 609068200, Int.negSucc 138830310, Int.negSucc 406584466, Int.ofNat 682138175, Int.negSucc 333734069, Int.negSucc 30942148, Int.ofNat 299226858,
    Int.negSucc 457126396, Int.ofNat 220468199, Int.negSucc 117811016, Int.ofNat 6378948, Int.ofNat 255309138, Int.negSucc 199366537, Int.ofNat 131657554, Int.negSucc 86106032,
    Int.negSucc 211132843, Int.ofNat 276938320, Int.ofNat 109895691, Int.negSucc 323067969, Int.negSucc 57296510, Int.ofNat 248141066, Int.ofNat 50743321, Int.negSucc 92510237,
    Int.negSucc 11627569, Int.ofNat 74309, Int.negSucc 5345240, Int.ofNat 7848168, Int.negSucc 7408073, Int.ofNat 3490017, Int.ofNat 5520586, Int.negSucc 5388200,
    Int.ofNat 2625723, Int.negSucc 93731, Int.negSucc 1660315, Int.ofNat 1829004, Int.negSucc 1038121, Int.ofNat 117451, Int.ofNat 359366, Int.negSucc 386388,
    Int.ofNat 222988, Int.negSucc 73671, Int.ofNat 115, Int.ofNat 18114, Int.negSucc 14332, Int.ofNat 7412, Int.negSucc 2999, Int.ofNat 1004
],
  [
    Int.ofNat 4510805512859, Int.negSucc 7470318535952, Int.ofNat 3429557144003, Int.ofNat 1538084036474, Int.negSucc 5610389931042, Int.ofNat 7471184704829, Int.negSucc 6790750753595, Int.ofNat 4228748752931,
    Int.negSucc 1013114887160, Int.negSucc 1652324936721, Int.ofNat 3056605942615, Int.negSucc 3139000216789, Int.ofNat 2332968079627, Int.negSucc 1243612248615, Int.ofNat 349297312772, Int.ofNat 143137292096,
    Int.negSucc 273618196032, Int.ofNat 203811943130, Int.negSucc 90369302605, Int.ofNat 16722856988, Int.ofNat 6070505168, Int.negSucc 2807453258, Int.negSucc 2334741071, Int.ofNat 1121745208,
    Int.ofNat 2874417197, Int.negSucc 4091505744, Int.ofNat 1715958796, Int.ofNat 1621580255, Int.negSucc 3045564843, Int.ofNat 2013730092, Int.negSucc 176435717, Int.negSucc 1059778918,
    Int.ofNat 957800536, Int.negSucc 227874126, Int.negSucc 270780468, Int.ofNat 374315168, Int.ofNat 45898629, Int.negSucc 320211228, Int.ofNat 314467679, Int.negSucc 218250727,
    Int.negSucc 157852843, Int.ofNat 286673769, Int.negSucc 250613780, Int.ofNat 266137142, Int.ofNat 22938362, Int.negSucc 252612471, Int.ofNat 206287860, Int.negSucc 240631678,
    Int.ofNat 27506108, Int.ofNat 397938348, Int.negSucc 255293327, Int.negSucc 256547294, Int.ofNat 212545691, Int.ofNat 151167136, Int.negSucc 35242450, Int.negSucc 81185099,
    Int.negSucc 19147329, Int.ofNat 39524699, Int.negSucc 10354687, Int.negSucc 18762641, Int.ofNat 19528228, Int.negSucc 871431, Int.negSucc 7654048, Int.ofNat 8340343,
    Int.negSucc 3447052, Int.negSucc 2108615, Int.ofNat 3861667, Int.negSucc 2444813, Int.ofNat 318601, Int.ofNat 792959, Int.negSucc 820043, Int.ofNat 421108,
    Int.negSucc 90891, Int.negSucc 47066, Int.ofNat 61962, Int.negSucc 38300, Int.ofNat 16891, Int.negSucc 5767, Int.ofNat 1531, Int.negSucc 298
]
]

private def st_HH_cc1_p5 : List (List Int) := [
  [
    Int.negSucc 975474030279, Int.ofNat 1391292644221, Int.negSucc 43637558738, Int.negSucc 1286410209333, Int.ofNat 1772512669198, Int.negSucc 1022610399857, Int.negSucc 720793314670, Int.ofNat 2730693040518,
    Int.negSucc 4187970824105, Int.ofNat 4580833974922, Int.negSucc 3901216761240, Int.ofNat 2564492023531, Int.negSucc 1143334389580, Int.ofNat 85327900421, Int.ofNat 438477274304, Int.negSucc 515241452726,
    Int.ofNat 358217991655, Int.negSucc 165291407537, Int.ofNat 40356558391, Int.ofNat 5376741021, Int.negSucc 7107678507, Int.ofNat 141795824, Int.ofNat 1198556402, Int.ofNat 1296521139,
    Int.negSucc 1874376100, Int.negSucc 424577903, Int.ofNat 2877763311, Int.negSucc 3006054408, Int.ofNat 859824888, Int.ofNat 1248579544, Int.negSucc 1980238141, Int.ofNat 1131513689,
    Int.ofNat 92721630, Int.negSucc 580899560, Int.ofNat 467495190, Int.ofNat 111802602, Int.negSucc 353759037, Int.ofNat 161403522, Int.ofNat 43293944, Int.negSucc 399524695,
    Int.ofNat 367217923, Int.negSucc 108943941, Int.negSucc 15368713, Int.ofNat 325307217, Int.negSucc 377938961, Int.ofNat 76027606, Int.ofNat 27231671, Int.negSucc 229792110,
    Int.ofNat 366945825, Int.ofNat 55397011, Int.negSucc 373197027, Int.ofNat 20662146, Int.ofNat 246217854, Int.ofNat 79699366, Int.negSucc 137109807, Int.negSucc 70494096,
    Int.ofNat 82636411, Int.negSucc 14454452, Int.negSucc 34479781, Int.ofNat 36228296, Int.negSucc 11112790, Int.negSucc 8234517, Int.ofNat 17800311, Int.negSucc 11446452,
    Int.negSucc 1224334, Int.ofNat 7453939, Int.negSucc 5705198, Int.ofNat 1180888, Int.ofNat 1534268, Int.negSucc 1755575, Int.ofNat 886289, Int.negSucc 135562,
    Int.negSucc 163201, Int.ofNat 171373, Int.negSucc 97355, Int.ofNat 39074, Int.negSucc 11344, Int.ofNat 2033, Int.ofNat 61, Int.negSucc 226
],
  [
    Int.negSucc 1453605577680, Int.ofNat 2381472558711, Int.negSucc 904968338726, Int.negSucc 1219817529626, Int.ofNat 3508116266655, Int.negSucc 5379701596359, Int.ofNat 6322000083078, Int.negSucc 6078966172614,
    Int.ofNat 4765067725385, Int.negSucc 2830713103525, Int.ofNat 878069895699, Int.ofNat 580752256689, Int.negSucc 1304339890938, Int.ofNat 1356806495291, Int.negSucc 1004583111262, Int.ofNat 550203309368,
    Int.negSucc 200170113201, Int.ofNat 20262835159, Int.ofNat 27939790866, Int.negSucc 16944000009, Int.ofNat 303524824, Int.ofNat 4222580303, Int.negSucc 1194073149, Int.negSucc 783071212,
    Int.negSucc 358855244, Int.ofNat 1803123112, Int.negSucc 1228336964, Int.negSucc 1018316835, Int.ofNat 2429905039, Int.negSucc 2019671463, Int.ofNat 284171557, Int.ofNat 1205845347,
    Int.negSucc 1359718150, Int.ofNat 751449967, Int.ofNat 123826853, Int.negSucc 422264526, Int.ofNat 185655743, Int.negSucc 20653426, Int.negSucc 181251543, Int.ofNat 11528226,
    Int.ofNat 227229236, Int.negSucc 165001902, Int.ofNat 187268651, Int.ofNat 8358201, Int.negSucc 286953928, Int.ofNat 167313442, Int.negSucc 78301299, Int.negSucc 2720004,
    Int.ofNat 272739978, Int.negSucc 182201509, Int.negSucc 300572682, Int.ofNat 244585882, Int.ofNat 264931353, Int.negSucc 167761813, Int.negSucc 124510389, Int.ofNat 84612241,
    Int.negSucc 3616032, Int.negSucc 22968625, Int.ofNat 26643263, Int.negSucc 21787394, Int.ofNat 4425495, Int.ofNat 20486020, Int.negSucc 21747734, Int.ofNat 3912364,
    Int.ofNat 9832666, Int.negSucc 10354169, Int.ofNat 3585157, Int.ofNat 1793033, Int.negSucc 2986602, Int.ofNat 1775790, Int.negSucc 417363, Int.negSucc 222098,
    Int.ofNat 302828, Int.negSucc 190544, Int.ofNat 85316, Int.negSucc 30115, Int.ofNat 8882, Int.negSucc 2363, Int.ofNat 637, Int.negSucc 196
],
  [
    Int.ofNat 2577443064422, Int.negSucc 4182126349578, Int.ofNat 1629925891308, Int.ofNat 1551492082170, Int.negSucc 4211228580870, Int.ofNat 5450227369536, Int.negSucc 4953098334061, Int.ofNat 3060703251784,
    Int.negSucc 569542735339, Int.negSucc 1635748343204, Int.ofNat 2936696554953, Int.negSucc 3168242608567, Int.ofNat 2579861887385, Int.negSucc 1630771265179, Int.ofNat 748289978205, Int.negSucc 169831078063,
    Int.negSucc 80288533046, Int.ofNat 111857153091, Int.negSucc 59643049363, Int.ofNat 11749772576, Int.ofNat 5880509879, Int.negSucc 3981619133, Int.negSucc 621490487, Int.ofNat 1127414988,
    Int.ofNat 282283122, Int.negSucc 543579794, Int.negSucc 745436416, Int.ofNat 1391439022, Int.negSucc 523565531, Int.negSucc 1055581728, Int.ofNat 1874995259, Int.negSucc 1110961784,
    Int.negSucc 170985025, Int.ofNat 1145201747, Int.negSucc 1135474959, Int.ofNat 425735999, Int.ofNat 76454955, Int.negSucc 391354081, Int.ofNat 273822539, Int.negSucc 62632795,
    Int.ofNat 142542219, Int.negSucc 86739103, Int.ofNat 96207676, Int.negSucc 96891270, Int.negSucc 201423867, Int.ofNat 286237389, Int.negSucc 126450236, Int.ofNat 59335367,
    Int.ofNat 192361870, Int.negSucc 458210359, Int.ofNat 3318115, Int.ofNat 483445425, Int.negSucc 115759757, Int.negSucc 199506066, Int.ofNat 63889779, Int.negSucc 3896206,
    Int.ofNat 21084207, Int.ofNat 8843773, Int.negSucc 50650880, Int.ofNat 34945708, Int.ofNat 19333701, Int.negSucc 37213587, Int.ofNat 14446812, Int.ofNat 10295899,
    Int.negSucc 15465117, Int.ofNat 6741787, Int.ofNat 1767942, Int.negSucc 4160745, Int.ofNat 2580244, Int.negSucc 603713, Int.negSucc 308095, Int.ofNat 397058,
    Int.negSucc 233123, Int.ofNat 100441, Int.negSucc 39375, Int.ofNat 17221, Int.negSucc 8639, Int.ofNat 4296, Int.negSucc 1908, Int.ofNat 728
],
  [
    Int.negSucc 3410398377173, Int.ofNat 5934868911577, Int.negSucc 3700664388555, Int.ofNat 1166724981092, Int.ofNat 534246098758, Int.negSucc 744531853116, Int.negSucc 438826059821, Int.ofNat 2288531666949,
    Int.negSucc 3869966904117, Int.ofNat 4507902604013, Int.negSucc 4051044270322, Int.ofNat 2835730481596, Int.negSucc 1424460150023, Int.ofNat 301966157993, Int.ofNat 310912100124, Int.negSucc 462730739382,
    Int.ofNat 350945110260, Int.negSucc 175236203624, Int.ofNat 50712295846, Int.ofNat 376784065, Int.negSucc 6338702543, Int.ofNat 200572907, Int.ofNat 2205726961, Int.negSucc 916150727,
    Int.negSucc 262665932, Int.negSucc 200154266, Int.ofNat 637179228, Int.negSucc 50119967, Int.negSucc 873716786, Int.ofNat 1097485990, Int.negSucc 46918239, Int.negSucc 1032608732,
    Int.ofNat 1377579750, Int.negSucc 741514659, Int.negSucc 349549246, Int.ofNat 807962375, Int.negSucc 787249038, Int.ofNat 334658811, Int.ofNat 117377012, Int.negSucc 112601463,
    Int.ofNat 160157862, Int.negSucc 149485886, Int.ofNat 104212614, Int.negSucc 287937726, Int.ofNat 181768295, Int.ofNat 156626817, Int.negSucc 237386906, Int.ofNat 323463509,
    Int.negSucc 275667538, Int.negSucc 320960841, Int.ofNat 515534387, Int.ofNat 82593379, Int.negSucc 255540251, Int.negSucc 7754088, Int.negSucc 7777872, Int.ofNat 78685045,
    Int.ofNat 5204733, Int.negSucc 101256247, Int.ofNat 70482002, Int.ofNat 28523012, Int.negSucc 65420332, Int.ofNat 30737417, Int.ofNat 13192550, Int.negSucc 25890796,
    Int.ofNat 12764075, Int.ofNat 2133065, Int.negSucc 6755928, Int.ofNat 4084103, Int.negSucc 659078, Int.negSucc 749288, Int.ofNat 685074, Int.negSucc 287231,
    Int.ofNat 55636, Int.ofNat 6136, Int.negSucc 4644, Int.negSucc 2525, Int.ofNat 3913, Int.negSucc 2532, Int.ofNat 1142, Int.negSucc 408
],
  [
    Int.ofNat 2203416438938, Int.negSucc 4125366623515, Int.ofNat 3457617156777, Int.negSucc 2814425976380, Int.ofNat 2566783169456, Int.negSucc 2800199669058, Int.ofNat 3261092560237, Int.negSucc 3520790642237,
    Int.ofNat 3243463906129, Int.negSucc 2380977002866, Int.ofNat 1185001608025, Int.negSucc 47311927310, Int.negSucc 712186979992, Int.ofNat 983627229804, Int.negSucc 867149467788, Int.ofNat 569624064636,
    Int.negSucc 279037180844, Int.ofNat 91744415687, Int.negSucc 11835121630, Int.negSucc 4122843759, Int.negSucc 311901118, Int.ofNat 3059149939, Int.negSucc 1705027132, Int.negSucc 142644824,
    Int.ofNat 368898100, Int.negSucc 63288904, Int.ofNat 311472201, Int.negSucc 690544144, Int.ofNat 630781537, Int.ofNat 268531002, Int.negSucc 908056755, Int.ofNat 776302133,
    Int.negSucc 293871, Int.negSucc 860208769, Int.ofNat 852858775, Int.negSucc 384734868, Int.negSucc 237112277, Int.ofNat 591440305, Int.negSucc 332297873, Int.ofNat 114343268,
    Int.ofNat 44540613, Int.negSucc 136964085, Int.negSucc 52588223, Int.ofNat 1663217, Int.ofNat 204746509, Int.negSucc 129074384, Int.ofNat 96435731, Int.negSucc 34091227,
    Int.negSucc 348580811, Int.ofNat 258753603, Int.ofNat 277367104, Int.negSucc 127183862, Int.negSucc 177698793, Int.negSucc 35960340, Int.ofNat 170397209, Int.negSucc 8180369,
    Int.negSucc 139610625, Int.ofNat 95792236, Int.ofNat 31326597, Int.negSucc 82485684, Int.ofNat 45404184, Int.ofNat 12281262, Int.negSucc 35522541, Int.ofNat 21027900,
    Int.ofNat 1141282, Int.negSucc 10057675, Int.ofNat 6944993, Int.negSucc 1474531, Int.negSucc 1155407, Int.ofNat 1258008, Int.negSucc 613263, Int.ofNat 156291,
    Int.ofNat 13322, Int.negSucc 41629, Int.ofNat 31607, Int.negSucc 18883, Int.ofNat 10020, Int.negSucc 4762, Int.ofNat 2000, Int.negSucc 740
],
  [
    Int.negSucc 1525844504745, Int.ofNat 2852485196041, Int.negSucc 2335176220415, Int.ofNat 1691815531921, Int.negSucc 1111288644822, Int.ofNat 680718335751, Int.negSucc 364074905483, Int.ofNat 65966021012,
    Int.ofNat 276654184246, Int.negSucc 639896609828, Int.ofNat 931379199846, Int.negSucc 1056995528065, Int.ofNat 985438093192, Int.negSucc 765397640675, Int.ofNat 492865327746, Int.negSucc 257305543803,
    Int.ofNat 103871566924, Int.negSucc 29880085270, Int.ofNat 5791706204, Int.negSucc 1906594654, Int.ofNat 1207188025, Int.ofNat 198423290, Int.negSucc 1370752025, Int.ofNat 1394611034,
    Int.negSucc 885893099, Int.ofNat 648758024, Int.negSucc 350010342, Int.negSucc 60289619, Int.ofNat 778465485, Int.negSucc 1030908027, Int.ofNat 583075369, Int.ofNat 123172252,
    Int.negSucc 723088961, Int.ofNat 506615763, Int.negSucc 11898417, Int.negSucc 349885839, Int.ofNat 414913375, Int.ofNat 36963273, Int.negSucc 279753191, Int.ofNat 242761337,
    Int.negSucc 126546782, Int.negSucc 225473601, Int.ofNat 259666181, Int.negSucc 12660929, Int.ofNat 1381493, Int.ofNat 103824410, Int.negSucc 205164489, Int.negSucc 97318886,
    Int.ofNat 56269289, Int.ofNat 195656933, Int.ofNat 206743207, Int.negSucc 306699067, Int.negSucc 202269768, Int.ofNat 314438936, Int.negSucc 5037844, Int.negSucc 182100229,
    Int.ofNat 119251938, Int.ofNat 12394094, Int.negSucc 74814027, Int.ofNat 59979522, Int.negSucc 5395899, Int.negSucc 32940601, Int.ofNat 28489399, Int.negSucc 4481659,
    Int.negSucc 9565741, Int.ofNat 8653885, Int.negSucc 2856296, Int.negSucc 628037, Int.ofNat 1295083, Int.negSucc 891205, Int.ofNat 445166, Int.negSucc 162005,
    Int.ofNat 7068, Int.ofNat 57378, Int.negSucc 63855, Int.ofNat 45409, Int.negSucc 24963, Int.ofNat 11290, Int.negSucc 4336, Int.ofNat 1438
],
  [
    Int.ofNat 426247919714, Int.negSucc 638465246811, Int.ofNat 72964460717, Int.ofNat 648641805194, Int.negSucc 1295074078421, Int.ofNat 1690149396701, Int.negSucc 1767462109510, Int.ofNat 1571804857952,
    Int.negSucc 1216337203233, Int.ofNat 825678186859, Int.negSucc 492073090318, Int.ofNat 258052872912, Int.negSucc 123143450890, Int.ofNat 61463233770, Int.negSucc 41044175944, Int.ofNat 35416817266,
    Int.negSucc 30097160245, Int.ofNat 20662597132, Int.negSucc 9918516115, Int.ofNat 1590561870, Int.ofNat 2159120044, Int.negSucc 2227616996, Int.ofNat 927451024, Int.ofNat 221167263,
    Int.negSucc 485293690, Int.ofNat 710835099, Int.negSucc 852185084, Int.ofNat 1016583234, Int.negSucc 754547076, Int.negSucc 42620495, Int.ofNat 592238767, Int.negSucc 866965844,
    Int.ofNat 393960928, Int.ofNat 186538802, Int.negSucc 349830715, Int.ofNat 304648220, Int.ofNat 190992372, Int.negSucc 370415409, Int.ofNat 152834650, Int.ofNat 5364474,
    Int.negSucc 377533154, Int.ofNat 374028558, Int.negSucc 1969204, Int.negSucc 64723735, Int.ofNat 266525847, Int.negSucc 394913963, Int.negSucc 30887174, Int.ofNat 137279174,
    Int.negSucc 87749124, Int.ofNat 461829467, Int.negSucc 188877825, Int.negSucc 505690999, Int.ofNat 397984909, Int.ofNat 107077557, Int.negSucc 252993208, Int.ofNat 122840587,
    Int.negSucc 1782842, Int.negSucc 64407037, Int.ofNat 86541085, Int.negSucc 37921692, Int.negSucc 29218052, Int.ofNat 44510751, Int.negSucc 16950169, Int.negSucc 7542981,
    Int.ofNat 11541606, Int.negSucc 5647357, Int.ofNat 834606, Int.ofNat 860236, Int.negSucc 1063457, Int.ofNat 842245, Int.negSucc 489215, Int.ofNat 154740,
    Int.ofNat 46270, Int.negSucc 105530, Int.ofNat 86492, Int.negSucc 49692, Int.ofNat 22561, Int.negSucc 8482, Int.ofNat 2697, Int.negSucc 737
],
  [
    Int.ofNat 2554066947963, Int.negSucc 4671217641226, Int.ofNat 3517493694012, Int.negSucc 2044355984964, Int.ofNat 707019107748, Int.ofNat 172032609186, Int.negSucc 508827369868, Int.ofNat 436181420590,
    Int.negSucc 190746193451, Int.negSucc 19804486265, Int.ofNat 95561905367, Int.negSucc 49088944710, Int.negSucc 47890476770, Int.ofNat 124572226936, Int.negSucc 148915588289, Int.ofNat 127124058210,
    Int.negSucc 84977236909, Int.ofNat 45301831166, Int.negSucc 18816273407, Int.ofNat 5322900321, Int.ofNat 157146363, Int.negSucc 1597767931, Int.ofNat 1846963924, Int.negSucc 1408217498,
    Int.ofNat 1140862911, Int.negSucc 790420992, Int.ofNat 346781012, Int.ofNat 144084765, Int.negSucc 883511005, Int.ofNat 1000385299, Int.negSucc 838358906, Int.ofNat 217219027,
    Int.ofNat 350852811, Int.negSucc 277406345, Int.ofNat 150470824, Int.ofNat 252622791, Int.negSucc 280639201, Int.negSucc 150658550, Int.ofNat 324768474, Int.negSucc 557351537,
    Int.ofNat 372497183, Int.ofNat 219821843, Int.negSucc 375271658, Int.ofNat 507893259, Int.negSucc 452580503, Int.negSucc 176264698, Int.ofNat 419700785, Int.negSucc 309147368,
    Int.ofNat 400042254, Int.ofNat 93483905, Int.negSucc 705355841, Int.ofNat 278474383, Int.ofNat 307372298, Int.negSucc 261281017, Int.ofNat 39161398, Int.ofNat 3973901,
    Int.negSucc 32598747, Int.ofNat 100313775, Int.negSucc 69775263, Int.negSucc 28314872, Int.ofNat 65307053, Int.negSucc 29991343, Int.negSucc 8790183, Int.ofNat 17640012,
    Int.negSucc 9769526, Int.ofNat 2164306, Int.ofNat 1167848, Int.negSucc 1992361, Int.ofNat 1690297, Int.negSucc 912637, Int.ofNat 191312, Int.ofNat 178138,
    Int.negSucc 233063, Int.ofNat 152922, Int.negSucc 68638, Int.ofNat 21159, Int.negSucc 3185, Int.negSucc 1027, Int.ofNat 1059, Int.negSucc 520
]
]

private def st_HH_cc1_p6 : List (List Int) := [
  [
    Int.negSucc 3829521539266, Int.ofNat 6741926889518, Int.negSucc 4324823218287, Int.ofNat 1259895932656, Int.ofNat 1450954566717, Int.negSucc 3064225853153, Int.ofNat 3344647034057, Int.negSucc 2567600455520,
    Int.ofNat 1304602828205, Int.negSucc 133388003643, Int.negSucc 587078138522, Int.ofNat 787079935974, Int.negSucc 616521432114, Int.ofNat 304272620498, Int.negSucc 35092537235, Int.negSucc 107925663968,
    Int.ofNat 133335966653, Int.negSucc 94169247345, Int.ofNat 43576133814, Int.negSucc 9630387395, Int.negSucc 3025317737, Int.ofNat 3357329214, Int.negSucc 322567766, Int.negSucc 1294432814,
    Int.ofNat 1192761141, Int.negSucc 908256421, Int.ofNat 701039941, Int.negSucc 885872565, Int.ofNat 501992522, Int.ofNat 165183739, Int.negSucc 725551146, Int.ofNat 1009343253,
    Int.negSucc 439002179, Int.negSucc 80539650, Int.ofNat 475117382, Int.negSucc 509883813, Int.negSucc 38922152, Int.ofNat 258637572, Int.negSucc 363892979, Int.ofNat 259605492,
    Int.ofNat 283365133, Int.negSucc 362155565, Int.ofNat 284548750, Int.negSucc 231163973, Int.negSucc 307472780, Int.ofNat 484454748, Int.negSucc 147088015, Int.ofNat 145813535,
    Int.ofNat 210633098, Int.negSucc 636445321, Int.ofNat 46818655, Int.ofNat 402349321, Int.negSucc 107342074, Int.negSucc 105344248, Int.negSucc 41623864, Int.ofNat 70229450,
    Int.ofNat 87882783, Int.negSucc 113105503, Int.negSucc 7431266, Int.ofNat 72320761, Int.negSucc 38989366, Int.negSucc 5796735, Int.ofNat 17199197, Int.negSucc 10732514,
    Int.ofNat 4213892, Int.negSucc 201887, Int.negSucc 2289695, Int.ofNat 2804219, Int.negSucc 1647869, Int.ofNat 228229, Int.ofNat 483800, Int.negSucc 504831,
    Int.ofNat 268205, Int.negSucc 73960, Int.negSucc 10272, Int.ofNat 25355, Int.negSucc 17397, Int.ofNat 8338, Int.negSucc 3201, Int.ofNat 1031
],
  [
    Int.ofNat 3384081498938, Int.negSucc 5797929608390, Int.ofNat 3274603025857, Int.negSucc 181986641575, Int.negSucc 2344694882917, Int.ofNat 3504853840161, Int.negSucc 3127538784132, Int.ofNat 1654318629446,
    Int.ofNat 143969735192, Int.negSucc 1545359585180, Int.ofNat 2159830544296, Int.negSucc 2003260540449, Int.ofNat 1378116398287, Int.negSucc 660239378506, Int.ofNat 121500626831, Int.ofNat 145339372920,
    Int.negSucc 191608978268, Int.ofNat 129589602443, Int.negSucc 53839150192, Int.ofNat 9065020763, Int.ofNat 3690887998, Int.negSucc 1405999699, Int.negSucc 2162774674, Int.ofNat 2043671543,
    Int.negSucc 547498486, Int.negSucc 596403149, Int.ofNat 557165308, Int.negSucc 316870481, Int.ofNat 507934253, Int.negSucc 445315105, Int.ofNat 337533039, Int.ofNat 381450456,
    Int.negSucc 846607105, Int.ofNat 650844025, Int.negSucc 242508036, Int.negSucc 612698110, Int.ofNat 846356974, Int.negSucc 545427792, Int.ofNat 200905653, Int.ofNat 542112295,
    Int.negSucc 677662716, Int.ofNat 384848802, Int.negSucc 243671182, Int.negSucc 353407774, Int.ofNat 566865145, Int.negSucc 137560214, Int.ofNat 126176462, Int.ofNat 141822647,
    Int.negSucc 475691262, Int.negSucc 52723244, Int.ofNat 274799762, Int.ofNat 124138648, Int.negSucc 157482232, Int.negSucc 211326507, Int.ofNat 217098247, Int.ofNat 108227614,
    Int.negSucc 204445819, Int.ofNat 39314987, Int.ofNat 76823878, Int.negSucc 60099118, Int.ofNat 14035789, Int.ofNat 6694789, Int.negSucc 13473224, Int.ofNat 14224380,
    Int.negSucc 7224854, Int.negSucc 2088150, Int.ofNat 6047665, Int.negSucc 4117211, Int.ofNat 697658, Int.ofNat 1084400, Int.negSucc 1118326, Int.ofNat 528199,
    Int.negSucc 78106, Int.negSucc 86855, Int.ofNat 90356, Int.negSucc 52318, Int.ofNat 22608, Int.negSucc 7873, Int.ofNat 2267, Int.negSucc 545
],
  [
    Int.negSucc 882546515875, Int.ofNat 1449041870470, Int.negSucc 700551033406, Int.ofNat 533710268, Int.ofNat 177138335029, Int.ofNat 358175306409, Int.negSucc 1405244382640, Int.ofNat 2491471185264,
    Int.negSucc 3130724233348, Int.ofNat 3069423144544, Int.negSucc 2379927774928, Int.ofNat 1379867433973, Int.negSucc 441625995844, Int.negSucc 180652207543, Int.ofNat 428184007826, Int.negSucc 398852570239,
    Int.ofNat 249790578735, Int.negSucc 106588978591, Int.ofNat 23572093472, Int.ofNat 3400644868, Int.negSucc 3313134082, Int.negSucc 1201648057, Int.ofNat 1297116143, Int.ofNat 766997140,
    Int.negSucc 1962623617, Int.ofNat 1535513118, Int.negSucc 395630550, Int.ofNat 8896338, Int.ofNat 342309675, Int.negSucc 499316179, Int.ofNat 868071801, Int.negSucc 1032311065,
    Int.ofNat 375992592, Int.ofNat 238938406, Int.negSucc 934591345, Int.ofNat 950850878, Int.negSucc 294111162, Int.negSucc 128330069, Int.ofNat 652270807, Int.negSucc 613638283,
    Int.ofNat 120937490, Int.ofNat 16903185, Int.negSucc 359137953, Int.ofNat 433991450, Int.negSucc 5411590, Int.ofNat 11870274, Int.ofNat 53844294, Int.negSucc 309280744,
    Int.ofNat 31939931, Int.ofNat 63212761, Int.ofNat 239714157, Int.negSucc 45528729, Int.negSucc 424301739, Int.ofNat 288762833, Int.ofNat 209300009, Int.negSucc 311797201,
    Int.ofNat 60184796, Int.ofNat 102395524, Int.negSucc 87759222, Int.ofNat 37306510, Int.negSucc 5065342, Int.negSucc 22023961, Int.ofNat 33201382, Int.negSucc 18122913,
    Int.negSucc 4777609, Int.ofNat 14128855, Int.negSucc 9074379, Int.ofNat 905209, Int.ofNat 2961854, Int.negSucc 2660442, Int.ofNat 1085557, Int.negSucc 23888,
    Int.negSucc 295976, Int.ofNat 244931, Int.negSucc 126275, Int.ofNat 48344, Int.negSucc 14148, Int.ofNat 2972, Int.negSucc 291, Int.negSucc 95
],
  [
    Int.negSucc 3989321750839, Int.ofNat 6914270316024, Int.negSucc 4066389047358, Int.ofNat 344441208591, Int.ofNat 3112058734722, Int.negSucc 5337858737522, Int.ofNat 5862349885633, Int.negSucc 4819741729810,
    Int.ofNat 2823397013399, Int.negSucc 672664134604, Int.negSucc 966071102437, Int.ofNat 1769690260969, Int.negSucc 1789192854426, Int.ofNat 1323127460476, Int.negSucc 726526411013, Int.ofNat 253475037583,
    Int.ofNat 1791909234, Int.negSucc 75372936820, Int.ofNat 55620255619, Int.negSucc 18737132380, Int.negSucc 1145771085, Int.ofNat 3271546310, Int.ofNat 545816910, Int.negSucc 1887198440,
    Int.ofNat 468021535, Int.ofNat 1544547207, Int.negSucc 1897571492, Int.ofNat 1361944280, Int.negSucc 752810084, Int.ofNat 277009707, Int.negSucc 15511210, Int.negSucc 798948443,
    Int.ofNat 1320627607, Int.negSucc 1359546126, Int.ofNat 841609179, Int.ofNat 289308988, Int.negSucc 867841802, Int.ofNat 1037427177, Int.negSucc 780079986, Int.ofNat 25214041,
    Int.ofNat 259854607, Int.negSucc 432424016, Int.ofNat 530045417, Int.negSucc 122136311, Int.ofNat 7704656, Int.negSucc 11645765, Int.negSucc 333713372, Int.ofNat 225736192,
    Int.negSucc 35730897, Int.ofNat 190646808, Int.ofNat 123594450, Int.negSucc 532985723, Int.ofNat 230874147, Int.ofNat 334888643, Int.negSucc 349217608, Int.ofNat 15099066,
    Int.ofNat 131056215, Int.negSucc 82030248, Int.ofNat 39952131, Int.negSucc 19546383, Int.negSucc 22586101, Int.ofNat 49831527, Int.negSucc 29241258, Int.negSucc 8474205,
    Int.ofNat 23393295, Int.negSucc 13676807, Int.negSucc 271170, Int.ofNat 5871515, Int.negSucc 4368643, Int.ofNat 1311543, Int.ofNat 376521, Int.negSucc 675066,
    Int.ofNat 429560, Int.negSucc 176999, Int.ofNat 48513, Int.negSucc 6005, Int.negSucc 2091, Int.ofNat 1673, Int.negSucc 640, Int.ofNat 165
],
  [
    Int.ofNat 5411577175459, Int.negSucc 9355672875988, Int.ofNat 5549378464258, Int.negSucc 916058812842, Int.negSucc 2808941744869, Int.ofNat 4419667871923, Int.negSucc 3694098070631, Int.ofNat 1356455469546,
    Int.ofNat 1373571394335, Int.negSucc 3381091646352, Int.ofNat 4094192973977, Int.negSucc 3591847034029, Int.ofNat 2395246962117, Int.negSucc 1122875066221, Int.ofNat 201407427712, Int.ofNat 240977794862,
    Int.negSucc 311700509646, Int.ofNat 206275156107, Int.negSucc 83121051147, Int.ofNat 12540220157, Int.ofNat 7035308624, Int.negSucc 3489922547, Int.negSucc 770941450, Int.ofNat 430110780,
    Int.ofNat 1695207189, Int.negSucc 2087627827, Int.ofNat 727258365, Int.ofNat 467128006, Int.negSucc 1128132058, Int.ofNat 978576343, Int.negSucc 1024007540, Int.ofNat 1012892169,
    Int.negSucc 512102764, Int.negSucc 71650466, Int.ofNat 942415368, Int.negSucc 1116728378, Int.ofNat 675907582, Int.negSucc 216201037, Int.negSucc 447815833, Int.ofNat 485578886,
    Int.negSucc 249973926, Int.ofNat 244598394, Int.ofNat 50469051, Int.negSucc 56639010, Int.negSucc 94481780, Int.negSucc 237832748, Int.ofNat 247869308, Int.negSucc 85295587,
    Int.ofNat 131345128, Int.ofNat 221069338, Int.negSucc 525461684, Int.ofNat 149632168, Int.ofNat 375445949, Int.negSucc 299446090, Int.negSucc 33443436, Int.ofNat 96918369,
    Int.negSucc 27271560, Int.ofNat 51035463, Int.negSucc 70246872, Int.negSucc 5813267, Int.ofNat 75196804, Int.negSucc 53127617, Int.negSucc 9338346, Int.ofNat 35954337,
    Int.negSucc 20295091, Int.negSucc 2082301, Int.ofNat 9737816, Int.negSucc 5989336, Int.ofNat 829060, Int.ofNat 1320363, Int.negSucc 1179466, Int.ofNat 488260,
    Int.negSucc 63673, Int.negSucc 58335, Int.ofNat 49969, Int.negSucc 21984, Int.ofNat 6013, Int.negSucc 596, Int.negSucc 406, Int.ofNat 299
],
  [
    Int.negSucc 2045697278022, Int.ofNat 3640762168658, Int.negSucc 2562463341634, Int.ofNat 1509559016137, Int.negSucc 1122566793583, Int.ofNat 1649917612781, Int.negSucc 2813855101219, Int.ofNat 3982391580301,
    Int.negSucc 4530943615658, Int.ofNat 4164896433827, Int.negSucc 3031473623742, Int.ofNat 1584899220020, Int.negSucc 321515778201, Int.negSucc 451504797382, Int.ofNat 699339181646, Int.negSucc 589105936823,
    Int.ofNat 347446578733, Int.negSucc 139441386580, Int.ofNat 26993623090, Int.ofNat 7125078040, Int.negSucc 5443682859, Int.negSucc 503972344, Int.ofNat 1262793040, Int.ofNat 333426542,
    Int.negSucc 687638461, Int.negSucc 776219343, Int.ofNat 1810343813, Int.negSucc 1898395978, Int.ofNat 1122816619, Int.negSucc 379088207, Int.ofNat 28571724, Int.ofNat 536866116,
    Int.negSucc 888146070, Int.ofNat 1181587837, Int.negSucc 969568343, Int.ofNat 197868631, Int.ofNat 294438351, Int.negSucc 658943149, Int.ofNat 547135796, Int.negSucc 149584631,
    Int.ofNat 129119190, Int.negSucc 28972066, Int.negSucc 7477438, Int.negSucc 62563550, Int.negSucc 262014829, Int.ofNat 407311149, Int.negSucc 188231845, Int.ofNat 46702020,
    Int.ofNat 249926886, Int.negSucc 500250229, Int.ofNat 158333896, Int.ofNat 305190074, Int.negSucc 239379645, Int.ofNat 4991638, Int.negSucc 24554365, Int.ofNat 39658667,
    Int.ofNat 119474831, Int.negSucc 181128342, Int.ofNat 19484724, Int.ofNat 134994764, Int.negSucc 108521233, Int.negSucc 7316289, Int.ofNat 63594392, Int.negSucc 39145476,
    Int.negSucc 2249037, Int.ofNat 17791434, Int.negSucc 11324959, Int.ofNat 1466738, Int.ofNat 2774775, Int.negSucc 2459134, Int.ofNat 987129, Int.negSucc 62657,
    Int.negSucc 203666, Int.ofNat 171031, Int.negSucc 88472, Int.ofNat 35131, Int.negSucc 11532, Int.ofNat 3267, Int.negSucc 835, Int.ofNat 200
],
  [
    Int.negSucc 3244797826904, Int.ofNat 5530847156566, Int.negSucc 2972323834113, Int.negSucc 347551838102, Int.ofNat 3373076596449, Int.negSucc 5207813489228, Int.ofNat 5421354057614, Int.negSucc 4164439986926,
    Int.ofNat 2054672295741, Int.ofNat 110353748252, Int.negSucc 1673785387142, Int.ofNat 2336328795727, Int.negSucc 2184922378678, Int.ofNat 1558508570393, Int.negSucc 840535817510, Int.ofNat 295622031165,
    Int.negSucc 8715488917, Int.negSucc 72653660036, Int.ofNat 52858111193, Int.negSucc 15609465832, Int.negSucc 3357404439, Int.ofNat 4463388773, Int.negSucc 653540115, Int.negSucc 797396985,
    Int.negSucc 490600382, Int.ofNat 1420658586, Int.negSucc 892417507, Int.negSucc 166768305, Int.ofNat 916640992, Int.negSucc 760493477, Int.ofNat 592727667, Int.negSucc 440760682,
    Int.ofNat 259196849, Int.negSucc 75278545, Int.negSucc 412692971, Int.ofNat 488418717, Int.negSucc 277897817, Int.ofNat 22236366, Int.ofNat 307037442, Int.negSucc 94801336,
    Int.negSucc 198003303, Int.ofNat 223475620, Int.negSucc 215552519, Int.negSucc 185452710, Int.ofNat 528997136, Int.negSucc 299759694, Int.ofNat 47943090, Int.ofNat 273322670,
    Int.negSucc 562930716, Int.ofNat 242725597, Int.ofNat 220342986, Int.negSucc 264442817, Int.ofNat 142544254, Int.negSucc 160918272, Int.ofNat 44202935, Int.ofNat 253578142,
    Int.negSucc 308543594, Int.ofNat 15036807, Int.ofNat 232439019, Int.negSucc 176786536, Int.negSucc 17961166, Int.ofNat 108630674, Int.negSucc 64573697, Int.negSucc 6065443,
    Int.ofNat 31657985, Int.negSucc 19590046, Int.ofNat 2119283, Int.ofNat 5288423, Int.negSucc 4635613, Int.ofNat 1933962, Int.negSucc 194057, Int.negSucc 365285,
    Int.ofNat 356769, Int.negSucc 220238, Int.ofNat 112187, Int.negSucc 51219, Int.ofNat 21542, Int.negSucc 8366, Int.ofNat 2974, Int.negSucc 962
],
  [
    Int.ofNat 4382158632732, Int.negSucc 7670923247489, Int.ofNat 4865281049995, Int.negSucc 1534734630286, Int.negSucc 995840893698, Int.ofNat 1876324398944, Int.negSucc 1063638343438, Int.negSucc 762466077256,
    Int.ofNat 2615333406349, Int.negSucc 3692592543040, Int.ofNat 3692759944683, Int.negSucc 2830831251223, Int.ofNat 1612745397501, Int.negSucc 533585563787, Int.negSucc 130749239572, Int.ofNat 364677982122,
    Int.negSucc 319616844030, Int.ofNat 178111286424, Int.negSucc 61111346395, Int.ofNat 5178249375, Int.ofNat 6013408861, Int.negSucc 1696608179, Int.negSucc 1470607952, Int.ofNat 803463975,
    Int.ofNat 494639874, Int.negSucc 264678599, Int.negSucc 501694249, Int.ofNat 939842774, Int.negSucc 500041538, Int.negSucc 24752753, Int.ofNat 175894875, Int.negSucc 220113137,
    Int.ofNat 63214548, Int.negSucc 126477098, Int.ofNat 52700168, Int.ofNat 180688619, Int.negSucc 168926145, Int.ofNat 121711040, Int.ofNat 238572262, Int.negSucc 547224241,
    Int.ofNat 350047124, Int.negSucc 18759585, Int.negSucc 470747281, Int.ofNat 755007334, Int.negSucc 384706662, Int.negSucc 102801724, Int.ofNat 497153078, Int.negSucc 678327812,
    Int.ofNat 314922215, Int.ofNat 220261619, Int.negSucc 419185269, Int.ofNat 339074212, Int.negSucc 228525101, Int.negSucc 63412097, Int.ofNat 434303118, Int.negSucc 400608252,
    Int.negSucc 51405406, Int.ofNat 363359587, Int.negSucc 234070751, Int.negSucc 60946247, Int.ofNat 173864313, Int.negSucc 85916009, Int.negSucc 25140228, Int.ofNat 54772816,
    Int.negSucc 26580066, Int.negSucc 2967841, Int.ofNat 11639139, Int.negSucc 7192824, Int.ofNat 1492398, Int.ofNat 1007406, Int.negSucc 1135590, Int.ofNat 590521,
    Int.negSucc 186635, Int.ofNat 23674, Int.ofNat 12055, Int.negSucc 9867, Int.ofNat 4052, Int.negSucc 1140, Int.ofNat 208, Int.negSucc 11
]
]

private def st_HH_cc1_p7 : List (List Int) := [
  [
    Int.ofNat 105285263860, Int.negSucc 62291115000, Int.negSucc 373686250046, Int.ofNat 1051270793930, Int.negSucc 1850178359268, Int.ofNat 2568481402680, Int.negSucc 2975127619653, Int.ofNat 2906672690592,
    Int.negSucc 2353385029486, Int.ofNat 1476866637314, Int.negSucc 543436234661, Int.negSucc 192991852216, Int.ofNat 591377181383, Int.negSucc 659277035227, Int.ofNat 512564214618, Int.negSucc 297733688647,
    Int.ofNat 121576004610, Int.negSucc 24344683228, Int.negSucc 7288923147, Int.ofNat 6599591451, Int.negSucc 60138223, Int.negSucc 1949448064, Int.ofNat 617676292, Int.ofNat 763788949,
    Int.negSucc 658875791, Int.ofNat 163266060, Int.negSucc 54022428, Int.ofNat 323694069, Int.negSucc 526050391, Int.ofNat 179866773, Int.ofNat 227731938, Int.negSucc 599062512,
    Int.ofNat 693826399, Int.negSucc 530357264, Int.ofNat 362379543, Int.ofNat 84583417, Int.negSucc 537633562, Int.ofNat 845884299, Int.negSucc 890178524, Int.ofNat 328455032,
    Int.ofNat 384756741, Int.negSucc 884029012, Int.ofNat 993332892, Int.negSucc 423232099, Int.negSucc 344474644, Int.ofNat 772374625, Int.negSucc 819905193, Int.ofNat 339909049,
    Int.ofNat 367694348, Int.negSucc 663663301, Int.ofNat 520970240, Int.negSucc 188676516, Int.negSucc 265649425, Int.ofNat 613920117, Int.negSucc 429564994, Int.negSucc 163631653,
    Int.ofNat 496141709, Int.negSucc 272111066, Int.negSucc 120361613, Int.ofNat 245066827, Int.negSucc 104512237, Int.negSucc 50447156, Int.ofNat 82199202, Int.negSucc 33806258,
    Int.negSucc 10258346, Int.ofNat 19974855, Int.negSucc 10308690, Int.ofNat 560490, Int.ofNat 2914363, Int.negSucc 2342926, Int.ofNat 942890, Int.negSucc 93534,
    Int.negSucc 169370, Int.ofNat 159876, Int.negSucc 92375, Int.ofNat 42093, Int.negSucc 16364, Int.ofNat 5632, Int.negSucc 1756, Int.ofNat 498
],
  [
    Int.negSucc 1421880574913, Int.ofNat 2416261514106, Int.negSucc 1308446471979, Int.negSucc 37060874760, Int.ofNat 1109316986365, Int.negSucc 1550788028076, Int.ofNat 1291670352009, Int.negSucc 544459802255,
    Int.negSucc 326915643126, Int.ofNat 982712557128, Int.negSucc 1242368628705, Int.ofNat 1120636451508, Int.negSucc 771198703035, Int.ofNat 383068792815, Int.negSucc 92365737118, Int.negSucc 54858438135,
    Int.ofNat 86303486817, Int.negSucc 59883406752, Int.ofNat 24908453443, Int.negSucc 4140834517, Int.negSucc 1408253642, Int.ofNat 205406293, Int.ofNat 1287794735, Int.negSucc 1104620480,
    Int.ofNat 258127305, Int.ofNat 154519541, Int.negSucc 292396518, Int.ofNat 365687766, Int.negSucc 751301530, Int.ofNat 1023403538, Int.negSucc 961575026, Int.ofNat 612103447,
    Int.ofNat 36659543, Int.negSucc 553565372, Int.ofNat 999021748, Int.negSucc 1194658952, Int.ofNat 928871844, Int.negSucc 395242429, Int.negSucc 461309650, Int.ofNat 1152167783,
    Int.negSucc 1255584972, Int.ofNat 853085836, Int.ofNat 46508314, Int.negSucc 892920972, Int.ofNat 1125090608, Int.negSucc 832274725, Int.ofNat 81116266, Int.ofNat 687663731,
    Int.negSucc 907563272, Int.ofNat 591603598, Int.negSucc 1520627, Int.negSucc 536631823, Int.ofNat 742040076, Int.negSucc 362848160, Int.negSucc 318393094, Int.ofNat 605266588,
    Int.negSucc 271356494, Int.negSucc 195610825, Int.ofNat 309938243, Int.negSucc 111619189, Int.negSucc 81261860, Int.ofNat 108355017, Int.negSucc 37543601, Int.negSucc 19288608,
    Int.ofNat 27670924, Int.negSucc 12026684, Int.negSucc 1063502, Int.ofNat 4599300, Int.negSucc 2975908, Int.ofNat 875013, Int.ofNat 130801, Int.negSucc 308591,
    Int.ofNat 203180, Int.negSucc 91386, Int.ofNat 32221, Int.negSucc 9498, Int.ofNat 2496, Int.negSucc 649, Int.ofNat 182, Int.negSucc 58
],
  [
    Int.ofNat 227174896282, Int.negSucc 426062562184, Int.ofNat 363993854718, Int.negSucc 321603476193, Int.ofNat 346864890671, Int.negSucc 449103313356, Int.ofNat 588966717486, Int.negSucc 698369936942,
    Int.ofNat 717098783801, Int.negSucc 624279851033, Int.ofNat 446970741323, Int.negSucc 243057515180, Int.ofNat 71382379402, Int.ofNat 33941561816, Int.negSucc 71315064569, Int.ofNat 63060006288,
    Int.negSucc 37436608850, Int.ofNat 15041699364, Int.negSucc 3218654617, Int.ofNat 27712305, Int.negSucc 318827266, Int.ofNat 598389055, Int.negSucc 94252827, Int.negSucc 732087636,
    Int.ofNat 1184241340, Int.negSucc 1386956287, Int.ofNat 1382890026, Int.negSucc 1287211180, Int.ofNat 980649961, Int.negSucc 326035393, Int.negSucc 418372930, Int.ofNat 1162405298,
    Int.negSucc 1564579689, Int.ofNat 1544522904, Int.negSucc 1137265236, Int.ofNat 300349075, Int.ofNat 610691908, Int.negSucc 1371858034, Int.ofNat 1652838333, Int.negSucc 1200656807,
    Int.ofNat 291110307, Int.ofNat 744948679, Int.negSucc 1411663566, Int.ofNat 1302256369, Int.negSucc 586329512, Int.negSucc 364403123, Int.ofNat 1059078138, Int.negSucc 1076649353,
    Int.ofNat 466232787, Int.ofNat 326446795, Int.negSucc 819221893, Int.ofNat 775171372, Int.negSucc 192219785, Int.negSucc 501974774, Int.ofNat 675481574, Int.negSucc 227122354,
    Int.negSucc 283484702, Int.ofNat 366732064, Int.negSucc 109168263, Int.negSucc 116900789, Int.ofNat 135994218, Int.negSucc 40709676, Int.negSucc 30053339, Int.ofNat 36906639,
    Int.negSucc 14218986, Int.negSucc 3048653, Int.ofNat 6789438, Int.negSucc 3860610, Int.ofNat 815981, Int.ofNat 432843, Int.negSucc 509369, Int.ofNat 270848,
    Int.negSucc 92594, Int.ofNat 18073, Int.ofNat 1113, Int.negSucc 2599, Int.ofNat 1234, Int.negSucc 383, Int.ofNat 80, Int.negSucc 10
],
  [
    Int.negSucc 178915088947, Int.ofNat 355143113117, Int.negSucc 348124626445, Int.ofNat 338898249636, Int.negSucc 327021908175, Int.ofNat 308247203989, Int.negSucc 275733541769, Int.ofNat 225218508229,
    Int.negSucc 158870326731, Int.ofNat 86761624547, Int.negSucc 22639099257, Int.negSucc 21680695629, Int.ofNat 41863975799, Int.negSucc 41596001645, Int.ofNat 29938295503, Int.negSucc 16096292788,
    Int.ofNat 5897041067, Int.negSucc 765551898, Int.negSucc 860647451, Int.ofNat 1042668476, Int.negSucc 1218960235, Int.ofNat 1505508705, Int.negSucc 1769292748, Int.ofNat 1689396437,
    Int.negSucc 1331986418, Int.ofNat 801964396, Int.negSucc 120497544, Int.negSucc 557517723, Int.ofNat 1267974218, Int.negSucc 1727347153, Int.ofNat 1847679714, Int.negSucc 1538595999,
    Int.ofNat 786344400, Int.ofNat 127852622, Int.negSucc 1078168512, Int.ofNat 1707552812, Int.negSucc 1786880006, Int.ofNat 1306613963, Int.negSucc 289526472, Int.negSucc 801319121,
    Int.ofNat 1533258074, Int.negSucc 1630398552, Int.ofNat 954599479, Int.ofNat 99174827, Int.negSucc 999155119, Int.ofNat 1367936815, Int.negSucc 966754978, Int.ofNat 86680677,
    Int.ofNat 713764290, Int.negSucc 1014692332, Int.ofNat 662385607, Int.ofNat 72850781, Int.negSucc 680257998, Int.ofNat 679351390, Int.negSucc 130385546, Int.negSucc 376720945,
    Int.ofNat 403123667, Int.negSucc 90838115, Int.negSucc 155854876, Int.ofNat 161174715, Int.negSucc 41384819, Int.negSucc 42271185, Int.ofNat 46892290, Int.negSucc 16538530,
    Int.negSucc 5368352, Int.ofNat 9393406, Int.negSucc 4963801, Int.ofNat 770083, Int.ofNat 806045, Int.negSucc 771746, Int.ofNat 365335, Int.negSucc 97477,
    Int.negSucc 139, Int.ofNat 15761, Int.negSucc 9945, Int.ofNat 4057, Int.negSucc 1264, Int.ofNat 308, Int.negSucc 59, Int.ofNat 4
],
  [
    Int.ofNat 46032462719, Int.negSucc 90122925690, Int.ofNat 84487147249, Int.negSucc 75246633297, Int.ofNat 62708060042, Int.negSucc 47123600214, Int.ofNat 29429907149, Int.negSucc 11251670997,
    Int.negSucc 4883863800, Int.ofNat 16490299216, Int.negSucc 21953354289, Int.ofNat 21389145397, Int.negSucc 16587580047, Int.ofNat 10123431730, Int.negSucc 4388561996, Int.ofNat 526088903,
    Int.ofNat 1315088720, Int.negSucc 1922631252, Int.ofNat 1908312860, Int.negSucc 1795292885, Int.ofNat 1563558317, Int.negSucc 1192973102, Int.ofNat 641023646, Int.ofNat 68521975,
    Int.negSucc 745213406, Int.ofNat 1391528242, Int.negSucc 1793234173, Int.ofNat 1961236649, Int.negSucc 1763532755, Int.ofNat 1187695867, Int.negSucc 374799061, Int.negSucc 603696447,
    Int.ofNat 1397552285, Int.negSucc 1867799079, Int.ofNat 1830291138, Int.negSucc 1212195112, Int.ofNat 269619701, Int.ofNat 814102456, Int.negSucc 1574071962, Int.ofNat 1709164703,
    Int.negSucc 1215663109, Int.ofNat 189940420, Int.ofNat 835876287, Int.negSucc 1398903608, Int.ofNat 1309512613, Int.negSucc 534591420, Int.negSucc 415557438, Int.ofNat 1032269703,
    Int.negSucc 1028878098, Int.ofNat 389677906, Int.ofNat 385123100, Int.negSucc 803933235, Int.ofNat 597385808, Int.ofNat 13778449, Int.negSucc 461529751, Int.ofNat 407750499,
    Int.negSucc 52833070, Int.negSucc 195327894, Int.ofNat 179524380, Int.negSucc 37512963, Int.negSucc 55546384, Int.ofNat 56573693, Int.negSucc 18449024, Int.negSucc 8022962,
    Int.ofNat 12261569, Int.negSucc 6200955, Int.ofNat 725174, Int.ofNat 1239959, Int.negSucc 1088855, Int.ofNat 485509, Int.negSucc 106698, Int.negSucc 22015,
    Int.ofNat 34469, Int.negSucc 19685, Int.ofNat 7926, Int.negSucc 2511, Int.ofNat 642, Int.negSucc 132, Int.ofNat 17, Int.negSucc 3
],
  [
    Int.negSucc 1802175307, Int.ofNat 3120035491, Int.negSucc 1777243597, Int.negSucc 309652454, Int.ofNat 2812743010, Int.negSucc 5424102089, Int.ofNat 7635286739, Int.negSucc 9062764081,
    Int.ofNat 9291485521, Int.negSucc 8317544357, Int.ofNat 6304407135, Int.negSucc 3862318740, Int.ofNat 1514145798, Int.ofNat 187209265, Int.negSucc 1133643534, Int.ofNat 1355691802,
    Int.negSucc 1140944417, Int.ofNat 699568811, Int.negSucc 171545628, Int.negSucc 361954627, Int.ofNat 926441018, Int.negSucc 1405311896, Int.ofNat 1806773388, Int.negSucc 1974104396,
    Int.ofNat 1917233533, Int.negSucc 1576796180, Int.ofNat 975886955, Int.negSucc 214293219, Int.negSucc 652655656, Int.ofNat 1384775723, Int.negSucc 1879228220, Int.ofNat 1951011448,
    Int.negSucc 1548584095, Int.ofNat 774826192, Int.ofNat 250972068, Int.negSucc 1177091148, Int.ofNat 1753293997, Int.negSucc 1765306148, Int.ofNat 1143351884, Int.negSucc 152933035,
    Int.negSucc 878290351, Int.ofNat 1517509994, Int.negSucc 1468381056, Int.ofNat 808661311, Int.ofNat 174786680, Int.negSucc 988553781, Int.ofNat 1213495828, Int.negSucc 796702355,
    Int.ofNat 5172267, Int.ofNat 667550970, Int.negSucc 824702045, Int.ofNat 427676090, Int.ofNat 184175094, Int.negSucc 519377684, Int.ofNat 373051173, Int.ofNat 4089291,
    Int.negSucc 230885283, Int.ofNat 186939160, Int.negSucc 27537052, Int.negSucc 69221451, Int.ofNat 64745660, Int.negSucc 19323688, Int.negSucc 11018937, Int.ofNat 15195908,
    Int.negSucc 7442329, Int.ofNat 652208, Int.ofNat 1721439, Int.negSucc 1446795, Int.ofNat 626007, Int.negSucc 119693, Int.negSucc 47068, Int.ofNat 56951,
    Int.negSucc 31779, Int.ofNat 12872, Int.negSucc 4154, Int.ofNat 1095, Int.negSucc 236, Int.ofNat 36, Int.negSucc 5, Int.negSucc 1
],
  [
    Int.negSucc 1649695784, Int.ofNat 3287497732, Int.negSucc 3360119765, Int.ofNat 3358473231, Int.negSucc 3346593709, Int.ofNat 3151693602, Int.negSucc 2838720769, Int.ofNat 2295660564,
    Int.negSucc 1653372700, Int.ofNat 925426405, Int.negSucc 297613475, Int.negSucc 152964691, Int.ofNat 335637985, Int.negSucc 238782503, Int.negSucc 44525461, Int.ofNat 489011527,
    Int.negSucc 919992829, Int.ofNat 1380591319, Int.negSucc 1702825608, Int.ofNat 1967354069, Int.negSucc 2024969436, Int.ofNat 1920742583, Int.negSucc 1594519318, Int.ofNat 1049896879,
    Int.negSucc 390405162, Int.negSucc 401382524, Int.ofNat 1090526840, Int.negSucc 1672240965, Int.ofNat 1934197244, Int.negSucc 1828958440, Int.ofNat 1377152719, Int.negSucc 557662640,
    Int.negSucc 329218661, Int.ofNat 1181740317, Int.negSucc 1698306113, Int.ofNat 1691470822, Int.negSucc 1241646347, Int.ofNat 325218635, Int.ofNat 623399428, Int.negSucc 1312936391,
    Int.ofNat 1534656424, Int.negSucc 1056216092, Int.ofNat 230629976, Int.ofNat 630247938, Int.negSucc 1198049659, Int.ofNat 1036121553, Int.negSucc 434147904, Int.negSucc 316476722,
    Int.ofNat 846052007, Int.negSucc 715871191, Int.ofNat 192240955, Int.ofNat 346940489, Int.negSucc 531925995, Int.ofNat 298150968, Int.ofNat 73689817, Int.negSucc 256770823,
    Int.ofNat 180406741, Int.negSucc 11007059, Int.negSucc 82255574, Int.ofNat 70201977, Int.negSucc 18584393, Int.negSucc 14329061, Int.ofNat 17963317, Int.negSucc 8528586,
    Int.ofNat 510073, Int.ofNat 2235091, Int.negSucc 1825355, Int.ofNat 777243, Int.negSucc 134468, Int.negSucc 74812, Int.ofNat 82616, Int.negSucc 45959,
    Int.ofNat 18824, Int.negSucc 6184, Int.ofNat 1669, Int.negSucc 371, Int.ofNat 62, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 988706189, Int.negSucc 1953356188, Int.ofNat 1924759658, Int.negSucc 1845400612, Int.ofNat 1762018734, Int.negSucc 1628972093, Int.ofNat 1507545757, Int.negSucc 1357831667,
    Int.ofNat 1258837790, Int.negSucc 1168761988, Int.ofNat 1164513985, Int.negSucc 1180930273, Int.ofNat 1265573774, Int.negSucc 1330169592, Int.ofNat 1394487234, Int.negSucc 1385390445,
    Int.ofNat 1310379519, Int.negSucc 1143979547, Int.ofNat 877787890, Int.negSucc 541859042, Int.ofNat 114082649, Int.ofNat 320266508, Int.negSucc 772024471, Int.ofNat 1128160227,
    Int.negSucc 1369920034, Int.ofNat 1422576459, Int.negSucc 1249933674, Int.ofNat 883427759, Int.negSucc 320092632, Int.negSucc 293505642, Int.ofNat 878061972, Int.negSucc 1273733130,
    Int.ofNat 1361269293, Int.negSucc 1129968136, Int.ofNat 569148878, Int.ofNat 133529644, Int.negSucc 791664746, Int.ofNat 1204050658, Int.negSucc 1177701216, Int.ofNat 757931702,
    Int.negSucc 66076684, Int.negSucc 636150893, Int.ofNat 1019087446, Int.negSucc 965894749, Int.ofNat 491297817, Int.ofNat 189367308, Int.negSucc 688051264, Int.ofNat 792843683,
    Int.negSucc 479378766, Int.negSucc 64500616, Int.ofNat 464429910, Int.negSucc 487660577, Int.ofNat 190713045, Int.ofNat 144951918, Int.negSucc 267028246, Int.ofNat 158823921,
    Int.ofNat 11029764, Int.negSucc 93219339, Int.ofNat 71915349, Int.negSucc 15851045, Int.negSucc 17848025, Int.ofNat 20312835, Int.negSucc 9293940, Int.ofNat 255163,
    Int.ofNat 2762788, Int.negSucc 2199481, Int.ofNat 926168, Int.negSucc 147719, Int.negSucc 104818, Int.ofNat 110581, Int.negSucc 61729, Int.ofNat 25603,
    Int.negSucc 8552, Int.ofNat 2357, Int.negSucc 538, Int.ofNat 95, Int.negSucc 14, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
]
]

private def st_HH_cc1_p8 : List (List Int) := [
  [
    Int.negSucc 1055281759, Int.ofNat 2134972333, Int.negSucc 2093667485, Int.ofNat 2100445430, Int.negSucc 2043451604, Int.ofNat 2031941293, Int.negSucc 1960933020, Int.ofNat 1928032157,
    Int.negSucc 1840079751, Int.ofNat 1770908109, Int.negSucc 1646935166, Int.ofNat 1505328134, Int.negSucc 1307693827, Int.ofNat 1048925312, Int.negSucc 747089660, Int.ofNat 358067220,
    Int.ofNat 32660192, Int.negSucc 496579355, Int.ofNat 894649304, Int.negSucc 1299564002, Int.ofNat 1562851825, Int.negSucc 1722781460, Int.ofNat 1693572465, Int.negSucc 1459375966,
    Int.ofNat 1066532940, Int.negSucc 466826995, Int.negSucc 156885972, Int.ofNat 822184004, Int.negSucc 1318132180, Int.ofNat 1581350411, Int.negSucc 1554842692, Int.ofNat 1142128172,
    Int.negSucc 532232070, Int.negSucc 256393341, Int.ofNat 950007531, Int.negSucc 1343927616, Int.ofNat 1399536171, Int.negSucc 939173246, Int.ofNat 243594234, Int.ofNat 515791158,
    Int.negSucc 1102272749, Int.ofNat 1149625015, Int.negSucc 801439577, Int.ofNat 141047627, Int.ofNat 582689799, Int.negSucc 844003557, Int.ofNat 738242358, Int.negSucc 274063693,
    Int.negSucc 312605353, Int.ofNat 507106931, Int.negSucc 387566300, Int.ofNat 66623224, Int.ofNat 204476712, Int.negSucc 257196017, Int.ofNat 123585982, Int.ofNat 36010041,
    Int.negSucc 100463593, Int.ofNat 69229371, Int.negSucc 11064797, Int.negSucc 21362085, Int.ofNat 21998246, Int.negSucc 9593324, Int.negSucc 146343, Int.ofNat 3282619,
    Int.negSucc 2541390, Int.ofNat 1057724, Int.negSucc 155280, Int.negSucc 136687, Int.ofNat 139712, Int.negSucc 78379, Int.ofNat 32908, Int.negSucc 11165,
    Int.ofNat 3136, Int.negSucc 731, Int.ofNat 135, Int.negSucc 20, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 464047910, Int.negSucc 939298003, Int.ofNat 902670516, Int.negSucc 888489004, Int.ofNat 825040735, Int.negSucc 783761412, Int.ofNat 690697589, Int.negSucc 618120902,
    Int.ofNat 491312733, Int.negSucc 381021829, Int.ofNat 217462419, Int.negSucc 65458892, Int.negSucc 128764697, Int.ofNat 313085659, Int.negSucc 511231810, Int.ofNat 693394460,
    Int.negSucc 842696998, Int.ofNat 961436991, Int.negSucc 993607266, Int.ofNat 977195924, Int.negSucc 839306687, Int.ofNat 644770590, Int.negSucc 347221241, Int.ofNat 14325070,
    Int.ofNat 330457116, Int.negSucc 649532478, Int.ofNat 848139361, Int.negSucc 941620709, Int.ofNat 835157553, Int.negSucc 588628321, Int.ofNat 215705509, Int.ofNat 220320114,
    Int.negSucc 570916883, Int.ofNat 811510681, Int.negSucc 807271640, Int.ofNat 578816476, Int.negSucc 206341167, Int.negSucc 264095884, Int.ofNat 590548328, Int.negSucc 717594933,
    Int.ofNat 591485699, Int.negSucc 196319127, Int.negSucc 210236003, Int.ofNat 518796394, Int.negSucc 602016161, Int.ofNat 329874605, Int.ofNat 26442833, Int.negSucc 338324337,
    Int.ofNat 462875799, Int.negSucc 247124496, Int.negSucc 53038131, Int.ofNat 240014126, Int.negSucc 226012193, Int.ofNat 78696149, Int.ofNat 60268689, Int.negSucc 102454024,
    Int.ofNat 62027782, Int.negSucc 4550700, Int.negSucc 24549474, Int.ofNat 22806684, Int.negSucc 9328931, Int.negSucc 706571, Int.ofNat 3767992, Int.negSucc 2823153,
    Int.ofNat 1156799, Int.negSucc 152849, Int.negSucc 169955, Int.ofNat 168694, Int.negSucc 95032, Int.ofNat 40349, Int.negSucc 13889, Int.ofNat 3969,
    Int.negSucc 944, Int.ofNat 179, Int.negSucc 26, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 357117806, Int.negSucc 737121204, Int.ofNat 735157851, Int.negSucc 777253898, Int.ofNat 793190449, Int.negSucc 847671199, Int.ofNat 873637451, Int.negSucc 927786110,
    Int.ofNat 950552995, Int.negSucc 984982964, Int.ofNat 985531905, Int.negSucc 974584961, Int.ofNat 929295094, Int.negSucc 845282123, Int.ofNat 731703200, Int.negSucc 556298823,
    Int.ofNat 365907913, Int.negSucc 108835779, Int.negSucc 135326602, Int.ofNat 417599789, Int.negSucc 647789881, Int.ofNat 849736286, Int.negSucc 961872859, Int.ofNat 964191377,
    Int.negSucc 865002319, Int.ofNat 614648240, Int.negSucc 302967425, Int.negSucc 99426529, Int.ofNat 468909802, Int.negSucc 764995982, Int.ofNat 926554340, Int.negSucc 862194098,
    Int.ofNat 641067333, Int.negSucc 232139644, Int.negSucc 219540219, Int.ofNat 592709099, Int.negSucc 825602718, Int.ofNat 751246176, Int.negSucc 474607144, Int.ofNat 38314916,
    Int.ofNat 419366451, Int.negSucc 644579559, Int.ofNat 647587226, Int.negSucc 380123770, Int.negSucc 57290844, Int.ofNat 348615713, Int.negSucc 490764944, Int.ofNat 369936994,
    Int.negSucc 58781126, Int.negSucc 147209671, Int.ofNat 244051086, Int.negSucc 176438905, Int.ofNat 30225239, Int.ofNat 79819711, Int.negSucc 98188421, Int.ofNat 50833631,
    Int.ofNat 3003428, Int.negSucc 27019534, Int.ofNat 22591193, Int.negSucc 8471114, Int.negSucc 1407684, Int.ofNat 4187875, Int.negSucc 3019585, Int.ofNat 1210406,
    Int.negSucc 136864, Int.negSucc 203968, Int.ofNat 196098, Int.negSucc 110717, Int.ofNat 47471, Int.negSucc 16555, Int.ofNat 4805, Int.negSucc 1164,
    Int.ofNat 228, Int.negSucc 34, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 465988671, Int.ofNat 953004712, Int.negSucc 932341110, Int.ofNat 952515475, Int.negSucc 928170423, Int.ofNat 940748919, Int.negSucc 903951226, Int.ofNat 896817805,
    Int.negSucc 835290575, Int.ofNat 792289098, Int.negSucc 693056618, Int.ofNat 597861164, Int.negSucc 452749140, Int.ofNat 296696094, Int.negSucc 110865620, Int.negSucc 95361359,
    Int.ofNat 294082266, Int.negSucc 509034578, Int.ofNat 666393015, Int.negSucc 816461891, Int.ofNat 863207701, Int.negSucc 864301462, Int.ofNat 749757360, Int.negSucc 558139536,
    Int.ofNat 298458376, Int.ofNat 27877812, Int.negSucc 318883113, Int.ofNat 601922179, Int.negSucc 746782216, Int.ofNat 775515615, Int.negSucc 651397785, Int.ofNat 366920318,
    Int.negSucc 43061252, Int.negSucc 328591452, Int.ofNat 581081202, Int.negSucc 667855883, Int.ofNat 592696460, Int.negSucc 283957107, Int.negSucc 54352777, Int.ofNat 380259336,
    Int.negSucc 575733510, Int.ofNat 483098783, Int.negSucc 263142688, Int.negSucc 67145109, Int.ofNat 371646952, Int.negSucc 384016140, Int.ofNat 276301521, Int.negSucc 32753226,
    Int.negSucc 222044575, Int.ofNat 216203396, Int.negSucc 115484364, Int.negSucc 14854918, Int.ofNat 91308350, Int.negSucc 87561903, Int.ofNat 36793190, Int.ofNat 10655811,
    Int.negSucc 28385547, Int.ofNat 21301715, Int.negSucc 7068966, Int.negSucc 2199947, Int.ofNat 4508808, Int.negSucc 3111181, Int.ofNat 1209697, Int.negSucc 105319,
    Int.negSucc 237741, Int.ofNat 220474, Int.negSucc 124453, Int.ofNat 53794, Int.negSucc 18985, Int.ofNat 5589, Int.negSucc 1377, Int.ofNat 274,
    Int.negSucc 43, Int.ofNat 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 21156745, Int.negSucc 36546615, Int.ofNat 31976338, Int.negSucc 16109184, Int.ofNat 734085, Int.ofNat 25030920, Int.negSucc 51471546, Int.ofNat 86162402,
    Int.negSucc 122640262, Int.ofNat 163183055, Int.negSucc 205754612, Int.ofNat 245410089, Int.negSucc 285499087, Int.ofNat 312858829, Int.negSucc 336587767, Int.ofNat 336622159,
    Int.negSucc 327121186, Int.ofNat 286128570, Int.negSucc 230761106, Int.ofNat 145939953, Int.negSucc 48188194, Int.negSucc 61209376, Int.ofNat 170815972, Int.negSucc 259683477,
    Int.ofNat 325753456, Int.negSucc 338901273, Int.ofNat 308754445, Int.negSucc 220068240, Int.ofNat 92189825, Int.ofNat 54182809, Int.negSucc 198196519, Int.ofNat 292310853,
    Int.negSucc 327671186, Int.ofNat 276954356, Int.negSucc 154258556, Int.negSucc 5010186, Int.ofNat 169657613, Int.negSucc 269572216, Int.ofNat 285914431, Int.negSucc 204194266,
    Int.ofNat 47662384, Int.ofNat 112014612, Int.negSucc 226505987, Int.ofNat 242634394, Int.negSucc 152374626, Int.ofNat 13643488, Int.ofNat 122959984, Int.negSucc 183289121,
    Int.ofNat 145720302, Int.negSucc 52724044, Int.negSucc 50202250, Int.ofNat 92860842, Int.negSucc 71542152, Int.ofNat 21522260, Int.ofNat 17387638, Int.negSucc 28353720,
    Int.ofNat 19006418, Int.negSucc 5247530, Int.negSucc 3007228, Int.ofNat 4698855, Int.negSucc 3086716, Int.ofNat 1151465, Int.negSucc 58360, Int.negSucc 269904,
    Int.ofNat 240452, Int.negSucc 135347, Int.ofNat 58880, Int.negSucc 20999, Int.ofNat 6263, Int.negSucc 1565, Int.ofNat 319, Int.negSucc 51,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 271513960, Int.negSucc 561020719, Int.ofNat 548912214, Int.negSucc 572039404, Int.ofNat 563575844, Int.negSucc 587783975, Int.ofNat 577815085, Int.negSucc 595306586,
    Int.ofNat 575902537, Int.negSucc 575126356, Int.ofNat 536412743, Int.negSucc 503509843, Int.ofNat 436096182, Int.negSucc 359073969, Int.ofNat 258790512, Int.negSucc 135166254,
    Int.ofNat 9743531, Int.ofNat 143716074, Int.negSucc 268731659, Int.ofNat 409539889, Int.negSucc 491345828, Int.ofNat 557648595, Int.negSucc 550083970, Int.ofNat 488690564,
    Int.negSucc 371343391, Int.ofNat 183638018, Int.ofNat 5835742, Int.negSucc 229486575, Int.ofNat 388877791, Int.negSucc 495801559, Int.ofNat 508071703, Int.negSucc 395813772,
    Int.ofNat 228555406, Int.ofNat 24996430, Int.negSucc 246617524, Int.ofNat 396753415, Int.negSucc 457120532, Int.ofNat 334003361, Int.negSucc 150610594, Int.negSucc 93758756,
    Int.ofNat 308268451, Int.negSucc 349658607, Int.ofNat 299974801, Int.negSucc 116863566, Int.negSucc 119207646, Int.ofNat 203380496, Int.negSucc 235569776, Int.ofNat 136522274,
    Int.ofNat 32400882, Int.negSucc 71561100, Int.ofNat 84567490, Int.negSucc 52068728, Int.ofNat 6831411, Int.ofNat 22307849, Int.negSucc 26803016, Int.ofNat 15895158,
    Int.negSucc 3190957, Int.negSucc 3739222, Int.ofNat 4732873, Int.negSucc 2945135, Int.ofNat 1038840, Int.ofNat 1494, Int.negSucc 298719, Int.ofNat 254852,
    Int.negSucc 142685, Int.ofNat 62366, Int.negSucc 22448, Int.ofNat 6776, Int.negSucc 1717, Int.ofNat 356, Int.negSucc 58, Int.ofNat 3,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 173172001, Int.ofNat 353489127, Int.negSucc 344824961, Int.ofNat 350143421, Int.negSucc 338374340, Int.ofNat 339584166, Int.negSucc 321478699, Int.ofNat 314461933,
    Int.negSucc 285742499, Int.ofNat 265197404, Int.negSucc 221836718, Int.ofNat 182897890, Int.negSucc 123416646, Int.ofNat 64590289, Int.ofNat 6786881, Int.negSucc 79677834,
    Int.ofNat 150171587, Int.negSucc 220727095, Int.ofNat 269006096, Int.negSucc 311121899, Int.ofNat 313404633, Int.negSucc 300310293, Int.ofNat 243866708, Int.negSucc 166120348,
    Int.ofNat 65373804, Int.ofNat 50179921, Int.negSucc 147892964, Int.ofNat 236771574, Int.negSucc 270555479, Int.ofNat 265124247, Int.negSucc 204795882, Int.ofNat 96608590,
    Int.ofNat 18125426, Int.negSucc 141926671, Int.ofNat 214703426, Int.negSucc 229561160, Int.ofNat 188472849, Int.negSucc 71985893, Int.negSucc 42980160, Int.ofNat 148198232,
    Int.negSucc 201697600, Int.ofNat 153841189, Int.negSucc 72189391, Int.negSucc 42596387, Int.ofNat 139951918, Int.negSucc 127291330, Int.ofNat 84349307, Int.ofNat 1737614,
    Int.negSucc 85042212, Int.ofNat 68440761, Int.negSucc 31681220, Int.negSucc 5611457, Int.ofNat 24834491, Int.negSucc 23830978, Int.ofNat 12260233, Int.negSucc 1114099,
    Int.negSucc 4307754, Int.ofNat 4597906, Int.negSucc 2696262, Int.ofNat 881017, Int.ofNat 69610, Int.negSucc 322245, Int.ofNat 262789, Int.negSucc 146005,
    Int.ofNat 64014, Int.negSucc 23227, Int.ofNat 7087, Int.negSucc 1820, Int.ofNat 383, Int.negSucc 63, Int.ofNat 3, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 48160746, Int.ofNat 103323337, Int.negSucc 99891745, Int.ofNat 110288352, Int.negSucc 110073522, Int.ofNat 123020765, Int.negSucc 125084360, Int.ofNat 138759779,
    Int.negSucc 141378322, Int.ofNat 152629595, Int.negSucc 153092899, Int.ofNat 157332038, Int.negSucc 152011121, Int.ofNat 143830000, Int.negSucc 128907564, Int.ofNat 103958806,
    Int.negSucc 77186488, Int.ofNat 35513509, Int.ofNat 1072211, Int.negSucc 51214369, Int.ofNat 88730436, Int.negSucc 129392619, Int.ofNat 152232838, Int.negSucc 160824252,
    Int.ofNat 152565897, Int.negSucc 115729442, Int.ofNat 71445976, Int.negSucc 2298483, Int.negSucc 58980687, Int.ofNat 116545852, Int.negSucc 153360938, Int.ofNat 150687381,
    Int.negSucc 126724885, Int.ofNat 59449736, Int.ofNat 14203808, Int.negSucc 83062235, Int.ofNat 136979332, Int.negSucc 131787187, Int.ofNat 101229551, Int.negSucc 29981403,
    Int.negSucc 52392314, Int.ofNat 95286128, Int.negSucc 116689891, Int.ofNat 83254081, Int.negSucc 14103325, Int.negSucc 28369264, Int.ofNat 71666897, Int.negSucc 68946600,
    Int.ofNat 30034591, Int.negSucc 12975947, Int.negSucc 14595851, Int.ofNat 24805472, Int.negSucc 19749772, Int.ofNat 8455332, Int.ofNat 772100, Int.negSucc 4643417,
    Int.ofNat 4297189, Int.negSucc 2360071, Int.ofNat 692026, Int.ofNat 139885, Int.negSucc 338575, Int.ofNat 263777, Int.negSucc 145145, Int.ofNat 63738,
    Int.negSucc 23284, Int.ofNat 7177, Int.negSucc 1866, Int.ofNat 398, Int.negSucc 67, Int.ofNat 4, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_HH_cc1_p9 : List (List Int) := [
  [
    Int.ofNat 132200831, Int.negSucc 274089721, Int.ofNat 265979425, Int.negSucc 276986901, Int.ofNat 269275386, Int.negSucc 279752767, Int.ofNat 269940112, Int.negSucc 276299650,
    Int.ofNat 260784729, Int.negSucc 257813249, Int.ofNat 232507830, Int.negSucc 214195419, Int.ofNat 175880483, Int.negSucc 137496175, Int.ofNat 86090854, Int.negSucc 27724253,
    Int.negSucc 30958840, Int.ofNat 100194130, Int.negSucc 152687495, Int.ofNat 212373564, Int.negSucc 239319638, Int.ofNat 261626076, Int.negSucc 245415570, Int.ofNat 208637931,
    Int.negSucc 146257190, Int.ofNat 55331857, Int.ofNat 30280596, Int.negSucc 130336405, Int.ofNat 192520616, Int.negSucc 232150876, Int.ofNat 225519064, Int.negSucc 163885926,
    Int.ofNat 84215428, Int.ofNat 34147951, Int.negSucc 127445199, Int.ofNat 186823058, Int.negSucc 205223475, Int.ofNat 136653965, Int.negSucc 53159062, Int.negSucc 57859231,
    Int.ofNat 148601365, Int.negSucc 152915202, Int.ofNat 126974044, Int.negSucc 39619390, Int.negSucc 64550471, Int.ofNat 85322070, Int.negSucc 97377231, Int.ofNat 50100759,
    Int.ofNat 22227423, Int.negSucc 19576217, Int.ofNat 22490452, Int.negSucc 15031321, Int.ofNat 4840263, Int.ofNat 2294304, Int.negSucc 4708578, Int.ofNat 3851505,
    Int.negSucc 1964428, Int.ofNat 488765, Int.ofNat 205686, Int.negSucc 346152, Int.ofNat 257789, Int.negSucc 140261, Int.ofNat 61604, Int.negSucc 22634,
    Int.ofNat 7040, Int.negSucc 1851, Int.ofNat 401, Int.negSucc 69, Int.ofNat 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 71376745, Int.ofNat 146206888, Int.negSucc 142335169, Int.ofNat 145268065, Int.negSucc 140308964, Int.ofNat 141805425, Int.negSucc 134419700, Int.ofNat 132785461,
    Int.negSucc 121199105, Int.ofNat 114193692, Int.negSucc 96708071, Int.ofNat 82162622, Int.negSucc 58064587, Int.ofNat 35043649, Int.negSucc 5865935, Int.negSucc 23712829,
    Int.ofNat 53030004, Int.negSucc 82948273, Int.ofNat 103985304, Int.negSucc 123800406, Int.ofNat 126945970, Int.negSucc 125269834, Int.ofNat 104910023, Int.negSucc 76459931,
    Int.ofNat 37310665, Int.ofNat 9038236, Int.negSucc 49291921, Int.ofNat 88616944, Int.negSucc 106003563, Int.ofNat 109518213, Int.negSucc 90150306, Int.ofNat 50164014,
    Int.negSucc 5979190, Int.negSucc 46172617, Int.ofNat 79483827, Int.negSucc 91973950, Int.ofNat 82744272, Int.negSucc 39503964, Int.negSucc 4376103, Int.ofNat 50132987,
    Int.negSucc 78191488, Int.ofNat 64520074, Int.negSucc 38706689, Int.negSucc 6232943, Int.ofNat 48537657, Int.negSucc 46079711, Int.ofNat 37214675, Int.negSucc 6812440,
    Int.negSucc 26285424, Int.ofNat 18504039, Int.negSucc 10215769, Int.ofNat 1723667, Int.ofNat 3342340, Int.negSucc 4503709, Int.ofNat 3297269, Int.negSucc 1541614,
    Int.ofNat 288630, Int.ofNat 260903, Int.negSucc 344049, Int.ofNat 245287, Int.negSucc 131804, Int.ofNat 57830, Int.negSucc 21347, Int.ofNat 6692,
    Int.negSucc 1778, Int.ofNat 389, Int.negSucc 68, Int.ofNat 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 14822219, Int.ofNat 32349720, Int.negSucc 30506775, Int.ofNat 34040835, Int.negSucc 32932195, Int.ofNat 37050220, Int.negSucc 36387509, Int.ofNat 40541959,
    Int.negSucc 39845754, Int.ofNat 43091994, Int.negSucc 41669713, Int.ofNat 42656105, Int.negSucc 39657812, Int.ofNat 36841665, Int.negSucc 31484179, Int.ofNat 23726985,
    Int.negSucc 15752836, Int.ofNat 3324813, Int.ofNat 6362288, Int.negSucc 20697524, Int.ofNat 29537557, Int.negSucc 40245879, Int.ofNat 44289528, Int.negSucc 44837773,
    Int.ofNat 40437639, Int.negSucc 27646536, Int.ofNat 14525813, Int.ofNat 6445796, Int.negSucc 22462887, Int.ofNat 37671350, Int.negSucc 45693576, Int.ofNat 41441586,
    Int.negSucc 32931871, Int.ofNat 10788277, Int.ofNat 9885053, Int.negSucc 28410219, Int.ofNat 42023897, Int.negSucc 35841495, Int.ofNat 25716606, Int.negSucc 3118962,
    Int.negSucc 20143933, Int.ofNat 28595270, Int.negSucc 33148043, Int.ofNat 20571040, Int.ofNat 126154, Int.negSucc 8186976, Int.ofNat 19644504, Int.negSucc 16865342,
    Int.ofNat 5456927, Int.negSucc 5808168, Int.negSucc 682823, Int.ofNat 3881411, Int.negSucc 4065789, Int.ofNat 2681538, Int.negSucc 1124171, Int.ofNat 107183,
    Int.ofNat 300845, Int.negSucc 332156, Int.ofNat 227184, Int.negSucc 120460, Int.ofNat 52742, Int.negSucc 19542, Int.ofNat 6171, Int.negSucc 1655,
    Int.ofNat 365, Int.negSucc 65, Int.ofNat 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 50405987, Int.negSucc 105201728, Int.ofNat 101229435, Int.negSucc 105970522, Int.ofNat 101939270, Int.negSucc 106355123, Int.ofNat 101308806, Int.negSucc 104054078,
    Int.ofNat 96669067, Int.negSucc 95775093, Int.ofNat 84627972, Int.negSucc 77824005, Int.ofNat 61932286, Int.negSucc 47443314, Int.ofNat 27114932, Int.negSucc 5018201,
    Int.negSucc 17189334, Int.ofNat 43356840, Int.negSucc 62148739, Int.ofNat 84520514, Int.negSucc 92761400, Int.ofNat 100641694, Int.negSucc 92370427, Int.ofNat 77458659,
    Int.negSucc 52548385, Int.ofNat 16896274, Int.ofNat 15258797, Int.negSucc 53980025, Int.ofNat 75988574, Int.negSucc 90537688, Int.ofNat 86476597, Int.negSucc 61079594,
    Int.ofNat 30518700, Int.ofNat 16530220, Int.negSucc 51264721, Int.ofNat 73450873, Int.negSucc 80015530, Int.ofNat 50747527, Int.negSucc 19272373, Int.negSucc 24753022,
    Int.ofNat 59291755, Int.negSucc 58121261, Int.ofNat 48773033, Int.negSucc 13701554, Int.negSucc 26216024, Int.ofNat 29892189, Int.negSucc 35688883, Int.ofNat 17184231,
    Int.ofNat 9453274, Int.negSucc 2288733, Int.ofNat 3949121, Int.negSucc 3459569, Int.ofNat 2055060, Int.negSucc 740829, Int.negSucc 43738, Int.ofNat 322869,
    Int.negSucc 311264, Int.ofNat 204757, Int.negSucc 107078, Int.ofNat 46743, Int.negSucc 17372, Int.ofNat 5521, Int.negSucc 1494, Int.ofNat 333,
    Int.negSucc 60, Int.ofNat 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 38646972, Int.ofNat 80092019, Int.negSucc 77280843, Int.ofNat 80025815, Int.negSucc 76827854, Int.ofNat 79026288, Int.negSucc 74711144, Int.ofNat 75403505,
    Int.negSucc 68999741, Int.ofNat 66841466, Int.negSucc 57387687, Int.ofNat 50938963, Int.negSucc 37943550, Int.ofNat 26285332, Int.negSucc 10385099, Int.negSucc 5931210,
    Int.ofNat 22322274, Int.negSucc 40276079, Int.ofNat 52820382, Int.negSucc 66608158, Int.ofNat 70070024, Int.negSucc 72544704, Int.ofNat 63358967, Int.negSucc 49901043,
    Int.ofNat 29566830, Int.negSucc 3300730, Int.negSucc 19698624, Int.ofNat 45302001, Int.negSucc 58039733, Int.ofNat 64651607, Int.negSucc 57672255, Int.ofNat 36946491,
    Int.negSucc 13463753, Int.negSucc 19103839, Int.ofNat 41244705, Int.negSucc 53290172, Int.ofNat 53559704, Int.negSucc 30123348, Int.ofNat 6603783, Int.ofNat 23138595,
    Int.negSucc 44139757, Int.ofNat 39497876, Int.negSucc 29594104, Int.ofNat 3705640, Int.ofNat 23033844, Int.negSucc 22584667, Int.ofNat 23339742, Int.negSucc 8200115,
    Int.negSucc 10458028, Int.ofNat 3639246, Int.negSucc 2764199, Int.ofNat 1464869, Int.negSucc 413270, Int.negSucc 157145, Int.ofNat 326608, Int.negSucc 282960,
    Int.ofNat 179515, Int.negSucc 92571, Int.ofNat 40263, Int.negSucc 14996, Int.ofNat 4793, Int.negSucc 1308, Int.ofNat 295, Int.negSucc 54,
    Int.ofNat 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 13109402, Int.negSucc 26867716, Int.ofNat 26075601, Int.negSucc 26571499, Int.ofNat 25506876, Int.negSucc 25693552, Int.ofNat 24110186, Int.negSucc 23695378,
    Int.ofNat 21281020, Int.negSucc 19884369, Int.ofNat 16364383, Int.negSucc 13634095, Int.ofNat 8945617, Int.negSucc 4766892, Int.negSucc 715053, Int.ofNat 5942047,
    Int.negSucc 11220155, Int.ofNat 16349609, Int.negSucc 19847074, Int.ofNat 23038438, Int.negSucc 23082308, Int.ofNat 22407092, Int.negSucc 18198830, Int.ofNat 12869799,
    Int.negSucc 5555677, Int.negSucc 2725889, Int.ofNat 9777599, Int.negSucc 16580365, Int.ofNat 19193070, Int.negSucc 19533263, Int.ofNat 15650754, Int.negSucc 8333090,
    Int.ofNat 473442, Int.ofNat 8813161, Int.negSucc 14378777, Int.ofNat 16372210, Int.negSucc 14527469, Int.ofNat 6499216, Int.ofNat 1073910, Int.negSucc 9218194,
    Int.ofNat 13959141, Int.negSucc 11011655, Int.ofNat 6616349, Int.ofNat 1466624, Int.negSucc 8739289, Int.ofNat 7386725, Int.negSucc 6140355, Int.ofNat 778153,
    Int.ofNat 4684861, Int.negSucc 2058666, Int.ofNat 948081, Int.negSucc 154249, Int.negSucc 231149, Int.ofNat 313782, Int.negSucc 249418, Int.ofNat 153037,
    Int.negSucc 77823, Int.ofNat 33706, Int.negSucc 12573, Int.ofNat 4038, Int.negSucc 1111, Int.ofNat 252, Int.negSucc 47, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 4085346, Int.negSucc 8761642, Int.ofNat 8263640, Int.negSucc 8942962, Int.ofNat 8498085, Int.negSucc 9206914, Int.ofNat 8736217, Int.negSucc 9348212,
    Int.ofNat 8738911, Int.negSucc 9052796, Int.ofNat 8173011, Int.negSucc 7929259, Int.ofNat 6664430, Int.negSucc 5611857, Int.ofNat 3931658, Int.negSucc 1964423,
    Int.ofNat 13187, Int.ofNat 2636215, Int.negSucc 4464999, Int.ofNat 7067361, Int.negSucc 8151312, Int.ofNat 9542716, Int.negSucc 9236328, Int.ofNat 8306112,
    Int.negSucc 6352068, Int.ofNat 2949476, Int.ofNat 68617, Int.negSucc 4337021, Int.ofNat 6888661, Int.negSucc 9016961, Int.ofNat 9291231, Int.negSucc 7089516,
    Int.ofNat 4429796, Int.ofNat 634573, Int.negSucc 4463620, Int.ofNat 7334321, Int.negSucc 8778005, Int.ofNat 5996346, Int.negSucc 3118723, Int.negSucc 1779160,
    Int.ofNat 5871707, Int.negSucc 6173551, Int.ofNat 5876361, Int.negSucc 2320803, Int.negSucc 2003269, Int.ofNat 2558879, Int.negSucc 3844928, Int.ofNat 2264848,
    Int.ofNat 406876, Int.ofNat 528042, Int.ofNat 32670, Int.negSucc 268382, Int.ofNat 287708, Int.negSucc 213097, Int.ofNat 126806, Int.negSucc 63607,
    Int.ofNat 27423, Int.negSucc 10239, Int.ofNat 3304, Int.negSucc 914, Int.ofNat 208, Int.negSucc 38, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 9404754, Int.ofNat 19678253, Int.negSucc 18828775, Int.ofNat 19710118, Int.negSucc 18786085, Int.ofNat 19559916, Int.negSucc 18382232, Int.ofNat 18806640,
    Int.negSucc 17138712, Int.ofNat 16863053, Int.negSucc 14470010, Int.ofNat 13099923, Int.negSucc 9857670, Int.ofNat 7106309, Int.negSucc 3159752, Int.negSucc 904487,
    Int.ofNat 4981770, Int.negSucc 9653563, Int.ofNat 12814505, Int.negSucc 16620825, Int.ofNat 17577585, Int.negSucc 18591312, Int.ofNat 16424893, Int.negSucc 13249882,
    Int.ofNat 8243650, Int.negSucc 1455908, Int.negSucc 4382209, Int.ofNat 11358628, Int.negSucc 14819254, Int.ofNat 16971606, Int.negSucc 15515114, Int.ofNat 10226342,
    Int.negSucc 4343952, Int.negSucc 4522589, Int.ofNat 10498284, Int.negSucc 14068456, Int.ofNat 14633127, Int.negSucc 8415020, Int.ofNat 2462266, Int.ofNat 5768633,
    Int.negSucc 11678062, Int.ofNat 10579868, Int.negSucc 8444396, Int.ofNat 1508153, Int.ofNat 5717695, Int.negSucc 5479890, Int.ofNat 6240537, Int.negSucc 2403517,
    Int.negSucc 2433748, Int.ofNat 151937, Int.negSucc 274819, Int.ofNat 252596, Int.negSucc 176415, Int.ofNat 102086, Int.negSucc 50535, Int.ofNat 21682,
    Int.negSucc 8099, Int.ofNat 2623, Int.negSucc 732, Int.ofNat 168, Int.negSucc 31, Int.ofNat 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

def st_HH_cc1_M : List (List Int) := st_HH_cc1_p0 ++ st_HH_cc1_p1 ++ st_HH_cc1_p2 ++ st_HH_cc1_p3 ++ st_HH_cc1_p4 ++ st_HH_cc1_p5 ++ st_HH_cc1_p6 ++ st_HH_cc1_p7 ++ st_HH_cc1_p8 ++ st_HH_cc1_p9
def st_HH_cc1 : List (List Int) × Nat := (st_HH_cc1_M, 1702738710357955862)
private theorem cert_HH_cc1_join :
    bTube2DEq (bsSum4IntTube2D st_HH_ccc4 st_HH_ccc5 st_HH_ccc6 st_HH_ccc7) st_HH_cc1 = true := by decide +kernel

theorem cert_HH_cc1 :
    bTube2DEq (fStageC2Half false 16 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_HH_cc1 = true := by
  change bTube2DEq (bsSum4IntTube2D
    (fStageC2Chunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
    (fStageC2Chunk false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
    (fStageC2Chunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
    (fStageC2Chunk false 28 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)) st_HH_cc1 = true
  with_reducible rw [eq_of_bTube2DEq cert_HH_ccc4, eq_of_bTube2DEq cert_HH_ccc5, eq_of_bTube2DEq cert_HH_ccc6, eq_of_bTube2DEq cert_HH_ccc7]
  exact cert_HH_cc1_join

end TruthMines.UnconditionalPrimeGaps
