import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc5_p0 : List (List Int) := [
  [
    Int.negSucc 8911479222160, Int.ofNat 15897140260969, Int.negSucc 11007991158738, Int.ofNat 5272899454472, Int.negSucc 792053005246, Int.negSucc 1421357511239, Int.ofNat 1666258097903, Int.negSucc 960413282923,
    Int.ofNat 228357447871, Int.ofNat 132856685576, Int.negSucc 176680590155, Int.ofNat 101435663997, Int.negSucc 35906787023, Int.ofNat 7534885397, Int.negSucc 125162703, Int.negSucc 1122662953,
    Int.ofNat 1013543766, Int.negSucc 450516189, Int.negSucc 14006796, Int.ofNat 129043220, Int.negSucc 34199296, Int.negSucc 29729784, Int.ofNat 25783823, Int.ofNat 1509878,
    Int.negSucc 8187336, Int.negSucc 11557219, Int.ofNat 13139355, Int.negSucc 5624401, Int.negSucc 9774695, Int.ofNat 19625127, Int.negSucc 5932107, Int.negSucc 4721513,
    Int.ofNat 11665016, Int.negSucc 11062895, Int.negSucc 4999755, Int.ofNat 9799567, Int.negSucc 2374897, Int.negSucc 1559461, Int.ofNat 4793590, Int.negSucc 2795753,
    Int.negSucc 3828847, Int.ofNat 2694432, Int.ofNat 2144366, Int.negSucc 1332909, Int.negSucc 940127, Int.ofNat 429530, Int.ofNat 331365, Int.negSucc 96147,
    Int.negSucc 97610, Int.ofNat 21642, Int.ofNat 34835, Int.negSucc 7796, Int.negSucc 25742, Int.negSucc 5167, Int.ofNat 17252, Int.ofNat 13363,
    Int.negSucc 1886, Int.negSucc 7374, Int.negSucc 4715, Int.negSucc 916, Int.ofNat 1314, Int.ofNat 1364, Int.ofNat 667, Int.ofNat 180,
    Int.negSucc 60, Int.negSucc 91, Int.negSucc 62, Int.negSucc 32, Int.negSucc 12, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 14932368493449, Int.ofNat 27350496896092, Int.negSucc 20812719982662, Int.ofNat 12700994077092, Int.negSucc 5599564336897, Int.ofNat 1034293134102, Int.ofNat 912552406512, Int.negSucc 1132170799509,
    Int.ofNat 684009382802, Int.negSucc 243631315090, Int.ofNat 19338093802, Int.ofNat 41044159228, Int.negSucc 35617907610, Int.ofNat 18885342149, Int.negSucc 6602354217, Int.ofNat 258196115,
    Int.ofNat 1469267754, Int.negSucc 840626427, Int.negSucc 15541894, Int.ofNat 255443615, Int.negSucc 73239868, Int.negSucc 58057847, Int.ofNat 52424946, Int.ofNat 2482582,
    Int.negSucc 16557343, Int.negSucc 22736021, Int.ofNat 26261976, Int.negSucc 11687556, Int.negSucc 19020838, Int.ofNat 39343767, Int.negSucc 12252408, Int.negSucc 9221419,
    Int.ofNat 23178986, Int.negSucc 22320248, Int.negSucc 9662094, Int.ofNat 19640766, Int.negSucc 4923536, Int.negSucc 3086150, Int.ofNat 9595164, Int.negSucc 5621605,
    Int.negSucc 7624276, Int.ofNat 5398716, Int.ofNat 4276709, Int.negSucc 2664380, Int.negSucc 1889014, Int.ofNat 855658, Int.ofNat 676941, Int.negSucc 191122,
    Int.negSucc 206371, Int.ofNat 44944, Int.ofNat 75883, Int.negSucc 18762, Int.negSucc 53686, Int.negSucc 7598, Int.ofNat 34515, Int.ofNat 25576,
    Int.negSucc 3288, Int.negSucc 14804, Int.negSucc 9616, Int.negSucc 1597, Int.ofNat 2595, Int.ofNat 2702, Int.ofNat 1358, Int.ofNat 336,
    Int.negSucc 117, Int.negSucc 184, Int.negSucc 125, Int.negSucc 64, Int.negSucc 26, Int.negSucc 9, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8008405874654, Int.ofNat 16213135648675, Int.negSucc 16277396781474, Int.ofNat 15129713262037, Int.negSucc 12164245625417, Int.ofNat 7883703644923, Int.negSucc 3604812140195, Int.ofNat 554486588240,
    Int.ofNat 843778445969, Int.negSucc 990256980721, Int.ofNat 604001399525, Int.negSucc 219546377555, Int.ofNat 22689923226, Int.ofNat 26801028737, Int.negSucc 18678658730, Int.ofNat 5274730475,
    Int.ofNat 279516013, Int.negSucc 718822888, Int.ofNat 19592453, Int.ofNat 248789448, Int.negSucc 85798597, Int.negSucc 53143548, Int.ofNat 54493701, Int.ofNat 413144,
    Int.negSucc 17148204, Int.negSucc 21496873, Int.ofNat 26352909, Int.negSucc 12936059, Int.negSucc 17519361, Int.ofNat 39498811, Int.negSucc 13427840, Int.negSucc 8431435,
    Int.ofNat 22776366, Int.negSucc 22964457, Int.negSucc 8689856, Int.ofNat 19726872, Int.negSucc 5411714, Int.negSucc 2876029, Int.ofNat 9573788, Int.negSucc 5838801,
    Int.negSucc 7466042, Int.ofNat 5527994, Int.ofNat 4183299, Int.negSucc 2721175, Int.negSucc 1869179, Int.ofNat 875479, Int.ofNat 687298, Int.negSucc 198179,
    Int.negSucc 219517, Int.ofNat 50124, Int.ofNat 83654, Int.negSucc 24354, Int.negSucc 56424, Int.negSucc 3143, Int.ofNat 34685, Int.ofNat 23744,
    Int.negSucc 2902, Int.negSucc 14940, Int.negSucc 9768, Int.negSucc 1190, Int.ofNat 2576, Int.ofNat 2658, Int.ofNat 1373, Int.ofNat 292,
    Int.negSucc 114, Int.negSucc 184, Int.negSucc 125, Int.negSucc 61, Int.negSucc 26, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 845550598999, Int.ofNat 347186692025, Int.negSucc 5184357424791, Int.ofNat 9874969744137, Int.negSucc 11789468760563, Int.ofNat 10207003570598, Int.negSucc 6427646676637, Int.ofNat 2549847514082,
    Int.negSucc 40323477198, Int.negSucc 860752630817, Int.ofNat 758665991187, Int.negSucc 373352678566, Int.ofNat 97841169662, Int.ofNat 6802144661, Int.negSucc 18431226063, Int.ofNat 7463566511,
    Int.negSucc 606676571, Int.negSucc 625094144, Int.ofNat 75152081, Int.ofNat 237061519, Int.negSucc 103542888, Int.negSucc 43437214, Int.ofNat 56946612, Int.negSucc 3720134,
    Int.negSucc 18026960, Int.negSucc 19290283, Int.ofNat 26591044, Int.negSucc 14864347, Int.negSucc 15098047, Int.ofNat 39515848, Int.negSucc 15386534, Int.negSucc 6918029,
    Int.ofNat 22132978, Int.negSucc 24094825, Int.negSucc 7083875, Int.ofNat 19761483, Int.negSucc 6186955, Int.negSucc 2321954, Int.ofNat 9447910, Int.negSucc 6400939,
    Int.negSucc 7084931, Int.ofNat 5885825, Int.ofNat 3921242, Int.negSucc 2897008, Int.negSucc 1758453, Int.ofNat 946367, Int.ofNat 654315, Int.negSucc 222269,
    Int.negSucc 211500, Int.ofNat 57796, Int.ofNat 81159, Int.negSucc 27690, Int.negSucc 55643, Int.negSucc 1083, Int.ofNat 35214, Int.ofNat 22938,
    Int.negSucc 3766, Int.negSucc 15099, Int.negSucc 9451, Int.negSucc 933, Int.ofNat 2649, Int.ofNat 2635, Int.ofNat 1325, Int.ofNat 263,
    Int.negSucc 123, Int.negSucc 184, Int.negSucc 123, Int.negSucc 59, Int.negSucc 25, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8085058888242, Int.negSucc 13964563744317, Int.ofNat 8311000800938, Int.negSucc 1584830436408, Int.negSucc 3671711237850, Int.ofNat 5995190112566, Int.negSucc 5516643401480, Int.ofNat 3515349281955,
    Int.negSucc 1442670113392, Int.ofNat 140351699727, Int.ofNat 317862376260, Int.negSucc 286344271926, Int.ofNat 129943915397, Int.negSucc 26334099224, Int.negSucc 6336075023, Int.ofNat 5908258887,
    Int.negSucc 948410968, Int.negSucc 566018384, Int.ofNat 152609020, Int.ofNat 215065831, Int.negSucc 124763119, Int.negSucc 28061834, Int.ofNat 58595608, Int.negSucc 9951656,
    Int.negSucc 18693803, Int.negSucc 16052574, Int.ofNat 26708055, Int.negSucc 17379671, Int.negSucc 11658223, Int.ofNat 39177151, Int.negSucc 18004292, Int.negSucc 4643140,
    Int.ofNat 21086088, Int.negSucc 25581006, Int.negSucc 4801199, Int.ofNat 19660219, Int.negSucc 7202498, Int.negSucc 1460206, Int.ofNat 9167479, Int.negSucc 7219753,
    Int.negSucc 6461321, Int.ofNat 6400805, Int.ofNat 3492189, Int.negSucc 3154319, Int.negSucc 1564741, Int.ofNat 1053789, Int.ofNat 584864, Int.negSucc 259335,
    Int.negSucc 186611, Int.ofNat 67576, Int.ofNat 70545, Int.negSucc 29393, Int.negSucc 52078, Int.negSucc 738, Int.ofNat 36103, Int.ofNat 22779,
    Int.negSucc 5702, Int.negSucc 15212, Int.negSucc 8740, Int.negSucc 790, Int.ofNat 2806, Int.ofNat 2620, Int.ofNat 1220, Int.ofNat 245,
    Int.negSucc 142, Int.negSucc 184, Int.negSucc 118, Int.negSucc 58, Int.negSucc 23, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10973298725134, Int.negSucc 20887025298389, Int.ofNat 17751151315800, Int.negSucc 12863581032186, Int.ofNat 7132938990552, Int.negSucc 1945176877932, Int.negSucc 1465646186844, Int.ofNat 2691203694249,
    Int.negSucc 2281244214067, Int.ofNat 1244634264043, Int.negSucc 384067400551, Int.negSucc 22948292531, Int.ofNat 95617661732, Int.negSucc 49430667350, Int.ofNat 9239448583, Int.ofNat 2089368558,
    Int.negSucc 898050063, Int.negSucc 485590837, Int.ofNat 245762761, Int.ofNat 173089979, Int.negSucc 146934114, Int.negSucc 6213352, Int.ofNat 58083892, Int.negSucc 17848945,
    Int.negSucc 18451661, Int.negSucc 11918328, Int.ofNat 26238181, Int.negSucc 20280935, Int.negSucc 7050967, Int.ofNat 38236502, Int.negSucc 21104199, Int.negSucc 1642131,
    Int.ofNat 19419116, Int.negSucc 27201155, Int.negSucc 1762745, Int.ofNat 19296745, Int.negSucc 8440300, Int.negSucc 334229, Int.ofNat 8702836, Int.negSucc 8177460,
    Int.negSucc 5587140, Int.ofNat 6970202, Int.ofNat 2905262, Int.negSucc 3431446, Int.negSucc 1303384, Int.ofNat 1168140, Int.ofNat 493874, Int.negSucc 298019,
    Int.negSucc 156477, Int.ofNat 77375, Int.ofNat 58972, Int.negSucc 31401, Int.negSucc 48531, Int.ofNat 398, Int.ofNat 37316, Int.ofNat 22009,
    Int.negSucc 7954, Int.negSucc 15210, Int.negSucc 7925, Int.negSucc 562, Int.ofNat 2989, Int.ofNat 2576, Int.ofNat 1100, Int.ofNat 219,
    Int.negSucc 163, Int.negSucc 182, Int.negSucc 112, Int.negSucc 56, Int.negSucc 21, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7202492731748, Int.negSucc 14926755093758, Int.ofNat 15760164657319, Int.negSucc 15348816799268, Int.ofNat 12672215279454, Int.negSucc 8155184420018, Int.ofNat 3385899998744, Int.ofNat 32162776250,
    Int.negSucc 1476637281256, Int.ofNat 1416416768841, Int.negSucc 773879466793, Int.ofNat 232037935829, Int.ofNat 5913408166, Int.negSucc 40869727635, Int.ofNat 16930873804, Int.negSucc 1402881370,
    Int.negSucc 713572489, Int.negSucc 326883918, Int.ofNat 333154859, Int.ofNat 102539359, Int.negSucc 163946631, Int.ofNat 22285637, Int.ofNat 53416063, Int.negSucc 26571787,
    Int.negSucc 16530606, Int.negSucc 7202493, Int.ofNat 24683237, Int.negSucc 23241502, Int.negSucc 1151854, Int.ofNat 36359045, Int.negSucc 24408096, Int.ofNat 1995409,
    Int.ofNat 16861219, Int.negSucc 28611870, Int.ofNat 2069309, Int.ofNat 18509173, Int.negSucc 9822269, Int.ofNat 939084, Int.ofNat 8010624, Int.negSucc 9050717,
    Int.negSucc 4482436, Int.ofNat 7414008, Int.ofNat 2208285, Int.negSucc 3628144, Int.negSucc 1020046, Int.ofNat 1246522, Int.ofNat 414775, Int.negSucc 325302,
    Int.negSucc 142183, Int.ofNat 87245, Int.ofNat 57379, Int.negSucc 38068, Int.negSucc 48539, Int.ofNat 6280, Int.ofNat 38409, Int.ofNat 18931,
    Int.negSucc 9347, Int.negSucc 15093, Int.negSucc 7401, Int.ofNat 42, Int.ofNat 3101, Int.ofNat 2464, Int.ofNat 1018, Int.ofNat 155,
    Int.negSucc 177, Int.negSucc 179, Int.negSucc 108, Int.negSucc 52, Int.negSucc 19, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 764320285952, Int.ofNat 313213083557, Int.ofNat 2678587454379, Int.negSucc 5859851417014, Int.ofNat 7622551235183, Int.negSucc 7233446842127, Int.ofNat 5146618863326, Int.negSucc 2556889371473,
    Int.ofNat 572479498690, Int.ofNat 367158981795, Int.negSucc 489080772639, Int.ofNat 276576084934, Int.negSucc 79124077235, Int.negSucc 2011658118, Int.ofNat 9977601986, Int.negSucc 1990831841,
    Int.negSucc 698045880, Int.negSucc 61375441, Int.ofNat 370663448, Int.ofNat 3682557, Int.negSucc 164233455, Int.ofNat 56299481, Int.ofNat 42153793, Int.negSucc 35085444,
    Int.negSucc 12490419, Int.negSucc 2474886, Int.ofNat 21861232, Int.negSucc 25616917, Int.ofNat 5871932, Int.ofNat 33060768, Int.negSucc 27626130, Int.ofNat 6253597,
    Int.ofNat 13339051, Int.negSucc 29522741, Int.ofNat 6605817, Int.ofNat 17052902, Int.negSucc 11266082, Int.ofNat 2486742, Int.ofNat 7052121, Int.negSucc 9906863,
    Int.negSucc 3119586, Int.ofNat 7781410, Int.ofNat 1369666, Int.negSucc 3782465, Int.negSucc 684232, Int.ofNat 1313691, Int.ofNat 323914, Int.negSucc 353455,
    Int.negSucc 127839, Int.ofNat 100565, Int.ofNat 56436, Int.negSucc 48095, Int.negSucc 47892, Int.ofNat 14560, Int.ofNat 38547, Int.ofNat 14851,
    Int.negSucc 10346, Int.negSucc 14988, Int.negSucc 6832, Int.ofNat 842, Int.ofNat 3139, Int.ofNat 2323, Int.ofNat 939, Int.ofNat 71,
    Int.negSucc 183, Int.negSucc 175, Int.negSucc 103, Int.negSucc 46, Int.negSucc 18, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p1 : List (List Int) := [
  [
    Int.negSucc 5864011880280, Int.ofNat 10954456638001, Int.negSucc 8710814661303, Int.ofNat 5348335625668, Int.negSucc 1646812123879, Int.negSucc 1352904940098, Int.ofNat 2866570309693, Int.negSucc 2827070453986,
    Int.ofNat 1858918955008, Int.negSucc 786876305414, Int.ofNat 119412804492, Int.ofNat 99705092916, Int.negSucc 82518692351, Int.ofNat 25490015396, Int.negSucc 726822028, Int.negSucc 874151405,
    Int.negSucc 715095215, Int.ofNat 240943231, Int.ofNat 314298717, Int.negSucc 100839926, Int.negSucc 134733658, Int.ofNat 89904657, Int.ofNat 21411114, Int.negSucc 41615492,
    Int.negSucc 6054694, Int.ofNat 1669548, Int.ofNat 17892802, Int.negSucc 26789491, Int.ofNat 13540817, Int.ofNat 27853668, Int.negSucc 30239530, Int.ofNat 11104659,
    Int.ofNat 8723763, Int.negSucc 29607126, Int.ofNat 11642887, Int.ofNat 14687576, Int.negSucc 12506459, Int.ofNat 4359786, Int.ofNat 5637277, Int.negSucc 10704082,
    Int.negSucc 1383706, Int.ofNat 8028497, Int.ofNat 318757, Int.negSucc 3873693, Int.negSucc 250710, Int.ofNat 1363566, Int.ofNat 192713, Int.negSucc 379829,
    Int.negSucc 96469, Int.ofNat 113448, Int.ofNat 47470, Int.negSucc 56739, Int.negSucc 43704, Int.ofNat 21710, Int.ofNat 37989, Int.ofNat 11037,
    Int.negSucc 11857, Int.negSucc 14725, Int.negSucc 5895, Int.ofNat 1544, Int.ofNat 3170, Int.ofNat 2176, Int.ofNat 821, Int.negSucc 2,
    Int.negSucc 192, Int.negSucc 171, Int.negSucc 96, Int.negSucc 41, Int.negSucc 16, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5794166071312, Int.ofNat 11628562775711, Int.negSucc 11373953208412, Int.ofNat 10078884361035, Int.negSucc 7416400366487, Int.ofNat 3941277296874, Int.negSucc 793631257262, Int.negSucc 1086930275115,
    Int.ofNat 1537996347654, Int.negSucc 1100331579696, Int.ofNat 481818986730, Int.negSucc 92688703200, Int.negSucc 31479569478, Int.ofNat 27523775993, Int.negSucc 6508427501, Int.ofNat 45391845,
    Int.negSucc 502037772, Int.ofNat 453770630, Int.ofNat 164190997, Int.negSucc 174594886, Int.negSucc 74016750, Int.ofNat 111604004, Int.negSucc 8799325, Int.negSucc 42685153,
    Int.ofNat 2479375, Int.ofNat 4283433, Int.ofNat 12972644, Int.negSucc 26128794, Int.ofNat 21168216, Int.ofNat 20480210, Int.negSucc 31594465, Int.ofNat 16227092,
    Int.ofNat 2982593, Int.negSucc 28434320, Int.ofNat 16865759, Int.ofNat 11248680, Int.negSucc 13321662, Int.ofNat 6505794, Int.ofNat 3719582, Int.negSucc 11348403,
    Int.ofNat 706490, Int.ofNat 8101682, Int.negSucc 934933, Int.negSucc 3886293, Int.ofNat 288735, Int.ofNat 1395994, Int.ofNat 7490, Int.negSucc 405635,
    Int.negSucc 37091, Int.ofNat 124565, Int.ofNat 24249, Int.negSucc 61171, Int.negSucc 33668, Int.ofNat 25417, Int.ofNat 36635, Int.ofNat 8350,
    Int.negSucc 14344, Int.negSucc 14203, Int.negSucc 4398, Int.ofNat 1958, Int.ofNat 3228, Int.ofNat 2037, Int.ofNat 637, Int.negSucc 46,
    Int.negSucc 206, Int.negSucc 164, Int.negSucc 86, Int.negSucc 37, Int.negSucc 13, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1504962544768, Int.ofNat 3562933148087, Int.negSucc 4858518839233, Int.ofNat 6025376642198, Int.negSucc 6219565666917, Int.ofNat 5151089001586, Int.negSucc 3245821199917, Int.ofNat 1323040218102,
    Int.negSucc 45417705786, Int.negSucc 429057641151, Int.ofNat 375004539591, Int.negSucc 170318375229, Int.ofNat 34108306328, Int.ofNat 6211870727, Int.negSucc 4375697849, Int.negSucc 54255257,
    Int.negSucc 9641513, Int.ofNat 462849734, Int.negSucc 33025435, Int.negSucc 183917931, Int.ofNat 4637595, Int.ofNat 109554385, Int.negSucc 43824040, Int.negSucc 34640850,
    Int.ofNat 11523860, Int.ofNat 4484133, Int.ofNat 7665481, Int.negSucc 23267507, Int.ofNat 27856352, Int.ofNat 11022573, Int.negSucc 30892987, Int.ofNat 21043312,
    Int.negSucc 3932262, Int.negSucc 25476496, Int.ofNat 21845632, Int.ofNat 6661097, Int.negSucc 13341834, Int.ofNat 8633354, Int.ofNat 1164574, Int.negSucc 11460246,
    Int.ofNat 3140889, Int.ofNat 7709224, Int.negSucc 2344230, Int.negSucc 3648834, Int.ofNat 893238, Int.ofNat 1326431, Int.negSucc 202426, Int.negSucc 395034,
    Int.ofNat 29686, Int.ofNat 122351, Int.negSucc 139, Int.negSucc 60763, Int.negSucc 23838, Int.ofNat 28381, Int.ofNat 35459, Int.ofNat 4824,
    Int.negSucc 16919, Int.negSucc 13046, Int.negSucc 2861, Int.ofNat 2290, Int.ofNat 3289, Int.ofNat 1840, Int.ofNat 448, Int.negSucc 80,
    Int.negSucc 221, Int.negSucc 154, Int.negSucc 76, Int.negSucc 33, Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2926263375608, Int.negSucc 5407014112756, Int.ofNat 4094198914422, Int.negSucc 2092822686358, Int.negSucc 111058547307, Int.ofNat 1822106256195, Int.negSucc 2517822683634, Int.ofNat 2192623864870,
    Int.negSucc 1326941440388, Int.ofNat 506316321682, Int.negSucc 46984541765, Int.negSucc 78117030160, Int.ofNat 52199314437, Int.negSucc 13970845018, Int.ofNat 1095172649, Int.negSucc 587017210,
    Int.ofNat 443434751, Int.ofNat 257668819, Int.negSucc 178602567, Int.negSucc 118530800, Int.ofNat 70784235, Int.ofNat 77138571, Int.negSucc 73283304, Int.negSucc 15196680,
    Int.ofNat 18013627, Int.ofNat 1736384, Int.ofNat 2772335, Int.negSucc 18040177, Int.ofNat 32594958, Int.ofNat 42153, Int.negSucc 27504976, Int.ofNat 24563098,
    Int.negSucc 11645438, Int.negSucc 20185733, Int.ofNat 25933383, Int.ofNat 1036468, Int.negSucc 12374892, Int.ofNat 10351047, Int.negSucc 1789360, Int.negSucc 10710466,
    Int.ofNat 5585181, Int.ofNat 6673621, Int.negSucc 3670984, Int.negSucc 3091649, Int.ofNat 1436626, Int.ofNat 1137121, Int.negSucc 379182, Int.negSucc 349806,
    Int.ofNat 78959, Int.ofNat 113902, Int.negSucc 16429, Int.negSucc 62058, Int.negSucc 15639, Int.ofNat 34349, Int.ofNat 32869, Int.negSucc 552,
    Int.negSucc 18163, Int.negSucc 11530, Int.negSucc 1606, Int.ofNat 2811, Int.ofNat 3221, Int.ofNat 1574, Int.ofNat 303, Int.negSucc 132,
    Int.negSucc 225, Int.negSucc 141, Int.negSucc 67, Int.negSucc 28, Int.negSucc 8, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3680457835824, Int.negSucc 7356757021486, Int.ofNat 7112597230406, Int.negSucc 6175288565586, Int.ofNat 4371508217507, Int.negSucc 2097552128433, Int.ofNat 112070293538, Int.ofNat 989232263684,
    Int.negSucc 1146900830923, Int.ofNat 761840388674, Int.negSucc 314400031481, Int.ofNat 55701083520, Int.ofNat 19170638878, Int.negSucc 14946164633, Int.ofNat 3552807083, Int.negSucc 705421910,
    Int.ofNat 564264531, Int.negSucc 7385460, Int.negSucc 204798994, Int.negSucc 19290180, Int.ofNat 95487924, Int.ofNat 24949762, Int.negSucc 84313855, Int.ofNat 12211892,
    Int.ofNat 17423509, Int.negSucc 3090396, Int.negSucc 98332, Int.negSucc 10762042, Int.ofNat 34124716, Int.negSucc 11567792, Int.negSucc 21156671, Int.ofNat 25964928,
    Int.negSucc 19332012, Int.negSucc 12402420, Int.ofNat 28252925, Int.negSucc 5402279, Int.negSucc 10109633, Int.ofNat 11457546, Int.negSucc 5053987, Int.negSucc 9019120,
    Int.ofNat 7879472, Int.ofNat 4977630, Int.negSucc 4822778, Int.negSucc 2211159, Int.ofNat 1888653, Int.ofNat 824821, Int.negSucc 519017, Int.negSucc 266853,
    Int.ofNat 112808, Int.ofNat 96766, Int.negSucc 26339, Int.negSucc 63124, Int.negSucc 8293, Int.ofNat 41998, Int.ofNat 28595, Int.negSucc 7206,
    Int.negSucc 18026, Int.negSucc 9719, Int.negSucc 606, Int.ofNat 3460, Int.ofNat 3004, Int.ofNat 1262, Int.ofNat 202, Int.negSucc 199,
    Int.negSucc 215, Int.negSucc 126, Int.negSucc 60, Int.negSucc 22, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1125916022163, Int.negSucc 2533976791929, Int.ofNat 3197004400094, Int.negSucc 3787772234743, Int.ofNat 3840677638534, Int.negSucc 3170777397102, Int.ofNat 2003267646458, Int.negSucc 819454030294,
    Int.ofNat 28668949006, Int.ofNat 264548880208, Int.negSucc 230122342092, Int.ofNat 104933005886, Int.negSucc 23496191134, Int.negSucc 637169213, Int.ofNat 1175596675, Int.negSucc 87323869,
    Int.ofNat 364193522, Int.negSucc 199040095, Int.negSucc 128073850, Int.ofNat 63719107, Int.ofNat 75213367, Int.negSucc 26719317, Int.negSucc 71656971, Int.ofNat 38637878,
    Int.ofNat 7536293, Int.negSucc 6857453, Int.ofNat 86443, Int.negSucc 2791711, Int.ofNat 31384174, Int.negSucc 22279417, Int.negSucc 11930106, Int.ofNat 24368476,
    Int.negSucc 25789508, Int.negSucc 2385078, Int.ofNat 27817065, Int.negSucc 11991077, Int.negSucc 6413958, Int.ofNat 11564621, Int.negSucc 8255547, Int.negSucc 6337579,
    Int.ofNat 9632885, Int.ofNat 2711867, Int.negSucc 5577855, Int.negSucc 1099171, Int.ofNat 2167702, Int.ofNat 446490, Int.negSucc 608262, Int.negSucc 174054,
    Int.ofNat 139284, Int.ofNat 80525, Int.negSucc 39805, Int.negSucc 63627, Int.ofNat 3832, Int.ofNat 47798, Int.ofNat 21349, Int.negSucc 12788,
    Int.negSucc 17125, Int.negSucc 7957, Int.ofNat 588, Int.ofNat 3940, Int.ofNat 2656, Int.ofNat 980, Int.ofNat 92, Int.negSucc 252,
    Int.negSucc 197, Int.negSucc 113, Int.negSucc 51, Int.negSucc 17, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1700430202763, Int.ofNat 3173613517111, Int.negSucc 2462985656818, Int.ofNat 1291668988490, Int.ofNat 87909200567, Int.negSucc 1215634101615, Int.ofNat 1699155798903, Int.negSucc 1494465043087,
    Int.ofNat 912634364703, Int.negSucc 354996066030, Int.ofNat 41182361701, Int.ofNat 46930845540, Int.negSucc 33544321028, Int.ofNat 10541187776, Int.negSucc 2048876705, Int.ofNat 644482634,
    Int.ofNat 6486346, Int.negSucc 248654580, Int.ofNat 6199086, Int.ofNat 91406989, Int.ofNat 22895118, Int.negSucc 57416492, Int.negSucc 38316121, Int.ofNat 53788467,
    Int.negSucc 10046957, Int.negSucc 5956305, Int.ofNat 3001988, Int.ofNat 3942677, Int.ofNat 24171114, Int.negSucc 30186082, Int.negSucc 722859, Int.ofNat 19346133,
    Int.negSucc 29562372, Int.ofNat 8905754, Int.ofNat 23848434, Int.negSucc 17832895, Int.negSucc 1307252, Int.ofNat 10481494, Int.negSucc 11122093, Int.negSucc 2877437,
    Int.ofNat 10674302, Int.ofNat 100202, Int.negSucc 5901457, Int.ofNat 133047, Int.ofNat 2300918, Int.ofNat 31241, Int.negSucc 680627, Int.negSucc 66829,
    Int.ofNat 179347, Int.ofNat 52899, Int.negSucc 64599, Int.negSucc 53314, Int.ofNat 20796, Int.ofNat 46286, Int.ofNat 13244, Int.negSucc 15937,
    Int.negSucc 16712, Int.negSucc 5866, Int.ofNat 2117, Int.ofNat 3921, Int.ofNat 2320, Int.ofNat 737, Int.negSucc 57, Int.negSucc 261,
    Int.negSucc 183, Int.negSucc 99, Int.negSucc 41, Int.negSucc 13, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2310330440121, Int.ofNat 4632919290164, Int.negSucc 4510009650249, Int.ofNat 3938881791819, Int.negSucc 2795467930462, Int.ofNat 1338764553766, Int.negSucc 67804560557, Int.negSucc 630083496685,
    Int.ofNat 722064564648, Int.negSucc 472660580216, Int.ofNat 190749847948, Int.negSucc 31838429750, Int.negSucc 12323798094, Int.ofNat 9304591600, Int.negSucc 2590888590, Int.ofNat 715812341,
    Int.negSucc 242561704, Int.negSucc 139258991, Int.ofNat 110358055, Int.ofNat 47051950, Int.negSucc 25472659, Int.negSucc 54205514, Int.ofNat 770506, Int.ofNat 49595400,
    Int.negSucc 28368561, Int.ofNat 2661479, Int.ofNat 6116130, Int.ofNat 7291174, Int.ofNat 13601680, Int.negSucc 33280579, Int.ofNat 11043466, Int.ofNat 10762821,
    Int.negSucc 29455841, Int.ofNat 20051179, Int.ofNat 16051422, Int.negSucc 21542579, Int.ofNat 4819146, Int.ofNat 7550161, Int.negSucc 13090442, Int.ofNat 1526352,
    Int.ofNat 10561512, Int.negSucc 2877466, Int.negSucc 5523331, Int.ofNat 1499972, Int.ofNat 2143027, Int.negSucc 439838, Int.negSucc 661928, Int.ofNat 66012,
    Int.ofNat 195366, Int.ofNat 12400, Int.negSucc 82438, Int.negSucc 35632, Int.ofNat 35607, Int.ofNat 40996, Int.ofNat 5177, Int.negSucc 18211,
    Int.negSucc 15844, Int.negSucc 3362, Int.ofNat 3456, Int.ofNat 3610, Int.ofNat 1996, Int.ofNat 491, Int.negSucc 198, Int.negSucc 242,
    Int.negSucc 172, Int.negSucc 83, Int.negSucc 30, Int.negSucc 11, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p2 : List (List Int) := [
  [
    Int.negSucc 523168274957, Int.ofNat 1206946102010, Int.negSucc 1608676847234, Int.ofNat 2035225147989, Int.negSucc 2221764734011, Int.ofNat 2001911940043, Int.negSucc 1425774320353, Int.ofNat 735904534627,
    Int.negSucc 199548022223, Int.negSucc 61777697932, Int.ofNat 104192635734, Int.negSucc 58650483689, Int.ofNat 17322827965, Int.negSucc 2078947419, Int.ofNat 46355550, Int.ofNat 42621174,
    Int.negSucc 195397489, Int.ofNat 10751419, Int.ofNat 115587290, Int.negSucc 24102124, Int.negSucc 36694167, Int.negSucc 30105918, Int.ofNat 27430781, Int.ofNat 29183016,
    Int.negSucc 37381840, Int.ofNat 17006832, Int.ofNat 5189591, Int.ofNat 6911179, Int.ofNat 2360764, Int.negSucc 30328598, Int.ofNat 20748685, Int.negSucc 632512,
    Int.negSucc 24263732, Int.ofNat 29024380, Int.ofNat 4947545, Int.negSucc 21902036, Int.ofNat 10824378, Int.ofNat 2825345, Int.negSucc 13296163, Int.ofNat 6292800,
    Int.ofNat 8864147, Int.negSucc 5737748, Int.negSucc 4276979, Int.ofNat 2759080, Int.ofNat 1636045, Int.negSucc 880405, Int.negSucc 529649, Int.ofNat 201235,
    Int.ofNat 175538, Int.negSucc 34839, Int.negSucc 86031, Int.negSucc 13740, Int.ofNat 44716, Int.ofNat 34088, Int.negSucc 2397, Int.negSucc 20433,
    Int.negSucc 13732, Int.negSucc 597, Int.ofNat 4178, Int.ofNat 3262, Int.ofNat 1643, Int.ofNat 216, Int.negSucc 276, Int.negSucc 225,
    Int.negSucc 157, Int.negSucc 65, Int.negSucc 23, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1185460610300, Int.negSucc 2267160904899, Int.ofNat 1906846183076, Int.negSucc 1230588547751, Int.ofNat 330133442077, Int.ofNat 514346979072, Int.negSucc 996967691356, Int.ofNat 1007391437947,
    Int.negSucc 695711183554, Int.ofNat 327773352688, Int.negSucc 85989576595, Int.negSucc 5805736895, Int.ofNat 15523741177, Int.negSucc 6469890964, Int.ofNat 1620856762, Int.negSucc 416867031,
    Int.negSucc 19471947, Int.ofNat 76474528, Int.ofNat 55897274, Int.negSucc 66668327, Int.negSucc 15981603, Int.negSucc 6965154, Int.ofNat 36231199, Int.ofNat 3091373,
    Int.negSucc 32248489, Int.ofNat 30641552, Int.negSucc 1827234, Int.ofNat 4762011, Int.negSucc 6888859, Int.negSucc 22088315, Int.ofNat 25933469, Int.negSucc 12619162,
    Int.negSucc 13841031, Int.ofNat 33435693, Int.negSucc 8073636, Int.negSucc 17965229, Int.ofNat 15491978, Int.negSucc 3407045, Int.negSucc 11219216, Int.ofNat 10824691,
    Int.ofNat 5452879, Int.negSucc 8073070, Int.negSucc 2122605, Int.ofNat 3729291, Int.ofNat 738735, Int.negSucc 1227830, Int.negSucc 245188, Int.ofNat 315452,
    Int.ofNat 94716, Int.negSucc 74952, Int.negSucc 63905, Int.ofNat 3090, Int.ofNat 45465, Int.ofNat 29756, Int.negSucc 10393, Int.negSucc 23073,
    Int.negSucc 9365, Int.ofNat 1819, Int.ofNat 4086, Int.ofNat 3135, Int.ofNat 1163, Int.negSucc 61, Int.negSucc 264, Int.negSucc 232,
    Int.negSucc 128, Int.negSucc 48, Int.negSucc 19, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1462768700629, Int.negSucc 2957200705390, Int.ofNat 2942321996693, Int.negSucc 2657113218990, Int.ofNat 1987751715249, Int.negSucc 1070566214444, Int.ofNat 219631316498, Int.ofNat 294623225225,
    Int.negSucc 417758207016, Int.ofNat 297597342633, Int.negSucc 130789653935, Int.ofNat 28225307934, Int.ofNat 4380209163, Int.negSucc 5180124082, Int.ofNat 1677413711, Int.negSucc 439592781,
    Int.ofNat 89581997, Int.ofNat 63622850, Int.negSucc 9198358, Int.negSucc 68192412, Int.ofNat 16320892, Int.ofNat 3762467, Int.ofNat 30330744, Int.negSucc 18305599,
    Int.negSucc 13932046, Int.ofNat 36023178, Int.negSucc 13643630, Int.ofNat 3897759, Int.negSucc 12660884, Int.negSucc 10634081, Int.ofNat 24845540, Int.negSucc 22128617,
    Int.ofNat 803414, Int.ofNat 31020667, Int.negSucc 20453767, Int.negSucc 9656651, Int.ofNat 16994514, Int.negSucc 9760609, Int.negSucc 6309922, Int.ofNat 13580506,
    Int.ofNat 450245, Int.negSucc 8833654, Int.ofNat 699029, Int.ofNat 3864953, Int.negSucc 378970, Int.negSucc 1245766, Int.ofNat 93656, Int.ofNat 321231,
    Int.ofNat 7999, Int.negSucc 83949, Int.negSucc 44955, Int.ofNat 15315, Int.ofNat 48840, Int.ofNat 21597, Int.negSucc 19703, Int.negSucc 22099,
    Int.negSucc 4562, Int.ofNat 3227, Int.ofNat 4020, Int.ofNat 2838, Int.ofNat 613, Int.negSucc 221, Int.negSucc 249, Int.negSucc 231,
    Int.negSucc 93, Int.negSucc 37, Int.negSucc 15, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 30776422816, Int.negSucc 167432629186, Int.ofNat 471817133983, Int.negSucc 900015976879, Int.ofNat 1280147621703, Int.negSucc 1410110274787, Int.ofNat 1204239459202, Int.negSucc 771469342594,
    Int.ofNat 331971170226, Int.negSucc 51354686642, Int.negSucc 48580055453, Int.ofNat 45528102418, Int.negSucc 19861815833, Int.ofNat 5231592697, Int.negSucc 1008706381, Int.ofNat 129385683,
    Int.ofNat 50554097, Int.ofNat 16364828, Int.negSucc 49952023, Int.negSucc 32352056, Int.ofNat 40087325, Int.negSucc 2722903, Int.ofNat 18749427, Int.negSucc 26522564,
    Int.ofNat 9602711, Int.ofNat 27535327, Int.negSucc 24603320, Int.ofNat 6610450, Int.negSucc 15255594, Int.ofNat 738873, Int.ofNat 17872807, Int.negSucc 25570924,
    Int.ofNat 16270750, Int.ofNat 20721377, Int.negSucc 28879041, Int.ofNat 1767495, Int.ofNat 14543698, Int.negSucc 14592703, Int.ofNat 419824, Int.ofNat 13592310,
    Int.negSucc 4894844, Int.negSucc 7691052, Int.ofNat 3410213, Int.ofNat 3134529, Int.negSucc 1380206, Int.negSucc 977707, Int.ofNat 377840, Int.ofNat 257972,
    Int.negSucc 60832, Int.negSucc 83412, Int.negSucc 27834, Int.ofNat 31174, Int.ofNat 48877, Int.ofNat 8069, Int.negSucc 26272, Int.negSucc 18011,
    Int.negSucc 619, Int.ofNat 4126, Int.ofNat 3941, Int.ofNat 2231, Int.ofNat 156, Int.negSucc 291, Int.negSucc 252, Int.negSucc 203,
    Int.negSucc 65, Int.negSucc 29, Int.negSucc 10, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 949079252864, Int.ofNat 1862331100247, Int.negSucc 1695594763976, Int.ofNat 1293678429263, Int.negSucc 655833932767, Int.negSucc 43186964166, Int.ofNat 547328103056, Int.negSucc 703646470325,
    Int.ofNat 563601065773, Int.negSucc 312274937259, Int.ofNat 113091932770, Int.negSucc 18262415471, Int.negSucc 5166647645, Int.ofNat 4066757827, Int.negSucc 1304443721, Int.ofNat 330005819,
    Int.negSucc 32278708, Int.negSucc 16279770, Int.negSucc 47152820, Int.ofNat 15760636, Int.ofNat 33822899, Int.negSucc 15937795, Int.ofNat 14434894, Int.negSucc 22944739,
    Int.ofNat 26427194, Int.ofNat 7176573, Int.negSucc 27291923, Int.ofNat 11824976, Int.negSucc 16646173, Int.ofNat 9989860, Int.ofNat 7635236, Int.negSucc 21601871,
    Int.ofNat 27890061, Int.ofNat 3988653, Int.negSucc 29935705, Int.ofNat 13869760, Int.ofNat 7476370, Int.negSucc 16285066, Int.ofNat 8099659, Int.ofNat 10224410,
    Int.negSucc 9618372, Int.negSucc 4479728, Int.ofNat 5460771, Int.ofNat 1494153, Int.negSucc 2043578, Int.negSucc 397565, Int.ofNat 534565, Int.ofNat 107368,
    Int.negSucc 87285, Int.negSucc 64091, Int.negSucc 22160, Int.ofNat 48067, Int.ofNat 48290, Int.negSucc 11226, Int.negSucc 29411, Int.negSucc 10173,
    Int.ofNat 1409, Int.ofNat 4479, Int.ofNat 4110, Int.ofNat 1193, Int.negSucc 115, Int.negSucc 260, Int.negSucc 305, Int.negSucc 133,
    Int.negSucc 52, Int.negSucc 23, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 789585108742, Int.ofNat 1617586759484, Int.negSucc 1673276490953, Int.ofNat 1613517110565, Int.negSucc 1339389933902, Int.ofNat 876421555002, Int.negSucc 372641760411, Int.negSucc 756804781,
    Int.ofNat 163415584648, Int.negSucc 157956732253, Int.ofNat 86926610345, Int.negSucc 28392972564, Int.ofNat 3421498557, Int.ofNat 1227432329, Int.negSucc 672046748, Int.ofNat 227425249,
    Int.negSucc 78876159, Int.negSucc 8225884, Int.negSucc 21491866, Int.ofNat 40786243, Int.ofNat 5415084, Int.negSucc 15223813, Int.ofNat 15685448, Int.negSucc 16950001,
    Int.ofNat 31074499, Int.negSucc 15758395, Int.negSucc 18258679, Int.ofNat 14635431, Int.negSucc 17310877, Int.ofNat 16534818, Int.negSucc 2761589, Int.negSucc 11212025,
    Int.ofNat 30983709, Int.negSucc 14709531, Int.negSucc 21728439, Int.ofNat 22531486, Int.negSucc 2763477, Int.negSucc 13373505, Int.ofNat 14243473, Int.ofNat 3875970,
    Int.negSucc 11908077, Int.negSucc 25224, Int.ofNat 5987790, Int.negSucc 470774, Int.negSucc 2091322, Int.ofNat 199424, Int.ofNat 525978, Int.negSucc 8936,
    Int.negSucc 99694, Int.negSucc 63426, Int.ofNat 3849, Int.ofNat 66594, Int.ofNat 28928, Int.negSucc 26478, Int.negSucc 24432, Int.negSucc 5071,
    Int.ofNat 3006, Int.ofNat 5331, Int.ofNat 3211, Int.ofNat 406, Int.negSucc 180, Int.negSucc 327, Int.negSucc 273, Int.negSucc 82,
    Int.negSucc 46, Int.negSucc 12, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 156226326021, Int.negSucc 244104488635, Int.ofNat 29511555593, Int.ofNat 314993864256, Int.negSucc 681688456630, Int.ofNat 900082726993, Int.negSucc 860466929370, Int.ofNat 606572736259,
    Int.negSucc 296104872731, Int.ofNat 72657838767, Int.ofNat 22094715522, Int.negSucc 32072704096, Int.ofNat 16404298951, Int.negSucc 5029788495, Int.ofNat 1054858773, Int.negSucc 139776623,
    Int.negSucc 49471195, Int.ofNat 21876046, Int.negSucc 4450377, Int.ofNat 39439077, Int.negSucc 20267315, Int.negSucc 193360, Int.ofNat 12048326, Int.negSucc 11321253,
    Int.ofNat 25395190, Int.negSucc 32215594, Int.negSucc 890879, Int.ofNat 11258841, Int.negSucc 15813397, Int.ofNat 20302838, Int.negSucc 10787134, Int.ofNat 1549668,
    Int.ofNat 23913875, Int.negSucc 28851564, Int.negSucc 5770369, Int.ofNat 24093555, Int.negSucc 13613551, Int.negSucc 5818448, Int.ofNat 17228983, Int.negSucc 4168340,
    Int.negSucc 11256140, Int.ofNat 4715112, Int.ofNat 5009214, Int.negSucc 2403247, Int.negSucc 1637250, Int.ofNat 782555, Int.ofNat 418574, Int.negSucc 150474,
    Int.negSucc 111232, Int.negSucc 28289, Int.ofNat 36664, Int.ofNat 60288, Int.ofNat 7415, Int.negSucc 31721, Int.negSucc 19756, Int.negSucc 540,
    Int.ofNat 5266, Int.ofNat 4837, Int.ofNat 2121, Int.ofNat 22, Int.negSucc 323, Int.negSucc 330, Int.negSucc 206, Int.negSucc 59,
    Int.negSucc 32, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 942834462916, Int.negSucc 1872016485966, Int.ofNat 1753344421628, Int.negSucc 1391630429950, Int.ofNat 772509855512, Int.negSucc 80772177601, Int.negSucc 418666362094, Int.ofNat 578996272229,
    Int.negSucc 460028270218, Int.ofNat 242235602162, Int.negSucc 75164510166, Int.ofNat 1498693875, Int.ofNat 11510011746, Int.negSucc 6160960388, Int.ofNat 1787456803, Int.negSucc 375471528,
    Int.ofNat 26798622, Int.ofNat 36656030, Int.negSucc 5111919, Int.ofNat 26185015, Int.negSucc 31951714, Int.ofNat 19052223, Int.ofNat 1123304, Int.negSucc 5545603,
    Int.ofNat 12215414, Int.negSucc 36019680, Int.ofNat 18327692, Int.ofNat 556312, Int.negSucc 9902844, Int.ofNat 20676261, Int.negSucc 15624846, Int.ofNat 12673654,
    Int.ofNat 8784222, Int.negSucc 32824036, Int.ofNat 12908182, Int.ofNat 16142384, Int.negSucc 20505786, Int.ofNat 5522808, Int.ofNat 14486333, Int.negSucc 12107255,
    Int.negSucc 6580941, Int.ofNat 8445142, Int.ofNat 2100080, Int.negSucc 3677568, Int.negSucc 484130, Int.ofNat 1105912, Int.ofNat 108251, Int.negSucc 219566,
    Int.negSucc 72550, Int.negSucc 4362, Int.ofNat 61047, Int.ofNat 49592, Int.negSucc 17550, Int.negSucc 31848, Int.negSucc 11085, Int.ofNat 2033,
    Int.ofNat 6588, Int.ofNat 4267, Int.ofNat 685, Int.negSucc 59, Int.negSucc 385, Int.negSucc 364, Int.negSucc 92, Int.negSucc 64,
    Int.negSucc 17, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p3 : List (List Int) := [
  [
    Int.ofNat 192398294179, Int.negSucc 433705201214, Int.ofNat 577914644833, Int.negSucc 779747887641, Int.ofNat 934173864260, Int.negSucc 919535981163, Int.ofNat 702736042924, Int.negSucc 380726487255,
    Int.ofNat 103218733565, Int.ofNat 41964361901, Int.negSucc 69007608578, Int.ofNat 43675194672, Int.negSucc 17195447044, Int.ofNat 4509896058, Int.negSucc 804741263, Int.ofNat 53569274,
    Int.ofNat 36739537, Int.ofNat 12300247, Int.negSucc 7746571, Int.ofNat 14007441, Int.negSucc 26894067, Int.ofNat 31577894, Int.negSucc 16329811, Int.ofNat 798757,
    Int.negSucc 2046269, Int.negSucc 24810978, Int.ofNat 29274279, Int.negSucc 13789585, Int.ofNat 1907504, Int.ofNat 15986153, Int.negSucc 16650235, Int.ofNat 18370143,
    Int.negSucc 8895337, Int.negSucc 24048275, Int.ofNat 26512401, Int.ofNat 967581, Int.negSucc 19259124, Int.ofNat 16065848, Int.ofNat 5806363, Int.negSucc 16267837,
    Int.ofNat 842632, Int.ofNat 9285905, Int.negSucc 1657659, Int.negSucc 3638302, Int.ofNat 821592, Int.ofNat 1041366, Int.negSucc 207013, Int.negSucc 237031,
    Int.negSucc 27740, Int.ofNat 43184, Int.ofNat 68262, Int.ofNat 16741, Int.negSucc 28738, Int.negSucc 24680, Int.negSucc 7163, Int.ofNat 6004,
    Int.ofNat 7391, Int.ofNat 1982, Int.ofNat 229, Int.negSucc 91, Int.negSucc 582, Int.negSucc 210, Int.negSucc 57, Int.negSucc 63,
    Int.ofNat 3, Int.negSucc 4, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 215285789791, Int.ofNat 409560939940, Int.negSucc 336329636104, Int.ofNat 194588529589, Int.ofNat 5469261207, Int.negSucc 208121134739, Int.ofNat 335680491995, Int.negSucc 344067248099,
    Int.ofNat 256741621018, Int.negSucc 141441587986, Int.ofNat 55255163853, Int.negSucc 13518056209, Int.ofNat 1149015989, Int.ofNat 428416731, Int.negSucc 190982038, Int.ofNat 31829656,
    Int.ofNat 41451968, Int.negSucc 18374280, Int.ofNat 4467474, Int.ofNat 1811029, Int.negSucc 13393167, Int.ofNat 27612085, Int.negSucc 31226861, Int.ofNat 11309611,
    Int.negSucc 12596253, Int.negSucc 6347407, Int.ofNat 26275877, Int.negSucc 22759044, Int.ofNat 16645809, Int.ofNat 4719237, Int.negSucc 14029473, Int.ofNat 17939553,
    Int.negSucc 21833702, Int.negSucc 6064204, Int.ofNat 28688417, Int.negSucc 15560856, Int.negSucc 8890347, Int.ofNat 21549118, Int.negSucc 6781876, Int.negSucc 14864254,
    Int.ofNat 9109871, Int.ofNat 6830371, Int.negSucc 5434767, Int.negSucc 2259438, Int.ofNat 2149104, Int.ofNat 563656, Int.negSucc 612181, Int.negSucc 134720,
    Int.ofNat 102489, Int.ofNat 40970, Int.ofNat 28964, Int.ofNat 10454, Int.negSucc 29387, Int.negSucc 28107, Int.ofNat 2344, Int.ofNat 11134,
    Int.ofNat 3252, Int.ofNat 1109, Int.ofNat 523, Int.negSucc 799, Int.negSucc 365, Int.negSucc 77, Int.negSucc 114, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 734309539867, Int.ofNat 1455845791199, Int.negSucc 1352145362826, Int.ofNat 1050518941761, Int.negSucc 562437189899, Int.ofNat 57179324848, Int.ofNat 265892778117, Int.negSucc 332714359848,
    Int.ofNat 225108777487, Int.negSucc 83403293574, Int.negSucc 3093688338, Int.ofNat 25994575179, Int.negSucc 18012969022, Int.ofNat 7066269475, Int.negSucc 1776713481, Int.ofNat 308248200,
    Int.ofNat 2419660, Int.negSucc 37429924, Int.ofNat 20053154, Int.negSucc 12972384, Int.ofNat 3494593, Int.ofNat 9807670, Int.negSucc 31854251, Int.ofNat 21512667,
    Int.negSucc 20981262, Int.ofNat 13069388, Int.ofNat 12566224, Int.negSucc 20755409, Int.ofNat 26223480, Int.negSucc 11441014, Int.negSucc 5447890, Int.ofNat 11938991,
    Int.negSucc 26326678, Int.ofNat 13957004, Int.ofNat 17572004, Int.negSucc 24675945, Int.ofNat 7803121, Int.ofNat 16044162, Int.negSucc 18559601, Int.negSucc 5033320,
    Int.ofNat 14368580, Int.negSucc 122002, Int.negSucc 6959579, Int.ofNat 982811, Int.ofNat 2363991, Int.negSucc 560273, Int.negSucc 568209, Int.ofNat 163971,
    Int.ofNat 62983, Int.negSucc 3407, Int.ofNat 51204, Int.negSucc 6462, Int.negSucc 47345, Int.negSucc 12395, Int.ofNat 12350, Int.ofNat 6979,
    Int.ofNat 1877, Int.ofNat 1137, Int.negSucc 382, Int.negSucc 731, Int.negSucc 163, Int.negSucc 103, Int.negSucc 69, Int.ofNat 9,
    Int.negSucc 8, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 79614282425, Int.ofNat 205358438036, Int.negSucc 349127063242, Int.ofNat 569401910293, Int.negSucc 771111710155, Int.ofNat 824739741305, Int.negSucc 674842443554, Int.ofNat 396664951150,
    Int.negSucc 133132181440, Int.negSucc 18634284929, Int.ofNat 57852580137, Int.negSucc 40755014592, Int.ofNat 17216405248, Int.negSucc 4816482892, Int.ofNat 939742456, Int.negSucc 112464626,
    Int.ofNat 7906915, Int.negSucc 29749759, Int.ofNat 30797191, Int.negSucc 25397493, Int.ofNat 16321222, Int.negSucc 13933362, Int.negSucc 14514357, Int.ofNat 22002389,
    Int.negSucc 22392401, Int.ofNat 27594051, Int.negSucc 7175003, Int.negSucc 7867592, Int.ofNat 23807875, Int.negSucc 23880807, Int.ofNat 6629916, Int.ofNat 484075,
    Int.negSucc 19102214, Int.ofNat 27122134, Int.negSucc 1694570, Int.negSucc 20761212, Int.ofNat 20285016, Int.ofNat 1482040, Int.negSucc 20435472, Int.ofNat 7819242,
    Int.ofNat 11654928, Int.negSucc 6918962, Int.negSucc 4412521, Int.ofNat 3415103, Int.ofNat 1112719, Int.negSucc 1130690, Int.negSucc 170012, Int.ofNat 215965,
    Int.ofNat 5730, Int.ofNat 30804, Int.ofNat 28796, Int.negSucc 36890, Int.negSucc 33674, Int.ofNat 255, Int.ofNat 12811, Int.ofNat 5942,
    Int.ofNat 73, Int.ofNat 449, Int.negSucc 343, Int.negSucc 808, Int.negSucc 8, Int.negSucc 62, Int.negSucc 74, Int.ofNat 32,
    Int.negSucc 14, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 596232036254, Int.negSucc 1184616685553, Int.ofNat 1106029311662, Int.negSucc 856302048895, Int.ofNat 419413039553, Int.ofNat 75279299023, Int.negSucc 431155104087, Int.ofNat 532113270270,
    Int.negSucc 418404444860, Int.ofNat 228488022139, Int.negSucc 81075011292, Int.ofNat 11777834887, Int.ofNat 4985403446, Int.negSucc 3662950530, Int.ofNat 1147713293, Int.negSucc 229583700,
    Int.ofNat 16004592, Int.negSucc 4851181, Int.ofNat 21246884, Int.negSucc 31147696, Int.ofNat 21193659, Int.negSucc 27876476, Int.ofNat 11847712, Int.ofNat 9852490,
    Int.negSucc 14233061, Int.ofNat 29262474, Int.negSucc 23028910, Int.ofNat 10368704, Int.ofNat 9000855, Int.negSucc 26539638, Int.ofNat 16989888, Int.negSucc 10369803,
    Int.negSucc 3832475, Int.ofNat 26578632, Int.negSucc 19716818, Int.negSucc 5856393, Int.ofNat 23060443, Int.negSucc 14858646, Int.negSucc 12681940, Int.ofNat 17712573,
    Int.ofNat 3506329, Int.negSucc 10907219, Int.ofNat 168675, Int.ofNat 4545348, Int.negSucc 659457, Int.negSucc 1381542, Int.ofNat 339212, Int.ofNat 288662,
    Int.negSucc 104362, Int.ofNat 6670, Int.ofNat 47399, Int.negSucc 48195, Int.negSucc 40506, Int.ofNat 21017, Int.ofNat 16012, Int.negSucc 4110,
    Int.ofNat 1680, Int.ofNat 1332, Int.negSucc 2118, Int.ofNat 82, Int.ofNat 81, Int.negSucc 271, Int.ofNat 100, Int.negSucc 24,
    Int.negSucc 8, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 165177253554, Int.negSucc 353924165133, Int.ofNat 428870493192, Int.negSucc 543995352236, Int.ofNat 641895137995, Int.negSucc 642884773287, Int.ofNat 514139945037, Int.negSucc 306576381030,
    Int.ofNat 114698740337, Int.negSucc 2228936512, Int.negSucc 31198510355, Int.ofNat 24072153859, Int.negSucc 10493965817, Int.ofNat 3033363378, Int.negSucc 627412918, Int.ofNat 93107083,
    Int.negSucc 22321798, Int.ofNat 11892053, Int.negSucc 3988185, Int.negSucc 19303140, Int.ofNat 20697820, Int.negSucc 27320076, Int.ofNat 31079064, Int.negSucc 10490632,
    Int.ofNat 2059432, Int.ofNat 17573834, Int.negSucc 26686701, Int.ofNat 24101956, Int.negSucc 13955624, Int.negSucc 14171096, Int.ofNat 21402235, Int.negSucc 18687785,
    Int.ofNat 12886399, Int.ofNat 12732925, Int.negSucc 26431132, Int.ofNat 13932867, Int.ofNat 10673700, Int.negSucc 25084059, Int.ofNat 5618122, Int.ofNat 18570509,
    Int.negSucc 9546077, Int.negSucc 8482151, Int.ofNat 6416769, Int.ofNat 2454933, Int.negSucc 2863448, Int.negSucc 302146, Int.ofNat 918236, Int.negSucc 144393,
    Int.negSucc 179119, Int.ofNat 162531, Int.negSucc 2093, Int.negSucc 105005, Int.ofNat 10379, Int.ofNat 36255, Int.negSucc 5914, Int.negSucc 1223,
    Int.ofNat 4955, Int.negSucc 2656, Int.negSucc 957, Int.ofNat 666, Int.negSucc 451, Int.ofNat 2, Int.ofNat 76, Int.negSucc 59,
    Int.ofNat 21, Int.negSucc 3, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 114027509088, Int.negSucc 228353034900, Int.ofNat 215383029655, Int.negSucc 173456763899, Int.ofNat 121160422735, Int.negSucc 97543318221, Int.ofNat 114908470167, Int.negSucc 143331264862,
    Int.ofNat 145523253107, Int.negSucc 113741701979, Int.ofNat 68441264131, Int.negSucc 31871784249, Int.ofNat 11489446898, Int.negSucc 3159957254, Int.ofNat 608704232, Int.negSucc 62428343,
    Int.negSucc 23461325, Int.ofNat 26827712, Int.negSucc 25677314, Int.ofNat 7465862, Int.ofNat 6923790, Int.negSucc 13626706, Int.ofNat 32590221, Int.negSucc 25418534,
    Int.ofNat 20544719, Int.negSucc 5118528, Int.negSucc 14937236, Int.ofNat 22503351, Int.negSucc 29655934, Int.ofNat 10073428, Int.ofNat 10802314, Int.negSucc 17785447,
    Int.ofNat 24438770, Int.negSucc 8061876, Int.negSucc 16861076, Int.ofNat 23008079, Int.negSucc 9796453, Int.negSucc 15942875, Int.ofNat 20866001, Int.ofNat 4027259,
    Int.negSucc 15628712, Int.ofNat 1791797, Int.ofNat 7155678, Int.negSucc 2340917, Int.negSucc 2088412, Int.ofNat 1275247, Int.ofNat 228613, Int.negSucc 443725,
    Int.ofNat 181464, Int.ofNat 111560, Int.negSucc 150881, Int.negSucc 27389, Int.ofNat 52137, Int.ofNat 492, Int.negSucc 4689, Int.ofNat 6523,
    Int.negSucc 1529, Int.negSucc 1992, Int.ofNat 619, Int.negSucc 273, Int.negSucc 163, Int.ofNat 105, Int.negSucc 41, Int.ofNat 0,
    Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 549418302697, Int.ofNat 1075263609613, Int.negSucc 946028959776, Int.ofNat 624813579488, Int.negSucc 151324145119, Int.negSucc 286839778747, Int.ofNat 500084134117, Int.negSucc 450335735670,
    Int.ofNat 257208284049, Int.negSucc 75425778726, Int.negSucc 17583370327, Int.ofNat 34302733266, Int.negSucc 20757565481, Int.ofNat 7599473485, Int.negSucc 1858705395, Int.ofNat 320976797,
    Int.negSucc 46730501, Int.ofNat 22601696, Int.negSucc 33781219, Int.ofNat 31015250, Int.negSucc 12377266, Int.ofNat 9726314, Int.ofNat 14002460, Int.negSucc 24078419,
    Int.ofNat 26425773, Int.negSucc 25139079, Int.ofNat 5536902, Int.ofNat 6642982, Int.negSucc 25240116, Int.ofNat 26835543, Int.negSucc 7473869, Int.negSucc 4326398,
    Int.ofNat 21107930, Int.negSucc 23909899, Int.ofNat 1415937, Int.ofNat 17746876, Int.negSucc 20628324, Int.ofNat 1572920, Int.ofNat 19555937, Int.negSucc 10248205,
    Int.negSucc 9790553, Int.ofNat 8271181, Int.ofNat 2702004, Int.negSucc 3883913, Int.negSucc 90770, Int.ofNat 1148891, Int.negSucc 303716, Int.negSucc 126811,
    Int.ofNat 197639, Int.negSucc 62701, Int.negSucc 93527, Int.ofNat 25309, Int.ofNat 27351, Int.negSucc 1247, Int.negSucc 1007, Int.ofNat 2133,
    Int.negSucc 1097, Int.negSucc 1300, Int.ofNat 374, Int.negSucc 115, Int.negSucc 146, Int.ofNat 101, Int.negSucc 39, Int.ofNat 2,
    Int.ofNat 6, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p4 : List (List Int) := [
  [
    Int.negSucc 251675915403, Int.ofNat 539260449652, Int.negSucc 639770752570, Int.ofNat 762676760136, Int.negSucc 817108927601, Int.ofNat 718122060805, Int.negSucc 470747295780, Int.ofNat 181648209553,
    Int.ofNat 25614714975, Int.negSucc 102818182100, Int.ofNat 87845358596, Int.negSucc 46036140815, Int.ofNat 16317214687, Int.negSucc 3962776129, Int.ofNat 663342316, Int.negSucc 64593691,
    Int.negSucc 5049668, Int.ofNat 7268477, Int.negSucc 16049317, Int.ofNat 36247404, Int.negSucc 25937014, Int.ofNat 26411091, Int.negSucc 13948430, Int.negSucc 7307205,
    Int.ofNat 17131659, Int.negSucc 30520075, Int.ofNat 22622854, Int.negSucc 12563518, Int.negSucc 5879895, Int.ofNat 27204539, Int.negSucc 21299046, Int.ofNat 11487979,
    Int.ofNat 4893189, Int.negSucc 25350236, Int.ofNat 20301317, Int.ofNat 2035492, Int.negSucc 21713959, Int.ofNat 18285533, Int.ofNat 9255834, Int.negSucc 19150740,
    Int.negSucc 21748, Int.ofNat 10914983, Int.negSucc 2420636, Int.negSucc 4126546, Int.ofNat 1702651, Int.ofNat 1014856, Int.negSucc 725373, Int.negSucc 61221,
    Int.ofNat 259588, Int.negSucc 99947, Int.negSucc 108401, Int.ofNat 62379, Int.ofNat 36689, Int.negSucc 24067, Int.ofNat 627, Int.ofNat 8244,
    Int.negSucc 5760, Int.negSucc 489, Int.ofNat 1667, Int.negSucc 1063, Int.ofNat 164, Int.ofNat 165, Int.negSucc 157, Int.ofNat 70,
    Int.negSucc 14, Int.negSucc 4, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 455661812919, Int.negSucc 898803395615, Int.ofNat 804252670565, Int.negSucc 530283833042, Int.ofNat 80070447474, Int.ofNat 389996278034, Int.negSucc 673914520732, Int.ofNat 677201855940,
    Int.negSucc 477309994114, Int.ofNat 236653271080, Int.negSucc 72412296937, Int.ofNat 3851843769, Int.ofNat 8619549955, Int.negSucc 4787186218, Int.ofNat 1419201710, Int.negSucc 296782701,
    Int.ofNat 54008538, Int.negSucc 10152482, Int.ofNat 13069339, Int.ofNat 12571156, Int.negSucc 24549718, Int.ofNat 28530559, Int.negSucc 34351716, Int.ofNat 18718870,
    Int.negSucc 6364961, Int.negSucc 16417741, Int.ofNat 26974502, Int.negSucc 26373312, Int.ofNat 20389625, Int.ofNat 7724958, Int.negSucc 22497469, Int.ofNat 22779705,
    Int.negSucc 16407372, Int.negSucc 7900875, Int.ofNat 25287408, Int.negSucc 20337688, Int.negSucc 3321771, Int.ofNat 26347605, Int.negSucc 13992957, Int.negSucc 15496761,
    Int.ofNat 15091182, Int.ofNat 4667466, Int.negSucc 8875541, Int.ofNat 141664, Int.ofNat 3528196, Int.negSucc 1013926, Int.negSucc 914003, Int.ofNat 713113,
    Int.ofNat 71354, Int.negSucc 352998, Int.ofNat 70746, Int.ofNat 118084, Int.negSucc 53452, Int.negSucc 11726, Int.ofNat 24176, Int.negSucc 9324,
    Int.negSucc 3911, Int.ofNat 4369, Int.negSucc 1673, Int.negSucc 255, Int.ofNat 572, Int.negSucc 308, Int.ofNat 70, Int.ofNat 18,
    Int.negSucc 26, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 113500700573, Int.negSucc 256669809099, Int.ofNat 355077731833, Int.negSucc 511742049109, Int.ofNat 647055328048, Int.negSucc 651393871927, Int.ofNat 487826050648, Int.negSucc 236490141641,
    Int.ofNat 25019060769, Int.ofNat 74823760627, Int.negSucc 79571147106, Int.ofNat 46828164981, Int.negSucc 18512313179, Int.ofNat 5098784130, Int.negSucc 964785633, Int.ofNat 95011992,
    Int.ofNat 36352920, Int.negSucc 30812427, Int.ofNat 32201010, Int.negSucc 24651589, Int.ofNat 2876184, Int.ofNat 7727735, Int.negSucc 28420418, Int.ofNat 31151791,
    Int.negSucc 30360134, Int.ofNat 15412413, Int.ofNat 8198861, Int.negSucc 19341988, Int.ofNat 32644468, Int.negSucc 21697736, Int.negSucc 2228770, Int.ofNat 15967644,
    Int.negSucc 26467441, Int.ofNat 16561357, Int.ofNat 6722025, Int.negSucc 21988545, Int.ofNat 21075824, Int.ofNat 4828632, Int.negSucc 25370187, Int.ofNat 8277286,
    Int.ofNat 14516068, Int.negSucc 9682923, Int.negSucc 4431004, Int.ofNat 5757642, Int.negSucc 17452, Int.negSucc 2237422, Int.ofNat 899520, Int.ofNat 543625,
    Int.negSucc 620326, Int.negSucc 25231, Int.ofNat 244428, Int.negSucc 63391, Int.negSucc 47336, Int.ofNat 43658, Int.negSucc 5811, Int.negSucc 12310,
    Int.ofNat 7284, Int.negSucc 685, Int.negSucc 1802, Int.ofNat 1227, Int.negSucc 289, Int.negSucc 125, Int.ofNat 151, Int.negSucc 73,
    Int.ofNat 17, Int.ofNat 2, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 56557576563, Int.negSucc 105285266407, Int.ofNat 77965442334, Int.negSucc 36501907379, Int.ofNat 12307612798, Int.negSucc 37606150091, Int.ofNat 103775123586, Int.negSucc 162302264941,
    Int.ofNat 171479304824, Int.negSucc 132155216132, Int.ofNat 76531346278, Int.negSucc 33510627156, Int.ofNat 11037085364, Int.negSucc 2680510240, Int.ofNat 458109651, Int.negSucc 42334120,
    Int.ofNat 10347689, Int.negSucc 20506307, Int.ofNat 26090724, Int.negSucc 38492172, Int.ofNat 28461031, Int.negSucc 23725424, Int.ofNat 3366375, Int.ofNat 14233103,
    Int.negSucc 25949732, Int.ofNat 34719133, Int.negSucc 19034882, Int.ofNat 5528502, Int.ofNat 15398804, Int.negSucc 30796624, Int.ofNat 19737216, Int.negSucc 5485590,
    Int.negSucc 13770068, Int.ofNat 24981768, Int.negSucc 12684327, Int.negSucc 4729515, Int.ofNat 18674850, Int.negSucc 16087823, Int.negSucc 7417988, Int.ofNat 17575199,
    Int.negSucc 2210119, Int.negSucc 9262294, Int.ofNat 4307240, Int.ofNat 2470013, Int.negSucc 2676035, Int.ofNat 238136, Int.ofNat 1000670, Int.negSucc 593466,
    Int.negSucc 210907, Int.ofNat 298566, Int.negSucc 22506, Int.negSucc 74099, Int.ofNat 42849, Int.ofNat 2714, Int.negSucc 15469, Int.ofNat 5665,
    Int.ofNat 924, Int.negSucc 2154, Int.ofNat 882, Int.ofNat 28, Int.negSucc 228, Int.ofNat 129, Int.negSucc 29, Int.negSucc 8,
    Int.ofNat 11, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 152564858539, Int.ofNat 291171380117, Int.negSucc 231062262449, Int.ofNat 103461849890, Int.ofNat 62840430231, Int.negSucc 191576113692, Int.ofNat 222002134351, Int.negSucc 160565795465,
    Int.ofNat 67341505537, Int.ofNat 111186661, Int.negSucc 24158046867, Int.ofNat 20386033036, Int.negSucc 9987481865, Int.ofNat 3287304168, Int.negSucc 767728222, Int.ofNat 143679092,
    Int.negSucc 34921894, Int.ofNat 9383020, Int.negSucc 4652989, Int.negSucc 18856940, Int.ofNat 26358568, Int.negSucc 32343682, Int.ofNat 31589691, Int.negSucc 13616185,
    Int.ofNat 857673, Int.ofNat 22755968, Int.negSucc 29598621, Int.ofNat 24662667, Int.negSucc 13107616, Int.negSucc 14704082, Int.ofNat 25298297, Int.negSucc 21175596,
    Int.ofNat 7730653, Int.ofNat 16389391, Int.negSucc 22593906, Int.ofNat 8699286, Int.ofNat 8597638, Int.negSucc 17609985, Int.ofNat 5917397, Int.ofNat 10837499,
    Int.negSucc 8402915, Int.negSucc 2936868, Int.ofNat 4667492, Int.negSucc 348857, Int.negSucc 1348322, Int.ofNat 690944, Int.ofNat 55730, Int.negSucc 329131,
    Int.ofNat 108184, Int.ofNat 75894, Int.negSucc 37721, Int.ofNat 715, Int.ofNat 6315, Int.negSucc 2948, Int.negSucc 1344, Int.ofNat 94,
    Int.ofNat 407, Int.negSucc 336, Int.ofNat 10, Int.ofNat 112, Int.negSucc 82, Int.ofNat 26, Int.ofNat 1, Int.negSucc 7,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 386262623879, Int.ofNat 775397370022, Int.negSucc 745458548326, Int.ofNat 611105225937, Int.negSucc 354415494987, Int.ofNat 51337958678, Int.ofNat 177921225878, Int.negSucc 259904493891,
    Int.ofNat 213855636780, Int.negSucc 117778667280, Int.ofNat 40374417400, Int.negSucc 3958811645, Int.negSucc 4151409228, Int.ofNat 2628208091, Int.negSucc 829220526, Int.ofNat 188686265,
    Int.negSucc 56544875, Int.ofNat 28174112, Int.negSucc 31747333, Int.ofNat 19140582, Int.ofNat 2342789, Int.negSucc 12750451, Int.ofNat 32824078, Int.negSucc 32665445,
    Int.ofNat 28246083, Int.negSucc 10439081, Int.negSucc 14809901, Int.ofNat 26203030, Int.negSucc 34190757, Int.ofNat 17408795, Int.ofNat 10199691, Int.negSucc 24472866,
    Int.ofNat 28187149, Int.negSucc 8856550, Int.negSucc 19432775, Int.ofNat 26269225, Int.negSucc 8194703, Int.negSucc 16956825, Int.ofNat 19049617, Int.ofNat 3154548,
    Int.negSucc 13854882, Int.ofNat 2710692, Int.ofNat 6010739, Int.negSucc 2684256, Int.negSucc 1587554, Int.ofNat 1366974, Int.ofNat 114488, Int.negSucc 545443,
    Int.ofNat 126258, Int.ofNat 184771, Int.negSucc 91736, Int.negSucc 36133, Int.ofNat 45659, Int.negSucc 8044, Int.negSucc 13183, Int.ofNat 9100,
    Int.negSucc 809, Int.negSucc 2385, Int.ofNat 1679, Int.negSucc 388, Int.negSucc 193, Int.ofNat 226, Int.negSucc 108, Int.ofNat 24,
    Int.ofNat 5, Int.negSucc 8, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 228467650853, Int.negSucc 419860120791, Int.ofNat 262591950320, Int.ofNat 66194512178, Int.negSucc 484017405425, Int.ofNat 783878770671, Int.negSucc 804642866340, Int.ofNat 572203425872,
    Int.negSucc 261172714897, Int.ofNat 37035740850, Int.ofNat 50987345368, Int.negSucc 50501278484, Int.ofNat 25648892211, Int.negSucc 8492290260, Int.ofNat 1927418941, Int.negSucc 298309082,
    Int.ofNat 6569751, Int.ofNat 25438138, Int.negSucc 28278446, Int.ofNat 43605959, Int.negSucc 32312733, Int.ofNat 23873602, Int.negSucc 2928903, Int.negSucc 19131139,
    Int.ofNat 32880340, Int.negSucc 40764223, Int.ofNat 23822935, Int.negSucc 3413874, Int.negSucc 22500486, Int.ofNat 40385277, Int.negSucc 27368976, Int.ofNat 2626088,
    Int.ofNat 24091143, Int.negSucc 36439336, Int.ofNat 16740648, Int.ofNat 17837932, Int.negSucc 34524587, Int.ofNat 11996599, Int.ofNat 22943218, Int.negSucc 21319734,
    Int.negSucc 6614655, Int.ofNat 14954364, Int.negSucc 1363861, Int.negSucc 6554312, Int.ofNat 2618283, Int.ofNat 1803404, Int.negSucc 1667740, Int.negSucc 147267,
    Int.ofNat 705332, Int.negSucc 172723, Int.negSucc 188849, Int.ofNat 130956, Int.ofNat 9244, Int.negSucc 48625, Int.ofNat 19109, Int.ofNat 5610,
    Int.negSucc 8691, Int.ofNat 3094, Int.ofNat 657, Int.negSucc 1208, Int.ofNat 567, Int.negSucc 62, Int.negSucc 90, Int.ofNat 72,
    Int.negSucc 29, Int.ofNat 5, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 416238200723, Int.negSucc 851222324904, Int.ofNat 871129227666, Int.negSucc 807046508685, Int.ofNat 591760995323, Int.negSucc 249372378688, Int.negSucc 96670530185, Int.ofNat 308033091788,
    Int.negSucc 335243376421, Int.ofNat 239097503322, Int.negSucc 120527506623, Int.ofNat 41943877709, Int.negSucc 8931753976, Int.ofNat 603099313, Int.ofNat 278259558, Int.negSucc 143418046,
    Int.ofNat 56117430, Int.negSucc 14778091, Int.ofNat 11125535, Int.ofNat 12268020, Int.negSucc 30839681, Int.ofNat 38786340, Int.negSucc 42548500, Int.ofNat 27346918,
    Int.negSucc 8626772, Int.negSucc 20558065, Int.ofNat 38152352, Int.negSucc 39143900, Int.ofNat 26789295, Int.ofNat 7546605, Int.negSucc 34444254, Int.ofNat 38707718,
    Int.negSucc 20876279, Int.negSucc 14413605, Int.ofNat 39054484, Int.negSucc 30160145, Int.negSucc 9687935, Int.ofNat 39272762, Int.negSucc 17671134, Int.negSucc 21618689,
    Int.ofNat 21712988, Int.ofNat 4488200, Int.negSucc 13201874, Int.ofNat 2483505, Int.ofNat 5060672, Int.negSucc 2904986, Int.negSucc 1060147, Int.ofNat 1549615,
    Int.negSucc 134976, Int.negSucc 513451, Int.ofNat 243083, Int.ofNat 76945, Int.negSucc 115142, Int.ofNat 25746, Int.ofNat 24131, Int.negSucc 20011,
    Int.ofNat 3298, Int.ofNat 3966, Int.negSucc 3221, Int.ofNat 884, Int.ofNat 272, Int.negSucc 392, Int.ofNat 198, Int.negSucc 48,
    Int.negSucc 7, Int.ofNat 14, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc5_p5 : List (List Int) := [
  [
    Int.negSucc 205696109801, Int.ofNat 378733195661, Int.negSucc 233905004002, Int.negSucc 80688379157, Int.ofNat 495734143139, Int.negSucc 812976342794, Int.ofNat 862861928059, Int.negSucc 650692079179,
    Int.ofNat 337269411700, Int.negSucc 92201764926, Int.negSucc 20706260307, Int.ofNat 37963075787, Int.negSucc 21792545181, Int.ofNat 7619870664, Int.negSucc 1774203705, Int.ofNat 264566374,
    Int.ofNat 17632980, Int.negSucc 40832793, Int.ofNat 38866896, Int.negSucc 39771277, Int.ofNat 20872691, Int.negSucc 3378429, Int.negSucc 20911117, Int.ofNat 36102398,
    Int.negSucc 43200644, Int.ofNat 34206128, Int.negSucc 7685199, Int.negSucc 16754177, Int.ofNat 39834726, Int.negSucc 41525393, Int.ofNat 16563742, Int.ofNat 15304409,
    Int.negSucc 38877744, Int.ofNat 35178337, Int.negSucc 4343838, Int.negSucc 31967271, Int.ofNat 40071278, Int.negSucc 1831276, Int.negSucc 35775187, Int.ofNat 21079120,
    Int.ofNat 14832549, Int.negSucc 18888432, Int.negSucc 633479, Int.ofNat 9584233, Int.negSucc 3349798, Int.negSucc 2961623, Int.ofNat 2497059, Int.ofNat 273567,
    Int.negSucc 1031588, Int.ofNat 289417, Int.ofNat 242341, Int.negSucc 195643, Int.ofNat 2641, Int.ofNat 60132, Int.negSucc 28432, Int.negSucc 4215,
    Int.ofNat 10339, Int.negSucc 4294, Int.negSucc 422, Int.ofNat 1363, Int.negSucc 709, Int.ofNat 110, Int.ofNat 92, Int.negSucc 83,
    Int.ofNat 36, Int.negSucc 7, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 333275955867, Int.ofNat 687339113291, Int.negSucc 723765382713, Int.ofNat 707360144157, Int.negSucc 567915595632, Int.ofNat 300509813787, Int.ofNat 4599572904, Int.negSucc 219775864298,
    Int.ofNat 278784983519, Int.negSucc 216294250384, Int.ofNat 117686830017, Int.negSucc 45237466690, Int.ofNat 11656551651, Int.negSucc 1717832352, Int.ofNat 16393412, Int.ofNat 85191189,
    Int.negSucc 36050069, Int.ofNat 94654, Int.ofNat 7194172, Int.negSucc 26646056, Int.ofNat 37557777, Int.negSucc 39894085, Int.ofNat 31918416, Int.negSucc 13675380,
    Int.negSucc 7903817, Int.ofNat 32090748, Int.negSucc 39135439, Int.ofNat 32681170, Int.negSucc 11611490, Int.negSucc 20173628, Int.ofNat 38116395, Int.negSucc 34032547,
    Int.ofNat 8170413, Int.ofNat 23912564, Int.negSucc 38111290, Int.ofNat 22465648, Int.ofNat 17774975, Int.negSucc 39956187, Int.ofNat 11426247, Int.ofNat 25339146,
    Int.negSucc 20153442, Int.negSucc 6505363, Int.ofNat 13739561, Int.negSucc 2306393, Int.negSucc 5574692, Int.ofNat 3181418, Int.ofNat 1134514, Int.negSucc 1670444,
    Int.ofNat 210738, Int.ofNat 513937, Int.negSucc 277837, Int.negSucc 58668, Int.ofNat 114519, Int.negSucc 32284, Int.negSucc 20318, Int.ofNat 19688,
    Int.negSucc 4210, Int.negSucc 3337, Int.ofNat 3081, Int.negSucc 956, Int.negSucc 194, Int.ofNat 359, Int.negSucc 193, Int.ofNat 51,
    Int.ofNat 4, Int.negSucc 13, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 148149446679, Int.negSucc 274344026903, Int.ofNat 172873866465, Int.ofNat 54867425286, Int.negSucc 364492291754, Int.ofNat 612689382643, Int.negSucc 668105807351, Int.ofNat 523186672699,
    Int.negSucc 290073315143, Int.ofNat 97301039266, Int.negSucc 372583122, Int.negSucc 21751685581, Int.ofNat 14246366269, Int.negSucc 5234239234, Int.ofNat 1247300284, Int.negSucc 181822739,
    Int.negSucc 22065088, Int.ofNat 35374886, Int.negSucc 30503342, Int.ofNat 24496695, Int.negSucc 8261690, Int.negSucc 8640080, Int.ofNat 25596870, Int.negSucc 33099268,
    Int.ofNat 34041534, Int.negSucc 19706176, Int.negSucc 2747128, Int.ofNat 21914741, Int.negSucc 35437846, Int.ofNat 29103696, Int.negSucc 6175161, Int.negSucc 19889500,
    Int.ofNat 33994641, Int.negSucc 23729315, Int.negSucc 2828214, Int.ofNat 29304051, Int.negSucc 30825902, Int.negSucc 3376229, Int.ofNat 31074479, Int.negSucc 15227133,
    Int.negSucc 13771907, Int.ofNat 15584026, Int.ofNat 833946, Int.negSucc 8292567, Int.ofNat 2935923, Int.ofNat 2533225, Int.negSucc 2167808, Int.negSucc 162298,
    Int.ofNat 859262, Int.negSucc 275281, Int.negSucc 184039, Int.ofNat 163549, Int.negSucc 9588, Int.negSucc 46389, Int.ofNat 23821, Int.ofNat 2352,
    Int.negSucc 7998, Int.ofNat 3527, Int.ofNat 227, Int.negSucc 1050, Int.ofNat 565, Int.negSucc 94, Int.negSucc 70, Int.ofNat 66,
    Int.negSucc 28, Int.ofNat 6, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 240264608518, Int.negSucc 496790077434, Int.ofNat 527671138858, Int.negSucc 524208886319, Int.ofNat 432898104988, Int.negSucc 244846007718, Int.ofNat 21838682026, Int.ofNat 142269259608,
    Int.negSucc 194501326227, Int.ofNat 155669800430, Int.negSucc 86645186274, Int.ofNat 34106481517, Int.negSucc 9099390633, Int.ofNat 1452903541, Int.negSucc 60461487, Int.negSucc 50789708,
    Int.ofNat 18649776, Int.ofNat 6334287, Int.negSucc 12467190, Int.ofNat 23510037, Int.negSucc 28729732, Int.ofNat 27431707, Int.negSucc 17551233, Int.ofNat 3981892,
    Int.ofNat 12207687, Int.negSucc 26418998, Int.ofNat 27515315, Int.negSucc 19835714, Int.ofNat 1985198, Int.ofNat 18696605, Int.negSucc 28081837, Int.ofNat 21741008,
    Int.negSucc 655003, Int.negSucc 20146754, Int.ofNat 26276268, Int.negSucc 12898832, Int.negSucc 15434238, Int.ofNat 28216322, Int.negSucc 5927593, Int.negSucc 18863178,
    Int.ofNat 13859901, Int.ofNat 4968164, Int.negSucc 9977324, Int.ofNat 1694887, Int.ofNat 4066077, Int.negSucc 2337727, Int.negSucc 774778, Int.ofNat 1205978,
    Int.negSucc 177822, Int.negSucc 360146, Int.ofNat 202346, Int.ofNat 37378, Int.negSucc 81099, Int.ofNat 23726, Int.ofNat 14193, Int.negSucc 14123,
    Int.ofNat 3064, Int.ofNat 2422, Int.negSucc 2254, Int.ofNat 699, Int.ofNat 148, Int.negSucc 271, Int.ofNat 146, Int.negSucc 39,
    Int.negSucc 3, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 113196398842, Int.ofNat 212644334610, Int.negSucc 145059753429, Int.negSucc 13003529030, Int.ofNat 234829599387, Int.negSucc 420933736726, Int.ofNat 474602996193, Int.negSucc 383353371462,
    Int.ofNat 221868851272, Int.negSucc 82104189573, Int.ofNat 7787730479, Int.ofNat 12306499811, Int.negSucc 9191558024, Int.ofNat 3531149852, Int.negSucc 862266595, Int.ofNat 127743785,
    Int.ofNat 13862406, Int.negSucc 22614977, Int.ofNat 17398845, Int.negSucc 11713766, Int.ofNat 1589707, Int.ofNat 9890171, Int.negSucc 18620613, Int.ofNat 21513417,
    Int.negSucc 20004891, Int.ofNat 8787532, Int.ofNat 5133129, Int.negSucc 16518985, Int.ofNat 22449849, Int.negSucc 15944993, Int.ofNat 999243, Int.ofNat 14985447,
    Int.negSucc 21449593, Int.ofNat 12588608, Int.ofNat 3961977, Int.negSucc 19077672, Int.ofNat 18222605, Int.ofNat 3775340, Int.negSucc 19593808, Int.ofNat 8755294,
    Int.ofNat 8873890, Int.negSucc 9709064, Int.negSucc 592547, Int.ofNat 5244508, Int.negSucc 1825075, Int.negSucc 1582622, Int.ofNat 1349819, Int.ofNat 100462,
    Int.negSucc 535370, Int.ofNat 166993, Int.ofNat 117301, Int.negSucc 101352, Int.ofNat 3869, Int.ofNat 30082, Int.negSucc 14666, Int.negSucc 2090,
    Int.ofNat 5333, Int.negSucc 2201, Int.negSucc 262, Int.ofNat 740, Int.negSucc 377, Int.ofNat 51, Int.ofNat 56, Int.negSucc 48,
    Int.ofNat 20, Int.negSucc 4, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 152276447051, Int.ofNat 317318216551, Int.negSucc 345632066952, Int.ofNat 358725077985, Int.negSucc 316537560515, Int.ofNat 203372533334, Int.negSucc 53457212638, Int.negSucc 68565410522,
    Int.ofNat 118689918134, Int.negSucc 103180996869, Int.ofNat 60819223446, Int.negSucc 25373759116, Int.ofNat 7339726634, Int.negSucc 1377851686, Int.ofNat 133306353, Int.ofNat 16842463,
    Int.negSucc 8201729, Int.negSucc 6193582, Int.ofNat 9698368, Int.negSucc 14339011, Int.ofNat 16707410, Int.negSucc 14637906, Int.ofNat 7764761, Int.negSucc 124068,
    Int.negSucc 9080275, Int.ofNat 15763970, Int.negSucc 15067383, Int.ofNat 9631974, Int.ofNat 1073698, Int.negSucc 11737251, Int.ofNat 15838405, Int.negSucc 11092527,
    Int.negSucc 1451476, Int.ofNat 12073940, Int.negSucc 14161404, Int.ofNat 6155848, Int.ofNat 9451450, Int.negSucc 15463708, Int.ofNat 2562004, Int.ofNat 10635388,
    Int.negSucc 7535173, Int.negSucc 2920052, Int.ofNat 5585760, Int.negSucc 846126, Int.negSucc 2306662, Int.ofNat 1265664, Int.ofNat 473867, Int.negSucc 675136,
    Int.ofNat 73369, Int.ofNat 216352, Int.negSucc 109028, Int.negSucc 30773, Int.ofNat 49472, Int.negSucc 11569, Int.negSucc 10686, Int.ofNat 9009,
    Int.negSucc 1433, Int.negSucc 1934, Int.ofNat 1570, Int.negSucc 429, Int.negSucc 147, Int.ofNat 209, Int.negSucc 107, Int.ofNat 27,
    Int.ofNat 3, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 93037964717, Int.negSucc 179240553181, Int.ofNat 139182052029, Int.negSucc 35859840077, Int.negSucc 119372084317, Int.ofNat 261768433677, Int.negSucc 320250942286, Int.ofNat 275957494455,
    Int.negSucc 172629663942, Int.ofNat 73891499236, Int.negSucc 15761479369, Int.negSucc 4023155652, Int.ofNat 4988742885, Int.negSucc 2159906388, Int.ofNat 561631592, Int.negSucc 89804514,
    Int.negSucc 4873266, Int.ofNat 11995744, Int.negSucc 7830146, Int.ofNat 4634777, Int.ofNat 352156, Int.negSucc 6557972, Int.ofNat 10187591, Int.negSucc 11026286,
    Int.ofNat 9572609, Int.negSucc 3269884, Int.negSucc 3716898, Int.ofNat 9158857, Int.negSucc 11266333, Int.ofNat 7275551, Int.ofNat 371695, Int.negSucc 8315583,
    Int.ofNat 10716416, Int.negSucc 5525552, Int.negSucc 2542073, Int.ofNat 9728330, Int.negSucc 8761332, Int.negSucc 2410574, Int.ofNat 9770334, Int.negSucc 4092775,
    Int.negSucc 4596810, Int.ofNat 4785825, Int.ofNat 483813, Int.negSucc 2652965, Int.ofNat 805005, Int.ofNat 864908, Int.negSucc 651709, Int.negSucc 106922,
    Int.ofNat 285158, Int.negSucc 65008, Int.negSucc 77450, Int.ofNat 53149, Int.ofNat 4601, Int.negSucc 19971, Int.ofNat 7874, Int.ofNat 2492,
    Int.negSucc 3789, Int.ofNat 1372, Int.ofNat 293, Int.negSucc 559, Int.ofNat 274, Int.negSucc 37, Int.negSucc 40, Int.ofNat 35,
    Int.negSucc 15, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 78080094153, Int.negSucc 166067264849, Int.ofNat 193417397740, Int.negSucc 224239447808, Int.ofNat 229344371037, Int.negSucc 184401609700, Int.ofNat 97309146593, Int.negSucc 7482410538,
    Int.negSucc 46425867627, Int.ofNat 55483970739, Int.negSucc 38360922935, Int.ofNat 18223883343, Int.negSucc 6095673677, Int.ofNat 1415770759, Int.negSucc 218891842, Int.ofNat 13343291,
    Int.ofNat 2443306, Int.ofNat 3849410, Int.negSucc 5549577, Int.ofNat 6885310, Int.negSucc 7948722, Int.ofNat 6539949, Int.negSucc 2886211, Int.negSucc 628869,
    Int.ofNat 4855389, Int.negSucc 7593664, Int.ofNat 6844056, Int.negSucc 3983387, Int.negSucc 1124541, Int.ofNat 5714480, Int.negSucc 7319282, Int.ofNat 4811079,
    Int.ofNat 1210482, Int.negSucc 5637603, Int.ofNat 6279239, Int.negSucc 2566095, Int.negSucc 4507052, Int.ofNat 6890221, Int.negSucc 916317, Int.negSucc 4913553,
    Int.ofNat 3271664, Int.ofNat 1557285, Int.negSucc 2528149, Int.ofNat 194101, Int.ofNat 1147542, Int.negSucc 506175, Int.negSucc 316250, Int.ofNat 321222,
    Int.ofNat 12147, Int.negSucc 130576, Int.ofNat 45968, Int.ofNat 30541, Int.negSucc 30681, Int.ofNat 3475, Int.ofNat 9144, Int.negSucc 6185,
    Int.ofNat 526, Int.ofNat 1657, Int.negSucc 1208, Int.ofNat 309, Int.ofNat 125, Int.negSucc 167, Int.ofNat 87, Int.negSucc 23,
    Int.negSucc 2, Int.ofNat 6, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p6 : List (List Int) := [
  [
    Int.negSucc 71761815207, Int.ofNat 142410112195, Int.negSucc 126137907326, Int.ofNat 71727085185, Int.ofNat 22461992583, Int.negSucc 123078796873, Int.ofNat 183097940300, Int.negSucc 179014448347,
    Int.ofNat 127202216304, Int.negSucc 65514053079, Int.ofNat 22419531390, Int.negSucc 3275857045, Int.negSucc 1213677267, Int.ofNat 911303540, Int.negSucc 283670807, Int.ofNat 52625968,
    Int.ofNat 157851, Int.negSucc 5629663, Int.ofNat 2877774, Int.negSucc 1445603, Int.negSucc 485763, Int.ofNat 3347709, Int.negSucc 4663016, Int.ofNat 4717058,
    Int.negSucc 3952215, Int.ofNat 1054561, Int.ofNat 1937373, Int.negSucc 4154858, Int.ofNat 4784150, Int.negSucc 2914557, Int.negSucc 305216, Int.ofNat 3748674,
    Int.negSucc 4467910, Int.ofNat 2125649, Int.ofNat 1089386, Int.negSucc 4054584, Int.ofNat 3538993, Int.ofNat 1105371, Int.negSucc 4024371, Int.ofNat 1517848,
    Int.ofNat 2076998, Int.negSucc 1876658, Int.negSucc 442412, Int.ofNat 1158443, Int.negSucc 190960, Int.negSucc 482656, Int.ofNat 252678, Int.ofNat 123234,
    Int.negSucc 153363, Int.ofNat 8212, Int.ofNat 59032, Int.negSucc 29612, Int.negSucc 8505, Int.ofNat 15313, Int.negSucc 5240, Int.negSucc 2244,
    Int.ofNat 3031, Int.negSucc 1168, Int.negSucc 148, Int.ofNat 418, Int.negSucc 237, Int.ofNat 56, Int.ofNat 16, Int.negSucc 23,
    Int.ofNat 12, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 26888093508, Int.ofNat 59945512221, Int.negSucc 81079926513, Int.ofNat 115984691907, Int.negSucc 147661189862, Int.ofNat 151148567229, Int.negSucc 116663189081, Int.ofNat 60734218054,
    Int.negSucc 11798329324, Int.negSucc 13007462881, Int.ofNat 16144609894, Int.negSucc 9972297456, Int.ofNat 4057653784, Int.negSucc 1141008928, Int.ofNat 223128934, Int.negSucc 27009559,
    Int.ofNat 566827, Int.negSucc 1815305, Int.ofNat 2773272, Int.negSucc 2848311, Int.ofNat 3202692, Int.negSucc 2591903, Int.ofNat 858865, Int.ofNat 524384,
    Int.negSucc 2181003, Int.ofNat 3197500, Int.negSucc 2756236, Int.ofNat 1499278, Int.ofNat 631101, Int.negSucc 2315874, Int.ofNat 2988008, Int.negSucc 1909355,
    Int.negSucc 569126, Int.ofNat 2148724, Int.negSucc 2402866, Int.ofNat 1006001, Int.ofNat 1680314, Int.negSucc 2576914, Int.ofNat 268162, Int.ofNat 1932397,
    Int.negSucc 1088171, Int.negSucc 820097, Int.ofNat 949270, Int.ofNat 142618, Int.negSucc 565598, Int.ofNat 118656, Int.ofNat 244557, Int.negSucc 152268,
    Int.negSucc 52850, Int.ofNat 92403, Int.negSucc 20281, Int.negSucc 28457, Int.ofNat 22937, Int.negSucc 1696, Int.negSucc 7387, Int.ofNat 4971,
    Int.negSucc 600, Int.negSucc 1193, Int.ofNat 960, Int.negSucc 300, Int.negSucc 56, Int.ofNat 117, Int.negSucc 69, Int.ofNat 22,
    Int.negSucc 1, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 47934572897, Int.negSucc 97838841796, Int.ofNat 97160846086, Int.negSucc 79699828902, Int.ofNat 37487413464, Int.ofNat 19843080369, Int.negSucc 68218243152, Int.ofNat 86878589071,
    Int.negSucc 74189702251, Int.ofNat 46066235996, Int.negSucc 20699203078, Int.ofNat 6286492486, Int.negSucc 1008160485, Int.negSucc 60132295, Int.ofNat 75170588, Int.negSucc 20500736,
    Int.ofNat 886714, Int.ofNat 2362546, Int.negSucc 875751, Int.ofNat 158375, Int.ofNat 353512, Int.negSucc 1546623, Int.ofNat 1978537, Int.negSucc 1812901,
    Int.ofNat 1477860, Int.negSucc 276418, Int.negSucc 876409, Int.ofNat 1744767, Int.negSucc 1858211, Int.ofNat 1140363, Int.ofNat 68920, Int.negSucc 1475083,
    Int.ofNat 1674831, Int.negSucc 828522, Int.negSucc 296584, Int.ofNat 1384887, Int.negSucc 1276632, Int.negSucc 330094, Int.ofNat 1380690, Int.negSucc 408135,
    Int.negSucc 843847, Int.ofNat 550490, Int.ofNat 386013, Int.negSucc 474306, Int.negSucc 77601, Int.ofNat 312644, Int.negSucc 87261, Int.negSucc 127304,
    Int.ofNat 105043, Int.ofNat 6885, Int.negSucc 50221, Int.ofNat 24560, Int.ofNat 5992, Int.negSucc 12688, Int.ofNat 5473, Int.ofNat 910,
    Int.negSucc 2328, Int.ofNat 1229, Int.negSucc 140, Int.negSucc 240, Int.ofNat 200, Int.negSucc 80, Int.ofNat 10, Int.ofNat 9,
    Int.negSucc 8, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1719888888, Int.ofNat 1133826264, Int.ofNat 9979995568, Int.negSucc 35310265088, Int.ofNat 69289381436, Int.negSucc 94593262514, Int.ofNat 95743190312, Int.negSucc 72692610602,
    Int.ofNat 40016119560, Int.negSucc 13832949381, Int.ofNat 713586076, Int.ofNat 2461738702, Int.negSucc 1685299150, Int.ofNat 624442476, Int.negSucc 150557677, Int.ofNat 24174745,
    Int.negSucc 1748957, Int.ofNat 674407, Int.negSucc 1387510, Int.ofNat 1165939, Int.negSucc 1129656, Int.ofNat 954806, Int.negSucc 143746, Int.negSucc 378575,
    Int.ofNat 978737, Int.negSucc 1302019, Int.ofNat 1116269, Int.negSucc 560462, Int.negSucc 296460, Int.ofNat 867909, Int.negSucc 1209706, Int.ofNat 797486,
    Int.ofNat 132571, Int.negSucc 713676, Int.ofNat 852988, Int.negSucc 455243, Int.negSucc 418940, Int.ofNat 826784, Int.negSucc 89644, Int.negSucc 622653,
    Int.ofNat 218317, Int.ofNat 441559, Int.negSucc 289355, Int.negSucc 247931, Int.ofNat 314995, Int.ofNat 20709, Int.negSucc 204931, Int.ofNat 95677,
    Int.ofNat 55083, Int.negSucc 76744, Int.ofNat 18685, Int.ofNat 21506, Int.negSucc 20036, Int.ofNat 3985, Int.ofNat 4634, Int.negSucc 4214,
    Int.ofNat 1197, Int.ofNat 498, Int.negSucc 670, Int.ofNat 310, Int.negSucc 36, Int.negSucc 51, Int.ofNat 44, Int.negSucc 19,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 25385367682, Int.ofNat 52917683671, Int.negSucc 57704428654, Int.ofNat 59898098270, Int.negSucc 52524082191, Int.ofNat 32798422934, Int.negSucc 6751860905, Int.negSucc 14204390965,
    Int.ofNat 22376977236, Int.negSucc 19027101577, Int.ofNat 11122091860, Int.negSucc 4634332235, Int.ofNat 1350056896, Int.negSucc 260704933, Int.ofNat 29245458, Int.ofNat 230043,
    Int.negSucc 269704, Int.negSucc 795983, Int.ofNat 222101, Int.ofNat 256666, Int.negSucc 311646, Int.ofNat 763645, Int.negSucc 882590, Int.ofNat 733906,
    Int.negSucc 525917, Int.ofNat 40371, Int.ofNat 413446, Int.negSucc 794049, Int.ofNat 763913, Int.negSucc 520034, Int.ofNat 41935, Int.ofNat 535849,
    Int.negSucc 668177, Int.ofNat 409521, Int.negSucc 24579, Int.negSucc 362356, Int.ofNat 467544, Int.negSucc 23480, Int.negSucc 344714, Int.ofNat 48528,
    Int.ofNat 303672, Int.negSucc 69149, Int.negSucc 306724, Int.ofNat 210754, Int.ofNat 139901, Int.negSucc 233213, Int.ofNat 46346, Int.ofNat 108355,
    Int.negSucc 89427, Int.ofNat 890, Int.ofNat 40057, Int.negSucc 25000, Int.negSucc 378, Int.ofNat 9611, Int.negSucc 6020, Int.ofNat 690,
    Int.ofNat 1461, Int.negSucc 1190, Int.ofNat 392, Int.ofNat 52, Int.negSucc 138, Int.ofNat 85, Int.negSucc 29, Int.ofNat 2,
    Int.ofNat 4, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11323534497, Int.negSucc 22735962462, Int.ofNat 19904752930, Int.negSucc 8406052815, Int.negSucc 12807668924, Int.ofNat 36283283458, Int.negSucc 50525375156, Int.ofNat 49109916898,
    Int.negSucc 35475377175, Int.ofNat 18971677349, Int.negSucc 7073960005, Int.ofNat 1472888976, Int.ofNat 79627520, Int.negSucc 171031525, Int.ofNat 61365597, Int.negSucc 13184282,
    Int.ofNat 1586814, Int.negSucc 240443, Int.ofNat 729502, Int.negSucc 555267, Int.ofNat 388637, Int.negSucc 326402, Int.negSucc 40848, Int.ofNat 291467,
    Int.negSucc 507175, Int.ofNat 590621, Int.negSucc 526472, Int.ofNat 240098, Int.ofNat 127013, Int.negSucc 367495, Int.ofNat 546417, Int.negSucc 423795,
    Int.ofNat 62801, Int.ofNat 217880, Int.negSucc 322312, Int.ofNat 282695, Int.negSucc 28515, Int.negSucc 203269, Int.ofNat 63214, Int.ofNat 118768,
    Int.ofNat 52335, Int.negSucc 247612, Int.ofNat 66576, Int.ofNat 223880, Int.negSucc 206569, Int.negSucc 32726, Int.ofNat 156433, Int.negSucc 79969,
    Int.negSucc 32948, Int.ofNat 59681, Int.negSucc 22540, Int.negSucc 10905, Int.ofNat 15782, Int.negSucc 6061, Int.negSucc 1581, Int.ofNat 3027,
    Int.negSucc 1511, Int.ofNat 121, Int.ofNat 337, Int.negSucc 262, Int.ofNat 96, Int.negSucc 5, Int.negSucc 17, Int.ofNat 12,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9409650213, Int.negSucc 19803670201, Int.ofNat 23329578628, Int.negSucc 29394912264, Int.ofNat 35021939036, Int.negSucc 35454362446, Int.ofNat 28461270273, Int.negSucc 16811357663,
    Int.ofNat 5970701277, Int.ofNat 330451263, Int.negSucc 2100557365, Int.ofNat 1562485288, Int.negSucc 687881496, Int.ofNat 203097065, Int.negSucc 41644453, Int.ofNat 5630717,
    Int.negSucc 281295, Int.ofNat 139397, Int.negSucc 21087, Int.negSucc 290158, Int.ofNat 299573, Int.negSucc 438787, Int.ofNat 462100, Int.negSucc 366539,
    Int.ofNat 205604, Int.ofNat 16409, Int.negSucc 226244, Int.ofNat 422089, Int.negSucc 395445, Int.ofNat 297701, Int.negSucc 80025, Int.negSucc 188619,
    Int.ofNat 324140, Int.negSucc 269637, Int.ofNat 129144, Int.ofNat 35168, Int.negSucc 184753, Int.ofNat 132432, Int.negSucc 8364, Int.ofNat 47177,
    Int.negSucc 97882, Int.negSucc 57874, Int.ofNat 219161, Int.negSucc 120594, Int.negSucc 104098, Int.ofNat 167206, Int.negSucc 47315, Int.negSucc 66986,
    Int.ofNat 69730, Int.negSucc 12656, Int.negSucc 23510, Int.ofNat 20636, Int.negSucc 4101, Int.negSucc 5026, Int.ofNat 4767, Int.negSucc 1502,
    Int.negSucc 495, Int.ofNat 789, Int.negSucc 403, Int.ofNat 67, Int.ofNat 56, Int.negSucc 56, Int.ofNat 27, Int.negSucc 7,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7966433576, Int.ofNat 16477764415, Int.negSucc 16928720254, Int.ofNat 14549780486, Int.negSucc 7363518138, Int.negSucc 3381581576, Int.ofNat 13194569437, Int.negSucc 17584993467,
    Int.ofNat 15604642594, Int.negSucc 10095838202, Int.ofNat 4791006847, Int.negSucc 1600789780, Int.ofNat 334234242, Int.negSucc 24997548, Int.negSucc 8046146, Int.ofNat 3679693,
    Int.negSucc 818385, Int.ofNat 174731, Int.negSucc 386203, Int.ofNat 301643, Int.negSucc 164172, Int.ofNat 98902, Int.ofNat 68469, Int.negSucc 212749,
    Int.ofNat 306318, Int.negSucc 324966, Int.ofNat 295090, Int.negSucc 138205, Int.negSucc 44771, Int.ofNat 188669, Int.negSucc 289221, Int.ofNat 273922,
    Int.negSucc 123395, Int.negSucc 41721, Int.ofNat 140391, Int.negSucc 195656, Int.ofNat 137926, Int.negSucc 7994, Int.negSucc 36073, Int.ofNat 33090,
    Int.negSucc 107048, Int.ofNat 147618, Int.negSucc 16902, Int.negSucc 146843, Int.ofNat 138594, Int.ofNat 2548, Int.negSucc 92276, Int.ofNat 63292,
    Int.ofNat 5394, Int.negSucc 34208, Int.ofNat 20358, Int.ofNat 719, Int.negSucc 8386, Int.ofNat 5311, Int.negSucc 668, Int.negSucc 1273,
    Int.ofNat 1070, Int.negSucc 363, Int.negSucc 42, Int.ofNat 124, Int.negSucc 76, Int.ofNat 25, Int.negSucc 1, Int.negSucc 4,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc5_p7 : List (List Int) := [
  [
    Int.negSucc 2336857229, Int.ofNat 4882939110, Int.negSucc 5931482878, Int.ofNat 8383112678, Int.negSucc 11703051511, Int.ofNat 14075218885, Int.negSucc 13752706661, Int.ofNat 10610473978,
    Int.negSucc 6249865937, Int.ofNat 2610248248, Int.negSucc 598297717, Int.negSucc 72774436, Int.ofNat 125701692, Int.negSucc 54765095, Int.ofNat 14292439, Int.negSucc 2494935,
    Int.ofNat 184603, Int.ofNat 24653, Int.negSucc 55304, Int.ofNat 215651, Int.negSucc 238353, Int.ofNat 283905, Int.negSucc 276199, Int.ofNat 216763,
    Int.negSucc 110268, Int.negSucc 18100, Int.ofNat 131500, Int.negSucc 245189, Int.ofNat 243674, Int.negSucc 200614, Int.ofNat 88430, Int.ofNat 56965,
    Int.negSucc 166128, Int.ofNat 188054, Int.negSucc 139970, Int.ofNat 56267, Int.ofNat 61457, Int.negSucc 113147, Int.ofNat 92247, Int.negSucc 74423,
    Int.ofNat 40870, Int.ofNat 59943, Int.negSucc 137654, Int.ofNat 81630, Int.ofNat 45034, Int.negSucc 97013, Int.ofNat 45276, Int.ofNat 22832,
    Int.negSucc 39809, Int.ofNat 16626, Int.ofNat 6234, Int.negSucc 11021, Int.ofNat 5019, Int.ofNat 584, Int.negSucc 2083, Int.ofNat 1215,
    Int.negSucc 196, Int.negSucc 211, Int.ofNat 196, Int.negSucc 80, Int.ofNat 8, Int.ofNat 12, Int.negSucc 10, Int.ofNat 4,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2466564410, Int.negSucc 5102953132, Int.ofNat 5444765397, Int.negSucc 5451603107, Int.ofNat 4495712125, Int.negSucc 2407673332, Int.negSucc 134330885, Int.ofNat 2012730788,
    Int.negSucc 2565617351, Int.ofNat 2027037259, Int.negSucc 1133420931, Int.ofNat 455641477, Int.negSucc 128042579, Int.ofNat 23531689, Int.negSucc 2191488, Int.negSucc 339164,
    Int.ofNat 295869, Int.negSucc 178569, Int.ofNat 217634, Int.negSucc 174953, Int.ofNat 100475, Int.negSucc 36904, Int.negSucc 54721, Int.ofNat 134870,
    Int.negSucc 193085, Int.ofNat 203489, Int.negSucc 184350, Int.ofNat 103592, Int.negSucc 1294, Int.negSucc 93506, Int.ofNat 163193, Int.negSucc 177430,
    Int.ofNat 121364, Int.negSucc 28817, Int.negSucc 53754, Int.ofNat 117663, Int.negSucc 123235, Int.ofNat 66127, Int.negSucc 3580, Int.negSucc 42906,
    Int.ofNat 88051, Int.negSucc 92424, Int.ofNat 18417, Int.ofNat 70388, Int.negSucc 81538, Int.ofNat 19706, Int.ofNat 35419, Int.negSucc 38034,
    Int.ofNat 9870, Int.ofNat 10700, Int.negSucc 11791, Int.ofNat 3928, Int.ofNat 1682, Int.negSucc 2527, Int.ofNat 1184, Int.negSucc 35,
    Int.negSucc 319, Int.ofNat 228, Int.negSucc 75, Int.negSucc 3, Int.ofNat 19, Int.negSucc 12, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 311615505, Int.negSucc 651783241, Int.ofNat 747275072, Int.negSucc 925209851, Int.ofNat 1164216248, Int.negSucc 1367161541, Int.ofNat 1396868052, Int.negSucc 1186639795,
    Int.ofNat 812517152, Int.negSucc 435653217, Int.ofNat 176365800, Int.negSucc 51016722, Int.ofNat 9547296, Int.negSucc 776743, Int.negSucc 215018, Int.ofNat 132264,
    Int.negSucc 32173, Int.negSucc 20642, Int.ofNat 60529, Int.negSucc 134614, Int.ofNat 155396, Int.negSucc 184545, Int.ofNat 172394, Int.negSucc 139787,
    Int.ofNat 79929, Int.negSucc 1138, Int.negSucc 66152, Int.ofNat 136680, Int.negSucc 149423, Int.ofNat 139211, Int.negSucc 81084, Int.ofNat 2186,
    Int.ofNat 71183, Int.negSucc 113003, Int.ofNat 108065, Int.negSucc 70122, Int.negSucc 395, Int.ofNat 56526, Int.negSucc 76597, Int.ofNat 68701,
    Int.negSucc 33163, Int.negSucc 28331, Int.ofNat 71801, Int.negSucc 53650, Int.negSucc 3940, Int.ofNat 40346, Int.negSucc 31167, Int.ofNat 2514,
    Int.ofNat 13654, Int.negSucc 11308, Int.ofNat 2477, Int.ofNat 2650, Int.negSucc 2791, Int.ofNat 1070, Int.ofNat 138, Int.negSucc 418,
    Int.ofNat 253, Int.negSucc 66, Int.negSucc 17, Int.ofNat 27, Int.negSucc 15, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 300303148, Int.ofNat 595984881, Int.negSucc 581197918, Int.ofNat 552802601, Int.negSucc 504057325, Int.ofNat 427786360, Int.negSucc 325006036, Int.ofNat 211724775,
    Int.negSucc 113079190, Int.ofNat 47076919, Int.negSucc 14312007, Int.ofNat 2868183, Int.negSucc 320362, Int.ofNat 39746, Int.negSucc 83778, Int.ofNat 123841,
    Int.negSucc 140533, Int.ofNat 142422, Int.negSucc 137681, Int.ofNat 116159, Int.negSucc 75729, Int.ofNat 32900, Int.ofNat 24605, Int.negSucc 71881,
    Int.ofNat 112012, Int.negSucc 127813, Int.ofNat 118491, Int.negSucc 83912, Int.ofNat 25912, Int.ofNat 31181, Int.negSucc 81957, Int.ofNat 103840,
    Int.negSucc 90470, Int.ofNat 48950, Int.ofNat 5080, Int.negSucc 52917, Int.ofNat 75686, Int.negSucc 61547, Int.ofNat 25662, Int.ofNat 15130,
    Int.negSucc 48527, Int.ofNat 54544, Int.negSucc 23046, Int.negSucc 20489, Int.ofNat 37726, Int.negSucc 21155, Int.negSucc 4122, Int.ofNat 14746,
    Int.negSucc 9678, Int.ofNat 842, Int.ofNat 3374, Int.negSucc 2831, Int.ofNat 871, Int.ofNat 312, Int.negSucc 497, Int.ofNat 265,
    Int.negSucc 52, Int.negSucc 30, Int.ofNat 34, Int.negSucc 17, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 70217375, Int.negSucc 137081082, Int.ofNat 127162844, Int.negSucc 111215117, Int.ofNat 90301284, Int.negSucc 66462226, Int.ofNat 42894664, Int.negSucc 23304915,
    Int.ofNat 10139953, Int.negSucc 3339987, Int.ofNat 803701, Int.negSucc 191807, Int.ofNat 110334, Int.negSucc 103773, Int.ofNat 92864, Int.negSucc 68383,
    Int.ofNat 41099, Int.negSucc 5256, Int.negSucc 25628, Int.ofNat 63465, Int.negSucc 85983, Int.ofNat 105928, Int.negSucc 106016, Int.ofNat 92945,
    Int.negSucc 64178, Int.ofNat 21884, Int.ofNat 19641, Int.negSucc 61863, Int.ofNat 82283, Int.negSucc 86186, Int.ofNat 64196, Int.negSucc 25781,
    Int.negSucc 17504, Int.ofNat 52168, Int.negSucc 64616, Int.ofNat 54356, Int.negSucc 22269, Int.negSucc 14009, Int.ofNat 38749, Int.negSucc 44248,
    Int.ofNat 28670, Int.ofNat 1867, Int.negSucc 27534, Int.ofNat 29406, Int.negSucc 10434, Int.negSucc 8907, Int.ofNat 13964, Int.negSucc 7232,
    Int.negSucc 741, Int.ofNat 3770, Int.negSucc 2640, Int.ofNat 603, Int.ofNat 469, Int.negSucc 547, Int.ofNat 261, Int.negSucc 35,
    Int.negSucc 44, Int.ofNat 40, Int.negSucc 18, Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10175305, Int.ofNat 19627756, Int.negSucc 17556001, Int.ofNat 14442636, Int.negSucc 10753464, Int.ofNat 7077570, Int.negSucc 3977376, Int.ofNat 1828955,
    Int.negSucc 650072, Int.ofNat 172533, Int.negSucc 33917, Int.ofNat 3250, Int.ofNat 15126, Int.negSucc 31484, Int.ofNat 50113, Int.negSucc 66178,
    Int.ofNat 77922, Int.negSucc 85358, Int.ofNat 83158, Int.negSucc 75946, Int.ofNat 55877, Int.negSucc 33289, Int.ofNat 1575, Int.ofNat 27082,
    Int.negSucc 53132, Int.ofNat 69315, Int.negSucc 70388, Int.ofNat 59640, Int.negSucc 32248, Int.ofNat 1874, Int.ofNat 30065, Int.negSucc 50394,
    Int.ofNat 54225, Int.negSucc 41412, Int.ofNat 15202, Int.ofNat 12968, Int.negSucc 33817, Int.ofNat 37715, Int.negSucc 25797, Int.ofNat 4546,
    Int.ofNat 16341, Int.negSucc 25805, Int.ofNat 18338, Int.negSucc 1239, Int.negSucc 11213, Int.ofNat 11656, Int.negSucc 4439, Int.negSucc 2040,
    Int.ofNat 3799, Int.negSucc 2249, Int.ofNat 298, Int.ofNat 592, Int.negSucc 562, Int.ofNat 240, Int.negSucc 14, Int.negSucc 56,
    Int.ofNat 45, Int.negSucc 19, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1059226, Int.negSucc 2018229, Int.ofNat 1739796, Int.negSucc 1340538, Int.ofNat 903106, Int.negSucc 508871, Int.ofNat 217744, Int.negSucc 44722,
    Int.negSucc 33351, Int.ofNat 60255, Int.negSucc 67541, Int.ofNat 70820, Int.negSucc 70995, Int.ofNat 68908, Int.negSucc 62640, Int.ofNat 52779,
    Int.negSucc 38517, Int.ofNat 21145, Int.negSucc 1265, Int.negSucc 18964, Int.ofNat 37438, Int.negSucc 51366, Int.ofNat 58577, Int.negSucc 57011,
    Int.ofNat 46474, Int.negSucc 28134, Int.ofNat 4852, Int.ofNat 18174, Int.negSucc 36672, Int.ofNat 44890, Int.negSucc 41806, Int.ofNat 27206,
    Int.negSucc 5986, Int.negSucc 14926, Int.ofNat 29143, Int.negSucc 31526, Int.ofNat 22070, Int.negSucc 5258, Int.negSucc 10950, Int.ofNat 20000,
    Int.negSucc 18362, Int.ofNat 7606, Int.ofNat 4964, Int.negSucc 11066, Int.ofNat 8434, Int.negSucc 1791, Int.negSucc 2880, Int.ofNat 3484,
    Int.negSucc 1723, Int.negSucc 3, Int.ofNat 670, Int.negSucc 540, Int.ofNat 205, Int.ofNat 7, Int.negSucc 65, Int.ofNat 47,
    Int.negSucc 19, Int.ofNat 3, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 65956, Int.ofNat 121932, Int.negSucc 94664, Int.ofNat 57693, Int.negSucc 20422, Int.negSucc 9003, Int.ofNat 26482, Int.negSucc 32946,
    Int.ofNat 31851, Int.negSucc 27317, Int.ofNat 20736, Int.negSucc 13264, Int.ofNat 4261, Int.ofNat 5142, Int.negSucc 15393, Int.ofNat 24895,
    Int.negSucc 33609, Int.ofNat 39796, Int.negSucc 43027, Int.ofNat 42056, Int.negSucc 36567, Int.ofNat 26709, Int.negSucc 13112, Int.negSucc 2242,
    Int.ofNat 17348, Int.negSucc 29210, Int.ofNat 35561, Int.negSucc 34649, Int.ofNat 26416, Int.negSucc 12546, Int.negSucc 3526, Int.ofNat 17585,
    Int.negSucc 25515, Int.ofNat 25113, Int.negSucc 16894, Int.ofNat 3938, Int.ofNat 8659, Int.negSucc 16058, Int.ofNat 15867, Int.negSucc 9098,
    Int.negSucc 490, Int.ofNat 7751, Int.negSucc 9059, Int.ofNat 5013, Int.ofNat 318, Int.negSucc 3191, Int.ofNat 2901, Int.negSucc 1143,
    Int.negSucc 262, Int.ofNat 693, Int.negSucc 486, Int.ofNat 158, Int.ofNat 29, Int.negSucc 71, Int.ofNat 47, Int.negSucc 18,
    Int.ofNat 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc5_p8 : List (List Int) := [
  [
    Int.ofNat 8357, Int.negSucc 16476, Int.ofNat 15073, Int.negSucc 14186, Int.ofNat 13555, Int.negSucc 14826, Int.ofNat 16843, Int.negSucc 20582,
    Int.ofNat 24087, Int.negSucc 28463, Int.ofNat 31702, Int.negSucc 35181, Int.ofNat 36760, Int.negSucc 37753, Int.ofNat 36155, Int.negSucc 33112,
    Int.ofNat 27284, Int.negSucc 19644, Int.ofNat 10068, Int.ofNat 584, Int.negSucc 11024, Int.ofNat 20515, Int.negSucc 26933, Int.ofNat 29975,
    Int.negSucc 28066, Int.ofNat 21970, Int.negSucc 12042, Int.ofNat 425, Int.ofNat 10626, Int.negSucc 18611, Int.ofNat 21524, Int.negSucc 18800,
    Int.ofNat 11194, Int.negSucc 1269, Int.negSucc 7880, Int.ofNat 13222, Int.negSucc 13213, Int.ofNat 8386, Int.negSucc 1258, Int.negSucc 4951,
    Int.ofNat 7639, Int.negSucc 6098, Int.ofNat 2020, Int.ofNat 1670, Int.negSucc 3015, Int.ofNat 2166, Int.negSucc 593, Int.negSucc 449,
    Int.ofNat 663, Int.negSucc 407, Int.ofNat 107, Int.ofNat 48, Int.negSucc 73, Int.ofNat 45, Int.negSucc 15, Int.ofNat 0,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 11798, Int.ofNat 23467, Int.negSucc 23444, Int.ofNat 23210, Int.negSucc 23084, Int.ofNat 22751, Int.negSucc 22343, Int.ofNat 21579,
    Int.negSucc 20402, Int.ofNat 18706, Int.negSucc 16274, Int.ofNat 13258, Int.negSucc 9305, Int.ofNat 4900, Int.ofNat 332, Int.negSucc 5540,
    Int.ofNat 10975, Int.negSucc 15512, Int.ofNat 19208, Int.negSucc 20976, Int.ofNat 20795, Int.negSucc 18132, Int.ofNat 13219, Int.negSucc 6546,
    Int.negSucc 1121, Int.ofNat 8323, Int.negSucc 14028, Int.ofNat 16729, Int.negSucc 16083, Int.ofNat 11917, Int.negSucc 5402, Int.negSucc 1888,
    Int.ofNat 7955, Int.negSucc 11077, Int.ofNat 10588, Int.negSucc 6825, Int.ofNat 1459, Int.ofNat 3433, Int.negSucc 6047, Int.ofNat 5716,
    Int.negSucc 3096, Int.negSucc 138, Int.ofNat 2245, Int.negSucc 2485, Int.ofNat 1407, Int.negSucc 138, Int.negSucc 549, Int.ofNat 587,
    Int.negSucc 314, Int.ofNat 56, Int.ofNat 62, Int.negSucc 71, Int.ofNat 40, Int.negSucc 13, Int.negSucc 0, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1332, Int.negSucc 2335, Int.ofNat 1954, Int.negSucc 899, Int.negSucc 154, Int.ofNat 1925, Int.negSucc 3585, Int.ofNat 5992,
    Int.negSucc 8092, Int.ofNat 10882, Int.negSucc 13058, Int.ofNat 15707, Int.negSucc 17345, Int.ofNat 19043, Int.negSucc 19336, Int.ofNat 19150,
    Int.negSucc 17367, Int.ofNat 14668, Int.negSucc 10650, Int.ofNat 5723, Int.negSucc 405, Int.negSucc 5118, Int.ofNat 9612, Int.negSucc 13099,
    Int.ofNat 14318, Int.negSucc 13608, Int.ofNat 10554, Int.negSucc 5960, Int.ofNat 588, Int.ofNat 4464, Int.negSucc 7974, Int.ofNat 9309,
    Int.negSucc 8108, Int.ofNat 4969, Int.negSucc 885, Int.negSucc 2759, Int.ofNat 4855, Int.negSucc 4882, Int.ofNat 3180, Int.negSucc 716,
    Int.negSucc 1339, Int.ofNat 2186, Int.negSucc 1777, Int.ofNat 732, Int.ofNat 181, Int.negSucc 564, Int.ofNat 480, Int.negSucc 219,
    Int.ofNat 13, Int.ofNat 69, Int.negSucc 66, Int.ofNat 34, Int.negSucc 9, Int.negSucc 1, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5158, Int.negSucc 10315, Int.ofNat 10534, Int.negSucc 10745, Int.ofNat 11111, Int.negSucc 11447, Int.ofNat 11804, Int.negSucc 12089,
    Int.ofNat 12189, Int.negSucc 12154, Int.ofNat 11676, Int.negSucc 10998, Int.ofNat 9633, Int.negSucc 8051, Int.ofNat 5668, Int.negSucc 3184,
    Int.ofNat 62, Int.ofNat 2835, Int.negSucc 5847, Int.ofNat 8132, Int.negSucc 9769, Int.ofNat 10227, Int.negSucc 9444, Int.ofNat 7493,
    Int.negSucc 4404, Int.ofNat 927, Int.ofNat 2707, Int.negSucc 5453, Int.ofNat 7107, Int.negSucc 7065, Int.ofNat 5565, Int.negSucc 2951,
    Int.negSucc 61, Int.ofNat 2568, Int.negSucc 4017, Int.ofNat 3998, Int.negSucc 2799, Int.ofNat 956, Int.ofNat 739, Int.negSucc 1703,
    Int.ofNat 1728, Int.negSucc 1062, Int.ofNat 216, Int.ofNat 360, Int.negSucc 510, Int.ofNat 360, Int.negSucc 133, Int.negSucc 20,
    Int.ofNat 71, Int.negSucc 57, Int.ofNat 28, Int.negSucc 6, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2201, Int.ofNat 4216, Int.negSucc 4098, Int.ofNat 3589, Int.negSucc 3166, Int.ofNat 2311, Int.negSucc 1582, Int.ofNat 375,
    Int.ofNat 635, Int.negSucc 2134, Int.ofNat 3325, Int.negSucc 4937, Int.ofNat 6091, Int.negSucc 7478, Int.ofNat 8249, Int.negSucc 8950,
    Int.ofNat 8935, Int.negSucc 8509, Int.ofNat 7427, Int.negSucc 5727, Int.ofNat 3675, Int.negSucc 1124, Int.negSucc 1239, Int.ofNat 3601,
    Int.negSucc 5190, Int.ofNat 6137, Int.negSucc 6030, Int.ofNat 5002, Int.negSucc 3251, Int.ofNat 1034, Int.ofNat 1045, Int.negSucc 2678,
    Int.ofNat 3420, Int.negSucc 3232, Int.ofNat 2249, Int.negSucc 855, Int.negSucc 462, Int.ofNat 1308, Int.negSucc 1496, Int.ofNat 1118,
    Int.negSucc 467, Int.negSucc 116, Int.ofNat 414, Int.negSucc 412, Int.ofNat 243, Int.negSucc 62, Int.negSucc 42, Int.ofNat 66,
    Int.negSucc 47, Int.ofNat 21, Int.negSucc 3, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1583, Int.ofNat 3221, Int.negSucc 3407, Int.ofNat 3707, Int.negSucc 4096, Int.ofNat 4612, Int.negSucc 5125, Int.ofNat 5773,
    Int.negSucc 6272, Int.ofNat 6898, Int.negSucc 7181, Int.ofNat 7552, Int.negSucc 7373, Int.ofNat 7222, Int.negSucc 6375, Int.ofNat 5511,
    Int.negSucc 3970, Int.ofNat 2444, Int.negSucc 510, Int.negSucc 1260, Int.ofNat 2939, Int.negSucc 4228, Int.ofNat 4897, Int.negSucc 5034,
    Int.ofNat 4320, Int.negSucc 3217, Int.ofNat 1552, Int.ofNat 41, Int.negSucc 1537, Int.ofNat 2474, Int.negSucc 2799, Int.ofNat 2486,
    Int.negSucc 1637, Int.ofNat 607, Int.ofNat 400, Int.negSucc 1035, Int.ofNat 1244, Int.negSucc 1017, Int.ofNat 549, Int.negSucc 55,
    Int.negSucc 278, Int.ofNat 380, Int.negSucc 297, Int.ofNat 141, Int.negSucc 10, Int.negSucc 52, Int.ofNat 58, Int.negSucc 37,
    Int.ofNat 14, Int.negSucc 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1594, Int.negSucc 3104, Int.ofNat 3136, Int.negSucc 2992, Int.ofNat 2961, Int.negSucc 2735, Int.ofNat 2614, Int.negSucc 2276,
    Int.ofNat 2030, Int.negSucc 1553, Int.ofNat 1154, Int.negSucc 539, Int.negSucc 7, Int.ofNat 705, Int.negSucc 1331, Int.ofNat 1978,
    Int.negSucc 2532, Int.ofNat 2921, Int.negSucc 3186, Int.ofNat 3110, Int.negSucc 2892, Int.ofNat 2272, Int.negSucc 1554, Int.ofNat 578,
    Int.ofNat 360, Int.negSucc 1227, Int.ofNat 1881, Int.negSucc 2141, Int.ofNat 2100, Int.negSucc 1624, Int.ofNat 973, Int.negSucc 196,
    Int.negSucc 474, Int.ofNat 897, Int.negSucc 1034, Int.ofNat 861, Int.negSucc 521, Int.ofNat 130, Int.ofNat 168, Int.negSucc 310,
    Int.ofNat 296, Int.negSucc 188, Int.ofNat 64, Int.ofNat 21, Int.negSucc 53, Int.ofNat 47, Int.negSucc 27, Int.ofNat 9,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 15, Int.negSucc 37, Int.ofNat 127, Int.negSucc 361, Int.ofNat 592, Int.negSucc 989, Int.ofNat 1329, Int.negSucc 1859,
    Int.ofNat 2250, Int.negSucc 2844, Int.ofNat 3189, Int.negSucc 3723, Int.ofNat 3890, Int.negSucc 4195, Int.ofNat 4048, Int.negSucc 3960,
    Int.ofNat 3423, Int.negSucc 2869, Int.ofNat 2005, Int.negSucc 1096, Int.ofNat 148, Int.ofNat 794, Int.negSucc 1472, Int.ofNat 2048,
    Int.negSucc 2176, Int.ofNat 2141, Int.negSucc 1715, Int.ofNat 1180, Int.negSucc 517, Int.negSucc 99, Int.ofNat 563, Int.negSucc 846,
    Int.ofNat 870, Int.negSucc 730, Int.ofNat 443, Int.negSucc 146, Int.negSucc 105, Int.ofNat 241, Int.negSucc 263, Int.ofNat 197,
    Int.negSucc 98, Int.ofNat 12, Int.ofNat 36, Int.negSucc 47, Int.ofNat 35, Int.negSucc 18, Int.ofNat 4, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p9 : List (List Int) := [
  [
    Int.negSucc 640, Int.ofNat 1270, Int.negSucc 1351, Int.ofNat 1413, Int.negSucc 1550, Int.ofNat 1674, Int.negSucc 1837, Int.ofNat 1994,
    Int.negSucc 2133, Int.ofNat 2272, Int.negSucc 2320, Int.ofNat 2370, Int.negSucc 2249, Int.ofNat 2139, Int.negSucc 1796, Int.ofNat 1486,
    Int.negSucc 941, Int.ofNat 475, Int.ofNat 143, Int.negSucc 616, Int.ofNat 1088, Int.negSucc 1360, Int.ofNat 1471, Int.negSucc 1401,
    Int.ofNat 1104, Int.negSucc 752, Int.ofNat 251, Int.ofNat 128, Int.negSucc 496, Int.ofNat 646, Int.negSucc 676, Int.ofNat 554,
    Int.negSucc 337, Int.ofNat 125, Int.ofNat 81, Int.negSucc 184, Int.ofNat 222, Int.negSucc 181, Int.ofNat 110, Int.negSucc 35,
    Int.negSucc 17, Int.ofNat 39, Int.negSucc 38, Int.ofNat 25, Int.negSucc 11, Int.ofNat 1, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 319, Int.negSucc 597, Int.ofNat 606, Int.negSucc 529, Int.ofNat 507, Int.negSucc 391, Int.ofNat 338, Int.negSucc 182,
    Int.ofNat 100, Int.ofNat 91, Int.negSucc 196, Int.ofNat 404, Int.negSucc 516, Int.ofNat 705, Int.negSucc 799, Int.ofNat 920,
    Int.negSucc 962, Int.ofNat 966, Int.negSucc 924, Int.ofNat 787, Int.negSucc 652, Int.ofNat 402, Int.negSucc 203, Int.negSucc 68,
    Int.ofNat 259, Int.negSucc 433, Int.ofNat 530, Int.negSucc 529, Int.ofNat 484, Int.negSucc 338, Int.ofNat 198, Int.negSucc 31,
    Int.negSucc 93, Int.ofNat 165, Int.negSucc 190, Int.ofNat 158, Int.negSucc 106, Int.ofNat 44, Int.ofNat 2, Int.negSucc 29,
    Int.ofNat 35, Int.negSucc 27, Int.ofNat 15, Int.negSucc 5, Int.negSucc 0, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 77, Int.negSucc 177, Int.ofNat 215, Int.negSucc 301, Int.ofNat 389, Int.negSucc 536, Int.ofNat 659, Int.negSucc 853,
    Int.ofNat 985, Int.negSucc 1197, Int.ofNat 1295, Int.negSucc 1476, Int.ofNat 1493, Int.negSucc 1581, Int.ofNat 1472, Int.negSucc 1413,
    Int.ofNat 1167, Int.negSucc 951, Int.ofNat 614, Int.negSucc 296, Int.negSucc 25, Int.ofNat 325, Int.negSucc 512, Int.ofNat 671,
    Int.negSucc 661, Int.ofNat 631, Int.negSucc 473, Int.ofNat 322, Int.negSucc 138, Int.negSucc 9, Int.ofNat 110, Int.negSucc 172,
    Int.ofNat 172, Int.negSucc 151, Int.ofNat 97, Int.negSucc 50, Int.ofNat 6, Int.ofNat 18, Int.negSucc 29, Int.ofNat 26,
    Int.negSucc 18, Int.ofNat 9, Int.negSucc 2, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 160, Int.ofNat 317, Int.negSucc 355, Int.ofNat 388, Int.negSucc 455, Int.ofNat 521, Int.negSucc 604, Int.ofNat 693,
    Int.negSucc 771, Int.ofNat 862, Int.negSucc 907, Int.ofNat 970, Int.negSucc 948, Int.ofNat 949, Int.negSucc 834, Int.ofNat 749,
    Int.negSucc 545, Int.ofNat 384, Int.negSucc 138, Int.negSucc 46, Int.ofNat 248, Int.negSucc 377, Int.ofNat 451, Int.negSucc 469,
    Int.ofNat 395, Int.negSucc 314, Int.ofNat 160, Int.negSucc 58, Int.negSucc 63, Int.ofNat 111, Int.negSucc 139, Int.ofNat 126,
    Int.negSucc 87, Int.ofNat 55, Int.negSucc 10, Int.negSucc 7, Int.ofNat 23, Int.negSucc 22, Int.ofNat 18, Int.negSucc 10,
    Int.ofNat 4, Int.negSucc 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 65, Int.negSucc 117, Int.ofNat 134, Int.negSucc 126, Int.ofNat 146, Int.negSucc 141, Int.ofNat 162, Int.negSucc 158,
    Int.ofNat 176, Int.negSucc 168, Int.ofNat 175, Int.negSucc 161, Int.ofNat 150, Int.negSucc 125, Int.ofNat 90, Int.negSucc 56,
    Int.ofNat 2, Int.ofNat 32, Int.negSucc 91, Int.ofNat 111, Int.negSucc 150, Int.ofNat 140, Int.negSucc 139, Int.ofNat 100,
    Int.negSucc 59, Int.ofNat 16, Int.ofNat 37, Int.negSucc 55, Int.ofNat 84, Int.negSucc 68, Int.ofNat 60, Int.negSucc 33,
    Int.ofNat 9, Int.ofNat 4, Int.negSucc 19, Int.ofNat 17, Int.negSucc 17, Int.ofNat 10, Int.negSucc 5, Int.ofNat 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 17, Int.negSucc 44, Int.ofNat 45, Int.negSucc 65, Int.ofNat 73, Int.negSucc 103, Int.ofNat 117, Int.negSucc 155,
    Int.ofNat 169, Int.negSucc 209, Int.ofNat 218, Int.negSucc 253, Int.ofNat 249, Int.negSucc 267, Int.ofNat 246, Int.negSucc 239,
    Int.ofNat 201, Int.negSucc 166, Int.ofNat 118, Int.negSucc 63, Int.ofNat 20, Int.ofNat 34, Int.negSucc 59, Int.ofNat 94,
    Int.negSucc 95, Int.ofNat 98, Int.negSucc 82, Int.ofNat 60, Int.negSucc 41, Int.ofNat 14, Int.negSucc 0, Int.negSucc 14,
    Int.ofNat 18, Int.negSucc 18, Int.ofNat 16, Int.negSucc 10, Int.ofNat 6, Int.negSucc 2, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 35, Int.ofNat 74, Int.negSucc 82, Int.ofNat 96, Int.negSucc 113, Int.ofNat 138, Int.negSucc 160, Int.ofNat 192,
    Int.negSucc 213, Int.ofNat 247, Int.negSucc 259, Int.ofNat 286, Int.negSucc 279, Int.ofNat 288, Int.negSucc 257, Int.ofNat 239,
    Int.negSucc 184, Int.ofNat 142, Int.negSucc 76, Int.ofNat 21, Int.ofNat 33, Int.negSucc 77, Int.ofNat 100, Int.negSucc 117,
    Int.ofNat 103, Int.negSucc 91, Int.ofNat 58, Int.negSucc 35, Int.ofNat 7, Int.ofNat 8, Int.negSucc 17, Int.ofNat 21,
    Int.negSucc 16, Int.ofNat 13, Int.negSucc 7, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 20, Int.negSucc 40, Int.ofNat 48, Int.negSucc 54, Int.ofNat 67, Int.negSucc 80, Int.ofNat 97, Int.negSucc 115,
    Int.ofNat 131, Int.negSucc 150, Int.ofNat 160, Int.negSucc 175, Int.ofNat 172, Int.negSucc 176, Int.ofNat 157, Int.negSucc 145,
    Int.ofNat 108, Int.negSucc 82, Int.ofNat 38, Int.negSucc 6, Int.negSucc 30, Int.ofNat 53, Int.negSucc 68, Int.ofNat 73,
    Int.negSucc 62, Int.ofNat 52, Int.negSucc 28, Int.ofNat 15, Int.ofNat 4, Int.negSucc 9, Int.ofNat 14, Int.negSucc 13,
    Int.ofNat 8, Int.negSucc 6, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_ccc5_M : List (List Int) := st_LL_ccc5_p0 ++ st_LL_ccc5_p1 ++ st_LL_ccc5_p2 ++ st_LL_ccc5_p3 ++ st_LL_ccc5_p4 ++ st_LL_ccc5_p5 ++ st_LL_ccc5_p6 ++ st_LL_ccc5_p7 ++ st_LL_ccc5_p8 ++ st_LL_ccc5_p9
def st_LL_ccc5 : List (List Int) × Nat := (st_LL_ccc5_M, 955584484891673)
private def c2_LL_5_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 323907560274201640, Int.negSucc 440768387484736228, Int.negSucc 35950746251330904, Int.ofNat 467701227705588009, Int.negSucc 614818826219950471, Int.ofNat 466442164514900714, Int.negSucc 192666083300897347, Int.negSucc 22264893489446568,
    Int.ofNat 103261493343379739, Int.negSucc 85198976728458269, Int.ofNat 38320638051528289, Int.negSucc 6320335196833168, Int.negSucc 4309425926254835, Int.ofNat 3989104957606445, Int.negSucc 1716597944350916, Int.ofNat 470152625190416,
    Int.negSucc 88082043468676, Int.ofNat 10711885599000, Int.negSucc 139134340000, Int.negSucc 31049714975, Int.negSucc 127057378494, Int.negSucc 202456651726, Int.negSucc 14115083096, Int.negSucc 24386525701,
    Int.ofNat 37874920258, Int.ofNat 128030785102, Int.ofNat 13538345640, Int.ofNat 110860286254, Int.ofNat 54472686944, Int.negSucc 101530761660, Int.negSucc 17409629580, Int.negSucc 149246994269,
    Int.negSucc 148227296868, Int.ofNat 159673070310, Int.ofNat 113469885409, Int.ofNat 64949098108, Int.ofNat 167805758966, Int.negSucc 196899179392, Int.negSucc 408366386485, Int.ofNat 139828836309,
    Int.ofNat 429397247049, Int.negSucc 25990882545, Int.negSucc 299176541595, Int.negSucc 36757528925, Int.ofNat 154362538186, Int.ofNat 43117626261, Int.negSucc 61484640108, Int.negSucc 27806426313,
    Int.ofNat 18610685460, Int.ofNat 13671946325, Int.negSucc 3214659942, Int.negSucc 5660165134, Int.negSucc 1167890193, Int.ofNat 1444125200, Int.ofNat 1619521302, Int.ofNat 1106864816,
    Int.negSucc 187832478, Int.negSucc 1787345934, Int.negSucc 1662011871, Int.negSucc 92427135, Int.ofNat 1030058137, Int.ofNat 1140390071, Int.ofNat 622699765, Int.ofNat 56933540,
    Int.negSucc 216336298, Int.negSucc 249695798, Int.negSucc 177799766, Int.negSucc 97108996, Int.negSucc 44511308, Int.negSucc 17355495, Int.negSucc 5990614, Int.negSucc 1815812,
    Int.negSucc 497124, Int.negSucc 121373, Int.negSucc 27093, Int.negSucc 5485, Int.negSucc 1042, Int.negSucc 190, Int.negSucc 35, Int.negSucc 7
],
  [
    Int.negSucc 22274064324043744, Int.negSucc 225124272024312591, Int.ofNat 816267466327885976, Int.negSucc 1265284391706571590, Int.ofNat 1249408320923492397, Int.negSucc 812836720876704903, Int.ofNat 263132942868343928, Int.ofNat 109682083812415540,
    Int.negSucc 219577310150670109, Int.ofNat 160006070519784450, Int.negSucc 64789736992446647, Int.ofNat 6712680763912613, Int.ofNat 9976980766231171, Int.negSucc 7698763391070074, Int.ofNat 3056237673431222, Int.negSucc 774391448256771,
    Int.ofNat 131584831924479, Int.negSucc 13136266096742, Int.negSucc 921309222435, Int.negSucc 187215399153, Int.ofNat 119214475820, Int.negSucc 108519269097, Int.ofNat 60206425420, Int.negSucc 152035144455,
    Int.negSucc 4992659342, Int.ofNat 225117065978, Int.ofNat 74921852244, Int.ofNat 285835935108, Int.ofNat 74661610256, Int.negSucc 226103962026, Int.negSucc 75597153663, Int.negSucc 280416265587,
    Int.negSucc 223571287761, Int.ofNat 295475234410, Int.ofNat 206375288330, Int.ofNat 115533502624, Int.ofNat 304235897043, Int.negSucc 326544209080, Int.negSucc 785312773634, Int.ofNat 192262630011,
    Int.ofNat 854983724829, Int.ofNat 19695800075, Int.negSucc 614961357043, Int.negSucc 117169474494, Int.ofNat 329647893793, Int.ofNat 107276591442, Int.negSucc 139323310763, Int.negSucc 63568461030,
    Int.ofNat 47565588258, Int.ofNat 29047373755, Int.negSucc 12120121836, Int.negSucc 10451082568, Int.ofNat 126132290, Int.ofNat 1451559256, Int.ofNat 2821747119, Int.ofNat 3101977273,
    Int.negSucc 765411113, Int.negSucc 3733118841, Int.negSucc 3063312359, Int.negSucc 284579259, Int.ofNat 2074755620, Int.ofNat 2314565865, Int.ofNat 1206295545, Int.ofNat 120521458,
    Int.negSucc 437533992, Int.negSucc 500396968, Int.negSucc 352839039, Int.negSucc 194211910, Int.negSucc 87978064, Int.negSucc 34610358, Int.negSucc 11811256, Int.negSucc 3610659,
    Int.negSucc 977916, Int.negSucc 240638, Int.negSucc 53182, Int.negSucc 10839, Int.negSucc 2045, Int.negSucc 375, Int.negSucc 71, Int.negSucc 14
],
  [
    Int.negSucc 1126297400431876436, Int.ofNat 2207626148581942846, Int.negSucc 2020531227375245046, Int.ofNat 1610075078453993345, Int.negSucc 1002784285429623951, Int.ofNat 369513080640120791, Int.ofNat 85076454296027880, Int.negSucc 266997738311262030,
    Int.ofNat 234837504173354631, Int.negSucc 121569413801344336, Int.ofNat 30206869845557191, Int.ofNat 8704199012962925, Int.negSucc 12738999237413387, Int.ofNat 6514583596027681, Int.negSucc 1941292420811929, Int.ofNat 333216084728969,
    Int.negSucc 23577096718422, Int.negSucc 4511411187362, Int.ofNat 2354174210171, Int.ofNat 46158121286, Int.negSucc 229104450306, Int.negSucc 421289526861, Int.negSucc 48374348136, Int.negSucc 58963406892,
    Int.ofNat 94477748819, Int.ofNat 264401657101, Int.ofNat 33068181124, Int.ofNat 218669121894, Int.ofNat 87549027515, Int.negSucc 208466795555, Int.negSucc 35258997223, Int.negSucc 299600857365,
    Int.negSucc 279768879024, Int.ofNat 329543073580, Int.ofNat 221926961430, Int.ofNat 132385323940, Int.ofNat 325598771588, Int.negSucc 421548441229, Int.negSucc 807149677003, Int.ofNat 320813204153,
    Int.ofNat 858457138545, Int.negSucc 88146218418, Int.negSucc 604357779771, Int.negSucc 50674584779, Int.ofNat 315296481407, Int.ofNat 74985295800, Int.negSucc 127313671516, Int.negSucc 51068445245,
    Int.ofNat 39352098510, Int.ofNat 25798571644, Int.negSucc 7235973680, Int.negSucc 10920350487, Int.negSucc 2151228405, Int.ofNat 2884786376, Int.ofNat 3312660324, Int.ofNat 2149009472,
    Int.negSucc 516410862, Int.negSucc 3603594390, Int.negSucc 3263554060, Int.negSucc 101939085, Int.ofNat 2105660540, Int.ofNat 2265662054, Int.ofNat 1209574116, Int.ofNat 88318081,
    Int.negSucc 442494131, Int.negSucc 497971337, Int.negSucc 350945040, Int.negSucc 190290455, Int.negSucc 86674144, Int.negSucc 33619799, Int.negSucc 11539514, Int.negSucc 3481206,
    Int.negSucc 947704, Int.negSucc 230289, Int.negSucc 51108, Int.negSucc 10302, Int.negSucc 1948, Int.negSucc 356, Int.negSucc 67, Int.negSucc 14
],
  [
    Int.ofNat 1451364679025049528, Int.negSucc 2618096475110204413, Int.ofNat 1868570596008544963, Int.negSucc 922210072803767820, Int.ofNat 92133455552810990, Int.ofNat 403250971348366832, Int.negSucc 525531087505170057, Int.ofNat 396333342235067326,
    Int.negSucc 193356205946046127, Int.ofNat 42967319421613101, Int.ofNat 20726753109344919, Int.negSucc 26344698392617715, Int.ofNat 13549724296901078, Int.negSucc 3743358575746065, Int.ofNat 239755453120164, Int.ofNat 216240782213793,
    Int.negSucc 84326063778762, Int.ofNat 17375022923079, Int.negSucc 2794157227834, Int.negSucc 703359054676, Int.ofNat 24087021917, Int.negSucc 66324459664, Int.ofNat 129758714633, Int.negSucc 123211906755,
    Int.ofNat 16700065354, Int.ofNat 209407830958, Int.ofNat 63653531415, Int.ofNat 294940813099, Int.ofNat 50293394045, Int.negSucc 233402968213, Int.negSucc 84270821781, Int.negSucc 302971643386,
    Int.negSucc 181274758949, Int.ofNat 330887014220, Int.ofNat 193991825690, Int.ofNat 121932530057, Int.ofNat 268087496290, Int.negSucc 390638595440, Int.negSucc 736288371282, Int.ofNat 279230699672,
    Int.ofNat 824649123690, Int.negSucc 51174984521, Int.negSucc 606280115202, Int.negSucc 75848022368, Int.ofNat 331644207889, Int.ofNat 89019204637, Int.negSucc 143199815619, Int.negSucc 57474627770,
    Int.ofNat 50239049225, Int.ofNat 27740363812, Int.negSucc 13516603369, Int.negSucc 10551959684, Int.ofNat 738030514, Int.ofNat 1764300002, Int.ofNat 2707252905, Int.ofNat 2957839006,
    Int.negSucc 932840414, Int.negSucc 3848802805, Int.negSucc 2942661939, Int.negSucc 94483533, Int.ofNat 2147591414, Int.ofNat 2285614129, Int.ofNat 1136765608, Int.ofNat 67400541,
    Int.negSucc 455194774, Int.negSucc 497591884, Int.negSucc 343508037, Int.negSucc 186306422, Int.negSucc 83414595, Int.negSucc 32434827, Int.negSucc 10961317, Int.negSucc 3313536,
    Int.negSucc 889006, Int.negSucc 216249, Int.negSucc 47342, Int.negSucc 9541, Int.negSucc 1788, Int.negSucc 326, Int.negSucc 62, Int.negSucc 13
],
  [
    Int.negSucc 495760568604769168, Int.ofNat 696026876990126117, Int.ofNat 20162912492994402, Int.negSucc 762333113741248688, Int.ofNat 1169811124639723969, Int.negSucc 1123134098086205416, Int.ofNat 763043595435445058, Int.negSucc 342440343003367748,
    Int.ofNat 50111929125743248, Int.ofNat 67880581951689984, Int.negSucc 70007066100495974, Int.ofNat 35247579593789077, Int.negSucc 8960430780537346, Int.negSucc 705603416105726, Int.ofNat 1564977650966322, Int.negSucc 615990195308410,
    Int.ofNat 121509390667370, Int.negSucc 14313353317047, Int.ofNat 462802293216, Int.ofNat 1019654320942, Int.negSucc 29942459809, Int.negSucc 434750199483, Int.negSucc 111800440458, Int.negSucc 101238057643,
    Int.ofNat 141695191408, Int.ofNat 285167063983, Int.ofNat 55736478622, Int.ofNat 209602773418, Int.ofNat 21184706486, Int.negSucc 223963130335, Int.negSucc 38898954522, Int.negSucc 297449532162,
    Int.negSucc 223172327793, Int.ofNat 354821056770, Int.ofNat 203928786238, Int.ofNat 137416424867, Int.ofNat 289407776030, Int.negSucc 496650052676, Int.negSucc 766125689201, Int.ofNat 436649154888,
    Int.ofNat 845527185700, Int.negSucc 192556699038, Int.negSucc 614496652986, Int.ofNat 16640045735, Int.ofNat 331144003415, Int.ofNat 41198543784, Int.negSucc 138916059502, Int.negSucc 37153316176,
    Int.ofNat 45381283028, Int.ofNat 20950261534, Int.negSucc 9637256469, Int.negSucc 9601761983, Int.negSucc 1550238636, Int.ofNat 2823758428, Int.ofNat 3501939336, Int.ofNat 1958794203,
    Int.negSucc 937895331, Int.negSucc 3677146029, Int.negSucc 3064912542, Int.ofNat 144070747, Int.ofNat 2230957943, Int.ofNat 2213640188, Int.ofNat 1100875049, Int.ofNat 14138843,
    Int.negSucc 469306147, Int.negSucc 492494943, Int.negSucc 336748425, Int.negSucc 178723634, Int.negSucc 79882361, Int.negSucc 30506233, Int.negSucc 10294828, Int.negSucc 3061695,
    Int.negSucc 819391, Int.negSucc 196277, Int.negSucc 42802, Int.negSucc 8515, Int.negSucc 1589, Int.negSucc 290, Int.negSucc 55, Int.negSucc 12
],
  [
    Int.negSucc 879103050701107104, Int.ofNat 1883605520911167818, Int.negSucc 2122137118381694909, Int.ofNat 2181987045998867510, Int.negSucc 1868732662871665513, Int.ofNat 1242064803647221711, Int.negSucc 555225975779989014, Int.ofNat 57446151437135731,
    Int.ofNat 159478441495112783, Int.negSucc 165641460555911666, Int.ofNat 90761784313601469, Int.negSucc 26444522702997917, Int.negSucc 1442447111285855, Int.ofNat 5477374934076305, Int.negSucc 2668852845807637, Int.ofNat 641080106564998,
    Int.negSucc 66246757953595, Int.ofNat 1167016301652, Int.ofNat 1347674368812, Int.negSucc 1509867636733, Int.negSucc 474972639185, Int.negSucc 62289811699, Int.ofNat 263811434909, Int.negSucc 35660696840,
    Int.ofNat 77702001247, Int.ofNat 175206958804, Int.ofNat 33033099742, Int.ofNat 296619045449, Int.ofNat 1496390738, Int.negSucc 237546176078, Int.negSucc 97516509798, Int.negSucc 341102798935,
    Int.negSucc 96337864558, Int.ofNat 393064750407, Int.ofNat 167727291240, Int.ofNat 133346751708, Int.ofNat 187737529661, Int.negSucc 512467228893, Int.negSucc 619253553082, Int.ofNat 450064989052,
    Int.ofNat 742408060584, Int.negSucc 194617617834, Int.negSucc 572411774173, Int.ofNat 10419950099, Int.ofNat 326081389159, Int.ofNat 49472881950, Int.negSucc 146483231212, Int.negSucc 43552215513,
    Int.ofNat 53812945368, Int.ofNat 24372265704, Int.negSucc 15702215872, Int.negSucc 10518698053, Int.ofNat 1805504618, Int.ofNat 2376258792, Int.ofNat 2482089762, Int.ofNat 2612065912,
    Int.negSucc 1257659245, Int.negSucc 4032351676, Int.negSucc 2682428933, Int.ofNat 280860178, Int.ofNat 2274094719, Int.ofNat 2211864419, Int.ofNat 996530257, Int.negSucc 33576200,
    Int.negSucc 485619535, Int.negSucc 489435016, Int.negSucc 324501205, Int.negSucc 170940151, Int.negSucc 74782403, Int.negSucc 28405723, Int.negSucc 9413641, Int.negSucc 2782036,
    Int.negSucc 732295, Int.negSucc 174011, Int.negSucc 37375, Int.negSucc 7366, Int.negSucc 1364, Int.negSucc 248, Int.negSucc 48, Int.negSucc 10
],
  [
    Int.ofNat 1506527088112095773, Int.negSucc 2954209071800532096, Int.ofNat 2718475216049271140, Int.negSucc 2210073109377095662, Int.ofNat 1450193141278014228, Int.negSucc 629800423397615842, Int.negSucc 1533290958403128, Int.ofNat 303508491326207468,
    Int.negSucc 316168080452054561, Int.ofNat 190638592066127468, Int.negSucc 66313835300374547, Int.ofNat 1703269123310364, Int.ofNat 13004393693712996, Int.negSucc 8063429934591150, Int.ofNat 2420090999702989, Int.negSucc 288480736577788,
    Int.negSucc 23722916133171, Int.ofNat 4390349116848, Int.negSucc 2015822676560, Int.ofNat 1172788360522, Int.ofNat 685229870740, Int.negSucc 239397680656, Int.negSucc 193111746430, Int.negSucc 204274906965,
    Int.ofNat 181710809629, Int.ofNat 298332354241, Int.ofNat 105656127531, Int.ofNat 197077297720, Int.negSucc 90935755935, Int.negSucc 246520901306, Int.negSucc 53713231259, Int.negSucc 276923158819,
    Int.negSucc 109302438970, Int.ofNat 379482541095, Int.ofNat 165177971044, Int.ofNat 136759300356, Int.ofNat 209283206098, Int.negSucc 591268632526, Int.negSucc 657500219760, Int.ofNat 599274565681,
    Int.ofNat 783875418728, Int.negSucc 348357737057, Int.negSucc 604131288254, Int.ofNat 121718141854, Int.ofNat 343706664991, Int.negSucc 13601087106, Int.negSucc 152876256184, Int.negSucc 13742343602,
    Int.ofNat 53929420644, Int.ofNat 12437817071, Int.negSucc 13471681029, Int.negSucc 7099584860, Int.negSucc 412976158, Int.ofNat 2574366521, Int.ofNat 3705249702, Int.ofNat 1654421877,
    Int.negSucc 1626903754, Int.negSucc 3755521188, Int.negSucc 2681302076, Int.ofNat 542061839, Int.ofNat 2401033534, Int.ofNat 2106149973, Int.ofNat 917382210, Int.negSucc 100812070,
    Int.negSucc 505366608, Int.negSucc 479661302, Int.negSucc 312538845, Int.negSucc 160225562, Int.negSucc 69398983, Int.negSucc 25825551, Int.negSucc 8469992, Int.negSucc 2459189,
    Int.negSucc 639374, Int.negSucc 149484, Int.negSucc 31645, Int.negSucc 6160, Int.negSucc 1127, Int.negSucc 206, Int.negSucc 40, Int.negSucc 9
],
  [
    Int.negSucc 1074999528747935568, Int.ofNat 2016064680559460390, Int.negSucc 1619210503280544745, Int.ofNat 1008274807848487550, Int.negSucc 323559721397511888, Int.negSucc 232880526499010964, Int.ofNat 508465542984929050, Int.negSucc 494734948228889889,
    Int.ofNat 315453483223816894, Int.negSucc 124609127633047502, Int.ofNat 10492602594673568, Int.ofNat 24046212972850205, Int.negSucc 18463880156954009, Int.ofNat 6758605929780407, Int.negSucc 1018290117683711, Int.negSucc 132847556128086,
    Int.ofNat 47138376272514, Int.ofNat 7306101131632, Int.ofNat 1980162613709, Int.negSucc 1051592213202, Int.negSucc 1394894519140, Int.negSucc 409702093565, Int.ofNat 361139826123, Int.ofNat 149085724559,
    Int.ofNat 219424776819, Int.ofNat 133599333317, Int.negSucc 25468743361, Int.ofNat 253504150026, Int.negSucc 73592013956, Int.negSucc 219660609569, Int.negSucc 103603642861, Int.negSucc 374029490762,
    Int.ofNat 25151937142, Int.ofNat 458634281030, Int.ofNat 125950615847, Int.ofNat 145111807620, Int.ofNat 54544003689, Int.negSucc 669076981800, Int.negSucc 407249252544, Int.ofNat 685805627595,
    Int.ofNat 573755913888, Int.negSucc 404068440496, Int.negSucc 484903771663, Int.ofNat 143221815050, Int.ofNat 295540934962, Int.negSucc 14979463374, Int.negSucc 140633668993, Int.negSucc 19115859488,
    Int.ofNat 54743121285, Int.ofNat 17581274316, Int.negSucc 17394304684, Int.negSucc 9855349370, Int.ofNat 2962424583, Int.ofNat 3220630352, Int.ofNat 2176994506, Int.ofNat 1965818779,
    Int.negSucc 1719494962, Int.negSucc 4183447868, Int.negSucc 2249902699, Int.ofNat 821893559, Int.ofNat 2415229693, Int.ofNat 2065324846, Int.ofNat 785982825, Int.negSucc 170813237,
    Int.negSucc 519486885, Int.negSucc 471587616, Int.negSucc 295528517, Int.negSucc 149126965, Int.negSucc 63046109, Int.negSucc 23115709, Int.negSucc 7437630, Int.negSucc 2123419,
    Int.negSucc 542866, Int.negSucc 124451, Int.negSucc 25966, Int.negSucc 4952, Int.negSucc 903, Int.negSucc 164, Int.negSucc 33, Int.negSucc 7
]
]

private def c2_LL_5_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 206156857534835105, Int.negSucc 313254598600815570, Int.ofNat 44729016162820702, Int.ofNat 304904422509277062, Int.negSucc 601949611416786653, Int.ofNat 724658897524104976, Int.negSucc 636606609759973667, Int.ofNat 410365244484068174,
    Int.negSucc 172560988622466283, Int.ofNat 17337834779402578, Int.ofNat 38411957431862967, Int.negSucc 33792986283681658, Int.ofNat 14431297436542320, Int.negSucc 2679798865363533, Int.negSucc 391677578221018, Int.ofNat 239070817613230,
    Int.ofNat 24490992550153, Int.negSucc 16615220535919, Int.negSucc 7256608173696, Int.ofNat 4239551396, Int.ofNat 1508861288255, Int.ofNat 567851109602, Int.negSucc 79262118850, Int.negSucc 356830355066,
    Int.ofNat 139535749729, Int.ofNat 246363116851, Int.ofNat 181579634138, Int.ofNat 189527541954, Int.negSucc 230251246664, Int.negSucc 266267861189, Int.negSucc 93858176099, Int.negSucc 219735221783,
    Int.ofNat 79937092888, Int.ofNat 379936994705, Int.ofNat 97490058467, Int.ofNat 114973480958, Int.ofNat 60430899298, Int.negSucc 651638965541, Int.negSucc 427615655398, Int.ofNat 749557504673,
    Int.ofNat 616098713964, Int.negSucc 514743768525, Int.negSucc 531432113647, Int.ofNat 244329007582, Int.ofNat 330106065275, Int.negSucc 81866773726, Int.negSucc 159460545607, Int.ofNat 17077528168,
    Int.ofNat 61842533764, Int.ofNat 573606090, Int.negSucc 18123192201, Int.negSucc 3289455925, Int.ofNat 1371980698, Int.ofNat 1999951351, Int.ofNat 3739266888, Int.ofNat 1249165683,
    Int.negSucc 2526565332, Int.negSucc 3771359268, Int.negSucc 2052955093, Int.ofNat 1064295189, Int.ofNat 2556030076, Int.ofNat 1917407061, Int.ofNat 661414885, Int.negSucc 242265537,
    Int.negSucc 538693652, Int.negSucc 455111690, Int.negSucc 278225716, Int.negSucc 136134889, Int.negSucc 56428070, Int.negSucc 20253061, Int.negSucc 6377859, Int.negSucc 1789479,
    Int.negSucc 446298, Int.negSucc 100773, Int.negSucc 20451, Int.negSucc 3867, Int.negSucc 692, Int.negSucc 128, Int.negSucc 26, Int.negSucc 6
],
  [
    Int.ofNat 359802467723967428, Int.negSucc 748420757509943368, Int.ofNat 812881673468404023, Int.negSucc 855437043010641527, Int.ofNat 811297598559404027, Int.negSucc 651292127179539284, Int.ofNat 410243960496565460, Int.negSucc 170400525433765806,
    Int.ofNat 7284920923361611, Int.ofNat 56357321955244423, Int.negSucc 51057724730801134, Int.ofNat 24127483246419384, Int.negSucc 5199696857579638, Int.negSucc 835273977697075, Int.ofNat 716414619621719, Int.ofNat 15473429726087,
    Int.negSucc 92341307397311, Int.negSucc 4434075596039, Int.ofNat 12744780372892, Int.ofNat 3203213562263, Int.negSucc 1772333699572, Int.negSucc 1395851102508, Int.ofNat 21408095212, Int.ofNat 350288586633,
    Int.ofNat 483925790877, Int.ofNat 141929924252, Int.negSucc 93395760500, Int.ofNat 113082885391, Int.negSucc 182174637008, Int.negSucc 163794068250, Int.negSucc 80372682438, Int.negSucc 355840301962,
    Int.ofNat 160694673382, Int.ofNat 481294032343, Int.ofNat 68173632418, Int.ofNat 145126995432, Int.negSucc 123954932706, Int.negSucc 802306068505, Int.negSucc 91342661950, Int.ofNat 927303722522,
    Int.ofNat 293583721969, Int.negSucc 644505227609, Int.negSucc 316760172026, Int.ofNat 309832155137, Int.ofNat 220846768716, Int.negSucc 102783712791, Int.negSucc 115230241737, Int.ofNat 17383172060,
    Int.ofNat 48322664500, Int.ofNat 5924748777, Int.negSucc 16730539518, Int.negSucc 7830244351, Int.ofNat 3601708955, Int.ofNat 4108120904, Int.ofNat 1878422868, Int.ofNat 920685395,
    Int.negSucc 2285553463, Int.negSucc 4148661617, Int.negSucc 1610095567, Int.ofNat 1477145985, Int.ofNat 2512543060, Int.ofNat 1814280579, Int.ofNat 512048829, Int.negSucc 325134295,
    Int.negSucc 544288929, Int.negSucc 439399357, Int.negSucc 257030205, Int.negSucc 122604605, Int.negSucc 49561081, Int.negSucc 17324391, Int.negSucc 5356534, Int.negSucc 1458585,
    Int.negSucc 358273, Int.negSucc 78176, Int.negSucc 15685, Int.negSucc 2870, Int.negSucc 518, Int.negSucc 96, Int.negSucc 20, Int.negSucc 5
],
  [
    Int.negSucc 412891681573784068, Int.ofNat 810905327325333278, Int.negSucc 758888014204294648, Int.ofNat 654419225985988991, Int.negSucc 491874310519998109, Int.ofNat 292443424398494341, Int.negSucc 103574952908697218, Int.negSucc 25579327992411165,
    Int.ofNat 75155899422669389, Int.negSucc 64363707493480758, Int.ofNat 31940871304353666, Int.negSucc 7445560305889888, Int.negSucc 1485824222243527, Int.ofNat 1483334093550118, Int.negSucc 59270754450093, Int.negSucc 254208786560417,
    Int.ofNat 39665843703397, Int.ofNat 43867760464405, Int.negSucc 7315164144310, Int.negSucc 8661769092016, Int.negSucc 215967818326, Int.ofNat 1878788408932, Int.ofNat 759952641094, Int.negSucc 290347911196,
    Int.negSucc 35849944346, Int.ofNat 18876193000, Int.ofNat 223109750781, Int.ofNat 190296772118, Int.negSucc 334502100699, Int.negSucc 254107814935, Int.negSucc 170246931899, Int.negSucc 120916654417,
    Int.ofNat 337177133477, Int.ofNat 332963920648, Int.ofNat 1843072327, Int.ofNat 52652585561, Int.negSucc 173309546663, Int.negSucc 601928883574, Int.negSucc 30246635418, Int.ofNat 794091830894,
    Int.ofNat 282065945540, Int.negSucc 619091243199, Int.negSucc 345840397564, Int.ofNat 342993938655, Int.ofNat 259129114510, Int.negSucc 144901110547, Int.negSucc 143683995434, Int.ofNat 48337020405,
    Int.ofNat 63468997062, Int.negSucc 12469707593, Int.negSucc 22078784675, Int.ofNat 1347962487, Int.ofNat 3740571394, Int.ofNat 1099972921, Int.ofNat 3350248622, Int.ofNat 739742906,
    Int.negSucc 3493312988, Int.negSucc 3629481473, Int.negSucc 1139181927, Int.ofNat 1654623821, Int.ofNat 2614435526, Int.ofNat 1623086597, Int.ofNat 346447964, Int.negSucc 388962532,
    Int.negSucc 555025572, Int.negSucc 415055907, Int.negSucc 234893951, Int.negSucc 108518820, Int.negSucc 42501702, Int.negSucc 14560365, Int.negSucc 4346053, Int.negSucc 1165531,
    Int.negSucc 274988, Int.negSucc 59284, Int.negSucc 11388, Int.negSucc 2083, Int.negSucc 368, Int.negSucc 72, Int.negSucc 16, Int.negSucc 4
],
  [
    Int.ofNat 205944241313968819, Int.negSucc 390517940896330523, Int.ofNat 327760004466333158, Int.negSucc 230125799402266138, Int.ofNat 114078674959209683, Int.negSucc 6503888209608395, Int.negSucc 64640606743673114, Int.ofNat 85882198336913803,
    Int.negSucc 67002641546734522, Int.ofNat 33380367057597212, Int.negSucc 7760547664001907, Int.negSucc 2295345259263036, Int.ofNat 2260406517948576, Int.negSucc 150639247123140, Int.negSucc 495063091422820, Int.ofNat 149970044802145,
    Int.ofNat 87457714867946, Int.negSucc 45864255664785, Int.negSucc 15903692092838, Int.ofNat 9866814153365, Int.ofNat 3910176166622, Int.negSucc 1512261763175, Int.negSucc 1267414937835, Int.ofNat 64080626480,
    Int.ofNat 731586311915, Int.ofNat 298616217518, Int.negSucc 71277797934, Int.negSucc 141166395822, Int.negSucc 331619000356, Int.negSucc 85567131974, Int.negSucc 6359496771, Int.negSucc 212394238176,
    Int.ofNat 268759664049, Int.ofNat 394059742753, Int.negSucc 5966469124, Int.ofNat 108484824260, Int.negSucc 300766172078, Int.negSucc 802432631830, Int.ofNat 279527954580, Int.ofNat 1049816818402,
    Int.negSucc 75370645008, Int.negSucc 827711921865, Int.negSucc 68598648529, Int.ofNat 465946762640, Int.ofNat 94828890284, Int.negSucc 197961826927, Int.negSucc 63899084969, Int.ofNat 62445087638,
    Int.ofNat 30851588822, Int.negSucc 10857472869, Int.negSucc 11935858526, Int.negSucc 3709409732, Int.ofNat 3017330506, Int.ofNat 4666970293, Int.ofNat 1721848276, Int.negSucc 544273434,
    Int.negSucc 2901238740, Int.negSucc 3741432310, Int.negSucc 745737368, Int.ofNat 2145646184, Int.ofNat 2493307065, Int.ofNat 1437259780, Int.ofNat 193985760, Int.negSucc 469975569,
    Int.negSucc 546724941, Int.negSucc 389924100, Int.negSucc 210873093, Int.negSucc 93861455, Int.negSucc 35902379, Int.negSucc 11809138, Int.negSucc 3470204, Int.negSucc 888620,
    Int.negSucc 207195, Int.negSucc 42401, Int.negSucc 8104, Int.negSucc 1420, Int.negSucc 258, Int.negSucc 52, Int.negSucc 12, Int.negSucc 3
],
  [
    Int.negSucc 28234497676832214, Int.ofNat 45518913261928035, Int.negSucc 15600952264886760, Int.negSucc 24576224597990681, Int.ofNat 61764793086306498, Int.negSucc 82332246958013658, Int.ofNat 79047658838227493, Int.negSucc 56114444142296121,
    Int.ofNat 27058288035087343, Int.negSucc 5612322203839117, Int.negSucc 2940828073846077, Int.ofNat 2560103694704446, Int.negSucc 104550786051840, Int.negSucc 757197106432728, Int.ofNat 292880212459346, Int.ofNat 136673202288232,
    Int.negSucc 119340846210596, Int.negSucc 12535350887954, Int.ofNat 32222590088642, Int.ofNat 551429582532, Int.negSucc 7982672359020, Int.negSucc 545172793196, Int.ofNat 2021224846629, Int.ofNat 727416211046,
    Int.negSucc 50283630791, Int.negSucc 429959382748, Int.ofNat 57353090215, Int.ofNat 142968235095, Int.negSucc 304073812970, Int.negSucc 146768869754, Int.negSucc 255033611890, Int.negSucc 10548314389,
    Int.ofNat 584186297395, Int.ofNat 228843054225, Int.negSucc 99008033119, Int.negSucc 56818672019, Int.negSucc 463782826606, Int.negSucc 378799733193, Int.ofNat 514440112077, Int.ofNat 634451299977,
    Int.negSucc 230204501232, Int.negSucc 571735600899, Int.negSucc 18224043662, Int.ofNat 359108542186, Int.ofNat 104284299359, Int.negSucc 172613078468, Int.negSucc 89275453216, Int.ofNat 67134360529,
    Int.ofNat 51213171113, Int.negSucc 21878902350, Int.negSucc 22670749898, Int.ofNat 5301882241, Int.ofNat 6215039347, Int.ofNat 181525576, Int.ofNat 2288730716, Int.ofNat 76172668,
    Int.negSucc 4264929959, Int.negSucc 3211216113, Int.ofNat 34423487, Int.ofNat 2217498035, Int.ofNat 2487263656, Int.ofNat 1213160777, Int.ofNat 3297058, Int.negSucc 513990945,
    Int.negSucc 541249290, Int.negSucc 358201829, Int.negSucc 185420981, Int.negSucc 80080197, Int.negSucc 29244905, Int.negSucc 9458417, Int.negSucc 2638102, Int.negSucc 667951,
    Int.negSucc 146750, Int.negSucc 29832, Int.negSucc 5367, Int.negSucc 955, Int.negSucc 173, Int.negSucc 37, Int.negSucc 9, Int.negSucc 2
],
  [
    Int.negSucc 31458032830266216, Int.ofNat 64868251705139572, Int.negSucc 69184746092224467, Int.ofNat 71850116013139410, Int.negSucc 68212723335525241, Int.ofNat 55768670696128595, Int.negSucc 36481168145672833, Int.ofNat 16491290419450756,
    Int.negSucc 2466371108305584, Int.negSucc 2878526075245353, Int.ofNat 2069593065444220, Int.ofNat 160913154763528, Int.negSucc 927354442691802, Int.ofNat 367730944162126, Int.ofNat 197529293998121, Int.negSucc 209822990699943,
    Int.ofNat 2836017534456, Int.ofNat 65639479351237, Int.negSucc 15028177198134, Int.negSucc 16426896585658, Int.ofNat 5274551204821, Int.ofNat 4639068611756, Int.negSucc 1060183463746, Int.negSucc 1255405135281,
    Int.ofNat 216831381321, Int.ofNat 482277244250, Int.ofNat 211795512576, Int.negSucc 364280887156, Int.negSucc 476711206821, Int.negSucc 58764089228, Int.ofNat 95180388477, Int.ofNat 117916467890,
    Int.ofNat 308520112671, Int.ofNat 145793105284, Int.negSucc 98331587974, Int.negSucc 1760185154, Int.negSucc 379596457584, Int.negSucc 525025580334, Int.ofNat 568913784282, Int.ofNat 870242837294,
    Int.negSucc 424493126088, Int.negSucc 806202541892, Int.ofNat 199917395311, Int.ofNat 524875969515, Int.negSucc 58314180115, Int.negSucc 261440004251, Int.ofNat 6057282652, Int.ofNat 102666021009,
    Int.ofNat 3728289302, Int.negSucc 29782266819, Int.negSucc 2847276681, Int.ofNat 2631712679, Int.ofNat 873615699, Int.ofNat 4377930195, Int.ofNat 1792958311, Int.negSucc 2270311541,
    Int.negSucc 3463686822, Int.negSucc 2800985240, Int.ofNat 312451507, Int.ofNat 2672218862, Int.ofNat 2284808128, Int.ofNat 940877750, Int.negSucc 132626655, Int.negSucc 574886991,
    Int.negSucc 516348516, Int.negSucc 323943001, Int.negSucc 160706554, Int.negSucc 65882225, Int.negSucc 23591436, Int.negSucc 7197895, Int.negSucc 1985566, Int.negSucc 470458,
    Int.negSucc 102687, Int.negSucc 19401, Int.negSucc 3514, Int.negSucc 601, Int.negSucc 116, Int.negSucc 27, Int.negSucc 6, Int.negSucc 2
],
  [
    Int.ofNat 24553196550385620, Int.negSucc 48080331406676212, Int.ofNat 44693590220116781, Int.negSucc 38341634194424557, Int.ofNat 28942071281440391, Int.negSucc 17734146677937716, Int.ofNat 7306971423461069, Int.negSucc 391524840747383,
    Int.negSucc 1934743603681404, Int.ofNat 1036928843917852, Int.ofNat 473914607118150, Int.negSucc 874174260064640, Int.ofNat 283638527844493, Int.ofNat 272133725149850, Int.negSucc 274939436685768, Int.ofNat 12457070066276,
    Int.ofNat 103729632109048, Int.negSucc 40680316901897, Int.negSucc 24484851358348, Int.ofNat 18528314569824, Int.ofNat 4795996934320, Int.negSucc 5679522982309, Int.negSucc 1300740873452, Int.ofNat 1833493911040,
    Int.ofNat 947655540707, Int.negSucc 569080338734, Int.negSucc 439166760427, Int.negSucc 138168755296, Int.negSucc 120048498733, Int.ofNat 121115140811, Int.negSucc 224175033516, Int.ofNat 53275661507,
    Int.ofNat 638912660594, Int.ofNat 76774496399, Int.negSucc 159820121764, Int.negSucc 173723116972, Int.negSucc 686827741251, Int.negSucc 6487981671, Int.ofNat 1032410051104, Int.ofNat 247389704377,
    Int.negSucc 799539300610, Int.negSucc 323158826412, Int.ofNat 400745263298, Int.ofNat 247443282225, Int.negSucc 125694481602, Int.negSucc 136422830024, Int.ofNat 8913965740, Int.ofNat 59100000790,
    Int.ofNat 19306847273, Int.negSucc 21419027888, Int.negSucc 16703644874, Int.ofNat 6212449535, Int.ofNat 7745737268, Int.negSucc 101483351, Int.ofNat 472541676, Int.negSucc 846576484,
    Int.negSucc 4480887385, Int.negSucc 2394490823, Int.ofNat 1326936561, Int.ofNat 2616251367, Int.ofNat 2107654504, Int.ofNat 706793306, Int.negSucc 318790127, Int.negSucc 589430569,
    Int.negSucc 489955463, Int.negSucc 287366021, Int.negSucc 134493750, Int.negSucc 53767659, Int.negSucc 18049669, Int.negSucc 5444196, Int.negSucc 1395893, Int.negSucc 328856,
    Int.negSucc 66061, Int.negSucc 12508, Int.negSucc 2108, Int.negSucc 378, Int.negSucc 77, Int.negSucc 19, Int.negSucc 5, Int.negSucc 1
],
  [
    Int.negSucc 8957831360530625, Int.ofNat 17051287983622490, Int.negSucc 14547873637341571, Int.ofNat 10746021942988239, Int.negSucc 6356259294865918, Int.ofNat 2421003297760469, Int.ofNat 61313308713743, Int.negSucc 724223304773715,
    Int.ofNat 150286447166316, Int.ofNat 534605459996676, Int.negSucc 564477195483086, Int.ofNat 66326447101964, Int.ofNat 324159014328574, Int.negSucc 267758704933900, Int.negSucc 7922274328082, Int.ofNat 137307589145897,
    Int.negSucc 63453908529464, Int.negSucc 31956001034940, Int.ofNat 36308873184028, Int.ofNat 1535453438918, Int.negSucc 13020417134170, Int.ofNat 1798757698992, Int.ofNat 4169126276144, Int.negSucc 228868732962,
    Int.negSucc 1413875506521, Int.negSucc 213112397441, Int.ofNat 566199062245, Int.negSucc 211858959999, Int.negSucc 390898663317, Int.negSucc 143861854214, Int.ofNat 101074293299, Int.ofNat 554298688832,
    Int.ofNat 275262567350, Int.negSucc 213144765470, Int.negSucc 200110784207, Int.negSucc 207149818133, Int.negSucc 261292034957, Int.ofNat 107275905649, Int.ofNat 591769800579, Int.ofNat 247044863661,
    Int.negSucc 572047639512, Int.negSucc 432896518441, Int.ofNat 365042701837, Int.ofNat 380834832299, Int.negSucc 173648657537, Int.negSucc 235595046842, Int.ofNat 66609489029, Int.ofNat 113422621232,
    Int.negSucc 22639655276, Int.negSucc 42876104017, Int.ofNat 7254416600, Int.ofNat 9787644223, Int.negSucc 2075435743, Int.ofNat 2810640585, Int.ofNat 1924789983, Int.negSucc 3845401979,
    Int.negSucc 3776065101, Int.negSucc 1294359316, Int.ofNat 1448207089, Int.ofNat 2873110422, Int.ofNat 1840784543, Int.ofNat 375017568, Int.negSucc 417515841, Int.negSucc 613290896,
    Int.negSucc 449793967, Int.negSucc 247092204, Int.negSucc 111623106, Int.negSucc 41567261, Int.negSucc 13771027, Int.negSucc 3834187, Int.negSucc 978355, Int.negSucc 210369,
    Int.negSucc 42293, Int.negSucc 7281, Int.negSucc 1265, Int.negSucc 229, Int.negSucc 50, Int.negSucc 14, Int.negSucc 3, Int.negSucc 1
]
]

private def c2_LL_5_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 2024940109002159, Int.negSucc 3745179794152255, Int.ofNat 2916121319795637, Int.negSucc 1805512365334257, Int.ofNat 759867088452225, Int.negSucc 101506578860909, Int.negSucc 47100323770945, Int.negSucc 135828993324481,
    Int.ofNat 287493607968484, Int.negSucc 167720640434870, Int.negSucc 125695587763319, Int.ofNat 288102477272290, Int.negSucc 171488147908007, Int.negSucc 59670022477192, Int.ofNat 152316716582599, Int.negSucc 65727393305531,
    Int.negSucc 42418158919508, Int.ofNat 52763176563087, Int.negSucc 3289930589726, Int.negSucc 20940225838252, Int.ofNat 7566514272484, Int.ofNat 6483411885882, Int.negSucc 3565178035967, Int.negSucc 1806037062520,
    Int.ofNat 1287472266934, Int.ofNat 672409430377, Int.negSucc 577343172259, Int.negSucc 704110171600, Int.negSucc 46623744309, Int.ofNat 430968849026, Int.ofNat 112886243587, Int.ofNat 68737066638,
    Int.ofNat 297994880439, Int.negSucc 109423990288, Int.negSucc 150998273074, Int.negSucc 192047743002, Int.negSucc 604996932227, Int.ofNat 334158658539, Int.ofNat 1155257014986, Int.negSucc 217525671059,
    Int.negSucc 1109389612533, Int.ofNat 49806974342, Int.ofNat 722227790680, Int.ofNat 31884920983, Int.negSucc 347931311578, Int.negSucc 37955783865, Int.ofNat 125015661316, Int.ofNat 20835339951,
    Int.negSucc 28232020163, Int.negSucc 8117665138, Int.negSucc 2768754589, Int.ofNat 2361700940, Int.ofNat 6969535139, Int.ofNat 889430201, Int.negSucc 1810825029, Int.negSucc 2100727122,
    Int.negSucc 3798977031, Int.negSucc 1110062950, Int.ofNat 2463925190, Int.ofNat 2693844087, Int.ofNat 1471804081, Int.ofNat 163201253, Int.negSucc 560737165, Int.negSucc 594544114,
    Int.negSucc 403603478, Int.negSucc 209882418, Int.negSucc 87741170, Int.negSucc 32121334, Int.negSucc 9753399, Int.negSucc 2703819, Int.negSucc 624811, Int.negSucc 134512,
    Int.negSucc 24205, Int.negSucc 4246, Int.negSucc 700, Int.negSucc 139, Int.negSucc 36, Int.negSucc 9, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.negSucc 329039840118558, Int.ofNat 591282273626439, Int.negSucc 420093876507202, Int.ofNat 218659734504989, Int.negSucc 69595767663215, Int.ofNat 13877287147933, Int.negSucc 20723857614129, Int.ofNat 10612387504290,
    Int.ofNat 63229823755037, Int.negSucc 153068091709748, Int.ofNat 154441681447961, Int.negSucc 35729070698277, Int.negSucc 103158028605868, Int.ofNat 129856170012150, Int.negSucc 37467512379636, Int.negSucc 57036998305974,
    Int.ofNat 60484471576267, Int.negSucc 4113681229619, Int.negSucc 28445907483969, Int.ofNat 14369756910300, Int.ofNat 7703470575231, Int.negSucc 7915851526307, Int.negSucc 1262227569078, Int.ofNat 3599054857644,
    Int.ofNat 11065228774, Int.negSucc 1613834906697, Int.negSucc 194981645516, Int.ofNat 191966238425, Int.ofNat 258830254818, Int.negSucc 122705521503, Int.negSucc 115443407070, Int.ofNat 719014143804,
    Int.ofNat 185775774755, Int.negSucc 459919325193, Int.negSucc 247776001528, Int.negSucc 433811326847, Int.ofNat 27640182662, Int.ofNat 898174746524, Int.ofNat 273610515880, Int.negSucc 692974038572,
    Int.negSucc 386560437029, Int.ofNat 273570866986, Int.ofNat 307549793581, Int.negSucc 2080847612, Int.negSucc 174532515979, Int.negSucc 80646257642, Int.ofNat 78457716452, Int.ofNat 69672418126,
    Int.negSucc 30942105339, Int.negSucc 38802109195, Int.ofNat 11628360290, Int.ofNat 14323353456, Int.negSucc 3658976949, Int.ofNat 60048492, Int.ofNat 1541170199, Int.negSucc 4656897800,
    Int.negSucc 3519477452, Int.ofNat 572250503, Int.ofNat 2432097701, Int.ofNat 2602806269, Int.ofNat 1176731164, Int.negSucc 166134749, Int.negSucc 606504122, Int.negSucc 572949114,
    Int.negSucc 353864225, Int.negSucc 169128865, Int.negSucc 68992540, Int.negSucc 22978941, Int.negSucc 6944344, Int.negSucc 1729877, Int.negSucc 400699, Int.negSucc 76332,
    Int.negSucc 13902, Int.negSucc 2201, Int.negSucc 395, Int.negSucc 90, Int.negSucc 23, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 9107828676008, Int.negSucc 7813090147994, Int.negSucc 17755576996795, Int.ofNat 43567339495852, Int.negSucc 58295752582175, Int.ofNat 60656071258825, Int.negSucc 60663892532933, Int.ofNat 62203205931291,
    Int.negSucc 53527685183801, Int.ofNat 13727967104394, Int.ofNat 50330449687022, Int.negSucc 93813203394671, Int.ofNat 69491131405225, Int.ofNat 7292199456085, Int.negSucc 64919301948085, Int.ofNat 51424699391315,
    Int.ofNat 4267101937488, Int.negSucc 34715813720910, Int.ofNat 18528786217074, Int.ofNat 9043127427143, Int.negSucc 12646692736763, Int.ofNat 561928195737, Int.ofNat 5635565840394, Int.negSucc 1472698700740,
    Int.negSucc 2498106733555, Int.ofNat 805888926627, Int.ofNat 639861634831, Int.negSucc 510549976496, Int.negSucc 290563604206, Int.ofNat 260009892331, Int.ofNat 653319851947, Int.ofNat 168491767332,
    Int.negSucc 359181398712, Int.negSucc 303220014680, Int.negSucc 125962829886, Int.negSucc 18314479197, Int.negSucc 8683445851, Int.ofNat 376537525939, Int.ofNat 501944113481, Int.negSucc 453218988446,
    Int.negSucc 759681865489, Int.ofNat 318174837674, Int.ofNat 655183516480, Int.negSucc 160312610871, Int.negSucc 402997179346, Int.ofNat 65940510872, Int.ofNat 191158803916, Int.negSucc 26221095547,
    Int.negSucc 69655331937, Int.ofNat 11241347488, Int.ofNat 15126278099, Int.negSucc 4705336222, Int.ofNat 3191084991, Int.ofNat 2921102411, Int.negSucc 3830119932, Int.negSucc 3487666533,
    Int.negSucc 2109410536, Int.ofNat 550904178, Int.ofNat 3093976118, Int.ofNat 2328920878, Int.ofNat 672514446, Int.negSucc 321652230, Int.negSucc 673181772, Int.negSucc 525290286,
    Int.negSucc 295803689, Int.negSucc 136066911, Int.negSucc 50112419, Int.negSucc 16580041, Int.negSucc 4466171, Int.negSucc 1116615, Int.negSucc 226704, Int.negSucc 43600,
    Int.negSucc 6925, Int.negSucc 1166, Int.negSucc 224, Int.negSucc 56, Int.negSucc 18, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 10718366089105, Int.negSucc 21765023326656, Int.ofNat 20916788930180, Int.negSucc 17851168531265, Int.ofNat 10608759817081, Int.negSucc 894182627604, Int.negSucc 10967428105712, Int.ofNat 23844022754255,
    Int.negSucc 38238533734635, Int.ofNat 46893776932367, Int.negSucc 38170146332252, Int.ofNat 4591845585466, Int.ofNat 36726567541835, Int.negSucc 52702203774449, Int.ofNat 26070420842432, Int.ofNat 17929136805202,
    Int.negSucc 35569331525144, Int.ofNat 15605658251340, Int.ofNat 12355091934326, Int.negSucc 16347493785395, Int.ofNat 2031051565357, Int.ofNat 7715715147506, Int.negSucc 3845671849524, Int.negSucc 2567635423240,
    Int.ofNat 2125266258036, Int.ofNat 505671557481, Int.negSucc 1262937254044, Int.negSucc 387412072839, Int.ofNat 845837591460, Int.ofNat 460164024043, Int.negSucc 264921339765, Int.ofNat 154162125261,
    Int.negSucc 26593551162, Int.negSucc 342052864826, Int.negSucc 101313410960, Int.negSucc 417974097975, Int.ofNat 231714620497, Int.ofNat 1224375580715, Int.negSucc 157912223005, Int.negSucc 1342758383929,
    Int.ofNat 16761845556, Int.ofNat 931744612122, Int.ofNat 53125283115, Int.negSucc 456830994216, Int.negSucc 50335676560, Int.ofNat 156275389862, Int.ofNat 26532580162, Int.negSucc 25949140627,
    Int.negSucc 10848085638, Int.negSucc 11386059764, Int.ofNat 4673735839, Int.ofNat 12147918758, Int.negSucc 1482652674, Int.negSucc 2918803701, Int.negSucc 92085833, Int.negSucc 4147719915,
    Int.negSucc 2344772225, Int.ofNat 2316363179, Int.ofNat 2944653835, Int.ofNat 1847498353, Int.ofNat 398288376, Int.negSucc 568166392, Int.negSucc 661449078, Int.negSucc 464227992,
    Int.negSucc 245158262, Int.negSucc 101004662, Int.negSucc 36793270, Int.negSucc 10758296, Int.negSucc 2911129, Int.negSucc 632324, Int.negSucc 129606, Int.negSucc 21264,
    Int.negSucc 3511, Int.negSucc 577, Int.negSucc 130, Int.negSucc 42, Int.negSucc 11, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 8094010480835, Int.negSucc 16675642085361, Int.ofNat 17105957492439, Int.negSucc 18369613205706, Int.ofNat 18911759448467, Int.negSucc 18928886489388, Int.ofNat 16423910803505, Int.negSucc 11615084696274,
    Int.ofNat 2555175243994, Int.ofNat 10094547445796, Int.negSucc 24481575074978, Int.ofNat 31653686384423, Int.negSucc 22650892970431, Int.negSucc 2310988372263, Int.ofNat 26034144150699, Int.negSucc 27316514472980,
    Int.ofNat 5892261664831, Int.ofNat 16208205735917, Int.negSucc 16447826602210, Int.ofNat 999117617858, Int.ofNat 9879915859318, Int.negSucc 5866594310740, Int.negSucc 2701702090752, Int.ofNat 3874266727712,
    Int.negSucc 437219042830, Int.negSucc 1890361856713, Int.ofNat 160081321840, Int.ofNat 1045060477230, Int.ofNat 195680477285, Int.negSucc 535589303901, Int.ofNat 546936247955, Int.ofNat 331861028161,
    Int.negSucc 707543325793, Int.negSucc 346228339470, Int.negSucc 174632201624, Int.ofNat 213114296435, Int.ofNat 886116495790, Int.ofNat 74340249548, Int.negSucc 788863148617, Int.negSucc 263797726967,
    Int.ofNat 302089726051, Int.ofNat 264390854603, Int.ofNat 54708056659, Int.negSucc 172034348514, Int.negSucc 161093319874, Int.ofNat 87641460032, Int.ofNat 129796159359, Int.negSucc 40843230954,
    Int.negSucc 70413452703, Int.ofNat 19574763367, Int.ofNat 26072621498, Int.negSucc 8922569233, Int.negSucc 2286873754, Int.ofNat 4172612212, Int.negSucc 4669593460, Int.negSucc 4284147475,
    Int.ofNat 250480022, Int.ofNat 2214617718, Int.ofNat 2940885286, Int.ofNat 1523344767, Int.negSucc 105260060, Int.negSucc 642105583, Int.negSucc 640544542, Int.negSucc 400023413,
    Int.negSucc 187614903, Int.negSucc 75821092, Int.negSucc 24187384, Int.negSucc 7104730, Int.negSucc 1655303, Int.negSucc 363423, Int.negSucc 62619, Int.negSucc 10524,
    Int.negSucc 1551, Int.negSucc 304, Int.negSucc 90, Int.negSucc 26, Int.negSucc 9, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 1219348471358, Int.negSucc 2984782707760, Int.ofNat 3493250835848, Int.negSucc 5121776816103, Int.ofNat 6771499613580, Int.negSucc 9432465710291, Int.ofNat 11757690979327, Int.negSucc 14069593485368,
    Int.ofNat 14528337111259, Int.negSucc 12421779348539, Int.ofNat 5772593776442, Int.ofNat 5178153436287, Int.negSucc 16510662946581, Int.ofNat 20791379358093, Int.negSucc 11579590805017, Int.negSucc 5495987651809,
    Int.ofNat 17317790648594, Int.negSucc 12171433637099, Int.negSucc 2365383420858, Int.ofNat 11014929973923, Int.negSucc 6047666516141, Int.negSucc 3474571794555, Int.ofNat 5376040242262, Int.negSucc 1174121288977,
    Int.negSucc 2674691208519, Int.ofNat 1264148118445, Int.ofNat 969472430756, Int.negSucc 509484397549, Int.negSucc 281023477883, Int.ofNat 820684269311, Int.ofNat 265076357401, Int.negSucc 720632001821,
    Int.negSucc 402348703513, Int.negSucc 675566364, Int.ofNat 252638700698, Int.ofNat 158317903873, Int.ofNat 77137990849, Int.ofNat 386360540467, Int.negSucc 269981510128, Int.negSucc 864124681250,
    Int.ofNat 255815607564, Int.ofNat 874785346872, Int.negSucc 159715689910, Int.negSucc 593809865442, Int.ofNat 82512893351, Int.ofNat 301070167032, Int.negSucc 42066080922, Int.negSucc 115098363471,
    Int.ofNat 21804062967, Int.ofNat 27333592617, Int.negSucc 9769254982, Int.ofNat 2514869542, Int.ofNat 4068340802, Int.negSucc 4642142005, Int.negSucc 2950990922, Int.negSucc 2209908281,
    Int.negSucc 189884841, Int.ofNat 3314196649, Int.ofNat 2701946412, Int.ofNat 791995980, Int.negSucc 306544162, Int.negSucc 744700715, Int.negSucc 581915070, Int.negSucc 319578085,
    Int.negSucc 144811600, Int.negSucc 50749747, Int.negSucc 16241363, Int.negSucc 4068648, Int.negSucc 959719, Int.negSucc 175171, Int.negSucc 30691, Int.negSucc 4309,
    Int.negSucc 733, Int.negSucc 186, Int.negSucc 55, Int.negSucc 21, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2720085186405, Int.ofNat 5185097029188, Int.negSucc 5070165248278, Int.ofNat 4378231837341, Int.negSucc 3616317363557, Int.ofNat 2094813751729, Int.negSucc 143637778622, Int.negSucc 2637434274967,
    Int.ofNat 5880169611798, Int.negSucc 9070408431792, Int.ofNat 11257900926336, Int.negSucc 10337047640955, Int.ofNat 5433183343208, Int.ofNat 3695374065649, Int.negSucc 11560634925526, Int.ofNat 12978384967230,
    Int.negSucc 4487993490615, Int.negSucc 6455379234572, Int.ofNat 10557500152940, Int.negSucc 4299259895522, Int.negSucc 4502244336679, Int.ofNat 5908016804347, Int.negSucc 1210401871024, Int.negSucc 3349287145971,
    Int.ofNat 2034154417860, Int.ofNat 1011973862033, Int.negSucc 1427978017075, Int.ofNat 173261467251, Int.ofNat 1295090290537, Int.negSucc 251693824376, Int.negSucc 563974837735, Int.negSucc 35875917058,
    Int.negSucc 239433686097, Int.ofNat 55880248489, Int.negSucc 113132359534, Int.ofNat 102342569847, Int.ofNat 1106810656387, Int.negSucc 154164771427, Int.negSucc 1569827978114, Int.ofNat 85661934660,
    Int.ofNat 1270326055757, Int.negSucc 16258179241, Int.negSucc 699145578176, Int.negSucc 6478670831, Int.ofNat 265630861959, Int.ofNat 4761408892, Int.negSucc 53712066508, Int.negSucc 2733145635,
    Int.negSucc 13868832016, Int.ofNat 4092303126, Int.ofNat 18766387779, Int.negSucc 3885663204, Int.negSucc 6081055819, Int.ofNat 2128083112, Int.negSucc 3795304892, Int.negSucc 3417854928,
    Int.ofNat 2470714909, Int.ofNat 3229731399, Int.ofNat 2000444418, Int.ofNat 476075035, Int.negSucc 649608922, Int.negSucc 731613311, Int.negSucc 495042113, Int.negSucc 255436185,
    Int.negSucc 99304260, Int.negSucc 34788807, Int.negSucc 9396942, Int.negSucc 2386830, Int.negSucc 463459, Int.negSucc 85799, Int.negSucc 12047, Int.negSucc 1855,
    Int.negSucc 373, Int.negSucc 110, Int.negSucc 45, Int.negSucc 11, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2390343559378, Int.ofNat 4755673904514, Int.negSucc 4979517213104, Int.ofNat 5131537108592, Int.negSucc 5383522037602, Int.ofNat 5462925602276, Int.negSucc 5272137124474, Int.ofNat 4661397895940,
    Int.negSucc 3171922615345, Int.ofNat 1029060255498, Int.ofNat 2319713163706, Int.negSucc 5525079708555, Int.ofNat 8322778880445, Int.negSucc 7694704414404, Int.ofNat 3712467595374, Int.ofNat 3583671712992,
    Int.negSucc 8582297717661, Int.ofNat 7691143828256, Int.negSucc 853042563866, Int.negSucc 5792996995165, Int.ofNat 5583360116227, Int.negSucc 764110915447, Int.negSucc 3702031829546, Int.ofNat 2293352829432,
    Int.ofNat 1065368302980, Int.negSucc 1908018529021, Int.ofNat 451261177366, Int.ofNat 1755672127329, Int.negSucc 779383232929, Int.negSucc 561021597957, Int.ofNat 513903657948, Int.negSucc 542703273718,
    Int.negSucc 354535827062, Int.ofNat 82206106136, Int.ofNat 316094823198, Int.ofNat 970480349582, Int.negSucc 180745506344, Int.negSucc 1236623049722, Int.negSucc 2008527851, Int.ofNat 731017840018,
    Int.ofNat 98430226425, Int.negSucc 152089363916, Int.negSucc 99837663476, Int.negSucc 130657873628, Int.ofNat 68427858861, Int.ofNat 165362066167, Int.negSucc 43247971668, Int.negSucc 106531911106,
    Int.ofNat 27876618182, Int.ofNat 45247556864, Int.negSucc 16060375005, Int.negSucc 8301238193, Int.ofNat 7769752374, Int.negSucc 4254487682, Int.negSucc 5286610979, Int.ofNat 548173300,
    Int.ofNat 2293033560, Int.ofNat 3124002334, Int.ofNat 1680695731, Int.negSucc 213633242, Int.negSucc 737374733, Int.negSucc 687199242, Int.negSucc 413634814, Int.negSucc 180926583,
    Int.negSucc 69818236, Int.negSucc 20408601, Int.negSucc 5594420, Int.negSucc 1158146, Int.negSucc 228133, Int.negSucc 33042, Int.negSucc 4864, Int.negSucc 758,
    Int.negSucc 209, Int.negSucc 89, Int.negSucc 25, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_5_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 131715833895, Int.ofNat 442825767708, Int.negSucc 559123264787, Int.ofNat 1069814509714, Int.negSucc 1460909699728, Int.ofNat 2319324278898, Int.negSucc 2882788593609, Int.ofNat 3903731974856,
    Int.negSucc 4203140744588, Int.ofNat 4671153775564, Int.negSucc 3679096713899, Int.ofNat 2343868045345, Int.ofNat 817230091039, Int.negSucc 3781438660709, Int.ofNat 6406182101991, Int.negSucc 5871200889553,
    Int.ofNat 2066487533669, Int.ofNat 3179542723941, Int.negSucc 6418222573056, Int.ofNat 3993879180946, Int.ofNat 619032861476, Int.negSucc 4122478118561, Int.ofNat 2366567788075, Int.ofNat 1120338094193,
    Int.negSucc 2091173070089, Int.ofNat 686406423566, Int.ofNat 1794679984851, Int.negSucc 1067859183081, Int.negSucc 511003901955, Int.ofNat 854098859697, Int.negSucc 647074943768, Int.negSucc 666294434059,
    Int.ofNat 241650455982, Int.ofNat 541103529444, Int.ofNat 479125947119, Int.negSucc 318544577992, Int.negSucc 256337395032, Int.ofNat 65583039283, Int.negSucc 462544587192, Int.ofNat 81641588109,
    Int.ofNat 844339054736, Int.negSucc 114196484800, Int.negSucc 741887284526, Int.ofNat 95454867098, Int.ofNat 446545901661, Int.negSucc 68117633141, Int.negSucc 197809330103, Int.ofNat 42821637761,
    Int.ofNat 58934480588, Int.negSucc 21355298280, Int.negSucc 3996659684, Int.ofNat 7913321817, Int.negSucc 5486108066, Int.negSucc 3266211794, Int.negSucc 1481922524, Int.negSucc 475974969,
    Int.ofNat 3584568110, Int.ofNat 2988841711, Int.ofNat 643591005, Int.negSucc 445156951, Int.negSucc 830895673, Int.negSucc 608530176, Int.negSucc 306060055, Int.negSucc 131197325,
    Int.negSucc 41703459, Int.negSucc 12369564, Int.negSucc 2733999, Int.negSucc 575034, Int.negSucc 87337, Int.negSucc 12883, Int.negSucc 1623, Int.negSucc 378,
    Int.negSucc 165, Int.negSucc 51, Int.negSucc 20, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1288040835337, Int.negSucc 2268606834571, Int.ofNat 2481295323328, Int.negSucc 2037634567937, Int.ofNat 2093143071234, Int.negSucc 1380885776534, Int.ofNat 1129777500434, Int.ofNat 5362421310,
    Int.negSucc 679347642961, Int.ofNat 2167174482184, Int.negSucc 2980611442524, Int.ofNat 4019060595300, Int.negSucc 3799968799057, Int.ofNat 2728027696741, Int.negSucc 262905212026, Int.negSucc 2831889169879,
    Int.ofNat 4652782312626, Int.negSucc 4418727499942, Int.ofNat 773086457122, Int.ofNat 2626087340227, Int.negSucc 4151589018623, Int.ofNat 1619229262602, Int.ofNat 1736207952546, Int.negSucc 2461521042842,
    Int.ofNat 887426555444, Int.ofNat 1762987693848, Int.negSucc 1358144737116, Int.negSucc 140847007400, Int.ofNat 922485570746, Int.negSucc 803002711204, Int.negSucc 656557209707, Int.ofNat 188117382751,
    Int.ofNat 537284888495, Int.ofNat 223975600458, Int.negSucc 333491993165, Int.ofNat 553736903030, Int.ofNat 100372424164, Int.negSucc 1489424003058, Int.ofNat 40433431092, Int.ofNat 1629441869705,
    Int.negSucc 83690530286, Int.negSucc 1127749889075, Int.ofNat 78922532964, Int.ofNat 544447452305, Int.negSucc 57416131532, Int.negSucc 174331093259, Int.ofNat 31106123938, Int.ofNat 17771523453,
    Int.negSucc 8786592457, Int.ofNat 18860620374, Int.negSucc 2224487318, Int.negSucc 10550682179, Int.ofNat 3512115600, Int.negSucc 2391048534, Int.negSucc 4351577378, Int.ofNat 2941101444,
    Int.ofNat 3737906355, Int.ofNat 1838648867, Int.ofNat 291377606, Int.negSucc 818837140, Int.negSucc 797801026, Int.negSucc 478427152, Int.negSucc 230498811, Int.negSucc 80199100,
    Int.negSucc 25823885, Int.negSucc 6102298, Int.negSucc 1372919, Int.negSucc 220316, Int.negSucc 33578, Int.negSucc 3714, Int.negSucc 676, Int.negSucc 278,
    Int.negSucc 99, Int.negSucc 43, Int.negSucc 9, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1032106508890, Int.negSucc 1798245255144, Int.ofNat 2193074198084, Int.negSucc 2038695999779, Int.ofNat 2515973508364, Int.negSucc 2387008222301, Int.ofNat 2795935139979, Int.negSucc 2498140150631,
    Int.ofNat 2536511157904, Int.negSucc 1775832238094, Int.ofNat 1083374606928, Int.ofNat 264475490918, Int.negSucc 1597431362939, Int.ofNat 2758102267737, Int.negSucc 3377185790290, Int.ofNat 2410686697955,
    Int.negSucc 736760838571, Int.negSucc 2123552106553, Int.ofNat 3172033092373, Int.negSucc 2645451858401, Int.negSucc 288744399017, Int.ofNat 2697801920635, Int.negSucc 2413250859844, Int.ofNat 457979094188,
    Int.ofNat 2247468624510, Int.negSucc 1745009133020, Int.ofNat 148400853745, Int.ofNat 1060721381570, Int.negSucc 1248980324024, Int.negSucc 427531966832, Int.ofNat 216721813436, Int.ofNat 263548740036,
    Int.ofNat 246781828580, Int.negSucc 121219377817, Int.ofNat 799356510419, Int.negSucc 62806331981, Int.negSucc 1767656668901, Int.ofNat 148081851011, Int.ofNat 1638693962149, Int.negSucc 128805498796,
    Int.negSucc 878321723682, Int.ofNat 74750231612, Int.ofNat 229331375451, Int.negSucc 26414226152, Int.ofNat 62153308187, Int.negSucc 6615400123, Int.negSucc 108114050377, Int.ofNat 22090480213,
    Int.ofNat 65436170206, Int.negSucc 21025535110, Int.negSucc 19662859455, Int.ofNat 12415596452, Int.negSucc 2093448183, Int.negSucc 7249646226, Int.ofNat 1338809549, Int.ofNat 3073930735,
    Int.ofNat 3050892039, Int.ofNat 1515384286, Int.negSucc 520135790, Int.negSucc 894729969, Int.negSucc 685584788, Int.negSucc 377612483, Int.negSucc 145122108, Int.negSucc 50944654,
    Int.negSucc 12892257, Int.negSucc 3106286, Int.negSucc 528142, Int.negSucc 84562, Int.negSucc 8934, Int.negSucc 1242, Int.negSucc 426, Int.negSucc 175,
    Int.negSucc 86, Int.negSucc 20, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 443556057524, Int.ofNat 1176843720141, Int.negSucc 745319992515, Int.ofNat 871751717318, Int.negSucc 294354890461, Int.ofNat 213084795550, Int.ofNat 495952880739, Int.negSucc 796115589992,
    Int.ofNat 1504225841979, Int.negSucc 1881952622583, Int.ofNat 2210274776462, Int.negSucc 2269395736023, Int.ofNat 1643287105648, Int.negSucc 977962727836, Int.negSucc 680839118533, Int.ofNat 1504088195149,
    Int.negSucc 2575754792836, Int.ofNat 1615234130754, Int.negSucc 206932382520, Int.negSucc 1873171288082, Int.ofNat 2761351150422, Int.negSucc 1203648259177, Int.negSucc 684574474295, Int.ofNat 2786432415733,
    Int.negSucc 1705068158074, Int.negSucc 228338382850, Int.ofNat 1444391742605, Int.negSucc 1639581809498, Int.negSucc 342201482118, Int.ofNat 536453321550, Int.negSucc 105485255565, Int.ofNat 208720362389,
    Int.ofNat 234399079738, Int.ofNat 705112788017, Int.negSucc 374563041780, Int.negSucc 1384761623716, Int.ofNat 407750564552, Int.ofNat 874913163717, Int.negSucc 287730841891, Int.ofNat 20955659417,
    Int.ofNat 122055310890, Int.negSucc 492078381229, Int.negSucc 1789083358, Int.ofNat 485248271973, Int.negSucc 52935283303, Int.negSucc 290781871832, Int.ofNat 58487400087, Int.ofNat 117830995092,
    Int.negSucc 38996492233, Int.negSucc 25146352541, Int.ofNat 17382498269, Int.negSucc 3051925944, Int.negSucc 6325358607, Int.negSucc 220023022, Int.ofNat 359323462, Int.ofNat 3761629138,
    Int.ofNat 3047660711, Int.ofNat 169396793, Int.negSucc 766494719, Int.negSucc 888033785, Int.negSucc 574245047, Int.negSucc 246922788, Int.negSucc 95025393, Int.negSucc 25810435,
    Int.negSucc 6666976, Int.negSucc 1201663, Int.negSucc 203715, Int.negSucc 21791, Int.negSucc 2450, Int.negSucc 582, Int.negSucc 283, Int.negSucc 157,
    Int.negSucc 41, Int.negSucc 16, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 914869115083, Int.ofNat 1948013128648, Int.negSucc 1857232833535, Int.ofNat 1951752919793, Int.negSucc 1884148373073, Int.ofNat 1844552882411, Int.negSucc 1742891740902, Int.ofNat 1409915483936,
    Int.negSucc 1190279714427, Int.ofNat 433401132353, Int.negSucc 91583007155, Int.negSucc 983050362259, Int.ofNat 1167712203165, Int.negSucc 1964322304669, Int.ofNat 1384465016146, Int.negSucc 1061758339575,
    Int.negSucc 398466477844, Int.ofNat 1492302484072, Int.negSucc 1999217263741, Int.ofNat 1674464750833, Int.ofNat 414714896200, Int.negSucc 1603062415336, Int.ofNat 2540562850466, Int.negSucc 966315061646,
    Int.negSucc 972048663661, Int.ofNat 1674644261674, Int.negSucc 1476118436799, Int.negSucc 587178621387, Int.ofNat 862944227387, Int.negSucc 274898076138, Int.negSucc 64333646865, Int.ofNat 574180010950,
    Int.ofNat 683410917688, Int.negSucc 700434515575, Int.negSucc 837694716926, Int.ofNat 667962237459, Int.negSucc 171059847539, Int.negSucc 440977305067, Int.ofNat 1155463659723, Int.ofNat 160414561033,
    Int.negSucc 1315969061806, Int.ofNat 29900295458, Int.ofNat 901377154764, Int.negSucc 97716098844, Int.negSucc 424915571311, Int.ofNat 84572071134, Int.ofNat 128826570916, Int.negSucc 43730554624,
    Int.negSucc 10213640784, Int.ofNat 11780131532, Int.negSucc 10176400367, Int.ofNat 513218437, Int.negSucc 185546767, Int.negSucc 4270152091, Int.ofNat 3471902866, Int.ofNat 4400230410,
    Int.ofNat 1249241847, Int.negSucc 255224128, Int.negSucc 1011589543, Int.negSucc 804401699, Int.negSucc 394490017, Int.negSucc 167646071, Int.negSucc 49017434, Int.negSucc 13590749,
    Int.negSucc 2595967, Int.negSucc 467319, Int.negSucc 52202, Int.negSucc 5243, Int.negSucc 697, Int.negSucc 412, Int.negSucc 267, Int.negSucc 81,
    Int.negSucc 34, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 242917745222, Int.ofNat 319837024488, Int.negSucc 606982025992, Int.ofNat 529483466678, Int.negSucc 952768271527, Int.ofNat 910412567671, Int.negSucc 1439169335032, Int.ofNat 1330235312585,
    Int.negSucc 1837818166095, Int.ofNat 1488755874462, Int.negSucc 1729829038775, Int.ofNat 957937540619, Int.negSucc 695158803541, Int.negSucc 420265097907, Int.ofNat 1036630002554, Int.negSucc 1754988157829,
    Int.ofNat 1895798234657, Int.negSucc 1108408114153, Int.ofNat 218993798390, Int.ofNat 1553196549778, Int.negSucc 1824142598163, Int.ofNat 1766526763986, Int.negSucc 83489511667, Int.negSucc 1371819936603,
    Int.ofNat 1439606613976, Int.negSucc 957274417678, Int.negSucc 865134839990, Int.ofNat 800221653407, Int.negSucc 110088561406, Int.negSucc 331230102348, Int.ofNat 712310457649, Int.ofNat 882656352442,
    Int.negSucc 954030578210, Int.negSucc 532189606446, Int.ofNat 831510865945, Int.negSucc 982028336675, Int.negSucc 450171319586, Int.ofNat 2014963269610, Int.ofNat 70169697510, Int.negSucc 1832805655592,
    Int.ofNat 131607680051, Int.ofNat 1042602921510, Int.negSucc 156939206755, Int.negSucc 368851954281, Int.ofNat 95714805067, Int.ofNat 39264254525, Int.negSucc 28384560488, Int.ofNat 43934001427,
    Int.negSucc 7255038325, Int.negSucc 28014596220, Int.ofNat 12850331417, Int.ofNat 2445167277, Int.negSucc 9484957512, Int.ofNat 2081006865, Int.ofNat 4799638456, Int.ofNat 2534231262,
    Int.ofNat 770628357, Int.negSucc 950032538, Int.negSucc 1023650355, Int.negSucc 590321753, Int.negSucc 279759833, Int.negSucc 88390579, Int.negSucc 26347396, Int.negSucc 5330350,
    Int.negSucc 1019398, Int.negSucc 120416, Int.negSucc 11824, Int.negSucc 714, Int.negSucc 517, Int.negSucc 415, Int.negSucc 146, Int.negSucc 68,
    Int.negSucc 11, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 643066759004, Int.negSucc 1571730533100, Int.ofNat 1199613013249, Int.negSucc 1406081140764, Int.ofNat 907633013117, Int.negSucc 1008395457011, Int.ofNat 335475906295, Int.negSucc 293426878224,
    Int.negSucc 549519535903, Int.ofNat 718746514857, Int.negSucc 1568353228901, Int.ofNat 1702441609795, Int.negSucc 2147210354383, Int.ofNat 1924594691046, Int.negSucc 1452465872093, Int.ofNat 706377788424,
    Int.ofNat 652295716460, Int.negSucc 1285490818504, Int.ofNat 2284107728709, Int.negSucc 1547583275353, Int.ofNat 895542291771, Int.ofNat 646642911980, Int.negSucc 1558623133438, Int.ofNat 1055083937990,
    Int.negSucc 627462298320, Int.negSucc 906504803247, Int.ofNat 512472156946, Int.ofNat 151020889432, Int.negSucc 280310763001, Int.ofNat 580215277651, Int.ofNat 1095927373090, Int.negSucc 1061082683387,
    Int.negSucc 530033517576, Int.ofNat 915546399800, Int.negSucc 1354017141562, Int.negSucc 319094595082, Int.ofNat 2352650384942, Int.negSucc 191125648553, Int.negSucc 1812844442082, Int.ofNat 350443978478,
    Int.ofNat 742937872597, Int.negSucc 255709269643, Int.negSucc 33693886600, Int.ofNat 99865912310, Int.negSucc 183445958462, Int.ofNat 4038319741, Int.ofNat 143435955655, Int.negSucc 36220796087,
    Int.negSucc 55698207259, Int.ofNat 26978305487, Int.ofNat 6547491513, Int.negSucc 12833004602, Int.ofNat 280286431, Int.ofNat 3377667438, Int.ofNat 3618570455, Int.ofNat 2338861914,
    Int.negSucc 584889843, Int.negSucc 1151072148, Int.negSucc 824028233, Int.negSucc 441462833, Int.negSucc 151469610, Int.negSucc 48635119, Int.negSucc 10416390, Int.negSucc 2114967,
    Int.negSucc 264941, Int.negSucc 26891, Int.negSucc 652, Int.negSucc 502, Int.negSucc 579, Int.negSucc 250, Int.negSucc 127, Int.negSucc 24,
    Int.negSucc 9, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 885263520856, Int.negSucc 2234657956702, Int.ofNat 1838787899091, Int.negSucc 2357147432458, Int.ofNat 2004018098321, Int.negSucc 2507859110824, Int.ofNat 2135640151101, Int.negSucc 2480283179245,
    Int.ofNat 1998415520144, Int.negSucc 1969939387821, Int.ofNat 1310104642516, Int.negSucc 725173004467, Int.negSucc 22146942655, Int.ofNat 1077522946505, Int.negSucc 1493365513426, Int.ofNat 2430497030440,
    Int.negSucc 1882694309139, Int.ofNat 1883246845142, Int.negSucc 375438725850, Int.negSucc 501247405539, Int.ofNat 1394742896525, Int.negSucc 1785123409025, Int.ofNat 596967571772, Int.negSucc 283972092469,
    Int.negSucc 955062103383, Int.ofNat 456082943331, Int.ofNat 299858661012, Int.negSucc 65199143265, Int.ofNat 376894174470, Int.ofNat 1078848087048, Int.negSucc 1010997764242, Int.negSucc 613124069824,
    Int.ofNat 936283067366, Int.negSucc 1407210882646, Int.negSucc 148324217883, Int.ofNat 2262731128058, Int.negSucc 532692598779, Int.negSucc 1331125985797, Int.ofNat 645086444902, Int.ofNat 52793523532,
    Int.negSucc 384282017672, Int.ofNat 543946697204, Int.ofNat 99610265998, Int.negSucc 509875870011, Int.ofNat 46440612151, Int.ofNat 267765941521, Int.negSucc 67282633868, Int.negSucc 82331766254,
    Int.ofNat 37075599289, Int.ofNat 7655944410, Int.negSucc 11499105158, Int.negSucc 280598849, Int.negSucc 482822601, Int.ofNat 3932347558, Int.ofNat 4291624790, Int.ofNat 175244266,
    Int.negSucc 1069299634, Int.negSucc 1065642309, Int.negSucc 658284241, Int.negSucc 246849569, Int.negSucc 85584706, Int.negSucc 19398284, Int.negSucc 4177293, Int.negSucc 554086,
    Int.negSucc 59666, Int.negSucc 767, Int.negSucc 196, Int.negSucc 697, Int.negSucc 397, Int.negSucc 224, Int.negSucc 48, Int.negSucc 20,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 472022881870, Int.ofNat 658017246044, Int.negSucc 804072335048, Int.ofNat 420531882218, Int.negSucc 371625576452, Int.negSucc 66253860291, Int.ofNat 363419519393, Int.negSucc 776630674157,
    Int.ofNat 1324750493475, Int.negSucc 1552794354093, Int.ofNat 2227681291855, Int.negSucc 2016166696431, Int.ofNat 2523836933683, Int.negSucc 1644839836308, Int.ofNat 1646592537450, Int.negSucc 240469759495,
    Int.negSucc 273973960397, Int.ofNat 1343720517519, Int.negSucc 1782820706518, Int.ofNat 1368829850745, Int.negSucc 1195916836860, Int.negSucc 406450139919, Int.ofNat 482812141487, Int.negSucc 1018037183820,
    Int.ofNat 383693404445, Int.ofNat 608760382278, Int.negSucc 114551408801, Int.ofNat 256235454703, Int.ofNat 984711809278, Int.negSucc 985091742508, Int.negSucc 572122734686, Int.ofNat 923733893141,
    Int.negSucc 1423113869334, Int.ofNat 14720457104, Int.ofNat 2026804868470, Int.negSucc 844037771818, Int.negSucc 656281896810, Int.ofNat 908736023452, Int.negSucc 809052150462, Int.negSucc 479311705178,
    Int.ofNat 1212289004371, Int.ofNat 71294078095, Int.negSucc 847639594455, Int.ofNat 100326130199, Int.ofNat 368226820465, Int.negSucc 94675997547, Int.negSucc 86592949396, Int.ofNat 38227370243,
    Int.negSucc 1854247228, Int.negSucc 3575199999, Int.ofNat 2726980551, Int.negSucc 6758766033, Int.ofNat 2911301025, Int.ofNat 6235620202, Int.ofNat 1342275499, Int.negSucc 637604367,
    Int.negSucc 1261327176, Int.negSucc 926383792, Int.negSucc 382841973, Int.negSucc 143738659, Int.negSucc 34470658, Int.negSucc 7863799, Int.negSucc 1101029, Int.negSucc 126849,
    Int.negSucc 1854, Int.ofNat 650, Int.negSucc 651, Int.negSucc 584, Int.negSucc 368, Int.negSucc 89, Int.negSucc 39, Int.negSucc 3,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 958977201568, Int.ofNat 2202543132298, Int.negSucc 1913377392071, Int.ofNat 2225455881411, Int.negSucc 1863043275568, Int.ofNat 2191029241712, Int.negSucc 1661496280358, Int.ofNat 1946803933269,
    Int.negSucc 1163740471128, Int.ofNat 1317978149756, Int.negSucc 280759457896, Int.ofNat 248488813139, Int.ofNat 834694512048, Int.negSucc 975013464509, Int.ofNat 1617107152235, Int.negSucc 1626559308331,
    Int.ofNat 1284873716628, Int.negSucc 1015039498137, Int.negSucc 236633597513, Int.ofNat 396722435203, Int.negSucc 1368823964669, Int.ofNat 766293287776, Int.negSucc 314823746427, Int.negSucc 377451343575,
    Int.ofNat 1195697641987, Int.negSucc 210960478406, Int.negSucc 122032588927, Int.ofNat 1258725239626, Int.negSucc 1125356276331, Int.negSucc 563165517351, Int.ofNat 1064788385876, Int.negSucc 1619369113938,
    Int.ofNat 147486926191, Int.ofNat 1957527174901, Int.negSucc 1124462734778, Int.negSucc 71551828952, Int.ofNat 1088068067090, Int.negSucc 1612286226993, Int.negSucc 471547682635, Int.ofNat 1801092905452,
    Int.negSucc 31018497991, Int.negSucc 1086980437147, Int.ofNat 183636466781, Int.ofNat 385675588308, Int.negSucc 121273436542, Int.negSucc 42869736435, Int.ofNat 29765399526, Int.negSucc 30670907771,
    Int.ofNat 10734691382, Int.ofNat 11555151597, Int.negSucc 14541673736, Int.ofNat 244594981, Int.ofNat 7563146228, Int.ofNat 2799971764, Int.ofNat 280336235, Int.negSucc 1334591652,
    Int.negSucc 1227796555, Int.negSucc 565410076, Int.negSucc 230658922, Int.negSucc 58518838, Int.negSucc 14126843, Int.negSucc 2080751, Int.negSucc 256440, Int.negSucc 5670,
    Int.ofNat 2356, Int.negSucc 250, Int.negSucc 783, Int.negSucc 567, Int.negSucc 158, Int.negSucc 75, Int.negSucc 8, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 132024441745, Int.ofNat 715610822729, Int.negSucc 343413448272, Int.ofNat 876998394197, Int.negSucc 569780144463, Int.ofNat 1162656948845, Int.negSucc 893667668629, Int.ofNat 1471276171953,
    Int.negSucc 1193237354932, Int.ofNat 1605089130511, Int.negSucc 1254172613476, Int.ofNat 1292558747308, Int.negSucc 840333252375, Int.ofNat 362116073409, Int.ofNat 63470849736, Int.negSucc 905646636984,
    Int.ofNat 927306272213, Int.negSucc 1552434186882, Int.ofNat 788279446453, Int.negSucc 597584859675, Int.negSucc 555763511824, Int.ofNat 1226733437041, Int.negSucc 1234783623351, Int.ofNat 1174791908929,
    Int.ofNat 570075907607, Int.negSucc 1134132878453, Int.ofNat 1808918366456, Int.negSucc 1069016543419, Int.negSucc 1099660198877, Int.ofNat 1560475229206, Int.negSucc 1872486470766, Int.ofNat 72915233919,
    Int.ofNat 2285527812571, Int.negSucc 1419678436836, Int.ofNat 190878937493, Int.ofNat 1263112543474, Int.negSucc 2222847614902, Int.negSucc 371260853025, Int.ofNat 2229303316960, Int.negSucc 236852931258,
    Int.negSucc 1169117374482, Int.ofNat 322720779244, Int.ofNat 281912740018, Int.negSucc 159762022317, Int.ofNat 67404346398, Int.ofNat 16757626201, Int.negSucc 85059144181, Int.ofNat 28691100915,
    Int.ofNat 27399292782, Int.negSucc 22114781734, Int.negSucc 3895440311, Int.ofNat 7564624712, Int.ofNat 4282808809, Int.ofNat 1778272768, Int.negSucc 1195419609, Int.negSucc 1527553864,
    Int.negSucc 795687193, Int.negSucc 354059518, Int.negSucc 95013822, Int.negSucc 24245636, Int.negSucc 3744926, Int.negSucc 491952, Int.negSucc 15460, Int.ofNat 5268,
    Int.ofNat 760, Int.negSucc 935, Int.negSucc 807, Int.negSucc 267, Int.negSucc 136, Int.negSucc 16, Int.negSucc 6, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 448759849108, Int.negSucc 486345857624, Int.ofNat 816850207654, Int.negSucc 335058176782, Int.ofNat 559210528007, Int.negSucc 15193467229, Int.ofNat 93334730769, Int.ofNat 476503783545,
    Int.negSucc 575624063083, Int.ofNat 1062612262304, Int.negSucc 1315127770948, Int.ofNat 1501481976380, Int.negSucc 1777599174493, Int.ofNat 1377288168841, Int.negSucc 1458425579057, Int.ofNat 345468892311,
    Int.negSucc 108214660996, Int.negSucc 1269130261627, Int.ofNat 1558716711688, Int.negSucc 2019578395884, Int.ofNat 1774893093665, Int.negSucc 392494904409, Int.negSucc 343490785550, Int.ofNat 2277839912059,
    Int.negSucc 2135879022550, Int.ofNat 1579617529143, Int.negSucc 149001798675, Int.negSucc 2375526754237, Int.ofNat 2163719582489, Int.negSucc 1624742500288, Int.negSucc 496951708904, Int.ofNat 2979089971311,
    Int.negSucc 1616782794266, Int.negSucc 63076954756, Int.ofNat 1563438378186, Int.negSucc 2569543392075, Int.negSucc 303882037449, Int.ofNat 2530347909591, Int.negSucc 511681847423, Int.negSucc 1129770747746,
    Int.ofNat 529556203472, Int.ofNat 67812688050, Int.negSucc 225961230549, Int.ofNat 244254190057, Int.ofNat 8293067213, Int.negSucc 165480680541, Int.ofNat 45797553708, Int.ofNat 49653928218,
    Int.negSucc 27414098480, Int.negSucc 8765661403, Int.ofNat 5617575406, Int.ofNat 5403419099, Int.ofNat 3869518039, Int.negSucc 757547111, Int.negSucc 1774745720, Int.negSucc 1067726060,
    Int.negSucc 520470243, Int.negSucc 147699748, Int.negSucc 39797323, Int.negSucc 6428167, Int.negSucc 895945, Int.negSucc 36463, Int.ofNat 9688, Int.ofNat 2675,
    Int.negSucc 939, Int.negSucc 1054, Int.negSucc 426, Int.negSucc 235, Int.negSucc 30, Int.negSucc 12, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1161146961026, Int.negSucc 2118632485404, Int.ofNat 2312432136386, Int.negSucc 2144197361480, Int.ofNat 2243431513772, Int.negSucc 2123083741813, Int.ofNat 1999090551991, Int.negSucc 1911040282142,
    Int.ofNat 1408112845492, Int.negSucc 1320989094827, Int.ofNat 328776405676, Int.negSucc 232459107866, Int.negSucc 1159338341670, Int.ofNat 1187951732780, Int.negSucc 2502543804548, Int.ofNat 2263269295169,
    Int.negSucc 2646452768187, Int.ofNat 1961753292286, Int.negSucc 757410031384, Int.negSucc 106077074481, Int.ofNat 2239394904080, Int.negSucc 2313025196114, Int.ofNat 3085609914189, Int.negSucc 1696395521069,
    Int.negSucc 320452584880, Int.ofNat 1571664362057, Int.negSucc 3557818390931, Int.ofNat 2093934601032, Int.negSucc 324398142027, Int.negSucc 1560273079665, Int.ofNat 3577536595119, Int.negSucc 1399719584326,
    Int.negSucc 911877481766, Int.ofNat 1975609005872, Int.negSucc 2547042451742, Int.negSucc 435367641744, Int.ofNat 2770818177846, Int.negSucc 745241270896, Int.negSucc 1081320682615, Int.ofNat 779566799239,
    Int.negSucc 190218672563, Int.negSucc 327551220254, Int.ofNat 463652380699, Int.ofNat 13156532446, Int.negSucc 265010042368, Int.ofNat 57565599744, Int.ofNat 75835888178, Int.negSucc 28750566117,
    Int.negSucc 13195653892, Int.ofNat 1398155101, Int.ofNat 5735456763, Int.ofNat 6463686003, Int.ofNat 39044732, Int.negSucc 1909020302, Int.negSucc 1367351006, Int.negSucc 733599694,
    Int.negSucc 220044565, Int.negSucc 62533944, Int.negSucc 10536887, Int.negSucc 1551168, Int.negSucc 76275, Int.ofNat 15813, Int.ofNat 5785, Int.negSucc 655,
    Int.negSucc 1240, Int.negSucc 642, Int.negSucc 383, Int.negSucc 56, Int.negSucc 25, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62696156026, Int.negSucc 759751298357, Int.ofNat 259944989909, Int.negSucc 1084786469336, Int.ofNat 660149882891, Int.negSucc 1705531314970, Int.ofNat 1294462265841, Int.negSucc 2514147495426,
    Int.ofNat 2042973512555, Int.negSucc 3242262216867, Int.ofNat 2621641189510, Int.negSucc 3408434111386, Int.ofNat 2569123552103, Int.negSucc 2436755173735, Int.ofNat 1443652961396, Int.negSucc 117944402547,
    Int.negSucc 662734579379, Int.ofNat 2661990961144, Int.negSucc 2563647151316, Int.ofNat 3711639060995, Int.negSucc 2337077411753, Int.ofNat 1208449608781, Int.ofNat 500055755847, Int.negSucc 2979907985056,
    Int.ofNat 2803760080626, Int.negSucc 3215328079852, Int.ofNat 788853928219, Int.ofNat 1804821218683, Int.negSucc 2528650315489, Int.ofNat 3354928614345, Int.negSucc 531281996057, Int.negSucc 2134809976477,
    Int.ofNat 2251043823541, Int.negSucc 2015139670972, Int.negSucc 828816551127, Int.ofNat 2936706769233, Int.negSucc 799465053030, Int.negSucc 1138761709733, Int.ofNat 1008780684929, Int.negSucc 393040014079,
    Int.negSucc 455480746050, Int.ofNat 681636790328, Int.ofNat 35280031582, Int.negSucc 370428632835, Int.ofNat 61438135289, Int.ofNat 102299167493, Int.negSucc 25513162109, Int.negSucc 15954686260,
    Int.negSucc 4960055182, Int.ofNat 4936259035, Int.ofNat 9370145940, Int.ofNat 1206295150, Int.negSucc 1872544508, Int.negSucc 1672925931, Int.negSucc 992731394, Int.negSucc 314485603,
    Int.negSucc 94142739, Int.negSucc 16511929, Int.negSucc 2557078, Int.negSucc 144848, Int.ofNat 23674, Int.ofNat 10326, Int.ofNat 78, Int.negSucc 1263,
    Int.negSucc 912, Int.negSucc 591, Int.negSucc 99, Int.negSucc 47, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1898207665788, Int.ofNat 2922612215522, Int.negSucc 3753716225805, Int.ofNat 2869785645006, Int.negSucc 3569839702539, Int.ofNat 2677641483880, Int.negSucc 3086352611227, Int.ofNat 2188069232209,
    Int.negSucc 2087555712485, Int.ofNat 1229729421097, Int.negSucc 429590799592, Int.negSucc 238878145429, Int.ofNat 1713787186182, Int.negSucc 1904164435997, Int.ofNat 3577586511336, Int.negSucc 2945286761762,
    Int.ofNat 3850847382657, Int.negSucc 2329260986100, Int.ofNat 1560096329256, Int.ofNat 136275092042, Int.negSucc 2266853762567, Int.ofNat 2630248658439, Int.negSucc 4011370715352, Int.ofNat 2184333979269,
    Int.negSucc 866919508593, Int.negSucc 1228359509075, Int.ofNat 3544523255577, Int.negSucc 2564022725565, Int.ofNat 1903929334905, Int.ofNat 786528631169, Int.negSucc 3154489588205, Int.ofNat 2056079991002,
    Int.negSucc 945829966256, Int.negSucc 1353100041140, Int.ofNat 2897741361725, Int.negSucc 591889832674, Int.negSucc 1336748229379, Int.ofNat 1137070454545, Int.negSucc 451633033664, Int.negSucc 584173268412,
    Int.ofNat 847032974090, Int.ofNat 71658736351, Int.negSucc 465534470377, Int.ofNat 57858497980, Int.ofNat 125435202462, Int.negSucc 18537397892, Int.negSucc 16216705739, Int.negSucc 12824630559,
    Int.ofNat 2872410391, Int.ofNat 12331673756, Int.ofNat 2693985308, Int.negSucc 1625399031, Int.negSucc 1958414292, Int.negSucc 1291583983, Int.negSucc 431579152, Int.negSucc 135892984,
    Int.negSucc 24759554, Int.negSucc 4019590, Int.negSucc 253920, Int.ofNat 33138, Int.ofNat 16454, Int.ofNat 1408, Int.negSucc 1003, Int.negSucc 1217,
    Int.negSucc 861, Int.negSucc 169, Int.negSucc 85, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 203738497723, Int.ofNat 708165528629, Int.negSucc 554657850594, Int.ofNat 1094084042409, Int.negSucc 986688082470, Int.ofNat 1831991928808, Int.negSucc 1654011289539, Int.ofNat 2800954980600,
    Int.negSucc 2409780755126, Int.ofNat 3706204597566, Int.negSucc 2945779934942, Int.ofNat 4025358244229, Int.negSucc 2801145607140, Int.ofNat 3130071180852, Int.negSucc 1574090421780, Int.ofNat 745759821956,
    Int.ofNat 596382666256, Int.negSucc 2327709094135, Int.ofNat 2560137523720, Int.negSucc 3956741682205, Int.ofNat 2526678695383, Int.negSucc 2110984585060, Int.negSucc 47124790326, Int.ofNat 2077056112678,
    Int.negSucc 2548530056418, Int.ofNat 3565081643921, Int.negSucc 1366006591205, Int.negSucc 330307220635, Int.ofNat 1902856820309, Int.negSucc 3315082699998, Int.ofNat 1263474646064, Int.ofNat 419114795340,
    Int.negSucc 1735312762449, Int.ofNat 2496124173108, Int.negSucc 157315953489, Int.negSucc 1595012186169, Int.ofNat 1105673186383, Int.negSucc 328739943297, Int.negSucc 680973389069, Int.ofNat 917740125037,
    Int.ofNat 113912935907, Int.negSucc 535201028216, Int.ofNat 49882012887, Int.ofNat 142764959173, Int.negSucc 9944362432, Int.negSucc 13923859897, Int.negSucc 21163629261, Int.negSucc 297911639,
    Int.ofNat 15079586762, Int.ofNat 4389039608, Int.negSucc 1160473374, Int.negSucc 2198353944, Int.negSucc 1618031100, Int.negSucc 569233145, Int.negSucc 188210640, Int.negSucc 35553115,
    Int.negSucc 6032848, Int.negSucc 415695, Int.ofNat 43943, Int.ofNat 24262, Int.ofNat 3424, Int.negSucc 356, Int.negSucc 1514, Int.negSucc 1179,
    Int.negSucc 276, Int.negSucc 149, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 1912652175868, Int.negSucc 2852671903873, Int.ofNat 3801965335756, Int.negSucc 2801677504812, Int.ofNat 3678743636401, Int.negSucc 2620662940738, Int.ofNat 3302845737462, Int.negSucc 2166360868106,
    Int.ofNat 2459125013625, Int.negSucc 1284877995069, Int.ofNat 980596915364, Int.ofNat 62816643115, Int.negSucc 1034866595076, Int.ofNat 1609223243651, Int.negSucc 2968525848999, Int.ofNat 2652980731091,
    Int.negSucc 3667382546990, Int.ofNat 2295286441105, Int.negSucc 2115714380865, Int.ofNat 281734438875, Int.ofNat 1174755422421, Int.negSucc 2026472703979, Int.ofNat 3400481866287, Int.negSucc 2164435161662,
    Int.ofNat 1704177385989, Int.ofNat 412203602463, Int.negSucc 2194273670858, Int.ofNat 2165645024705, Int.negSucc 2364028478584, Int.ofNat 120788665343, Int.ofNat 1595463773919, Int.negSucc 1731105759152,
    Int.ofNat 1694923929778, Int.ofNat 357818281255, Int.negSucc 1758485019966, Int.ofNat 906784857699, Int.negSucc 57930348182, Int.negSucc 719345927475, Int.ofNat 874257487281, Int.ofNat 152382369034,
    Int.negSucc 568657256714, Int.ofNat 41515277674, Int.ofNat 153388088216, Int.negSucc 2478747926, Int.negSucc 9868684136, Int.negSucc 28756398870, Int.negSucc 4122535943, Int.ofNat 17391487112,
    Int.ofNat 6129879062, Int.negSucc 513027909, Int.negSucc 2373544081, Int.negSucc 1954889038, Int.negSucc 722235609, Int.negSucc 250263211, Int.negSucc 48919014, Int.negSucc 8653891,
    Int.negSucc 640653, Int.ofNat 55756, Int.ofNat 33838, Int.ofNat 6113, Int.ofNat 724, Int.negSucc 1736, Int.negSucc 1509, Int.negSucc 432,
    Int.negSucc 248, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 72280721605, Int.negSucc 66322502847, Int.ofNat 267497530421, Int.negSucc 390865636059, Int.ofNat 630252781141, Int.negSucc 1023722791586, Int.ofNat 1197953852773, Int.negSucc 1889156257601,
    Int.ofNat 1861073923661, Int.negSucc 2777812526456, Int.ofNat 2382364223976, Int.negSucc 3288872859918, Int.ofNat 2395988358593, Int.negSucc 2895003603961, Int.ofNat 1557038034768, Int.negSucc 1264184155711,
    Int.negSucc 101467697903, Int.ofNat 1179571678350, Int.negSucc 1789544568273, Int.ofNat 2931368784536, Int.negSucc 2139816647882, Int.ofNat 2233844003145, Int.negSucc 482200747009, Int.negSucc 730778390027,
    Int.ofNat 1638171362181, Int.negSucc 2671505533726, Int.ofNat 1444571929798, Int.negSucc 717128210876, Int.negSucc 874206042973, Int.ofNat 2110748980700, Int.negSucc 1287417602109, Int.ofNat 661911670228,
    Int.ofNat 766815904387, Int.negSucc 1688305912895, Int.ofNat 588453015898, Int.ofNat 269636805123, Int.negSucc 688506277120, Int.ofNat 725707016746, Int.ofNat 180165109818, Int.negSucc 561221259966,
    Int.ofNat 35670302477, Int.ofNat 157642041862, Int.ofNat 1410703605, Int.negSucc 5431049072, Int.negSucc 34448630682, Int.negSucc 7943526999, Int.ofNat 19130230489, Int.ofNat 7732592479,
    Int.ofNat 239181247, Int.negSucc 2475700238, Int.negSucc 2281689211, Int.negSucc 882266804, Int.negSucc 319666527, Int.negSucc 64532071, Int.negSucc 11874052, Int.negSucc 934591,
    Int.ofNat 68207, Int.ofNat 45312, Int.ofNat 9341, Int.ofNat 2179, Int.negSucc 1801, Int.negSucc 1788, Int.negSucc 649, Int.negSucc 397,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1418005830918, Int.ofNat 2174910167175, Int.negSucc 2841205061018, Int.ofNat 2159963592120, Int.negSucc 2818305360518, Int.ofNat 2071737169639, Int.negSucc 2654190194843, Int.ofNat 1801741048335,
    Int.negSucc 2179946070599, Int.ofNat 1224872104625, Int.negSucc 1237991555175, Int.ofNat 283332906054, Int.ofNat 172363286783, Int.negSucc 877134625660, Int.ofNat 1700414182783, Int.negSucc 1797918757496,
    Int.ofNat 2573447049743, Int.negSucc 1822827865302, Int.ofNat 1958798287398, Int.negSucc 626539449729, Int.negSucc 124555203802, Int.ofNat 1077422476740, Int.negSucc 2068745648070, Int.ofNat 1639040812974,
    Int.negSucc 1691758542377, Int.ofNat 241960085024, Int.ofNat 782381001487, Int.negSucc 1299723331636, Int.ofNat 1806657385810, Int.negSucc 578652933839, Int.negSucc 289478964413, Int.ofNat 934379732133,
    Int.negSucc 1345989140661, Int.ofNat 233939568574, Int.ofNat 544078088236, Int.negSucc 595311508084, Int.ofNat 506689344941, Int.ofNat 194842891792, Int.negSucc 514606907869, Int.ofNat 32819217521,
    Int.ofNat 156296429559, Int.ofNat 400629540, Int.negSucc 2065288638, Int.negSucc 37378231816, Int.negSucc 11054244515, Int.ofNat 20250200424, Int.ofNat 9021964554, Int.ofNat 986942931,
    Int.negSucc 2509390005, Int.negSucc 2577064836, Int.negSucc 1038495841, Int.negSucc 392427489, Int.negSucc 81652757, Int.negSucc 15593886, Int.negSucc 1295276, Int.ofNat 80875,
    Int.ofNat 58866, Int.ofNat 12867, Int.ofNat 3825, Int.negSucc 1624, Int.negSucc 1929, Int.negSucc 937, Int.negSucc 610, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 90724094500, Int.negSucc 399777250261, Int.ofNat 98453899283, Int.negSucc 187541016227, Int.negSucc 149703818876, Int.ofNat 236876095881, Int.negSucc 549538857701, Int.ofNat 845213279967,
    Int.negSucc 1043806908833, Int.ofNat 1529732504493, Int.negSucc 1491907193186, Int.ofNat 2053358476138, Int.negSucc 1656685992054, Int.ofNat 2064290848039, Int.negSucc 1280540549798, Int.ofNat 1266727597702,
    Int.negSucc 299850936707, Int.negSucc 228959403219, Int.ofNat 886625325522, Int.negSucc 1612730132434, Int.ofNat 1427962557469, Int.negSucc 1693648942748, Int.ofNat 694512800582, Int.negSucc 141848716296,
    Int.negSucc 703540919860, Int.ofNat 1444498907349, Int.negSucc 1075055588794, Int.ofNat 944268501574, Int.ofNat 102290762929, Int.negSucc 867820641668, Int.ofNat 834422210155, Int.negSucc 818431799083,
    Int.negSucc 71259473859, Int.ofNat 682190233210, Int.negSucc 459406785704, Int.ofNat 266416379980, Int.ofNat 197414242522, Int.negSucc 436289461801, Int.ofNat 31025582281, Int.ofNat 149856025284,
    Int.negSucc 5270064047, Int.negSucc 753988962, Int.negSucc 37121983248, Int.negSucc 12878041328, Int.ofNat 20771554000, Int.ofNat 9859461191, Int.ofNat 1610180142, Int.negSucc 2490314739,
    Int.negSucc 2821217241, Int.negSucc 1178732071, Int.negSucc 463202587, Int.negSucc 99136981, Int.negSucc 19610258, Int.negSucc 1709495, Int.ofNat 93207, Int.ofNat 74616,
    Int.ofNat 16399, Int.ofNat 5370, Int.negSucc 1136, Int.negSucc 1832, Int.negSucc 1301, Int.negSucc 900, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 835699186562, Int.negSucc 1356313199415, Int.ofNat 1690630930241, Int.negSucc 1370044987231, Int.ofNat 1725918642270, Int.negSucc 1361665700959, Int.ofNat 1709468370017, Int.negSucc 1261740654342,
    Int.ofNat 1533337160269, Int.negSucc 982259301789, Int.ofNat 1079923423088, Int.negSucc 461236487258, Int.ofNat 300192267709, Int.ofNat 255916014276, Int.negSucc 665216691229, Int.ofNat 934148857177,
    Int.negSucc 1405138552741, Int.ofNat 1174194762267, Int.negSucc 1375043109007, Int.ofNat 675524997055, Int.negSucc 377233842578, Int.negSucc 327636840129, Int.ofNat 904793611130, Int.negSucc 952405920150,
    Int.ofNat 1171578139432, Int.negSucc 470321321436, Int.ofNat 24348599421, Int.ofNat 512901112692, Int.negSucc 961554991272, Int.ofNat 547233699521, Int.negSucc 271070497390, Int.negSucc 268080389613,
    Int.ofNat 658002572430, Int.negSucc 305820981664, Int.ofNat 53898369687, Int.ofNat 189828538970, Int.negSucc 338195803685, Int.ofNat 27265115856, Int.ofNat 138412377211, Int.negSucc 13898365265,
    Int.negSucc 1663272269, Int.negSucc 33747605266, Int.negSucc 13113354635, Int.ofNat 20737794112, Int.ofNat 10162294274, Int.ofNat 2003303836, Int.negSucc 2440239405, Int.negSucc 2997958825,
    Int.negSucc 1290964040, Int.negSucc 525883910, Int.negSucc 115536162, Int.negSucc 23623414, Int.negSucc 2151582, Int.ofNat 104467, Int.ofNat 92391, Int.ofNat 19672,
    Int.ofNat 6476, Int.negSucc 317, Int.negSucc 1403, Int.negSucc 1735, Int.negSucc 1277, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 166018933927, Int.ofNat 511151018456, Int.negSucc 285386403143, Int.ofNat 397575189320, Int.negSucc 143281173953, Int.ofNat 163612190068, Int.ofNat 94600715666, Int.negSucc 189185386806,
    Int.ofNat 408718397166, Int.negSucc 621339435311, Int.ofNat 734009574852, Int.negSucc 1021036816412, Int.ofNat 943070209432, Int.negSucc 1195320913246, Int.ofNat 872434711095, Int.negSucc 939174684854,
    Int.ofNat 427685396422, Int.negSucc 215023325982, Int.negSucc 255006059269, Int.ofNat 645078090836, Int.negSucc 746402439077, Int.ofNat 991712546867, Int.negSucc 594435508163, Int.ofNat 418600082696,
    Int.ofNat 113139362297, Int.negSucc 532377502019, Int.ofNat 576643447628, Int.negSucc 680100935674, Int.ofNat 207546796838, Int.ofNat 138062483872, Int.negSucc 337813010952, Int.ofNat 505630174707,
    Int.negSucc 158757477137, Int.negSucc 95833344457, Int.ofNat 173176656165, Int.negSucc 234659513252, Int.ofNat 19271630178, Int.ofNat 122073298195, Int.negSucc 22894918401, Int.negSucc 4139760453,
    Int.negSucc 27781272180, Int.negSucc 11801713006, Int.ofNat 20179244002, Int.ofNat 9911345890, Int.ofNat 2098720742, Int.negSucc 2380124834, Int.negSucc 3096037829, Int.negSucc 1365015081,
    Int.negSucc 574438139, Int.negSucc 129282998, Int.negSucc 27267943, Int.negSucc 2584511, Int.ofNat 113740, Int.ofNat 111479, Int.ofNat 22519, Int.ofNat 6870,
    Int.ofNat 791, Int.negSucc 587, Int.negSucc 2222, Int.negSucc 1742, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 406691972469, Int.ofNat 705725864670, Int.negSucc 833006275517, Int.ofNat 729576193885, Int.negSucc 881001166627, Int.ofNat 758639247971, Int.negSucc 923323125303, Int.ofNat 754911059557,
    Int.negSucc 901861654661, Int.ofNat 665101912992, Int.negSucc 744203195528, Int.ofNat 439372397054, Int.negSucc 397856507806, Int.ofNat 72310994186, Int.ofNat 106575101496, Int.negSucc 344956094932,
    Int.ofNat 594383640817, Int.negSucc 610900307983, Int.ofNat 773358568538, Int.negSucc 513779805935, Int.ofNat 437592452893, Int.negSucc 55014552054, Int.negSucc 225723707068, Int.ofNat 401066096430,
    Int.negSucc 604074274069, Int.ofNat 386167796121, Int.negSucc 262608640100, Int.negSucc 61703536585, Int.ofNat 330039636704, Int.negSucc 299881078481, Int.ofNat 296151655234, Int.negSucc 37732797023,
    Int.negSucc 169817153658, Int.ofNat 147732578244, Int.negSucc 139657847984, Int.ofNat 6913556477, Int.ofNat 101599090122, Int.negSucc 29624926737, Int.negSucc 7031079633, Int.negSucc 20108353925,
    Int.negSucc 9301242574, Int.ofNat 19100855429, Int.ofNat 9149058174, Int.ofNat 1882100687, Int.negSucc 2323752813, Int.negSucc 3109728860, Int.negSucc 1394005039, Int.negSucc 603845155,
    Int.negSucc 138932784, Int.negSucc 30165069, Int.negSucc 2964170, Int.ofNat 120083, Int.ofNat 130465, Int.ofNat 24903, Int.ofNat 6446, Int.ofNat 2075,
    Int.ofNat 607, Int.negSucc 2736, Int.negSucc 2284, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 160993164106, Int.negSucc 420473135486, Int.ofNat 300065298195, Int.negSucc 369755924401, Int.ofNat 231536528671, Int.negSucc 261158541767, Int.ofNat 111005837993, Int.negSucc 87284656964,
    Int.negSucc 60558790750, Int.ofNat 144939282957, Int.negSucc 261461008280, Int.ofNat 394441776043, Int.negSucc 435579864675, Int.ofNat 572924392262, Int.negSucc 495151305874, Int.ofNat 563799034083,
    Int.negSucc 361631686073, Int.ofNat 297918659119, Int.negSucc 47345184799, Int.negSucc 134167008636, Int.ofNat 279465415342, Int.negSucc 447067577302, Int.ofNat 364210994364, Int.negSucc 354401601222,
    Int.ofNat 116157032381, Int.ofNat 68855962467, Int.negSucc 196006378927, Int.ofNat 324659875643, Int.negSucc 198160474321, Int.ofNat 102812893882, Int.ofNat 44763090597, Int.negSucc 177042918856,
    Int.ofNat 114452180026, Int.negSucc 63853897335, Int.negSucc 7586109988, Int.ofNat 78748467743, Int.negSucc 32219513834, Int.negSucc 9170338022, Int.negSucc 11822399934, Int.negSucc 6178418575,
    Int.ofNat 17499371306, Int.ofNat 7969993304, Int.ofNat 1395238778, Int.negSucc 2274010450, Int.negSucc 3038884457, Int.negSucc 1375341732, Int.negSucc 610938210, Int.negSucc 143409979,
    Int.negSucc 31986569, Int.negSucc 3246461, Int.ofNat 122777, Int.ofNat 147324, Int.ofNat 26886, Int.ofNat 5333, Int.ofNat 3359, Int.ofNat 2095,
    Int.negSucc 3239, Int.negSucc 2880, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 160475594583, Int.negSucc 297864298233, Int.ofNat 335387496543, Int.negSucc 319476371434, Int.ofNat 374309080816, Int.negSucc 354582278785, Int.ofNat 423301417682, Int.negSucc 385466241822,
    Int.ofNat 455582723360, Int.negSucc 384363003110, Int.ofNat 433096532700, Int.negSucc 319024755352, Int.ofNat 318243770420, Int.negSucc 169780985082, Int.ofNat 101658532539, Int.ofNat 42758587451,
    Int.negSucc 161908500781, Int.ofNat 237312048596, Int.negSucc 343729498160, Int.ofNat 295856535789, Int.negSucc 307014945088, Int.ofNat 156077981392, Int.negSucc 49297662614, Int.negSucc 83861162705,
    Int.ofNat 211488870147, Int.negSucc 199781276933, Int.ofNat 207132642632, Int.negSucc 82546722816, Int.negSucc 27347538917, Int.ofNat 84864095990, Int.negSucc 140971324507, Int.ofNat 76439647906,
    Int.negSucc 12432594571, Int.negSucc 20630782978, Int.ofNat 56047787119, Int.negSucc 30089886514, Int.negSucc 9807944237, Int.negSucc 4037943811, Int.negSucc 3054705731, Int.ofNat 15399219253,
    Int.ofNat 6506568717, Int.ofNat 725860638, Int.negSucc 2223035259, Int.negSucc 2888692037, Int.negSucc 1311061959, Int.negSucc 594954859, Int.negSucc 142202681, Int.negSucc 32515570,
    Int.negSucc 3395756, Int.ofNat 121583, Int.ofNat 159780, Int.ofNat 28558, Int.ofNat 3884, Int.ofNat 4441, Int.ofNat 3705, Int.negSucc 3685,
    Int.negSucc 3493, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 119694394955, Int.ofNat 282128708079, Int.negSucc 231328412315, Int.ofNat 264241384669, Int.negSucc 204951183542, Int.ofNat 223305532042, Int.negSucc 154804619636, Int.ofNat 151637080989,
    Int.negSucc 75958177108, Int.ofNat 45145826972, Int.ofNat 29108145700, Int.negSucc 86911321174, Int.ofNat 141915281204, Int.negSucc 212134624721, Int.ofNat 223670447219, Int.negSucc 275441123097,
    Int.ofNat 226074352263, Int.negSucc 223943686459, Int.ofNat 124895057215, Int.negSucc 57892786832, Int.negSucc 38055952879, Int.ofNat 128813388121, Int.negSucc 152868830143, Int.ofNat 190006434180,
    Int.negSucc 124832681310, Int.ofNat 71886152783, Int.ofNat 7770536715, Int.negSucc 83704985684, Int.ofNat 87732735605, Int.negSucc 88590263613, Int.ofNat 39013892271, Int.ofNat 15368374298,
    Int.negSucc 28862257917, Int.ofNat 36078474860, Int.negSucc 23991370962, Int.negSucc 8821443933, Int.ofNat 2306412948, Int.negSucc 455268888, Int.ofNat 12886733657, Int.ofNat 4911544786,
    Int.negSucc 12630626, Int.negSucc 2156004372, Int.negSucc 2669269069, Int.negSucc 1207473009, Int.negSucc 557668884, Int.negSucc 135457245, Int.negSucc 31688704, Int.negSucc 3392440,
    Int.ofNat 116869, Int.ofNat 165891, Int.ofNat 29945, Int.ofNat 2575, Int.ofNat 5135, Int.ofNat 5210, Int.negSucc 4032, Int.negSucc 4075,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 39738361653, Int.ofNat 81059184612, Int.negSucc 88285598405, Int.ofNat 95918285993, Int.negSucc 113395776193, Int.ofNat 122947253005, Int.negSucc 150049593911, Int.ofNat 155546804971,
    Int.negSucc 188106700453, Int.ofNat 181704361700, Int.negSucc 210668597557, Int.ofNat 184353518957, Int.negSucc 196477040013, Int.ofNat 146682041164, Int.negSucc 129732149817, Int.ofNat 64168390368,
    Int.negSucc 17184257513, Int.negSucc 41093348719, Int.ofNat 98148919792, Int.negSucc 118415923401, Int.ofNat 148792257683, Int.negSucc 116371154834, Int.ofNat 94260004179, Int.negSucc 34409438044,
    Int.negSucc 20615559430, Int.ofNat 54205261074, Int.negSucc 83933999161, Int.ofNat 65727079680, Int.negSucc 40953442148, Int.ofNat 8120353850, Int.ofNat 24843968339, Int.negSucc 30568006617,
    Int.ofNat 20669180140, Int.negSucc 15650358593, Int.negSucc 6652063846, Int.ofNat 6613448641, Int.ofNat 1298075071, Int.ofNat 10123155846, Int.ofNat 3338459302, Int.negSucc 705829110,
    Int.negSucc 2057062169, Int.negSucc 2395051662, Int.negSucc 1074179972, Int.negSucc 503072401, Int.negSucc 123949451, Int.negSucc 29608343, Int.negSucc 3237256, Int.ofNat 109530,
    Int.ofNat 164613, Int.ofNat 30945, Int.ofNat 1853, Int.ofNat 5314, Int.ofNat 6370, Int.negSucc 4242, Int.negSucc 4574, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 71723199941, Int.negSucc 159149280286, Int.ofNat 141956006007, Int.negSucc 155990634790, Int.ofNat 136142771347, Int.negSucc 146685926976, Int.ofNat 122294975244, Int.negSucc 125987850420,
    Int.ofNat 95538146754, Int.negSucc 88418566440, Int.ofNat 52509666860, Int.negSucc 32243055588, Int.negSucc 4360903170, Int.ofNat 35112915862, Int.negSucc 62575164177, Int.ofNat 93504403959,
    Int.negSucc 99679374437, Int.ofNat 114778527344, Int.negSucc 93261589998, Int.ofNat 80651343298, Int.negSucc 40554175915, Int.ofNat 6397617809, Int.ofNat 27087765202, Int.negSucc 55659142663,
    Int.ofNat 59337421104, Int.negSucc 56671823662, Int.ofNat 34192490142, Int.negSucc 8638271354, Int.negSucc 11962659661, Int.ofNat 23228080418, Int.negSucc 26237792714, Int.ofNat 10409273750,
    Int.negSucc 7123880244, Int.negSucc 4040763751, Int.ofNat 8716070203, Int.ofNat 2125241268, Int.ofNat 7327378906, Int.ofNat 1921874423, Int.negSucc 1260936018, Int.negSucc 1915229431,
    Int.negSucc 2083817482, Int.negSucc 922693370, Int.negSucc 436685124, Int.negSucc 108939959, Int.negSucc 26521765, Int.negSucc 2951082, Int.ofNat 100703, Int.ofNat 156137,
    Int.ofNat 31334, Int.ofNat 1976, Int.ofNat 4944, Int.ofNat 6986, Int.negSucc 4291, Int.negSucc 4940, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9876815939, Int.ofNat 13201811559, Int.negSucc 15397249970, Int.ofNat 5254667459, Int.negSucc 2423683602, Int.negSucc 10285781081, Int.ofNat 18463815742, Int.negSucc 31993021057,
    Int.ofNat 44812356522, Int.negSucc 56177235164, Int.ofNat 71023408270, Int.negSucc 75940503178, Int.ofNat 87849819660, Int.negSucc 81845649628, Int.ofNat 84598353870, Int.negSucc 65748617390,
    Int.ofNat 55346294233, Int.negSucc 27753769655, Int.ofNat 7226693128, Int.ofNat 17898319571, Int.negSucc 36759522562, Int.ofNat 46297021023, Int.negSucc 49825110341, Int.ofNat 39433507929,
    Int.negSucc 26058126644, Int.ofNat 6357639248, Int.ofNat 7425348633, Int.negSucc 20229282654, Int.ofNat 17110550493, Int.negSucc 18119845521, Int.ofNat 4685399667, Int.negSucc 145718113,
    Int.negSucc 1707859933, Int.ofNat 8860894199, Int.ofNat 2156930736, Int.ofNat 4733759426, Int.ofNat 760458477, Int.negSucc 1621921215, Int.negSucc 1728335845, Int.negSucc 1755218693,
    Int.negSucc 764876058, Int.negSucc 364652657, Int.negSucc 91950556, Int.negSucc 22773120, Int.negSucc 2570195, Int.ofNat 91401, Int.ofNat 141840, Int.ofNat 30835,
    Int.ofNat 2918, Int.ofNat 4096, Int.ofNat 6945, Int.negSucc 4174, Int.negSucc 5134, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30868379274, Int.ofNat 65076640059, Int.negSucc 62565523648, Int.ofNat 66985411909, Int.negSucc 64431416745, Int.ofNat 69476639138, Int.negSucc 65481749566, Int.ofNat 69927866581,
    Int.negSucc 62793303800, Int.ofNat 64769891309, Int.negSucc 53050105185, Int.ofNat 50621084921, Int.negSucc 34118945286, Int.ofNat 26483626869, Int.negSucc 7425874049, Int.negSucc 3616566528,
    Int.ofNat 20129642518, Int.negSucc 29705147995, Int.ofNat 37282943707, Int.negSucc 39657569537, Int.ofNat 34619849454, Int.negSucc 28193372163, Int.ofNat 13599960741, Int.negSucc 4626743805,
    Int.negSucc 10372307101, Int.ofNat 11870903826, Int.negSucc 18991059400, Int.ofNat 10857283886, Int.negSucc 9129589562, Int.ofNat 2147947153, Int.ofNat 4310389929, Int.negSucc 114535250,
    Int.ofNat 7592177876, Int.ofNat 1654996425, Int.ofNat 2541255265, Int.negSucc 93572220, Int.negSucc 1774432729, Int.negSucc 1503909200, Int.negSucc 1428876636, Int.negSucc 611498939,
    Int.negSucc 292833518, Int.negSucc 74515070, Int.negSucc 18741063, Int.negSucc 2138610, Int.ofNat 82242, Int.ofNat 123870, Int.ofNat 29234, Int.ofNat 4379,
    Int.ofNat 2920, Int.ofNat 6253, Int.negSucc 3904, Int.negSucc 5134, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19695989775, Int.negSucc 33601946927, Int.ofNat 38008945071, Int.negSucc 30756826718, Int.ofNat 33641353185, Int.negSucc 24739448348, Int.ofNat 25790047741, Int.negSucc 15201359329,
    Int.ofNat 14153109063, Int.negSucc 2377207985, Int.negSucc 613041055, Int.ofNat 12143503170, Int.negSucc 16107571871, Int.ofNat 24906800251, Int.negSucc 28012493353, Int.ofNat 31115209972,
    Int.negSucc 31403108018, Int.ofNat 26858059085, Int.negSucc 23827519060, Int.ofNat 12570175048, Int.negSucc 8563526321, Int.negSucc 4893844589, Int.ofNat 5597183369, Int.negSucc 15180903749,
    Int.ofNat 10485087788, Int.negSucc 12495303639, Int.ofNat 6352417644, Int.negSucc 1707628039, Int.ofNat 1323091476, Int.ofNat 6135329137, Int.ofNat 620765288, Int.ofNat 5576810548,
    Int.ofNat 916455021, Int.ofNat 872846241, Int.negSucc 636094922, Int.negSucc 1740776712, Int.negSucc 1257116265, Int.negSucc 1122312766, Int.negSucc 471132524, Int.negSucc 226057457,
    Int.negSucc 57960104, Int.negSucc 14777465, Int.negSucc 1699731, Int.ofNat 73365, Int.ofNat 104538, Int.ofNat 26482, Int.ofNat 5887, Int.ofNat 1615,
    Int.ofNat 5031, Int.negSucc 3510, Int.negSucc 4940, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11802917898, Int.negSucc 19772584860, Int.ofNat 24965035588, Int.negSucc 22546807048, Int.ofNat 28751509427, Int.negSucc 27536684064, Int.ofNat 34028080288, Int.negSucc 33505383054,
    Int.ofNat 39091317886, Int.negSucc 38439654461, Int.ofNat 41507784696, Int.negSucc 39746180495, Int.ofNat 38617877703, Int.negSucc 35048498857, Int.ofNat 28731455239, Int.negSucc 23635022915,
    Int.ofNat 12772576615, Int.negSucc 7922409589, Int.negSucc 4700382838, Int.ofNat 6517722266, Int.negSucc 16722587359, Int.ofNat 13689564040, Int.negSucc 18027348207, Int.ofNat 11734117624,
    Int.negSucc 9631151420, Int.ofNat 5094312753, Int.ofNat 973151423, Int.ofNat 446055420, Int.ofNat 6017319473, Int.negSucc 208330680, Int.ofNat 4267442869, Int.negSucc 30260772,
    Int.ofNat 435192000, Int.negSucc 773056464, Int.negSucc 1277926142, Int.negSucc 921618590, Int.negSucc 789034518, Int.negSucc 334862768, Int.negSucc 162942545, Int.negSucc 42617261,
    Int.negSucc 11139803, Int.negSucc 1329929, Int.ofNat 56426, Int.ofNat 83549, Int.ofNat 18914, Int.ofNat 10358, Int.negSucc 3369, Int.ofNat 6977,
    Int.negSucc 3034, Int.negSucc 4574, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r0_e0_M : List (List Int) := c2_LL_5_r0_e0_p0 ++ c2_LL_5_r0_e0_p1 ++ c2_LL_5_r0_e0_p2 ++ c2_LL_5_r0_e0_p3 ++ c2_LL_5_r0_e0_p4 ++ c2_LL_5_r0_e0_p5 ++ c2_LL_5_r0_e0_p6
private def c2_LL_5_r0_e0 : List (List Int) × Nat := (c2_LL_5_r0_e0_M, 40986187872273802)
private def c2_LL_5_r0 : List (List (List Int) × Nat) := [c2_LL_5_r0_e0]

private def c2_LL_5_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 40012701895389113, Int.negSucc 169600041109473397, Int.ofNat 348832907385636286, Int.negSucc 440844613347446322, Int.ofNat 354301677475784435, Int.negSucc 154806073327124430, Int.negSucc 19701822147323078, Int.ofNat 86908058999756534,
    Int.negSucc 63581681800984940, Int.ofNat 14108297519872688, Int.ofNat 15943895497719411, Int.negSucc 20266927565357605, Int.ofNat 12756013235785849, Int.negSucc 5371753528069189, Int.ofNat 1607177979299958, Int.negSucc 345160177647477,
    Int.ofNat 51888487267111, Int.negSucc 4398938607674, Int.ofNat 125092107555, Int.negSucc 63778607340, Int.negSucc 43266252532, Int.negSucc 90044321024, Int.negSucc 30069270086, Int.negSucc 100229131448,
    Int.negSucc 39215310659, Int.negSucc 9199629516, Int.ofNat 7715400789, Int.ofNat 103164247724, Int.ofNat 81526222613, Int.ofNat 79550366720, Int.ofNat 26727843538, Int.negSucc 81550162461,
    Int.negSucc 112425833133, Int.negSucc 104035398818, Int.negSucc 10308142463, Int.ofNat 99932187350, Int.ofNat 132486706541, Int.ofNat 93996068806, Int.negSucc 89500934241, Int.negSucc 222939594935,
    Int.negSucc 27138704545, Int.ofNat 198833236301, Int.ofNat 89959415358, Int.negSucc 109624511853, Int.negSucc 82426566152, Int.ofNat 40473655046, Int.ofNat 48869405189, Int.negSucc 9402409652,
    Int.negSucc 21758748598, Int.ofNat 993777076, Int.ofNat 7673103345, Int.negSucc 375429296, Int.negSucc 2043267273, Int.ofNat 1114400103, Int.ofNat 352770929, Int.negSucc 1560129996,
    Int.negSucc 546427728, Int.ofNat 1156754904, Int.ofNat 1307878096, Int.ofNat 307580609, Int.negSucc 665778381, Int.negSucc 833068757, Int.negSucc 447927325, Int.negSucc 54079368,
    Int.ofNat 148314819, Int.ofNat 171164333, Int.ofNat 119204904, Int.ofNat 64594802, Int.ofNat 28627800, Int.ofNat 11036158, Int.ofNat 3662822, Int.ofNat 1092476,
    Int.ofNat 284976, Int.ofNat 67502, Int.ofNat 13867, Int.ofNat 2514, Int.ofNat 351, Int.ofNat 24, Int.negSucc 7, Int.negSucc 4
],
  [
    Int.negSucc 352467673116331850, Int.ofNat 794593575190131418, Int.negSucc 939304070777305822, Int.ofNat 906095067081246265, Int.negSucc 609631972292886885, Int.ofNat 198147076596463114, Int.ofNat 101532515843425074, Int.negSucc 184617050305938452,
    Int.ofNat 113995035102896510, Int.negSucc 14900405808076766, Int.negSucc 37211127378895696, Int.ofNat 40188968106632196, Int.negSucc 23665357820907180, Int.ofNat 9446348800586346, Int.negSucc 2665308456586073, Int.ofNat 530549234319949,
    Int.negSucc 70369251857828, Int.ofNat 4270938680693, Int.ofNat 179662591741, Int.ofNat 123443790789, Int.ofNat 29122672650, Int.negSucc 176707505275, Int.negSucc 102433889065, Int.negSucc 226111354187,
    Int.negSucc 96402912286, Int.negSucc 8740552401, Int.ofNat 33100520128, Int.ofNat 224078816159, Int.ofNat 161891345169, Int.ofNat 132614878415, Int.ofNat 49130058763, Int.negSucc 168439684264,
    Int.negSucc 204627995273, Int.negSucc 191770426946, Int.negSucc 46592062111, Int.ofNat 207139614399, Int.ofNat 266003098034, Int.ofNat 168338047419, Int.negSucc 148302734791, Int.negSucc 441712657313,
    Int.negSucc 95271863424, Int.ofNat 414583400320, Int.ofNat 210017448665, Int.negSucc 244209815401, Int.negSucc 178500930892, Int.ofNat 101568288309, Int.ofNat 100019380773, Int.negSucc 31083894054,
    Int.negSucc 40990346706, Int.ofNat 7370990290, Int.ofNat 12131422057, Int.negSucc 2002014543, Int.negSucc 1979200625, Int.ofNat 1730221342, Int.ofNat 1765324, Int.negSucc 2482351227,
    Int.negSucc 1194641338, Int.ofNat 2148340426, Int.ofNat 2790298931, Int.ofNat 528890793, Int.negSucc 1351419129, Int.negSucc 1632654026, Int.negSucc 912091444, Int.negSucc 94243053,
    Int.ofNat 296999812, Int.ofNat 340862398, Int.ofNat 238963790, Int.ofNat 127667773, Int.ofNat 57270786, Int.ofNat 21726173, Int.ofNat 7313788, Int.ofNat 2142656,
    Int.ofNat 568169, Int.ofNat 131803, Int.ofNat 27609, Int.ofNat 4878, Int.ofNat 697, Int.ofNat 46, Int.negSucc 15, Int.negSucc 9
],
  [
    Int.ofNat 716386849406150004, Int.negSucc 1345552538497947158, Int.ofNat 1080411878900360344, Int.negSucc 665553674432045453, Int.ofNat 211610089699016349, Int.ofNat 124455048449518928, Int.negSucc 247563064037740334, Int.ofNat 189913940546122582,
    Int.negSucc 66534262107533497, Int.negSucc 23057124911476080, Int.ofNat 49780710795426674, Int.negSucc 37491372981638469, Int.ofNat 17905727581015989, Int.negSucc 5797524806783455, Int.ofNat 1222585541930188, Int.negSucc 136956529060143,
    Int.negSucc 4602967300659, Int.ofNat 5591806268077, Int.negSucc 692332994915, Int.negSucc 125681589312, Int.negSucc 113921063302, Int.negSucc 193874693874, Int.negSucc 63703907308, Int.negSucc 199138522258,
    Int.negSucc 67902179664, Int.negSucc 11793441356, Int.ofNat 24696608603, Int.ofNat 210401088279, Int.ofNat 158206012603, Int.ofNat 155103291556, Int.ofNat 44125418178, Int.negSucc 170494155721,
    Int.negSucc 224904510412, Int.negSucc 204681813243, Int.negSucc 9149081680, Int.ofNat 209567249625, Int.ofNat 263147554836, Int.ofNat 177596559665, Int.negSucc 194428975904, Int.negSucc 446357721066,
    Int.negSucc 32551247770, Int.ofNat 406846530758, Int.ofNat 163236189405, Int.negSucc 229301693382, Int.negSucc 155958589721, Int.ofNat 87490614108, Int.ofNat 94139848741, Int.negSucc 21799779886,
    Int.negSucc 42348384796, Int.ofNat 2954489534, Int.ofNat 15026054753, Int.negSucc 923182201, Int.negSucc 4000288145, Int.ofNat 2213137103, Int.ofNat 648577322, Int.negSucc 3131067556,
    Int.negSucc 1024505215, Int.ofNat 2388268912, Int.ofNat 2589194973, Int.ofNat 541667606, Int.negSucc 1365586611, Int.negSucc 1658875985, Int.negSucc 871357181, Int.negSucc 88703209,
    Int.ofNat 303187818, Int.ofNat 341438632, Int.ofNat 235178744, Int.ofNat 126469729, Int.ofNat 55714926, Int.ofNat 21347910, Int.ofNat 7050220, Int.ofNat 2090086,
    Int.ofNat 542568, Int.ofNat 127623, Int.ofNat 26060, Int.ofNat 4672, Int.ofNat 642, Int.ofNat 39, Int.negSucc 15, Int.negSucc 9
],
  [
    Int.negSucc 461207606783392354, Int.ofNat 743860571733312784, Int.negSucc 302051838807541038, Int.negSucc 178842274382944921, Int.ofNat 479867835120838922, Int.negSucc 511424010749358685, Int.ofNat 342421381634821078, Int.negSucc 123131100596745036,
    Int.negSucc 26498215938139371, Int.ofNat 75144971777464748, Int.negSucc 59434321599932263, Int.ofNat 28453308717261632, Int.negSucc 8135596886637715, Int.ofNat 650410696057777, Int.ofNat 539440876738652, Int.negSucc 268252293761032,
    Int.ofNat 64738502851095, Int.negSucc 9428632866424, Int.ofNat 169265158869, Int.ofNat 212896365150, Int.ofNat 46282265204, Int.negSucc 155747574022, Int.negSucc 99586316710, Int.negSucc 227978695568,
    Int.negSucc 83513218827, Int.negSucc 4234515486, Int.ofNat 49472543445, Int.ofNat 234840601550, Int.ofNat 160813013859, Int.ofNat 124810879498, Int.ofNat 25900582935, Int.negSucc 187081007846,
    Int.negSucc 207780244021, Int.negSucc 175545281455, Int.negSucc 21507877456, Int.ofNat 220776451178, Int.ofNat 265164732117, Int.ofNat 141632825578, Int.negSucc 182135175849, Int.negSucc 428781993183,
    Int.negSucc 53007705857, Int.ofNat 419729252202, Int.ofNat 181260931111, Int.negSucc 256426548918, Int.negSucc 165795997963, Int.ofNat 111698213526, Int.ofNat 96490708020, Int.negSucc 36800948378,
    Int.negSucc 40612317269, Int.ofNat 9916775699, Int.ofNat 12218913691, Int.negSucc 2948887573, Int.negSucc 1884505530, Int.ofNat 2009027774, Int.negSucc 238170398, Int.negSucc 2562802711,
    Int.negSucc 967312840, Int.ofNat 2263776070, Int.ofNat 2721346289, Int.ofNat 401293816, Int.negSucc 1427416461, Int.negSucc 1615609189, Int.negSucc 860612813, Int.negSucc 57767866,
    Int.ofNat 310604531, Int.ofNat 338613552, Int.ofNat 232423540, Int.ofNat 122351957, Int.ofNat 54173734, Int.ofNat 20334723, Int.ofNat 6763876, Int.ofNat 1962552,
    Int.ofNat 513786, Int.ofNat 117958, Int.ofNat 24298, Int.ofNat 4220, Int.ofNat 576, Int.ofNat 29, Int.negSucc 16, Int.negSucc 8
],
  [
    Int.negSucc 360659737903454185, Int.ofNat 834272144083906488, Int.negSucc 1062246613268968998, Int.ofNat 1172342635869537682, Int.negSucc 1012969273360732128, Int.ofNat 632234342259175116, Int.negSucc 218680174377959963, Int.negSucc 56521950357590113,
    Int.ofNat 146475641938407443, Int.negSucc 114816885801929972, Int.ofNat 51883814985365756, Int.negSucc 9999357625107221, Int.negSucc 4250512012416842, Int.ofNat 4384337068085088, Int.negSucc 1840312625791102, Int.ofNat 453445132035433,
    Int.negSucc 66095535827917, Int.ofNat 4328653317363, Int.ofNat 1142988275117, Int.negSucc 210582565937, Int.negSucc 208219098919, Int.negSucc 240227823777, Int.negSucc 79923675780, Int.negSucc 194658393087,
    Int.negSucc 35695131405, Int.ofNat 8682195223, Int.ofNat 53651315970, Int.ofNat 221078980134, Int.ofNat 141590890880, Int.ofNat 140364865711, Int.ofNat 14916060784, Int.negSucc 190683581700,
    Int.negSucc 221378660163, Int.negSucc 191790446765, Int.ofNat 24576615824, Int.ofNat 236472900697, Int.ofNat 254304109854, Int.ofNat 143578101436, Int.negSucc 237060049472, Int.negSucc 441893831142,
    Int.ofNat 31365825496, Int.ofNat 429331458999, Int.ofNat 112450530087, Int.negSucc 256792459757, Int.negSucc 127997809984, Int.ofNat 106232805834, Int.ofNat 82379672764, Int.negSucc 30655073109,
    Int.negSucc 38317556615, Int.ofNat 5892364603, Int.ofNat 13831756622, Int.negSucc 1455525245, Int.negSucc 3653291303, Int.ofNat 2146296821, Int.ofNat 450892182, Int.negSucc 3134064296,
    Int.negSucc 808518506, Int.ofNat 2595084790, Int.ofNat 2497862610, Int.ofNat 320962334, Int.negSucc 1460725207, Int.negSucc 1630651247, Int.negSucc 797004553, Int.negSucc 32171818,
    Int.ofNat 321077904, Int.ofNat 337830047, Int.ofNat 225355127, Int.ofNat 118465200, Int.ofNat 51265055, Int.ofNat 19285678, Int.ofNat 6275182, Int.ofNat 1826416,
    Int.ofNat 467218, Int.ofNat 107570, Int.ofNat 21561, Int.ofNat 3728, Int.ofNat 482, Int.ofNat 17, Int.negSucc 17, Int.negSucc 8
],
  [
    Int.ofNat 962430378657284579, Int.negSucc 1899873048640356663, Int.ofNat 1763080036709608584, Int.negSucc 1413329902218546633, Int.ofNat 863020962984427311, Int.negSucc 279892786970649847, Int.negSucc 130994115154725768, Int.ofNat 278724774083527108,
    Int.negSucc 226373436543240278, Int.ofNat 107034583102497060, Int.negSucc 18466994313500594, Int.negSucc 15227268963117241, Int.ofNat 15380032492091269, Int.negSucc 7269830220358348, Int.ofNat 2067211497325236, Int.negSucc 330541908053889,
    Int.ofNat 18235129390782, Int.ofNat 4014175680214, Int.negSucc 1855673941906, Int.negSucc 70729113882, Int.ofNat 96304592443, Int.negSucc 92740160696, Int.negSucc 79576325039, Int.negSucc 221446263103,
    Int.negSucc 54712296183, Int.ofNat 3797998391, Int.ofNat 79753765258, Int.ofNat 248695258412, Int.ofNat 155155635003, Int.ofNat 108404511814, Int.negSucc 20857593396, Int.negSucc 220079816016,
    Int.negSucc 210758059036, Int.negSucc 139881462689, Int.ofNat 31059372173, Int.ofNat 243070305514, Int.ofNat 256709253557, Int.ofNat 85072348333, Int.negSucc 246561715451, Int.negSucc 392210387855,
    Int.ofNat 34403944412, Int.ofNat 418560440958, Int.ofNat 118167276237, Int.negSucc 273037074602, Int.negSucc 135770962862, Int.ofNat 127988484593, Int.ofNat 86915281421, Int.negSucc 46619957229,
    Int.negSucc 38889548851, Int.ofNat 14456635897, Int.ofNat 12163796306, Int.negSucc 4683840178, Int.negSucc 1694484275, Int.ofNat 2525181031, Int.negSucc 698734638, Int.negSucc 2700812122,
    Int.negSucc 499390567, Int.ofNat 2476420260, Int.ofNat 2552410087, Int.ofNat 145889518, Int.negSucc 1562142430, Int.negSucc 1570846868, Int.negSucc 755802863, Int.ofNat 11618948,
    Int.ofNat 334007761, Int.ofNat 332453277, Int.ofNat 219075226, Int.ofNat 112043799, Int.ofNat 48330486, Int.ofNat 17762621, Int.ofNat 5766906, Int.ofNat 1641152,
    Int.ofNat 418533, Int.ofNat 94076, Int.ofNat 18707, Int.ofNat 3126, Int.ofNat 382, Int.ofNat 5, Int.negSucc 18, Int.negSucc 8
],
  [
    Int.negSucc 795920843531822328, Int.ofNat 1484540028441630602, Int.negSucc 1160643311842241739, Int.ofNat 655989456163013717, Int.negSucc 101047948560247261, Int.negSucc 315541515896854119, Int.ofNat 468974737157381224, Int.negSucc 383636179235288664,
    Int.ofNat 195722618516108367, Int.negSucc 39632811291483058, Int.negSucc 30995365087387669, Int.ofNat 36833872768017415, Int.negSucc 20191498346468302, Int.ofNat 6716398922292061, Int.negSucc 1236436527400702, Int.ofNat 50987617147144,
    Int.ofNat 21657029273046, Int.negSucc 4339405093217, Int.ofNat 1049753130644, Int.ofNat 476108654357, Int.negSucc 269291528878, Int.negSucc 335159010221, Int.negSucc 128821318468, Int.negSucc 188935616584,
    Int.ofNat 17232584861, Int.ofNat 43643109776, Int.ofNat 104392167806, Int.ofNat 233751358205, Int.ofNat 108538026062, Int.ofNat 107250410612, Int.negSucc 37127473192, Int.negSucc 217306933423,
    Int.negSucc 203467422499, Int.negSucc 161127889313, Int.ofNat 77377032417, Int.ofNat 272552811230, Int.ofNat 228685362278, Int.ofNat 78686732951, Int.negSucc 294215410262, Int.negSucc 414591806109,
    Int.ofNat 130911696309, Int.ofNat 448691345968, Int.ofNat 27735688540, Int.negSucc 292390642326, Int.negSucc 78585818904, Int.ofNat 133659199520, Int.ofNat 60252614846, Int.negSucc 44600333827,
    Int.negSucc 30121536034, Int.ofNat 10796749520, Int.ofNat 11149143486, Int.negSucc 2379490821, Int.negSucc 2803704992, Int.ofNat 1975182212, Int.ofNat 37437121, Int.negSucc 3043003386,
    Int.negSucc 414818608, Int.ofNat 2877702833, Int.ofNat 2308082401, Int.negSucc 43346563, Int.negSucc 1595253555, Int.negSucc 1563459480, Int.negSucc 671326870, Int.ofNat 55474875,
    Int.ofNat 345096730, Int.ofNat 328963190, Int.ofNat 208695085, Int.ofNat 105687707, Int.ofNat 44413809, Int.ofNat 16200517, Int.ofNat 5142058, Int.ofNat 1450434,
    Int.ofNat 361929, Int.ofNat 80276, Int.ofNat 15569, Int.ofNat 2512, Int.ofNat 283, Int.negSucc 8, Int.negSucc 18, Int.negSucc 7
],
  [
    Int.ofNat 134703901459653854, Int.negSucc 178875188868102659, Int.negSucc 65363974848657711, Int.ofNat 375333693512389414, Int.negSucc 615642447672929483, Int.ofNat 670702768678736804, Int.negSucc 525681093215455954, Int.ofNat 278084414955087368,
    Int.negSucc 60462561660626320, Int.negSucc 52082837664118023, Int.ofNat 69034123774657442, Int.negSucc 42877301682714331, Int.ofNat 16404971997055905, Int.negSucc 3491572939610777, Int.ofNat 113283549877937, Int.ofNat 112632235166294,
    Int.negSucc 10083987006813, Int.negSucc 530362752001, Int.negSucc 797495627619, Int.negSucc 832441306770, Int.negSucc 130968869562, Int.ofNat 15513302077, Int.negSucc 7554166632, Int.negSucc 178393672704,
    Int.negSucc 2263840346, Int.ofNat 14756336892, Int.ofNat 117872404925, Int.ofNat 248268379851, Int.ofNat 136541727693, Int.ofNat 82080642486, Int.negSucc 88342016738, Int.negSucc 255520383896,
    Int.negSucc 206355336635, Int.negSucc 81659750164, Int.ofNat 112599307833, Int.ofNat 263040618826, Int.ofNat 227076490669, Int.negSucc 3371128691, Int.negSucc 330513741981, Int.negSucc 314390556851,
    Int.ofNat 167009708094, Int.ofNat 389757170402, Int.ofNat 13502023014, Int.negSucc 278369206185, Int.negSucc 80945428266, Int.ofNat 141953513427, Int.ofNat 66732545844, Int.negSucc 56841470495,
    Int.negSucc 33917112017, Int.ofNat 19615682353, Int.ofNat 11470497707, Int.negSucc 6761895418, Int.negSucc 1403324508, Int.ofNat 3146691742, Int.negSucc 1322895722, Int.negSucc 2834935100,
    Int.ofNat 216800126, Int.ofNat 2742355018, Int.ofNat 2228923593, Int.negSucc 231861952, Int.negSucc 1719409681, Int.negSucc 1479139536, Int.negSucc 596603065, Int.ofNat 106102535,
    Int.ofNat 359953864, Int.ofNat 319557955, Int.ofNat 198696385, Int.ofNat 97463862, Int.ofNat 40423864, Int.ofNat 14396237, Int.ofNat 4503795, Int.ofNat 1244537,
    Int.ofNat 304663, Int.ofNat 66250, Int.ofNat 12427, Int.ofNat 1938, Int.ofNat 184, Int.negSucc 17, Int.negSucc 18, Int.negSucc 7
]
]

private def c2_LL_5_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 366246585142495762, Int.negSucc 758640177367332182, Int.ofNat 813259798541450642, Int.negSucc 834091128295989595, Int.ofNat 753939897354969517, Int.negSucc 552176218696654639, Int.ofNat 283425024137883374, Int.negSucc 46497583073667096,
    Int.negSucc 85353404020832477, Int.ofNat 108638338971219794, Int.negSucc 72898712360672516, Int.ofNat 31119007258867644, Int.negSucc 7508232791749466, Int.ofNat 202895604460972, Int.ofNat 396533196653167, Int.negSucc 38618026853656,
    Int.negSucc 23894847738619, Int.negSucc 1485716642087, Int.ofNat 1194960388564, Int.ofNat 1171346677079, Int.ofNat 94346860522, Int.negSucc 362952059877, Int.negSucc 238122514605, Int.negSucc 198397244941,
    Int.ofNat 77621366882, Int.ofNat 88560286350, Int.ofNat 174682666055, Int.ofNat 240477639485, Int.ofNat 57080267768, Int.ofNat 46422643673, Int.negSucc 113762880890, Int.negSucc 239150439920,
    Int.negSucc 155627010824, Int.negSucc 99475073645, Int.ofNat 140719639541, Int.ofNat 300364186832, Int.ofNat 172189670402, Int.negSucc 24092106887, Int.negSucc 340646229010, Int.negSucc 335852069588,
    Int.ofNat 247045872087, Int.ofNat 434959457513, Int.negSucc 83085271430, Int.negSucc 316993095568, Int.negSucc 8574286087, Int.ofNat 161374525391, Int.ofNat 26486273507, Int.negSucc 61124948589,
    Int.negSucc 16580584545, Int.ofNat 17259218889, Int.ofNat 6304405608, Int.negSucc 3688784995, Int.negSucc 1151748173, Int.ofNat 1633843970, Int.negSucc 689215549, Int.negSucc 2726038805,
    Int.ofNat 194380913, Int.ofNat 3133022335, Int.ofNat 1969517468, Int.negSucc 531753498, Int.negSucc 1730966059, Int.negSucc 1432181791, Int.negSucc 495420082, Int.ofNat 163127375,
    Int.ofNat 367198829, Int.ofNat 311519003, Int.ofNat 185238622, Int.ofNat 89109635, Int.ofNat 35967828, Int.ofNat 12556477, Int.ofNat 3848541, Int.ofNat 1037278,
    Int.ofNat 249728, Int.ofNat 52353, Int.ofNat 9641, Int.ofNat 1375, Int.ofNat 109, Int.negSucc 26, Int.negSucc 17, Int.negSucc 6
],
  [
    Int.negSucc 400997597952359905, Int.ofNat 782574004641199658, Int.negSucc 716169717269832225, Int.ofNat 586897628763405806, Int.negSucc 393268134240121527, Int.ofNat 168364325036750502, Int.ofNat 25768219514873772, Int.negSucc 134439133220743464,
    Int.ofNat 147515933712408232, Int.negSucc 101568172643138406, Int.ofNat 46693394095667569, Int.negSucc 12367944768591995, Int.ofNat 227487073083842, Int.ofNat 975219856109227, Int.negSucc 130285576545162, Int.negSucc 99365962221876,
    Int.ofNat 13918840279497, Int.ofNat 13176373586268, Int.ofNat 285135922454, Int.negSucc 1838540445494, Int.negSucc 930655307938, Int.negSucc 63919179627, Int.ofNat 116181187946, Int.negSucc 44000005603,
    Int.ofNat 93243954267, Int.ofNat 33613926885, Int.ofNat 154056077290, Int.ofNat 206490037535, Int.ofNat 90013007898, Int.ofNat 43360450648, Int.negSucc 164898739395, Int.negSucc 268672267360,
    Int.negSucc 182313182721, Int.negSucc 4498998555, Int.ofNat 215925981834, Int.ofNat 262946196789, Int.ofNat 158056151197, Int.negSucc 115756194003, Int.negSucc 407029139899, Int.negSucc 180966970030,
    Int.ofNat 329930285002, Int.ofNat 308556707586, Int.negSucc 132256332186, Int.negSucc 251350144561, Int.ofNat 4207695877, Int.ofNat 140940696025, Int.ofNat 31036600892, Int.negSucc 61412593385,
    Int.negSucc 23203887997, Int.ofNat 22914245020, Int.ofNat 9379285554, Int.negSucc 8282960408, Int.negSucc 990758563, Int.ofNat 3575678405, Int.negSucc 1987515386, Int.negSucc 2839344349,
    Int.ofNat 1146802229, Int.ofNat 2979122706, Int.ofNat 1691138796, Int.negSucc 709460973, Int.negSucc 1843489181, Int.negSucc 1317683562, Int.negSucc 387522194, Int.ofNat 212781968,
    Int.ofNat 378730783, Int.ofNat 296922345, Int.ofNat 171633927, Int.ofNat 79816973, Int.ofNat 31408313, Int.ofNat 10727321, Int.ofNat 3188984, Int.ofNat 846649,
    Int.ofNat 195558, Int.ofNat 40553, Int.ofNat 6940, Int.ofNat 952, Int.ofNat 37, Int.negSucc 30, Int.negSucc 15, Int.negSucc 5
],
  [
    Int.ofNat 161098673841249363, Int.negSucc 296468186732544822, Int.ofNat 221605333323354954, Int.negSucc 107729556216426286, Int.negSucc 21416583595640527, Int.ofNat 129514109951401661, Int.negSucc 182738310794784165, Int.ofNat 171172842939925686,
    Int.negSucc 116499266882584678, Int.ofNat 55785612333986075, Int.negSucc 15621287005782736, Int.negSucc 19959950107048, Int.ofNat 1754157521069722, Int.negSucc 282694466449156, Int.negSucc 248215791388977, Int.ofNat 73316694368121,
    Int.ofNat 38686670572721, Int.negSucc 12881181608602, Int.negSucc 7195987666145, Int.ofNat 1132066500001, Int.ofNat 1244339373897, Int.ofNat 104150866254, Int.negSucc 300445348967, Int.negSucc 246667658407,
    Int.ofNat 98148657433, Int.ofNat 121204709334, Int.ofNat 245890631323, Int.ofNat 228046815805, Int.negSucc 3165328134, Int.negSucc 43995768403, Int.negSucc 207850783742, Int.negSucc 241069309450,
    Int.negSucc 66561031864, Int.ofNat 6904120142, Int.ofNat 198373164857, Int.ofNat 290218377716, Int.ofNat 72926177541, Int.negSucc 161455803920, Int.negSucc 338721028439, Int.negSucc 174828503673,
    Int.ofNat 341398231827, Int.ofNat 347067623341, Int.negSucc 195963497016, Int.negSucc 300146641423, Int.ofNat 71533538690, Int.ofNat 173803186512, Int.negSucc 15666242670, Int.negSucc 74508568152,
    Int.ofNat 1705307194, Int.ofNat 23879567785, Int.negSucc 776543868, Int.negSucc 5224455646, Int.ofNat 1432701091, Int.ofNat 1077879196, Int.negSucc 1777733051, Int.negSucc 2039295895,
    Int.ofNat 1035773428, Int.ofNat 3209751516, Int.ofNat 1429039030, Int.negSucc 1092284384, Int.negSucc 1813306959, Int.negSucc 1213170687, Int.negSucc 277536123, Int.ofNat 273921944,
    Int.ofNat 377799178, Int.ofNat 282697844, Int.ofNat 155817454, Int.ofNat 70231872, Int.ofNat 26942665, Int.ofNat 8877156, Int.ofNat 2599907, Int.ofNat 658745,
    Int.ofNat 151119, Int.ofNat 29189, Int.ofNat 4954, Int.ofNat 552, Int.negSucc 2, Int.negSucc 32, Int.negSucc 13, Int.negSucc 5
],
  [
    Int.ofNat 43836184233929293, Int.negSucc 99506314865068535, Int.ofNat 130841712275740001, Int.negSucc 169473417273245742, Int.ofNat 197441821218704767, Int.negSucc 197775637441429321, Int.ofNat 164567953916510067, Int.negSucc 108879388289411955,
    Int.ofNat 52875315068598527, Int.negSucc 15040172482471793, Int.negSucc 609978472087518, Int.ofNat 2353080041719719, Int.negSucc 380300129914797, Int.negSucc 453673737140470, Int.ofNat 180137427378498, Int.ofNat 76003477634743,
    Int.negSucc 51652549861767, Int.negSucc 11532801181562, Int.ofNat 10566440473861, Int.ofNat 2575332763021, Int.negSucc 1936152913528, Int.negSucc 941400200256, Int.ofNat 10338095986, Int.ofNat 186924155731,
    Int.ofNat 267196143095, Int.ofNat 85435851780, Int.ofNat 181243191113, Int.ofNat 98477894210, Int.negSucc 3223721962, Int.negSucc 14180930034, Int.negSucc 226279859729, Int.negSucc 221112374475,
    Int.negSucc 120094978056, Int.ofNat 73976034334, Int.ofNat 312861232873, Int.ofNat 220438420031, Int.ofNat 35152001713, Int.negSucc 222954702228, Int.negSucc 426553969561, Int.ofNat 1009137442,
    Int.ofNat 477004095714, Int.ofNat 162095567250, Int.negSucc 295535528734, Int.negSucc 174378468072, Int.ofNat 113912935463, Int.ofNat 111966115906, Int.negSucc 21381657202, Int.negSucc 53195715581,
    Int.negSucc 4888025516, Int.ofNat 21056447689, Int.ofNat 5065797006, Int.negSucc 7897459530, Int.negSucc 417615641, Int.ofNat 3314872799, Int.negSucc 2484351736, Int.negSucc 2507485220,
    Int.ofNat 2167682178, Int.ofNat 3054685001, Int.ofNat 906943712, Int.negSucc 1232706861, Int.negSucc 1864407115, Int.negSucc 1068805893, Int.negSucc 144087714, Int.ofNat 313712988,
    Int.ofNat 380156340, Int.ofNat 262688524, Int.ofNat 139328296, Int.ofNat 60792832, Int.ofNat 22380254, Int.ofNat 7254106, Int.ofNat 2016933, Int.ofNat 508505,
    Int.ofNat 108418, Int.ofNat 21022, Int.ofNat 3089, Int.ofNat 312, Int.negSucc 38, Int.negSucc 31, Int.negSucc 11, Int.negSucc 4
],
  [
    Int.negSucc 99221391928930736, Int.ofNat 198316129236006378, Int.negSucc 195884873348747101, Int.ofNat 185976174835097878, Int.negSucc 163234950681404677, Int.ofNat 126377681945855658, Int.negSucc 81257447409599689, Int.ofNat 39304487870716592,
    Int.negSucc 10910458960046793, Int.negSucc 1178132670793322, Int.ofNat 2328973535318355, Int.negSucc 274153774260146, Int.negSucc 641859942048408, Int.ofNat 277267655676791, Int.ofNat 124234563591509, Int.negSucc 115343250103692,
    Int.negSucc 9880453635150, Int.ofNat 31456461387332, Int.negSucc 1065245533528, Int.negSucc 7180131828950, Int.negSucc 322764833666, Int.ofNat 1431861868234, Int.ofNat 277330722533, Int.negSucc 187607357875,
    Int.ofNat 11404454533, Int.ofNat 81312478090, Int.ofNat 261706727783, Int.ofNat 171055011277, Int.negSucc 45653210731, Int.negSucc 142276551640, Int.negSucc 288364303498, Int.negSucc 206505771789,
    Int.ofNat 51621443847, Int.ofNat 158122490333, Int.ofNat 228125471069, Int.ofNat 205253764196, Int.negSucc 64885925804, Int.negSucc 304130174321, Int.negSucc 251637994086, Int.ofNat 78163853614,
    Int.ofNat 360076978635, Int.ofNat 149462152628, Int.negSucc 267508510154, Int.negSucc 206865878570, Int.ofNat 136866559540, Int.ofNat 149259252312, Int.negSucc 54916414353, Int.negSucc 75187838956,
    Int.ofNat 20400261018, Int.ofNat 27719185742, Int.negSucc 8650717272, Int.negSucc 6510304507, Int.ofNat 4537808198, Int.ofNat 325576493, Int.negSucc 3094283221, Int.negSucc 895773837,
    Int.ofNat 2050384003, Int.ofNat 2930865165, Int.ofNat 658630227, Int.negSucc 1627298221, Int.negSucc 1777741776, Int.negSucc 897035727, Int.negSucc 37518018, Int.ofNat 366466264,
    Int.ofNat 368040645, Int.ofNat 241735173, Int.ofNat 122442145, Int.ofNat 50998556, Int.ofNat 18402236, Int.ofNat 5633782, Int.ofNat 1558916, Int.ofNat 363913,
    Int.ofNat 78317, Int.ofNat 13386, Int.ofNat 1964, Int.ofNat 96, Int.negSucc 50, Int.negSucc 29, Int.negSucc 10, Int.negSucc 3
],
  [
    Int.ofNat 66482020147633100, Int.negSucc 129344356136318771, Int.ofNat 118286703301050779, Int.negSucc 99695786956403519, Int.ofNat 74809535993972751, Int.negSucc 47245435533579751, Int.ofNat 22588918621886561, Int.negSucc 5927538739478252,
    Int.negSucc 1198731475217767, Int.ofNat 1619093303739434, Int.ofNat 8186076496031, Int.negSucc 694912659949065, Int.ofNat 274129066584858, Int.ofNat 183564459676034, Int.negSucc 178539329558713, Int.negSucc 6096244316724,
    Int.ofNat 61479165672369, Int.negSucc 12529996608240, Int.negSucc 15630655679080, Int.ofNat 4815231893253, Int.ofNat 3470380715566, Int.negSucc 970722996248, Int.negSucc 1011522356403, Int.ofNat 89235115508,
    Int.ofNat 457318463830, Int.ofNat 221104084323, Int.ofNat 215314531412, Int.negSucc 60839498723, Int.negSucc 146446502236, Int.negSucc 101617580716, Int.negSucc 242576150184, Int.negSucc 78848056257,
    Int.ofNat 2067905471, Int.ofNat 123488405452, Int.ofNat 344206880107, Int.ofNat 117224734382, Int.negSucc 134144851144, Int.negSucc 270681321028, Int.negSucc 323914352339, Int.ofNat 183603326260,
    Int.ofNat 521768903538, Int.negSucc 27713781517, Int.negSucc 414395390807, Int.negSucc 50185729809, Int.ofNat 218877017824, Int.ofNat 51040614832, Int.negSucc 81466931201, Int.negSucc 28174889527,
    Int.ofNat 19756873862, Int.ofNat 11540819680, Int.negSucc 1750478498, Int.negSucc 4325008617, Int.ofNat 342465257, Int.ofNat 1805202871, Int.negSucc 2540044797, Int.negSucc 1589170677,
    Int.ofNat 3034643197, Int.ofNat 2794971638, Int.negSucc 83510289, Int.negSucc 1704241233, Int.negSucc 1714431930, Int.negSucc 732053921, Int.ofNat 103808934, Int.ofNat 388068720,
    Int.ofNat 356606298, Int.ofNat 217481026, Int.ofNat 104544015, Int.ofNat 42384369, Int.ofNat 14374664, Int.ofNat 4372895, Int.ofNat 1115576, Int.ofNat 263437,
    Int.ofNat 50225, Int.ofNat 8799, Int.ofNat 945, Int.ofNat 1, Int.negSucc 57, Int.negSucc 25, Int.negSucc 8, Int.negSucc 2
],
  [
    Int.negSucc 26655512967807755, Int.ofNat 50808468188498762, Int.negSucc 43659629319647864, Int.ofNat 33021480198813746, Int.negSucc 20922290922205578, Int.ofNat 9980258594135727, Int.negSucc 2504175399827640, Int.negSucc 677394309842644,
    Int.ofNat 706590414824321, Int.ofNat 221557451107652, Int.negSucc 534422576242602, Int.ofNat 141478346518563, Int.ofNat 234070478456746, Int.negSucc 199225770675936, Int.negSucc 15229380862989, Int.ofNat 92422721430570,
    Int.negSucc 27716900774284, Int.negSucc 25344590821429, Int.ofNat 15011332488402, Int.ofNat 5084274157846, Int.negSucc 5042870351960, Int.negSucc 1212414949552, Int.ofNat 1163975360258, Int.ofNat 676976575185,
    Int.ofNat 21460623758, Int.negSucc 79744956377, Int.ofNat 113787606808, Int.ofNat 17571893294, Int.negSucc 45914014028, Int.negSucc 193310145500, Int.negSucc 284992949017, Int.negSucc 117645573876,
    Int.ofNat 143321727422, Int.ofNat 312594662983, Int.ofNat 209449018467, Int.ofNat 25037461184, Int.negSucc 202086520153, Int.negSucc 383729116815, Int.negSucc 76245522640, Int.ofNat 371683261777,
    Int.ofNat 260958215317, Int.negSucc 148770949762, Int.negSucc 249463305683, Int.negSucc 21432117125, Int.ofNat 153142142286, Int.ofNat 69864131182, Int.negSucc 72612337420, Int.negSucc 52429586286,
    Int.ofNat 30921969985, Int.ofNat 24568207747, Int.negSucc 13807361545, Int.negSucc 6663637915, Int.ofNat 6874220605, Int.negSucc 510190304, Int.negSucc 4167406517, Int.ofNat 633856553,
    Int.ofNat 3031119795, Int.ofNat 2156132207, Int.negSucc 301411933, Int.negSucc 1997001052, Int.negSucc 1566991798, Int.negSucc 502675676, Int.ofNat 191685960, Int.ofNat 419099554,
    Int.ofNat 332836474, Int.ofNat 191089509, Int.ofNat 88295274, Int.ofNat 33484484, Int.ofNat 11243515, Int.ofNat 3139576, Int.ofNat 810259, Int.ofNat 169523,
    Int.ofNat 33445, Int.ofNat 4652, Int.ofNat 468, Int.negSucc 75, Int.negSucc 54, Int.negSucc 20, Int.negSucc 7, Int.negSucc 1
],
  [
    Int.ofNat 7081267945576831, Int.negSucc 13193789779881547, Int.ofNat 10550464428805429, Int.negSucc 6963069561220068, Int.ofNat 3443349485702389, Int.negSucc 923147307732862, Int.negSucc 172692059628422, Int.ofNat 155727163156339,
    Int.ofNat 189701766519454, Int.negSucc 239728400988014, Int.negSucc 25343625252845, Int.ofNat 227519919413692, Int.negSucc 149204380788321, Int.negSucc 45443548088075, Int.ofNat 110838824444678, Int.negSucc 34334939577414,
    Int.negSucc 35916556643382, Int.ofNat 27541975760691, Int.ofNat 5213639449381, Int.negSucc 11217627034052, Int.negSucc 3603530389, Int.ofNat 3545927574855, Int.negSucc 31786529939, Int.negSucc 754115391670,
    Int.ofNat 40245821786, Int.ofNat 321395821059, Int.ofNat 289250181176, Int.negSucc 156862185049, Int.negSucc 276634540576, Int.negSucc 214023290311, Int.negSucc 199007409070, Int.ofNat 134241707587,
    Int.ofNat 187918906066, Int.ofNat 123488264963, Int.ofNat 233809153891, Int.negSucc 42937644158, Int.negSucc 296565682764, Int.negSucc 201612623174, Int.negSucc 57659417301, Int.ofNat 279987896044,
    Int.ofNat 362322205195, Int.negSucc 190219565643, Int.negSucc 393382997419, Int.ofNat 81551453469, Int.ofNat 261332340994, Int.negSucc 24907477012, Int.negSucc 124314308446, Int.ofNat 7954097629,
    Int.ofNat 43225902832, Int.negSucc 4267961533, Int.negSucc 9771186716, Int.ofNat 2403600424, Int.ofNat 1195750005, Int.negSucc 1136662925, Int.negSucc 1903435940, Int.ofNat 60728943,
    Int.ofNat 3401118879, Int.ofNat 2036269197, Int.negSucc 1128425945, Int.negSucc 1988008871, Int.negSucc 1357163101, Int.negSucc 336265500, Int.ofNat 314413022, Int.ofNat 417194573,
    Int.ofNat 306385422, Int.ofNat 165159529, Int.ofNat 71035807, Int.ofNat 26498312, Int.ofNat 8131748, Int.ofNat 2293073, Int.ofNat 523316, Int.ofNat 113651,
    Int.ofNat 18309, Int.ofNat 2656, Int.ofNat 57, Int.negSucc 90, Int.negSucc 46, Int.negSucc 16, Int.negSucc 5, Int.negSucc 1
]
]

private def c2_LL_5_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 1289348291895064, Int.ofNat 2332914442069199, Int.negSucc 1693050631063284, Int.ofNat 912616162663985, Int.negSucc 280385615189953, Int.negSucc 26262218587115, Int.ofNat 42852578772075, Int.ofNat 30519331642982,
    Int.negSucc 11957343657376, Int.negSucc 94498083301212, Int.ofNat 142601602183188, Int.negSucc 52896267160201, Int.negSucc 75643491133139, Int.ofNat 100535553439820, Int.negSucc 21095525326727, Int.negSucc 46700173725793,
    Int.ofNat 35869795674825, Int.ofNat 5968740921352, Int.negSucc 18309540417022, Int.ofNat 3002368632465, Int.ofNat 6149109661312, Int.negSucc 1908205222274, Int.negSucc 1826605813604, Int.ofNat 924667345543,
    Int.ofNat 745649911358, Int.ofNat 27336128082, Int.negSucc 205802237263, Int.negSucc 298637887747, Int.negSucc 46298982421, Int.negSucc 145248989379, Int.negSucc 110032376881, Int.ofNat 48584398920,
    Int.ofNat 126879101740, Int.ofNat 360894765557, Int.ofNat 131580327938, Int.negSucc 210113285662, Int.negSucc 257798054595, Int.negSucc 305272592640, Int.ofNat 118709258879, Int.ofNat 560000090798,
    Int.ofNat 63174310235, Int.negSucc 443015483071, Int.negSucc 127529481687, Int.ofNat 212163635369, Int.ofNat 98948372304, Int.negSucc 56524546465, Int.negSucc 52896115236, Int.negSucc 2886459044,
    Int.ofNat 24232490511, Int.ofNat 11204851356, Int.negSucc 11772033373, Int.negSucc 4679863516, Int.ofNat 6469985959, Int.negSucc 1212251446, Int.negSucc 4173813911, Int.ofNat 2228570009,
    Int.ofNat 3582469605, Int.ofNat 883332373, Int.negSucc 1297516648, Int.negSucc 2054120411, Int.negSucc 1160025231, Int.negSucc 85217722, Int.ofNat 368798633, Int.ofNat 417061242,
    Int.ofNat 273734048, Int.ofNat 136570553, Int.ofNat 57145229, Int.ofNat 19398334, Int.ofNat 5989848, Int.ofNat 1489438, Int.ofNat 352785, Int.ofNat 63271,
    Int.ofNat 10926, Int.ofNat 922, Int.negSucc 68, Int.negSucc 95, Int.negSucc 39, Int.negSucc 12, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.ofNat 137235506065110, Int.negSucc 231255309970901, Int.ofNat 126391895906884, Int.negSucc 15640169602285, Int.negSucc 49061054425198, Int.ofNat 57467037534611, Int.negSucc 41465213834719, Int.ofNat 39491362352081,
    Int.negSucc 49459719007880, Int.ofNat 33756755029450, Int.ofNat 22502932323469, Int.negSucc 73034299987017, Int.ofNat 59413955899533, Int.ofNat 6173611793936, Int.negSucc 50972662710597, Int.ofNat 32376963698517,
    Int.ofNat 10599769640944, Int.negSucc 24078765879897, Int.ofNat 5586580797166, Int.ofNat 8904049523690, Int.negSucc 5035083093955, Int.negSucc 2233602393724, Int.ofNat 2411441558539, Int.ofNat 943272109648,
    Int.negSucc 692171537423, Int.negSucc 293230283205, Int.ofNat 138179626993, Int.negSucc 33646136312, Int.negSucc 211701150805, Int.negSucc 261970234871, Int.negSucc 101605395483, Int.ofNat 272671849257,
    Int.ofNat 365571782876, Int.ofNat 97078596175, Int.negSucc 42354496711, Int.negSucc 209063474919, Int.negSucc 347497424012, Int.negSucc 16682335307, Int.ofNat 311913245587, Int.ofNat 218226159023,
    Int.negSucc 30748120208, Int.negSucc 233093015243, Int.negSucc 159534933770, Int.ofNat 150656590641, Int.ofNat 177841471931, Int.negSucc 75861230038, Int.negSucc 114206410388, Int.ofNat 36214146039,
    Int.ofNat 51341287485, Int.negSucc 18537996157, Int.negSucc 15339280595, Int.ofNat 9511030785, Int.ofNat 1780479234, Int.negSucc 4667303690, Int.negSucc 503372049, Int.ofNat 2213662528,
    Int.ofNat 2935278421, Int.ofNat 741114752, Int.negSucc 1964676235, Int.negSucc 1945549954, Int.negSucc 820867120, Int.ofNat 55982633, Int.ofNat 445158147, Int.ofNat 391796626,
    Int.ofNat 235849843, Int.ofNat 112341493, Int.ofNat 42592144, Int.ofNat 14460607, Int.ofNat 3924759, Int.ofNat 1010630, Int.ofNat 198550, Int.ofNat 38471,
    Int.ofNat 4524, Int.ofNat 324, Int.negSucc 160, Int.negSucc 84, Int.negSucc 29, Int.negSucc 9, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.ofNat 3071147979464, Int.negSucc 10354828958833, Int.ofNat 19321069613703, Int.negSucc 24205851579638, Int.ofNat 20213427362037, Int.negSucc 9816955842774, Int.negSucc 347416993969, Int.ofNat 8747999653141,
    Int.negSucc 20106377626326, Int.ofNat 33540306411631, Int.negSucc 35066130211254, Int.ofNat 10450863569985, Int.ofNat 26339815600465, Int.negSucc 40984656279589, Int.ofNat 16653420885567, Int.ofNat 17440162821676,
    Int.negSucc 24782118903518, Int.ofNat 4476103705135, Int.ofNat 11828356731374, Int.negSucc 7872476286602, Int.negSucc 2526227891849, Int.ofNat 4557120537788, Int.ofNat 260931078732, Int.negSucc 1524076671117,
    Int.negSucc 10141534984, Int.ofNat 668943781553, Int.negSucc 63081513595, Int.negSucc 566494868993, Int.negSucc 175839525712, Int.negSucc 61932297271, Int.ofNat 210267554159, Int.ofNat 296053011760,
    Int.negSucc 3149495567, Int.ofNat 166936111933, Int.negSucc 6246552282, Int.negSucc 367794552885, Int.negSucc 150325454781, Int.negSucc 16770400644, Int.ofNat 201964047295, Int.ofNat 442250832588,
    Int.negSucc 122979832982, Int.negSucc 526452265739, Int.ofNat 37079113771, Int.ofNat 363289733372, Int.negSucc 1825383628, Int.negSucc 173004775548, Int.negSucc 1657750670, Int.ofNat 56870251012,
    Int.negSucc 11412963, Int.negSucc 10041809606, Int.negSucc 871704255, Int.negSucc 379725897, Int.ofNat 1977644433, Int.negSucc 1469654476, Int.negSucc 2324438658, Int.ofNat 3316362991,
    Int.ofNat 3214659625, Int.negSucc 653074192, Int.negSucc 2054744917, Int.negSucc 1712665169, Int.negSucc 603635762, Int.ofNat 272055663, Int.ofNat 457066998, Int.ofNat 360022391,
    Int.ofNat 199932866, Int.ofNat 85889037, Int.ofNat 32264055, Int.ofNat 9595089, Int.ofNat 2686057, Int.ofNat 574378, Int.ofNat 121959, Int.ofNat 17038,
    Int.ofNat 2186, Int.negSucc 161, Int.negSucc 156, Int.negSucc 65, Int.negSucc 23, Int.negSucc 6, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 3404733857948, Int.negSucc 6855199075553, Int.ofNat 7356603281182, Int.negSucc 8915624723654, Int.ofNat 11115986320499, Int.negSucc 12802743873021, Int.ofNat 12588673848316, Int.negSucc 10641924913129,
    Int.ofNat 6101828867219, Int.ofNat 2070267781936, Int.negSucc 14564964707565, Int.ofNat 23372146340949, Int.negSucc 18398374887958, Int.negSucc 2323670590127, Int.ofNat 20515904891206, Int.negSucc 18571128740150,
    Int.negSucc 598865560018, Int.ofNat 13613166369410, Int.negSucc 8267870428209, Int.negSucc 3520249246672, Int.ofNat 6538249908445, Int.negSucc 503670302310, Int.negSucc 2617584193581, Int.ofNat 1009051378656,
    Int.ofNat 975426172049, Int.negSucc 443647575193, Int.negSucc 747617558602, Int.negSucc 52474143029, Int.ofNat 129750224119, Int.negSucc 31577733782, Int.ofNat 89961147398, Int.ofNat 135522943158,
    Int.ofNat 331140594371, Int.ofNat 91471657344, Int.negSucc 347414550874, Int.negSucc 269090378676, Int.negSucc 184204548093, Int.ofNat 160871452508, Int.ofNat 557077913507, Int.ofNat 37090402412,
    Int.negSucc 485255618402, Int.negSucc 125740843031, Int.ofNat 224549129753, Int.ofNat 107875540095, Int.negSucc 35336608507, Int.negSucc 63149469643, Int.negSucc 31513654912, Int.ofNat 33479639862,
    Int.ofNat 30848452899, Int.negSucc 19398164252, Int.negSucc 13592329281, Int.ofNat 11643320271, Int.ofNat 1512013172, Int.negSucc 6641621401, Int.ofNat 1370026612, Int.ofNat 4039710908,
    Int.ofNat 1535587135, Int.negSucc 854372730, Int.negSucc 2295704239, Int.negSucc 1509513335, Int.negSucc 215019635, Int.ofNat 361164275, Int.ofNat 470509003, Int.ofNat 318129423,
    Int.ofNat 158403902, Int.ofNat 66441000, Int.ofNat 21781209, Int.ofNat 6642059, Int.ofNat 1543357, Int.ofNat 355586, Int.ofNat 55890, Int.ofNat 8928,
    Int.ofNat 249, Int.negSucc 228, Int.negSucc 136, Int.negSucc 52, Int.negSucc 15, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 233639508057, Int.ofNat 226923582685, Int.ofNat 18413481560, Int.negSucc 811148955597, Int.ofNat 1753597751171, Int.negSucc 3563295134298, Int.ofNat 5402132427733, Int.negSucc 7638603134789,
    Int.ofNat 8796208098026, Int.negSucc 8956724723017, Int.ofNat 5353471107009, Int.ofNat 1974678623050, Int.negSucc 11541201617402, Int.ofNat 14713924983706, Int.negSucc 7101378021873, Int.negSucc 6725050435586,
    Int.ofNat 12872572373070, Int.negSucc 5627711577738, Int.negSucc 5016868275539, Int.ofNat 7293636596302, Int.negSucc 517824649157, Int.negSucc 3636382007941, Int.ofNat 1966051424851, Int.ofNat 1334142880719,
    Int.negSucc 1334932218689, Int.negSucc 595073096434, Int.ofNat 315831502153, Int.ofNat 31239413591, Int.negSucc 196023332630, Int.negSucc 93426907899, Int.ofNat 332959804355, Int.ofNat 471766404766,
    Int.negSucc 64843713728, Int.negSucc 240297945269, Int.negSucc 180647145835, Int.negSucc 284485971611, Int.ofNat 91010758515, Int.ofNat 368231778223, Int.ofNat 97003062613, Int.negSucc 52785631387,
    Int.negSucc 161586774299, Int.negSucc 221192314586, Int.ofNat 124374613281, Int.ofNat 269812848545, Int.negSucc 73590640607, Int.negSucc 183954117450, Int.ofNat 42615964325, Int.ofNat 86737308194,
    Int.negSucc 25249018229, Int.negSucc 27619204687, Int.ofNat 13083046701, Int.ofNat 4361039061, Int.negSucc 5142882183, Int.negSucc 928830044, Int.ofNat 1264920885, Int.ofNat 3262603362,
    Int.ofNat 1661456180, Int.negSucc 1973476266, Int.negSucc 2260197236, Int.negSucc 1025268776, Int.negSucc 23586474, Int.ofNat 487243196, Int.ofNat 441953840, Int.ofNat 265223209,
    Int.ofNat 125909502, Int.ofNat 45899936, Int.ofNat 15302627, Int.ofNat 3867622, Int.ofNat 963318, Int.ofNat 166538, Int.ofNat 30220, Int.ofNat 2229,
    Int.negSucc 142, Int.negSucc 258, Int.negSucc 111, Int.negSucc 34, Int.negSucc 11, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 1432227586957, Int.ofNat 2611031009247, Int.negSucc 2784333071544, Int.ofNat 2392260775482, Int.negSucc 2364987678970, Int.ofNat 1569116160204, Int.negSucc 941996695427, Int.negSucc 753553637138,
    Int.ofNat 2341607537662, Int.negSucc 4799341212025, Int.ofNat 6314762407141, Int.negSucc 6677987844818, Int.ofNat 3232598064440, Int.ofNat 3031081341273, Int.negSucc 8777348380322, Int.ofNat 8219890528564,
    Int.negSucc 605967587425, Int.negSucc 6501861950553, Int.ofNat 6518845165668, Int.ofNat 313115881675, Int.negSucc 4231751818777, Int.ofNat 2325850515689, Int.ofNat 1659568774813, Int.negSucc 2051188605050,
    Int.negSucc 477371339643, Int.ofNat 966419342233, Int.negSucc 349850401677, Int.negSucc 463405886409, Int.ofNat 69867695863, Int.ofNat 358276962904, Int.ofNat 463164622231, Int.negSucc 169630573533,
    Int.negSucc 99236265447, Int.ofNat 54891633072, Int.negSucc 391192345602, Int.negSucc 105467644482, Int.ofNat 170192174938, Int.ofNat 139894211339, Int.ofNat 370738253358, Int.negSucc 88190829753,
    Int.negSucc 608336246215, Int.ofNat 27088830352, Int.ofNat 482877518863, Int.negSucc 4117659272, Int.negSucc 250106725646, Int.ofNat 3558802664, Int.ofNat 85600541171, Int.negSucc 2826708660,
    Int.negSucc 13774092763, Int.negSucc 1717926635, Int.negSucc 2940443436, Int.ofNat 4728705460, Int.ofNat 166843608, Int.negSucc 4691726845, Int.ofNat 2971113051, Int.ofNat 4299058366,
    Int.negSucc 447837593, Int.negSucc 2188671824, Int.negSucc 1950254913, Int.negSucc 766042798, Int.ofNat 295513551, Int.ofNat 508531859, Int.ofNat 397927853, Int.ofNat 218407607,
    Int.ofNat 89674448, Int.ofNat 32861596, Int.ofNat 9059916, Int.ofNat 2438081, Int.ofNat 459046, Int.ofNat 91404, Int.ofNat 9196, Int.ofNat 649,
    Int.negSucc 435, Int.negSucc 215, Int.negSucc 74, Int.negSucc 26, Int.negSucc 6, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1000974599255, Int.ofNat 1751537205863, Int.negSucc 2108811850810, Int.ofNat 1945665465008, Int.negSucc 2365417982217, Int.ofNat 2190436931000, Int.negSucc 2488794953664, Int.ofNat 2005415712585,
    Int.negSucc 1700025175401, Int.ofNat 357040304186, Int.ofNat 1110387757691, Int.negSucc 3321223309657, Int.ofNat 4798259009071, Int.negSucc 4476378753059, Int.ofNat 1249965903500, Int.ofNat 3768959292209,
    Int.negSucc 6059645364614, Int.ofNat 3713581933078, Int.ofNat 2165034331460, Int.negSucc 4488744571864, Int.ofNat 2082667501449, Int.ofNat 1953273291446, Int.negSucc 2395414624076, Int.negSucc 376546341891,
    Int.ofNat 1356709929432, Int.negSucc 638341160611, Int.negSucc 834097860142, Int.ofNat 423969537899, Int.ofNat 424872144788, Int.ofNat 161656739649, Int.negSucc 69420099177, Int.ofNat 133981651375,
    Int.ofNat 97103955298, Int.negSucc 465030011100, Int.negSucc 265324545422, Int.ofNat 52232998039, Int.ofNat 231047315343, Int.ofNat 511529762719, Int.negSucc 59215216359, Int.negSucc 605782499015,
    Int.negSucc 55095507948, Int.ofNat 344026041194, Int.ofNat 71821351022, Int.negSucc 80682166112, Int.negSucc 50927118724, Int.negSucc 37473826121, Int.ofNat 34255156026, Int.ofNat 49093090438,
    Int.negSucc 25384400487, Int.negSucc 25571901101, Int.ofNat 17420171602, Int.ofNat 5826000269, Int.negSucc 9716116923, Int.ofNat 582448721, Int.ofNat 4801510546, Int.ofNat 1772660566,
    Int.negSucc 680397254, Int.negSucc 2526275348, Int.negSucc 1755408960, Int.negSucc 211069640, Int.ofNat 412186505, Int.ofNat 521816279, Int.ofNat 343549292, Int.ofNat 161986021,
    Int.ofNat 65745918, Int.ofNat 19863182, Int.ofNat 5782536, Int.ofNat 1181063, Int.ofNat 254284, Int.ofNat 30349, Int.ofNat 3794, Int.negSucc 602,
    Int.negSucc 379, Int.negSucc 153, Int.negSucc 58, Int.negSucc 15, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 250380637107, Int.ofNat 231018430571, Int.negSucc 612335096653, Int.ofNat 463768631246, Int.negSucc 954259092514, Int.ofNat 939813960422, Int.negSucc 1502549975761, Int.ofNat 1575826024325,
    Int.negSucc 2015707425278, Int.ofNat 1898293188625, Int.negSucc 1659453820964, Int.ofNat 724982444955, Int.ofNat 860871481598, Int.negSucc 2533204946836, Int.ofNat 3829804750518, Int.negSucc 2587015419811,
    Int.negSucc 155545402389, Int.ofNat 3666485013431, Int.negSucc 3571610384059, Int.ofNat 679371956201, Int.ofNat 2588811207436, Int.negSucc 2557589403473, Int.negSucc 393812175421, Int.ofNat 1553416375889,
    Int.negSucc 905226899635, Int.negSucc 903839009626, Int.ofNat 639949787267, Int.ofNat 527222213884, Int.negSucc 179582687750, Int.negSucc 17592308225, Int.ofNat 492388600462, Int.negSucc 71134997582,
    Int.negSucc 551397187751, Int.negSucc 149921062298, Int.negSucc 50930720747, Int.ofNat 204791763251, Int.ofNat 459907359890, Int.negSucc 75433953176, Int.negSucc 269356174029, Int.negSucc 34853877457,
    Int.negSucc 111047771893, Int.ofNat 65367134520, Int.ofNat 287992243966, Int.negSucc 60201707274, Int.negSucc 246694768926, Int.ofNat 49819348126, Int.ofNat 134468498478, Int.negSucc 36654884063,
    Int.negSucc 48953693108, Int.ofNat 20748609465, Int.ofNat 9744119131, Int.negSucc 7755645847, Int.negSucc 1202428030, Int.ofNat 1155311759, Int.ofNat 3271385921, Int.ofNat 2253312212,
    Int.negSucc 2188665049, Int.negSucc 2596813368, Int.negSucc 1046382641, Int.ofNat 26030353, Int.ofNat 565538393, Int.ofNat 481657631, Int.ofNat 269258514, Int.ofNat 122366292,
    Int.ofNat 40779508, Int.ofNat 12876067, Int.ofNat 2850325, Int.ofNat 659458, Int.ofNat 88671, Int.ofNat 13705, Int.negSucc 477, Int.negSucc 583,
    Int.negSucc 297, Int.negSucc 121, Int.negSucc 32, Int.negSucc 11, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_5_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 301239135007, Int.negSucc 790337652299, Int.ofNat 550539303423, Int.negSucc 657477277490, Int.ofNat 365175602846, Int.negSucc 330240388876, Int.negSucc 31767682172, Int.ofNat 282948416138,
    Int.negSucc 702294166609, Int.ofNat 1167045692254, Int.negSucc 1455695388082, Int.ofNat 1815179449704, Int.negSucc 1367911217624, Int.ofNat 837157014826, Int.ofNat 918573315463, Int.negSucc 2034150779427,
    Int.ofNat 2797500316353, Int.negSucc 1117546556936, Int.negSucc 1296708450883, Int.ofNat 2835547499171, Int.negSucc 1858130399898, Int.negSucc 1050081352468, Int.ofNat 1918781162732, Int.negSucc 1088948616634,
    Int.negSucc 901760362471, Int.ofNat 875008267431, Int.ofNat 355101721412, Int.negSucc 315932980797, Int.ofNat 10604053620, Int.ofNat 735704417463, Int.negSucc 160850790685, Int.negSucc 659799530160,
    Int.ofNat 97073925566, Int.negSucc 126878022004, Int.negSucc 35714670126, Int.ofNat 390085676345, Int.ofNat 22438098835, Int.ofNat 89078522375, Int.negSucc 10953306844, Int.negSucc 559480591619,
    Int.ofNat 6398108527, Int.ofNat 604338332611, Int.negSucc 17401101617, Int.negSucc 382975005880, Int.ofNat 26294571587, Int.ofNat 159304432582, Int.negSucc 20210112689, Int.negSucc 37388591282,
    Int.ofNat 5831012823, Int.negSucc 943671739, Int.ofNat 4240685059, Int.ofNat 1985269402, Int.negSucc 6351683744, Int.ofNat 2513555620, Int.ofNat 5452098038, Int.negSucc 657253044,
    Int.negSucc 2630296014, Int.negSucc 2033229734, Int.negSucc 735702453, Int.ofNat 424070929, Int.ofNat 580922645, Int.ofNat 408492170, Int.ofNat 211260121, Int.ofNat 78386589,
    Int.ofNat 26947967, Int.ofNat 6471304, Int.ofNat 1605415, Int.ofNat 237701, Int.ofNat 41379, Int.ofNat 804, Int.negSucc 717, Int.negSucc 542,
    Int.negSucc 232, Int.negSucc 69, Int.negSucc 25, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 465152900405, Int.negSucc 980204969713, Int.ofNat 949320641656, Int.negSucc 985228767371, Int.ofNat 978627186731, Int.negSucc 936705031080, Int.ofNat 927420341286, Int.negSucc 709224679270,
    Int.ofNat 636150255616, Int.negSucc 133651226323, Int.negSucc 54319917640, Int.ofNat 828739769031, Int.negSucc 983848582652, Int.ofNat 1574693534771, Int.negSucc 1050697323001, Int.ofNat 502459429044,
    Int.ofNat 1018066109993, Int.negSucc 1944071718771, Int.ofNat 1729624850709, Int.negSucc 250513468120, Int.negSucc 1888084451407, Int.ofNat 1817435461531, Int.negSucc 641169528509, Int.negSucc 1289166656445,
    Int.ofNat 1146547709780, Int.ofNat 199429130688, Int.negSucc 483487651536, Int.ofNat 280378208686, Int.ofNat 745578813064, Int.negSucc 229674564211, Int.negSucc 618365303243, Int.ofNat 189898782842,
    Int.negSucc 189187649263, Int.negSucc 255026161038, Int.ofNat 329099833980, Int.ofNat 229574999175, Int.ofNat 288234781656, Int.negSucc 109160628731, Int.negSucc 720807983125, Int.ofNat 19269092871,
    Int.ofNat 609966995864, Int.ofNat 4662162500, Int.negSucc 276245969627, Int.negSucc 6065203635, Int.ofNat 39207385770, Int.ofNat 13551639999, Int.ofNat 40678143176, Int.negSucc 22178735897,
    Int.negSucc 34877442956, Int.ofNat 21663108168, Int.ofNat 11846203907, Int.negSucc 13829292582, Int.negSucc 542856924, Int.ofNat 6649081304, Int.ofNat 1600164972, Int.negSucc 1174610044,
    Int.negSucc 2758448074, Int.negSucc 1818015964, Int.negSucc 12036070, Int.ofNat 549837076, Int.ofNat 557374437, Int.ofNat 336625667, Int.ofNat 140950120, Int.ofNat 53039660,
    Int.ofNat 13848286, Int.ofNat 3683239, Int.ofNat 594031, Int.ofNat 112413, Int.ofNat 5560, Int.negSucc 425, Int.negSucc 937, Int.negSucc 416,
    Int.negSucc 138, Int.negSucc 55, Int.negSucc 11, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 194360020717, Int.negSucc 279324621647, Int.ofNat 451468505874, Int.negSucc 375611525970, Int.ofNat 629305719022, Int.negSucc 545936104776, Int.ofNat 874567277851, Int.negSucc 717019647329,
    Int.ofNat 1058241543402, Int.negSucc 721060181526, Int.ofNat 932094938653, Int.negSucc 302096907991, Int.ofNat 218499005548, Int.ofNat 640879841830, Int.negSucc 909365040784, Int.ofNat 1343252390273,
    Int.negSucc 1034105741399, Int.ofNat 42052858333, Int.ofNat 899482859201, Int.negSucc 1864732691368, Int.ofNat 838625688108, Int.ofNat 255310636615, Int.negSucc 1545934308871, Int.ofNat 953990638129,
    Int.ofNat 541235811404, Int.negSucc 767183531480, Int.ofNat 505963287858, Int.ofNat 820995532564, Int.negSucc 524332873455, Int.negSucc 411041203897, Int.ofNat 243646987289, Int.negSucc 369514359706,
    Int.negSucc 243599795837, Int.ofNat 294025163506, Int.ofNat 304542870074, Int.ofNat 373160221155, Int.negSucc 242841847011, Int.negSucc 607008699772, Int.ofNat 135822532245, Int.ofNat 283812643365,
    Int.negSucc 54915282538, Int.ofNat 89703818385, Int.negSucc 475228614, Int.negSucc 223000167099, Int.ofNat 35448440054, Int.ofNat 172652850802, Int.negSucc 44961699175, Int.negSucc 80917917165,
    Int.ofNat 32965618821, Int.ofNat 22187488330, Int.negSucc 14970135181, Int.negSucc 3034026296, Int.ofNat 3461597152, Int.ofNat 3193475704, Int.ofNat 2005826870, Int.negSucc 2669676287,
    Int.negSucc 2924370450, Int.negSucc 794792682, Int.ofNat 265849153, Int.ofNat 664451504, Int.ofNat 490723133, Int.ofNat 236650850, Int.ofNat 98186829, Int.ofNat 27969931,
    Int.ofNat 7983588, Int.ofNat 1395065, Int.ofNat 282703, Int.ofNat 19477, Int.ofNat 1218, Int.negSucc 1544, Int.negSucc 696, Int.negSucc 259,
    Int.negSucc 109, Int.negSucc 25, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 181888300478, Int.ofNat 659346719808, Int.negSucc 311767341044, Int.ofNat 567892760045, Int.negSucc 144051418640, Int.ofNat 357610244354, Int.ofNat 161130847018, Int.ofNat 560971888,
    Int.ofNat 588698101526, Int.negSucc 465238962145, Int.ofNat 998828983024, Int.negSucc 833600069103, Int.ofNat 1043346412753, Int.negSucc 694929216796, Int.ofNat 293701052567, Int.ofNat 210544491029,
    Int.negSucc 1015898764125, Int.ofNat 971876042042, Int.negSucc 1068667116395, Int.negSucc 206452586545, Int.ofNat 758756668947, Int.negSucc 1128773754642, Int.ofNat 291996361704, Int.ofNat 983494391677,
    Int.negSucc 744173617772, Int.ofNat 238692657305, Int.ofNat 1089635882061, Int.negSucc 794342941898, Int.negSucc 344707775360, Int.ofNat 503305451933, Int.negSucc 649830243803, Int.negSucc 192496047253,
    Int.ofNat 377653836940, Int.ofNat 149487367921, Int.ofNat 393756246770, Int.negSucc 203789506122, Int.negSucc 407435715130, Int.ofNat 208735022744, Int.negSucc 153518306867, Int.negSucc 137134949893,
    Int.ofNat 531492771846, Int.ofNat 36388634877, Int.negSucc 500325756804, Int.ofNat 32583668830, Int.ofNat 283540692999, Int.negSucc 47258457807, Int.negSucc 102047221569, Int.ofNat 27535771234,
    Int.ofNat 17905663669, Int.negSucc 4996579112, Int.ofNat 401053889, Int.negSucc 4882167216, Int.ofNat 2328930013, Int.ofNat 6197967408, Int.negSucc 1362336010, Int.negSucc 3484405724,
    Int.negSucc 1836157295, Int.negSucc 388912360, Int.ofNat 645516908, Int.ofNat 643989547, Int.ofNat 369779092, Int.ofNat 170882334, Int.ofNat 53371010, Int.ofNat 16378040,
    Int.ofNat 3092736, Int.ofNat 666771, Int.ofNat 55520, Int.ofNat 6407, Int.negSucc 2450, Int.negSucc 1085, Int.negSucc 459, Int.negSucc 206,
    Int.negSucc 52, Int.negSucc 20, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 380163758858, Int.ofNat 1106094577388, Int.negSucc 771385252146, Int.ofNat 1118592331947, Int.negSucc 784521902979, Int.ofNat 1095077101618, Int.negSucc 738221260023, Int.ofNat 939443239371,
    Int.negSucc 537232740994, Int.ofNat 536083061314, Int.negSucc 105056877653, Int.negSucc 148248914873, Int.ofNat 479404227651, Int.negSucc 873087502255, Int.ofNat 811420692944, Int.negSucc 1017320163898,
    Int.ofNat 299065078336, Int.negSucc 117294834746, Int.negSucc 783494081639, Int.ofNat 704176780334, Int.negSucc 449410907601, Int.negSucc 259589124699, Int.ofNat 1003195625224, Int.negSucc 311431558622,
    Int.negSucc 229867977820, Int.ofNat 1212147058171, Int.negSucc 652564867918, Int.negSucc 545728740578, Int.ofNat 763569308389, Int.negSucc 776570619965, Int.negSucc 339697101232, Int.ofNat 547989653701,
    Int.ofNat 7184458746, Int.ofNat 318433880699, Int.ofNat 7140103402, Int.negSucc 225417926699, Int.ofNat 93008199361, Int.negSucc 476896326579, Int.negSucc 100252029680, Int.ofNat 809751681884,
    Int.ofNat 23707435206, Int.negSucc 613484055311, Int.ofNat 34934589838, Int.ofNat 269661479301, Int.negSucc 34890642137, Int.negSucc 51130720027, Int.ofNat 5480387613, Int.negSucc 17720429901,
    Int.ofNat 14906039855, Int.ofNat 14387524103, Int.negSucc 16071671815, Int.negSucc 1887546961, Int.ofNat 9550027898, Int.ofNat 1007802701, Int.negSucc 2766584138, Int.negSucc 2842097497,
    Int.negSucc 1461912938, Int.ofNat 394390867, Int.ofNat 735923037, Int.ofNat 534725994, Int.ofNat 279284840, Int.ofNat 96282151, Int.ofNat 31844274, Int.ofNat 6490716,
    Int.ofNat 1484650, Int.ofNat 141316, Int.ofNat 20005, Int.negSucc 3775, Int.negSucc 1584, Int.negSucc 770, Int.negSucc 363, Int.negSucc 102,
    Int.negSucc 41, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19069590213, Int.ofNat 305493980020, Int.negSucc 96597618850, Int.ofNat 400239271575, Int.negSucc 267545568509, Int.ofNat 572088548529, Int.negSucc 525524463314, Int.ofNat 764871752194,
    Int.negSucc 791858045147, Int.ofNat 855007012325, Int.negSucc 906320809705, Int.ofNat 658626958400, Int.negSucc 668798548856, Int.ofNat 60399521802, Int.negSucc 44258308602, Int.negSucc 689410158644,
    Int.ofNat 519390095621, Int.negSucc 796199370661, Int.ofNat 235761629669, Int.ofNat 235239545226, Int.negSucc 549684816168, Int.ofNat 814212743037, Int.ofNat 170845573998, Int.negSucc 477138366122,
    Int.ofNat 1061052454507, Int.negSucc 323804445031, Int.negSucc 745579183048, Int.ofNat 712194517166, Int.negSucc 666736966582, Int.negSucc 507989616775, Int.ofNat 610894143301, Int.ofNat 76262885749,
    Int.ofNat 196696187902, Int.ofNat 137726418928, Int.negSucc 42867490667, Int.negSucc 129234679028, Int.negSucc 647931201668, Int.ofNat 105576865027, Int.ofNat 827823964449, Int.negSucc 114224949225,
    Int.negSucc 466185525265, Int.ofNat 93193721729, Int.ofNat 71699933945, Int.negSucc 33203652740, Int.ofNat 95269114438, Int.negSucc 20242129556, Int.negSucc 89151300341, Int.ofNat 36511027188,
    Int.ofNat 37742108408, Int.negSucc 24818522899, Int.negSucc 7877456507, Int.ofNat 9523394054, Int.ofNat 3395280814, Int.negSucc 166447620, Int.negSucc 3319347358, Int.negSucc 2848055216,
    Int.negSucc 185382842, Int.ofNat 672093081, Int.ofNat 708635580, Int.ofNat 427754194, Int.ofNat 164289737, Int.ofNat 58752892, Int.ofNat 12922221, Int.ofNat 3132427,
    Int.ofNat 331898, Int.ofNat 52176, Int.negSucc 5676, Int.negSucc 2180, Int.negSucc 1231, Int.negSucc 596, Int.negSucc 189, Int.negSucc 82,
    Int.negSucc 14, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 321910278254, Int.negSucc 592364665172, Int.ofNat 603344085513, Int.negSucc 541463533662, Int.ofNat 469114019334, Int.negSucc 417251099427, Int.ofNat 211997688526, Int.negSucc 191055746820,
    Int.negSucc 180009969774, Int.ofNat 130822128340, Int.negSucc 636743582409, Int.ofNat 441898391139, Int.negSucc 934906223838, Int.ofNat 502403126110, Int.negSucc 735517965725, Int.ofNat 87691187929,
    Int.ofNat 82339189001, Int.negSucc 569098910155, Int.ofNat 863349454728, Int.negSucc 502944176494, Int.ofNat 426406402434, Int.ofNat 694390477205, Int.negSucc 700211723010, Int.ofNat 862831161485,
    Int.negSucc 129400704844, Int.negSucc 849826445865, Int.ofNat 552547208719, Int.negSucc 548529560598, Int.negSucc 444339170450, Int.ofNat 529232732769, Int.ofNat 175935260487, Int.ofNat 180516638681,
    Int.ofNat 52076486668, Int.ofNat 112373376620, Int.negSucc 223672386760, Int.negSucc 752357689198, Int.ofNat 340571172703, Int.ofNat 681792339229, Int.negSucc 340924779920, Int.negSucc 122732142873,
    Int.ofNat 216265612926, Int.negSucc 269320923838, Int.negSucc 59638524712, Int.ofNat 308048664860, Int.negSucc 34631420083, Int.negSucc 176871373615, Int.ofNat 49207782380, Int.ofNat 59714843359,
    Int.negSucc 25200649561, Int.negSucc 10790229305, Int.ofNat 4023450380, Int.ofNat 3902342982, Int.ofNat 4396738455, Int.negSucc 2703015669, Int.negSucc 4224304887, Int.negSucc 1128537862,
    Int.ofNat 333556087, Int.ofNat 845001636, Int.ofNat 611750603, Int.ofNat 265205302, Int.ofNat 102973816, Int.ofNat 24445679, Int.ofNat 6277213, Int.ofNat 729670,
    Int.ofNat 122967, Int.negSucc 8284, Int.negSucc 2861, Int.negSucc 1897, Int.negSucc 912, Int.negSucc 329, Int.negSucc 156, Int.negSucc 29,
    Int.negSucc 11, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 319427669827, Int.negSucc 887653654174, Int.ofNat 644074663653, Int.negSucc 922263076809, Int.ofNat 644409813187, Int.negSucc 954386312346, Int.ofNat 592587527040, Int.negSucc 905997504273,
    Int.ofNat 413669360336, Int.negSucc 669031987956, Int.ofNat 39838158737, Int.negSucc 167194764027, Int.negSucc 494048217419, Int.ofNat 505536795637, Int.negSucc 915229731084, Int.ofNat 947960297183,
    Int.negSucc 723295951112, Int.ofNat 612647127739, Int.ofNat 307311781541, Int.negSucc 428046608710, Int.ofNat 1240929063967, Int.negSucc 842162619064, Int.ofNat 468063383879, Int.ofNat 201683010178,
    Int.negSucc 1072707986690, Int.ofNat 560357037761, Int.negSucc 475761475653, Int.negSucc 347815614415, Int.ofNat 514224203113, Int.ofNat 82833873104, Int.ofNat 280224153380, Int.negSucc 54237155345,
    Int.ofNat 139570966389, Int.negSucc 118516049000, Int.negSucc 820336582361, Int.ofNat 413412695910, Int.ofNat 522099550401, Int.negSucc 507307202944, Int.ofNat 250214879313, Int.ofNat 332121349025,
    Int.negSucc 627156938564, Int.negSucc 92243444107, Int.ofNat 508161876220, Int.negSucc 38215087200, Int.negSucc 238390074514, Int.ofNat 48503938754, Int.ofNat 61105242174, Int.negSucc 14406074693,
    Int.negSucc 3461299155, Int.negSucc 7220376011, Int.ofNat 368289609, Int.ofNat 10149358528, Int.negSucc 606846764, Int.negSucc 5045477031, Int.negSucc 2348222917, Int.negSucc 397165820,
    Int.ofNat 871717361, Int.ofNat 811948029, Int.ofNat 404960166, Int.ofNat 171617869, Int.ofNat 44007681, Int.ofNat 11968297, Int.ofNat 1512358, Int.ofNat 269494,
    Int.negSucc 11474, Int.negSucc 3650, Int.negSucc 2870, Int.negSucc 1298, Int.negSucc 536, Int.negSucc 275, Int.negSucc 59, Int.negSucc 23,
    Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 2210452799, Int.negSucc 406016321947, Int.ofNat 46987447736, Int.negSucc 512943563315, Int.ofNat 200712901549, Int.negSucc 713713588578, Int.ofNat 445236878828, Int.negSucc 962129836812,
    Int.ofNat 729131987464, Int.negSucc 1146013673332, Int.ofNat 925097727839, Int.negSucc 1071469035384, Int.ofNat 830514046675, Int.negSucc 534699451726, Int.ofNat 287661016914, Int.ofNat 440969961849,
    Int.negSucc 536033155931, Int.ofNat 1294333717971, Int.negSucc 951740268825, Int.ofNat 1065836952237, Int.negSucc 290657846402, Int.negSucc 382740227393, Int.ofNat 742926829832, Int.negSucc 1239953881399,
    Int.ofNat 413130497581, Int.negSucc 178836814796, Int.negSucc 498959544709, Int.ofNat 614067116340, Int.negSucc 16875693422, Int.ofNat 300476722397, Int.ofNat 23303929110, Int.ofNat 49958408019,
    Int.negSucc 16832016717, Int.negSucc 804528364223, Int.ofNat 316870791061, Int.ofNat 399881206517, Int.negSucc 492589744337, Int.ofNat 525387431502, Int.ofNat 329592296848, Int.negSucc 874652204702,
    Int.negSucc 68531674480, Int.ofNat 607067024477, Int.negSucc 56276050480, Int.negSucc 225648188804, Int.ofNat 42489762386, Int.ofNat 21386713751, Int.ofNat 4339932514, Int.ofNat 20760161221,
    Int.negSucc 21803590944, Int.negSucc 8591524382, Int.ofNat 15416026295, Int.ofNat 2876790080, Int.negSucc 4635559713, Int.negSucc 3592557839, Int.negSucc 1595321640, Int.ofNat 697228327,
    Int.ofNat 989389611, Int.ofNat 584645122, Int.ofNat 272242244, Int.ofNat 75494063, Int.ofNat 21742282, Int.ofNat 2967129, Int.ofNat 556012, Int.negSucc 14314,
    Int.negSucc 4617, Int.negSucc 4361, Int.negSucc 1720, Int.negSucc 820, Int.negSucc 456, Int.negSucc 110, Int.negSucc 47, Int.negSucc 4,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 554929077923, Int.ofNat 779053382612, Int.negSucc 1083009520658, Int.ofNat 743548440123, Int.negSucc 984466043978, Int.ofNat 645000709962, Int.negSucc 764996988187, Int.ofNat 436647097705,
    Int.negSucc 365372736354, Int.ofNat 80240856427, Int.ofNat 229505825500, Int.negSucc 393632134150, Int.ofNat 898476766287, Int.negSucc 807329502839, Int.ofNat 1309433835875, Int.negSucc 833578097052,
    Int.ofNat 1026426948114, Int.negSucc 239026838380, Int.negSucc 30998792836, Int.ofNat 625500600070, Int.negSucc 1053333049117, Int.ofNat 755078748061, Int.negSucc 837469791912, Int.negSucc 178419776561,
    Int.ofNat 292139311939, Int.negSucc 598255635887, Int.ofNat 534231822476, Int.ofNat 178785392183, Int.ofNat 178582212710, Int.ofNat 115242505944, Int.ofNat 20214310492, Int.negSucc 102520273781,
    Int.negSucc 732971476902, Int.ofNat 259445273483, Int.ofNat 277454892220, Int.negSucc 351372305099, Int.ofNat 703041257965, Int.ofNat 161948170364, Int.negSucc 973419340498, Int.ofNat 72265882901,
    Int.ofNat 561785118065, Int.negSucc 128046025702, Int.negSucc 110885153512, Int.ofNat 50428587453, Int.negSucc 71108471462, Int.ofNat 21932853940, Int.ofNat 64495339064, Int.negSucc 35020169450,
    Int.negSucc 22546579948, Int.ofNat 17991838082, Int.ofNat 6966641964, Int.negSucc 2373253853, Int.negSucc 4446347599, Int.negSucc 3248641053, Int.ofNat 226724943, Int.ofNat 1084225801,
    Int.ofNat 797279725, Int.ofNat 411452281, Int.ofNat 123573873, Int.ofNat 37683798, Int.ofNat 5524617, Int.ofNat 1086082, Int.negSucc 14050, Int.negSucc 5818,
    Int.negSucc 6794, Int.negSucc 2132, Int.negSucc 1171, Int.negSucc 708, Int.negSucc 196, Int.negSucc 90, Int.negSucc 9, Int.negSucc 3,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 229254343740, Int.ofNat 433789191086, Int.negSucc 486884631463, Int.ofNat 526567344860, Int.negSucc 564034643448, Int.ofNat 695337627617, Int.negSucc 661333024614, Int.ofNat 893507408363,
    Int.negSucc 719102307782, Int.ofNat 1027025599471, Int.negSucc 644649729256, Int.ofNat 956142686617, Int.negSucc 347498723863, Int.ofNat 558481957779, Int.ofNat 159661708355, Int.negSucc 121275213386,
    Int.ofNat 631057647005, Int.negSucc 726897944849, Int.ofNat 626044370529, Int.negSucc 738542341725, Int.negSucc 21407510158, Int.negSucc 104720846508, Int.negSucc 602111499438, Int.ofNat 365497741480,
    Int.negSucc 175874724066, Int.ofNat 178030020739, Int.ofNat 452563188685, Int.ofNat 193114726699, Int.negSucc 105582286744, Int.ofNat 125346007595, Int.negSucc 222352969881, Int.negSucc 767969153932,
    Int.ofNat 412514759933, Int.ofNat 172034058483, Int.negSucc 293600124075, Int.ofNat 861142202897, Int.negSucc 80653975782, Int.negSucc 995544078862, Int.ofNat 330846872026, Int.ofNat 407129119883,
    Int.negSucc 279406450809, Int.ofNat 94311925837, Int.ofNat 92627294384, Int.negSucc 211637273025, Int.ofNat 27236046602, Int.ofNat 124133017051, Int.negSucc 41568119238, Int.negSucc 38835839205,
    Int.ofNat 15875564899, Int.ofNat 10221928451, Int.ofNat 2079766390, Int.negSucc 4397476192, Int.negSucc 5225154077, Int.negSucc 613321238, Int.ofNat 1020486873, Int.ofNat 1025380548,
    Int.ofNat 593034762, Int.ofNat 193253724, Int.ofNat 62390412, Int.ofNat 9781123, Int.ofNat 2014393, Int.negSucc 4574, Int.negSucc 7085, Int.negSucc 10950,
    Int.negSucc 2518, Int.negSucc 1556, Int.negSucc 1022, Int.negSucc 331, Int.negSucc 164, Int.negSucc 19, Int.negSucc 7, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 258398391301, Int.negSucc 194753843822, Int.ofNat 506401169763, Int.negSucc 144915523298, Int.ofNat 468639633851, Int.negSucc 40537217328, Int.ofNat 386344037566, Int.ofNat 119017159352,
    Int.ofNat 241378679884, Int.ofNat 311863164486, Int.ofNat 34769517752, Int.ofNat 470333897840, Int.negSucc 186547238783, Int.ofNat 476507653383, Int.negSucc 321956570255, Int.ofNat 224842907810,
    Int.negSucc 276361062554, Int.negSucc 218565080681, Int.negSucc 94487646644, Int.negSucc 484620738865, Int.negSucc 6070731945, Int.negSucc 161846127786, Int.negSucc 102172472110, Int.ofNat 436379838007,
    Int.ofNat 47972961739, Int.ofNat 234569019913, Int.ofNat 559373612420, Int.negSucc 545294779381, Int.ofNat 109957465737, Int.negSucc 25307702728, Int.negSucc 1008610110673, Int.ofNat 654711331620,
    Int.ofNat 227775807292, Int.negSucc 486219486447, Int.ofNat 1022414705587, Int.negSucc 210579618790, Int.negSucc 1057721306331, Int.ofNat 622225370524, Int.ofNat 241739998987, Int.negSucc 497523739767,
    Int.ofNat 338695322720, Int.ofNat 177287911750, Int.negSucc 378765506454, Int.ofNat 12793489191, Int.ofNat 190511077965, Int.negSucc 37898424194, Int.negSucc 53214146519, Int.ofNat 8090459410,
    Int.ofNat 10886891479, Int.ofNat 8598184298, Int.negSucc 2964340221, Int.negSucc 7273259784, Int.negSucc 1848425678, Int.ofNat 718079979, Int.ofNat 1240662761, Int.ofNat 816017746,
    Int.ofNat 289113297, Int.ofNat 98788599, Int.ofNat 16492388, Int.ofNat 3553739, Int.ofNat 25400, Int.negSucc 7609, Int.negSucc 18113, Int.negSucc 2959,
    Int.negSucc 1912, Int.negSucc 1363, Int.negSucc 530, Int.negSucc 282, Int.negSucc 37, Int.negSucc 15, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 180976732713, Int.ofNat 96948203813, Int.ofNat 351633984834, Int.ofNat 113242745481, Int.ofNat 314619265194, Int.ofNat 146177945974, Int.ofNat 234586003820, Int.ofNat 193260315124,
    Int.ofNat 92715837404, Int.ofNat 241959430815, Int.negSucc 113332393856, Int.ofNat 259320285776, Int.negSucc 337520456466, Int.ofNat 187072365421, Int.negSucc 458370563310, Int.negSucc 33195934738,
    Int.negSucc 312919200074, Int.negSucc 371947652605, Int.ofNat 136073847032, Int.negSucc 585415904552, Int.ofNat 558129939719, Int.negSucc 265076651241, Int.ofNat 346834279497, Int.ofNat 597265483690,
    Int.negSucc 492192717025, Int.ofNat 911160346751, Int.negSucc 633244042720, Int.negSucc 364204433950, Int.ofNat 551726996982, Int.negSucc 1255547414570, Int.ofNat 639847614821, Int.ofNat 586429180365,
    Int.negSucc 862401381782, Int.ofNat 1078462732545, Int.negSucc 77865702111, Int.negSucc 1218441155851, Int.ofNat 810951152884, Int.ofNat 175533720146, Int.negSucc 727016478298, Int.ofNat 550047768212,
    Int.ofNat 292939645813, Int.negSucc 541545822809, Int.negSucc 20876228257, Int.ofNat 252417496451, Int.negSucc 24030987128, Int.negSucc 61472272683, Int.negSucc 4779773799, Int.ofNat 7484998837,
    Int.ofNat 16550102401, Int.ofNat 148119133, Int.negSucc 9065498228, Int.negSucc 3436479121, Int.ofNat 110872943, Int.ofNat 1407001788, Int.ofNat 1073269770, Int.ofNat 414284960,
    Int.ofNat 149764861, Int.ofNat 26520628, Int.ofNat 5971022, Int.ofNat 93891, Int.negSucc 5333, Int.negSucc 30150, Int.negSucc 3717, Int.negSucc 2160,
    Int.negSucc 1657, Int.negSucc 800, Int.negSucc 462, Int.negSucc 69, Int.negSucc 29, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 412081192500, Int.negSucc 593184475088, Int.ofNat 816583023259, Int.negSucc 616069873166, Int.ofNat 781851930498, Int.negSucc 643233724575, Int.ofNat 684907753424, Int.negSucc 634738364352,
    Int.ofNat 474389466586, Int.negSucc 530681341202, Int.ofNat 106487839109, Int.negSucc 271000795755, Int.negSucc 401797619903, Int.ofNat 149811767027, Int.negSucc 897247759692, Int.ofNat 598893475931,
    Int.negSucc 1057989538586, Int.ofNat 767451620244, Int.negSucc 545862550943, Int.ofNat 342371272868, Int.ofNat 555736275638, Int.negSucc 529366446568, Int.ofNat 1323715468474, Int.negSucc 923172865959,
    Int.ofNat 562313542950, Int.negSucc 11812383200, Int.negSucc 1189583235480, Int.ofNat 1069942139851, Int.negSucc 1093785020730, Int.ofNat 156591418130, Int.ofNat 1171648677305, Int.negSucc 1136657701499,
    Int.ofNat 859366749521, Int.ofNat 305701617973, Int.negSucc 1417251727270, Int.ofNat 787906575088, Int.ofNat 269908010797, Int.negSucc 892720481805, Int.ofNat 662380981644, Int.ofNat 411733447776,
    Int.negSucc 669784941806, Int.negSucc 65021547715, Int.ofNat 301019741085, Int.negSucc 3850168841, Int.negSucc 61345672694, Int.negSucc 20612306443, Int.negSucc 545076982, Int.ofNat 24932189694,
    Int.ofNat 4916481001, Int.negSucc 10281457425, Int.negSucc 5264260287, Int.negSucc 832946505, Int.ofNat 1486977025, Int.ofNat 1351298265, Int.ofNat 569349521, Int.ofNat 217615818,
    Int.ofNat 40721212, Int.ofNat 9565854, Int.ofNat 226010, Int.ofNat 3637, Int.negSucc 49462, Int.negSucc 5306, Int.negSucc 2228, Int.negSucc 1797,
    Int.negSucc 1138, Int.negSucc 715, Int.negSucc 123, Int.negSucc 55, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 77063331337, Int.negSucc 153818731938, Int.negSucc 108215952925, Int.negSucc 287368475420, Int.ofNat 31533384462, Int.negSucc 548134122154, Int.ofNat 264473389420, Int.negSucc 905148550368,
    Int.ofNat 567034541810, Int.negSucc 1270157167746, Int.ofNat 862498349850, Int.negSucc 1468565896429, Int.ofNat 999579939099, Int.negSucc 1259836290648, Int.ofNat 785185942751, Int.negSucc 475072495174,
    Int.ofNat 128015485864, Int.ofNat 711187539360, Int.negSucc 725020249694, Int.ofNat 1568261486564, Int.negSucc 1099385041497, Int.ofNat 1139960868494, Int.negSucc 387356807188, Int.negSucc 577930423133,
    Int.ofNat 894217474761, Int.negSucc 1702813209323, Int.ofNat 979901441775, Int.negSucc 308540666141, Int.negSucc 598256650375, Int.ofNat 1637405262837, Int.negSucc 1029554030597, Int.ofNat 298913434873,
    Int.ofNat 756971065560, Int.negSucc 1502935745497, Int.ofNat 536275797703, Int.ofNat 503662935165, Int.negSucc 935420039301, Int.ofNat 638725675199, Int.ofNat 501743618162, Int.negSucc 741872002593,
    Int.negSucc 106641727521, Int.ofNat 332642230740, Int.ofNat 16320156852, Int.negSucc 53736573050, Int.negSucc 36335671664, Int.negSucc 12442499245, Int.ofNat 32642360066, Int.ofNat 10942946647,
    Int.negSucc 10706765876, Int.negSucc 7164365488, Int.negSucc 2093928640, Int.ofNat 1451050911, Int.ofNat 1631684339, Int.ofNat 751406971, Int.ofNat 303378901, Int.ofNat 59767842,
    Int.ofNat 14627478, Int.ofNat 452110, Int.ofNat 25330, Int.negSucc 78724, Int.negSucc 8492, Int.negSucc 2101, Int.negSucc 1650, Int.negSucc 1520,
    Int.negSucc 1045, Int.negSucc 210, Int.negSucc 101, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 868880973375, Int.ofNat 1175243118092, Int.negSucc 1739724202277, Int.ofNat 1184509620653, Int.negSucc 1722001907104, Int.ofNat 1170012307294, Int.negSucc 1614601254234, Int.ofNat 1066702875004,
    Int.negSucc 1311089643364, Int.ofNat 790171915626, Int.negSucc 708286982847, Int.ofNat 279422246107, Int.ofNat 201910891670, Int.negSucc 418477337670, Int.ofNat 1200104987391, Int.negSucc 1053653420881,
    Int.ofNat 1771840434354, Int.negSucc 1188143697117, Int.ofNat 1322064403306, Int.negSucc 492499230005, Int.negSucc 191062843364, Int.ofNat 704469942274, Int.negSucc 1631856693548, Int.ofNat 1233367722482,
    Int.negSucc 1284990452256, Int.ofNat 213096800473, Int.ofNat 786494049791, Int.negSucc 1137552363618, Int.ofNat 1592315242636, Int.negSucc 504119352359, Int.negSucc 450887997184, Int.ofNat 1035771893988,
    Int.negSucc 1333355151991, Int.ofNat 142694622958, Int.ofNat 780863449445, Int.negSucc 838722860865, Int.ofNat 481970114459, Int.ofNat 540801335886, Int.negSucc 747509850842, Int.negSucc 134423748748,
    Int.ofNat 348368313084, Int.ofNat 30168010313, Int.negSucc 42524351368, Int.negSucc 48829406507, Int.negSucc 26153898958, Int.ofNat 38779357520, Int.ofNat 17503098952, Int.negSucc 10312988419,
    Int.negSucc 8949077172, Int.negSucc 3593585747, Int.ofNat 1287122779, Int.ofNat 1894100902, Int.ofNat 953602130, Int.ofNat 406166625, Int.ofNat 83934944, Int.ofNat 21370670,
    Int.ofNat 803019, Int.ofNat 67512, Int.negSucc 120408, Int.negSucc 14189, Int.negSucc 1864, Int.negSucc 1105, Int.negSucc 1892, Int.negSucc 1439,
    Int.negSucc 343, Int.negSucc 176, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 111828258905, Int.negSucc 302040285535, Int.ofNat 162751069418, Int.negSucc 128075539150, Int.negSucc 21668143812, Int.ofNat 221581105626, Int.negSucc 326336125511, Int.ofNat 727014077875,
    Int.negSucc 718306000500, Int.ofNat 1302797055225, Int.negSucc 1099837802391, Int.ofNat 1751914132879, Int.negSucc 1286877567244, Int.ofNat 1769620965122, Int.negSucc 1052937011180, Int.ofNat 1081081799888,
    Int.negSucc 294813847804, Int.negSucc 248120876081, Int.ofNat 714692503332, Int.negSucc 1511425229697, Int.ofNat 1248996278638, Int.negSucc 1583718822152, Int.ofNat 640666873835, Int.negSucc 69562399235,
    Int.negSucc 693124362088, Int.ofNat 1513465081458, Int.negSucc 1089940553727, Int.ofNat 930101922668, Int.ofNat 191975937065, Int.negSucc 1070371299813, Int.ofNat 995364384534, Int.negSucc 879879310113,
    Int.negSucc 250041736519, Int.ofNat 975314253966, Int.negSucc 632796678082, Int.ofNat 232907246300, Int.ofNat 524137002906, Int.negSucc 686800015083, Int.negSucc 143394956291, Int.ofNat 351076700771,
    Int.ofNat 33722442482, Int.negSucc 32940421344, Int.negSucc 55752712909, Int.negSucc 38837511169, Int.ofNat 42841447597, Int.ofNat 23687327689, Int.negSucc 9284779771, Int.negSucc 10450273213,
    Int.negSucc 5199425247, Int.ofNat 1007415399, Int.ofNat 2120245747, Int.ofNat 1165314372, Int.ofNat 522670831, Int.ofNat 112878446, Int.ofNat 29858553, Int.ofNat 1302451,
    Int.ofNat 138377, Int.negSucc 176153, Int.negSucc 23233, Int.negSucc 1741, Int.negSucc 116, Int.negSucc 2170, Int.negSucc 1855, Int.negSucc 539,
    Int.negSucc 293, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 854355802940, Int.negSucc 1248224422464, Int.ofNat 1731649624930, Int.negSucc 1270696824245, Int.ofNat 1777455753219, Int.negSucc 1281735408609, Int.ofNat 1775707166567, Int.negSucc 1213648847737,
    Int.ofNat 1611616600820, Int.negSucc 975704838220, Int.ofNat 1154580443608, Int.negSucc 493886067501, Int.ofNat 338851392878, Int.ofNat 207676055483, Int.negSucc 702257554148, Int.ofNat 910792062923,
    Int.negSucc 1530826495209, Int.ofNat 1200474789900, Int.negSucc 1526592169055, Int.ofNat 713904297521, Int.negSucc 413404600700, Int.negSucc 366691886311, Int.ofNat 1075507306677, Int.negSucc 1079544801580,
    Int.ofNat 1391261037598, Int.negSucc 505303601482, Int.negSucc 37608483394, Int.ofNat 704537693887, Int.negSucc 1267522619586, Int.ofNat 662181459705, Int.negSucc 264938447686, Int.negSucc 514319323793,
    Int.ofNat 990095144714, Int.negSucc 376544641641, Int.negSucc 42197948284, Int.ofNat 462785233458, Int.negSucc 568866878865, Int.negSucc 136079703790, Int.ofNat 342217990294, Int.ofNat 26606614013,
    Int.negSucc 29251235979, Int.negSucc 56015255170, Int.negSucc 47682017844, Int.ofNat 44746828644, Int.ofNat 28592877831, Int.negSucc 7977345005, Int.negSucc 11551299965, Int.negSucc 6742814456,
    Int.ofNat 649885004, Int.ofNat 2297533546, Int.ofNat 1373067401, Int.ofNat 647006928, Int.ofNat 145473802, Int.ofNat 39928044, Int.ofNat 1957846, Int.ofNat 244419,
    Int.negSucc 246145, Int.negSucc 36088, Int.negSucc 2081, Int.ofNat 1241, Int.negSucc 2247, Int.negSucc 2222, Int.negSucc 814, Int.negSucc 469,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 220192006306, Int.ofNat 709511567778, Int.negSucc 388230640692, Int.ofNat 570966929794, Int.negSucc 227878653388, Int.ofNat 282230436400, Int.ofNat 45275699419, Int.negSucc 161009754514,
    Int.ofNat 415135819856, Int.negSucc 717466066114, Int.ofNat 812490211024, Int.negSucc 1252520368049, Int.ofNat 1089196566783, Int.negSucc 1518293511769, Int.ofNat 1040700163813, Int.negSucc 1232236494110,
    Int.ofNat 528338717395, Int.negSucc 310351751758, Int.negSucc 309141506021, Int.ofNat 839630458977, Int.negSucc 938886455362, Int.ofNat 1335512212270, Int.negSucc 743411760369, Int.ofNat 558297885596,
    Int.ofNat 207965904355, Int.negSucc 787668570809, Int.ofNat 813476256873, Int.negSucc 973530748881, Int.ofNat 201906030986, Int.ofNat 295765290573, Int.negSucc 590046675254, Int.ofNat 803778751533,
    Int.negSucc 131645606678, Int.negSucc 271620803463, Int.ofNat 375499468331, Int.negSucc 411448891619, Int.negSucc 120051297059, Int.ofNat 320670702865, Int.ofNat 11877656943, Int.negSucc 32880045357,
    Int.negSucc 49827665159, Int.negSucc 50747982656, Int.ofNat 44691168257, Int.ofNat 31509925264, Int.negSucc 6813205958, Int.negSucc 12199932782, Int.negSucc 8045949380, Int.ofNat 272714423,
    Int.ofNat 2421289077, Int.ofNat 1562027319, Int.ofNat 771019963, Int.ofNat 179773976, Int.ofNat 51139272, Int.ofNat 2751951, Int.ofNat 387945, Int.negSucc 328651,
    Int.negSucc 52581, Int.negSucc 3293, Int.ofNat 2749, Int.negSucc 2009, Int.negSucc 2437, Int.negSucc 1178, Int.negSucc 721, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 556027826605, Int.ofNat 900339478710, Int.negSucc 1145526417238, Int.ofNat 939387568686, Int.negSucc 1230636884824, Int.ofNat 992754001549, Int.negSucc 1318548954104, Int.ofNat 1008712491643,
    Int.negSucc 1323057846804, Int.ofNat 911757453311, Int.negSucc 1131205985249, Int.ofNat 625931276015, Int.negSucc 651036096196, Int.ofNat 131767208621, Int.ofNat 91611846351, Int.negSucc 454176298971,
    Int.ofNat 847793002104, Int.negSucc 845663543883, Int.ofNat 1163153805105, Int.negSucc 718810869440, Int.ofNat 679431535212, Int.negSucc 49642531217, Int.negSucc 355610998105, Int.ofNat 620394427502,
    Int.negSucc 964283796409, Int.ofNat 551116623527, Int.negSucc 387118441773, Int.negSucc 187906862740, Int.ofNat 611314441109, Int.negSucc 495355113175, Int.ofNat 479957528144, Int.ofNat 57267441811,
    Int.negSucc 401150784461, Int.ofNat 279951461409, Int.negSucc 239888588424, Int.negSucc 103585489624, Int.ofNat 284392117567, Int.negSucc 5270967993, Int.negSucc 41876450871, Int.negSucc 38464791176,
    Int.negSucc 47531030117, Int.ofNat 42940563759, Int.ofNat 32054419873, Int.negSucc 6151590679, Int.negSucc 12399987748, Int.negSucc 8951752955, Int.negSucc 57411839, Int.ofNat 2494594767,
    Int.ofNat 1717803484, Int.ofNat 885079259, Int.ofNat 213134015, Int.ofNat 62770585, Int.ofNat 3638007, Int.ofNat 565006, Int.negSucc 419896, Int.negSucc 71792,
    Int.negSucc 5719, Int.ofNat 4064, Int.negSucc 1367, Int.negSucc 2382, Int.negSucc 1639, Int.negSucc 1064, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 269736856472, Int.negSucc 773477702055, Int.ofNat 507838302290, Int.negSucc 695927161241, Int.ofNat 407695688872, Int.negSucc 526019490396, Int.ofNat 227752776186, Int.negSucc 245389142591,
    Int.negSucc 35281040295, Int.ofNat 143184080831, Int.negSucc 353081178147, Int.ofNat 579701897933, Int.negSucc 640909098958, Int.ofNat 918242792805, Int.negSucc 756967565981, Int.ofNat 950408637787,
    Int.negSucc 564541051147, Int.ofNat 532209298019, Int.negSucc 69399240425, Int.negSucc 206776626601, Int.ofNat 457005347064, Int.negSucc 768556617645, Int.ofNat 579335580325, Int.negSucc 610124772687,
    Int.ofNat 137142068048, Int.ofNat 164759206469, Int.negSucc 380759273081, Int.ofNat 617308903505, Int.negSucc 301451936906, Int.ofNat 134344445306, Int.ofNat 169855492873, Int.negSucc 412140979976,
    Int.ofNat 187935169604, Int.negSucc 83011309511, Int.negSucc 91768052111, Int.ofNat 233515250966, Int.negSucc 19345228894, Int.negSucc 51941543666, Int.negSucc 23925504445, Int.negSucc 39057863066,
    Int.ofNat 39683383675, Int.ofNat 30223807431, Int.negSucc 6175759236, Int.negSucc 12188708394, Int.negSucc 9350143107, Int.negSucc 280394617, Int.ofNat 2525767608, Int.ofNat 1828204157,
    Int.ofNat 979269479, Int.ofNat 242512415, Int.ofNat 73873974, Int.ofNat 4541051, Int.ofNat 764519, Int.negSucc 514297, Int.negSucc 92160, Int.negSucc 9490,
    Int.ofNat 4803, Int.negSucc 287, Int.negSucc 1948, Int.negSucc 2192, Int.negSucc 1510, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 246713484685, Int.negSucc 446036820239, Int.ofNat 523301697609, Int.negSucc 487404087741, Int.ofNat 605597614982, Int.negSucc 556943667775, Int.ofNat 715411008314, Int.negSucc 624893153870,
    Int.ofNat 804069443856, Int.negSucc 642584695640, Int.ofNat 798225636245, Int.negSucc 550392907805, Int.ofNat 619023689440, Int.negSucc 307185821263, Int.ofNat 234839269375, Int.ofNat 57765349745,
    Int.negSucc 263166890342, Int.ofNat 401571595075, Int.negSucc 628063698343, Int.ofNat 505063116215, Int.negSucc 575211736796, Int.ofNat 246477446194, Int.negSucc 75131734738, Int.negSucc 187833591657,
    Int.ofNat 438211343858, Int.negSucc 363895771997, Int.ofNat 396569009082, Int.negSucc 93449803683, Int.negSucc 122692845899, Int.ofNat 207163800904, Int.negSucc 326001200926, Int.ofNat 105672216013,
    Int.ofNat 34379814068, Int.negSucc 84828721745, Int.ofNat 172530204905, Int.negSucc 26297726597, Int.negSucc 58434668654, Int.negSucc 8588242388, Int.negSucc 27504209131, Int.ofNat 35018350562,
    Int.ofNat 26375423039, Int.negSucc 6837873435, Int.negSucc 11612788312, Int.negSucc 9195570843, Int.negSucc 356975500, Int.ofNat 2524357109, Int.ofNat 1884643981, Int.ofNat 1044777966,
    Int.ofNat 264911005, Int.ofNat 83391805, Int.ofNat 5366489, Int.ofNat 969043, Int.negSucc 605027, Int.negSucc 111812, Int.negSucc 14405, Int.ofNat 4661,
    Int.ofNat 1183, Int.negSucc 1065, Int.negSucc 2816, Int.negSucc 2059, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 229001690920, Int.ofNat 586813437614, Int.negSucc 445100337585, Int.ofNat 557357769261, Int.negSucc 401736519749, Int.ofNat 486452348490, Int.negSucc 315969087024, Int.ofNat 355049920945,
    Int.negSucc 175553620245, Int.ofNat 149279443363, Int.ofNat 18596037944, Int.negSucc 118509386231, Int.ofNat 234429820440, Int.negSucc 386111670000, Int.ofNat 397725382462, Int.negSucc 537129224870,
    Int.ofNat 410951071001, Int.negSucc 449976153116, Int.ofNat 220941330454, Int.negSucc 111356533669, Int.negSucc 90925402722, Int.ofNat 281222458509, Int.negSucc 299586337948, Int.ofNat 398079793759,
    Int.negSucc 214471788549, Int.ofNat 112359399259, Int.ofNat 62482180485, Int.negSucc 235512224944, Int.ofNat 184725139692, Int.negSucc 191828429141, Int.ofNat 36898015539, Int.ofNat 99291432568,
    Int.negSucc 79172532266, Int.ofNat 109880371966, Int.negSucc 24684849048, Int.negSucc 58349734501, Int.ofNat 5148060226, Int.negSucc 15493207397, Int.ofNat 29068083855, Int.ofNat 21142207221,
    Int.negSucc 7879931293, Int.negSucc 10714849700, Int.negSucc 8513128698, Int.negSucc 278010023, Int.ofNat 2497166876, Int.ofNat 1883021027, Int.ofNat 1075214107, Int.ofNat 277869120,
    Int.ofNat 90318037, Int.ofNat 6015084, Int.ofNat 1157184, Int.negSucc 684786, Int.negSucc 128971, Int.negSucc 19905, Int.ofNat 3543, Int.ofNat 2902,
    Int.ofNat 262, Int.negSucc 3479, Int.negSucc 2699, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 53148662609, Int.ofNat 114603162506, Int.negSucc 126047753834, Int.ofNat 145684249335, Int.negSucc 183044250841, Int.ofNat 203156222277, Int.negSucc 268482375602, Int.ofNat 274738940084,
    Int.negSucc 361863011731, Int.ofNat 336642875160, Int.negSucc 426415212465, Int.ofNat 353209477990, Int.negSucc 412664857397, Int.ofNat 287228405555, Int.negSucc 279851790108, Int.ofNat 125925634653,
    Int.negSucc 37179689552, Int.negSucc 86002798362, Int.ofNat 218748455452, Int.negSucc 239422774151, Int.ofNat 326391170562, Int.negSucc 222518004488, Int.ofNat 184817869502, Int.negSucc 40060798099,
    Int.negSucc 92491236060, Int.ofNat 135886987789, Int.negSucc 217839511093, Int.ofNat 125960119712, Int.negSucc 63150743762, Int.negSucc 14713064521, Int.ofNat 114189735249, Int.negSucc 70229586438,
    Int.ofNat 55101231260, Int.negSucc 15916212069, Int.negSucc 51360386907, Int.ofNat 15272753134, Int.negSucc 5331455579, Int.ofNat 22130484303, Int.ofNat 15306270382, Int.negSucc 8921537584,
    Int.negSucc 9535150273, Int.negSucc 7392913314, Int.negSucc 66066971, Int.ofNat 2445815802, Int.ofNat 1824016545, Int.ofNat 1067596510, Int.ofNat 279901353, Int.ofNat 93871169,
    Int.ofNat 6401390, Int.ofNat 1307122, Int.negSucc 746630, Int.negSucc 142297, Int.negSucc 25157, Int.ofNat 1636, Int.ofNat 4646, Int.ofNat 1937,
    Int.negSucc 4132, Int.negSucc 3404, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 144641998729, Int.negSucc 341210127231, Int.ofNat 287442659826, Int.negSucc 337217252366, Int.ofNat 278883037688, Int.negSucc 321946644747, Int.ofNat 255067832771, Int.negSucc 282235677171,
    Int.ofNat 204343509394, Int.negSucc 203478240409, Int.ofNat 117706847064, Int.negSucc 79153839697, Int.negSucc 1314486593, Int.ofNat 75114681709, Int.negSucc 126035198947, Int.ofNat 210938277617,
    Int.negSucc 205703414525, Int.ofNat 257251924769, Int.negSucc 188441710160, Int.ofNat 166437111030, Int.negSucc 68654130490, Int.negSucc 20508783001, Int.ofNat 77578875668, Int.negSucc 161896579974,
    Int.ofNat 132400623463, Int.negSucc 129574904327, Int.ofNat 56478671548, Int.ofNat 23818370038, Int.negSucc 45764892163, Int.ofNat 94190588202, Int.negSucc 55439563134, Int.ofNat 15211852999,
    Int.negSucc 3533191878, Int.negSucc 39584014292, Int.ofNat 20579729198, Int.ofNat 1561774940, Int.ofNat 14759147589, Int.ofNat 9653252653, Int.negSucc 9581958626, Int.negSucc 8124285994,
    Int.negSucc 5974197896, Int.ofNat 230973478, Int.ofNat 2366740037, Int.ofNat 1712866345, Int.ofNat 1022808267, Int.ofNat 270772652, Int.ofNat 93638209, Int.ofNat 6471208,
    Int.ofNat 1400446, Int.negSucc 784790, Int.negSucc 151021, Int.negSucc 29255, Int.negSucc 602, Int.ofNat 6150, Int.ofNat 3765, Int.negSucc 4718,
    Int.negSucc 4128, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27989779046, Int.ofNat 43881466992, Int.negSucc 45900319962, Int.ofNat 26505821956, Int.negSucc 15671176131, Int.negSucc 7864540480, Int.ofNat 33587776342, Int.negSucc 56689905710,
    Int.ofNat 96576785475, Int.negSucc 112221406400, Int.ofNat 159869914922, Int.negSucc 158830524549, Int.ofNat 200081801046, Int.negSucc 174145162310, Int.ofNat 189296558299, Int.negSucc 138196930354,
    Int.ofNat 112016095457, Int.negSucc 50965100711, Int.negSucc 11159879459, Int.ofNat 52318123197, Int.negSucc 115016571823, Int.ofNat 110310639547, Int.negSucc 125755096742, Int.ofNat 82091522851,
    Int.negSucc 36140304005, Int.negSucc 1626560435, Int.ofNat 59688402164, Int.negSucc 55379783592, Int.ofNat 59384724354, Int.negSucc 35780248869, Int.negSucc 7596620513, Int.ofNat 8215832104,
    Int.negSucc 26368805263, Int.ofNat 20951165008, Int.ofNat 4870213428, Int.ofNat 7707596327, Int.ofNat 4833513771, Int.negSucc 9593781431, Int.negSucc 6556645047, Int.negSucc 4422353967,
    Int.ofNat 552227093, Int.ofNat 2253551080, Int.ofNat 1558690245, Int.ofNat 945432110, Int.ofNat 251541553, Int.ofNat 89653069, Int.ofNat 6213414, Int.ofNat 1425492,
    Int.negSucc 795395, Int.negSucc 154858, Int.negSucc 31465, Int.negSucc 2567, Int.ofNat 7162, Int.ofNat 5486, Int.negSucc 5180, Int.negSucc 4816,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 65483025754, Int.ofNat 146930605980, Int.negSucc 133263340590, Int.ofNat 151679492039, Int.negSucc 138689927980, Int.ofNat 157800716523, Int.negSucc 142811116734, Int.ofNat 158537062618,
    Int.negSucc 138468226152, Int.ofNat 144578634796, Int.negSucc 117299187721, Int.ofNat 107121765046, Int.negSucc 73653760199, Int.ofNat 44093202042, Int.negSucc 10817789819, Int.negSucc 32167775662,
    Int.ofNat 53746606603, Int.negSucc 92344516452, Int.ofNat 91236899737, Int.negSucc 102294227039, Int.ofNat 78412051795, Int.negSucc 51621948775, Int.ofNat 21961737706, Int.ofNat 22792915734,
    Int.negSucc 35066367295, Int.ofNat 56862786638, Int.negSucc 47132982580, Int.ofNat 26616370194, Int.negSucc 15176396356, Int.negSucc 15906943968, Int.ofNat 15940242432, Int.negSucc 14814526459,
    Int.ofNat 17354372222, Int.ofNat 5223100301, Int.ofNat 1751295331, Int.ofNat 1258294076, Int.negSucc 8871639413, Int.negSucc 4934371694, Int.negSucc 2902541704, Int.ofNat 838283244,
    Int.ofNat 2100735928, Int.ofNat 1373466165, Int.ofNat 843007018, Int.ofNat 224361021, Int.ofNat 82388813, Int.ofNat 5662766, Int.ofNat 1379479, Int.negSucc 777058,
    Int.negSucc 153798, Int.negSucc 31433, Int.negSucc 3692, Int.ofNat 7507, Int.ofNat 6822, Int.negSucc 5471, Int.negSucc 5405, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41248278361, Int.negSucc 77617579243, Int.ofNat 78886794109, Int.negSucc 70976606771, Int.ofNat 67503052447, Int.negSucc 56762083294, Int.ofNat 47122745816, Int.negSucc 33896951488,
    Int.ofNat 17214539521, Int.negSucc 2757040110, Int.negSucc 19877853127, Int.ofNat 32719992296, Int.negSucc 56708869161, Int.ofNat 63564227937, Int.negSucc 80477617190, Int.ofNat 77130589670,
    Int.negSucc 77551798012, Int.ofNat 63311231908, Int.negSucc 43607405594, Int.ofNat 24250067662, Int.ofNat 6313594702, Int.negSucc 20215014426, Int.ofNat 40800245245, Int.negSucc 42029420845,
    Int.ofNat 36288995852, Int.negSucc 28689030737, Int.ofNat 4733827440, Int.ofNat 1644785234, Int.negSucc 15057748439, Int.ofNat 18173973805, Int.negSucc 6725586756, Int.ofNat 11502074508,
    Int.ofNat 3781597641, Int.negSucc 2531223049, Int.negSucc 945364885, Int.negSucc 7518387251, Int.negSucc 3377146081, Int.negSucc 1554904113, Int.ofNat 1043778034, Int.ofNat 1907205563,
    Int.ofNat 1170737551, Int.ofNat 724864656, Int.ofNat 192088195, Int.ofNat 72666142, Int.ofNat 4892713, Int.ofNat 1269028, Int.negSucc 731221, Int.negSucc 147943,
    Int.negSucc 29273, Int.negSucc 3643, Int.ofNat 7122, Int.ofNat 7541, Int.negSucc 5556, Int.negSucc 5838, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14248802515, Int.negSucc 31845168772, Int.ofNat 30962538060, Int.negSucc 36790528738, Int.ofNat 37909648556, Int.negSucc 45644579404, Int.ofNat 47831882555, Int.negSucc 56030904301,
    Int.ofNat 57808073354, Int.negSucc 63943679780, Int.ofNat 63390487075, Int.negSucc 64118468636, Int.ofNat 59428632183, Int.negSucc 51847907347, Int.ofNat 42432307280, Int.negSucc 26442094223,
    Int.ofNat 14110318676, Int.ofNat 5269313826, Int.negSucc 16244260766, Int.ofNat 29325116198, Int.negSucc 34380246415, Int.ofNat 32581821283, Int.negSucc 30412730317, Int.ofNat 15219854496,
    Int.negSucc 9032168822, Int.negSucc 5360059315, Int.ofNat 11486362326, Int.negSucc 10530021624, Int.ofNat 15547341140, Int.negSucc 2344349119, Int.ofNat 5288865160, Int.ofNat 1759423021,
    Int.negSucc 4917523236, Int.negSucc 1911263734, Int.negSucc 5774539399, Int.negSucc 2000763049, Int.negSucc 475965661, Int.ofNat 1144962928, Int.ofNat 1678345615, Int.ofNat 964172401,
    Int.ofNat 600781369, Int.ofNat 157799341, Int.ofNat 61502525, Int.ofNat 4000081, Int.ofNat 1108918, Int.negSucc 662124, Int.negSucc 137493, Int.negSucc 25523,
    Int.negSucc 2435, Int.ofNat 6083, Int.ofNat 7512, Int.negSucc 5427, Int.negSucc 6067, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25386605757, Int.ofNat 51311515377, Int.negSucc 50366811855, Int.ofNat 50496671717, Int.negSucc 48731151959, Int.ofNat 48055826724, Int.negSucc 44723358339, Int.ofNat 42574986508,
    Int.negSucc 36859451422, Int.ofNat 32570640555, Int.negSucc 24108746826, Int.ofNat 17457579530, Int.negSucc 7078634012, Int.negSucc 1205633540, Int.ofNat 10902727297, Int.negSucc 18913387576,
    Int.ofNat 23943036069, Int.negSucc 29101015406, Int.ofNat 26201494547, Int.negSucc 26588076865, Int.ofNat 16573456166, Int.negSucc 12294456853, Int.ofNat 1769960511, Int.ofNat 5004826897,
    Int.negSucc 7400032895, Int.ofNat 13922764429, Int.negSucc 6090025305, Int.ofNat 10111661614, Int.negSucc 770769104, Int.ofNat 228925757, Int.ofNat 55955804, Int.negSucc 5574435137,
    Int.negSucc 1953109274, Int.negSucc 3935343346, Int.negSucc 893108794, Int.ofNat 290251256, Int.ofNat 1141003325, Int.ofNat 1425888385, Int.ofNat 766142979, Int.ofNat 479702837,
    Int.ofNat 124321670, Int.ofNat 49940100, Int.ofNat 3085867, Int.ofNat 919285, Int.negSucc 576314, Int.negSucc 122891, Int.negSucc 20960, Int.negSucc 426,
    Int.ofNat 4575, Int.ofNat 6739, Int.negSucc 5099, Int.negSucc 6067, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6688454621, Int.negSucc 13117097276, Int.ofNat 12108686075, Int.negSucc 10721050681, Int.ofNat 8303299553, Int.negSucc 5971531536, Int.ofNat 2066663149, Int.ofNat 845258305,
    Int.negSucc 6091214564, Int.ofNat 8866544889, Int.negSucc 14880571930, Int.ofNat 16377716169, Int.negSucc 22036176301, Int.ofNat 20935872646, Int.negSucc 24699626392, Int.ofNat 20252233351,
    Int.negSucc 20687646174, Int.ofNat 13791749738, Int.negSucc 10356238563, Int.ofNat 4118558587, Int.ofNat 2257264120, Int.negSucc 3769471738, Int.ofNat 10831236980, Int.negSucc 5934871842,
    Int.ofNat 10989902519, Int.negSucc 3284434543, Int.ofNat 4253767771, Int.negSucc 687647842, Int.negSucc 2889582425, Int.negSucc 900650377, Int.negSucc 4962314371, Int.negSucc 1454884186,
    Int.negSucc 2267005942, Int.negSucc 97076723, Int.ofNat 750194023, Int.ofNat 1049721732, Int.ofNat 1165785760, Int.ofNat 586533036, Int.ofNat 368761292, Int.ofNat 93876995,
    Int.ofNat 38891902, Int.ofNat 2237203, Int.ofNat 721847, Int.negSucc 481707, Int.negSucc 105011, Int.negSucc 16378, Int.ofNat 1806, Int.ofNat 2850,
    Int.ofNat 5359, Int.negSucc 4606, Int.negSucc 5838, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12539195301, Int.negSucc 27845879666, Int.ofNat 25650431598, Int.negSucc 29068541320, Int.ofNat 27122875221, Int.negSucc 30994445532, Int.ofNat 28765656958, Int.negSucc 32585438038,
    Int.ofNat 29412453192, Int.negSucc 32380761507, Int.ofNat 27682865737, Int.negSucc 28841294809, Int.ofNat 22500401704, Int.negSucc 21045339496, Int.ofNat 13871891135, Int.negSucc 9598136185,
    Int.ofNat 3542403181, Int.ofNat 2796655930, Int.negSucc 5211762034, Int.ofNat 11935155464, Int.negSucc 9209100465, Int.ofNat 14273173077, Int.negSucc 7768015904, Int.ofNat 9609690411,
    Int.negSucc 3673354571, Int.ofNat 1874610680, Int.negSucc 824921907, Int.negSucc 3558292570, Int.negSucc 389640411, Int.negSucc 4113205737, Int.negSucc 399405903, Int.negSucc 1569363067,
    Int.ofNat 395577480, Int.ofNat 577343120, Int.ofNat 844912824, Int.ofNat 804079199, Int.ofNat 419627031, Int.ofNat 258506429, Int.ofNat 67941268, Int.ofNat 28525620,
    Int.ofNat 1683776, Int.ofNat 570281, Int.negSucc 377652, Int.negSucc 84332, Int.negSucc 17162, Int.ofNat 7517, Int.negSucc 2953, Int.ofNat 7738,
    Int.negSucc 4001, Int.negSucc 5405, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r1_e0_M : List (List Int) := c2_LL_5_r1_e0_p0 ++ c2_LL_5_r1_e0_p1 ++ c2_LL_5_r1_e0_p2 ++ c2_LL_5_r1_e0_p3 ++ c2_LL_5_r1_e0_p4 ++ c2_LL_5_r1_e0_p5 ++ c2_LL_5_r1_e0_p6
private def c2_LL_5_r1_e0 : List (List Int) × Nat := (c2_LL_5_r1_e0_M, 40157834564899663)
private def c2_LL_5_r1 : List (List (List Int) × Nat) := [c2_LL_5_r1_e0]

private def c2_LL_5_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 196282840700771988, Int.negSucc 253266626152397261, Int.negSucc 64295298262477404, Int.ofNat 343668039336233779, Int.negSucc 425099264986384230, Int.ofNat 309525910687573298, Int.negSucc 118836580554489643, Int.negSucc 22830776524059100,
    Int.ofNat 70755594632694208, Int.negSucc 54075313419792752, Int.ofNat 21689550577268948, Int.negSucc 1453832550741303, Int.negSucc 4203248048393951, Int.ofNat 3116200581786348, Int.negSucc 1256928750606810, Int.ofNat 332983492011482,
    Int.negSucc 60808723660288, Int.ofNat 7223035222115, Int.ofNat 2188295456, Int.ofNat 58208190728, Int.ofNat 8797401064, Int.negSucc 34152558593, Int.negSucc 3153393173, Int.negSucc 15126152988,
    Int.negSucc 61176278283, Int.negSucc 39110484751, Int.negSucc 75046447274, Int.negSucc 23834108385, Int.ofNat 28567857620, Int.ofNat 32473939376, Int.ofNat 90933889221, Int.ofNat 47725941739,
    Int.negSucc 13781917184, Int.negSucc 20971523746, Int.negSucc 81013228881, Int.negSucc 62011500307, Int.ofNat 34911548641, Int.ofNat 48388820891, Int.ofNat 41591727273, Int.ofNat 34628389309,
    Int.negSucc 47075389427, Int.negSucc 84021591057, Int.ofNat 10669736966, Int.ofNat 75106243757, Int.ofNat 14121962031, Int.negSucc 43453944467, Int.negSucc 16451328816, Int.ofNat 18434838315,
    Int.ofNat 9375317745, Int.negSucc 5898668156, Int.negSucc 3083169615, Int.ofNat 1314572450, Int.negSucc 74335198, Int.negSucc 359181622, Int.ofNat 952846782, Int.ofNat 838482827,
    Int.negSucc 390210064, Int.negSucc 1218273746, Int.negSucc 793226549, Int.ofNat 252595219, Int.ofNat 738731707, Int.ofNat 574213354, Int.ofNat 203172575, Int.negSucc 71525905,
    Int.negSucc 154021337, Int.negSucc 127921624, Int.negSucc 75910456, Int.negSucc 35424910, Int.negSucc 13974296, Int.negSucc 4590066, Int.negSucc 1305424, Int.negSucc 303435,
    Int.negSucc 57514, Int.negSucc 6786, Int.ofNat 186, Int.ofNat 431, Int.ofNat 150, Int.ofNat 35, Int.ofNat 5, Int.ofNat 0
],
  [
    Int.ofNat 28507217634583273, Int.negSucc 235277304434894498, Int.ofNat 619970999145559443, Int.negSucc 895439190819459977, Int.ofNat 850958749120040713, Int.negSucc 531365272021277070, Int.ofNat 154372953455112698, Int.ofNat 87531883376894516,
    Int.negSucc 148205879371393969, Int.ofNat 100234518881693285, Int.negSucc 35455333299049256, Int.negSucc 704570246419775, Int.ofNat 9022106446016592, Int.negSucc 5903462895619151, Int.ofNat 2214416097875940, Int.negSucc 543996869661524,
    Int.ofNat 90229561080083, Int.negSucc 8630476572471, Int.negSucc 368090517158, Int.ofNat 40478900352, Int.ofNat 240208020314, Int.ofNat 99521087568, Int.ofNat 26109729687, Int.negSucc 79090806184,
    Int.negSucc 165194652655, Int.negSucc 89923967258, Int.negSucc 132526081414, Int.negSucc 28476888261, Int.ofNat 63177620953, Int.ofNat 55853704652, Int.ofNat 168314015740, Int.ofNat 99381136048,
    Int.negSucc 26089898942, Int.negSucc 33910027077, Int.negSucc 161117230161, Int.negSucc 140950554153, Int.ofNat 79143973786, Int.ofNat 104336895730, Int.ofNat 73518168168, Int.ofNat 77250727433,
    Int.negSucc 97474960907, Int.negSucc 180228815256, Int.ofNat 35759478733, Int.ofNat 155602170443, Int.ofNat 13211059342, Int.negSucc 84585267870, Int.negSucc 23996411430, Int.ofNat 31596134833,
    Int.ofNat 16153756220, Int.negSucc 7643435719, Int.negSucc 6944301282, Int.ofNat 862563220, Int.ofNat 1246091661, Int.negSucc 650070997, Int.ofNat 1216517997, Int.ofNat 2093536631,
    Int.negSucc 788375316, Int.negSucc 2625261625, Int.negSucc 1439688311, Int.ofNat 483925839, Int.ofNat 1460173628, Int.ofNat 1171216684, Int.ofNat 385208158, Int.negSucc 140649791,
    Int.negSucc 308519829, Int.negSucc 256488380, Int.negSucc 150102496, Int.negSucc 70940896, Int.negSucc 27482937, Int.negSucc 9176943, Int.negSucc 2551978, Int.negSucc 606242,
    Int.negSucc 110911, Int.negSucc 13654, Int.ofNat 516, Int.ofNat 845, Int.ofNat 299, Int.ofNat 69, Int.ofNat 10, Int.ofNat 0
],
  [
    Int.negSucc 785645509058576161, Int.ofNat 1533101834776034031, Int.negSucc 1385687148398151329, Int.ofNat 1081863889804726289, Int.negSucc 651090506249346765, Int.ofNat 217912429336417556, Int.ofNat 79411453094288709, Int.negSucc 186281841052029776,
    Int.ofNat 152497982365521522, Int.negSucc 72191384588969954, Int.ofNat 12666987155104995, Int.ofNat 9886923693195347, Int.negSucc 10034650393742406, Int.ofNat 4731784294968421, Int.negSucc 1350617056108978, Int.ofNat 223259442190647,
    Int.negSucc 13976591085774, Int.negSucc 3366701738474, Int.ofNat 1763907980270, Int.ofNat 179752111126, Int.ofNat 32735095782, Int.negSucc 87557259701, Int.negSucc 24273904470, Int.negSucc 41842001388,
    Int.negSucc 121256625676, Int.negSucc 74497870283, Int.negSucc 146541302038, Int.negSucc 40846779921, Int.ofNat 59137325608, Int.ofNat 67897558972, Int.ofNat 183752807044, Int.ofNat 89665553913,
    Int.negSucc 31600940471, Int.negSucc 46051897161, Int.negSucc 165908843086, Int.negSucc 116918061962, Int.ofNat 77316826654, Int.ofNat 96112453444, Int.ofNat 82482099983, Int.ofNat 65034931831,
    Int.negSucc 101092256972, Int.negSucc 164360776589, Int.ofNat 29753909689, Int.ofNat 149003155214, Int.ofNat 22715412696, Int.negSucc 87202741377, Int.negSucc 30542108941, Int.ofNat 37479188165,
    Int.ofNat 18129549488, Int.negSucc 12231604480, Int.negSucc 6114628897, Int.ofNat 2832343274, Int.negSucc 142473478, Int.negSucc 758240815, Int.ofNat 1962950720, Int.ofNat 1652898875,
    Int.negSucc 875493046, Int.negSucc 2445259651, Int.negSucc 1529959358, Int.ofNat 551560054, Int.ofNat 1489652504, Int.ofNat 1130741255, Int.ofNat 384857176, Int.negSucc 153735433,
    Int.negSucc 309900264, Int.negSucc 253372281, Int.negSucc 149001193, Int.negSucc 69038375, Int.negSucc 27038912, Int.negSucc 8824710, Int.negSucc 2488446, Int.negSucc 573260,
    Int.negSucc 106807, Int.negSucc 12099, Int.ofNat 569, Int.ofNat 857, Int.ofNat 290, Int.ofNat 66, Int.ofNat 10, Int.ofNat 0
],
  [
    Int.ofNat 958021148891162999, Int.negSucc 1718100782358720073, Int.ofNat 1200210633561794351, Int.negSucc 555370359802914144, Int.ofNat 3887130045387469, Int.ofNat 308075295623633255, Int.negSucc 364808795942378963, Int.ofNat 259474969639905871,
    Int.negSucc 116408751297879640, Int.ofNat 17664944894272227, Int.ofNat 19880273185033236, Int.negSucc 19690514736237930, Int.ofNat 9361475893414366, Int.negSucc 2398838333714853, Int.ofNat 85063184318918, Int.ofNat 166038765175433,
    Int.negSucc 59903697141429, Int.ofNat 11960030739535, Int.negSucc 1536546264915, Int.negSucc 296199916342, Int.ofNat 184971321036, Int.ofNat 110629087188, Int.ofNat 50310746671, Int.negSucc 80151030930,
    Int.negSucc 170372567156, Int.negSucc 96681227640, Int.negSucc 132194855805, Int.negSucc 12445144261, Int.ofNat 72827189752, Int.ofNat 65795281133, Int.ofNat 168605786632, Int.ofNat 84326780371,
    Int.negSucc 34776303877, Int.negSucc 42010986738, Int.negSucc 163487741730, Int.negSucc 127207578256, Int.ofNat 89402787365, Int.ofNat 105420890013, Int.ofNat 71766034184, Int.ofNat 67351469840,
    Int.negSucc 107738160922, Int.negSucc 174337111024, Int.ofNat 49728180963, Int.ofNat 156320444813, Int.ofNat 2634623215, Int.negSucc 87840916871, Int.negSucc 18225529934, Int.ofNat 34093324898,
    Int.ofNat 13667917683, Int.negSucc 8693505002, Int.negSucc 6092174751, Int.ofNat 1010668106, Int.ofNat 1032745662, Int.negSucc 491018470, Int.ofNat 1293213047, Int.ofNat 1962779207,
    Int.negSucc 912846606, Int.negSucc 2650995061, Int.negSucc 1341174136, Int.ofNat 591095809, Int.ofNat 1476943598, Int.ofNat 1134567941, Int.ofNat 344544034, Int.negSucc 163049857,
    Int.negSucc 311332717, Int.negSucc 251533237, Int.negSucc 144543403, Int.negSucc 67291343, Int.negSucc 25736131, Int.negSucc 8464954, Int.negSucc 2320747, Int.negSucc 539219,
    Int.negSucc 95750, Int.negSucc 10713, Int.ofNat 844, Int.ofNat 839, Int.ofNat 279, Int.ofNat 62, Int.ofNat 8, Int.ofNat 0
],
  [
    Int.negSucc 267603552742847696, Int.ofNat 338202525536734010, Int.ofNat 133915089811571750, Int.negSucc 608437398517427197, Int.ofNat 843438903134776694, Int.negSucc 770384487229978821, Int.ofNat 498827273437887558, Int.negSucc 205841111908008258,
    Int.ofNat 14057148977072850, Int.ofNat 55414311923032768, Int.negSucc 49402972352965030, Int.ofNat 22984065754347785, Int.negSucc 5039722656818064, Int.negSucc 959118536070366, Int.ofNat 1189520396218284, Int.negSucc 436324663367523,
    Int.ofNat 83472849531193, Int.negSucc 9297850075651, Int.ofNat 405782129476, Int.ofNat 787741320416, Int.ofNat 155972127225, Int.negSucc 127029606831, Int.negSucc 81084249371, Int.negSucc 83378123448,
    Int.negSucc 120194405162, Int.negSucc 62643563139, Int.negSucc 132618857497, Int.negSucc 18887160592, Int.ofNat 64548686826, Int.ofNat 75463909007, Int.ofNat 186657502549, Int.ofNat 71530164121,
    Int.negSucc 42947926770, Int.negSucc 57622260350, Int.negSucc 175645758895, Int.negSucc 94809958255, Int.ofNat 98823134977, Int.ofNat 93261385123, Int.ofNat 79409097065, Int.ofNat 51816467952,
    Int.negSucc 120732807753, Int.negSucc 151698540962, Int.ofNat 54737449249, Int.ofNat 143740398797, Int.ofNat 5727045565, Int.negSucc 86984828692, Int.negSucc 22999536162, Int.ofNat 38731901267,
    Int.ofNat 16014177353, Int.negSucc 13289383118, Int.negSucc 5889142625, Int.ofNat 3360156763, Int.negSucc 113691524, Int.negSucc 857910440, Int.ofNat 2112669195, Int.ofNat 1571607530,
    Int.negSucc 1153758463, Int.negSucc 2461066151, Int.negSucc 1353211753, Int.ofNat 686628776, Int.ofNat 1518767030, Int.ofNat 1075022890, Int.ofNat 321086656, Int.negSucc 184006231,
    Int.negSucc 314174413, Int.negSucc 245588095, Int.negSucc 140601173, Int.negSucc 63774624, Int.negSucc 24439846, Int.negSucc 7823482, Int.negSucc 2148901, Int.negSucc 481386,
    Int.negSucc 84813, Int.negSucc 8276, Int.ofNat 1040, Int.ofNat 830, Int.ofNat 260, Int.ofNat 56, Int.ofNat 7, Int.negSucc 0
],
  [
    Int.negSucc 657815099545789821, Int.ofNat 1390746174925852366, Int.negSucc 1523260992227525819, Int.ofNat 1519921615046976328, Int.negSucc 1261353312516151821, Int.ofNat 804282212098033924, Int.negSucc 329971912178911473, Int.ofNat 3741307208016509,
    Int.ofNat 124864215798561263, Int.negSucc 114909924693770901, Int.ofNat 58264017682658738, Int.negSucc 14535051897617906, Int.negSucc 2727832564097026, Int.ofNat 4260786793246306, Int.negSucc 1901951156487288, Int.ofNat 437611437643194,
    Int.negSucc 43167100409174, Int.ofNat 326412296973, Int.ofNat 1261329345244, Int.negSucc 788716222439, Int.negSucc 126275541865, Int.ofNat 80834623284, Int.ofNat 99698236148, Int.negSucc 66306970027,
    Int.negSucc 168492603998, Int.negSucc 107966208342, Int.negSucc 131222908827, Int.ofNat 17294562806, Int.ofNat 89852835634, Int.ofNat 85887595662, Int.ofNat 166280900263, Int.ofNat 52307611207,
    Int.negSucc 51505494346, Int.negSucc 58347048893, Int.negSucc 164231169232, Int.negSucc 95654952605, Int.ofNat 106941302749, Int.ofNat 104695101688, Int.ofNat 67382104834, Int.ofNat 45705371813,
    Int.negSucc 125621415299, Int.negSucc 157919249851, Int.ofNat 75661541653, Int.ofNat 153693919046, Int.negSucc 17694029218, Int.negSucc 92177789889, Int.negSucc 6801751988, Int.ofNat 38348174836,
    Int.ofNat 8581621448, Int.negSucc 10677293400, Int.negSucc 4264540110, Int.ofNat 1328483959, Int.ofNat 540623148, Int.negSucc 171485857, Int.ofNat 1459331334, Int.ofNat 1666902232,
    Int.negSucc 1159418991, Int.negSucc 2667713500, Int.negSucc 1134772493, Int.ofNat 794944535, Int.ofNat 1498310986, Int.ofNat 1054987929, Int.ofNat 264921309, Int.negSucc 204018089,
    Int.negSucc 314634757, Int.negSucc 240833654, Int.negSucc 133586587, Int.negSucc 60339852, Int.negSucc 22490954, Int.negSucc 7172190, Int.negSucc 1909407, Int.negSucc 423058,
    Int.negSucc 70208, Int.negSucc 6009, Int.ofNat 1301, Int.ofNat 799, Int.ofNat 237, Int.ofNat 49, Int.ofNat 6, Int.negSucc 0
],
  [
    Int.ofNat 1029042288863124488, Int.negSucc 2009062604671714065, Int.ofNat 1824953149883021996, Int.negSucc 1450390200621364729, Int.ofNat 913759924738488660, Int.negSucc 355700701117824554, Int.negSucc 54278827554612065, Int.ofNat 231993464021365714,
    Int.negSucc 218233458109068226, Int.ofNat 122435675657128254, Int.negSucc 37290867023504230, Int.negSucc 3340610938098938, Int.ofNat 10461709073520896, Int.negSucc 5800050001126336, Int.ofNat 1650058271630909, Int.negSucc 185593222741456,
    Int.negSucc 17178104213667, Int.ofNat 3357496385814, Int.negSucc 1082871087810, Int.ofNat 802622924966, Int.ofNat 590868604757, Int.negSucc 66536403008, Int.negSucc 164648789290, Int.negSucc 172286336883,
    Int.negSucc 129897357861, Int.negSucc 43904789876, Int.negSucc 99635656993, Int.ofNat 22408580477, Int.ofNat 72330591155, Int.ofNat 83816243958, Int.ofNat 181873017539, Int.ofNat 39177247619,
    Int.negSucc 59074524864, Int.negSucc 73845214731, Int.negSucc 184767346570, Int.negSucc 56349969235, Int.ofNat 130348907258, Int.ofNat 85998057199, Int.ofNat 71206891395, Int.ofNat 28374185588,
    Int.negSucc 148656872296, Int.negSucc 125821072555, Int.ofNat 94423036956, Int.ofNat 129921235349, Int.negSucc 23203527820, Int.negSucc 83110757493, Int.negSucc 9199271102, Int.ofNat 38931123270,
    Int.ofNat 11720959784, Int.negSucc 14219613685, Int.negSucc 5277111590, Int.ofNat 3947386652, Int.negSucc 37992481, Int.negSucc 947417935, Int.ofNat 2285789471, Int.ofNat 1403633868,
    Int.negSucc 1587645283, Int.negSucc 2452250886, Int.negSucc 1038595586, Int.ofNat 896584071, Int.ofNat 1542823687, Int.ofNat 974383571, Int.ofNat 217949325, Int.negSucc 228484342,
    Int.negSucc 317210484, Int.negSucc 231564466, Int.negSucc 126885213, Int.negSucc 55575998, Int.negSucc 20525327, Int.negSucc 6357374, Int.negSucc 1667082, Int.negSucc 354906,
    Int.negSucc 55888, Int.negSucc 3574, Int.ofNat 1505, Int.ofNat 753, Int.ofNat 211, Int.ofNat 41, Int.ofNat 4, Int.negSucc 0
],
  [
    Int.negSucc 684655338328920248, Int.ofNat 1275568137687926861, Int.negSucc 1000594757880505463, Int.ofNat 584967131428834743, Int.negSucc 131607112937610885, Int.negSucc 220550706954669080, Int.ofNat 375083444882631854, Int.negSucc 338141540431543491,
    Int.ofNat 201966142115100855, Int.negSucc 70798250079495512, Int.negSucc 1741539144999897, Int.ofNat 19998773130479075, Int.negSucc 13398657517580565, Int.ofNat 4611100567318356, Int.negSucc 647596458594077, Int.negSucc 95487896756178,
    Int.ofNat 30828536617312, Int.ofNat 4752262947194, Int.ofNat 1508614323442, Int.negSucc 479084232278, Int.negSucc 691467615042, Int.negSucc 188455087503, Int.ofNat 122862052869, Int.negSucc 13464119226,
    Int.negSucc 128288239808, Int.negSucc 112268554136, Int.negSucc 127081621751, Int.ofNat 53334625992, Int.ofNat 107221851868, Int.ofNat 114518338063, Int.ofNat 156172288200, Int.ofNat 2151547863,
    Int.negSucc 73934392405, Int.negSucc 82449926374, Int.negSucc 155896784393, Int.negSucc 40100551204, Int.ofNat 125355430530, Int.ofNat 96492729539, Int.ofNat 58759941536, Int.ofNat 9889694527,
    Int.negSucc 145043983098, Int.negSucc 122657908683, Int.ofNat 108277116586, Int.ofNat 139680332798, Int.negSucc 45006882778, Int.negSucc 92905218733, Int.ofNat 9319657392, Int.ofNat 42573955172,
    Int.ofNat 1038234192, Int.negSucc 13224024994, Int.negSucc 1372728909, Int.ofNat 1837224398, Int.negSucc 309374191, Int.ofNat 294272702, Int.ofNat 1727153928, Int.ofNat 1151438719,
    Int.negSucc 1517133175, Int.negSucc 2607372030, Int.negSucc 806414921, Int.ofNat 1069773457, Int.ofNat 1500667164, Int.ofNat 922714474, Int.ofNat 151024778, Int.negSucc 255799388,
    Int.negSucc 314236548, Int.negSucc 223219291, Int.negSucc 117698086, Int.negSucc 50793677, Int.negSucc 18211341, Int.negSucc 5532009, Int.negSucc 1405315, Int.negSucc 287071,
    Int.negSucc 41807, Int.negSucc 1289, Int.ofNat 1614, Int.ofNat 699, Int.ofNat 180, Int.ofNat 33, Int.ofNat 2, Int.negSucc 0
]
]

private def c2_LL_5_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 87209727876389886, Int.negSucc 109814356431243208, Int.negSucc 63436099374493491, Int.ofNat 283209294270273505, Int.negSucc 458660077227634702, Int.ofNat 511798358154166110, Int.negSucc 426376824969329383, Int.ofNat 258917515244850172,
    Int.negSucc 96465711801208253, Int.negSucc 2225831696367807, Int.ofNat 32464165074520478, Int.negSucc 24646623829424982, Int.ofNat 9849319375302540, Int.negSucc 1692653431933619, Int.negSucc 288612413453150, Int.ofNat 153587317155798,
    Int.ofNat 17993438338803, Int.negSucc 10132072659798, Int.negSucc 4364886329342, Int.ofNat 7098458749, Int.ofNat 1055022503851, Int.ofNat 333089039830, Int.negSucc 148213602517, Int.negSucc 304931152217,
    Int.negSucc 176290378061, Int.negSucc 33163986131, Int.negSucc 40069548192, Int.ofNat 87637370244, Int.ofNat 83408289707, Int.ofNat 87575695439, Int.ofNat 154577319492, Int.negSucc 8911565063,
    Int.negSucc 75455755108, Int.negSucc 88656374959, Int.negSucc 180564342326, Int.negSucc 2601542392, Int.ofNat 162059401092, Int.ofNat 71809240395, Int.ofNat 54014748426, Int.negSucc 5803732395,
    Int.negSucc 175018232406, Int.negSucc 82010015097, Int.ofNat 142222163722, Int.ofNat 101739360694, Int.negSucc 62387137361, Int.negSucc 71169248537, Int.ofNat 11506336800, Int.ofNat 35521295462,
    Int.ofNat 4428148580, Int.negSucc 13801005799, Int.negSucc 3942422854, Int.ofNat 4119086082, Int.ofNat 103973386, Int.negSucc 886551311, Int.ofNat 2362644417, Int.ofNat 1095070644,
    Int.negSucc 2111179487, Int.negSucc 2364680171, Int.negSucc 571068008, Int.ofNat 1153344184, Int.ofNat 1527342937, Int.ofNat 821058487, Int.ofNat 82774074, Int.negSucc 278256847,
    Int.negSucc 313776814, Int.negSucc 210349075, Int.negSucc 108541180, Int.negSucc 45305856, Int.negSucc 15861021, Int.negSucc 4682491, Int.negSucc 1143006, Int.negSucc 223795,
    Int.negSucc 28137, Int.ofNat 394, Int.ofNat 1700, Int.ofNat 614, Int.ofNat 151, Int.ofNat 25, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 268189556202185421, Int.negSucc 552084594033993190, Int.ofNat 584597900756558884, Int.negSucc 596329007136437968, Int.ofNat 546861525192015102, Int.negSucc 421911242777418879, Int.ofNat 250269344456500855, Int.negSucc 89280419953898781,
    Int.negSucc 13080401737593360, Int.ofNat 46988013309662112, Int.negSucc 37197070236791313, Int.ofNat 16443302246491897, Int.negSucc 3264626302824046, Int.negSucc 629759059172998, Int.ofNat 460833937729807, Int.ofNat 20665072506295,
    Int.negSucc 58845102817667, Int.negSucc 3943135994046, Int.ofNat 8116432731091, Int.ofNat 2189002753298, Int.negSucc 921737009218, Int.negSucc 871087527954, Int.negSucc 106856584756, Int.ofNat 42676664109,
    Int.negSucc 4683641053, Int.negSucc 73680270794, Int.negSucc 106615757930, Int.ofNat 81332554107, Int.ofNat 109235124717, Int.ofNat 142973503342, Int.ofNat 132048450055, Int.negSucc 61080212198,
    Int.negSucc 95844166363, Int.negSucc 111206997567, Int.negSucc 129847149103, Int.ofNat 42468935674, Int.ofNat 135013179184, Int.ofNat 73601146129, Int.ofNat 43895901211, Int.negSucc 40140602240,
    Int.negSucc 155711177077, Int.negSucc 59759449964, Int.ofNat 137329747702, Int.ofNat 103648539873, Int.negSucc 72907154879, Int.negSucc 82824494166, Int.ofNat 27159482955, Int.ofNat 43571182274,
    Int.negSucc 7891633611, Int.negSucc 15475304747, Int.ofNat 2325548820, Int.ofNat 2504695448, Int.negSucc 1495733264, Int.ofNat 847504342, Int.ofNat 2075809976, Int.ofNat 373999439,
    Int.negSucc 1952360075, Int.negSucc 2376954801, Int.negSucc 347647807, Int.ofNat 1367728447, Int.ofNat 1451599161, Int.ofNat 730154737, Int.ofNat 12572267, Int.negSucc 306987614,
    Int.negSucc 305066302, Int.negSucc 197875428, Int.negSucc 97861169, Int.negSucc 39704985, Int.negSucc 13505349, Int.negSucc 3825757, Int.negSucc 906564, Int.negSucc 161635,
    Int.negSucc 17719, Int.ofNat 1987, Int.ofNat 1607, Int.ofNat 537, Int.ofNat 118, Int.ofNat 18, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 273593708868820270, Int.ofNat 535037372921644382, Int.negSucc 494268046068473226, Int.ofNat 416528232629737454, Int.negSucc 301053442662900912, Int.ofNat 165171085667514864, Int.negSucc 42205669898200146, Int.negSucc 36246415199093716,
    Int.ofNat 60415945057371347, Int.negSucc 46529600292400810, Int.ofNat 21680430610001656, Int.negSucc 4634742086788068, Int.negSucc 1122446862304763, Int.ofNat 955058493346096, Int.negSucc 9333769747117, Int.negSucc 165935614968746,
    Int.ofNat 20659714416745, Int.ofNat 28746095858533, Int.negSucc 3622949997920, Int.negSucc 5421111451603, Int.negSucc 130656539220, Int.ofNat 1002681075520, Int.ofNat 293845970394, Int.negSucc 325194022153,
    Int.negSucc 269111609584, Int.negSucc 74383283860, Int.ofNat 31608347357, Int.ofNat 171596986268, Int.ofNat 103394222884, Int.ofNat 84165925398, Int.ofNat 88169558339, Int.negSucc 71136504564,
    Int.negSucc 86654778742, Int.negSucc 92498998855, Int.negSucc 143698002309, Int.ofNat 59028098922, Int.ofNat 175518251995, Int.ofNat 49633652227, Int.ofNat 24649623140, Int.negSucc 48063221492,
    Int.negSucc 182591849832, Int.negSucc 19272083066, Int.ofNat 182701092819, Int.ofNat 55570359818, Int.negSucc 104375288101, Int.negSucc 47518402049, Int.ofNat 37379349768, Int.ofNat 26012185738,
    Int.negSucc 6136170679, Int.negSucc 10660382693, Int.negSucc 1535887681, Int.ofNat 3257731753, Int.ofNat 297806059, Int.negSucc 467591827, Int.ofNat 2183179196, Int.ofNat 570719599,
    Int.negSucc 2599663268, Int.negSucc 2124432434, Int.ofNat 40389067, Int.ofNat 1409310318, Int.ofNat 1431381990, Int.ofNat 611941979, Int.negSucc 70170686, Int.negSucc 321548652,
    Int.negSucc 298470868, Int.negSucc 181712926, Int.negSucc 86908294, Int.negSucc 34121124, Int.negSucc 11108839, Int.negSucc 3069700, Int.negSucc 672441, Int.negSucc 114125,
    Int.negSucc 7704, Int.ofNat 2625, Int.ofNat 1531, Int.ofNat 433, Int.ofNat 91, Int.ofNat 11, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 121825782817964199, Int.negSucc 229072928208536008, Int.ofNat 186651923435271403, Int.negSucc 121824734514253514, Int.ofNat 46858265199207367, Int.ofNat 19633640614751256, Int.negSucc 59659465105383980, Int.ofNat 66174909769835494,
    Int.negSucc 47833004835909321, Int.ofNat 22511336692956202, Int.negSucc 4764760596634647, Int.negSucc 1693315925566151, Int.ofNat 1449082929462978, Int.negSucc 43015142716950, Int.negSucc 327554858692578, Int.ofNat 85021071392353,
    Int.ofNat 60028193047975, Int.negSucc 27022305934217, Int.negSucc 10780068624372, Int.ofNat 5833521617504, Int.ofNat 2572991811270, Int.negSucc 1007890468336, Int.negSucc 880575818483, Int.negSucc 170762632482,
    Int.ofNat 164306867218, Int.ofNat 67237530588, Int.negSucc 26528823841, Int.ofNat 90574852600, Int.ofNat 72512974550, Int.ofNat 146901731754, Int.ofNat 87097662745, Int.negSucc 119700712673,
    Int.negSucc 104520196484, Int.negSucc 134621928858, Int.negSucc 81530973193, Int.ofNat 141703906464, Int.ofNat 125602071892, Int.ofNat 31222865615, Int.ofNat 21034721290, Int.negSucc 97278877989,
    Int.negSucc 144143766130, Int.ofNat 32686758673, Int.ofNat 147577742187, Int.ofNat 37265554451, Int.negSucc 90595382613, Int.negSucc 54034582449, Int.ofNat 40851728187, Int.ofNat 36929660988,
    Int.negSucc 15572525787, Int.negSucc 15915099844, Int.ofNat 5857798857, Int.ofNat 3162135551, Int.negSucc 2732567635, Int.ofNat 1358949582, Int.ofNat 2396634207, Int.negSucc 644133653,
    Int.negSucc 2386274622, Int.negSucc 1882495979, Int.ofNat 227595742, Int.ofNat 1615065666, Int.ofNat 1316366085, Int.ofNat 479774613, Int.negSucc 133927096, Int.negSucc 343892802,
    Int.negSucc 282698960, Int.negSucc 165206510, Int.negSucc 75723246, Int.negSucc 28372693, Int.negSucc 9013420, Int.negSucc 2314046, Int.negSucc 493925, Int.negSucc 68166,
    Int.negSucc 2135, Int.ofNat 3266, Int.ofNat 1292, Int.ofNat 347, Int.ofNat 63, Int.ofNat 6, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 5524236888275967, Int.ofNat 4304345710809077, Int.ofNat 13875962104928038, Int.negSucc 37506862719986199, Int.ofNat 57771362051920309, Int.negSucc 66090359479213127, Int.ofNat 58679426673940293, Int.negSucc 39485736660850941,
    Int.ofNat 18104605310397889, Int.negSucc 3364112470698358, Int.negSucc 2092089787330365, Int.ofNat 1623714727307591, Int.ofNat 6495123358036, Int.negSucc 501042009636710, Int.ofNat 168161283423701, Int.ofNat 97770918035955,
    Int.negSucc 72737652103479, Int.negSucc 11012564777774, Int.ofNat 20093832736957, Int.ofNat 1022125808191, Int.negSucc 4839525974009, Int.negSucc 652053554121, Int.ofNat 980958756446, Int.ofNat 213113709595,
    Int.negSucc 225048009461, Int.negSucc 198643032453, Int.ofNat 47439501549, Int.ofNat 230301890014, Int.ofNat 136153623122, Int.ofNat 81547844485, Int.negSucc 20111361109, Int.negSucc 137446111975,
    Int.negSucc 89582406210, Int.negSucc 76281592795, Int.negSucc 54377298693, Int.ofNat 112894351840, Int.ofNat 145753733997, Int.ofNat 21400422824, Int.negSucc 16207428168, Int.negSucc 89574051019,
    Int.negSucc 148691563634, Int.ofNat 53849868872, Int.ofNat 189798992031, Int.negSucc 4599327454, Int.negSucc 132673435358, Int.negSucc 12904823312, Int.ofNat 61803326522, Int.ofNat 9914755286,
    Int.negSucc 18542575292, Int.negSucc 4127394888, Int.ofNat 2015659377, Int.ofNat 902621959, Int.ofNat 473753048, Int.ofNat 502449354, Int.ofNat 1590277263, Int.negSucc 237338001,
    Int.negSucc 2864261511, Int.negSucc 1651752391, Int.ofNat 737118354, Int.ofNat 1595603274, Int.ofNat 1219951605, Int.ofNat 355477967, Int.negSucc 218597526, Int.negSucc 345595274,
    Int.negSucc 267670132, Int.negSucc 146877663, Int.negSucc 64041186, Int.negSucc 23323371, Int.negSucc 6892436, Int.negSucc 1738490, Int.negSucc 320069, Int.negSucc 40211,
    Int.ofNat 3211, Int.ofNat 3049, Int.ofNat 1105, Int.ofNat 253, Int.ofNat 42, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 27454559545198527, Int.ofNat 55681343454968990, Int.negSucc 57023971066886695, Int.ofNat 56444899818889858, Int.negSucc 51216966160589442, Int.ofNat 40220593169548514, Int.negSucc 25332430312599288, Int.ofNat 10955934798549195,
    Int.negSucc 1403492126037031, Int.negSucc 1973550448492980, Int.ofNat 1287282539582757, Int.ofNat 177321723967778, Int.negSucc 606428202181815, Int.ofNat 208107067904169, Int.ofNat 142445102482153, Int.negSucc 129075837908870,
    Int.negSucc 4988131047062, Int.ofNat 42073218596338, Int.negSucc 7551892851761, Int.negSucc 10641455583665, Int.ofNat 2772938617635, Int.ofNat 2605445361228, Int.negSucc 675940750587, Int.negSucc 936429542484,
    Int.negSucc 3624900234, Int.ofNat 256856508482, Int.ofNat 181088376281, Int.ofNat 111266303090, Int.negSucc 9194061414, Int.ofNat 84499194975, Int.ofNat 11613719586, Int.negSucc 144336336829,
    Int.negSucc 81407363157, Int.negSucc 130004224899, Int.negSucc 17247393471, Int.ofNat 221352907142, Int.ofNat 91637937508, Int.negSucc 25710624282, Int.negSucc 9889427296, Int.negSucc 142282885264,
    Int.negSucc 98939869196, Int.ofNat 138042667876, Int.ofNat 123478614535, Int.negSucc 55445521161, Int.negSucc 85501162973, Int.negSucc 3255516465, Int.ofNat 42651598307, Int.ofNat 18798596476,
    Int.negSucc 17978528686, Int.negSucc 12620326484, Int.ofNat 7429503258, Int.ofNat 3439824811, Int.negSucc 3355324308, Int.ofNat 1630546764, Int.ofNat 2440497844, Int.negSucc 1758586822,
    Int.negSucc 2671158705, Int.negSucc 1075234937, Int.ofNat 861749905, Int.ofNat 1719697044, Int.ofNat 1069887477, Int.ofNat 191909599, Int.negSucc 265349067, Int.negSucc 353586856,
    Int.negSucc 245215448, Int.negSucc 127473566, Int.negSucc 53521506, Int.negSucc 18125191, Int.negSucc 5271148, Int.negSucc 1172275, Int.negSucc 210061, Int.negSucc 13621,
    Int.ofNat 4681, Int.ofNat 2938, Int.ofNat 832, Int.ofNat 180, Int.ofNat 24, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 18412192749927698, Int.negSucc 35889058927271186, Int.ofNat 32935104785158181, Int.negSucc 27727341018104065, Int.ofNat 20456904051148365, Int.negSucc 12202869491193986, Int.ofNat 4843330849154531, Int.negSucc 169318887721050,
    Int.negSucc 1284273320338406, Int.ofNat 621574586713740, Int.ofNat 353698035703837, Int.negSucc 558515319238300, Int.ofNat 150228814063009, Int.ofNat 191109166358929, Int.negSucc 168525711821260, Int.negSucc 2395743343354,
    Int.ofNat 67245451999175, Int.negSucc 22151991191917, Int.negSucc 16780112039788, Int.ofNat 10669771154147, Int.ofNat 3312559231780, Int.negSucc 3515816960833, Int.negSucc 1045013072862, Int.ofNat 811230510029,
    Int.ofNat 450245447615, Int.negSucc 164928070653, Int.negSucc 57095726587, Int.ofNat 147088262100, Int.ofNat 146038015714, Int.ofNat 94722591864, Int.negSucc 131715116828, Int.negSucc 179471025061,
    Int.negSucc 85399637099, Int.negSucc 41944879836, Int.ofNat 87219569806, Int.ofNat 139697808114, Int.ofNat 55681127848, Int.negSucc 8232462712, Int.negSucc 60355144477, Int.negSucc 113904189302,
    Int.negSucc 56339938998, Int.ofNat 115256273927, Int.ofNat 134093933823, Int.negSucc 62421125944, Int.negSucc 123238118378, Int.ofNat 23724622672, Int.ofNat 72172433484, Int.negSucc 8818578028,
    Int.negSucc 28518417672, Int.ofNat 4452383355, Int.ofNat 6047401044, Int.negSucc 2668176232, Int.ofNat 524744503, Int.ofNat 1993555503, Int.ofNat 517051937, Int.negSucc 1314941527,
    Int.negSucc 2686370854, Int.negSucc 896278361, Int.ofNat 1393480743, Int.ofNat 1630380233, Int.ofNat 882590168, Int.ofNat 77484750, Int.negSucc 334736136, Int.negSucc 339995316,
    Int.negSucc 221536772, Int.negSucc 108862398, Int.negSucc 42455435, Int.negSucc 14106078, Int.negSucc 3652729, Int.negSucc 805606, Int.negSucc 105330, Int.negSucc 2327,
    Int.ofNat 6223, Int.ofNat 2322, Int.ofNat 628, Int.ofNat 114, Int.ofNat 11, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 6404542072479734, Int.ofNat 12157313654715334, Int.negSucc 10288891244838225, Int.ofNat 7502394072147657, Int.negSucc 4358659881928733, Int.ofNat 1615269610724241, Int.ofNat 58225278870176, Int.negSucc 470026446530265,
    Int.ofNat 74083898701233, Int.ofNat 358414308325047, Int.negSucc 347593535426596, Int.ofNat 16227477260279, Int.ofNat 217654058046139, Int.negSucc 160570125960426, Int.negSucc 17208510507936, Int.ofNat 88915400467504,
    Int.negSucc 35130925128839, Int.negSucc 22737272768392, Int.ofNat 21530404426702, Int.ofNat 2094480475972, Int.negSucc 8070197107453, Int.ofNat 385868911355, Int.ofNat 2368358952285, Int.negSucc 208604255465,
    Int.negSucc 692374444756, Int.ofNat 7399214889, Int.ofNat 398437547749, Int.ofNat 222762037751, Int.negSucc 58603109396, Int.negSucc 63730849513, Int.negSucc 105413545881, Int.negSucc 115908868807,
    Int.negSucc 15750209720, Int.negSucc 62546763923, Int.ofNat 45300617550, Int.ofNat 218365089221, Int.ofNat 37718420337, Int.negSucc 76047264761, Int.negSucc 44266527582, Int.negSucc 143808573150,
    Int.negSucc 21258654178, Int.ofNat 211405284702, Int.ofNat 60445118778, Int.negSucc 145710655535, Int.negSucc 51334973463, Int.ofNat 59425957845, Int.ofNat 27423824926, Int.negSucc 10083480661,
    Int.negSucc 11710241614, Int.negSucc 4396356480, Int.ofNat 5116030025, Int.ofNat 2848705770, Int.negSucc 2479111157, Int.ofNat 1449525093, Int.ofNat 1841555419, Int.negSucc 2669914578,
    Int.negSucc 2590474896, Int.negSucc 13293576, Int.ofNat 1437095493, Int.ofNat 1597365718, Int.ofNat 713467555, Int.negSucc 92109201, Int.negSucc 355793657, Int.negSucc 328399609,
    Int.negSucc 194780789, Int.negSucc 88772717, Int.negSucc 33690208, Int.negSucc 10013457, Int.negSucc 2585236, Int.negSucc 453795, Int.negSucc 54043, Int.ofNat 8356,
    Int.ofNat 5397, Int.ofNat 1882, Int.ofNat 415, Int.ofNat 67, Int.ofNat 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
]
]

private def c2_LL_5_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 1410590548027227, Int.negSucc 2602592016141434, Int.ofNat 2011834712154584, Int.negSucc 1229137849887111, Int.ofNat 504632389251747, Int.negSucc 58803742997170, Int.negSucc 35421254135588, Int.negSucc 86945683514628,
    Int.ofNat 180234060590488, Int.negSucc 94080316492742, Int.negSucc 93041696728088, Int.ofNat 184293619672198, Int.negSucc 97490391062222, Int.negSucc 48029788496532, Int.ofNat 96571086648628, Int.negSucc 35169215337647,
    Int.negSucc 30316378531901, Int.ofNat 31731967254115, Int.negSucc 85133628880, Int.negSucc 13245370064233, Int.ofNat 3568173430436, Int.ofNat 3959400298347, Int.negSucc 1964765209730, Int.negSucc 1200654498139,
    Int.ofNat 754244741170, Int.ofNat 518831487557, Int.ofNat 14094236237, Int.negSucc 137441245316, Int.ofNat 7424209793, Int.ofNat 92616163705, Int.negSucc 161333362320, Int.negSucc 142198021631,
    Int.negSucc 68505741597, Int.negSucc 11800433960, Int.ofNat 226316988011, Int.ofNat 127505200296, Int.negSucc 74668554549, Int.negSucc 34118273773, Int.negSucc 90659975240, Int.negSucc 101600972039,
    Int.ofNat 82541539675, Int.ofNat 134159528175, Int.ofNat 6087876196, Int.negSucc 91546646326, Int.negSucc 57357022750, Int.ofNat 45498213883, Int.ofNat 54026019360, Int.negSucc 21109397267,
    Int.negSucc 29296777976, Int.ofNat 10893229465, Int.ofNat 8827948706, Int.negSucc 5867582563, Int.ofNat 383447155, Int.ofNat 3477042492, Int.negSucc 901070380, Int.negSucc 2450104341,
    Int.negSucc 1910830428, Int.ofNat 102818821, Int.ofNat 1828774990, Int.ofNat 1443904365, Int.ofNat 452022758, Int.negSucc 178388601, Int.negSucc 392805858, Int.negSucc 300931806,
    Int.negSucc 165115835, Int.negSucc 72093913, Int.negSucc 24529456, Int.negSucc 7260876, Int.negSucc 1546572, Int.negSucc 268791, Int.negSucc 6532, Int.ofNat 9514,
    Int.ofNat 4908, Int.ofNat 1290, Int.ofNat 265, Int.ofNat 33, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 220509641952904, Int.ofNat 394658818985207, Int.negSucc 275697836646623, Int.ofNat 137790767725586, Int.negSucc 37403880731823, Int.ofNat 2299925247428, Int.negSucc 8448916233017, Int.ofNat 3051924688759,
    Int.ofNat 44186743690644, Int.negSucc 98061005380184, Int.ofNat 93320324995056, Int.negSucc 14050688474034, Int.negSucc 70015435491820, Int.ofNat 79412610535604, Int.negSucc 17203372285535, Int.negSucc 38844508388980,
    Int.ofNat 35817322824575, Int.ofNat 272285087277, Int.negSucc 18329584483694, Int.ofNat 7467400564364, Int.ofNat 5102215406851, Int.negSucc 4609356540516, Int.negSucc 1077505087017, Int.ofNat 1949928648648,
    Int.ofNat 347597525931, Int.negSucc 568807970873, Int.ofNat 14110779586, Int.ofNat 266107854443, Int.ofNat 76441965513, Int.negSucc 183149415721, Int.negSucc 233206414417, Int.negSucc 61783283253,
    Int.ofNat 59975534114, Int.ofNat 85087517021, Int.ofNat 91525603064, Int.ofNat 81331840339, Int.negSucc 22747786568, Int.negSucc 88530194852, Int.negSucc 69116017555, Int.negSucc 72354457561,
    Int.ofNat 64382929987, Int.ofNat 188700580266, Int.negSucc 21944731448, Int.negSucc 178061520582, Int.ofNat 1003822064, Int.ofNat 104233142042, Int.negSucc 200663745, Int.negSucc 39587650492,
    Int.ofNat 2061126876, Int.ofNat 7197249584, Int.negSucc 1334576294, Int.ofNat 1148337534, Int.ofNat 340457276, Int.ofNat 695331198, Int.ofNat 325721227, Int.negSucc 2975012586,
    Int.negSucc 1926865540, Int.ofNat 1092157970, Int.ofNat 1783657873, Int.ofNat 1215441940, Int.ofNat 290174476, Int.negSucc 317084103, Int.negSucc 384680391, Int.negSucc 270242316,
    Int.negSucc 137998278, Int.negSucc 54076024, Int.negSucc 18210258, Int.negSucc 4527635, Int.negSucc 975206, Int.negSucc 97605, Int.ofNat 7178, Int.ofNat 10974,
    Int.ofNat 3511, Int.ofNat 878, Int.ofNat 146, Int.ofNat 10, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 5816254123880, Int.negSucc 4346888244005, Int.negSucc 12264910466187, Int.ofNat 29217575509571, Int.negSucc 37579502259593, Int.ofNat 38242884513332, Int.negSucc 36845912002050, Int.ofNat 37443316625929,
    Int.negSucc 30750313888007, Int.ofNat 5202564290350, Int.ofNat 34823917528740, Int.negSucc 58771314936741, Int.ofNat 39969790779283, Int.ofNat 9028959882506, Int.negSucc 41699733235147, Int.ofNat 29328062470441,
    Int.ofNat 5461624855250, Int.negSucc 21934982248822, Int.ofNat 9488856326646, Int.ofNat 6464446895773, Int.negSucc 7569742706325, Int.negSucc 294376558929, Int.ofNat 3329567532193, Int.negSucc 470622345878,
    Int.negSucc 1100100953098, Int.ofNat 410837912992, Int.ofNat 597820768345, Int.negSucc 142938508303, Int.negSucc 293184069675, Int.negSucc 67449215618, Int.negSucc 78127906971, Int.ofNat 18827663279,
    Int.negSucc 492791056, Int.negSucc 8215254747, Int.ofNat 239562071132, Int.ofNat 76775473413, Int.negSucc 166476479434, Int.negSucc 50675869847, Int.negSucc 84786201129, Int.negSucc 44824221486,
    Int.ofNat 202784910112, Int.ofNat 90993431195, Int.negSucc 149315379119, Int.negSucc 71721351534, Int.ofNat 52508200594, Int.ofNat 37336916065, Int.ofNat 3652933404, Int.negSucc 17331391880,
    Int.negSucc 15522988084, Int.ofNat 9723056933, Int.ofNat 8072703080, Int.negSucc 6059702933, Int.ofNat 102633756, Int.ofNat 3862688993, Int.negSucc 2255113792, Int.negSucc 3157605652,
    Int.negSucc 583316258, Int.ofNat 1153218199, Int.ofNat 1867305621, Int.ofNat 1020167386, Int.ofNat 9984782, Int.negSucc 360295944, Int.negSucc 379967447, Int.negSucc 234396585,
    Int.negSucc 107467695, Int.negSucc 41175529, Int.negSucc 11761426, Int.negSucc 2970964, Int.negSucc 441576, Int.negSucc 33916, Int.ofNat 19803, Int.ofNat 8384,
    Int.ofNat 2556, Int.ofNat 510, Int.ofNat 68, Int.ofNat 0, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 6310755204127, Int.negSucc 12494108330277, Int.ofNat 12319781556160, Int.negSucc 9989307483738, Int.ofNat 5714858634753, Int.ofNat 696827111766, Int.negSucc 7550891499786, Int.ofNat 15518199254687,
    Int.negSucc 23626528765745, Int.ofNat 28439191368812, Int.negSucc 21679152743408, Int.ofNat 323284677656, Int.ofNat 24492549810001, Int.negSucc 32009825918327, Int.ofNat 13465236625196, Int.ofNat 12951342168221,
    Int.negSucc 21718752690444, Int.ofNat 7478462885756, Int.ofNat 8469258970817, Int.negSucc 9568973415523, Int.ofNat 157843577739, Int.ofNat 4797342537236, Int.negSucc 1753660871004, Int.negSucc 1448019130279,
    Int.ofNat 1220608178792, Int.ofNat 616174594328, Int.negSucc 460504167889, Int.negSucc 318461288035, Int.ofNat 171556682066, Int.negSucc 53025656657, Int.negSucc 197041242480, Int.negSucc 23906439813,
    Int.ofNat 49341251132, Int.ofNat 235012746439, Int.ofNat 124007961358, Int.negSucc 140598624059, Int.negSucc 73700086267, Int.negSucc 50074663859, Int.negSucc 65253130731, Int.ofNat 65736337380,
    Int.ofNat 113074959705, Int.ofNat 35009407041, Int.negSucc 79869440071, Int.negSucc 100169957915, Int.ofNat 40884546138, Int.ofNat 91338398758, Int.negSucc 22432589344, Int.negSucc 50347652865,
    Int.ofNat 14591356332, Int.ofNat 16407970714, Int.negSucc 8512431274, Int.negSucc 1103282879, Int.ofNat 4107373468, Int.negSucc 539994174, Int.negSucc 1877848301, Int.negSucc 2345279186,
    Int.negSucc 629730030, Int.ofNat 1900182984, Int.ofNat 1735551002, Int.ofNat 636046202, Int.negSucc 113607880, Int.negSucc 433648403, Int.negSucc 346848538, Int.negSucc 191945646,
    Int.negSucc 84242344, Int.negSucc 27532448, Int.negSucc 7968272, Int.negSucc 1491607, Int.negSucc 217197, Int.ofNat 22365, Int.ofNat 17142, Int.ofNat 6663,
    Int.ofNat 1542, Int.ofNat 273, Int.ofNat 24, Int.negSucc 6, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4763153270901, Int.negSucc 9484656107540, Int.ofNat 10063421701827, Int.negSucc 10484522253123, Int.ofNat 11089994617339, Int.negSucc 10722811013519, Int.ofNat 9395194726813, Int.negSucc 6149754708634,
    Int.ofNat 853840140588, Int.ofNat 6892306933740, Int.negSucc 15164012801161, Int.ofNat 18755975214058, Int.negSucc 12376322855245, Int.negSucc 3312309197514, Int.ofNat 16510808263109, Int.negSucc 15930234671830,
    Int.ofNat 1689616252972, Int.ofNat 10401379260873, Int.negSucc 9429899937169, Int.negSucc 510994462342, Int.ofNat 5995945139046, Int.negSucc 2698304918589, Int.negSucc 1808068126021, Int.ofNat 2239543552439,
    Int.ofNat 371417514582, Int.negSucc 964447758972, Int.negSucc 8599546074, Int.ofNat 348820810203, Int.negSucc 152869121828, Int.negSucc 325711034165, Int.negSucc 45990036302, Int.ofNat 182481363156,
    Int.ofNat 157599433131, Int.ofNat 10776693463, Int.ofNat 28627211918, Int.negSucc 11488813963, Int.negSucc 125418447275, Int.negSucc 47032107816, Int.negSucc 25078086718, Int.ofNat 33886796388,
    Int.ofNat 196451917615, Int.ofNat 4572582165, Int.negSucc 221622542056, Int.negSucc 13657551891, Int.ofNat 141812878399, Int.ofNat 3634275973, Int.negSucc 55921277247, Int.ofNat 2247509391,
    Int.ofNat 9343409574, Int.negSucc 731521387, Int.ofNat 2879918266, Int.negSucc 1515829258, Int.negSucc 203774035, Int.ofNat 2083181464, Int.negSucc 2930261101, Int.negSucc 2816740442,
    Int.ofNat 944427676, Int.ofNat 1906003582, Int.ofNat 1440505604, Int.ofNat 437569362, Int.negSucc 333929006, Int.negSucc 428879201, Int.negSucc 305309877, Int.negSucc 155794530,
    Int.negSucc 58520161, Int.negSucc 19219289, Int.negSucc 4271678, Int.negSucc 821038, Int.negSucc 20037, Int.ofNat 27710, Int.ofNat 15625, Int.ofNat 4172,
    Int.ofNat 891, Int.ofNat 120, Int.negSucc 2, Int.negSucc 6, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 722690167322, Int.negSucc 1508041443941, Int.ofNat 2036062478378, Int.negSucc 2730736840904, Int.ofNat 3881951445516, Int.negSucc 5212337385935, Int.ofNat 6677815267207, Int.negSucc 7850146139030,
    Int.ofNat 8076961273672, Int.negSucc 6730789427319, Int.ofNat 2613848931084, Int.ofNat 3671643147366, Int.negSucc 10280500169701, Int.ofNat 11726682866232, Int.negSucc 5864976973256, Int.negSucc 4760816682468,
    Int.ofNat 10456510005736, Int.negSucc 6629994511601, Int.negSucc 2390523743731, Int.ofNat 6582113707074, Int.negSucc 2774835889208, Int.negSucc 2241174752810, Int.ofNat 2987534236134, Int.ofNat 159468943097,
    Int.negSucc 1506257392917, Int.ofNat 461845045731, Int.ofNat 559577456921, Int.negSucc 501056376602, Int.negSucc 304019957455, Int.ofNat 53846443068, Int.ofNat 144027095082, Int.ofNat 93416110089,
    Int.negSucc 75790120273, Int.ofNat 174674863034, Int.ofNat 122337516897, Int.negSucc 246440156692, Int.negSucc 90229726407, Int.ofNat 7340838199, Int.negSucc 25385060652, Int.ofNat 188615978963,
    Int.ofNat 90190871083, Int.negSucc 177412740247, Int.negSucc 74611357715, Int.ofNat 69806139683, Int.ofNat 38177113908, Int.ofNat 7438245354, Int.negSucc 18933835812, Int.negSucc 26586353171,
    Int.ofNat 13454991551, Int.ofNat 15605375681, Int.negSucc 9953107061, Int.negSucc 2462863475, Int.ofNat 6062212450, Int.negSucc 1873509669, Int.negSucc 3709987850, Int.negSucc 798242701,
    Int.ofNat 978167885, Int.ofNat 2077094006, Int.ofNat 1238358248, Int.ofNat 22915636, Int.negSucc 393859470, Int.negSucc 424037770, Int.negSucc 258837919, Int.negSucc 113254122,
    Int.negSucc 42134915, Int.negSucc 10840204, Int.negSucc 2501984, Int.negSucc 226550, Int.ofNat 24133, Int.ofNat 32724, Int.ofNat 10220, Int.ofNat 2562,
    Int.ofNat 428, Int.ofNat 31, Int.negSucc 8, Int.negSucc 7, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1392528853316, Int.ofNat 2729472208703, Int.negSucc 2601236970014, Int.ofNat 2295054661294, Int.negSucc 1857772802972, Int.ofNat 1047914715629, Int.negSucc 24132502731, Int.negSucc 1567770028638,
    Int.ofNat 3203477459016, Int.negSucc 5107454206817, Int.ofNat 5969306921260, Int.negSucc 5565980641548, Int.ofNat 2222849624051, Int.ofNat 2643259061813, Int.negSucc 7192233430108, Int.ofNat 6946595201874,
    Int.negSucc 1786974413179, Int.negSucc 4543430994767, Int.ofNat 6059398336811, Int.negSucc 1681229519275, Int.negSucc 2854937633311, Int.ofNat 3316207167706, Int.ofNat 115885960454, Int.negSucc 1865909245620,
    Int.ofNat 838968058837, Int.ofNat 719003491382, Int.negSucc 883747650769, Int.negSucc 273779103290, Int.ofNat 300984553043, Int.negSucc 22661141448, Int.negSucc 36185433079, Int.ofNat 33940141685,
    Int.ofNat 236646549557, Int.ofNat 128942934890, Int.negSucc 254631022299, Int.negSucc 122885763541, Int.ofNat 27440617986, Int.negSucc 14365191033, Int.ofNat 80462061009, Int.ofNat 84128708152,
    Int.ofNat 4095958914, Int.negSucc 65177557554, Int.negSucc 105631986046, Int.ofNat 34659824101, Int.ofNat 120803289134, Int.negSucc 23874233980, Int.negSucc 76265459751, Int.ofNat 20030534198,
    Int.ofNat 28638450395, Int.negSucc 12944936646, Int.negSucc 3927468166, Int.ofNat 5603493995, Int.negSucc 594247872, Int.negSucc 1617107961, Int.negSucc 2384096422, Int.negSucc 1149985783,
    Int.ofNat 2068485905, Int.ofNat 1994876220, Int.ofNat 677488457, Int.negSucc 129351723, Int.negSucc 491935711, Int.negSucc 380879382, Int.negSucc 199355189, Int.negSucc 84383345,
    Int.negSucc 24877032, Int.negSucc 6640062, Int.negSucc 903615, Int.negSucc 50933, Int.ofNat 59664, Int.ofNat 22735, Int.ofNat 6679, Int.ofNat 1295,
    Int.ofNat 163, Int.negSucc 2, Int.negSucc 13, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1206966017068, Int.ofNat 2319350056703, Int.negSucc 2522034614604, Int.ofNat 2495504639580, Int.negSucc 2749338546902, Int.ofNat 2635137552794, Int.negSucc 2722344866591, Int.ofNat 2170433359470,
    Int.negSucc 1650876277742, Int.ofNat 196952910999, Int.ofNat 1230783558152, Int.negSucc 3284173710801, Int.ofNat 4279769647221, Int.negSucc 4093227417464, Int.ofNat 1354260451917, Int.ofNat 2412399908440,
    Int.negSucc 4920284272201, Int.ofNat 3816339171122, Int.ofNat 457555666166, Int.negSucc 3443228616117, Int.ofNat 2999810613296, Int.ofNat 486043882964, Int.negSucc 2171683649812, Int.ofNat 1080358944712,
    Int.ofNat 755380187983, Int.negSucc 1153836777593, Int.negSucc 184198597005, Int.ofNat 491058070230, Int.negSucc 155239006764, Int.negSucc 207616161029, Int.ofNat 203996586942, Int.ofNat 302563502318,
    Int.negSucc 35767258493, Int.negSucc 165819602916, Int.negSucc 12473674133, Int.negSucc 71148839671, Int.negSucc 32766762072, Int.ofNat 42684367487, Int.ofNat 24097488895, Int.ofNat 152607356598,
    Int.ofNat 13681367397, Int.negSucc 249608632481, Int.negSucc 18205785709, Int.ofNat 195065060473, Int.ofNat 240311753, Int.negSucc 91159916218, Int.ofNat 8569427074, Int.ofNat 20749057779,
    Int.negSucc 4060908695, Int.ofNat 2978421569, Int.negSucc 1840738195, Int.negSucc 1798452278, Int.ofNat 3485633039, Int.negSucc 2637569727, Int.negSucc 3658946058, Int.ofNat 1101775515,
    Int.ofNat 2172655375, Int.ofNat 1518236559, Int.ofNat 450671772, Int.negSucc 419334637, Int.negSucc 481256171, Int.negSucc 317450983, Int.negSucc 154549352, Int.negSucc 52172328,
    Int.negSucc 15834703, Int.negSucc 2741783, Int.negSucc 357576, Int.ofNat 88087, Int.ofNat 45606, Int.ofNat 16004, Int.ofNat 3504, Int.ofNat 570,
    Int.ofNat 38, Int.negSucc 20, Int.negSucc 8, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_5_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 172221720076, Int.ofNat 167854245845, Int.negSucc 490669130290, Int.ofNat 454630891711, Int.negSucc 936170046015, Int.ofNat 1031298703407, Int.negSucc 1637685747167, Int.ofNat 1768086948443,
    Int.negSucc 2280797302700, Int.ofNat 2102831762486, Int.negSucc 1965237111064, Int.ofNat 889841934460, Int.ofNat 410641874686, Int.negSucc 2146751025615, Int.ofNat 3196037342074, Int.negSucc 2698530323924,
    Int.ofNat 615069375687, Int.ofNat 2295058044308, Int.negSucc 3128869734667, Int.ofNat 1702695085943, Int.ofNat 1332851384413, Int.negSucc 2350467032139, Int.ofNat 976881882860, Int.ofNat 927733629857,
    Int.negSucc 1395066599489, Int.negSucc 14391514952, Int.ofNat 576530013141, Int.negSucc 318693311387, Int.negSucc 258321553061, Int.ofNat 291942308869, Int.ofNat 351609703932, Int.negSucc 176009207159,
    Int.negSucc 92318058108, Int.ofNat 173747007375, Int.negSucc 208534665068, Int.negSucc 142849356691, Int.ofNat 109170125720, Int.ofNat 17269450671, Int.ofNat 154835396239, Int.ofNat 72607200775,
    Int.negSucc 239109920342, Int.negSucc 67849434070, Int.ofNat 141980385891, Int.ofNat 30281068844, Int.negSucc 25319332809, Int.negSucc 12799293716, Int.negSucc 25337950730, Int.ofNat 13117549941,
    Int.ofNat 22842264041, Int.negSucc 13187374326, Int.negSucc 6542395610, Int.ofNat 8818112911, Int.negSucc 1320965767, Int.negSucc 4797514279, Int.negSucc 591548370, Int.ofNat 1194771695,
    Int.ofNat 2231804971, Int.ofNat 1316215195, Int.negSucc 105695680, Int.negSucc 482426503, Int.negSucc 451820229, Int.negSucc 258201339, Int.negSucc 100529167, Int.negSucc 34462078,
    Int.negSucc 7131275, Int.negSucc 1278595, Int.ofNat 77561, Int.ofNat 80775, Int.ofNat 35500, Int.ofNat 8685, Int.ofNat 1671, Int.ofNat 188,
    Int.negSucc 22, Int.negSucc 16, Int.negSucc 8, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 469243654558, Int.negSucc 1152931004177, Int.ofNat 889806030650, Int.negSucc 1043474725404, Int.ofNat 701213541915, Int.negSucc 737052747365, Int.ofNat 257244023304, Int.negSucc 94777893850,
    Int.negSucc 547595205435, Int.ofNat 907280406204, Int.negSucc 1525625547548, Int.ofNat 1757700858944, Int.negSucc 1717523065788, Int.ofNat 1102450699811, Int.ofNat 203798159177, Int.negSucc 1446753438444,
    Int.ofNat 2410570250484, Int.negSucc 1568385110001, Int.negSucc 49707666711, Int.ofNat 1987196084657, Int.negSucc 1932231303043, Int.ofNat 311188971991, Int.ofNat 1286863514527, Int.negSucc 1491688610211,
    Int.negSucc 39978258312, Int.ofNat 724325510583, Int.negSucc 545240040100, Int.negSucc 213441727960, Int.ofNat 400319150008, Int.ofNat 276106750252, Int.negSucc 199626393638, Int.negSucc 15648395630,
    Int.ofNat 244431006928, Int.negSucc 283137503222, Int.negSucc 230103922844, Int.ofNat 162991091623, Int.ofNat 66262084126, Int.ofNat 75715814546, Int.ofNat 49770193483, Int.negSucc 94275945960,
    Int.negSucc 52116944117, Int.negSucc 31674797733, Int.ofNat 25517171348, Int.ofNat 111614075652, Int.negSucc 21227033375, Int.negSucc 98173187837, Int.ofNat 25248842388, Int.ofNat 47377743789,
    Int.negSucc 20110078661, Int.negSucc 10774502797, Int.ofNat 9675108373, Int.negSucc 155896425, Int.negSucc 2688634904, Int.negSucc 2078772942, Int.negSucc 1153850688, Int.ofNat 2373001038,
    Int.ofNat 2227161853, Int.ofNat 507052751, Int.negSucc 276361481, Int.negSucc 560421357, Int.negSucc 390587161, Int.negSucc 178328590, Int.negSucc 69026793, Int.negSucc 16590903,
    Int.negSucc 3626412, Int.negSucc 92209, Int.ofNat 119449, Int.ofNat 73072, Int.ofNat 19945, Int.ofNat 4373, Int.ofNat 628, Int.ofNat 6,
    Int.negSucc 27, Int.negSucc 16, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 387865659464, Int.negSucc 988768806613, Int.ofNat 818353275949, Int.negSucc 1056364999567, Int.ofNat 920860639670, Int.negSucc 1132124718501, Int.ofNat 990271334141, Int.negSucc 1069185473167,
    Int.ofNat 835002440546, Int.negSucc 626485120198, Int.ofNat 212388567300, Int.ofNat 362138382720, Int.negSucc 831910597237, Int.ofNat 1428220672415, Int.negSucc 1294231183455, Int.ofNat 1028210432767,
    Int.ofNat 264846666059, Int.negSucc 1148325050172, Int.ofNat 1757324877027, Int.negSucc 902783762502, Int.negSucc 575052381508, Int.ofNat 1420062484600, Int.negSucc 1185129004721, Int.negSucc 372075388605,
    Int.ofNat 898103880557, Int.negSucc 604157172567, Int.negSucc 269385833000, Int.ofNat 585175113476, Int.ofNat 142294565145, Int.negSucc 245924230823, Int.ofNat 143615395792, Int.ofNat 185272171041,
    Int.negSucc 338463944252, Int.negSucc 163810550929, Int.ofNat 136084615772, Int.ofNat 51945751139, Int.ofNat 49407261892, Int.ofNat 1035626996, Int.ofNat 46346441104, Int.ofNat 19239019770,
    Int.negSucc 213383427515, Int.negSucc 22769511610, Int.ofNat 240698197288, Int.negSucc 4017780124, Int.negSucc 150336469262, Int.ofNat 21057190296, Int.ofNat 53208973660, Int.negSucc 15025753249,
    Int.negSucc 5212142438, Int.ofNat 2577135569, Int.negSucc 2414042736, Int.ofNat 3227234728, Int.negSucc 2130432722, Int.negSucc 4286858427, Int.ofNat 1599072944, Int.ofNat 2702518045,
    Int.ofNat 1360843940, Int.ofNat 242238974, Int.negSucc 570439768, Int.negSucc 526606432, Int.negSucc 290962728, Int.negSucc 127811208, Int.negSucc 35226196, Int.negSucc 8955226,
    Int.negSucc 711656, Int.ofNat 120994, Int.ofNat 139366, Int.ofNat 42737, Int.ofNat 10511, Int.ofNat 1759, Int.ofNat 134, Int.negSucc 35,
    Int.negSucc 30, Int.negSucc 7, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 40140505532, Int.negSucc 13865795359, Int.negSucc 18289635199, Int.negSucc 118652470515, Int.ofNat 171336621653, Int.negSucc 329865264646, Int.ofNat 481612960061, Int.negSucc 615848560358,
    Int.ofNat 836893642755, Int.negSucc 839325243149, Int.ofNat 1007041318544, Int.negSucc 696560851158, Int.ofNat 613214239682, Int.ofNat 114329276495, Int.negSucc 447445871624, Int.ofNat 1163681280081,
    Int.negSucc 1094558174682, Int.ofNat 772071024680, Int.ofNat 173184579308, Int.negSucc 1099680501235, Int.ofNat 1100306361268, Int.negSucc 564759268799, Int.negSucc 717343077409, Int.ofNat 869124119311,
    Int.negSucc 378226624522, Int.negSucc 431849032961, Int.ofNat 670120344430, Int.ofNat 134867303196, Int.negSucc 382101211734, Int.ofNat 318696372013, Int.ofNat 163040559473, Int.negSucc 453018953431,
    Int.negSucc 4578484284, Int.ofNat 97570746176, Int.negSucc 88473014504, Int.ofNat 104553001293, Int.ofNat 29658836796, Int.ofNat 79018623715, Int.ofNat 63829921057, Int.negSucc 283420527908,
    Int.negSucc 68638506689, Int.ofNat 267719002755, Int.ofNat 20733400699, Int.negSucc 125710259337, Int.ofNat 4747600295, Int.ofNat 14884727644, Int.ofNat 1462415461, Int.ofNat 18797978047,
    Int.negSucc 11230170513, Int.negSucc 10408539615, Int.ofNat 10994740104, Int.negSucc 233103896, Int.negSucc 6668197788, Int.ofNat 5504681, Int.ofNat 2128782446, Int.ofNat 2223656832,
    Int.ofNat 1112224781, Int.negSucc 387904715, Int.negSucc 611241611, Int.negSucc 434809837, Int.negSucc 219149705, Int.negSucc 69008309, Int.negSucc 19961765, Int.negSucc 2391380,
    Int.negSucc 29988, Int.ofNat 244790, Int.ofNat 85733, Int.ofNat 23540, Int.ofNat 4417, Int.ofNat 519, Int.negSucc 25, Int.negSucc 53,
    Int.negSucc 16, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 303848944070, Int.ofNat 673473434372, Int.negSucc 585516922305, Int.ofNat 642885840505, Int.negSucc 501250242329, Int.ofNat 545288766220, Int.negSucc 306439460373, Int.ofNat 318476161274,
    Int.ofNat 51783805615, Int.negSucc 80014127406, Int.ofNat 551020756080, Int.negSucc 559476027319, Int.ofNat 950433832013, Int.negSucc 757234655963, Int.ofNat 741412855149, Int.negSucc 191704168942,
    Int.negSucc 316179547819, Int.ofNat 794086602555, Int.negSucc 1036151287543, Int.ofNat 481460109257, Int.ofNat 44857488468, Int.negSucc 853803553814, Int.ofNat 607499770713, Int.negSucc 55667126265,
    Int.negSucc 523201622510, Int.ofNat 558676262646, Int.ofNat 269152419526, Int.negSucc 473141088754, Int.ofNat 366491009722, Int.ofNat 238968573622, Int.negSucc 579988859513, Int.ofNat 82471221540,
    Int.ofNat 119590657578, Int.negSucc 256195553224, Int.ofNat 158848139637, Int.ofNat 142976926880, Int.ofNat 30796184895, Int.ofNat 21523894573, Int.negSucc 222797797684, Int.negSucc 53215441678,
    Int.ofNat 162680474408, Int.ofNat 15750200754, Int.negSucc 5642461860, Int.negSucc 4448539903, Int.negSucc 72594423478, Int.ofNat 19035961429, Int.ofNat 59767083689, Int.negSucc 25082589842,
    Int.negSucc 21961014629, Int.ofNat 16338723201, Int.ofNat 2289619115, Int.negSucc 6253832519, Int.negSucc 1634933084, Int.ofNat 35525990, Int.ofNat 2702415217, Int.ofNat 2226056073,
    Int.ofNat 71661368, Int.negSucc 556472887, Int.negSucc 589602374, Int.negSucc 347717962, Int.negSucc 125528126, Int.negSucc 40890906, Int.negSucc 6280360, Int.negSucc 599937,
    Int.ofNat 390643, Int.ofNat 161160, Int.ofNat 49576, Int.ofNat 10207, Int.ofNat 1493, Int.ofNat 51, Int.negSucc 82, Int.negSucc 31,
    Int.negSucc 13, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 197233059924, Int.ofNat 578915745442, Int.negSucc 420166325036, Int.ofNat 640102155228, Int.negSucc 487014446769, Int.ofNat 736060745700, Int.negSucc 557198117407, Int.ofNat 800171585728,
    Int.negSucc 550714237854, Int.ofNat 714393890060, Int.negSucc 350842960808, Int.ofNat 347187663576, Int.ofNat 109881734459, Int.negSucc 287813181512, Int.ofNat 637162676689, Int.negSucc 782744089250,
    Int.ofNat 636847147507, Int.negSucc 459627030882, Int.negSucc 240656366089, Int.ofNat 434729355178, Int.negSucc 760338217996, Int.ofNat 235665854352, Int.ofNat 236706533054, Int.negSucc 489602083394,
    Int.ofNat 376022891852, Int.ofNat 414729068299, Int.negSucc 452574771577, Int.ofNat 284481974145, Int.ofNat 301942915050, Int.negSucc 623928506792, Int.ofNat 66544092382, Int.ofNat 163643636648,
    Int.negSucc 322195719814, Int.ofNat 158356027078, Int.ofNat 234573477984, Int.negSucc 4823275981, Int.negSucc 68008746039, Int.negSucc 116220381808, Int.ofNat 27951562648, Int.negSucc 12640662121,
    Int.negSucc 36461622918, Int.ofNat 166816471862, Int.ofNat 9575862383, Int.negSucc 180098980894, Int.ofNat 25562831789, Int.ofNat 100307487670, Int.negSucc 30697726663, Int.negSucc 28594591457,
    Int.ofNat 14723881240, Int.ofNat 1975098357, Int.negSucc 1521377491, Int.negSucc 1988279764, Int.negSucc 3536866275, Int.ofNat 2371886052, Int.ofNat 3269835142, Int.ofNat 832439514,
    Int.negSucc 252055863, Int.negSucc 711767848, Int.negSucc 508727977, Int.negSucc 212807753, Int.negSucc 77770567, Int.negSucc 14337272, Int.negSucc 2125693, Int.ofNat 549923,
    Int.ofNat 283527, Int.ofNat 98744, Int.ofNat 22036, Int.ofNat 3703, Int.ofNat 300, Int.negSucc 109, Int.negSucc 55, Int.negSucc 26,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 176747922036, Int.negSucc 91428184515, Int.ofNat 321223397138, Int.negSucc 25949882786, Int.ofNat 218010003204, Int.ofNat 110238954605, Int.ofNat 32269094981, Int.ofNat 311962382087,
    Int.negSucc 227179396830, Int.ofNat 530215180934, Int.negSucc 487260773783, Int.ofNat 633674904145, Int.negSucc 578692689934, Int.ofNat 427589486014, Int.negSucc 313095984774, Int.negSucc 149576183319,
    Int.ofNat 221781541330, Int.negSucc 666235481909, Int.ofNat 399343894677, Int.negSucc 337329673728, Int.negSucc 195699128653, Int.ofNat 493518187421, Int.negSucc 356020502867, Int.ofNat 157430952392,
    Int.ofNat 544099113257, Int.negSucc 426476669330, Int.ofNat 170059792748, Int.ofNat 312935815635, Int.negSucc 604172886491, Int.ofNat 56872033482, Int.ofNat 163232134145, Int.negSucc 301079994487,
    Int.ofNat 146500667928, Int.ofNat 221292740104, Int.ofNat 8809819825, Int.negSucc 105785924379, Int.negSucc 55456928021, Int.ofNat 109513487420, Int.negSucc 158250241594, Int.negSucc 106674338761,
    Int.ofNat 311648249766, Int.ofNat 39491884813, Int.negSucc 255266580221, Int.ofNat 19054277431, Int.ofNat 112187517595, Int.negSucc 24476933263, Int.negSucc 18035018929, Int.ofNat 4352311204,
    Int.negSucc 5509521663, Int.ofNat 7371602556, Int.ofNat 227729747, Int.negSucc 7761942394, Int.ofNat 1014844140, Int.ofNat 3731587009, Int.ofNat 1801379485, Int.ofNat 404780953,
    Int.negSucc 732888395, Int.negSucc 680930534, Int.negSucc 336854183, Int.negSucc 138216199, Int.negSucc 29599848, Int.negSucc 5577747, Int.ofNat 633116, Int.ofNat 465009,
    Int.ofNat 186724, Int.ofNat 44844, Int.ofNat 8319, Int.ofNat 935, Int.negSucc 104, Int.negSucc 91, Int.negSucc 49, Int.negSucc 10,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 274419045736, Int.negSucc 376234235957, Int.ofNat 544616769335, Int.negSucc 381516328312, Int.ofNat 520898930786, Int.negSucc 373511629239, Int.ofNat 445514956023, Int.negSucc 316365294894,
    Int.ofNat 273756625287, Int.negSucc 169849521422, Int.negSucc 20013723146, Int.ofNat 69118738183, Int.negSucc 375047712307, Int.ofNat 296390695159, Int.negSucc 576199995240, Int.ofNat 279952491270,
    Int.negSucc 336686480517, Int.negSucc 120814677416, Int.ofNat 281518388540, Int.negSucc 483187471133, Int.ofNat 489343682750, Int.negSucc 18927771227, Int.negSucc 196418945309, Int.ofNat 680107061696,
    Int.negSucc 390438844997, Int.ofNat 8043859804, Int.ofNat 387858947417, Int.negSucc 608065961016, Int.ofNat 80697142942, Int.ofNat 151215916278, Int.negSucc 311493329634, Int.ofNat 179343556088,
    Int.ofNat 152316198098, Int.ofNat 23932013967, Int.negSucc 47989939986, Int.negSucc 55048180604, Int.ofNat 116998889174, Int.negSucc 217715490264, Int.negSucc 136637847660, Int.ofNat 368081928201,
    Int.ofNat 53469418781, Int.negSucc 254127898566, Int.ofNat 12838111553, Int.ofNat 71717089576, Int.negSucc 11448345914, Int.ofNat 19104954164, Int.negSucc 11929355284, Int.negSucc 22708313002,
    Int.ofNat 18054666330, Int.ofNat 5288903680, Int.negSucc 11061777742, Int.negSucc 1108270671, Int.ofNat 3013049854, Int.ofNat 2731867211, Int.ofNat 1462806228, Int.negSucc 567653592,
    Int.negSucc 820628639, Int.negSucc 498007721, Int.negSucc 230527425, Int.negSucc 56348638, Int.negSucc 12549419, Int.ofNat 436100, Int.ofNat 705457, Int.ofNat 336088,
    Int.ofNat 86537, Int.ofNat 17333, Int.ofNat 2348, Int.negSucc 4, Int.negSucc 139, Int.negSucc 86, Int.negSucc 19, Int.negSucc 7,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 103226028156, Int.negSucc 207261472689, Int.ofNat 221362200150, Int.negSucc 255051151802, Int.ofNat 261503289330, Int.negSucc 339943376628, Int.ofNat 309333037546, Int.negSucc 431539715305,
    Int.ofNat 325579229742, Int.negSucc 468098194419, Int.ofNat 246641616603, Int.negSucc 362130099692, Int.ofNat 14255548280, Int.negSucc 59273514058, Int.negSucc 332863808205, Int.ofNat 332785951373,
    Int.negSucc 542664146713, Int.ofNat 461532403267, Int.negSucc 237145357823, Int.ofNat 22385138799, Int.ofNat 502163889115, Int.negSucc 518255994147, Int.ofNat 650858831756, Int.negSucc 147285493672,
    Int.negSucc 291078461996, Int.ofNat 542544101666, Int.negSucc 603933626332, Int.ofNat 9856882606, Int.ofNat 219614685296, Int.negSucc 383629269726, Int.ofNat 225252078254, Int.ofNat 146339194689,
    Int.negSucc 10022501381, Int.ofNat 40479449768, Int.negSucc 61939923859, Int.ofNat 42036318689, Int.negSucc 211622090092, Int.negSucc 88920638511, Int.ofNat 334656811652, Int.ofNat 18000219010,
    Int.negSucc 170080141256, Int.ofNat 27735477170, Int.negSucc 24377662570, Int.negSucc 3017555884, Int.ofNat 82244298859, Int.negSucc 27537641071, Int.negSucc 47715922041, Int.ofNat 26609184079,
    Int.ofNat 11648659560, Int.negSucc 11561507243, Int.negSucc 3103517657, Int.ofNat 636887736, Int.ofNat 3237942721, Int.ofNat 2865978097, Int.negSucc 133481256, Int.negSucc 859920200,
    Int.negSucc 686761426, Int.negSucc 361914679, Int.negSucc 100023590, Int.negSucc 25426639, Int.negSucc 427217, Int.ofNat 975307, Int.ofNat 576797, Int.ofNat 158990,
    Int.ofNat 33949, Int.ofNat 5213, Int.ofNat 307, Int.negSucc 189, Int.negSucc 140, Int.negSucc 35, Int.negSucc 16, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 120866164119, Int.ofNat 104994134679, Int.negSucc 223283124379, Int.ofNat 51958536198, Int.negSucc 162919967102, Int.negSucc 59956808359, Int.negSucc 49597177545, Int.negSucc 232381137447,
    Int.ofNat 119628422891, Int.negSucc 440208555689, Int.ofNat 312683377884, Int.negSucc 600508978843, Int.ofNat 433039552406, Int.negSucc 562093016464, Int.ofNat 332483274094, Int.negSucc 184943358690,
    Int.negSucc 58139676732, Int.ofNat 435433090648, Int.negSucc 491050333342, Int.ofNat 769306346617, Int.negSucc 404187654523, Int.ofNat 246848994406, Int.ofNat 306386788402, Int.negSucc 619721174173,
    Int.ofNat 553175421482, Int.negSucc 439988377217, Int.negSucc 225146589409, Int.ofNat 360281125697, Int.negSucc 393325668421, Int.ofNat 192417901912, Int.ofNat 237579676923, Int.negSucc 69681287798,
    Int.ofNat 53973184719, Int.negSucc 29268607343, Int.negSucc 45417524618, Int.negSucc 202580326841, Int.ofNat 17564082428, Int.ofNat 262288950600, Int.negSucc 74220931113, Int.negSucc 37441384768,
    Int.ofNat 76572027711, Int.negSucc 154828988977, Int.negSucc 9467483395, Int.ofNat 158671039243, Int.negSucc 35767101577, Int.negSucc 73459172935, Int.ofNat 29326487282, Int.ofNat 15855066067,
    Int.negSucc 7847604750, Int.negSucc 3539520609, Int.negSucc 3517894260, Int.ofNat 2875507440, Int.ofNat 4420030472, Int.ofNat 620791218, Int.negSucc 712337991, Int.negSucc 880430469,
    Int.negSucc 535977780, Int.negSucc 166753663, Int.negSucc 47463574, Int.negSucc 2595477, Int.ofNat 1191387, Int.ofNat 944993, Int.ofNat 278892, Int.ofNat 63035,
    Int.ofNat 10604, Int.ofNat 1028, Int.negSucc 221, Int.negSucc 213, Int.negSucc 64, Int.negSucc 29, Int.negSucc 3, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 323003514334, Int.ofNat 400997546850, Int.negSucc 653083106586, Int.ofNat 410381021025, Int.negSucc 663872983920, Int.ofNat 413641210418, Int.negSucc 645873776881, Int.ofNat 378376466237,
    Int.negSucc 545223201959, Int.ofNat 259683335677, Int.negSucc 302575829495, Int.ofNat 24601418760, Int.ofNat 97393023192, Int.negSucc 291529303488, Int.ofNat 542519479083, Int.negSucc 521317586787,
    Int.ofNat 746535254888, Int.negSucc 403414180631, Int.ofNat 409763669862, Int.ofNat 131571201836, Int.negSucc 330476028438, Int.ofNat 585923158378, Int.negSucc 668460548181, Int.ofNat 247793064734,
    Int.negSucc 89041372143, Int.negSucc 455881999901, Int.ofNat 420451114657, Int.negSucc 224715797659, Int.ofNat 54158199123, Int.ofNat 320877052344, Int.negSucc 73232596746, Int.negSucc 41285403476,
    Int.ofNat 28707357088, Int.negSucc 57493389960, Int.negSucc 236404560591, Int.ofNat 118174964537, Int.ofNat 214087432202, Int.negSucc 195574930900, Int.ofNat 91285031437, Int.ofNat 153782892489,
    Int.negSucc 285417388689, Int.negSucc 32747982134, Int.ofNat 229015002255, Int.negSucc 33899557037, Int.negSucc 90085805816, Int.ofNat 24680156547, Int.ofNat 13533359428, Int.ofNat 309270978,
    Int.negSucc 838806399, Int.negSucc 9061804120, Int.ofNat 1277822823, Int.ofNat 5799672618, Int.ofNat 1685605364, Int.negSucc 287373666, Int.negSucc 1042492306, Int.negSucc 749969471,
    Int.negSucc 262426883, Int.negSucc 82671263, Int.negSucc 7009725, Int.ofNat 1188951, Int.ofNat 1479246, Int.ofNat 468047, Int.ofNat 111550, Int.ofNat 20138,
    Int.ofNat 2455, Int.negSucc 189, Int.negSucc 299, Int.negSucc 108, Int.negSucc 53, Int.negSucc 6, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4785796164, Int.negSucc 160553088526, Int.negSucc 33196595299, Int.negSucc 95481861232, Int.negSucc 104339793114, Int.ofNat 37718907032, Int.negSucc 219697792644, Int.ofNat 234558300474,
    Int.negSucc 360161264577, Int.ofNat 462056202661, Int.negSucc 473847239315, Int.ofNat 635514723499, Int.negSucc 469703296055, Int.ofNat 621057007596, Int.negSucc 255314360815, Int.ofNat 311868027919,
    Int.ofNat 151327521307, Int.negSucc 207864236479, Int.ofNat 495842448825, Int.negSucc 557184122646, Int.ofNat 387636423440, Int.negSucc 337857587518, Int.negSucc 172693771298, Int.ofNat 210283198719,
    Int.negSucc 435410741690, Int.ofNat 275475031930, Int.ofNat 46601022358, Int.negSucc 79293696705, Int.ofNat 262278195930, Int.ofNat 30335483138, Int.negSucc 166030982225, Int.ofNat 43507524357,
    Int.ofNat 37928521488, Int.negSucc 308853943906, Int.ofNat 146765270450, Int.ofNat 229356203691, Int.negSucc 299962924926, Int.ofNat 173397176498, Int.ofNat 238523298753, Int.negSucc 387562776761,
    Int.negSucc 65215323518, Int.ofNat 277651283197, Int.negSucc 24962629614, Int.negSucc 89751984355, Int.ofNat 14338530045, Int.ofNat 1204487826, Int.ofNat 11665785229, Int.ofNat 6142282379,
    Int.negSucc 15122938833, Int.negSucc 1699779682, Int.ofNat 6609416928, Int.ofNat 2973231979, Int.ofNat 487799770, Int.negSucc 1126219458, Int.negSucc 992770408, Int.negSucc 391366351,
    Int.negSucc 135435627, Int.negSucc 14908392, Int.ofNat 697896, Int.ofNat 2213895, Int.ofNat 752647, Int.ofNat 188822, Int.ofNat 36084, Int.ofNat 5006,
    Int.negSucc 21, Int.negSucc 382, Int.negSucc 173, Int.negSucc 91, Int.negSucc 12, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 236833163041, Int.negSucc 417465908217, Int.ofNat 482939779501, Int.negSucc 414585605994, Int.ofNat 503250318975, Int.negSucc 395817335134, Int.ofNat 511307105874, Int.negSucc 336450974133,
    Int.ofNat 468697881788, Int.negSucc 207618289256, Int.ofNat 332635136896, Int.ofNat 2046270603, Int.ofNat 87403237761, Int.ofNat 248949496533, Int.negSucc 206384072951, Int.ofNat 406646250469,
    Int.negSucc 389153762851, Int.ofNat 315711092658, Int.negSucc 294962350116, Int.negSucc 32639747729, Int.ofNat 22168385121, Int.negSucc 321054838846, Int.ofNat 200382521263, Int.negSucc 162079922281,
    Int.ofNat 29779326971, Int.ofNat 195281613759, Int.negSucc 49111480069, Int.ofNat 54737248297, Int.ofNat 182526282075, Int.negSucc 193696621203, Int.negSucc 52194189538, Int.ofNat 190898707277,
    Int.negSucc 368369117538, Int.ofNat 75711027790, Int.ofNat 311783850572, Int.negSucc 348503830892, Int.ofNat 188051341548, Int.ofNat 307722919614, Int.negSucc 449505254890, Int.negSucc 95218030030,
    Int.ofNat 301174644939, Int.negSucc 15829086462, Int.negSucc 71311746851, Int.ofNat 2535445199, Int.negSucc 21837720466, Int.ofNat 23865687778, Int.ofNat 17574961051, Int.negSucc 20588063177,
    Int.negSucc 5887632993, Int.ofNat 6490568662, Int.ofNat 4323654678, Int.ofNat 1644665848, Int.negSucc 1083178916, Int.negSucc 1244660150, Int.negSucc 554855256, Int.negSucc 209829751,
    Int.negSucc 27731048, Int.negSucc 664375, Int.ofNat 3170000, Int.ofNat 1161055, Int.ofNat 306446, Int.ofNat 61426, Int.ofNat 9223, Int.ofNat 391,
    Int.negSucc 431, Int.negSucc 262, Int.negSucc 148, Int.negSucc 22, Int.negSucc 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12248562139, Int.ofNat 197778041976, Int.negSucc 9723026258, Int.ofNat 173691844069, Int.ofNat 34349939697, Int.ofNat 122363278825, Int.ofNat 104637113611, Int.ofNat 41914407004,
    Int.ofNat 188634903526, Int.negSucc 59491583747, Int.ofNat 256459636622, Int.negSucc 153992509906, Int.ofNat 260607907604, Int.negSucc 194876153824, Int.ofNat 159471661692, Int.negSucc 145206111612,
    Int.negSucc 27702075235, Int.negSucc 32954815253, Int.negSucc 175312488088, Int.ofNat 30965371169, Int.negSucc 125720798968, Int.negSucc 24084522860, Int.ofNat 72956734029, Int.negSucc 42656648269,
    Int.ofNat 89056024307, Int.ofNat 163089022956, Int.negSucc 147770163519, Int.ofNat 230276261070, Int.negSucc 61256353336, Int.negSucc 256717378039, Int.ofNat 302193162407, Int.negSucc 342349141550,
    Int.negSucc 72564818321, Int.ofNat 432672222730, Int.negSucc 324858574623, Int.ofNat 131267528357, Int.ofNat 347678244733, Int.negSucc 472632091937, Int.negSucc 114935192489, Int.ofNat 308823867206,
    Int.negSucc 12940633381, Int.negSucc 42033585731, Int.negSucc 5879295396, Int.negSucc 52540977180, Int.ofNat 34311786278, Int.ofNat 32405531981, Int.negSucc 24482420100, Int.negSucc 10810013205,
    Int.ofNat 5244205841, Int.ofNat 5538005488, Int.ofNat 3155264919, Int.negSucc 875444120, Int.negSucc 1479693079, Int.negSucc 749902985, Int.negSucc 308671710, Int.negSucc 46906467,
    Int.negSucc 3369149, Int.ofNat 4345746, Int.ofNat 1719872, Int.ofNat 477554, Int.ofNat 99802, Int.ofNat 15763, Int.ofNat 1184, Int.negSucc 401,
    Int.negSucc 375, Int.negSucc 228, Int.negSucc 39, Int.negSucc 18, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28005554566, Int.ofNat 110189555614, Int.ofNat 52233739136, Int.ofNat 111454551355, Int.ofNat 41161586373, Int.ofNat 110118323104, Int.ofNat 23766450588, Int.ofNat 99134801298,
    Int.ofNat 1866253953, Int.ofNat 71167695647, Int.negSucc 22949298936, Int.ofNat 25600579242, Int.negSucc 52238429341, Int.negSucc 21712205091, Int.negSucc 92109524614, Int.negSucc 36915686648,
    Int.negSucc 142447995165, Int.ofNat 4772480687, Int.negSucc 166213653733, Int.ofNat 62582333186, Int.negSucc 73795600581, Int.ofNat 21707383110, Int.ofNat 175567530218, Int.negSucc 142154804409,
    Int.ofNat 352228780476, Int.negSucc 162755312618, Int.ofNat 54262100313, Int.ofNat 167198640966, Int.negSucc 465401444323, Int.ofNat 286317105208, Int.negSucc 180190684724, Int.negSucc 239597070289,
    Int.ofNat 536475567918, Int.negSucc 234960861742, Int.ofNat 9851859172, Int.ofNat 356035167862, Int.negSucc 459041197652, Int.negSucc 124458392755, Int.ofNat 314279373454, Int.negSucc 18538270404,
    Int.negSucc 14949299866, Int.negSucc 7575750929, Int.negSucc 84597992187, Int.ofNat 41111694469, Int.ofNat 48519155992, Int.negSucc 26329489470, Int.negSucc 15800137978, Int.ofNat 2926381221,
    Int.ofNat 6432239513, Int.ofNat 4926565399, Int.negSucc 488546986, Int.negSucc 1670728244, Int.negSucc 968683120, Int.negSucc 432483413, Int.negSucc 73529293, Int.negSucc 7910643,
    Int.ofNat 5709122, Int.ofNat 2448493, Int.ofNat 715244, Int.ofNat 155242, Int.ofNat 25375, Int.ofNat 2512, Int.negSucc 240, Int.negSucc 505,
    Int.negSucc 332, Int.negSucc 67, Int.negSucc 33, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4550219768, Int.ofNat 54672676928, Int.ofNat 12098868733, Int.ofNat 32589292279, Int.ofNat 21453359650, Int.negSucc 13186786362, Int.ofNat 38091646237, Int.negSucc 83698115835,
    Int.ofNat 62799932926, Int.negSucc 174512698788, Int.ofNat 94128984303, Int.negSucc 267813939495, Int.ofNat 123832093867, Int.negSucc 323897342083, Int.ofNat 130567523278, Int.negSucc 281741166553,
    Int.ofNat 79772481767, Int.negSucc 89124176623, Int.negSucc 50966131211, Int.ofNat 219406705056, Int.negSucc 208552775167, Int.ofNat 436846268951, Int.negSucc 223101994377, Int.ofNat 262173156032,
    Int.ofNat 41749251801, Int.negSucc 284731782187, Int.ofNat 336815670018, Int.negSucc 517458504719, Int.ofNat 126451697973, Int.ofNat 98006902140, Int.negSucc 356256886766, Int.ofNat 554556202042,
    Int.negSucc 99860089794, Int.negSucc 154258914035, Int.ofNat 335846244927, Int.negSucc 404000148092, Int.negSucc 129663527029, Int.ofNat 324560532139, Int.negSucc 29685628705, Int.negSucc 2935741948,
    Int.negSucc 1899939731, Int.negSucc 110337917192, Int.ofNat 43610385138, Int.ofNat 63265278650, Int.negSucc 26320813903, Int.negSucc 20178043980, Int.negSucc 124292150, Int.ofNat 6893015930,
    Int.ofNat 6810497000, Int.ofNat 58895554, Int.negSucc 1796106175, Int.negSucc 1198948012, Int.negSucc 578592159, Int.negSucc 107970881, Int.negSucc 14697438, Int.ofNat 7196067,
    Int.ofNat 3352930, Int.ofNat 1030132, Int.ofNat 231667, Int.ofNat 38834, Int.ofNat 4525, Int.ofNat 100, Int.negSucc 636, Int.negSucc 453,
    Int.negSucc 110, Int.negSucc 58, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 188506689599, Int.ofNat 233469398596, Int.negSucc 387853427631, Int.ofNat 240727097963, Int.negSucc 416062731326, Int.ofNat 250050676171, Int.negSucc 447495329653, Int.ofNat 250179351575,
    Int.negSucc 455719553849, Int.ofNat 223409543817, Int.negSucc 402421940144, Int.ofNat 148915332247, Int.negSucc 248288375927, Int.ofNat 14554110189, Int.ofNat 17060199767, Int.negSucc 160002303096,
    Int.ofNat 328023809619, Int.negSucc 298403680656, Int.ofNat 513895534372, Int.negSucc 277648358153, Int.ofNat 368296845767, Int.negSucc 27582119597, Int.negSucc 121547625689, Int.ofNat 297820439404,
    Int.negSucc 543731794208, Int.ofNat 316181075032, Int.negSucc 318814987786, Int.negSucc 108848446330, Int.ofNat 383533341915, Int.negSucc 370322529608, Int.ofNat 438364281204, Int.ofNat 49708012783,
    Int.negSucc 316887439574, Int.ofNat 289642280033, Int.negSucc 301523438815, Int.negSucc 136395269426, Int.ofNat 333971837066, Int.negSucc 40246231321, Int.negSucc 12570359710, Int.ofNat 9374329676,
    Int.negSucc 123251838245, Int.ofNat 42275199528, Int.ofNat 74140025216, Int.negSucc 25204177153, Int.negSucc 23417714529, Int.negSucc 3344869215, Int.ofNat 6913682159, Int.ofNat 8627384708,
    Int.ofNat 712656679, Int.negSucc 1846023187, Int.negSucc 1425448041, Int.negSucc 740645455, Int.negSucc 149512042, Int.negSucc 23915885, Int.ofNat 8716259, Int.ofNat 4420206,
    Int.ofNat 1427233, Int.ofNat 332106, Int.ofNat 56859, Int.ofNat 7337, Int.ofNat 645, Int.negSucc 745, Int.negSucc 577, Int.negSucc 172,
    Int.negSucc 96, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 97330003863, Int.negSucc 399108842302, Int.ofNat 181384564191, Int.negSucc 363720186542, Int.ofNat 139371606884, Int.negSucc 284415467655, Int.ofNat 63660955076, Int.negSucc 148782422949,
    Int.negSucc 48178793055, Int.ofNat 48323910181, Int.negSucc 186369356611, Int.ofNat 285979879894, Int.negSucc 316782909772, Int.ofNat 496393105792, Int.negSucc 375379220720, Int.ofNat 562631878329,
    Int.negSucc 287887501933, Int.ofNat 370091597759, Int.negSucc 32456334513, Int.negSucc 69722535347, Int.ofNat 275125738924, Int.negSucc 496554402613, Int.ofNat 378737099174, Int.negSucc 492810937975,
    Int.ofNat 103143093501, Int.ofNat 53696348382, Int.negSucc 300485158502, Int.ofNat 529049715174, Int.negSucc 270081372325, Int.ofNat 199651443533, Int.ofNat 177525668447, Int.negSucc 419337341257,
    Int.ofNat 219200747268, Int.negSucc 158051002765, Int.negSucc 145652175377, Int.ofNat 327457002818, Int.negSucc 44137216996, Int.negSucc 40977843661, Int.ofNat 23205804080, Int.negSucc 120132558411,
    Int.ofNat 38093923765, Int.ofNat 79383296910, Int.negSucc 23930798979, Int.negSucc 25238684453, Int.negSucc 6079730530, Int.ofNat 6594115561, Int.ofNat 10195859178, Int.ofNat 1389458039,
    Int.negSucc 1826301374, Int.negSucc 1632050842, Int.negSucc 908756492, Int.negSucc 196111024, Int.negSucc 35397019, Int.ofNat 10166490, Int.ofNat 5614858, Int.ofNat 1902745,
    Int.ofNat 457720, Int.ofNat 79969, Int.ofNat 11002, Int.ofNat 1379, Int.negSucc 800, Int.negSucc 679, Int.negSucc 260, Int.negSucc 154,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 152751863069, Int.negSucc 293079599506, Int.ofNat 327547785527, Int.negSucc 317865773545, Int.ofNat 389623457277, Int.negSucc 359864384676, Int.ofNat 477203064575, Int.negSucc 401595507767,
    Int.ofNat 559564608249, Int.negSucc 413360035688, Int.ofNat 585704048443, Int.negSucc 356347598806, Int.ofNat 492098946669, Int.negSucc 199001769051, Int.ofNat 235458967220, Int.ofNat 49106850241,
    Int.negSucc 147087800979, Int.ofNat 299857385959, Int.negSucc 485877374152, Int.ofNat 392538683766, Int.negSucc 524099424398, Int.ofNat 203330111189, Int.negSucc 139390113977, Int.negSucc 166331588781,
    Int.ofNat 381098148113, Int.negSucc 349472300886, Int.ofNat 448820074275, Int.negSucc 93558744823, Int.negSucc 78227039811, Int.ofNat 250029561577, Int.negSucc 415962867608, Int.ofNat 129909175440,
    Int.negSucc 590069156, Int.negSucc 152766440981, Int.ofNat 291030034594, Int.negSucc 37911162867, Int.negSucc 77233669247, Int.ofNat 36461366395, Int.negSucc 102022217247, Int.ofNat 31923027265,
    Int.ofNat 78324294451, Int.negSucc 23220543359, Int.negSucc 25600193234, Int.negSucc 7746887892, Int.ofNat 6102352328, Int.ofNat 11360732099, Int.ofNat 1991841419, Int.negSucc 1757796484,
    Int.negSucc 1804009134, Int.negSucc 1070366567, Int.negSucc 244413646, Int.negSucc 48529467, Int.ofNat 11448758, Int.ofNat 6878866, Int.ofNat 2441559, Int.ofNat 606768,
    Int.ofNat 108292, Int.ofNat 15485, Int.ofNat 2235, Int.negSucc 768, Int.negSucc 724, Int.negSucc 376, Int.negSucc 238, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 184656390763, Int.ofNat 544316968040, Int.negSucc 359146275590, Int.ofNat 524451215955, Int.negSucc 324752462515, Int.ofNat 472999001485, Int.negSucc 255890189928, Int.ofNat 369843358206,
    Int.negSucc 141165627078, Int.ofNat 195801643699, Int.ofNat 21282012248, Int.negSucc 48899143842, Int.ofNat 208029743911, Int.negSucc 319233442216, Int.ofNat 357523549761, Int.negSucc 509800093748,
    Int.ofNat 379765471981, Int.negSucc 484093289420, Int.ofNat 211357156311, Int.negSucc 178870904797, Int.negSucc 92940156481, Int.ofNat 257626450319, Int.negSucc 319134708597, Int.ofNat 465133918166,
    Int.negSucc 238968480743, Int.ofNat 190026234092, Int.ofNat 86434301835, Int.negSucc 280568669986, Int.ofNat 248763520458, Int.negSucc 304092336076, Int.ofNat 34361884077, Int.ofNat 130398060158,
    Int.negSucc 150334059601, Int.ofNat 222101583565, Int.negSucc 21761614016, Int.negSucc 107448273166, Int.ofNat 46530092069, Int.negSucc 73690487892, Int.ofNat 24201420234, Int.ofNat 71432200166,
    Int.negSucc 23245692032, Int.negSucc 24626859720, Int.negSucc 7988486944, Int.ofNat 5612216917, Int.ofNat 12012467618, Int.ofNat 2427883563, Int.negSucc 1671061604, Int.negSucc 1929786211,
    Int.negSucc 1211736994, Int.negSucc 290066621, Int.negSucc 62259126, Int.ofNat 12487934, Int.ofNat 8135621, Int.ofNat 3016371, Int.ofNat 773817, Int.ofNat 141346,
    Int.ofNat 20657, Int.ofNat 3096, Int.negSucc 623, Int.negSucc 672, Int.negSucc 522, Int.negSucc 351, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27365531436, Int.ofNat 114627286225, Int.negSucc 77084488320, Int.ofNat 146772929644, Int.negSucc 142712596596, Int.ofNat 206861924785, Int.negSucc 244883182253, Int.ofNat 283307861937,
    Int.negSucc 364971193112, Int.ofNat 352430361721, Int.negSucc 464879794382, Int.ofNat 376630608608, Int.negSucc 486341216061, Int.ofNat 313200802029, Int.negSucc 369763751572, Int.ofNat 141153961086,
    Int.negSucc 101498815217, Int.negSucc 98918808595, Int.ofNat 227515697996, Int.negSucc 285480621679, Int.ofNat 416383078481, Int.negSucc 273683054402, Int.ofNat 284581643177, Int.negSucc 43088063564,
    Int.negSucc 94019748286, Int.ofNat 197970669646, Int.negSucc 330934769943, Int.ofNat 180265341888, Int.negSucc 130926244935, Int.negSucc 49014277448, Int.ofNat 200288970186, Int.negSucc 132611283566,
    Int.ofNat 132858948858, Int.ofNat 826786612, Int.negSucc 120834858930, Int.ofNat 51451919127, Int.negSucc 41939415761, Int.ofNat 15152604441, Int.ofNat 60122334235, Int.negSucc 23576755928,
    Int.negSucc 22523215516, Int.negSucc 6761288466, Int.ofNat 5241762497, Int.ofNat 12096312337, Int.ofNat 2630648546, Int.negSucc 1597618858, Int.negSucc 2002045233, Int.negSucc 1319820102,
    Int.negSucc 328317501, Int.negSucc 75198927, Int.ofNat 13243419, Int.ofNat 9297603, Int.ofNat 3589058, Int.ofNat 949465, Int.ofNat 177839, Int.ofNat 26295,
    Int.ofNat 3826, Int.negSucc 355, Int.negSucc 488, Int.negSucc 697, Int.negSucc 498, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 176531778905, Int.negSucc 442300813531, Int.ofNat 351582181425, Int.negSucc 443095728318, Int.ofNat 343336534748, Int.negSucc 434819489161, Int.ofNat 317451082587, Int.negSucc 398706989924,
    Int.ofNat 258465234408, Int.negSucc 311442776529, Int.ofNat 153023658392, Int.negSucc 156637282688, Int.ofNat 2438087659, Int.ofNat 55081351907, Int.negSucc 161961389072, Int.ofNat 265224986688,
    Int.negSucc 273547817150, Int.ofNat 369536071988, Int.negSucc 256254884424, Int.ofNat 273808662989, Int.negSucc 90233687244, Int.negSucc 181135401, Int.ofNat 124715726851, Int.negSucc 252460956880,
    Int.ofNat 206696093299, Int.negSucc 237187100691, Int.ofNat 75353541420, Int.ofNat 31466902841, Int.negSucc 102307876057, Int.ofNat 198393432344, Int.negSucc 98998908165, Int.ofNat 44803016125,
    Int.ofNat 24225083045, Int.negSucc 113800087541, Int.ofNat 50016131872, Int.negSucc 13424309496, Int.ofNat 5245778047, Int.ofNat 46401369542, Int.negSucc 23408086991, Int.negSucc 19525156486,
    Int.negSucc 4342794050, Int.ofNat 5016973785, Int.ofNat 11613206251, Int.ofNat 2572271660, Int.negSucc 1560576432, Int.negSucc 2017753199, Int.negSucc 1384157267, Int.negSucc 354797028,
    Int.negSucc 85841634, Int.ofNat 13710878, Int.ofNat 10276513, Int.ofNat 4114455, Int.ofNat 1120862, Int.ofNat 215572, Int.ofNat 32098, Int.ofNat 4305,
    Int.ofNat 20, Int.negSucc 149, Int.negSucc 894, Int.negSucc 680, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64913111795, Int.ofNat 71904459804, Int.negSucc 114964651915, Int.ofNat 47217072931, Int.negSucc 69668145789, Int.negSucc 2132781101, Int.ofNat 6500588962, Int.negSucc 73446573251,
    Int.ofNat 108700608764, Int.negSucc 156589923752, Int.ofNat 219544892758, Int.negSucc 229247378539, Int.ofNat 303548399234, Int.negSucc 257232834912, Int.ofNat 311763547215, Int.negSucc 207043347905,
    Int.ofNat 206513275633, Int.negSucc 73542348025, Int.ofNat 4815584476, Int.ofNat 91222570066, Int.negSucc 191135157407, Int.ofNat 185086975619, Int.negSucc 236054573271, Int.ofNat 130647551639,
    Int.negSucc 78512534298, Int.negSucc 23980128277, Int.ofNat 126175031582, Int.negSucc 115920550518, Int.ofNat 142273606068, Int.negSucc 55139122653, Int.negSucc 21677917875, Int.ofNat 42300298487,
    Int.negSucc 90384748506, Int.ofNat 42108897450, Int.ofNat 7215821304, Int.negSucc 4484393676, Int.ofNat 32431306712, Int.negSucc 21950673046, Int.negSucc 15899282044, Int.negSucc 1254147071,
    Int.ofNat 4873963836, Int.ofNat 10616099210, Int.ofNat 2269129701, Int.negSucc 1567740158, Int.negSucc 1977675242, Int.negSucc 1398438782, Int.negSucc 366311954, Int.negSucc 92834570,
    Int.ofNat 13913685, Int.ofNat 10994069, Int.ofNat 4546087, Int.ofNat 1273093, Int.ofNat 251536, Int.ofNat 37706, Int.ofNat 4474, Int.ofNat 461,
    Int.ofNat 340, Int.negSucc 1102, Int.negSucc 891, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 101970827567, Int.ofNat 233735320695, Int.negSucc 208179371798, Int.ofNat 245169239780, Int.negSucc 218530070215, Int.ofNat 262369344377, Int.negSucc 227732399407, Int.ofNat 273479389660,
    Int.negSucc 223720577983, Int.ofNat 260938842613, Int.negSucc 191746893349, Int.ofNat 205822494652, Int.negSucc 120759571577, Int.ofNat 98786910303, Int.negSucc 14543986455, Int.negSucc 43682077637,
    Int.ofNat 97454763721, Int.negSucc 168717002956, Int.ofNat 162664404337, Int.negSucc 203144644158, Int.ofNat 135088345236, Int.negSucc 109114895204, Int.ofNat 24489894568, Int.ofNat 52569165108,
    Int.negSucc 83621590847, Int.ofNat 138413429781, Int.negSucc 93311017409, Int.ofNat 66153929760, Int.negSucc 11168641069, Int.negSucc 56175758248, Int.ofNat 50357129228, Int.negSucc 59378418391,
    Int.ofNat 29108392595, Int.ofNat 18312738878, Int.negSucc 12544855684, Int.ofNat 20090067476, Int.negSucc 18807868112, Int.negSucc 11963129548, Int.ofNat 1875886539, Int.ofNat 4696220446,
    Int.ofNat 9203909277, Int.ofNat 1777069254, Int.negSucc 1609573901, Int.negSucc 1885682134, Int.negSucc 1361432851, Int.negSucc 361455100, Int.negSucc 95249905, Int.ofNat 13887502,
    Int.ofNat 11391637, Int.ofNat 4842807, Int.ofNat 1391276, Int.ofNat 282249, Int.ofNat 42728, Int.ofNat 4357, Int.ofNat 903, Int.ofNat 945,
    Int.negSucc 1306, Int.negSucc 1123, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 85029077234, Int.negSucc 138771348817, Int.ofNat 163744754720, Int.negSucc 127211477962, Int.ofNat 143413856466, Int.negSucc 102145362114, Int.ofNat 105710992094, Int.negSucc 61123192921,
    Int.ofNat 47961792309, Int.negSucc 4223804873, Int.negSucc 27201572256, Int.ofNat 61706411073, Int.negSucc 106341740321, Int.ofNat 119679279381, Int.negSucc 162795605820, Int.ofNat 144508902241,
    Int.negSucc 164122519032, Int.ofNat 114926412068, Int.negSucc 93998452261, Int.ofNat 34416181337, Int.ofNat 20409120098, Int.negSucc 55031614383, Int.ofNat 105583114281, Int.negSucc 91772115836,
    Int.ofNat 93566779349, Int.negSucc 49746739163, Int.ofNat 2309782647, Int.ofNat 22254271311, Int.negSucc 60889227865, Int.ofNat 46858288518, Int.negSucc 29999079788, Int.ofNat 13844741494,
    Int.ofNat 20999520139, Int.negSucc 17498785815, Int.ofNat 10618387449, Int.negSucc 14168135024, Int.negSucc 8085492371, Int.ofNat 4466359265, Int.ofNat 4369177807, Int.ofNat 7512710766,
    Int.ofNat 1178306145, Int.negSucc 1662648176, Int.negSucc 1748205342, Int.negSucc 1277122459, Int.negSucc 340876561, Int.negSucc 92778449, Int.ofNat 13664042, Int.ofNat 11437235,
    Int.ofNat 4975069, Int.ofNat 1462972, Int.ofNat 304311, Int.ofNat 46769, Int.ofNat 4068, Int.ofNat 1270, Int.ofNat 1598, Int.negSucc 1489,
    Int.negSucc 1363, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27187618319, Int.negSucc 59880424821, Int.ofNat 59308196501, Int.negSucc 71184256552, Int.ofNat 73249049530, Int.negSucc 91767574017, Int.ofNat 93248593041, Int.negSucc 116724991242,
    Int.ofNat 113418844737, Int.negSucc 137228984105, Int.ofNat 124522429187, Int.negSucc 140808698018, Int.ofNat 115550040230, Int.negSucc 115073088134, Int.ofNat 78806457642, Int.negSucc 56106077067,
    Int.ofNat 18018771943, Int.ofNat 21386162842, Int.negSucc 45670047877, Int.ofNat 81949761777, Int.negSucc 79334609189, Int.ofNat 87479741667, Int.negSucc 60912238292, Int.ofNat 33165843853,
    Int.negSucc 5364253166, Int.negSucc 32512217741, Int.ofNat 38404712767, Int.negSucc 46769121828, Int.ofNat 34081021249, Int.negSucc 8386869782, Int.negSucc 154581218, Int.ofNat 18157445418,
    Int.negSucc 18589613669, Int.ofNat 4443909336, Int.negSucc 8742745233, Int.negSucc 4643010686, Int.ofNat 6115685336, Int.ofNat 3828799025, Int.ofNat 5702198352, Int.ofNat 563627594,
    Int.negSucc 1697271607, Int.negSucc 1573922117, Int.negSucc 1154043709, Int.negSucc 307146379, Int.negSucc 85792896, Int.ofNat 13260235, Int.ofNat 11129061, Int.ofNat 4929553,
    Int.ofNat 1480359, Int.ofNat 315052, Int.ofNat 49461, Int.ofNat 3769, Int.ofNat 1495, Int.ofNat 2207, Int.negSucc 1631, Int.negSucc 1590,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57756518266, Int.ofNat 104762601596, Int.negSucc 114681641725, Int.ofNat 102972162854, Int.negSucc 111129870380, Int.ofNat 97580066299, Int.negSucc 101908151881, Int.ofNat 85409787250,
    Int.negSucc 83043681033, Int.ofNat 63110809390, Int.negSucc 51497449406, Int.ofNat 29409663117, Int.negSucc 8359243406, Int.negSucc 11884630477, Int.ofNat 37807009207, Int.negSucc 49850378725,
    Int.ofNat 70578157582, Int.negSucc 68624392125, Int.ofNat 72347061197, Int.negSucc 56260970109, Int.ofNat 38454704306, Int.negSucc 17135952615, Int.negSucc 10946500991, Int.ofNat 23832575614,
    Int.negSucc 39220157338, Int.ofNat 37153686427, Int.negSucc 26667397992, Int.ofNat 17157394382, Int.ofNat 3700445923, Int.negSucc 9894157318, Int.ofNat 13031932322, Int.negSucc 16104587669,
    Int.ofNat 1234320539, Int.negSucc 3495708231, Int.negSucc 1942705765, Int.ofNat 6674633906, Int.ofNat 3085724104, Int.ofNat 3936461751, Int.ofNat 14443600, Int.negSucc 1686605770,
    Int.negSucc 1373496868, Int.negSucc 1003965219, Int.negSucc 264247543, Int.negSucc 75263021, Int.ofNat 12676646, Int.ofNat 10495242, Int.ofNat 4711229, Int.ofNat 1441635,
    Int.ofNat 313108, Int.ofNat 50511, Int.ofNat 3613, Int.ofNat 1530, Int.ofNat 2676, Int.negSucc 1719, Int.negSucc 1784, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11851403422, Int.negSucc 24231166756, Int.ofNat 20786443488, Int.negSucc 17934136045, Int.ofNat 12043735727, Int.negSucc 5435856033, Int.negSucc 2238972703, Int.ofNat 12493470675,
    Int.negSucc 20755622951, Int.ofNat 33417497923, Int.negSucc 40240166442, Int.ofNat 52340216847, Int.negSucc 54990764926, Int.ofNat 61935969350, Int.negSucc 57927345200, Int.ofNat 55154514133,
    Int.negSucc 44047352658, Int.ofNat 30416421918, Int.negSucc 15482935128, Int.negSucc 3394620692, Int.ofNat 15660552947, Int.negSucc 28281999489, Int.ofNat 32086824467, Int.negSucc 29206377493,
    Int.ofNat 24373920807, Int.negSucc 9768599674, Int.ofNat 1837959157, Int.ofNat 8002675355, Int.negSucc 13982975345, Int.ofNat 8110296326, Int.negSucc 11272420603, Int.ofNat 153233980,
    Int.ofNat 700683411, Int.negSucc 146400266, Int.ofNat 6245268215, Int.ofNat 2218637259, Int.ofNat 2361137924, Int.negSucc 411105649, Int.negSucc 1614243026, Int.negSucc 1159094893,
    Int.negSucc 840161546, Int.negSucc 216833009, Int.negSucc 62547994, Int.ofNat 11905176, Int.ofNat 9590007, Int.ofNat 4342492, Int.ofNat 1351293, Int.ofNat 298730,
    Int.ofNat 49749, Int.ofNat 3688, Int.ofNat 1367, Int.ofNat 2926, Int.negSucc 1742, Int.negSucc 1927, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21302962954, Int.negSucc 41799205477, Int.ofNat 43697160592, Int.negSucc 43805960204, Int.ofNat 46499900777, Int.negSucc 46918978077, Int.ofNat 49576299775, Int.negSucc 49309637719,
    Int.ofNat 50555724382, Int.negSucc 48361329501, Int.ofNat 46527667883, Int.negSucc 41308254218, Int.ofNat 35144790416, Int.negSucc 26628749204, Int.ofNat 16472430952, Int.negSucc 5941244422,
    Int.negSucc 5249933557, Int.ofNat 14817465778, Int.negSucc 21860414713, Int.ofNat 26911617221, Int.negSucc 25391349845, Int.ofNat 24030886605, Int.negSucc 14882371611, Int.ofNat 8531746906,
    Int.ofNat 354121871, Int.negSucc 7861323551, Int.ofNat 7756586053, Int.negSucc 12972337701, Int.ofNat 4624094557, Int.negSucc 5764024112, Int.ofNat 213827404, Int.ofNat 3335702199,
    Int.ofNat 764464445, Int.ofNat 5114120185, Int.ofNat 1343654789, Int.ofNat 1082079917, Int.negSucc 685202561, Int.negSucc 1478026929, Int.negSucc 943476844, Int.negSucc 675597281,
    Int.negSucc 169431806, Int.negSucc 49124532, Int.ofNat 10942297, Int.ofNat 8486852, Int.ofNat 3859546, Int.ofNat 1219239, Int.ofNat 273728, Int.ofNat 47176,
    Int.ofNat 3983, Int.ofNat 1034, Int.ofNat 2913, Int.negSucc 1698, Int.negSucc 2003, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17093881145, Int.ofNat 34347910629, Int.negSucc 33345591305, Int.ofNat 32647267590, Int.negSucc 30605022108, Int.ofNat 28845933414, Int.negSucc 25429861952, Int.ofNat 22366751609,
    Int.negSucc 17297316123, Int.ofNat 12921395817, Int.negSucc 6270390114, Int.ofNat 1165186013, Int.ofNat 6321983824, Int.negSucc 10740224642, Int.ofNat 17504732526, Int.negSucc 19240332962,
    Int.ofNat 23237427848, Int.negSucc 20798060974, Int.ofNat 20415535001, Int.negSucc 14460111079, Int.ofNat 9654223974, Int.negSucc 3816009076, Int.negSucc 3417000560, Int.ofNat 4437449981,
    Int.negSucc 10906351875, Int.ofNat 5867711073, Int.negSucc 8829101748, Int.ofNat 2685415791, Int.negSucc 1070135812, Int.ofNat 593389946, Int.ofNat 4360096891, Int.ofNat 965813916,
    Int.ofNat 3647865782, Int.ofNat 574872177, Int.ofNat 151664781, Int.negSucc 809836013, Int.negSucc 1289402307, Int.negSucc 738713845, Int.negSucc 521340763, Int.negSucc 125783868,
    Int.negSucc 36322861, Int.ofNat 9802036, Int.ofNat 7269608, Int.ofNat 3306797, Int.ofNat 1058979, Int.ofNat 241072, Int.ofNat 42981, Int.ofNat 4387,
    Int.ofNat 591, Int.ofNat 2638, Int.negSucc 1591, Int.negSucc 2003, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 816537859, Int.ofNat 751919051, Int.ofNat 739587806, Int.ofNat 2589464835, Int.negSucc 1860330647, Int.ofNat 6070231938, Int.negSucc 5866054184, Int.ofNat 10689671307,
    Int.negSucc 10613269151, Int.ofNat 15470675164, Int.negSucc 14954957440, Int.ofNat 18908725882, Int.negSucc 17354409980, Int.ofNat 19245759957, Int.negSucc 16384154302, Int.ofNat 15235266499,
    Int.negSucc 11623657341, Int.ofNat 7236845571, Int.negSucc 4478272735, Int.negSucc 2085444346, Int.ofNat 2008191463, Int.negSucc 8525019761, Int.ofNat 4950119986, Int.negSucc 8910506800,
    Int.ofNat 4017207285, Int.negSucc 3909747094, Int.ofNat 1788813623, Int.ofNat 1945925355, Int.ofNat 806062073, Int.ofNat 4108362996, Int.ofNat 721207784, Int.ofNat 2188348368,
    Int.negSucc 8078444, Int.negSucc 433096094, Int.negSucc 810044599, Int.negSucc 1069142457, Int.negSucc 554797112, Int.negSucc 385463733, Int.negSucc 88428296, Int.negSucc 25132315,
    Int.ofNat 8523236, Int.ofNat 6022681, Int.ofNat 2730354, Int.ofNat 885363, Int.ofNat 204270, Int.ofNat 37535, Int.ofNat 4732, Int.ofNat 114,
    Int.ofNat 2148, Int.negSucc 1434, Int.negSucc 1927, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13349774868, Int.negSucc 24069737298, Int.ofNat 26843516120, Int.negSucc 24348546470, Int.ofNat 27072348282, Int.negSucc 24540265838, Int.ofNat 26801319194, Int.negSucc 23969315341,
    Int.ofNat 25167342854, Int.negSucc 21812584661, Int.ofNat 21281635323, Int.negSucc 17426067590, Int.ofNat 14678866757, Int.negSucc 10816064665, Int.ofNat 5876586773, Int.negSucc 3049939998,
    Int.negSucc 3274980513, Int.ofNat 3798621960, Int.negSucc 9946567352, Int.ofNat 7524187646, Int.negSucc 11670214615, Int.ofNat 7252499597, Int.negSucc 8141257834, Int.ofNat 4345948082,
    Int.negSucc 2006033358, Int.ofNat 1464113655, Int.ofNat 2669957434, Int.ofNat 200080509, Int.ofNat 3505977658, Int.negSucc 57508461, Int.ofNat 1543753435, Int.negSucc 419057016,
    Int.negSucc 378140359, Int.negSucc 677983922, Int.negSucc 739090726, Int.negSucc 386265875, Int.negSucc 263880635, Int.negSucc 60487613, Int.negSucc 17628783, Int.ofNat 6394601,
    Int.ofNat 4534276, Int.ofNat 2093517, Int.ofNat 699040, Int.ofNat 163500, Int.ofNat 30469, Int.ofNat 5991, Int.negSucc 1742, Int.ofNat 2889,
    Int.negSucc 1242, Int.negSucc 1784, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r2_e0_M : List (List Int) := c2_LL_5_r2_e0_p0 ++ c2_LL_5_r2_e0_p1 ++ c2_LL_5_r2_e0_p2 ++ c2_LL_5_r2_e0_p3 ++ c2_LL_5_r2_e0_p4 ++ c2_LL_5_r2_e0_p5 ++ c2_LL_5_r2_e0_p6
private def c2_LL_5_r2_e0 : List (List Int) × Nat := (c2_LL_5_r2_e0_M, 45123949701444691)
private def c2_LL_5_r2 : List (List (List Int) × Nat) := [c2_LL_5_r2_e0]

private def c2_LL_5_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 2159535142064970, Int.negSucc 74160445793142762, Int.ofNat 218238493599159514, Int.negSucc 305163312024928652, Int.ofNat 261720138058435469, Int.negSucc 127787970913102359, Int.ofNat 649091940724336, Int.ofNat 55872515078273495,
    Int.negSucc 46939800574306274, Int.ofNat 14897141692481885, Int.ofNat 7095927004029250, Int.negSucc 12070186023338274, Int.ofNat 8187998370365427, Int.negSucc 3601812016591628, Int.ofNat 1114199210357339, Int.negSucc 246462525859090,
    Int.ofNat 38205137034631, Int.negSucc 3525378568198, Int.ofNat 73847639159, Int.negSucc 35950550624, Int.ofNat 10281864799, Int.ofNat 36897230652, Int.ofNat 45095346832, Int.ofNat 32353207051,
    Int.ofNat 19500184659, Int.negSucc 1332529586, Int.negSucc 15992372409, Int.negSucc 30636084080, Int.negSucc 31664786015, Int.negSucc 20219143510, Int.negSucc 8863330379, Int.ofNat 18983464884,
    Int.ofNat 25882518192, Int.ofNat 19071317323, Int.ofNat 19170062592, Int.negSucc 11183073591, Int.negSucc 28781183884, Int.negSucc 5115836416, Int.negSucc 8928641831, Int.negSucc 14492812158,
    Int.ofNat 33842714558, Int.ofNat 43195576096, Int.negSucc 27146976133, Int.negSucc 48772530730, Int.ofNat 10611087009, Int.ofNat 34560897125, Int.negSucc 684804323, Int.negSucc 17829746069,
    Int.negSucc 2090155042, Int.ofNat 7413843467, Int.ofNat 2003724853, Int.negSucc 2909111873, Int.negSucc 1450947393, Int.ofNat 1309830859, Int.ofNat 972680145, Int.negSucc 621159592,
    Int.negSucc 619027012, Int.ofNat 156107389, Int.ofNat 386327842, Int.ofNat 172437694, Int.negSucc 106319550, Int.negSucc 182619235, Int.negSucc 95072018, Int.negSucc 9329757,
    Int.ofNat 31609746, Int.ofNat 32704943, Int.ofNat 19852218, Int.ofNat 9320660, Int.ofNat 3243781, Int.ofNat 926913, Int.ofNat 154952, Int.ofNat 1759,
    Int.negSucc 16252, Int.negSucc 7707, Int.negSucc 2709, Int.negSucc 661, Int.negSucc 120, Int.negSucc 4, Int.ofNat 6, Int.ofNat 3
],
  [
    Int.negSucc 216450876408665073, Int.ofNat 507138425114334076, Int.negSucc 637763164199822613, Int.ofNat 648297007288745168, Int.negSucc 463465684982435060, Int.ofNat 178167700594312533, Int.ofNat 45672943194964469, Int.negSucc 122930314020959310,
    Int.ofNat 86582387425821642, Int.negSucc 20779789147329713, Int.negSucc 18342311007904710, Int.ofNat 24353020297428478, Int.negSucc 15332057493648525, Int.ofNat 6381879893630213, Int.negSucc 1862641729494721, Int.ofNat 382135505286148,
    Int.negSucc 52800776908503, Int.ofNat 3423515335158, Int.ofNat 151463225003, Int.ofNat 104204729209, Int.ofNat 75327280783, Int.ofNat 49723960537, Int.ofNat 55420047319, Int.ofNat 50291015514,
    Int.ofNat 40850546927, Int.ofNat 3309790945, Int.negSucc 28306965262, Int.negSucc 58281403303, Int.negSucc 67045488897, Int.negSucc 40641931869, Int.negSucc 19186893898, Int.ofNat 35647489132,
    Int.ofNat 59382264618, Int.ofNat 34876246964, Int.ofNat 37951142094, Int.negSucc 18810265636, Int.negSucc 66281864370, Int.negSucc 7574693912, Int.negSucc 12461673079, Int.negSucc 31854480691,
    Int.ofNat 69635982672, Int.ofNat 82834646181, Int.negSucc 56408661355, Int.negSucc 90376657067, Int.ofNat 18730336661, Int.ofNat 64505078524, Int.ofNat 3507940547, Int.negSucc 35480554460,
    Int.negSucc 7608532061, Int.ofNat 16848776083, Int.ofNat 4839094211, Int.negSucc 7464180648, Int.negSucc 2332535993, Int.ofNat 3076860103, Int.ofNat 1390091564, Int.negSucc 1069005595,
    Int.negSucc 1142108925, Int.ofNat 176961983, Int.ofNat 852379999, Int.ofNat 329012886, Int.negSucc 233799768, Int.negSucc 345830460, Int.negSucc 199529855, Int.negSucc 14118103,
    Int.ofNat 63521962, Int.ofNat 64403240, Int.ofNat 40318661, Int.ofNat 18056102, Int.ofNat 6643431, Int.ofNat 1743763, Int.ofNat 334572, Int.negSucc 7632,
    Int.negSucc 29691, Int.negSucc 16086, Int.negSucc 5180, Int.negSucc 1351, Int.negSucc 225, Int.negSucc 10, Int.ofNat 13, Int.ofNat 6
],
  [
    Int.ofNat 521517895180788608, Int.negSucc 985882560981329604, Int.ofNat 808638435604516008, Int.negSucc 523116067544449571, Int.ofNat 199687952213741475, Int.ofNat 52507927891839546, Int.negSucc 160287982987433892, Int.ofNat 137030269226800642,
    Int.negSucc 58098126583757246, Int.negSucc 5530255728827757, Int.ofNat 28611881440174171, Int.negSucc 23791611656145638, Int.ofNat 11969411005640037, Int.negSucc 4043129429466043, Int.ofNat 891956437989448, Int.negSucc 108147048263657,
    Int.negSucc 1295868085971, Int.ofNat 3664952219952, Int.negSucc 608831235404, Int.negSucc 73224277022, Int.ofNat 7830874604, Int.ofNat 68582964591, Int.ofNat 90655337172, Int.ofNat 65665167302,
    Int.ofNat 37892411991, Int.negSucc 5358255583, Int.negSucc 34468409414, Int.negSucc 62980768903, Int.negSucc 62813676969, Int.negSucc 38710208444, Int.negSucc 15254206584, Int.ofNat 40794240089,
    Int.ofNat 51711342971, Int.ofNat 37250594227, Int.ofNat 36961765085, Int.negSucc 25582247753, Int.negSucc 57275238071, Int.negSucc 8395583684, Int.negSucc 18641642138, Int.negSucc 26968891016,
    Int.ofNat 70535466047, Int.ofNat 83217739836, Int.negSucc 58162675906, Int.negSucc 95806413326, Int.ofNat 24474369826, Int.ofNat 68947282927, Int.negSucc 3438956027, Int.negSucc 36072731367,
    Int.negSucc 3051737542, Int.ofNat 15168656174, Int.ofNat 3447849651, Int.negSucc 5963986803, Int.negSucc 2658737170, Int.ofNat 2668680587, Int.ofNat 1863327874, Int.negSucc 1276518942,
    Int.negSucc 1221314717, Int.ofNat 346921238, Int.ofNat 777335705, Int.ofNat 324755649, Int.negSucc 223298646, Int.negSucc 364483638, Int.negSucc 185033621, Int.negSucc 14330305,
    Int.ofNat 64359700, Int.ofNat 65057709, Int.ofNat 39008594, Int.ofNat 18131864, Int.ofNat 6254664, Int.ofNat 1760493, Int.ofNat 286298, Int.negSucc 1920,
    Int.negSucc 32477, Int.negSucc 15114, Int.negSucc 5211, Int.negSucc 1259, Int.negSucc 223, Int.negSucc 5, Int.ofNat 13, Int.ofNat 7
],
  [
    Int.negSucc 385938011315228424, Int.ofNat 641508030238194528, Int.negSucc 315774872450699545, Int.negSucc 47864032607437096, Int.ofNat 292004635497911241, Int.negSucc 345901730244436952, Int.ofNat 249520280731327584, Int.negSucc 104419900346780114,
    Int.negSucc 2659283997394308, Int.ofNat 43448085974438954, Int.negSucc 38240745218215744, Int.ofNat 19465404333842804, Int.negSucc 5988351201887808, Int.ofNat 665049620455171, Int.ofNat 317010763488162, Int.negSucc 181292959383459,
    Int.ofNat 45870115337408, Int.negSucc 7170952224032, Int.ofNat 284960322566, Int.ofNat 202895606565, Int.ofNat 109331222020, Int.ofNat 66767523332, Int.ofNat 54557522363, Int.ofNat 42450141641,
    Int.ofNat 33080576393, Int.negSucc 2680311214, Int.negSucc 32472052202, Int.negSucc 59722276733, Int.negSucc 64960966768, Int.negSucc 37450065234, Int.negSucc 13708903218, Int.ofNat 39300715867,
    Int.ofNat 59103741232, Int.ofNat 34427416666, Int.ofNat 33785427901, Int.negSucc 23671622479, Int.negSucc 65136772062, Int.negSucc 6278329335, Int.negSucc 13143628340, Int.negSucc 27011436439,
    Int.ofNat 75049943055, Int.ofNat 76591121323, Int.negSucc 65327377228, Int.negSucc 86349929916, Int.ofNat 26711347418, Int.ofNat 62818701458, Int.negSucc 1271843437, Int.negSucc 35042599157,
    Int.negSucc 5534517881, Int.ofNat 16905740753, Int.ofNat 4130735688, Int.negSucc 7677628580, Int.negSucc 2077655105, Int.ofNat 3283807181, Int.ofNat 1252946228, Int.negSucc 1203059070,
    Int.negSucc 1071878222, Int.ofNat 247447653, Int.ofNat 846553483, Int.ofNat 298252915, Int.negSucc 257602184, Int.negSucc 344703405, Int.negSucc 187697368, Int.negSucc 6571438,
    Int.ofNat 66103068, Int.ofNat 63585367, Int.ofNat 38881512, Int.ofNat 17098965, Int.ofNat 6154064, Int.ofNat 1577603, Int.ofNat 282647, Int.negSucc 15664,
    Int.negSucc 30269, Int.negSucc 15266, Int.negSucc 4826, Int.negSucc 1214, Int.negSucc 194, Int.negSucc 4, Int.ofNat 13, Int.ofNat 6
],
  [
    Int.negSucc 189633043338969009, Int.ofNat 469755079856777946, Int.negSucc 660710735117430292, Int.ofNat 780434155152955565, Int.negSucc 709914067044532402, Int.ofNat 470594687877087032, Int.negSucc 189060377036198931, Int.negSucc 10984201948980114,
    Int.ofNat 87257472380614689, Int.negSucc 75937668279413572, Int.ofNat 37091107401514958, Int.negSucc 8688804271580181, Int.negSucc 1995373338359924, Int.ofNat 2761700327851560, Int.negSucc 1248438050575729, Int.ofNat 323427089827386,
    Int.negSucc 49448008511802, Int.ofNat 3573914884508, Int.ofNat 688628046222, Int.negSucc 176433801334, Int.negSucc 46308321198, Int.ofNat 45050338174, Int.ofNat 86963892853, Int.ofNat 67476879912,
    Int.ofNat 35181331095, Int.negSucc 12751006855, Int.negSucc 41295259989, Int.negSucc 67402892726, Int.negSucc 60849648869, Int.negSucc 33192843198, Int.negSucc 7848611498, Int.ofNat 48696372301,
    Int.ofNat 51269965025, Int.ofNat 34183581155, Int.ofNat 32444273439, Int.negSucc 34718770996, Int.negSucc 56010334918, Int.negSucc 3026916617, Int.negSucc 20630890449, Int.negSucc 20479848248,
    Int.ofNat 78236427211, Int.ofNat 72626937301, Int.negSucc 69024635227, Int.negSucc 89349606887, Int.ofNat 33798545928, Int.ofNat 67525969121, Int.negSucc 9451894146, Int.negSucc 36865228782,
    Int.ofNat 270805511, Int.ofNat 16033336433, Int.ofNat 1766885768, Int.negSucc 6357208479, Int.negSucc 1904417857, Int.ofNat 2798421630, Int.ofNat 1595053495, Int.negSucc 1367628020,
    Int.negSucc 1158947793, Int.ofNat 446126398, Int.ofNat 786283868, Int.ofNat 263697704, Int.negSucc 253847305, Int.negSucc 360399474, Int.negSucc 169403509, Int.negSucc 1804032,
    Int.ofNat 67403833, Int.ofNat 63810393, Int.ofNat 36917387, Int.ofNat 16646259, Int.ofNat 5590253, Int.ofNat 1499782, Int.ofNat 222002, Int.negSucc 16008,
    Int.negSucc 32060, Int.negSucc 14167, Int.negSucc 4618, Int.negSucc 1081, Int.negSucc 175, Int.ofNat 2, Int.ofNat 13, Int.ofNat 6
],
  [
    Int.ofNat 657971920305407438, Int.negSucc 1309150552437859788, Int.ofNat 1240899923666059178, Int.negSucc 1028233469884271891, Int.ofNat 665288471842849527, Int.negSucc 260128542127984430, Int.negSucc 42529123442411052, Int.ofNat 168913159061375545,
    Int.negSucc 151643802837982388, Int.ofNat 78078304376453488, Int.negSucc 17892075503759065, Int.negSucc 7539913565878883, Int.ofNat 9614084272977440, Int.negSucc 4882441646887592, Int.ofNat 1465687298496331, Int.negSucc 249355836539962,
    Int.ofNat 15833389488517, Int.ofNat 2303195273790, Int.negSucc 1234946057284, Int.ofNat 94213549919, Int.ofNat 205228644377, Int.ofNat 116815086461, Int.ofNat 61135236924, Int.ofNat 27513789868,
    Int.ofNat 15316643142, Int.negSucc 15827088446, Int.negSucc 40543023181, Int.negSucc 61327922301, Int.negSucc 59225185202, Int.negSucc 30294695517, Int.negSucc 2349576980, Int.ofNat 45631427897,
    Int.ofNat 56972914362, Int.ofNat 33107608994, Int.ofNat 24752630164, Int.negSucc 32824168998, Int.negSucc 61033734710, Int.negSucc 4055550192, Int.negSucc 14542034565, Int.negSucc 16302434820,
    Int.ofNat 84167457973, Int.ofNat 62375583546, Int.negSucc 81507437512, Int.negSucc 76569681586, Int.ofNat 41994333653, Int.ofNat 58190713440, Int.negSucc 10860613812, Int.negSucc 33397162393,
    Int.negSucc 1182279562, Int.ofNat 16588221891, Int.ofNat 2589310307, Int.negSucc 7887804938, Int.negSucc 1530031687, Int.ofNat 3609888014, Int.ofNat 969295038, Int.negSucc 1446852816,
    Int.negSucc 920498975, Int.ofNat 386190242, Int.ofNat 823630614, Int.ofNat 233735144, Int.negSucc 300493501, Int.negSucc 339573985, Int.negSucc 163501010, Int.ofNat 7753678,
    Int.ofNat 70377463, Int.ofNat 61649986, Int.ofNat 35990999, Int.ofNat 15269785, Int.ofNat 5248252, Int.ofNat 1279124, Int.ofNat 193150, Int.negSucc 28282,
    Int.negSucc 30547, Int.negSucc 13637, Int.negSucc 4155, Int.negSucc 972, Int.negSucc 140, Int.ofNat 5, Int.ofNat 14, Int.ofNat 6
],
  [
    Int.negSucc 598216743749600721, Int.ofNat 1125816215545821251, Int.negSucc 908615670629158897, Int.ofNat 560377356856268947, Int.negSucc 163420112211940895, Int.negSucc 152047400576678101, Int.ofNat 291241283413866107, Int.negSucc 259422193946133939,
    Int.ofNat 143758300333598680, Int.negSucc 38122190118312468, Int.negSucc 14453833875991126, Int.ofNat 22659924213668269, Int.negSucc 13406446703871593, Int.ofNat 4720762673384011, Int.negSucc 933993503582951, Int.ofNat 51346411793550,
    Int.ofNat 14988383965456, Int.negSucc 3076709295710, Int.ofNat 847149070476, Int.ofNat 270997682032, Int.negSucc 102202661666, Int.negSucc 27127882219, Int.ofNat 59089444004, Int.ofNat 63706307860,
    Int.ofNat 32081558922, Int.negSucc 22187740471, Int.negSucc 50030468270, Int.negSucc 72121548595, Int.negSucc 56270090817, Int.negSucc 23097979762, Int.ofNat 4166208495, Int.ofNat 59568585356,
    Int.ofNat 49692001680, Int.ofNat 27933728829, Int.ofNat 23762432222, Int.negSucc 47854282029, Int.negSucc 52677614603, Int.ofNat 5158102463, Int.negSucc 22544065873, Int.negSucc 8397595811,
    Int.ofNat 87903623965, Int.ofNat 51822168732, Int.negSucc 84263651690, Int.negSucc 74723339625, Int.ofNat 47588039196, Int.ofNat 62223268138, Int.negSucc 18617490046, Int.negSucc 36654535664,
    Int.ofNat 5472900553, Int.ofNat 16904279376, Int.negSucc 972244765, Int.negSucc 6847619627, Int.negSucc 597174966, Int.ofNat 2953366729, Int.ofNat 1085397391, Int.negSucc 1480211872,
    Int.negSucc 1016764153, Int.ofNat 593357011, Int.ofNat 783999552, Int.ofNat 161009743, Int.negSucc 299491761, Int.negSucc 347901249, Int.negSucc 142636119, Int.ofNat 17421530,
    Int.ofNat 71257893, Int.ofNat 61164573, Int.ofNat 33447693, Int.ofNat 14319650, Int.ofNat 4593368, Int.ofNat 1125286, Int.ofNat 134473, Int.negSucc 33028,
    Int.negSucc 30485, Int.negSucc 12498, Int.negSucc 3732, Int.negSucc 825, Int.negSucc 109, Int.ofNat 11, Int.ofNat 13, Int.ofNat 5
],
  [
    Int.ofNat 158058479669296562, Int.negSucc 250662637815628072, Int.ofNat 71603018871530512, Int.ofNat 163131028954977194, Int.negSucc 359843880741111854, Int.ofNat 432785423973702044, Int.negSucc 362073575363934585, Int.ofNat 207516922609364035,
    Int.negSucc 59924554784083621, Int.negSucc 23345843799118210, Int.ofNat 41953058629200586, Int.negSucc 28219883022783447, Int.ofNat 11446470712987054, Int.negSucc 2632766722874192, Int.ofNat 140273423664789, Int.ofNat 78955346614381,
    Int.negSucc 9498360511854, Int.negSucc 885120925288, Int.negSucc 582465862164, Int.negSucc 399784423888, Int.ofNat 161299344665, Int.ofNat 215310978754, Int.ofNat 101674874146, Int.ofNat 15096119715,
    Int.negSucc 13859495167, Int.negSucc 38319269056, Int.negSucc 52251660758, Int.negSucc 60994674059, Int.negSucc 47115532934, Int.negSucc 17956575226, Int.ofNat 15047951341, Int.ofNat 52693747671,
    Int.ofNat 50065275478, Int.ofNat 29951760623, Int.ofNat 10074377616, Int.negSucc 44780823318, Int.negSucc 50861978173, Int.negSucc 1513497876, Int.negSucc 16415107205, Int.ofNat 1563307588,
    Int.ofNat 92906521850, Int.ofNat 37622534761, Int.negSucc 100592221503, Int.negSucc 58243183246, Int.ofNat 62242745712, Int.ofNat 48496558988, Int.negSucc 24705803346, Int.negSucc 29196236975,
    Int.ofNat 5591734612, Int.ofNat 15104428790, Int.ofNat 45092833, Int.negSucc 7668999268, Int.negSucc 633473109, Int.ofNat 3865797885, Int.ofNat 529654595, Int.negSucc 1739256361,
    Int.negSucc 672554857, Int.ofNat 582501109, Int.ofNat 763220942, Int.ofNat 131661484, Int.negSucc 352442604, Int.negSucc 325089268, Int.negSucc 126614042, Int.ofNat 27143543,
    Int.ofNat 74676317, Int.ofNat 58107849, Int.ofNat 31681370, Int.ofNat 12746375, Int.ofNat 4063914, Int.ofNat 908219, Int.ofNat 90139, Int.negSucc 40128,
    Int.negSucc 29312, Int.negSucc 11293, Int.negSucc 3253, Int.negSucc 676, Int.negSucc 77, Int.ofNat 15, Int.ofNat 13, Int.ofNat 5
]
]

private def c2_LL_5_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 213292097042420740, Int.negSucc 449694138462698647, Int.ofNat 502258754523910077, Int.negSucc 539519610254663114, Int.ofNat 510490083618286374, Int.negSucc 393867482449073941, Int.ofNat 220948739041725764, Int.negSucc 58057779031626633,
    Int.negSucc 40511211736393914, Int.ofNat 65964206530406412, Int.negSucc 47807142221892599, Int.ofNat 21629369355199143, Int.negSucc 5655406252393478, Int.ofNat 310525263744848, Int.ofNat 273327174674039, Int.negSucc 40515760405533,
    Int.negSucc 16607325144400, Int.ofNat 148135298816, Int.ofNat 1340292592019, Int.ofNat 828330550257, Int.ofNat 113233408039, Int.negSucc 109934976216, Int.negSucc 33611462395, Int.ofNat 30066831060,
    Int.ofNat 25557974238, Int.negSucc 28403458288, Int.negSucc 54901533795, Int.negSucc 72088466842, Int.negSucc 47328934698, Int.negSucc 7867501061, Int.ofNat 19386527132, Int.ofNat 68885864260,
    Int.ofNat 45971197470, Int.ofNat 17466091437, Int.ofNat 9711251658, Int.negSucc 60745944295, Int.negSucc 45871578751, Int.ofNat 14136123427, Int.negSucc 21806889224, Int.ofNat 10321571565,
    Int.ofNat 93903876090, Int.ofNat 17823355928, Int.negSucc 98503945933, Int.negSucc 47423368380, Int.ofNat 62308967517, Int.ofNat 49103732842, Int.negSucc 29031678485, Int.negSucc 33135625834,
    Int.ofNat 11661373906, Int.ofNat 16824830419, Int.negSucc 4446965680, Int.negSucc 7136095465, Int.ofNat 1223253167, Int.ofNat 3031756546, Int.ofNat 284142890, Int.negSucc 1553780752,
    Int.negSucc 747888554, Int.ofNat 756520267, Int.ofNat 744953132, Int.ofNat 19985691, Int.negSucc 350852008, Int.negSucc 319912086, Int.negSucc 104612177, Int.ofNat 40568061,
    Int.ofNat 74247002, Int.ofNat 56506547, Int.ofNat 28710104, Int.ofNat 11392144, Int.ofNat 3414809, Int.ofNat 712354, Int.ofNat 46364, Int.negSucc 46259,
    Int.negSucc 27090, Int.negSucc 10154, Int.negSucc 2697, Int.negSucc 541, Int.negSucc 44, Int.ofNat 19, Int.ofNat 12, Int.ofNat 4
],
  [
    Int.negSucc 274442353763723387, Int.ofNat 538835117342133521, Int.negSucc 502105029033562763, Int.ofNat 424828184123753414, Int.negSucc 301555196480676210, Int.ofNat 150755452060901510, Int.negSucc 13334977229961287, Int.negSucc 71025411379996316,
    Int.ofNat 90722616236834465, Int.negSucc 66809761991146303, Int.ofNat 32480589983216375, Int.negSucc 9341501234476967, Int.ofNat 499855342872846, Int.ofNat 663733541201437, Int.negSucc 130549883193773, Int.negSucc 63051894748256,
    Int.ofNat 15030614604322, Int.ofNat 8538500805237, Int.negSucc 573732924186, Int.negSucc 1303482629735, Int.negSucc 291827591161, Int.ofNat 218148993845, Int.ofNat 197045194693, Int.ofNat 41749453638,
    Int.negSucc 42616116182, Int.negSucc 70283093872, Int.negSucc 67735114733, Int.negSucc 57362194374, Int.negSucc 26191786016, Int.ofNat 379155111, Int.ofNat 36983706880, Int.ofNat 57872145471,
    Int.ofNat 35060146010, Int.ofNat 23259249546, Int.negSucc 9765730796, Int.negSucc 56628121293, Int.negSucc 31736276186, Int.ofNat 948033363, Int.negSucc 17569918958, Int.ofNat 26365336678,
    Int.ofNat 94003055284, Int.ofNat 1068594922, Int.negSucc 114028470755, Int.negSucc 29163479506, Int.ofNat 81821416583, Int.ofNat 31754825209, Int.negSucc 40515767165, Int.negSucc 21055089374,
    Int.ofNat 14308430028, Int.ofNat 11546022502, Int.negSucc 3525964277, Int.negSucc 6459727862, Int.ofNat 636857429, Int.ofNat 3759611346, Int.negSucc 56130924, Int.negSucc 1965715477,
    Int.negSucc 321372349, Int.ofNat 806183993, Int.ofNat 641338933, Int.negSucc 7928490, Int.negSucc 397742098, Int.negSucc 294535319, Int.negSucc 78223174, Int.ofNat 48718834,
    Int.ofNat 76831461, Int.ofNat 52492000, Int.ofNat 26143226, Int.ofNat 9802800, Int.ofNat 2784429, Int.ofNat 536243, Int.negSucc 574, Int.negSucc 46304,
    Int.negSucc 25791, Int.negSucc 8488, Int.negSucc 2256, Int.negSucc 388, Int.negSucc 20, Int.ofNat 22, Int.ofNat 11, Int.ofNat 4
],
  [
    Int.ofNat 129345997642671029, Int.negSucc 241673185608139947, Int.ofNat 191542985065227180, Int.negSucc 113510889026939466, Int.ofNat 21910792860502023, Int.ofNat 59245045557971584, Int.negSucc 105646644173388718, Int.ofNat 107678309132179401,
    Int.negSucc 77369583654470569, Int.ofNat 39040149618582095, Int.negSucc 11900798841884140, Int.ofNat 501424419897986, Int.ofNat 1192912377437727, Int.negSucc 278507175037978, Int.negSucc 150502484792369, Int.ofNat 63242379573895,
    Int.ofNat 21398151331008, Int.negSucc 11064318851130, Int.negSucc 3871688545383, Int.ofNat 1428325547810, Int.ofNat 998783221390, Int.ofNat 71075283239, Int.negSucc 164617362539, Int.negSucc 82778983398,
    Int.negSucc 9419467269, Int.negSucc 29015895142, Int.negSucc 46209851546, Int.negSucc 58371262051, Int.negSucc 31575529640, Int.ofNat 11685153489, Int.ofNat 34524220289, Int.ofNat 69089953029,
    Int.ofNat 38911721656, Int.ofNat 2883499825, Int.negSucc 10047403415, Int.negSucc 66292511084, Int.negSucc 34443502387, Int.ofNat 20056116484, Int.negSucc 14665994047, Int.ofNat 34896596312,
    Int.ofNat 87795969481, Int.negSucc 29212216783, Int.negSucc 103140263692, Int.negSucc 4777740316, Int.ofNat 71931950186, Int.ofNat 24450880854, Int.negSucc 37216815895, Int.negSucc 23551383251,
    Int.ofNat 17022476668, Int.ofNat 14442373030, Int.negSucc 7831588267, Int.negSucc 6750861988, Int.ofNat 3286929477, Int.ofNat 2883157132, Int.negSucc 784738798, Int.negSucc 1506896806,
    Int.negSucc 315301386, Int.ofNat 885065533, Int.ofNat 637578816, Int.negSucc 146550541, Int.negSucc 392975059, Int.negSucc 269828855, Int.negSucc 56940100, Int.ofNat 63477859,
    Int.ofNat 74424687, Int.ofNat 49420231, Int.ofNat 22995328, Int.ofNat 8206540, Int.ofNat 2232175, Int.ofNat 338981, Int.negSucc 22002, Int.negSucc 50878,
    Int.negSucc 21849, Int.negSucc 7396, Int.negSucc 1689, Int.negSucc 283, Int.ofNat 5, Int.ofNat 22, Int.ofNat 10, Int.ofNat 3
],
  [
    Int.ofNat 12365536655167440, Int.negSucc 33587519982616752, Int.ofNat 57475638748202345, Int.negSucc 88365688380265005, Int.ofNat 113957450259909723, Int.negSucc 121831086619559769, Int.ofNat 106346904616670423, Int.negSucc 73403154766307256,
    Int.ofNat 37419168212564837, Int.negSucc 11638991422710207, Int.ofNat 156257489990865, Int.ofNat 1621438818078036, Int.negSucc 393244065197391, Int.negSucc 271911350251430, Int.ofNat 146491320067854, Int.ofNat 36893363921776,
    Int.negSucc 38265519261545, Int.negSucc 3943340272367, Int.ofNat 7898427152580, Int.ofNat 1034966167381, Int.negSucc 1315212400593, Int.negSucc 386024319724, Int.ofNat 186978674170, Int.ofNat 145459892487,
    Int.negSucc 20341441727, Int.negSucc 93896505637, Int.negSucc 84870713905, Int.negSucc 52808133583, Int.ofNat 2074500598, Int.ofNat 23326541677, Int.ofNat 58225904317, Int.ofNat 58728509221,
    Int.ofNat 10707929554, Int.ofNat 10655253575, Int.negSucc 31184578274, Int.negSucc 63770738841, Int.negSucc 3985348648, Int.ofNat 3970836240, Int.negSucc 15063874540, Int.ofNat 53576604053,
    Int.ofNat 77421689940, Int.negSucc 43714143907, Int.negSucc 108751137623, Int.ofNat 9413995949, Int.ofNat 90581644610, Int.ofNat 7978035043, Int.negSucc 52993765012, Int.negSucc 8613251196,
    Int.ofNat 23087748392, Int.ofNat 5437258080, Int.negSucc 7684773453, Int.negSucc 3793858027, Int.ofNat 2183352735, Int.ofNat 2958545517, Int.negSucc 729716048, Int.negSucc 1957292511,
    Int.ofNat 111875867, Int.ofNat 996645262, Int.ofNat 440770547, Int.negSucc 174421763, Int.negSucc 416434316, Int.negSucc 242117962, Int.negSucc 22469331, Int.ofNat 68435222,
    Int.ofNat 74709267, Int.ofNat 44636334, Int.ofNat 19814606, Int.ofNat 6790419, Int.ofNat 1604186, Int.ofNat 227356, Int.negSucc 60048, Int.negSucc 44503,
    Int.negSucc 20188, Int.negSucc 5630, Int.negSucc 1331, Int.negSucc 158, Int.ofNat 16, Int.ofNat 22, Int.ofNat 9, Int.ofNat 2
],
  [
    Int.negSucc 59319573144592512, Int.ofNat 119343144989985976, Int.negSucc 119976358487025287, Int.ofNat 116713652909732991, Int.negSucc 105297195781918336, Int.ofNat 83962888033655210, Int.negSucc 55822766952203679, Int.ofNat 28250439350061243,
    Int.negSucc 8637820067602337, Int.negSucc 345717100699532, Int.ofNat 1651197261471565, Int.negSucc 347935422508134, Int.negSucc 392287079023474, Int.ofNat 225298552038895, Int.ofNat 56842209202098, Int.negSucc 81367968885629,
    Int.ofNat 2269239187191, Int.ofNat 20625686819531, Int.negSucc 2778655462848, Int.negSucc 4422198445997, Int.ofNat 558811119502, Int.ofNat 1035043246419, Int.ofNat 72409255564, Int.negSucc 233926828044,
    Int.negSucc 131211182691, Int.negSucc 49621072362, Int.negSucc 20271861510, Int.negSucc 19404897982, Int.negSucc 4694536148, Int.ofNat 32486546026, Int.ofNat 44664249730, Int.ofNat 51113325253,
    Int.ofNat 26615902281, Int.negSucc 13098632070, Int.negSucc 33207850266, Int.negSucc 56097725971, Int.negSucc 18026748006, Int.ofNat 18251023454, Int.ofNat 2007791329, Int.ofNat 59787494207,
    Int.ofNat 60765627490, Int.negSucc 80831917691, Int.negSucc 88002169050, Int.ofNat 48915558917, Int.ofNat 68758678060, Int.negSucc 11888858096, Int.negSucc 38458727002, Int.negSucc 6181906664,
    Int.ofNat 18879614925, Int.ofNat 8449977318, Int.negSucc 9703029260, Int.negSucc 5132728412, Int.ofNat 4966107530, Int.ofNat 2333244850, Int.negSucc 1935237782, Int.negSucc 1254882687,
    Int.ofNat 268859581, Int.ofNat 914300020, Int.ofNat 435779116, Int.negSucc 311607153, Int.negSucc 406313828, Int.negSucc 195165975, Int.negSucc 4203644, Int.ofNat 81038078,
    Int.ofNat 70107736, Int.ofNat 40020510, Int.ofNat 16822824, Int.ofNat 5168273, Int.ofNat 1212935, Int.ofNat 64413, Int.negSucc 59259, Int.negSucc 45922,
    Int.negSucc 15539, Int.negSucc 4669, Int.negSucc 862, Int.negSucc 92, Int.ofNat 31, Int.ofNat 20, Int.ofNat 8, Int.ofNat 2
],
  [
    Int.ofNat 43320264160765491, Int.negSucc 84541954773991474, Int.ofNat 78012441790569145, Int.negSucc 66707820222449417, Int.ofNat 51061957456840385, Int.negSucc 33136505424463886, Int.ofNat 16525941669785975, Int.negSucc 4814292775794586,
    Int.negSucc 576145427293343, Int.ofNat 1205555080151533, Int.negSucc 138192190927776, Int.negSucc 443775155726578, Int.ofNat 235167056748536, Int.ofNat 88593276485920, Int.negSucc 125040347518524, Int.ofNat 11035912148783,
    Int.ofNat 38210298021376, Int.negSucc 12338238078868, Int.negSucc 8519019488532, Int.ofNat 4319735952706, Int.ofNat 1961471557812, Int.negSucc 935769115453, Int.negSucc 558310164202, Int.ofNat 91378743380,
    Int.ofNat 101550725469, Int.negSucc 41414590274, Int.negSucc 79897396730, Int.negSucc 52072372662, Int.ofNat 26476918704, Int.ofNat 44014054437, Int.ofNat 67958135054, Int.ofNat 53808096208,
    Int.negSucc 18105251122, Int.negSucc 9624246692, Int.negSucc 46354959213, Int.negSucc 60555620364, Int.ofNat 25263160675, Int.ofNat 9820895553, Int.negSucc 4473665235, Int.ofNat 71985898848,
    Int.ofNat 34428036072, Int.negSucc 84672726673, Int.negSucc 71079741919, Int.ofNat 49469971943, Int.ofNat 75463620594, Int.negSucc 18561789606, Int.negSucc 53745821162, Int.ofNat 6064369644,
    Int.ofNat 28120601480, Int.negSucc 2433603204, Int.negSucc 11191059172, Int.ofNat 262126830, Int.ofNat 3669207141, Int.ofNat 1266039367, Int.negSucc 1353365922, Int.negSucc 1535321450,
    Int.ofNat 558764057, Int.ofNat 1063180965, Int.ofNat 165889841, Int.negSucc 340200014, Int.negSucc 389149324, Int.negSucc 166500804, Int.ofNat 32797188, Int.ofNat 81634272,
    Int.ofNat 66975949, Int.ofNat 34933740, Int.ofNat 13388045, Int.ofNat 4081928, Int.ofNat 682531, Int.ofNat 21042, Int.negSucc 82120, Int.negSucc 35839,
    Int.negSucc 13650, Int.negSucc 3160, Int.negSucc 616, Int.negSucc 13, Int.ofNat 33, Int.ofNat 19, Int.ofNat 6, Int.ofNat 1
],
  [
    Int.negSucc 18207455146694053, Int.ofNat 34795034171652066, Int.negSucc 30136426109989104, Int.ofNat 23110454446575339, Int.negSucc 14966704595113538, Int.ofNat 7411206060179225, Int.negSucc 2056130411679804, Int.negSucc 394823158807957,
    Int.ofNat 572512200365486, Int.ofNat 66462610764378, Int.negSucc 365855541828610, Int.ofNat 148978707844021, Int.ofNat 125862779946623, Int.negSucc 143089266179804, Int.ofNat 9864246010641, Int.ofNat 56836574047005,
    Int.negSucc 24538321247626, Int.negSucc 12728667508622, Int.ofNat 11287952207222, Int.ofNat 1947716350503, Int.negSucc 3395243455785, Int.negSucc 349848367923, Int.ofNat 836852603237, Int.ofNat 124425087783,
    Int.negSucc 246092656499, Int.negSucc 154900634838, Int.negSucc 18200218502, Int.ofNat 41362711283, Int.ofNat 39332183728, Int.ofNat 50546746149, Int.ofNat 46332390869, Int.ofNat 10762150251,
    Int.ofNat 5604572609, Int.negSucc 24745107296, Int.negSucc 52920682983, Int.negSucc 25894392925, Int.ofNat 2811061184, Int.ofNat 7105406573, Int.ofNat 26344193193, Int.ofNat 71915635723,
    Int.ofNat 10258424152, Int.negSucc 115813692336, Int.negSucc 46977849913, Int.ofNat 96672987422, Int.ofNat 47029128238, Int.negSucc 51756225452, Int.negSucc 28847047041, Int.ofNat 16945827350,
    Int.ofNat 14721326503, Int.negSucc 1327576400, Int.negSucc 8430134392, Int.negSucc 1945493013, Int.ofNat 5329877767, Int.ofNat 1266678899, Int.negSucc 2768781507, Int.negSucc 749310279,
    Int.ofNat 897686454, Int.ofNat 783481437, Int.ofNat 139413052, Int.negSucc 434533491, Int.negSucc 371721455, Int.negSucc 101431276, Int.ofNat 45564282, Int.ofNat 88409312,
    Int.ofNat 60575419, Int.ofNat 29163647, Int.ofNat 10896354, Int.ofNat 2659063, Int.ofNat 472900, Int.negSucc 87232, Int.negSucc 65902, Int.negSucc 34311,
    Int.negSucc 9419, Int.negSucc 2428, Int.negSucc 303, Int.ofNat 14, Int.ofNat 38, Int.ofNat 15, Int.ofNat 5, Int.ofNat 1
],
  [
    Int.ofNat 5006549435944179, Int.negSucc 9353619576214570, Int.ofNat 7542968784709854, Int.negSucc 5057951519828977, Int.ofNat 2573229215006752, Int.negSucc 739538789617285, Int.negSucc 111342620867257, Int.ofNat 145911735321406,
    Int.ofNat 108204906606141, Int.negSucc 186633219815116, Int.ofNat 23438474938129, Int.ofNat 137136695625288, Int.negSucc 115699337538845, Int.negSucc 9362509929566, Int.ofNat 69666132198397, Int.negSucc 30970681610200,
    Int.negSucc 17730168172947, Int.ofNat 19642133408334, Int.ofNat 750008745052, Int.negSucc 7022917916899, Int.ofNat 1039049553385, Int.ofNat 2032172985611, Int.negSucc 439122778165, Int.negSucc 628966573316,
    Int.negSucc 24543044187, Int.ofNat 113505336343, Int.ofNat 26340837306, Int.negSucc 33600062717, Int.ofNat 28550114833, Int.ofNat 46739292361, Int.ofNat 50315312676, Int.ofNat 41137403208,
    Int.negSucc 37525077013, Int.negSucc 34852781497, Int.negSucc 45124943217, Int.negSucc 42319136233, Int.ofNat 41634106581, Int.ofNat 20862595385, Int.ofNat 16403971763, Int.ofNat 65640677335,
    Int.negSucc 32460846267, Int.negSucc 101511377562, Int.ofNat 2110524176, Int.ofNat 75401497448, Int.ofNat 28038185603, Int.negSucc 38442331811, Int.negSucc 34530442359, Int.ofNat 17743501052,
    Int.ofNat 24443958018, Int.negSucc 9370576859, Int.negSucc 12002353815, Int.ofNat 4618487081, Int.ofNat 4463697080, Int.negSucc 1096654415, Int.negSucc 1702343816, Int.negSucc 623756054,
    Int.ofNat 897328340, Int.ofNat 911743553, Int.negSucc 143102640, Int.negSucc 460112450, Int.negSucc 305726301, Int.negSucc 74618384, Int.ofNat 76984580, Int.ofNat 84347359,
    Int.ofNat 53866213, Int.ofNat 24433052, Int.ofNat 7681325, Int.ofNat 1981914, Int.ofNat 100138, Int.negSucc 77425, Int.negSucc 73887, Int.negSucc 23944,
    Int.negSucc 7682, Int.negSucc 1385, Int.negSucc 170, Int.ofNat 51, Int.ofNat 32, Int.ofNat 13, Int.ofNat 3, Int.ofNat 0
]
]

private def c2_LL_5_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 939244796782071, Int.ofNat 1704911963206117, Int.negSucc 1251376866043789, Int.ofNat 690767936665812, Int.negSucc 226882688220509, Int.negSucc 8897572536502, Int.ofNat 29291971004375, Int.ofNat 28560100956503,
    Int.negSucc 27338668251999, Int.negSucc 47465039848020, Int.ofNat 97816583213668, Int.negSucc 53193763194534, Int.negSucc 35010071698283, Int.ofNat 67010102899385, Int.negSucc 23891863987821, Int.negSucc 24195110880610,
    Int.ofNat 25493201201282, Int.ofNat 80630745410, Int.negSucc 11083733306091, Int.ofNat 3487375973488, Int.ofNat 3277834203672, Int.negSucc 1824148018393, Int.negSucc 937456510920, Int.ofNat 521074203047,
    Int.ofNat 223680953178, Int.negSucc 158750809541, Int.negSucc 116833178900, Int.ofNat 51900389095, Int.ofNat 87431206688, Int.ofNat 62967917132, Int.ofNat 43747547478, Int.negSucc 38983539730,
    Int.negSucc 27395517230, Int.negSucc 26256759823, Int.negSucc 58103710420, Int.ofNat 16230764970, Int.ofNat 26437479150, Int.negSucc 6578224097, Int.ofNat 46492405934, Int.ofNat 52851829389,
    Int.negSucc 50725547085, Int.negSucc 103631861832, Int.ofNat 12996951540, Int.ofNat 108809678167, Int.ofNat 9202721512, Int.negSucc 76042090492, Int.negSucc 9103729925, Int.ofNat 37393914285,
    Int.ofNat 4410897145, Int.negSucc 12433663582, Int.negSucc 3302997607, Int.ofNat 2371420703, Int.ofNat 3579925730, Int.negSucc 218537222, Int.negSucc 2765016308, Int.negSucc 37987712,
    Int.ofNat 1353662994, Int.ofNat 469928498, Int.negSucc 203040846, Int.negSucc 471345245, Int.negSucc 280173913, Int.negSucc 4000766, Int.ofNat 82205593, Int.ofNat 82922430,
    Int.ofNat 46672302, Int.ofNat 18359934, Int.ofNat 5939774, Int.ofNat 926183, Int.ofNat 45716, Int.negSucc 130631, Int.negSucc 52082, Int.negSucc 20944,
    Int.negSucc 4618, Int.negSucc 933, Int.negSucc 9, Int.ofNat 51, Int.ofNat 31, Int.ofNat 10, Int.ofNat 2, Int.ofNat 0
],
  [
    Int.ofNat 107815223979537, Int.negSucc 184402220421682, Int.ofNat 107371709871106, Int.negSucc 24915994202002, Int.negSucc 25726550255191, Int.ofNat 34757544015823, Int.negSucc 24583703797642, Int.ofNat 24091978023974,
    Int.negSucc 35451320474902, Int.ofNat 31839900971083, Int.ofNat 3305401823346, Int.negSucc 43052879534413, Int.ofNat 44546584591779, Int.negSucc 5298332285739, Int.negSucc 28935117645194, Int.ofNat 24460863518480,
    Int.ofNat 2317497997009, Int.negSucc 14525130126485, Int.ofNat 5599691498590, Int.ofNat 4500223459201, Int.negSucc 3810259867415, Int.negSucc 891353782480, Int.ofNat 1453951060516, Int.ofNat 84969231652,
    Int.negSucc 542750757147, Int.negSucc 85699125130, Int.ofNat 183496674242, Int.ofNat 85618720225, Int.ofNat 27340340007, Int.ofNat 19217795970, Int.negSucc 7486551093, Int.ofNat 12199301070,
    Int.negSucc 31009591157, Int.negSucc 52384686880, Int.negSucc 21772534745, Int.negSucc 8677810704, Int.ofNat 31807450518, Int.ofNat 34214114376, Int.ofNat 39340076299, Int.ofNat 24786210495,
    Int.negSucc 96485663013, Int.negSucc 75466826047, Int.ofNat 87094923441, Int.ofNat 70206326459, Int.negSucc 41778445780, Int.negSucc 40538032681, Int.ofNat 4748278377, Int.ofNat 19750526149,
    Int.ofNat 9198847490, Int.negSucc 11353970829, Int.negSucc 8178824039, Int.ofNat 7115973546, Int.ofNat 3828240162, Int.negSucc 3275373902, Int.negSucc 1526666076, Int.ofNat 599702438,
    Int.ofNat 979415552, Int.ofNat 505471948, Int.negSucc 407676977, Int.negSucc 484114143, Int.negSucc 174910958, Int.ofNat 16777400, Int.ofNat 100072540, Int.ofNat 75108477,
    Int.ofNat 37513663, Int.ofNat 14636128, Int.ofNat 3385031, Int.ofNat 635159, Int.negSucc 160862, Int.negSucc 93431, Int.negSucc 50373, Int.negSucc 12892,
    Int.negSucc 3371, Int.negSucc 366, Int.ofNat 33, Int.ofNat 60, Int.ofNat 23, Int.ofNat 8, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 1429065762203, Int.negSucc 6271765364910, Int.ofNat 13516045719790, Int.negSucc 18386260602550, Int.ofNat 16858339512974, Int.negSucc 10555681247779, Int.ofNat 4180539691724, Int.ofNat 1083188391606,
    Int.negSucc 8796753548442, Int.ofNat 20167369738391, Int.negSucc 25450433601211, Int.ofNat 13354127069942, Int.ofNat 11630659661500, Int.negSucc 25969268945107, Int.ofNat 15251337125486, Int.ofNat 7261547950459,
    Int.negSucc 15655200044864, Int.ofNat 5449392245985, Int.ofNat 5930891882789, Int.negSucc 5612376557437, Int.negSucc 708918886951, Int.ofNat 2600637606073, Int.negSucc 432705459784, Int.negSucc 998234243506,
    Int.ofNat 188996765683, Int.ofNat 359043323285, Int.negSucc 33854815991, Int.negSucc 57942402454, Int.ofNat 51883705942, Int.ofNat 46277726351, Int.ofNat 46362585875, Int.negSucc 58128040553,
    Int.negSucc 64273818228, Int.negSucc 17644729665, Int.negSucc 39572688213, Int.ofNat 46376798822, Int.ofNat 48206352309, Int.negSucc 8134846714, Int.ofNat 42549683830, Int.negSucc 6374026922,
    Int.negSucc 90495980991, Int.negSucc 25766949066, Int.ofNat 66315881920, Int.ofNat 58734288776, Int.negSucc 29302806068, Int.negSucc 61437850438, Int.ofNat 12198726089, Int.ofNat 41404541318,
    Int.negSucc 7579296778, Int.negSucc 19195300404, Int.ofNat 3964177877, Int.ofNat 6136110820, Int.negSucc 128725485, Int.negSucc 1654203449, Int.negSucc 1598849293, Int.ofNat 682002138,
    Int.ofNat 1377336394, Int.ofNat 28511979, Int.negSucc 489012299, Int.negSucc 395940292, Int.negSucc 143885673, Int.ofNat 74855835, Int.ofNat 97082268, Int.ofNat 65827039,
    Int.ofNat 30885168, Int.ofNat 9306039, Int.ofNat 2455406, Int.ofNat 745, Int.negSucc 119266, Int.negSucc 107064, Int.negSucc 31382, Int.negSucc 10053,
    Int.negSucc 1628, Int.negSucc 164, Int.ofNat 89, Int.ofNat 47, Int.ofNat 19, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1435079974299, Int.negSucc 2857931545888, Int.ofNat 3280903107385, Int.negSucc 4451323583727, Int.ofNat 6421826817788, Int.negSucc 8102877929493, Int.ofNat 8942638728129, Int.negSucc 8495457753889,
    Int.ofNat 6827541414374, Int.negSucc 2049437974286, Int.negSucc 6201191240619, Int.ofNat 14435566227152, Int.negSucc 14016794126935, Int.ofNat 2533780791377, Int.ofNat 11031156518874, Int.negSucc 12807952376681,
    Int.ofNat 2327970699129, Int.ofNat 7320863822981, Int.negSucc 6179819795515, Int.negSucc 964004350988, Int.ofNat 3665594885197, Int.negSucc 1055404646799, Int.negSucc 1448863486797, Int.ofNat 728847817391,
    Int.ofNat 452665932869, Int.negSucc 308062103940, Int.negSucc 98775660334, Int.ofNat 163258940257, Int.ofNat 95665257154, Int.ofNat 13075864721, Int.negSucc 79968439143, Int.negSucc 48606530977,
    Int.negSucc 2386318295, Int.negSucc 42296281496, Int.ofNat 16041121285, Int.ofNat 33321342134, Int.ofNat 331620029, Int.ofNat 36123312977, Int.ofNat 40193564559, Int.negSucc 36528432183,
    Int.negSucc 106028081741, Int.negSucc 9021622262, Int.ofNat 127497277801, Int.ofNat 30078716331, Int.negSucc 95436108912, Int.negSucc 21076568345, Int.ofNat 46894135073, Int.ofNat 9259615528,
    Int.negSucc 13166561594, Int.negSucc 5790634539, Int.ofNat 90318941, Int.ofNat 5593398395, Int.ofNat 1493092716, Int.negSucc 3983308658, Int.negSucc 722664061, Int.ofNat 1636891391,
    Int.ofNat 707099279, Int.negSucc 64587069, Int.negSucc 533739500, Int.negSucc 385253636, Int.negSucc 28542679, Int.ofNat 85103206, Int.ofNat 97482157, Int.ofNat 56351694,
    Int.ofNat 21403037, Int.ofNat 6978890, Int.ofNat 796428, Int.negSucc 16313, Int.negSucc 197436, Int.negSucc 67179, Int.negSucc 26332, Int.negSucc 5229,
    Int.negSucc 968, Int.ofNat 59, Int.ofNat 81, Int.ofNat 44, Int.ofNat 12, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 780919923438, Int.ofNat 1583350256503, Int.negSucc 1300277414816, Int.ofNat 1028225009907, Int.negSucc 267847031058, Int.negSucc 716531053346, Int.ofNat 2322395062888, Int.negSucc 3888794595949,
    Int.ofNat 5593319373206, Int.negSucc 6352981760345, Int.ofNat 5443655329272, Int.negSucc 1037361624368, Int.negSucc 5350415034064, Int.ofNat 9468658731924, Int.negSucc 6279992476907, Int.negSucc 2101292707101,
    Int.ofNat 7569932066592, Int.negSucc 4819675063643, Int.negSucc 1942231997415, Int.ofNat 4274562333208, Int.negSucc 1295111896392, Int.negSucc 1882622919038, Int.ofNat 1311210353027, Int.ofNat 470910050157,
    Int.negSucc 709106582299, Int.negSucc 11286048006, Int.ofNat 338327654983, Int.ofNat 62431200575, Int.negSucc 60438329811, Int.negSucc 71943548160, Int.ofNat 18559608880, Int.negSucc 7940803756,
    Int.negSucc 67446426256, Int.negSucc 3840165295, Int.negSucc 894624922, Int.ofNat 38036322091, Int.ofNat 55497222874, Int.ofNat 8903941886, Int.ofNat 4246170128, Int.negSucc 78039108039,
    Int.negSucc 75442149213, Int.ofNat 86722209596, Int.ofNat 78735618398, Int.negSucc 42630785516, Int.negSucc 45327689758, Int.negSucc 1963071965, Int.ofNat 21249485423, Int.ofNat 19183955724,
    Int.negSucc 12947269164, Int.negSucc 15342786086, Int.ofNat 8861327887, Int.ofNat 6844492213, Int.negSucc 4023760419, Int.negSucc 2253952473, Int.ofNat 414176394, Int.ofNat 1084639068,
    Int.ofNat 843600848, Int.negSucc 393441343, Int.negSucc 597932878, Int.negSucc 224104375, Int.negSucc 76102, Int.ofNat 115004649, Int.ofNat 87922332, Int.ofNat 42569011,
    Int.ofNat 16553403, Int.ofNat 3187304, Int.ofNat 527431, Int.negSucc 297732, Int.negSucc 124604, Int.negSucc 62069, Int.negSucc 14163, Int.negSucc 3447,
    Int.negSucc 227, Int.ofNat 97, Int.ofNat 87, Int.ofNat 29, Int.ofNat 10, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1021984545560, Int.ofNat 2173140764058, Int.negSucc 2072117187818, Int.ofNat 2206745752538, Int.negSucc 2043950526208, Int.ofNat 2011911547883, Int.negSucc 1479878515331, Int.ofNat 850476500679,
    Int.ofNat 472521690292, Int.negSucc 1935767888053, Int.ofNat 3740529677039, Int.negSucc 4568975040695, Int.ofNat 3497138038479, Int.ofNat 276005831642, Int.negSucc 4517526539061, Int.ofNat 5500959658085,
    Int.negSucc 1820120030666, Int.negSucc 3168637940786, Int.ofNat 4018379540380, Int.negSucc 808470274564, Int.negSucc 2295516886450, Int.ofNat 1650356666023, Int.ofNat 513617823507, Int.negSucc 1096780219224,
    Int.ofNat 151165253959, Int.ofNat 545074079562, Int.negSucc 85118092242, Int.negSucc 137638705954, Int.ofNat 10659968512, Int.ofNat 79488524723, Int.negSucc 44372978485, Int.negSucc 112008237535,
    Int.ofNat 7026849054, Int.negSucc 3698368883, Int.ofNat 43260806832, Int.ofNat 67417755469, Int.negSucc 22552153566, Int.ofNat 9388386373, Int.negSucc 3964381248, Int.negSucc 75259359774,
    Int.negSucc 22204157295, Int.ofNat 59981648139, Int.ofNat 67158331735, Int.negSucc 22466219425, Int.negSucc 80928796576, Int.ofNat 7450099193, Int.ofNat 59368134244, Int.negSucc 6801168800,
    Int.negSucc 28547882525, Int.ofNat 4573267218, Int.ofNat 8610077673, Int.ofNat 74489033, Int.negSucc 1601258222, Int.negSucc 2377653011, Int.ofNat 436051420, Int.ofNat 1866139074,
    Int.ofNat 139650880, Int.negSucc 565568946, Int.negSucc 463024471, Int.negSucc 190165229, Int.ofNat 87442959, Int.ofNat 112436593, Int.ofNat 73760229, Int.ofNat 34083189,
    Int.ofNat 8926579, Int.ofNat 2213558, Int.negSucc 292255, Int.negSucc 189214, Int.negSucc 132783, Int.negSucc 33925, Int.negSucc 10035, Int.negSucc 1283,
    Int.negSucc 13, Int.ofNat 146, Int.ofNat 62, Int.ofNat 24, Int.ofNat 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 371632448471, Int.ofNat 902706028311, Int.negSucc 851292088990, Int.ofNat 1115436955909, Int.negSucc 1161249113125, Int.ofNat 1493516274137, Int.negSucc 1559184084968, Int.ofNat 1779609209449,
    Int.negSucc 1566277487168, Int.ofNat 1205854694941, Int.negSucc 191443065841, Int.negSucc 1163906988495, Int.ofNat 2652649963936, Int.negSucc 3195458009873, Int.ofNat 1777255355332, Int.ofNat 1089229225543,
    Int.negSucc 3430752950453, Int.ofNat 2594289838177, Int.ofNat 343690844303, Int.negSucc 2544679083787, Int.ofNat 1521383520267, Int.ofNat 712619880427, Int.negSucc 1365811187308, Int.ofNat 280886856283,
    Int.ofNat 715688626117, Int.negSucc 276301555830, Int.negSucc 199139665351, Int.ofNat 160757129213, Int.ofNat 103984060577, Int.negSucc 128348070190, Int.negSucc 116931739311, Int.ofNat 39224823391,
    Int.ofNat 38195177, Int.ofNat 20035597740, Int.ofNat 41303571768, Int.negSucc 6815520404, Int.ofNat 27543181360, Int.ofNat 20372949269, Int.negSucc 44073998902, Int.negSucc 88419799437,
    Int.negSucc 6621893429, Int.ofNat 137117776837, Int.ofNat 37370755094, Int.negSucc 120670028314, Int.negSucc 27315784660, Int.ofNat 66210233973, Int.ofNat 10694304300, Int.negSucc 19731657949,
    Int.negSucc 6019500357, Int.negSucc 567127264, Int.ofNat 6793272507, Int.ofNat 3158184565, Int.negSucc 5291285903, Int.negSucc 1422973939, Int.ofNat 2159102859, Int.ofNat 885177798,
    Int.negSucc 45756186, Int.negSucc 605582248, Int.negSucc 470780939, Int.negSucc 21403591, Int.ofNat 102276783, Int.ofNat 110145855, Int.ofNat 61643422, Int.ofNat 20673232,
    Int.ofNat 6383231, Int.ofNat 147902, Int.negSucc 188076, Int.negSucc 257373, Int.negSucc 73169, Int.negSucc 25774, Int.negSucc 4289, Int.negSucc 558,
    Int.ofNat 190, Int.ofNat 114, Int.ofNat 53, Int.ofNat 13, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 161552152222, Int.negSucc 193802358848, Int.ofNat 261353038529, Int.negSucc 69025634439, Int.ofNat 49236612390, Int.ofNat 227651393433, Int.negSucc 373059939452, Int.ofNat 737052104120,
    Int.negSucc 983036650378, Int.ofNat 1281101370599, Int.negSucc 1341238105032, Int.ofNat 1061780042859, Int.negSucc 324764963268, Int.negSucc 938905699538, Int.ofNat 1928574410373, Int.negSucc 2078632998904,
    Int.ofNat 507092618450, Int.ofNat 1392820610356, Int.negSucc 2211595072490, Int.ofNat 790192353510, Int.ofNat 1092708446323, Int.negSucc 1431685375113, Int.ofNat 241884942923, Int.ofNat 859566640644,
    Int.negSucc 439390267078, Int.negSucc 220579117725, Int.ofNat 313814383696, Int.ofNat 93198584351, Int.negSucc 236150813758, Int.negSucc 77269792468, Int.ofNat 91926413279, Int.negSucc 39228540681,
    Int.negSucc 6556360407, Int.ofNat 23146559508, Int.ofNat 24731632780, Int.ofNat 65619649754, Int.negSucc 9466239257, Int.negSucc 36551964243, Int.negSucc 66043900197, Int.negSucc 52145260559,
    Int.ofNat 106280197234, Int.ofNat 77856341792, Int.negSucc 71907206621, Int.negSucc 47904487804, Int.ofNat 12345034802, Int.ofNat 21058363533, Int.ofNat 20756165931, Int.negSucc 13475721989,
    Int.negSucc 21553298704, Int.ofNat 10978281456, Int.ofNat 10592265221, Int.negSucc 5693547658, Int.negSucc 3303145939, Int.ofNat 793352122, Int.ofNat 1246001469, Int.ofNat 1035786364,
    Int.negSucc 451735682, Int.negSucc 736394293, Int.negSucc 229069798, Int.ofNat 17128499, Int.ofNat 136384635, Int.ofNat 97488469, Int.ofNat 41572391, Int.ofNat 15222501,
    Int.ofNat 1761201, Int.ofNat 91165, Int.negSucc 446092, Int.negSucc 142523, Int.negSucc 60209, Int.negSucc 11681, Int.negSucc 2297, Int.ofNat 102,
    Int.ofNat 181, Int.ofNat 106, Int.ofNat 30, Int.ofNat 10, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_5_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 275486655298, Int.negSucc 480952263811, Int.ofNat 546233117340, Int.negSucc 475422235166, Int.ofNat 510542336207, Int.negSucc 420573901999, Int.ofNat 372925455498, Int.negSucc 219595323763,
    Int.ofNat 15323052353, Int.ofNat 241728540305, Int.negSucc 612546005563, Int.ofNat 852729657740, Int.negSucc 1082032806523, Int.ofNat 765365689516, Int.negSucc 195632968463, Int.negSucc 896760612643,
    Int.ofNat 1424606868402, Int.negSucc 1142767824299, Int.negSucc 225302627576, Int.ofNat 1332175690598, Int.negSucc 1112931174430, Int.negSucc 64902504183, Int.ofNat 993360551056, Int.negSucc 485856045240,
    Int.negSucc 261441471814, Int.ofNat 443972341367, Int.ofNat 44577752393, Int.negSucc 323175216441, Int.negSucc 12149808262, Int.ofNat 139948924631, Int.negSucc 105497104140, Int.negSucc 30561903921,
    Int.ofNat 47809800449, Int.ofNat 42205358588, Int.ofNat 73229236552, Int.negSucc 36723618331, Int.negSucc 37797201637, Int.negSucc 11033312222, Int.negSucc 51965186122, Int.ofNat 14678218098,
    Int.ofNat 61301940995, Int.ofNat 37471081390, Int.negSucc 24320940323, Int.negSucc 79798353904, Int.ofNat 6219337145, Int.ofNat 74825947750, Int.negSucc 7945853100, Int.negSucc 42129807931,
    Int.ofNat 7597399719, Int.ofNat 14263812873, Int.negSucc 1626762047, Int.negSucc 2588790398, Int.negSucc 2445527683, Int.ofNat 418053037, Int.ofNat 2354515927, Int.ofNat 132844479,
    Int.negSucc 772910635, Int.negSucc 497590912, Int.negSucc 181420115, Int.ofNat 123931808, Int.ofNat 131521402, Int.ofNat 73802266, Int.ofNat 31681126, Int.ofNat 5947688,
    Int.ofNat 1139484, Int.negSucc 667743, Int.negSucc 248168, Int.negSucc 129821, Int.negSucc 28040, Int.negSucc 6910, Int.negSucc 423, Int.ofNat 218,
    Int.ofNat 192, Int.ofNat 65, Int.ofNat 24, Int.ofNat 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 144009750676, Int.negSucc 287176748276, Int.ofNat 305497158753, Int.negSucc 331110077820, Int.ofNat 351970898649, Int.negSucc 404447662084, Int.ofNat 400043868586, Int.negSucc 457964465378,
    Int.ofNat 373135368132, Int.negSucc 374456747021, Int.ofNat 124860707247, Int.ofNat 11074223424, Int.negSucc 440014321004, Int.ofNat 618229229657, Int.negSucc 857619990120, Int.ofNat 522916605905,
    Int.ofNat 40595244116, Int.negSucc 814760938943, Int.ofNat 1058274300604, Int.negSucc 428559066004, Int.negSucc 463390103942, Int.ofNat 961988250562, Int.negSucc 304391076339, Int.negSucc 389260248778,
    Int.ofNat 516177455063, Int.ofNat 27986301965, Int.negSucc 402040707107, Int.ofNat 76485620360, Int.ofNat 159547313538, Int.negSucc 177152421844, Int.negSucc 33703661042, Int.ofNat 84301786425,
    Int.ofNat 45404339536, Int.ofNat 41092609348, Int.negSucc 37747456638, Int.negSucc 5272656305, Int.ofNat 11276425539, Int.negSucc 48359436610, Int.negSucc 50264930369, Int.ofNat 14572319890,
    Int.ofNat 124102783660, Int.ofNat 29681209976, Int.negSucc 145893466763, Int.negSucc 27914389003, Int.ofNat 101146055514, Int.ofNat 8685208170, Int.negSucc 40682889136, Int.negSucc 2614314592,
    Int.ofNat 5409563633, Int.ofNat 5873838506, Int.ofNat 3250393329, Int.negSucc 6342027330, Int.negSucc 1958848754, Int.ofNat 3104822000, Int.ofNat 1017316907, Int.negSucc 312532706,
    Int.negSucc 702239433, Int.negSucc 499018743, Int.ofNat 35286091, Int.ofNat 140666582, Int.ofNat 115718029, Int.ofNat 58719333, Int.ofNat 14982820, Int.ofNat 3926025,
    Int.negSucc 780602, Int.negSucc 373986, Int.negSucc 260138, Int.negSucc 61230, Int.negSucc 17819, Int.negSucc 2073, Int.ofNat 85, Int.ofNat 309,
    Int.ofNat 126, Int.ofNat 52, Int.ofNat 11, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10885065814, Int.negSucc 42183226856, Int.negSucc 5448957540, Int.negSucc 84194701378, Int.ofNat 46491667944, Int.negSucc 171533054072, Int.ofNat 138333383088, Int.negSucc 299503937712,
    Int.ofNat 256857227703, Int.negSucc 424505510416, Int.ofNat 329038275415, Int.negSucc 413377900701, Int.ofNat 181271458955, Int.negSucc 58734710575, Int.negSucc 317083794200, Int.ofNat 542963938418,
    Int.negSucc 636257134396, Int.ofNat 389033552127, Int.ofNat 225102973721, Int.negSucc 605848210722, Int.ofNat 644238963372, Int.ofNat 45170746516, Int.negSucc 497381267281, Int.ofNat 435768030725,
    Int.ofNat 126093439849, Int.negSucc 478002280711, Int.ofNat 130301629684, Int.ofNat 186002734278, Int.negSucc 262945573154, Int.negSucc 7462002691, Int.ofNat 116001648792, Int.ofNat 26000247055,
    Int.ofNat 13043114059, Int.negSucc 23537650955, Int.ofNat 46859403142, Int.negSucc 2373802034, Int.negSucc 73244845528, Int.negSucc 51278242471, Int.negSucc 9123343675, Int.ofNat 131004342481,
    Int.ofNat 66406029517, Int.negSucc 133603269266, Int.negSucc 50208075068, Int.ofNat 65919778946, Int.ofNat 19871690629, Int.negSucc 1986495478, Int.negSucc 11371362654, Int.negSucc 19886990076,
    Int.ofNat 12254230277, Int.ofNat 13892865036, Int.negSucc 8389337895, Int.negSucc 4965250017, Int.ofNat 2263549778, Int.ofNat 1649626748, Int.ofNat 816329762, Int.negSucc 639550556,
    Int.negSucc 867918509, Int.negSucc 159879696, Int.ofNat 87445391, Int.ofNat 157832459, Int.ofNat 97461208, Int.ofNat 31990390, Int.ofNat 10120999, Int.negSucc 411498,
    Int.negSucc 443013, Int.negSucc 485422, Int.negSucc 123458, Int.negSucc 41514, Int.negSucc 6238, Int.negSucc 566, Int.ofNat 422, Int.ofNat 225,
    Int.ofNat 105, Int.ofNat 25, Int.ofNat 8, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 121559509667, Int.ofNat 134189692749, Int.negSucc 237175626931, Int.ofNat 116917936920, Int.negSucc 213537819347, Int.ofNat 73207007462, Int.negSucc 155300248563, Int.negSucc 13150166612,
    Int.negSucc 39755960021, Int.negSucc 153745315522, Int.ofNat 138595301568, Int.negSucc 317973192904, Int.ofNat 308938603765, Int.negSucc 363680208251, Int.ofNat 260856589386, Int.negSucc 54175582729,
    Int.negSucc 164814597221, Int.ofNat 458203583153, Int.negSucc 369518114383, Int.ofNat 182976730656, Int.ofNat 326972130406, Int.negSucc 434169265144, Int.ofNat 191630864244, Int.ofNat 277266190308,
    Int.negSucc 482102506221, Int.ofNat 73016333381, Int.ofNat 246547686609, Int.negSucc 326750181513, Int.ofNat 6383760176, Int.ofNat 163139595223, Int.negSucc 15923022585, Int.negSucc 689023387,
    Int.ofNat 5966541672, Int.ofNat 74029458195, Int.negSucc 27299460136, Int.negSucc 98657945226, Int.negSucc 18678781099, Int.negSucc 1241857490, Int.ofNat 76156173229, Int.ofNat 57838970198,
    Int.negSucc 50546108739, Int.negSucc 34085679221, Int.negSucc 24653286155, Int.ofNat 8253576017, Int.ofNat 65787359365, Int.negSucc 8890284384, Int.negSucc 53659594811, Int.ofNat 12251588311,
    Int.ofNat 23997978125, Int.negSucc 6187793819, Int.negSucc 6034028552, Int.negSucc 777211689, Int.ofNat 1126805642, Int.ofNat 2483682919, Int.negSucc 107909894, Int.negSucc 1117302317,
    Int.negSucc 455884268, Int.negSucc 73652101, Int.ofNat 179018447, Int.ofNat 144067517, Int.ofNat 60370392, Int.ofNat 22238903, Int.ofNat 1222135, Int.negSucc 247334,
    Int.negSucc 841796, Int.negSucc 231398, Int.negSucc 89521, Int.negSucc 15499, Int.negSucc 2483, Int.ofNat 416, Int.ofNat 362, Int.ofNat 196,
    Int.ofNat 53, Int.ofNat 19, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 112539735625, Int.ofNat 110894671629, Int.negSucc 229724184976, Int.ofNat 121235367034, Int.negSucc 239840824596, Int.ofNat 136151248494, Int.negSucc 242534660615, Int.ofNat 141158362744,
    Int.negSucc 212964380027, Int.ofNat 110156560009, Int.negSucc 116715351286, Int.ofNat 13436974720, Int.ofNat 64508811136, Int.negSucc 138762021246, Int.ofNat 257910750539, Int.negSucc 206485654942,
    Int.ofNat 225300018657, Int.ofNat 45616337232, Int.negSucc 157015496912, Int.ofNat 360517392375, Int.negSucc 196353968549, Int.negSucc 98198462483, Int.ofNat 355920649311, Int.negSucc 373265655960,
    Int.negSucc 65762173026, Int.ofNat 297264093677, Int.negSucc 310338188736, Int.negSucc 23938130925, Int.ofNat 207371384650, Int.negSucc 42612963507, Int.negSucc 26800492245, Int.ofNat 47731199800,
    Int.ofNat 79158100486, Int.negSucc 59081797486, Int.negSucc 90240095501, Int.ofNat 12119281064, Int.negSucc 1482987620, Int.ofNat 16696509964, Int.ofNat 27911547438, Int.ofNat 45188216139,
    Int.ofNat 11327909982, Int.negSucc 123259638173, Int.negSucc 24458366343, Int.ofNat 129387446879, Int.ofNat 5737546962, Int.negSucc 76090804012, Int.ofNat 4745779335, Int.ofNat 24077997775,
    Int.ofNat 503184081, Int.negSucc 1739082052, Int.negSucc 5504047546, Int.negSucc 1376623515, Int.ofNat 4113990924, Int.ofNat 935812330, Int.negSucc 985425273, Int.negSucc 777498932,
    Int.negSucc 378309790, Int.ofNat 145654952, Int.ofNat 185763954, Int.ofNat 102367963, Int.ofNat 43521297, Int.ofNat 5525632, Int.ofNat 661331, Int.negSucc 1347509,
    Int.negSucc 403723, Int.negSucc 181047, Int.negSucc 34335, Int.negSucc 7133, Int.ofNat 33, Int.ofNat 512, Int.ofNat 339, Int.ofNat 105,
    Int.ofNat 40, Int.ofNat 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 40954851094, Int.ofNat 943298772, Int.negSucc 87493141891, Int.ofNat 18554684567, Int.negSucc 103186227698, Int.ofNat 52733824063, Int.negSucc 124445573645, Int.ofNat 97857481381,
    Int.negSucc 139250121162, Int.ofNat 136965351254, Int.negSucc 123130350259, Int.ofNat 135614346892, Int.negSucc 41144855252, Int.ofNat 51618169249, Int.ofNat 120371679386, Int.negSucc 105603461127,
    Int.ofNat 263179255100, Int.negSucc 163640460641, Int.ofNat 122391047037, Int.ofNat 109660111087, Int.negSucc 299862721758, Int.ofNat 304299515178, Int.negSucc 183472269123, Int.negSucc 206998796045,
    Int.ofNat 298705875797, Int.negSucc 228162018688, Int.negSucc 70843029613, Int.ofNat 207980148170, Int.negSucc 28377338689, Int.negSucc 55880505401, Int.ofNat 72227006854, Int.ofNat 95061567737,
    Int.negSucc 96238957261, Int.negSucc 65501053778, Int.ofNat 38475297008, Int.negSucc 33205491654, Int.negSucc 16397363473, Int.ofNat 20463128703, Int.ofNat 101288676826, Int.ofNat 46855485836,
    Int.negSucc 177343705704, Int.negSucc 53321715832, Int.ofNat 150253817088, Int.ofNat 19835635279, Int.negSucc 65637807111, Int.negSucc 4438910733, Int.ofNat 5322914110, Int.ofNat 8628337351,
    Int.ofNat 10163206605, Int.negSucc 10046497564, Int.negSucc 5895590242, Int.ofNat 4753863862, Int.ofNat 2196439484, Int.negSucc 198458769, Int.negSucc 960074169, Int.negSucc 823735481,
    Int.ofNat 17120730, Int.ofNat 197402885, Int.ofNat 156654840, Int.ofNat 77330548, Int.ofNat 14710777, Int.ofNat 3116879, Int.negSucc 1962766, Int.negSucc 653368,
    Int.negSucc 346058, Int.negSucc 70058, Int.negSucc 17176, Int.negSucc 1228, Int.ofNat 590, Int.ofNat 538, Int.ofNat 195, Int.ofNat 81,
    Int.ofNat 14, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14903528326, Int.negSucc 48769396037, Int.ofNat 24363504887, Int.negSucc 28381995260, Int.ofNat 6833329830, Int.ofNat 14521641705, Int.negSucc 25239034821, Int.ofNat 80759450521,
    Int.negSucc 71446791094, Int.ofNat 161925549131, Int.negSucc 120185592824, Int.ofNat 228269183616, Int.negSucc 137845914873, Int.ofNat 220351016872, Int.negSucc 69117698115, Int.ofNat 71858057497,
    Int.ofNat 113908904042, Int.negSucc 188196393223, Int.ofNat 278927877260, Int.negSucc 288784503747, Int.ofNat 103173585690, Int.ofNat 39672198209, Int.negSucc 303783651891, Int.ofNat 244908380152,
    Int.negSucc 118678615005, Int.negSucc 109158337713, Int.ofNat 176737332928, Int.ofNat 6225213804, Int.negSucc 58583233871, Int.ofNat 62458505742, Int.ofNat 117301298431, Int.negSucc 118764453248,
    Int.negSucc 59287324712, Int.ofNat 64317694378, Int.negSucc 70976735451, Int.negSucc 31897112555, Int.ofNat 44392366726, Int.ofNat 111862703651, Int.ofNat 43859222282, Int.negSucc 169641881222,
    Int.negSucc 50709695966, Int.ofNat 112115330705, Int.ofNat 15305764455, Int.negSucc 13856451144, Int.negSucc 5477040072, Int.negSucc 33830090757, Int.ofNat 13080120214, Int.ofNat 28353561564,
    Int.negSucc 11855923624, Int.negSucc 11022401968, Int.ofNat 3433458608, Int.ofNat 2944221138, Int.ofNat 1387935714, Int.negSucc 766567620, Int.negSucc 1337292581, Int.negSucc 240011857,
    Int.ofNat 140815672, Int.ofNat 215231796, Int.ofNat 125870339, Int.ofNat 31835888, Int.ofNat 8495028, Int.negSucc 2523251, Int.negSucc 971222, Int.negSucc 628067,
    Int.negSucc 133934, Int.negSucc 37157, Int.negSucc 4246, Int.ofNat 401, Int.ofNat 774, Int.ofNat 337, Int.ofNat 153, Int.ofNat 30,
    Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 109732583799, Int.negSucc 164479050017, Int.ofNat 220983281418, Int.negSucc 159441896254, Int.ofNat 221896780838, Int.negSucc 143537567292, Int.ofNat 211064546923, Int.negSucc 105596145666,
    Int.ofNat 170628466572, Int.negSucc 32531334353, Int.ofNat 82222345969, Int.ofNat 79702490420, Int.negSucc 55236474495, Int.ofNat 204277261088, Int.negSucc 195848971332, Int.ofNat 260881945558,
    Int.negSucc 230849877704, Int.ofNat 139202760638, Int.negSucc 61653183680, Int.negSucc 150063706736, Int.ofNat 182212777759, Int.negSucc 279130273670, Int.ofNat 114685165081, Int.ofNat 11316046156,
    Int.negSucc 130404285884, Int.ofNat 130681414079, Int.ofNat 49345709071, Int.negSucc 48327575260, Int.ofNat 35974913763, Int.ofNat 124197755577, Int.negSucc 118259239850, Int.negSucc 67194208654,
    Int.ofNat 79075004624, Int.negSucc 85578503624, Int.negSucc 41916982908, Int.ofNat 69096835508, Int.ofNat 103262717524, Int.ofNat 13909952600, Int.negSucc 124860475158, Int.negSucc 13528344405,
    Int.ofNat 32931698320, Int.negSucc 15057418582, Int.ofNat 66282081380, Int.ofNat 7515988700, Int.negSucc 83942995449, Int.ofNat 10237535192, Int.ofNat 46848924717, Int.negSucc 9210825781,
    Int.negSucc 13801649172, Int.negSucc 266758515, Int.ofNat 2114412327, Int.ofNat 3632345142, Int.ofNat 43658439, Int.negSucc 1757672393, Int.negSucc 630142404, Int.negSucc 30625954,
    Int.ofNat 260574332, Int.ofNat 188240948, Int.ofNat 60560547, Int.ofNat 18827565, Int.negSucc 2648221, Int.negSucc 1298384, Int.negSucc 1085312, Int.negSucc 242275,
    Int.negSucc 74428, Int.negSucc 10425, Int.negSucc 422, Int.ofNat 984, Int.ofNat 547, Int.ofNat 273, Int.ofNat 61, Int.ofNat 22,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 41225112445, Int.ofNat 7369593702, Int.ofNat 92098853038, Int.negSucc 10099779517, Int.ofNat 120036320996, Int.negSucc 44552978966, Int.ofNat 161754502553, Int.negSucc 92069708593,
    Int.ofNat 205160973885, Int.negSucc 139957888537, Int.ofNat 226006490229, Int.negSucc 162258195755, Int.ofNat 189309523186, Int.negSucc 125114352871, Int.ofNat 68892529828, Int.negSucc 15444518610,
    Int.negSucc 106769024923, Int.ofNat 108951234442, Int.negSucc 213338012085, Int.ofNat 113404383052, Int.negSucc 109146203085, Int.negSucc 41785798446, Int.ofNat 91064891669, Int.negSucc 81007173405,
    Int.ofNat 41754753153, Int.ofNat 104760722665, Int.negSucc 35073123636, Int.negSucc 6065651174, Int.ofNat 132477944139, Int.negSucc 111924633817, Int.negSucc 71546077069, Int.ofNat 81995379660,
    Int.negSucc 87067385282, Int.negSucc 43202931911, Int.ofNat 72926763618, Int.ofNat 94127828195, Int.negSucc 8516202690, Int.negSucc 79297724427, Int.ofNat 32069993595, Int.negSucc 50108027336,
    Int.negSucc 57934380684, Int.ofNat 146574462972, Int.ofNat 29495770625, Int.negSucc 127348520608, Int.ofNat 1643010514, Int.ofNat 56460109842, Int.negSucc 2772447648, Int.negSucc 10487352660,
    Int.negSucc 5718000971, Int.negSucc 1359160348, Int.ofNat 6019523782, Int.ofNat 1603302832, Int.negSucc 1845695455, Int.negSucc 1105339800, Int.negSucc 361009472, Int.ofNat 264479977,
    Int.ofNat 258180051, Int.ofNat 104501527, Int.ofNat 36797225, Int.negSucc 1636800, Int.negSucc 1486730, Int.negSucc 1788449, Int.negSucc 417130, Int.negSucc 140277,
    Int.negSucc 21884, Int.negSucc 2495, Int.ofNat 1034, Int.ofNat 824, Int.ofNat 455, Int.ofNat 116, Int.ofNat 45, Int.ofNat 4,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30067444103, Int.ofNat 143330103638, Int.negSucc 59439418428, Int.ofNat 138723029732, Int.negSucc 56262638568, Int.ofNat 125883648179, Int.negSucc 47563895274, Int.ofNat 98566033932,
    Int.negSucc 29524998248, Int.ofNat 51098594568, Int.negSucc 859276581, Int.negSucc 14748723515, Int.ofNat 31190582043, Int.negSucc 80421652698, Int.ofNat 45944019632, Int.negSucc 108272711533,
    Int.ofNat 18245820208, Int.negSucc 66231676182, Int.negSucc 43333967505, Int.ofNat 13763645420, Int.negSucc 55131083340, Int.ofNat 20477139489, Int.ofNat 57067722482, Int.negSucc 53199622025,
    Int.ofNat 113799912959, Int.ofNat 31049550286, Int.negSucc 86056911937, Int.ofNat 153891488879, Int.negSucc 95000067893, Int.negSucc 93136943080, Int.ofNat 92508186244, Int.negSucc 93508100814,
    Int.negSucc 39490970149, Int.ofNat 71943555626, Int.ofNat 83949378538, Int.negSucc 9277444533, Int.negSucc 48791205387, Int.ofNat 56304129244, Int.negSucc 109384112422, Int.negSucc 87841150775,
    Int.ofNat 201272631910, Int.ofNat 45256778054, Int.negSucc 147009263829, Int.negSucc 5175509011, Int.ofNat 48649026682, Int.ofNat 3903945382, Int.ofNat 1990251454, Int.negSucc 11151198287,
    Int.negSucc 8073897569, Int.ofNat 7719390922, Int.ofNat 3823035048, Int.negSucc 1334086580, Int.negSucc 1551282178, Int.negSucc 875869796, Int.ofNat 190156817, Int.ofNat 322241417,
    Int.ofNat 166187064, Int.ofNat 65531800, Int.ofNat 1617001, Int.negSucc 1252857, Int.negSucc 2812844, Int.negSucc 685906, Int.negSucc 251130, Int.negSucc 41657,
    Int.negSucc 6756, Int.ofNat 704, Int.ofNat 1142, Int.ofNat 710, Int.ofNat 209, Int.ofNat 87, Int.ofNat 9, Int.ofNat 3,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11957241944, Int.ofNat 22313885028, Int.ofNat 23426011571, Int.ofNat 16425968473, Int.ofNat 22048701471, Int.ofNat 3829985619, Int.ofNat 20080027613, Int.negSucc 16385729601,
    Int.ofNat 18011124127, Int.negSucc 43493868194, Int.ofNat 16076278922, Int.negSucc 72162507739, Int.ofNat 12764094742, Int.negSucc 88977740320, Int.ofNat 2301600416, Int.negSucc 72106326701,
    Int.negSucc 25510751178, Int.negSucc 3105586636, Int.negSucc 72885642622, Int.ofNat 98463564612, Int.negSucc 100934183393, Int.ofNat 135811709125, Int.negSucc 20448234605, Int.ofNat 911980959,
    Int.ofNat 156853747510, Int.negSucc 162679262618, Int.ofNat 128829817493, Int.negSucc 27173019072, Int.negSucc 153711186652, Int.ofNat 107152684951, Int.negSucc 82350134668, Int.negSucc 51985304694,
    Int.ofNat 86005110124, Int.ofNat 76753507967, Int.negSucc 8947257890, Int.negSucc 28581086305, Int.ofNat 56137202920, Int.negSucc 143367218758, Int.negSucc 88565814163, Int.ofNat 223491797102,
    Int.ofNat 39286855219, Int.negSucc 136453142556, Int.negSucc 220271098, Int.ofNat 19969635568, Int.ofNat 5568465505, Int.ofNat 24498642745, Int.negSucc 14158257481, Int.negSucc 17770240151,
    Int.ofNat 7816205651, Int.ofNat 6335485649, Int.negSucc 8736468, Int.negSucc 1793963131, Int.negSucc 1565919278, Int.negSucc 1591617, Int.ofNat 359435645, Int.ofNat 245792671,
    Int.ofNat 108148409, Int.ofNat 8644890, Int.negSucc 137962, Int.negSucc 4224468, Int.negSucc 1079186, Int.negSucc 429520, Int.negSucc 73928, Int.negSucc 14523,
    Int.negSucc 313, Int.ofNat 1435, Int.ofNat 1032, Int.ofNat 356, Int.ofNat 159, Int.ofNat 19, Int.ofNat 6, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 82760791281, Int.ofNat 133544314087, Int.negSucc 167518299161, Int.ofNat 130014315741, Int.negSucc 171204921440, Int.ofNat 119391923667, Int.negSucc 169508368438, Int.ofNat 95001066770,
    Int.negSucc 150843012295, Int.ofNat 49032742135, Int.negSucc 101980721547, Int.negSucc 22147227013, Int.negSucc 16436229031, Int.negSucc 108410365139, Int.ofNat 91053920044, Int.negSucc 175595882599,
    Int.ofNat 172008736052, Int.negSucc 167626290834, Int.ofNat 155923139980, Int.negSucc 42832727386, Int.ofNat 12757740375, Int.ofNat 147992488769, Int.negSucc 153198553710, Int.ofNat 213620330970,
    Int.negSucc 127537415199, Int.ofNat 3439297680, Int.ofNat 83642476129, Int.negSucc 201857296396, Int.ofNat 76777984973, Int.negSucc 19183194544, Int.negSucc 82744645660, Int.ofNat 94293892029,
    Int.ofNat 93696267233, Int.negSucc 29020209177, Int.negSucc 19052564796, Int.ofNat 57153111188, Int.negSucc 166747507523, Int.negSucc 68912285156, Int.ofNat 227762658346, Int.ofNat 8196441378,
    Int.negSucc 104422083130, Int.ofNat 22729015660, Int.negSucc 25365506671, Int.negSucc 2175733151, Int.ofNat 54929430596, Int.negSucc 12657167781, Int.negSucc 29258188687, Int.ofNat 5643464541,
    Int.ofNat 8549380343, Int.ofNat 2204925937, Int.negSucc 1633544449, Int.negSucc 2377596098, Int.negSucc 342674891, Int.ofNat 343277685, Int.ofNat 340045198, Int.ofNat 167072625,
    Int.ofNat 21310133, Int.ofNat 2506595, Int.negSucc 6060512, Int.negSucc 1626171, Int.negSucc 704293, Int.negSucc 124198, Int.negSucc 27545, Int.negSucc 2388,
    Int.ofNat 1582, Int.ofNat 1386, Int.ofNat 576, Int.ofNat 276, Int.ofNat 38, Int.ofNat 13, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8979784164, Int.negSucc 55901709447, Int.negSucc 29185701065, Int.negSucc 34255196003, Int.negSucc 62527402866, Int.ofNat 9543644286, Int.negSucc 115507074319, Int.ofNat 73419095580,
    Int.negSucc 179349394381, Int.ofNat 146926714811, Int.negSucc 233656675545, Int.ofNat 205263236905, Int.negSucc 244640398161, Int.ofNat 210117360888, Int.negSucc 175802727074, Int.ofNat 128321229279,
    Int.negSucc 19028059168, Int.negSucc 27737611767, Int.ofNat 163654487411, Int.negSucc 164916706329, Int.ofNat 236286820417, Int.negSucc 149722224778, Int.ofNat 94859463848, Int.ofNat 28647088667,
    Int.negSucc 142018434187, Int.ofNat 132038445879, Int.negSucc 153137699408, Int.negSucc 25904782626, Int.ofNat 67689899746, Int.negSucc 83625201079, Int.ofNat 54023412514, Int.ofNat 144328700601,
    Int.negSucc 53148590559, Int.negSucc 40233821094, Int.ofNat 83060506684, Int.negSucc 185561091497, Int.negSucc 57192512704, Int.ofNat 236637476929, Int.negSucc 34074119706, Int.negSucc 70994836168,
    Int.ofNat 61106311897, Int.negSucc 76308268356, Int.negSucc 20307344427, Int.ofNat 88636046908, Int.negSucc 5890902268, Int.negSucc 40756603040, Int.ofNat 1089087617, Int.ofNat 9822964435,
    Int.ofNat 5186710272, Int.negSucc 901240844, Int.negSucc 3217009031, Int.negSucc 846840450, Int.ofNat 246621823, Int.ofNat 441801197, Int.ofNat 243256513, Int.ofNat 41562533,
    Int.ofNat 7485092, Int.negSucc 8308737, Int.negSucc 2347835, Int.negSucc 1109401, Int.negSucc 199331, Int.negSucc 48007, Int.negSucc 5899, Int.ofNat 1410,
    Int.ofNat 1700, Int.ofNat 878, Int.ofNat 454, Int.ofNat 72, Int.ofNat 27, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 111776934250, Int.negSucc 271495367050, Int.ofNat 225543940324, Int.negSucc 272300561177, Int.ofNat 228220122955, Int.negSucc 266834743335, Int.ofNat 221762494054, Int.negSucc 241595720323,
    Int.ofNat 191124865461, Int.negSucc 180060231720, Int.ofNat 121585469559, Int.negSucc 72107970864, Int.ofNat 11522921461, Int.ofNat 69545218173, Int.negSucc 110182071263, Int.ofNat 194184991877,
    Int.negSucc 178424643375, Int.ofNat 222437731765, Int.negSucc 126875064584, Int.ofNat 105798740115, Int.ofNat 28049394898, Int.negSucc 84346253134, Int.ofNat 132903349304, Int.negSucc 157245364475,
    Int.ofNat 32973311704, Int.negSucc 20530271137, Int.negSucc 127620147480, Int.ofNat 90845891952, Int.ofNat 922040725, Int.negSucc 32868393656, Int.ofNat 190632317348, Int.negSucc 36419244727,
    Int.negSucc 111571680326, Int.ofNat 124520947430, Int.negSucc 183037273855, Int.negSucc 77609448479, Int.ofNat 261446751323, Int.negSucc 63275732721, Int.negSucc 57273743542, Int.ofNat 103385504368,
    Int.negSucc 118803776441, Int.negSucc 45327606939, Int.ofNat 119868666779, Int.ofNat 5051721251, Int.negSucc 50517947663, Int.negSucc 5271242659, Int.ofNat 9704585682, Int.ofNat 8626204322,
    Int.ofNat 476669308, Int.negSucc 3969716084, Int.negSucc 1501130578, Int.ofNat 48691152, Int.ofNat 540734961, Int.ofNat 335506881, Int.ofNat 71042801, Int.ofNat 15656677,
    Int.negSucc 10892301, Int.negSucc 3248904, Int.negSucc 1680614, Int.negSucc 307237, Int.negSucc 78503, Int.negSucc 11179, Int.ofNat 716, Int.ofNat 1860,
    Int.ofNat 1266, Int.ofNat 706, Int.ofNat 130, Int.ofNat 52, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34655993692, Int.ofNat 31846055147, Int.negSucc 58732643674, Int.ofNat 12971473222, Int.negSucc 26787325229, Int.negSucc 24165368529, Int.ofNat 25676008144, Int.negSucc 75514272853,
    Int.ofNat 92572132865, Int.negSucc 128786076333, Int.ofNat 157173551925, Int.negSucc 159940302814, Int.ofNat 190126744916, Int.negSucc 138259086695, Int.ofNat 159250892405, Int.negSucc 48533269432,
    Int.ofNat 57126862706, Int.ofNat 73537961181, Int.negSucc 66522307598, Int.ofNat 130097148039, Int.negSucc 113689978566, Int.ofNat 36639983198, Int.negSucc 33389723727, Int.negSucc 126055383715,
    Int.ofNat 64715465960, Int.negSucc 103661014574, Int.ofNat 8289585729, Int.ofNat 148561255775, Int.negSucc 96502638112, Int.ofNat 162151841430, Int.ofNat 42094923444, Int.negSucc 216402421324,
    Int.ofNat 141370577083, Int.negSucc 131604497415, Int.negSucc 128466828628, Int.ofNat 291531104690, Int.negSucc 59785907837, Int.negSucc 74464887667, Int.ofNat 134277967736, Int.negSucc 140717902852,
    Int.negSucc 70438703698, Int.ofNat 143457497440, Int.ofNat 17493375109, Int.negSucc 57431311525, Int.negSucc 12284782572, Int.ofNat 8140936575, Int.ofNat 12091266442, Int.ofNat 2430777221,
    Int.negSucc 4532082029, Int.negSucc 2263059463, Int.negSucc 257353127, Int.ofNat 625263875, Int.ofNat 440163034, Int.ofNat 110589211, Int.ofNat 27765187, Int.negSucc 13667583,
    Int.negSucc 4310805, Int.negSucc 2449876, Int.negSucc 456006, Int.negSucc 121932, Int.negSucc 18470, Int.negSucc 689, Int.ofNat 1727, Int.ofNat 1715,
    Int.ofNat 1040, Int.ofNat 223, Int.ofNat 95, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64532705134, Int.ofNat 124993858678, Int.negSucc 127456958878, Int.ofNat 127876100954, Int.negSucc 120411801195, Int.ofNat 129593341701, Int.negSucc 101754328440, Int.ofNat 122479681648,
    Int.negSucc 63587005032, Int.ofNat 97434458412, Int.negSucc 2118102109, Int.ofNat 49724913866, Int.ofNat 72179297882, Int.negSucc 11735102396, Int.ofNat 125217075444, Int.negSucc 58265159699,
    Int.ofNat 106537724121, Int.negSucc 53339770914, Int.negSucc 7431348015, Int.ofNat 7508115937, Int.negSucc 146476265408, Int.ofNat 58170219714, Int.negSucc 146551432114, Int.ofNat 7397153309,
    Int.ofNat 67702901415, Int.negSucc 104109765071, Int.ofNat 243499121799, Int.negSucc 63597107723, Int.ofNat 24983098534, Int.ofNat 143246800354, Int.negSucc 293820756448, Int.ofNat 98260476413,
    Int.negSucc 21685662027, Int.negSucc 180969594120, Int.ofNat 299831068205, Int.negSucc 20987907030, Int.negSucc 118121796173, Int.ofNat 142274019231, Int.negSucc 135732753536, Int.negSucc 88405053827,
    Int.ofNat 155970454262, Int.ofNat 28115384081, Int.negSucc 61289379776, Int.negSucc 18538275420, Int.ofNat 5550727528, Int.ofNat 15135153548, Int.ofNat 4737447652, Int.negSucc 4843642078,
    Int.negSucc 3065221000, Int.negSucc 658639683, Int.ofNat 685358931, Int.ofNat 551298390, Int.ofNat 159752486, Int.ofNat 44220118, Int.negSucc 16440360, Int.negSucc 5488249,
    Int.negSucc 3437660, Int.negSucc 652365, Int.negSucc 181239, Int.negSucc 27929, Int.negSucc 2921, Int.ofNat 1170, Int.ofNat 2174, Int.ofNat 1444,
    Int.ofNat 368, Int.ofNat 166, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 2628795360, Int.ofNat 91130602333, Int.ofNat 2733335448, Int.ofNat 100722507684, Int.negSucc 4498779822, Int.ofNat 116894995436, Int.negSucc 14883146378, Int.ofNat 132103118171,
    Int.negSucc 24324203912, Int.ofNat 132497969326, Int.negSucc 25231692571, Int.ofNat 99241734307, Int.negSucc 8545936018, Int.ofNat 18336969225, Int.ofNat 28041241887, Int.negSucc 97800661309,
    Int.ofNat 66767687968, Int.negSucc 187965841240, Int.ofNat 65512052934, Int.negSucc 156191202600, Int.negSucc 10735865662, Int.ofNat 35461737053, Int.negSucc 119873634673, Int.ofNat 239739722835,
    Int.negSucc 121334335293, Int.ofNat 177682129231, Int.ofNat 58429174020, Int.negSucc 164327345021, Int.ofNat 192886589520, Int.negSucc 276861436089, Int.negSucc 317358745, Int.ofNat 118550211131,
    Int.negSucc 199505429863, Int.ofNat 261058322862, Int.ofNat 37349675239, Int.negSucc 170145308356, Int.ofNat 125022232249, Int.negSucc 104989636872, Int.negSucc 94592613959, Int.ofNat 156037051981,
    Int.ofNat 34169748776, Int.negSucc 62592967864, Int.negSucc 22754109568, Int.ofNat 2712463239, Int.ofNat 17399049927, Int.ofNat 7054154111, Int.negSucc 4907415553, Int.negSucc 3826411262,
    Int.negSucc 1120855502, Int.ofNat 715418558, Int.ofNat 661467093, Int.ofNat 216457425, Int.ofNat 64874480, Int.negSucc 19000142, Int.negSucc 6711577, Int.negSucc 4644543,
    Int.negSucc 899543, Int.negSucc 258971, Int.negSucc 39668, Int.negSucc 5960, Int.ofNat 113, Int.ofNat 2554, Int.ofNat 1883, Int.ofNat 582,
    Int.ofNat 277, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 34875446263, Int.ofNat 23335998090, Int.ofNat 62473724972, Int.ofNat 30524821778, Int.ofNat 39381439945, Int.ofNat 45177964917, Int.negSucc 2326182228, Int.ofNat 66758709278,
    Int.negSucc 63631866457, Int.ofNat 91551665649, Int.negSucc 137359690466, Int.ofNat 109398987507, Int.negSucc 200196020045, Int.ofNat 102092675640, Int.negSucc 209986490427, Int.ofNat 49533494780,
    Int.negSucc 122453576349, Int.negSucc 49618661291, Int.ofNat 61366507265, Int.negSucc 148828350442, Int.ofNat 239716145155, Int.negSucc 153866051489, Int.ofNat 232933428540, Int.negSucc 7016390251,
    Int.negSucc 28814973838, Int.ofNat 176569501381, Int.negSucc 286752292072, Int.ofNat 145926498680, Int.negSucc 148471458627, Int.negSucc 108633314134, Int.ofNat 232004766616, Int.negSucc 166549489197,
    Int.ofNat 170193154315, Int.ofNat 90873496452, Int.negSucc 207163223029, Int.ofNat 89613248615, Int.negSucc 56392832683, Int.negSucc 88645152491, Int.ofNat 144092814125, Int.ofNat 34429190531,
    Int.negSucc 62039352541, Int.negSucc 24120781970, Int.ofNat 498190953, Int.ofNat 18671522301, Int.ofNat 8994159269, Int.negSucc 4788502210, Int.negSucc 4465988050, Int.negSucc 1591824802,
    Int.ofNat 716159007, Int.ofNat 762826455, Int.ofNat 276943518, Int.ofNat 88862839, Int.negSucc 21165394, Int.negSucc 7895369, Int.negSucc 6043935, Int.negSucc 1194999,
    Int.negSucc 356563, Int.negSucc 53817, Int.negSucc 9611, Int.negSucc 1408, Int.ofNat 2741, Int.ofNat 2290, Int.ofNat 882, Int.ofNat 444,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 75713811603, Int.negSucc 211298530109, Int.ofNat 150810103413, Int.negSucc 219235702021, Int.ofNat 147247737580, Int.negSucc 230031713180, Int.ofNat 135606715714, Int.negSucc 232610192522,
    Int.ofNat 107808577838, Int.negSucc 209614867474, Int.ofNat 55269331014, Int.negSucc 141194279040, Int.negSucc 24683196138, Int.negSucc 17360025558, Int.negSucc 117958991312, Int.ofNat 140181603441,
    Int.negSucc 184293047330, Int.ofNat 259576210635, Int.negSucc 165930026646, Int.ofNat 237882946207, Int.negSucc 33784216096, Int.ofNat 31248146863, Int.ofNat 143120014554, Int.negSucc 226298917260,
    Int.ofNat 195615260711, Int.negSucc 255900757324, Int.ofNat 26166141383, Int.ofNat 35468834100, Int.negSucc 172242485100, Int.ofNat 266227212119, Int.negSucc 93190385513, Int.ofNat 49023967380,
    Int.ofNat 120165183631, Int.negSucc 211136851028, Int.ofNat 48171259809, Int.negSucc 2129717774, Int.negSucc 74089555092, Int.ofNat 122021917657, Int.ofNat 29507167648, Int.negSucc 60023316821,
    Int.negSucc 22462184896, Int.negSucc 441037146, Int.ofNat 18891381427, Int.ofNat 10219035043, Int.negSucc 4589724664, Int.negSucc 4917264378, Int.negSucc 2010101555, Int.ofNat 694665469,
    Int.ofNat 848321069, Int.ofNat 336065291, Int.ofNat 114563386, Int.negSucc 22826362, Int.negSucc 8951674, Int.negSucc 7578144, Int.negSucc 1528670, Int.negSucc 473448,
    Int.negSucc 70516, Int.negSucc 13534, Int.negSucc 3217, Int.ofNat 2609, Int.ofNat 2572, Int.ofNat 1285, Int.ofNat 683, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 61103013846, Int.ofNat 8125077107, Int.negSucc 112475765350, Int.negSucc 8474679138, Int.negSucc 81890766014, Int.negSucc 41669091907, Int.negSucc 27423517203, Int.negSucc 89606165430,
    Int.ofNat 51800005779, Int.negSucc 145035561305, Int.ofNat 147737103645, Int.negSucc 191202440125, Int.ofNat 235326275492, Int.negSucc 200862484015, Int.ofNat 269722515099, Int.negSucc 145185293014,
    Int.ofNat 201599775607, Int.negSucc 18195228811, Int.ofNat 20519812595, Int.ofNat 131637257024, Int.negSucc 191575725092, Int.ofNat 199660550767, Int.negSucc 266448280133, Int.ofNat 101950923305,
    Int.negSucc 92824713905, Int.negSucc 93999806482, Int.ofNat 180248137613, Int.negSucc 164993295290, Int.ofNat 207379678214, Int.negSucc 9711986758, Int.negSucc 63668424159, Int.ofNat 119164657172,
    Int.negSucc 177289826853, Int.ofNat 11856736458, Int.ofNat 44865098766, Int.negSucc 56299468448, Int.ofNat 92946295751, Int.ofNat 21480724065, Int.negSucc 56453582264, Int.negSucc 18227590052,
    Int.ofNat 93559280, Int.ofNat 18110338329, Int.ofNat 10521158887, Int.negSucc 4412929254, Int.negSucc 5136653765, Int.negSucc 2316685922, Int.ofNat 662351859, Int.ofNat 912589000,
    Int.ofNat 387945823, Int.ofNat 139726661, Int.negSucc 23970488, Int.negSucc 9804434, Int.negSucc 9159528, Int.negSucc 1882507, Int.negSucc 606161, Int.negSucc 89811,
    Int.negSucc 17312, Int.negSucc 5008, Int.ofNat 2049, Int.ofNat 2618, Int.ofNat 1799, Int.ofNat 1008, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 99857540919, Int.ofNat 206725622254, Int.negSucc 202147067887, Int.ofNat 219658122775, Int.negSucc 207277711283, Int.ofNat 240670753881, Int.negSucc 208454097318, Int.ofNat 258913447663,
    Int.negSucc 194633930842, Int.ofNat 256652713518, Int.negSucc 152437317326, Int.ofNat 211758962043, Int.negSucc 72525286545, Int.ofNat 107835667989, Int.ofNat 38689374092, Int.negSucc 46239397726,
    Int.ofNat 146824958205, Int.negSucc 196237487984, Int.ofNat 191761419980, Int.negSucc 248594525774, Int.ofNat 123557561729, Int.negSucc 133769834685, Int.negSucc 32891605743, Int.ofNat 90461682510,
    Int.negSucc 150187813943, Int.ofNat 217380213512, Int.negSucc 101509682885, Int.ofNat 89315816985, Int.ofNat 53816059280, Int.negSucc 132176198754, Int.ofNat 94657448551, Int.negSucc 115779320395,
    Int.negSucc 13231274767, Int.ofNat 74639480194, Int.negSucc 40021195884, Int.ofNat 61008120899, Int.ofNat 13030914344, Int.negSucc 50972310257, Int.negSucc 12341710564, Int.ofNat 1795791290,
    Int.ofNat 16448461168, Int.ofNat 9872003578, Int.negSucc 4321129693, Int.negSucc 5107422854, Int.negSucc 2466947304, Int.ofNat 631381445, Int.ofNat 952367673, Int.ofNat 426878517,
    Int.ofNat 161772790, Int.negSucc 24679461, Int.negSucc 10401127, Int.negSucc 10677426, Int.negSucc 2231739, Int.negSucc 747774, Int.negSucc 111422, Int.negSucc 20569,
    Int.negSucc 6413, Int.ofNat 1011, Int.ofNat 2319, Int.ofNat 2420, Int.ofNat 1430, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 94857753056, Int.negSucc 110667429176, Int.ofNat 182867786497, Int.negSucc 96138164165, Int.ofNat 160485448731, Int.negSucc 65434143273, Int.ofNat 117897984536, Int.negSucc 16944740370,
    Int.ofNat 50521556547, Int.ofNat 47386381992, Int.negSucc 40479020696, Int.ofNat 117188555399, Int.negSucc 140354140416, Int.ofNat 170041960298, Int.negSucc 215135559960, Int.ofNat 174898789914,
    Int.negSucc 218038940248, Int.ofNat 109193901184, Int.negSucc 118455094886, Int.negSucc 12263492267, Int.ofNat 52286968890, Int.negSucc 120314793781, Int.ofNat 181682154728, Int.negSucc 127250528088,
    Int.ofNat 148036829249, Int.negSucc 20897750865, Int.negSucc 28407744797, Int.ofNat 82240577479, Int.negSucc 141726214376, Int.ofNat 59513569545, Int.negSucc 46493639183, Int.negSucc 26583392551,
    Int.ofNat 83041423937, Int.negSucc 27708672771, Int.ofNat 30823090509, Int.ofNat 6469985268, Int.negSucc 43406154700, Int.negSucc 5972696599, Int.ofNat 3995700600, Int.ofNat 14069652419,
    Int.ofNat 8423476838, Int.negSucc 4316663501, Int.negSucc 4838983037, Int.negSucc 2439725400, Int.ofNat 610760088, Int.ofNat 966388482, Int.ofNat 448293827, Int.ofNat 178209500,
    Int.negSucc 25096048, Int.negSucc 10718614, Int.negSucc 12010264, Int.negSucc 2547825, Int.negSucc 888016, Int.negSucc 134468, Int.negSucc 23086, Int.negSucc 7108,
    Int.negSucc 471, Int.ofNat 1606, Int.ofNat 3129, Int.ofNat 1950, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 54706958188, Int.negSucc 94052373967, Int.ofNat 114731236715, Int.negSucc 109413459959, Int.ofNat 129328098629, Int.negSucc 137485785253, Int.ofNat 148715795298, Int.negSucc 171612052963,
    Int.ofNat 164397025947, Int.negSucc 199277248894, Int.ofNat 163825673345, Int.negSucc 201908231986, Int.ofNat 133368044449, Int.negSucc 159816075677, Int.ofNat 66275044618, Int.negSucc 65238505746,
    Int.negSucc 25557748604, Int.ofNat 59498366897, Int.negSucc 104729934967, Int.ofNat 154325646096, Int.negSucc 121950039894, Int.ofNat 149294288298, Int.negSucc 57253337820, Int.ofNat 33079571967,
    Int.ofNat 40189167291, Int.negSucc 96653472933, Int.ofNat 77822893881, Int.negSucc 103608525692, Int.ofNat 25436271807, Int.ofNat 10214734511, Int.negSucc 31030485992, Int.ofNat 72529948710,
    Int.negSucc 19304852582, Int.ofNat 6507618340, Int.ofNat 3022865907, Int.negSucc 34141462523, Int.negSucc 270021474, Int.ofNat 5926042103, Int.ofNat 11182070297, Int.ofNat 6464063984,
    Int.negSucc 4343791490, Int.negSucc 4363569260, Int.negSucc 2241373101, Int.ofNat 603513443, Int.ofNat 954953011, Int.ofNat 449575841, Int.ofNat 187080943, Int.negSucc 25369946,
    Int.negSucc 10762136, Int.negSucc 13040968, Int.negSucc 2802476, Int.negSucc 1014288, Int.negSucc 157301, Int.negSucc 24862, Int.negSucc 6935, Int.negSucc 2261,
    Int.ofNat 474, Int.ofNat 3889, Int.ofNat 2558, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 88579705626, Int.ofNat 138724959749, Int.negSucc 175352208680, Int.ofNat 133343301308, Int.negSucc 168225953570, Int.ofNat 120197059632, Int.negSucc 151005383856, Int.ofNat 95360047257,
    Int.negSucc 117221253343, Int.ofNat 55440903181, Int.negSucc 61978068905, Int.ofNat 1218128898, Int.ofNat 12409292095, Int.negSucc 57979638493, Int.ofNat 90053504499, Int.negSucc 102361436342,
    Int.ofNat 140069885950, Int.negSucc 107683339766, Int.ofNat 128744971751, Int.negSucc 62378091788, Int.ofNat 48258016361, Int.ofNat 12532186774, Int.negSucc 56104475792, Int.ofNat 64888252855,
    Int.negSucc 101420606672, Int.ofNat 53344891245, Int.negSucc 45771130504, Int.negSucc 693742764, Int.ofNat 42000175971, Int.negSucc 29901650208, Int.ofNat 50545919863, Int.negSucc 13258869799,
    Int.negSucc 9402556281, Int.ofNat 2598828420, Int.negSucc 24181143249, Int.ofNat 3880925945, Int.ofNat 6997412098, Int.ofNat 8045976619, Int.ofNat 4344298300, Int.negSucc 4313834363,
    Int.negSucc 3731687078, Int.negSucc 1903885059, Int.ofNat 605978549, Int.ofNat 919478414, Int.ofNat 430540306, Int.ofNat 187338470, Int.negSucc 25600468, Int.negSucc 10558618,
    Int.negSucc 13673103, Int.negSucc 2971830, Int.negSucc 1113542, Int.negSucc 177587, Int.negSucc 26094, Int.negSucc 5982, Int.negSucc 4127, Int.negSucc 993,
    Int.ofNat 4649, Int.ofNat 3225, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 1411705813, Int.negSucc 17419624313, Int.negSucc 1833005499, Int.negSucc 5921914963, Int.negSucc 15529058742, Int.ofNat 16689751120, Int.negSucc 37023943125, Int.ofNat 48553679948,
    Int.negSucc 62991755733, Int.ofNat 84441783915, Int.negSucc 86784018913, Int.ofNat 114062197028, Int.negSucc 98340871473, Int.ofNat 122646846425, Int.negSucc 87080851976, Int.ofNat 96575761483,
    Int.negSucc 48809830761, Int.ofNat 34825945032, Int.ofNat 5952190997, Int.negSucc 39679679669, Int.ofNat 50543026142, Int.negSucc 83459741304, Int.ofNat 57052789833, Int.negSucc 62983624291,
    Int.ofNat 23310420806, Int.ofNat 3691587059, Int.negSucc 16614943743, Int.ofNat 48052635942, Int.negSucc 25430577398, Int.ofNat 26153802742, Int.negSucc 7968775087, Int.negSucc 16596940218,
    Int.ofNat 4081772883, Int.negSucc 14849120501, Int.ofNat 6036865614, Int.ofNat 6973046071, Int.ofNat 4964193408, Int.ofNat 2393711247, Int.negSucc 4141789047, Int.negSucc 3006579453,
    Int.negSucc 1477775809, Int.ofNat 609427362, Int.ofNat 862240751, Int.ofNat 393464035, Int.ofNat 179038488, Int.negSucc 25796375, Int.negSucc 10146948, Int.negSucc 13844914,
    Int.negSucc 3039878, Int.negSucc 1174616, Int.negSucc 192712, Int.negSucc 27067, Int.negSucc 4583, Int.negSucc 5784, Int.negSucc 2624, Int.ofNat 5346,
    Int.ofNat 3911, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48841083840, Int.negSucc 82940910935, Int.ofNat 99127768506, Int.negSucc 84581201619, Int.ofNat 102442334045, Int.negSucc 86199102325, Int.ofNat 104539345133, Int.negSucc 84570373401,
    Int.ofNat 100447086694, Int.negSucc 75459730923, Int.ofNat 84346885906, Int.negSucc 55158406427, Int.ofNat 52247418048, Int.negSucc 23259889366, Int.ofNat 6334696582, Int.ofNat 14226535510,
    Int.negSucc 41087317119, Int.ofNat 44188671101, Int.negSucc 68977943292, Int.ofNat 51761495773, Int.negSucc 59202559987, Int.ofNat 31872110750, Int.negSucc 15332931929, Int.negSucc 1566729272,
    Int.ofNat 29461919902, Int.negSucc 22858847115, Int.ofNat 36663408304, Int.negSucc 18817347038, Int.ofNat 6559647706, Int.negSucc 2780975944, Int.negSucc 16823074583, Int.ofNat 5959856160,
    Int.negSucc 7317391613, Int.ofNat 6258129180, Int.ofNat 5989052576, Int.ofNat 2242206147, Int.ofNat 852222897, Int.negSucc 3779432391, Int.negSucc 2257251552, Int.negSucc 1021618586,
    Int.ofNat 603347289, Int.ofNat 786372715, Int.ofNat 342662714, Int.ofNat 163316893, Int.negSucc 25867841, Int.negSucc 9568469, Int.negSucc 13538760, Int.negSucc 3000559,
    Int.negSucc 1190428, Int.negSucc 200408, Int.negSucc 28004, Int.negSucc 3221, Int.negSucc 6951, Int.negSucc 4183, Int.ofNat 5912, Int.ofNat 4563,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24581250640, Int.ofNat 57674682581, Int.negSucc 47124080024, Int.ofNat 52673846140, Int.negSucc 40734028707, Int.ofNat 42004110763, Int.negSucc 29395155252, Int.ofNat 24898369960,
    Int.negSucc 12875969479, Int.ofNat 1648372590, Int.ofNat 7613590383, Int.negSucc 24847218850, Int.ofNat 28354700462, Int.negSucc 47950991689, Int.ofNat 42993688198, Int.negSucc 58169722906,
    Int.ofNat 44588960205, Int.negSucc 47676435599, Int.ofNat 30168265630, Int.negSucc 17790929490, Int.ofNat 5396995089, Int.ofNat 16221301213, Int.negSucc 15971685916, Int.ofNat 31899672934,
    Int.negSucc 21358395712, Int.ofNat 19238616871, Int.negSucc 11086240194, Int.negSucc 4917197254, Int.ofNat 1887572089, Int.negSucc 12981747586, Int.ofNat 6992108896, Int.negSucc 2213733817,
    Int.ofNat 5029770020, Int.ofNat 4437383826, Int.ofNat 126836765, Int.negSucc 167007777, Int.negSucc 3232580271, Int.negSucc 1549931039, Int.negSucc 590843738, Int.ofNat 579116673,
    Int.ofNat 695986959, Int.ofNat 283719577, Int.ofNat 142150215, Int.negSucc 25654307, Int.negSucc 8860350, Int.negSucc 12784135, Int.negSucc 2858347, Int.negSucc 1159379,
    Int.negSucc 199396, Int.negSucc 28937, Int.negSucc 2367, Int.negSucc 7420, Int.negSucc 5414, Int.ofNat 6290, Int.ofNat 5122, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10289276054, Int.ofNat 15313105822, Int.negSucc 22469462614, Int.ofNat 18486958279, Int.negSucc 27806630522, Int.ofNat 24274353719, Int.negSucc 35458408173, Int.ofNat 31377803640,
    Int.negSucc 43223577920, Int.ofNat 37573448755, Int.negSucc 47731882162, Int.ofNat 39843932801, Int.negSucc 45045120213, Int.ofNat 35243929072, Int.negSucc 32440336300, Int.ofNat 22645500875,
    Int.negSucc 11152348022, Int.ofNat 4678964697, Int.ofNat 11675781841, Int.negSucc 11922854347, Int.ofNat 24940135303, Int.negSucc 19430864364, Int.ofNat 21079390944, Int.negSucc 14909561790,
    Int.ofNat 4641756599, Int.negSucc 3623821937, Int.negSucc 8786622812, Int.ofNat 5140779409, Int.negSucc 7956582296, Int.ofNat 6629081528, Int.ofNat 506996206, Int.ofNat 3066762659,
    Int.ofNat 2782239526, Int.negSucc 1250807718, Int.negSucc 677044380, Int.negSucc 2557685531, Int.negSucc 938996095, Int.negSucc 228390387, Int.ofNat 532763559, Int.ofNat 596200926,
    Int.ofNat 222542785, Int.ofNat 117969926, Int.negSucc 24978837, Int.negSucc 8053266, Int.negSucc 11653516, Int.negSucc 2627421, Int.negSucc 1085573, Int.negSucc 189787,
    Int.negSucc 29664, Int.negSucc 2316, Int.negSucc 7102, Int.negSucc 6101, Int.ofNat 6437, Int.ofNat 5532, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17261431547, Int.negSucc 39024038897, Int.ofNat 34472822167, Int.negSucc 38534385995, Int.ofNat 34046818211, Int.negSucc 36926872991, Int.ofNat 32468947472, Int.negSucc 33099624785,
    Int.ofNat 28660154495, Int.negSucc 25878516789, Int.ofNat 21670477428, Int.negSucc 14756283968, Int.ofNat 11373483469, Int.negSucc 857951471, Int.negSucc 791000045, Int.ofNat 12420892983,
    Int.negSucc 11601559092, Int.ofNat 20094960144, Int.negSucc 17091281226, Int.ofNat 18312058709, Int.negSucc 14936561021, Int.ofNat 8104082234, Int.negSucc 6777283869, Int.negSucc 3396875676,
    Int.ofNat 2064547807, Int.negSucc 7794012666, Int.ofNat 6368574686, Int.negSucc 3731660416, Int.ofNat 5054828662, Int.ofNat 1409173755, Int.ofNat 1075107887, Int.ofNat 1394135416,
    Int.negSucc 1901389091, Int.negSucc 784785111, Int.negSucc 1841561420, Int.negSucc 459485354, Int.ofNat 40863933, Int.ofNat 465961880, Int.ofNat 492880262, Int.ofNat 164456749,
    Int.ofNat 93229720, Int.negSucc 23709946, Int.negSucc 7173147, Int.negSucc 10251614, Int.negSucc 2329620, Int.negSucc 977824, Int.negSucc 173057, Int.negSucc 29814,
    Int.negSucc 3074, Int.negSucc 6057, Int.negSucc 6119, Int.ofNat 6337, Int.ofNat 5749, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6336369165, Int.ofNat 14814132801, Int.negSucc 11744251493, Int.ofNat 13216322063, Int.negSucc 8945487147, Int.ofNat 9962131131, Int.negSucc 4319735735, Int.ofNat 5072296224,
    Int.ofNat 1802920543, Int.negSucc 1107228160, Int.ofNat 8511484974, Int.negSucc 7647236844, Int.ofNat 14153716437, Int.negSucc 12962836581, Int.ofNat 16619876678, Int.negSucc 15182462718,
    Int.ofNat 14313093191, Int.negSucc 13065888686, Int.ofNat 7569510463, Int.negSucc 7109113918, Int.negSucc 547471287, Int.ofNat 86567523, Int.negSucc 5546176582, Int.ofNat 5027654718,
    Int.negSucc 4979573080, Int.ofNat 5676585760, Int.negSucc 1105486285, Int.ofNat 2913519850, Int.ofNat 1264708171, Int.negSucc 442745880, Int.ofNat 460231365, Int.negSucc 1960208957,
    Int.negSucc 641642201, Int.negSucc 1173891168, Int.negSucc 123440416, Int.ofNat 211105132, Int.ofNat 385155829, Int.ofNat 392063940, Int.ofNat 113507815, Int.ofNat 70027071,
    Int.negSucc 21809596, Int.negSucc 6245260, Int.negSucc 8699951, Int.negSucc 1991470, Int.negSucc 847810, Int.negSucc 151619, Int.negSucc 28989, Int.negSucc 4362,
    Int.negSucc 4473, Int.negSucc 5468, Int.ofNat 6003, Int.ofNat 5749, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3213552209, Int.ofNat 9061135977, Int.negSucc 6907129898, Int.ofNat 9871941212, Int.negSucc 8250111957, Int.ofNat 11249183303, Int.negSucc 10146629376, Int.ofNat 12688025089,
    Int.negSucc 12043570089, Int.ofNat 13445376663, Int.negSucc 13165549219, Int.ofNat 12692504504, Int.negSucc 12677638880, Int.ofNat 9870659854, Int.negSucc 10039694756, Int.ofNat 5188535262,
    Int.negSucc 5462473872, Int.negSucc 50145069, Int.negSucc 166239606, Int.negSucc 3787275617, Int.ofNat 3949045450, Int.negSucc 4451775898, Int.ofNat 5315095251, Int.negSucc 2398005026,
    Int.ofNat 3802056227, Int.ofNat 53821945, Int.ofNat 917222991, Int.ofNat 754467788, Int.negSucc 1275597757, Int.negSucc 15809422, Int.negSucc 1635125987, Int.negSucc 395103242,
    Int.negSucc 623250684, Int.ofNat 78725841, Int.ofNat 292484257, Int.ofNat 299377989, Int.ofNat 299200472, Int.ofNat 72097823, Int.ofNat 49853042, Int.negSucc 19351906,
    Int.negSucc 5298081, Int.negSucc 7119771, Int.negSucc 1640615, Int.negSucc 707932, Int.negSucc 128161, Int.negSucc 26934, Int.negSucc 5718, Int.negSucc 2622,
    Int.negSucc 4267, Int.ofNat 5470, Int.ofNat 5532, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9204933781, Int.negSucc 18679506603, Int.ofNat 18201226016, Int.negSucc 18412655440, Int.ofNat 17470912952, Int.negSucc 17669373010, Int.ofNat 15943422472, Int.negSucc 16092498289,
    Int.ofNat 13292715977, Int.negSucc 13316352279, Int.ofNat 9352426701, Int.negSucc 9187033535, Int.ofNat 4377339297, Int.negSucc 4012648217, Int.negSucc 776051687, Int.ofNat 1297349523,
    Int.negSucc 4768503286, Int.ofNat 5398665316, Int.negSucc 6356088546, Int.ofNat 7078666759, Int.negSucc 5250126249, Int.ofNat 6005040272, Int.negSucc 2591624725, Int.ofNat 3107667634,
    Int.negSucc 306136347, Int.ofNat 124809946, Int.ofNat 448767948, Int.negSucc 1485117193, Int.ofNat 178951907, Int.negSucc 1413209760, Int.ofNat 39922480, Int.negSucc 483951497,
    Int.ofNat 236586201, Int.ofNat 178729576, Int.ofNat 240594299, Int.ofNat 191102813, Int.ofNat 51390523, Int.ofNat 32497719, Int.negSucc 14029805, Int.negSucc 4008088,
    Int.negSucc 5370877, Int.negSucc 1250820, Int.negSucc 561415, Int.negSucc 101916, Int.negSucc 20535, Int.negSucc 9573, Int.ofNat 2380, Int.negSucc 6644,
    Int.ofNat 4795, Int.ofNat 5122, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_5_r3_e0_M : List (List Int) := c2_LL_5_r3_e0_p0 ++ c2_LL_5_r3_e0_p1 ++ c2_LL_5_r3_e0_p2 ++ c2_LL_5_r3_e0_p3 ++ c2_LL_5_r3_e0_p4 ++ c2_LL_5_r3_e0_p5 ++ c2_LL_5_r3_e0_p6
private def c2_LL_5_r3_e0 : List (List Int) × Nat := (c2_LL_5_r3_e0_M, 61750129025894635)
private def c2_LL_5_r3 : List (List (List Int) × Nat) := [c2_LL_5_r3_e0]

private def c2_LL_5_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x38a875021f28fb1e76 0x2a2081a498765030f728 true 0x385d03f5a978890e56cceacee165f6d89c3403b986bdea012b3203a90f246685dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d875938c106b2cdb3cfe6b10372d0098f61efc163bbef8a99f928aa64697abe7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248823c06919fa048d97c7990d59caa8d70544c8d7552aa1f15490983df668603e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090e6c0da4701e1e3fcfa6ae980d376c1c2dacee719a6fe1bd3921a477dfb3392d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d4449e0837fccae0e8d9c79a57eed36d76cee2a14b5b92e2c5eac36a9a368fc7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf71fa348d99c336e923ec1ef974e861201254c79a80f63b3f1eb0aa610fc81f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009545b7034c6abc23143e3ec33624369b1f385698632ff9faf63d2cebfb289d374000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276c193c88d93cbc17a145c3808acc2cb8fdcef43e6fe3ad5b6fc9b81a3c6748e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071d04f32818b253bf14a72f78991426bb979a1c52af85bec97059337cca4d2cce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001efebee78dd6b3493a0bba62192238bfc808ae4cc847d45211824cec862c98e940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003632d78e492e4018f292588f634fe6f01ade66bacbf7359321f3cefc782a4ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f34c52ae6a8e146617298eac69e7106a8967319cc635ca582107277c9f5faab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001150c0aea409e940bcdc0a24f15496190c0f15e144213ccca4140f6b73a9c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ff9931516dabc7653396c5d77d023e9c41a0fdc4c97350bb3f09ef94b1ea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e5d9f9133018b03bfd36a27031c77156b721a420d4da85fb7f3c2d2e28a54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127d578114ce19b6a75f22ff199513e34fb7ff6958f4413bc7d546370e9f130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3f40c1298492cffb8a1791eeba11106fd605417f585154f91e973be77954000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031cb7029250da7be3d5815b5fe18e2662aa569cb0dc0862b7edeec86c8f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142f29b02ebc3d2b78f1c7ceddf753e65818071b8119e95067055ec494f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006420215cfe0c3b87e8212ca50c0bc4e81be96edaef28fc5dd733cd9cb8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e6334741740f46a7253c4298767ded9c5789ae01403e5c914003329d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009921cb44d2c32ec342ccdb12d0b0faddcd7292e1ab51ade90fc853eff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023813db3993ef58543bf6eec55a4532f2e4d19d988256bcb1bf3edeb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b48e9d452c87e4274f66da24c81ae5afd71b63153ec185a646a580e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002093d4fb04d9436d626676e7d9f95a9501feebe6aa8eab62f7113ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5b2c97342fd8e3f93f0cfca6c1027c90bdb7c2bb77f0d206882f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017aff095c0edc6b9bfec2884eefeaa8187dcfd64d63940a5e3422d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007714effa81ab81f59b492a33cc16213c6cac95d90d1e1fae8a85d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbd82277ae94c4e85541998016dec14c1663cfa4d89331e799000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000433b51b4644dbd9d457e7a06538bf3de74ebe255342ccf8442e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066326a8631d41b9a33f326503f10574a0e42785b74be5dfe780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd505735d53569a194d06bfd030ab95d3859322e6614022ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026278ab764d6336a129337b332c7332e10322a54c994e566400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a61326328cab9347355d73d7083316dd9061aab48c90ee70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6ef6d73f5b19cdb5ddef9666ee922fadadadabaac6be200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d15380966cf8bb2c79eb26f46d09d3cff6fe9886596b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bd2e001cdbcd4f51e2f8208514253578a285e672c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000979274545ac549c8f247df388056f3eff806f9f122c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085305733589eb0f6c1462f16e56000c7a83b9719b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001862c6011a8f0071c787fd774bc21ec6a3ae2dcf7d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cce533e075b79c5e3694db544b55fa4d36dd72c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f63793e87dcd3133c9518dfc2f87d1c1a27296800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242f052e84b6fc46fc34d2b134fee95269cfba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444ff4fa879fc09f0d4fcc827a9efad8d1dc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031865961581b23b7f7d7543d6a08a1290be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004772862d1ed9baee692457fe0c7790eb670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030ed6c908902b0d46d639cc35dd49ca60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346e60253c54865dc7f4070ecd39e4b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c52724fccce4811d2fad02fcdbd08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001933a3d0f8f2dfc33215092fc858f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d22616f4ae6c389b5b999ce1ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bc074a889b054b7e9f26a314c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025b9dae3146b843643c748610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab25f4178ef9692a952e5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000388d8edca9855e5c3d33 0x70ba07eb52f1121cad99d59dc2cbedb1386807730d7bd402566407521e48cd0bb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9eeb2fe1d4ed782e5830d5ce92b3dfa30165c965e1cd21ddb3b2649a749536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df5da76540cab6da02a756af1e6e27934e953e2b15fa1a9c55d92af34ef88cd01c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000367d1bd42774ba378e9d48f14c3d45777cd3daa64f471f5da09b61aa3592d8d380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046fef110e4dd40cc5078df7e20cf4faee72a7e10a0fd5ecfda033e8a74ccd9e8bb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e24b48fca7405719e917d914ef54de9dcdbec3dad35f45b276b9a84afdb4be88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008aafec2f7b58560b7073594982fd9e021245023997745999d54db4f2d68b1b728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240f20ee41fde2013835cc17e34dedde4e09a12a88c1e1bc13a78769b1785b2de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b09b74ba4f8801db42c6602fb2a10f5c2d8a9832db0e6d9be2005971d7066509000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254a8c2aee7dd830bfab6fbca6bea4e8a5ddc054c919a77c1b67a9438a3a0cb9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052df4d226f6bf968f5f68527c52a35fcb19d120eebb0b71fb00851d09666ca9f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016e910e0e1c16006bc7215adb4e260541955f699585212a4622e4f3ca8691b1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020172737865c903391796d84bda74609d891f0dd3a23924db4bedc8a462ba3ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009225f6bfeedb9072b2d45c2cdb90ac3591b1ecf8c008bb656d1c387746c78a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088fd68211abfb5cc5ae3bf5ef9f7ba6b25426e396e9f20289f001565beaeb18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002816132dd8766312f9efc4d6d8ec89e56c8eb13b293185ca4f377bc4008c1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a3f383ff79385318b261d45a4e48d1fb394a2c4ee6fd3b477e13272e8f43000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0fc1826507c941464395a800ce867bb22107365a10aede283ba0127d01800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b8ef2cf9f4c8981e025c2209543ce570f88b39e15d652808bf48821df618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012490f9575bd4e66014f60674d3f391f9c59bd20f22d9ae0dbc883b4c80600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066574e9c1da52e8bb2d0693363048a5f367c1acbccf0dd6927673276b3e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000bae3adf6ffd52671e4221b27b85ad52d2be4319a9ac8aa0372a748800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008781c0e429b442e0517817ac54255be3025888dd41acd60079be112b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aea2fbef8501c01a37b71d2490df0ad4b32156f57bb6aa0b9fd929340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c1faf8a3ebc330bd757a50c73603e9a1ea1533736a75147c23984918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c9909c6bfd7fb2640073305322ac6b2e2bfd3855b8ca5118ca10c8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007257313b37af71a74157c6d177b12b5e978e4833362059f039b6338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024329139186abfd9b5e567904987f862b1d10e95dc0b4ef002387a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a348c32a8802cf0ad9184999e30531788d6ef8f6b94b1d602bbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170d57aa3dcc8656d713e50675630977939d4a6ddd3856b1714a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000268456da086c515f46ba033ef38a014e56bd24376a279f5c797800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8a1238bb20b1b19b15c626f5c72316361cbdba1bbf720f052000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100b521b7604047ed928d4790e15e0f9d1503baec71ebdbcbf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004893e2d3fa6c7c63ff86abebd53af1a6c7ff74d616986e2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055e3035dc0bb58ee918dd60314c4ba5ec758159a18dd8170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001652bb7d714dca2a3739ae285a8c03187b5d273b71e46f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001707616a0730e673d1eefbfe14228727ff1e227257e4f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005567aab21a4f31b0be07e9446882b4f3e75005c2c1d080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eb3be852f611419f69b290a809ca0b31f6d81484e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fba499bea8a4f930e8b1a6f3bad8ca99a80fe9efd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d40542236f0d1a6ca66c4ddcd38c0f8d246521a0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000233eec9106a6bbdf11e1f89b23139669ae2f90ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb3b85d8fa624b52c79bee616c8d6143009b840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b2268a9144c92e72c98f3ec039b219527f6ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf981eca9d01db59cc89d91d1632d87834a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048d7c3b947347165079b48169b032be62f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000336dbedde776c8f6865b851a37b34ab7cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000402b2d3531371d4ae80425b4b409f059c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a4658a41a06eb1f3584b4066f3ad4ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002697fd7712b226143daf21a8a74b7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001663e8e35c54a95b4da43e5ae178100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4132de9450c32cbc0c008eb4dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006596d0cc9f67c300a402bd0730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028364f5c5a760b1c148eaeeb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000955d664e1d7cafbc4a9e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e7645295e646d81de51 0x3b8e03f00e6b24b86f3bfee25d7279b7b09bec320a93f02b8af1ae60021ede692543252cc62baaf04d97bbe39cb4ac144b0015657 0x80d8f8c4cfc426d432f87c01dba172d3cf6fc2c8ea3a0513c39eb65ee0139891296895b6263de544cd7c6bbf5ee7e2b6e74c0ca41,
  BSMonomPM.mk 56 0x3d72d59350f262eed0 0x204ab71b530975434346 true 0x8d77554fea40a3638daa4f4fdc138798184554d394be11f722d71e24663c146bfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008bf212ee8c609b9349f36f87cb05195ef7768f7f5477248be9c3739e5bd681bac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bb0e6b3cbfa7cdcf843b82589e6bb70cd5c582a522f577efee0c2f1aa8f3ca4ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000608d81887347bb2420053ea63efa3118623452746af801c7ddea08e7ae6284f8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001123f23ba4656b978c9d0a12026d3785d4fd5ea2840594b193ece24d71a0752c9580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013336cff9f09ae3f75e4e75521fcdccfb4a9068928bb364abda57d126dfbdac2080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176a43caa52a7b68cf2bc1ee94c3d4fc9da41b3261e2c5b0e58eb96413391b22800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001be27ad3bff82c15a1986a9bea6306ac84c09e5aaa75d2857915344912faa433d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d9c7302c433cf31c77d23bf704234a98083588d2049b98ac874315d5a505837800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016950cd0209a74457b78543d2e553b71cf9884bb4819e9ca50263db2312cc881800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087f7235258c9457fc35c4cb34752d1790a688040716715cc84b5124602b8d70c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b68eb36fe421b83d4cd6b9db0579f866b97414df8efb34cbb41dc31c561ca3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b68a709f6cf002ed6866180a737ec90929be66a58b954534aa66bfcdbca7180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dcb5234993a6f81944a59e927e6fad99ef83f1f645513c05d2ac6059ac3f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c25534ed6693d0bf43278da627501185174f9d115075d02a56ce6a5b8063e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb5b8605d82bec9c4153938a5e22cdb2fa1c486845006bdc8ddfd43d4d39900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019990fb20306b2a7e00f893b455c02ad449075fe58a7eafa519cc1120a0720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c90d34591f5d73ef11fd7eee91c70e0d952e97cd2a1738505419cf1dd480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000323bd54121fabc61ae3f5f11750d7a41cc10b4f29b3d58c597c24c71f818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000546c456c313a2f139ff58cd9a95315dcbd76b1c31e034b5418212c6d3780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b2ebd36c8c95641215beb0d94a2622fb401b76a5189b5bbfef970adee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084e628d24ea3412847fe0c818f9ece0eea68532eee968dcfe6620ce1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000570f0a64e72e0f8408ec87322d82a67b4bfe14c1c7f5835e6cff77dc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a14413acd225f846344c0ecc6f49dff85c9bfe55533aece9045f91900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ed531e4730f4e06f3f73aa81185b5ca89f9e9c6e0be5a6a0a1bba90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098466c48859f20ae711e8229d2301403f4181179b5238b6bb4b80e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038401ba8cf238602f432eeb62d49d509ab6f31b194efc584b018900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007091aa4e6e53cb8d250380f200cb449585a1504fddfbe5adbaf8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fca8579fd50af9a013c609797078eeea3065013bba26a2ac369000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004159d966a5bd0e953d98b455bc2dd11de024299bd5dbb7f6a29800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e460129e5bb5f8e27f72f105135601f96254a54d42f296a5b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dcd913e163462e656698d2f67b473facab2a082562e9308e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005187872d778c4b2c8c0ac6d1f578bd35083f0e6881a388fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa6ae7bd600452262e24cb5747b64a562a3106eec19f822000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171df29973a606bdbde81db51213f199800a1f1dfbc5ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f7b44dd7b298f56c2c356dc2872f5e92d88bb6318790e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053038196c3163f799100c80b7683edc643c0880ea7288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3aec9cd476b8b08900a4d256646ef694943ebbbc7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea852fff30ab9afdabd080dc03b1f8066f5dde0670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af695892123fb4d6c410030cec4607002e5a766fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020419f4c524a66c3da8d7cb5c3dcd12eb82aa936c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003583f940428509d045aaa36685825e8940f4ef20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003673e3174f48d090e28db12604b792f724f06400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e62c155728c79a4a54c8f9e716ab74a2ebf20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044d3472d0a5888f3965644441222f85b56b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000525df8e12e202fea0075ec34bf79d088e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e96312ad9b396bbef3809ed0382a42a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b60d90429e2c276a1b72868715da024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026317c881c72a4c5ff35ffd51608720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0c5f550cd2a2b19314bd8fb992a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbdcc0c5356ec020ecd884d95b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068815cad85fcc71bc3a05d8c88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023ee1220d3eae2b589cdc24b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000827b434776ce3e64382804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f8f773fdbee0264126d 0x11aeeaa9fd48146c71b549e9fb8270f30308aa9a7297c23ee45ae3c48cc7828d7f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f392e8c1614ea3737cfc695035f11ee4cdfe3785a12f83d03987bf0bd88145c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230a0063cb34c02c36a4d99200956e07730c6e7de3104343bafff2b99bb1405143c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c3d313c63a8156811893c6d240b0cc2fd9d78b466b3bef04061a0218f4b9edb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2312b539008b920b2ab288f597c4e796409c854ed33a1e2f794819b0d8e8db6bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c18cab822f9e2e970b4c378419f16246f11c4b1de9be7fad0dc55decf4b71bf70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c158ddf22bda565e515ece64840bd6af65d4072c4ce255e5cc68378e73f8a666000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000192134f43671db69b19ee4bf3148edb1e96b78d90e13158bc279f39529d2f48100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015cf04feaf7abe2f4b633287383890050fc4ef85a336876229ce93d635a1a572330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac55d17efe0517ea51523ec9c0ff7e3cce8f6cef123c34bc6d82755609d9ce18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cff0226a81baf4e832ba7399636dfad439b2313ac2f8942b822cf1d7c34a7aa9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f09458ada87d5583c262b5848d7e4e87425ce046bbe7b936932ac781b4bb530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000507b20b042c34ac20adaedd4d59902deb96b0eeb8ef5c0254c5499786d717cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f485b6a6e250b920a61a4da5b1d5b6b9fcbefddff8133d45c16963757424a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001573cb366eddee67cc2e4eee511f1fddbc9d63b7f9e05c5163273a49f2ab4240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6df687c9c171cbbd57744325662b4bbd745385ab9c3bfacd9fbbb02213c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041a68457f242e2e379986bc6576388401e5191225befda39153c2bbc1a7230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065c346152a2f20483bc64d90670924e382922ab8b7d75f163428b94a4db60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094895b37db2dadad62b4bee1dc0db999a215329501a99a727d132fce3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f322c6b476b51593acb7ca4a6fab569e97fc68affb6c07ef0cda11cb004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe08c410a7540cc70450da3191f9fa8a91ad78452916743735eb253eb5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b607306dfd9b020b8be4bc68c58467349397dc95d8b85307c02d30f8e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014de9288a80e76d5c13f2a2c25b746590651a4090b62bf74bb962ffdf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c8b871fe41553099dbd5b6c281b70fb321f015514dd84fa906681b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015588c9a6124dfd8be6aa964c9e1e4030db48621fe8d7ea1192ee75cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002867ee934f848a01ad908d531bc370b7c009cdffe86abbf9c6c15ae4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112504b0a7d7be8a8231bc2b843664ee31120b724599e33582bbbaf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021bd4d3c798d7114cda4a9b8200c08066cfdc3420754ac6d0127ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae1cb764379419ac1d0d46770ee064ed03111bd3a6dc2dbe1c1fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016192b0dcd258300c9441f73d4d8f33115f058c90c0dd8597efbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057af6d10eae4f2b35501c1c4cf37897fdbe1bcd0aabc1c06e26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5f3ba884fddc003c892d7a74d03da6dd419977629c26ebb9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000231b0515da0711d445f4754fb48bff44e112c2dd8ffc8e1a920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000497da80e3c6d9ee4da743f94bba4e23f45ec0bb6462b2e9b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2c1078d8289d47b6f4b09aad799a87fe9c35f6e0d38f0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017359cf66c50b585aaa14a11706425ed41450c612823b8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d1e9e656465c9ffbc536f61f4917c6f07cec318fe8296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b1846959893a57465e1410feca26b31fa4fe28c5b9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fd9c5527d7156e959dd3ab6425b10c306fbca4f49500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001130951c62ec3dac1a610e1927f8d06e7fa00efabe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001673977b1ad5e0603d480eb6c98111fc90c94514710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002766bd1165858ad39bd1bde0ebd06e13a540d446000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b605f7590829a234fa539f2260d4220f4bc568800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436088dfa60b801be8a5dfba27624181ab19c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f99f0641a29a0da14ddf281d20ea4e3592ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053f2551db51eaf6f468bf3824d56627e9420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000449f8a2e80b13ca3a124988292449302d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000499751ed9b827ba2e810b23a6ed12e4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033b5704a45e38c3cd8201a843aba063200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac54300ec452f20c3f1c2791b924200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c3e8588b8075c8e09c5b41acd8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea61552d48403d5972f4abf36f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064a1cab1bbbe927f4eabe11ecc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023cd020c5f5b15576bf3fc9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ff29dbf39955422bc5826000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b752ccd0a712dd97be9 0x93d5ad63f5e730c96cb44196621cad4cc8140b6232d7b50a890e3206add17876a975ec54b64231f3ffe89d194ee9750d19e4f7fa1 0x13fdff9c44dc8dd020eca4f01f5f9c3eb475c32241a4878a43835101201ca571f6f42446b25b8d34156e6bf9230d670bc7b76b01ef,
  BSMonomPM.mk 56 0x4a058e2535b0cda28a 0x19703a5425f01626a46d true 0xf467cfa972aafe4a19f96284e8b079765545fdea96546fc35aaadb24372fffca680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ca5f84c622ad293bf3bbf6b3914d89e4d47353ce34e55bd2fc6d571735f6847000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e693600ca526272662b1eab7a5f6b2b831f24934e7919081994aa7b0753423c1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023ec624b226675ce535658e133a95db84b29a6b55207ea1ce6f88cfd5ee9c336c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d9cddfbf26ce967865d4c4ddd831cb9ff5c7f81df96193f93379dadfa8640083ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082022e8992a025d7a008e3739ee1edb16b94f80f8a9c31521e5e51fed1d1bd92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002873e4c5c55519b374562badc46df7ad8872683b6581198d4d44204791707caa080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2d4479c71cd53c5163f09627c5e401f80da439decd106d0df0fe1f9eb6af934000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ed689518655f483830d848463f2d31d33b5a2ee81d38efc2ecb499603a985bcd60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbfa9292f213c82943945cabcc417cd75c9afa2088e3a8796d7bb065cc7ae220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eadc303387c1a4ddf8f9f08fcf2b8caa0635a85c367b9f956a3743b7d4a3a4820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067684d931c93dd4e7113e15242d33f5ff6f11aeae8420a68ebdf07c7b52edb200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004af6ba3df6d9f87703616e3fc80e46d087038637591713672241e7c8d7f96ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c4589c4270e146e48ca8b87448ec35551cd78b922633258b3240d95789f50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d86ab72519e3ab3fe8fe6aec620b5760fb7cb3c38782fe8f975465ca3905a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a0e34f79e427683a66a8f8b1a3bb9727f7e214e226edffa33c879e81bcf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c261311fdf18181c2166c826302d5b36dcadab043a0d6a2c54df24c2ae55c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6a156fa413e8e9c16890304a3326b2449b78aa2f41c2388dafc21a703000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000568543dbb3ad0cb0f075ac76e6c3f893af4ee4eed9de1efbf2023e39a4700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e4593cfc2aaac18bcc209ff3b377136f9161553ecfa1ef51f66e5fa2940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008136b18a2db3a3987d4e4dfe5a6c5bc3f11d115d88422ad6c9e3f60bf700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000675230f518c357ea82f6fc9b6382c828c7d25078f38873230d49f4b6a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009522d2761160b2c47aa41ae3677455100a1de512356666ef4485918ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a0cdfe786e1f84a1e0243263426ce5ee0a4ff2fc80839d10f018c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008664da064afaba589f4d3be9771da63b6dd7dab814efddd82fe1624c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000820b6424ebf0c91bb1c48b724df6b1eb5b7b422dc8c6eb16bdcf2c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f3bc4219e8ac36bdc18dc57328361cda8775744f2db365b0b4ca50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006448a9828f1158a72033f9a00d3a659fa2da06c282b5a9e58607b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354dfaca67859c915ad31c6af433ce7592200d721e92e3c5c0ed400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c91683715fe4dd207d6215e9bdfdec3c640593706a89c19c6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179e7b315abc7bbc0c41534de9fadecedf5f31c85b809cee0d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001caa60e379f7b120eaa1e5b572d4845fbd50fb102ac44c858300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008492769a6e373caac06fcfcc94034630d2cc772c2b0c6d48400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9b57b51c49af35a0bdd80f3c2ea52e94a5e2de2cff399c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c01629aa12c85d4dc4e12d80ba85ac6f3ca62e85cc376000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030d6998fd55946d51c3d1b6e60231a87e5c6104adb1f7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008047f86f768248d7dffee462db7f24c66bf81e5a69040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad69a63089c21d49351b14f8999e995defa64e46674000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e0dfa373146ace10a5c423e76d9e4a1412f4f9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5095ee4f880fa7e19609a2b2d452defd941c46800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e3138efeca49edc9b2f150e1a8619e88426c86ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b5f8718ee92377044c6e1526ea3a9e13a93fe98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a404eb91f2a21b9432ac0ec1e9f9f4cb1d1e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057edfdcb52db693810c97ca25e83fe140a63200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000588c4452ce4a36c1ef99db2adad718f0ef380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c01200a9eaf0045275f92889cf5800189000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0bb1d207721dce6378bb394935d2778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407cc630bdfe583f1d27927103da0fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f9caadf509b61554bced007d5b328000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba306fba9ca912f6dbb67850453600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d89cc61df405c181e1c62fab61000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061614a9fc7c90c8b4d6df5d69000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e2d20380e02dee95195611c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007769b3a0088ff3dec169d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f2aa7d600259c22045 0x1e8cf9f52e555fc9433f2c509d160f2ecaa8bfbd52ca8df86b555b6486e5fff94d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f2306c3230b85d5b5406254a8cc2abef77fbc5239022ecff1314720fa08cd1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c891eb1ac66cc0551199eeb961401a3d3ef8ee42d87e06c3cf9b9d56a1d12e93e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5e0a5c4e5840166f1ece6395a1108ece64ad9667f3bea44bd2527feb306950a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133daf6b9eea0dda6f834b022bf117537254705b4f5d720e88e5bd6527d7f1f5c260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d00f9e82fbad1db35c93499760d228a17a25d4b1c07d6db0a9f90a8751fb05a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002595e17ee3f92f6c4614d5cec75525bcfad3f75de7284e4946526ab8298f2498ef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4295f6e1e2998f64bae3f567ff65682c6299abaec202ad1d2b8c4a9afb17e760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025ad3f1b28d490af36c5f91ae767eac2bf15bf01c58f9f3b77f4c74c8eb58360998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4b67635d5084fbb5c0cb40f15da2a74558343e166f3204b49b17339d6359518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001673519d49c97be8325162c706a13ba2f153a1a2b6ca390e20986b89d9711b81f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000935163f1d8f82bb502ae8668fa0b6c2dae4658a729ac8d9ca0775a9a170c0ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b01381626daaf0afcbcc8636038109accc44202a28576625197e68634b0ba7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000418b10a734fcdc15a2a630371b0382317fcde38e268d840f67e7461bec915f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250a081d0db2e949228b59a233e008cb24079f981fb01254f7df5657204ea0f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e5552d79e446c811aed29f53d89b4ecb6129506b8f8ce39182abd0021e0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007147b27d659c8258fb4a89549c32b856ddaf6a6e93f98848ad1937ef047908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044c4c19b4aa5a248684b6dd470bc43aac16f804db33b51a688f7d1bca2d54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100072e2d6dc6915dbe8bd1490f1caeef206ad49fc73d7d1eead62e960e16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae6647df475cf5e9ac716f7ad0c47842084edfb4ba46032452299c1b614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b51ec50e2b00ce3553483ddecc78f80d33bf09659d484310a9bebb1392c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014be0b62b11e5876a21727eccd2032fc9b5606203768a9833fba0db811800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023d0984acf4d5bd901cb8f08af9f7a6efbed3f22dc0d413982037b1e6b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e1cbaed485ce9322fe89fbd5822f8274697b19d9b2d140ef7b64045000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000247c94d318807bbdf5de38ac0854c27d5bb86bbb63e3dd2a76a534c3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021bf9a6b6c1b669b876707d4c18b8c5575623117542f9ba8492c47f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d22c113c0f7e76597f19a07a7c3b6bdd76e99734065d9bcf99a7e3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d708027bbf9ad43935ae1ccade6068949e645891b9d16625c528400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125779b6478d519f27ac593949e4d7ce63dc8560a686870cfff984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141617482e10fa90431c94510e97c8f881ee8f50050ecae0edc2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009220e04118a40ba55fd84d3e01acdd837ccb375d4c27ce4d4e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abd7cf2616b1e7a920bf70d793b10fbd59317b486b13ce4710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000399e8427961a691059d8966b9d4b1db83321ffa9f6b119138c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047f21cb0302623751921e2cabeccf7223195cabc3fb3bd3d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011f992f221679a8566387787bc88208f982c2a7b1485af80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177f404733ec3d050e622134c535bafe4f012187a58203e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046c5d80db33a42f00a30d6fed4d527c1c4427ac1087d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f2157e53abe1f2f9fd4d5c23baa3a85eabfe8656f5f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000daa6956823be30f71996136466ab7736865136b7894000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012757c354e53c64b68cdeb83e1fd7f68b598ff8bc740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020da88469a8a24f1d7d79339216e7f4a94fbf196480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4fcca85269a14cb58ebbb2aae69bbbb0b276f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cacf2a8e96d688e58636016c347cef2c4558930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b468498f60abf2e8f87e5b16e67c09a53ab9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005459ced665e9dbdb78f6029ad3923b542e00c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e317745785c138353af5cfe219609aca7980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005562bc5d33e72a34eab0c018c056e8ba580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051587f08fabfe237332d5aa5947c2e3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b805e17e8dd75b373a08c79f2a5656c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d429af884bcd2d7eea6b49ffd1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019dae70d162fa2ddadbb5c1b654e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5399954a29543fd26ec6ae56e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c99f68e98bd0778151ddf34500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202486e372bd1d873ebeb38e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000683f8efb4df99f49727e8e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002573ea8d108f41643289 0xfe9b1566124ba1e89e9b740bd9789639d2eafc70e9e06cfe88f0c2c05936275934c1fc5d604f0592048fe95616be88801f3d2f4d5 0x226eac37cb74ea68ce4ee0ed539bd0030822d6a3dcdb2839d2987eb9117f2dad23f0d615de3598748940d09a398d33adcbd78696f7,
  BSMonomPM.mk 56 0x4a1d465409884c286e 0x14192cd913feb89fe4df true 0x14d43f084347650c8917d43e815aafc7d3071ce79391ba651848f416ff5d2c58da800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03c8b9c7a118992ad4fb3820846151e90eccd21e24830534586ad1c46cfc3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9b77cf2a56cdfca1f4e2d5838f5b1e8ac74d92f5524aeabe8659d8d6dc658f988000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081de9b16209f61f65e4f51476caa9e7b6d70bd4a1d6a1a9381d20065c7662f2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290808126de77fb602ee0645b2c280c1f43f76eeeda8fa5e992011700cb725e22480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae6a9790b156bde2f2233daa44dfa66460e62c7eb5bfe8ed3d7c15f13e2e2b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003885cb429f5b2cffa340bf8b93d443b8814f1527d2a2e8bc794301fde4d25791f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000570485131ff232e18db8b24ca7ec897e445f54f3956ec0a13934ad29a7a33968800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b763f501d26e21d7a28a3ab96819aac2827de6b4a3c8843e3d928bd56ca6e1efc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a7994e3ffcd263e79af96b976b79472f4547d9a72014c96c4d52aa5bb4379380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014df4a233bce34e60787e0484ee85e40650aa5cb8cd6da7e7e1fdbf44ec0c728e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037d7e9949891ee0322482984ab85ccfac2f5cc303d4a3913c6236748e56ab1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b922c72cc88104827ae9387b386ca589ea4fdece9edca741c17d865024155180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016594b47fa3afd2b5781d4476a1597282d98b9737afea268402154bca74b8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018665a532a335d2deec848e58d5c68499238b75f07179a7c1a50926fcfd64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000625910ec2912c23aa1c82d2fd269941632018222ddf8fb9329ffd9349476e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408f76a1d5ff4d346dbc33e925c5b73ab2a30e80629ce8f61772e731d849140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135bd443c34a9ef74043727951b8542f283590cbd8fd2e22fd54a21d99ca800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fbfe031178e941a2b541d45c9d7f6fef9284a05ab0d8df0a48db84d03fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ced253a259b2a66e15e713824ab8dc7cc91489413844db1e12244a5660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0a326e6a7db89b6394ae37b83f469dae349988993b3fbbe625c7c5ac3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e7b2d29ec25867237b80fc38b979f152c5cf18f38ad0ba31c9a3dc6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e074ad21a205a80d43624b5be1440574cfec019ae944003626e553f5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068ce2520041564f3347636be9c02d7412636321f84e06bcac80b7924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc1af0d53005a61f2db8ca0fc995eae669d6de61ec8f1e50f595175800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c2a37f1bb3c816f65e7f982c1a239b0126a87cd6d0ec2c166996d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091d35e8cca85a05fa141b3f9501eb60d3cf32b6d7a247e9375149900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056e3ba2598dbd1cfcccd0b5f76a9f90e57db9e73a91e25479a8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000522f0a46586f332b2bb0f386f1be3a9def05d338b11034ee8b774000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036892d8cf4c562d1551ea1da969feb90e1fb412385079c439da80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000249685af5803d35afa0546d50d8f15f069c73acd3dcb3fb8eca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac39c800d29b370149146a563d16cd1647b42d9f9098dcc4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdb0ed499512d819041ba8600707178b9238db64ab080a8e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3f3360245ebed841d90a997ba261d6c7ee7e87f87c724f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038dad95595f3541c6e409e3c59531a9acd477fec5437eae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b422e51fa33265be3777ee0bad2999aae410dd01620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4ad5ca8792a3b7d49117472eb6e1f969973499ba5c28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b204a1d6665082b5ac3624ba07fafe063223ecb3c26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020fa2fb5cabf822840bd49d647e8fa5f6f7c006ca38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001edddd978b7353e356dbd9125c52b060518aff3bea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043c5fa2b080e77c18283f0d0557735c989efc669800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fce5258a6aa94fec0d6dcea916bf335098fd2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068d1e5ed0ee11928a4fdd69033e6c69ae044ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fc20707167544230115a117d32529eab6cf20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076c41ae6bf4acc029b429c177dd7709a9f68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000647b2e2ebdf2a8214c9e0e8f0eba5b225c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e6d57b91170d9350f80b1499859bc7e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045961db463023dcf7eba209ed653f216000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030f55b682be61a9a4471499dd1b1f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce06610996b6460e2016560dc1c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7c8784118759aa795e432bb5e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f5bd4805fdc932483f7484c2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dedf27a87f5cf10bfdab30800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005efd0ad30cfae283036e8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d56303ec6494b4bf2b6 0x297f686e72957bf7da1f8ad45db3e3e4efc092ae14c6d8da51721de4e97f852c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052de6c9291c191b719f0bddf14cdefdd84dedb9adae97c40ac1a2b7ce1389397cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022bb2a229a72aa204eb1a20f6b2cd3650b70cb157d9ad643371040d93db67700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a8d205596d86d3007478db395896605caf9a440d3ebaeb4dc3a94caa2885ce808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a7f2c60765a22877959312cf872529ddc1f35301b9de661b6ff9fceb56d57900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344b9687b3b1ecf09b165593ac433118cea0c04364c4a6d81c8cf40318d2c839a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000434a1f6ae89a0b65e974fa8cde6eedf746639063fba86d1a46afb24224921c540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034deadc3dfc4a35b277150fb3879739ff88e6dfccdbc36053c948fd7201cd3bc7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f659ac68dd633a21a2dd67dd2b2cfdec8bfe041533fda01abf2aa4f1ec745f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc7d7098d763ff97e5f2510cd86321ea3f89342f990ab296324489d9300128dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b61ba0e5b908eaf47b907bae507f052681e3db0550b3f728bc0b417f79273d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c68dc8d9a3de3a34a39f60f6a3207118b6e34a11e60a866708ec8cad19049876000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002523940064340f14c916e137ecf969853faacb3d2c444cb22acf2940b63665800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003565e1c9b626e5af9ea1a8ab3c58c9c83ca6d35f82824b693c8b7f8154ee0fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3f8776122d7f288ceeeb295a1d13147314a87bc6bbc796a5ec893b88bb78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4dcce177017460adb8e66361d83e7e2697cb70ee4cd6cdbe652f735de164c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d676f90ef58fb415cb5a0d6b26bc5b70e9ee6317841c81adbf319625003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178353710f27f92022a82061ccd4ba3b0dc570a7aeecb66c8d005674a702c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a5f027a1867fd5f2ed9d3b5385ed81d2254961ce38827cf1abf13e7aca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002888bca7c22a343235475d64ca1eaaed06adbaa69f0dde130f0261d29e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5d5857d5d51c3cfd212abe27d8695b7e4706e331f94c930b52983d25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035a65c9ed1829e2b41a6ff25d9708e9be87ee505f19136805882971c6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176de0bad574688e52305bfdda3d842d4dcb09afb940138a707b045f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000372ab4ecf1dc8b0ded1684e20b1e2771e3a19a6b366d15481d844039c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b798f8757715ced3ea51660d6d2251f64deb8276dc9f2b614655f1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c6fd4cf49a2d5752dfafdeaa2ced191af19bdf8096a55c9badd33c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018ffea6f08f62c1d1d0afa87c4c73dea83b722523a42228049ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c302290390416664ea6ad5790c3bb75f4630fc159294592a22f7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011bf131f24cd3071f78e35f24dbba33d3ea4eb44556d6f92552380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1e7554f8e2d4e897f05dd68e0862b819ca34f868461afd50d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d9a4a7b8f015c5f66b9c37094cfda37d19889b2e9b6c139a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000595ea69e16ea15aff1757ff55fdf4dbca53e05b2d786fac75a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044590f0bb4f1fccb9684f533da56ad1166192207f2fafad2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bdde1cd2a0399ffe3629463fe17206b51a627bd2c9c5cae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171202feda156ee4e8ca0098e821536da30dcff64d2ce9a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d17d1064db547242fdcf7469907aeac2e73351775a4e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000604a29bfda55fbf00889a73feb1341ae5f35ade80eae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014cc3262ab8118e9f63d59cda4a4678253b2b8b267f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001333778bf4f14b410a284ac73329a7c44cc26a6a1240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030ec6a239c3a6aedfb95dd55ca083ef361011ebfb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e1b385b55ce29f604589b54ea731991049cfb1dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005774ff53dbd81c08df304007fb04d705d2b7f2b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051858c85eeaa7a2429bdb172b7ceb49e0334a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007441656be269f10ac538360b64c0b7f8defc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066e2aff7f638085aefa5a11185e6569b38080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f18eb07eea2d8fc64222438a5418a399000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000587fe3fd8abd1186e56ddce14329d7010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000482f73b52f8304bd58551b7323f28fcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003032bf20580bd02473543dbe3ec26b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cea22b28734bb09d5fee0dcb966000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e946add9885aa4d060fbdc9dc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005edcf42f6caa6df7e948b2ff8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d717d28da971fa87842810a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000684d8391e231ed24e3bf7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae471857c47d11fffad 0x15b0d1ddbcee08f50f85fe0499c16d8731a5769d9874aeca7a92cd59c6998be6b62138d2a0d7a662a3a65cfcee9a5023584ed95c40 0x2ec83259fb45b429a911a8d585a1732e4802bba7102b6c88e5e96e63645103aa89b0ec1edfc72442710e9d8696fcfe5f75b3d58807
]

private theorem c2_LL_5_hne :
    (bsSlice 20 4 raw_sep_bpL_cL_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LL_5_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice 20 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_5_r0) = true := by decide +kernel

private theorem c2_LL_5_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (20 + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_5_r1) = true := by decide +kernel

private theorem c2_LL_5_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (20 + 2) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_5_r2) = true := by decide +kernel

private theorem c2_LL_5_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice ((20 + 2) + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_5_r3) = true := by decide +kernel

private theorem c2_LL_5_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 20 4 raw_sep_bpL_cL_2a_uvs) c2_LL_5_pms = true := by decide +kernel

private theorem c2_LL_5_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 824832233917617 = true := by decide +kernel

private theorem c2_LL_5_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 47336142265097 = true := by decide +kernel

private theorem c2_LL_5_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 26210582635 = true := by decide +kernel

private theorem c2_LL_5_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 2067743184 = true := by decide +kernel

private theorem c2_LL_5_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 1440444348 = true := by decide +kernel

private theorem c2_LL_5_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 647161442 = true := by decide +kernel

private theorem c2_LL_5_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 33540435 = true := by decide +kernel

private theorem c2_LL_5_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 3563039 = true := by decide +kernel

private theorem c2_LL_5_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 218380 = true := by decide +kernel

private theorem c2_LL_5_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5.1 450 = true := by decide +kernel

private theorem c2_LL_5_hj :
    bsCheckConv80JoinFast c2_LL_5_pms ((c2_LL_5_r0 ++ c2_LL_5_r1) ++ (c2_LL_5_r2 ++ c2_LL_5_r3)) st_LL_ccc5 (824832233917617 + 47336142265097) (26210582635 + 2067743184) (1440444348 + 647161442) (33540435 + 3563039) (218380 + 450) = true := by decide +kernel

theorem cert_LL_ccc5 :
    bTube2DEq (fStageC2Chunk true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc5 = true :=
  cert_fStageC2Chunk_v10 true 20 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a
    c2_LL_5_r0 c2_LL_5_r1 c2_LL_5_r2 c2_LL_5_r3 c2_LL_5_pms st_LL_ccc5 824832233917617 47336142265097 26210582635 2067743184 1440444348 647161442 33540435 3563039 218380 450
    eq_pURev_bpL_cL_2a c2_LL_5_hne c2_LL_5_hp0 c2_LL_5_hp1 c2_LL_5_hp2 c2_LL_5_hp3 c2_LL_5_hpm c2_LL_5_hs0 c2_LL_5_hs1 c2_LL_5_hs2 c2_LL_5_hs3 c2_LL_5_hs4 c2_LL_5_hs5 c2_LL_5_hs6 c2_LL_5_hs7 c2_LL_5_hs8 c2_LL_5_hs9 c2_LL_5_hj

end TruthMines.UnconditionalPrimeGaps
