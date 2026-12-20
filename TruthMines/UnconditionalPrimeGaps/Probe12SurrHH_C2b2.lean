import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_ccc6_p0 : List (List Int) := [
  [
    Int.ofNat 5613920756425, Int.negSucc 10608093947519, Int.ofNat 8913654028747, Int.negSucc 6577205058068, Int.ofNat 4142411100499, Int.negSucc 2081799389337, Int.ofNat 665089245238, Int.ofNat 77118748770,
    Int.negSucc 297479950947, Int.ofNat 226165014358, Int.negSucc 69684489200, Int.negSucc 47007970145, Int.ofNat 86153839228, Int.negSucc 67208022480, Int.ofNat 27803560150, Int.ofNat 3740521417,
    Int.negSucc 17445455532, Int.ofNat 17010600109, Int.negSucc 10688380630, Int.ofNat 4697675885, Int.negSucc 1313741722, Int.ofNat 119204115, Int.ofNat 57052587, Int.negSucc 9802989,
    Int.negSucc 5238307, Int.negSucc 4031157, Int.ofNat 4392595, Int.ofNat 1154345, Int.negSucc 1552727, Int.negSucc 1198899, Int.ofNat 849852, Int.ofNat 2557900,
    Int.negSucc 4100971, Int.ofNat 1914306, Int.ofNat 1180993, Int.negSucc 2454108, Int.ofNat 1758388, Int.negSucc 1066777, Int.ofNat 723523, Int.ofNat 19970,
    Int.negSucc 1405449, Int.ofNat 2369686, Int.negSucc 1493316, Int.negSucc 652082, Int.ofNat 2276018, Int.negSucc 1827256, Int.ofNat 14634, Int.ofNat 1544199,
    Int.negSucc 1465098, Int.ofNat 101287, Int.ofNat 820710, Int.negSucc 865143, Int.ofNat 80570, Int.ofNat 436250, Int.negSucc 376378, Int.ofNat 40701,
    Int.ofNat 237310, Int.negSucc 106897, Int.negSucc 4666, Int.ofNat 75714, Int.negSucc 37915, Int.negSucc 19570, Int.ofNat 7288, Int.negSucc 17819,
    Int.negSucc 7194, Int.ofNat 2774, Int.negSucc 1492, Int.ofNat 552, Int.ofNat 1081, Int.negSucc 10, Int.ofNat 447, Int.ofNat 614,
    Int.ofNat 433, Int.ofNat 388, Int.ofNat 241, Int.ofNat 106, Int.ofNat 65, Int.ofNat 16, Int.ofNat 9, Int.ofNat 1
],
  [
    Int.negSucc 1557901497975, Int.ofNat 2951037405290, Int.negSucc 2490110808001, Int.ofNat 1825238343097, Int.negSucc 1085336975030, Int.ofNat 404449391481, Int.ofNat 111177605419, Int.negSucc 407572121168,
    Int.ofNat 490974353811, Int.negSucc 416722952157, Int.ofNat 264009399861, Int.negSucc 107052292188, Int.negSucc 6060346267, Int.ofNat 60195446838, Int.negSucc 66241219043, Int.ofNat 46837766172,
    Int.negSucc 22849764685, Int.ofNat 6021375884, Int.ofNat 1327991897, Int.negSucc 2328357396, Int.ofNat 1067317593, Int.negSucc 24372208, Int.negSucc 221341377, Int.ofNat 63153140,
    Int.ofNat 66614651, Int.negSucc 54391473, Int.negSucc 5411668, Int.ofNat 25287068, Int.negSucc 5634820, Int.negSucc 11262526, Int.ofNat 6288045, Int.ofNat 7320508,
    Int.negSucc 11246020, Int.ofNat 4030031, Int.ofNat 3748058, Int.negSucc 5558605, Int.ofNat 3062235, Int.negSucc 1607638, Int.ofNat 1493491, Int.negSucc 296355,
    Int.negSucc 2670659, Int.ofNat 4868738, Int.negSucc 3144060, Int.negSucc 1283171, Int.ofNat 4618908, Int.negSucc 3700324, Int.ofNat 28271, Int.ofNat 3098634,
    Int.negSucc 2930176, Int.ofNat 202508, Int.ofNat 1629732, Int.negSucc 1718414, Int.ofNat 164905, Int.ofNat 858633, Int.negSucc 744415, Int.ofNat 86657,
    Int.ofNat 465338, Int.negSucc 210892, Int.negSucc 6067, Int.ofNat 147473, Int.negSucc 75373, Int.negSucc 38060, Int.ofNat 14215, Int.negSucc 36210,
    Int.negSucc 14003, Int.ofNat 6206, Int.negSucc 3947, Int.ofNat 1634, Int.ofNat 2301, Int.negSucc 512, Int.ofNat 1340, Int.ofNat 1013,
    Int.ofNat 886, Int.ofNat 845, Int.ofNat 400, Int.ofNat 269, Int.ofNat 97, Int.ofNat 47, Int.ofNat 13, Int.ofNat 5
],
  [
    Int.negSucc 9006216592718, Int.ofNat 17155691958422, Int.negSucc 14777962164374, Int.ofNat 11396143012722, Int.negSucc 7693035493237, Int.ofNat 4320431829536, Int.negSucc 1733964682684, Int.ofNat 111614127582,
    Int.ofNat 629376193356, Int.negSucc 740828524056, Int.ofNat 524073483241, Int.negSucc 229890404515, Int.ofNat 6843101666, Int.ofNat 98907963173, Int.negSucc 109716558503, Int.ofNat 73452083873,
    Int.negSucc 31216755143, Int.ofNat 3758998783, Int.ofNat 6485087889, Int.negSucc 6230181803, Int.ofNat 2879854532, Int.negSucc 481011060, Int.negSucc 250127604, Int.ofNat 124826537,
    Int.ofNat 64672930, Int.negSucc 72078019, Int.ofNat 314729, Int.ofNat 29882491, Int.negSucc 9462484, Int.negSucc 11790684, Int.ofNat 8223743, Int.ofNat 6725883,
    Int.negSucc 11916155, Int.ofNat 4673733, Int.ofNat 3696389, Int.negSucc 5778642, Int.ofNat 3146030, Int.negSucc 1541459, Int.ofNat 1485926, Int.negSucc 417343,
    Int.negSucc 2536994, Int.ofNat 4864755, Int.negSucc 3272457, Int.negSucc 1145397, Int.ofNat 4584379, Int.negSucc 3775726, Int.ofNat 131421, Int.ofNat 3054798,
    Int.negSucc 2968919, Int.ofNat 264754, Int.ofNat 1599165, Int.negSucc 1732828, Int.ofNat 198276, Int.ofNat 843193, Int.negSucc 750825, Int.ofNat 102110,
    Int.ofNat 459251, Int.negSucc 215192, Int.negSucc 1375, Int.ofNat 145537, Int.negSucc 77088, Int.negSucc 36898, Int.ofNat 14106, Int.negSucc 36615,
    Int.negSucc 13446, Int.ofNat 6476, Int.negSucc 4279, Int.ofNat 1889, Int.ofNat 2282, Int.negSucc 650, Int.ofNat 1492, Int.ofNat 929,
    Int.ofNat 903, Int.ofNat 854, Int.ofNat 372, Int.ofNat 284, Int.ofNat 85, Int.ofNat 51, Int.ofNat 11, Int.ofNat 5
],
  [
    Int.ofNat 4221546456153, Int.negSucc 7845234176059, Int.ofNat 6232950858234, Int.negSucc 4076478242539, Int.ofNat 1949713434147, Int.negSucc 320741582828, Int.negSucc 589464537959, Int.ofNat 829368940266,
    Int.negSucc 631283712118, Int.ofNat 276267334281, Int.ofNat 21585377417, Int.negSucc 167746787611, Int.ofNat 173550669966, Int.negSucc 104422429197, Int.ofNat 26774446143, Int.ofNat 22022661334,
    Int.negSucc 36470801666, Int.ofNat 29368455834, Int.negSucc 16154573954, Int.ofNat 6069969657, Int.negSucc 1231596087, Int.negSucc 89665787, Int.ofNat 104886508, Int.ofNat 6123548,
    Int.negSucc 3602605, Int.negSucc 18692833, Int.ofNat 9022346, Int.ofNat 6480698, Int.negSucc 4536239, Int.negSucc 3971184, Int.ofNat 3293118, Int.ofNat 5023112,
    Int.negSucc 9012334, Int.ofNat 4476033, Int.ofNat 2179557, Int.negSucc 4931591, Int.ofNat 3505733, Int.negSucc 2139955, Int.ofNat 1644739, Int.negSucc 309371,
    Int.negSucc 2532421, Int.ofNat 4769491, Int.negSucc 3318795, Int.negSucc 939159, Int.ofNat 4438437, Int.negSucc 3846280, Int.ofNat 328103, Int.ofNat 2940935,
    Int.negSucc 3032732, Int.ofNat 393484, Int.ofNat 1538659, Int.negSucc 1770537, Int.ofNat 267372, Int.ofNat 820352, Int.negSucc 772349, Int.ofNat 131454,
    Int.ofNat 454591, Int.negSucc 228005, Int.ofNat 6395, Int.ofNat 145467, Int.negSucc 81824, Int.negSucc 34780, Int.ofNat 13674, Int.negSucc 36567,
    Int.negSucc 12534, Int.ofNat 5692, Int.negSucc 3217, Int.ofNat 1447, Int.ofNat 2046, Int.negSucc 96, Int.ofNat 1010, Int.ofNat 1174,
    Int.ofNat 869, Int.ofNat 770, Int.ofNat 453, Int.ofNat 214, Int.ofNat 118, Int.ofNat 33, Int.ofNat 17, Int.ofNat 3
],
  [
    Int.ofNat 7871810732041, Int.negSucc 14937896459440, Int.ofNat 12726996780125, Int.negSucc 9653922900608, Int.ofNat 6405357551712, Int.negSucc 3586667358467, Int.ofNat 1557354109258, Int.negSucc 382229438948,
    Int.negSucc 104696272031, Int.ofNat 174137856503, Int.negSucc 78825293254, Int.negSucc 18882162220, Int.ofNat 57575751137, Int.negSucc 44689482676, Int.ofNat 12716550304, Int.ofNat 12182921362,
    Int.negSucc 21063593417, Int.ofNat 17933567439, Int.negSucc 10664633917, Int.ofNat 4682646976, Int.negSucc 1519315204, Int.ofNat 381646118, Int.negSucc 91196858, Int.ofNat 2188017,
    Int.ofNat 39204578, Int.negSucc 31399852, Int.negSucc 100131, Int.ofNat 14399708, Int.negSucc 4163826, Int.negSucc 7505809, Int.ofNat 4905953, Int.ofNat 5707832,
    Int.negSucc 10099952, Int.ofNat 4839724, Int.ofNat 2301436, Int.negSucc 4995003, Int.ofNat 3384346, Int.negSucc 2061045, Int.ofNat 1806041, Int.negSucc 624263,
    Int.negSucc 2291881, Int.ofNat 4790345, Int.negSucc 3578979, Int.negSucc 652137, Int.ofNat 4340117, Int.negSucc 3983022, Int.ofNat 556927, Int.ofNat 2816377,
    Int.negSucc 3099261, Int.ofNat 538438, Int.ofNat 1452447, Int.negSucc 1793594, Int.ofNat 347651, Int.ofNat 776441, Int.negSucc 783767, Int.ofNat 169620,
    Int.ofNat 437180, Int.negSucc 237599, Int.ofNat 18554, Int.ofNat 140190, Int.negSucc 85928, Int.negSucc 31635, Int.ofNat 13176, Int.negSucc 37323,
    Int.negSucc 11301, Int.ofNat 6182, Int.negSucc 3730, Int.ofNat 1800, Int.ofNat 2076, Int.negSucc 341, Int.ofNat 1237, Int.ofNat 1076,
    Int.ofNat 867, Int.ofNat 791, Int.ofNat 405, Int.ofNat 230, Int.ofNat 100, Int.ofNat 36, Int.ofNat 14, Int.ofNat 3
],
  [
    Int.negSucc 4330823842618, Int.ofNat 8113590431526, Int.negSucc 6612105128310, Int.ofNat 4535510780780, Int.negSucc 2369312314793, Int.ofNat 551480479200, Int.ofNat 648841026704, Int.negSucc 1178652343236,
    Int.ofNat 1168428462031, Int.negSucc 846038499019, Int.ofNat 439978168524, Int.negSucc 109791582884, Int.negSucc 78256580160, Int.ofNat 134946940827, Int.negSucc 110836697349, Int.ofNat 59744539111,
    Int.negSucc 16959182510, Int.negSucc 5175405534, Int.ofNat 10107105603, Int.negSucc 6798649157, Int.ofNat 2448129892, Int.negSucc 79599377, Int.negSucc 399513480, Int.ofNat 128694615,
    Int.ofNat 87611396, Int.negSucc 79223563, Int.negSucc 3633891, Int.ofNat 33468927, Int.negSucc 9260966, Int.negSucc 13846266, Int.ofNat 9848351, Int.ofNat 6402568,
    Int.negSucc 12688648, Int.ofNat 5777529, Int.ofNat 2871343, Int.negSucc 5447839, Int.ofNat 3137724, Int.negSucc 1714632, Int.ofNat 1955575, Int.negSucc 1135348,
    Int.negSucc 1902480, Int.ofNat 4829283, Int.negSucc 3949919, Int.negSucc 278778, Int.ofNat 4224152, Int.negSucc 4152688, Int.ofNat 835505, Int.ofNat 2654669,
    Int.negSucc 3165972, Int.ofNat 713189, Int.ofNat 1334301, Int.negSucc 1807709, Int.ofNat 445721, Int.ofNat 711892, Int.negSucc 789370, Int.ofNat 218204,
    Int.ofNat 409067, Int.negSucc 246403, Int.ofNat 35286, Int.ofNat 130960, Int.negSucc 90440, Int.negSucc 26735, Int.ofNat 11853, Int.negSucc 38389,
    Int.negSucc 9272, Int.ofNat 6621, Int.negSucc 4583, Int.ofNat 2506, Int.ofNat 2007, Int.negSucc 711, Int.ofNat 1644, Int.ofNat 865,
    Int.ofNat 895, Int.ofNat 825, Int.ofNat 323, Int.ofNat 270, Int.ofNat 66, Int.ofNat 47, Int.ofNat 8, Int.ofNat 5
],
  [
    Int.negSucc 5919794571683, Int.ofNat 11415829552758, Int.negSucc 10209424574480, Int.ofNat 8404435920095, Int.negSucc 6272369590361, Int.ofNat 4121118165281, Int.negSucc 2232503156338, Int.ofNat 803749764665,
    Int.ofNat 88678313284, Int.negSucc 490002062846, Int.ofNat 532997498370, Int.negSucc 383224446376, Int.ofNat 185585103430, Int.negSucc 31105323784, Int.negSucc 48649913390, Int.ofNat 65149420894,
    Int.negSucc 47836460921, Int.ofNat 23442106283, Int.negSucc 6327619863, Int.negSucc 932310869, Int.ofNat 1899171099, Int.negSucc 818977554, Int.ofNat 5443617, Int.ofNat 139037757,
    Int.negSucc 13507048, Int.negSucc 52919138, Int.ofNat 23121423, Int.ofNat 13926436, Int.negSucc 12642735, Int.negSucc 4569662, Int.ofNat 8089724, Int.ofNat 2570108,
    Int.negSucc 10304558, Int.ofNat 6906653, Int.ofNat 847156, Int.negSucc 4860564, Int.ofNat 3742882, Int.negSucc 2237981, Int.ofNat 2021734, Int.negSucc 1185554,
    Int.negSucc 1588365, Int.ofNat 4586842, Int.negSucc 4156557, Int.ofNat 231795, Int.ofNat 3899791, Int.negSucc 4290932, Int.ofNat 1238949, Int.ofNat 2389431,
    Int.negSucc 3249066, Int.ofNat 961261, Int.ofNat 1182479, Int.negSucc 1843643, Int.ofNat 575477, Int.ofNat 644626, Int.negSucc 809688, Int.ofNat 275266,
    Int.ofNat 386038, Int.negSucc 262910, Int.ofNat 51994, Int.ofNat 125139, Int.negSucc 97066, Int.negSucc 22138, Int.ofNat 10565, Int.negSucc 38472,
    Int.negSucc 7310, Int.ofNat 5939, Int.negSucc 3809, Int.ofNat 2369, Int.ofNat 1676, Int.negSucc 261, Int.ofNat 1321, Int.ofNat 1011,
    Int.ofNat 884, Int.ofNat 738, Int.ofNat 373, Int.ofNat 211, Int.ofNat 86, Int.ofNat 33, Int.ofNat 11, Int.ofNat 3
],
  [
    Int.ofNat 6246184940183, Int.negSucc 11615913382189, Int.ofNat 9243043481725, Int.negSucc 6042873670158, Int.ofNat 2842902659001, Int.negSucc 336854585207, Int.negSucc 1120681386495, Int.ofNat 1560175332240,
    Int.negSucc 1291856393098, Int.ofNat 722608299179, Int.negSucc 187705576769, Int.negSucc 138183064328, Int.ofNat 238160596702, Int.negSucc 190134924278, Int.ofNat 91969874702, Int.negSucc 11439013497,
    Int.negSucc 27542600681, Int.ofNat 32458147845, Int.negSucc 21682552916, Int.ofNat 9738721650, Int.negSucc 2608213618, Int.ofNat 47804581, Int.ofNat 260796587, Int.negSucc 66535251,
    Int.negSucc 16668624, Int.ofNat 1700187, Int.ofNat 8987631, Int.negSucc 709860, Int.negSucc 2290309, Int.negSucc 2841082, Int.ofNat 3733509, Int.ofNat 3042922,
    Int.negSucc 8521269, Int.ofNat 6283356, Int.negSucc 175328, Int.negSucc 3783874, Int.ofNat 3569588, Int.negSucc 2627992, Int.ofNat 2435082, Int.negSucc 1499071,
    Int.negSucc 1279266, Int.ofNat 4437197, Int.negSucc 4394479, Int.ofNat 743382, Int.ofNat 3537505, Int.negSucc 4384045, Int.ofNat 1656583, Int.ofNat 2053296,
    Int.negSucc 3284472, Int.ofNat 1230857, Int.ofNat 974917, Int.negSucc 1849634, Int.ofNat 724138, Int.ofNat 544036, Int.negSucc 817576, Int.ofNat 345723,
    Int.ofNat 346923, Int.negSucc 277649, Int.ofNat 75243, Int.ofNat 114083, Int.negSucc 104158, Int.negSucc 15424, Int.ofNat 8612, Int.negSucc 38926,
    Int.negSucc 4855, Int.ofNat 5591, Int.negSucc 3546, Int.ofNat 2428, Int.ofNat 1502, Int.negSucc 100, Int.ofNat 1208, Int.ofNat 1088,
    Int.ofNat 847, Int.ofNat 699, Int.ofNat 377, Int.ofNat 178, Int.ofNat 91, Int.ofNat 23, Int.ofNat 13, Int.ofNat 1
]
]

private def st_HH_ccc6_p1 : List (List Int) := [
  [
    Int.ofNat 4555924004215, Int.negSucc 8817186831572, Int.ofNat 7981407428210, Int.negSucc 6737574438182, Int.ofNat 5272447751636, Int.negSucc 3784929691377, Int.ofNat 2445877363294, Int.negSucc 1369637966901,
    Int.ofNat 603069273737, Int.negSucc 131947976208, Int.negSucc 100306884308, Int.ofNat 169149359039, Int.negSucc 147840550643, Int.ofNat 93469534392, Int.negSucc 41463030033, Int.ofNat 7220880948,
    Int.ofNat 8012179079, Int.negSucc 10141934430, Int.ofNat 6448923468, Int.negSucc 2214427325, Int.negSucc 232663464, Int.ofNat 826861364, Int.negSucc 480735162, Int.ofNat 45165094,
    Int.ofNat 123045962, Int.negSucc 75656544, Int.negSucc 9498347, Int.ofNat 33646183, Int.negSucc 8429540, Int.negSucc 14511307, Int.ofNat 11632853, Int.ofNat 4323661,
    Int.negSucc 12480435, Int.ofNat 7614080, Int.ofNat 686803, Int.negSucc 4377968, Int.ofNat 3090357, Int.negSucc 1981778, Int.ofNat 2548563, Int.negSucc 2260574,
    Int.negSucc 547725, Int.ofNat 4279921, Int.negSucc 4838689, Int.ofNat 1382132, Int.ofNat 3173041, Int.negSucc 4504924, Int.ofNat 2088197, Int.ofNat 1687279,
    Int.negSucc 3278785, Int.ofNat 1490529, Int.ofNat 733453, Int.negSucc 1811172, Int.ofNat 864637, Int.ofNat 416886, Int.negSucc 798148, Int.ofNat 415591,
    Int.ofNat 290323, Int.negSucc 281461, Int.ofNat 100530, Int.ofNat 95460, Int.negSucc 108023, Int.negSucc 7788, Int.ofNat 5660, Int.negSucc 39485,
    Int.negSucc 1972, Int.ofNat 6035, Int.negSucc 4661, Int.ofNat 3323, Int.ofNat 1439, Int.negSucc 624, Int.ofNat 1778, Int.ofNat 799,
    Int.ofNat 869, Int.ofNat 747, Int.ofNat 260, Int.ofNat 231, Int.ofNat 46, Int.ofNat 38, Int.ofNat 4, Int.ofNat 3
],
  [
    Int.negSucc 5848942550867, Int.ofNat 11029372600290, Int.negSucc 9186052225595, Int.ofNat 6601093015527, Int.negSucc 3839495508124, Int.ofNat 1427548806113, Int.ofNat 286285262205, Int.negSucc 1194303572852,
    Int.ofNat 1406090279763, Int.negSucc 1162551569999, Int.ofNat 730366612486, Int.negSucc 317985752367, Int.ofNat 36392155461, Int.ofNat 95138202742, Int.negSucc 115126924807, Int.ofNat 80081843699,
    Int.negSucc 35692292037, Int.ofNat 5386715232, Int.ofNat 6883281282, Int.negSucc 7351889074, Int.ofNat 3752117533, Int.negSucc 785674690, Int.negSucc 335470594, Int.ofNat 292347466,
    Int.negSucc 10718747, Int.negSucc 88818575, Int.ofNat 36594578, Int.ofNat 19358272, Int.negSucc 19375700, Int.negSucc 4559181, Int.ofNat 12434631, Int.negSucc 911774,
    Int.negSucc 10313187, Int.ofNat 9261219, Int.negSucc 1529799, Int.negSucc 3718642, Int.ofNat 3524795, Int.negSucc 2294852, Int.ofNat 2556128, Int.negSucc 2472126,
    Int.ofNat 68537, Int.ofNat 3775663, Int.negSucc 5007989, Int.ofNat 2107825, Int.ofNat 2549198, Int.negSucc 4502211, Int.ofNat 2597544, Int.ofNat 1186870,
    Int.negSucc 3226621, Int.ofNat 1796606, Int.ofNat 439773, Int.negSucc 1762046, Int.ofNat 1025118, Int.ofNat 275082, Int.negSucc 778762, Int.ofNat 491044,
    Int.ofNat 231743, Int.negSucc 287970, Int.ofNat 126503, Int.ofNat 77754, Int.negSucc 113073, Int.ofNat 524, Int.ofNat 2023, Int.negSucc 39122,
    Int.ofNat 1379, Int.ofNat 4912, Int.negSucc 4185, Int.ofNat 3598, Int.ofNat 922, Int.negSucc 267, Int.ofNat 1657, Int.ofNat 803,
    Int.ofNat 890, Int.ofNat 664, Int.ofNat 270, Int.ofNat 196, Int.ofNat 46, Int.ofNat 31, Int.ofNat 4, Int.ofNat 3
],
  [
    Int.negSucc 1723657750952, Int.ofNat 3594915007583, Int.negSucc 3943111945741, Int.ofNat 4256586522151, Int.negSucc 4278696538004, Int.ofNat 3858616766436, Int.negSucc 3021792458322, Int.ofNat 1952888406628,
    Int.negSucc 907791302069, Int.ofNat 104942324267, Int.ofNat 350492140284, Int.negSucc 480953678696, Int.ofNat 395759867623, Int.negSucc 226525355596, Int.ofNat 73452115417, Int.ofNat 17508720372,
    Int.negSucc 47185452308, Int.ofNat 39973108100, Int.negSucc 21528909536, Int.ofNat 7008371306, Int.negSucc 278821505, Int.negSucc 1064874394, Int.ofNat 494075094, Int.ofNat 24054623,
    Int.negSucc 102520782, Int.ofNat 11291590, Int.ofNat 30477158, Int.negSucc 11093961, Int.negSucc 6819182, Int.ofNat 2198100, Int.ofNat 5764819, Int.negSucc 2126179,
    Int.negSucc 6584459, Int.ofNat 8550670, Int.negSucc 3478501, Int.negSucc 2084930, Int.ofNat 3382134, Int.negSucc 2732830, Int.ofNat 2803861, Int.negSucc 2698687,
    Int.ofNat 635185, Int.ofNat 3187633, Int.negSucc 5038059, Int.ofNat 2821507, Int.ofNat 1787003, Int.negSucc 4362793, Int.ofNat 3095407, Int.ofNat 586276,
    Int.negSucc 3080480, Int.ofNat 2097989, Int.ofNat 91983, Int.negSucc 1664972, Int.ofNat 1182760, Int.ofNat 108804, Int.negSucc 739003, Int.ofNat 565563,
    Int.ofNat 162429, Int.negSucc 288469, Int.ofNat 152932, Int.ofNat 56684, Int.negSucc 116305, Int.ofNat 8957, Int.negSucc 2340, Int.negSucc 37594,
    Int.ofNat 4258, Int.ofNat 3635, Int.negSucc 3171, Int.ofNat 3333, Int.ofNat 600, Int.ofNat 209, Int.ofNat 1310, Int.ofNat 978,
    Int.ofNat 834, Int.ofNat 574, Int.ofNat 309, Int.ofNat 130, Int.ofNat 67, Int.ofNat 14, Int.ofNat 9, Int.ofNat 0
],
  [
    Int.ofNat 5913257471402, Int.negSucc 11120556184380, Int.ofNat 9185214362775, Int.negSucc 6503823410633, Int.ofNat 3695007577323, Int.negSucc 1314618429433, Int.negSucc 297438703099, Int.ofNat 1074134723451,
    Int.negSucc 1176408454865, Int.ofNat 882747411226, Int.negSucc 468859477196, Int.ofNat 124551659129, Int.ofNat 72029649668, Int.negSucc 131617846530, Int.ofNat 108427667812, Int.negSucc 58564971834,
    Int.ofNat 17268144705, Int.ofNat 4080377037, Int.negSucc 9311307396, Int.ofNat 6869476337, Int.negSucc 3159305825, Int.ofNat 826528318, Int.ofNat 35337168, Int.negSucc 151129152,
    Int.ofNat 76122378, Int.negSucc 15059205, Int.negSucc 9846992, Int.ofNat 12497430, Int.negSucc 2500616, Int.negSucc 8009051, Int.ofNat 8745770, Int.negSucc 180727,
    Int.negSucc 7996243, Int.ofNat 8266800, Int.negSucc 3182432, Int.negSucc 1488786, Int.ofNat 2473674, Int.negSucc 2244638, Int.ofNat 2975043, Int.negSucc 3324561,
    Int.ofNat 1430460, Int.ofNat 2620824, Int.negSucc 5096290, Int.ofNat 3496849, Int.ofNat 1004127, Int.negSucc 4106161, Int.ofNat 3500304, Int.negSucc 62048,
    Int.negSucc 2804252, Int.ofNat 2337409, Int.negSucc 303465, Int.negSucc 1483079, Int.ofNat 1312908, Int.negSucc 93546, Int.negSucc 656657, Int.ofNat 634736,
    Int.ofNat 69999, Int.negSucc 273448, Int.ofNat 181712, Int.ofNat 26426, Int.negSucc 115720, Int.ofNat 18900, Int.negSucc 7713, Int.negSucc 36512,
    Int.ofNat 7719, Int.ofNat 3217, Int.negSucc 3818, Int.ofNat 4035, Int.ofNat 436, Int.negSucc 112, Int.ofNat 1733, Int.ofNat 753,
    Int.ofNat 825, Int.ofNat 596, Int.ofNat 209, Int.ofNat 164, Int.ofNat 32, Int.ofNat 23, Int.ofNat 3, Int.ofNat 1
],
  [
    Int.ofNat 575403275677, Int.negSucc 1357261969938, Int.ofNat 1884045720819, Int.negSucc 2496096627869, Int.ofNat 2922130933328, Int.negSucc 2971327578114, Int.ofNat 2605229249786, Int.negSucc 1936339203221,
    Int.ofNat 1163506751849, Int.negSucc 482817477132, Int.ofNat 17585255632, Int.ofNat 206481995982, Int.negSucc 241505937527, Int.ofNat 173734513862, Int.negSucc 81522461447, Int.ofNat 11887070261,
    Int.ofNat 21485839783, Int.negSucc 26515296644, Int.ofNat 18076568290, Int.negSucc 7971741616, Int.ofNat 1589123673, Int.ofNat 724807480, Int.negSucc 754220423, Int.ofNat 208141143,
    Int.ofNat 104358899, Int.negSucc 112357973, Int.ofNat 17400663, Int.ofNat 32215874, Int.negSucc 18870255, Int.negSucc 9019287, Int.ofNat 15946659, Int.negSucc 3556169,
    Int.negSucc 8939378, Int.ofNat 9935658, Int.negSucc 3759857, Int.negSucc 1467476, Int.ofNat 2155961, Int.negSucc 1585570, Int.ofNat 2633245, Int.negSucc 3737641,
    Int.ofNat 2421766, Int.ofNat 1741960, Int.negSucc 4996185, Int.ofNat 4213731, Int.ofNat 75319, Int.negSucc 3717770, Int.ofNat 3852691, Int.negSucc 760065,
    Int.negSucc 2425540, Int.ofNat 2516533, Int.negSucc 711958, Int.negSucc 1241150, Int.ofNat 1399841, Int.negSucc 299572, Int.negSucc 541849, Int.ofNat 680967,
    Int.negSucc 27137, Int.negSucc 244005, Int.ofNat 203150, Int.negSucc 6789, Int.negSucc 109952, Int.ofNat 27645, Int.negSucc 14628, Int.negSucc 33469,
    Int.ofNat 11049, Int.ofNat 1711, Int.negSucc 3564, Int.ofNat 4506, Int.negSucc 44, Int.negSucc 1, Int.ofNat 1897, Int.ofNat 581,
    Int.ofNat 857, Int.ofNat 546, Int.ofNat 159, Int.ofNat 170, Int.ofNat 9, Int.ofNat 28, Int.negSucc 1, Int.ofNat 2
],
  [
    Int.negSucc 4508945856350, Int.ofNat 8614148373486, Int.negSucc 7479536476426, Int.ofNat 5824858019013, Int.negSucc 3943269461733, Int.ofNat 2140175125992, Int.negSucc 664407492431, Int.negSucc 340486983449,
    Int.ofNat 852634609036, Int.negSucc 954195954075, Int.ofNat 788862709447, Int.negSucc 510849738458, Int.ofNat 242578591095, Int.negSucc 52669983769, Int.negSucc 43383469373, Int.ofNat 66186478586,
    Int.negSucc 49890790094, Int.ofNat 24076843208, Int.negSucc 5199275736, Int.negSucc 2903611175, Int.ofNat 3577284401, Int.negSucc 1625714719, Int.ofNat 60220460, Int.ofNat 379904243,
    Int.negSucc 187431712, Int.negSucc 37729795, Int.ofNat 79264127, Int.negSucc 18537466, Int.negSucc 21750369, Int.ofNat 12516339, Int.ofNat 8717083, Int.negSucc 11033763,
    Int.negSucc 1526874, Int.ofNat 9882075, Int.negSucc 7496964, Int.ofNat 693286, Int.ofNat 2494067, Int.negSucc 2199048, Int.ofNat 2327990, Int.negSucc 3342602,
    Int.ofNat 3002372, Int.ofNat 495414, Int.negSucc 4341035, Int.ofNat 4783187, Int.negSucc 1115579, Int.negSucc 3036035, Int.ofNat 4125725, Int.negSucc 1565500,
    Int.negSucc 1912568, Int.ofNat 2652409, Int.negSucc 1147722, Int.negSucc 954912, Int.ofNat 1463036, Int.negSucc 504215, Int.negSucc 415465, Int.ofNat 712940,
    Int.negSucc 119514, Int.negSucc 211883, Int.ofNat 218541, Int.negSucc 36709, Int.negSucc 103278, Int.ofNat 34745, Int.negSucc 21051, Int.negSucc 29057,
    Int.ofNat 13638, Int.negSucc 718, Int.negSucc 1794, Int.ofNat 4014, Int.negSucc 610, Int.ofNat 827, Int.ofNat 1356, Int.ofNat 777,
    Int.ofNat 819, Int.ofNat 401, Int.ofNat 228, Int.ofNat 87, Int.ofNat 38, Int.ofNat 9, Int.ofNat 4, Int.ofNat 0
],
  [
    Int.ofNat 999831827430, Int.negSucc 1593830795164, Int.ofNat 518548669412, Int.ofNat 857451131929, Int.negSucc 2085965039607, Int.ofNat 2808935515653, Int.negSucc 2877547483288, Int.ofNat 2376116024999,
    Int.negSucc 1552934979520, Int.ofNat 700834038884, Int.negSucc 45423443303, Int.negSucc 314978127947, Int.ofNat 405417653074, Int.negSucc 324811288056, Int.ofNat 184396787025, Int.negSucc 63343513219,
    Int.negSucc 5957566111, Int.ofNat 27871116110, Int.negSucc 23060042252, Int.ofNat 11080495281, Int.negSucc 2440429632, Int.negSucc 849080536, Int.ofNat 927429557, Int.negSucc 225169390,
    Int.negSucc 130838056, Int.ofNat 107831895, Int.negSucc 1348145, Int.negSucc 31886738, Int.ofNat 11811007, Int.ofNat 3626021, Int.negSucc 373949, Int.negSucc 4534999,
    Int.ofNat 647524, Int.ofNat 5473295, Int.negSucc 6568494, Int.ofNat 2773608, Int.ofNat 537558, Int.negSucc 1634924, Int.ofNat 2515302, Int.negSucc 3627080,
    Int.ofNat 3534932, Int.negSucc 410365, Int.negSucc 3660333, Int.ofNat 5008078, Int.negSucc 2136272, Int.negSucc 2156154, Int.ofNat 4096638, Int.negSucc 2305265,
    Int.negSucc 1209905, Int.ofNat 2607187, Int.negSucc 1577060, Int.negSucc 550733, Int.ofNat 1440675, Int.negSucc 723246, Int.negSucc 228937, Int.ofNat 714307,
    Int.negSucc 229411, Int.negSucc 154808, Int.ofNat 228711, Int.negSucc 75691, Int.negSucc 88928, Int.ofNat 41273, Int.negSucc 28728, Int.negSucc 23698,
    Int.ofNat 15503, Int.negSucc 2049, Int.negSucc 1260, Int.ofNat 3888, Int.negSucc 632, Int.ofNat 806, Int.ofNat 1443, Int.ofNat 724,
    Int.ofNat 740, Int.ofNat 393, Int.ofNat 170, Int.ofNat 86, Int.ofNat 25, Int.ofNat 8, Int.ofNat 2, Int.ofNat 0
],
  [
    Int.ofNat 3428422262266, Int.negSucc 6628318721351, Int.ofNat 5960425706672, Int.negSucc 4913728639325, Int.ofNat 3605272198326, Int.negSucc 2208653712972, Int.ofNat 926290231715, Int.ofNat 62225095408,
    Int.negSucc 653723912335, Int.ofNat 850138730123, Int.negSucc 747322983608, Int.ofNat 490101583450, Int.negSucc 216312585468, Int.ofNat 15349778289, Int.ofNat 84412453280, Int.negSucc 101489594481,
    Int.ofNat 74453321720, Int.negSucc 38106064963, Int.ofNat 11720470406, Int.ofNat 608858417, Int.negSucc 3200838153, Int.ofNat 1889489677, Int.negSucc 357929560, Int.negSucc 264271772,
    Int.ofNat 235395490, Int.negSucc 52635732, Int.negSucc 40831254, Int.ofNat 38792920, Int.negSucc 6958839, Int.negSucc 12964433, Int.ofNat 14203986, Int.negSucc 5518299,
    Int.negSucc 3605255, Int.ofNat 6998648, Int.negSucc 5257028, Int.ofNat 1835017, Int.negSucc 169929, Int.negSucc 141767, Int.ofNat 1497923, Int.negSucc 3612394,
    Int.ofNat 4397597, Int.negSucc 1648775, Int.negSucc 2831103, Int.ofNat 5160705, Int.negSucc 3141613, Int.negSucc 1175145, Int.ofNat 3879764, Int.negSucc 2938177,
    Int.negSucc 425778, Int.ofNat 2403012, Int.negSucc 1924587, Int.negSucc 97534, Int.ofNat 1323153, Int.negSucc 900719, Int.negSucc 13755, Int.ofNat 668318,
    Int.negSucc 326931, Int.negSucc 81058, Int.ofNat 222381, Int.negSucc 112644, Int.negSucc 68235, Int.ofNat 44050, Int.negSucc 35888, Int.negSucc 17496,
    Int.ofNat 17042, Int.negSucc 3524, Int.negSucc 1066, Int.ofNat 4298, Int.negSucc 962, Int.ofNat 748, Int.ofNat 1764, Int.ofNat 434,
    Int.ofNat 768, Int.ofNat 369, Int.ofNat 83, Int.ofNat 122, Int.negSucc 11, Int.ofNat 21, Int.negSucc 3, Int.ofNat 2
]
]

private def st_HH_ccc6_p2 : List (List Int) := [
  [
    Int.negSucc 1770573560651, Int.ofNat 3115494716888, Int.negSucc 1980167278209, Int.ofNat 501614787100, Int.ofNat 876069215914, Int.negSucc 1797894549498, Int.ofNat 2110782268443, Int.negSucc 1881244912042,
    Int.ofNat 1325532115845, Int.negSucc 697970468718, Int.ofNat 192909565983, Int.ofNat 102893066724, Int.negSucc 202282617903, Int.ofNat 174861234865, Int.negSucc 98807959010, Int.ofNat 29124849549,
    Int.ofNat 11215224761, Int.negSucc 23415632812, Int.ofNat 19263200808, Int.negSucc 10350134149, Int.ofNat 3302656075, Int.ofNat 130731306, Int.negSucc 889142500, Int.ofNat 512423426,
    Int.negSucc 48984433, Int.negSucc 133703381, Int.ofNat 94218762, Int.negSucc 3970672, Int.negSucc 34243315, Int.ofNat 17857318, Int.ofNat 9264040, Int.negSucc 16497443,
    Int.ofNat 5153858, Int.ofNat 6569165, Int.negSucc 8592230, Int.ofNat 3757535, Int.ofNat 83241, Int.negSucc 447926, Int.ofNat 682335, Int.negSucc 2561579,
    Int.ofNat 4481677, Int.negSucc 3028922, Int.negSucc 1385104, Int.ofNat 4894467, Int.negSucc 4165009, Int.ofNat 69162, Int.ofNat 3416898, Int.negSucc 3490060,
    Int.ofNat 451908, Int.ofNat 2055873, Int.negSucc 2191731, Int.ofNat 378504, Int.ofNat 1129933, Int.negSucc 1026684, Int.ofNat 206753, Int.ofNat 582313,
    Int.negSucc 400521, Int.negSucc 2603, Int.ofNat 200518, Int.negSucc 141838, Int.negSucc 44441, Int.ofNat 42777, Int.negSucc 42497, Int.negSucc 8811,
    Int.ofNat 16987, Int.negSucc 6252, Int.ofNat 1350, Int.ofNat 3358, Int.negSucc 1394, Int.ofNat 1632, Int.ofNat 1173, Int.ofNat 591,
    Int.ofNat 734, Int.ofNat 218, Int.ofNat 149, Int.ofNat 52, Int.ofNat 12, Int.ofNat 8, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2293194778081, Int.ofNat 4508357564614, Int.negSucc 4263652229241, Int.ofNat 3831326878560, Int.negSucc 3206107000050, Int.ofNat 2423454530576, Int.negSucc 1567422885633, Int.ofNat 754195134334,
    Int.negSucc 97433485328, Int.negSucc 328571177675, Int.ofNat 510842017032, Int.negSucc 495489596927, Int.ofNat 364141215044, Int.negSucc 201429199473, Int.ofNat 68294827578, Int.ofNat 9309471444,
    Int.negSucc 35590072626, Int.ofNat 30582985471, Int.negSucc 15349560002, Int.ofNat 3121424061, Int.ofNat 2138800963, Int.negSucc 2330192754, Int.ofNat 827120079, Int.ofNat 226079807,
    Int.negSucc 392694221, Int.ofNat 137826980, Int.ofNat 62295030, Int.negSucc 77358018, Int.ofNat 11879905, Int.ofNat 22972135, Int.negSucc 10608362, Int.negSucc 9982429,
    Int.ofNat 11330602, Int.ofNat 61865, Int.negSucc 7691249, Int.ofNat 6068030, Int.negSucc 1543860, Int.negSucc 117922, Int.ofNat 328878, Int.negSucc 1775224,
    Int.ofNat 4196697, Int.negSucc 3998683, Int.ofNat 167065, Int.ofNat 4139076, Int.negSucc 4849312, Int.ofNat 1402361, Int.ofNat 2608073, Int.negSucc 3795074,
    Int.ofNat 1375044, Int.ofNat 1504741, Int.negSucc 2319110, Int.ofNat 871540, Int.ofNat 837892, Int.negSucc 1086925, Int.ofNat 433326, Int.ofNat 451538,
    Int.negSucc 449554, Int.ofNat 82701, Int.ofNat 162681, Int.negSucc 163819, Int.negSucc 17197, Int.ofNat 36560, Int.negSucc 46068, Int.negSucc 97,
    Int.ofNat 15018, Int.negSucc 7344, Int.ofNat 2945, Int.ofNat 2278, Int.negSucc 1192, Int.ofNat 1964, Int.ofNat 827, Int.ofNat 725,
    Int.ofNat 607, Int.ofNat 159, Int.ofNat 160, Int.ofNat 9, Int.ofNat 27, Int.negSucc 3, Int.ofNat 3, Int.negSucc 0
],
  [
    Int.ofNat 1544949765644, Int.negSucc 2833698210157, Int.ofNat 2121985979748, Int.negSucc 1112462753097, Int.ofNat 26331997861, Int.ofNat 907059278679, Int.negSucc 1510530522410, Int.ofNat 1705692159102,
    Int.negSucc 1528427390798, Int.ofNat 1106189328139, Int.negSucc 605996986259, Int.ofNat 175030379336, Int.ofNat 101887889654, Int.negSucc 213385890838, Int.ofNat 202767031854, Int.negSucc 134078719075,
    Int.ofNat 61328597476, Int.negSucc 12916192146, Int.negSucc 7288831503, Int.ofNat 9088444592, Int.negSucc 4333924934, Int.ofNat 326283555, Int.ofNat 994193947, Int.negSucc 649581334,
    Int.ofNat 55023029, Int.ofNat 167821352, Int.negSucc 99061533, Int.negSucc 4706538, Int.ofNat 30509717, Int.negSucc 10017084, Int.negSucc 3367404, Int.negSucc 1027763,
    Int.ofNat 5978881, Int.negSucc 2713842, Int.negSucc 3379293, Int.ofNat 5227122, Int.negSucc 3208063, Int.ofNat 1453316, Int.negSucc 450630, Int.negSucc 1218436,
    Int.ofNat 3845953, Int.negSucc 4545659, Int.ofNat 1582687, Int.ofNat 2969171, Int.negSucc 5022551, Int.ofNat 2648825, Int.ofNat 1457439, Int.negSucc 3736644,
    Int.ofNat 2258210, Int.ofNat 737654, Int.negSucc 2256967, Int.ofNat 1358614, Int.ofNat 438519, Int.negSucc 1071341, Int.ofNat 665015, Int.ofNat 274644,
    Int.negSucc 475733, Int.ofNat 177010, Int.ofNat 110643, Int.negSucc 181814, Int.ofNat 14341, Int.ofNat 27452, Int.negSucc 48557, Int.ofNat 8332,
    Int.ofNat 12532, Int.negSucc 7537, Int.ofNat 3264, Int.ofNat 1989, Int.negSucc 877, Int.ofNat 1647, Int.ofNat 1118, Int.ofNat 486,
    Int.ofNat 552, Int.ofNat 186, Int.ofNat 57, Int.ofNat 57, Int.negSucc 8, Int.ofNat 10, Int.negSucc 2, Int.ofNat 1
],
  [
    Int.ofNat 581443082913, Int.negSucc 1370298996215, Int.ofNat 1880989937207, Int.negSucc 2417625306276, Int.ofNat 2677511439816, Int.negSucc 2480270416198, Int.ofNat 1846682214462, Int.negSucc 974523964710,
    Int.ofNat 134315078991, Int.ofNat 453642675143, Int.negSucc 699001623032, Int.ofNat 648313266059, Int.negSucc 431622123168, Int.ofNat 188054966975, Int.negSucc 10111001679, Int.negSucc 73775198913,
    Int.ofNat 83341040091, Int.negSucc 56683321023, Int.ofNat 25669596462, Int.negSucc 5700382218, Int.negSucc 1937828812, Int.ofNat 2404778282, Int.negSucc 856297435, Int.negSucc 165083774,
    Int.ofNat 327646180, Int.negSucc 132962850, Int.negSucc 21413198, Int.ofNat 51290179, Int.negSucc 24316895, Int.negSucc 581209, Int.ofNat 9852652, Int.negSucc 10171122,
    Int.ofNat 6030392, Int.negSucc 544720, Int.negSucc 3154589, Int.ofNat 3610904, Int.negSucc 2433129, Int.ofNat 2185348, Int.negSucc 2005113, Int.ofNat 203241,
    Int.ofNat 3232397, Int.negSucc 5128826, Int.ofNat 3045416, Int.ofNat 1640149, Int.negSucc 4873964, Int.ofNat 3660872, Int.ofNat 200777, Int.negSucc 3315473,
    Int.ofNat 2904294, Int.negSucc 123738, Int.negSucc 1935289, Int.ofNat 1702522, Int.negSucc 29113, Int.negSucc 910748, Int.ofNat 831608, Int.ofNat 49711,
    Int.negSucc 434081, Int.ofNat 255836, Int.ofNat 33514, Int.negSucc 176759, Int.ofNat 45021, Int.ofNat 10317, Int.negSucc 46428, Int.ofNat 17349,
    Int.ofNat 8234, Int.negSucc 8117, Int.ofNat 4965, Int.ofNat 1001, Int.negSucc 902, Int.ofNat 2151, Int.ofNat 737, Int.ofNat 492,
    Int.ofNat 538, Int.ofNat 72, Int.ofNat 88, Int.ofNat 24, Int.negSucc 2, Int.ofNat 7, Int.negSucc 2, Int.ofNat 1
],
  [
    Int.negSucc 1983340521309, Int.ofNat 3655255998242, Int.negSucc 2807703448587, Int.ofNat 1652864662429, Int.negSucc 481157000015, Int.negSucc 451411361784, Int.ofNat 996698212170, Int.negSucc 1140342593258,
    Int.ofNat 977688443477, Int.negSucc 657823479868, Int.ofNat 323228705697, Int.negSucc 68324069313, Int.negSucc 73014331901, Int.ofNat 115141218234, Int.negSucc 96287176808, Int.ofNat 55528370095,
    Int.negSucc 19183923345, Int.negSucc 2101443705, Int.ofNat 9142800726, Int.negSucc 7779410261, Int.ofNat 3818751241, Int.negSucc 687922386, Int.negSucc 649572995, Int.ofNat 679389174,
    Int.negSucc 248189320, Int.negSucc 75810971, Int.ofNat 142262237, Int.negSucc 59460392, Int.negSucc 23832866, Int.ofNat 41027323, Int.negSucc 12719819, Int.negSucc 14658363,
    Int.ofNat 17695678, Int.negSucc 5117221, Int.negSucc 4982884, Int.ofNat 5652352, Int.negSucc 1928701, Int.ofNat 903810, Int.negSucc 2325745, Int.ofNat 2159792,
    Int.ofNat 1417486, Int.negSucc 5062942, Int.ofNat 4654797, Int.negSucc 209782, Int.negSucc 4285115, Int.ofNat 4523057, Int.negSucc 1183800, Int.negSucc 2603024,
    Int.ofNat 3327194, Int.negSucc 992787, Int.negSucc 1441766, Int.ofNat 1891665, Int.negSucc 479988, Int.negSucc 663145, Int.ofNat 911989, Int.negSucc 168128,
    Int.negSucc 347128, Int.ofNat 301005, Int.negSucc 44598, Int.negSucc 153638, Int.ofNat 66508, Int.negSucc 8389, Int.negSucc 39561, Int.ofNat 24504,
    Int.ofNat 2415, Int.negSucc 7489, Int.ofNat 6863, Int.negSucc 864, Int.negSucc 288, Int.ofNat 2603, Int.ofNat 31, Int.ofNat 802,
    Int.ofNat 368, Int.negSucc 12, Int.ofNat 156, Int.negSucc 47, Int.ofNat 33, Int.negSucc 11, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.negSucc 469726379535, Int.ofNat 1033836610761, Int.negSucc 1274513160292, Int.ofNat 1552144184871, Int.negSucc 1736550357902, Int.ofNat 1729987737967, Int.negSucc 1504516159296, Int.ofNat 1108650102641,
    Int.negSucc 643095112902, Int.ofNat 218894198900, Int.ofNat 82590912910, Int.negSucc 231846652660, Int.ofNat 249685389930, Int.negSucc 187388074823, Int.ofNat 100651351611, Int.negSucc 29407678068,
    Int.negSucc 9945653280, Int.ofNat 20563468556, Int.negSucc 15045306180, Int.ofNat 5752965550, Int.ofNat 382073022, Int.negSucc 2111653767, Int.ofNat 1292900739, Int.negSucc 99669806,
    Int.negSucc 414073793, Int.ofNat 300207116, Int.negSucc 26132477, Int.negSucc 99023646, Int.ofNat 62308945, Int.ofNat 9587861, Int.negSucc 31771120, Int.ofNat 9489128,
    Int.ofNat 13307108, Int.negSucc 14195476, Int.ofNat 2557633, Int.ofNat 5251487, Int.negSucc 4556667, Int.ofNat 1940195, Int.negSucc 1783689, Int.ofNat 2359308,
    Int.negSucc 219424, Int.negSucc 3709452, Int.ofNat 5201016, Int.negSucc 2227906, Int.negSucc 2776948, Int.ofNat 4754626, Int.negSucc 2653854, Int.negSucc 1391431,
    Int.ofNat 3393593, Int.negSucc 1899307, Int.negSucc 711552, Int.ofNat 1922781, Int.negSucc 946873, Int.negSucc 323624, Int.ofNat 930519, Int.negSucc 392248,
    Int.negSucc 226673, Int.ofNat 329769, Int.negSucc 126244, Int.negSucc 120616, Int.ofNat 84757, Int.negSucc 28872, Int.negSucc 28810, Int.ofNat 28432,
    Int.negSucc 3739, Int.negSucc 4289, Int.ofNat 6057, Int.negSucc 1506, Int.ofNat 796, Int.ofNat 1841, Int.ofNat 299, Int.ofNat 663,
    Int.ofNat 223, Int.ofNat 65, Int.ofNat 61, Int.negSucc 6, Int.ofNat 10, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 769398266572, Int.negSucc 1548674958256, Int.ofNat 1541658962121, Int.negSucc 1432885838028, Int.ofNat 1148826086146, Int.negSucc 684109229501, Int.ofNat 120478999861, Int.ofNat 403729964610,
    Int.negSucc 755613243337, Int.ofNat 866073462225, Int.negSucc 754054769857, Int.ofNat 507770129190, Int.negSucc 238018104400, Int.ofNat 30823057809, Int.ofNat 78123123680, Int.negSucc 100606462996,
    Int.ofNat 73836049258, Int.negSucc 35370020333, Int.ofNat 7717488659, Int.ofNat 3810541100, Int.negSucc 4407793228, Int.ofNat 1420154821, Int.ofNat 666894712, Int.negSucc 939868991,
    Int.ofNat 342354408, Int.ofNat 137938127, Int.negSucc 207992909, Int.ofNat 68330320, Int.ofNat 36352062, Int.negSucc 40188341, Int.ofNat 3649669, Int.ofNat 12660455,
    Int.negSucc 3601584, Int.negSucc 7343689, Int.ofNat 7363512, Int.negSucc 1058648, Int.negSucc 2771074, Int.ofNat 3254125, Int.negSucc 3119741, Int.ofNat 3086598,
    Int.negSucc 1229956, Int.negSucc 2563365, Int.ofNat 5103370, Int.negSucc 3663266, Int.negSucc 1032493, Int.ofNat 4249082, Int.negSucc 3679619, Int.ofNat 57696,
    Int.ofNat 2909695, Int.negSucc 2548102, Int.ofNat 188894, Int.ofNat 1652569, Int.negSucc 1298284, Int.ofNat 110121, Int.ofNat 809015, Int.negSucc 577571,
    Int.negSucc 53631, Int.ofNat 307455, Int.negSucc 201879, Int.negSucc 66428, Int.ofNat 89119, Int.negSucc 48337, Int.negSucc 14348, Int.ofNat 29090,
    Int.negSucc 8710, Int.negSucc 1756, Int.ofNat 5537, Int.negSucc 1769, Int.ofNat 1193, Int.ofNat 1605, Int.ofNat 332, Int.ofNat 491,
    Int.ofNat 210, Int.ofNat 40, Int.ofNat 28, Int.ofNat 12, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 532829090171, Int.ofNat 829432418173, Int.negSucc 204646278731, Int.negSucc 590701405696, Int.ofNat 1290537561683, Int.negSucc 1681333100319, Int.ofNat 1674740135103, Int.negSucc 1324561520394,
    Int.ofNat 786904579303, Int.negSucc 247145506572, Int.negSucc 151305728977, Int.ofNat 347566719664, Int.negSucc 362757561325, Int.ofNat 268071977462, Int.negSucc 142777428228, Int.ofNat 42593109215,
    Int.ofNat 11428445005, Int.negSucc 25747458729, Int.ofNat 18794939356, Int.negSucc 7301801418, Int.negSucc 68477521, Int.ofNat 2134532770, Int.negSucc 1316332116, Int.ofNat 112112648,
    Int.ofNat 392879654, Int.negSucc 294276290, Int.ofNat 47688923, Int.ofNat 75329132, Int.negSucc 66060334, Int.ofNat 17170465, Int.ofNat 10167622, Int.negSucc 12140671,
    Int.ofNat 6030816, Int.negSucc 1962868, Int.ofNat 1004430, Int.negSucc 883328, Int.ofNat 839512, Int.ofNat 390003, Int.negSucc 2767269, Int.ofNat 4533127,
    Int.negSucc 3280863, Int.negSucc 970085, Int.ofNat 4804576, Int.negSucc 4905232, Int.ofNat 790962, Int.ofNat 3298070, Int.negSucc 4233117, Int.ofNat 1475524,
    Int.ofNat 2016592, Int.negSucc 2828036, Int.ofNat 1081929, Int.ofNat 1129794, Int.negSucc 1456073, Int.ofNat 553855, Int.ofNat 557896, Int.negSucc 681546,
    Int.ofNat 140863, Int.ofNat 230907, Int.negSucc 255209, Int.ofNat 1826, Int.ofNat 77480, Int.negSucc 64697, Int.ofNat 3739, Int.ofNat 26822,
    Int.negSucc 14024, Int.ofNat 1314, Int.ofNat 5710, Int.negSucc 2981, Int.ofNat 1864, Int.ofNat 1773, Int.negSucc 282, Int.ofNat 747,
    Int.ofNat 82, Int.negSucc 43, Int.ofNat 111, Int.negSucc 57, Int.ofNat 29, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1
]
]

private def st_HH_ccc6_p3 : List (List Int) := [
  [
    Int.negSucc 633201535415, Int.ofNat 1283564473577, Int.negSucc 1300876765166, Int.ofNat 1238983888228, Int.negSucc 1028048628494, Int.ofNat 659360116368, Int.negSucc 201741679193, Int.negSucc 226774702309,
    Int.ofNat 514297163336, Int.negSucc 605163737684, Int.ofNat 518453558767, Int.negSucc 329185138032, Int.ofNat 127448205434, Int.ofNat 20348230708, Int.negSucc 90048582079, Int.ofNat 94692032645,
    Int.negSucc 65213305228, Int.ofNat 30605613307, Int.negSucc 6982423348, Int.negSucc 2861300311, Int.ofNat 3675435277, Int.negSucc 1395791519, Int.negSucc 385165175, Int.ofNat 794339376,
    Int.negSucc 413534287, Int.negSucc 16739649, Int.ofNat 175281480, Int.negSucc 116683566, Int.ofNat 8536736, Int.ofNat 45392434, Int.negSucc 37744465, Int.ofNat 7162518,
    Int.ofNat 12774182, Int.negSucc 13296667, Int.ofNat 4707875, Int.ofNat 1474876, Int.negSucc 1351984, Int.negSucc 553251, Int.negSucc 293596, Int.ofNat 3461457,
    Int.negSucc 4755740, Int.ofNat 1679217, Int.ofNat 3227621, Int.negSucc 5593236, Int.ofNat 2887945, Int.ofNat 1704045, Int.negSucc 4258741, Int.ofNat 2807160,
    Int.ofNat 778336, Int.negSucc 2711868, Int.ofNat 1854499, Int.ofNat 432824, Int.negSucc 1389765, Int.ofNat 920534, Int.ofNat 220883, Int.negSucc 673838,
    Int.ofNat 308947, Int.ofNat 112530, Int.negSucc 266540, Int.ofNat 66298, Int.ofNat 49451, Int.negSucc 69735, Int.ofNat 22279, Int.ofNat 18313,
    Int.negSucc 16451, Int.ofNat 5944, Int.ofNat 3211, Int.negSucc 2898, Int.ofNat 2936, Int.ofNat 816, Int.negSucc 70, Int.ofNat 712,
    Int.negSucc 98, Int.ofNat 52, Int.ofNat 48, Int.negSucc 37, Int.ofNat 25, Int.negSucc 11, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 610878375859, Int.negSucc 1053975292076, Int.ofNat 607712049493, Int.negSucc 30552463769, Int.negSucc 498995950444, Int.ofNat 839023872516, Int.negSucc 929918531812, Int.ofNat 801526055197,
    Int.negSucc 544733096670, Int.ofNat 265842419510, Int.negSucc 46131250853, Int.negSucc 78299752375, Int.ofNat 113882729926, Int.negSucc 92106702223, Int.ofNat 49028726252, Int.negSucc 10915356994,
    Int.negSucc 10669582747, Int.ofNat 16196028370, Int.negSucc 12147235444, Int.ofNat 5480036818, Int.negSucc 543046240, Int.negSucc 1435679424, Int.ofNat 1275799779, Int.negSucc 386627148,
    Int.negSucc 246027061, Int.ofNat 354324115, Int.negSucc 154866516, Int.negSucc 46013671, Int.ofNat 101268678, Int.negSucc 46112490, Int.negSucc 18861325, Int.ofNat 35719011,
    Int.negSucc 13964322, Int.negSucc 9001876, Int.ofNat 13464157, Int.negSucc 5224176, Int.negSucc 1237543, Int.ofNat 1348623, Int.ofNat 46454, Int.ofNat 1558662,
    Int.negSucc 4321961, Int.ofNat 3705900, Int.ofNat 652737, Int.negSucc 4960233, Int.ofNat 4572673, Int.negSucc 445486, Int.negSucc 3470303, Int.ofNat 3765296,
    Int.negSucc 706729, Int.negSucc 2127709, Int.ofNat 2386913, Int.negSucc 363240, Int.negSucc 1104088, Int.ofNat 1163835, Int.negSucc 150656, Int.negSucc 567111,
    Int.ofNat 427815, Int.negSucc 22455, Int.negSucc 240828, Int.ofNat 116361, Int.ofNat 14794, Int.negSucc 64555, Int.ofNat 36309, Int.ofNat 7395,
    Int.negSucc 15396, Int.ofNat 9353, Int.negSucc 96, Int.negSucc 1402, Int.ofNat 3173, Int.negSucc 180, Int.ofNat 555, Int.ofNat 304,
    Int.negSucc 83, Int.ofNat 124, Int.negSucc 55, Int.ofNat 31, Int.negSucc 13, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 370204605602, Int.negSucc 780985212473, Int.ofNat 880087236039, Int.negSucc 979750755215, Int.ofNat 1012145330583, Int.negSucc 929568531311, Int.ofNat 725863644949, Int.negSucc 439893372081,
    Int.ofNat 139815883287, Int.ofNat 104294978682, Int.negSucc 246773602680, Int.ofNat 280084623342, Int.negSucc 231213612305, Int.ofNat 144697740651, Int.negSucc 62074597516, Int.ofNat 7622373605,
    Int.ofNat 14716874231, Int.negSucc 14880494577, Int.ofNat 6596589528, Int.ofNat 354809927, Int.negSucc 2667854376, Int.ofNat 1674566801, Int.ofNat 1094108, Int.negSucc 777633705,
    Int.ofNat 577854719, Int.negSucc 70202003, Int.negSucc 206042997, Int.ofNat 169404787, Int.negSucc 20821915, Int.negSucc 58856306, Int.ofNat 41610932, Int.ofNat 4549506,
    Int.negSucc 22465787, Int.ofNat 10473804, Int.ofNat 5405946, Int.negSucc 8899707, Int.ofNat 4188369, Int.negSucc 453288, Int.negSucc 132011, Int.ofNat 1079321,
    Int.negSucc 3580694, Int.ofNat 4458293, Int.negSucc 1632228, Int.negSucc 3240012, Int.ofNat 5119708, Int.negSucc 2533800, Int.negSucc 1834718, Int.ofNat 3947700,
    Int.negSucc 2181933, Int.negSucc 1010915, Int.ofNat 2505326, Int.negSucc 1193798, Int.negSucc 553442, Int.ofNat 1236400, Int.negSucc 553240, Int.negSucc 345618,
    Int.ofNat 493926, Int.negSucc 181083, Int.negSucc 175245, Int.ofNat 156243, Int.negSucc 30962, Int.negSucc 48834, Int.ofNat 46256, Int.negSucc 4853,
    Int.negSucc 11472, Int.ofNat 10053, Int.negSucc 1440, Int.negSucc 449, Int.ofNat 2638, Int.negSucc 12, Int.ofNat 288, Int.ofNat 285,
    Int.negSucc 50, Int.ofNat 33, Int.ofNat 8, Int.negSucc 7, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 64727895032, Int.negSucc 74159243246, Int.negSucc 48415236290, Int.ofNat 136262512922, Int.negSucc 94561214364, Int.negSucc 102419196054, Int.ofNat 391733508701, Int.negSucc 655031822086,
    Int.ofNat 782348269142, Int.negSucc 727453937375, Int.ofNat 524542965314, Int.negSucc 261908108093, Int.ofNat 33209344603, Int.ofNat 104133805486, Int.negSucc 143626861378, Int.ofNat 116685222500,
    Int.negSucc 66167707534, Int.ofNat 23850955027, Int.negSucc 1730376281, Int.negSucc 3685867647, Int.ofNat 1585383837, Int.ofNat 929179085, Int.negSucc 1400741576, Int.ofNat 547170911,
    Int.ofNat 257663971, Int.negSucc 427520863, Int.ofNat 183204697, Int.ofNat 56583715, Int.negSucc 109788383, Int.ofNat 44295524, Int.ofNat 15538600, Int.negSucc 22528489,
    Int.ofNat 3091542, Int.ofNat 8581330, Int.negSucc 5272087, Int.negSucc 1777109, Int.ofNat 4646492, Int.negSucc 3908730, Int.ofNat 2397624, Int.negSucc 170705,
    Int.negSucc 3041879, Int.ofNat 4962542, Int.negSucc 3486080, Int.negSucc 1178146, Int.ofNat 4672802, Int.negSucc 3987028, Int.ofNat 143165, Int.ofNat 3229078,
    Int.negSucc 3151641, Int.ofNat 382941, Int.ofNat 2038234, Int.negSucc 1765722, Int.ofNat 172966, Int.ofNat 1015791, Int.negSucc 851768, Int.negSucc 21283,
    Int.ofNat 437938, Int.negSucc 315965, Int.negSucc 61466, Int.ofNat 157787, Int.negSucc 75173, Int.negSucc 20098, Int.ofNat 47650, Int.negSucc 16831,
    Int.negSucc 5803, Int.ofNat 10614, Int.negSucc 3273, Int.ofNat 423, Int.ofNat 2664, Int.negSucc 437, Int.ofNat 278, Int.ofNat 324,
    Int.negSucc 157, Int.ofNat 65, Int.ofNat 10, Int.negSucc 25, Int.ofNat 19, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 536531637781, Int.negSucc 852544048227, Int.ofNat 282179270233, Int.ofNat 406965756777, Int.negSucc 949498627693, Int.ofNat 1160702845184, Int.negSucc 1005514109023, Int.ofNat 593377261321,
    Int.negSucc 110486556523, Int.negSucc 269865807500, Int.ofNat 453763710548, Int.negSucc 444215341017, Int.ofNat 312896529581, Int.negSucc 150530578187, Int.ofNat 24432782979, Int.ofNat 39626668490,
    Int.negSucc 51003465668, Int.ofNat 34960413450, Int.negSucc 14533148121, Int.ofNat 1613006319, Int.ofNat 2489147863, Int.negSucc 1677963936, Int.negSucc 20024661, Int.ofNat 739773970,
    Int.negSucc 518075951, Int.ofNat 56944456, Int.ofNat 178843544, Int.negSucc 154993745, Int.ofNat 40393372, Int.ofNat 32439329, Int.negSucc 39400452, Int.ofNat 16755202,
    Int.ofNat 1884194, Int.negSucc 6533848, Int.ofNat 2918013, Int.ofNat 1159240, Int.negSucc 1441866, Int.negSucc 1571373, Int.ofNat 4518311, Int.negSucc 3830274,
    Int.negSucc 685630, Int.ofNat 5016144, Int.negSucc 5494418, Int.ofNat 1281928, Int.ofNat 3579473, Int.negSucc 4819276, Int.ofNat 2020020, Int.ofNat 1936182,
    Int.negSucc 3434958, Int.ofNat 1645601, Int.ofNat 1154564, Int.negSucc 1913343, Int.ofNat 840513, Int.ofNat 562809, Int.negSucc 938113, Int.ofNat 298174,
    Int.ofNat 265124, Int.negSucc 372009, Int.ofNat 66048, Int.ofNat 114478, Int.negSucc 101288, Int.ofNat 16688, Int.ofNat 37217, Int.negSucc 26838,
    Int.ofNat 3773, Int.ofNat 9008, Int.negSucc 6121, Int.ofNat 3118, Int.ofNat 1876, Int.negSucc 1280, Int.ofNat 1085, Int.negSucc 171,
    Int.negSucc 98, Int.ofNat 169, Int.negSucc 115, Int.ofNat 59, Int.negSucc 24, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 485327944882, Int.negSucc 904896535583, Int.ofNat 719586016487, Int.negSucc 449286721577, Int.ofNat 146189596294, Int.ofNat 130015342423, Int.negSucc 326825494247, Int.ofNat 413933072946,
    Int.negSucc 392143376731, Int.ofNat 291401082334, Int.negSucc 158105180688, Int.ofNat 37328183751, Int.ofNat 42022566677, Int.negSucc 73092174248, Int.ofNat 67062307101, Int.negSucc 43146054893,
    Int.ofNat 18498265775, Int.negSucc 2482881704, Int.negSucc 3616903798, Int.ofNat 3308121836, Int.negSucc 950626272, Int.negSucc 705601005, Int.ofNat 981347902, Int.negSucc 449824779,
    Int.negSucc 111177519, Int.ofNat 313693142, Int.negSucc 203418369, Int.ofNat 9996193, Int.ofNat 94583327, Int.negSucc 81672284, Int.ofNat 17421476, Int.ofNat 27753316,
    Int.negSucc 30302431, Int.ofNat 9476904, Int.ofNat 6755142, Int.negSucc 7562350, Int.ofNat 787138, Int.ofNat 2285074, Int.ofNat 1054839, Int.negSucc 4822227,
    Int.ofNat 3257428, Int.ofNat 2171875, Int.negSucc 6081054, Int.ofNat 4330542, Int.ofNat 1070501, Int.negSucc 4705682, Int.ofNat 3844404, Int.ofNat 48720,
    Int.negSucc 3056987, Int.ofNat 2698113, Int.ofNat 4973, Int.negSucc 1699506, Int.ofNat 1364751, Int.ofNat 9396, Int.negSucc 851755, Int.ofNat 545894,
    Int.ofNat 49461, Int.negSucc 357040, Int.ofNat 170117, Int.ofNat 50769, Int.negSucc 104032, Int.ofNat 47611, Int.ofNat 17720, Int.negSucc 27741,
    Int.ofNat 12132, Int.ofNat 3381, Int.negSucc 4992, Int.ofNat 4539, Int.ofNat 42, Int.negSucc 558, Int.ofNat 941, Int.negSucc 409,
    Int.ofNat 112, Int.ofNat 42, Int.negSucc 68, Int.ofNat 50, Int.negSucc 27, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1
],
  [
    Int.negSucc 6824182903, Int.negSucc 23017502679, Int.ofNat 120383127156, Int.negSucc 245322711189, Int.ofNat 356512537795, Int.negSucc 419147383593, Int.ofNat 416246495400, Int.negSucc 352526047246,
    Int.ofNat 250161141884, Int.negSucc 139011011704, Int.ofNat 45694656016, Int.ofNat 14288488047, Int.negSucc 39014103170, Int.ofNat 37275164992, Int.negSucc 22576608906, Int.ofNat 6998379864,
    Int.ofNat 2608860544, Int.negSucc 5154450227, Int.ofNat 3277088696, Int.negSucc 455314127, Int.negSucc 1108972857, Int.ofNat 1067544569, Int.negSucc 250309871, Int.negSucc 398128988,
    Int.ofNat 485533172, Int.negSucc 192373739, Int.negSucc 104561804, Int.ofNat 187998044, Int.negSucc 91829122, Int.negSucc 29877439, Int.ofNat 71717462, Int.negSucc 37297814,
    Int.negSucc 10704554, Int.ofNat 27184275, Int.negSucc 14086203, Int.negSucc 2596276, Int.ofNat 6813456, Int.negSucc 2249776, Int.negSucc 395216, Int.negSucc 1933582,
    Int.ofNat 3807197, Int.negSucc 1292919, Int.negSucc 3713101, Int.ofNat 5587198, Int.negSucc 2149481, Int.negSucc 2768528, Int.ofNat 4610384, Int.negSucc 2189633,
    Int.negSucc 1648939, Int.ofNat 3145906, Int.negSucc 1330970, Int.negSucc 984346, Int.ofNat 1628556, Int.negSucc 633845, Int.negSucc 555461, Int.ofNat 700656,
    Int.negSucc 210034, Int.negSucc 266869, Int.ofNat 248495, Int.negSucc 30020, Int.negSucc 87077, Int.ofNat 70977, Int.negSucc 4499, Int.negSucc 23131,
    Int.ofNat 17142, Int.negSucc 1811, Int.negSucc 2368, Int.ofNat 4074, Int.negSucc 864, Int.ofNat 267, Int.ofNat 263, Int.negSucc 146,
    Int.ofNat 86, Int.negSucc 44, Int.ofNat 27, Int.negSucc 16, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 7512601503, Int.ofNat 47774141842, Int.negSucc 207751890259, Int.ofNat 392544681742, Int.negSucc 518370804670, Int.ofNat 526756640585, Int.negSucc 408433441518, Int.ofNat 204128554128,
    Int.ofNat 16501884294, Int.negSucc 186250134620, Int.ofNat 266632865067, Int.negSucc 257810903477, Int.ofNat 190251789184, Int.negSucc 105333943402, Int.ofNat 36131598806, Int.ofNat 2815968950,
    Int.negSucc 14454260732, Int.ofNat 10803957411, Int.negSucc 3694394219, Int.negSucc 498955500, Int.ofNat 1033771967, Int.ofNat 29622827, Int.negSucc 751499086, Int.ofNat 584657666,
    Int.negSucc 24643809, Int.negSucc 315855646, Int.ofNat 264772003, Int.negSucc 35958955, Int.negSucc 110601540, Int.ofNat 97991822, Int.negSucc 12061740, Int.negSucc 41891079,
    Int.ofNat 34638614, Int.negSucc 2037724, Int.negSucc 16268997, Int.ofNat 12686560, Int.negSucc 2113827, Int.negSucc 2920309, Int.ofNat 2689111, Int.negSucc 2624245,
    Int.ofNat 3381984, Int.negSucc 2387315, Int.negSucc 1422753, Int.ofNat 4842646, Int.negSucc 3976476, Int.negSucc 212398, Int.ofNat 3740214, Int.negSucc 3583127,
    Int.ofNat 340086, Int.ofNat 2525446, Int.negSucc 2272003, Int.ofNat 135644, Int.ofNat 1359050, Int.negSucc 1140712, Int.negSucc 37885, Int.ofNat 635230,
    Int.negSucc 447811, Int.negSucc 74894, Int.ofNat 257963, Int.negSucc 120319, Int.negSucc 36552, Int.ofNat 78432, Int.negSucc 29775, Int.negSucc 11617,
    Int.ofNat 18971, Int.negSucc 5837, Int.negSucc 827, Int.ofNat 4090, Int.negSucc 1275, Int.ofNat 40, Int.ofNat 536, Int.negSucc 316,
    Int.ofNat 80, Int.ofNat 32, Int.negSucc 46, Int.ofNat 28, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0
]
]

private def st_HH_ccc6_p4 : List (List Int) := [
  [
    Int.negSucc 120637939978, Int.ofNat 212080816170, Int.negSucc 150910378722, Int.ofNat 118299855007, Int.negSucc 165600729731, Int.ofNat 296581110450, Int.negSucc 459697953550, Int.ofNat 575807648163,
    Int.negSucc 582847721844, Int.ofNat 469285759089, Int.negSucc 277311483510, Int.ofNat 77021454238, Int.ofNat 70126405372, Int.negSucc 136932333681, Int.ofNat 133698930563, Int.negSucc 92659728991,
    Int.ofNat 46715530648, Int.negSucc 15148529284, Int.ofNat 1288582588, Int.ofNat 1126853883, Int.ofNat 206872096, Int.negSucc 942677416, Int.ofNat 433236678, Int.ofNat 309120118,
    Int.negSucc 512762039, Int.ofNat 226860816, Int.ofNat 105090825, Int.negSucc 199500615, Int.ofNat 95058807, Int.ofNat 28719347, Int.negSucc 64124612, Int.ofNat 28389269,
    Int.ofNat 11968733, Int.negSucc 21171763, Int.ofNat 8004072, Int.ofNat 5236094, Int.negSucc 8553820, Int.ofNat 5303489, Int.negSucc 1010207, Int.negSucc 2742307,
    Int.ofNat 4974307, Int.negSucc 4467450, Int.ofNat 811229, Int.ofNat 3760007, Int.negSucc 4995204, Int.ofNat 2081202, Int.ofNat 2107417, Int.negSucc 3923813,
    Int.ofNat 2078454, Int.ofNat 1222374, Int.negSucc 2478708, Int.ofNat 1164701, Int.ofNat 677714, Int.negSucc 1279771, Int.ofNat 469987, Int.ofNat 362341,
    Int.negSucc 539844, Int.ofNat 137602, Int.ofNat 179202, Int.negSucc 169308, Int.ofNat 28413, Int.ofNat 59636, Int.negSucc 46245, Int.ofNat 5120,
    Int.ofNat 15744, Int.negSucc 9857, Int.ofNat 2639, Int.ofNat 3193, Int.negSucc 2225, Int.ofNat 779, Int.ofNat 287, Int.negSucc 421,
    Int.ofNat 227, Int.negSucc 45, Int.negSucc 31, Int.ofNat 39, Int.negSucc 25, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1
],
  [
    Int.negSucc 647813453758, Int.ofNat 1086078517932, Int.negSucc 547795127039, Int.negSucc 92620799887, Int.ofNat 581511740672, Int.negSucc 753658566094, Int.ofNat 595551250154, Int.negSucc 230158956898,
    Int.negSucc 159366660818, Int.ofNat 420401582488, Int.negSucc 489337624479, Int.ofNat 396201251419, Int.negSucc 225627439076, Int.ofNat 64127399628, Int.ofNat 37165425436, Int.negSucc 71137692691,
    Int.ofNat 60109603877, Int.negSucc 33469595846, Int.ofNat 11490004498, Int.negSucc 802641600, Int.negSucc 1317688450, Int.ofNat 189436619, Int.ofNat 698721561, Int.negSucc 548297304,
    Int.negSucc 5318857, Int.ofNat 306414671, Int.negSucc 236797920, Int.ofNat 31126113, Int.ofNat 90179983, Int.negSucc 83537691, Int.ofNat 22672668, Int.ofNat 19053435,
    Int.negSucc 22844953, Int.ofNat 7503763, Int.ofNat 5380643, Int.negSucc 7627238, Int.ofNat 2215587, Int.ofNat 4199595, Int.negSucc 6638245, Int.ofNat 3206314,
    Int.ofNat 2834347, Int.negSucc 6349015, Int.ofNat 4588812, Int.ofNat 1013621, Int.negSucc 5014676, Int.ofNat 4285163, Int.negSucc 229078, Int.negSucc 3265882,
    Int.ofNat 3311972, Int.negSucc 443698, Int.negSucc 1975604, Int.ofNat 1863271, Int.negSucc 209065, Int.negSucc 1043569, Int.ofNat 827700, Int.negSucc 23726,
    Int.negSucc 466230, Int.ofNat 302532, Int.ofNat 44290, Int.negSucc 162829, Int.ofNat 85021, Int.ofNat 21089, Int.negSucc 47712, Int.ofNat 22312,
    Int.ofNat 5860, Int.negSucc 10407, Int.ofNat 6988, Int.negSucc 10, Int.negSucc 1943, Int.ofNat 1735, Int.negSucc 683, Int.ofNat 15,
    Int.ofNat 199, Int.negSucc 176, Int.ofNat 99, Int.negSucc 42, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 347641320299, Int.ofNat 623504317753, Int.negSucc 429260260724, Int.ofNat 168530254557, Int.ofNat 86958218542, Int.negSucc 273550084090, Int.ofNat 355283599281, Int.negSucc 332265950542,
    Int.ofNat 235457120718, Int.negSucc 111150028210, Int.ofNat 2405256463, Int.ofNat 64789184599, Int.negSucc 85942517564, Int.ofNat 73222334203, Int.negSucc 45556535433, Int.ofNat 19176883695,
    Int.negSucc 2508803878, Int.negSucc 3803059758, Int.ofNat 3578923539, Int.negSucc 1275752671, Int.negSucc 356261541, Int.ofNat 659100786, Int.negSucc 208042782, Int.negSucc 241769766,
    Int.ofNat 339857696, Int.negSucc 161525601, Int.negSucc 53843903, Int.ofNat 144651870, Int.negSucc 102430072, Int.ofNat 11509707, Int.ofNat 46622392, Int.negSucc 47057130,
    Int.ofNat 15033201, Int.ofNat 11982025, Int.negSucc 15952054, Int.ofNat 4312551, Int.ofNat 5560907, Int.negSucc 4811746, Int.negSucc 2600601, Int.ofNat 6567778,
    Int.negSucc 2990159, Int.negSucc 3654720, Int.ofNat 6697983, Int.negSucc 3194930, Int.negSucc 2605203, Int.ofNat 5178140, Int.negSucc 2911847, Int.negSucc 1330521,
    Int.ofNat 3530168, Int.negSucc 2111652, Int.negSucc 767295, Int.ofNat 1990736, Int.negSucc 1079246, Int.negSucc 471298, Int.ofNat 925228, Int.negSucc 409751,
    Int.negSucc 248301, Int.ofNat 371172, Int.negSucc 104281, Int.negSucc 103036, Int.ofNat 114393, Int.negSucc 24927, Int.negSucc 31149, Int.ofNat 30826,
    Int.negSucc 6235, Int.negSucc 5297, Int.ofNat 7715, Int.negSucc 2910, Int.negSucc 174, Int.ofNat 1284, Int.negSucc 991, Int.ofNat 428,
    Int.negSucc 55, Int.negSucc 84, Int.ofNat 93, Int.negSucc 62, Int.ofNat 31, Int.negSucc 13, Int.ofNat 5, Int.negSucc 1
],
  [
    Int.negSucc 188531238934, Int.ofNat 352045397022, Int.negSucc 287926249757, Int.ofNat 211542011019, Int.negSucc 151326811852, Int.ofNat 123063598958, Int.negSucc 123672210126, Int.ofNat 135757790550,
    Int.negSucc 139180358337, Int.ofNat 122285237082, Int.negSucc 86638043719, Int.ofNat 43772762900, Int.negSucc 7293071529, Int.negSucc 14350247739, Int.ofNat 20614065204, Int.negSucc 16811486620,
    Int.ofNat 9733404801, Int.negSucc 4048295072, Int.ofNat 1172762895, Int.negSucc 303265322, Int.ofNat 137627021, Int.ofNat 31876881, Int.negSucc 226612397, Int.ofNat 249203738,
    Int.negSucc 73002560, Int.negSucc 128976394, Int.ofNat 187254583, Int.negSucc 90079520, Int.negSucc 43773390, Int.ofNat 99895291, Int.negSucc 61496843, Int.negSucc 7556607,
    Int.ofNat 42071152, Int.negSucc 29290957, Int.ofNat 186766, Int.ofNat 13602317, Int.negSucc 7860462, Int.negSucc 2196066, Int.ofNat 3392919, Int.ofNat 2208740,
    Int.negSucc 5156810, Int.ofNat 1529807, Int.ofNat 4494494, Int.negSucc 5799949, Int.ofNat 1475193, Int.ofNat 3623115, Int.negSucc 4610822, Int.ofNat 1401772,
    Int.ofNat 2351469, Int.negSucc 3135410, Int.ofNat 838119, Int.ofNat 1419631, Int.negSucc 1657174, Int.ofNat 283266, Int.ofNat 735170, Int.negSucc 687331,
    Int.ofNat 43852, Int.ofNat 333497, Int.negSucc 220928, Int.negSucc 16144, Int.ofNat 111464, Int.negSucc 60797, Int.negSucc 6760, Int.ofNat 28971,
    Int.negSucc 14140, Int.ofNat 1512, Int.ofNat 4502, Int.negSucc 3025, Int.ofNat 1114, Int.negSucc 86, Int.negSucc 137, Int.ofNat 118,
    Int.negSucc 84, Int.ofNat 63, Int.negSucc 43, Int.ofNat 25, Int.negSucc 12, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 147339685888, Int.ofNat 229728279603, Int.negSucc 60795322425, Int.negSucc 145463364977, Int.ofNat 309900673875, Int.negSucc 373463787682, Int.ofNat 319613277938, Int.negSucc 177238493451,
    Int.ofNat 4175928580, Int.ofNat 139548890207, Int.negSucc 215628636394, Int.ofNat 218186520426, Int.negSucc 168642112208, Int.ofNat 100129785478, Int.negSucc 40948058755, Int.ofNat 4956093801,
    Int.ofNat 8545530539, Int.negSucc 8387276210, Int.ofNat 3962241584, Int.negSucc 721841924, Int.negSucc 218088125, Int.negSucc 4435815, Int.ofNat 194867793, Int.negSucc 33318483,
    Int.negSucc 190288505, Int.ofNat 199536159, Int.negSucc 25127189, Int.negSucc 126947997, Int.ofNat 129380654, Int.negSucc 26529770, Int.negSucc 60691497, Int.ofNat 66800314,
    Int.negSucc 18191330, Int.negSucc 23397283, Int.ofNat 27496269, Int.negSucc 8655941, Int.negSucc 6180357, Int.ofNat 6506689, Int.negSucc 1135661, Int.negSucc 89663,
    Int.negSucc 2456632, Int.ofNat 3112663, Int.ofNat 712378, Int.negSucc 4679895, Int.ofNat 4196398, Int.ofNat 272773, Int.negSucc 3914420, Int.ofNat 3539965,
    Int.negSucc 95244, Int.negSucc 2756279, Int.ofNat 2275558, Int.ofNat 70977, Int.negSucc 1598078, Int.ofNat 1074356, Int.ofNat 165441, Int.negSucc 746681,
    Int.ofNat 401243, Int.ofNat 146021, Int.negSucc 285538, Int.ofNat 108632, Int.ofNat 65497, Int.negSucc 85937, Int.ofNat 25697, Int.ofNat 19648,
    Int.negSucc 18867, Int.ofNat 5740, Int.ofNat 3672, Int.negSucc 3704, Int.ofNat 1051, Int.ofNat 591, Int.negSucc 739, Int.ofNat 326,
    Int.negSucc 6, Int.negSucc 96, Int.ofNat 82, Int.negSucc 44, Int.ofNat 17, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 209524403389, Int.negSucc 372926268554, Int.ofNat 264477373576, Int.negSucc 164143588715, Int.ofNat 137690959788, Int.negSucc 204626647511, Int.ofNat 326472990779, Int.negSucc 430815863166,
    Int.ofNat 454103044225, Int.negSucc 375968073446, Int.ofNat 225874044996, Int.negSucc 61927830294, Int.negSucc 61834620099, Int.ofNat 119553881188, Int.negSucc 117910708757, Int.ofNat 83352209262,
    Int.negSucc 43731313022, Int.ofNat 15720921369, Int.negSucc 2554065321, Int.negSucc 695063167, Int.ofNat 274199296, Int.ofNat 206671352, Int.negSucc 40542569, Int.negSucc 212051088,
    Int.ofNat 158673681, Int.ofNat 69853932, Int.negSucc 184994382, Int.ofNat 102950031, Int.ofNat 42669118, Int.negSucc 102949600, Int.ofNat 56659821, Int.ofNat 17567668,
    Int.negSucc 47533524, Int.ofNat 27422586, Int.ofNat 4408943, Int.negSucc 17820411, Int.ofNat 11790192, Int.negSucc 1759498, Int.negSucc 2814767, Int.ofNat 3361430,
    Int.negSucc 3409262, Int.ofNat 3282770, Int.negSucc 925818, Int.negSucc 2830943, Int.ofNat 4557302, Int.negSucc 2239725, Int.negSucc 1687233, Int.ofNat 3681847,
    Int.negSucc 2209344, Int.negSucc 1026259, Int.ofNat 2449398, Int.negSucc 1287057, Int.negSucc 687260, Int.ofNat 1272731, Int.negSucc 515001, Int.negSucc 383456,
    Int.ofNat 545706, Int.negSucc 138820, Int.negSucc 184351, Int.ofNat 183100, Int.negSucc 25222, Int.negSucc 66123, Int.ofNat 52770, Int.negSucc 2991,
    Int.negSucc 17323, Int.ofNat 13434, Int.negSucc 1764, Int.negSucc 3603, Int.ofNat 3142, Int.negSucc 985, Int.negSucc 318, Int.ofNat 544,
    Int.negSucc 315, Int.ofNat 87, Int.ofNat 16, Int.negSucc 35, Int.ofNat 24, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 677242137638, Int.negSucc 1158275076053, Int.ofNat 654507583801, Int.negSucc 55465046136, Int.negSucc 402664548239, Int.ofNat 568437479400, Int.negSucc 433202270835, Int.ofNat 114370927175,
    Int.ofNat 218160674712, Int.negSucc 427151017722, Int.ofNat 460631515501, Int.negSucc 352887677314, Int.ofNat 185309452203, Int.negSucc 36573237050, Int.negSucc 50486734417, Int.ofNat 74262083075,
    Int.negSucc 58646809912, Int.ofNat 31595632238, Int.negSucc 10869723216, Int.ofNat 1184858029, Int.ofNat 829735532, Int.negSucc 158451870, Int.negSucc 313827736, Int.ofNat 116037509,
    Int.ofNat 187384554, Int.negSucc 205117958, Int.ofNat 17935537, Int.ofNat 123368121, Int.negSucc 109154515, Int.ofNat 11850575, Int.ofNat 54762243, Int.negSucc 50008846,
    Int.ofNat 8692796, Int.ofNat 20922853, Int.negSucc 22372533, Int.ofNat 7574804, Int.ofNat 5754051, Int.negSucc 10265108, Int.ofNat 7608309, Int.negSucc 1549498,
    Int.negSucc 4027945, Int.ofNat 6366165, Int.negSucc 4198325, Int.negSucc 771219, Int.ofNat 4575385, Int.negSucc 4088537, Int.ofNat 516527, Int.ofNat 2767138,
    Int.negSucc 3171518, Int.ofNat 696662, Int.ofNat 1680791, Int.negSucc 1881993, Int.ofNat 290108, Int.ofNat 923010, Int.negSucc 832495, Int.ofNat 50574,
    Int.ofNat 428133, Int.negSucc 294473, Int.negSucc 26193, Int.ofNat 159978, Int.negSucc 87827, Int.negSucc 15537, Int.ofNat 50498, Int.negSucc 24922,
    Int.negSucc 1783, Int.ofNat 11887, Int.negSucc 7744, Int.ofNat 1451, Int.ofNat 1659, Int.negSucc 1792, Int.ofNat 877, Int.negSucc 144,
    Int.negSucc 144, Int.ofNat 161, Int.negSucc 98, Int.ofNat 43, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 368003527246, Int.negSucc 646531010352, Int.ofNat 408045292888, Int.negSucc 98647524095, Int.negSucc 185516949715, Int.ofNat 365835781797, Int.negSucc 407456617419, Int.ofNat 326129957288,
    Int.negSucc 174731398471, Int.ofNat 17469284823, Int.ofNat 95725972113, Int.negSucc 143934853007, Int.ofNat 135028485352, Int.negSucc 93954956458, Int.ofNat 47515243003, Int.negSucc 13296253733,
    Int.negSucc 3595849542, Int.ofNat 7172877724, Int.negSucc 4578481719, Int.ofNat 1367409108, Int.ofNat 186006254, Int.negSucc 282584297, Int.negSucc 66930175, Int.ofNat 204561804,
    Int.negSucc 74449540, Int.negSucc 92996009, Int.ofNat 132765345, Int.negSucc 56771419, Int.negSucc 32933007, Int.ofNat 64485504, Int.negSucc 38171882, Int.negSucc 4157792,
    Int.ofNat 26389311, Int.negSucc 21097767, Int.ofNat 1979642, Int.ofNat 12507375, Int.negSucc 13233575, Int.ofNat 3323028, Int.ofNat 7428826, Int.negSucc 10232372,
    Int.ofNat 4310148, Int.ofNat 4066214, Int.negSucc 7695501, Int.ofNat 4389439, Int.ofNat 1935522, Int.negSucc 5227270, Int.ofNat 3472934, Int.ofNat 674265,
    Int.negSucc 3310734, Int.ofNat 2427381, Int.ofNat 308646, Int.negSucc 1959855, Int.ofNat 1242276, Int.ofNat 293123, Int.negSucc 933187, Int.ofNat 474806,
    Int.ofNat 200301, Int.negSucc 368337, Int.ofNat 132841, Int.ofNat 92776, Int.negSucc 117294, Int.ofNat 34382, Int.ofNat 29220, Int.negSucc 30433,
    Int.ofNat 9946, Int.ofNat 4863, Int.negSucc 6839, Int.ofNat 3185, Int.ofNat 28, Int.negSucc 1133, Int.ofNat 909, Int.negSucc 379,
    Int.ofNat 26, Int.ofNat 99, Int.negSucc 99, Int.ofNat 63, Int.negSucc 31, Int.ofNat 13, Int.negSucc 4, Int.ofNat 1
]
]

private def st_HH_ccc6_p5 : List (List Int) := [
  [
    Int.ofNat 24712813002, Int.negSucc 55058512197, Int.ofNat 67386980174, Int.negSucc 75728660917, Int.ofNat 70346481391, Int.negSucc 48861809849, Int.ofNat 17936137302, Int.ofNat 10601403516,
    Int.negSucc 26414067312, Int.ofNat 25871217906, Int.negSucc 12964599611, Int.negSucc 3933817955, Int.ofNat 16918980422, Int.negSucc 22032750611, Int.ofNat 19865441631, Int.negSucc 13768817997,
    Int.ofNat 7352706440, Int.negSucc 2796354925, Int.ofNat 526955041, Int.ofNat 130384175, Int.negSucc 89585114, Int.negSucc 36524278, Int.ofNat 40422811, Int.ofNat 34387816,
    Int.negSucc 86508266, Int.ofNat 68479374, Int.negSucc 3137806, Int.negSucc 54113458, Int.ofNat 64127686, Int.negSucc 29026195, Int.negSucc 16726173, Int.ofNat 37483689,
    Int.negSucc 24475195, Int.negSucc 3217572, Int.ofNat 19134007, Int.negSucc 13282073, Int.negSucc 3004494, Int.ofNat 12194248, Int.negSucc 7124979, Int.negSucc 4238825,
    Int.ofNat 9641399, Int.negSucc 5003784, Int.negSucc 3552160, Int.ofNat 7420775, Int.negSucc 3849827, Int.negSucc 2353022, Int.ofNat 5009492, Int.negSucc 2753143,
    Int.negSucc 1311850, Int.ofNat 3196010, Int.negSucc 1702523, Int.negSucc 903203, Int.ofNat 1752672, Int.negSucc 694897, Int.negSucc 542835, Int.ofNat 760654,
    Int.negSucc 191742, Int.negSucc 269836, Int.ofNat 260199, Int.negSucc 28038, Int.negSucc 101409, Int.ofNat 75997, Int.negSucc 1719, Int.negSucc 28372,
    Int.ofNat 19986, Int.negSucc 3002, Int.negSucc 4883, Int.ofNat 4570, Int.negSucc 1922, Int.ofNat 151, Int.ofNat 407, Int.negSucc 371,
    Int.ofNat 210, Int.negSucc 92, Int.ofNat 32, Int.negSucc 8, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 50498935217, Int.negSucc 75599994879, Int.ofNat 7339781918, Int.ofNat 82147291161, Int.negSucc 163791005039, Int.ofNat 210349099245, Int.negSucc 206007337090, Int.ofNat 152469333098,
    Int.negSucc 68313773897, Int.negSucc 18727059935, Int.ofNat 83198642096, Int.negSucc 111544213022, Int.ofNat 105407295782, Int.negSucc 77747340257, Int.ofNat 44801357807, Int.negSucc 18644341269,
    Int.ofNat 3829063447, Int.ofNat 1421960457, Int.negSucc 1575417742, Int.ofNat 456763976, Int.ofNat 161590275, Int.negSucc 163712715, Int.ofNat 4279096, Int.ofNat 45053310,
    Int.negSucc 13112431, Int.ofNat 6609027, Int.negSucc 38952292, Int.ofNat 51161711, Int.negSucc 13223573, Int.negSucc 38984877, Int.ofNat 53208219, Int.negSucc 21349415,
    Int.negSucc 19521748, Int.ofNat 31695358, Int.negSucc 12991530, Int.negSucc 9842071, Int.ofNat 14611569, Int.negSucc 2875082, Int.negSucc 8061898, Int.ofNat 6783644,
    Int.ofNat 2229660, Int.negSucc 7521623, Int.ofNat 4079751, Int.ofNat 3143746, Int.negSucc 6162524, Int.ofNat 2690976, Int.ofNat 2446101, Int.negSucc 4219382,
    Int.ofNat 1844755, Int.ofNat 1658844, Int.negSucc 2678325, Int.ofNat 867502, Int.ofNat 1113371, Int.negSucc 1310781, Int.ofNat 239203, Int.ofNat 591642,
    Int.negSucc 502339, Int.ofNat 3277, Int.ofNat 250677, Int.negSucc 151809, Int.negSucc 24016, Int.ofNat 85438, Int.negSucc 41288, Int.negSucc 7224,
    Int.ofNat 20552, Int.negSucc 11062, Int.ofNat 831, Int.ofNat 2588, Int.negSucc 1864, Int.ofNat 597, Int.negSucc 27, Int.negSucc 49,
    Int.ofNat 6, Int.ofNat 12, Int.negSucc 7, Int.ofNat 0, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 461602371287, Int.ofNat 810593476047, Int.negSucc 527892724726, Int.ofNat 209809399156, Int.ofNat 2897786711, Int.negSucc 36119235112, Int.negSucc 86684161024, Int.ofNat 268823965125,
    Int.negSucc 400179554067, Int.ofNat 414743214366, Int.negSucc 315002966498, Int.ofNat 156199107501, Int.negSucc 7322627935, Int.negSucc 84972672410, Int.ofNat 111271934949, Int.negSucc 91374557618,
    Int.ofNat 54727947167, Int.negSucc 23470119886, Int.ofNat 5957455775, Int.ofNat 60766743, Int.negSucc 521358954, Int.negSucc 107159779, Int.ofNat 235268551, Int.negSucc 31375432,
    Int.negSucc 71476060, Int.ofNat 14328995, Int.ofNat 37458449, Int.negSucc 1902419, Int.negSucc 55637314, Int.ofNat 53314047, Int.ofNat 2793493, Int.negSucc 47278024,
    Int.ofNat 40214032, Int.negSucc 1787615, Int.negSucc 23812482, Int.ofNat 18874616, Int.ofNat 74584, Int.negSucc 9484529, Int.ofNat 4217910, Int.ofNat 3714789,
    Int.negSucc 3903180, Int.negSucc 1829348, Int.ofNat 5191902, Int.negSucc 2204812, Int.negSucc 3157308, Int.ofNat 4566843, Int.negSucc 1351092, Int.negSucc 2505272,
    Int.ofNat 3341385, Int.negSucc 831063, Int.negSucc 1840527, Int.ofNat 1975820, Int.negSucc 197634, Int.negSucc 1099399, Int.ofNat 869911, Int.ofNat 63221,
    Int.negSucc 515744, Int.ofNat 288694, Int.ofNat 83864, Int.negSucc 188930, Int.ofNat 76465, Int.ofNat 39861, Int.negSucc 54138, Int.ofNat 16487,
    Int.ofNat 10454, Int.negSucc 11616, Int.ofNat 2883, Int.ofNat 2258, Int.negSucc 2189, Int.ofNat 463, Int.ofNat 518, Int.negSucc 550,
    Int.ofNat 243, Int.negSucc 12, Int.negSucc 67, Int.ofNat 61, Int.negSucc 35, Int.ofNat 16, Int.negSucc 6, Int.ofNat 1
],
  [
    Int.negSucc 733362623576, Int.ofNat 1265703858365, Int.negSucc 745139904861, Int.ofNat 113158136916, Int.ofNat 393684867327, Int.negSucc 614725295911, Int.ofNat 525038702540, Int.negSucc 226230700359,
    Int.negSucc 118613449111, Int.ofNat 366110458269, Int.negSucc 448323121581, Int.ofNat 381823269518, Int.negSucc 236580296164, Int.ofNat 89770389419, Int.ofNat 9249923136, Int.negSucc 49509449737,
    Int.ofNat 47626272926, Int.negSucc 28603144389, Int.ofNat 10916923984, Int.negSucc 1562010566, Int.negSucc 847218582, Int.ofNat 359994573, Int.ofNat 224112268, Int.negSucc 204443008,
    Int.negSucc 23398019, Int.ofNat 84316595, Int.ofNat 7339919, Int.negSucc 69582108, Int.ofNat 27966129, Int.ofNat 45667040, Int.negSucc 63696754, Int.ofNat 20322958,
    Int.ofNat 28248405, Int.negSucc 37737393, Int.ofNat 14256438, Int.ofNat 9690199, Int.negSucc 14376657, Int.ofNat 5536156, Int.ofNat 1655296, Int.negSucc 1562398,
    Int.negSucc 695140, Int.negSucc 66029, Int.ofNat 2806390, Int.negSucc 3262573, Int.negSucc 29916, Int.ofNat 3296465, Int.negSucc 3162126, Int.ofNat 232264,
    Int.ofNat 2505469, Int.negSucc 2416817, Int.ofNat 72131, Int.ofNat 1707326, Int.negSucc 1304748, Int.negSucc 155394, Int.ofNat 900165, Int.negSucc 509099,
    Int.negSucc 160291, Int.ofNat 366262, Int.negSucc 143665, Int.negSucc 88236, Int.ofNat 120900, Int.negSucc 27644, Int.negSucc 38372, Int.ofNat 35873,
    Int.negSucc 5193, Int.negSucc 12927, Int.ofNat 11689, Int.negSucc 3269, Int.negSucc 2277, Int.ofNat 3152, Int.negSucc 1790, Int.ofNat 428,
    Int.ofNat 210, Int.negSucc 310, Int.ofNat 212, Int.negSucc 105, Int.ofNat 42, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.negSucc 90179786265, Int.ofNat 157294086314, Int.negSucc 87768294718, Int.negSucc 24711909816, Int.ofNat 163849852291, Int.negSucc 296906895015, Int.ofNat 383018032303, Int.negSucc 390961947702,
    Int.ofNat 315824836043, Int.negSucc 183449569887, Int.ofNat 39065962395, Int.ofNat 73447518166, Int.negSucc 129756584977, Int.ofNat 131335686676, Int.negSucc 98478007109, Int.ofNat 56381361689,
    Int.negSucc 23098664649, Int.ofNat 4892130770, Int.ofNat 1131340551, Int.negSucc 1172657409, Int.ofNat 52923684, Int.ofNat 335559549, Int.negSucc 119801285, Int.negSucc 94939108,
    Int.ofNat 80559138, Int.ofNat 20966345, Int.negSucc 44456126, Int.negSucc 12498854, Int.ofNat 56029462, Int.negSucc 34831663, Int.negSucc 18269672, Int.ofNat 46014806,
    Int.negSucc 29960874, Int.negSucc 3538242, Int.ofNat 22408725, Int.negSucc 18430238, Int.ofNat 4421142, Int.ofNat 5263457, Int.negSucc 7090294, Int.ofNat 5047962,
    Int.negSucc 2327973, Int.negSucc 504889, Int.ofNat 3055147, Int.negSucc 4046065, Int.ofNat 1977798, Int.ofNat 1535544, Int.negSucc 3276395, Int.ofNat 2151080,
    Int.ofNat 570153, Int.negSucc 2294578, Int.ofNat 1557409, Int.ofNat 435220, Int.negSucc 1381712, Int.ofNat 714874, Int.ofNat 342828, Int.negSucc 631914,
    Int.ofNat 219821, Int.ofNat 192620, Int.negSucc 228637, Int.ofNat 46819, Int.ofNat 86060, Int.negSucc 77424, Int.ofNat 10650, Int.ofNat 29266,
    Int.negSucc 26701, Int.ofNat 7653, Int.ofNat 5183, Int.negSucc 7213, Int.ofNat 3907, Int.negSucc 652, Int.negSucc 740, Int.ofNat 788,
    Int.negSucc 418, Int.ofNat 125, Int.ofNat 2, Int.negSucc 29, Int.ofNat 21, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 417734741868, Int.negSucc 721890311177, Int.ofNat 432109751001, Int.negSucc 92524355880, Int.negSucc 159243092536, Int.ofNat 240138534165, Int.negSucc 154043555849, Int.negSucc 22867990099,
    Int.ofNat 190096909156, Int.negSucc 274147131396, Int.ofNat 256259106541, Int.negSucc 167267888265, Int.ofNat 59843419174, Int.ofNat 21982439077, Int.negSucc 59800177983, Int.ofNat 59880112911,
    Int.negSucc 40765602794, Int.ofNat 19840557486, Int.negSucc 6126989099, Int.ofNat 428932134, Int.ofNat 529431166, Int.negSucc 76741697, Int.negSucc 179492761, Int.ofNat 84686925,
    Int.ofNat 40631496, Int.negSucc 39057176, Int.negSucc 20018474, Int.ofNat 35089057, Int.ofNat 2919038, Int.negSucc 38957251, Int.ofNat 35548660, Int.negSucc 3546450,
    Int.negSucc 23640256, Int.ofNat 27082164, Int.negSucc 12176005, Int.negSucc 5332015, Int.ofNat 14095976, Int.negSucc 12222158, Int.ofNat 4145673, Int.ofNat 4376974,
    Int.negSucc 8367968, Int.ofNat 6056616, Int.negSucc 239909, Int.negSucc 4669547, Int.ofNat 5064931, Int.negSucc 1366613, Int.negSucc 2396608, Int.ofNat 3298505,
    Int.negSucc 1367575, Int.negSucc 1213817, Int.ofNat 2058508, Int.negSucc 779390, Int.negSucc 790802, Int.ofNat 1048193, Int.negSucc 229085, Int.negSucc 443009,
    Int.ofNat 404090, Int.negSucc 23218, Int.negSucc 183768, Int.ofNat 129878, Int.ofNat 1701, Int.negSucc 57080, Int.ofNat 37357, Int.negSucc 3571,
    Int.negSucc 10964, Int.ofNat 8999, Int.negSucc 2995, Int.negSucc 559, Int.ofNat 1311, Int.negSucc 834, Int.ofNat 268, Int.ofNat 24,
    Int.negSucc 92, Int.ofNat 67, Int.negSucc 30, Int.ofNat 9, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 302198847836, Int.negSucc 532087794924, Int.ofNat 345597077910, Int.negSucc 120989298362, Int.negSucc 57251083251, Int.ofNat 134948772705, Int.negSucc 108438181098, Int.ofNat 17948957431,
    Int.ofNat 78806554426, Int.negSucc 136292231003, Int.ofNat 138572668381, Int.negSucc 98454885536, Int.ofNat 43231092295, Int.ofNat 2256677278, Int.negSucc 25968323610, Int.ofNat 29343263017,
    Int.negSucc 21290559103, Int.ofNat 11007054546, Int.negSucc 3746022357, Int.ofNat 457675513, Int.ofNat 267510985, Int.negSucc 101570764, Int.negSucc 54380220, Int.ofNat 40755600,
    Int.ofNat 12383860, Int.negSucc 16928658, Int.negSucc 11143025, Int.ofNat 27600134, Int.negSucc 18167601, Int.negSucc 2552859, Int.ofNat 17891564, Int.negSucc 21264280,
    Int.ofNat 13455552, Int.ofNat 861875, Int.negSucc 14214021, Int.ofNat 17977598, Int.negSucc 9140253, Int.negSucc 5346347, Int.ofNat 14196021, Int.negSucc 10923361,
    Int.negSucc 286319, Int.ofNat 8847236, Int.negSucc 8521444, Int.ofNat 1413360, Int.ofNat 5110304, Int.negSucc 5560202, Int.ofNat 1263920, Int.ofNat 2744893,
    Int.negSucc 3290539, Int.ofNat 903013, Int.ofNat 1577028, Int.negSucc 1843460, Int.ofNat 310482, Int.ofNat 941073, Int.negSucc 802916, Int.negSucc 14878,
    Int.ofNat 432813, Int.negSucc 250972, Int.negSucc 52514, Int.ofNat 141463, Int.negSucc 54662, Int.negSucc 27674, Int.ofNat 35166, Int.negSucc 7042,
    Int.negSucc 10396, Int.ofNat 9243, Int.negSucc 2035, Int.negSucc 2122, Int.ofNat 2445, Int.negSucc 1304, Int.ofNat 334, Int.ofNat 102,
    Int.negSucc 191, Int.ofNat 148, Int.negSucc 87, Int.ofNat 43, Int.negSucc 18, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 487603424682, Int.negSucc 851702021411, Int.ofNat 533212406379, Int.negSucc 150132404307, Int.negSucc 151698876671, Int.ofNat 277267211730, Int.negSucc 218207167589, Int.ofNat 43352085493,
    Int.ofNat 145397730231, Int.negSucc 264624962000, Int.ofNat 281637411916, Int.negSucc 215619079741, Int.ofNat 114420651634, Int.negSucc 24688279361, Int.negSucc 28119216849, Int.ofNat 43067786784,
    Int.negSucc 34394147195, Int.ofNat 18718475146, Int.negSucc 6586225475, Int.ofNat 827008796, Int.ofNat 470503984, Int.negSucc 153447742, Int.negSucc 128735498, Int.ofNat 75529747,
    Int.ofNat 48994116, Int.negSucc 62717378, Int.ofNat 2725541, Int.ofNat 34839598, Int.negSucc 24890041, Int.ofNat 3258138, Int.ofNat 2371773, Int.ofNat 359263,
    Int.ofNat 4295703, Int.negSucc 14136451, Int.ofNat 14236409, Int.ofNat 160621, Int.negSucc 15613517, Int.ofNat 16769895, Int.negSucc 3024275, Int.negSucc 11561618,
    Int.ofNat 13514310, Int.negSucc 3470434, Int.negSucc 7238497, Int.ofNat 9177557, Int.negSucc 2624908, Int.negSucc 4414073, Int.ofNat 5496479, Int.negSucc 1555066,
    Int.negSucc 2487429, Int.ofNat 3149103, Int.negSucc 784117, Int.negSucc 1541918, Int.ofNat 1623316, Int.negSucc 141995, Int.negSucc 863880, Int.ofNat 613719,
    Int.ofNat 92514, Int.negSucc 359199, Int.ofNat 157535, Int.ofNat 83975, Int.negSucc 119351, Int.ofNat 28344, Int.ofNat 37547, Int.negSucc 36004,
    Int.ofNat 7960, Int.ofNat 8686, Int.negSucc 9037, Int.ofNat 3665, Int.negSucc 11, Int.negSucc 931, Int.ofNat 662, Int.negSucc 287,
    Int.ofNat 98, Int.negSucc 36, Int.ofNat 19, Int.negSucc 11, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc6_p6 : List (List Int) := [
  [
    Int.ofNat 234988712669, Int.negSucc 402087273061, Int.ofNat 219053876668, Int.ofNat 23590092006, Int.negSucc 252945762101, Int.ofNat 402508296399, Int.negSucc 434349276513, Int.ofNat 351182606323,
    Int.negSucc 192893825367, Int.ofNat 18678516683, Int.ofNat 117159031554, Int.negSucc 184606032194, Int.ofNat 184280224546, Int.negSucc 139710435700, Int.ofNat 81728331708, Int.negSucc 34027033521,
    Int.ofNat 6378914818, Int.ofNat 3570148198, Int.negSucc 3731657723, Int.ofNat 1296288088, Int.ofNat 179036064, Int.negSucc 314751771, Int.negSucc 7902451, Int.ofNat 140880621,
    Int.negSucc 42904984, Int.negSucc 62590359, Int.ofNat 58593455, Int.ofNat 1191514, Int.negSucc 30251352, Int.ofNat 14524673, Int.ofNat 4703362, Int.negSucc 1478203,
    Int.negSucc 10321531, Int.ofNat 7563980, Int.ofNat 9152901, Int.negSucc 18913440, Int.ofNat 9399504, Int.ofNat 9147991, Int.negSucc 17470701, Int.ofNat 8463378,
    Int.ofNat 6622713, Int.negSucc 12572456, Int.ofNat 6017398, Int.ofNat 4359510, Int.negSucc 8162141, Int.ofNat 3515048, Int.ofNat 2868626, Int.negSucc 4785293,
    Int.ofNat 1919067, Int.ofNat 1795540, Int.negSucc 2720710, Int.ofNat 813381, Int.ofNat 1205162, Int.negSucc 1311149, Int.ofNat 116542, Int.ofNat 675188,
    Int.negSucc 461340, Int.negSucc 85380, Int.ofNat 288687, Int.negSucc 128401, Int.negSucc 61747, Int.ofNat 96948, Int.negSucc 33857, Int.negSucc 17413,
    Int.ofNat 22970, Int.negSucc 7963, Int.negSucc 2265, Int.ofNat 3276, Int.negSucc 910, Int.negSucc 539, Int.ofNat 589, Int.negSucc 174,
    Int.negSucc 97, Int.ofNat 150, Int.negSucc 105, Int.ofNat 52, Int.negSucc 20, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 683781147018, Int.ofNat 1191566114855, Int.negSucc 745590358554, Int.ofNat 231691059070, Int.ofNat 134091731105, Int.negSucc 228643375317, Int.ofNat 71118284766, Int.ofNat 206332882702,
    Int.negSucc 441072336017, Int.ofNat 523944171768, Int.negSucc 440135066933, Int.ofNat 254046793532, Int.negSucc 58568655614, Int.negSucc 76083622098, Int.ofNat 127372232583, Int.negSucc 114193626345,
    Int.ofNat 72755631843, Int.negSucc 33309777790, Int.ofNat 9446637755, Int.negSucc 366332916, Int.negSucc 807673434, Int.ofNat 8775007, Int.ofNat 283379523, Int.negSucc 51012335,
    Int.negSucc 128517786, Int.ofNat 73849416, Int.ofNat 40819498, Int.negSucc 61687529, Int.ofNat 9336266, Int.ofNat 25484187, Int.negSucc 12924583, Int.negSucc 9186984,
    Int.ofNat 6842428, Int.ofNat 10671162, Int.negSucc 14951835, Int.negSucc 634286, Int.ofNat 16415571, Int.negSucc 14319899, Int.negSucc 2037605, Int.ofNat 14115194,
    Int.negSucc 10641899, Int.negSucc 1857015, Int.ofNat 9745392, Int.negSucc 6755561, Int.negSucc 1659428, Int.ofNat 6117350, Int.negSucc 3672989, Int.negSucc 1316915,
    Int.ofNat 3576158, Int.negSucc 1892758, Int.negSucc 1002288, Int.ofNat 2001007, Int.negSucc 731019, Int.negSucc 765713, Int.ofNat 920336, Int.negSucc 122664,
    Int.negSucc 431847, Int.ofNat 327597, Int.ofNat 22063, Int.negSucc 172344, Int.ofNat 93470, Int.ofNat 17668, Int.negSucc 45777, Int.ofNat 17428,
    Int.ofNat 7001, Int.negSucc 8560, Int.ofNat 680, Int.ofNat 3518, Int.negSucc 2553, Int.ofNat 260, Int.ofNat 887, Int.negSucc 844,
    Int.ofNat 406, Int.negSucc 79, Int.negSucc 48, Int.ofNat 59, Int.negSucc 37, Int.ofNat 17, Int.negSucc 6, Int.ofNat 2
],
  [
    Int.negSucc 762708194355, Int.ofNat 1323271557248, Int.negSucc 796477909416, Int.ofNat 147213163542, Int.ofNat 391088593047, Int.negSucc 653353696190, Int.ofNat 602916375204, Int.negSucc 327672055125,
    Int.negSucc 17783198393, Int.ofNat 288848024879, Int.negSucc 407515449165, Int.ofNat 376799375711, Int.negSucc 256049603641, Int.ofNat 118655501690, Int.negSucc 16828674163, Int.negSucc 32197938766,
    Int.ofNat 39193623222, Int.negSucc 26018283579, Int.ofNat 10844632812, Int.negSucc 1927270549, Int.negSucc 730194803, Int.ofNat 421465400, Int.ofNat 175518346, Int.negSucc 214836547,
    Int.negSucc 12649168, Int.ofNat 115925940, Int.negSucc 46867255, Int.negSucc 39033822, Int.ofNat 43838515, Int.negSucc 534573, Int.negSucc 20891070, Int.ofNat 5076105,
    Int.ofNat 13923437, Int.negSucc 9195843, Int.negSucc 9479560, Int.ofNat 16576952, Int.negSucc 4623443, Int.negSucc 11182129, Int.ofNat 13698495, Int.negSucc 2488969,
    Int.negSucc 8717825, Int.ofNat 9239038, Int.negSucc 1157750, Int.negSucc 5888833, Int.ofNat 5541087, Int.negSucc 174473, Int.negSucc 3673407, Int.ofNat 2981302,
    Int.ofNat 180628, Int.negSucc 2194354, Int.ofNat 1518398, Int.ofNat 382267, Int.negSucc 1249288, Int.ofNat 588534, Int.ofNat 368329, Int.negSucc 564202,
    Int.ofNat 154595, Int.ofNat 194702, Int.negSucc 191850, Int.ofNat 20831, Int.ofNat 71925, Int.negSucc 43946, Int.negSucc 10907, Int.ofNat 25239,
    Int.negSucc 7178, Int.negSucc 9471, Int.ofNat 10769, Int.negSucc 3663, Int.negSucc 2072, Int.ofNat 3380, Int.negSucc 2114, Int.ofNat 611,
    Int.ofNat 178, Int.negSucc 352, Int.ofNat 262, Int.negSucc 140, Int.ofNat 61, Int.negSucc 22, Int.ofNat 7, Int.negSucc 2
],
  [
    Int.ofNat 158031787652, Int.negSucc 274667664298, Int.ofNat 177463131780, Int.negSucc 87895316326, Int.ofNat 64999721459, Int.negSucc 126015062085, Int.ofNat 236200351944, Int.negSucc 330890724201,
    Int.ofNat 354032494989, Int.negSucc 288511468614, Int.ofNat 161304777233, Int.negSucc 23913253370, Int.negSucc 76843685184, Int.ofNat 119670143288, Int.negSucc 111810426674, Int.ofNat 77153383427,
    Int.negSucc 39982844080, Int.ofNat 14294572740, Int.negSucc 2296669569, Int.negSucc 699436014, Int.ofNat 315193863, Int.ofNat 208420202, Int.negSucc 156787649, Int.negSucc 60769189,
    Int.ofNat 102927792, Int.negSucc 7748408, Int.negSucc 55687272, Int.ofNat 32338531, Int.ofNat 14391918, Int.negSucc 23325373, Int.ofNat 1328120, Int.ofNat 12326653,
    Int.negSucc 2837819, Int.negSucc 11208838, Int.ofNat 9651968, Int.ofNat 4265882, Int.negSucc 12910366, Int.ofNat 7261959, Int.ofNat 4828287, Int.negSucc 9976964,
    Int.ofNat 4559994, Int.ofNat 3702913, Int.negSucc 6383934, Int.ofNat 2398602, Int.ofNat 2667893, Int.negSucc 3631322, Int.ofNat 935336, Int.ofNat 1737673,
    Int.negSucc 1954360, Int.ofNat 256029, Int.ofNat 1136096, Int.negSucc 963890, Int.negSucc 82586, Int.ofNat 644447, Int.negSucc 356409, Int.negSucc 126391,
    Int.ofNat 254669, Int.negSucc 79859, Int.negSucc 81374, Int.ofNat 79734, Int.ofNat 5275, Int.negSucc 51538, Int.ofNat 31207, Int.ofNat 8225,
    Int.negSucc 24566, Int.ofNat 16002, Int.negSucc 1587, Int.negSucc 5673, Int.ofNat 5376, Int.negSucc 2405, Int.ofNat 199, Int.ofNat 565,
    Int.negSucc 514, Int.ofNat 271, Int.negSucc 99, Int.ofNat 22, Int.negSucc 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 532139670824, Int.negSucc 921640796392, Int.ofNat 555144562603, Int.negSucc 118254282529, Int.negSucc 218748545604, Int.ofNat 347347804649, Int.negSucc 262155703473, Int.ofNat 47871075640,
    Int.ofNat 174507235404, Int.negSucc 308892638188, Int.ofNat 320924202966, Int.negSucc 237240038694, Int.ofNat 116390590730, Int.negSucc 13137093717, Int.negSucc 44340946780, Int.ofNat 57068661680,
    Int.negSucc 43223180749, Int.ofNat 22752946665, Int.negSucc 7710359906, Int.ofNat 828870571, Int.ofNat 604709570, Int.negSucc 159226398, Int.negSucc 185169020, Int.ofNat 105577477,
    Int.ofNat 56275656, Int.negSucc 76412033, Int.ofNat 3974801, Int.ofNat 38957321, Int.negSucc 20460266, Int.negSucc 10929648, Int.ofNat 14328540, Int.ofNat 2514654,
    Int.negSucc 11400164, Int.ofNat 2729847, Int.ofNat 9218912, Int.negSucc 9470874, Int.negSucc 456926, Int.ofNat 8348847, Int.negSucc 6550869, Int.negSucc 1026621,
    Int.ofNat 5616887, Int.negSucc 3786861, Int.negSucc 938382, Int.ofNat 3326272, Int.negSucc 1821725, Int.negSucc 830873, Int.ofNat 1753797, Int.negSucc 714818,
    Int.negSucc 656191, Int.ofNat 938264, Int.negSucc 217509, Int.negSucc 468131, Int.ofNat 435448, Int.ofNat 6476, Int.negSucc 230116, Int.ofNat 118960,
    Int.ofNat 54739, Int.negSucc 92246, Int.ofNat 17728, Int.ofNat 53362, Int.negSucc 56195, Int.ofNat 11164, Int.ofNat 27295, Int.negSucc 31516,
    Int.ofNat 13249, Int.ofNat 3913, Int.negSucc 9250, Int.ofNat 6219, Int.negSucc 1786, Int.negSucc 583, Int.ofNat 987, Int.negSucc 609,
    Int.ofNat 227, Int.negSucc 38, Int.negSucc 14, Int.ofNat 15, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 329673075850, Int.negSucc 573842774476, Int.ofNat 349099779557, Int.negSucc 66490292224, Int.negSucc 177931948088, Int.ofNat 312465448413, Int.negSucc 314923399589, Int.ofNat 213974036606,
    Int.negSucc 69034500071, Int.negSucc 59084885278, Int.ofNat 132095848096, Int.negSucc 143182575195, Int.ofNat 110432326950, Int.negSucc 61651920782, Int.ofNat 19834041337, Int.ofNat 4318616470,
    Int.negSucc 11731941145, Int.ofNat 9402566380, Int.negSucc 4479534861, Int.ofNat 1002756158, Int.ofNat 255646016, Int.negSucc 227745962, Int.negSucc 40979125, Int.ofNat 105642373,
    Int.negSucc 20015029, Int.negSucc 44888398, Int.ofNat 32559155, Int.ofNat 6698630, Int.negSucc 19557732, Int.ofNat 4600415, Int.ofNat 9282409, Int.negSucc 6148827,
    Int.negSucc 5109847, Int.ofNat 8953220, Int.negSucc 2221058, Int.negSucc 5809660, Int.ofNat 6726464, Int.negSucc 1260459, Int.negSucc 3844337, Int.ofNat 3955303,
    Int.negSucc 566661, Int.negSucc 2077811, Int.ofNat 1903387, Int.negSucc 44044, Int.negSucc 1100636, Int.ofNat 679370, Int.ofNat 239846, Int.negSucc 582497,
    Int.ofNat 209120, Int.ofNat 273681, Int.negSucc 319556, Int.ofNat 4029, Int.ofNat 207636, Int.negSucc 103841, Int.negSucc 73999, Int.ofNat 106629,
    Int.negSucc 29084, Int.negSucc 43507, Int.ofNat 62808, Int.negSucc 36064, Int.negSucc 6741, Int.ofNat 31612, Int.negSucc 26114, Int.ofNat 6071,
    Int.ofNat 7407, Int.negSucc 8342, Int.ofNat 3443, Int.ofNat 260, Int.negSucc 1073, Int.ofNat 501, Int.ofNat 25, Int.negSucc 149,
    Int.ofNat 67, Int.ofNat 15, Int.negSucc 43, Int.ofNat 35, Int.negSucc 20, Int.ofNat 9, Int.negSucc 3, Int.ofNat 1
],
  [
    Int.negSucc 24826775312, Int.ofNat 37762963515, Int.negSucc 11706661625, Int.negSucc 6253162948, Int.negSucc 3509260445, Int.ofNat 44278913900, Int.negSucc 99867990706, Int.ofNat 143776499497,
    Int.negSucc 154351711708, Int.ofNat 126312305141, Int.negSucc 72157332234, Int.ofNat 13864711595, Int.ofNat 29008627339, Int.negSucc 47660943387, Int.ofNat 45112518281, Int.negSucc 31252742581,
    Int.ofNat 16155014714, Int.negSucc 5673760878, Int.ofNat 796249090, Int.ofNat 372854508, Int.negSucc 154565606, Int.negSucc 96423538, Int.ofNat 79773231, Int.ofNat 22360550,
    Int.negSucc 50318431, Int.ofNat 11018259, Int.ofNat 21458213, Int.negSucc 16094506, Int.negSucc 3979242, Int.ofNat 10052115, Int.negSucc 848138, Int.negSucc 7275053,
    Int.ofNat 4741457, Int.ofNat 3121617, Int.negSucc 6417785, Int.ofNat 2773905, Int.ofNat 2422237, Int.negSucc 3877273, Int.ofNat 1447602, Int.ofNat 1228964,
    Int.negSucc 1605999, Int.ofNat 398323, Int.ofNat 564657, Int.negSucc 390282, Int.negSucc 245433, Int.ofNat 316027, Int.ofNat 87596, Int.negSucc 368915,
    Int.ofNat 211344, Int.ofNat 171268, Int.negSucc 315016, Int.ofNat 100511, Int.ofNat 186889, Int.negSucc 207635, Int.ofNat 25170, Int.ofNat 92196,
    Int.negSucc 72985, Int.ofNat 22420, Int.negSucc 1296, Int.negSucc 6727, Int.ofNat 13538, Int.negSucc 12004, Int.ofNat 3929, Int.ofNat 833,
    Int.negSucc 2, Int.negSucc 1475, Int.ofNat 628, Int.ofNat 1171, Int.negSucc 1918, Int.ofNat 1389, Int.negSucc 478, Int.negSucc 117,
    Int.ofNat 291, Int.negSucc 234, Int.ofNat 130, Int.negSucc 56, Int.ofNat 19, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 348246842211, Int.ofNat 605481783362, Int.negSucc 370508627897, Int.ofNat 87023992676, Int.ofNat 138036402654, Int.negSucc 234572485411, Int.ofNat 195462784361, Int.negSucc 69811368659,
    Int.negSucc 68923051225, Int.ofNat 160130237503, Int.negSucc 179323121625, Int.ofNat 139101560285, Int.negSucc 72721021400, Int.ofNat 12934451791, Int.ofNat 22163423568, Int.negSucc 31570352439,
    Int.ofNat 24913771213, Int.negSucc 13580859409, Int.ofNat 4834943916, Int.negSucc 636044293, Int.negSucc 347470195, Int.ofNat 127285281, Int.ofNat 96643282, Int.negSucc 74052190,
    Int.negSucc 20176329, Int.ofNat 44471263, Int.negSucc 9773826, Int.negSucc 17519238, Int.ofNat 11968584, Int.ofNat 4963939, Int.negSucc 9134814, Int.ofNat 502669,
    Int.ofNat 6874490, Int.negSucc 5130672, Int.negSucc 1225727, Int.ofNat 4386821, Int.negSucc 2520016, Int.negSucc 675614, Int.ofNat 1628059, Int.negSucc 479532,
    Int.negSucc 462525, Int.ofNat 164182, Int.ofNat 525689, Int.negSucc 498425, Int.negSucc 262112, Int.ofNat 747534, Int.negSucc 403100, Int.negSucc 297577,
    Int.ofNat 602251, Int.negSucc 279302, Int.negSucc 232198, Int.ofNat 417904, Int.negSucc 160418, Int.negSucc 149908, Int.ofNat 177867, Int.negSucc 30941,
    Int.negSucc 41674, Int.ofNat 9148, Int.ofNat 20694, Int.negSucc 8273, Int.negSucc 11497, Int.ofNat 16038, Int.negSucc 11965, Int.ofNat 6809,
    Int.negSucc 901, Int.negSucc 4599, Int.ofNat 6653, Int.negSucc 4759, Int.ofNat 1444, Int.ofNat 799, Int.negSucc 1364, Int.ofNat 965,
    Int.negSucc 415, Int.ofNat 77, Int.ofNat 43, Int.negSucc 54, Int.ofNat 33, Int.negSucc 15, Int.ofNat 6, Int.negSucc 2
]
]

private def st_HH_ccc6_p7 : List (List Int) := [
  [
    Int.negSucc 53516707427, Int.ofNat 94427768434, Int.negSucc 58926167473, Int.ofNat 7583244386, Int.ofNat 48127228313, Int.negSucc 94297249440, Int.ofNat 118601221760, Int.negSucc 114964556710,
    Int.ofNat 86364869338, Int.negSucc 43826243134, Int.ofNat 1763374113, Int.ofNat 27985840493, Int.negSucc 40358503036, Int.ofNat 37600702699, Int.negSucc 26460829764, Int.ofNat 14111422043,
    Int.negSucc 5114004702, Int.ofNat 610203058, Int.ofNat 607143714, Int.negSucc 385915592, Int.ofNat 9657605, Int.ofNat 94915487, Int.negSucc 25101589, Int.negSucc 35078603,
    Int.ofNat 26953234, Int.ofNat 5686706, Int.negSucc 16657026, Int.ofNat 4776604, Int.ofNat 6709391, Int.negSucc 5151865, Int.negSucc 2545808, Int.ofNat 5296201,
    Int.negSucc 1266402, Int.negSucc 3345760, Int.ofNat 3567686, Int.negSucc 586319, Int.negSucc 1625211, Int.ofNat 1354278, Int.negSucc 45910, Int.negSucc 322946,
    Int.negSucc 291241, Int.ofNat 570725, Int.ofNat 11324, Int.negSucc 799032, Int.ofNat 798734, Int.ofNat 52872, Int.negSucc 766053, Int.ofNat 670108,
    Int.ofNat 10422, Int.negSucc 552703, Int.ofNat 482878, Int.ofNat 21, Int.negSucc 321356, Int.ofNat 210345, Int.ofNat 45637, Int.negSucc 109058,
    Int.ofNat 8966, Int.ofNat 56613, Int.negSucc 31093, Int.negSucc 14751, Int.ofNat 31837, Int.negSucc 25778, Int.ofNat 12094, Int.ofNat 2331,
    Int.negSucc 12099, Int.ofNat 13063, Int.negSucc 7141, Int.ofNat 344, Int.ofNat 3131, Int.negSucc 3166, Int.ofNat 1732, Int.negSucc 455,
    Int.negSucc 155, Int.ofNat 275, Int.negSucc 200, Int.ofNat 106, Int.negSucc 45, Int.ofNat 16, Int.negSucc 5, Int.ofNat 1
],
  [
    Int.ofNat 105984415064, Int.negSucc 183139978907, Int.ofNat 108951933506, Int.negSucc 20226196698, Int.negSucc 48586292935, Int.ofNat 75116721701, Int.negSucc 57606728296, Int.ofNat 12703568920,
    Int.ofNat 35023063645, Int.negSucc 65404191794, Int.ofNat 70461412935, Int.negSucc 54785446093, Int.ofNat 30027046574, Int.negSucc 7689012337, Int.negSucc 5789851114, Int.ofNat 9961542352,
    Int.negSucc 8181291122, Int.ofNat 4506876132, Int.negSucc 1585199625, Int.ofNat 183166170, Int.ofNat 126704900, Int.negSucc 36837634, Int.negSucc 39667193, Int.ofNat 25174970,
    Int.ofNat 10829972, Int.negSucc 17506746, Int.ofNat 2626756, Int.ofNat 7344986, Int.negSucc 3934331, Int.negSucc 2886992, Int.ofNat 3597069, Int.ofNat 721400,
    Int.negSucc 3677888, Int.ofNat 2329019, Int.ofNat 718185, Int.negSucc 1990431, Int.ofNat 1091340, Int.ofNat 94164, Int.negSucc 179611, Int.negSucc 293882,
    Int.ofNat 177631, Int.ofNat 525865, Int.negSucc 921861, Int.ofNat 405953, Int.ofNat 570781, Int.negSucc 953774, Int.ofNat 428454, Int.ofNat 400143,
    Int.negSucc 738489, Int.ofNat 362145, Int.ofNat 215190, Int.negSucc 424382, Int.ofNat 164221, Int.ofNat 142316, Int.negSucc 153393, Int.negSucc 15879,
    Int.ofNat 99175, Int.negSucc 47465, Int.negSucc 25005, Int.ofNat 48474, Int.negSucc 36022, Int.ofNat 14248, Int.ofNat 5815, Int.negSucc 17754,
    Int.ofNat 17367, Int.negSucc 8321, Int.negSucc 869, Int.ofNat 4887, Int.negSucc 4226, Int.ofNat 1954, Int.negSucc 253, Int.negSucc 400,
    Int.ofNat 415, Int.negSucc 245, Int.ofNat 105, Int.negSucc 34, Int.ofNat 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 11925254371, Int.ofNat 21861632623, Int.negSucc 17430779984, Int.ofNat 14091837412, Int.negSucc 14896418175, Int.ofNat 20223518052, Int.negSucc 27348617648, Int.ofNat 32021413528,
    Int.negSucc 30972478864, Int.ofNat 23738952671, Int.negSucc 12762027040, Int.ofNat 1882969272, Int.ofNat 5686832337, Int.negSucc 8707106618, Int.ofNat 7972155636, Int.negSucc 5366234477,
    Int.ofNat 2682239100, Int.negSucc 894048325, Int.ofNat 104612747, Int.ofNat 61494210, Int.negSucc 16481997, Int.negSucc 19083214, Int.ofNat 9651552, Int.ofNat 7499049,
    Int.negSucc 8471430, Int.negSucc 242429, Int.ofNat 4799135, Int.negSucc 2233237, Int.negSucc 1333969, Int.ofNat 1246057, Int.ofNat 1020297, Int.negSucc 1890236,
    Int.ofNat 387961, Int.ofNat 1443699, Int.negSucc 1700242, Int.ofNat 633500, Int.ofNat 328349, Int.negSucc 452197, Int.ofNat 219295, Int.negSucc 298220,
    Int.ofNat 567879, Int.negSucc 423588, Int.negSucc 224345, Int.ofNat 830366, Int.negSucc 729176, Int.negSucc 21506, Int.ofNat 683797, Int.negSucc 688761,
    Int.ofNat 127333, Int.ofNat 393564, Int.negSucc 436447, Int.ofNat 75292, Int.ofNat 222112, Int.negSucc 170332, Int.negSucc 48551, Int.ofNat 137117,
    Int.negSucc 59868, Int.negSucc 36323, Int.ofNat 65566, Int.negSucc 46867, Int.ofNat 16792, Int.ofNat 9416, Int.negSucc 24063, Int.ofNat 22520,
    Int.negSucc 10010, Int.negSucc 2140, Int.ofNat 7033, Int.negSucc 5638, Int.ofNat 2313, Int.negSucc 22, Int.negSucc 726, Int.ofNat 615,
    Int.negSucc 314, Int.ofNat 107, Int.negSucc 18, Int.negSucc 5, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 5026118138, Int.negSucc 9900424915, Int.ofNat 9526394160, Int.negSucc 9073295667, Int.ofNat 8539698243, Int.negSucc 7675981356, Int.ofNat 6115108248, Int.negSucc 3672472136,
    Int.ofNat 591579544, Int.ofNat 2467316221, Int.negSucc 4718650401, Int.ofNat 5642387372, Int.negSucc 5227171533, Int.ofNat 3926587592, Int.negSucc 2385099027, Int.ofNat 1123067043,
    Int.negSucc 361215565, Int.ofNat 42251762, Int.ofNat 22831512, Int.negSucc 6116166, Int.negSucc 6425082, Int.ofNat 2481708, Int.ofNat 3336951, Int.negSucc 2643461,
    Int.negSucc 1199492, Int.ofNat 2714164, Int.negSucc 1291916, Int.negSucc 290073, Int.ofNat 253463, Int.ofNat 472652, Int.negSucc 396059, Int.negSucc 569602,
    Int.ofNat 1306513, Int.negSucc 1014232, Int.ofNat 107194, Int.ofNat 561075, Int.negSucc 655611, Int.ofNat 454062, Int.negSucc 326283, Int.ofNat 191126,
    Int.ofNat 166522, Int.negSucc 595664, Int.ofNat 719185, Int.negSucc 282803, Int.negSucc 420023, Int.ofNat 752661, Int.negSucc 479763, Int.negSucc 123860,
    Int.ofNat 501392, Int.negSucc 357729, Int.negSucc 38852, Int.ofNat 271165, Int.negSucc 153726, Int.negSucc 88300, Int.ofNat 166033, Int.negSucc 64799,
    Int.negSucc 49618, Int.ofNat 82584, Int.negSucc 57424, Int.ofNat 18848, Int.ofNat 13632, Int.negSucc 30941, Int.ofNat 28134, Int.negSucc 11936,
    Int.negSucc 3502, Int.ofNat 9489, Int.negSucc 7345, Int.ofNat 2803, Int.ofNat 227, Int.negSucc 1125, Int.ofNat 874, Int.negSucc 410,
    Int.ofNat 113, Int.ofNat 1, Int.negSucc 23, Int.ofNat 16, Int.negSucc 7, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 453104523, Int.negSucc 964319516, Int.ofNat 1133351298, Int.negSucc 1402298732, Int.ofNat 1760788112, Int.negSucc 2192430160, Int.ofNat 2653515591, Int.negSucc 3056080448,
    Int.ofNat 3280022438, Int.negSucc 3220204877, Int.ofNat 2844425619, Int.negSucc 2222959257, Int.ofNat 1505561832, Int.negSucc 856533001, Int.ofNat 386831433, Int.negSucc 121452279,
    Int.ofNat 14554374, Int.ofNat 6803877, Int.negSucc 1570991, Int.negSucc 2257131, Int.ofNat 970944, Int.ofNat 684929, Int.negSucc 294515, Int.negSucc 870142,
    Int.ofNat 1012183, Int.negSucc 198890, Int.negSucc 515073, Int.ofNat 533064, Int.negSucc 277208, Int.ofNat 285318, Int.negSucc 480584, Int.ofNat 459598,
    Int.negSucc 4834, Int.negSucc 524356, Int.ofNat 734702, Int.negSucc 532299, Int.ofNat 154524, Int.ofNat 148999, Int.negSucc 360340, Int.ofNat 505718,
    Int.negSucc 513674, Int.ofNat 247162, Int.ofNat 225542, Int.negSucc 615932, Int.ofNat 577662, Int.negSucc 143224, Int.negSucc 335877, Int.ofNat 477687,
    Int.negSucc 203319, Int.negSucc 149489, Int.ofNat 278734, Int.negSucc 104821, Int.negSucc 131191, Int.ofNat 182104, Int.negSucc 59587, Int.negSucc 65674,
    Int.ofNat 98950, Int.negSucc 66631, Int.ofNat 19368, Int.ofNat 19084, Int.negSucc 38338, Int.ofNat 33735, Int.negSucc 13689, Int.negSucc 5064,
    Int.ofNat 12172, Int.negSucc 9245, Int.ofNat 3382, Int.ofNat 494, Int.negSucc 1588, Int.ofNat 1188, Int.negSucc 532, Int.ofNat 125,
    Int.ofNat 25, Int.negSucc 45, Int.ofNat 29, Int.negSucc 13, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1009207193, Int.ofNat 2015703164, Int.negSucc 2005637248, Int.ofNat 1982823134, Int.negSucc 1938778623, Int.ofNat 1862408605, Int.negSucc 1741010036, Int.ofNat 1564041889,
    Int.negSucc 1329435817, Int.ofNat 1050041016, Int.negSucc 754622192, Int.ofNat 480882046, Int.negSucc 262133479, Int.ofNat 115171417, Int.negSucc 35830310, Int.ofNat 4753312,
    Int.ofNat 1374541, Int.ofNat 50033, Int.negSucc 1065520, Int.ofNat 644033, Int.negSucc 128329, Int.ofNat 120810, Int.negSucc 252219, Int.ofNat 41439,
    Int.ofNat 391200, Int.negSucc 670028, Int.ofNat 638004, Int.negSucc 435325, Int.ofNat 271417, Int.negSucc 108623, Int.negSucc 130697, Int.ofNat 429381,
    Int.negSucc 607848, Int.ofNat 496241, Int.negSucc 163217, Int.negSucc 217575, Int.ofNat 466384, Int.negSucc 517935, Int.ofNat 411642, Int.negSucc 145630,
    Int.negSucc 212919, Int.ofNat 508947, Int.negSucc 567394, Int.ofNat 289832, Int.ofNat 153239, Int.negSucc 430583, Int.ofNat 373840, Int.negSucc 50822,
    Int.negSucc 236566, Int.ofNat 240704, Int.negSucc 31985, Int.negSucc 170500, Int.ofNat 182266, Int.negSucc 42717, Int.negSucc 84816, Int.ofNat 113803,
    Int.negSucc 73135, Int.ofNat 17203, Int.ofNat 26329, Int.negSucc 46111, Int.ofNat 38764, Int.negSucc 14775, Int.negSucc 6989, Int.ofNat 14987,
    Int.negSucc 11196, Int.ofNat 3972, Int.ofNat 787, Int.negSucc 2100, Int.ofNat 1545, Int.negSucc 678, Int.ofNat 142, Int.ofNat 51,
    Int.negSucc 72, Int.ofNat 45, Int.negSucc 21, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 418193964, Int.negSucc 827184174, Int.ofNat 799607985, Int.negSucc 753791644, Int.ofNat 690310347, Int.negSucc 610537395, Int.ofNat 517265861, Int.negSucc 415219104,
    Int.ofNat 311328885, Int.negSucc 214054792, Int.ofNat 131685860, Int.negSucc 69969135, Int.ofNat 30280555, Int.negSucc 9444463, Int.ofNat 1365621, Int.ofNat 285431,
    Int.negSucc 36399, Int.negSucc 131618, Int.negSucc 57576, Int.ofNat 241053, Int.negSucc 284981, Int.ofNat 271044, Int.negSucc 300768, Int.ofNat 342651,
    Int.negSucc 272625, Int.ofNat 115029, Int.ofNat 96082, Int.negSucc 231921, Int.ofNat 317305, Int.negSucc 341666, Int.ofNat 296090, Int.negSucc 160558,
    Int.negSucc 92748, Int.ofNat 335386, Int.negSucc 486430, Int.ofNat 453987, Int.negSucc 258934, Int.negSucc 7173, Int.ofNat 280036, Int.negSucc 455422,
    Int.ofNat 459476, Int.negSucc 272657, Int.negSucc 44552, Int.ofNat 319127, Int.negSucc 354010, Int.ofNat 176000, Int.ofNat 104778, Int.negSucc 250160,
    Int.ofNat 144303, Int.ofNat 50878, Int.negSucc 197839, Int.ofNat 164404, Int.negSucc 14135, Int.negSucc 106449, Int.ofNat 125725, Int.negSucc 75280,
    Int.ofNat 11260, Int.ofNat 35641, Int.negSucc 53892, Int.ofNat 42581, Int.negSucc 14692, Int.negSucc 9433, Int.ofNat 17824, Int.negSucc 13027,
    Int.ofNat 4475, Int.ofNat 1128, Int.negSucc 2645, Int.ofNat 1927, Int.negSucc 837, Int.ofNat 162, Int.ofNat 80, Int.negSucc 103,
    Int.ofNat 64, Int.negSucc 30, Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 107658920, Int.ofNat 211541049, Int.negSucc 200464657, Int.ofNat 182793139, Int.negSucc 159742294, Int.ofNat 132953474, Int.negSucc 104490875, Int.ofNat 76608760,
    Int.negSucc 51553706, Int.ofNat 31094964, Int.negSucc 16228286, Int.ofNat 6859017, Int.negSucc 1999764, Int.ofNat 94524, Int.ofNat 327449, Int.negSucc 309373,
    Int.ofNat 289548, Int.negSucc 325072, Int.ofNat 339292, Int.negSucc 286973, Int.ofNat 206271, Int.negSucc 103345, Int.negSucc 2112, Int.ofNat 135861,
    Int.negSucc 264884, Int.ofNat 350894, Int.negSucc 368423, Int.ofNat 293997, Int.negSucc 170892, Int.negSucc 9289, Int.ofNat 194627, Int.negSucc 352192,
    Int.ofNat 426418, Int.negSucc 355126, Int.ofNat 176290, Int.ofNat 76691, Int.negSucc 295819, Int.ofNat 403719, Int.negSucc 376924, Int.ofNat 197644,
    Int.ofNat 49646, Int.negSucc 259177, Int.ofNat 331071, Int.negSucc 207722, Int.negSucc 29097, Int.ofNat 201877, Int.negSucc 219513, Int.ofNat 58532,
    Int.ofNat 142941, Int.negSucc 204833, Int.ofNat 127860, Int.ofNat 24342, Int.negSucc 128577, Int.ofNat 132600, Int.negSucc 71294, Int.ofNat 791,
    Int.ofNat 46788, Int.negSucc 60991, Int.ofNat 44503, Int.negSucc 13021, Int.negSucc 12479, Int.ofNat 20543, Int.negSucc 14553, Int.ofNat 4780,
    Int.ofNat 1539, Int.negSucc 3203, Int.ofNat 2312, Int.negSucc 998, Int.ofNat 182, Int.ofNat 112, Int.negSucc 137, Int.ofNat 86,
    Int.negSucc 40, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_ccc6_p8 : List (List Int) := [
  [
    Int.ofNat 20214270, Int.negSucc 39483436, Int.ofNat 36721717, Int.negSucc 32453529, Int.ofNat 27097034, Int.negSucc 21224148, Int.ofNat 15397044, Int.negSucc 10172251,
    Int.ofNat 5931560, Int.negSucc 2887269, Int.ofNat 996281, Int.negSucc 45568, Int.negSucc 285177, Int.ofNat 303406, Int.negSucc 207499, Int.ofNat 109037,
    Int.ofNat 75, Int.negSucc 97655, Int.ofNat 215957, Int.negSucc 301792, Int.ofNat 374836, Int.negSucc 393231, Int.ofNat 376531, Int.negSucc 306464,
    Int.ofNat 183330, Int.negSucc 31378, Int.negSucc 146996, Int.ofNat 286172, Int.negSucc 386981, Int.ofNat 398545, Int.negSucc 327035, Int.ofNat 175157,
    Int.ofNat 34722, Int.negSucc 232634, Int.ofNat 369317, Int.negSucc 392672, Int.ofNat 287140, Int.negSucc 104420, Int.negSucc 105265, Int.ofNat 258974,
    Int.negSucc 282012, Int.ofNat 193152, Int.negSucc 6781, Int.negSucc 158856, Int.ofNat 194107, Int.negSucc 117228, Int.negSucc 59840, Int.ofNat 186459,
    Int.negSucc 174488, Int.ofNat 74354, Int.ofNat 68599, Int.negSucc 147600, Int.ofNat 131794, Int.negSucc 59742, Int.negSucc 14235, Int.ofNat 58879,
    Int.negSucc 66404, Int.ofNat 43878, Int.negSucc 9520, Int.negSucc 16083, Int.ofNat 22959, Int.negSucc 15592, Int.ofNat 4785, Int.ofNat 2041,
    Int.negSucc 3753, Int.ofNat 2673, Int.negSucc 1145, Int.ofNat 196, Int.ofNat 146, Int.negSucc 172, Int.ofNat 108, Int.negSucc 51,
    Int.ofNat 20, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2834210, Int.ofNat 5498175, Int.negSucc 4989957, Int.ofNat 4235499, Int.negSucc 3315138, Int.ofNat 2369448, Int.negSucc 1487772, Int.ofNat 779589,
    Int.negSucc 268255, Int.negSucc 21780, Int.ofNat 147302, Int.negSucc 143061, Int.ofNat 81226, Int.ofNat 12686, Int.negSucc 108327, Int.ofNat 200493,
    Int.negSucc 287450, Int.ofNat 348762, Int.negSucc 393987, Int.ofNat 384170, Int.negSucc 349840, Int.ofNat 249422, Int.negSucc 131809, Int.negSucc 30091,
    Int.ofNat 180832, Int.negSucc 314260, Int.ofNat 394539, Int.negSucc 392176, Int.ofNat 323151, Int.negSucc 165556, Int.negSucc 13561, Int.ofNat 201826,
    Int.negSucc 324433, Int.ofNat 353704, Int.negSucc 277908, Int.ofNat 118425, Int.ofNat 63257, Int.negSucc 198258, Int.ofNat 238613, Int.negSucc 169474,
    Int.ofNat 17084, Int.ofNat 115991, Int.negSucc 190603, Int.ofNat 132109, Int.ofNat 16027, Int.negSucc 143633, Int.ofNat 211704, Int.negSucc 139195,
    Int.negSucc 2839, Int.ofNat 112104, Int.negSucc 158687, Int.ofNat 120793, Int.negSucc 40146, Int.negSucc 32806, Int.ofNat 70351, Int.negSucc 68944,
    Int.ofNat 40226, Int.negSucc 4208, Int.negSucc 20028, Int.ofNat 24846, Int.negSucc 15982, Int.ofNat 4415, Int.ofNat 2639, Int.negSucc 4270,
    Int.ofNat 2984, Int.negSucc 1264, Int.ofNat 201, Int.ofNat 182, Int.negSucc 208, Int.ofNat 131, Int.negSucc 63, Int.ofNat 25,
    Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 416802, Int.negSucc 806819, Int.ofNat 738204, Int.negSucc 632612, Int.ofNat 514709, Int.negSucc 395198, Int.ofNat 296895, Int.negSucc 221163,
    Int.ofNat 177014, Int.negSucc 152069, Int.ofNat 144084, Int.negSucc 137499, Int.ofNat 129978, Int.negSucc 113547, Int.ofNat 88917, Int.negSucc 55004,
    Int.ofNat 11704, Int.ofNat 38111, Int.negSucc 93427, Int.ofNat 148127, Int.negSucc 195331, Int.ofNat 231089, Int.negSucc 240614, Int.ofNat 229990,
    Int.negSucc 179336, Int.ofNat 110883, Int.negSucc 11334, Int.negSucc 85173, Int.ofNat 173791, Int.negSucc 230733, Int.ofNat 234125, Int.negSucc 197139,
    Int.ofNat 101273, Int.ofNat 354, Int.negSucc 101094, Int.ofNat 153613, Int.negSucc 140638, Int.ofNat 78107, Int.ofNat 25486, Int.negSucc 106607,
    Int.ofNat 136837, Int.negSucc 91052, Int.negSucc 11991, Int.ofNat 127409, Int.negSucc 182379, Int.ofNat 159251, Int.negSucc 57903, Int.negSucc 71436,
    Int.ofNat 144297, Int.negSucc 156898, Int.ofNat 98210, Int.negSucc 13591, Int.negSucc 52735, Int.ofNat 79172, Int.negSucc 67509, Int.ofNat 33398,
    Int.ofNat 2574, Int.negSucc 23934, Int.ofNat 25959, Int.negSucc 15609, Int.ofNat 3639, Int.ofNat 3321, Int.negSucc 4722, Int.ofNat 3218,
    Int.negSucc 1340, Int.ofNat 190, Int.ofNat 221, Int.negSucc 243, Int.ofNat 154, Int.negSucc 74, Int.ofNat 30, Int.negSucc 10,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 183831, Int.ofNat 361547, Int.negSucc 353471, Int.ofNat 334834, Int.negSucc 317441, Int.ofNat 292082, Int.negSucc 270305, Int.ofNat 239869,
    Int.negSucc 211402, Int.ofNat 169823, Int.negSucc 126579, Int.ofNat 66460, Int.negSucc 3639, Int.negSucc 74379, Int.ofNat 151091, Int.negSucc 233800,
    Int.ofNat 306071, Int.negSucc 367246, Int.ofNat 405486, Int.negSucc 411469, Int.ofNat 385459, Int.negSucc 313248, Int.ofNat 214469, Int.negSucc 77406,
    Int.negSucc 58861, Int.ofNat 197361, Int.negSucc 294357, Int.ofNat 346895, Int.negSucc 334759, Int.ofNat 260681, Int.negSucc 148569, Int.ofNat 13670,
    Int.ofNat 91108, Int.negSucc 153096, Int.ofNat 142092, Int.negSucc 76180, Int.negSucc 18634, Int.ofNat 98561, Int.negSucc 122221, Int.ofNat 76040,
    Int.ofNat 28787, Int.negSucc 139636, Int.ofNat 213331, Int.negSucc 195076, Int.ofNat 104847, Int.ofNat 30146, Int.negSucc 142959, Int.ofNat 180331,
    Int.negSucc 150788, Int.ofNat 64826, Int.ofNat 16993, Int.negSucc 70901, Int.ofNat 83256, Int.negSucc 61403, Int.ofNat 23713, Int.ofNat 10178,
    Int.negSucc 27301, Int.ofNat 26070, Int.negSucc 14427, Int.ofNat 2480, Int.ofNat 4048, Int.negSucc 5079, Int.ofNat 3353, Int.negSucc 1361,
    Int.ofNat 162, Int.ofNat 261, Int.negSucc 276, Int.ofNat 174, Int.negSucc 85, Int.ofNat 34, Int.negSucc 12, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 18674, Int.negSucc 37819, Int.ofNat 33212, Int.negSucc 29893, Int.ofNat 21154, Int.negSucc 14374, Int.ofNat 1275, Int.ofNat 9467,
    Int.negSucc 27609, Int.ofNat 43322, Int.negSucc 66351, Int.ofNat 86749, Int.negSucc 111675, Int.ofNat 133275, Int.negSucc 153268, Int.ofNat 168570,
    Int.negSucc 173951, Int.ofNat 172534, Int.negSucc 154797, Int.ofNat 127916, Int.negSucc 87068, Int.ofNat 35549, Int.ofNat 13303, Int.negSucc 72799,
    Int.ofNat 102118, Int.negSucc 141056, Int.ofNat 129358, Int.negSucc 126496, Int.ofNat 84030, Int.negSucc 48275, Int.ofNat 20139, Int.ofNat 10318,
    Int.ofNat 12830, Int.negSucc 15792, Int.ofNat 61723, Int.negSucc 74339, Int.ofNat 64806, Int.negSucc 35325, Int.negSucc 47952, Int.ofNat 113314,
    Int.negSucc 172763, Int.ofNat 182698, Int.negSucc 134426, Int.ofNat 35150, Int.ofNat 51364, Int.negSucc 149361, Int.ofNat 162263, Int.negSucc 114697,
    Int.ofNat 64280, Int.ofNat 47121, Int.negSucc 83866, Int.ofNat 81017, Int.negSucc 50640, Int.ofNat 12009, Int.ofNat 17710, Int.negSucc 29599,
    Int.ofNat 25026, Int.negSucc 12476, Int.ofNat 1020, Int.ofNat 4763, Int.negSucc 5308, Int.ofNat 3374, Int.negSucc 1320, Int.ofNat 113,
    Int.ofNat 301, Int.negSucc 304, Int.ofNat 191, Int.negSucc 94, Int.ofNat 38, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 66161, Int.negSucc 130719, Int.ofNat 129607, Int.negSucc 124511, Int.ofNat 120615, Int.negSucc 110548, Int.ofNat 103067, Int.negSucc 86237,
    Int.ofNat 73919, Int.negSucc 48847, Int.ofNat 30515, Int.ofNat 2913, Int.negSucc 27257, Int.ofNat 66210, Int.negSucc 93647, Int.ofNat 130771,
    Int.negSucc 153809, Int.ofNat 177180, Int.negSucc 183876, Int.ofNat 180531, Int.negSucc 158783, Int.ofNat 123076, Int.negSucc 70129, Int.ofNat 13952,
    Int.ofNat 53036, Int.negSucc 97664, Int.ofNat 141362, Int.negSucc 138977, Int.ofNat 123785, Int.negSucc 69640, Int.negSucc 374, Int.ofNat 59053,
    Int.negSucc 123572, Int.ofNat 120648, Int.negSucc 109626, Int.ofNat 38047, Int.ofNat 41985, Int.negSucc 101818, Int.ofNat 152909, Int.negSucc 126319,
    Int.ofNat 79815, Int.negSucc 1531, Int.negSucc 72278, Int.ofNat 115462, Int.negSucc 109540, Int.ofNat 95409, Int.negSucc 38256, Int.negSucc 17540,
    Int.ofNat 38958, Int.negSucc 88759, Int.ofNat 71888, Int.negSucc 36096, Int.negSucc 426, Int.ofNat 24184, Int.negSucc 30379, Int.ofNat 22788,
    Int.negSucc 9892, Int.negSucc 609, Int.ofNat 5390, Int.negSucc 5382, Int.ofNat 3274, Int.negSucc 1219, Int.ofNat 46, Int.ofNat 341,
    Int.negSucc 327, Int.ofNat 204, Int.negSucc 100, Int.ofNat 41, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 16854, Int.negSucc 31385, Int.ofNat 39816, Int.negSucc 43966, Int.ofNat 58162, Int.negSucc 69155, Int.ofNat 88492, Int.negSucc 106334,
    Int.ofNat 129302, Int.negSucc 152924, Int.ofNat 176322, Int.negSucc 202609, Int.ofNat 220815, Int.negSucc 243741, Int.ofNat 248737, Int.negSucc 259456,
    Int.ofNat 242634, Int.negSucc 231725, Int.ofNat 188286, Int.negSucc 150914, Int.ofNat 86157, Int.negSucc 28825, Int.negSucc 37595, Int.ofNat 93698,
    Int.negSucc 132356, Int.ofNat 158760, Int.negSucc 148268, Int.ofNat 129777, Int.negSucc 79829, Int.ofNat 35376, Int.ofNat 9213, Int.negSucc 32387,
    Int.ofNat 27355, Int.ofNat 710, Int.negSucc 45652, Int.ofNat 90753, Int.negSucc 109653, Int.ofNat 98101, Int.negSucc 49055, Int.negSucc 32943,
    Int.ofNat 99795, Int.negSucc 161170, Int.ofNat 165685, Int.negSucc 124003, Int.ofNat 68269, Int.ofNat 21424, Int.negSucc 71099, Int.ofNat 96018,
    Int.negSucc 97946, Int.ofNat 56638, Int.negSucc 19445, Int.negSucc 12068, Int.ofNat 28706, Int.negSucc 29379, Int.ofNat 19475, Int.negSucc 6892,
    Int.negSucc 2245, Int.ofNat 5856, Int.negSucc 5281, Int.ofNat 3057, Int.negSucc 1062, Int.negSucc 34, Int.ofNat 377, Int.negSucc 344,
    Int.ofNat 212, Int.negSucc 105, Int.ofNat 43, Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 116599, Int.ofNat 228015, Int.negSucc 236302, Int.ofNat 233779, Int.negSucc 244410, Int.ofNat 243013, Int.negSucc 253800, Int.ofNat 250969,
    Int.negSucc 258096, Int.ofNat 250469, Int.negSucc 248670, Int.ofNat 232796, Int.negSucc 216454, Int.ofNat 190286, Int.negSucc 155921, Int.ofNat 120990,
    Int.negSucc 70988, Int.ofNat 34250, Int.ofNat 19891, Int.negSucc 46685, Int.ofNat 85152, Int.negSucc 90820, Int.ofNat 94130, Int.negSucc 77631,
    Int.ofNat 42393, Int.negSucc 19978, Int.negSucc 28759, Int.ofNat 29912, Int.negSucc 47732, Int.ofNat 13303, Int.ofNat 25772, Int.negSucc 74138,
    Int.ofNat 138610, Int.negSucc 153782, Int.ofNat 169177, Int.negSucc 126831, Int.ofNat 58146, Int.ofNat 11726, Int.negSucc 99486, Int.ofNat 146280,
    Int.negSucc 160028, Int.ofNat 157741, Int.negSucc 106445, Int.ofNat 45923, Int.negSucc 10183, Int.negSucc 76811, Int.ofNat 86603, Int.negSucc 88000,
    Int.ofNat 90156, Int.negSucc 2857, Int.negSucc 21445, Int.ofNat 30665, Int.negSucc 26600, Int.ofNat 15354, Int.negSucc 3755, Int.negSucc 3716,
    Int.ofNat 6096, Int.negSucc 5003, Int.ofNat 2736, Int.negSucc 862, Int.negSucc 123, Int.ofNat 408, Int.negSucc 352, Int.ofNat 215,
    Int.negSucc 106, Int.ofNat 44, Int.negSucc 16, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_ccc6_p9 : List (List Int) := [
  [
    Int.ofNat 99651, Int.negSucc 195940, Int.ofNat 197342, Int.negSucc 191290, Int.ofNat 190328, Int.negSucc 179864, Int.ofNat 175032, Int.negSucc 157843,
    Int.ofNat 146850, Int.negSucc 120876, Int.ofNat 101494, Int.negSucc 66423, Int.ofNat 38089, Int.ofNat 2626, Int.negSucc 36600, Int.ofNat 74075,
    Int.negSucc 104724, Int.ofNat 125289, Int.negSucc 138849, Int.ofNat 129432, Int.negSucc 113297, Int.ofNat 71931, Int.negSucc 25609, Int.negSucc 28357,
    Int.ofNat 83764, Int.negSucc 112021, Int.ofNat 138424, Int.negSucc 108875, Int.ofNat 78018, Int.negSucc 2010, Int.negSucc 69937, Int.ofNat 128764,
    Int.negSucc 178615, Int.ofNat 158464, Int.negSucc 131637, Int.ofNat 50080, Int.ofNat 30023, Int.negSucc 84317, Int.ofNat 130122, Int.negSucc 113231,
    Int.ofNat 83378, Int.negSucc 47217, Int.ofNat 3867, Int.ofNat 19805, Int.negSucc 16914, Int.ofNat 53091, Int.negSucc 39344, Int.ofNat 33884,
    Int.negSucc 38902, Int.negSucc 27460, Int.ofNat 29865, Int.negSucc 22324, Int.ofNat 10817, Int.negSucc 777, Int.negSucc 4871, Int.ofNat 6071,
    Int.negSucc 4560, Int.ofNat 2335, Int.negSucc 636, Int.negSucc 212, Int.ofNat 429, Int.negSucc 352, Int.ofNat 212, Int.negSucc 104,
    Int.ofNat 44, Int.negSucc 16, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 411, Int.ofNat 1613, Int.ofNat 3382, Int.negSucc 7185, Int.ofNat 16023, Int.negSucc 24770, Int.ofNat 36929, Int.negSucc 50590,
    Int.ofNat 64975, Int.negSucc 82536, Int.ofNat 96901, Int.negSucc 115596, Int.ofNat 126043, Int.negSucc 140827, Int.ofNat 141870, Int.negSucc 145866,
    Int.ofNat 131813, Int.negSucc 118684, Int.ofNat 86885, Int.negSucc 55448, Int.ofNat 10766, Int.ofNat 29935, Int.negSucc 72433, Int.ofNat 102377,
    Int.negSucc 121451, Int.ofNat 118971, Int.negSucc 100683, Int.ofNat 61404, Int.negSucc 15436, Int.negSucc 33630, Int.ofNat 72453, Int.negSucc 86677,
    Int.ofNat 84974, Int.negSucc 46713, Int.ofNat 9760, Int.ofNat 40221, Int.negSucc 67639, Int.ofNat 68913, Int.negSucc 55399, Int.ofNat 9492,
    Int.ofNat 20250, Int.negSucc 48199, Int.ofNat 51524, Int.negSucc 36992, Int.ofNat 16989, Int.negSucc 3770, Int.negSucc 8724, Int.ofNat 14183,
    Int.negSucc 12161, Int.ofNat 26570, Int.negSucc 17064, Int.ofNat 6308, Int.ofNat 1775, Int.negSucc 5607, Int.ofNat 5774, Int.negSucc 3983,
    Int.ofNat 1884, Int.negSucc 402, Int.negSucc 293, Int.ofNat 440, Int.negSucc 344, Int.ofNat 204, Int.negSucc 100, Int.ofNat 42,
    Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 76625, Int.ofNat 149830, Int.negSucc 156333, Int.ofNat 155913, Int.negSucc 164696, Int.ofNat 166334, Int.negSucc 175547, Int.ofNat 177374,
    Int.negSucc 183942, Int.ofNat 183162, Int.negSucc 182863, Int.ofNat 176100, Int.negSucc 164313, Int.ofNat 148656, Int.negSucc 122173, Int.ofNat 97036,
    Int.negSucc 56888, Int.ofNat 26156, Int.ofNat 19681, Int.negSucc 46799, Int.ofNat 83372, Int.negSucc 95032, Int.ofNat 105976, Int.negSucc 94930,
    Int.ofNat 73712, Int.negSucc 45829, Int.ofNat 6014, Int.ofNat 18305, Int.negSucc 46166, Int.ofNat 45012, Int.negSucc 36624, Int.ofNat 8288,
    Int.ofNat 26429, Int.negSucc 55483, Int.ofNat 74658, Int.negSucc 72952, Int.ofNat 48868, Int.negSucc 14881, Int.negSucc 25462, Int.ofNat 60417,
    Int.negSucc 68077, Int.ofNat 74118, Int.negSucc 50219, Int.ofNat 24223, Int.negSucc 9227, Int.negSucc 25156, Int.ofNat 27399, Int.negSucc 32474,
    Int.ofNat 35385, Int.negSucc 11465, Int.ofNat 2256, Int.ofNat 3702, Int.negSucc 5876, Int.ofNat 5231, Int.negSucc 3315, Int.ofNat 1419,
    Int.negSucc 178, Int.negSucc 359, Int.ofNat 439, Int.negSucc 327, Int.ofNat 191, Int.negSucc 93, Int.ofNat 39, Int.negSucc 14,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 83934, Int.negSucc 164579, Int.ofNat 168731, Int.negSucc 166001, Int.ofNat 170325, Int.negSucc 166933, Int.ofNat 169693, Int.negSucc 163626,
    Int.ofNat 162106, Int.negSucc 150928, Int.ofNat 141876, Int.negSucc 123575, Int.ofNat 104326, Int.negSucc 78767, Int.ofNat 49168, Int.negSucc 19832,
    Int.negSucc 15562, Int.ofNat 40706, Int.negSucc 71725, Int.ofNat 82092, Int.negSucc 95630, Int.ofNat 83951, Int.negSucc 71506, Int.ofNat 41956,
    Int.negSucc 9043, Int.negSucc 19345, Int.ofNat 50470, Int.negSucc 53592, Int.ofNat 56807, Int.negSucc 27413, Int.negSucc 2435, Int.ofNat 40336,
    Int.negSucc 74305, Int.ofNat 83264, Int.negSucc 82026, Int.ofNat 52892, Int.negSucc 13624, Int.negSucc 21497, Int.ofNat 54467, Int.negSucc 65617,
    Int.ofNat 57303, Int.negSucc 50430, Int.ofNat 25228, Int.negSucc 8006, Int.ofNat 3952, Int.ofNat 25857, Int.negSucc 21999, Int.ofNat 26536,
    Int.negSucc 31501, Int.negSucc 1005, Int.ofNat 4903, Int.negSucc 5700, Int.ofNat 4501, Int.negSucc 2609, Int.ofNat 971, Int.ofNat 18,
    Int.negSucc 405, Int.ofNat 425, Int.negSucc 304, Int.ofNat 174, Int.negSucc 85, Int.ofNat 36, Int.negSucc 13, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 45844, Int.ofNat 90042, Int.negSucc 91098, Int.ofNat 88610, Int.negSucc 88783, Int.ofNat 84714, Int.negSucc 83185, Int.ofNat 76468,
    Int.negSucc 72044, Int.ofNat 61649, Int.negSucc 53155, Int.ofNat 38742, Int.negSucc 25758, Int.ofNat 8594, Int.ofNat 7540, Int.negSucc 23801,
    Int.ofNat 39201, Int.negSucc 48722, Int.ofNat 57353, Int.negSucc 54369, Int.ofNat 50658, Int.negSucc 33935, Int.ofNat 17375, Int.ofNat 5445,
    Int.negSucc 26556, Int.ofNat 39881, Int.negSucc 50686, Int.ofNat 41229, Int.negSucc 31130, Int.ofNat 2775, Int.ofNat 21807, Int.negSucc 44858,
    Int.ofNat 61059, Int.negSucc 55586, Int.ofNat 45466, Int.negSucc 18052, Int.negSucc 8441, Int.ofNat 26414, Int.negSucc 39899, Int.ofNat 35237,
    Int.negSucc 24753, Int.ofNat 16835, Int.negSucc 4205, Int.negSucc 432, Int.negSucc 1999, Int.negSucc 13063, Int.ofNat 9299, Int.negSucc 12376,
    Int.ofNat 16241, Int.ofNat 5384, Int.negSucc 5154, Int.ofNat 3659, Int.negSucc 1917, Int.ofNat 570, Int.ofNat 177, Int.negSucc 429,
    Int.ofNat 400, Int.negSucc 275, Int.ofNat 155, Int.negSucc 75, Int.ofNat 31, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5006, Int.negSucc 9923, Int.ofNat 9083, Int.negSucc 7959, Int.ofNat 6237, Int.negSucc 3940, Int.ofNat 1370, Int.ofNat 2176,
    Int.negSucc 5473, Int.ofNat 10111, Int.negSucc 13761, Int.ofNat 18864, Int.negSucc 22066, Int.ofNat 26362, Int.negSucc 27824, Int.ofNat 29464,
    Int.negSucc 27663, Int.ofNat 24841, Int.negSucc 18796, Int.ofNat 11036, Int.negSucc 1498, Int.negSucc 8861, Int.ofNat 18527, Int.negSucc 26033,
    Int.ofNat 30613, Int.negSucc 29245, Int.ofNat 24939, Int.negSucc 13436, Int.ofNat 2110, Int.ofNat 12066, Int.negSucc 22109, Int.ofNat 26657,
    Int.negSucc 26935, Int.ofNat 17044, Int.negSucc 8088, Int.negSucc 5363, Int.ofNat 13280, Int.negSucc 14896, Int.ofNat 13853, Int.negSucc 4966,
    Int.negSucc 434, Int.ofNat 4297, Int.negSucc 4921, Int.ofNat 2171, Int.ofNat 1406, Int.ofNat 1222, Int.negSucc 98, Int.ofNat 1315,
    Int.negSucc 3077, Int.negSucc 4352, Int.ofNat 2788, Int.negSucc 1285, Int.ofNat 236, Int.ofNat 291, Int.negSucc 430, Int.ofNat 366,
    Int.negSucc 242, Int.ofNat 134, Int.negSucc 64, Int.ofNat 27, Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 16701, Int.negSucc 32726, Int.ofNat 34070, Int.negSucc 34059, Int.ofNat 35873, Int.negSucc 36317, Int.ofNat 38168, Int.negSucc 38634,
    Int.ofNat 39822, Int.negSucc 39644, Int.ofNat 39221, Int.negSucc 37581, Int.ofNat 34535, Int.negSucc 30707, Int.ofNat 24371, Int.negSucc 18185,
    Int.ofNat 8869, Int.negSucc 1261, Int.negSucc 9157, Int.ofNat 15881, Int.negSucc 23989, Int.ofNat 26740, Int.negSucc 28864, Int.ofNat 25538,
    Int.negSucc 20248, Int.ofNat 11973, Int.negSucc 2320, Int.negSucc 5829, Int.ofNat 13057, Int.negSucc 14944, Int.ofNat 14263, Int.negSucc 8252,
    Int.ofNat 1418, Int.ofNat 6670, Int.negSucc 11184, Int.ofNat 12935, Int.negSucc 9401, Int.ofNat 3166, Int.ofNat 3371, Int.negSucc 10180,
    Int.ofNat 10573, Int.negSucc 10881, Int.ofNat 5839, Int.negSucc 1322, Int.negSucc 1002, Int.ofNat 4378, Int.negSucc 3450, Int.ofNat 3595,
    Int.negSucc 3335, Int.ofNat 1965, Int.negSucc 749, Int.negSucc 18, Int.ofNat 359, Int.negSucc 411, Int.ofNat 324, Int.negSucc 207,
    Int.ofNat 113, Int.negSucc 54, Int.ofNat 23, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20211, Int.ofNat 39658, Int.negSucc 40744, Int.ofNat 40254, Int.negSucc 41463, Int.ofNat 40966, Int.negSucc 41840, Int.ofNat 40833,
    Int.negSucc 40664, Int.ofNat 38494, Int.negSucc 36422, Int.ofNat 32467, Int.negSucc 27747, Int.ofNat 21764, Int.negSucc 14237, Int.ofNat 6828,
    Int.ofNat 2510, Int.negSucc 9563, Int.ofNat 18273, Int.negSucc 22270, Int.ofNat 27004, Int.negSucc 25585, Int.ofNat 23834, Int.negSucc 17005,
    Int.ofNat 9433, Int.negSucc 917, Int.negSucc 7653, Int.ofNat 11864, Int.negSucc 15018, Int.ofNat 11374, Int.negSucc 6727, Int.negSucc 1532,
    Int.ofNat 8714, Int.negSucc 13449, Int.ofNat 14576, Int.negSucc 11201, Int.ofNat 4474, Int.ofNat 2634, Int.negSucc 8845, Int.ofNat 12436,
    Int.negSucc 10568, Int.ofNat 9403, Int.negSucc 3865, Int.ofNat 368, Int.ofNat 594, Int.negSucc 5012, Int.ofNat 3445, Int.negSucc 4142,
    Int.ofNat 4478, Int.negSucc 327, Int.negSucc 194, Int.ofNat 387, Int.negSucc 375, Int.ofNat 278, Int.negSucc 173, Int.ofNat 93,
    Int.negSucc 44, Int.ofNat 18, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_HH_ccc6_M : List (List Int) := st_HH_ccc6_p0 ++ st_HH_ccc6_p1 ++ st_HH_ccc6_p2 ++ st_HH_ccc6_p3 ++ st_HH_ccc6_p4 ++ st_HH_ccc6_p5 ++ st_HH_ccc6_p6 ++ st_HH_ccc6_p7 ++ st_HH_ccc6_p8 ++ st_HH_ccc6_p9
def st_HH_ccc6 : List (List Int) × Nat := (st_HH_ccc6_M, 231595765377668174)
private def c2_HH_6_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 5094266375667761953, Int.negSucc 9590135952729031219, Int.ofNat 7957226576159666272, Int.negSucc 5715728663156852176, Int.ofNat 3400205269552982613, Int.negSucc 1473556350272615676, Int.ofNat 196185364224653633, Int.ofNat 410422045426043928,
    Int.negSucc 508019829968790618, Int.ofNat 335193123431060563, Int.negSucc 104497741353888252, Int.negSucc 57312091718541814, Int.ofNat 115746083571668732, Int.negSucc 97609925532047238, Int.ofNat 49474739460154952, Int.negSucc 7357518658986454,
    Int.negSucc 14162881235261833, Int.ofNat 17525428749747670, Int.negSucc 11970972322138163, Int.ofNat 5413248048305468, Int.negSucc 1391469017092408, Int.negSucc 45300470769735, Int.ofNat 163951692703980, Int.negSucc 3674350191855,
    Int.negSucc 49144679590854, Int.ofNat 14233166560862, Int.ofNat 14489117396667, Int.negSucc 10940439896071, Int.negSucc 2084213233598, Int.ofNat 5638141955698, Int.negSucc 1278437337097, Int.negSucc 2125212158630,
    Int.ofNat 1497168822764, Int.ofNat 446413653484, Int.negSucc 933062736875, Int.ofNat 176621983024, Int.ofNat 426799400359, Int.negSucc 265772793642, Int.negSucc 118752867300, Int.ofNat 196040119188,
    Int.negSucc 19816795177, Int.negSucc 122396482669, Int.ofNat 54002145133, Int.ofNat 33562860833, Int.negSucc 63682000738, Int.ofNat 4261218133, Int.ofNat 33842914817, Int.negSucc 10230838059,
    Int.negSucc 2213238035, Int.ofNat 23738964412, Int.ofNat 8306274647, Int.negSucc 8647860383, Int.ofNat 4042774459, Int.negSucc 1001866065, Int.negSucc 18665664756, Int.negSucc 7040299686,
    Int.negSucc 11243720, Int.negSucc 8687557155, Int.ofNat 6071881560, Int.ofNat 21733355074, Int.ofNat 11700641056, Int.ofNat 442564775, Int.negSucc 3841412300, Int.negSucc 8589643978,
    Int.negSucc 12894629731, Int.negSucc 10306911858, Int.ofNat 1881628572, Int.ofNat 13860598870, Int.ofNat 17426828234, Int.ofNat 11110085716, Int.ofNat 445284918, Int.negSucc 6708236786,
    Int.negSucc 9057412029, Int.negSucc 7729100106, Int.negSucc 5032493700, Int.negSucc 2795998677, Int.negSucc 1286757057, Int.negSucc 537827344, Int.negSucc 190436323, Int.negSucc 62929956
],
  [
    Int.negSucc 8391525275129468152, Int.ofNat 15748537972296064045, Int.negSucc 12933031839185079243, Int.ofNat 9090672125709367822, Int.negSucc 5162529537681950706, Int.ofNat 1953602485901395783, Int.ofNat 98393697368981737, Int.negSucc 982160395324639104,
    Int.ofNat 1006281985335181367, Int.negSucc 604176784369350500, Int.ofNat 149793311863148211, Int.ofNat 145256969138387291, Int.negSucc 236947532885018168, Int.ofNat 187738783260433205, Int.negSucc 89280587283898476, Int.ofNat 8293107696667481,
    Int.ofNat 30711104536728760, Int.negSucc 34884109701291432, Int.ofNat 22938315374828494, Int.negSucc 9987786465046470, Int.ofNat 2368979286130791, Int.ofNat 204250332805501, Int.negSucc 325878990887548, Int.negSucc 6560192635268,
    Int.ofNat 99481992022885, Int.negSucc 24678518085468, Int.negSucc 30471826957036, Int.ofNat 20978607365172, Int.ofNat 5050021556177, Int.negSucc 11222766598062, Int.ofNat 2183585936950, Int.ofNat 4402007052296,
    Int.negSucc 2836090498731, Int.negSucc 987831426666, Int.ofNat 1891151359989, Int.negSucc 267391035375, Int.negSucc 864141264730, Int.ofNat 533988021577, Int.ofNat 245965054865, Int.negSucc 403501721017,
    Int.ofNat 17466792669, Int.ofNat 202644112209, Int.negSucc 130469420732, Int.negSucc 91366444277, Int.ofNat 90770209925, Int.negSucc 1661058397, Int.negSucc 49342448912, Int.ofNat 28452319619,
    Int.ofNat 49468770617, Int.negSucc 1181096259, Int.negSucc 7208916471, Int.ofNat 33159247870, Int.ofNat 571416711, Int.negSucc 38829135548, Int.negSucc 8619392372, Int.negSucc 4725190600,
    Int.negSucc 26682299303, Int.negSucc 5957205532, Int.ofNat 21573779896, Int.ofNat 31105148836, Int.ofNat 26359146649, Int.ofNat 4279796742, Int.negSucc 10506638454, Int.negSucc 17408782640,
    Int.negSucc 25144737138, Int.negSucc 19871555096, Int.ofNat 2649038976, Int.ofNat 28496061538, Int.ofNat 35183608659, Int.ofNat 21268855778, Int.ofNat 1440635796, Int.negSucc 13764648223,
    Int.negSucc 18147185899, Int.negSucc 15282357732, Int.negSucc 10175944889, Int.negSucc 5471233132, Int.negSucc 2609430901, Int.negSucc 1045892586, Int.negSucc 386614688, Int.negSucc 121775668
],
  [
    Int.ofNat 3813105334696041099, Int.negSucc 7017622132958633048, Int.ofNat 5382180016160457279, Int.negSucc 3213108254240496221, Int.ofNat 1110789562759860957, Int.ofNat 438864555606473217, Int.negSucc 1214209697192257563, Int.ofNat 1281442228611986110,
    Int.negSucc 902736526700013244, Int.ofNat 390383855287246566, Int.ofNat 19392311023691529, Int.negSucc 224985032468669694, Int.ofNat 245288775132596021, Int.negSucc 162306268031381634, Int.ofNat 60421181429334690, Int.ofNat 9768871017499626,
    Int.negSucc 36833283071360296, Int.ofNat 33878540078904289, Int.negSucc 19829888651199974, Int.ofNat 7547670897269520, Int.negSucc 1217879502492099, Int.negSucc 495389416474207, Int.ofNat 304954599406266, Int.ofNat 48169330503703,
    Int.negSucc 101291512698618, Int.ofNat 12979323844329, Int.ofNat 34426752632380, Int.negSucc 18021977633365, Int.negSucc 7652709025410, Int.ofNat 11023027944795, Int.negSucc 997666156548, Int.negSucc 4753345775036,
    Int.ofNat 2496746127337, Int.ofNat 1326613574748, Int.negSucc 1807876528941, Int.ofNat 118092265364, Int.ofNat 922697347031, Int.negSucc 442050528514, Int.negSucc 311153242781, Int.ofNat 375288734052,
    Int.ofNat 6595531398, Int.negSucc 255610289910, Int.ofNat 86577152171, Int.ofNat 82889618250, Int.negSucc 121954591087, Int.negSucc 2039233705, Int.ofNat 69625196339, Int.negSucc 14722638995,
    Int.negSucc 7076610167, Int.ofNat 44735185976, Int.ofNat 19281636053, Int.negSucc 16823413575, Int.ofNat 5022688238, Int.negSucc 1493632880, Int.negSucc 35844574751, Int.negSucc 15415774935,
    Int.negSucc 7657349, Int.negSucc 15895361542, Int.ofNat 12372778366, Int.ofNat 43438120565, Int.ofNat 23216796720, Int.ofNat 185990805, Int.negSucc 8091094620, Int.negSucc 17356585774,
    Int.negSucc 25812556480, Int.negSucc 20213284705, Int.ofNat 4496593687, Int.ofNat 28228343113, Int.ofNat 34721989039, Int.ofNat 21734332896, Int.ofNat 398707508, Int.negSucc 13700561594,
    Int.negSucc 18128625341, Int.negSucc 15350081783, Int.negSucc 9933148936, Int.negSucc 5490109957, Int.negSucc 2516483346, Int.negSucc 1046395065, Int.negSucc 369354198, Int.negSucc 121356981
],
  [
    Int.ofNat 1536089139648592318, Int.negSucc 3146203759898240102, Int.ofNat 3306012115051001264, Int.negSucc 3399067399764436631, Int.ofNat 3266071046049380642, Int.negSucc 2827374326221579898, Int.ofNat 2126262959513303015, Int.negSucc 1309270031445004076,
    Int.ofNat 558831962100836046, Int.negSucc 16798113553241014, Int.negSucc 263205148195094700, Int.ofNat 317225944745129128, Int.negSucc 235074449764954708, Int.ofNat 112163447834660056, Int.negSucc 13879045711020133, Int.negSucc 35641693538944051,
    Int.ofNat 43739188086578764, Int.negSucc 30711193265377971, Int.ofNat 14437781184813014, Int.negSucc 3770222979066967, Int.negSucc 402538292623485, Int.ofNat 826586536582861, Int.negSucc 228808557570683, Int.negSucc 115066846840711,
    Int.ofNat 98085394707373, Int.ofNat 7094683031647, Int.negSucc 39497418043507, Int.ofNat 12444209466641, Int.ofNat 11646268997767, Int.negSucc 10281057920888, Int.negSucc 953259952678, Int.ofNat 5243097440772,
    Int.negSucc 1768502791496, Int.negSucc 1812947026834, Int.ofNat 1726268182000, Int.ofNat 201809854676, Int.negSucc 979918377199, Int.ofNat 344451023092, Int.ofNat 384139346932, Int.negSucc 362268003295,
    Int.negSucc 76079755882, Int.ofNat 219313750495, Int.negSucc 84863717768, Int.negSucc 121679067134, Int.ofNat 79570195992, Int.ofNat 21672597404, Int.negSucc 52108994222, Int.ofNat 17817422506,
    Int.ofNat 55835018776, Int.ofNat 3175416765, Int.negSucc 13571519202, Int.ofNat 31848179042, Int.ofNat 4518687818, Int.negSucc 41652476100, Int.negSucc 10879599470, Int.negSucc 1435274088,
    Int.negSucc 26722821533, Int.negSucc 6785356421, Int.ofNat 24413737862, Int.ofNat 31685129184, Int.ofNat 24381025554, Int.ofNat 3439203127, Int.negSucc 10947202784, Int.negSucc 18075363959,
    Int.negSucc 25255347883, Int.negSucc 18873210251, Int.ofNat 4117594607, Int.ofNat 29342292075, Int.ofNat 35028775638, Int.ofNat 20262377728, Int.ofNat 413859789, Int.negSucc 14263405252,
    Int.negSucc 18202114623, Int.negSucc 15053675761, Int.negSucc 9908054765, Int.negSucc 5276453904, Int.negSucc 2491051871, Int.negSucc 991497826, Int.negSucc 362554749, Int.negSucc 113549973
],
  [
    Int.negSucc 5478649381671407658, Int.ofNat 10568424289019312690, Int.negSucc 9460334278448947871, Int.ofNat 7799579694764281962, Int.negSucc 5833124744966871299, Int.ofNat 3842995046510163092, Int.negSucc 2089579817317942810, Int.ofNat 757373176281262003,
    Int.ofNat 79567158814621164, Int.negSucc 459885882579976053, Int.ofNat 504463505625690873, Int.negSucc 366188621000005671, Int.ofNat 180284756745483543, Int.negSucc 32891392412341026, Int.negSucc 44919319175367593, Int.ofNat 62584903632424534,
    Int.negSucc 47121887236480988, Int.ofNat 23811374631996553, Int.negSucc 6805298240983980, Int.negSucc 814590944554093, Int.ofNat 2070846963704957, Int.negSucc 1012118332532063, Int.ofNat 61381675784110, Int.ofNat 195864232405119,
    Int.negSucc 81000910681853, Int.negSucc 35378396699687, Int.ofNat 43082990036631, Int.negSucc 3469235790120, Int.negSucc 16458101608855, Int.ofNat 8572937442348, Int.ofNat 3683187990641, Int.negSucc 5586905810976,
    Int.ofNat 737151591332, Int.ofNat 2444894666969, Int.negSucc 1441507873991, Int.negSucc 582370692139, Int.ofNat 1038763956161, Int.negSucc 138395143360, Int.negSucc 502210083348, Int.ofNat 295000461533,
    Int.ofNat 142527779730, Int.negSucc 271186128849, Int.ofNat 16555464390, Int.ofNat 123648843706, Int.negSucc 99652808832, Int.negSucc 32820377805, Int.ofNat 71780782848, Int.ofNat 3467029296,
    Int.negSucc 13424320785, Int.ofNat 35250756509, Int.ofNat 26706887773, Int.negSucc 14373092193, Int.negSucc 4283675943, Int.negSucc 603507652, Int.negSucc 30863133097, Int.negSucc 19206345462,
    Int.negSucc 357847904, Int.negSucc 11261479542, Int.ofNat 13208948409, Int.ofNat 43039719354, Int.ofNat 22590987248, Int.negSucc 1803264836, Int.negSucc 9321511660, Int.negSucc 17879751158,
    Int.negSucc 25796447049, Int.negSucc 18937769240, Int.ofNat 6684153770, Int.ofNat 29678681524, Int.ofNat 34247209301, Int.ofNat 20236710296, Int.negSucc 1053631148, Int.negSucc 14511540206,
    Int.negSucc 18140510535, Int.negSucc 15012027920, Int.negSucc 9539297718, Int.negSucc 5190426823, Int.negSucc 2350868439, Int.negSucc 962333751, Int.negSucc 336531706, Int.negSucc 108664999
],
  [
    Int.ofNat 6714519009565810130, Int.negSucc 12779760085899215366, Int.ofNat 10973551284156633069, Int.negSucc 8393033505633500943, Int.ofNat 5550101080229892677, Int.negSucc 2943883124090772335, Int.ofNat 936316286040429295, Int.ofNat 316352290291132306,
    Int.negSucc 861140655729131383, Int.ofNat 886850236921035722, Int.negSucc 634622900347434824, Int.ofNat 316190228954578135, Int.negSucc 65373668951393474, Int.negSucc 69838317899487208, Int.ofNat 104445111856297834, Int.negSucc 81509484334560237,
    Int.ofNat 42527376973261472, Int.negSucc 12233431867061203, Int.negSucc 2433914075965825, Int.ofNat 5365727655839366, Int.negSucc 3280965654250051, Int.ofNat 881417025521735, Int.ofNat 203701005044143, Int.negSucc 265288923862722,
    Int.ofNat 39799372449804, Int.ofNat 69262558699290, Int.negSucc 41605776316302, Int.negSucc 9346239196785, Int.ofNat 20978816273614, Int.negSucc 5227264311661, Int.negSucc 6959144284644, Int.ofNat 5548894003351,
    Int.ofNat 805057789961, Int.negSucc 3049523736618, Int.ofNat 1033228555504, Int.ofNat 1101958127391, Int.negSucc 1026397206308, Int.negSucc 93711247175, Int.ofNat 595026186754, Int.negSucc 222922010012,
    Int.negSucc 253706240321, Int.ofNat 219098626009, Int.ofNat 15924380191, Int.negSucc 168302793488, Int.ofNat 46003805135, Int.ofNat 65649509903, Int.negSucc 50487913650, Int.negSucc 4843256258,
    Int.ofNat 64883450738, Int.ofNat 13921947596, Int.negSucc 24812245302, Int.ofNat 27068986984, Int.ofNat 12322102238, Int.negSucc 45631164731, Int.negSucc 16094000106, Int.ofNat 4552387017,
    Int.negSucc 25854342319, Int.negSucc 8434903327, Int.ofNat 29585274124, Int.ofNat 32877509541, Int.ofNat 20328388808, Int.ofNat 1654377601, Int.negSucc 11707294871, Int.negSucc 19313959958,
    Int.negSucc 25379047672, Int.negSucc 16746435115, Int.ofNat 7074174804, Int.ofNat 30871619930, Int.ofNat 34542236482, Int.ofNat 18198637517, Int.negSucc 1602270389, Int.negSucc 15180121651,
    Int.negSucc 18246937478, Int.negSucc 14575370942, Int.negSucc 9374035048, Int.negSucc 4899121677, Int.negSucc 2265740759, Int.negSucc 889472414, Int.negSucc 318143401, Int.negSucc 98526273
],
  [
    Int.negSucc 5315358618124615805, Int.ofNat 9959953659851967130, Int.negSucc 8120960598139982496, Int.ofNat 5573854926261942063, Int.negSucc 2910867693023879576, Int.ofNat 669089047941356565, Int.ofNat 817791335422385007, Int.negSucc 1479292105771970400,
    Int.ofNat 1470941089544051883, Int.negSucc 1070890280529431848, Int.ofNat 561594431472147559, Int.negSucc 143065710506215941, Int.negSucc 99105990348194201, Int.ofNat 175518100789775041, Int.negSucc 147786198919552811, Int.ofNat 83245086862603496,
    Int.negSucc 27201593135431806, Int.negSucc 3420385549195083, Int.ofNat 11828455931336607, Int.negSucc 8816534940283509, Int.ofNat 3574352028039538, Int.negSucc 358396245661289, Int.negSucc 519140977807769, Int.ofNat 284757720080871,
    Int.ofNat 32017653578117, Int.negSucc 102193439984977, Int.ofNat 30732682746051, Int.ofNat 25613223266012, Int.negSucc 23617778562983, Int.negSucc 177542185879, Int.ofNat 10428319660277, Int.negSucc 4675053881629,
    Int.negSucc 2695631021562, Int.ofNat 3524897019095, Int.negSucc 282965450239, Int.negSucc 1623002938581, Int.ofNat 922962518574, Int.ofNat 437756809066, Int.negSucc 699283180073, Int.ofNat 74675468937,
    Int.ofNat 343993365294, Int.negSucc 240730351263, Int.negSucc 111373195458, Int.ofNat 166362145176, Int.negSucc 44852187161, Int.negSucc 78233946698, Int.ofNat 63331563675, Int.ofNat 35417343709,
    Int.negSucc 18140619314, Int.ofNat 15978091992, Int.ofNat 36547827679, Int.negSucc 7048127701, Int.negSucc 19681170299, Int.negSucc 1346233842, Int.negSucc 21106273257, Int.negSucc 24594846526,
    Int.negSucc 2192204694, Int.negSucc 3062141626, Int.ofNat 15119792731, Int.ofNat 41383013653, Int.ofNat 21279161591, Int.negSucc 4738957324, Int.negSucc 11368508030, Int.negSucc 18727747586,
    Int.negSucc 25481636403, Int.negSucc 16569757648, Int.ofNat 10266326340, Int.ofNat 31843346753, Int.ofNat 33198986574, Int.ofNat 17622630759, Int.negSucc 3387748204, Int.negSucc 15723396211,
    Int.negSucc 18066145443, Int.negSucc 14407578589, Int.negSucc 8890583666, Int.negSucc 4711558337, Int.negSucc 2092729883, Int.negSucc 834117679, Int.negSucc 287267630, Int.negSucc 90034116
],
  [
    Int.ofNat 2466974777487512828, Int.negSucc 4424939929867074785, Int.ofNat 3056285196814008809, Int.negSucc 1241692230429241420, Int.negSucc 506345877231395060, Int.ofNat 1759117678951233903, Int.negSucc 2304009269777510221, Int.ofNat 2179049074026282628,
    Int.negSucc 1609914016056389162, Int.ofNat 891259569873097735, Int.negSucc 270540630364223410, Int.negSucc 120378684008141315, Int.ofNat 271181452446923896, Int.negSucc 252208298545352893, Int.ofNat 157840865655447842, Int.negSucc 62408247500959094,
    Int.ofNat 2009951808925169, Int.ofNat 20490397682981591, Int.negSucc 19255246450842897, Int.ofNat 10148359354925813, Int.negSucc 2720984301530381, Int.negSucc 473056699623058, Int.ofNat 780371566029537, Int.negSucc 214943112002655,
    Int.negSucc 130321366402370, Int.ofNat 122692986349025, Int.negSucc 6939643980622, Int.negSucc 43247767097494, Int.ofNat 22279226848359, Int.ofNat 7887727224489, Int.negSucc 13316874241287, Int.ofNat 2675401865151,
    Int.ofNat 4956777444893, Int.negSucc 3590091480823, Int.negSucc 696765993179, Int.ofNat 2148390166244, Int.negSucc 642744637186, Int.negSucc 801485532529, Int.ofNat 711614745789, Int.ofNat 97608267436,
    Int.negSucc 466165780819, Int.ofNat 137202764442, Int.ofNat 174806416161, Int.negSucc 197389007566, Int.negSucc 26441439934, Int.ofNat 119314620589, Int.negSucc 30873738646, Int.negSucc 39108886061,
    Int.ofNat 68328625380, Int.ofNat 33685149761, Int.negSucc 36825092813, Int.ofNat 14938814733, Int.ofNat 22894839867, Int.negSucc 47221271184, Int.negSucc 25147268868, Int.ofNat 11638290101,
    Int.negSucc 22256061011, Int.negSucc 10617707072, Int.ofNat 35887632188, Int.ofNat 34637402373, Int.ofNat 14177775722, Int.negSucc 1257084370, Int.negSucc 12592474017, Int.negSucc 20902136701,
    Int.negSucc 25297357866, Int.negSucc 13267544721, Int.ofNat 11512668159, Int.ofNat 32742788556, Int.ofNat 33381092421, Int.ofNat 15005685591, Int.negSucc 4510113696, Int.negSucc 16353159294,
    Int.negSucc 18159778596, Int.negSucc 13813785449, Int.negSucc 8582517493, Int.negSucc 4364414781, Int.negSucc 1955712451, Int.negSucc 752381666, Int.negSucc 260069407, Int.negSucc 79217972
]
]

private def c2_HH_6_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 298486839920792968, Int.negSucc 867398170922062683, Int.ofNat 1564049452978912558, Int.negSucc 2394347704536556247, Int.ofNat 3016241735297626936, Int.negSucc 3181514154728169346, Int.ofNat 2827707789912617018, Int.negSucc 2082201632310363172,
    Int.ofNat 1187176086494711364, Int.negSucc 389938080683960040, Int.negSucc 147886156604447140, Int.ofNat 387164525491728023, Int.negSucc 390804266731323048, Int.ofNat 269416870882671382, Int.negSucc 125679428524467628, Int.ofNat 21228897905563928,
    Int.ofNat 27682194492187782, Int.negSucc 34671941025373318, Int.ofNat 22554396440664326, Int.negSucc 8809504656316547, Int.ofNat 880338927155874, Int.ofNat 1355286141923637, Int.negSucc 855780696535254, Int.ofNat 37466242893595,
    Int.ofNat 234068933533801, Int.negSucc 116398710626166, Int.negSucc 30413938486444, Int.ofNat 58107294132894, Int.negSucc 14913541733569, Int.negSucc 17242130880682, Int.ofNat 14646510905138, Int.ofNat 797453097870,
    Int.negSucc 7132481684750, Int.ofNat 3060464167906, Int.ofNat 2040215962802, Int.negSucc 2484811814806, Int.ofNat 169998648008, Int.ofNat 1219143163895, Int.negSucc 674362694395, Int.negSucc 353697410717,
    Int.ofNat 524946077668, Int.negSucc 89299251353, Int.negSucc 285523605092, Int.ofNat 165741898619, Int.ofNat 57380525315, Int.negSucc 120666604839, Int.ofNat 28518875602, Int.ofNat 77901228774,
    Int.negSucc 11478376707, Int.negSucc 15372610388, Int.ofNat 43258639616, Int.ofNat 8937230265, Int.negSucc 39268739044, Int.negSucc 7142210119, Int.negSucc 5485718812, Int.negSucc 29540749507,
    Int.negSucc 7047351232, Int.ofNat 8799776728, Int.ofNat 18890997631, Int.ofNat 37201391880, Int.ofNat 18800345530, Int.negSucc 8014386270, Int.negSucc 14146302593, Int.negSucc 19872978981,
    Int.negSucc 24440409248, Int.negSucc 12768340013, Int.ofNat 15072502504, Int.ofNat 34294725818, Int.ofNat 31227771756, Int.ofNat 13771186701, Int.negSucc 6445631954, Int.negSucc 17122038926,
    Int.negSucc 17779775452, Int.negSucc 13491138085, Int.negSucc 8005411131, Int.negSucc 4086215775, Int.negSucc 1767449400, Int.negSucc 677799913, Int.negSucc 228601530, Int.negSucc 68597032
],
  [
    Int.negSucc 1891119517318675627, Int.ofNat 3840107710176793510, Int.negSucc 3950254657256607187, Int.ofNat 3957825099234592283, Int.negSucc 3703364954413318062, Int.ofNat 3113163708872403771, Int.negSucc 2245025545565984245, Int.ofNat 1267642342216900466,
    Int.negSucc 388194645542233789, Int.negSucc 231839282610088744, Int.ofNat 531349350941747116, Int.negSucc 553875328576539765, Int.ofNat 408654180604654473, Int.negSucc 214870143783415200, Int.ofNat 57527563079819497, Int.ofNat 29292549727464650,
    Int.negSucc 53231065773368863, Int.ofNat 41521872451964561, Int.negSucc 20497314884994156, Int.ofNat 5096016190658800, Int.ofNat 1360759842196704, Int.negSucc 1930402963772777, Int.ofNat 648297759050296, Int.ofNat 221239194577232,
    Int.negSucc 305662979340045, Int.ofNat 71296036444145, Int.ofNat 76318881950043, Int.negSucc 64081956640310, Int.ofNat 313137905007, Int.ofNat 26761414788620, Int.negSucc 13165655364450, Int.negSucc 5583202636667,
    Int.ofNat 8855319969160, Int.negSucc 1651930805406, Int.negSucc 3475141346279, Int.ofNat 2538546822550, Int.ofNat 544562028258, Int.negSucc 1568631232865, Int.ofNat 456141566119, Int.ofNat 621547705782,
    Int.negSucc 581689732784, Int.negSucc 98335505295, Int.ofNat 355809676217, Int.negSucc 153079225263, Int.negSucc 144070851551, Int.ofNat 155383975627, Int.ofNat 22125242091, Int.negSucc 76587687862,
    Int.ofNat 53276792407, Int.ofNat 62213624341, Int.negSucc 41409693636, Int.negSucc 8584323858, Int.ofNat 32527110939, Int.negSucc 41127284913, Int.negSucc 37960961958, Int.ofNat 16644057725,
    Int.negSucc 13623615312, Int.negSucc 12263707901, Int.ofNat 41205137513, Int.ofNat 36597413846, Int.ofNat 6284776386, Int.negSucc 5475775614, Int.negSucc 13437222170, Int.negSucc 22437480910,
    Int.negSucc 24623752168, Int.negSucc 8200095250, Int.ofNat 17306940361, Int.ofNat 34419886638, Int.ofNat 31070917976, Int.ofNat 10648319937, Int.negSucc 8112117089, Int.negSucc 17544731803,
    Int.negSucc 17780671495, Int.negSucc 12737995193, Int.negSucc 7557682937, Int.negSucc 3711057531, Int.negSucc 1592204231, Int.negSucc 596706067, Int.negSucc 196661045, Int.negSucc 58627692
],
  [
    Int.ofNat 2055978587100973109, Int.negSucc 4043071625197203974, Int.ofNat 3814852884687794944, Int.negSucc 3382450699312425983, Int.ofNat 2724066048738755735, Int.negSucc 1882828890493685465, Int.ofNat 975386397429359404, Int.negSucc 158711032456386013,
    Int.negSucc 428164707380077780, Int.ofNat 716494578815415275, Int.negSucc 727840359553887045, Int.ofNat 554535854218393946, Int.negSucc 314458806083399528, Int.ofNat 104740846289936625, Int.ofNat 24941811498949741, Int.negSucc 72742227817212865,
    Int.ofNat 66109921745009214, Int.negSucc 38559714469469059, Int.ofNat 13617492206501130, Int.negSucc 238090719557458, Int.negSucc 3156938014402935, Int.ofNat 1894658206201834, Int.negSucc 164994058179203, Int.negSucc 481788236443684,
    Int.ofNat 302056952472758, Int.ofNat 13735779629080, Int.negSucc 118758537399077, Int.ofNat 54809829483850, Int.ofNat 20659252181006, Int.negSucc 33628493073212, Int.ofNat 7922989148201, Int.ofNat 11241760993459,
    Int.negSucc 9307468090176, Int.negSucc 668476193010, Int.ofNat 4909410268861, Int.negSucc 2100525255630, Int.negSucc 1437977342526, Int.ofNat 1802647404279, Int.negSucc 132260426193, Int.negSucc 928486889693,
    Int.ofNat 506768904752, Int.ofNat 236524538158, Int.negSucc 437054225858, Int.ofNat 61002433414, Int.ofNat 199550220675, Int.negSucc 124293084578, Int.negSucc 44691883388, Int.ofNat 116050982425,
    Int.ofNat 18887961430, Int.negSucc 55405283870, Int.ofNat 37087028490, Int.ofNat 35630494252, Int.negSucc 57323811909, Int.negSucc 22073924454, Int.ofNat 15122856696, Int.negSucc 30320298231,
    Int.negSucc 16049332157, Int.ofNat 23250268264, Int.ofNat 25425604781, Int.ofNat 29311919798, Int.ofNat 14405972504, Int.negSucc 10809572444, Int.negSucc 17376186728, Int.negSucc 21257064083,
    Int.negSucc 22112353549, Int.negSucc 7129677059, Int.ofNat 20727340600, Int.ofNat 36359816704, Int.ofNat 27929410307, Int.ofNat 8627912114, Int.negSucc 9960529943, Int.negSucc 18409685411,
    Int.negSucc 17138275998, Int.negSucc 12229251139, Int.negSucc 6920734435, Int.negSucc 3361966103, Int.negSucc 1407241491, Int.negSucc 512340876, Int.negSucc 168353433, Int.negSucc 47610972
],
  [
    Int.negSucc 1253442420030763229, Int.ofNat 2403508998842223309, Int.negSucc 2096773440368015534, Int.ofNat 1604748903112755919, Int.negSucc 976552074327287458, Int.ofNat 300726265912982069, Int.ofNat 307483431111651291, Int.negSucc 739336108024763177,
    Int.ofNat 931072239004292916, Int.negSucc 887169742336136799, Int.ofNat 675520120061302742, Int.negSucc 397097954986967366, Int.ofNat 146000085884394786, Int.ofNat 20913100286793568, Int.negSucc 93023124592998271, Int.ofNat 94382354242317932,
    Int.negSucc 62043653737366474, Int.ofNat 26848074259790227, Int.negSucc 4330910030909764, Int.negSucc 3983510094122278, Int.ofNat 3760481031150494, Int.negSucc 1173980415989555, Int.negSucc 448296770319419, Int.ofNat 632053465655767,
    Int.negSucc 196516876956680, Int.negSucc 121763073741881, Int.ofNat 140386196390631, Int.negSucc 26504872249762, Int.negSucc 44048033748720, Int.ofNat 34598492859891, Int.ofNat 1385061570190, Int.negSucc 16458711401716,
    Int.ofNat 7918980299551, Int.ofNat 3826766265386, Int.negSucc 5821650907197, Int.ofNat 1078156356833, Int.ofNat 2432467874784, Int.negSucc 1783067300748, Int.negSucc 415461905360, Int.ofNat 1163687755249,
    Int.negSucc 387111059425, Int.negSucc 494453420776, Int.ofNat 450942846699, Int.ofNat 21511511796, Int.negSucc 276480208066, Int.ofNat 128852802131, Int.ofNat 112466684324, Int.negSucc 94554660758,
    Int.ofNat 6751945277, Int.ofNat 90872784544, Int.negSucc 26537883035, Int.negSucc 44042780154, Int.ofNat 33368870454, Int.negSucc 21799178664, Int.negSucc 51690636920, Int.ofNat 14729146371,
    Int.ofNat 1771474655, Int.negSucc 11015000683, Int.ofNat 42559618998, Int.ofNat 37697413995, Int.negSucc 2286216094, Int.negSucc 10998290096, Int.negSucc 14249532396, Int.negSucc 23300857316,
    Int.negSucc 22743990015, Int.negSucc 1428263189, Int.ofNat 24066409635, Int.ofNat 35180685120, Int.ofNat 27086581130, Int.ofNat 5208208679, Int.negSucc 12068047481, Int.negSucc 18458545062,
    Int.negSucc 16943856089, Int.negSucc 11339925075, Int.negSucc 6348364543, Int.negSucc 2990343843, Int.negSucc 1212139912, Int.negSucc 440189596, Int.negSucc 136182784, Int.negSucc 39555176
],
  [
    Int.ofNat 217822436530306286, Int.negSucc 359074723167864160, Int.ofNat 141605259903899909, Int.ofNat 179150453125205055, Int.negSucc 540665673104430252, Int.ofNat 863670393162275839, Int.negSucc 1071070540067817446, Int.ofNat 1112711096560529750,
    Int.negSucc 984575730712888470, Int.ofNat 731413227777000500, Int.negSucc 429687835991758547, Int.ofNat 158321532548048108, Int.ofNat 28860087964278104, Int.negSucc 116709549125470087, Int.ofNat 124369883493335149, Int.negSucc 88347589499925025,
    Int.ofNat 43499463480216937, Int.negSucc 10937618710770739, Int.negSucc 3942490341902466, Int.ofNat 6006005078728174, Int.negSucc 2911204379885408, Int.ofNat 15481467388832, Int.ofNat 944527225551157, Int.negSucc 578479993773500,
    Int.ofNat 1824086417857, Int.ofNat 217014788667955, Int.negSucc 124642587739728, Int.negSucc 18265427330826, Int.ofNat 62780976631244, Int.negSucc 26618302988219, Int.negSucc 13589533271080, Int.ofNat 19644137810345,
    Int.negSucc 4113828504099, Int.negSucc 7266435968339, Int.ofNat 5906750404301, Int.ofNat 557663406694, Int.negSucc 3303831243269, Int.ofNat 1411037387979, Int.ofNat 1023049677553, Int.negSucc 1314435294809,
    Int.ofNat 76875449853, Int.ofNat 670745836516, Int.negSucc 422380723765, Int.negSucc 183347295236, Int.ofNat 323333118600, Int.negSucc 42891160591, Int.negSucc 146289694134, Int.ofNat 119201822019,
    Int.ofNat 79621619955, Int.negSucc 88874369301, Int.ofNat 6221922424, Int.ofNat 68523920711, Int.negSucc 63019735857, Int.negSucc 48358522609, Int.ofNat 35595541592, Int.negSucc 21841829800,
    Int.negSucc 28351469736, Int.ofNat 37137213056, Int.ofNat 35090155019, Int.ofNat 17409771995, Int.ofNat 7219600330, Int.negSucc 12329668268, Int.negSucc 20461589912, Int.negSucc 22688274864,
    Int.negSucc 17904340503, Int.ofNat 672060773, Int.ofNat 26554429258, Int.ofNat 37107386660, Int.ofNat 22954087468, Int.ofNat 2316356625, Int.negSucc 13538019875, Int.negSucc 19229807613,
    Int.negSucc 16016100455, Int.negSucc 10625899713, Int.negSucc 5697613097, Int.negSucc 2599264697, Int.negSucc 1047194257, Int.negSucc 356370618, Int.negSucc 113572947, Int.negSucc 29703402
],
  [
    Int.ofNat 485944924628500552, Int.negSucc 1001888877289271896, Int.ofNat 1081137351673492453, Int.negSucc 1179288405558545568, Int.ofNat 1252812859636943953, Int.negSucc 1256754660969908441, Int.ofNat 1160091269408802872, Int.negSucc 959283865535894233,
    Int.ofNat 683082182674651547, Int.negSucc 384530453303856772, Int.ofNat 122420180050705569, Int.ofNat 59654791197869098, Int.negSucc 146926600581460112, Int.ofNat 154009283171724205, Int.negSucc 113637052681145862, Int.ofNat 60552999150748840,
    Int.negSucc 18746519195466155, Int.negSucc 3104489888495452, Int.ofNat 8337476168847211, Int.negSucc 5263362306785578, Int.ofNat 1025671888328756, Int.ofNat 1087897887393742, Int.negSucc 1087870789443285, Int.ofNat 305382532763604,
    Int.ofNat 220518771504989, Int.negSucc 256043524003776, Int.ofNat 65267908536551, Int.ofNat 68502385877104, Int.negSucc 68225248643586, Int.ofNat 9019831204514, Int.ofNat 25925573581647, Int.negSucc 18779689855235,
    Int.negSucc 1867868113145, Int.ofNat 10208399184403, Int.negSucc 4635838313522, Int.negSucc 2642785836880, Int.ofNat 3811700252774, Int.negSucc 640912577172, Int.negSucc 1727708701641, Int.ofNat 1241514198807,
    Int.ofNat 273430969148, Int.negSucc 882572065373, Int.ofNat 294755978248, Int.ofNat 322141459123, Int.negSucc 334368954770, Int.negSucc 1785291670, Int.ofNat 211306541702, Int.negSucc 57711889868,
    Int.negSucc 71704963958, Int.ofNat 98074638321, Int.ofNat 18267665494, Int.negSucc 82839618824, Int.ofNat 14121799242, Int.ofNat 12625108794, Int.negSucc 59015168910, Int.ofNat 856313732,
    Int.ofNat 23168006638, Int.negSucc 3276988190, Int.ofNat 36872093122, Int.ofNat 35857603121, Int.negSucc 9659339992, Int.negSucc 17338663718, Int.negSucc 15320380146, Int.negSucc 22690286754,
    Int.negSucc 18789342051, Int.ofNat 6863352875, Int.ofNat 30962786426, Int.ofNat 34185313250, Int.ofNat 21002960515, Int.negSucc 1030144259, Int.negSucc 15872952871, Int.negSucc 18778889531,
    Int.negSucc 15523851041, Int.negSucc 9654300458, Int.negSucc 5033079563, Int.negSucc 2262142700, Int.negSucc 852987601, Int.negSucc 298800784, Int.negSucc 85155346, Int.negSucc 24003890
],
  [
    Int.negSucc 673685203670697203, Int.ofNat 1341352442070670618, Int.negSucc 1317863760410643097, Int.ofNat 1262680044595402948, Int.negSucc 1158732665906487061, Int.ofNat 994640160086919496, Int.negSucc 773005232788803708, Int.ofNat 514561095303960834,
    Int.negSucc 255051772554534263, Int.ofNat 34829361544407746, Int.ofNat 114870581569407215, Int.negSucc 182688283212598935, Int.ofNat 179755190198905615, Int.negSucc 133139468823937108, Int.ofNat 73811924409149923, Int.negSucc 25258711164674896,
    Int.negSucc 2278619053478567, Int.ofNat 10621677382048687, Int.negSucc 7935562773413536, Int.ofNat 2495272325861435, Int.ofNat 974698912625215, Int.negSucc 1635756351661435, Int.ofNat 789156197511041, Int.ofNat 93743953153859,
    Int.negSucc 378108319872450, Int.ofNat 208709419038187, Int.ofNat 25689560204571, Int.negSucc 106133611103665, Int.ofNat 53935427324410, Int.ofNat 15444355295698, Int.negSucc 34140260150947, Int.ofNat 12775586222242,
    Int.ofNat 9104799127017, Int.negSucc 11482166305927, Int.ofNat 1960599658491, Int.ofNat 4762866794834, Int.negSucc 3643804192645, Int.negSucc 540739909454, Int.ofNat 2239869509441, Int.negSucc 940773561794,
    Int.negSucc 781171960070, Int.ofNat 932199413249, Int.negSucc 88313738797, Int.negSucc 498044609917, Int.ofNat 313268296441, Int.ofNat 142715955666, Int.negSucc 223389324687, Int.ofNat 50930612316,
    Int.ofNat 155832139402, Int.negSucc 86847240639, Int.negSucc 54611994304, Int.ofNat 91248203133, Int.negSucc 42795754834, Int.negSucc 81634687468, Int.ofNat 45270453028, Int.ofNat 160954349,
    Int.negSucc 39196158067, Int.ofNat 45008237109, Int.ofNat 46482550322, Int.ofNat 3012020746, Int.negSucc 3271968748, Int.negSucc 12280239808, Int.negSucc 22436990469, Int.negSucc 23623221984,
    Int.negSucc 11379072110, Int.ofNat 10620079571, Int.ofNat 31526174135, Int.ofNat 35430499986, Int.ofNat 16159506089, Int.negSucc 4744942148, Int.negSucc 16668689349, Int.negSucc 19224554141,
    Int.negSucc 14347393921, Int.negSucc 8744754994, Int.negSucc 4421233296, Int.negSucc 1865120577, Int.negSucc 720048915, Int.negSucc 224779093, Int.negSucc 69209412, Int.negSucc 16347097
],
  [
    Int.ofNat 484671565237780533, Int.negSucc 948746309568640857, Int.ofNat 886166221307885894, Int.negSucc 780460492654157283, Int.ofNat 633331519298099200, Int.negSucc 453073945089040630, Int.ofNat 256769891040420892, Int.negSucc 68963455321578780,
    Int.negSucc 83808657934808507, Int.ofNat 181041332970043807, Int.negSucc 215392411243899171, Int.ofNat 195310767127287761, Int.negSucc 141531192856405231, Int.ofNat 78925786559224736, Int.negSucc 27597953837158579, Int.negSucc 2713995858586014,
    Int.ofNat 12926310821349488, Int.negSucc 10537092535859829, Int.ofNat 4119296108008821, Int.ofNat 663805915784308, Int.negSucc 2147746795816428, Int.ofNat 1398866522635576, Int.negSucc 180121565190998, Int.negSucc 445462850223454,
    Int.ofNat 391591565589312, Int.negSucc 79979840552645, Int.negSucc 116914029159948, Int.ofNat 112732425969792, Int.negSucc 19741169339631, Int.negSucc 39640256232078, Int.ofNat 34022107500886, Int.negSucc 1744861208036,
    Int.negSucc 15586783851977, Int.ofNat 10170231508888, Int.ofNat 1941526439817, Int.negSucc 6353577652776, Int.ofNat 2609128161934, Int.ofNat 1899572776433, Int.negSucc 2507985993353, Int.ofNat 321648722376,
    Int.ofNat 1196617365458, Int.negSucc 884299460928, Int.negSucc 205908579422, Int.ofNat 601355781535, Int.negSucc 194206690014, Int.negSucc 220764815911, Int.ofNat 243886621632, Int.ofNat 59329189907,
    Int.negSucc 152024430407, Int.ofNat 53659949412, Int.ofNat 89110793639, Int.negSucc 103064034638, Int.negSucc 33941924618, Int.ofNat 54266358561, Int.negSucc 48584356521, Int.negSucc 26251944233,
    Int.ofNat 45139652439, Int.ofNat 14284087118, Int.ofNat 22715419377, Int.ofNat 28141880075, Int.negSucc 13630089419, Int.negSucc 23214449680, Int.negSucc 17125047478, Int.negSucc 19783256579,
    Int.negSucc 11747529212, Int.ofNat 16001553083, Int.ofNat 36597402622, Int.ofNat 30638051690, Int.ofNat 12720819509, Int.negSucc 7518612039, Int.negSucc 18887699443, Int.negSucc 18234725350,
    Int.negSucc 13488501241, Int.negSucc 7771312752, Int.negSucc 3716210589, Int.negSucc 1587235229, Int.negSucc 546379979, Int.negSucc 183943223, Int.negSucc 47159360, Int.negSucc 12858867
]
]

private def c2_HH_6_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 179561795073383139, Int.ofNat 340965737767003829, Int.negSucc 287976678318407809, Int.ofNat 204968463823495114, Int.negSucc 100834759959746913, Int.negSucc 11146440112542176, Int.ofNat 114439477929732771, Int.negSucc 192311000704378567,
    Int.ofNat 232284577278897199, Int.negSucc 230336807988849655, Int.ofNat 192741329331493596, Int.negSucc 134227949470801033, Int.ofNat 72857690637483681, Int.negSucc 23773713054428220, Int.negSucc 5354793657306164, Int.ofNat 15289028479457206,
    Int.negSucc 12621730053355115, Int.ofNat 5439426866318636, Int.ofNat 369901148306628, Int.negSucc 2612910872640041, Int.ofNat 2050997441861548, Int.negSucc 562441730068859, Int.negSucc 437946026884230, Int.ofNat 582544612945249,
    Int.negSucc 243252813488889, Int.negSucc 82822947412418, Int.ofNat 169042146843953, Int.negSucc 79179872319205, Int.negSucc 25171843123765, Int.ofNat 54284735569140, Int.negSucc 23182383322528, Int.negSucc 11728806651804,
    Int.ofNat 18926549259743, Int.negSucc 5759805552294, Int.negSucc 6181339102988, Int.ofNat 6697212253275, Int.negSucc 688356554260, Int.negSucc 3226794678127, Int.ofNat 2218904107855, Int.ofNat 491915366876,
    Int.negSucc 1578021412813, Int.ofNat 606286363889, Int.ofNat 535620142164, Int.negSucc 651496218639, Int.ofNat 63468708809, Int.ofNat 362427566833, Int.negSucc 184484738758, Int.negSucc 95997654681,
    Int.ofNat 196947023843, Int.negSucc 19526636494, Int.negSucc 129301981963, Int.ofNat 75879827202, Int.ofNat 10456598129, Int.negSucc 106095148711, Int.ofNat 30673909137, Int.ofNat 34569543207,
    Int.negSucc 39175104269, Int.ofNat 40693398292, Int.ofNat 55049118456, Int.negSucc 10091525506, Int.negSucc 16309563709, Int.negSucc 11405513047, Int.negSucc 22125221181, Int.negSucc 22882740557,
    Int.negSucc 2519011905, Int.ofNat 21963219525, Int.ofNat 34326701016, Int.ofNat 30294298644, Int.ofNat 7783009339, Int.negSucc 11771008338, Int.negSucc 18792410904, Int.negSucc 18126971678,
    Int.negSucc 12165354965, Int.negSucc 6718198335, Int.negSucc 3192420003, Int.negSucc 1222258892, Int.negSucc 450641914, Int.negSucc 126020504, Int.negSucc 37372505, Int.negSucc 7726200
],
  [
    Int.negSucc 43872081763786076, Int.ofNat 96661167469667498, Int.negSucc 121696970902788454, Int.ofNat 157826682771157718, Int.negSucc 197201811898891147, Int.ofNat 230272504813152714, Int.negSucc 247716598564241040, Int.ofNat 242946784012844000,
    Int.negSucc 214441468737401505, Int.ofNat 166828862344064482, Int.negSucc 109900891705161357, Int.ofNat 55580906078830458, Int.negSucc 13939335701195341, Int.negSucc 10020498959666783, Int.ofNat 17362310816919059, Int.negSucc 13674949736966064,
    Int.ofNat 5959010514651717, Int.ofNat 383953535251414, Int.negSucc 3079343549226876, Int.ofNat 2658306816226846, Int.negSucc 966604129071368, Int.negSucc 377556943715201, Int.ofNat 758078686986700, Int.negSucc 442360533552011,
    Int.negSucc 1367540406290, Int.ofNat 207149965864707, Int.negSucc 154116461649378, Int.ofNat 13881731927303, Int.ofNat 64211843368391, Int.negSucc 51359716078339, Int.ofNat 3341074425151, Int.ofNat 23447511503382,
    Int.negSucc 17024649086933, Int.negSucc 1050243125995, Int.ofNat 9508052684573, Int.negSucc 5352862327275, Int.negSucc 1823097582697, Int.ofNat 3985190601375, Int.negSucc 1404727591549, Int.negSucc 1436252689062,
    Int.ofNat 1619992627775, Int.negSucc 160909748000, Int.negSucc 843726520111, Int.ofNat 571952787574, Int.ofNat 185752351908, Int.negSucc 397852032537, Int.ofNat 120810020827, Int.ofNat 226291185325,
    Int.negSucc 167709357717, Int.negSucc 57953307020, Int.ofNat 152356263422, Int.negSucc 74888642903, Int.negSucc 104327913846, Int.ofNat 81343805473, Int.negSucc 10579599233, Int.negSucc 58393207682,
    Int.ofNat 57111633916, Int.ofNat 41193180733, Int.ofNat 2608599463, Int.ofNat 12060092090, Int.negSucc 12947934538, Int.negSucc 26512054963, Int.negSucc 19809012964, Int.negSucc 14038169538,
    Int.negSucc 867454156, Int.ofNat 24707738751, Int.ofNat 39047471581, Int.ofNat 24050149717, Int.ofNat 2725205804, Int.negSucc 13453435841, Int.negSucc 20450791646, Int.negSucc 16680917309,
    Int.negSucc 10942249598, Int.negSucc 5834143882, Int.negSucc 2512482586, Int.negSucc 1016925500, Int.negSucc 312074604, Int.negSucc 100693128, Int.negSucc 22506726, Int.negSucc 5921172
],
  [
    Int.ofNat 123692663376798850, Int.negSucc 248388594599820889, Int.ofNat 250396597029363161, Int.negSucc 250638165785131573, Int.ofNat 245273880666081074, Int.negSucc 230523408341556077, Int.ofNat 204037403653877592, Int.negSucc 166131407593004485,
    Int.ofNat 120353675668352989, Int.negSucc 72948596544062706, Int.ofNat 31166776292407473, Int.negSucc 947776816776497, Int.negSucc 15068478555006057, Int.ofNat 18268139610941113, Int.negSucc 13160700524462778, Int.ofNat 5299085599067494,
    Int.ofNat 927834922269910, Int.negSucc 3588437153315464, Int.ofNat 3132612637385525, Int.negSucc 1278687880128740, Int.negSucc 324570751902967, Int.ofNat 914464529513278, Int.negSucc 648494891418792, Int.ofNat 112066909658860,
    Int.ofNat 220984441845711, Int.negSucc 232555000925089, Int.ofNat 74545268392034, Int.ofNat 57326363975285, Int.negSucc 79566889609516, Int.ofNat 29251369761615, Int.ofNat 19376215191766, Int.negSucc 28371148217527,
    Int.ofNat 9382396781069, Int.ofNat 8520375338533, Int.negSucc 10529979422434, Int.ofNat 2223183596917, Int.ofNat 4277892766612, Int.negSucc 3930261968679, Int.ofNat 15505480977, Int.ofNat 2185485525439,
    Int.negSucc 1384603227772, Int.negSucc 425452649948, Int.ofNat 1038313961482, Int.negSucc 355852568957, Int.negSucc 367572832656, Int.ofNat 430886701837, Int.ofNat 33335331585, Int.negSucc 251722892116,
    Int.ofNat 129937459708, Int.ofNat 109789601435, Int.negSucc 170022233555, Int.negSucc 1784515305, Int.ofNat 82430268743, Int.negSucc 95611664904, Int.negSucc 14836327003, Int.ofNat 69814570212,
    Int.negSucc 17496856858, Int.ofNat 21368668198, Int.ofNat 52980602981, Int.negSucc 16897836581, Int.negSucc 28891859592, Int.negSucc 11562567990, Int.negSucc 18596553679, Int.negSucc 18547808587,
    Int.ofNat 8008971640, Int.ofNat 32813254737, Int.ofNat 33590716665, Int.ofNat 21181362421, Int.negSucc 1427908497, Int.negSucc 17659362186, Int.negSucc 19421234650, Int.negSucc 15870081183,
    Int.negSucc 9623085471, Int.negSucc 4733040758, Int.negSucc 2110350404, Int.negSucc 716115087, Int.negSucc 251582046, Int.negSucc 61072380, Int.negSucc 17405783, Int.negSucc 3013518
],
  [
    Int.negSucc 101260331157597389, Int.ofNat 199984717072575144, Int.negSucc 192117050099089164, Int.ofNat 178296956766450151, Int.negSucc 157982066499755545, Int.ofNat 131303543066673727, Int.negSucc 99608444052129053, Int.ofNat 65683083116393505,
    Int.negSucc 33437234223179608, Int.ofNat 7007111385152817, Int.ofNat 10478488791394124, Int.negSucc 17979716214957787, Int.ofNat 16943494450517623, Int.negSucc 10748957250408984, Int.ofNat 3390843493905156, Int.ofNat 1996951053533222,
    Int.negSucc 4085584457210591, Int.ofNat 3369294705776055, Int.negSucc 1382339000186070, Int.negSucc 353950580178835, Int.ofNat 1063767845899426, Int.negSucc 833493374434079, Int.ofNat 228517905402038, Int.ofNat 218072286853407,
    Int.negSucc 305423475342038, Int.ofNat 147828937957007, Int.ofNat 33282501037489, Int.negSucc 101694064431821, Int.ofNat 62275173491641, Int.ofNat 4914570009617, Int.negSucc 35814597432350, Int.ofNat 23453268359537,
    Int.ofNat 2174968188462, Int.negSucc 13930785214475, Int.ofNat 8312912112514, Int.ofNat 1979771109526, Int.negSucc 5886752983790, Int.ofNat 2680781173854, Int.ofNat 1573831817991, Int.negSucc 2571016231139,
    Int.ofNat 696515985850, Int.ofNat 1032193173877, Int.negSucc 1035748860666, Int.ofNat 38165251000, Int.ofNat 603865916631, Int.negSucc 320129438134, Int.negSucc 161864197328, Int.ofNat 322848983984,
    Int.negSucc 52349262333, Int.negSucc 199069223192, Int.ofNat 145259043169, Int.ofNat 16298262494, Int.negSucc 162513058851, Int.ofNat 64292542697, Int.ofNat 51732604625, Int.negSucc 74865331720,
    Int.ofNat 47449637868, Int.ofNat 68711300049, Int.negSucc 15895178321, Int.negSucc 11718026205, Int.negSucc 8962042816, Int.negSucc 24947892520, Int.negSucc 22259251507, Int.negSucc 5538658302,
    Int.ofNat 13538855045, Int.ofNat 31160656882, Int.ofNat 36275465347, Int.ofNat 14558457126, Int.negSucc 7740804836, Int.negSucc 17893910344, Int.negSucc 20074015963, Int.negSucc 14172997843,
    Int.negSucc 8135183772, Int.negSucc 4016311892, Int.negSucc 1521618647, Int.negSucc 582760951, Int.negSucc 154482769, Int.negSucc 47687552, Int.negSucc 8890503, Int.negSucc 2252814
],
  [
    Int.ofNat 47516657367977169, Int.negSucc 92448305192603423, Int.ofNat 84817718089273121, Int.negSucc 72570608510131705, Int.ofNat 56574785903259212, Int.negSucc 38263978646062962, Int.ofNat 19638384761727711, Int.negSucc 3039018007258183,
    Int.negSucc 9327014694969350, Int.ofNat 15999506737115723, Int.negSucc 16784865867982663, Int.ofNat 12912916456688109, Int.negSucc 6677495493204401, Int.ofNat 641152316066883, Int.ofNat 3271070218336311, Int.negSucc 4374378953289075,
    Int.ofNat 3244866535028868, Int.negSucc 1188711835754464, Int.negSucc 519901249151030, Int.ofNat 1215149479635129, Int.negSucc 970305972933290, Int.ofNat 312700523007548, Int.ofNat 217000148721534, Int.negSucc 370004125937210,
    Int.ofNat 222397066037495, Int.negSucc 1847829862266, Int.negSucc 115256649851380, Int.ofNat 97344633040214, Int.negSucc 18526727332894, Int.negSucc 36669903804204, Int.ofNat 38238259094367, Int.negSucc 9347988962895,
    Int.negSucc 13583632088927, Int.ofNat 14862992670087, Int.negSucc 3124283942359, Int.negSucc 6031149117379, Int.ofNat 5825204464133, Int.negSucc 551498157918, Int.negSucc 2991165525929, Int.ofNat 2260039716450,
    Int.ofNat 230829392122, Int.negSucc 1458938613607, Int.ofNat 785161133449, Int.ofNat 384730782629, Int.negSucc 644580174179, Int.ofNat 164293807721, Int.ofNat 343296622461, Int.negSucc 266737395499,
    Int.negSucc 74852880533, Int.ofNat 227494320149, Int.negSucc 114713218720, Int.negSucc 129515528573, Int.ofNat 128400491842, Int.negSucc 28911701337, Int.negSucc 76609854775, Int.ofNat 83906906203,
    Int.ofNat 28735715996, Int.negSucc 7356109126, Int.ofNat 32534085829, Int.negSucc 14359873432, Int.negSucc 35776047319, Int.negSucc 14617287372, Int.negSucc 11800579745, Int.negSucc 8503572815,
    Int.ofNat 18713980879, Int.ofNat 40046826936, Int.ofNat 28335659801, Int.ofNat 8648547079, Int.negSucc 10216892969, Int.negSucc 21226869815, Int.negSucc 18300352803, Int.negSucc 12668913609,
    Int.negSucc 6979270655, Int.negSucc 2989396055, Int.negSucc 1250420353, Int.negSucc 364389240, Int.negSucc 121842380, Int.negSucc 24560531, Int.negSucc 6718218, Int.negSucc 909945
],
  [
    Int.negSucc 9050018120440536, Int.ofNat 16781917974953172, Int.negSucc 13012198748171027, Int.ofNat 7338775785354634, Int.negSucc 643526599566687, Int.negSucc 5943730611796318, Int.ofNat 11216557224996888, Int.negSucc 14150965279288267,
    Int.ofNat 14198647198832687, Int.negSucc 11511198603909211, Int.ofNat 6972001682687182, Int.negSucc 1965420421643622, Int.negSucc 2076937410547972, Int.ofNat 4183581023182981, Int.negSucc 4176627762145034, Int.ofNat 2662016907920473,
    Int.negSucc 677541369432185, Int.negSucc 818766214216503, Int.ofNat 1351434468350121, Int.negSucc 1028239306778943, Int.ofNat 330343147641070, Int.ofNat 239648233300143, Int.negSucc 428277849495796, Int.ofNat 287203775068685,
    Int.negSucc 37381852140547, Int.negSucc 122639051459209, Int.ofNat 130454714586795, Int.negSucc 47149501012938, Int.negSucc 30741769277369, Int.ofNat 51058217311321, Int.negSucc 24428081936082, Int.negSucc 8616585529756,
    Int.ofNat 20000923619721, Int.negSucc 10269484312366, Int.negSucc 3574752888289, Int.ofNat 8301111961048, Int.negSucc 3887096589463, Int.negSucc 2072394619587, Int.ofNat 3646553932053, Int.negSucc 1315565081111,
    Int.negSucc 1249936025066, Int.ofNat 1589098633404, Int.negSucc 286773301462, Int.negSucc 714313483582, Int.ofNat 629089601847, Int.ofNat 101180582164, Int.negSucc 417000350585, Int.ofNat 192972620709,
    Int.ofNat 172948125813, Int.negSucc 261266137882, Int.ofNat 17538186718, Int.ofNat 135509473515, Int.negSucc 151241408574, Int.negSucc 10875257404, Int.ofNat 110994077190, Int.negSucc 50136511627,
    Int.ofNat 13143065906, Int.ofNat 78831850622, Int.negSucc 22945332256, Int.negSucc 36454571677, Int.negSucc 6136909863, Int.negSucc 17563090144, Int.negSucc 21349512189, Int.ofNat 4816656577,
    Int.ofNat 29086128120, Int.ofNat 33331919188, Int.ofNat 27012287780, Int.ofNat 3182369908, Int.negSucc 16768384618, Int.negSucc 20003945567, Int.negSucc 17670704877, Int.negSucc 10998930142,
    Int.negSucc 5416634482, Int.negSucc 2481189081, Int.negSucc 801426264, Int.negSucc 290372355, Int.negSucc 63594486, Int.negSucc 18767346, Int.negSucc 2725664, Int.negSucc 664640
],
  [
    Int.negSucc 4155826946625004, Int.ofNat 8590582457696380, Int.negSucc 9323578863747615, Int.ofNat 10219264382640878, Int.negSucc 10861047326933358, Int.ofNat 10809339522667116, Int.negSucc 9734101606653574, Int.ofNat 7546943209444075,
    Int.negSucc 4487041491801214, Int.ofNat 1108330765905077, Int.ofNat 1857811708896106, Int.negSucc 3741072330297547, Int.ofNat 4185812460726362, Int.negSucc 3304496666437530, Int.ofNat 1640719713419473, Int.ofNat 59357236113090,
    Int.negSucc 1166273643615530, Int.ofNat 1417400880225898, Int.negSucc 972288220130078, Int.ofNat 256717216368812, Int.ofNat 300468510615858, Int.negSucc 480957543087121, Int.ofNat 331742884935619, Int.negSucc 60776771942979,
    Int.negSucc 129876747088570, Int.ofNat 159699514198466, Int.negSucc 76066290132796, Int.negSucc 20476008792016, Int.ofNat 60714986975035, Int.negSucc 40833004084312, Int.ofNat 394100914137, Int.ofNat 22490322660112,
    Int.negSucc 18170685088646, Int.ofNat 1506623028842, Int.ofNat 9103511177658, Int.negSucc 7690526588970, Int.ofNat 378220943577, Int.ofNat 4153820383149, Int.negSucc 3219954233161, Int.negSucc 187844141620,
    Int.ofNat 2008331739245, Int.negSucc 1242139609609, Int.negSucc 336322712544, Int.ofNat 974044378326, Int.negSucc 357245520232, Int.negSucc 351334430739, Int.ofNat 464298688475, Int.negSucc 29754097673,
    Int.negSucc 312709645589, Int.ofNat 204459294316, Int.ofNat 51925164232, Int.negSucc 230961849314, Int.ofNat 91955930742, Int.ofNat 81614289350, Int.negSucc 112171217148, Int.ofNat 56429787862,
    Int.ofNat 82744192927, Int.negSucc 30139391852, Int.negSucc 6439429415, Int.negSucc 5353959098, Int.negSucc 31755818124, Int.negSucc 20020833474, Int.negSucc 2895560927, Int.ofNat 7956362124,
    Int.ofNat 27382229253, Int.ofNat 39986140200, Int.ofNat 18510088863, Int.negSucc 5283922349, Int.negSucc 17038311151, Int.negSucc 21630411151, Int.negSucc 15550642358, Int.negSucc 9016360050,
    Int.negSucc 4540859711, Int.negSucc 1642563572, Int.negSucc 645300608, Int.negSucc 154440762, Int.negSucc 49150983, Int.negSucc 7682384, Int.negSucc 2016127, Int.negSucc 189148
],
  [
    Int.ofNat 2940976227660044, Int.negSucc 5774494142590672, Int.ofNat 5427518445726057, Int.negSucc 4780541001146386, Int.ofNat 3772706700021982, Int.negSucc 2392763168985084, Int.ofNat 725742167716689, Int.ofNat 1023670949483797,
    Int.negSucc 2552920091062428, Int.ofNat 3535389955426797, Int.negSucc 3732746650926450, Int.ofNat 3103589767832289, Int.negSucc 1855139600702693, Int.ofNat 396080757995112, Int.ofNat 806391132301382, Int.negSucc 1410327238651566,
    Int.ofNat 1334807644953154, Int.negSucc 775397665737363, Int.ofNat 87977765997959, Int.ofNat 396065503486085, Int.negSucc 520869769203315, Int.ofNat 345062997805154, Int.negSucc 60508377905967, Int.negSucc 143733648032128,
    Int.ofNat 184646046431157, Int.negSucc 100411521738757, Int.negSucc 10052799741621, Int.ofNat 67783722159917, Int.negSucc 56556930915214, Int.ofNat 11734881985397, Int.ofNat 22180758187487, Int.negSucc 25564896086568,
    Int.ofNat 8472880770336, Int.ofNat 7807884842961, Int.negSucc 11100269059525, Int.ofNat 4048245163858, Int.ofNat 3364049396261, Int.negSucc 4942173123755, Int.ofNat 1645824394543, Int.ofNat 1704646423701,
    Int.negSucc 2181326409025, Int.ofNat 526841143574, Int.ofNat 951472196503, Int.negSucc 888835602782, Int.ofNat 19622418501, Int.ofNat 571780326217, Int.negSucc 337302668089, Int.negSucc 173206893191,
    Int.ofNat 333765991785, Int.negSucc 130508625437, Int.negSucc 190683677744, Int.ofNat 188820808451, Int.negSucc 32843836495, Int.negSucc 111027940286, Int.ofNat 121287502181, Int.ofNat 23268501368,
    Int.negSucc 30360480460, Int.ofNat 52966163573, Int.negSucc 13897049643, Int.negSucc 49631816391, Int.negSucc 9482280391, Int.negSucc 6265546190, Int.negSucc 12656620794, Int.ofNat 15421832436,
    Int.ofNat 40839600808, Int.ofNat 29615128450, Int.ofNat 11925700775, Int.negSucc 8157200188, Int.negSucc 22295430435, Int.negSucc 19366056737, Int.negSucc 13702936981, Int.negSucc 7633083578,
    Int.negSucc 3133487923, Int.negSucc 1336213020, Int.negSucc 351908724, Int.negSucc 120746474, Int.negSucc 20397161, Int.negSucc 5756167, Int.negSucc 576492, Int.negSucc 135274
]
]

private def c2_HH_6_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 461057746326763, Int.negSucc 1009846035466229, Int.ofNat 1265301851603965, Int.negSucc 1662192038790906, Int.ofNat 2147280851583530, Int.negSucc 2633885650034430, Int.ofNat 3004062828221507, Int.negSucc 3127640419156455,
    Int.ofNat 2898325151633031, Int.negSucc 2279804484774574, Int.ofNat 1342493090257404, Int.negSucc 269120247609321, Int.negSucc 686995957038237, Int.ofNat 1285295129415967, Int.negSucc 1393217750023890, Int.ofNat 1047377103078959,
    Int.negSucc 443796015731504, Int.negSucc 146569033060898, Int.ofNat 498988433353415, Int.negSucc 529927041220738, Int.ofNat 315919923214398, Int.negSucc 28970628932544, Int.negSucc 168177646020928, Int.ofNat 204495169052748,
    Int.negSucc 115665768993139, Int.negSucc 4238124005004, Int.ofNat 74171988455930, Int.negSucc 70360799701973, Int.ofNat 23220539136927, Int.ofNat 19971915075609, Int.negSucc 31728232945908, Int.ofNat 16249937601760,
    Int.ofNat 4616390574866, Int.negSucc 13449457469645, Int.ofNat 8294571634994, Int.ofNat 1245555866024, Int.negSucc 5957334833486, Int.ofNat 3866867029134, Int.ofNat 579425675894, Int.negSucc 2747994463487,
    Int.ofNat 1679533834433, Int.ofNat 453030637418, Int.negSucc 1275434357318, Int.ofNat 618246180468, Int.ofNat 416354101877, Int.negSucc 628906923577, Int.ofNat 142720434861, Int.ofNat 331924837964,
    Int.negSucc 349710018689, Int.negSucc 26899464301, Int.ofNat 230548276636, Int.negSucc 193512355099, Int.negSucc 38600700139, Int.ofNat 170681727373, Int.negSucc 72571307538, Int.negSucc 8726642802,
    Int.ofNat 106511866418, Int.negSucc 30198857953, Int.negSucc 48968012568, Int.ofNat 608205940, Int.negSucc 16197345547, Int.negSucc 22631799863, Int.ofNat 6282808880, Int.ofNat 27823295984,
    Int.ofNat 31461013501, Int.ofNat 30160645568, Int.ofNat 5457172824, Int.negSucc 17344703735, Int.negSucc 20515512715, Int.negSucc 18826837842, Int.negSucc 11711461268, Int.negSucc 5553020515,
    Int.negSucc 2574358778, Int.negSucc 752407551, Int.negSucc 278307661, Int.negSucc 51061048, Int.negSucc 15483922, Int.negSucc 1660731, Int.negSucc 418383, Int.negSucc 20303
],
  [
    Int.negSucc 1207117171168338, Int.ofNat 2408045113264214, Int.negSucc 2382202755296840, Int.ofNat 2315454284951886, Int.negSucc 2175928471879771, Int.ofNat 1927727944763059, Int.negSucc 1542808704114264, Int.ofNat 1016252919819684,
    Int.negSucc 381572173210046, Int.negSucc 282250999604565, Int.ofNat 859322147917466, Int.negSucc 1225623321898523, Int.ofNat 1292267667829768, Int.negSucc 1047700937746972, Int.ofNat 576833839698164, Int.negSucc 40966663240860,
    Int.negSucc 380182657892370, Int.ofNat 561475417555828, Int.negSucc 483952247545541, Int.ofNat 236848785922821, Int.ofNat 33771577309364, Int.negSucc 200947184079968, Int.ofNat 215917550378402, Int.negSucc 117431925501270,
    Int.negSucc 7283496163841, Int.ofNat 82028889281736, Int.negSucc 81551521663171, Int.ofNat 32598990151574, Int.ofNat 17553352122899, Int.negSucc 36707628271472, Int.ofNat 23848273566549, Int.ofNat 257498160236,
    Int.negSucc 14573060403661, Int.ofNat 12501699591336, Int.negSucc 1918880680054, Int.negSucc 5975913167842, Int.ofNat 6025815638610, Int.negSucc 1260136994152, Int.negSucc 2657279390079, Int.ofNat 2811088701593,
    Int.negSucc 499680720217, Int.negSucc 1289125090578, Int.ofNat 1247381464048, Int.negSucc 26199815067, Int.negSucc 732278957316, Int.ofNat 522837406157, Int.ofNat 150168524905, Int.negSucc 482699676095,
    Int.ofNat 203448746842, Int.ofNat 161433085292, Int.negSucc 312108284637, Int.ofNat 87523315963, Int.ofNat 145947017262, Int.negSucc 152140203480, Int.ofNat 53341527051, Int.ofNat 109167181684,
    Int.negSucc 52047025564, Int.negSucc 8812993073, Int.ofNat 2993965201, Int.negSucc 40061920428, Int.negSucc 18823122979, Int.ofNat 4413754163, Int.ofNat 6205327557, Int.ofNat 24227469859,
    Int.ofNat 42552789246, Int.ofNat 19652902810, Int.negSucc 5606609893, Int.negSucc 17024508730, Int.negSucc 22989525882, Int.negSucc 16240120739, Int.negSucc 9113963176, Int.negSucc 4604092949,
    Int.negSucc 1509065572, Int.negSucc 601766023, Int.negSucc 120605366, Int.negSucc 39274883, Int.negSucc 4527450, Int.negSucc 1223362, Int.negSucc 63077, Int.negSucc 14255
],
  [
    Int.ofNat 249274366941715, Int.negSucc 466277772425305, Int.ofNat 369363246332809, Int.negSucc 208637868764588, Int.negSucc 11543452392357, Int.ofNat 279043121132758, Int.negSucc 569838023003259, Int.ofNat 845518073646899,
    Int.negSucc 1055632193000253, Int.ofNat 1146627018887447, Int.negSucc 1077770001070720, Int.ofNat 839941517568770, Int.negSucc 469608587277202, Int.ofNat 48739842843306, Int.ofNat 315123580537020, Int.negSucc 525032075573683,
    Int.ofNat 533865097707595, Int.negSucc 366616645885225, Int.ofNat 112166968556110, Int.ofNat 116144608607269, Int.negSucc 231756310170485, Int.ofNat 212351515208888, Int.negSucc 101825843545847, Int.negSucc 21608902976336,
    Int.ofNat 92310250436438, Int.negSucc 89266544691657, Int.ofNat 37747675053844, Int.ofNat 16855168754546, Int.negSucc 41044016726714, Int.ofNat 30478087388674, Int.negSucc 4212821480774, Int.negSucc 14831435427226,
    Int.ofNat 16264305204059, Int.negSucc 5609731696906, Int.negSucc 5076011597955, Int.ofNat 7805950069445, Int.negSucc 3538536151737, Int.negSucc 1853411776958, Int.ofNat 3664372980493, Int.negSucc 1767255893615,
    Int.negSucc 826661386265, Int.ofNat 1719224880854, Int.negSucc 699057561686, Int.negSucc 536483476874, Int.ofNat 840765622213, Int.negSucc 209962665819, Int.negSucc 432681923853, Int.ofNat 429915181266,
    Int.negSucc 42424172829, Int.negSucc 320035910255, Int.ofNat 236897873710, Int.ofNat 19922615498, Int.negSucc 176137469448, Int.ofNat 151622920461, Int.ofNat 44774658336, Int.negSucc 69556038882,
    Int.ofNat 64602956303, Int.negSucc 6050779496, Int.negSucc 67650572959, Int.negSucc 5800994280, Int.ofNat 3507620472, Int.negSucc 14167112253, Int.ofNat 14447051053, Int.ofNat 43210241262,
    Int.ofNat 28729392206, Int.ofNat 11657752544, Int.negSucc 8014088235, Int.negSucc 24139000912, Int.negSucc 20022814280, Int.negSucc 13789617121, Int.negSucc 7617084773, Int.negSucc 2837212622,
    Int.negSucc 1219967263, Int.negSucc 268921109, Int.negSucc 93992922, Int.negSucc 11693014, Int.negSucc 3385912, Int.negSucc 185989, Int.negSucc 45046, Int.ofNat 0
],
  [
    Int.ofNat 422648624529213, Int.negSucc 854773224687500, Int.ofNat 880784609646059, Int.negSucc 916065906264379, Int.ofNat 948384472770242, Int.negSucc 961016622428569, Int.ofNat 934329333650638, Int.negSucc 849300694157614,
    Int.ofNat 693116103337338, Int.negSucc 466044404471286, Int.ofNat 187440812179664, Int.ofNat 102683153861589, Int.negSucc 349478701760459, Int.ofNat 497881783889191, Int.negSucc 512237434370749, Int.ofNat 393950850173958,
    Int.negSucc 186854612537163, Int.negSucc 34731066017856, Int.ofNat 194175590146496, Int.negSucc 243989007542046, Int.ofNat 185971970603084, Int.negSucc 67049044767966, Int.negSucc 46459937783600, Int.ofNat 103665599593374,
    Int.negSucc 91913547740148, Int.ofNat 36832424075832, Int.ofNat 19448510351360, Int.negSucc 45315448942330, Int.ofNat 35548620878268, Int.negSucc 7713097609090, Int.negSucc 14873607287529, Int.ofNat 19428239099077,
    Int.negSucc 9257011437071, Int.negSucc 3595245584063, Int.ofNat 9062311419696, Int.negSucc 5902463122813, Int.negSucc 493653645481, Int.ofNat 4084040889824, Int.negSucc 3109710232884, Int.ofNat 48925520803,
    Int.ofNat 1899760747945, Int.negSucc 1448617000209, Int.negSucc 57421975546, Int.ofNat 990468815590, Int.negSucc 656850586564, Int.negSucc 189536722055, Int.ofNat 576523316169, Int.negSucc 329292474629,
    Int.negSucc 203618207304, Int.ofNat 355963949635, Int.negSucc 170356967082, Int.negSucc 129021988353, Int.ofNat 241252705174, Int.negSucc 62475817603, Int.negSucc 58457302865, Int.ofNat 133742737443,
    Int.negSucc 30082440284, Int.negSucc 72432326122, Int.ofNat 8862214287, Int.negSucc 9963548914, Int.negSucc 24502572249, Int.ofNat 10638368825, Int.ofNat 30697822830, Int.ofNat 28808180003,
    Int.ofNat 30257741720, Int.ofNat 5111187353, Int.negSucc 20116715807, Int.negSucc 21296265089, Int.negSucc 19096067345, Int.negSucc 11596642886, Int.negSucc 4994345551, Int.negSucc 2316524571,
    Int.negSucc 566238794, Int.negSucc 212316134, Int.negSucc 28637052, Int.negSucc 8879460, Int.negSucc 521168, Int.negSucc 135139, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 285010098811014, Int.ofNat 560549473214460, Int.negSucc 531222864927425, Int.ofNat 479591888900999, Int.negSucc 402505223333287, Int.ofNat 297606056200092, Int.negSucc 165322760028116, Int.ofNat 11239587810305,
    Int.ofNat 152041998231218, Int.negSucc 304285504487670, Int.ofNat 419834744702445, Int.negSucc 472884144144568, Int.ofNat 445931096699378, Int.negSucc 338299826310746, Int.ofNat 171740275716559, Int.ofNat 12000873718481,
    Int.negSucc 162132192095073, Int.ofNat 237024687474067, Int.negSucc 220971480267315, Int.ofNat 132362227578432, Int.negSucc 15982122328470, Int.negSucc 76776708351268, Int.ofNat 111960716774651, Int.negSucc 87023764124293,
    Int.ofNat 28491553788820, Int.ofNat 26092850194143, Int.negSucc 49679188051205, Int.ofNat 38510748598060, Int.negSucc 9273613939799, Int.negSucc 15448943532115, Int.ofNat 22083037954341, Int.negSucc 12415310206916,
    Int.negSucc 1992836820966, Int.ofNat 9863974688769, Int.negSucc 8092793313180, Int.ofNat 1185924719572, Int.ofNat 4040323859957, Int.negSucc 4310477664759, Int.ofNat 1200242422008, Int.ofNat 1712582371643,
    Int.negSucc 2095332135093, Int.ofNat 619911408941, Int.ofNat 889119542174, Int.negSucc 1048231677555, Int.ofNat 199947824694, Int.ofNat 562373254057, Int.negSucc 596345734571, Int.ofNat 19326726998,
    Int.ofNat 373776168637, Int.negSucc 353049103380, Int.negSucc 6466306240, Int.ofNat 259981395192, Int.negSucc 172293149571, Int.ofNat 7825005706, Int.ofNat 155918776359, Int.negSucc 70673347341,
    Int.negSucc 32098598533, Int.ofNat 18693327174, Int.negSucc 43253815283, Int.negSucc 21581724900, Int.ofNat 15315415532, Int.ofNat 9429532540, Int.ofNat 21296306602, Int.ofNat 44101535208,
    Int.ofNat 18331814543, Int.negSucc 9632406181, Int.negSucc 18266520273, Int.negSucc 23921572824, Int.negSucc 16117390221, Int.negSucc 8215827613, Int.negSucc 4113082037, Int.negSucc 1125979213,
    Int.negSucc 452722874, Int.negSucc 66559940, Int.negSucc 22083813, Int.negSucc 1389504, Int.negSucc 385396, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 79139959876947, Int.ofNat 166193553094596, Int.negSucc 189319112138294, Int.ofNat 225840351889625, Int.negSucc 272230698437644, Int.ofNat 322992006252146, Int.negSucc 370188170701003, Int.ofNat 403839791875394,
    Int.negSucc 412753605993734, Int.ofNat 386916127522278, Int.negSucc 320408336933026, Int.ofNat 215225801526555, Int.negSucc 83509252578833, Int.negSucc 52252458985164, Int.ofNat 163754157896252, Int.negSucc 224571979042480,
    Int.ofNat 220390225885804, Int.negSucc 155993228037142, Int.ofNat 56429715825343, Int.ofNat 41445861491936, Int.negSucc 103031722730691, Int.ofNat 110989308122510, Int.negSucc 72000310105138, Int.ofNat 12454391808314,
    Int.ofNat 36185117731576, Int.negSucc 53388490929229, Int.ofNat 38578233273386, Int.negSucc 8068639047682, Int.negSucc 17192136805462, Int.ofNat 24364449608919, Int.negSucc 14714462694542, Int.negSucc 799785359039,
    Int.ofNat 10484151219617, Int.negSucc 9996113909081, Int.ofNat 2912884160974, Int.ofNat 3671999550672, Int.negSucc 5287696013205, Int.ofNat 2476786967544, Int.ofNat 1190097732472, Int.negSucc 2541820863798,
    Int.ofNat 1402842410157, Int.ofNat 520509833410, Int.negSucc 1287501896017, Int.ofNat 674981581541, Int.ofNat 348226279999, Int.negSucc 762423569658, Int.ofNat 318839325765, Int.ofNat 248314183527,
    Int.negSucc 473615049814, Int.ofNat 181584499378, Int.ofNat 176372214286, Int.negSucc 253534238202, Int.ofNat 130055791920, Int.ofNat 113882203621, Int.negSucc 117282343244, Int.ofNat 49137183270,
    Int.ofNat 17174148628, Int.negSucc 85087665546, Int.negSucc 7668824471, Int.ofNat 19902321428, Int.negSucc 12394095193, Int.ofNat 13413135721, Int.ofNat 47685715153, Int.ofNat 26370657825,
    Int.ofNat 6680223927, Int.negSucc 10076924773, Int.negSucc 26545792803, Int.negSucc 20187400170, Int.negSucc 12594773927, Int.negSucc 6811451177, Int.negSucc 2114224291, Int.negSucc 911121482,
    Int.negSucc 146919595, Int.negSucc 52126919, Int.negSucc 3528645, Int.negSucc 1046075, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 172510574234136, Int.negSucc 344065093345398, Int.ofNat 340655450550659, Int.negSucc 332971457899256, Int.ofNat 318342984862382, Int.negSucc 293362104212852, Int.ofNat 254784564685722, Int.negSucc 200202981905547,
    Int.ofNat 129550779732437, Int.negSucc 46050233531862, Int.negSucc 42603411245660, Int.ofNat 124716302239831, Int.negSucc 185919288635447, Int.ofNat 212969043311028, Int.negSucc 197927509474034, Int.ofNat 142825396853086,
    Int.negSucc 61064186670481, Int.negSucc 24505861239844, Int.ofNat 88845853425516, Int.negSucc 113553193683566, Int.ofNat 94999177446070, Int.negSucc 45986535786941, Int.negSucc 9440637962788, Int.ofNat 47313332116592,
    Int.negSucc 54654523996593, Int.ofNat 34761102662148, Int.negSucc 3621264305840, Int.negSucc 20297565050568, Int.ofNat 26184321321907, Int.negSucc 15769255423593, Int.negSucc 510071613925, Int.ofNat 11229159363828,
    Int.negSucc 11557410862584, Int.ofNat 4390999466844, Int.ofNat 3225341434490, Int.negSucc 6057773426789, Int.ofNat 3716053953493, Int.ofNat 476549596593, Int.negSucc 2782081700122, Int.ofNat 2185426891854,
    Int.negSucc 39218674221, Int.negSucc 1352389422214, Int.ofNat 1157158727133, Int.negSucc 24274468889, Int.negSucc 796852255105, Int.ofNat 637892663277, Int.ofNat 1770350722, Int.negSucc 506797800961,
    Int.ofNat 392605553966, Int.ofNat 9760369353, Int.negSucc 283230260929, Int.ofNat 269458008944, Int.ofNat 19947431733, Int.negSucc 141333431647, Int.ofNat 139525184463, Int.negSucc 5027327095,
    Int.negSucc 108173852670, Int.ofNat 12989367558, Int.ofNat 8833658013, Int.negSucc 27047406932, Int.ofNat 13917411471, Int.ofNat 38849493008, Int.ofNat 25677280975, Int.ofNat 25742136396,
    Int.ofNat 2155521468, Int.negSucc 24981763929, Int.negSucc 22278682085, Int.negSucc 17917645539, Int.negSucc 10481424955, Int.negSucc 3746920625, Int.negSucc 1729834760, Int.negSucc 308159229,
    Int.negSucc 116845443, Int.negSucc 8543906, Int.negSucc 2705368, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 35202895138388, Int.ofNat 66374097445183, Int.negSucc 54190895070779, Int.ofNat 34000081117090, Int.negSucc 6044835026032, Int.negSucc 28663883105003, Int.ofNat 68316302748060, Int.negSucc 109586141515659,
    Int.ofNat 147846687217168, Int.negSucc 176998297502548, Int.ofNat 190673167119304, Int.negSucc 183248993691117, Int.ofNat 152211439329238, Int.negSucc 99588971121848, Int.ofNat 33464828672489, Int.ofNat 33175025197423,
    Int.negSucc 84869277834500, Int.ofNat 108850083105183, Int.negSucc 99619440030884, Int.ofNat 62405112494366, Int.negSucc 11923877482661, Int.negSucc 32598708449394, Int.ofNat 55460965005578, Int.negSucc 51119160416045,
    Int.ofNat 26301202611198, Int.ofNat 3904788026126, Int.negSucc 24320569180091, Int.ofNat 27124963202887, Int.negSucc 15203497752129, Int.negSucc 1458386979086, Int.ofNat 12290389517299, Int.negSucc 12731555804363,
    Int.ofNat 5377470379745, Int.ofNat 2939583845185, Int.negSucc 6675979493448, Int.ofNat 4789864645949, Int.negSucc 266257734593, Int.negSucc 2852510033892, Int.ofNat 2868584403958, Int.negSucc 681701158930,
    Int.negSucc 1251447206072, Int.ofNat 1560080393081, Int.negSucc 472284592863, Int.negSucc 692555895054, Int.ofNat 896840833972, Int.negSucc 306065955275, Int.negSucc 435466918272, Int.ofNat 560123153706,
    Int.negSucc 197759599235, Int.negSucc 237373276761, Int.ofNat 370482212476, Int.negSucc 104154996144, Int.negSucc 109240064138, Int.ofNat 202313141918, Int.negSucc 56210442620, Int.negSucc 87670443862,
    Int.ofNat 36110505754, Int.negSucc 27951607957, Int.negSucc 30470442146, Int.ofNat 25796626799, Int.ofNat 20022353841, Int.ofNat 17547120241, Int.ofNat 42602846649, Int.ofNat 14931194748,
    Int.negSucc 17658689606, Int.negSucc 20693548234, Int.negSucc 23504928582, Int.negSucc 14902618506, Int.negSucc 6262812073, Int.negSucc 3095507644, Int.negSucc 614459643, Int.negSucc 248840055,
    Int.negSucc 19742543, Int.negSucc 6673241, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 73355115072346, Int.ofNat 148025769285077, Int.negSucc 151599313797292, Int.ofNat 156739618363895, Int.negSucc 161986778099553, Int.ofNat 165566229873869, Int.negSucc 165036195801530, Int.ofNat 157964742823531,
    Int.negSucc 141894424571417, Int.ofNat 115417060215579, Int.negSucc 78464189363495, Int.ofNat 33469667131507, Int.ofNat 14730870563255, Int.negSucc 58781363424210, Int.ofNat 90524829388042, Int.negSucc 102765277181524,
    Int.ofNat 92257527571904, Int.negSucc 61385291646896, Int.ofNat 18861025925408, Int.ofNat 22577260479225, Int.negSucc 50143127361872, Int.ofNat 56056733773856, Int.negSucc 40854562788520, Int.ofNat 13307967314845,
    Int.ofNat 13427378455894, Int.negSucc 28129462944785, Int.ofNat 26444624377927, Int.negSucc 12672342527085, Int.negSucc 3780968682886, Int.ofNat 13697270732777, Int.negSucc 13441169611554, Int.ofNat 5690405595836,
    Int.ofNat 3023327220194, Int.negSucc 7241988570060, Int.ofNat 5643457198003, Int.negSucc 908731112511, Int.negSucc 2834846049474, Int.ofNat 3423928070431, Int.negSucc 1328375593678, Int.negSucc 1015666755830,
    Int.ofNat 1843579355916, Int.negSucc 937614902325, Int.negSucc 457321137303, Int.ofNat 1044325686166, Int.negSucc 627954879402, Int.negSucc 251215895612, Int.ofNat 636990247467, Int.negSucc 415609854049,
    Int.negSucc 102826955692, Int.ofNat 399830376979, Int.negSucc 241455928561, Int.negSucc 8528287318, Int.ofNat 218743838578, Int.negSucc 132317148854, Int.negSucc 20187414548, Int.ofNat 54889359512,
    Int.negSucc 83655086690, Int.negSucc 21995330784, Int.ofNat 41271086930, Int.negSucc 3056994983, Int.ofNat 8951393911, Int.ofNat 52151770545, Int.ofNat 23279134034, Int.negSucc 4254911413,
    Int.negSucc 14302203824, Int.negSucc 28144702781, Int.negSucc 19407891993, Int.negSucc 9861111009, Int.negSucc 5213701955, Int.negSucc 1165133818, Int.negSucc 503635931, Int.negSucc 43572524,
    Int.negSucc 15714407, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51033301467039, Int.negSucc 100609669541222, Int.ofNat 96232134156291, Int.negSucc 88512502023467, Int.ofNat 77124741227478, Int.negSucc 61551547380211, Int.ofNat 41717592405172, Int.negSucc 17812439863745,
    Int.negSucc 9012884187614, Int.ofNat 36866870852841, Int.negSucc 62644540506000, Int.ofNat 82687199951824, Int.negSucc 92978997474519, Int.ofNat 90530844960738, Int.negSucc 74169600504818, Int.ofNat 45909422222551,
    Int.negSucc 10954038334665, Int.negSucc 22775746501053, Int.ofNat 46888448682421, Int.negSucc 55107982828087, Int.ofNat 45953826845780, Int.negSucc 23781601554584, Int.negSucc 2503421629912, Int.ofNat 22734516961106,
    Int.negSucc 29977230895566, Int.ofNat 23231992100596, Int.negSucc 7975295206670, Int.negSucc 7312571474966, Int.ofNat 15215246971101, Int.negSucc 13475603223843, Int.ofNat 5140767039015, Int.ofNat 3643998651407,
    Int.negSucc 7848105765162, Int.ofNat 6235020156994, Int.negSucc 1314509371019, Int.negSucc 2858959222646, Int.ofNat 3887600952870, Int.negSucc 1914515826707, Int.negSucc 726762834532, Int.ofNat 2034099284541,
    Int.negSucc 1388516293060, Int.negSucc 136519440953, Int.ofNat 1090408385291, Int.negSucc 936903740439, Int.ofNat 19803139965, Int.ofNat 622463861822, Int.negSucc 623715670647, Int.ofNat 101217161409,
    Int.ofNat 359852800213, Int.negSucc 372902503843, Int.ofNat 139122130042, Int.ofNat 189418045552, Int.negSucc 209786245769, Int.ofNat 74545109925, Int.ofNat 56804141626, Int.negSucc 135310852823,
    Int.negSucc 1723076343, Int.ofNat 44316165690, Int.negSucc 24331799956, Int.ofNat 9403401460, Int.ofNat 51228439163, Int.ofNat 23101075628, Int.ofNat 13712311825, Int.negSucc 3453189774,
    Int.negSucc 30218236260, Int.negSucc 22820992134, Int.negSucc 14601682002, Int.negSucc 8247634134, Int.negSucc 2101408998, Int.negSucc 968848774, Int.negSucc 91922038, Int.negSucc 35357417,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16840452783370, Int.negSucc 34923995403983, Int.ofNat 38694165499163, Int.negSucc 44635382812115, Int.ofNat 52417999316908, Int.negSucc 61221107594856, Int.ofNat 70143107374587, Int.negSucc 77729143974283,
    Int.ofNat 82479947273041, Int.negSucc 82574666293093, Int.ofNat 76605718637730, Int.negSucc 63586951893284, Int.ofNat 43829805956664, Int.negSucc 18967931773085, Int.negSucc 7600005690015, Int.ofNat 31369842959005,
    Int.negSucc 47439973492247, Int.ofNat 52084832520492, Int.negSucc 44116691632861, Int.ofNat 25832150835810, Int.negSucc 2872799918680, Int.negSucc 17503275330460, Int.ofNat 28761472451703, Int.negSucc 27996550777757,
    Int.ofNat 16887220991580, Int.negSucc 1392649539034, Int.negSucc 11413896850126, Int.ofNat 16264638415916, Int.negSucc 12488465849190, Int.ofNat 3576606064445, Int.ofNat 4836907683839, Int.negSucc 8466512523089,
    Int.ofNat 6473606866576, Int.negSucc 1344506496629, Int.negSucc 3037551681008, Int.ofNat 4284217051525, Int.negSucc 2365829455462, Int.negSucc 492114370321, Int.ofNat 2178168333453, Int.negSucc 1787082946802,
    Int.ofNat 196112712699, Int.ofNat 1074973316445, Int.negSucc 1205083352109, Int.ofNat 319133430478, Int.ofNat 541280756462, Int.negSucc 794553282219, Int.ofNat 329182466676, Int.ofNat 266849217211,
    Int.negSucc 469635635489, Int.ofNat 294495503147, Int.ofNat 119099755597, Int.negSucc 254977642667, Int.ofNat 170383587151, Int.ofNat 26718889261, Int.negSucc 157863127945, Int.ofNat 30576618520,
    Int.ofNat 20676588804, Int.negSucc 39806704794, Int.ofNat 24788555533, Int.ofNat 39897885381, Int.ofNat 14031852806, Int.ofNat 32968497361, Int.ofNat 9404311367, Int.negSucc 28071480993,
    Int.negSucc 23603419867, Int.negSucc 20283620242, Int.negSucc 12215903468, Int.negSucc 3605212197, Int.negSucc 1771369808, Int.negSucc 185494088, Int.negSucc 76072018, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 35627105631917, Int.ofNat 71101191893368, Int.negSucc 70455944498392, Int.ofNat 69161702452236, Int.negSucc 66717490891926, Int.ofNat 62705794029506, Int.negSucc 56483349563107, Int.ofNat 47654896287880,
    Int.negSucc 35869173310529, Int.ofNat 21324041314377, Int.negSucc 4632394991145, Int.negSucc 12788868917011, Int.ofNat 28977262506423, Int.negSucc 41447410121413, Int.ofNat 47807848001894, Int.negSucc 46325756826862,
    Int.ofNat 36687164948028, Int.negSucc 20523844219893, Int.ofNat 1339753939084, Int.ofNat 16038616879736, Int.negSucc 27031286350781, Int.ofNat 28662578108841, Int.negSucc 21153495422558, Int.ofNat 7745091679569,
    Int.ofNat 6023582727872, Int.negSucc 14963908601755, Int.ofNat 16059343098509, Int.negSucc 10157425206063, Int.ofNat 1019238842207, Int.ofNat 6438327507570, Int.negSucc 8926706608235, Int.ofNat 6240934243304,
    Int.negSucc 917669814516, Int.negSucc 3414445690766, Int.ofNat 4601734332607, Int.negSucc 2623970007866, Int.negSucc 385565949325, Int.ofNat 2309101787428, Int.negSucc 2100891409477, Int.ofNat 483770413994,
    Int.ofNat 1026754600101, Int.negSucc 1410480161213, Int.ofNat 598487419325, Int.ofNat 413018188493, Int.negSucc 901234124808, Int.ofNat 543222535492, Int.ofNat 129074568118, Int.negSucc 506442814283,
    Int.ofNat 430740453336, Int.ofNat 8807007591, Int.negSucc 246179604573, Int.ofNat 252139284793, Int.negSucc 42513596699, Int.negSucc 140297392940, Int.ofNat 72621146062, Int.negSucc 31434127991,
    Int.negSucc 47400318331, Int.ofNat 51959814786, Int.ofNat 20986114212, Int.ofNat 1049250866, Int.ofNat 49411263479, Int.ofNat 19948610694, Int.negSucc 20576345109, Int.negSucc 20288177845,
    Int.negSucc 26341935048, Int.negSucc 16862185284, Int.negSucc 5883189655, Int.negSucc 3077153629, Int.negSucc 358281361, Int.negSucc 156618861, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6612061751380, Int.negSucc 12459675512659, Int.ofNat 10233541979299, Int.negSucc 6485972015025, Int.ofNat 1324826174122, Int.ofNat 5193081743601, Int.negSucc 12755537193728, Int.ofNat 20978671551488,
    Int.negSucc 29140390549906, Int.ofNat 36376438193430, Int.negSucc 41553446190753, Int.ofNat 43556621651672, Int.negSucc 41399772306936, Int.ofNat 34603961270336, Int.negSucc 23468448142240, Int.ofNat 9267453514231,
    Int.ofNat 5697792561302, Int.negSucc 18569334170210, Int.ofNat 26427008887823, Int.negSucc 27435976443972, Int.ofNat 21331990315921, Int.negSucc 10160242534900, Int.negSucc 2556981083587, Int.ofNat 12493940383407,
    Int.negSucc 16596728850602, Int.ofNat 13897270545983, Int.negSucc 6382231126140, Int.negSucc 2257342304690, Int.ofNat 8091186211570, Int.negSucc 8968935343723, Int.ofNat 5420078967683, Int.negSucc 20338514850,
    Int.negSucc 3974562795111, Int.ofNat 4814968964044, Int.negSucc 2653648276590, Int.negSucc 447228640583, Int.ofNat 2462105438669, Int.negSucc 2331942512328, Int.ofNat 698457632936, Int.ofNat 973179791949,
    Int.negSucc 1562787280970, Int.ofNat 845102606299, Int.ofNat 255962003203, Int.negSucc 946136405570, Int.ofNat 733583816077, Int.negSucc 46603747389, Int.negSucc 483644078844, Int.ofNat 544700139636,
    Int.negSucc 135079100625, Int.negSucc 188047767040, Int.ofNat 316948453560, Int.negSucc 140750985343, Int.negSucc 89807039702, Int.ofNat 115386092905, Int.negSucc 98747121200, Int.negSucc 44735780228,
    Int.ofNat 78488335625, Int.negSucc 1878310493, Int.negSucc 6779855623, Int.ofNat 59579734003, Int.ofNat 23377480978, Int.negSucc 7686624208, Int.negSucc 12159349005, Int.negSucc 31820879725,
    Int.negSucc 21536984564, Int.negSucc 9130075163, Int.negSucc 5076083616, Int.negSucc 662762712, Int.negSucc 308762897, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17325037643354, Int.negSucc 34873574340934, Int.ofNat 35546873228451, Int.negSucc 36492729068745, Int.ofNat 37531707924960, Int.negSucc 38310923195082, Int.ofNat 38471344951299, Int.negSucc 37532573750883,
    Int.ofNat 35059701594011, Int.negSucc 30652907155735, Int.ofNat 24109553846107, Int.negSucc 15531143496640, Int.ofNat 5403604515100, Int.ofNat 5265227676682, Int.negSucc 15131893471676, Int.ofNat 22513144764556,
    Int.negSucc 25994108335988, Int.ofNat 24552030104759, Int.negSucc 18367395845028, Int.ofNat 8615635895529, Int.ofNat 2184765235878, Int.negSucc 11254123744919, Int.ofNat 15938150357374, Int.negSucc 15156269493114,
    Int.ofNat 9499916172147, Int.negSucc 1487737950503, Int.negSucc 5676178010915, Int.ofNat 9259107247174, Int.negSucc 8277318582149, Int.ofNat 3915140869571, Int.ofNat 1303012497362, Int.negSucc 4634094417739,
    Int.ofNat 4862482939695, Int.negSucc 2406236963941, Int.negSucc 718202546889, Int.ofNat 2670752195068, Int.negSucc 2491555627192, Int.ofNat 809037106266, Int.ofNat 963773463710, Int.negSucc 1695110209087,
    Int.ofNat 1057070208119, Int.ofNat 105552484738, Int.negSucc 964388877632, Int.ofNat 903438596071, Int.negSucc 236499544635, Int.negSucc 427103367170, Int.ofNat 641675503369, Int.negSucc 291665134760,
    Int.negSucc 103673969096, Int.ofNat 362977574431, Int.negSucc 243562735583, Int.negSucc 21407156511, Int.ofNat 143335200390, Int.negSucc 161345761896, Int.negSucc 27664458786, Int.ofNat 88914309178,
    Int.negSucc 26263485962, Int.negSucc 526200035, Int.ofNat 61916395595, Int.ofNat 16660224775, Int.ofNat 9294351646, Int.ofNat 39119126, Int.negSucc 35480721260, Int.negSucc 25157867583,
    Int.negSucc 13470190417, Int.negSucc 7944181465, Int.negSucc 1174802885, Int.negSucc 583218806, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11615148797889, Int.ofNat 22923059186723, Int.negSucc 21993404367376, Int.ofNat 20374681268005, Int.negSucc 18005496454971, Int.ofNat 14788496793413, Int.negSucc 10698078015533, Int.ofNat 5721525155510,
    Int.negSucc 25620069000, Int.negSucc 6153564653122, Int.ofNat 12297948980401, Int.negSucc 17832693645483, Int.ofNat 21917134954345, Int.negSucc 23858874814930, Int.ofNat 22945798893869, Int.negSucc 19034497425173,
    Int.ofNat 12328445468582, Int.negSucc 3919464607531, Int.negSucc 4750033524306, Int.ofNat 11705766174860, Int.negSucc 15404070246715, Int.ofNat 14828584825244, Int.negSucc 10347951240366, Int.ofNat 3393385430694,
    Int.ofNat 3615302468010, Int.negSucc 8346266449278, Int.ofNat 9313623357829, Int.negSucc 6572901975965, Int.ofNat 1745726538960, Int.ofNat 2884038448944, Int.negSucc 5198641868157, Int.ofNat 4611058375573,
    Int.negSucc 1820517267895, Int.negSucc 1218513712537, Int.ofNat 2923602481740, Int.negSucc 2551551901161, Int.ofNat 770590703050, Int.ofNat 1048523040554, Int.negSucc 1826162959560, Int.ofNat 1213642576589,
    Int.ofNat 5459132703, Int.negSucc 991886632640, Int.ofNat 1048036081477, Int.negSucc 404543833974, Int.negSucc 364717845161, Int.ofNat 718559388650, Int.negSucc 434456125453, Int.negSucc 13130852993,
    Int.ofNat 383298784631, Int.negSucc 327826675310, Int.ofNat 55306936242, Int.ofNat 141926422682, Int.negSucc 205518707290, Int.ofNat 7927105235, Int.ofNat 73864727004, Int.negSucc 51330072739,
    Int.ofNat 23445647729, Int.ofNat 57036630741, Int.ofNat 636685410, Int.ofNat 27966541638, Int.ofNat 13728983608, Int.negSucc 36059785426, Int.negSucc 26322463791, Int.negSucc 18884794313,
    Int.negSucc 11779069318, Int.negSucc 1996444224, Int.negSucc 1056098919, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5006871097087, Int.ofNat 10267252770073, Int.negSucc 11064334940472, Int.ofNat 12307436867594, Int.negSucc 13967015210255, Int.ofNat 15856912172366, Int.negSucc 17851333208068, Int.ofNat 19639815366867,
    Int.negSucc 20987632025821, Int.ofNat 21478637246612, Int.negSucc 20852095222505, Int.ofNat 18743087897568, Int.negSucc 15109278026919, Int.ofNat 9946522694056, Int.negSucc 3755016696072, Int.negSucc 2859338876129,
    Int.ofNat 8805623265191, Int.negSucc 13127194225457, Int.ofNat 14791524843825, Int.negSucc 13453982158109, Int.ofNat 9244754813955, Int.negSucc 3275784170707, Int.negSucc 2927698727776, Int.ofNat 7543870849102,
    Int.negSucc 9286252137506, Int.ofNat 7791604009264, Int.negSucc 3831738588130, Int.negSucc 824927026005, Int.ofNat 4369494196809, Int.negSucc 5383986337412, Int.ofNat 3907776893048, Int.negSucc 882014039319,
    Int.negSucc 1890013934383, Int.ofNat 3145912158664, Int.negSucc 2448890941454, Int.ofNat 551984876792, Int.ofNat 1238325206483, Int.negSucc 1946605353894, Int.ofNat 1285508754960, Int.negSucc 17830829702,
    Int.negSucc 1040970760110, Int.ofNat 1159321575264, Int.negSucc 527170833145, Int.negSucc 310093211594, Int.ofNat 768654730368, Int.negSucc 550166307726, Int.ofNat 78136613950, Int.ofNat 373822463924,
    Int.negSucc 386760178091, Int.ofNat 138926325950, Int.ofNat 107729191889, Int.negSucc 230435043022, Int.ofNat 61666806934, Int.ofNat 35546550435, Int.negSucc 76233110366, Int.ofNat 60673891326,
    Int.ofNat 46751400218, Int.negSucc 19354716610, Int.ofNat 45620161770, Int.ofNat 24819282354, Int.negSucc 32646926964, Int.negSucc 23619015940, Int.negSucc 25144491445, Int.negSucc 16513453076,
    Int.negSucc 3254068885, Int.negSucc 1834277070, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 9255219185744, Int.negSucc 18476428325325, Int.ofNat 18276494255692, Int.negSucc 17943690679119, Int.ofNat 17315773337981, Int.negSucc 16378986104700, Int.ofNat 14930963006771, Int.negSucc 12961008060578,
    Int.ofNat 10293532584627, Int.negSucc 7019161615411, Int.ofNat 3104623381111, Int.ofNat 1131490311158, Int.negSucc 5472591787805, Int.ofNat 9323754705866, Int.negSucc 12269113552196, Int.ofNat 13643554329840,
    Int.negSucc 13187411115119, Int.ofNat 10673426805537, Int.negSucc 6516619677467, Int.ofNat 1350638969343, Int.ofNat 3669550653220, Int.negSucc 7426980388695, Int.ofNat 8958071626331, Int.negSucc 7902483136707,
    Int.ofNat 4715729396309, Int.negSucc 464871813112, Int.negSucc 3263383599501, Int.ofNat 5290285226825, Int.negSucc 4917356837663, Int.ofNat 2686257958899, Int.ofNat 329214709790, Int.negSucc 2590087257283,
    Int.ofNat 3226444626784, Int.negSucc 2128924942606, Int.ofNat 151952515895, Int.ofNat 1505135705857, Int.negSucc 2035424474625, Int.ofNat 1258421079702, Int.ofNat 43165007110, Int.negSucc 1112076884566,
    Int.ofNat 1240537987363, Int.negSucc 603525377236, Int.negSucc 271203580242, Int.ofNat 798781630781, Int.negSucc 643692679441, Int.ofNat 170488084149, Int.ofNat 344017805818, Int.negSucc 430510792284,
    Int.ofNat 228060182280, Int.ofNat 52222050902, Int.negSucc 243856793894, Int.ofNat 125600501175, Int.negSucc 14594756280, Int.negSucc 97999350930, Int.ofNat 100444083224, Int.ofNat 32435335846,
    Int.negSucc 35133100749, Int.ofNat 60265478127, Int.ofNat 28853034093, Int.negSucc 25044524688, Int.negSucc 16104838331, Int.negSucc 31775521392, Int.negSucc 21824868032, Int.negSucc 5089169169,
    Int.negSucc 3057128450, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1181557395259, Int.ofNat 2152507175136, Int.negSucc 1649613963397, Int.ofNat 728672855408, Int.ofNat 469952279920, Int.negSucc 2051866428827, Int.ofNat 3834195969623, Int.negSucc 5865366043110,
    Int.ofNat 7879582280824, Int.negSucc 9832974548670, Int.ofNat 11363815749356, Int.negSucc 12351893194833, Int.ofNat 12414895586031, Int.negSucc 11481911578109, Int.ofNat 9351970386838, Int.negSucc 6227116067936,
    Int.ofNat 2324371613212, Int.ofNat 1748544298641, Int.negSucc 5367013598832, Int.ofNat 7788288332835, Int.negSucc 8484409593899, Int.ofNat 7278644153319, Int.negSucc 4431390772459, Int.ofNat 771867199081,
    Int.ofNat 2711484448924, Int.negSucc 4884675344979, Int.ofNat 5227316803708, Int.negSucc 3657227448681, Int.ofNat 1032242865633, Int.ofNat 1626351942379, Int.negSucc 3128586569432, Int.ofNat 3043982404968,
    Int.negSucc 1562949253276, Int.negSucc 407055484452, Int.ofNat 1805913432504, Int.negSucc 2063795387075, Int.ofNat 1125959038646, Int.ofNat 195257244614, Int.negSucc 1212687227913, Int.ofNat 1299839160111,
    Int.negSucc 636489535037, Int.negSucc 264576437388, Int.ofNat 831517053051, Int.negSucc 723434528761, Int.ofNat 254838358626, Int.ofNat 314714807258, Int.negSucc 472715156692, Int.ofNat 314173878478,
    Int.negSucc 5146714747, Int.negSucc 252510154627, Int.ofNat 186348610831, Int.negSucc 64121417321, Int.negSucc 111185863015, Int.ofNat 131593677588, Int.ofNat 13903479924, Int.negSucc 39187028906,
    Int.ofNat 71400661768, Int.ofNat 22687391574, Int.negSucc 13959948201, Int.negSucc 3820874054, Int.negSucc 38090208358, Int.negSucc 27074241742, Int.negSucc 7639638334, Int.negSucc 4891405520,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5231180412112, Int.ofNat 10481531492655, Int.negSucc 10650363334619, Int.ofNat 10819628809267, Int.negSucc 11060987036090, Int.ofNat 11187918906553, Int.negSucc 11232206184110, Int.ofNat 10979378864664,
    Int.negSucc 10437124956018, Int.ofNat 9400266484453, Int.negSucc 7903203391013, Int.ofNat 5829558817427, Int.negSucc 3326970459422, Int.ofNat 467019195165, Int.ofNat 2422013419339, Int.negSucc 5053518708107,
    Int.ofNat 6990263158637, Int.negSucc 7900977179586, Int.ofNat 7535281199886, Int.negSucc 5874262516127, Int.ofNat 3212104535914, Int.negSucc 53832119779, Int.negSucc 2803201749457, Int.ofNat 4719494962322,
    Int.negSucc 5094838241388, Int.ofNat 3990589623704, Int.negSucc 1706902983567, Int.negSucc 792157375961, Int.ofNat 2718225599778, Int.negSucc 3294375007860, Int.ofNat 2491012038857, Int.negSucc 749995506691,
    Int.negSucc 1068065713173, Int.ofNat 2078195442273, Int.negSucc 1980931582183, Int.ofNat 867607764799, Int.ofNat 445228918515, Int.negSucc 1347175394694, Int.ofNat 1329335196416, Int.negSucc 611853301800,
    Int.negSucc 310741895437, Int.ofNat 886186185736, Int.negSucc 786607336082, Int.ofNat 311016435516, Int.ofNat 304187869439, Int.negSucc 517427224574, Int.ofNat 384833159295, Int.negSucc 49255244206,
    Int.negSucc 257181374941, Int.ofNat 232189992775, Int.negSucc 106994482287, Int.negSucc 110423485989, Int.ofNat 148635601248, Int.negSucc 10267852719, Int.negSucc 28319116114, Int.ofNat 80066646305,
    Int.ofNat 6005159294, Int.negSucc 893934616, Int.ofNat 11873880855, Int.negSucc 43299757282, Int.negSucc 31314062177, Int.negSucc 11011397513, Int.negSucc 7516062141, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3203486685501, Int.negSucc 6349527504942, Int.ofNat 6069649539517, Int.negSucc 5659369776508, Int.ofNat 5000438357454, Int.negSucc 4177306595428, Int.ofNat 3079497431754, Int.negSucc 1805189360346,
    Int.ofNat 284468250033, Int.ofNat 1339593577742, Int.negSucc 3058075031379, Int.ofNat 4661057346661, Int.negSucc 6046553999716, Int.ofNat 6966308457134, Int.negSucc 7281392972827, Int.ofNat 6825342826328,
    Int.negSucc 5566696386197, Int.ofNat 3604146359761, Int.negSucc 1155664926382, Int.negSucc 1333780516087, Int.ofNat 3467673516522, Int.negSucc 4691523992428, Int.ofNat 4829063801554, Int.negSucc 3712083086804,
    Int.ofNat 1788525781493, Int.ofNat 512443629312, Int.negSucc 2350710163520, Int.ofNat 3257717804506, Int.negSucc 2898060376423, Int.ofNat 1531006960097, Int.ofNat 246734003293, Int.negSucc 1712717432435,
    Int.ofNat 2218145312578, Int.negSucc 1720197837093, Int.ofNat 458654405987, Int.ofNat 777353290430, Int.negSucc 1490071315344, Int.ofNat 1300062348398, Int.negSucc 504064611578, Int.negSucc 417702556876,
    Int.ofNat 960767199365, Int.negSucc 821164839974, Int.ofNat 321048834738, Int.ofNat 318680574887, Int.negSucc 558885461689, Int.ofNat 432976934892, Int.negSucc 76361857893, Int.negSucc 256526080118,
    Int.ofNat 259986173015, Int.negSucc 144358720840, Int.negSucc 94450302669, Int.ofNat 154073445099, Int.negSucc 41045143102, Int.negSucc 5297804187, Int.ofNat 88095479231, Int.negSucc 18166864525,
    Int.ofNat 12292256003, Int.ofNat 28371903060, Int.negSucc 46701157028, Int.negSucc 33401098353, Int.negSucc 15243238469, Int.negSucc 11095139351, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1738622708173, Int.negSucc 3566785338857, Int.ofNat 3744838178543, Int.negSucc 4085949815859, Int.ofNat 4486195375431, Int.negSucc 4994918086767, Int.ofNat 5492995124790, Int.negSucc 5992648338657,
    Int.ofNat 6361344285678, Int.negSucc 6570203888289, Int.ofNat 6493226538161, Int.negSucc 6080439397848, Int.ofNat 5265056155329, Int.negSucc 4029245131437, Int.ofNat 2445052365457, Int.negSucc 589651660844,
    Int.negSucc 1273571458173, Int.ofNat 2974663343004, Int.negSucc 4130149768983, Int.ofNat 4625524662529, Int.negSucc 4195131909945, Int.ofNat 3024603399353, Int.negSucc 1209028586484, Int.negSucc 698327319262,
    Int.ofNat 2327872785446, Int.negSucc 3135370790985, Int.ofNat 2974948472980, Int.negSucc 1879441053243, Int.ofNat 271164553911, Int.ofNat 1251149171311, Int.negSucc 2164452324652, Int.ofNat 2097669162170,
    Int.negSucc 1235826182072, Int.negSucc 88816766277, Int.ofNat 1138626115941, Int.negSucc 1581293804420, Int.ofNat 1177733967266, Int.negSucc 299746650919, Int.negSucc 574904525798, Int.ofNat 1034135566868,
    Int.negSucc 816316666522, Int.ofNat 280382122225, Int.ofNat 356509417822, Int.negSucc 591436008049, Int.ofNat 460249184676, Int.negSucc 90411675519, Int.negSucc 253761040925, Int.ofNat 276268490057,
    Int.negSucc 179093043446, Int.negSucc 68564345731, Int.ofNat 155481684654, Int.negSucc 77036771041, Int.ofNat 22611150477, Int.ofNat 96945213411, Int.negSucc 44409711621, Int.ofNat 23991090464,
    Int.ofNat 42405028558, Int.negSucc 47895859952, Int.negSucc 32223717068, Int.negSucc 20271350742, Int.negSucc 15739616289, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2797089676308, Int.ofNat 5572862702963, Int.negSucc 5513440409090, Int.ofNat 5397610253058, Int.negSucc 5210973700447, Int.ofNat 4930824366241, Int.negSucc 4523860120743, Int.ofNat 3978907358362,
    Int.negSucc 3252640533382, Int.ofNat 2370939899641, Int.negSucc 1300416924105, Int.ofNat 136166116699, Int.ofNat 1121776771229, Int.negSucc 2288458555873, Int.ofNat 3328507344109, Int.negSucc 3993245249259,
    Int.ofNat 4266133454204, Int.negSucc 3935182555430, Int.ofNat 3115089964317, Int.negSucc 1767461470601, Int.ofNat 221575819919, Int.ofNat 1351613894487, Int.negSucc 2510353193304, Int.ofNat 3073476798884,
    Int.negSucc 2810720001619, Int.ofNat 1849223893938, Int.negSucc 424163406354, Int.negSucc 1012738714508, Int.ofNat 1990240120863, Int.negSucc 2239392928980, Int.ofNat 1630764203546, Int.negSucc 541432055939,
    Int.negSucc 698658086518, Int.ofNat 1445351805814, Int.negSucc 1551030332149, Int.ofNat 938065517183, Int.negSucc 10815187923, Int.negSucc 759702898882, Int.ofNat 1081190210081, Int.negSucc 764732714595,
    Int.ofNat 194733947974, Int.ofNat 416566113323, Int.negSucc 616313358170, Int.ofNat 470227182603, Int.negSucc 93434456834, Int.negSucc 257693476222, Int.ofNat 291394968858, Int.negSucc 209992853002,
    Int.negSucc 43236502664, Int.ofNat 159855429620, Int.negSucc 113868632999, Int.ofNat 47428743167, Int.ofNat 106817708250, Int.negSucc 67077524213, Int.ofNat 33381703130, Int.ofNat 51052835543,
    Int.negSucc 46969837013, Int.negSucc 27012433016, Int.negSucc 25902923673, Int.negSucc 21463113121, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 165205789908, Int.negSucc 268695370107, Int.ofNat 135085523796, Int.ofNat 121012842493, Int.negSucc 441839177317, Int.ofNat 876873729330, Int.negSucc 1352077854999, Int.ofNat 1911128505029,
    Int.negSucc 2451720897825, Int.ofNat 3006585665760, Int.negSucc 3438403661746, Int.ofNat 3772595788803, Int.negSucc 3847556405838, Int.ofNat 3706248296032, Int.negSucc 3201824284360, Int.ofNat 2444268191296,
    Int.negSucc 1360374480969, Int.ofNat 173941205278, Int.ofNat 1082551264856, Int.negSucc 2093209262098, Int.ofNat 2782858410534, Int.negSucc 2888357901825, Int.ofNat 2454009894818, Int.negSucc 1472153039274,
    Int.ofNat 214264280575, Int.ofNat 1032083262233, Int.negSucc 1937956025170, Int.ofNat 2198417455847, Int.negSucc 1824661450872, Int.ofNat 839913957808, Int.ofNat 268402800654, Int.negSucc 1242083995357,
    Int.ofNat 1598888551945, Int.negSucc 1348538363260, Int.ofNat 574437856513, Int.ofNat 330323518578, Int.negSucc 940156036224, Int.ofNat 1080796788428, Int.negSucc 656855035823, Int.ofNat 69429567969,
    Int.ofNat 497925283982, Int.negSucc 637267232432, Int.ofNat 460067553233, Int.negSucc 79884024224, Int.negSucc 276572365796, Int.ofNat 311363488505, Int.negSucc 231051002723, Int.negSucc 29463115747,
    Int.ofNat 169654821020, Int.negSucc 145479816337, Int.ofNat 64181177682, Int.ofNat 116630258888, Int.negSucc 82675988723, Int.ofNat 40612606913, Int.ofNat 52840532295, Int.negSucc 44558373584,
    Int.negSucc 17656828812, Int.negSucc 31809033494, Int.negSucc 28140526092, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1682103192135, Int.negSucc 3353038383607, Int.ofNat 3398901343887, Int.negSucc 3411660995986, Int.ofNat 3463781517652, Int.negSucc 3450611518661, Int.ofNat 3442150544240, Int.negSucc 3317663938039,
    Int.ofNat 3152414446450, Int.negSucc 2814321998417, Int.ofNat 2398456209159, Int.negSucc 1776292377008, Int.ofNat 1084237852942, Int.negSucc 220447759017, Int.negSucc 619164536902, Int.ofNat 1493080872169,
    Int.negSucc 2156476636395, Int.ofNat 2640339376343, Int.negSucc 2718519082531, Int.ofNat 2456525795780, Int.negSucc 1763048000722, Int.ofNat 804539156593, Int.ofNat 295862704181, Int.negSucc 1304183717419,
    Int.ofNat 1962554267969, Int.negSucc 2164064726417, Int.ofNat 1753793104421, Int.negSucc 958797216575, Int.negSucc 121878511663, Int.ofNat 1018638127964, Int.negSucc 1573545101260, Int.ofNat 1509232377322,
    Int.negSucc 957899863480, Int.ofNat 109510933312, Int.ofNat 677449449239, Int.negSucc 1071164566181, Int.ofNat 1011809076011, Int.negSucc 481776486039, Int.negSucc 93584839179, Int.ofNat 591527117590,
    Int.negSucc 650448032294, Int.ofNat 420425350528, Int.negSucc 39916783246, Int.negSucc 311450488095, Int.ofNat 333389914322, Int.negSucc 235646444805, Int.negSucc 33924264522, Int.ofNat 183172560653,
    Int.negSucc 166556460719, Int.ofNat 72177533457, Int.ofNat 124879860606, Int.negSucc 91181184919, Int.ofNat 46506666535, Int.ofNat 48464370257, Int.negSucc 41744471418, Int.negSucc 4922132014,
    Int.negSucc 37544637363, Int.negSucc 35481532899, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 761904803388, Int.ofNat 1532891257059, Int.negSucc 1415764142748, Int.ofNat 1314496355081, Int.negSucc 1080565690591, Int.ofNat 858504170336, Int.negSucc 497597057268, Int.ofNat 151804141272,
    Int.ofNat 325222289183, Int.negSucc 762676854669, Int.ofNat 1292310941449, Int.negSucc 1723523406813, Int.ofNat 2164557886519, Int.negSucc 2416021673596, Int.ofNat 2564438281209, Int.negSucc 2437107238341,
    Int.ofNat 2118716473977, Int.negSucc 1521955953104, Int.ofNat 758114595099, Int.ofNat 123668391642, Int.negSucc 986370142258, Int.ofNat 1660123056459, Int.negSucc 2056273236205, Int.ofNat 2001709321415,
    Int.negSucc 1583328941683, Int.ofNat 770553898235, Int.ofNat 127852048093, Int.negSucc 1001227069070, Int.ofNat 1494037150445, Int.negSucc 1573017270927, Int.ofNat 1134665974686, Int.negSucc 408141002120,
    Int.negSucc 391153291972, Int.ofNat 969014197609, Int.negSucc 1098854845254, Int.ofNat 850768942281, Int.negSucc 238837939325, Int.negSucc 286598892284, Int.ofNat 676000225373, Int.negSucc 639761517503,
    Int.ofNat 342751243323, Int.ofNat 32090654035, Int.negSucc 355562257038, Int.ofNat 347605858727, Int.negSucc 220561915344, Int.negSucc 56963970606, Int.ofNat 197879427844, Int.negSucc 174428175126,
    Int.ofNat 73214095078, Int.ofNat 130823171120, Int.negSucc 95492617863, Int.ofNat 51897328081, Int.ofNat 40754135869, Int.negSucc 39793649368, Int.ofNat 9536221075, Int.negSucc 42597755393,
    Int.negSucc 43030795218, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 840999951749, Int.ofNat 1735570868936, Int.negSucc 1749244172747, Int.ofNat 1864592874397, Int.negSucc 1931327242942, Int.ofNat 2081845691495, Int.negSucc 2164449039419, Int.ofNat 2297415779694,
    Int.negSucc 2331508687879, Int.ofNat 2366636638195, Int.negSucc 2265470241057, Int.ofNat 2109468266099, Int.negSucc 1791506659811, Int.ofNat 1381639857299, Int.negSucc 829061076608, Int.ofNat 204007959736,
    Int.ofNat 465451419192, Int.negSucc 1106319029231, Int.ofNat 1615926930933, Int.negSucc 1946040403610, Int.ofNat 1970925210739, Int.negSucc 1730387476822, Int.ofNat 1157803779672, Int.negSucc 437085975247,
    Int.negSucc 401566766012, Int.ofNat 1067258836615, Int.negSucc 1518744274430, Int.ofNat 1524631592614, Int.negSucc 1192566185914, Int.ofNat 521712434850, Int.ofNat 215067479442, Int.negSucc 822951361992,
    Int.ofNat 1128811304260, Int.negSucc 979293376822, Int.ofNat 582945371954, Int.ofNat 51857759317, Int.negSucc 484486026642, Int.ofNat 722888112821, Int.negSucc 582571754818, Int.ofNat 225207767069,
    Int.ofNat 130977886378, Int.negSucc 398516049635, Int.ofNat 342235799721, Int.negSucc 185751421485, Int.negSucc 93914528086, Int.ofNat 212840427403, Int.negSucc 169160603143, Int.ofNat 68357144911,
    Int.ofNat 135124780120, Int.negSucc 99238885696, Int.ofNat 56916309066, Int.ofNat 33765942076, Int.negSucc 39791964919, Int.ofNat 23413453505, Int.negSucc 46462017602, Int.negSucc 50202594421,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 935749150949, Int.negSucc 1839794648574, Int.ofNat 1825651313916, Int.negSucc 1745032934750, Int.ofNat 1672295112988, Int.negSucc 1525265851363, Int.ofNat 1369603033713, Int.negSucc 1131914596413,
    Int.ofNat 869199937982, Int.negSucc 526403380441, Int.ofNat 154416736111, Int.ofNat 271969175582, Int.negSucc 704600848957, Int.ofNat 1129325918591, Int.negSucc 1502280637739, Int.ofNat 1770412330772,
    Int.negSucc 1909726521754, Int.ofNat 1846789939515, Int.negSucc 1611982780356, Int.ofNat 1145136240216, Int.negSucc 570542574434, Int.negSucc 135498737212, Int.ofNat 750859757927, Int.negSucc 1288873005177,
    Int.ofNat 1503831079952, Int.negSucc 1478104420853, Int.ofNat 1077117593735, Int.negSucc 502448313952, Int.negSucc 185992938712, Int.ofNat 768433870709, Int.negSucc 1070080112956, Int.ofNat 1084484211641,
    Int.negSucc 699452158280, Int.ofNat 222810337455, Int.ofNat 348591285163, Int.negSucc 642275536108, Int.ofNat 704546870291, Int.negSucc 461720049737, Int.ofNat 73338175936, Int.ofNat 239757317721,
    Int.negSucc 428903144671, Int.ofNat 308157935910, Int.negSucc 131347077434, Int.negSucc 137686238829, Int.ofNat 227533674012, Int.negSucc 152018856659, Int.ofNat 56050946095, Int.ofNat 139429762384,
    Int.negSucc 104154401112, Int.ofNat 60614303316, Int.ofNat 31285468993, Int.negSucc 42301098402, Int.ofNat 34223914081, Int.negSucc 48719046379, Int.negSucc 56349850881, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 226358932425, Int.negSucc 457664536509, Int.ofNat 522292204147, Int.negSucc 596262374644, Int.ofNat 724876071844, Int.negSucc 859812741600, Int.ofNat 1036397242261, Int.negSucc 1210211340945,
    Int.ofNat 1399972816151, Int.negSucc 1567869930253, Int.ofNat 1709715813941, Int.negSucc 1800537492542, Int.ofNat 1810104598253, Int.negSucc 1739421675975, Int.ofNat 1535448980783, Int.negSucc 1246387628463,
    Int.ofNat 806367075887, Int.negSucc 333432252741, Int.negSucc 241251506636, Int.ofNat 724774270590, Int.negSucc 1192954525237, Int.ofNat 1415790995860, Int.negSucc 1501311741308, Int.ofNat 1268789883100,
    Int.negSucc 882153922231, Int.ofNat 300440827661, Int.ofNat 290157631460, Int.negSucc 780150455323, Int.ofNat 1082995040570, Int.negSucc 1044636291244, Int.ofNat 805637071722, Int.negSucc 291004663506,
    Int.negSucc 170695588661, Int.ofNat 592627176208, Int.negSucc 706386788377, Int.ofNat 599674457959, Int.negSucc 277376759227, Int.negSucc 99281496333, Int.ofNat 332897903679, Int.negSucc 432873236709,
    Int.ofNat 241374482519, Int.negSucc 57126276153, Int.negSucc 180202017037, Int.ofNat 238324457211, Int.negSucc 123795452958, Int.ofNat 33285741755, Int.ofNat 145030531033, Int.negSucc 108581097087,
    Int.ofNat 61155820443, Int.ofNat 35325630369, Int.negSucc 47150852880, Int.ofNat 39883261661, Int.negSucc 49112412327, Int.negSucc 60857838951, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 863184083307, Int.ofNat 1724803989085, Int.negSucc 1727766865813, Int.ofNat 1722458072561, Int.negSucc 1717916200730, Int.ofNat 1689830377166, Int.negSucc 1655662526873, Int.ofNat 1573737974435,
    Int.negSucc 1478306198714, Int.ofNat 1306131965050, Int.negSucc 1118615118280, Int.ofNat 830007217489, Int.negSucc 540503534608, Int.ofNat 145125778115, Int.ofNat 208281066831, Int.negSucc 637665905783,
    Int.ofNat 950369219421, Int.negSucc 1272374658311, Int.ofNat 1392179432078, Int.negSucc 1444519848568, Int.ofNat 1252424952546, Int.negSucc 961956302750, Int.ofNat 493639051915, Int.ofNat 9242500438,
    Int.negSucc 500018857619, Int.ofNat 890763186796, Int.negSucc 1054230368964, Int.ofNat 1036968148196, Int.negSucc 728698323035, Int.ofNat 343648599631, Int.ofNat 161860673033, Int.negSucc 499350504933,
    Int.ofNat 716518354330, Int.negSucc 637043962743, Int.ofNat 401960235094, Int.negSucc 54368086549, Int.negSucc 266409363542, Int.ofNat 382207841791, Int.negSucc 394088837667, Int.ofNat 144785946879,
    Int.ofNat 32962065190, Int.negSucc 212298439578, Int.ofNat 236735348201, Int.negSucc 84592393037, Int.negSucc 865207419, Int.ofNat 151453551202, Int.negSucc 108055259530, Int.ofNat 56547856215,
    Int.ofNat 45256065510, Int.negSucc 53448036783, Int.ofNat 39235473800, Int.negSucc 47595227437, Int.negSucc 63244420871, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 300525322254, Int.negSucc 617677266937, Int.ofNat 548597642606, Int.negSucc 513327170548, Int.ofNat 388390834638, Int.negSucc 299808323073, Int.ofNat 116191584178, Int.ofNat 23945243474,
    Int.negSucc 260777042496, Int.ofNat 438569963423, Int.negSucc 704051305195, Int.ofNat 883183842846, Int.negSucc 1124236504292, Int.ofNat 1241147926254, Int.negSucc 1377702500294, Int.ofNat 1353462397591,
    Int.negSucc 1303215858905, Int.ofNat 1081909530062, Int.negSucc 812823103350, Int.ofNat 420107288570, Int.negSucc 9586842622, Int.negSucc 406966368933, Int.ofNat 761521734295, Int.negSucc 973063807364,
    Int.ofNat 1050993665545, Int.negSucc 898732076657, Int.ofNat 641478625122, Int.negSucc 212342143777, Int.negSucc 158950570465, Int.ofNat 529518922910, Int.negSucc 659549419435, Int.ofNat 666385668863,
    Int.negSucc 434046141213, Int.ofNat 135628739882, Int.ofNat 158896777155, Int.negSucc 387464056464, Int.ofNat 365544099255, Int.negSucc 301406117139, Int.ofNat 30247352833, Int.ofNat 125111641656,
    Int.negSucc 223943838706, Int.ofNat 212626660840, Int.negSucc 35404510888, Int.negSucc 42036859369, Int.ofNat 155932957380, Int.negSucc 97737189712, Int.ofNat 45585784997, Int.ofNat 57955377117,
    Int.negSucc 59805603598, Int.ofNat 32358888288, Int.negSucc 44339248488, Int.negSucc 63244420871, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 486802773612, Int.negSucc 1018979042490, Int.ofNat 1003559426861, Int.negSucc 1076738368552, Int.ofNat 1085070361111, Int.negSucc 1174938472981, Int.ofNat 1191539806925, Int.negSucc 1276294767753,
    Int.ofNat 1275172209761, Int.negSucc 1321704049021, Int.ofNat 1267830737175, Int.negSucc 1236105934622, Int.ofNat 1093929825936, Int.negSucc 950762986475, Int.ofNat 703047231720, Int.negSucc 446264304028,
    Int.ofNat 120327077621, Int.ofNat 195432361556, Int.negSucc 509400401409, Int.ofNat 767898692563, Int.negSucc 933504563491, Int.ofNat 1000885929733, Int.negSucc 907290910626, Int.ofNat 727397534434,
    Int.negSucc 392688592798, Int.ofNat 74792120655, Int.ofNat 306814383793, Int.negSucc 516804689991, Int.ofNat 681147310298, Int.negSucc 596500719521, Int.ofNat 440308829146, Int.negSucc 151427328587,
    Int.negSucc 135232359155, Int.ofNat 304089428458, Int.negSucc 420103957405, Int.ofNat 277687738244, Int.negSucc 161760747888, Int.negSucc 81010172190, Int.ofNat 196020721980, Int.negSucc 206704785265,
    Int.ofNat 161143069580, Int.ofNat 19742797469, Int.negSucc 80415055988, Int.ofNat 154247875865, Int.negSucc 75354405993, Int.ofNat 28577816752, Int.ofNat 68937490080, Int.negSucc 64717498991,
    Int.ofNat 20550803309, Int.negSucc 39703070239, Int.negSucc 60857838951, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 613602473046, Int.ofNat 1194458681963, Int.negSucc 1179782191406, Int.ofNat 1098429576226, Int.negSucc 1030827108695, Int.ofNat 893948817141, Int.negSucc 764059751658, Int.ofNat 563874719864,
    Int.negSucc 365560376736, Int.ofNat 102678815781, Int.ofNat 155529898665, Int.negSucc 459256352879, Int.ofNat 740750462914, Int.negSucc 1030332690960, Int.ofNat 1262612377559, Int.negSucc 1449299702431,
    Int.ofNat 1534898782316, Int.negSucc 1520684866647, Int.ofNat 1379104936380, Int.negSucc 1112732192692, Int.ofNat 748361390187, Int.negSucc 292786630051, Int.negSucc 152067076148, Int.ofNat 597609140925,
    Int.negSucc 875326700783, Int.ofNat 1063019667498, Int.negSucc 979036743792, Int.ofNat 800716400656, Int.negSucc 413367885500, Int.ofNat 40591452020, Int.ofNat 313177004755, Int.negSucc 537474931258,
    Int.ofNat 530221527416, Int.negSucc 433376819097, Int.ofNat 122714546759, Int.ofNat 91237834674, Int.negSucc 295437326029, Int.ofNat 311418135726, Int.negSucc 177234785851, Int.ofNat 14256017501,
    Int.ofNat 193837423135, Int.negSucc 236616108854, Int.ofNat 214924216685, Int.negSucc 61418148019, Int.negSucc 40326170467, Int.ofNat 145642958259, Int.negSucc 115472371833, Int.ofNat 49025570534,
    Int.negSucc 34167504682, Int.negSucc 56349850881, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r0_e0_M : List (List Int) := c2_HH_6_r0_e0_p0 ++ c2_HH_6_r0_e0_p1 ++ c2_HH_6_r0_e0_p2 ++ c2_HH_6_r0_e0_p3 ++ c2_HH_6_r0_e0_p4 ++ c2_HH_6_r0_e0_p5 ++ c2_HH_6_r0_e0_p6
private def c2_HH_6_r0_e0 : List (List Int) × Nat := (c2_HH_6_r0_e0_M, 133145677952721194)
private def c2_HH_6_r0 : List (List (List Int) × Nat) := [c2_HH_6_r0_e0]

private def c2_HH_6_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 3142276490952149554, Int.negSucc 5920607463426061452, Int.ofNat 4926237982365403779, Int.negSucc 3557670524835413195, Int.ofNat 2137672609900218819, Int.negSucc 947799041599006037, Int.ofNat 149359922676415104, Int.ofNat 239880408309551961,
    Int.negSucc 313962108441435774, Int.ofNat 215864454239420330, Int.negSucc 75560829660965919, Int.negSucc 27112022187393191, Int.ofNat 67926662060007659, Int.negSucc 60821881028415184, Int.ofNat 33253215364424849, Int.negSucc 7513429245974222,
    Int.negSucc 6585842006517168, Int.ofNat 9686592527752227, Int.negSucc 6990854939383953, Int.ofNat 3286230580034881, Int.negSucc 887547595773518, Int.negSucc 12989883062848, Int.ofNat 104653043332844, Int.negSucc 7359511421779,
    Int.negSucc 30238878948129, Int.ofNat 10827284217567, Int.ofNat 8175331228138, Int.negSucc 7381233785699, Int.negSucc 671269399518, Int.ofNat 3517537721897, Int.negSucc 1123066762314, Int.negSucc 1199563404641,
    Int.ofNat 1019110993769, Int.ofNat 161219896384, Int.negSucc 604381659495, Int.ofNat 159545101243, Int.ofNat 250512646583, Int.negSucc 209360909367, Int.negSucc 41793604259, Int.ofNat 142923110130,
    Int.negSucc 34414388513, Int.negSucc 45020672113, Int.ofNat 55583387222, Int.ofNat 16071832841, Int.negSucc 23403756385, Int.ofNat 4041966468, Int.ofNat 5144178486, Int.negSucc 15203718301,
    Int.negSucc 17858218039, Int.negSucc 11032363175, Int.ofNat 1624875847, Int.negSucc 1065881707, Int.ofNat 748978109, Int.ofNat 22207681488, Int.ofNat 17667774260, Int.negSucc 2606868524,
    Int.negSucc 4185263866, Int.negSucc 3062386100, Int.negSucc 14487923040, Int.negSucc 17880808118, Int.negSucc 3208775548, Int.ofNat 10938984748, Int.ofNat 11134908492, Int.ofNat 2102826380,
    Int.ofNat 2368664182, Int.ofNat 6762485799, Int.negSucc 2001141594, Int.negSucc 14776390187, Int.negSucc 19784309768, Int.negSucc 13170792869, Int.ofNat 197102567, Int.ofNat 9812685280,
    Int.ofNat 13003803587, Int.ofNat 11137153714, Int.ofNat 7315975618, Int.ofNat 4062260961, Int.ofNat 1886603650, Int.ofNat 784465824, Int.ofNat 279920438, Int.ofNat 91747033
],
  [
    Int.negSucc 5191639509444058532, Int.ofNat 9752855056305697049, Int.negSucc 8034824378436371350, Int.ofNat 5683542982113862396, Int.negSucc 3268192253471146735, Int.ofNat 1279479891126174727, Int.ofNat 10296476645294681, Int.negSucc 585488261404794093,
    Int.ofNat 626167661150551180, Int.negSucc 392701381863981060, Int.ofNat 114512335653000617, Int.ofNat 74146414005752174, Int.negSucc 140326876318221521, Int.ofNat 117753008285941122, Int.negSucc 60802492152970478, Int.ofNat 11010964749284126,
    Int.ofNat 14815680112408548, Int.negSucc 19425833144343248, Int.ofNat 13452726092422966, Int.negSucc 6088954523330111, Int.ofNat 1525077290668643, Int.ofNat 98465325667603, Int.negSucc 209428165036733, Int.ofNat 5974478130824,
    Int.ofNat 61698053233050, Int.negSucc 19382959379472, Int.negSucc 17370157361001, Int.ofNat 14232524137351, Int.ofNat 1946338164282, Int.negSucc 7088582036384, Int.ofNat 1969373086929, Int.ofNat 2512628533147,
    Int.negSucc 2048572809668, Int.negSucc 397032838574, Int.ofNat 1178021560887, Int.negSucc 330599605286, Int.negSucc 488123414468, Int.ofNat 368306823513, Int.ofNat 113634867236, Int.negSucc 239092608573,
    Int.ofNat 49633566886, Int.ofNat 159358270128, Int.negSucc 65914066649, Int.negSucc 42836184212, Int.ofNat 99745698904, Int.negSucc 15494420744, Int.negSucc 70338758356, Int.ofNat 25313985110,
    Int.negSucc 18276299772, Int.negSucc 58748131874, Int.ofNat 6467051883, Int.ofNat 18780458915, Int.negSucc 4730840295, Int.ofNat 28124638057, Int.ofNat 48865115919, Int.ofNat 570406187,
    Int.negSucc 21651485200, Int.negSucc 3944515353, Int.negSucc 20820904611, Int.negSucc 41704399245, Int.negSucc 8762750842, Int.ofNat 28716526255, Int.ofNat 18085672481, Int.ofNat 3487596869,
    Int.ofNat 8135793872, Int.ofNat 10278255828, Int.negSucc 2646153724, Int.negSucc 29503499961, Int.negSucc 40626042337, Int.negSucc 25090757903, Int.negSucc 124794735, Int.ofNat 19935283157,
    Int.ofNat 26082991841, Int.ofNat 22073514035, Int.ofNat 14729164695, Int.ofNat 7994474048, Int.ofNat 3801134811, Int.ofNat 1536351967, Int.ofNat 564082334, Int.ofNat 178898748
],
  [
    Int.ofNat 2400936811670086864, Int.negSucc 4427675646870840817, Int.ofNat 3420226951948324649, Int.negSucc 2078542718050553340, Int.ofNat 768377932688390224, Int.ofNat 211122483738085978, Int.negSucc 718829355460345397, Int.ofNat 788101735368563174,
    Int.negSucc 573723508480135382, Int.ofNat 265049663083725013, Int.negSucc 9156804862622487, Int.negSucc 126647081409731058, Int.ofNat 148739399640217143, Int.negSucc 104074865001317468, Int.ofNat 43642074254692848, Int.ofNat 367438792894361,
    Int.negSucc 19126286471453564, Int.ofNat 19260486104078714, Int.negSucc 11788683148908964, Int.ofNat 4674465776347157, Int.negSucc 826431160337491, Int.negSucc 285666060869670, Int.ofNat 200385975831340, Int.ofNat 20586902421724,
    Int.negSucc 64106443992063, Int.ofNat 12255974773510, Int.ofNat 20337124111669, Int.negSucc 12676312300810, Int.negSucc 3643958633417, Int.ofNat 7067822497962, Int.negSucc 1291579411557, Int.negSucc 2796554141713,
    Int.ofNat 1771319195493, Int.ofNat 616384460880, Int.negSucc 1204756964376, Int.ofNat 175030814976, Int.ofNat 560348206467, Int.negSucc 370394006163, Int.negSucc 134096863865, Int.ofNat 282185680974,
    Int.negSucc 39509043978, Int.negSucc 100067949556, Int.ofNat 98629300194, Int.ofNat 43522591690, Int.negSucc 45017893232, Int.negSucc 744173379, Int.ofNat 12899404391, Int.negSucc 27213187448,
    Int.negSucc 39392830750, Int.negSucc 21850021951, Int.ofNat 5952236068, Int.negSucc 2536547510, Int.ofNat 962210679, Int.ofNat 45799406752, Int.ofNat 35234078822, Int.negSucc 6983321158,
    Int.negSucc 8515506444, Int.negSucc 5734132209, Int.negSucc 29766930974, Int.negSucc 35735209243, Int.negSucc 5030846676, Int.ofNat 22287960947, Int.ofNat 21741017919, Int.ofNat 4168077070,
    Int.ofNat 4803922100, Int.ofNat 13327674928, Int.negSucc 4555097727, Int.negSucc 30155667551, Int.negSucc 39486056455, Int.negSucc 25746807904, Int.ofNat 1023992646, Int.ofNat 20002865928,
    Int.ofNat 26030211687, Int.ofNat 22119074574, Int.ofNat 14442649960, Int.ofNat 7977891045, Int.ofNat 3689514487, Int.ofNat 1526584395, Int.ofNat 542796405, Int.ofNat 176969909
],
  [
    Int.ofNat 877096890222964241, Int.negSucc 1805624237851132275, Int.ofNat 1921124027576542774, Int.negSucc 2005104368766345078, Int.ofNat 1956023934982380166, Int.negSucc 1719565048699164698, Int.ofNat 1316335303273708886, Int.negSucc 831640960019877623,
    Int.ofNat 375822425641000704, Int.negSucc 37833235263027780, Int.negSucc 144961542154345555, Int.ofNat 189632052268744022, Int.negSucc 147569897736319947, Int.ofNat 75930882295307231, Int.negSucc 15557642008625378, Int.negSucc 16937004680787962,
    Int.ofNat 24312728941674843, Int.negSucc 18018263018350813, Int.ofNat 8828695974608764, Int.negSucc 2460077246675167, Int.negSucc 167606516123424, Int.ofNat 504839782721412, Int.negSucc 158746286480829, Int.negSucc 63830458415771,
    Int.ofNat 64285373372827, Int.ofNat 148862454601, Int.negSucc 24233421371122, Int.ofNat 9481804117309, Int.ofNat 6363201012817, Int.negSucc 6877979515878, Int.ofNat 28381309890, Int.ofNat 3206465408197,
    Int.negSucc 1461707023628, Int.negSucc 961529884853, Int.ofNat 1135072237518, Int.negSucc 35245488846, Int.negSucc 592898396198, Int.ofNat 263672653889, Int.ofNat 215663971568, Int.negSucc 228156083141,
    Int.negSucc 8355188450, Int.ofNat 179492559178, Int.negSucc 43120125164, Int.negSucc 64237007435, Int.ofNat 94937890838, Int.negSucc 2805161252, Int.negSucc 74676045823, Int.ofNat 18781933714,
    Int.negSucc 14264707257, Int.negSucc 56186607691, Int.ofNat 4923375977, Int.ofNat 18891712106, Int.negSucc 1406482008, Int.ofNat 28680511346, Int.ofNat 46034211844, Int.negSucc 46350718,
    Int.negSucc 21439585651, Int.negSucc 5453651372, Int.negSucc 21581599566, Int.negSucc 40473039239, Int.negSucc 7248296754, Int.ofNat 29623183881, Int.ofNat 17737702972, Int.ofNat 2718644189,
    Int.ofNat 8498556286, Int.ofNat 10043597739, Int.negSucc 4069854752, Int.negSucc 30464685563, Int.negSucc 40514096904, Int.negSucc 23924229254, Int.ofNat 1206118060, Int.ofNat 20614388593,
    Int.ofNat 26148562689, Int.ofNat 21752545722, Int.ofNat 14345174747, Int.ofNat 7710979506, Int.ofNat 3630170783, Int.ofNat 1456099815, Int.ofNat 529218557, Int.ofNat 166713255
],
  [
    Int.negSucc 3323501155525289092, Int.ofNat 6416877964416596589, Int.negSucc 5760115251484871342, Int.ofNat 4772688169617459183, Int.negSucc 3597882635250796468, Int.ofNat 2400975060566741255, Int.negSucc 1336755581030822019, Int.ofNat 517547910619272031,
    Int.ofNat 8144080372235245, Int.negSucc 258548391024325171, Int.ofNat 302133513508086799, Int.negSucc 228727012202273627, Int.ofNat 119963049101204437, Int.negSucc 29717993047202501, Int.negSucc 20676293326092890, Int.ofNat 34762949761303415,
    Int.negSucc 27712834428161549, Int.ofNat 14641237828338061, Int.negSucc 4517612877818593, Int.negSucc 271409288431853, Int.ofNat 1211229460473051, Int.negSucc 641456801031135, Int.ofNat 60230097218285, Int.ofNat 117680283298374,
    Int.negSucc 56377665972120, Int.negSucc 18061111495446, Int.ofNat 27677291182424, Int.negSucc 4280947584816, Int.negSucc 9692785758166, Int.ofNat 6064568267461, Int.ofNat 1665192467369, Int.negSucc 3583857298279,
    Int.ofNat 770108329153, Int.ofNat 1405458503666, Int.negSucc 1065813995767, Int.negSucc 267374083292, Int.ofNat 683185625691, Int.negSucc 197116474358, Int.negSucc 270724264538, Int.ofNat 250698160153,
    Int.ofNat 49688234827, Int.negSucc 120224711843, Int.ofNat 56041841443, Int.ofNat 74425388648, Int.negSucc 35631434719, Int.negSucc 27223176182, Int.ofNat 18538417201, Int.negSucc 16652346283,
    Int.negSucc 49540069101, Int.negSucc 21919762465, Int.ofNat 13888447047, Int.negSucc 3242103786, Int.negSucc 679625468, Int.ofNat 49470602210, Int.ofNat 34959609263, Int.negSucc 12069196530,
    Int.negSucc 9091334809, Int.negSucc 4607794088, Int.negSucc 31938626166, Int.negSucc 35575564239, Int.negSucc 905166386, Int.ofNat 23458612559, Int.ofNat 20060954483, Int.ofNat 4081574471,
    Int.ofNat 5042087999, Int.ofNat 12644907418, Int.negSucc 6245282695, Int.negSucc 31891615193, Int.negSucc 39148432993, Int.negSucc 23907671206, Int.ofNat 2891710496, Int.ofNat 21081168907,
    Int.ofNat 26057263577, Int.ofNat 21634548180, Int.ofNat 13876539253, Int.ofNat 7546543568, Int.ofNat 3446388706, Int.ofNat 1404881651, Int.ofNat 494235044, Int.ofNat 158573355
],
  [
    Int.ofNat 4136658253213714373, Int.negSucc 7881882057048806897, Int.ofNat 6791511613096682448, Int.negSucc 5229347624440341216, Int.ofNat 3500412776641759639, Int.negSucc 1904166023991314039, Int.ofNat 660713600114390179, Int.ofNat 130837514979394942,
    Int.negSucc 492653420549405714, Int.ofNat 533362511077085210, Int.negSucc 395848113607674710, Int.ofNat 208432980043253811, Int.negSucc 54823317544933737, Int.negSucc 32208466634276774, Int.ofNat 58522792721470304, Int.negSucc 48361979889846539,
    Int.ofNat 26476084627135798, Int.negSucc 8398541694517064, Int.negSucc 856088965398176, Int.ofNat 3046408697577205, Int.negSucc 2001287312144130, Int.ofNat 587426886835798, Int.ofNat 102243453012825, Int.negSucc 166879295650887,
    Int.ofNat 33608748176703, Int.ofNat 40195436574950, Int.negSucc 28205638331164, Int.negSucc 3567528744426, Int.ofNat 13090885708816, Int.negSucc 4353337294969, Int.negSucc 3864165168387, Int.ofNat 3753265424178,
    Int.ofNat 58584730950, Int.negSucc 1871393415590, Int.ofNat 804611794121, Int.ofNat 558275319133, Int.negSucc 689371250695, Int.ofNat 5194454092, Int.ofNat 385328627464, Int.negSucc 167078198812,
    Int.negSucc 123535394139, Int.ofNat 198728300968, Int.ofNat 11033794758, Int.negSucc 99378184598, Int.ofNat 76792815695, Int.ofNat 22154316801, Int.negSucc 78227486036, Int.ofNat 3549395646,
    Int.negSucc 7789847318, Int.negSucc 48861382541, Int.ofNat 1858063658, Int.ofNat 17920796253, Int.ofNat 5680375839, Int.ofNat 30161722707, Int.ofNat 39546594035, Int.negSucc 1418699262,
    Int.negSucc 20390678519, Int.negSucc 8589120803, Int.negSucc 23287104830, Int.negSucc 37516855353, Int.negSucc 4117921539, Int.ofNat 30990279874, Int.ofNat 16987213669, Int.ofNat 1319867013,
    Int.ofNat 9158305571, Int.ofNat 9471385625, Int.negSucc 6981172507, Int.negSucc 32272084724, Int.negSucc 40072299299, Int.negSucc 21507697149, Int.ofNat 3824420727, Int.ofNat 21870066665,
    Int.ofNat 26191555391, Int.ofNat 21079395436, Int.ofNat 13579891461, Int.ofNat 7161250174, Int.ofNat 3304637762, Int.ofNat 1305560055, Int.ofNat 464827166, Int.ofNat 144470590
],
  [
    Int.negSucc 3336083195131768907, Int.ofNat 6262967602326913948, Int.negSucc 5139184231378320084, Int.ofNat 3576966368615684578, Int.negSucc 1933283908024673621, Int.ofNat 534613256558031913, Int.ofNat 412156086125471056, Int.negSucc 857145298633372473,
    Int.ofNat 887477560519560414, Int.negSucc 667210788358000307, Int.ofNat 367008779987732577, Int.negSucc 111197268780801711, Int.negSucc 43351999640179282, Int.ofNat 98279712368268601, Int.negSucc 87862317421038632, Int.ofNat 51961933512214459,
    Int.negSucc 18662721777804955, Int.negSucc 531858607505980, Int.ofNat 6496714340091452, Int.negSucc 5234982762452688, Int.ofNat 2251708586381442, Int.negSucc 287463595565644, Int.negSucc 302960816908623, Int.ofNat 187614706681840,
    Int.ofNat 9099967931236, Int.negSucc 62856543519138, Int.ofNat 23140381212299, Int.ofNat 13793159847961, Int.negSucc 15480409873680, Int.ofNat 1206947750461, Int.ofNat 6214216932903, Int.negSucc 3458036443894,
    Int.negSucc 1337058601449, Int.ofNat 2284061289077, Int.negSucc 454191356857, Int.negSucc 967092017115, Int.ofNat 693333136759, Int.ofNat 158293336201, Int.negSucc 432236078695, Int.ofNat 135980618605,
    Int.ofNat 191920200084, Int.negSucc 119302503554, Int.negSucc 26795140668, Int.ofNat 112346433186, Int.negSucc 7844329713, Int.negSucc 69240704339, Int.ofNat 20352530518, Int.ofNat 3226795472,
    Int.negSucc 62895489826, Int.negSucc 24180232221, Int.ofNat 26088280342, Int.negSucc 2678449589, Int.negSucc 3312951072, Int.ofNat 53840617517, Int.ofNat 34519413590, Int.negSucc 19638238305,
    Int.negSucc 10508783403, Int.negSucc 2979700656, Int.negSucc 34827426379, Int.negSucc 35004367125, Int.ofNat 5766880761, Int.ofNat 25198552204, Int.ofNat 17002514891, Int.ofNat 4019557234,
    Int.ofNat 5547949815, Int.ofNat 11206365985, Int.negSucc 9153213272, Int.negSucc 34520875908, Int.negSucc 38288198871, Int.negSucc 20679264895, Int.ofNat 5919595018, Int.ofNat 22694497415,
    Int.ofNat 25971439076, Int.ofNat 20770545636, Int.ofNat 12942188953, Int.ofNat 6857046583, Int.ofNat 3067196379, Int.ofNat 1219118494, Int.ofNat 421376926, Int.ofNat 131545633
],
  [
    Int.ofNat 1619737393469834295, Int.negSucc 2924316156085585336, Int.ofNat 2074645140217759757, Int.negSucc 941323517553288610, Int.negSucc 163122296236228192, Int.ofNat 974052430605702285, Int.negSucc 1355247355451402026, Int.ofNat 1321785329675388292,
    Int.negSucc 1004531706156935103, Int.ofNat 580240437748996920, Int.negSucc 201485728796814031, Int.negSucc 46226424573165298, Int.ofNat 150472821307564136, Int.negSucc 149297540003624745, Int.ofNat 97934637886797613, Int.negSucc 41813607832404401,
    Int.ofNat 4450797473233881, Int.ofNat 10703222885746915, Int.negSucc 11156086600877659, Int.ofNat 6204938294600467, Int.negSucc 1801931091790337, Int.negSucc 217450259696485, Int.ofNat 479449066493626, Int.negSucc 153775167967635,
    Int.negSucc 70410544997631, Int.ofNat 79031882476081, Int.negSucc 9765033657492, Int.negSucc 25536430304683, Int.ofNat 15619698435592, Int.ofNat 3402289571590, Int.negSucc 8420805583384, Int.ofNat 2428479113563,
    Int.ofNat 2718753185669, Int.negSucc 2472293808126, Int.negSucc 190522556684, Int.ofNat 1316757232272, Int.negSucc 542147261400, Int.negSucc 446977113103, Int.ofNat 524596240706, Int.ofNat 7476211070,
    Int.negSucc 273861255796, Int.ofNat 173593150492, Int.ofNat 104087839130, Int.negSucc 128097095172, Int.ofNat 31165257119, Int.ofNat 54778440841, Int.negSucc 70631755570, Int.negSucc 22733694780,
    Int.negSucc 2798849647, Int.negSucc 33101361048, Int.negSucc 1988945765, Int.ofNat 13621468111, Int.ofNat 16863647128, Int.ofNat 33344375804, Int.ofNat 28122462326, Int.negSucc 3939593290,
    Int.negSucc 17403085687, Int.negSucc 13406972236, Int.negSucc 26258366745, Int.negSucc 31972173092, Int.ofNat 800847582, Int.ofNat 31923618586, Int.ofNat 15740256224, Int.negSucc 387918732,
    Int.ofNat 9947970875, Int.ofNat 8333526228, Int.negSucc 11453008211, Int.negSucc 34662367387, Int.negSucc 38874462429, Int.negSucc 17706517412, Int.ofNat 7612641798, Int.ofNat 23493800791,
    Int.ofNat 26046402845, Int.ofNat 20002967753, Int.ofNat 12445767782, Int.ofNat 6381067655, Int.ofNat 2856353022, Int.ofNat 1103271542, Int.ofNat 380539542, Int.ofNat 115916614
]
]

private def c2_HH_6_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 88072661825795183, Int.negSucc 348324677985489622, Int.ofNat 794649711351716085, Int.negSucc 1335270363225925125, Int.ofNat 1758061671099230171, Int.negSucc 1905565298633117865, Int.ofNat 1731962111124674285, Int.negSucc 1307759889568482657,
    Int.ofNat 776520023122806035, Int.negSucc 289419391005264306, Int.negSucc 50520334892258578, Int.ofNat 212904363353387038, Int.negSucc 230080139967537492, Int.ofNat 165918242947583577, Int.negSucc 82396836651402225, Int.ofNat 18622045115282888,
    Int.ofNat 13216670697759983, Int.negSucc 19578205070323508, Int.ofNat 13491051003131761, Int.negSucc 5572027343468132, Int.ofNat 720276736030630, Int.ofNat 778256134291466, Int.negSucc 549039510159051, Int.ofNat 51094363010293,
    Int.ofNat 138540100794940, Int.negSucc 79478343135212, Int.negSucc 12734761361781, Int.ofNat 36131465160617, Int.negSucc 11988554796074, Int.negSucc 9440089396060, Int.ofNat 9733677193367, Int.negSucc 476472956483,
    Int.negSucc 4325217515815, Int.ofNat 2313450478102, Int.ofNat 954373634896, Int.negSucc 1642013220815, Int.ofNat 310471703120, Int.ofNat 689008199062, Int.negSucc 478765191794, Int.negSucc 122339908664,
    Int.ofNat 343559059355, Int.negSucc 47093790745, Int.negSucc 149736739364, Int.ofNat 129701934427, Int.ofNat 50398424327, Int.negSucc 116829090608, Int.ofNat 7153330792, Int.ofNat 32199740062,
    Int.negSucc 72469330592, Int.negSucc 30728047961, Int.ofNat 39561120694, Int.ofNat 1695674357, Int.negSucc 6027403186, Int.ofNat 55926499229, Int.ofNat 33616396560, Int.negSucc 27832714623,
    Int.negSucc 13361489510, Int.negSucc 1537909984, Int.negSucc 37177628933, Int.negSucc 33439807854, Int.ofNat 14384460474, Int.ofNat 27145433816, Int.ofNat 12372258250, Int.ofNat 4082722214,
    Int.ofNat 6409934565, Int.ofNat 8579400026, Int.negSucc 13357186027, Int.negSucc 37579049389, Int.negSucc 36473464346, Int.negSucc 15887172122, Int.ofNat 9938107622, Int.ofNat 24559908482,
    Int.ofNat 25595113522, Int.ofNat 19464078373, Int.ofNat 11663573496, Int.ofNat 5956025356, Int.ofNat 2589007312, Int.ofNat 992373174, Int.ofNat 334681169, Int.ofNat 100404929
],
  [
    Int.negSucc 1111165881410028871, Int.ofNat 2264537733196496710, Int.negSucc 2351466470497346001, Int.ofNat 2385614220622887449, Int.negSucc 2264567557787829307, Int.ofNat 1936701706784442869, Int.negSucc 1430612367783966433, Int.ofNat 844587792574782374,
    Int.negSucc 304099776821353609, Int.negSucc 89227332712056311, Int.ofNat 292254647612666004, Int.negSucc 325263233530194159, Int.ofNat 250425813615340026, Int.negSucc 138942176019815240, Int.ofNat 43843286584062339, Int.ofNat 11500848808599000,
    Int.negSucc 29222424212427911, Int.ofNat 24386517484074840, Int.negSucc 12646762597539098, Int.ofNat 3446612594069267, Int.ofNat 660411757263209, Int.negSucc 1175339764125184, Int.ofNat 445418423782351, Int.ofNat 108356429166449,
    Int.negSucc 190613680054971, Int.ofNat 55749654437369, Int.ofNat 41997739608044, Int.negSucc 41984948519196, Int.ofNat 3680997938256, Int.ofNat 15816811676427, Int.negSucc 9445943003581, Int.negSucc 2478655334115,
    Int.ofNat 5572683143195, Int.negSucc 1590753727386, Int.negSucc 1977465991022, Int.ofNat 1765825132707, Int.ofNat 129513802979, Int.negSucc 996683085196, Int.ofNat 450719747896, Int.ofNat 332724258374,
    Int.negSucc 383652197622, Int.ofNat 48409617709, Int.ofNat 221815629553, Int.negSucc 113739085224, Int.negSucc 52566724404, Int.ofNat 80144873378, Int.negSucc 38385019706, Int.negSucc 58294012072,
    Int.negSucc 6319927419, Int.negSucc 5877351740, Int.negSucc 4018776600, Int.ofNat 3420262643, Int.ofNat 31239923664, Int.ofNat 39265042940, Int.ofNat 10922947147, Int.negSucc 8398830839,
    Int.negSucc 11338790864, Int.negSucc 19541340824, Int.negSucc 30778996708, Int.negSucc 22919544385, Int.ofNat 7660633288, Int.ofNat 31149304708, Int.ofNat 13895776925, Int.negSucc 1854490463,
    Int.ofNat 10535966908, Int.ofNat 6248031266, Int.negSucc 17452087068, Int.negSucc 37165018236, Int.negSucc 36322108790, Int.negSucc 12402569996, Int.ofNat 12325923975, Int.ofNat 25170863237,
    Int.ofNat 25494846883, Int.ofNat 18473987474, Int.ofNat 10977033540, Int.ofNat 5425987760, Int.ofNat 2330073059, Int.ofNat 873603665, Int.ofNat 288365507, Int.ofNat 85522535
],
  [
    Int.ofNat 1268312851434834760, Int.negSucc 2498994930139574221, Int.ofNat 2371833860857251270, Int.negSucc 2124583819626179339, Int.ofNat 1739209511092132540, Int.negSucc 1236843578768510942, Int.ofNat 684576910349878945, Int.negSucc 176700739094583812,
    Int.negSucc 200132876578507760, Int.ofNat 399410794815204908, Int.negSucc 428669984068820518, Int.ofNat 339649629083123883, Int.negSucc 202174154586716302, Int.ofNat 76175021494556378, Int.ofNat 5505719184050019, Int.negSucc 38783248627104982,
    Int.ofNat 38230825849391377, Int.negSucc 23398130357681398, Int.ofNat 8795293399122749, Int.negSucc 514947765130871, Int.negSucc 1830443074904282, Int.ofNat 1210662445475578, Int.negSucc 162880252268316, Int.negSucc 278309571588804,
    Int.ofNat 198740040422723, Int.negSucc 5508508635175, Int.negSucc 70962048915582, Int.ofNat 38582058532985, Int.ofNat 9200742846243, Int.negSucc 21137845483389, Int.ofNat 6751836112617, Int.ofNat 6100790475179,
    Int.negSucc 6291382469921, Int.ofNat 263899691689, Int.ofNat 2914185972425, Int.negSucc 1617867280748, Int.negSucc 675298590144, Int.ofNat 1176211500473, Int.negSucc 204503523153, Int.negSucc 513932819998,
    Int.ofNat 395439411650, Int.ofNat 141543587908, Int.negSucc 276605409624, Int.ofNat 84114217648, Int.ofNat 138974097005, Int.negSucc 145771047763, Int.negSucc 32510514630, Int.ofNat 62723723166,
    Int.negSucc 67205084338, Int.negSucc 41478084470, Int.ofNat 47989795531, Int.ofNat 12553102090, Int.negSucc 6210149394, Int.ofNat 51408413849, Int.ofNat 31131592576, Int.negSucc 33400069486,
    Int.negSucc 18128667678, Int.negSucc 1738892877, Int.negSucc 37089676914, Int.negSucc 29859709004, Int.ofNat 23604427811, Int.ofNat 28710993937, Int.ofNat 6289690243, Int.ofNat 4353510359,
    Int.ofNat 7579781689, Int.ofNat 4230273697, Int.negSucc 18831435064, Int.negSucc 40307953248, Int.negSucc 33151294114, Int.negSucc 9432259661, Int.ofNat 14637166825, Int.ofNat 26281272379,
    Int.ofNat 24721119924, Int.ofNat 17668415999, Int.ofNat 10091275735, Int.ofNat 4911217677, Int.ofNat 2059110878, Int.ofNat 751945486, Int.ofNat 245770729, Int.ofNat 69860079
],
  [
    Int.negSucc 815639136885709558, Int.ofNat 1569420061795674474, Int.negSucc 1385083562473646386, Int.ofNat 1087035495109750836, Int.negSucc 702254763099032744, Int.ofNat 282116569293058634, Int.ofNat 104216153446814652, Int.negSucc 389286633400738067,
    Int.ofNat 530891356719080990, Int.negSucc 527287828190445908, Int.ofNat 415838293829428539, Int.negSucc 255933639957700225, Int.ofNat 105215476285251237, Int.negSucc 597539549233577, Int.negSucc 48416181587887123, Int.ofNat 53936175014109067,
    Int.negSucc 37216476216092671, Int.ofNat 16960233122383059, Int.negSucc 3273462249196130, Int.negSucc 2159188372472145, Int.ofNat 2311436240753890, Int.negSucc 816163009540306, Int.negSucc 218428226898162, Int.ofNat 389480641543931,
    Int.negSucc 143315390738701, Int.negSucc 62453445079357, Int.ofNat 88806543130969, Int.negSucc 23129735372238, Int.negSucc 24454901940316, Int.ofNat 22964447018771, Int.negSucc 1355393274167, Int.negSucc 9808383128156,
    Int.ofNat 5754392292159, Int.ofNat 1696980689089, Int.negSucc 3756302029024, Int.ofNat 1095150854461, Int.ofNat 1355139675417, Int.negSucc 1274470351573, Int.negSucc 32918993812, Int.ofNat 722378624033,
    Int.negSucc 312139465876, Int.negSucc 202392405252, Int.ofNat 302757807044, Int.negSucc 12888211671, Int.negSucc 163362084598, Int.ofNat 69689561856, Int.ofNat 27059943035, Int.negSucc 91480112802,
    Int.negSucc 26727644534, Int.ofNat 31108457934, Int.ofNat 927027907, Int.negSucc 13596572775, Int.ofNat 45156644329, Int.ofNat 48466587745, Int.negSucc 10929365663, Int.negSucc 15921599012,
    Int.negSucc 1944240145, Int.negSucc 25727950007, Int.negSucc 36666166072, Int.negSucc 9971639981, Int.ofNat 16387808035, Int.ofNat 27279138618, Int.ofNat 11398301695, Int.negSucc 2326667087,
    Int.ofNat 10357753700, Int.ofNat 2682883502, Int.negSucc 24663063675, Int.negSucc 39040272935, Int.negSucc 31736452325, Int.negSucc 5598680535, Int.ofNat 17533097892, Int.ofNat 26495624232,
    Int.ofNat 24308890115, Int.ofNat 16474159535, Int.ofNat 9242396446, Int.ofNat 4370402142, Int.ofNat 1778771245, Int.ofNat 642857300, Int.ofNat 200255581, Int.ofNat 57448013
],
  [
    Int.ofNat 190293361090725214, Int.negSucc 332667301277243486, Int.ofNat 195993550028286797, Int.ofNat 7437054090055650, Int.negSucc 240444519116986738, Int.ofNat 454933077096850573, Int.negSucc 602843756757604846, Int.ofNat 651132880725467444,
    Int.negSucc 594000326654991812, Int.ofNat 455530098950411812, Int.negSucc 280413653565161157, Int.ofNat 116773549584158160, Int.ofNat 766327460413507, Int.negSucc 60205078863776317, Int.ofNat 70606626189225160, Int.negSucc 52623746535974673,
    Int.ofNat 27147050460812397, Int.negSucc 7595588610675450, Int.negSucc 1882696649515092, Int.ofNat 3584913917892486, Int.negSucc 1899127745862956, Int.ofNat 120518633362085, Int.ofNat 549465292022716, Int.negSucc 378740885351813,
    Int.ofNat 27775106402420, Int.ofNat 127020366977202, Int.negSucc 84359328553936, Int.negSucc 3890644058380, Int.ofNat 37895608887128, Int.negSucc 19487068984658, Int.negSucc 6276254887996, Int.ofNat 12395952448352,
    Int.negSucc 3800205720275, Int.negSucc 3971659448213, Int.ofNat 3982496693737, Int.negSucc 117709019926, Int.negSucc 1992278502622, Int.ofNat 1118335295828, Int.ofNat 509421766530, Int.negSucc 851052807491,
    Int.ofNat 193977562898, Int.ofNat 424793510469, Int.negSucc 315709825433, Int.negSucc 59834868463, Int.ofNat 225268682054, Int.negSucc 118833451199, Int.negSucc 99207285145, Int.ofNat 75533181807,
    Int.negSucc 35688063471, Int.negSucc 50533078060, Int.ofNat 42040397234, Int.ofNat 30412209916, Int.ofNat 920355557, Int.ofNat 35849200324, Int.ofNat 24540672219, Int.negSucc 31977680152,
    Int.negSucc 24536175941, Int.negSucc 5856006399, Int.negSucc 32306156255, Int.negSucc 22758551852, Int.ofNat 31113014225, Int.ofNat 29044984385, Int.negSucc 478754214, Int.ofNat 4811786143,
    Int.ofNat 8679955477, Int.negSucc 2326897912, Int.negSucc 25279881484, Int.negSucc 41623137284, Int.negSucc 27749004239, Int.negSucc 1434254178, Int.ofNat 19523613560, Int.ofNat 27379963280,
    Int.ofNat 23160225527, Int.ofNat 15387880627, Int.ofNat 8311590212, Int.ofNat 3808763480, Int.ofNat 1529307589, Int.ofNat 524740561, Int.ofNat 165115525, Int.ofNat 43726503
],
  [
    Int.ofNat 257103903723829161, Int.negSucc 534671692080056182, Int.ofNat 589512224813144287, Int.negSucc 660121013653957338, Int.ofNat 719464027340439525, Int.negSucc 738956271346215169, Int.ofNat 697731057259973830, Int.negSucc 591160735498413204,
    Int.ofNat 434402792923964838, Int.negSucc 258285341073289033, Int.ofNat 98552637382385114, Int.ofNat 16861673894965280, Int.negSucc 76671769573418717, Int.ofNat 87444661173958186, Int.negSucc 67524626743430276, Int.ofNat 37578177539550665,
    Int.negSucc 12657286195536828, Int.negSucc 1075048199051826, Int.ofNat 4857434350710107, Int.negSucc 3330872126707189, Int.ofNat 799776658233723, Int.ofNat 585079127144292, Int.negSucc 677770918118209, Int.ofNat 227701344373495,
    Int.ofNat 113297685533447, Int.negSucc 160443453321172, Int.ofNat 51872820985038, Int.ofNat 36257772256941, Int.negSucc 43928757271613, Int.ofNat 9477838022966, Int.ofNat 14564396965109, Int.negSucc 12771722687017,
    Int.ofNat 209299402422, Int.ofNat 6116424319002, Int.negSucc 3528052243822, Int.negSucc 1163797706597, Int.ofNat 2460240811352, Int.negSucc 712769368369, Int.negSucc 895095746316, Int.ofNat 882755550812,
    Int.ofNat 72779678891, Int.negSucc 497275579498, Int.ofNat 236978246892, Int.ofNat 186212541439, Int.negSucc 248320393290, Int.negSucc 8669530201, Int.ofNat 113649528386, Int.negSucc 98164592591,
    Int.negSucc 66848325213, Int.ofNat 66429098741, Int.ofNat 18981194936, Int.negSucc 33264786044, Int.ofNat 51320610156, Int.ofNat 59237197812, Int.negSucc 32590877042, Int.negSucc 27310311454,
    Int.ofNat 8776093988, Int.negSucc 29474503209, Int.negSucc 42521583120, Int.ofNat 5893117396, Int.ofNat 26311784239, Int.ofNat 19394524348, Int.ofNat 8310461729, Int.negSucc 1060216744,
    Int.ofNat 8590276992, Int.negSucc 2939730338, Int.negSucc 32276475986, Int.negSucc 39259902068, Int.negSucc 24537692135, Int.ofNat 2450263742, Int.ofNat 22582763651, Int.ofNat 27017128794,
    Int.ofNat 22312677270, Int.ofNat 14046514143, Int.ofNat 7352269850, Int.ofNat 3302110657, Int.ofNat 1256367345, Int.ofNat 434742050, Int.ofNat 125689302, Int.ofNat 34651746
],
  [
    Int.negSucc 398495140788015207, Int.ofNat 795161402030490706, Int.negSucc 786173533755666708, Int.ofNat 760762387781805301, Int.negSucc 707472648210675381, Int.ofNat 617875278701460593, Int.negSucc 491802770273428510, Int.ofNat 340247272883802222,
    Int.negSucc 183933647556609853, Int.ofNat 47366636989479500, Int.ofNat 49445619534559290, Int.negSucc 97854664823046647, Int.ofNat 102769982400635246, Int.negSucc 79300872999524516, Int.ofNat 45805348825062084, Int.negSucc 16926586750885078,
    Int.negSucc 276853507377410, Int.ofNat 6079626206868536, Int.negSucc 4935593647917317, Int.ofNat 1757231895575115, Int.ofNat 448280307861527, Int.negSucc 983158867712259, Int.ofNat 531755998486215, Int.ofNat 15054429614272,
    Int.negSucc 223448527874153, Int.ofNat 141273299691112, Int.ofNat 3105010388232, Int.negSucc 63145477011315, Int.ofNat 37852330166114, Int.ofNat 5482769590032, Int.negSucc 20888732266494, Int.ofNat 9754942812611,
    Int.ofNat 4382084895150, Int.negSucc 7382412062772, Int.ofNat 2003374742440, Int.ofNat 2658770272918, Int.negSucc 2544299521654, Int.ofNat 30796235686, Int.ofNat 1389337459350, Int.negSucc 752958715989,
    Int.negSucc 323094740039, Int.ofNat 638999091554, Int.negSucc 149027371833, Int.negSucc 278549979253, Int.ofNat 233469413177, Int.negSucc 7177842157, Int.negSucc 166555520722, Int.ofNat 43318544320,
    Int.ofNat 23548925959, Int.negSucc 43881752543, Int.ofNat 13879905819, Int.ofNat 50088881119, Int.ofNat 20810902585, Int.ofNat 7815621626, Int.ofNat 9947353691, Int.negSucc 19874562898,
    Int.negSucc 30666514955, Int.negSucc 16208352547, Int.negSucc 21119382508, Int.negSucc 10466054683, Int.ofNat 33836681287, Int.ofNat 27101271310, Int.negSucc 6309165152, Int.ofNat 5206656756,
    Int.ofNat 8809327264, Int.negSucc 11253403275, Int.negSucc 31920121253, Int.negSucc 40191827203, Int.negSucc 19859234495, Int.ofNat 7613688162, Int.ofNat 23915269267, Int.ofNat 27368621004,
    Int.ofNat 20802250674, Int.ofNat 12708941192, Int.ofNat 6447771708, Int.ofNat 2744418378, Int.ofNat 1048192902, Int.ofNat 332393405, Int.ofNat 100035408, Int.ofNat 24165977
],
  [
    Int.ofNat 304118342281231237, Int.negSucc 596596169696503238, Int.ofNat 560990772288550323, Int.negSucc 500134709511569401, Int.ofNat 414159724306062018, Int.negSucc 307047967332202245, Int.ofNat 188211127927255496, Int.negSucc 71975460696723419,
    Int.negSucc 25501986838585966, Int.ofNat 91043358650818887, Int.negSucc 118962170474219379, Int.ofNat 113051030076851302, Int.negSucc 84900197455244887, Int.ofNat 49255548411726681, Int.negSucc 18636457228074249, Int.negSucc 307312139663665,
    Int.ofNat 7345023116595124, Int.negSucc 6497583931486129, Int.ofNat 2804453471264239, Int.ofNat 184505528608396, Int.negSucc 1253353715645402, Int.ofNat 904069220749453, Int.negSucc 174394985188598, Int.negSucc 245887216313705,
    Int.ofNat 249335714760712, Int.negSucc 68248198060886, Int.negSucc 62740246557093, Int.ofNat 72238192527965, Int.negSucc 18597461114436, Int.negSucc 21671244884431, Int.ofNat 22413136670903, Int.negSucc 3459710255390,
    Int.negSucc 8923071183581, Int.ofNat 7086908083693, Int.ofNat 311512964185, Int.negSucc 3836151207993, Int.ofNat 2067615427614, Int.ofNat 881270124827, Int.negSucc 1580538419265, Int.ofNat 423841513455,
    Int.ofNat 697826820565, Int.negSucc 599739859630, Int.negSucc 62117983157, Int.ofNat 402924584622, Int.negSucc 217157551759, Int.negSucc 157141471430, Int.ofNat 174117438930, Int.negSucc 51362881549,
    Int.negSucc 112186984580, Int.ofNat 77837343421, Int.ofNat 51406344101, Int.negSucc 43293654618, Int.ofNat 40582465317, Int.ofNat 65197359910, Int.negSucc 44922056274, Int.negSucc 41464417387,
    Int.ofNat 15424698256, Int.negSucc 27409264756, Int.negSucc 44905841087, Int.ofNat 21572507774, Int.ofNat 35680230066, Int.ofNat 7925064198, Int.ofNat 4884806354, Int.ofNat 2197851839,
    Int.ofNat 4250669836, Int.negSucc 10956959798, Int.negSucc 38816818332, Int.negSucc 36604962782, Int.negSucc 14521510112, Int.ofNat 11113379747, Int.ofNat 26635770418, Int.ofNat 26325142683,
    Int.ofNat 19454783054, Int.ofNat 11316658050, Int.ofNat 5453916947, Int.ofNat 2311195597, Int.ofNat 808682059, Int.ofNat 266173637, Int.ofNat 69942559, Int.ofNat 18411760
]
]

private def c2_HH_6_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 126383762830163911, Int.ofNat 241769004929071491, Int.negSucc 209553992368057185, Int.ofNat 158714331761108825, Int.negSucc 94204480969949554, Int.ofNat 23673148912108661, Int.ofNat 43049830815640224, Int.negSucc 95668179194290543,
    Int.ofNat 126077737572751140, Int.negSucc 131010114510732390, Int.ofNat 113385009316531657, Int.negSucc 81479631408334551, Int.ofNat 46037709204444229, Int.negSucc 16521021225579235, Int.negSucc 1807109803860575, Int.ofNat 8734573274529023,
    Int.negSucc 7776886583157015, Int.ofNat 3666118636225606, Int.negSucc 64706917654897, Int.negSucc 1491543315815694, Int.ofNat 1295807639316706, Int.negSucc 428409739154095, Int.negSucc 218098576614560, Int.ofNat 356557440584265,
    Int.negSucc 172691990307916, Int.negSucc 32842730916129, Int.ofNat 101961853018444, Int.negSucc 56237018608452, Int.negSucc 9278387161805, Int.ofNat 32926188805758, Int.negSucc 17173378440349, Int.negSucc 5133156798704,
    Int.ofNat 11825714232573, Int.negSucc 4812589331129, Int.negSucc 3137178062715, Int.ofNat 4444777316646, Int.negSucc 1004033058996, Int.negSucc 1758734630402, Int.ofNat 1614051917727, Int.ofNat 69858532783,
    Int.negSucc 905188143495, Int.ofNat 500091638200, Int.ofNat 248032981729, Int.negSucc 437312601332, Int.ofNat 78824319041, Int.ofNat 164851337078, Int.negSucc 175960160347, Int.negSucc 48366421387,
    Int.ofNat 88337579916, Int.negSucc 4437017691, Int.negSucc 32874797965, Int.ofNat 58488747681, Int.ofNat 54362583175, Int.negSucc 26621870305, Int.negSucc 15991112178, Int.ofNat 2235320854,
    Int.negSucc 32448276783, Int.negSucc 33031063065, Int.negSucc 3935844666, Int.ofNat 7817367953, Int.ofNat 28968504471, Int.ofNat 21937571081, Int.negSucc 8952306339, Int.ofNat 4907226540,
    Int.ofNat 6516781816, Int.negSucc 21983291376, Int.negSucc 37297469192, Int.negSucc 34704729781, Int.negSucc 9508281515, Int.ofNat 16741659657, Int.ofNat 27008010128, Int.ofNat 25872367122,
    Int.ofNat 17678039450, Int.ofNat 9813837227, Int.ofNat 4648473315, Int.ofNat 1808423003, Int.ofNat 652764029, Int.ofNat 187378969, Int.ofNat 53587964, Int.ofNat 11482598
],
  [
    Int.negSucc 12093516714571680, Int.ofNat 29983521538746694, Int.negSucc 46363269732205009, Int.ofNat 70349020513458224, Int.negSucc 97229872415129458, Int.ofNat 121162752667496671, Int.negSucc 136272720647160391, Int.ofNat 138152963974098646,
    Int.negSucc 125332050657186848, Int.ofNat 100062448900519778, Int.negSucc 67888998985670037, Int.ofNat 35945407603971626, Int.negSucc 10571288442795897, Int.negSucc 4729654128433426, Int.ofNat 10080648456732377, Int.negSucc 8484837526588983,
    Int.ofNat 4043335321332693, Int.negSucc 111189344437105, Int.negSucc 1740377744741445, Int.ofNat 1660620047987747, Int.negSucc 693522922439480, Int.negSucc 156917214686627, Int.ofNat 450234677942535, Int.negSucc 295905802653119,
    Int.ofNat 26376816362508, Int.ofNat 117869907670308, Int.negSucc 101246836207519, Int.ofNat 18178434611507, Int.ofNat 35713342008770, Int.negSucc 33944542815347, Int.ofNat 5629536495780, Int.ofNat 13179281790663,
    Int.negSucc 11582253530504, Int.ofNat 726631080803, Int.ofNat 5583018796650, Int.negSucc 3883618264543, Int.negSucc 567534491720, Int.ofNat 2493322362484, Int.negSucc 1155724371987, Int.negSucc 679231316937,
    Int.ofNat 1104515813243, Int.negSucc 242160897087, Int.negSucc 504382380827, Int.ofNat 444312759582, Int.negSucc 8061044709, Int.negSucc 303692567998, Int.ofNat 136917695172, Int.ofNat 50636970441,
    Int.negSucc 123733909112, Int.ofNat 43080285662, Int.ofNat 85639128662, Int.negSucc 25585654975, Int.ofNat 8415278913, Int.ofNat 54482472155, Int.negSucc 37551972486, Int.negSucc 53300069046,
    Int.ofNat 10014381695, Int.negSucc 16900873621, Int.negSucc 38293376468, Int.ofNat 31892117875, Int.ofNat 41364727601, Int.negSucc 4547132552, Int.ofNat 1565095441, Int.ofNat 6530561220,
    Int.negSucc 3477193583, Int.negSucc 20962257874, Int.negSucc 42156690010, Int.negSucc 29964440717, Int.negSucc 2186501094, Int.ofNat 19332928331, Int.ofNat 28802839672, Int.ofNat 24171490584,
    Int.ofNat 15869080485, Int.ofNat 8492381881, Int.ofNat 3710397554, Int.ofNat 1474386354, Int.ofNat 464794406, Int.ofNat 144586175, Int.ofNat 33583535, Int.ofNat 8386549
],
  [
    Int.ofNat 67385526803123874, Int.negSucc 135779940377228546, Int.ofNat 138179491665381918, Int.negSucc 140221457370927345, Int.ofNat 139442474760664322, Int.negSucc 133328889366132279, Int.ofNat 120150993043864024, Int.negSucc 99746509411371533,
    Int.ofNat 73938013757471106, Int.negSucc 46297648511098798, Int.ofNat 21196888147792400, Int.negSucc 2418619109052775, Int.negSucc 8105529678168195, Int.ofNat 10853610473576017, Int.negSucc 8292742893322640, Int.ofNat 3697546119678280,
    Int.ofNat 193479193616824, Int.negSucc 2039343021811814, Int.ofNat 1953882064074554, Int.negSucc 901810195405076, Int.negSucc 102456507799953, Int.ofNat 531578770944238, Int.negSucc 421241280078488, Int.ofNat 104474169800164,
    Int.ofNat 117223583645112, Int.negSucc 146057560501928, Int.ofNat 57954564574898, Int.ofNat 27329391352059, Int.negSucc 49330814658948, Int.ofNat 22443163687985, Int.ofNat 8854843696147, Int.negSucc 17734272405381,
    Int.ofNat 7630546555626, Int.ofNat 4109248806896, Int.negSucc 6765271792229, Int.ofNat 2243307683628, Int.ofNat 2234790529248, Int.negSucc 2595547494922, Int.ofNat 408262376190, Int.ofNat 1247180655889,
    Int.negSucc 953858032709, Int.negSucc 141922705192, Int.ofNat 649713146711, Int.negSucc 329964634203, Int.negSucc 230991206651, Int.ofNat 284465769803, Int.negSucc 69637257569, Int.negSucc 165839949403,
    Int.ofNat 110778686311, Int.ofNat 70126754591, Int.negSucc 72949591544, Int.ofNat 39183324933, Int.ofNat 89694519936, Int.negSucc 51429925107, Int.negSucc 51272823267, Int.ofNat 25149825353,
    Int.negSucc 24784571672, Int.negSucc 51291264116, Int.ofNat 15158592648, Int.ofNat 30165742772, Int.ofNat 15882282591, Int.ofNat 13340824537, Int.negSucc 6536735430, Int.ofNat 2816979379,
    Int.ofNat 209824728, Int.negSucc 32800219466, Int.negSucc 39303974291, Int.negSucc 24385532209, Int.ofNat 2554481296, Int.ofNat 24544611195, Int.ofNat 28041722768, Int.ofNat 22775917452,
    Int.ofNat 13998437782, Int.ofNat 6962773879, Int.ofNat 3062193616, Int.ofNat 1067145633, Int.ofNat 361756108, Int.ofNat 91441279, Int.ofNat 24690080, Int.ofNat 4508509
],
  [
    Int.negSucc 59389475247348632, Int.ofNat 117473009119609557, Int.negSucc 113367173408090461, Int.ofNat 105995154940019224, Int.negSucc 94882201506812983, Int.ofNat 79920046079397491, Int.negSucc 61722449534369895, Int.ofNat 41803310390909818,
    Int.negSucc 22432312350916804, Int.ofNat 6128587363149915, Int.ofNat 5082011972479618, Int.negSucc 10357656514152431, Int.ofNat 10352898302438711, Int.negSucc 6960136650318068, Int.ofNat 2562841753726877, Int.ofNat 861603593958753,
    Int.negSucc 2365938128808755, Int.ofNat 2118286753689176, Int.negSucc 983295949775028, Int.negSucc 103889688674671, Int.ofNat 612430932569528, Int.negSucc 533895680364955, Int.ofNat 183431707351859, Int.ofNat 106138625760023,
    Int.negSucc 186025903864057, Int.ofNat 104361145117926, Int.ofNat 8117702862369, Int.negSucc 59723506977984, Int.ofNat 42665556489945, Int.negSucc 1937841127263, Int.negSucc 20711688709976, Int.ofNat 16146517200874,
    Int.negSucc 643820488697, Int.negSucc 8161152250396, Int.ofNat 5998851618292, Int.ofNat 391917982592, Int.negSucc 3526002478854, Int.ofNat 2137835956939, Int.ofNat 635617169410, Int.negSucc 1592872537618,
    Int.ofNat 668189773884, Int.ofNat 515109087862, Int.negSucc 729615358772, Int.ofNat 132494063709, Int.ofNat 295074763593, Int.negSucc 303631781374, Int.negSucc 32155991298, Int.ofNat 152312142397,
    Int.negSucc 55290423434, Int.negSucc 34358357536, Int.ofNat 91982317966, Int.ofNat 30085581932, Int.negSucc 35388998552, Int.ofNat 14878158216, Int.negSucc 7261102146, Int.negSucc 53226601777,
    Int.negSucc 13184922937, Int.ofNat 1113643069, Int.negSucc 17243486286, Int.ofNat 31378993462, Int.ofNat 39405925259, Int.negSucc 13372606614, Int.negSucc 1216765106, Int.ofNat 9374903915,
    Int.negSucc 14617297176, Int.negSucc 31216624003, Int.negSucc 39910122300, Int.negSucc 18868210247, Int.ofNat 11021774762, Int.ofNat 25734136795, Int.ofNat 28395010104, Int.ofNat 20595228117,
    Int.ofNat 11891522887, Int.ofNat 5832108708, Int.ofNat 2265530428, Int.ofNat 839157551, Int.ofNat 231918307, Int.ofNat 67749469, Int.ofNat 13367102, Int.ofNat 3145793
],
  [
    Int.ofNat 29294292363049737, Int.negSucc 57090439220674477, Int.ofNat 52651959098924259, Int.negSucc 45477541582371536, Int.ofNat 36012673569618208, Int.negSucc 25038212725381765, Int.ofNat 13695012841270066, Int.negSucc 3370842142413814,
    Int.negSucc 4569702705119132, Int.ofNat 9157029815536672, Int.negSucc 10152260581483711, Int.ofNat 8182319877966891, Int.negSucc 4564858074954744, Int.ofNat 854573331471256, Int.ofNat 1709471728916781, Int.negSucc 2602883145718907,
    Int.ofNat 2078161880588078, Int.negSucc 881778391793627, Int.negSucc 197948108578664, Int.ofNat 702530168890210, Int.negSucc 620035733102328, Int.ofNat 241922682665974, Int.ofNat 97375686105384, Int.negSucc 220841977787637,
    Int.ofNat 150685094372616, Int.negSucc 17536845536149, Int.negSucc 64260546048854, Int.ofNat 63272282036963, Int.negSucc 17974191757082, Int.negSucc 19163148757401, Int.ofNat 24485094001087, Int.negSucc 8425884814407,
    Int.negSucc 6895809249202, Int.ofNat 9606866387377, Int.negSucc 3082857391393, Int.negSucc 3103543491445, Int.ofNat 3878198001148, Int.negSucc 829752593072, Int.negSucc 1627494726452, Int.ofNat 1583780982676,
    Int.negSucc 53910109069, Int.negSucc 916153485337, Int.ofNat 616636284746, Int.ofNat 110268676556, Int.negSucc 494972470263, Int.ofNat 199925028436, Int.ofNat 131255586486, Int.negSucc 212102729801,
    Int.ofNat 48127366659, Int.ofNat 143934257066, Int.negSucc 64035971145, Int.negSucc 12222744037, Int.ofNat 98026225768, Int.negSucc 46427250910, Int.negSucc 82679238829, Int.ofNat 31109519199,
    Int.negSucc 5383367469, Int.negSucc 58816964553, Int.ofNat 28420359794, Int.ofNat 50090578370, Int.negSucc 1843175259, Int.ofNat 2599460669, Int.ofNat 697461293, Int.negSucc 2461000119,
    Int.negSucc 10795742595, Int.negSucc 40662639272, Int.negSucc 35641178994, Int.negSucc 9657409153, Int.ofNat 14697078656, Int.ofNat 29458588410, Int.ofNat 26551752806, Int.ofNat 18340833595,
    Int.ofNat 10141469978, Int.ofNat 4438992257, Int.ofNat 1803213400, Int.ofNat 547978701, Int.ofNat 173380422, Int.ofNat 37094264, Int.ofNat 9394582, Int.ofNat 1372570
],
  [
    Int.negSucc 6167615834932380, Int.ofNat 11526357351298390, Int.negSucc 9204903255764904, Int.ofNat 5686071853985926, Int.negSucc 1483913689368378, Int.negSucc 2729698519620102, Int.ofNat 6219120643148875, Int.negSucc 8334722188336118,
    Int.ofNat 8692941188833678, Int.negSucc 7323410694876726, Int.ofNat 4709030853714965, Int.negSucc 1666649448774647, Int.negSucc 915049961390557, Int.ofNat 2388124184439694, Int.negSucc 2569034413084732, Int.ofNat 1763663212652995,
    Int.negSucc 577902271556353, Int.negSucc 386969085146333, Int.ofNat 794717767978819, Int.negSucc 663006696801271, Int.ofNat 259366904815199, Int.ofNat 105458205505877, Int.negSucc 253250729708204, Int.ofNat 190987841683709,
    Int.negSucc 42928534353081, Int.negSucc 64930510958859, Int.ofNat 82004657382621, Int.negSucc 36633997462015, Int.negSucc 13369711460801, Int.ofNat 31077250191330, Int.negSucc 17975239257938, Int.negSucc 2767591044070,
    Int.ofNat 12043464225962, Int.negSucc 7609070226640, Int.negSucc 1006014054939, Int.ofNat 5016906000373, Int.negSucc 2970072939530, Int.negSucc 728239853311, Int.ofNat 2237991434913, Int.negSucc 1067124560672,
    Int.negSucc 595632013997, Int.ofNat 1019119913918, Int.negSucc 347305283354, Int.negSucc 421677890134, Int.ofNat 423431440340, Int.negSucc 57743582148, Int.negSucc 242735624378, Int.ofNat 152572531416,
    Int.ofNat 93125640495, Int.negSucc 102135671208, Int.ofNat 40682575312, Int.ofNat 103268561448, Int.negSucc 62798171138, Int.negSucc 52171923927, Int.ofNat 31596915126, Int.negSucc 31612031543,
    Int.negSucc 48842051275, Int.ofNat 19811696703, Int.ofNat 18319482921, Int.ofNat 17965262469, Int.ofNat 27084011891, Int.negSucc 13743620762, Int.negSucc 3560872912, Int.ofNat 6993092003,
    Int.negSucc 27563009926, Int.negSucc 38385358298, Int.negSucc 30339867897, Int.negSucc 4135474231, Int.ofNat 22765621455, Int.ofNat 28960252237, Int.ofNat 25228219961, Int.ofNat 15992583676,
    Int.ofNat 8003007116, Int.ofNat 3583681393, Int.ofNat 1205802462, Int.ofNat 413904339, Int.ofNat 96426642, Int.ofNat 26283182, Int.ofNat 4136681, Int.ofNat 911244
],
  [
    Int.negSucc 2369297024661649, Int.ofNat 4927550741504361, Int.negSucc 5430923959960461, Int.ofNat 6069989971631296, Int.negSucc 6585539231958149, Int.ofNat 6697772168988812, Int.negSucc 6184970608808914, Int.ofNat 4966398525927965,
    Int.negSucc 3160153737723883, Int.ofNat 1085180426503459, Int.ofNat 813646397322931, Int.negSucc 2105880851799181, Int.ofNat 2534576484482730, Int.negSucc 2122563785110573, Int.ofNat 1167789721019785, Int.negSucc 117608098054551,
    Int.negSucc 623181490852131, Int.ofNat 855921627959865, Int.negSucc 641015426522275, Int.ofNat 219679605672111, Int.ofNat 140762575276839, Int.negSucc 285372679136684, Int.ofNat 219927370769707, Int.negSucc 60475234803058,
    Int.negSucc 66054202028285, Int.ofNat 98337332547738, Int.negSucc 55151472845271, Int.negSucc 4957797220178, Int.ofNat 35324442739403, Int.negSucc 27853936011573, Int.ofNat 3729361473652, Int.ofNat 12558362620546,
    Int.negSucc 12204664875820, Int.ofNat 2550468094486, Int.ofNat 4988881496447, Int.negSucc 5184224166446, Int.ofNat 1011402303158, Int.ofNat 2305762525647, Int.negSucc 2219298613606, Int.ofNat 226196899430,
    Int.ofNat 1169877267530, Int.negSucc 976174810011, Int.negSucc 56043567176, Int.ofNat 567595085659, Int.negSucc 402646750159, Int.negSucc 107237445136, Int.ofNat 272235808521, Int.negSucc 88756487957,
    Int.negSucc 76098649505, Int.ofNat 144673798241, Int.ofNat 18301973458, Int.negSucc 69668364349, Int.ofNat 47174315491, Int.negSucc 4975507059, Int.negSucc 85879547501, Int.ofNat 4021572512,
    Int.ofNat 19965168549, Int.negSucc 40325113444, Int.ofNat 27833627869, Int.ofNat 57026554640, Int.negSucc 16186706348, Int.negSucc 7290432907, Int.ofNat 8848971128, Int.negSucc 11927091194,
    Int.negSucc 24789983760, Int.negSucc 41696276777, Int.negSucc 24869057310, Int.ofNat 7322506489, Int.ofNat 24590142787, Int.ofNat 30281979867, Int.ofNat 22625313664, Int.ofNat 13214604004,
    Int.ofNat 6569835255, Int.ofNat 2468715772, Int.ofNat 921531194, Int.ofNat 234923985, Int.ofNat 68944853, Int.ofNat 11727952, Int.ofNat 2767377, Int.ofNat 288182
],
  [
    Int.ofNat 1934173707539632, Int.negSucc 3808652273538109, Int.ofNat 3613175976454921, Int.negSucc 3240246342689007, Int.ofNat 2645194878983549, Int.negSucc 1810930417435177, Int.ofNat 778759565774558, Int.ofNat 334779850272353,
    Int.negSucc 1346831080758542, Int.ofNat 2050571627901207, Int.negSucc 2282794572983592, Int.ofNat 1994258163042777, Int.negSucc 1288504087650964, Int.ofNat 402508639980661, Int.ofNat 374416263851870, Int.negSucc 812924837843794,
    Int.ofNat 834599708780419, Int.negSucc 533950265470991, Int.ofNat 118100711160368, Int.ofNat 202679486317207, Int.negSucc 313776628786934, Int.ofNat 231250596159388, Int.negSucc 62928144225707, Int.negSucc 72471608572668,
    Int.ofNat 112740845223527, Int.negSucc 70827624805810, Int.ofNat 3285672074222, Int.ofNat 38020477409164, Int.negSucc 37110711640686, Int.ofNat 11533643478088, Int.ofNat 11200028063855, Int.negSucc 16206952555149,
    Int.ofNat 7133221172867, Int.ofNat 3521934155465, Int.negSucc 6882999926931, Int.ofNat 3361495271447, Int.ofNat 1490244337472, Int.negSucc 3056858582754, Int.ofNat 1392750491798, Int.ofNat 836064042776,
    Int.negSucc 1467660886230, Int.ofNat 512564541387, Int.ofNat 484678176172, Int.negSucc 705914502369, Int.ofNat 143777037315, Int.ofNat 298284614875, Int.negSucc 283033579318, Int.ofNat 1684433463,
    Int.ofNat 223075251038, Int.negSucc 79970048618, Int.negSucc 58091071020, Int.ofNat 133154357009, Int.negSucc 43116914513, Int.negSucc 115743236148, Int.ofNat 46244088202, Int.ofNat 10487717709,
    Int.negSucc 74038787509, Int.ofNat 28060288547, Int.ofNat 56874485213, Int.negSucc 3160156301, Int.ofNat 6203070010, Int.negSucc 4461548728, Int.negSucc 6743171220, Int.negSucc 3441431250,
    Int.negSucc 38447835549, Int.negSucc 38234118502, Int.negSucc 13650933575, Int.ofNat 11715526384, Int.ofNat 30372298752, Int.ofNat 28195714408, Int.ofNat 19841758873, Int.ofNat 11065570163,
    Int.ofNat 4695010242, Int.ofNat 1912107378, Int.ofNat 536501530, Int.ofNat 169665693, Int.ofNat 31310475, Int.ofNat 7910777, Int.ofNat 884995, Int.ofNat 181195
]
]

private def c2_HH_6_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 171736149461671, Int.negSucc 400482284023815, Int.ofNat 567479894341741, Int.negSucc 829847515448559, Int.ofNat 1157104287339863, Int.negSucc 1497497219372479, Int.ofNat 1778423788682566, Int.negSucc 1916392258967478,
    Int.ofNat 1838796353765572, Int.negSucc 1512504227098705, Int.ofNat 969090823925714, Int.negSucc 312015420131255, Int.negSucc 304663568676033, Int.ofNat 725172251913552, Int.negSucc 851827673031853, Int.ofNat 687913767707231,
    Int.negSucc 339463847235778, Int.negSucc 30655344183372, Int.ofNat 275492273344728, Int.negSucc 327465425917624, Int.ofNat 217886541640355, Int.negSucc 45316291941638, Int.negSucc 87053695738390, Int.ofNat 125177377106527,
    Int.negSucc 81118601406088, Int.ofNat 8315772685089, Int.ofNat 40612002002863, Int.negSucc 45150012160975, Int.ofNat 19190338313390, Int.ofNat 8791775747470, Int.negSucc 19349773632247, Int.ofNat 12055210624443,
    Int.ofNat 934562427508, Int.negSucc 7832803941485, Int.ofNat 5975306465614, Int.negSucc 173647743615, Int.negSucc 3358658639590, Int.ofNat 2737500942974, Int.negSucc 64603332012, Int.negSucc 1612304000656,
    Int.ofNat 1216561291472, Int.ofNat 45302512978, Int.negSucc 812415818156, Int.ofNat 492289972889, Int.ofNat 102673463483, Int.negSucc 375952776979, Int.ofNat 166222801435, Int.ofNat 164931361271,
    Int.negSucc 144749750875, Int.ofNat 25251468567, Int.ofNat 129351626205, Int.negSucc 80618886600, Int.negSucc 61256791763, Int.ofNat 46341709733, Int.negSucc 40925210140, Int.negSucc 50151812741,
    Int.ofNat 36062999338, Int.ofNat 9446578765, Int.ofNat 11607838567, Int.ofNat 41871617759, Int.negSucc 18337267079, Int.negSucc 13047268260, Int.ofNat 10855672588, Int.negSucc 24783520266,
    Int.negSucc 36720429875, Int.negSucc 32717284221, Int.negSucc 7797598816, Int.ofNat 22743159275, Int.ofNat 29890428042, Int.ofNat 26785729744, Int.ofNat 17018369682, Int.ofNat 8272786336,
    Int.ofNat 3692460466, Int.ofNat 1148254248, Int.ofNat 391802018, Int.ofNat 78777318, Int.ofNat 21307931, Int.ofNat 2568688, Int.ofNat 560793, Int.ofNat 31310
],
  [
    Int.negSucc 753103983499642, Int.ofNat 1505798987714429, Int.negSucc 1499828031316469, Int.ofNat 1474599704585136, Int.negSucc 1409021700942895, Int.ofNat 1278621099520066, Int.negSucc 1062426515101797, Int.ofNat 752759192788786,
    Int.negSucc 365203684178737, Int.negSucc 55503171268579, Int.ofNat 439093395143706, Int.negSucc 705922644782044, Int.ofNat 793336156653934, Int.negSucc 683293156722935, Int.ofNat 417533756668077, Int.negSucc 89571274716916,
    Int.negSucc 188292135152399, Int.ofNat 329739945899984, Int.negSucc 310317961151965, Int.ofNat 173959003620099, Int.negSucc 6785956854069, Int.negSucc 109036232660497, Int.ofNat 134073523286885, Int.negSucc 83641823691354,
    Int.ofNat 7581391781952, Int.ofNat 44603986094403, Int.negSucc 51784970943996, Int.ofNat 25462246647560, Int.ofNat 6374619614878, Int.negSucc 21686776044438, Int.ofNat 16655588476191, Int.negSucc 2231586046395,
    Int.negSucc 7979907896545, Int.ofNat 8379804274985, Int.negSucc 2341505793206, Int.negSucc 3053016974618, Int.ofNat 3959608957231, Int.negSucc 1320853268065, Int.negSucc 1369861258982, Int.ofNat 1882258924157,
    Int.negSucc 656265564915, Int.negSucc 698497375940, Int.ofNat 868863463704, Int.negSucc 272995273643, Int.negSucc 352763361948, Int.ofNat 393642166338, Int.negSucc 24914062119, Int.negSucc 180512342147,
    Int.ofNat 181551437337, Int.ofNat 53061981908, Int.negSucc 128301162873, Int.ofNat 57128820318, Int.ofNat 21050113103, Int.negSucc 120376837840, Int.ofNat 8044249415, Int.ofNat 51542593350,
    Int.negSucc 56626683546, Int.ofNat 18090578453, Int.ofNat 75234346725, Int.negSucc 19588249517, Int.negSucc 15006415656, Int.ofNat 8590469979, Int.negSucc 13120255191, Int.negSucc 20535878001,
    Int.negSucc 41576502221, Int.negSucc 27696147674, Int.ofNat 6935233308, Int.ofNat 24812959905, Int.ofNat 31890078177, Int.ofNat 23670611830, Int.ofNat 13453177733, Int.ofNat 6621807545,
    Int.ofNat 2301697761, Int.ofNat 848957219, Int.ofNat 186897729, Int.ofNat 54124954, Int.ofNat 7054976, Int.ofNat 1640963, Int.ofNat 98180, Int.ofNat 18544
],
  [
    Int.ofNat 208338617894090, Int.negSucc 396880522900034, Int.ofNat 337193060047764, Int.negSucc 237251686499456, Int.ofNat 98474136780813, Int.ofNat 73315936222415, Int.negSucc 264889378057450, Int.ofNat 453680198645906,
    Int.negSucc 608505634377950, Int.ofNat 694514669411834, Int.negSucc 682763519311458, Int.ofNat 562161821277725, Int.negSucc 349530217433649, Int.ofNat 91309679400524, Int.ofNat 146470819538447, Int.negSucc 299913475021158,
    Int.ofNat 331865631856761, Int.negSucc 248973832180056, Int.ofNat 99636702370127, Int.ofNat 46881387439729, Int.negSucc 132526433384903, Int.ofNat 135385823733183, Int.negSucc 75800407737095, Int.negSucc 708418621974,
    Int.ofNat 50981441732845, Int.negSucc 56864700313874, Int.ofNat 29244249748874, Int.ofNat 5165666366289, Int.negSucc 23766902517092, Int.ofNat 20663319947393, Int.negSucc 5442202640600, Int.negSucc 7532516410658,
    Int.ofNat 10374935663782, Int.negSucc 4735050801512, Int.negSucc 2127739431012, Int.ofNat 4787944105069, Int.negSucc 2717115588183, Int.negSucc 695881494613, Int.ofNat 2256834821248, Int.negSucc 1427209795219,
    Int.negSucc 319201879566, Int.ofNat 1085312752810, Int.negSucc 688416195266, Int.negSucc 189820976517, Int.ofNat 539281821669, Int.negSucc 249405515809, Int.negSucc 145976760129, Int.ofNat 309165036515,
    Int.negSucc 43636460232, Int.negSucc 143532315686, Int.ofNat 152976110654, Int.negSucc 14414142807, Int.negSucc 158021000081, Int.ofNat 53418215602, Int.ofNat 38951558166, Int.negSucc 89583332727,
    Int.ofNat 27597513540, Int.ofNat 69695553584, Int.negSucc 10784326916, Int.ofNat 6859079588, Int.negSucc 5969242605, Int.negSucc 14288175747, Int.ofNat 664710694, Int.negSucc 36801974777,
    Int.negSucc 39351819179, Int.negSucc 13616328308, Int.ofNat 11628764565, Int.ofNat 32267376265, Int.ofNat 29303208482, Int.ofNat 20072908353, Int.ofNat 10991713538, Int.ofNat 4316064570,
    Int.ofNat 1725240357, Int.ofNat 418254473, Int.ofNat 129735437, Int.ofNat 18354383, Int.ofNat 4545242, Int.ofNat 292257, Int.ofNat 58601, Int.ofNat 0
],
  [
    Int.ofNat 241749328135126, Int.negSucc 490757062013031, Int.ofNat 511056696833794, Int.negSucc 540015790777924, Int.ofNat 570068272598370, Int.negSucc 590698144164190, Int.ofNat 589078205618808, Int.negSucc 552211976038886,
    Int.ofNat 470127550627696, Int.negSucc 340503511053128, Int.ofNat 172588311986468, Int.ofNat 10729698076822, Int.negSucc 175955537693936, Int.ofNat 286936369527482, Int.negSucc 317457593133721, Int.ofNat 262645203271674,
    Int.negSucc 144694136025226, Int.ofNat 6952497418512, Int.ofNat 101612516212467, Int.negSucc 146894997223378, Int.ofNat 123513723630636, Int.negSucc 55822623769904, Int.negSucc 16501525093038, Int.ofNat 59083049409757,
    Int.negSucc 59448658474611, Int.ofNat 29316583533768, Int.ofNat 6329633373077, Int.negSucc 26167170315561, Int.ofNat 23862578376855, Int.negSucc 7989004749988, Int.negSucc 7064083239267, Int.ofNat 12059715868467,
    Int.negSucc 7101376784066, Int.negSucc 846754231027, Int.ofNat 5253691647162, Int.negSucc 4148506029963, Int.ofNat 359972510430, Int.ofNat 2285215003726, Int.negSucc 2187909188639, Int.ofNat 352890506812,
    Int.ofNat 1026996545984, Int.negSucc 1088890294724, Int.ofNat 168279073273, Int.ofNat 498157597660, Int.negSucc 462314538346, Int.ofNat 30792715998, Int.ofNat 315583253991, Int.negSucc 160525590068,
    Int.negSucc 57416951890, Int.ofNat 178418766344, Int.negSucc 80249751531, Int.negSucc 103438499286, Int.ofNat 71109280677, Int.negSucc 32998280612, Int.negSucc 66924656971, Int.ofNat 57180266138,
    Int.ofNat 14297401766, Int.negSucc 4818834361, Int.ofNat 52783811016, Int.negSucc 19080304918, Int.negSucc 25619217234, Int.ofNat 13509813373, Int.negSucc 24008404995, Int.negSucc 36507839924,
    Int.negSucc 31848769440, Int.negSucc 7708527990, Int.ofNat 25373697282, Int.ofNat 31350328924, Int.ofNat 27232194980, Int.ofNat 16805230697, Int.ofNat 7556889806, Int.ofNat 3285144871,
    Int.ofNat 882955641, Int.ofNat 293562013, Int.ofNat 45271380, Int.ofNat 11929739, Int.ofNat 826966, Int.ofNat 175804, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 194701251979492, Int.ofNat 384196269096147, Int.negSucc 367953415803777, Int.ofNat 338814155441725, Int.negSucc 294344668452607, Int.ofNat 232273230629802, Int.negSucc 151940887428759, Int.ofNat 55647832078779,
    Int.ofNat 49750479409293, Int.negSucc 152434524724960, Int.ofNat 236312429074370, Int.negSucc 284344634681697, Int.ofNat 283301748054925, Int.negSucc 229845356696935, Int.ofNat 134267061075626, Int.negSucc 20646812543371,
    Int.negSucc 79601410574222, Int.ofNat 137982029565511, Int.negSucc 140702072743099, Int.ofNat 94533041642835, Int.negSucc 24694245667927, Int.negSucc 36983800541584, Int.ofNat 66365676558808, Int.negSucc 57910400328977,
    Int.ofNat 24787821705025, Int.ofNat 10357197132201, Int.negSucc 28977506136550, Int.ofNat 25892996420396, Int.negSucc 9239505016082, Int.negSucc 7097521289785, Int.ofNat 13493078020374, Int.negSucc 9101746120517,
    Int.ofNat 388763221390, Int.ofNat 5502872513728, Int.negSucc 5439824450959, Int.ofNat 1547474881621, Int.ofNat 2078313885040, Int.negSucc 2869299153923, Int.ofNat 1169927660675, Int.ofNat 758990495178,
    Int.negSucc 1441383959024, Int.ofNat 664133790413, Int.ofNat 311191951201, Int.negSucc 657815026937, Int.ofNat 317564130592, Int.ofNat 216770015430, Int.negSucc 299357744974, Int.ofNat 121401725556,
    Int.ofNat 157269599297, Int.negSucc 181623878035, Int.ofNat 11643716999, Int.ofNat 76802689217, Int.negSucc 137539108364, Int.negSucc 13972347247, Int.ofNat 94475290492, Int.negSucc 59032523168,
    Int.negSucc 3219476347, Int.ofNat 94676430391, Int.negSucc 22303326128, Int.negSucc 28816791844, Int.ofNat 11040924451, Int.negSucc 15749296597, Int.negSucc 20113901890, Int.negSucc 40194194621,
    Int.negSucc 27422959836, Int.ofNat 10653646804, Int.ofNat 27140915864, Int.ofNat 33101634612, Int.ofNat 23488673323, Int.ofNat 12319508058, Int.ofNat 5852522928, Int.ofNat 1757910539,
    Int.ofNat 627182859, Int.ofNat 105940334, Int.ofNat 29696841, Int.ofNat 2226952, Int.ofNat 501368, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30729008930953, Int.ofNat 66698757143868, Int.negSucc 82200949247387, Int.ofNat 106903248301857, Int.negSucc 138969924065376, Int.ofNat 175138143073021, Int.negSucc 210786316130175, Int.ofNat 239582191747477,
    Int.negSucc 254374595369389, Int.ofNat 248031942596473, Int.negSucc 215820611536026, Int.ofNat 157286168467661, Int.negSucc 78633126576237, Int.negSucc 7374699285371, Int.ofNat 82973840886410, Int.negSucc 130643845407763,
    Int.ofNat 138787035716719, Int.negSucc 107529614016312, Int.ofNat 49725985189762, Int.ofNat 12488000049956, Int.negSucc 56623799764233, Int.ofNat 68944204207711, Int.negSucc 50455058987269, Int.ofNat 15311845956735,
    Int.ofNat 16987970453144, Int.negSucc 31863670686940, Int.ofNat 26396026922928, Int.negSucc 8810848421824, Int.negSucc 7953844441668, Int.ofNat 14777067729882, Int.negSucc 10561223367288, Int.ofNat 1338791986863,
    Int.ofNat 5633724339770, Int.negSucc 6472473403426, Int.ofNat 2667186134654, Int.ofNat 1685943598884, Int.negSucc 3346837522650, Int.ofNat 1956250914862, Int.ofNat 345839100991, Int.negSucc 1631783831562,
    Int.ofNat 1143249993488, Int.ofNat 27362987333, Int.negSucc 761645037507, Int.ofNat 589160003899, Int.ofNat 59664046034, Int.negSucc 383502632812, Int.ofNat 300704317877, Int.ofNat 102645968357,
    Int.negSucc 257806120535, Int.ofNat 118208218951, Int.ofNat 64404273002, Int.negSucc 202321352843, Int.ofNat 35222958730, Int.ofNat 93628795218, Int.negSucc 103228072376, Int.ofNat 13513552740,
    Int.ofNat 95928374516, Int.negSucc 21953834033, Int.negSucc 3836873896, Int.negSucc 1565373615, Int.negSucc 22191043661, Int.ofNat 846199047, Int.negSucc 35638841257, Int.negSucc 39715813033,
    Int.negSucc 9037480163, Int.ofNat 15254366591, Int.ofNat 35111878198, Int.ofNat 29656457242, Int.ofNat 18622403317, Int.ofNat 9732452788, Int.ofNat 3298815280, Int.ofNat 1265029181,
    Int.ofNat 235342441, Int.ofNat 70165395, Int.ofNat 5713663, Int.ofNat 1360856, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 108246976113593, Int.negSucc 216422111434559, Int.ofNat 215713063312556, Int.negSucc 213315905657419, Int.ofNat 207303996514382, Int.negSucc 195480991467426, Int.ofNat 175329584212904, Int.negSucc 145000831786007,
    Int.ofNat 103661236877495, Int.negSucc 52770849934791, Int.negSucc 3673266672762, Int.ofNat 58584000497341, Int.negSucc 103049456979640, Int.ofNat 127871287149639, Int.negSucc 126858208053470, Int.ofNat 99305376826956,
    Int.negSucc 52057227398458, Int.negSucc 1744646903684, Int.ofNat 46040333172705, Int.negSucc 67917440766827, Int.ofNat 62579847014607, Int.negSucc 35861098832020, Int.ofNat 1501531280816, Int.ofNat 25021185826665,
    Int.negSucc 33817155883497, Int.ofNat 24760565047748, Int.negSucc 6311159350450, Int.negSucc 9891848091314, Int.ofNat 16037400173023, Int.negSucc 11396063624285, Int.ofNat 1748140057717, Int.ofNat 5878272330092,
    Int.negSucc 7346752233198, Int.ofNat 3662894313190, Int.ofNat 1204233238089, Int.negSucc 3642145451430, Int.ofNat 2697799488111, Int.negSucc 209149371778, Int.negSucc 1618484362297, Int.ofNat 1549226706450,
    Int.negSucc 377305568073, Int.negSucc 691809768565, Int.ofNat 792575405520, Int.negSucc 171809959923, Int.negSucc 330916339185, Int.ofNat 421605753462, Int.negSucc 23402413025, Int.negSucc 235948021315,
    Int.ofNat 196933272543, Int.negSucc 4384494233, Int.negSucc 185777704294, Int.ofNat 79540920950, Int.ofNat 21954491607, Int.negSucc 100771916739, Int.ofNat 63740149893, Int.ofNat 45305730268,
    Int.negSucc 29741160829, Int.ofNat 50263686263, Int.negSucc 12625109971, Int.negSucc 40405118525, Int.ofNat 14698910070, Int.negSucc 23489194388, Int.negSucc 38755604484, Int.negSucc 27451360112,
    Int.negSucc 3015544313, Int.ofNat 30732373682, Int.ofNat 33132407528, Int.ofNat 25940360100, Int.ofNat 15056736303, Int.ofNat 5828754057, Int.ofNat 2407942578, Int.ofNat 496499933,
    Int.ofNat 157447322, Int.ofNat 13980981, Int.ofNat 3519457, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32405292552702, Int.ofNat 62307502527576, Int.negSucc 54858362606191, Int.ofNat 42295854185313, Int.negSucc 24753740661778, Int.ofNat 2479213338205, Int.ofNat 23496264396287, Int.negSucc 51510656687115,
    Int.ofNat 78679954807355, Int.negSucc 101393739163009, Int.ofNat 115276952990045, Int.negSucc 116498132224026, Int.ofNat 102501544219686, Int.negSucc 73789511926914, Int.ofNat 34307730627640, Int.ofNat 8177288925511,
    Int.negSucc 44091663502123, Int.ofNat 64392060273548, Int.negSucc 64286610498370, Int.ofNat 45198006164202, Int.negSucc 15171876626960, Int.negSucc 14116737787211, Int.ofNat 31938395081265, Int.negSucc 33118630536392,
    Int.ofNat 20218210117945, Int.negSucc 1622579655350, Int.negSucc 12760542320390, Int.ofNat 17011364497995, Int.negSucc 11308214961999, Int.ofNat 1283414426733, Int.ofNat 6491471054741, Int.negSucc 8108424051513,
    Int.ofNat 4388235123983, Int.ofNat 883186005193, Int.negSucc 3918652631998, Int.ofNat 3387217970398, Int.negSucc 799893033594, Int.negSucc 1525786810544, Int.ofNat 1924900743049, Int.negSucc 862941898966,
    Int.negSucc 496228892373, Int.ofNat 966946773470, Int.negSucc 484687764879, Int.negSucc 171998313035, Int.ofNat 507265726882, Int.negSucc 226514830342, Int.negSucc 122468539841, Int.ofNat 272593884954,
    Int.negSucc 138840369692, Int.negSucc 117034211032, Int.ofNat 134362891506, Int.negSucc 94812108628, Int.negSucc 72407060908, Int.ofNat 131725091802, Int.negSucc 30174778668, Int.negSucc 42125430140,
    Int.ofNat 107460948396, Int.negSucc 17239850940, Int.negSucc 52133297929, Int.ofNat 15669188114, Int.negSucc 15983734567, Int.negSucc 24752071750, Int.negSucc 37296549561, Int.negSucc 23049441576,
    Int.ofNat 18787303955, Int.ofNat 31433617271, Int.ofNat 32979570127, Int.ofNat 21563237654, Int.ofNat 9681812219, Int.ofNat 4322147797, Int.ofNat 994999360, Int.ofNat 335699048,
    Int.ofNat 32657513, Int.ofNat 8681329, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 41397303076494, Int.ofNat 83794484632272, Int.negSucc 86775913036317, Int.ofNat 91119810150516, Int.negSucc 96142185788628, Int.ofNat 100526379290433, Int.negSucc 102911531321748, Int.ofNat 101448590995347,
    Int.negSucc 94591958992169, Int.ofNat 80921869478980, Int.negSucc 60175822740903, Int.ofNat 33211701229851, Int.negSucc 2850197573547, Int.negSucc 26687424523168, Int.ofNat 49988347056715, Int.negSucc 62152569050123,
    Int.ofNat 60097846504671, Int.negSucc 44337441623907, Int.ofNat 19318442553603, Int.ofNat 7336626029467, Int.negSucc 27293970639456, Int.ofNat 34640678324010, Int.negSucc 28277118827350, Int.ofNat 12613060294084,
    Int.ofNat 4632422185234, Int.negSucc 15786373126577, Int.ofNat 17128726503417, Int.negSucc 9988775764865, Int.negSucc 140966904380, Int.ofNat 7449362409617, Int.negSucc 8623990651876, Int.ofNat 4646281071021,
    Int.ofNat 882660711478, Int.negSucc 4233426596157, Int.ofNat 3916038760994, Int.negSucc 1254456154383, Int.negSucc 1450791297618, Int.ofNat 2246433466890, Int.negSucc 1297442229640, Int.negSucc 283255310787,
    Int.ofNat 1101332811351, Int.negSucc 794909059238, Int.ofNat 6897934853, Int.ofNat 569842569568, Int.negSucc 427051494250, Int.ofNat 14982558181, Int.ofNat 332431736453, Int.negSucc 281090909695,
    Int.negSucc 41881578011, Int.ofNat 182773977180, Int.negSucc 192837436452, Int.negSucc 39584103579, Int.ofNat 168432936645, Int.negSucc 90505626116, Int.negSucc 33886568609, Int.ofNat 131733535968,
    Int.negSucc 24485890811, Int.negSucc 35338900469, Int.ofNat 8493622869, Int.negSucc 24602686885, Int.negSucc 4890374284, Int.negSucc 34484218703, Int.negSucc 38072390379, Int.ofNat 821078867,
    Int.ofNat 22765705367, Int.ofNat 37667632554, Int.ofNat 28373495272, Int.ofNat 15082494335, Int.ofNat 7306864890, Int.ofNat 1894232533, Int.ofNat 680305219, Int.ofNat 72882157,
    Int.ofNat 20443131, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35731357419890, Int.negSucc 70725545712736, Int.ofNat 68323759659763, Int.negSucc 64122642453912, Int.ofNat 57671830692244, Int.negSucc 48705807589855, Int.ofNat 36860194181359, Int.negSucc 22237708153015,
    Int.ofNat 5198865137405, Int.ofNat 13096034953492, Int.negSucc 30977225346989, Int.ofNat 46009018626368, Int.negSucc 55648760264433, Int.ofNat 57527473979532, Int.negSucc 50492091898025, Int.ofNat 35077345328566,
    Int.negSucc 14100340811114, Int.negSucc 7813306198737, Int.ofNat 25180980636343, Int.negSucc 33464882696760, Int.ofNat 30781511385978, Int.negSucc 18863073941038, Int.ofNat 2763946213839, Int.ofNat 11220334322958,
    Int.negSucc 17910525302889, Int.ofNat 15844977292973, Int.negSucc 7341234422840, Int.negSucc 2385413817548, Int.ofNat 8570868458978, Int.negSucc 8801639302519, Int.ofNat 4388373813634, Int.ofNat 1208161306523,
    Int.negSucc 4568741924310, Int.ofNat 4261168822256, Int.negSucc 1529664521530, Int.negSucc 1387402868993, Int.ofNat 2463675920852, Int.negSucc 1635306607523, Int.negSucc 69677766345, Int.ofNat 1136865433400,
    Int.negSucc 1024565109943, Int.ofNat 197604183665, Int.ofNat 559762352344, Int.negSucc 554621224099, Int.ofNat 150085520698, Int.ofNat 317239889639, Int.negSucc 365197536733, Int.ofNat 44470937740,
    Int.ofNat 175364030597, Int.negSucc 238589529234, Int.ofNat 7999551805, Int.ofNat 136446714721, Int.negSucc 120506548846, Int.ofNat 19391344458, Int.ofNat 106681137807, Int.negSucc 47838796217,
    Int.ofNat 17083838619, Int.ofNat 3459166700, Int.negSucc 50121578702, Int.ofNat 10761925877, Int.negSucc 22039922644, Int.negSucc 42189686467, Int.negSucc 18364381003, Int.ofNat 7252290320,
    Int.ofNat 37543992354, Int.ofNat 33895666891, Int.ofNat 21959377085, Int.ofNat 11613169988, Int.ofNat 3425134585, Int.ofNat 1310569973, Int.ofNat 155522078, Int.ofNat 45997045,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6214729154938, Int.negSucc 13317456631240, Int.ofNat 15833865630517, Int.negSucc 19968373282689, Int.ofNat 25376250036198, Int.negSucc 31777670360867, Int.ofNat 38475196177323, Int.negSucc 44764135435533,
    Int.ofNat 49516493004520, Int.negSucc 51688666046429, Int.ofNat 50080978511613, Int.negSucc 43998886621005, Int.ofNat 33196322215899, Int.negSucc 18518132891458, Int.ofNat 1736465691778, Int.ofNat 14328309202928,
    Int.negSucc 26519301293565, Int.ofNat 32068125244288, Int.negSucc 29607898785450, Int.ofNat 19969685232679, Int.negSucc 6103002711128, Int.negSucc 7426071697277, Int.ofNat 16350953769537, Int.negSucc 17931828920863,
    Int.ofNat 12630133645239, Int.negSucc 3384277123486, Int.negSucc 5217803684313, Int.ofNat 9617298933646, Int.negSucc 8504671149644, Int.ofNat 3562741859074, Int.ofNat 1927029896264, Int.negSucc 4987586313663,
    Int.ofNat 4481241442658, Int.negSucc 1630701800204, Int.negSucc 1405400932047, Int.ofNat 2645931634266, Int.negSucc 1933836609023, Int.ofNat 156488283939, Int.ofNat 1113807260896, Int.negSucc 1208809910118,
    Int.ofNat 434765311596, Int.ofNat 460766519502, Int.negSucc 639179881680, Int.ofNat 315687699743, Int.ofNat 212915473618, Int.negSucc 394897579597, Int.ofNat 174021127503, Int.ofNat 91189070302,
    Int.negSucc 257007736301, Int.ofNat 92696154757, Int.ofNat 50688539067, Int.negSucc 136917943716, Int.ofNat 109639159437, Int.ofNat 49233341667, Int.negSucc 85490832462, Int.ofNat 87358044579,
    Int.ofNat 4549883422, Int.negSucc 78189133283, Int.ofNat 16501152489, Int.negSucc 10545045086, Int.negSucc 33945557975, Int.negSucc 31860933218, Int.negSucc 12238568043, Int.ofNat 30628325738,
    Int.ofNat 36010860213, Int.ofNat 29728114748, Int.ofNat 17306655292, Int.ofNat 5879878615, Int.ofNat 2399946696, Int.ofNat 317546950, Int.ofNat 98963340, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22564432411476, Int.ofNat 45094086012528, Int.negSucc 45030608266257, Int.ofNat 44672783392031, Int.negSucc 43843275654178, Int.ofNat 42096391379663, Int.negSucc 39117715923454, Int.ofNat 34443998212916,
    Int.negSucc 27869435855917, Int.ofNat 19275692395304, Int.negSucc 8998250857319, Int.negSucc 2276037859882, Int.ofNat 13339465932399, Int.negSucc 22648093853653, Int.ofNat 28561314929242, Int.negSucc 29697920238210,
    Int.ofNat 25541351522990, Int.negSucc 16636439296188, Int.ofNat 4979774845228, Int.ofNat 6633023710007, Int.negSucc 14989137160621, Int.ofNat 17933504238099, Int.negSucc 14820146309302, Int.ofNat 7338623847218,
    Int.ofNat 1473133568301, Int.negSucc 8015538645027, Int.ofNat 10070012936540, Int.negSucc 7393454037110, Int.ofNat 2033547235347, Int.ofNat 3059798763740, Int.negSucc 5460908953055, Int.ofNat 4479760965710,
    Int.negSucc 1442722703161, Int.negSucc 1637980404779, Int.ofNat 2877889174055, Int.negSucc 2165172215869, Int.ofNat 306070207412, Int.ofNat 1146536344532, Int.negSucc 1403978085367, Int.ofNat 669526103997,
    Int.ofNat 351472765940, Int.negSucc 738305613891, Int.ofNat 511817032211, Int.ofNat 88223850905, Int.negSucc 421038927562, Int.ofNat 330445361821, Int.negSucc 26690704180, Int.negSucc 280746065205,
    Int.ofNat 202882126652, Int.negSucc 38027904432, Int.negSucc 156233096514, Int.ofNat 193605584115, Int.negSucc 8452711254, Int.negSucc 112037127921, Int.ofNat 143155773887, Int.ofNat 1705994843,
    Int.negSucc 86105800111, Int.ofNat 15918540970, Int.negSucc 13280291416, Int.negSucc 17991001895, Int.negSucc 33659866948, Int.negSucc 30429988671, Int.ofNat 16596430864, Int.ofNat 32648185298,
    Int.ofNat 37128222908, Int.ofNat 24091263761, Int.ofNat 9575790314, Int.ofNat 4176523606, Int.ofNat 620805592, Int.ofNat 203748054, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6852810109743, Int.negSucc 13254410734444, Int.ofNat 11864661638690, Int.negSucc 9549579321187, Int.ofNat 6277127376332, Int.negSucc 2102794737745, Int.negSucc 2886810629005, Int.ofNat 8454283588362,
    Int.negSucc 14236270951350, Int.ofNat 19686196698826, Int.negSucc 24107952792833, Int.ofNat 26737455926274, Int.negSucc 26835999205993, Int.ofNat 23950611756370, Int.negSucc 18021309759009, Int.ofNat 9692975226943,
    Int.negSucc 184290922814, Int.negSucc 8646416813061, Int.ofNat 14951759663438, Int.negSucc 17139761266611, Int.ofNat 14805511851608, Int.negSucc 8648162518824, Int.ofNat 839333454040, Int.ofNat 6113838576262,
    Int.negSucc 9781885242927, Int.ofNat 9296467829770, Int.negSucc 5265702744835, Int.negSucc 107230906009, Int.ofNat 4336818551479, Int.negSucc 5731602699169, Int.ofNat 4074906315304, Int.negSucc 873905778425,
    Int.negSucc 2065449665787, Int.ofNat 3095199827270, Int.negSucc 2220307623565, Int.ofNat 280162120018, Int.ofNat 1253487927017, Int.negSucc 1571016582514, Int.ofNat 810549446677, Int.ofNat 304371632623,
    Int.negSucc 830920555951, Int.ofNat 673071492854, Int.ofNat 3228764182, Int.negSucc 454219417751, Int.ofNat 449282198577, Int.negSucc 121146993558, Int.negSucc 294095094750, Int.ofNat 289611805257,
    Int.negSucc 101451091214, Int.negSucc 164481203653, Int.ofNat 230151994148, Int.negSucc 51616727980, Int.negSucc 95879009225, Int.ofNat 162145129753, Int.negSucc 22838290474, Int.negSucc 58224438113,
    Int.ofNat 19321571994, Int.negSucc 37734293655, Int.negSucc 2900283636, Int.negSucc 22443069253, Int.negSucc 41512744211, Int.negSucc 2218050866, Int.ofNat 22687068612, Int.ofNat 42238393396,
    Int.ofNat 31149190003, Int.ofNat 14776728097, Int.ofNat 6903538456, Int.ofNat 1162781212, Int.ofNat 401674736, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9766850834883, Int.negSucc 19743704446176, Int.ofNat 20315832322382, Int.negSucc 21202496868314, Int.ofNat 22239272297394, Int.negSucc 23257819314039, Int.ofNat 23982712615639, Int.negSucc 24129922186771,
    Int.ofNat 23365626511003, Int.negSucc 21391607925783, Int.ofNat 18004456721047, Int.negSucc 13144684628663, Int.ofNat 7058192514736, Int.negSucc 217886545243, Int.negSucc 6482813095951, Int.ofNat 12090143146215,
    Int.negSucc 15447855938475, Int.ofNat 15898118328662, Int.negSucc 13084994857588, Int.ofNat 7723829302107, Int.negSucc 977377142192, Int.negSucc 5177876929171, Int.ofNat 9144569789295, Int.negSucc 9707633908572,
    Int.ofNat 7039975691610, Int.negSucc 2320577560302, Int.negSucc 2450779408888, Int.ofNat 5370092621917, Int.negSucc 5546912505703, Int.ofNat 3233375627358, Int.negSucc 8335340947, Int.negSucc 2555688563205,
    Int.ofNat 3193146555725, Int.negSucc 2085971141721, Int.ofNat 102180667179, Int.ofNat 1374557027114, Int.negSucc 1656129910297, Int.ofNat 859707002145, Int.ofNat 298516986271, Int.negSucc 870554442661,
    Int.ofNat 761549043996, Int.negSucc 64873272653, Int.negSucc 454585944348, Int.ofNat 504337350731, Int.negSucc 190150855561, Int.negSucc 256574563288, Int.ofNat 320068279753, Int.negSucc 161438919752,
    Int.negSucc 130779182256, Int.ofNat 220361628891, Int.negSucc 94666067385, Int.negSucc 29707671345, Int.ofNat 149321929079, Int.negSucc 76699952071, Int.ofNat 1125308991, Int.ofNat 33925230180,
    Int.negSucc 78710311661, Int.ofNat 4478765154, Int.negSucc 4002116577, Int.negSucc 42051733818, Int.negSucc 20669345214, Int.ofNat 6879706027, Int.ofNat 42792509575, Int.ofNat 37088584639,
    Int.ofNat 21567753301, Int.ofNat 10829237867, Int.ofNat 2087737452, Int.ofNat 758718946, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8510409601747, Int.ofNat 16870794195739, Int.negSucc 16364285238569, Int.ofNat 15501374228479, Int.negSucc 14171618704504, Int.ofNat 12353996337246, Int.negSucc 9927600459778, Int.ofNat 6931006379726,
    Int.negSucc 3324720720295, Int.negSucc 672427032327, Int.ofNat 4907055453922, Int.negSucc 8888412241350, Int.ofNat 12251839313611, Int.negSucc 14329140364474, Int.ofNat 14786236105148, Int.negSucc 13186819407424,
    Int.ofNat 9731437509451, Int.negSucc 4736827873642, Int.negSucc 755139460594, Int.ofNat 5715264708179, Int.negSucc 8859192197623, Int.ofNat 9502158623766, Int.negSucc 7464506594065, Int.ofNat 3520216762230,
    Int.ofNat 988779513223, Int.negSucc 4501785510384, Int.ofNat 5836474645672, Int.negSucc 4780585428296, Int.ofNat 1986983344179, Int.ofNat 1036165402544, Int.negSucc 3043168863983, Int.ofNat 3153280935501,
    Int.negSucc 1802320230430, Int.negSucc 180346777816, Int.ofNat 1525217079249, Int.negSucc 1694794485070, Int.ofNat 872478168686, Int.ofNat 304292091160, Int.negSucc 894875818982, Int.ofNat 822497515220,
    Int.negSucc 152987344797, Int.negSucc 415431661856, Int.ofNat 545222736397, Int.negSucc 273579346002, Int.negSucc 173813098105, Int.ofNat 318542306562, Int.negSucc 249729895796, Int.negSucc 50752008974,
    Int.ofNat 203359499706, Int.negSucc 158005301205, Int.ofNat 57537429810, Int.ofNat 129744738217, Int.negSucc 144115988923, Int.ofNat 68788210373, Int.ofNat 54207397573, Int.negSucc 118773826148,
    Int.ofNat 4750893991, Int.ofNat 9865946478, Int.negSucc 33436494801, Int.negSucc 32022859506, Int.negSucc 11715426650, Int.ofNat 36841827070, Int.ofNat 40102488876, Int.ofNat 29696938663,
    Int.ofNat 16100074254, Int.ofNat 3595086200, Int.ofNat 1373896471, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1841490261200, Int.ofNat 3892618749889, Int.negSucc 4417173760402, Int.ofNat 5332494225020, Int.negSucc 6496818072804, Int.ofNat 7941502211183, Int.negSucc 9458549513863, Int.ofNat 11007242175140,
    Int.negSucc 12290247429369, Int.ofNat 13193366733828, Int.negSucc 13363969971265, Int.ofNat 12697643457202, Int.negSucc 10931618154762, Int.ofNat 8166886566768, Int.negSucc 4458959944574, Int.ofNat 311358609712,
    Int.ofNat 3801214153359, Int.negSucc 7065206076631, Int.ofNat 8919526807283, Int.negSucc 8825081882677, Int.ofNat 6848698826127, Int.negSucc 3386158639746, Int.negSucc 568271247064, Int.ofNat 3925673586659,
    Int.negSucc 5685858235134, Int.ofNat 5373392841755, Int.negSucc 3322536423958, Int.ofNat 354893357404, Int.ofNat 2157618080119, Int.negSucc 3423604825636, Int.ofNat 2915113002507, Int.negSucc 1303957696849,
    Int.negSucc 604409556067, Int.ofNat 1750156769119, Int.negSucc 1716415991660, Int.ofNat 813627966457, Int.ofNat 375706947316, Int.negSucc 976669705115, Int.ofNat 896589607859, Int.negSucc 219377643942,
    Int.negSucc 398252061800, Int.ofNat 619955091476, Int.negSucc 376965088939, Int.negSucc 107063984953, Int.ofNat 335215248968, Int.negSucc 353883113154, Int.ofNat 37059708219, Int.ofNat 209562719845,
    Int.negSucc 236382661633, Int.ofNat 124355347044, Int.ofNat 122343631531, Int.negSucc 193047872011, Int.ofNat 119308395468, Int.ofNat 61931189010, Int.negSucc 137631728376, Int.ofNat 7149418520,
    Int.ofNat 6518909047, Int.negSucc 22065565153, Int.negSucc 30513515695, Int.negSucc 28283783787, Int.ofNat 23654247407, Int.ofNat 38402212974, Int.ofNat 38423363216, Int.ofNat 22642969593,
    Int.ofNat 5940170146, Int.ofNat 2386241240, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 5935287739600, Int.negSucc 11841501818209, Int.ofNat 11831960952545, Int.negSucc 11719320443419, Int.ofNat 11541306033429, Int.negSucc 11133441705474, Int.ofNat 10510156691395, Int.negSucc 9486353162096,
    Int.ofNat 8095896482767, Int.negSucc 6187755384137, Int.ofNat 3893443766345, Int.negSucc 1180642557341, Int.negSucc 1636451364634, Int.ofNat 4415241115386, Int.negSucc 6662991537042, Int.ofNat 8150592854183,
    Int.negSucc 8418438876370, Int.ofNat 7445858782550, Int.negSucc 5185639276268, Int.ofNat 2122961655264, Int.ofNat 1198332063751, Int.negSucc 3959818503567, Int.ofNat 5482036268634, Int.negSucc 5414477409222,
    Int.ofNat 3760225361512, Int.negSucc 1239852218535, Int.negSucc 1409290506054, Int.ofNat 3078132429102, Int.negSucc 3428981048092, Int.ofNat 2320186034624, Int.negSucc 529311878409, Int.negSucc 1158756476066,
    Int.ofNat 1958371920299, Int.negSucc 1633486111855, Int.ofNat 593939700591, Int.ofNat 567093943249, Int.negSucc 1093961565101, Int.ofNat 936431200528, Int.negSucc 191230463278, Int.negSucc 452879110205,
    Int.ofNat 701062007621, Int.negSucc 449400223093, Int.negSucc 99832104026, Int.ofNat 381610074328, Int.negSucc 425639747707, Int.ofNat 88403230995, Int.ofNat 226190494111, Int.negSucc 297783162626,
    Int.ofNat 155282422319, Int.ofNat 120728228405, Int.negSucc 200459815178, Int.ofNat 144406783281, Int.ofNat 38662369892, Int.negSucc 125307829829, Int.ofNat 23870616962, Int.negSucc 20431926043,
    Int.negSucc 16352036712, Int.negSucc 14365694705, Int.negSucc 37935691663, Int.ofNat 4554784457, Int.ofNat 30884868625, Int.ofNat 46434525153, Int.ofNat 30040496423, Int.ofNat 9421647935,
    Int.ofNat 3977068733, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1595624236166, Int.ofNat 3122376126816, Int.negSucc 2751067740806, Int.ofNat 2238743711898, Int.negSucc 1418909878249, Int.ofNat 464356697184, Int.ofNat 775151486435, Int.negSucc 2088139617748,
    Int.ofNat 3578540633379, Int.negSucc 4969306910511, Int.ofNat 6295055854992, Int.negSucc 7218883621631, Int.ofNat 7728544918932, Int.negSucc 7510351457829, Int.ofNat 6607364763512, Int.negSucc 4898501997958,
    Int.ofNat 2625868350552, Int.negSucc 10206588511, Int.negSucc 2489643535288, Int.ofNat 4401503362705, Int.negSucc 5344570599285, Int.ofNat 5018057040867, Int.negSucc 3596240951963, Int.ofNat 1335908943390,
    Int.ofNat 966569437899, Int.negSucc 2774297319916, Int.ofNat 3397628348840, Int.negSucc 2857951946976, Int.ofNat 1335770574922, Int.ofNat 384486370135, Int.negSucc 1668412384547, Int.ofNat 1983988699274,
    Int.negSucc 1346588124314, Int.ofNat 227600177081, Int.ofNat 821793379884, Int.negSucc 1154068467930, Int.ofNat 873022126346, Int.negSucc 73524590823, Int.negSucc 548756390359, Int.ofNat 732409439427,
    Int.negSucc 451369456282, Int.negSucc 127241069454, Int.ofNat 421534925053, Int.negSucc 443538534363, Int.ofNat 100664456564, Int.ofNat 218369948326, Int.negSucc 317615040045, Int.ofNat 173656830989,
    Int.ofNat 101717058792, Int.negSucc 173844153937, Int.ofNat 158530845036, Int.negSucc 17735983399, Int.negSucc 89798709861, Int.ofNat 60363331548, Int.negSucc 66217081531, Int.negSucc 21581655739,
    Int.ofNat 12238734489, Int.negSucc 38047292270, Int.negSucc 16713502668, Int.ofNat 17850741227, Int.ofNat 51906239556, Int.ofNat 37442418834, Int.ofNat 14350207048, Int.ofNat 6363309973,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2914073527089, Int.ofNat 5910364989353, Int.negSucc 6007888971910, Int.ofNat 6246126196988, Int.negSucc 6455348120653, Int.ofNat 6730854404011, Int.negSucc 6884942981481, Int.ofNat 6978485207246,
    Int.negSucc 6818355699431, Int.ofNat 6441360856569, Int.negSucc 5686064222115, Int.ofNat 4603214573967, Int.negSucc 3130129928654, Int.ofNat 1390584274480, Int.ofNat 511854835417, Int.negSucc 2351899576682,
    Int.ofNat 3870893076624, Int.negSucc 4831041576239, Int.ofNat 4984577176694, Int.negSucc 4310573823123, Int.ofNat 2824942903579, Int.negSucc 911924223324, Int.negSucc 1098262999855, Int.ofNat 2587783364330,
    Int.negSucc 3301297337443, Int.ofNat 2927572160110, Int.negSucc 1787612704954, Int.ofNat 166312635557, Int.ofNat 1200812883322, Int.negSucc 1939235736323, Int.ofNat 1770891505541, Int.negSucc 881016192207,
    Int.negSucc 183286190449, Int.ofNat 1036317953143, Int.negSucc 1126842051581, Int.ofNat 715460605904, Int.ofNat 69473141211, Int.negSucc 629097284858, Int.ofNat 719013617885, Int.negSucc 407495485976,
    Int.negSucc 145061717288, Int.ofNat 430164563735, Int.negSucc 442977163894, Int.ofNat 109176303270, Int.ofNat 180844894309, Int.negSucc 309324484411, Int.ofNat 212621323259, Int.ofNat 54006414555,
    Int.negSucc 146840154703, Int.ofNat 184483479588, Int.negSucc 87046892628, Int.negSucc 52553656074, Int.ofNat 108563731308, Int.negSucc 115937141696, Int.negSucc 35535311705, Int.ofNat 39689344207,
    Int.negSucc 30196392726, Int.negSucc 34484958880, Int.ofNat 1464572797, Int.ofNat 52759768335, Int.ofNat 43568882253, Int.ofNat 20996222881, Int.ofNat 9777768983, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2407743589331, Int.negSucc 4751163882142, Int.ofNat 4634999849452, Int.negSucc 4378179226419, Int.ofNat 4044702354189, Int.negSucc 3541964297938, Int.ofNat 2928296482944, Int.negSucc 2124575271959,
    Int.ofNat 1199912966879, Int.negSucc 115185107980, Int.negSucc 1027772016218, Int.ofNat 2201326263093, Int.negSucc 3261261210866, Int.ofNat 4111085278332, Int.negSucc 4599826409318, Int.ofNat 4615909623141,
    Int.negSucc 4105419202637, Int.ofNat 3047160880239, Int.negSucc 1612720464212, Int.negSucc 62927280161, Int.ofNat 1569022556775, Int.negSucc 2732916665793, Int.ofNat 3129581151529, Int.negSucc 2849745783282,
    Int.ofNat 1786536623783, Int.negSucc 448489873178, Int.negSucc 919447322959, Int.ofNat 1758608192464, Int.negSucc 1895489331721, Int.ofNat 1345496498897, Int.negSucc 319164649747, Int.negSucc 589128052915,
    Int.ofNat 1176002091510, Int.negSucc 1043344550364, Int.ofNat 511292434064, Int.ofNat 225870673661, Int.negSucc 695807974925, Int.ofNat 709817403448, Int.negSucc 359888930418, Int.negSucc 165788596323,
    Int.ofNat 435588313186, Int.negSucc 467639733128, Int.ofNat 134813465960, Int.ofNat 154233138164, Int.negSucc 313074607333, Int.ofNat 274657809965, Int.negSucc 3291435234, Int.negSucc 150123375956,
    Int.ofNat 231141185801, Int.negSucc 138749165955, Int.negSucc 33847477753, Int.ofNat 149382782100, Int.negSucc 152036942120, Int.negSucc 48120445573, Int.ofNat 56413650884, Int.negSucc 20470086774,
    Int.negSucc 42633346889, Int.negSucc 14360799475, Int.ofNat 47118036496, Int.ofNat 46853808122, Int.ofNat 29519470090, Int.ofNat 14433849452, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 750131200243, Int.negSucc 1526956113946, Int.ofNat 1694810620258, Int.negSucc 1909922494723, Int.ofNat 2247867982178, Int.negSucc 2609874126606, Int.ofNat 3048242034627, Int.negSucc 3459192873229,
    Int.ofNat 3859155571737, Int.negSucc 4145448577773, Int.ofNat 4293013923152, Int.negSucc 4224287904636, Int.ofNat 3885639067108, Int.negSucc 3275121185133, Int.ofNat 2345505527815, Int.negSucc 1234678865553,
    Int.negSucc 64679787035, Int.ofNat 1249225813453, Int.negSucc 2309273737707, Int.ofNat 2861840384257, Int.negSucc 2995395221286, Int.ofNat 2449198822781, Int.negSucc 1535561015878, Int.ofNat 276987349179,
    Int.ofNat 861510504655, Int.negSucc 1678324235613, Int.ofNat 1910258135368, Int.negSucc 1502854884112, Int.ofNat 699772869820, Int.ofNat 297392394148, Int.negSucc 969572194960, Int.ofNat 1229715110940,
    Int.negSucc 873839716534, Int.ofNat 248686461377, Int.ofNat 439256500717, Int.negSucc 780578395430, Int.ofNat 698491647744, Int.negSucc 293206914213, Int.negSucc 244616742997, Int.ofNat 479777164557,
    Int.negSucc 505454186288, Int.ofNat 149865017926, Int.ofNat 181884477527, Int.negSucc 352092365503, Int.ofNat 325041986940, Int.negSucc 33761386955, Int.negSucc 184176310309, Int.ofNat 283682679567,
    Int.negSucc 154388762830, Int.negSucc 38529415562, Int.ofNat 164517093208, Int.negSucc 164384202961, Int.negSucc 46291592743, Int.ofNat 54127113323, Int.negSucc 17475271727, Int.negSucc 36679901555,
    Int.negSucc 24830343232, Int.ofNat 33883994912, Int.ofNat 45744698291, Int.ofNat 39891273744, Int.ofNat 20475925967, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1935267464500, Int.ofNat 3860359284040, Int.negSucc 3851765540020, Int.ofNat 3809564960402, Int.negSucc 3752712858272, Int.ofNat 3624321386260, Int.negSucc 3453055950986, Int.ofNat 3155817307838,
    Int.negSucc 2788488281458, Int.ofNat 2245052828980, Int.negSucc 1632279373857, Int.ofNat 834427405582, Int.negSucc 33498455158, Int.negSucc 879036000755, Int.ofNat 1639560531362, Int.negSucc 2347526853830,
    Int.ofNat 2698170120609, Int.negSucc 2816246554536, Int.ofNat 2455794502930, Int.negSucc 1827039375939, Int.ofNat 853939458492, Int.ofNat 155293632051, Int.negSucc 1099318070930, Int.ofNat 1698456677898,
    Int.negSucc 1840282597119, Int.ofNat 1499099227301, Int.negSucc 748308948874, Int.negSucc 107987299630, Int.ofNat 879137695778, Int.negSucc 1198541675446, Int.ofNat 1111308753402, Int.negSucc 535183076645,
    Int.negSucc 109175073756, Int.ofNat 688878582724, Int.negSucc 849214328448, Int.ofNat 606691516099, Int.negSucc 151007611851, Int.negSucc 391783175686, Int.ofNat 551342260839, Int.negSucc 497359726770,
    Int.ofNat 107885923580, Int.ofNat 258945088002, Int.negSucc 405986786414, Int.ofNat 327845733572, Int.negSucc 16755103367, Int.negSucc 220992624116, Int.ofNat 316205615395, Int.negSucc 141786668200,
    Int.negSucc 53431611505, Int.ofNat 150003313938, Int.negSucc 156649935881, Int.negSucc 22126835154, Int.ofNat 32392875595, Int.negSucc 28530750558, Int.negSucc 15813066871, Int.negSucc 25754515996,
    Int.ofNat 13285700179, Int.ofNat 39119983060, Int.ofNat 51826550079, Int.ofNat 27921717228, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 454320270987, Int.negSucc 909513936835, Int.ofNat 779529379347, Int.negSucc 651703373903, Int.ofNat 390502049276, Int.negSucc 136099412710, Int.negSucc 249054483479, Int.ofNat 608899531840,
    Int.negSucc 1077963345280, Int.ofNat 1476704469760, Int.negSucc 1930364772348, Int.ofNat 2235956721076, Int.negSucc 2509219334681, Int.ofNat 2540767108603, Int.negSucc 2451849948544, Int.ofNat 2065962449203,
    Int.negSucc 1540344424979, Int.ofNat 779290995752, Int.ofNat 2542226263, Int.negSucc 805024143019, Int.ofNat 1391874438201, Int.negSucc 1728391261775, Int.ofNat 1674265785858, Int.negSucc 1271662625991,
    Int.ofNat 602961355826, Int.ofNat 187164101503, Int.negSucc 813987858880, Int.ofNat 1208617616705, Int.negSucc 1101813740616, Int.ofNat 734466115566, Int.negSucc 46566519215, Int.negSucc 502480171039,
    Int.ofNat 852668836223, Int.negSucc 804102380014, Int.ofNat 386851677718, Int.ofNat 74732770291, Int.negSucc 539999330046, Int.ofNat 585540511999, Int.negSucc 408958617486, Int.ofNat 707228969,
    Int.ofNat 337343182678, Int.negSucc 432392537734, Int.ofNat 284238592015, Int.ofNat 33839930366, Int.negSucc 233966889209, Int.ofNat 315662520044, Int.negSucc 127726212405, Int.negSucc 59174196185,
    Int.ofNat 121167765472, Int.negSucc 144324571204, Int.ofNat 20724697007, Int.negSucc 106039981, Int.negSucc 55694362542, Int.ofNat 16077577745, Int.negSucc 15192903045, Int.negSucc 12808650339,
    Int.ofNat 26723368712, Int.ofNat 64747175200, Int.ofNat 36608473699, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 978166472670, Int.negSucc 1999454421495, Int.ofNat 2004588809743, Int.negSucc 2090642999246, Int.ofNat 2125320303096, Int.negSucc 2224303951413, Int.ofNat 2244369057669, Int.negSucc 2300523532287,
    Int.ofNat 2237780012125, Int.negSucc 2175953011637, Int.ofNat 1952833039879, Int.negSucc 1703981220758, Int.ofNat 1272501474532, Int.negSucc 824850713307, Int.ofNat 227671970073, Int.ofNat 313137267037,
    Int.negSucc 894741812897, Int.ofNat 1291990935552, Int.negSucc 1574782331263, Int.ofNat 1567035256908, Int.negSucc 1342110312491, Int.ofNat 872362861618, Int.negSucc 247080331796, Int.negSucc 359578014923,
    Int.ofNat 909646900291, Int.negSucc 1108380012554, Int.ofNat 1102725815739, Int.negSucc 668354766256, Int.ofNat 171098838737, Int.ofNat 426872394218, Int.negSucc 776653493117, Int.ofNat 828069408902,
    Int.negSucc 595606464313, Int.ofNat 91511858776, Int.ofNat 311691116107, Int.negSucc 615502559183, Int.ofNat 534013294319, Int.negSucc 268846604905, Int.negSucc 129908826517, Int.ofNat 380789843903,
    Int.negSucc 411868375011, Int.ofNat 228853497298, Int.ofNat 85577061140, Int.negSucc 226213621913, Int.ofNat 294453181341, Int.negSucc 133892454774, Int.negSucc 47467604302, Int.ofNat 103920824076,
    Int.negSucc 144890398387, Int.ofNat 66769275898, Int.negSucc 28766651531, Int.negSucc 93734647034, Int.ofNat 51004448382, Int.ofNat 5415145921, Int.negSucc 40975035540, Int.ofNat 9472605930,
    Int.ofNat 77796305358, Int.ofNat 46158510317, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 759265729638, Int.ofNat 1456578941721, Int.negSucc 1464613170474, Int.ofNat 1344798528326, Int.negSucc 1290917974671, Int.ofNat 1099385174065, Int.negSucc 968744054991, Int.ofNat 691358519514,
    Int.negSucc 475405739163, Int.ofNat 115985989728, Int.ofNat 166622541056, Int.negSucc 562395601823, Int.ofNat 844341718653, Int.negSucc 1172663858678, Int.ofNat 1335553854426, Int.negSucc 1451909206479,
    Int.ofNat 1370365051243, Int.negSucc 1164949175253, Int.ofNat 805782737142, Int.negSucc 320772121221, Int.negSucc 156865556708, Int.ofNat 662589495222, Int.negSucc 931625292537, Int.ofNat 1104381101126,
    Int.negSucc 909272022792, Int.ofNat 614846272547, Int.negSucc 84768007865, Int.negSucc 366950456452, Int.ofNat 721728193264, Int.negSucc 822188883958, Int.ofNat 627891520891, Int.negSucc 280060128287,
    Int.negSucc 189892329781, Int.ofNat 477764699311, Int.negSucc 609027599140, Int.ofNat 410160251426, Int.negSucc 124302620045, Int.negSucc 239326592159, Int.ofNat 400320148988, Int.negSucc 363352016584,
    Int.ofNat 187536627803, Int.ofNat 121788671396, Int.negSucc 227867175960, Int.ofNat 278755265260, Int.negSucc 156233524868, Int.negSucc 29912477179, Int.ofNat 117411901955, Int.negSucc 166074563176,
    Int.ofNat 95646527596, Int.negSucc 39580292999, Int.negSucc 131445675256, Int.ofNat 79151872215, Int.ofNat 31222004277, Int.negSucc 66782461205, Int.negSucc 10496159995, Int.ofNat 89914347592,
    Int.ofNat 55979469959, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 267258341167, Int.ofNat 496218613790, Int.negSucc 587226056884, Int.ofNat 601092861393, Int.negSucc 736674212565, Int.ofNat 792764416752, Int.negSucc 952509169683, Int.ofNat 1027086248686,
    Int.negSucc 1172653845200, Int.ofNat 1223857135892, Int.negSucc 1297153834085, Int.ofNat 1268279074529, Int.negSucc 1202988015731, Int.ofNat 1042983134575, Int.negSucc 797987186213, Int.ofNat 502656564543,
    Int.negSucc 112431896509, Int.negSucc 231204024957, Int.ofNat 622905737299, Int.negSucc 836524845690, Int.ofNat 1018119133541, Int.negSucc 927753511744, Int.ofNat 766924763339, Int.negSucc 374545094497,
    Int.negSucc 12790491562, Int.ofNat 435230890085, Int.negSucc 698297050326, Int.ofNat 783638229617, Int.negSucc 649808579642, Int.ofNat 321644489894, Int.ofNat 49534190223, Int.negSucc 418326290559,
    Int.ofNat 548572490643, Int.negSucc 547989750829, Int.ofNat 253591534950, Int.ofNat 19879793208, Int.negSucc 322757900094, Int.ofNat 425374502608, Int.negSucc 312713096982, Int.ofNat 144938018462,
    Int.ofNat 157508724044, Int.negSucc 263676402598, Int.ofNat 282403677105, Int.negSucc 166051039767, Int.negSucc 30506221434, Int.ofNat 160132981888, Int.negSucc 199834661852, Int.ofNat 92779661886,
    Int.negSucc 25843160042, Int.negSucc 156053075458, Int.ofNat 92097633543, Int.ofNat 55246399459, Int.negSucc 85717531160, Int.negSucc 30125688898, Int.ofNat 99972421251, Int.ofNat 65309381619,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 565777377113, Int.negSucc 1140403247415, Int.ofNat 1122218171413, Int.negSucc 1116515192736, Int.ofNat 1083364070430, Int.negSucc 1047597920280, Int.ofNat 984607311159, Int.negSucc 896298823165,
    Int.ofNat 784532550702, Int.negSucc 622676410454, Int.ofNat 450325627909, Int.negSucc 210920236682, Int.negSucc 9119213572, Int.ofNat 293118590151, Int.negSucc 505991264161, Int.ofNat 752830878387,
    Int.negSucc 862314115606, Int.ofNat 960099486884, Int.negSucc 869111970151, Int.ofNat 741535349855, Int.negSucc 434266869230, Int.ofNat 130637959344, Int.ofNat 255488991406, Int.negSucc 530006561348,
    Int.ofNat 741526297641, Int.negSucc 749710199557, Int.ofNat 611482577953, Int.negSucc 325249193535, Int.negSucc 46503426888, Int.ofNat 336722292493, Int.negSucc 582245745985, Int.ofNat 531370217606,
    Int.negSucc 423615225875, Int.ofNat 73375234842, Int.ofNat 190721045289, Int.negSucc 397662036245, Int.ofNat 447714513856, Int.negSucc 253560934802, Int.ofNat 60729178525, Int.ofNat 218916874385,
    Int.negSucc 322568189200, Int.ofNat 290434885345, Int.negSucc 132820028755, Int.negSucc 66958789577, Int.ofNat 209676268547, Int.negSucc 226273179624, Int.ofNat 57446697723, Int.ofNat 8398567005,
    Int.negSucc 158742505934, Int.ofNat 85766673566, Int.ofNat 70597749888, Int.negSucc 94248336968, Int.negSucc 46046748653, Int.ofNat 106942220780, Int.ofNat 73306448756, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 43371505179, Int.ofNat 86985100900, Int.negSucc 47930062022, Int.ofNat 10716374869, Int.ofNat 67797630463, Int.negSucc 139587021791, Int.ofNat 254756445124, Int.negSucc 352507438366,
    Int.ofNat 492376069194, Int.negSucc 595319633799, Int.ofNat 732324870756, Int.negSucc 802444257396, Int.ofNat 891454170722, Int.negSucc 876678911422, Int.ofNat 865675885125, Int.negSucc 719804288184,
    Int.ofNat 579334191425, Int.negSucc 300398814093, Int.ofNat 64346534386, Int.ofNat 266817323579, Int.negSucc 481216698268, Int.ofNat 705160839505, Int.negSucc 744683453673, Int.ofNat 710345628092,
    Int.negSucc 510907074025, Int.ofNat 218325581200, Int.ofNat 81262502493, Int.negSucc 414723761229, Int.ofNat 532167550538, Int.negSucc 621901352778, Int.ofNat 406619681066, Int.negSucc 196079380138,
    Int.negSucc 142129307449, Int.ofNat 376765288070, Int.negSucc 451014836292, Int.ofNat 411756195586, Int.negSucc 149972194418, Int.negSucc 80772277787, Int.ofNat 306757268997, Int.negSucc 359831342884,
    Int.ofNat 268461699749, Int.negSucc 50075935336, Int.negSucc 135049660699, Int.ofNat 236584783267, Int.negSucc 225238761507, Int.ofNat 3349834288, Int.ofNat 50028362336, Int.negSucc 138588304459,
    Int.ofNat 61916749364, Int.ofNat 72834879181, Int.negSucc 90713606425, Int.negSucc 55353339032, Int.ofNat 110067725693, Int.ofNat 79170964656, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 403485632499, Int.ofNat 829611020999, Int.negSucc 814807360616, Int.ofNat 845190980834, Int.negSucc 830815341615, Int.ofNat 861308949884, Int.negSucc 832359287513, Int.ofNat 847945890923,
    Int.negSucc 782839356161, Int.ofNat 763300188613, Int.negSucc 638595868151, Int.ofNat 565432764838, Int.negSucc 367086357897, Int.ofNat 236842072312, Int.ofNat 22015845352, Int.negSucc 181347455100,
    Int.ofNat 443747700775, Int.negSucc 565555902724, Int.ofNat 733091479680, Int.negSucc 733484616936, Int.ofNat 708063497235, Int.negSucc 545239920946, Int.ofNat 307916639899, Int.negSucc 50888599279,
    Int.negSucc 274962149507, Int.ofNat 444022137900, Int.negSucc 634229917606, Int.ofNat 547399769944, Int.negSucc 454787840825, Int.ofNat 149928036948, Int.ofNat 116685126766, Int.negSucc 360620303054,
    Int.ofNat 496654340698, Int.negSucc 425912234747, Int.ofNat 269995090282, Int.ofNat 17515771011, Int.negSucc 240363598619, Int.ofNat 381981809550, Int.negSucc 331363785738, Int.ofNat 191046732670,
    Int.ofNat 56770428332, Int.negSucc 208163896099, Int.ofNat 222587292291, Int.negSucc 188374023639, Int.negSucc 48650792725, Int.ofNat 82835333965, Int.negSucc 102891709725, Int.ofNat 27530898164,
    Int.ofNat 61519309050, Int.negSucc 75756096700, Int.negSucc 56321467409, Int.ofNat 108999418025, Int.ofNat 82275708368, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 210263466908, Int.negSucc 357694818470, Int.ofNat 395246254863, Int.negSucc 305002588249, Int.ofNat 316747674164, Int.negSucc 195271571863, Int.ofNat 179345884853, Int.negSucc 24532500291,
    Int.negSucc 18606023206, Int.ofNat 201186538536, Int.negSucc 263074097173, Int.ofNat 452699926690, Int.negSucc 511165302051, Int.ofNat 666790105837, Int.negSucc 685210780886, Int.ofNat 750020955464,
    Int.negSucc 688776001179, Int.ofNat 612658777280, Int.negSucc 456713302643, Int.ofNat 236329674461, Int.negSucc 28839830545, Int.negSucc 256157528254, Int.ofNat 405609783185, Int.negSucc 603718284246,
    Int.ofNat 573467486699, Int.negSucc 552715271589, Int.ofNat 320303743319, Int.negSucc 100125225759, Int.negSucc 181865229320, Int.ofNat 392847172032, Int.negSucc 484576637954, Int.ofNat 460456911898,
    Int.negSucc 275468841814, Int.ofNat 44015887532, Int.ofNat 212394344626, Int.negSucc 346189566473, Int.ofNat 390613595109, Int.negSucc 229464663939, Int.ofNat 65363066697, Int.ofNat 146406359942,
    Int.negSucc 252636741469, Int.ofNat 170784450191, Int.negSucc 124221287209, Int.negSucc 81187739562, Int.ofNat 94732583951, Int.negSucc 63790066163, Int.negSucc 7634144014, Int.ofNat 40326244095,
    Int.negSucc 52158639491, Int.negSucc 48848043241, Int.ofNat 103858238268, Int.ofNat 82275708368, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 272721480566, Int.negSucc 490506599649, Int.ofNat 561995514248, Int.negSucc 524200185608, Int.ofNat 607107441286, Int.negSucc 582694072756, Int.ofNat 666116915742, Int.negSucc 646298552335,
    Int.ofNat 712129896096, Int.negSucc 682634662131, Int.ofNat 705851534563, Int.negSucc 648796877477, Int.ofNat 602428477798, Int.negSucc 503107213508, Int.ofNat 370531081491, Int.negSucc 230119183363,
    Int.ofNat 23596115209, Int.ofNat 126558179137, Int.negSucc 350634015347, Int.ofNat 445884105268, Int.negSucc 594004843044, Int.ofNat 561449371449, Int.negSucc 549484025072, Int.ofNat 364805649144,
    Int.negSucc 192894615250, Int.negSucc 64676941932, Int.ofNat 269502753457, Int.negSucc 432590565774, Int.ofNat 486011049674, Int.negSucc 423485823004, Int.ofNat 261646799541, Int.negSucc 27793662762,
    Int.negSucc 176809369691, Int.ofNat 354867174776, Int.negSucc 348010156006, Int.ofNat 306762858559, Int.negSucc 89535146415, Int.negSucc 69448455037, Int.ofNat 187907952582, Int.negSucc 247938270754,
    Int.ofNat 101785739705, Int.negSucc 53631730604, Int.negSucc 88174765751, Int.ofNat 82662841207, Int.negSucc 32914147243, Int.negSucc 34337878407, Int.ofNat 15678503759, Int.negSucc 24136007798,
    Int.negSucc 34468807392, Int.ofNat 95213188980, Int.ofNat 79170964656, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 282293442379, Int.ofNat 577040921970, Int.negSucc 539489030887, Int.ofNat 523204576310, Int.negSucc 460978611325, Int.ofNat 409573862544, Int.negSucc 321459918252, Int.ofNat 228588910940,
    Int.negSucc 115474627883, Int.negSucc 19688687860, Int.ofNat 148977289073, Int.negSucc 313934436682, Int.ofNat 436119020603, Int.negSucc 597718292609, Int.ofNat 672106064665, Int.negSucc 776295608825,
    Int.ofNat 752634261937, Int.negSucc 740493385518, Int.ofNat 584200398521, Int.negSucc 428880584084, Int.ofNat 159846463946, Int.ofNat 88727455761, Int.negSucc 368928523430, Int.ofNat 571293188621,
    Int.negSucc 706438330191, Int.ofNat 700354636138, Int.negSucc 583141505967, Int.ofNat 325713268507, Int.negSucc 20849155743, Int.negSucc 307604712865, Int.ofNat 559857614578, Int.negSucc 657758905861,
    Int.ofNat 641234558195, Int.negSucc 395129707202, Int.ofNat 160028401582, Int.ofNat 164298160735, Int.negSucc 342056959477, Int.ofNat 380528591518, Int.negSucc 350024454207, Int.ofNat 136180062173,
    Int.negSucc 45668561475, Int.negSucc 61836174347, Int.ofNat 59960517160, Int.negSucc 14241483263, Int.negSucc 16004073300, Int.negSucc 44585444975, Int.ofNat 37852864385, Int.negSucc 71930487521,
    Int.ofNat 83978286977, Int.ofNat 73306448756, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r1_e0_M : List (List Int) := c2_HH_6_r1_e0_p0 ++ c2_HH_6_r1_e0_p1 ++ c2_HH_6_r1_e0_p2 ++ c2_HH_6_r1_e0_p3 ++ c2_HH_6_r1_e0_p4 ++ c2_HH_6_r1_e0_p5 ++ c2_HH_6_r1_e0_p6
private def c2_HH_6_r1_e0 : List (List Int) × Nat := (c2_HH_6_r1_e0_M, 261246836547905019)
private def c2_HH_6_r1 : List (List (List Int) × Nat) := [c2_HH_6_r1_e0]

private def c2_HH_6_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 155028664650077637, Int.negSucc 287506164706034910, Int.ofNat 227005544892646767, Int.negSucc 146980968977338357, Int.ofNat 69558203307507218, Int.negSucc 12164639360955181, Int.negSucc 17855635373257051, Int.ofNat 23645740893329342,
    Int.negSucc 14950778443118703, Int.ofNat 2549506553355485, Int.ofNat 6138057255155103, Int.negSucc 8647095787217279, Int.ofNat 6412956648523215, Int.negSucc 2433036135490960, Int.negSucc 809419812459065, Int.ofNat 2285615294753728,
    Int.negSucc 2242140477327004, Int.ofNat 1478821413031221, Int.negSucc 694796706025074, Int.ofNat 209038860120301, Int.negSucc 17726172822359, Int.negSucc 13900875891867, Int.ofNat 2025485447623, Int.ofNat 4172187895876,
    Int.negSucc 1541865966530, Int.negSucc 1289869142468, Int.ofNat 1080272144594, Int.ofNat 189736282381, Int.negSucc 587115507369, Int.ofNat 124599371445, Int.ofNat 220097979583, Int.negSucc 168436420649,
    Int.negSucc 58340726548, Int.ofNat 94843792766, Int.negSucc 13176418298, Int.negSucc 52497654514, Int.ofNat 30779835180, Int.ofNat 27367474212, Int.negSucc 18235673299, Int.ofNat 8531878537,
    Int.ofNat 26938381642, Int.negSucc 2384526931, Int.negSucc 2961854728, Int.ofNat 11390527743, Int.negSucc 8496127298, Int.negSucc 10016105244, Int.negSucc 3863530891, Int.negSucc 13826012770,
    Int.negSucc 5680067064, Int.negSucc 1311314743, Int.negSucc 3692996571, Int.ofNat 8380401062, Int.ofNat 12972648472, Int.ofNat 6749374716, Int.ofNat 8168842182, Int.ofNat 7390003566,
    Int.negSucc 4148062868, Int.negSucc 15714401057, Int.negSucc 14009619136, Int.negSucc 4221205278, Int.negSucc 3085265005, Int.ofNat 818324039, Int.ofNat 15648115180, Int.ofNat 21797265728,
    Int.ofNat 7289848258, Int.negSucc 13760352032, Int.negSucc 19698127981, Int.negSucc 10513390713, Int.ofNat 2362507389, Int.ofNat 9421416974, Int.ofNat 7738307243, Int.ofNat 3358358986,
    Int.negSucc 274503706, Int.negSucc 1875594038, Int.negSucc 1733093602, Int.negSucc 1207398396, Int.negSucc 612276817, Int.negSucc 283272806, Int.negSucc 104848401, Int.negSucc 36767606
],
  [
    Int.negSucc 242311578377844986, Int.ofNat 446673701536422195, Int.negSucc 345312451086627499, Int.ofNat 212588425590307827, Int.negSucc 86639613304151092, Int.negSucc 3131638334840017, Int.ofNat 45347935644015238, Int.negSucc 46969254510574354,
    Int.ofNat 26023991228077267, Int.negSucc 1563917788074030, Int.negSucc 13997797314948434, Int.ofNat 17361612431917842, Int.negSucc 12060189387440330, Int.ofNat 4031180628323983, Int.ofNat 2130379430454580, Int.negSucc 4719469488190046,
    Int.ofNat 4411078698841926, Int.negSucc 2821434346638867, Int.ofNat 1283284130124796, Int.negSucc 364014196417216, Int.ofNat 18432999507016, Int.ofNat 29335866529028, Int.negSucc 2800107229770, Int.negSucc 8586865820057,
    Int.ofNat 2748800911364, Int.ofNat 2737140632344, Int.negSucc 2106437242431, Int.negSucc 478625651334, Int.ofNat 1123061995734, Int.negSucc 232119366723, Int.negSucc 492573542653, Int.ofNat 276744667868,
    Int.ofNat 116404941120, Int.negSucc 228190320233, Int.ofNat 17324036305, Int.ofNat 112459378790, Int.negSucc 60646690502, Int.negSucc 11833770833, Int.ofNat 58607326598, Int.ofNat 17187857618,
    Int.negSucc 553919037, Int.ofNat 12888912101, Int.ofNat 27153495919, Int.negSucc 9379326522, Int.negSucc 20396750145, Int.ofNat 1545847522, Int.negSucc 18061600041, Int.negSucc 31750718062,
    Int.negSucc 8071588553, Int.ofNat 1508545167, Int.negSucc 10215356990, Int.ofNat 11378076643, Int.ofNat 34308067644, Int.ofNat 13185915554, Int.ofNat 7383114940, Int.ofNat 22617131419,
    Int.negSucc 7135449029, Int.negSucc 39201886843, Int.negSucc 22622282319, Int.negSucc 7593169121, Int.negSucc 9394918973, Int.ofNat 3122471320, Int.ofNat 32417235078, Int.ofNat 42754043031,
    Int.ofNat 13415878624, Int.negSucc 25991651554, Int.negSucc 40401137428, Int.negSucc 21146854362, Int.ofNat 5949131121, Int.ofNat 17841481063, Int.ofNat 15980275459, Int.ofNat 6593133373,
    Int.negSucc 769598860, Int.negSucc 3531961047, Int.negSucc 3635507881, Int.negSucc 2304914179, Int.negSucc 1268814562, Int.negSucc 541917126, Int.negSucc 216072574, Int.negSucc 70306969
],
  [
    Int.ofNat 74905652680424062, Int.negSucc 130287349258927858, Int.ofNat 79400618110482615, Int.negSucc 16548485042932744, Int.negSucc 36151790155751072, Int.ofNat 63431276329661876, Int.negSucc 62260602889853722, Int.ofNat 40940395687779737,
    Int.negSucc 13276164120618861, Int.negSucc 8481125613577809, Int.ofNat 18300541022423135, Int.negSucc 16991880931863650, Int.ofNat 9568498054493069, Int.negSucc 1571772997308505, Int.negSucc 3543025560169375, Int.ofNat 5066353247274828,
    Int.negSucc 4146177326744798, Int.ofNat 2407626550766083, Int.negSucc 975459778368750, Int.ofNat 213664913522656, Int.ofNat 26176634251122, Int.negSucc 31705062736759, Int.negSucc 1039556026282, Int.ofNat 9137094013951,
    Int.negSucc 1684893308831, Int.negSucc 3177928386130, Int.ofNat 1799361850071, Int.ofNat 742204926995, Int.negSucc 1151970786485, Int.ofNat 82105706661, Int.ofNat 493655947614, Int.negSucc 279620119368,
    Int.negSucc 164694903191, Int.ofNat 180945451408, Int.ofNat 2352524950, Int.negSucc 111962565046, Int.ofNat 50217543787, Int.ofNat 63830598457, Int.negSucc 33952545328, Int.ofNat 11713228840,
    Int.ofNat 54207636281, Int.negSucc 1958924530, Int.negSucc 7640056756, Int.ofNat 20826824161, Int.negSucc 15522627005, Int.negSucc 20134319213, Int.negSucc 9009090394, Int.negSucc 27149619258,
    Int.negSucc 10495777245, Int.negSucc 2791235158, Int.negSucc 7378880516, Int.ofNat 17853264068, Int.ofNat 26077560993, Int.ofNat 12663989190, Int.ofNat 16663261662, Int.ofNat 14699946808,
    Int.negSucc 9678790509, Int.negSucc 31626180256, Int.negSucc 27325599584, Int.negSucc 8364342448, Int.negSucc 5981326305, Int.ofNat 2393329189, Int.ofNat 31897928103, Int.ofNat 43256655598,
    Int.ofNat 13542569115, Int.negSucc 28346212982, Int.negSucc 39347836692, Int.negSucc 20301717749, Int.ofNat 5285412652, Int.ofNat 18977771470, Int.ofNat 15328463351, Int.ofNat 6470603512,
    Int.negSucc 684872451, Int.negSucc 3789744764, Int.negSucc 3451083117, Int.negSucc 2381573418, Int.negSucc 1202478070, Int.negSucc 552381623, Int.negSucc 203924880, Int.negSucc 71003105
],
  [
    Int.ofNat 105942575306646783, Int.negSucc 209283340367816297, Int.ofNat 199906316912176090, Int.negSucc 180377435587669830, Int.ofNat 148613404496060384, Int.negSucc 106557481026873846, Int.ofNat 60651827466413788, Int.negSucc 19624837510594751,
    Int.negSucc 9134472025550357, Int.ofNat 22541789313228748, Int.negSucc 22575450422547113, Int.ofNat 14677835525366007, Int.negSucc 4947747161248180, Int.negSucc 2288854864117687, Int.ofNat 5477020989545111, Int.negSucc 5335222499272501,
    Int.ofNat 3574463815337326, Int.negSucc 1711879680452615, Int.ofNat 503490223569495, Int.negSucc 1448271917184, Int.negSucc 80001476827737, Int.ofNat 29351150299567, Int.ofNat 7859804703219, Int.negSucc 9463758470415,
    Int.negSucc 189415512874, Int.ofNat 3753441352607, Int.negSucc 1292931728722, Int.negSucc 1169283862072, Int.ofNat 1030076851016, Int.ofNat 105210917862, Int.negSucc 582206113701, Int.ofNat 155780573280,
    Int.ofNat 207596413475, Int.negSucc 204262056276, Int.negSucc 37226150222, Int.ofNat 123529350707, Int.negSucc 34655133635, Int.negSucc 27754022685, Int.ofNat 51973996148, Int.ofNat 29319938285,
    Int.negSucc 1910203538, Int.ofNat 5553341813, Int.ofNat 30497396698, Int.negSucc 7975041958, Int.negSucc 24659182968, Int.ofNat 2082192021, Int.negSucc 17237090997, Int.negSucc 32348019251,
    Int.negSucc 7413546431, Int.ofNat 1867981250, Int.negSucc 8983799663, Int.ofNat 12253640669, Int.ofNat 33876422353, Int.ofNat 13487790929, Int.ofNat 7170646400, Int.ofNat 21260352534,
    Int.negSucc 8234541063, Int.negSucc 39933288127, Int.negSucc 22112722499, Int.negSucc 6585935199, Int.negSucc 9046239095, Int.ofNat 4228704361, Int.ofNat 33792795065, Int.ofNat 42217854175,
    Int.ofNat 11096621560, Int.negSucc 27607238289, Int.negSucc 40083897822, Int.negSucc 19873414337, Int.ofNat 7121651888, Int.ofNat 18143197920, Int.ofNat 15592405110, Int.ofNat 6162628011,
    Int.negSucc 1061248332, Int.negSucc 3607084250, Int.negSucc 3593523940, Int.negSucc 2248193352, Int.negSucc 1218685188, Int.negSucc 517176445, Int.negSucc 203329938, Int.negSucc 65873493
],
  [
    Int.negSucc 213686436156877157, Int.ofNat 407343670590475213, Int.negSucc 351136908220030484, Int.ofNat 269509356824812743, Int.negSucc 177589913052017910, Int.ofNat 91266094851157900, Int.negSucc 23357879141713232, Int.negSucc 19284129769145826,
    Int.ofNat 36787922382250820, Int.negSucc 35052078097652258, Int.ofNat 22881537083048134, Int.negSucc 8691852200105846, Int.negSucc 1914498640314050, Int.ofNat 6947304725018604, Int.negSucc 7285905997548187, Int.ofNat 5134547560796846,
    Int.negSucc 2569897157067024, Int.ofNat 762002659950698, Int.ofNat 62543239125344, Int.negSucc 219023663028378, Int.ofNat 118502496216256, Int.negSucc 16280873371755, Int.negSucc 16900262428783, Int.ofNat 8586064136182,
    Int.ofNat 2943063819241, Int.negSucc 4231421494571, Int.ofNat 379288353839, Int.ofNat 1667703940785, Int.negSucc 900489931074, Int.negSucc 420862685674, Int.ofNat 577973611851, Int.negSucc 77983145492,
    Int.negSucc 286499030153, Int.ofNat 132403768463, Int.ofNat 86851464757, Int.negSucc 121371134529, Int.ofNat 12299866640, Int.ofNat 86841294364, Int.negSucc 22682939239, Int.negSucc 3684918931,
    Int.ofNat 52845457300, Int.ofNat 7029882535, Int.negSucc 11729857210, Int.ofNat 14108379390, Int.negSucc 11276835261, Int.negSucc 19866176945, Int.negSucc 12980037375, Int.negSucc 25747903358,
    Int.negSucc 7795019657, Int.negSucc 3215245040, Int.negSucc 7366695105, Int.ofNat 20995294740, Int.ofNat 26504347172, Int.ofNat 10168955267, Int.ofNat 17489178425, Int.ofNat 14457402020,
    Int.negSucc 13777925077, Int.negSucc 32178279583, Int.negSucc 25134275791, Int.negSucc 8123945745, Int.negSucc 5429735685, Int.ofNat 4717184526, Int.ofNat 33632366918, Int.ofNat 42060462660,
    Int.ofNat 10378963078, Int.negSucc 30693895221, Int.negSucc 39074473403, Int.negSucc 18090748100, Int.ofNat 6926802741, Int.ofNat 19312664230, Int.ofNat 14853055878, Int.ofNat 5737334935,
    Int.negSucc 1078489608, Int.negSucc 3891269687, Int.negSucc 3400584153, Int.negSucc 2281654778, Int.negSucc 1137432979, Int.negSucc 511408354, Int.negSucc 187352256, Int.negSucc 63840363
],
  [
    Int.ofNat 208532748181587489, Int.negSucc 389692207150835175, Int.ofNat 314763963608679482, Int.negSucc 211385560452804831, Int.ofNat 104157427205656660, Int.negSucc 15344896449923831, Int.negSucc 41398535626553440, Int.ofNat 63622032037172522,
    Int.negSucc 58511869527780685, Int.ofNat 38400088098413537, Int.negSucc 15549124291971455, Int.negSucc 1688081578592983, Int.ofNat 10223783187446842, Int.negSucc 11270048008335883, Int.ofNat 8137292777536893, Int.negSucc 4085088155861837,
    Int.ofNat 1084681216497615, Int.ofNat 346700374917249, Int.negSucc 616972171581517, Int.ofNat 384546245931750, Int.negSucc 118561699157039, Int.negSucc 9944050025593, Int.ofNat 25843459742071, Int.negSucc 5298894209692,
    Int.negSucc 6386248828769, Int.ofNat 4205898070700, Int.ofNat 882917796256, Int.negSucc 2159704144940, Int.ofNat 496673010876, Int.ofNat 751894888998, Int.negSucc 606005877546, Int.negSucc 134332470132,
    Int.ofNat 339770831397, Int.negSucc 113989847660, Int.negSucc 139763081236, Int.ofNat 122434607121, Int.ofNat 23776304558, Int.negSucc 50809469127, Int.ofNat 31796938887, Int.ofNat 51637921527,
    Int.negSucc 397004197, Int.negSucc 9729645057, Int.ofNat 34785666598, Int.negSucc 3769342526, Int.negSucc 32308572751, Int.ofNat 1954675828, Int.negSucc 15402427813, Int.negSucc 32780114348,
    Int.negSucc 6341485423, Int.ofNat 2271605751, Int.negSucc 6159504720, Int.ofNat 14113093437, Int.ofNat 32456109311, Int.ofNat 14124572105, Int.ofNat 7029680691, Int.ofNat 18100244733,
    Int.negSucc 10484793804, Int.negSucc 40864313649, Int.negSucc 21080488101, Int.negSucc 4713523981, Int.negSucc 8167247540, Int.ofNat 6511219210, Int.ofNat 36295367384, Int.ofNat 40848025428,
    Int.ofNat 6394259248, Int.negSucc 30638451761, Int.negSucc 39168118937, Int.negSucc 17242332044, Int.ofNat 9348648360, Int.ofNat 18628200408, Int.ofNat 14755844207, Int.ofNat 5304839766,
    Int.negSucc 1607665170, Int.negSucc 3733984312, Int.negSucc 3498538359, Int.negSucc 2133906213, Int.negSucc 1121713622, Int.negSucc 470083298, Int.negSucc 179640436, Int.negSucc 57701211
],
  [
    Int.negSucc 113440701170916269, Int.ofNat 202651233127692597, Int.negSucc 137826085470936551, Int.ofNat 52851404051914674, Int.ofNat 27244613762466182, Int.negSucc 82074424778261429, Int.ofNat 102384300128198486, Int.negSucc 91422799150551857,
    Int.ofNat 61335881307221996, Int.negSucc 26904008492031788, Int.negSucc 289623084467513, Int.ofNat 14969459240800711, Int.negSucc 17967222972599411, Int.ofNat 13725946751455099, Int.negSucc 7255357241098612, Int.ofNat 2006570361066703,
    Int.ofNat 761953971906191, Int.negSucc 1432612638942561, Int.ofNat 1032116537451345, Int.negSucc 438789727939438, Int.ofNat 69127048206849, Int.ofNat 44929692546717, Int.negSucc 30226110766761, Int.negSucc 1398290241105,
    Int.ofNat 9913909501390, Int.negSucc 3246931278507, Int.negSucc 2584877978361, Int.ofNat 2430094461911, Int.ofNat 33052992074, Int.negSucc 1142742612044, Int.ofNat 458815857888, Int.ofNat 311524811715,
    Int.negSucc 395135433178, Int.negSucc 11115470186, Int.ofNat 208718455174, Int.negSucc 98631204645, Int.negSucc 57654548519, Int.ofNat 108360940491, Int.ofNat 6523215495, Int.negSucc 25145939838,
    Int.ofNat 42930733082, Int.ofNat 22736529925, Int.negSucc 14661048401, Int.ofNat 572299255, Int.negSucc 5163344543, Int.negSucc 17598054901, Int.negSucc 19728916219, Int.negSucc 23828133634,
    Int.negSucc 3077324508, Int.negSucc 3570362238, Int.negSucc 7317379139, Int.ofNat 25671269638, Int.ofNat 27301388167, Int.ofNat 6143417902, Int.ofNat 18310132579, Int.ofNat 14001361504,
    Int.negSucc 20343643676, Int.negSucc 32960292970, Int.negSucc 21182583645, Int.negSucc 7681220290, Int.negSucc 4544196406, Int.ofNat 8729128650, Int.ofNat 36259644142, Int.ofNat 39475261878,
    Int.ofNat 4969107628, Int.negSucc 34150906035, Int.negSucc 38199552899, Int.negSucc 14317286629, Int.ofNat 9515003795, Int.ofNat 19642472387, Int.ofNat 13965814613, Int.ofNat 4539127509,
    Int.negSucc 1686499969, Int.negSucc 4015212402, Int.negSucc 3300579013, Int.negSucc 2115269891, Int.negSucc 1033171955, Int.negSucc 448077069, Int.negSucc 162105906, Int.negSucc 53251734
],
  [
    Int.negSucc 7348124709977216, Int.ofNat 29181317390237362, Int.negSucc 66232967509576495, Int.ofNat 109628641994002518, Int.negSucc 140756636058754614, Int.ofNat 146746413825752645, Int.negSucc 125402532672739757, Int.ofNat 84933234654043638,
    Int.negSucc 39216858595926294, Int.ofNat 1415624070727551, Int.ofNat 20898195417724334, Int.negSucc 27226808410340459, Int.ofNat 22357136424366297, Int.negSucc 12922759382398085, Int.ofNat 4299901498028561, Int.ofNat 903604526993406,
    Int.negSucc 2643865342284881, Int.ofNat 2252170050663424, Int.negSucc 1191648588736415, Int.ofNat 354455230052623, Int.ofNat 21217486831054, Int.negSucc 76766591049725, Int.ofNat 25273160068633, Int.ofNat 11296821367321,
    Int.negSucc 12312149433428, Int.ofNat 884814020309, Int.ofNat 4396190717702, Int.negSucc 2300593271565, Int.negSucc 914136461627, Int.ofNat 1424451522505, Int.negSucc 265682705924, Int.negSucc 594632433846,
    Int.ofNat 380372500564, Int.ofNat 99494286987, Int.negSucc 251833375244, Int.ofNat 65110292018, Int.ofNat 114729850579, Int.negSucc 59320280513, Int.negSucc 11218652681, Int.ofNat 76331682196,
    Int.ofNat 11760395571, Int.negSucc 31836579940, Int.ofNat 34590467205, Int.ofNat 5071550855, Int.negSucc 40792436325, Int.negSucc 1076433369, Int.negSucc 12622020965, Int.negSucc 31448715742,
    Int.negSucc 5183945569, Int.ofNat 2035856425, Int.negSucc 1167673207, Int.ofNat 17217389662, Int.ofNat 29031202019, Int.ofNat 15043609401, Int.ofNat 7521843126, Int.ofNat 12362933762,
    Int.negSucc 14001036185, Int.negSucc 40928885472, Int.negSucc 19488099774, Int.negSucc 2306729556, Int.negSucc 6389929896, Int.ofNat 10097264324, Int.ofNat 39354705603, Int.ofNat 38058016874,
    Int.negSucc 716652241, Int.negSucc 34634212276, Int.negSucc 37127587702, Int.negSucc 13134167156, Int.ofNat 12366336174, Int.ofNat 19063384412, Int.ofNat 13371416091, Int.ofNat 4037973396,
    Int.negSucc 2333483638, Int.negSucc 3868425790, Int.negSucc 3332328499, Int.negSucc 1961902456, Int.negSucc 984847784, Int.negSucc 405287894, Int.negSucc 148305943, Int.negSucc 47039905
]
]

private def c2_HH_6_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 89766571168161966, Int.negSucc 183239451775876513, Int.ofNat 190460571372935244, Int.negSucc 191774749137029770, Int.ofNat 177736934652657578, Int.negSucc 144459483270581830, Int.ofNat 96180412968530771, Int.negSucc 43556387694619365,
    Int.negSucc 1152496046373438, Int.ofNat 29279667774627249, Int.negSucc 38714154912601460, Int.ofNat 33533961400955116, Int.negSucc 21082673728117954, Int.ofNat 8386461913732849, Int.ofNat 297321847209002, Int.negSucc 4013027565620775,
    Int.ofNat 4090038605020802, Int.negSucc 2575226617270294, Int.ofNat 1039426065168977, Int.negSucc 151436545833087, Int.negSucc 122211011100644, Int.ofNat 89641737905733, Int.negSucc 8161839029811, Int.negSucc 22341065586629,
    Int.ofNat 11984007440920, Int.ofNat 2921064124295, Int.negSucc 5986540501073, Int.ofNat 1482355344741, Int.ofNat 1870154356821, Int.negSucc 1563008060217, Int.negSucc 177551798134, Int.ofNat 800814620480,
    Int.negSucc 312617966184, Int.negSucc 286368621946, Int.ofNat 299828436474, Int.ofNat 4425704403, Int.negSucc 147510423833, Int.ofNat 98312313876, Int.ofNat 60530420224, Int.negSucc 40458419123,
    Int.ofNat 15124989605, Int.ofNat 42274724946, Int.negSucc 10074327746, Int.negSucc 21188936195, Int.ofNat 137890744, Int.negSucc 11177268713, Int.negSucc 28468641602, Int.negSucc 22122030926,
    Int.ofNat 3456082186, Int.negSucc 3111553612, Int.negSucc 6956002145, Int.ofNat 30698048676, Int.ofNat 28514189676, Int.ofNat 1129453264, Int.ofNat 18148420383, Int.ofNat 13094092188,
    Int.negSucc 28633523193, Int.negSucc 33739426562, Int.negSucc 15268547650, Int.negSucc 6901958864, Int.negSucc 3300119122, Int.ofNat 14486957089, Int.ofNat 39287671835, Int.ofNat 34693468126,
    Int.negSucc 2758553893, Int.negSucc 37957157617, Int.negSucc 36131471134, Int.negSucc 8954941449, Int.ofNat 12782304329, Int.ofNat 19646341910, Int.ofNat 12554242550, Int.ofNat 2934152037,
    Int.negSucc 2433221682, Int.negSucc 4100786734, Int.negSucc 3132303749, Int.negSucc 1885715235, Int.negSucc 896499889, Int.negSucc 369396305, Int.negSucc 131387698, Int.negSucc 40943642
],
  [
    Int.negSucc 103956131583414255, Int.ofNat 204198555085575882, Int.negSucc 191586488667342479, Int.ofNat 167036547923757730, Int.negSucc 129112951001812956, Int.ofNat 80754657349862620, Int.negSucc 29657181320837351, Int.negSucc 14202053469497012,
    Int.ofNat 42573873223084518, Int.negSucc 52253008386392424, Int.ofNat 45966132020912556, Int.negSucc 30569767234112743, Int.ofNat 13763987078439327, Int.negSucc 1115847573913050, Int.negSucc 5298293437267172, Int.ofNat 6421325772242588,
    Int.negSucc 4657474870576090, Int.ofNat 2292300950322002, Int.negSucc 619634687605709, Int.negSucc 100136753791716, Int.ofNat 191674227490313, Int.negSucc 71441656024790, Int.negSucc 18584964255997, Int.ofNat 30317890679115,
    Int.negSucc 7511950568115, Int.negSucc 7742577005338, Int.ofNat 6564744672443, Int.ofNat 85971425051, Int.negSucc 2931880750667, Int.ofNat 1343384803079, Int.ofNat 676014963037, Int.negSucc 998092057886,
    Int.ofNat 122233506794, Int.ofNat 426831752962, Int.negSucc 272036151622, Int.negSucc 90137199540, Int.ofNat 207318949506, Int.negSucc 19091205872, Int.negSucc 76673879008, Int.ofNat 84701223379,
    Int.ofNat 41955857141, Int.negSucc 53565346336, Int.ofNat 21676980704, Int.ofNat 18451682707, Int.negSucc 44884192022, Int.negSucc 9462470645, Int.negSucc 9985264151, Int.negSucc 26092031928,
    Int.negSucc 3967316245, Int.ofNat 156412599, Int.ofNat 6378462199, Int.ofNat 22002865091, Int.ofNat 22449938197, Int.ofNat 15862327303, Int.ofNat 9379808960, Int.ofNat 3267025477,
    Int.negSucc 18947809956, Int.negSucc 38617078225, Int.negSucc 17242305688, Int.ofNat 71718780, Int.negSucc 3185270400, Int.ofNat 15122352797, Int.ofNat 41965760404, Int.ofNat 33016887156,
    Int.negSucc 10020381447, Int.negSucc 38809835585, Int.negSucc 33286272252, Int.negSucc 7493713494, Int.ofNat 15725460047, Int.ofNat 19117165953, Int.ofNat 11346385654, Int.ofNat 2415954833,
    Int.negSucc 3124995871, Int.negSucc 3951136496, Int.negSucc 3076620203, Int.negSucc 1735362191, Int.negSucc 819065143, Int.negSucc 329354881, Int.negSucc 113568230, Int.negSucc 35438578
],
  [
    Int.ofNat 62342733248261977, Int.negSucc 118506941220075541, Int.ofNat 100130515957574071, Int.negSucc 70626015195667791, Int.ofNat 33190238427262041, Int.ofNat 6264682209481874, Int.negSucc 40105844910348147, Int.ofNat 61433212191048317,
    Int.negSucc 66775372975912727, Int.ofNat 57502853111156583, Int.negSucc 39120844825080494, Int.ofNat 18822276485332150, Int.negSucc 2613966032904230, Int.negSucc 6571437289350362, Int.ofNat 9079467290081952, Int.negSucc 7333601946097062,
    Int.ofNat 4152045534514980, Int.negSucc 1496291984532341, Int.ofNat 80865133978453, Int.ofNat 302188575751930, Int.negSucc 193942803567853, Int.ofNat 22209768929976, Int.ofNat 46319732685388, Int.negSucc 30416436543034,
    Int.negSucc 1306598460564, Int.ofNat 12147379822409, Int.negSucc 5531458961697, Int.negSucc 2384557138018, Int.ofNat 3575634001060, Int.negSucc 732113270019, Int.negSucc 1348183128589, Int.ofNat 995136252947,
    Int.ofNat 152988384194, Int.negSucc 603268868695, Int.ofNat 227850941071, Int.ofNat 207164024223, Int.negSucc 202108794899, Int.ofNat 20687499324, Int.ofNat 127736413958, Int.negSucc 26559771916,
    Int.negSucc 35158814182, Int.ofNat 54755101443, Int.ofNat 9408793574, Int.negSucc 48385956368, Int.negSucc 521714038, Int.ofNat 514180834, Int.negSucc 36386027727, Int.negSucc 21443554195,
    Int.ofNat 10480240081, Int.negSucc 608167049, Int.negSucc 5399502733, Int.ofNat 33932300752, Int.ofNat 29934193002, Int.negSucc 3524390625, Int.ofNat 15508962961, Int.ofNat 11085458760,
    Int.negSucc 37020243498, Int.negSucc 34110709748, Int.negSucc 7604854772, Int.negSucc 5477875801, Int.negSucc 1500966087, Int.ofNat 21750800497, Int.ofNat 41844212531, Int.ofNat 26811026436,
    Int.negSucc 12623912306, Int.negSucc 40954908595, Int.negSucc 32151926977, Int.negSucc 2169816736, Int.ofNat 16280794839, Int.ofNat 18934775204, Int.ofNat 10522166697, Int.ofNat 1040310532,
    Int.negSucc 3209980071, Int.negSucc 4078484490, Int.negSucc 2879049294, Int.negSucc 1602573131, Int.negSucc 737620615, Int.negSucc 284150688, Int.negSucc 98967313, Int.negSucc 28738015
],
  [
    Int.negSucc 2355481133985344, Int.negSucc 32215402785549, Int.ofNat 13440631234988708, Int.negSucc 32963769854002965, Int.ofNat 54319381939953943, Int.negSucc 72091659983382529, Int.ofNat 81162433765100535, Int.negSucc 78551135122284042,
    Int.ofNat 64741551500877261, Int.negSucc 43660873718279661, Int.ofNat 21170780566808458, Int.negSucc 2770945302657679, Int.negSucc 8346345136766906, Int.ofNat 12005861046646777, Int.negSucc 10372326341209306, Int.ofNat 6470227434205006,
    Int.negSucc 2770843612454815, Int.ofNat 479233203340592, Int.ofNat 374692050819105, Int.negSucc 371257453915744, Int.ofNat 120895715312216, Int.ofNat 41743377942166, Int.negSucc 62376167179009, Int.ofNat 19466934109328,
    Int.ofNat 12600248606045, Int.negSucc 14323288846973, Int.ofNat 2370320089930, Int.ofNat 4849366100605, Int.negSucc 3628925053041, Int.negSucc 359883184238, Int.ofNat 1855577288988, Int.negSucc 802651271298,
    Int.negSucc 536593651437, Int.ofNat 673105662083, Int.negSucc 59499532628, Int.negSucc 318438841835, Int.ofNat 220726381002, Int.ofNat 95191842985, Int.negSucc 135705676681, Int.ofNat 49192073086,
    Int.ofNat 86947937160, Int.negSucc 58045413716, Int.negSucc 11101745464, Int.ofNat 30724866472, Int.negSucc 37074853548, Int.negSucc 23716498585, Int.negSucc 10210738364, Int.negSucc 14777476124,
    Int.negSucc 1841957165, Int.negSucc 4222707503, Int.ofNat 15916298101, Int.ofNat 28910622055, Int.ofNat 12161705881, Int.ofNat 15549405829, Int.ofNat 13129376172, Int.negSucc 9350563320,
    Int.negSucc 25422351852, Int.negSucc 32329772055, Int.negSucc 14139247713, Int.ofNat 1691687545, Int.ofNat 2014251755, Int.ofNat 21596299737, Int.ofNat 42615973904, Int.ofNat 24787606495,
    Int.negSucc 20780633460, Int.negSucc 41980319804, Int.negSucc 27005740846, Int.negSucc 475050172, Int.ofNat 18771639345, Int.ofNat 18402971722, Int.ofNat 8657764359, Int.ofNat 551702441,
    Int.negSucc 3837730203, Int.negSucc 3918271015, Int.negSucc 2722290612, Int.negSucc 1463622216, Int.negSucc 639119347, Int.negSucc 250065931, Int.negSucc 79823616, Int.negSucc 24422863
],
  [
    Int.negSucc 40401307539455761, Int.ofNat 82548396453249715, Int.negSucc 87021763542226742, Int.ofNat 92068472811017750, Int.negSucc 94621695741056799, Int.ofNat 91601373915380507, Int.negSucc 81091615301739395, Int.ofNat 63342816735155272,
    Int.negSucc 41029313112577099, Int.ofNat 18470885348450984, Int.negSucc 70098235472007, Int.negSucc 11307781747333640, Int.ofNat 15227887200594574, Int.negSucc 13467828567328125, Int.ofNat 8918708389736833, Int.negSucc 4257770478396070,
    Int.ofNat 1055655456625550, Int.ofNat 381823077417202, Int.negSucc 581215095808451, Int.ofNat 282844672507567, Int.negSucc 1354255344890, Int.negSucc 92732396637720, Int.ofNat 56431245824258, Int.ofNat 916259553148,
    Int.negSucc 22352477975834, Int.ofNat 12296776195899, Int.ofNat 2481597418011, Int.negSucc 6778585333973, Int.ofNat 2571285567500, Int.ofNat 1712522784109, Int.negSucc 2186677832475, Int.ofNat 309517799583,
    Int.ofNat 915672951983, Int.negSucc 655636946375, Int.negSucc 120116207650, Int.ofNat 420982047656, Int.negSucc 124258462679, Int.negSucc 128962517438, Int.ofNat 161051825316, Int.ofNat 39866976141,
    Int.negSucc 94026293734, Int.ofNat 40320834147, Int.ofNat 45448801694, Int.negSucc 69985927703, Int.negSucc 13176396737, Int.ofNat 14759110086, Int.negSucc 38124713204, Int.negSucc 21647008198,
    Int.ofNat 14900208246, Int.ofNat 5203226071, Int.negSucc 768055339, Int.ofNat 32376468394, Int.ofNat 30656178835, Int.negSucc 5441941356, Int.ofNat 8661044168, Int.ofNat 6696073113,
    Int.negSucc 42733487700, Int.negSucc 33378090511, Int.ofNat 774035886, Int.negSucc 2881285384, Int.ofNat 1364735639, Int.ofNat 29659267875, Int.ofNat 42546220233, Int.ofNat 15183602145,
    Int.negSucc 23912231088, Int.negSucc 41637553926, Int.negSucc 25597169559, Int.ofNat 5516341713, Int.ofNat 19359285984, Int.ofNat 17138909246, Int.ofNat 7849853514, Int.negSucc 948046311,
    Int.negSucc 3882090693, Int.negSucc 3887190354, Int.negSucc 2534203374, Int.negSucc 1284034262, Int.negSucc 569823287, Int.negSucc 201628877, Int.negSucc 68526915, Int.negSucc 18163705
],
  [
    Int.ofNat 50579006317348457, Int.negSucc 100420548069614684, Int.ofNat 97815634804194670, Int.negSucc 92328795039067975, Int.ofNat 82793519374002837, Int.negSucc 68564038896762727, Int.ofNat 50155538367834586, Int.negSucc 29517724549694269,
    Int.ofNat 9691429889152640, Int.ofNat 6122436717945735, Int.negSucc 15702304831698057, Int.ofNat 18604799623927377, Int.negSucc 16214243800839356, Int.ofNat 11034626433426491, Int.negSucc 5613394652885686, Int.ofNat 1647405243643897,
    Int.ofNat 350844835242639, Int.negSucc 800291302662058, Int.ofNat 492793067473307, Int.negSucc 88743678515728, Int.negSucc 109317511926227, Int.ofNat 105185195428274, Int.negSucc 27275494310928, Int.negSucc 23797251184708,
    Int.ofNat 25731315071013, Int.negSucc 5650937422110, Int.negSucc 7806318997953, Int.ofNat 7064634834103, Int.negSucc 542722594959, Int.negSucc 3046191679036, Int.ofNat 1938513803892, Int.ofNat 412284949603,
    Int.negSucc 1230198293088, Int.ofNat 462009561364, Int.ofNat 408485318541, Int.negSucc 453730870385, Int.ofNat 59182368281, Int.ofNat 248753026427, Int.negSucc 123368832314, Int.negSucc 45170044439,
    Int.ofNat 119153548865, Int.negSucc 23301892412, Int.negSucc 60148541730, Int.ofNat 28560682913, Int.negSucc 11754901743, Int.negSucc 39198915886, Int.negSucc 16817472737, Int.ofNat 1873037257,
    Int.ofNat 3208923247, Int.negSucc 10566853152, Int.ofNat 24976559622, Int.ofNat 37740358767, Int.negSucc 584347048, Int.ofNat 12254502829, Int.ofNat 18288304161, Int.negSucc 24118381210,
    Int.negSucc 33115468624, Int.negSucc 21160130800, Int.negSucc 9816878670, Int.ofNat 1963132576, Int.ofNat 9516438599, Int.ofNat 29120234347, Int.ofNat 39393472865, Int.ofNat 12638428550,
    Int.negSucc 31466600490, Int.negSucc 42592370997, Int.negSucc 17983932511, Int.ofNat 7394130542, Int.ofNat 20691289329, Int.ofNat 16564614898, Int.ofNat 5420890184, Int.negSucc 1367971986,
    Int.negSucc 4317128013, Int.negSucc 3716730479, Int.negSucc 2278116029, Int.negSucc 1163912368, Int.negSucc 462089927, Int.negSucc 175317480, Int.negSucc 50757887, Int.negSucc 15181143
],
  [
    Int.negSucc 34749533431117688, Int.ofNat 67732806396580013, Int.negSucc 62394075929881552, Int.ofNat 53463874592810662, Int.negSucc 41203708640039738, Int.ofNat 26453582977987891, Int.negSucc 10784007925059978, Int.negSucc 3663764497543356,
    Int.ofNat 14692185060799133, Int.negSucc 20752527581524830, Int.ofNat 21521761426045721, Int.negSucc 18037099925850131, Int.ofNat 12283874224087712, Int.negSucc 6418830788575823, Int.ofNat 2009029724362949, Int.ofNat 365436416803202,
    Int.negSucc 1018046899467991, Int.ofNat 719094593681932, Int.negSucc 206376985571396, Int.negSucc 107620622181623, Int.ofNat 158041795624448, Int.negSucc 71210939863123, Int.negSucc 13924837702105, Int.ofNat 38766287001366,
    Int.negSucc 19682124618025, Int.negSucc 4229657134292, Int.ofNat 11434737842756, Int.negSucc 5191005205015, Int.negSucc 2234537672190, Int.ofNat 3791924802500, Int.negSucc 1170093748340, Int.negSucc 1235615541599,
    Int.ofNat 1299260167357, Int.negSucc 94604790903, Int.negSucc 616852738531, Int.ofNat 415251044521, Int.ofNat 142435115022, Int.negSucc 266775150620, Int.ofNat 89299229298, Int.ofNat 149343299486,
    Int.negSucc 118453241278, Int.negSucc 18227643708, Int.ofNat 82893256870, Int.negSucc 67062819096, Int.negSucc 38869961440, Int.ofNat 22568027941, Int.negSucc 27723630072, Int.negSucc 19922124139,
    Int.ofNat 12374205150, Int.ofNat 14249331105, Int.ofNat 9675815789, Int.ofNat 23307788203, Int.ofNat 28540606949, Int.negSucc 1726837684, Int.negSucc 3455332290, Int.negSucc 1899612078,
    Int.negSucc 42172519037, Int.negSucc 30429082313, Int.ofNat 7817021044, Int.ofNat 1544966856, Int.ofNat 6164973972, Int.ofNat 36418526876, Int.ofNat 39478759915, Int.negSucc 17759457,
    Int.negSucc 35074137659, Int.negSucc 38406686909, Int.negSucc 16156797992, Int.ofNat 13109461249, Int.ofNat 21207798115, Int.ofNat 14044087153, Int.ofNat 4657974439, Int.negSucc 2766169644,
    Int.negSucc 4308431818, Int.negSucc 3494581187, Int.negSucc 2108456732, Int.negSucc 956643492, Int.negSucc 408079186, Int.negSucc 129975918, Int.negSucc 42976931, Int.negSucc 10142136
],
  [
    Int.ofNat 10329149146692979, Int.negSucc 19138627993664573, Int.ofNat 14721476846859602, Int.negSucc 7860822092419149, Int.negSucc 618792855683869, Int.ofNat 9511699770765369, Int.negSucc 17352809003536035, Int.ofNat 22713655689247689,
    Int.negSucc 24611257165228849, Int.ofNat 22870163962198265, Int.negSucc 18242187522525767, Int.ofNat 12178520015256076, Int.negSucc 6317567593240495, Int.ofNat 1915438060795156, Int.ofNat 518952141294930, Int.negSucc 1231486684883654,
    Int.ofNat 920329322430523, Int.negSucc 321184730972850, Int.negSucc 96609306552490, Int.ofNat 209140288023106, Int.negSucc 125048976790289, Int.ofNat 7711582057739, Int.ofNat 47711000288687, Int.negSucc 37746304335339,
    Int.ofNat 5261653509717, Int.ofNat 13447549031447, Int.negSucc 11445357652941, Int.ofNat 1111277820394, Int.ofNat 4742173214555, Int.negSucc 3548300744186, Int.negSucc 208449800836, Int.ofNat 1925668728583,
    Int.negSucc 1060289989663, Int.negSucc 374098056191, Int.ofNat 806955742078, Int.negSucc 242351798674, Int.negSucc 257527491792, Int.ofNat 305818289528, Int.ofNat 19823234787, Int.negSucc 159928893028,
    Int.ofNat 87301838318, Int.ofNat 56431277762, Int.negSucc 100216252309, Int.negSucc 3332765108, Int.ofNat 26014742959, Int.negSucc 44642408884, Int.negSucc 30359617682, Int.ofNat 18058457032,
    Int.ofNat 13303533504, Int.negSucc 15108146021, Int.ofNat 28843956484, Int.ofNat 46343175965, Int.negSucc 11571653231, Int.ofNat 3756997759, Int.ofNat 22273824613, Int.negSucc 37297297375,
    Int.negSucc 40684348868, Int.negSucc 6049030565, Int.negSucc 3806589724, Int.ofNat 1049068490, Int.ofNat 18866010625, Int.ofNat 36430339285, Int.ofNat 30455675691, Int.negSucc 3408056574,
    Int.negSucc 39657873705, Int.negSucc 38968590155, Int.negSucc 6627633763, Int.ofNat 15093124495, Int.ofNat 20667265446, Int.ofNat 13405927645, Int.ofNat 1936413622, Int.negSucc 3090022066,
    Int.negSucc 4433999041, Int.negSucc 3322109919, Int.negSucc 1775445335, Int.negSucc 860663452, Int.negSucc 304582025, Int.negSucc 111742930, Int.negSucc 28626553, Int.negSucc 8347252
]
]

private def c2_HH_6_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 7726765228161533, Int.negSucc 16173374703192126, Int.ofNat 18174472512916127, Int.negSucc 20993945178088813, Int.ofNat 23915243294211035, Int.negSucc 26079785503719760, Int.ofNat 26675302365279128, Int.negSucc 25172953560901970,
    Int.ofNat 21538648649611879, Int.negSucc 16312520711171253, Int.ofNat 10485069754143036, Int.negSucc 5183421658714263, Int.ofNat 1289546975921458, Int.ofNat 839691219143580, Int.negSucc 1420125802741500, Int.ofNat 1048997597888572,
    Int.negSucc 389882164031102, Int.negSucc 96441929952716, Int.ofNat 257353304993795, Int.negSucc 180114618628816, Int.ofNat 36296589223241, Int.ofNat 51433787794004, Int.negSucc 56985070167670, Int.ofNat 19931241092411,
    Int.ofNat 11627302780979, Int.negSucc 17839862252344, Int.ofNat 7001550947888, Int.ofNat 3773459667419, Int.negSucc 6011403729404, Int.ofNat 2039820169849, Int.ofNat 1717719426089, Int.negSucc 2153123259842,
    Int.ofNat 443004089015, Int.ofNat 892001733662, Int.negSucc 758380044987, Int.negSucc 727731354, Int.ofNat 456488888273, Int.negSucc 222574329643, Int.negSucc 107640602791, Int.ofNat 222534854202,
    Int.negSucc 54518018953, Int.negSucc 107297032763, Int.ofNat 85078063497, Int.negSucc 25011834185, Int.negSucc 65179453619, Int.ofNat 11187355105, Int.negSucc 4380574743, Int.negSucc 10152601852,
    Int.ofNat 478829671, Int.ofNat 23149148585, Int.ofNat 27828040808, Int.ofNat 6834236292, Int.ofNat 20165817212, Int.ofNat 9140109562, Int.negSucc 19646682173, Int.negSucc 16187135976,
    Int.negSucc 32298475295, Int.negSucc 23787407682, Int.ofNat 10931425618, Int.ofNat 8243522360, Int.ofNat 13806345496, Int.ofNat 39247993385, Int.ofNat 30495814249, Int.negSucc 17161821297,
    Int.negSucc 43570748728, Int.negSucc 30116479217, Int.negSucc 4260106430, Int.ofNat 19178499187, Int.ofNat 21013512986, Int.ofNat 9741305756, Int.ofNat 1250043376, Int.negSucc 4121441875,
    Int.negSucc 4374654619, Int.negSucc 2914728660, Int.negSucc 1633068865, Int.negSucc 651376127, Int.negSucc 266515945, Int.negSucc 74568432, Int.negSucc 23926599, Int.negSucc 4869178
],
  [
    Int.negSucc 13943681087055107, Int.ofNat 27908067816820578, Int.negSucc 27877279323841953, Int.ofNat 27540106827281946, Int.negSucc 26548739652720348, Int.ofNat 24574023880118468, Int.negSucc 21438198312765990, Int.ofNat 17231217976885928,
    Int.negSucc 12355411470700314, Int.ofNat 7458616400163891, Int.negSucc 3254328987165264, Int.ofNat 290368273595388, Int.ofNat 1235907285019964, Int.negSucc 1524096327983810, Int.ofNat 1055340668339488, Int.negSucc 372819706370687,
    Int.negSucc 128350701665779, Int.ofNat 304108390759508, Int.negSucc 226888788314921, Int.ofNat 62891150184583, Int.ofNat 52512280894558, Int.negSucc 75273551815570, Int.ofNat 37500609871062, Int.ofNat 5963501800636,
    Int.negSucc 22939224294532, Int.ofNat 14556316651909, Int.ofNat 477009075822, Int.negSucc 7652994362005, Int.ofNat 5136683151668, Int.ofNat 344713248047, Int.negSucc 2917745164798, Int.ofNat 1759436983154,
    Int.ofNat 407540773140, Int.negSucc 1187434581777, Int.ofNat 556366775003, Int.ofNat 337912879808, Int.negSucc 463164902157, Int.ofNat 107366355687, Int.ofNat 244299792393, Int.negSucc 185741361214,
    Int.negSucc 41085876189, Int.ofNat 139351401766, Int.negSucc 89016492849, Int.negSucc 63689421117, Int.ofNat 53166307980, Int.negSucc 27831960673, Int.negSucc 42506306608, Int.ofNat 23052636695,
    Int.ofNat 27319686373, Int.negSucc 10079340827, Int.ofNat 22351031441, Int.ofNat 49168172246, Int.negSucc 13908529826, Int.negSucc 10939681558, Int.ofNat 19848076236, Int.negSucc 42946044601,
    Int.negSucc 45053551247, Int.ofNat 9260118374, Int.ofNat 4180716004, Int.ofNat 558818797, Int.ofNat 28264869077, Int.ofNat 40911959329, Int.ofNat 14975647298, Int.negSucc 21830998896,
    Int.negSucc 42381210368, Int.negSucc 29863347413, Int.ofNat 5640502523, Int.ofNat 21140207736, Int.ofNat 18154888159, Int.ofNat 9038985725, Int.negSucc 1321512538, Int.negSucc 4337646218,
    Int.negSucc 4127986036, Int.negSucc 2753651355, Int.negSucc 1265194776, Int.negSucc 581617671, Int.negSucc 179163448, Int.negSucc 63418007, Int.negSucc 13927824, Int.negSucc 3949989
],
  [
    Int.ofNat 11261357610527038, Int.negSucc 22224448359952701, Int.ofNat 21307301216044835, Int.negSucc 19719782164585730, Int.ofNat 17425915607895817, Int.negSucc 14463983576032894, Int.ofNat 10999353821855937, Int.negSucc 7341893359658288,
    Int.ofNat 3907761000703855, Int.negSucc 1121439674514851, Int.negSucc 711986830355287, Int.ofNat 1513040194401920, Int.negSucc 1456733707385494, Int.ofNat 902664778676936, Int.negSucc 252044696199550, Int.negSucc 199855385920318,
    Int.ofNat 346492411985463, Int.negSucc 254979376644550, Int.ofNat 76688305617884, Int.ofNat 56311809168249, Int.negSucc 91951595444629, Int.ofNat 54922018367952, Int.negSucc 1787008633326, Int.negSucc 26332105076214,
    Int.ofNat 22665852133209, Int.negSucc 4864392946006, Int.negSucc 7827268452181, Int.ofNat 8414761968554, Int.negSucc 2193265648039, Int.negSucc 2854671834936, Int.ofNat 3179377316269, Int.negSucc 672878068388,
    Int.negSucc 1255039588355, Int.ofNat 1240432381172, Int.negSucc 94105421051, Int.negSucc 584664872408, Int.ofNat 454416953957, Int.ofNat 91348472736, Int.negSucc 295256664253, Int.ofNat 137062622981,
    Int.ofNat 96474481283, Int.negSucc 160188129038, Int.ofNat 16248379436, Int.ofNat 42447790619, Int.negSucc 65321424836, Int.negSucc 23625845982, Int.ofNat 20718796753, Int.ofNat 13145961886,
    Int.negSucc 15555017756, Int.ofNat 24667330704, Int.ofNat 50755596869, Int.negSucc 11041847376, Int.ofNat 2361284780, Int.ofNat 24033608093, Int.negSucc 34925067460, Int.negSucc 35229410414,
    Int.negSucc 13184507595, Int.negSucc 12172603565, Int.ofNat 8527577790, Int.ofNat 16812391604, Int.ofNat 24264546959, Int.ofNat 34948931362, Int.ofNat 14112609282, Int.negSucc 32761448542,
    Int.negSucc 46142758036, Int.negSucc 16851714781, Int.ofNat 8585221961, Int.ofNat 22151762704, Int.ofNat 18240891777, Int.ofNat 4731041056, Int.negSucc 1902324598, Int.negSucc 4773634523,
    Int.negSucc 4033270322, Int.negSucc 2213953951, Int.negSucc 1156199232, Int.negSucc 396463806, Int.negSucc 155359399, Int.negSucc 37009180, Int.negSucc 11498236, Int.negSucc 1930892
],
  [
    Int.negSucc 5661023070652274, Int.ofNat 11027600982697719, Int.negSucc 10159467087293508, Int.ofNat 8769379874816984, Int.negSucc 6958700459433069, Int.ofNat 4891019453333999, Int.negSucc 2789779826109984, Int.ofNat 912204328665287,
    Int.ofNat 503850526979297, Int.negSucc 1305563420221723, Int.ofNat 1479042345765320, Int.negSucc 1161221789394457, Int.ofNat 596474091323427, Int.negSucc 48606399390604, Int.negSucc 293273094026596, Int.ofNat 371576153133602,
    Int.negSucc 253256919537174, Int.ofNat 68358342900150, Int.ofNat 67946026685677, Int.negSucc 106890067761750, Int.ofNat 68908402702023, Int.negSucc 8621762721002, Int.negSucc 28789973826002, Int.ofNat 30381935269900,
    Int.negSucc 11253958309499, Int.negSucc 6607534942301, Int.ofNat 11342557981817, Int.negSucc 5568339681946, Int.negSucc 1758452090606, Int.ofNat 4315390192777, Int.negSucc 2243081010775, Int.negSucc 722400020586,
    Int.ofNat 1768176747472, Int.negSucc 795290525996, Int.negSucc 410004567540, Int.ofNat 753547686307, Int.negSucc 206773268623, Int.negSucc 285593301644, Int.ofNat 331359153439, Int.negSucc 26507051329,
    Int.negSucc 203235378444, Int.ofNat 136359917512, Int.negSucc 5867063375, Int.negSucc 114286289362, Int.ofNat 37815558099, Int.ofNat 9292404342, Int.negSucc 34718332293, Int.ofNat 8860741297,
    Int.ofNat 36870083117, Int.ofNat 12492338258, Int.ofNat 4813191893, Int.ofNat 37639453758, Int.negSucc 1782689835, Int.negSucc 29009312081, Int.ofNat 4791291886, Int.negSucc 35273868387,
    Int.negSucc 41428627202, Int.ofNat 18702821245, Int.ofNat 13679289952, Int.ofNat 3589082832, Int.ofNat 34310742678, Int.ofNat 38563244888, Int.negSucc 5582834022, Int.negSucc 38970446282,
    Int.negSucc 37094085979, Int.negSucc 15309972983, Int.ofNat 16387946171, Int.ofNat 23893629245, Int.ofNat 13212608435, Int.ofNat 3986300826, Int.negSucc 3806500951, Int.negSucc 4888151383,
    Int.negSucc 3441900212, Int.negSucc 2078138243, Int.negSucc 805782631, Int.negSucc 351297218, Int.negSucc 91361672, Int.negSucc 31144374, Int.negSucc 5612908, Int.negSucc 1544893
],
  [
    Int.ofNat 1457062084674935, Int.negSucc 2754438530766155, Int.ofNat 2296940561308284, Int.negSucc 1605129472562271, Int.ofNat 781218308543166, Int.ofNat 44393311508317, Int.negSucc 732526133967722, Int.ofNat 1165053017448105,
    Int.negSucc 1277456288263480, Int.ofNat 1083642728950212, Int.negSucc 678059124472825, Int.ofNat 208988257541638, Int.ofNat 172359964040403, Int.negSucc 366304420442379, Int.ofNat 358055369904447, Int.negSucc 212554290162364,
    Int.ofNat 33807126920548, Int.ofNat 88852383932937, Int.negSucc 118869734628293, Int.ofNat 76217721970593, Int.negSucc 11260734391598, Int.negSucc 31785463810823, Int.ofNat 37174205121340, Int.negSucc 17427975790644,
    Int.negSucc 4637676269759, Int.ofNat 13641349683190, Int.negSucc 9210912021459, Int.ofNat 172990481900, Int.ofNat 4919520409775, Int.negSucc 4010095262774, Int.ofNat 382536154380, Int.ofNat 1965090154265,
    Int.negSucc 1644785952239, Int.ofNat 126235432783, Int.ofNat 870798596057, Int.negSucc 617742354522, Int.negSucc 60046704341, Int.ofNat 430745884978, Int.negSucc 225503773708, Int.negSucc 125568126995,
    Int.ofNat 213725898350, Int.negSucc 94183899176, Int.negSucc 104237085830, Int.ofNat 81113629953, Int.negSucc 19326991958, Int.negSucc 60483411905, Int.ofNat 26332724021, Int.ofNat 44680696891,
    Int.negSucc 19511764311, Int.ofNat 12016929662, Int.ofNat 66211162070, Int.negSucc 18231186537, Int.negSucc 23931720090, Int.ofNat 32624213076, Int.negSucc 40845365346, Int.negSucc 52989020521,
    Int.ofNat 9467345308, Int.ofNat 4196339083, Int.ofNat 2312971938, Int.ofNat 25310221306, Int.ofNat 35015413642, Int.ofNat 21388556057, Int.negSucc 8905526845, Int.negSucc 41884958038,
    Int.negSucc 39809961489, Int.negSucc 635607626, Int.ofNat 19764008038, Int.ofNat 20900425257, Int.ofNat 12972894496, Int.negSucc 112170654, Int.negSucc 4261172314, Int.negSucc 4630651366,
    Int.negSucc 3334427917, Int.negSucc 1497240210, Int.negSucc 731366067, Int.negSucc 209414974, Int.negSucc 78506103, Int.negSucc 15248851, Int.negSucc 4578274, Int.negSucc 593188
],
  [
    Int.ofNat 216669602002487, Int.negSucc 476841643163444, Int.ofNat 594648707657216, Int.negSucc 750728819399668, Int.ofNat 893369559616737, Int.negSucc 966969812789844, Int.ofNat 927963726496796, Int.negSucc 760197317670225,
    Int.ofNat 485388373643891, Int.negSucc 161668803936546, Int.negSucc 131844814586064, Int.ofNat 322154900086163, Int.negSucc 370458681568724, Int.ofNat 288374660255211, Int.negSucc 132513254322305, Int.negSucc 21653073414504,
    Int.ofNat 113904588765191, Int.negSucc 123977009472299, Int.ofNat 73515217313886, Int.negSucc 6947992497525, Int.negSucc 36744328884820, Int.ofNat 42779193375261, Int.negSucc 22134196114305, Int.negSucc 2974421403322,
    Int.ofNat 15493127223925, Int.negSucc 12685303873177, Int.ofNat 2567354299529, Int.ofNat 4929761425164, Int.negSucc 5654726108891, Int.ofNat 1884607071431, Int.ofNat 1713715815022, Int.negSucc 2404598068743,
    Int.ofNat 910173791090, Int.ofNat 731634054030, Int.negSucc 1014451105588, Int.ofNat 332636941910, Int.ofNat 399738035408, Int.negSucc 457104629009, Int.ofNat 76894638006, Int.ofNat 225896045809,
    Int.negSucc 230719939927, Int.negSucc 5853897631, Int.ofNat 94847363509, Int.negSucc 93198659908, Int.negSucc 25204360968, Int.ofNat 38444281566, Int.ofNat 7508530655, Int.negSucc 15740861316,
    Int.ofNat 27898280368, Int.ofNat 50105135462, Int.negSucc 14293620530, Int.ofNat 5383177301, Int.ofNat 21977345935, Int.negSucc 42068877052, Int.negSucc 24670630949, Int.negSucc 13430469550,
    Int.negSucc 25286320014, Int.ofNat 17100556983, Int.ofNat 22848106757, Int.ofNat 13025446771, Int.ofNat 32679541776, Int.ofNat 25231421327, Int.negSucc 26505830750, Int.negSucc 49151629846,
    Int.negSucc 23237431307, Int.ofNat 2531303535, Int.ofNat 22753425710, Int.ofNat 22163332906, Int.ofNat 6721834750, Int.negSucc 855405897, Int.negSucc 5085199445, Int.negSucc 4664593052,
    Int.negSucc 2524327746, Int.negSucc 1396024377, Int.negSucc 445109465, Int.negSucc 184084230, Int.negSucc 38738129, Int.negSucc 12697403, Int.negSucc 1756466, Int.negSucc 468234
],
  [
    Int.negSucc 289001169877456, Int.ofNat 572324622654170, Int.negSucc 551498119303998, Int.ofNat 506024535178452, Int.negSucc 424943949817316, Int.ofNat 302368030363039, Int.negSucc 143348135659904, Int.negSucc 32592578271140,
    Int.ofNat 193609842657048, Int.negSucc 303650112783475, Int.ofNat 335396689052231, Int.negSucc 282710467563268, Int.ofNat 166482223767779, Int.negSucc 29207625408346, Int.negSucc 81230017329377, Int.ofNat 131373331801132,
    Int.negSucc 116129367973113, Int.ofNat 58280292696168, Int.ofNat 5259952307968, Int.negSucc 43784301287020, Int.ofNat 46488875162964, Int.negSucc 24058478397696, Int.negSucc 2835538624242, Int.ofNat 17379483796064,
    Int.negSucc 15689854733763, Int.ofNat 4868779269307, Int.ofNat 4627084420021, Int.negSucc 7080945913794, Int.ofNat 3584650680526, Int.ofNat 1038033426627, Int.negSucc 2935393676753, Int.ofNat 1834480313638,
    Int.ofNat 277556597668, Int.negSucc 1235405550554, Int.ofNat 801318239240, Int.ofNat 186771258285, Int.negSucc 595809064199, Int.ofNat 325331832321, Int.ofNat 146225179054, Int.negSucc 337513709914,
    Int.ofNat 128655499155, Int.ofNat 75375866607, Int.negSucc 171402267873, Int.ofNat 36122601547, Int.ofNat 48370220680, Int.negSucc 54363773144, Int.ofNat 1628576807, Int.ofNat 60293559407,
    Int.ofNat 6710045766, Int.negSucc 11299667920, Int.ofNat 54146028748, Int.negSucc 3911253194, Int.negSucc 49185844383, Int.ofNat 20257084626, Int.negSucc 29839117942, Int.negSucc 57697940393,
    Int.ofNat 24721545553, Int.ofNat 21992012029, Int.negSucc 1484959734, Int.ofNat 30071110973, Int.ofNat 39880277885, Int.negSucc 305457509, Int.negSucc 33766786465, Int.negSucc 39882813689,
    Int.negSucc 23654706908, Int.ofNat 14503181629, Int.ofNat 26142305331, Int.ofNat 15440778933, Int.ofNat 6145262651, Int.negSucc 3780638159, Int.negSucc 5406091691, Int.negSucc 3812698134,
    Int.negSucc 2426398677, Int.negSucc 875231099, Int.negSucc 401074871, Int.negSucc 92034513, Int.negSucc 32976139, Int.negSucc 4887701, Int.negSucc 1415495, Int.negSucc 125517
],
  [
    Int.negSucc 11677175779635, Int.ofNat 32182346832117, Int.negSucc 58235380063486, Int.ofNat 99838151987645, Int.negSucc 152698051662291, Int.ofNat 208772880999759, Int.negSucc 255988287843310, Int.ofNat 280094912939280,
    Int.negSucc 268646884665401, Int.ofNat 216338893629373, Int.negSucc 129492036059226, Int.ofNat 26825439627836, Int.ofNat 64999106449246, Int.negSucc 120912365571608, Int.ofNat 127686943084639, Int.negSucc 90535908915069,
    Int.ofNat 30864919873224, Int.ofNat 23310783966751, Int.negSucc 50998098628923, Int.ofNat 46900046638549, Int.negSucc 22082056243876, Int.negSucc 5055356880504, Int.ofNat 19602858307860, Int.negSucc 17916785501093,
    Int.ofNat 6463478458242, Int.ofNat 4438232222671, Int.negSucc 8291502651354, Int.ofNat 5205268777275, Int.ofNat 174194968752, Int.negSucc 3252907195183, Int.ofNat 2782784832749, Int.negSucc 408600620597,
    Int.negSucc 1258504146972, Int.ofNat 1291881698658, Int.negSucc 217614149920, Int.negSucc 581880818301, Int.ofNat 585279889278, Int.negSucc 64935991304, Int.negSucc 336556261468, Int.ofNat 269728957026,
    Int.negSucc 24113005953, Int.negSucc 184925433486, Int.ofNat 98923965984, Int.ofNat 13507083548, Int.negSucc 80363568798, Int.ofNat 22973532213, Int.ofNat 65982586370, Int.negSucc 20190558292,
    Int.negSucc 5192785810, Int.ofNat 78466418567, Int.negSucc 16718599700, Int.negSucc 41313496290, Int.ofNat 39670521820, Int.negSucc 38909009536, Int.negSucc 58273126973, Int.ofNat 13870840851,
    Int.ofNat 3093219676, Int.ofNat 5619601824, Int.ofNat 28444608628, Int.ofNat 27722678556, Int.ofNat 20238984466, Int.negSucc 248170525, Int.negSucc 40321026219, Int.negSucc 46424475486,
    Int.negSucc 3696802139, Int.ofNat 19164028461, Int.ofNat 22650966681, Int.ofNat 15972773247, Int.ofNat 277887636, Int.negSucc 4459718593, Int.negSucc 5039153248, Int.negSucc 3795921308,
    Int.negSucc 1586063717, Int.negSucc 810268924, Int.negSucc 204423304, Int.negSucc 80215390, Int.negSucc 12792920, Int.negSucc 4025721, Int.negSucc 379327, Int.negSucc 97739
]
]

private def c2_HH_6_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 108527004396847, Int.negSucc 217255421973346, Int.ofNat 217104711788014, Int.negSucc 214364622592523, Int.ofNat 205535385253473, Int.negSucc 186465377634330, Int.ofNat 153529876218655, Int.negSucc 105411777319812,
    Int.ofNat 44851014941743, Int.ofNat 20257760855832, Int.negSucc 77815124115862, Int.ofNat 114490233734138, Int.negSucc 120821200877968, Int.ofNat 95660247819177, Int.negSucc 48484853225178, Int.negSucc 3518160737798,
    Int.ofNat 41745726416318, Int.negSucc 54627307692813, Int.ofNat 42150258832789, Int.negSucc 15538003728566, Int.negSucc 9807767667055, Int.ofNat 22091560415705, Int.negSucc 19048823993004, Int.ofNat 6874641168148,
    Int.ofNat 4747945294771, Int.negSucc 9353309802575, Int.ofNat 6542274004187, Int.negSucc 642170512083, Int.negSucc 3404901011049, Int.ofNat 3612969253002, Int.negSucc 1171504613904, Int.negSucc 1113742287747,
    Int.ofNat 1706983676797, Int.negSucc 705339425417, Int.negSucc 439771287645, Int.ofNat 813568549027, Int.negSucc 355894031883, Int.negSucc 243630008345, Int.ofNat 404734035712, Int.negSucc 198534445374,
    Int.negSucc 133977041453, Int.ofNat 172780919994, Int.negSucc 81715493143, Int.negSucc 63319852958, Int.ofNat 65506267134, Int.ofNat 17345491824, Int.negSucc 27022309094, Int.ofNat 30668829059,
    Int.ofNat 57807563420, Int.negSucc 24976540631, Int.ofNat 2179782968, Int.ofNat 26773059235, Int.negSucc 56008966877, Int.negSucc 19588939790, Int.negSucc 3094753698, Int.negSucc 37388955286,
    Int.ofNat 22689492723, Int.ofNat 34492207956, Int.ofNat 4989830107, Int.ofNat 26759218343, Int.ofNat 30500696594, Int.negSucc 24006662506, Int.negSucc 51231523234, Int.negSucc 25287189498,
    Int.negSucc 754242381, Int.ofNat 23687129145, Int.ofNat 25382634334, Int.ofNat 7349371526, Int.negSucc 558283809, Int.negSucc 5541360571, Int.negSucc 5234168240, Int.negSucc 2632810696,
    Int.negSucc 1512684026, Int.negSucc 424121212, Int.negSucc 182728423, Int.negSucc 31513984, Int.negSucc 10781413, Int.negSucc 1082764, Int.negSucc 301897, Int.negSucc 13720
],
  [
    Int.negSucc 29344335665882, Int.ofNat 55647339224892, Int.negSucc 46489362184397, Int.ofNat 31089996912882, Int.negSucc 9666096177750, Int.negSucc 16898295373443, Int.ofNat 46371152033525, Int.negSucc 75008839727592,
    Int.ofNat 97500196746552, Int.negSucc 108151958577075, Int.ofNat 102371360501248, Int.negSucc 79134060202864, Int.ofNat 42220750906510, Int.negSucc 584769776180, Int.negSucc 34428090125311, Int.ofNat 52734248982948,
    Int.negSucc 50329013920914, Int.ofNat 30872908083057, Int.negSucc 4766384160092, Int.negSucc 16230341973857, Int.ofNat 24100597895522, Int.negSucc 18536742742025, Int.ofNat 5662761365628, Int.ofNat 5886008235640,
    Int.negSucc 10386337584679, Int.ofNat 7470266627525, Int.negSucc 1181565833076, Int.negSucc 3545878022161, Int.ofNat 4317268900795, Int.negSucc 1923571058227, Int.negSucc 834205692695, Int.ofNat 1992971971551,
    Int.negSucc 1199784895417, Int.negSucc 170587280294, Int.ofNat 927884906023, Int.negSucc 644089530288, Int.negSucc 72890080270, Int.ofNat 469844940537, Int.negSucc 371643593454, Int.negSucc 38327879506,
    Int.ofNat 220531723229, Int.negSucc 184443850524, Int.negSucc 27358140867, Int.ofNat 106815078559, Int.negSucc 46933808656, Int.negSucc 28593488133, Int.ofNat 81230720962, Int.ofNat 21240313009,
    Int.negSucc 40054485785, Int.ofNat 58586915425, Int.ofNat 8419283474, Int.negSucc 76196986617, Int.ofNat 25221504563, Int.negSucc 14759304817, Int.negSucc 71755337121, Int.ofNat 29828506413,
    Int.ofNat 33973519336, Int.negSucc 4858857409, Int.ofNat 27020559265, Int.ofNat 38784536111, Int.negSucc 1789862593, Int.negSucc 31885092263, Int.negSucc 39757771448, Int.negSucc 28200021087,
    Int.ofNat 15079374787, Int.ofNat 28950432206, Int.ofNat 16158341387, Int.ofNat 7038349421, Int.negSucc 4368317710, Int.negSucc 6088445604, Int.negSucc 3963686882, Int.negSucc 2595455578,
    Int.negSucc 820589625, Int.negSucc 389529782, Int.negSucc 73089233, Int.negSucc 27208669, Int.negSucc 2922471, Int.negSucc 881478, Int.negSucc 42390, Int.negSucc 10534
],
  [
    Int.negSucc 38283690452840, Int.ofNat 77627792334782, Int.negSucc 80642563267738, Int.ofNat 84820334441702, Int.negSucc 88999811582578, Int.ofNat 91374147877346, Int.negSucc 89936454653842, Int.ofNat 82512168657019,
    Int.negSucc 67711280476048, Int.ofNat 45340730761967, Int.negSucc 17497297283287, Int.negSucc 11646231434398, Int.ofNat 36056477585576, Int.negSucc 49985338038806, Int.ofNat 49715257908122, Int.negSucc 35996364431232,
    Int.ofNat 13945582500301, Int.ofNat 8041898741480, Int.negSucc 22172039541713, Int.ofNat 24198012460132, Int.negSucc 15714744039162, Int.ofNat 2623991740366, Int.ofNat 7845926709477, Int.negSucc 11273842963766,
    Int.ofNat 7762254915291, Int.negSucc 1161599173099, Int.negSucc 3877799629881, Int.ofNat 4930631018101, Int.negSucc 2546253669547, Int.negSucc 563615928657, Int.ofNat 2216011022774, Int.negSucc 1686277092304,
    Int.ofNat 183912090416, Int.ofNat 937252300665, Int.negSucc 919863728519, Int.ofNat 187463753553, Int.ofNat 431351754940, Int.negSucc 515522988514, Int.ofNat 119418857887, Int.ofNat 186604531132,
    Int.negSucc 260090816709, Int.ofNat 44418340559, Int.ofNat 95576479856, Int.negSucc 89717775322, Int.negSucc 5771670371, Int.ofNat 95670745878, Int.negSucc 7441843987, Int.negSucc 36343495596,
    Int.ofNat 86235266726, Int.negSucc 5487260950, Int.negSucc 69240913328, Int.ofNat 43980402539, Int.negSucc 31347377520, Int.negSucc 68349417730, Int.ofNat 24274173776, Int.ofNat 7416796162,
    Int.ofNat 5226966192, Int.ofNat 34657172417, Int.ofNat 22911628962, Int.ofNat 12946156734, Int.ofNat 2445783698, Int.negSucc 39369850380, Int.negSucc 50724459783, Int.negSucc 2452227044,
    Int.ofNat 21287098105, Int.ofNat 23580745340, Int.ofNat 17549766027, Int.negSucc 586865152, Int.negSucc 5291247711, Int.negSucc 5318792115, Int.negSucc 4056571922, Int.negSucc 1476731840,
    Int.negSucc 776020218, Int.negSucc 159600230, Int.negSucc 64733910, Int.negSucc 7465812, Int.negSucc 2435742, Int.negSucc 124267, Int.negSucc 33289, Int.ofNat 0
],
  [
    Int.ofNat 28677504261999, Int.negSucc 56482379322011, Int.ofNat 53669123570656, Int.negSucc 48724066901725, Int.ofNat 41177587630942, Int.negSucc 30816902055824, Int.ofNat 17516398997957, Int.negSucc 1907532002554,
    Int.negSucc 14820467279904, Int.ofNat 30396791107595, Int.negSucc 42168308163407, Int.ofNat 47214885982546, Int.negSucc 43821336563585, Int.ofNat 31923499462187, Int.negSucc 14245434285496, Int.negSucc 4614441130659,
    Int.ofNat 18993687749217, Int.negSucc 24835867814453, Int.ofNat 20985751383168, Int.negSucc 10326645114996, Int.negSucc 1885034625857, Int.ofNat 10151303718829, Int.negSucc 11645421770834, Int.ofNat 7189383095797,
    Int.negSucc 440114548814, Int.negSucc 4456122029197, Int.ofNat 5396305630605, Int.negSucc 2899280495238, Int.negSucc 448853455994, Int.ofNat 2423557449256, Int.negSucc 2098881952833, Int.ofNat 512585097431,
    Int.ofNat 914220177397, Int.negSucc 1168872093549, Int.ofNat 478320147724, Int.ofNat 338135790396, Int.negSucc 644752943094, Int.ofNat 320325149439, Int.ofNat 91600409354, Int.negSucc 321788743545,
    Int.ofNat 163000237238, Int.ofNat 33032394007, Int.negSucc 124446800315, Int.ofNat 58649836200, Int.ofNat 64246048662, Int.negSucc 39566430559, Int.ofNat 10163879934, Int.ofNat 80134276545,
    Int.negSucc 32452255896, Int.negSucc 22830658117, Int.ofNat 41856245076, Int.negSucc 65436118686, Int.negSucc 29409330641, Int.ofNat 18422638869, Int.negSucc 41424352658, Int.ofNat 21808535878,
    Int.ofNat 49703785638, Int.ofNat 425561515, Int.ofNat 17051243532, Int.ofNat 31512378284, Int.negSucc 25545004250, Int.negSucc 54994468102, Int.negSucc 22761326217, Int.ofNat 717454119,
    Int.ofNat 25452114510, Int.ofNat 27902773432, Int.ofNat 6136429844, Int.negSucc 1582834634, Int.negSucc 6147193641, Int.negSucc 5687138898, Int.negSucc 2461749084, Int.negSucc 1441545276,
    Int.negSucc 328020480, Int.negSucc 145218712, Int.negSucc 18065691, Int.negSucc 6376137, Int.negSucc 346112, Int.negSucc 99868, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7233465751239, Int.negSucc 15326826863391, Int.ofNat 17722101197713, Int.negSucc 21597006471351, Int.ofNat 26467992502812, Int.negSucc 31893117141312, Int.ofNat 36903778545623, Int.negSucc 40560982115918,
    Int.ofNat 41513771013897, Int.negSucc 38806903913709, Int.ofNat 31665631540316, Int.negSucc 20489761572841, Int.ofNat 6545524415650, Int.ofNat 7475221326678, Int.negSucc 18562969103859, Int.ofNat 23782561134143,
    Int.negSucc 21954829659108, Int.ofNat 13917570562534, Int.negSucc 2915226276580, Int.negSucc 6913559171832, Int.ofNat 11972490949865, Int.negSucc 11029486689219, Int.ofNat 5591398707386, Int.ofNat 973078148333,
    Int.negSucc 5236803484457, Int.ofNat 5661525539401, Int.negSucc 2921158873143, Int.negSucc 544700042765, Int.ofNat 2637129000703, Int.negSucc 2398474801778, Int.ofNat 761562118168, Int.ofNat 876831921735,
    Int.negSucc 1351735686249, Int.ofNat 729488741065, Int.ofNat 219451237799, Int.negSucc 728066123029, Int.ofNat 501176659473, Int.negSucc 19528293572, Int.negSucc 355035697880, Int.ofNat 278051377628,
    Int.negSucc 43050903539, Int.negSucc 152492895127, Int.ofNat 129900507978, Int.ofNat 22393886005, Int.negSucc 74118401310, Int.ofNat 72064686865, Int.ofNat 64739426650, Int.negSucc 70797544990,
    Int.ofNat 34641113827, Int.ofNat 39067731487, Int.negSucc 101803101104, Int.ofNat 12668598825, Int.ofNat 14433452007, Int.negSucc 81642339418, Int.ofNat 30775790490, Int.ofNat 53171451838,
    Int.negSucc 9033905033, Int.ofNat 21089339287, Int.ofNat 38530177063, Int.negSucc 8668822208, Int.negSucc 35967272590, Int.negSucc 36773804084, Int.negSucc 27674543633, Int.ofNat 18634508663,
    Int.ofNat 32977065420, Int.ofNat 14870366075, Int.ofNat 5908233810, Int.negSucc 5621902007, Int.negSucc 6942058449, Int.negSucc 3777209803, Int.negSucc 2488107887, Int.negSucc 634047867,
    Int.negSucc 307125001, Int.negSucc 41433329, Int.negSucc 15825660, Int.negSucc 916978, Int.negSucc 284809, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17578485517961, Int.ofNat 35039152251027, Int.negSucc 34755083746499, Int.ofNat 33976911816422, Int.negSucc 32540447313305, Int.ofNat 29939741119615, Int.negSucc 25944578014598, Int.ofNat 20155798535456,
    Int.negSucc 12697935178854, Int.ofNat 3806658260505, Int.ofNat 5515522476373, Int.negSucc 14074478880821, Int.ofNat 20140321152739, Int.negSucc 22396510121411, Int.ofNat 19956106940945, Int.negSucc 13336485576009,
    Int.ofNat 4153986136420, Int.ofNat 4814469339552, Int.negSucc 10874560332562, Int.ofNat 12211419323928, Int.negSucc 8919031031123, Int.ofNat 2908508776925, Int.ofNat 2930217326266, Int.negSucc 6043619572430,
    Int.ofNat 5608187229729, Int.negSucc 2523222005978, Int.negSucc 925822126127, Int.ofNat 2917391754144, Int.negSucc 2609581892477, Int.ofNat 903513546125, Int.ofNat 865520746252, Int.negSucc 1500362011515,
    Int.ofNat 950154228908, Int.ofNat 76195103199, Int.negSucc 751785585539, Int.ofNat 652812434614, Int.negSucc 156674503478, Int.negSucc 329317415761, Int.ofNat 353814155837, Int.negSucc 133647011556,
    Int.negSucc 135550534269, Int.ofNat 169991628661, Int.negSucc 22157253440, Int.negSucc 76962622709, Int.ofNat 107293467991, Int.ofNat 42278308985, Int.negSucc 84425789379, Int.ofNat 72442142887,
    Int.ofNat 29746161931, Int.negSucc 108709348672, Int.ofNat 36952096412, Int.negSucc 4360490040, Int.negSucc 85857266181, Int.ofNat 34763433076, Int.ofNat 26104276343, Int.negSucc 1857930242,
    Int.ofNat 37422896197, Int.ofNat 23298522473, Int.ofNat 489084268, Int.negSucc 2261261116, Int.negSucc 38202322635, Int.negSucc 52461583766, Int.ofNat 3468613236, Int.ofNat 27447323514,
    Int.ofNat 23100556056, Int.ofNat 16810015497, Int.negSucc 2841758910, Int.negSucc 6876643842, Int.negSucc 5278968740, Int.negSucc 3968052736, Int.negSucc 1151111258, Int.negSucc 612039849,
    Int.negSucc 90105805, Int.negSucc 37269100, Int.negSucc 2313384, Int.negSucc 773054, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3649258446210, Int.negSucc 6902157982457, Int.ofNat 5565277288330, Int.negSucc 3438599111682, Int.ofNat 408500198774, Int.ofNat 3278700106668, Int.negSucc 7560349748339, Int.ofNat 11928413305458,
    Int.negSucc 15998023185767, Int.ofNat 18950336030069, Int.negSucc 20205326203103, Int.ofNat 19026973101886, Int.negSucc 15299999878228, Int.ofNat 9221711573313, Int.negSucc 1900302390044, Int.negSucc 5204985029004,
    Int.ofNat 10270740830778, Int.negSucc 12014360870367, Int.ofNat 10026640811559, Int.negSucc 5207716023536, Int.negSucc 504380613846, Int.ofNat 4936544451482, Int.negSucc 6461267656384, Int.ofNat 4987717248044,
    Int.negSucc 1610104989985, Int.negSucc 1611289530627, Int.ofNat 3233673579174, Int.negSucc 2673928603135, Int.ofNat 852562268116, Int.ofNat 970285423196, Int.negSucc 1658940087395, Int.ofNat 1131068184243,
    Int.negSucc 33968251405, Int.negSucc 777279894596, Int.ofNat 800866930237, Int.negSucc 315316514474, Int.negSucc 273939950029, Int.ofNat 419220383275, Int.negSucc 251334622033, Int.negSucc 70535258360,
    Int.ofNat 192611464022, Int.negSucc 92586604515, Int.negSucc 36357716289, Int.ofNat 120215905197, Int.negSucc 5385375775, Int.negSucc 54278194150, Int.ofNat 95147242855, Int.negSucc 7520217861,
    Int.negSucc 78977768206, Int.ofNat 54174671659, Int.negSucc 48545168898, Int.negSucc 59110832640, Int.ofNat 44483740642, Int.negSucc 26283333346, Int.ofNat 10308855271, Int.ofNat 63468769166,
    Int.ofNat 1255494096, Int.ofNat 1307884624, Int.ofNat 28018821360, Int.negSucc 28660832770, Int.negSucc 61057357374, Int.negSucc 15142233372, Int.ofNat 8890543729, Int.ofNat 27246730204,
    Int.ofNat 28754388086, Int.ofNat 2745771664, Int.negSucc 4263441349, Int.negSucc 6597856769, Int.negSucc 5794630074, Int.negSucc 1958725101, Int.negSucc 1148092016, Int.negSucc 185853273,
    Int.negSucc 83321413, Int.negSucc 5563012, Int.negSucc 1999279, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7843992332343, Int.negSucc 15863100252949, Int.ofNat 16215536575415, Int.negSucc 16798252092195, Int.ofNat 17317919055309, Int.negSucc 17702077727713, Int.ofNat 17551336413702, Int.negSucc 16713865051551,
    Int.ofNat 14801818616346, Int.negSucc 11778312704500, Int.ofNat 7556871146712, Int.negSucc 2540351827424, Int.negSucc 2762486396907, Int.ofNat 7413355339915, Int.negSucc 10531338872911, Int.ofNat 11307257741724,
    Int.negSucc 9500578943871, Int.ofNat 5548377141436, Int.negSucc 587505764352, Int.negSucc 3794784021593, Int.ofNat 6257369503063, Int.negSucc 6052024473860, Int.ofNat 3661372913285, Int.negSucc 259597804518,
    Int.negSucc 2435097859666, Int.ofNat 3437788011248, Int.negSucc 2488524807839, Int.ofNat 566630533011, Int.ofNat 1195772161242, Int.negSucc 1794684580106, Int.ofNat 1208547951100, Int.negSucc 53183292408,
    Int.negSucc 836837931937, Int.ofNat 923132703297, Int.negSucc 437138040818, Int.negSucc 235820116527, Int.ofNat 487081217684, Int.negSucc 362810751291, Int.negSucc 5246224561, Int.ofNat 216481094809,
    Int.negSucc 175755646948, Int.ofNat 14401613014, Int.ofNat 136533322321, Int.negSucc 68162252226, Int.negSucc 8497989188, Int.ofNat 118585011582, Int.negSucc 64962200927, Int.negSucc 37666263096,
    Int.ofNat 77537956705, Int.negSucc 100445334885, Int.negSucc 28107487624, Int.ofNat 56541177565, Int.negSucc 75270587021, Int.ofNat 18564837273, Int.ofNat 79106711653, Int.negSucc 11495844672,
    Int.ofNat 5301233766, Int.ofNat 39492545752, Int.negSucc 17356528645, Int.negSucc 47434012150, Int.negSucc 29554445399, Int.negSucc 19418217780, Int.ofNat 24185901273, Int.ofNat 37334682512,
    Int.ofNat 10801759339, Int.ofNat 2012494037, Int.negSucc 7107643491, Int.negSucc 7627684986, Int.negSucc 3113843692, Int.negSucc 2023889766, Int.negSucc 363593022, Int.negSucc 176909917,
    Int.negSucc 12762462, Int.negSucc 4931555, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 5404040613559, Int.ofNat 10617807146140, Int.negSucc 10146168835286, Int.ofNat 9246466050090, Int.negSucc 7980051920938, Int.ofNat 6195060354449, Int.negSucc 3978849442958, Int.ofNat 1272777006638,
    Int.ofNat 1698902283951, Int.negSucc 4781371508376, Int.ofNat 7537047441466, Int.negSucc 9594879221914, Int.ofNat 10449978090274, Int.negSucc 9819850201458, Int.ofNat 7603620237433, Int.negSucc 4119090271196,
    Int.ofNat 65550998024, Int.ofNat 3612874926998, Int.negSucc 5904216904364, Int.ofNat 6253034017804, Int.negSucc 4583188182882, Int.ofNat 1715096030530, Int.ofNat 1300379689290, Int.negSucc 3161667450689,
    Int.ofNat 3389227996204, Int.negSucc 2021902901291, Int.ofNat 77392706798, Int.ofNat 1485916876886, Int.negSucc 1877073101895, Int.ofNat 1171078617208, Int.ofNat 11057416979, Int.negSucc 907341664330,
    Int.ofNat 999899458696, Int.negSucc 502986683075, Int.negSucc 210532150096, Int.ofNat 527762229363, Int.negSucc 438865956684, Int.ofNat 44634701509, Int.ofNat 221789586465, Int.negSucc 230454775515,
    Int.ofNat 55165765303, Int.ofNat 144787332780, Int.negSucc 111019027908, Int.ofNat 24373579053, Int.ofNat 131214798695, Int.negSucc 105949537533, Int.negSucc 3535029886, Int.ofNat 92170735430,
    Int.negSucc 131348281754, Int.negSucc 5071155161, Int.ofNat 51280190614, Int.negSucc 96706241500, Int.ofNat 28834649753, Int.ofNat 64424731925, Int.negSucc 12307114285, Int.ofNat 25391724205,
    Int.ofNat 30322921560, Int.negSucc 13989856313, Int.negSucc 17079404645, Int.negSucc 33887107490, Int.negSucc 48229487904, Int.ofNat 13259978109, Int.ofNat 37292171065, Int.ofNat 19704751277,
    Int.ofNat 12290093727, Int.negSucc 6004675249, Int.negSucc 8777116668, Int.negSucc 4602082482, Int.negSucc 3344221807, Int.negSucc 674516692, Int.negSucc 356801134, Int.negSucc 27956086,
    Int.negSucc 11613018, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2084215215035, Int.ofNat 4286600870758, Int.negSucc 4727422974485, Int.ofNat 5367793602790, Int.negSucc 6246318080396, Int.ofNat 7190002529532, Int.negSucc 8161658923828, Int.ofNat 8924667399745,
    Int.negSucc 9360148176368, Int.ofNat 9210102179387, Int.negSucc 8356195321310, Int.ofNat 6676590051108, Int.negSucc 4246866640804, Int.ofNat 1301426082083, Int.ofNat 1746320624819, Int.negSucc 4300869484702,
    Int.ofNat 5853887984618, Int.negSucc 5938278973180, Int.ofNat 4611708346332, Int.negSucc 2153417966545, Int.negSucc 537281285302, Int.ofNat 2706464046536, Int.negSucc 3516656014206, Int.ofNat 2934911717677,
    Int.negSucc 1245522320724, Int.negSucc 587333537911, Int.ofNat 1807114846563, Int.negSucc 1888343191988, Int.ofNat 1024367675435, Int.ofNat 166300874800, Int.negSucc 1006210575268, Int.ofNat 1058459165376,
    Int.negSucc 538418321645, Int.negSucc 198228579636, Int.ofNat 552088378214, Int.negSucc 501997085002, Int.ofNat 103314794836, Int.ofNat 201823840111, Int.negSucc 259928258292, Int.ofNat 104250130683,
    Int.ofNat 119705179768, Int.negSucc 128226692522, Int.ofNat 57609637984, Int.ofNat 112395816536, Int.negSucc 115512821229, Int.ofNat 33797006179, Int.ofNat 73946827628, Int.negSucc 136140888358,
    Int.ofNat 23817750603, Int.ofNat 17114293123, Int.negSucc 94220096650, Int.ofNat 51870001518, Int.ofNat 20725271450, Int.negSucc 10376421453, Int.ofNat 61168797635, Int.ofNat 11901688403,
    Int.negSucc 19657987347, Int.ofNat 15421696565, Int.negSucc 28541165155, Int.negSucc 65832995907, Int.negSucc 2443520604, Int.ofNat 24875064937, Int.ofNat 26675637216, Int.ofNat 25406934294,
    Int.negSucc 2547645202, Int.negSucc 8198597940, Int.negSucc 6274571346, Int.negSucc 5159287267, Int.negSucc 1185964788, Int.negSucc 683570606, Int.negSucc 58513968, Int.negSucc 26129291,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4017174821259, Int.negSucc 8018356340865, Int.ofNat 7921280170379, Int.negSucc 7750516063630, Int.ofNat 7424566950865, Int.negSucc 6913882274651, Int.ofNat 6132116195424, Int.negSucc 5042659880681,
    Int.ofNat 3614141394456, Int.negSucc 1867908952825, Int.negSucc 85701238629, Int.ofNat 2098908467754, Int.negSucc 3876447941888, Int.ofNat 5179100102002, Int.negSucc 5656502934055, Int.ofNat 5220846542663,
    Int.negSucc 3787728521979, Int.ofNat 1729124413628, Int.ofNat 592691542761, Int.negSucc 2446950832489, Int.ofNat 3439458147447, Int.negSucc 3181875192028, Int.ofNat 1959661021372, Int.negSucc 183444664504,
    Int.negSucc 1317999111847, Int.ofNat 2048129436518, Int.negSucc 1737166759725, Int.ofNat 711192680112, Int.ofNat 440685391797, Int.negSucc 1152238370071, Int.ofNat 1089227715078, Int.negSucc 517079608682,
    Int.negSucc 242031992580, Int.ofNat 604854839938, Int.negSucc 563726595507, Int.ofNat 155749202436, Int.ofNat 193593746453, Int.negSucc 300268591750, Int.ofNat 164753727871, Int.ofNat 80294097277,
    Int.negSucc 147087727208, Int.ofNat 110269857579, Int.ofNat 73817488393, Int.negSucc 118438326652, Int.ofNat 85675626955, Int.ofNat 29158098428, Int.negSucc 134534492191, Int.ofNat 70079415442,
    Int.negSucc 31874376441, Int.negSucc 88994133440, Int.ofNat 84212927818, Int.negSucc 29048188027, Int.negSucc 11801943424, Int.ofNat 95246843578, Int.negSucc 2750079974, Int.negSucc 23943619382,
    Int.ofNat 35618772699, Int.negSucc 20997957263, Int.negSucc 64161566938, Int.negSucc 16815796043, Int.ofNat 420149339, Int.ofNat 28658872342, Int.ofNat 38316491997, Int.ofNat 3558594738,
    Int.negSucc 4666444205, Int.negSucc 7790491135, Int.negSucc 7385689743, Int.negSucc 1974474773, Int.negSucc 1243734447, Int.negSucc 117105870, Int.negSucc 56217567, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 582481651850, Int.ofNat 1077571411552, Int.negSucc 808583416021, Int.ofNat 368240359134, Int.ofNat 247280115309, Int.negSucc 1006391527413, Int.ofNat 1894385377080, Int.negSucc 2828577729385,
    Int.ofNat 3755887141061, Int.negSucc 4522027131289, Int.ofNat 5043175520320, Int.negSucc 5124253714733, Int.ofNat 4729681073848, Int.negSucc 3737519007980, Int.ofNat 2305562888164, Int.negSucc 517522302814,
    Int.negSucc 1205793629598, Int.ofNat 2625762942588, Int.negSucc 3276704623114, Int.ofNat 3118628091730, Int.negSucc 2070234023896, Int.ofNat 597107138734, Int.ofNat 926580560067, Int.negSucc 1871216567258,
    Int.ofNat 2019756677201, Int.negSucc 1336825008620, Int.ofNat 220709105215, Int.ofNat 781822331717, Int.negSucc 1274514983227, Int.ofNat 1031703285953, Int.negSucc 391726808467, Int.negSucc 351955717760,
    Int.ofNat 673941187798, Int.negSucc 589800305890, Int.ofNat 157068427027, Int.ofNat 217029007652, Int.negSucc 346876941437, Int.ofNat 205289880657, Int.ofNat 65458532256, Int.negSucc 174862355183,
    Int.ofNat 162206003980, Int.ofNat 46403592653, Int.negSucc 134485596371, Int.ofNat 136024377006, Int.negSucc 9730173435, Int.negSucc 137858305486, Int.ofNat 117864408852, Int.negSucc 71730981426,
    Int.negSucc 89477163113, Int.ofNat 106870833381, Int.negSucc 62947018692, Int.negSucc 9558026745, Int.ofNat 106716490996, Int.negSucc 10802154639, Int.negSucc 12439471642, Int.ofNat 38627081521,
    Int.negSucc 21101366426, Int.negSucc 43825879276, Int.negSucc 23765460041, Int.negSucc 30438465060, Int.ofNat 23811364494, Int.ofNat 46495597644, Int.ofNat 11756317950, Int.ofNat 2830109809,
    Int.negSucc 8600404724, Int.negSucc 9711785600, Int.negSucc 3108141996, Int.negSucc 2148031615, Int.negSucc 224233843, Int.negSucc 115742049, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2126313502036, Int.ofNat 4289056494133, Int.negSucc 4346153757242, Int.ofNat 4455554141337, Int.negSucc 4538489464680, Int.ofNat 4611494681139, Int.negSucc 4565322150488, Int.ofNat 4413570258643,
    Int.negSucc 4026568654136, Int.ofNat 3447284220240, Int.negSucc 2562590292746, Int.ofNat 1501530299000, Int.negSucc 222264542100, Int.negSucc 1013498609941, Int.ofNat 2162648654588, Int.negSucc 2878452575288,
    Int.ofNat 3142668003258, Int.negSucc 2717207715677, Int.ofNat 1810696859278, Int.negSucc 488668494635, Int.negSucc 778952022591, Int.ofNat 1739482661592, Int.negSucc 2025004916876, Int.ofNat 1631012134368,
    Int.negSucc 713276382911, Int.negSucc 346308891632, Int.ofNat 1085869415882, Int.negSucc 1290785665213, Int.ofNat 864656968190, Int.negSucc 183769368820, Int.negSucc 486972218651, Int.ofNat 713737774865,
    Int.negSucc 564971763529, Int.ofNat 110870769698, Int.ofNat 249686568914, Int.negSucc 367575803935, Int.ofNat 214030044392, Int.ofNat 71734460671, Int.negSucc 190288635107, Int.ofNat 184846095052,
    Int.ofNat 34280803881, Int.negSucc 147068366566, Int.ofNat 163031250296, Int.negSucc 28520054605, Int.negSucc 133495533158, Int.ofNat 141401655217, Int.negSucc 97343657596, Int.negSucc 81064805767,
    Int.ofNat 106008833524, Int.negSucc 81077893295, Int.ofNat 8675394542, Int.ofNat 90015048036, Int.negSucc 19774942994, Int.ofNat 20372517120, Int.ofNat 30972397157, Int.negSucc 33317304754,
    Int.negSucc 14207486413, Int.negSucc 21200531916, Int.negSucc 58248337016, Int.ofNat 12941576845, Int.ofNat 45336769476, Int.ofNat 20425186063, Int.ofNat 14521831861, Int.negSucc 8011865078,
    Int.negSucc 11520373255, Int.negSucc 4615974929, Int.negSucc 3518426920, Int.negSucc 411025675, Int.negSucc 228177184, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1320347109965, Int.negSucc 2573415109624, Int.ofNat 2480429093745, Int.negSucc 2243516882491, Int.ofNat 1968415488380, Int.negSucc 1530014578140, Int.ofNat 1045567973091, Int.negSucc 395530820083,
    Int.negSucc 269635696053, Int.ofNat 1044446836333, Int.negSucc 1726795317862, Int.ofNat 2376146417099, Int.negSucc 2750093126043, Int.ofNat 2902908162749, Int.negSucc 2622403610632, Int.ofNat 2040083101595,
    Int.negSucc 1083830270505, Int.ofNat 31277065612, Int.ofNat 1017143740891, Int.negSucc 1723707312217, Int.ofNat 1983670165071, Int.negSucc 1667691726018, Int.ofNat 914136702361, Int.ofNat 40498100794,
    Int.negSucc 876281258749, Int.ofNat 1273644403842, Int.negSucc 1175851341585, Int.ofNat 597782915127, Int.ofNat 67783276469, Int.negSucc 626265093616, Int.ofNat 723251731601, Int.negSucc 507072175098,
    Int.ofNat 47106109134, Int.ofNat 285052989630, Int.negSucc 370177871628, Int.ofNat 213113044449, Int.ofNat 73113134861, Int.negSucc 192128983545, Int.ofNat 190499696643, Int.ofNat 17982654250,
    Int.negSucc 138107348445, Int.ofNat 173894307175, Int.negSucc 46713781833, Int.negSucc 110401025460, Int.ofNat 140693078920, Int.negSucc 123972191306, Int.negSucc 49390122229, Int.ofNat 89507467967,
    Int.negSucc 100860842560, Int.ofNat 43866586460, Int.ofNat 60027666282, Int.negSucc 36152697306, Int.ofNat 64322683021, Int.ofNat 23059886080, Int.negSucc 51827307661, Int.ofNat 12252401170,
    Int.negSucc 13330108600, Int.negSucc 73800333662, Int.negSucc 50584661, Int.ofNat 32181466701, Int.ofNat 27105605574, Int.ofNat 29319049919, Int.negSucc 5365110278, Int.negSucc 11880226568,
    Int.negSucc 6446108619, Int.negSucc 5458471850, Int.negSucc 721605456, Int.negSucc 431001348, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 711448073451, Int.negSucc 1423468140751, Int.ofNat 1546608874581, Int.negSucc 1662110871770, Int.ofNat 1883126776856, Int.negSucc 2066352184990, Int.ofNat 2313999923298, Int.negSucc 2465386229962,
    Int.ofNat 2611346632946, Int.negSucc 2578392300730, Int.ofNat 2457700228002, Int.negSucc 2087407599948, Int.ofNat 1590087534604, Int.negSucc 859759359922, Int.ofNat 86276502599, Int.ofNat 748372962185,
    Int.negSucc 1397486560896, Int.ofNat 1831279478582, Int.negSucc 1854847817010, Int.ofNat 1516313922648, Int.negSucc 827162074381, Int.negSucc 7819563319, Int.ofNat 765381893833, Int.negSucc 1242675743831,
    Int.ofNat 1251650036615, Int.negSucc 893320711694, Int.ofNat 223221260895, Int.ofNat 356797448296, Int.negSucc 755078932884, Int.ofNat 701812105769, Int.negSucc 403881394295, Int.negSucc 48033436328,
    Int.ofNat 343126161347, Int.negSucc 380459787441, Int.ofNat 204010867745, Int.ofNat 81971013220, Int.negSucc 206608304201, Int.ofNat 207248880690, Int.negSucc 1036393188, Int.negSucc 126643461787,
    Int.ofNat 192285072669, Int.negSucc 79943930946, Int.negSucc 83169890944, Int.ofNat 142161703389, Int.negSucc 160474341387, Int.negSucc 4881036718, Int.ofNat 76995676049, Int.negSucc 132485173956,
    Int.ofNat 81250605455, Int.ofNat 37173148966, Int.negSucc 55348887164, Int.ofNat 100285185701, Int.ofNat 19014818569, Int.negSucc 63254480969, Int.ofNat 27956007393, Int.negSucc 9095394597,
    Int.negSucc 72798688423, Int.negSucc 9415689133, Int.ofNat 8076136232, Int.ofNat 29260864680, Int.ofNat 44595103144, Int.negSucc 306627177, Int.negSucc 9661083401, Int.negSucc 8421451176,
    Int.negSucc 8004625071, Int.negSucc 1213915728, Int.negSucc 780461900, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1084297448261, Int.ofNat 2194361361940, Int.negSucc 2127698704559, Int.ofNat 2104717595813, Int.negSucc 1973032817885, Int.ofNat 1864140720155, Int.negSucc 1620572844680, Int.ofNat 1376167038107,
    Int.negSucc 978556124249, Int.ofNat 575683781975, Int.negSucc 38127014808, Int.negSucc 459971696413, Int.ofNat 1007696814287, Int.negSucc 1408662448296, Int.ofNat 1715072709977, Int.negSucc 1751950384664,
    Int.ofNat 1576095346401, Int.negSucc 1117329221478, Int.ofNat 490294290329, Int.ofNat 212083703812, Int.negSucc 839352025617, Int.ofNat 1203706218074, Int.negSucc 1270093620833, Int.ofNat 936334281973,
    Int.negSucc 423786296481, Int.negSucc 215073585501, Int.ofNat 626165838245, Int.negSucc 804720987547, Int.ofNat 594299296351, Int.negSucc 225861451319, Int.negSucc 191606795258, Int.ofNat 409281367104,
    Int.negSucc 374995620842, Int.ofNat 156755675317, Int.ofNat 129761453049, Int.negSucc 238024386199, Int.ofNat 224227145219, Int.ofNat 3254454640, Int.negSucc 142378397800, Int.ofNat 219464096866,
    Int.negSucc 110259087031, Int.negSucc 75000254856, Int.ofNat 162046591889, Int.negSucc 194297355086, Int.ofNat 26234868179, Int.ofNat 76051288154, Int.negSucc 164844534535, Int.ofNat 105034140729,
    Int.ofNat 27514111752, Int.negSucc 64902698532, Int.ofNat 115665452330, Int.ofNat 13475304757, Int.negSucc 56128501585, Int.ofNat 34371916238, Int.negSucc 16901012124, Int.negSucc 58215581181,
    Int.negSucc 10281584106, Int.negSucc 21862702350, Int.ofNat 25413397466, Int.ofNat 56571713749, Int.ofNat 6910952129, Int.negSucc 3800563823, Int.negSucc 10208841621, Int.negSucc 11062927221,
    Int.negSucc 1957527860, Int.negSucc 1355539089, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 19025062310, Int.ofNat 21973990268, Int.negSucc 53029173514, Int.ofNat 202253933633, Int.negSucc 320425820729, Int.ofNat 547633586031, Int.negSucc 733727083256, Int.ofNat 1003272636734,
    Int.negSucc 1204802296813, Int.ofNat 1438398241927, Int.negSucc 1556946595714, Int.ofNat 1633372650664, Int.negSucc 1544756171923, Int.ofNat 1348274916001, Int.negSucc 981958499201, Int.ofNat 509851255623,
    Int.ofNat 33362049326, Int.negSucc 570373570745, Int.ofNat 978823380335, Int.negSucc 1217449733416, Int.ofNat 1159458195791, Int.negSucc 893766887635, Int.ofNat 386677847803, Int.ofNat 115584347032,
    Int.negSucc 581269030233, Int.ofNat 753246105148, Int.negSucc 706931463633, Int.ofNat 371458060391, Int.ofNat 1259467789, Int.negSucc 334520320549, Int.ofNat 433024721875, Int.negSucc 309428058032,
    Int.ofNat 65202808116, Int.ofNat 203686529672, Int.negSucc 257142069762, Int.ofNat 206986110292, Int.ofNat 39123094609, Int.negSucc 178892963261, Int.ofNat 234325096448, Int.negSucc 111774477031,
    Int.negSucc 86830474439, Int.ofNat 186033399454, Int.negSucc 209882063208, Int.ofNat 33203762903, Int.ofNat 76105786300, Int.negSucc 179499748700, Int.ofNat 115014458469, Int.ofNat 19047264761,
    Int.negSucc 57960090989, Int.ofNat 114756156330, Int.negSucc 1581363396, Int.negSucc 30133032921, Int.ofNat 39175556876, Int.negSucc 38718896694, Int.negSucc 38444615939, Int.negSucc 1593714509,
    Int.negSucc 50092494070, Int.ofNat 16193482628, Int.ofNat 61377828848, Int.ofNat 15228311908, Int.ofNat 6308284895, Int.negSucc 11322597896, Int.negSucc 14345465348, Int.negSucc 3026980544,
    Int.negSucc 2259231816, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 725242085559, Int.negSucc 1431276698067, Int.ofNat 1464446626101, Int.negSucc 1454966823670, Int.ofNat 1485180898027, Int.negSucc 1460219607223, Int.ofNat 1450187688705, Int.negSucc 1366413025654,
    Int.ofNat 1265316065498, Int.negSucc 1074618993590, Int.ofNat 840424066854, Int.negSucc 522468957839, Int.ofNat 164269213087, Int.ofNat 225994707918, Int.negSucc 603857406614, Int.ofNat 909704833486,
    Int.negSucc 1115604118824, Int.ofNat 1137469383178, Int.negSucc 1010734213039, Int.ofNat 676345645543, Int.negSucc 278339684843, Int.negSucc 198545261689, Int.ofNat 527849836541, Int.negSucc 749149446897,
    Int.ofNat 675409150311, Int.negSucc 471799548333, Int.ofNat 92475827669, Int.ofNat 211170237259, Int.negSucc 410198077250, Int.ofNat 391089731425, Int.negSucc 189705915986, Int.negSucc 40597360750,
    Int.ofNat 260481538888, Int.negSucc 246644314071, Int.ofNat 153668521962, Int.ofNat 86576746491, Int.negSucc 206294422027, Int.ofNat 229187418610, Int.negSucc 89112931121, Int.negSucc 101734236535,
    Int.ofNat 194368399337, Int.negSucc 211648300880, Int.ofNat 31632456836, Int.ofNat 67327011652, Int.negSucc 175063339796, Int.ofNat 124764183596, Int.negSucc 1955144133, Int.negSucc 41866978176,
    Int.ofNat 113942821995, Int.negSucc 26949404400, Int.ofNat 2656075876, Int.ofNat 48655552446, Int.negSucc 67788262555, Int.negSucc 22084092299, Int.ofNat 12533084682, Int.negSucc 69826801973,
    Int.ofNat 4703015795, Int.ofNat 56505187983, Int.ofNat 22817494718, Int.ofNat 20418771184, Int.negSucc 11181127117, Int.negSucc 17331411505, Int.negSucc 4489774153, Int.negSucc 3614770906,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 339430120465, Int.ofNat 681942532286, Int.negSucc 627208246222, Int.ofNat 576061746277, Int.negSucc 466342153081, Int.ofNat 354301107389, Int.negSucc 186187716086, Int.ofNat 12061057160,
    Int.ofNat 204481507090, Int.negSucc 420086938082, Int.ofNat 643932666853, Int.negSucc 842591663399, Int.ofNat 991726621773, Int.negSucc 1079629070315, Int.ofNat 1052493225896, Int.negSucc 944861330540,
    Int.ofNat 689895443220, Int.negSucc 397082295855, Int.ofNat 1898143438, Int.ofNat 308042429432, Int.negSucc 607643500904, Int.ofNat 685700131491, Int.negSucc 673114592600, Int.ofNat 429222986117,
    Int.negSucc 158901797603, Int.negSucc 165389310161, Int.ofNat 357335364227, Int.negSucc 403427893345, Int.ofNat 292309052040, Int.negSucc 51488203900, Int.negSucc 140618145169, Int.ofNat 287638362342,
    Int.negSucc 215352574085, Int.ofNat 90189641844, Int.ofNat 134361690378, Int.negSucc 219446514886, Int.ofNat 217988116313, Int.negSucc 66055638317, Int.negSucc 115811121629, Int.ofNat 193555872131,
    Int.negSucc 216505048797, Int.ofNat 38927261403, Int.ofNat 57594150436, Int.negSucc 170925192851, Int.ofNat 143697727663, Int.negSucc 32924145646, Int.negSucc 31683089965, Int.ofNat 125984705977,
    Int.negSucc 53572449779, Int.ofNat 26287087485, Int.ofNat 61922609193, Int.negSucc 92159208522, Int.negSucc 12739946895, Int.ofNat 24271259846, Int.negSucc 78199299804, Int.negSucc 4221223544,
    Int.ofNat 42059410787, Int.ofNat 27442271392, Int.ofNat 37193194292, Int.negSucc 9223056225, Int.negSucc 19282855113, Int.negSucc 6389445870, Int.negSucc 5554404075, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 338482829121, Int.ofNat 688288731703, Int.negSucc 711613712432, Int.ofNat 753429657724, Int.negSucc 805357473202, Int.ofNat 862495354990, Int.negSucc 924694827985, Int.ofNat 968214506544,
    Int.negSucc 1007793052513, Int.ofNat 995057289090, Int.negSucc 968625371570, Int.ofNat 854308620850, Int.negSucc 726718736198, Int.ofNat 491429401096, Int.negSucc 270922143641, Int.negSucc 39687456577,
    Int.ofNat 269430017229, Int.negSucc 529297636373, Int.ofNat 625936228412, Int.negSucc 686752284612, Int.ofNat 550944256812, Int.negSucc 376473046894, Int.ofNat 85247519699, Int.ofNat 155191163397,
    Int.negSucc 350055282211, Int.ofNat 402070469099, Int.negSucc 314747448391, Int.ofNat 137793686521, Int.ofNat 96258996096, Int.negSucc 229741800035, Int.ofNat 294435573106, Int.negSucc 160440627846,
    Int.ofNat 18156511266, Int.ofNat 193070534206, Int.negSucc 237409129853, Int.ofNat 204364187544, Int.negSucc 43486261029, Int.negSucc 144896057557, Int.ofNat 206455622310, Int.negSucc 227336012617,
    Int.ofNat 47903152819, Int.ofNat 64160955877, Int.negSucc 185001924229, Int.ofNat 165284384977, Int.negSucc 55575010531, Int.negSucc 35523582380, Int.ofNat 148390972754, Int.negSucc 70194288048,
    Int.ofNat 32674042367, Int.ofNat 72026147934, Int.negSucc 102227745801, Int.negSucc 7519516052, Int.ofNat 25991171022, Int.negSucc 77562895738, Int.negSucc 5765660577, Int.ofNat 21126557968,
    Int.ofNat 27101287375, Int.ofNat 54297308827, Int.negSucc 5067970028, Int.negSucc 19340284373, Int.negSucc 8726021480, Int.negSucc 8199358396, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 414393833350, Int.negSucc 844405498800, Int.ofNat 811396351609, Int.negSucc 808739953480, Int.ofNat 750872339478, Int.negSucc 721316193553, Int.ofNat 625328235429, Int.negSucc 556692722038,
    Int.ofNat 410467453482, Int.negSucc 296332608346, Int.ofNat 101418591226, Int.ofNat 44580222282, Int.negSucc 257720375001, Int.ofNat 389280916628, Int.negSucc 554989494715, Int.ofNat 598463358764,
    Int.negSucc 637882910888, Int.ofNat 533119076694, Int.negSucc 413544008331, Int.ofNat 182148034933, Int.ofNat 19885169644, Int.negSucc 239942140091, Int.ofNat 354836010259, Int.negSucc 391230610663,
    Int.ofNat 303378689232, Int.negSucc 130488594666, Int.negSucc 58047526786, Int.ofNat 240993278051, Int.negSucc 276363526349, Int.ofNat 257955544898, Int.negSucc 59644941187, Int.negSucc 83498703027,
    Int.ofNat 260069128220, Int.negSucc 255785914504, Int.ofNat 166669881043, Int.ofNat 4517178104, Int.negSucc 196998512604, Int.ofNat 235370381399, Int.negSucc 226729309121, Int.ofNat 34420220738,
    Int.ofNat 92112537070, Int.negSucc 212729708075, Int.ofNat 175311394737, Int.negSucc 54346964570, Int.negSucc 48006684062, Int.ofNat 167005614593, Int.negSucc 73556340175, Int.ofNat 26886299053,
    Int.ofNat 72906680372, Int.negSucc 97186041615, Int.negSucc 319716162, Int.ofNat 14613262735, Int.negSucc 73985909379, Int.ofNat 2747533856, Int.negSucc 1120107430, Int.ofNat 20766377317,
    Int.ofNat 68906073674, Int.ofNat 1317480337, Int.negSucc 16702936360, Int.negSucc 11438107269, Int.negSucc 11631647957, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4600588161, Int.negSucc 23190692357, Int.ofNat 20215905896, Int.negSucc 82041475262, Int.ofNat 106135154706, Int.negSucc 194218060677, Int.ofNat 238499317742, Int.negSucc 342868945373,
    Int.ofNat 391671248974, Int.negSucc 491158840859, Int.ofNat 516852035280, Int.negSucc 578424609798, Int.ofNat 545278595232, Int.negSucc 533915470435, Int.ofNat 415582139385, Int.negSucc 318706343966,
    Int.ofNat 128200856054, Int.ofNat 15119313706, Int.negSucc 203443403444, Int.ofNat 299913173134, Int.negSucc 374700908333, Int.ofNat 335527551783, Int.negSucc 237161462413, Int.ofNat 80066624242,
    Int.ofNat 108594295927, Int.negSucc 224080274409, Int.ofNat 316676188931, Int.negSucc 231144126055, Int.ofNat 140889130656, Int.ofNat 84116263812, Int.negSucc 201697361699, Int.ofNat 300483938365,
    Int.negSucc 235560681983, Int.ofNat 86418119341, Int.ofNat 88752462057, Int.negSucc 254465711834, Int.ofNat 252596586055, Int.negSucc 198763340596, Int.negSucc 11711330784, Int.ofNat 128945263389,
    Int.negSucc 232686286043, Int.ofNat 168548056064, Int.negSucc 31899942820, Int.negSucc 58581824017, Int.ofNat 170832388317, Int.negSucc 70634747666, Int.ofNat 21535117804, Int.ofNat 65728051818,
    Int.negSucc 85680025676, Int.ofNat 12620441380, Int.negSucc 6184404278, Int.negSucc 73699520409, Int.ofNat 20395215307, Int.negSucc 19337770495, Int.ofNat 8929313927, Int.ofNat 78531501903,
    Int.ofNat 9504109701, Int.negSucc 10867624022, Int.negSucc 14392190354, Int.negSucc 15861338124, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 252001169061, Int.ofNat 472433158324, Int.negSucc 507192049147, Int.ofNat 476648820709, Int.negSucc 510845601496, Int.ofNat 473468227228, Int.negSucc 497721147106, Int.ofNat 441090046009,
    Int.negSucc 442228135956, Int.ofNat 353129643059, Int.negSucc 319556181038, Int.ofNat 192281290201, Int.negSucc 123921850803, Int.negSucc 27574913116, Int.ofNat 108110852932, Int.negSucc 241448149093,
    Int.ofNat 287482258035, Int.negSucc 341242763210, Int.ofNat 305211331189, Int.negSucc 238222189756, Int.ofNat 119949529377, Int.ofNat 35185864030, Int.negSucc 152600775877, Int.ofNat 279202627601,
    Int.negSucc 271056332662, Int.ofNat 256879740418, Int.negSucc 87594881372, Int.negSucc 37246415366, Int.ofNat 222983317960, Int.negSucc 277974225377, Int.ofNat 278834005907, Int.negSucc 151197712739,
    Int.negSucc 25444233798, Int.ofNat 181237318459, Int.negSucc 291480630042, Int.ofNat 231892471113, Int.negSucc 146164781393, Int.negSucc 73913374069, Int.ofNat 160746561735, Int.negSucc 230954607978,
    Int.ofNat 152559014034, Int.negSucc 4586987091, Int.negSucc 64398122697, Int.ofNat 163077612887, Int.negSucc 70693027997, Int.ofNat 25087676403, Int.ofNat 58681214950, Int.negSucc 79971928401,
    Int.ofNat 29217816561, Int.negSucc 27411691523, Int.negSucc 79630020789, Int.ofNat 42656329694, Int.negSucc 30112758389, Int.negSucc 6311591004, Int.ofNat 81903377306, Int.ofNat 18589913257,
    Int.negSucc 1865719414, Int.negSucc 17384555832, Int.negSucc 20795976651, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 79199263251, Int.negSucc 195594150001, Int.ofNat 143155148779, Int.negSucc 164520253714, Int.ofNat 96538682718, Int.negSucc 100827975472, Int.ofNat 17813126293, Int.negSucc 5260785110,
    Int.negSucc 87994954092, Int.ofNat 111994072026, Int.negSucc 202129834216, Int.ofNat 223472700367, Int.negSucc 286423214298, Int.ofNat 282855206874, Int.negSucc 289149674424, Int.ofNat 240250468774,
    Int.negSucc 172290433237, Int.ofNat 80123448924, Int.ofNat 42962188543, Int.negSucc 134592123242, Int.ofNat 246095291358, Int.negSucc 261416105982, Int.ofNat 280662008997, Int.negSucc 170982170623,
    Int.ofNat 81711016226, Int.ofNat 99683050616, Int.negSucc 197420256263, Int.ofNat 301263893456, Int.negSucc 267127353520, Int.ofNat 190776264082, Int.negSucc 24220516316, Int.negSucc 141206192524,
    Int.ofNat 243876130950, Int.negSucc 297087910156, Int.ofNat 175782490878, Int.negSucc 80727109347, Int.negSucc 129402989298, Int.ofNat 186068652336, Int.negSucc 213970344228, Int.ofNat 135147969713,
    Int.ofNat 16412263477, Int.negSucc 72823599664, Int.ofNat 157488657362, Int.negSucc 75439842848, Int.ofNat 34067467359, Int.ofNat 60427846434, Int.negSucc 87611964461, Int.ofNat 42751257199,
    Int.negSucc 39207906160, Int.negSucc 90175153895, Int.ofNat 63028273919, Int.negSucc 33177595316, Int.negSucc 21738998692, Int.ofNat 79537556573, Int.ofNat 27324693741, Int.ofNat 9583301747,
    Int.negSucc 20159125566, Int.negSucc 26221014039, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 101942524610, Int.negSucc 230382510865, Int.ofNat 210494622506, Int.negSucc 241539143055, Int.ofNat 227276532741, Int.negSucc 257567110142, Int.ofNat 244666208099, Int.negSucc 265318450946,
    Int.ofNat 246189943337, Int.negSucc 245382855896, Int.ofNat 210705516633, Int.negSucc 177119418452, Int.ofNat 120849222311, Int.negSucc 51222391806, Int.negSucc 20680408099, Int.ofNat 111658825273,
    Int.negSucc 173079864427, Int.ofNat 248455109657, Int.negSucc 256217686273, Int.ofNat 270683519967, Int.negSucc 190056107870, Int.ofNat 127102793706, Int.ofNat 26011355342, Int.negSucc 116711521371,
    Int.ofNat 255301976054, Int.negSucc 272585015467, Int.ofNat 289586311744, Int.negSucc 175947831115, Int.ofNat 54708457122, Int.ofNat 104083331022, Int.negSucc 239650001088, Int.ofNat 263915588538,
    Int.negSucc 271216860558, Int.ofNat 102921149339, Int.negSucc 6016532147, Int.negSucc 173551555925, Int.ofNat 209305169724, Int.negSucc 195183815538, Int.ofNat 112714830658, Int.ofNat 36943340142,
    Int.negSucc 91441845242, Int.ofNat 163823589455, Int.negSucc 77136072254, Int.ofNat 35575448958, Int.ofNat 73165118957, Int.negSucc 106392068692, Int.ofNat 46607460272, Int.negSucc 35770838655,
    Int.negSucc 100905491978, Int.ofNat 75571331567, Int.negSucc 31063823655, Int.negSucc 33954855739, Int.ofNat 73690125982, Int.ofNat 34356163874, Int.ofNat 22077691198, Int.negSucc 22440662572,
    Int.negSucc 31799953196, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 70945463988, Int.ofNat 129895234852, Int.negSucc 133169396937, Int.ofNat 112986430945, Int.negSucc 105464848546, Int.ofNat 76351061302, Int.negSucc 55195052699, Int.ofNat 16503615972,
    Int.ofNat 19907914829, Int.negSucc 66042472816, Int.ofNat 114901001955, Int.negSucc 159895127845, Int.ofNat 210518179665, Int.negSucc 236602626435, Int.ofNat 269738849769, Int.negSucc 252326389953,
    Int.ofNat 246845128084, Int.negSucc 166758698563, Int.ofNat 116184305203, Int.ofNat 18925328679, Int.negSucc 87367011033, Int.ofNat 226541950472, Int.negSucc 251901959148, Int.ofNat 315518706498,
    Int.negSucc 244114002223, Int.ofNat 182743563074, Int.negSucc 35834495385, Int.negSucc 105054740806, Int.ofNat 209686649944, Int.negSucc 303345083385, Int.ofNat 246283077825, Int.negSucc 208394666052,
    Int.ofNat 19046053589, Int.ofNat 80092157411, Int.negSucc 215404128213, Int.ofNat 225066383510, Int.negSucc 173411153851, Int.ofNat 74284365668, Int.ofNat 71742419156, Int.negSucc 117521187758,
    Int.ofNat 176674123377, Int.negSucc 65856200723, Int.ofNat 17738367139, Int.ofNat 91303800830, Int.negSucc 125847376365, Int.ofNat 38605832878, Int.negSucc 17987836587, Int.negSucc 107865746980,
    Int.ofNat 77189390515, Int.negSucc 27339686549, Int.negSucc 40435832883, Int.ofNat 67622786040, Int.ofNat 38537673628, Int.ofNat 33736227120, Int.negSucc 23978142703, Int.negSucc 37099945396,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 95585753711, Int.ofNat 190854600597, Int.negSucc 198081785942, Int.ofNat 205613239166, Int.negSucc 216990669797, Int.ofNat 231414759916, Int.negSucc 241773160287, Int.ofNat 259597709780,
    Int.negSucc 260504359599, Int.ofNat 275085500191, Int.negSucc 254750438694, Int.ofNat 256940505432, Int.negSucc 202610061414, Int.ofNat 184323201184, Int.negSucc 88909716094, Int.ofNat 50404981891,
    Int.ofNat 77022695224, Int.negSucc 118810905847, Int.ofNat 244390010771, Int.negSucc 254832438629, Int.ofNat 325033042292, Int.negSucc 269025578689, Int.ofNat 239919186788, Int.negSucc 117731658505,
    Int.negSucc 740146900, Int.ofNat 125368036847, Int.negSucc 250767431037, Int.ofNat 276178140157, Int.negSucc 306143135929, Int.ofNat 184238259805, Int.negSucc 101499029567, Int.negSucc 83266699447,
    Int.ofNat 167913295891, Int.negSucc 251776907769, Int.ofNat 216184620987, Int.negSucc 130208800036, Int.ofNat 15651748335, Int.ofNat 125193247190, Int.negSucc 138269020998, Int.ofNat 178105355144,
    Int.negSucc 38038178405, Int.negSucc 20568601718, Int.ofNat 106193681641, Int.negSucc 133845664214, Int.ofNat 21548787064, Int.ofNat 7535878879, Int.negSucc 110068432410, Int.ofNat 68585582532,
    Int.negSucc 24398934029, Int.negSucc 40298885957, Int.ofNat 64408139668, Int.ofNat 39207722875, Int.ofNat 42572876274, Int.negSucc 24589209529, Int.negSucc 41642795852, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 125586522666, Int.negSucc 225132591308, Int.ofNat 245941001223, Int.negSucc 212344202523, Int.ofNat 228147307852, Int.negSucc 182822171633, Int.ofNat 192019826882, Int.negSucc 129890933825,
    Int.ofNat 130060348904, Int.negSucc 47275479101, Int.ofNat 37324739876, Int.ofNat 65025291121, Int.negSucc 81476074024, Int.ofNat 192567917213, Int.negSucc 203786830294, Int.ofNat 299837742520,
    Int.negSucc 285929999562, Int.ofNat 333684587208, Int.negSucc 274660328747, Int.ofNat 246669257183, Int.negSucc 140368776044, Int.ofNat 39885363808, Int.ofNat 79048128434, Int.negSucc 200843942702,
    Int.ofNat 262964686508, Int.negSucc 325368495753, Int.ofNat 269019119802, Int.negSucc 225297229621, Int.ofNat 63150016504, Int.ofNat 36964745168, Int.negSucc 194705656691, Int.ofNat 230163474677,
    Int.negSucc 255917012178, Int.ofNat 168372907047, Int.negSucc 50583624080, Int.negSucc 52891050547, Int.ofNat 181019143987, Int.negSucc 140216689807, Int.ofNat 151459190318, Int.ofNat 1534611979,
    Int.negSucc 68040854017, Int.ofNat 111875223693, Int.negSucc 123530675155, Int.ofNat 50371871, Int.ofNat 32154324529, Int.negSucc 109438121002, Int.ofNat 53533687685, Int.negSucc 22059374158,
    Int.negSucc 34480854774, Int.ofNat 65737674555, Int.ofNat 36352918488, Int.ofNat 46952950160, Int.negSucc 24195045525, Int.negSucc 44974219520, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 52931293598, Int.negSucc 64787514473, Int.ofNat 116892569236, Int.negSucc 86325248752, Int.ofNat 149252204574, Int.negSucc 128006216043, Int.ofNat 199910111679, Int.negSucc 185396543439,
    Int.ofNat 261206378301, Int.negSucc 248160331869, Int.ofNat 317879354226, Int.negSucc 297322080452, Int.ofNat 345548246326, Int.negSucc 305527527491, Int.ofNat 314332976155, Int.negSucc 244476260403,
    Int.ofNat 201576411912, Int.negSucc 102370583141, Int.ofNat 13576185406, Int.ofNat 92932542607, Int.negSucc 194376508616, Int.ofNat 262350060982, Int.negSucc 323054621227, Int.ofNat 301733324136,
    Int.negSucc 281293489232, Int.ofNat 156019840016, Int.negSucc 71259473107, Int.negSucc 100564664033, Int.ofNat 166556660075, Int.negSucc 272655492693, Int.ofNat 237442735985, Int.negSucc 198656663978,
    Int.ofNat 84435432767, Int.ofNat 55173588377, Int.negSucc 111838486556, Int.ofNat 211098153436, Int.negSucc 117285019709, Int.ofNat 94309565150, Int.ofNat 44218444226, Int.negSucc 107686111732,
    Int.ofNat 106743997061, Int.negSucc 96302698254, Int.negSucc 23143665517, Int.ofNat 49222186822, Int.negSucc 108400777872, Int.ofNat 36968346754, Int.negSucc 17782775925, Int.negSucc 25283572993,
    Int.ofNat 71231885784, Int.ofNat 30601361525, Int.ofNat 45999751581, Int.negSucc 22836598794, Int.negSucc 46737914403, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 159428063127, Int.ofNat 353496366343, Int.negSucc 320073592738, Int.ofNat 354719620170, Int.negSucc 321342996991, Int.ofNat 352297809945, Int.negSucc 315517688684, Int.ofNat 336635923975,
    Int.negSucc 291113895318, Int.ofNat 294513383251, Int.negSucc 234358469420, Int.ofNat 212597930301, Int.negSucc 134447497468, Int.ofNat 84730404927, Int.ofNat 7199650384, Int.negSucc 77498106407,
    Int.ofNat 166012729331, Int.negSucc 235727998090, Int.ofNat 289503450143, Int.negSucc 327775468687, Int.ofNat 311037465119, Int.negSucc 293828120836, Int.ofNat 189787737434, Int.negSucc 124258147104,
    Int.negSucc 37692067450, Int.ofNat 101360681847, Int.negSucc 241081738437, Int.ofNat 237030755821, Int.negSucc 266968178767, Int.ofNat 178830165373, Int.negSucc 80918275665, Int.negSucc 14767684822,
    Int.ofNat 151419444488, Int.negSucc 142694204834, Int.ofNat 195110191359, Int.negSucc 71584514127, Int.ofNat 20731546970, Int.ofNat 82063908589, Int.negSucc 126244216626, Int.ofNat 90886388688,
    Int.negSucc 59814241983, Int.negSucc 47964757173, Int.ofNat 56320393859, Int.negSucc 107072757550, Int.ofNat 22924840210, Int.negSucc 8387871968, Int.negSucc 15500108029, Int.ofNat 78555524935,
    Int.ofNat 23049866355, Int.ofNat 39824887284, Int.negSucc 20667655759, Int.negSucc 46737914403, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 88553820417, Int.negSucc 146630578186, Int.ofNat 166722792393, Int.negSucc 126124547274, Int.ofNat 134615738420, Int.negSucc 83502215426, Int.ofNat 78672870654, Int.negSucc 17078481317,
    Int.negSucc 2065678603, Int.ofNat 71730224744, Int.negSucc 103505800184, Int.ofNat 173860369680, Int.negSucc 211757344322, Int.ofNat 268230539058, Int.negSucc 299991003852, Int.ofNat 321214354302,
    Int.negSucc 331430355141, Int.ofNat 295305965219, Int.negSucc 273371148984, Int.ofNat 170390395508, Int.negSucc 122110238728, Int.negSucc 28225456190, Int.ofNat 73720542608, Int.negSucc 216334720676,
    Int.ofNat 217364476114, Int.negSucc 281561634025, Int.ofNat 217317319289, Int.negSucc 165457278569, Int.ofNat 70979707280, Int.ofNat 56578557408, Int.negSucc 99022766575, Int.ofNat 199270122106,
    Int.negSucc 134235061728, Int.ofNat 134402228910, Int.negSucc 10706533871, Int.negSucc 47186096919, Int.ofNat 108024711308, Int.negSucc 119863319017, Int.ofNat 63359598654, Int.negSucc 23293739072,
    Int.negSucc 74417809702, Int.ofNat 54927515394, Int.negSucc 102281945994, Int.ofNat 13287813288, Int.ofNat 7738660492, Int.negSucc 7491437961, Int.ofNat 84296574692, Int.ofNat 14983365443,
    Int.ofNat 29506940224, Int.negSucc 17926362193, Int.negSucc 44974219520, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 268732717884, Int.negSucc 514516586453, Int.ofNat 544185114917, Int.negSucc 527790488102, Int.ofNat 561087212757, Int.negSucc 547979954945, Int.ofNat 578102867290, Int.negSucc 561912924048,
    Int.ofNat 577970691458, Int.negSucc 549691854108, Int.ofNat 537326876673, Int.negSucc 487282018755, Int.ofNat 431665410371, Int.negSucc 353995611591, Int.ofNat 246377354552, Int.negSucc 146013653962,
    Int.negSucc 6670816765, Int.ofNat 107334333365, Int.negSucc 274041862932, Int.ofNat 335365504208, Int.negSucc 462445590373, Int.ofNat 442702270147, Int.negSucc 474490519971, Int.ofNat 361043771066,
    Int.negSucc 278128467430, Int.ofNat 117340499523, Int.ofNat 31349144088, Int.negSucc 140931021600, Int.ofNat 252705618210, Int.negSucc 227361520655, Int.ofNat 224405838958, Int.negSucc 84203763656,
    Int.ofNat 116710664, Int.ofNat 122446676453, Int.negSucc 160037889129, Int.ofNat 146991783066, Int.negSucc 69130985603, Int.negSucc 44392024211, Int.ofNat 130592528704, Int.negSucc 207027814999,
    Int.ofNat 150130926805, Int.negSucc 134866083571, Int.negSucc 7519278926, Int.ofNat 63262894532, Int.negSucc 82519054780, Int.ofNat 142187862230, Int.negSucc 35864351947, Int.ofNat 48624045487,
    Int.negSucc 14892441790, Int.negSucc 41642795852, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r2_e0_M : List (List Int) := c2_HH_6_r2_e0_p0 ++ c2_HH_6_r2_e0_p1 ++ c2_HH_6_r2_e0_p2 ++ c2_HH_6_r2_e0_p3 ++ c2_HH_6_r2_e0_p4 ++ c2_HH_6_r2_e0_p5 ++ c2_HH_6_r2_e0_p6
private def c2_HH_6_r2_e0 : List (List Int) × Nat := (c2_HH_6_r2_e0_M, 247018558066662168)
private def c2_HH_6_r2 : List (List (List Int) × Nat) := [c2_HH_6_r2_e0]

private def c2_HH_6_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 206463189800202291, Int.ofNat 384862352693593579, Int.negSucc 309190450701189221, Int.ofNat 207968505280597635, Int.negSucc 108005471198564076, Int.ofNat 30999359623805071, Int.ofNat 12999322355938223, Int.negSucc 26448806078678416,
    Int.ofNat 20139832750957545, Int.negSucc 6837404588209725, Int.negSucc 3998955957544535, Int.ofNat 8447418240611340, Int.negSucc 7289815058766204, Int.ofNat 3531709178307319, Int.negSucc 2942547187117, Int.negSucc 1889778979437143,
    Int.ofNat 2158653924465001, Int.negSucc 1539535772485446, Int.ofNat 775761262115000, Int.negSucc 258578683053515, Int.ofNat 34795455722761, Int.ofNat 12901128855794, Int.negSucc 4057345751343, Int.negSucc 3640571360509,
    Int.ofNat 2046625001948, Int.ofNat 935473725953, Int.negSucc 1175263622386, Int.negSucc 13279819430, Int.ofNat 525889245770, Int.negSucc 195993770179, Int.negSucc 189104778031, Int.ofNat 164585343359,
    Int.ofNat 31614799845, Int.negSucc 103983374215, Int.ofNat 31509715001, Int.ofNat 48259970037, Int.negSucc 31657461507, Int.negSucc 1465131122, Int.ofNat 26203113571, Int.negSucc 589137846,
    Int.negSucc 4959016818, Int.ofNat 4086971703, Int.ofNat 4604376651, Int.negSucc 5381085334, Int.negSucc 10776407280, Int.ofNat 1521934178, Int.negSucc 4830694103, Int.negSucc 12923566313,
    Int.ofNat 3369245775, Int.ofNat 4704871510, Int.negSucc 3104738764, Int.ofNat 9735372426, Int.ofNat 13364700561, Int.ofNat 150464886, Int.negSucc 382978551, Int.ofNat 2565482674,
    Int.negSucc 8146038956, Int.negSucc 15634910757, Int.negSucc 4013627049, Int.ofNat 6102317085, Int.ofNat 1937901416, Int.ofNat 1862602856, Int.ofNat 10843519745, Int.ofNat 12222156572,
    Int.negSucc 1841869947, Int.negSucc 14985039349, Int.negSucc 13582002684, Int.negSucc 1474931143, Int.ofNat 9709759118, Int.ofNat 10907064915, Int.ofNat 5519103533, Int.negSucc 480682625,
    Int.negSucc 3915302048, Int.negSucc 4185776692, Int.negSucc 3116048237, Int.negSucc 1800413203, Int.negSucc 877717426, Int.negSucc 367955884, Int.negSucc 134755630, Int.negSucc 44066014
],
  [
    Int.ofNat 328628210644914802, Int.negSucc 609648546204236251, Int.ofNat 481765143243818642, Int.negSucc 312158058711685827, Int.ofNat 147311131235232990, Int.negSucc 24165027151724550, Int.negSucc 41234512570210432, Int.ofNat 54835372807037946,
    Int.negSucc 36731057530657425, Int.ofNat 9648313211255533, Int.ofNat 10332286394850248, Int.negSucc 17378152089952411, Int.ofNat 13980694155804069, Int.negSucc 6223497892128656, Int.negSucc 580200576886776, Int.ofNat 4000962101171777,
    Int.negSucc 4287313783654432, Int.ofNat 2957747565029361, Int.negSucc 1444372471476634, Int.ofNat 458078995564234, Int.negSucc 48847662416632, Int.negSucc 28744255666209, Int.ofNat 7017302826384, Int.ofNat 7659983700891,
    Int.negSucc 3826351551469, Int.negSucc 2078801701225, Int.ofNat 2258695808711, Int.ofNat 119617938741, Int.negSucc 1102535210925, Int.ofNat 348401917636, Int.ofNat 382848759551, Int.negSucc 340254004185,
    Int.negSucc 57894742914, Int.ofNat 192048820244, Int.negSucc 36563364893, Int.negSucc 78856612776, Int.ofNat 61944370873, Int.ofNat 47425178514, Int.negSucc 44268520936, Int.ofNat 12095337213,
    Int.ofNat 41923850856, Int.negSucc 23343177769, Int.negSucc 6531524843, Int.ofNat 12554966932, Int.negSucc 19564115515, Int.negSucc 14182577439, Int.negSucc 3515757522, Int.negSucc 15805567735,
    Int.negSucc 3152884664, Int.ofNat 8090723830, Int.ofNat 1397248907, Int.ofNat 15559076329, Int.ofNat 24873938773, Int.ofNat 3497317390, Int.negSucc 2087848501, Int.ofNat 5174920543,
    Int.negSucc 17288952858, Int.negSucc 30263093391, Int.negSucc 7252018782, Int.ofNat 10580416282, Int.ofNat 4665371510, Int.ofNat 4210696122, Int.ofNat 21534435564, Int.ofNat 23530260794,
    Int.negSucc 2797742268, Int.negSucc 30285591310, Int.negSucc 27890217252, Int.negSucc 1616036330, Int.ofNat 18751331857, Int.ofNat 21941481340, Int.ofNat 11179079521, Int.negSucc 1336600353,
    Int.negSucc 7625237038, Int.negSucc 8489701263, Int.negSucc 6166436640, Int.negSucc 3599632019, Int.negSucc 1744723305, Int.negSucc 729839489, Int.negSucc 268470952, Int.negSucc 86862613
],
  [
    Int.negSucc 118410167462460870, Int.ofNat 211270291496734511, Int.negSucc 143996566496832076, Int.ofNat 58844349553721406, Int.ofNat 16470146211248767, Int.negSucc 61821455696368145, Int.ofNat 71481499932291776, Int.negSucc 53651056544632922,
    Int.ofNat 24080050230352315, Int.ofNat 2147886964471605, Int.negSucc 16460169541094873, Int.ofNat 18156521365254589, Int.negSucc 11901236240844445, Int.ofNat 3702223395957726, Int.ofNat 2229250355775037, Int.negSucc 4562052582663590,
    Int.ofNat 4143125631043240, Int.negSucc 2581914606791151, Int.ofNat 1131453006574771, Int.negSucc 292263617112058, Int.negSucc 6239394868453, Int.ofNat 34822997398934, Int.negSucc 3301424267833, Int.negSucc 8754849254161,
    Int.ofNat 2900347463181, Int.ofNat 2615502330668, Int.negSucc 2108436999745, Int.negSucc 401551037956, Int.ofNat 1081171200802, Int.negSucc 240237333856, Int.negSucc 448158558420, Int.ofNat 286495649278,
    Int.ofNat 113284071067, Int.negSucc 206667568862, Int.ofNat 38128325458, Int.ofNat 105758506491, Int.negSucc 53536762324, Int.negSucc 11799098293, Int.ofNat 50500656903, Int.ofNat 4839903906,
    Int.negSucc 11923764862, Int.ofNat 5343759545, Int.ofNat 11369048624, Int.negSucc 10652952377, Int.negSucc 23081931102, Int.ofNat 3492874794, Int.negSucc 9103887762, Int.negSucc 26180624840,
    Int.ofNat 6999652125, Int.ofNat 9859707024, Int.negSucc 6111963465, Int.ofNat 19745538991, Int.ofNat 26634137607, Int.negSucc 197715817, Int.negSucc 793268756, Int.ofNat 4860491024,
    Int.negSucc 16907707217, Int.negSucc 31062645299, Int.negSucc 7368416793, Int.ofNat 12406866774, Int.ofNat 3804802636, Int.ofNat 3986302294, Int.ofNat 21976072102, Int.ofNat 24074573839,
    Int.negSucc 4515260401, Int.negSucc 30380919998, Int.negSucc 26704628193, Int.negSucc 2252853711, Int.ofNat 19748210050, Int.ofNat 21716112534, Int.ofNat 10698483234, Int.negSucc 1225306404,
    Int.negSucc 7926382065, Int.negSucc 8353483616, Int.negSucc 6164401724, Int.negSucc 3542602872, Int.negSucc 1717610242, Int.negSucc 716865260, Int.negSucc 261329543, Int.negSucc 85067289
],
  [
    Int.negSucc 114268042154521708, Int.ofNat 227277172970485388, Int.negSucc 221258104576247383, Int.ofNat 205401315003868880, Int.negSucc 175669311310711094, Int.ofNat 132661960024879545, Int.negSucc 82632168214758148, Int.ofNat 35273910179197124,
    Int.ofNat 393161556819547, Int.negSucc 19687789520117919, Int.ofNat 23597134341090945, Int.negSucc 17396491528461475, Int.ofNat 7688725786791891, Int.ofNat 398578590825060, Int.negSucc 4586252308169186, Int.ofNat 5166231780014721,
    Int.negSucc 3741855695291585, Int.ofNat 1929118987237538, Int.negSucc 642694455541556, Int.ofNat 53549604236120, Int.ofNat 76045636073991, Int.negSucc 37345285267751, Int.negSucc 3738398042983, Int.ofNat 9942616981558,
    Int.negSucc 1212155062650, Int.negSucc 3424410715537, Int.ofNat 1668484021151, Int.ofNat 849010249009, Int.negSucc 1114644309032, Int.ofNat 38445184317, Int.ofNat 505471060222, Int.negSucc 243245809051,
    Int.negSucc 154183265990, Int.ofNat 183917300167, Int.ofNat 15894746301, Int.negSucc 95952186716, Int.ofNat 42369743116, Int.ofNat 64729480986, Int.negSucc 41049345258, Int.ofNat 1275279017,
    Int.ofNat 43967371255, Int.negSucc 18808641699, Int.negSucc 9834442444, Int.ofNat 10042191915, Int.negSucc 17070510758, Int.negSucc 13699714320, Int.negSucc 6008486202, Int.negSucc 14444189997,
    Int.negSucc 1161524495, Int.ofNat 6838007850, Int.ofNat 1892884762, Int.ofNat 17210523430, Int.ofNat 23818629895, Int.ofNat 2443468281, Int.negSucc 1779525357, Int.ofNat 4566425498,
    Int.negSucc 18597777286, Int.negSucc 29968201690, Int.negSucc 5662433048, Int.ofNat 10946313479, Int.ofNat 4315343484, Int.ofNat 4843268531, Int.ofNat 22217416091, Int.ofNat 22638508076,
    Int.negSucc 4518823036, Int.negSucc 30898874678, Int.negSucc 27071045960, Int.negSucc 233067074, Int.ofNat 19480094438, Int.ofNat 21646032254, Int.ofNat 10535599685, Int.negSucc 1859625337,
    Int.negSucc 7826466455, Int.negSucc 8435360881, Int.negSucc 6039095683, Int.negSucc 3479983894, Int.negSucc 1671005641, Int.negSucc 692147787, Int.negSucc 252352748, Int.negSucc 80932078
],
  [
    Int.ofNat 263338331412993941, Int.negSucc 503719740318713329, Int.ofNat 439061994418494379, Int.negSucc 344441062238424635, Int.ofNat 236544782465681128, Int.negSucc 133216457652001282, Int.ofNat 49315522205007082, Int.ofNat 6581815995260945,
    Int.negSucc 33550150768144114, Int.ofNat 37292397625360436, Int.negSucc 27207634850594694, Int.ofNat 12804433447677671, Int.negSucc 882102662844827, Int.negSucc 5609808916474823, Int.ofNat 7007183285495829, Int.negSucc 5374558146387960,
    Int.ofNat 2912147967978125, Int.negSucc 1001228832850407, Int.ofNat 40184627177106, Int.ofNat 203700930269685, Int.negSucc 132957340534302, Int.ofNat 28366971482986, Int.ofNat 14071265798995, Int.negSucc 10328493680378,
    Int.negSucc 1467922325785, Int.ofNat 4221662219872, Int.negSucc 976816347201, Int.negSucc 1425125019342, Int.ofNat 983246493385, Int.ofNat 240448079385, Int.negSucc 590781892102, Int.ofNat 122481819455,
    Int.ofNat 247556632228, Int.negSucc 180197978980, Int.negSucc 38066605506, Int.ofNat 123260791845, Int.negSucc 19374104954, Int.negSucc 35309858448, Int.ofNat 41039960023, Int.ofNat 22778999136,
    Int.negSucc 15963080943, Int.negSucc 3871616554, Int.ofNat 17038790572, Int.negSucc 9614485570, Int.negSucc 27412394898, Int.ofNat 4303925931, Int.negSucc 7320972176, Int.negSucc 26786866690,
    Int.ofNat 7532648690, Int.ofNat 11094178543, Int.negSucc 5580081434, Int.ofNat 20455838588, Int.ofNat 26169995035, Int.negSucc 1593301187, Int.negSucc 850665313, Int.ofNat 3952850684,
    Int.negSucc 18707126451, Int.negSucc 30282437571, Int.negSucc 5386837479, Int.ofNat 12906805603, Int.ofNat 3607618257, Int.ofNat 4825525949, Int.ofNat 22765175924, Int.ofNat 22848290224,
    Int.negSucc 6991133147, Int.negSucc 31496840623, Int.negSucc 25239082868, Int.negSucc 163324461, Int.ofNat 20658938109, Int.ofNat 21361884724, Int.ofNat 9671048080, Int.negSucc 1999086065,
    Int.negSucc 8189473752, Int.negSucc 8285749156, Int.negSucc 5958872562, Int.negSucc 3369995642, Int.negSucc 1607418931, Int.negSucc 661947971, Int.negSucc 238003378, Int.negSucc 76407840
],
  [
    Int.negSucc 275878625904536745, Int.ofNat 518749822214057781, Int.negSucc 427995828257468613, Int.ofNat 301550569051683697, Int.negSucc 168082869321608932, Int.ofNat 54042558958219813, Int.ofNat 23569687603350928, Int.negSucc 60427205978211115,
    Int.ofNat 63477051149299398, Int.negSucc 46152241830307873, Int.ofNat 22558877160080672, Int.negSucc 2970690535416264, Int.negSucc 8037163756390176, Int.ofNat 10856493484163850, Int.negSucc 8599073792974717, Int.ofNat 4726311786283537,
    Int.negSucc 1548851720843133, Int.negSucc 131654682262326, Int.ofNat 574880037722643, Int.negSucc 412321767110146, Int.ofNat 149840603092778, Int.negSucc 3480927759778, Int.negSucc 25606611806094, Int.ofNat 8357850335460,
    Int.ofNat 5073478230776, Int.negSucc 4701898282320, Int.negSucc 220332564737, Int.ofNat 2029401176416, Int.negSucc 777193338606, Int.negSucc 601892338887, Int.ofNat 609653951025, Int.ofNat 13425568166,
    Int.negSucc 309051851331, Int.ofNat 124479220464, Int.ofNat 120253056099, Int.negSucc 109271257887, Int.negSucc 4889856364, Int.ofNat 91895164064, Int.negSucc 27285072484, Int.negSucc 19612066771,
    Int.ofNat 43671164338, Int.negSucc 8193125839, Int.negSucc 14814010054, Int.ofNat 3498421294, Int.negSucc 12237586847, Int.negSucc 11786739619, Int.negSucc 11203204276, Int.negSucc 12051522023,
    Int.ofNat 3138179394, Int.ofNat 4390172410, Int.ofNat 2712069358, Int.ofNat 20472809570, Int.ofNat 21594699215, Int.ofNat 323966628, Int.negSucc 1129968173, Int.ofNat 3239178391,
    Int.negSucc 21088459760, Int.negSucc 29126091288, Int.negSucc 2509956393, Int.ofNat 11546846374, Int.ofNat 3635653059, Int.ofNat 6161289688, Int.ofNat 23455800986, Int.ofNat 20654410365,
    Int.negSucc 7961706849, Int.negSucc 31880557045, Int.negSucc 25233573162, Int.ofNat 2492215402, Int.ofNat 20795605269, Int.ofNat 20944775432, Int.ofNat 9222803852, Int.negSucc 2860870204,
    Int.negSucc 8182607914, Int.negSucc 8301345376, Int.negSucc 5778550230, Int.negSucc 3246011814, Int.negSucc 1529671813, Int.negSucc 621293862, Int.negSucc 222472093, Int.negSucc 70104684
],
  [
    Int.ofNat 173008525866070036, Int.negSucc 315467853475136969, Int.ofNat 233119975733026397, Int.negSucc 123281610367333340, Int.ofNat 16114778776200657, Int.ofNat 63048455568205853, Int.negSucc 101456961725901809, Int.ofNat 100975383917845930,
    Int.negSucc 74411349138409225, Int.ofNat 38592239248587713, Int.negSucc 7606836145954286, Int.negSucc 11130426539510766, Int.ofNat 17153818299089175, Int.negSucc 14506462454004788, Int.ofNat 8443194921942696, Int.negSucc 2933556387307683,
    Int.negSucc 282594185886734, Int.ofNat 1302280161884256, Int.negSucc 1070123933849685, Int.ofNat 508011116831035, Int.negSucc 110400149565983, Int.negSucc 34621075091336, Int.ofNat 33891582883985, Int.negSucc 2767075910502,
    Int.negSucc 9199723286127, Int.ofNat 4287567913161, Int.ofNat 1813824663102, Int.negSucc 2511478025321, Int.ofNat 260401173114, Int.ofNat 1004889001946, Int.negSucc 583697827487, Int.negSucc 230874049411,
    Int.ofNat 394871546272, Int.negSucc 68670210447, Int.negSucc 156899225823, Int.ofNat 116729006641, Int.ofNat 48199010661, Int.negSucc 61208760493, Int.ofNat 14255244821, Int.ofNat 50197839746,
    Int.negSucc 15952829063, Int.negSucc 20631167338, Int.ofNat 23278374272, Int.negSucc 5812459533, Int.negSucc 33380676331, Int.ofNat 3868297088, Int.negSucc 4188451326, Int.negSucc 26400616267,
    Int.ofNat 7655721932, Int.ofNat 12687017032, Int.negSucc 3907649968, Int.ofNat 21282689871, Int.ofNat 24796993466, Int.negSucc 3575874730, Int.negSucc 868190529, Int.ofNat 2128819009,
    Int.negSucc 21518184742, Int.negSucc 28467848199, Int.negSucc 2097842489, Int.ofNat 13388595148, Int.ofNat 3344689030, Int.ofNat 6399202506, Int.ofNat 23801420334, Int.ofNat 20423277233,
    Int.negSucc 11020830537, Int.negSucc 32951697441, Int.negSucc 22527507436, Int.ofNat 3288544307, Int.ofNat 21921235921, Int.ofNat 20579076640, Int.ofNat 7942175539, Int.negSucc 3223391002,
    Int.negSucc 8548649518, Int.negSucc 8130502337, Int.negSucc 5610238801, Int.negSucc 3089999303, Int.negSucc 1434641565, Int.negSucc 577588325, Int.negSucc 202964092, Int.negSucc 63634563
],
  [
    Int.negSucc 27511277316783129, Int.ofNat 35264097583105197, Int.ofNat 16199534980563899, Int.negSucc 79403730470854749, Int.ofNat 130916739661601248, Int.negSucc 153500745424962887, Int.ofNat 142277077984552624, Int.negSucc 104970953572761534,
    Int.ofNat 56890480007915189, Int.negSucc 13678872899056297, Int.negSucc 14575167078272026, Int.ofNat 25595116492628612, Int.negSucc 23433377661918987, Int.ofNat 14889915961204314, Int.negSucc 6000112881181693, Int.ofNat 93334329451281,
    Int.ofNat 2284577306156733, Int.negSucc 2259739041789787, Int.ofNat 1313935729040333, Int.negSucc 452531493067999, Int.ofNat 19130312821703, Int.ofNat 74185845840940, Int.negSucc 33139060407139, Int.negSucc 6982644958036,
    Int.ofNat 12686258870057, Int.negSucc 2531020277108, Int.negSucc 3805901410981, Int.ofNat 2630516866640, Int.ofNat 448844664866, Int.negSucc 1378792014749, Int.ofNat 396267562033, Int.ofNat 469206030804,
    Int.negSucc 407002969064, Int.negSucc 52053874582, Int.ofNat 249756047188, Int.negSucc 76021872525, Int.negSucc 84710157596, Int.ofNat 108951168125, Int.ofNat 8284307937, Int.negSucc 45175306609,
    Int.ofNat 32407730311, Int.ofNat 9558564596, Int.negSucc 17470328441, Int.negSucc 9287503843, Int.negSucc 6118745125, Int.negSucc 6718152879, Int.negSucc 18964888673, Int.negSucc 9453203351,
    Int.ofNat 10085527212, Int.ofNat 1110639157, Int.ofNat 3529643064, Int.ofNat 25066801885, Int.ofNat 18071444553, Int.negSucc 2798270349, Int.negSucc 157004009, Int.ofNat 983502323,
    Int.negSucc 24413789847, Int.negSucc 27251971727, Int.ofNat 2057718513, Int.ofNat 12127432397, Int.ofNat 2724116032, Int.ofNat 8234788719, Int.ofNat 24937959894, Int.ofNat 17215521967,
    Int.negSucc 13053332778, Int.negSucc 32727764896, Int.negSucc 22018288261, Int.ofNat 6432255844, Int.ofNat 22398659906, Int.ofNat 19638530931, Int.ofNat 7211107021, Int.negSucc 4243007837,
    Int.negSucc 8602761037, Int.negSucc 8043097595, Int.negSucc 5377118377, Int.negSucc 2909678895, Int.negSucc 1332899854, Int.negSucc 525776349, Int.negSucc 183121211, Int.negSucc 56202761
]
]

private def c2_HH_6_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 83157876619130780, Int.ofNat 173309208073288509, Int.negSucc 189281091951336831, Int.ofNat 201909906709928467, Int.negSucc 198166277695801802, Int.ofNat 171196560766008290, Int.negSucc 123852189346134969, Int.ofNat 67252742815876840,
    Int.negSucc 15522162741606166, Int.negSucc 20292530985688644, Int.ofNat 36085066711697102, Int.negSucc 34883725607915495, Int.ofNat 24006550219295943, Int.negSucc 11161961749494025, Int.ofNat 1522225244396906, Int.ofNat 3209326133495256,
    Int.negSucc 3968860976884654, Int.ofNat 2741965618073721, Int.negSucc 1226606560472475, Int.ofNat 255598505508334, Int.ofNat 95339028288073, Int.negSucc 97844816481620, Int.ofNat 19147761917410, Int.ofNat 19144985616343,
    Int.negSucc 13858911568500, Int.negSucc 958091792137, Int.ofNat 5680049950021, Int.negSucc 2139599228255, Int.negSucc 1483230970171, Int.ofNat 1621750338991, Int.negSucc 83472468241, Int.negSucc 736116363017,
    Int.ofNat 387852037496, Int.ofNat 183475559433, Int.negSucc 264777155091, Int.ofNat 36329951111, Int.ofNat 144410853267, Int.negSucc 62744848472, Int.negSucc 39103051302, Int.ofNat 76836643932,
    Int.negSucc 2596246681, Int.negSucc 43330868831, Int.ofNat 24109097217, Int.ofNat 2497126383, Int.negSucc 37932277353, Int.negSucc 240467948, Int.negSucc 192527159, Int.negSucc 22794164868,
    Int.ofNat 6540643001, Int.ofNat 13716265945, Int.negSucc 32670353, Int.ofNat 21783945185, Int.ofNat 21643067342, Int.negSucc 5626345460, Int.negSucc 752679693, Int.negSucc 1021036881,
    Int.negSucc 24958339092, Int.negSucc 24923129547, Int.ofNat 2374438634, Int.ofNat 13359599595, Int.ofNat 3154757514, Int.ofNat 8915775728, Int.ofNat 24609039483, Int.ofNat 16274203794,
    Int.negSucc 16342035363, Int.negSucc 34092997718, Int.negSucc 18250650297, Int.ofNat 7969090463, Int.ofNat 23143223379, Int.ofNat 19111470053, Int.ofNat 5524377394, Int.negSucc 4784423366,
    Int.negSucc 8891500212, Int.negSucc 7833994023, Int.negSucc 5116131942, Int.negSucc 2716575764, Int.negSucc 1215186218, Int.negSucc 473669260, Int.negSucc 161207826, Int.negSucc 48831314
],
  [
    Int.ofNat 117667271157605164, Int.negSucc 232868474698216770, Int.ofNat 223300262367927099, Int.negSucc 201816395419436775, Int.ofNat 164947245328621105, Int.negSucc 114251085605823372, Int.ofNat 57286370531789964, Int.negSucc 5155362244944640,
    Int.negSucc 32018078910370114, Int.ofNat 49169362064398517, Int.negSucc 47834751460916635, Int.ofNat 34634241748897688, Int.negSucc 17847386954021802, Int.ofNat 4025466326719121, Int.ofNat 3818149736105906, Int.negSucc 6030323849185223,
    Int.ofNat 4825551293014640, Int.negSucc 2590222128272709, Int.ofNat 829637315621026, Int.ofNat 17179949914341, Int.negSucc 187643158255152, Int.ofNat 89822080721270, Int.ofNat 7327363927064, Int.negSucc 29855930211405,
    Int.ofNat 10919699294482, Int.ofNat 5790547107409, Int.negSucc 6889986084922, Int.ofNat 816376890809, Int.ofNat 2542344408755, Int.negSucc 1572123562125, Int.negSucc 441718198704, Int.ofNat 955812775540,
    Int.negSucc 239084464359, Int.negSucc 362778694032, Int.ofNat 314454021674, Int.ofNat 52259892904, Int.negSucc 174861859991, Int.ofNat 80928922377, Int.ofNat 70365619409, Int.negSucc 59678167826,
    Int.ofNat 223538238, Int.ofNat 30821186640, Int.negSucc 11173062189, Int.negSucc 28998551882, Int.negSucc 1776740540, Int.ofNat 3225743055, Int.negSucc 27730238386, Int.negSucc 8061760563,
    Int.ofNat 19366792234, Int.negSucc 1928714348, Int.ofNat 3981585239, Int.ofNat 30101476927, Int.ofNat 13266081270, Int.negSucc 6614448952, Int.ofNat 915233548, Int.negSucc 2473762687,
    Int.negSucc 27840272610, Int.negSucc 23694514068, Int.ofNat 7599592339, Int.ofNat 12343228883, Int.ofNat 1858209601, Int.ofNat 11068569610, Int.ofNat 26067602876, Int.ofNat 11896223507,
    Int.negSucc 19497198807, Int.negSucc 32678268731, Int.negSucc 16999404216, Int.ofNat 11289717929, Int.ofNat 23816658725, Int.ofNat 17487370400, Int.ofNat 4509586975, Int.negSucc 5845723456,
    Int.negSucc 8957780822, Int.negSucc 7609028231, Int.negSucc 4832613391, Int.negSucc 2491451466, Int.negSucc 1098545019, Int.negSucc 416909993, Int.negSucc 139736669, Int.negSucc 41406617
],
  [
    Int.negSucc 83364754076469367, Int.ofNat 160341609890251279, Int.negSucc 141018977716560206, Int.ofNat 109080414790405581, Int.negSucc 67031864230648460, Int.ofNat 20664875042740058, Int.ofNat 21696936099605552, Int.negSucc 51810606824782788,
    Int.ofNat 64690186986988285, Int.negSucc 60575890319403718, Int.ofNat 44595694543282086, Int.negSucc 24347939080353642, Int.ofNat 6750942243662477, Int.ofNat 4261341121682231, Int.negSucc 8293100699899158, Int.ofNat 7442078446806189,
    Int.negSucc 4564241613669161, Int.ofNat 1851074654024238, Int.negSucc 260671980724678, Int.negSucc 262491127865477, Int.ofNat 214728402071909, Int.negSucc 46035034351117, Int.negSucc 38493730355021, Int.ofNat 33534646490268,
    Int.negSucc 3103050687560, Int.negSucc 10932624103231, Int.ofNat 6532894077085, Int.ofNat 1310849580740, Int.negSucc 3489429198296, Int.ofNat 1123967522193, Int.ofNat 1046989841250, Int.negSucc 1050929272798,
    Int.ofNat 9034431585, Int.ofNat 523502818647, Int.negSucc 237699641016, Int.negSucc 149918750264, Int.ofNat 223261630596, Int.negSucc 3163752399, Int.negSucc 112473848437, Int.ofNat 79906859524,
    Int.ofNat 31183469275, Int.negSucc 62813700558, Int.ofNat 11207035282, Int.ofNat 14293606853, Int.negSucc 35386104914, Int.negSucc 10081180042, Int.ofNat 2686933104, Int.negSucc 13162150265,
    Int.ofNat 3861533768, Int.ofNat 12676736524, Int.ofNat 7050900819, Int.ofNat 21544860812, Int.ofNat 15697828830, Int.negSucc 7098444336, Int.negSucc 461139051, Int.negSucc 5872766004,
    Int.negSucc 28309037802, Int.negSucc 18906410125, Int.ofNat 7666298144, Int.ofNat 12263267598, Int.ofNat 3289774615, Int.ofNat 12512714616, Int.ofNat 24443679332, Int.ofNat 9810874622,
    Int.negSucc 22371846411, Int.negSucc 33963760938, Int.negSucc 12146587615, Int.ofNat 13528311143, Int.ofNat 23783653704, Int.ofNat 16677085087, Int.ofNat 2503008976, Int.negSucc 6499803821,
    Int.negSucc 9077869903, Int.negSucc 7340950343, Int.negSucc 4484992393, Int.negSucc 2272839143, Int.negSucc 969991575, Int.negSucc 362198832, Int.negSucc 118324427, Int.negSucc 34202243
],
  [
    Int.ofNat 19482673379096750, Int.negSucc 33359281293281557, Int.ofNat 17309892199119110, Int.ofNat 6691133843613196, Int.negSucc 34199282815385617, Int.ofNat 59226561169073859, Int.negSucc 75673507189904134, Int.ofNat 79406582284847765,
    Int.negSucc 69957969134725186, Int.ofNat 50833521699764662, Int.negSucc 28122729181947199, Int.ofNat 8062695290367014, Int.ofNat 5227544258692169, Int.negSucc 10794773379699928, Int.ofNat 10386460621054026, Int.negSucc 6991298668909501,
    Int.ofNat 3297167682717812, Int.negSucc 795098567562026, Int.negSucc 269075429420684, Int.ofNat 382172763275156, Int.negSucc 158924828283319, Int.negSucc 20353381372971, Int.ofNat 61234419917397, Int.negSucc 26070105899182,
    Int.negSucc 8334834835540, Int.ofNat 14305795793538, Int.negSucc 4093412950797, Int.negSucc 3922476069289, Int.ofNat 3792695984470, Int.negSucc 176819759970, Int.negSucc 1695526309648, Int.ofNat 954611503658,
    Int.ofNat 351296305593, Int.negSucc 650859495984, Int.ofNat 167160961641, Int.ofNat 271538506693, Int.negSucc 202499936977, Int.negSucc 25443266510, Int.ofNat 138181679953, Int.negSucc 36617771995,
    Int.negSucc 54704460847, Int.ofNat 42720760382, Int.ofNat 10529534825, Int.negSucc 50966054885, Int.negSucc 4557646986, Int.ofNat 17759242603, Int.negSucc 33309496507, Int.negSucc 9402352778,
    Int.ofNat 28989487393, Int.negSucc 2685075098, Int.ofNat 3973832013, Int.ofNat 33661976523, Int.ofNat 7503555095, Int.negSucc 10360377028, Int.ofNat 1486803125, Int.negSucc 7374232391,
    Int.negSucc 30081289907, Int.negSucc 17794608665, Int.ofNat 13189946597, Int.ofNat 11845106291, Int.ofNat 1598969883, Int.ofNat 14461271674, Int.ofNat 25860398370, Int.ofNat 4399406700,
    Int.negSucc 26562964777, Int.negSucc 30769656227, Int.negSucc 9858668623, Int.ofNat 16503051847, Int.ofNat 24414724475, Int.ofNat 14290687743, Int.ofNat 1222233552, Int.negSucc 7442013566,
    Int.negSucc 9095842380, Int.negSucc 6957921336, Int.negSucc 4157133516, Int.negSucc 2021354007, Int.negSucc 848826831, Int.negSucc 307097233, Int.negSucc 97850971, Int.negSucc 27749319
],
  [
    Int.ofNat 32518880798778050, Int.negSucc 67638264296169848, Int.ofNat 74598505324310667, Int.negSucc 83502474072928061, Int.ofNat 90785981457492824, Int.negSucc 92639069636544393, Int.ofNat 86303633251563194, Int.negSucc 71297449261919198,
    Int.ofNat 49909542402270155, Int.negSucc 26554222461438745, Int.ofNat 6163836688180540, Int.ofNat 7641835613731208, Int.negSucc 13724497487591532, Int.ofNat 13428550817046477, Int.negSucc 9556530695161509, Int.ofNat 4968934367599493,
    Int.negSucc 1533647560801575, Int.negSucc 183036591931246, Int.ofNat 566105427263629, Int.negSucc 332725485499045, Int.ofNat 41899627392661, Int.ofNat 81421941389135, Int.negSucc 62967766651810, Int.ofNat 7300346524649,
    Int.ofNat 19664207816260, Int.negSucc 13943050169410, Int.negSucc 438602103123, Int.ofNat 6213865420274, Int.negSucc 3194568731693, Int.negSucc 1134470630773, Int.ofNat 2100901419148, Int.negSucc 558751462338,
    Int.negSucc 740588937513, Int.ofNat 677334202999, Int.ofNat 56887004661, Int.negSucc 377405345165, Int.ofNat 188594532648, Int.ofNat 132034384918, Int.negSucc 164144081573, Int.ofNat 30648570611,
    Int.ofNat 77800902055, Int.negSucc 60005468394, Int.negSucc 20740228793, Int.ofNat 22298680937, Int.negSucc 18847687380, Int.negSucc 24667231857, Int.ofNat 577759125, Int.ofNat 4309489029,
    Int.ofNat 762949302, Int.ofNat 7892616436, Int.ofNat 17378208806, Int.ofNat 20340812768, Int.ofNat 6343855218, Int.negSucc 7458775404, Int.negSucc 164841209, Int.negSucc 12416809121,
    Int.negSucc 30395651083, Int.negSucc 10016265326, Int.ofNat 13044972835, Int.ofNat 9736298115, Int.ofNat 4109664462, Int.ofNat 17013820491, Int.ofNat 22311223521, Int.ofNat 634356676,
    Int.negSucc 28056087867, Int.negSucc 31372698320, Int.negSucc 4216093730, Int.ofNat 19279945718, Int.ofNat 23211920251, Int.ofNat 13064554792, Int.negSucc 915129257, Int.negSucc 8115412600,
    Int.negSucc 8964269623, Int.negSucc 6613969513, Int.negSucc 3743555934, Int.negSucc 1791807434, Int.negSucc 722777605, Int.negSucc 255430883, Int.negSucc 79387762, Int.negSucc 21574054
],
  [
    Int.negSucc 51292527499771863, Int.ofNat 102355715750205043, Int.negSucc 101172878706206381, Int.ofNat 97722502569053765, Int.negSucc 90372495771628322, Int.ofNat 77927951763904235, Int.negSucc 60406658337217342, Int.ofNat 39469453223552745,
    Int.negSucc 18185906730580200, Int.ofNat 107212202312454, Int.ofNat 11993177761477639, Int.negSucc 17113043938139950, Int.ofNat 16257368235148602, Int.negSucc 11825619080817340, Int.ofNat 6511300135251626, Int.negSucc 2291184498815005,
    Int.negSucc 46777711426328, Int.ofNat 746916073891263, Int.negSucc 549921854520635, Int.ofNat 151713995279833, Int.ofNat 81836701549182, Int.negSucc 107890530473746, Int.ofNat 39310820827804, Int.ofNat 16621721047113,
    Int.negSucc 25785640843343, Int.ofNat 8559329455534, Int.ofNat 5945667230858, Int.negSucc 7231657716924, Int.ofNat 1423842461781, Int.ofNat 2562959393676, Int.negSucc 2122815826682, Int.negSucc 68893677258,
    Int.ofNat 1101369788846, Int.negSucc 546332280069, Int.negSucc 259414922252, Int.ofNat 442327640955, Int.negSucc 66363429055, Int.negSucc 192500479925, Int.ofNat 152226633067, Int.ofNat 43830859972,
    Int.negSucc 110949823209, Int.ofNat 24578510065, Int.ofNat 45645508153, Int.negSucc 61907612220, Int.negSucc 19352971143, Int.ofNat 31567790183, Int.negSucc 28915943882, Int.negSucc 13567666301,
    Int.ofNat 34457935047, Int.ofNat 1401939270, Int.ofNat 4152465396, Int.ofNat 32745448767, Int.ofNat 1441794443, Int.negSucc 12731754890, Int.ofNat 549894320, Int.negSucc 13715306705,
    Int.negSucc 29298189008, Int.negSucc 9185797745, Int.ofNat 17348866292, Int.ofNat 10438706689, Int.ofNat 2791904115, Int.ofNat 17816469940, Int.ofNat 22935569030, Int.negSucc 5138498837,
    Int.negSucc 32875322449, Int.negSucc 26022828302, Int.negSucc 649595034, Int.ofNat 21188702537, Int.ofNat 23472873765, Int.ofNat 9996311474, Int.negSucc 2397722345, Int.negSucc 8753441182,
    Int.negSucc 8871113738, Int.negSucc 6078650569, Int.negSucc 3384329701, Int.negSucc 1537676582, Int.negSucc 607679447, Int.negSucc 207711591, Int.negSucc 61997664, Int.negSucc 16678390
],
  [
    Int.ofNat 40025328671564672, Int.negSucc 78414612238633404, Int.ofNat 73395630189407029, Int.negSucc 64777976615336443, Int.ofNat 52552628795767266, Int.negSucc 37297281468069214, Int.ofNat 20426591824869116, Int.negSucc 4109531179096095,
    Int.negSucc 9224504938384716, Int.ofNat 17650355928660572, Int.negSucc 20444764969190715, Int.ofNat 18356392178410963, Int.negSucc 13281170194132588, Int.ofNat 7490372004177164, Int.negSucc 2793777123350834, Int.ofNat 31395172469525,
    Int.ofNat 926655799783166, Int.negSucc 780741535420009, Int.ofNat 292540356263257, Int.ofNat 59752018622425, Int.negSucc 152803985678847, Int.ofNat 85677963604744, Int.ofNat 1130104155176, Int.negSucc 35495773649788,
    Int.ofNat 22675395244198, Int.ofNat 727712325616, Int.negSucc 10452595705083, Int.ofNat 6055595968601, Int.ofNat 1184747040527, Int.negSucc 3577803038876, Int.ofNat 1511089864837, Int.ofNat 912566773228,
    Int.negSucc 1274637362037, Int.ofNat 261329696434, Int.ofNat 549318884571, Int.negSucc 429580087638, Int.negSucc 38757438089, Int.ofNat 276933114907, Int.negSucc 120468118866, Int.negSucc 76032768227,
    Int.ofNat 102378081223, Int.negSucc 14829505888, Int.negSucc 63129060915, Int.ofNat 12562081187, Int.ofNat 13948332069, Int.negSucc 36702484032, Int.negSucc 10623455695, Int.ofNat 27395470572,
    Int.ofNat 481769969, Int.negSucc 1123147332, Int.ofNat 28714361275, Int.ofNat 18133276154, Int.negSucc 5718928767, Int.negSucc 6673855323, Int.negSucc 492897151, Int.negSucc 19719590719,
    Int.negSucc 29574839354, Int.ofNat 1215373531, Int.ofNat 17369178312, Int.ofNat 6022598352, Int.ofNat 5972420757, Int.ofNat 21564006790, Int.ofNat 17146638911, Int.negSucc 11024450579,
    Int.negSucc 31813389842, Int.negSucc 25144139794, Int.ofNat 5031507168, Int.ofNat 24137917670, Int.ofNat 20844024269, Int.ofNat 8263483377, Int.negSucc 4373404480, Int.negSucc 9327478272,
    Int.negSucc 8439512952, Int.negSucc 5654297443, Int.negSucc 2940448686, Int.negSucc 1314129324, Int.negSucc 496561148, Int.negSucc 163688821, Int.negSucc 47973251, Int.negSucc 12026659
],
  [
    Int.negSucc 15938309244239183, Int.ofNat 30252771906881964, Int.negSucc 25494515483483216, Int.ofNat 17984529881575566, Int.negSucc 8470188723099244, Int.negSucc 1873937474679042, Int.ofNat 11522761731206553, Int.negSucc 18878098026293468,
    Int.ofNat 22704567405257987, Int.negSucc 22559020249719741, Int.ofNat 18996526424931595, Int.negSucc 13407218020099390, Int.ofNat 7518940581220021, Int.negSucc 2782972663104750, Int.negSucc 70841828815233, Int.ofNat 1120325342106600,
    Int.negSucc 989883806127807, Int.ofNat 429946819148831, Int.ofNat 27253125774145, Int.negSucc 193345743383413, Int.ofNat 140222057905282, Int.negSucc 26494134648698, Int.negSucc 39489733641351, Int.ofNat 39505746712053,
    Int.negSucc 10188345332442, Int.negSucc 10757199733445, Int.ofNat 11745291931866, Int.negSucc 2617897748390, Int.negSucc 3918529731331, Int.ofNat 3707507074300, Int.negSucc 340560594693, Int.negSucc 1640072590786,
    Int.ofNat 1151111357569, Int.ofNat 203912443644, Int.negSucc 707721146538, Int.ofNat 308658757097, Int.ofNat 243759669115, Int.negSucc 299631087378, Int.ofNat 43852981722, Int.ofNat 155244904607,
    Int.negSucc 118351483974, Int.negSucc 35316065995, Int.ofNat 73106729293, Int.negSucc 43422660303, Int.negSucc 43450437173, Int.ofNat 32862320373, Int.negSucc 8587689034, Int.negSucc 16928862053,
    Int.ofNat 29569447677, Int.ofNat 11638585361, Int.ofNat 6115682253, Int.ofNat 24187742202, Int.negSucc 4146064188, Int.negSucc 12239549070, Int.negSucc 2964432195, Int.negSucc 20856272979,
    Int.negSucc 23540811965, Int.ofNat 1756684950, Int.ofNat 18328150910, Int.ofNat 8294187648, Int.ofNat 6290052579, Int.ofNat 19976730384, Int.ofNat 15772952255, Int.negSucc 15767487282,
    Int.negSucc 36343134409, Int.negSucc 17799353225, Int.ofNat 9887186369, Int.ofNat 24191288527, Int.ofNat 20363928466, Int.ofNat 4816099054, Int.negSucc 5923182217, Int.negSucc 9494506830,
    Int.negSucc 8184825968, Int.negSucc 5006440824, Int.negSucc 2571298981, Int.negSucc 1082313143, Int.negSucc 396840806, Int.negSucc 127025083, Int.negSucc 34856652, Int.negSucc 8815915
]
]

private def c2_HH_6_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 4199316794607265, Int.ofNat 9286626686221945, Int.negSucc 11790537684337084, Int.ofNat 15436732755083962, Int.negSucc 19471288449161752, Int.ofNat 22954353099957426, Int.negSucc 24940464088418157, Int.ofNat 24730110479681992,
    Int.negSucc 22117006970970866, Int.ofNat 17517473260059407, Int.negSucc 11887382940576601, Int.ofNat 6421962494585900, Int.negSucc 2148603919631101, Int.negSucc 406152001258600, Int.ofNat 1323084074371903, Int.negSucc 1136050910869358,
    Int.ofNat 519522296366629, Int.ofNat 8621257244330, Int.negSucc 231649335029537, Int.ofNat 195234203014663, Int.negSucc 60856190808666, Int.negSucc 37349170168105, Int.ofNat 56327909418109, Int.negSucc 25818451614736,
    Int.negSucc 6809476327023, Int.ofNat 16855214070127, Int.negSucc 8579477363027, Int.negSucc 2237263663570, Int.ofNat 5668986735992, Int.negSucc 2602007171146, Int.negSucc 1177380936617, Int.ofNat 2085432696008,
    Int.negSucc 666951475991, Int.negSucc 671638932122, Int.ofNat 782746103631, Int.negSucc 79376893613, Int.negSucc 364101810665, Int.ofNat 268908429160, Int.ofNat 58680779610, Int.negSucc 179710167989,
    Int.ofNat 53446414006, Int.ofNat 67302596134, Int.negSucc 85200160077, Int.negSucc 25990511535, Int.ofNat 51230351348, Int.negSucc 32699886904, Int.negSucc 30155743347, Int.ofNat 46817988049,
    Int.ofNat 7168947461, Int.negSucc 11527886480, Int.ofNat 35773544714, Int.ofNat 14694498138, Int.negSucc 17541250318, Int.negSucc 5527485240, Int.negSucc 2672314019, Int.negSucc 25438393990,
    Int.negSucc 24011468859, Int.ofNat 12732112514, Int.ofNat 19270824139, Int.ofNat 2391398384, Int.ofNat 8956922184, Int.ofNat 24272455048, Int.ofNat 8251877808, Int.negSucc 23734156745,
    Int.negSucc 31721606241, Int.negSucc 14618864199, Int.ofNat 14381347205, Int.ofNat 26705340573, Int.ofNat 16359283137, Int.ofNat 2597024135, Int.negSucc 7385833118, Int.negSucc 9840577556,
    Int.negSucc 7465239516, Int.negSucc 4516859691, Int.negSucc 2142557400, Int.negSucc 882001179, Int.negSucc 309500637, Int.negSucc 93422222, Int.negSucc 25589201, Int.negSucc 5768074
],
  [
    Int.ofNat 12808369103366907, Int.negSucc 25761394565124706, Int.ofNat 26089859798443254, Int.negSucc 26307575607726093, Int.ofNat 25998979240650866, Int.negSucc 24740507944121222, Int.ofNat 22244755599946435, Int.negSucc 18497161051739554,
    Int.ofNat 13828601455150165, Int.negSucc 8871578159770464, Int.ofNat 4389299216481010, Int.negSucc 1029784559536921, Int.negSucc 891834979234092, Int.ofNat 1479839200604669, Int.negSucc 1170710840139684, Int.ofNat 519295564881104,
    Int.ofNat 29382668321475, Int.negSucc 272945425698303, Int.ofNat 242905272769398, Int.negSucc 92772743481403, Int.negSucc 32625478055950, Int.ofNat 71588457324262, Int.negSucc 43777513701656, Int.ofNat 997288966456,
    Int.ofNat 20203654005684, Int.negSucc 15805465314425, Int.ofNat 1771331525113, Int.ofNat 6524235454098, Int.negSucc 5461518430763, Int.ofNat 445618705831, Int.ofNat 2508588954443, Int.negSucc 1859367282523,
    Int.negSucc 114525378357, Int.ofNat 1095099369052, Int.negSucc 601886511392, Int.negSucc 217992526181, Int.ofNat 497014949038, Int.negSucc 172995309437, Int.negSucc 168407818432, Int.ofNat 198413413728,
    Int.negSucc 31135731715, Int.negSucc 109559796644, Int.ofNat 54714134390, Int.ofNat 11118731575, Int.negSucc 59052221265, Int.ofNat 8960053559, Int.ofNat 25177801231, Int.negSucc 11485003834,
    Int.ofNat 10550278452, Int.ofNat 25266292618, Int.ofNat 11485873500, Int.ofNat 7037971869, Int.negSucc 8742123314, Int.negSucc 8304508492, Int.negSucc 9287229836, Int.negSucc 26970832418,
    Int.negSucc 11863467788, Int.ofNat 13432304937, Int.ofNat 14973624006, Int.ofNat 6097087449, Int.ofNat 12231110511, Int.ofNat 19248197553, Int.ofNat 3433335167, Int.negSucc 25425629404,
    Int.negSucc 34458139103, Int.negSucc 6309633443, Int.ofNat 20088565510, Int.ofNat 24314899955, Int.ofNat 14832580892, Int.negSucc 701304397, Int.negSucc 8793435167, Int.negSucc 9446378269,
    Int.negSucc 7029430963, Int.negSucc 3827783045, Int.negSucc 1791752668, Int.negSucc 693049563, Int.negSucc 231534539, Int.negSucc 68794635, Int.negSucc 16919561, Int.negSucc 3986497
],
  [
    Int.negSucc 11592506156734579, Int.ofNat 22938420382160198, Int.negSucc 22164746833210909, Int.ofNat 20779801073507954, Int.negSucc 18697575633414453, Int.ofNat 15898191545094444, Int.negSucc 12493023830701620, Int.ofNat 8757899527324718,
    Int.negSucc 5107174300724937, Int.ofNat 2000800076762261, Int.ofNat 191806600084098, Int.negSucc 1317173712221056, Int.ofNat 1491464161229775, Int.negSucc 1049305833141525, Int.ofNat 405933865183100, Int.ofNat 101529298504255,
    Int.negSucc 317885134877903, Int.ofNat 274797761451470, Int.negSucc 111618011665946, Int.negSucc 31531236442253, Int.ofNat 85478895990588, Int.negSucc 61287721103974, Int.ofNat 10721132562961, Int.ofNat 21585668415866,
    Int.negSucc 23132500322771, Int.ofNat 7570206843494, Int.ofNat 5838615652492, Int.negSucc 8285483448300, Int.ofNat 3108894932480, Int.ofNat 2065619743687, Int.negSucc 3065802145190, Int.ofNat 1028610739970,
    Int.ofNat 968195425760, Int.negSucc 1169705757539, Int.ofNat 243037246821, Int.ofNat 520917463188, Int.negSucc 449739597727, Int.negSucc 10048185545, Int.ofNat 269785739232, Int.negSucc 161535546934,
    Int.negSucc 79727496373, Int.ofNat 128512155531, Int.negSucc 48407162963, Int.negSucc 80562990168, Int.ofNat 63661752830, Int.negSucc 2234309323, Int.negSucc 45991731630, Int.ofNat 47684235194,
    Int.ofNat 21736767066, Int.negSucc 16055396397, Int.ofNat 31707873384, Int.ofNat 9024153408, Int.negSucc 24089314216, Int.negSucc 5439466815, Int.negSucc 8102432339, Int.negSucc 25986736473,
    Int.negSucc 12477847500, Int.ofNat 20921440724, Int.ofNat 17674581617, Int.ofNat 1129621088, Int.ofNat 12431461449, Int.ofNat 22231551455, Int.negSucc 3992828686, Int.negSucc 34419646331,
    Int.negSucc 26093830992, Int.negSucc 364199601, Int.ofNat 21923978258, Int.ofNat 25612495053, Int.ofNat 9950683286, Int.negSucc 3210862744, Int.negSucc 9429513811, Int.negSucc 9458269783,
    Int.negSucc 6106877826, Int.negSucc 3310333347, Int.negSucc 1422805329, Int.negSucc 530201055, Int.negSucc 171316469, Int.negSucc 46175513, Int.negSucc 11713999, Int.negSucc 2287008
],
  [
    Int.ofNat 6375799010267962, Int.negSucc 12458198668805194, Int.ofNat 11587737174309665, Int.negSucc 10176589302331934, Int.ofNat 8305891819358880, Int.negSucc 6120565189203650, Int.ofNat 3835315665643550, Int.negSucc 1714567991837047,
    Int.ofNat 21823373756582, Int.ofNat 1050850723156150, Int.negSucc 1447170762874327, Int.ofNat 1272564968208779, Int.negSucc 761613904696922, Int.ofNat 193216924843266, Int.ofNat 210522892598603, Int.negSucc 355022302211211,
    Int.ofNat 280305408736419, Int.negSucc 107625635070504, Int.negSucc 40319830844768, Int.ofNat 99063708200176, Int.negSucc 75740264639308, Int.ofNat 19392242762216, Int.ofNat 22062704387676, Int.negSucc 29864237216818,
    Int.ofNat 14229268069384, Int.ofNat 3700903665843, Int.negSucc 10492257769165, Int.ofNat 6365407350892, Int.ofNat 649040968301, Int.negSucc 3870198771499, Int.ofNat 2510911933539, Int.ofNat 316039335553,
    Int.negSucc 1577689374718, Int.ofNat 939354572397, Int.ofNat 264656782773, Int.negSucc 692010788113, Int.ofNat 322419628932, Int.ofNat 187696903179, Int.negSucc 298873838467, Int.ofNat 66279867313,
    Int.ofNat 116621553187, Int.negSucc 122752668420, Int.negSucc 30687703600, Int.ofNat 72878366245, Int.negSucc 38444848025, Int.negSucc 37855209461, Int.ofNat 54520994461, Int.ofNat 10048772653,
    Int.negSucc 16997379839, Int.ofNat 33965650306, Int.ofNat 19248711118, Int.negSucc 14424909154, Int.negSucc 12199606918, Int.negSucc 2825941043, Int.negSucc 16617469040, Int.negSucc 28683448031,
    Int.ofNat 4061938790, Int.ofNat 22827005181, Int.ofNat 8062831134, Int.ofNat 4926669846, Int.ofNat 18945811891, Int.ofNat 13865725440, Int.negSucc 13211538809, Int.negSucc 31028753026,
    Int.negSucc 25196704614, Int.ofNat 6898558104, Int.ofNat 27448203136, Int.ofNat 20757172962, Int.ofNat 7301429745, Int.negSucc 5708490007, Int.negSucc 10444353269, Int.negSucc 8542007859,
    Int.negSucc 5516843820, Int.negSucc 2667182949, Int.negSucc 1119906777, Int.negSucc 394959308, Int.negSucc 117290232, Int.negSucc 32063597, Int.negSucc 6809996, Int.negSucc 1480599
],
  [
    Int.negSucc 1939303684228976, Int.ofNat 3702520725705753, Int.negSucc 3194794667888794, Int.ofNat 2417149200621805, Int.negSucc 1471208142238463, Int.ofNat 491420304539187, Int.ofNat 372246044475720, Int.negSucc 983322650882896,
    Int.ofNat 1254314235706419, Int.negSucc 1176874074927082, Int.ofNat 831149628273051, Int.negSucc 364494539691796, Int.negSucc 58190823553913, Int.ofNat 313371897475036, Int.negSucc 361056103491707, Int.ofNat 248562320377854,
    Int.negSucc 75464299485548, Int.negSucc 61461070177531, Int.ofNat 111951197571570, Int.negSucc 84302490530658, Int.ofNat 23629205173523, Int.ofNat 23535988804264, Int.negSucc 35859175423799, Int.ofNat 20613260450302,
    Int.ofNat 885217735318, Int.negSucc 12013023944434, Int.ofNat 9784641052174, Int.negSucc 1592554511423, Int.negSucc 4028213330301, Int.ofNat 4045836151513, Int.negSucc 864938155023, Int.negSucc 1572410957429,
    Int.ofNat 1653075805845, Int.negSucc 270953866705, Int.negSucc 737821119633, Int.ofNat 691451455573, Int.negSucc 37151561027, Int.negSucc 375981982478, Int.ofNat 268577394507, Int.ofNat 31320636091,
    Int.negSucc 198730775594, Int.ofNat 82833332971, Int.ofNat 45526656370, Int.negSucc 101624283443, Int.ofNat 22984290049, Int.ofNat 44474456228, Int.negSucc 36058948791, Int.ofNat 20214650021,
    Int.ofNat 36675338192, Int.negSucc 6501067830, Int.ofNat 13115858916, Int.negSucc 444701840, Int.negSucc 20899180259, Int.negSucc 7457284275, Int.negSucc 16817632467, Int.negSucc 18106737244,
    Int.ofNat 4233318718, Int.ofNat 21923392092, Int.ofNat 12611794480, Int.ofNat 4478455171, Int.ofNat 14675325538, Int.ofNat 12493368711, Int.negSucc 17363437479, Int.negSucc 38585099777,
    Int.negSucc 14457002715, Int.ofNat 15184545961, Int.ofNat 25454887696, Int.ofNat 20118259623, Int.ofNat 2491976462, Int.negSucc 8122213525, Int.negSucc 10105399663, Int.negSucc 8179048633,
    Int.negSucc 4535973057, Int.negSucc 2175481754, Int.negSucc 841857683, Int.negSucc 277256089, Int.negSucc 81793035, Int.negSucc 18973477, Int.negSucc 4416327, Int.negSucc 703236
],
  [
    Int.negSucc 65866049922943, Int.ofNat 188272467528893, Int.negSucc 344131706134565, Int.ofNat 560096120401820, Int.negSucc 778443867173570, Int.ofNat 934639482175987, Int.negSucc 973562961411276, Int.ofNat 866735723781893,
    Int.negSucc 625545542056067, Int.ofNat 303152517572483, Int.ofNat 18568874025553, Int.negSucc 256125662608936, Int.ofNat 355285280080453, Int.negSucc 312669154032849, Int.ofNat 175419489414738, Int.negSucc 18487779110809,
    Int.negSucc 90699876226585, Int.ofNat 120660909837211, Int.negSucc 83848020556919, Int.ofNat 20659717622228, Int.ofNat 27635510585262, Int.negSucc 41088731434501, Int.ofNat 25552378962808, Int.negSucc 1473116094202,
    Int.negSucc 13162593172102, Int.ofNat 12960151436175, Int.negSucc 4177093767919, Int.negSucc 3643320280709, Int.ofNat 5434909721032, Int.negSucc 2404123591218, Int.negSucc 1110982168655, Int.ofNat 2248785859715,
    Int.negSucc 1057873718292, Int.negSucc 475961094200, Int.ofNat 976277951542, Int.negSucc 412436438738, Int.negSucc 272984067651, Int.ofNat 424901663707, Int.negSucc 130090537311, Int.negSucc 186436688079,
    Int.ofNat 177604357190, Int.negSucc 16638737344, Int.negSucc 133008459141, Int.ofNat 79683420162, Int.ofNat 26661459536, Int.negSucc 74931149478, Int.ofNat 52258119182, Int.ofNat 42626640576,
    Int.negSucc 34655248405, Int.ofNat 27629292605, Int.ofNat 22963797895, Int.negSucc 30061652872, Int.negSucc 14206717897, Int.negSucc 691312538, Int.negSucc 20662891841, Int.negSucc 21758005154,
    Int.ofNat 18919002463, Int.ofNat 26175300361, Int.ofNat 1254071523, Int.ofNat 5632544336, Int.ofNat 22188884219, Int.ofNat 3085115790, Int.negSucc 30175582446, Int.negSucc 29318821079,
    Int.negSucc 8523311627, Int.ofNat 18823013129, Int.ofNat 29266733915, Int.ofNat 13641512019, Int.negSucc 966802689, Int.negSucc 9260457964, Int.negSucc 10514136827, Int.negSucc 6924706068,
    Int.negSucc 3868002021, Int.negSucc 1655167561, Int.negSucc 609465713, Int.negSucc 194458200, Int.negSucc 49497118, Int.negSucc 12336346, Int.negSucc 2131142, Int.negSucc 423285
],
  [
    Int.ofNat 312723152078942, Int.negSucc 624300438165287, Int.ofNat 616104905860141, Int.negSucc 588444073945887, Int.ofNat 525903777659472, Int.negSucc 417182471972458, Int.ofNat 262124865248935, Int.negSucc 76672243759280,
    Int.negSucc 107855297661750, Int.ofNat 251978532052325, Int.negSucc 321480888078906, Int.ofNat 301495395534596, Int.negSucc 205464550427646, Int.ofNat 72220459930859, Int.ofNat 48376462794902, Int.negSucc 116530987255355,
    Int.ofNat 118717656496462, Int.negSucc 71416128684193, Int.ofNat 9145319759330, Int.ofNat 34865701603346, Int.negSucc 45223308645272, Int.ofNat 28011814094166, Int.negSucc 2257409146145, Int.negSucc 14455509235132,
    Int.ofNat 15678432400484, Int.negSucc 6601470518273, Int.negSucc 2964655970005, Int.ofNat 6528019175361, Int.negSucc 4014376734296, Int.negSucc 313597416452, Int.ofNat 2610866375526, Int.negSucc 1924168734348,
    Int.ofNat 32736766218, Int.ofNat 1123885895414, Int.negSucc 870523360652, Int.ofNat 6990168805, Int.ofNat 506591105857, Int.negSucc 371227072124, Int.negSucc 50487327347, Int.ofNat 229945715768,
    Int.negSucc 141856175675, Int.negSucc 76758421322, Int.ofNat 114856763180, Int.negSucc 36698331527, Int.negSucc 56341210202, Int.ofNat 69134951227, Int.ofNat 12406862645, Int.negSucc 23642848417,
    Int.ofNat 36884450621, Int.ofNat 16569757470, Int.negSucc 13681824795, Int.negSucc 13514567765, Int.negSucc 9028445797, Int.negSucc 10808637662, Int.negSucc 25101966037, Int.negSucc 1927275627,
    Int.ofNat 21788847523, Int.ofNat 14549878646, Int.ofNat 5913753504, Int.ofNat 12243308976, Int.ofNat 13036252031, Int.negSucc 5590853836, Int.negSucc 27550644043, Int.negSucc 31857377461,
    Int.ofNat 1381223385, Int.ofNat 27717120473, Int.ofNat 23329501390, Int.ofNat 10794620285, Int.negSucc 4539972418, Int.negSucc 11083165820, Int.negSucc 9316949324, Int.negSucc 6246574773,
    Int.negSucc 2990403496, Int.negSucc 1243990418, Int.negSucc 430651536, Int.negSucc 120950031, Int.negSucc 32296010, Int.negSucc 6074638, Int.negSucc 1284644, Int.negSucc 149124
],
  [
    Int.negSucc 30770604124318, Int.ofNat 52249344778223, Int.negSucc 24446562631111, Int.negSucc 21266994828975, Int.ofNat 81915233146543, Int.negSucc 150617115351657, Int.ofNat 215501564652374, Int.negSucc 261228306176237,
    Int.ofNat 272536956246943, Int.negSucc 240266784736053, Int.ofNat 166531816023897, Int.negSucc 67324335373786, Int.negSucc 31123771992833, Int.ofNat 100869013573201, Int.negSucc 123845633074881, Int.ofNat 99636204676360,
    Int.negSucc 46093361827525, Int.negSucc 9567951159697, Int.ofNat 43649982383862, Int.negSucc 46972044536105, Int.ofNat 26857604711772, Int.negSucc 490601675315, Int.negSucc 16432847758840, Int.ofNat 17866301977070,
    Int.negSucc 8401297791632, Int.negSucc 2414643767488, Int.ofNat 7414850508717, Int.negSucc 5538097960074, Int.ofNat 686314274246, Int.ofNat 2695404933029, Int.negSucc 2719618408969, Int.ofNat 722001313834,
    Int.ofNat 1050287740279, Int.negSucc 1267526599391, Int.ofNat 390800527774, Int.ofNat 463121772197, Int.negSucc 593177692660, Int.ofNat 151094500464, Int.ofNat 231084897326, Int.negSucc 281153706770,
    Int.ofNat 29273853811, Int.ofNat 135444267364, Int.negSucc 134533203679, Int.negSucc 2548462317, Int.ofNat 91029553209, Int.negSucc 53077447402, Int.ofNat 8515490555, Int.ofNat 61478121392,
    Int.negSucc 21844715501, Int.ofNat 4341254885, Int.ofNat 12846313807, Int.negSucc 29469877121, Int.negSucc 13584313916, Int.negSucc 6751552442, Int.negSucc 16398234670, Int.negSucc 3935164990,
    Int.ofNat 25249913990, Int.ofNat 20944852733, Int.negSucc 46270654, Int.ofNat 7740804430, Int.ofNat 16142385799, Int.negSucc 11302595154, Int.negSucc 40185291702, Int.negSucc 18610378836,
    Int.ofNat 12092370657, Int.ofNat 25684458695, Int.ofNat 23924733456, Int.ofNat 4373082257, Int.negSucc 8070566751, Int.negSucc 10659174532, Int.negSucc 9046063852, Int.negSucc 4935584855,
    Int.negSucc 2351763105, Int.negSucc 887412031, Int.negSucc 276832454, Int.negSucc 79276939, Int.negSucc 16302417, Int.negSucc 3669198, Int.negSucc 460927, Int.negSucc 82737
]
]

private def c2_HH_6_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 102218331392016, Int.ofNat 205824815153374, Int.negSucc 209284488625987, Int.ofNat 212405510101470, Int.negSucc 211432635436234, Int.ofNat 201417084658921, Int.negSucc 177598625366915, Int.ofNat 136901211505313,
    Int.negSucc 80344945138742, Int.ofNat 14257749459375, Int.ofNat 49603461704960, Int.negSucc 97068751857379, Int.ofNat 116100062233073, Int.negSucc 102445660621007, Int.ofNat 62401027824902, Int.negSucc 11773665864572,
    Int.negSucc 30481839782033, Int.ofNat 50155155229983, Int.negSucc 44229339014532, Int.ofNat 21194397412899, Int.ofNat 4135746776527, Int.negSucc 19095218989449, Int.ofNat 19216540200138, Int.negSucc 9037976363264,
    Int.negSucc 2491524847293, Int.ofNat 8296632822515, Int.negSucc 6835200902631, Int.ofNat 1625426274080, Int.ofNat 2660294462718, Int.negSucc 3434239012800, Int.ofNat 1513379797957, Int.ofNat 774777933677,
    Int.negSucc 1567284776491, Int.ofNat 861022438048, Int.ofNat 246740847213, Int.negSucc 717027284807, Int.ofNat 398139825834, Int.ofNat 121057254967, Int.negSucc 352434562719, Int.ofNat 151272712427,
    Int.ofNat 95413440212, Int.negSucc 193241369051, Int.ofNat 57558564225, Int.ofNat 87820730587, Int.negSucc 97759228969, Int.ofNat 35356183064, Int.ofNat 73562531675, Int.negSucc 47060618549,
    Int.ofNat 13098499540, Int.ofNat 35178058858, Int.negSucc 32429100669, Int.negSucc 24628188739, Int.ofNat 1927310307, Int.negSucc 12391379327, Int.negSucc 24661032438, Int.ofNat 16327386985,
    Int.ofNat 32299733587, Int.ofNat 3280582312, Int.ofNat 915214262, Int.ofNat 19255391660, Int.ofNat 5223433632, Int.negSucc 27337390065, Int.negSucc 29266480020, Int.negSucc 13006563948,
    Int.ofNat 16923987310, Int.ofNat 32315529450, Int.ofNat 15537478539, Int.negSucc 133161219, Int.negSucc 9498085874, Int.negSucc 11477615128, Int.negSucc 7371671381, Int.negSucc 4101601898,
    Int.negSucc 1698164367, Int.negSucc 593209964, Int.negSucc 182486278, Int.negSucc 41222134, Int.negSucc 9872698, Int.negSucc 1346534, Int.negSucc 256001, Int.negSucc 16359
],
  [
    Int.ofNat 42865829917594, Int.negSucc 82989351003720, Int.ofNat 74521783027042, Int.negSucc 60031299925591, Int.ofNat 39148324351565, Int.negSucc 12266763010782, Int.negSucc 19165449228603, Int.ofNat 51786898671286,
    Int.negSucc 80590031209110, Int.ofNat 99298118544180, Int.negSucc 102395398454870, Int.ofNat 87057273548621, Int.negSucc 55535804841635, Int.ofNat 15353841508965, Int.ofNat 22106807122288, Int.negSucc 45889231563194,
    Int.ofNat 49714203136634, Int.negSucc 35217700259870, Int.ofNat 11085252285053, Int.ofNat 10893724706472, Int.negSucc 21733884066093, Int.ofNat 19217854324339, Int.negSucc 8121208650256, Int.negSucc 3464601629894,
    Int.ofNat 9234677092154, Int.negSucc 7738212659307, Int.ofNat 2227850981815, Int.ofNat 2674109273627, Int.negSucc 4036734370044, Int.ofNat 2243515989729, Int.ofNat 438219636588, Int.negSucc 1785935001859,
    Int.ofNat 1349887361685, Int.negSucc 70059447555, Int.negSucc 766963059398, Int.ofNat 676780757695, Int.negSucc 93406592742, Int.negSucc 358232603225, Int.ofNat 302661761049, Int.negSucc 29240777379,
    Int.negSucc 194188177225, Int.ofNat 140948503766, Int.ofNat 17781958083, Int.negSucc 101964365789, Int.ofNat 77373677433, Int.ofNat 35539868266, Int.negSucc 42644472536, Int.ofNat 38523012021,
    Int.ofNat 18586149580, Int.negSucc 21919849776, Int.negSucc 13186432199, Int.negSucc 12916325471, Int.negSucc 9045389669, Int.negSucc 18878524461, Int.negSucc 2396026015, Int.ofNat 20360689146,
    Int.ofNat 18688854231, Int.ofNat 8685569325, Int.ofNat 6829530157, Int.ofNat 8590686598, Int.negSucc 2441034702, Int.negSucc 24006169521, Int.negSucc 35283981338, Int.negSucc 875950203,
    Int.ofNat 29479899867, Int.ofNat 24557576830, Int.ofNat 12321793453, Int.negSucc 4546684220, Int.negSucc 12146585605, Int.negSucc 9805313252, Int.negSucc 6558208884, Int.negSucc 3008553621,
    Int.negSucc 1188868895, Int.negSucc 393803079, Int.negSucc 98258959, Int.negSucc 25044832, Int.negSucc 3722304, Int.negSucc 748859, Int.negSucc 51666, Int.negSucc 8282
],
  [
    Int.ofNat 30232473551599, Int.negSucc 61893280441449, Int.ofNat 65879821634638, Int.negSucc 71869285534606, Int.ofNat 78620317010347, Int.negSucc 84528443979962, Int.ofNat 87323408714196, Int.negSucc 84714634234386,
    Int.ofNat 74593553522146, Int.negSucc 56210063930254, Int.ofNat 30653526166737, Int.negSucc 1652974771542, Int.negSucc 25151082801000, Int.ofNat 43348751418160, Int.negSucc 48327413834994, Int.ofNat 39184193135879,
    Int.negSucc 19925486054867, Int.negSucc 1874225345642, Int.ofNat 17935369936052, Int.negSucc 23034559826283, Int.ofNat 17215545194919, Int.negSucc 5432826915063, Int.negSucc 5387247745165, Int.ofNat 10204559122471,
    Int.negSucc 8144911209904, Int.ofNat 2336920588670, Int.ofNat 2862668610513, Int.negSucc 4530589320559, Int.ofNat 2827352857737, Int.ofNat 120055685084, Int.negSucc 1909736114678, Int.ofNat 1761684431314,
    Int.negSucc 410747272508, Int.negSucc 739945368423, Int.ofNat 908113308235, Int.negSucc 330839280552, Int.negSucc 313698023225, Int.ofNat 442129392761, Int.negSucc 180623452927, Int.negSucc 167758020239,
    Int.ofNat 231402907143, Int.negSucc 85561181784, Int.negSucc 91216271745, Int.ofNat 140191877305, Int.negSucc 30275501093, Int.negSucc 35040497145, Int.ofNat 85200218691, Int.negSucc 19822031817,
    Int.negSucc 20666216091, Int.ofNat 23210144517, Int.negSucc 29225395918, Int.negSucc 23576552973, Int.negSucc 180278501, Int.negSucc 8540792744, Int.negSucc 7538219260, Int.ofNat 25818887483,
    Int.ofNat 28081692938, Int.negSucc 2533579375, Int.ofNat 331718004, Int.ofNat 15999651174, Int.negSucc 8179016512, Int.negSucc 41636842362, Int.negSucc 19151746788, Int.ofNat 12850144877,
    Int.ofNat 26156455772, Int.ofNat 26088557953, Int.ofNat 4367226531, Int.negSucc 9302884846, Int.negSucc 11269814000, Int.negSucc 9516906436, Int.negSucc 4911468425, Int.negSucc 2224499313,
    Int.negSucc 796106792, Int.negSucc 220840088, Int.negSucc 59932280, Int.negSucc 9746703, Int.negSucc 2073415, Int.negSucc 154916, Int.negSucc 26172, Int.ofNat 0
],
  [
    Int.negSucc 31284623779937, Int.ofNat 61893313544397, Int.negSucc 59821983053653, Int.ofNat 55920284688052, Int.negSucc 49766726112314, Int.ofNat 40769347644075, Int.negSucc 28710692726348, Int.ofNat 13703307594194,
    Int.ofNat 3208054525124, Int.negSucc 20201796121104, Int.ofNat 34480649822535, Int.negSucc 43094339483698, Int.ofNat 43562360039956, Int.negSucc 35235820590481, Int.ofNat 19815475399796, Int.negSucc 1551786936464,
    Int.negSucc 14120934823112, Int.ofNat 22408638628513, Int.negSucc 21338058431368, Int.ofNat 12644021922594, Int.negSucc 1062387512899, Int.negSucc 7947928197768, Int.ofNat 10929419300130, Int.negSucc 7833904756070,
    Int.ofNat 1763359074827, Int.ofNat 3383132714663, Int.negSucc 4990289345129, Int.ofNat 3226288802726, Int.negSucc 88322181534, Int.negSucc 2017761676983, Int.ofNat 2115240627559, Int.negSucc 761463301402,
    Int.negSucc 630493620098, Int.ofNat 1070448527826, Int.negSucc 576275835168, Int.negSucc 190080125122, Int.ofNat 508148854022, Int.negSucc 325287068342, Int.negSucc 94706094288, Int.ofNat 269285165628,
    Int.negSucc 172581209513, Int.negSucc 55108136733, Int.ofNat 172876406581, Int.negSucc 82809882925, Int.negSucc 22636698007, Int.ofNat 111212300363, Int.negSucc 43793159248, Int.negSucc 18265762121,
    Int.ofNat 46335033501, Int.negSucc 30230299069, Int.negSucc 37333261929, Int.ofNat 3357591526, Int.negSucc 1882555660, Int.negSucc 23466463360, Int.ofNat 15100651413, Int.ofNat 37556002380,
    Int.ofNat 4233332721, Int.negSucc 3638393566, Int.ofNat 16001302956, Int.ofNat 4180606938, Int.negSucc 28013749097, Int.negSucc 27485314547, Int.negSucc 12716877166, Int.ofNat 17357096812,
    Int.ofNat 35369959559, Int.ofNat 15398336889, Int.negSucc 1569639702, Int.negSucc 10443247038, Int.negSucc 12315823357, Int.negSucc 7334190468, Int.negSucc 3875308650, Int.negSucc 1505671363,
    Int.negSucc 467970746, Int.negSucc 135332540, Int.negSucc 24195128, Int.negSucc 5439343, Int.negSucc 441567, Int.negSucc 78516, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2338409784306, Int.ofNat 5519324470545, Int.negSucc 8098879937952, Int.ofNat 12198989435150, Int.negSucc 17640932117087, Int.ofNat 23864690845837, Int.negSucc 30215327414271, Int.ofNat 35580177305561,
    Int.negSucc 38795613015226, Int.ofNat 38526737895285, Int.negSucc 33928920629148, Int.ofNat 24787062069351, Int.negSucc 12159107369872, Int.negSucc 1778590003492, Int.ofNat 13895273977171, Int.negSucc 21164670940070,
    Int.ofNat 21686617766216, Int.negSucc 15709861955095, Int.ofNat 5779923442376, Int.ofNat 4147941230688, Int.negSucc 10282515387759, Int.ofNat 10813944524317, Int.negSucc 6522998090737, Int.ofNat 417719947474,
    Int.ofNat 4217493717237, Int.negSucc 5340931195233, Int.ofNat 3308525196496, Int.negSucc 31947117760, Int.negSucc 2212748198300, Int.ofNat 2425213846426, Int.negSucc 1046187999915, Int.negSucc 533943329793,
    Int.ofNat 1218158278805, Int.negSucc 835313571182, Int.negSucc 19843036164, Int.ofNat 530838974003, Int.negSucc 483630624916, Int.ofNat 42884552600, Int.ofNat 253608539940, Int.negSucc 258074840799,
    Int.ofNat 34093651812, Int.ofNat 149698721603, Int.negSucc 130401730150, Int.ofNat 29157216251, Int.ofNat 93639687320, Int.negSucc 59723771912, Int.ofNat 15807076786, Int.ofNat 34348200355,
    Int.negSucc 32981821390, Int.negSucc 20656789204, Int.negSucc 9662696199, Int.negSucc 6149534462, Int.negSucc 14558103493, Int.ofNat 1548679722, Int.ofNat 22513641207, Int.ofNat 19281990279,
    Int.ofNat 9282665198, Int.ofNat 3400099188, Int.ofNat 2923096547, Int.negSucc 4085011885, Int.negSucc 21398937785, Int.negSucc 35633202957, Int.ofNat 503119991, Int.ofNat 33968470756,
    Int.ofNat 24580693721, Int.ofNat 10954882350, Int.negSucc 6110286069, Int.negSucc 13731981069, Int.negSucc 9899060893, Int.negSucc 6259144420, Int.negSucc 2658529902, Int.negSucc 934571683,
    Int.negSucc 288380390, Int.negSucc 56980763, Int.negSucc 13532001, Int.negSucc 1197908, Int.negSucc 223918, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16637480922043, Int.negSucc 33330164916706, Int.ofNat 33362485373224, Int.negSucc 33242267855073, Int.ofNat 32589767456748, Int.negSucc 31063906298368, Int.ofNat 28166721074633, Int.negSucc 23583054501377,
    Int.ofNat 17086916125522, Int.negSucc 8913980510097, Int.negSucc 302576019527, Int.ofNat 9324628236492, Int.negSucc 16603150298575, Int.ofNat 20519063786567, Int.negSucc 20008031852107, Int.ofNat 15037230745260,
    Int.negSucc 6910505815838, Int.negSucc 1928627656502, Int.ofNat 8706069064187, Int.negSucc 11309178197206, Int.ofNat 9331842689067, Int.negSucc 4155986363226, Int.negSucc 1504189592675, Int.ofNat 5133660356900,
    Int.negSucc 5405625389789, Int.ofNat 2982786657754, Int.ofNat 328569320285, Int.negSucc 2482197185096, Int.ofNat 2627220141967, Int.negSucc 1180751604201, Int.negSucc 520034165378, Int.ofNat 1349549996602,
    Int.negSucc 1044087591422, Int.ofNat 120593223736, Int.ofNat 552994592575, Int.negSucc 630466898386, Int.ofNat 187357601702, Int.ofNat 228166072487, Int.negSucc 351805043086, Int.ofNat 144456223327,
    Int.ofNat 109508232025, Int.negSucc 187647748864, Int.ofNat 111682125553, Int.ofNat 61105252252, Int.negSucc 90483065767, Int.ofNat 73513048513, Int.ofNat 11722973333, Int.negSucc 52681633351,
    Int.ofNat 18937666761, Int.negSucc 16957672504, Int.negSucc 31016050786, Int.ofNat 1219819123, Int.ofNat 3376476722, Int.negSucc 4940011671, Int.ofNat 23953422712, Int.ofNat 31979288853,
    Int.negSucc 4318159829, Int.negSucc 7439796072, Int.ofNat 13172438069, Int.negSucc 7086091849, Int.negSucc 43764019486, Int.negSucc 16556522055, Int.ofNat 18988759812, Int.ofNat 27167459712,
    Int.ofNat 25721943144, Int.ofNat 2063274112, Int.negSucc 12119403181, Int.negSucc 11824229099, Int.negSucc 9310874499, Int.negSucc 4368346961, Int.negSucc 1757474227, Int.negSucc 579752213,
    Int.negSucc 127378452, Int.negSucc 31948450, Int.negSucc 3096408, Int.negSucc 607777, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5691248408238, Int.ofNat 10972878833594, Int.negSucc 9789415418157, Int.ofNat 7755893201301, Int.negSucc 4916229488733, Int.ofNat 1257931890800, Int.ofNat 3031206838461, Int.negSucc 7713726270164,
    Int.ofNat 12279194841990, Int.negSucc 16125974374325, Int.ofNat 18473006722665, Int.negSucc 18653021139111, Int.ofNat 16219774679947, Int.negSucc 11277947475598, Int.ofNat 4584554334302, Int.ofNat 2465782271022,
    Int.negSucc 8129805582220, Int.ofNat 10922492545045, Int.negSucc 10111750175675, Int.ofNat 6263633999582, Int.negSucc 947853392356, Int.negSucc 3624378330830, Int.ofNat 5819307985204, Int.negSucc 5030271039327,
    Int.ofNat 2219403522376, Int.ofNat 958762511366, Int.negSucc 2802908284062, Int.ofNat 2709321943800, Int.negSucc 1164479326804, Int.negSucc 581468773389, Int.ofNat 1456146935228, Int.negSucc 1179932539276,
    Int.ofNat 225324134395, Int.ofNat 553524460656, Int.negSucc 726927726959, Int.ofNat 300043615197, Int.ofNat 186722287080, Int.negSucc 409742152892, Int.ofNat 230781196723, Int.ofNat 69638621345,
    Int.negSucc 221826614248, Int.ofNat 175502760389, Int.ofNat 30982298235, Int.negSucc 115126232134, Int.ofNat 115405309794, Int.negSucc 586726981, Int.negSucc 66793777636, Int.ofNat 45341530139,
    Int.negSucc 14197285749, Int.negSucc 51664010593, Int.ofNat 2760505195, Int.ofNat 13627450261, Int.negSucc 19373734739, Int.ofNat 13555161744, Int.ofNat 43038247701, Int.ofNat 2942634197,
    Int.negSucc 10940549522, Int.ofNat 13394652279, Int.ofNat 2450463637, Int.negSucc 32899476717, Int.negSucc 24580568480, Int.negSucc 6005619400, Int.ofNat 20264654679, Int.ofNat 37683345803,
    Int.ofNat 12752265526, Int.negSucc 5923852474, Int.negSucc 11972195448, Int.negSucc 12620268557, Int.negSucc 6647494256, Int.negSucc 3107649596, Int.negSucc 1098917092, Int.negSucc 270393507,
    Int.negSucc 71624519, Int.negSucc 7633787, Int.negSucc 1571838, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6440391087723, Int.ofNat 13052462883981, Int.negSucc 13579697584248, Int.ofNat 14345049095720, Int.negSucc 15245604431061, Int.ofNat 16047898145440, Int.negSucc 16522738623792, Int.ofNat 16347004722104,
    Int.negSucc 15243594165837, Int.ofNat 12972330452790, Int.negSucc 9470243851725, Int.ofNat 4922322977899, Int.ofNat 190590899188, Int.negSucc 5060695219317, Int.ofNat 8771566147093, Int.negSucc 10420851025610,
    Int.ofNat 9600541485430, Int.negSucc 6453698965842, Int.ofNat 1982185457292, Int.ofNat 2448942811768, Int.negSucc 5314769850902, Int.ofNat 5823912625998, Int.negSucc 4004339568611, Int.ofNat 980032184271,
    Int.ofNat 1818947159047, Int.negSucc 3122275613546, Int.ofNat 2641841062599, Int.negSucc 958521036210, Int.negSucc 762978585522, Int.ofNat 1588561826557, Int.negSucc 1279166831189, Int.ofNat 291377826891,
    Int.ofNat 552695845415, Int.negSucc 807684400528, Int.ofNat 410444294290, Int.ofNat 117051737299, Int.negSucc 426374077691, Int.ofNat 309692025137, Int.ofNat 415148153, Int.negSucc 211823147458,
    Int.ofNat 215000425310, Int.negSucc 20818975314, Int.negSucc 98378444188, Int.ofNat 134609351832, Int.negSucc 23654530173, Int.negSucc 47544054540, Int.ofNat 48461325116, Int.negSucc 24685544741,
    Int.negSucc 41657303442, Int.negSucc 3767034220, Int.ofNat 7220848859, Int.negSucc 13129139477, Int.ofNat 4832180922, Int.ofNat 30429467503, Int.ofNat 16479780307, Int.ofNat 3501426296,
    Int.ofNat 1981451009, Int.negSucc 1559644793, Int.negSucc 10927589032, Int.negSucc 19495064427, Int.negSucc 31106763272, Int.ofNat 5410644197, Int.ofNat 40818022074, Int.ofNat 22748538150,
    Int.ofNat 5445053473, Int.negSucc 9150544715, Int.negSucc 15294448172, Int.negSucc 9298560415, Int.negSucc 5155736906, Int.negSucc 1961854833, Int.negSucc 545150015, Int.negSucc 152539524,
    Int.negSucc 17966868, Int.negSucc 3877201, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 5849756533161, Int.negSucc 11575681497487, Int.ofNat 11187855258881, Int.negSucc 10493632797724, Int.ofNat 9431715295703, Int.negSucc 7932400688749, Int.ofNat 5952887167763, Int.negSucc 3483174814091,
    Int.ofNat 616608678514, Int.ofNat 2473020728470, Int.negSucc 5447784982666, Int.ofNat 7913191645882, Int.negSucc 9372253690238, Int.ofNat 9468720600228, Int.negSucc 7977673889854, Int.ofNat 5111248925068,
    Int.negSucc 1378761392287, Int.negSucc 2273835328591, Int.ofNat 4933113379284, Int.negSucc 5797095596025, Int.ofNat 4761092971280, Int.negSucc 2262303558980, Int.negSucc 579408524388, Int.ofNat 2686311301260,
    Int.negSucc 3238163883130, Int.ofNat 2291247283744, Int.negSucc 500550410402, Int.negSucc 1089901945064, Int.ofNat 1728352286758, Int.negSucc 1299742971817, Int.ofNat 253101694370, Int.ofNat 617779773247,
    Int.negSucc 899576123672, Int.ofNat 507033793549, Int.ofNat 69758215213, Int.negSucc 455541806095, Int.ofNat 399917909148, Int.negSucc 87620440496, Int.negSucc 194766443731, Int.ofNat 265433437024,
    Int.negSucc 97763969011, Int.negSucc 57098339061, Int.ofNat 158792050965, Int.negSucc 76085387907, Int.negSucc 8406483857, Int.ofNat 54335572377, Int.negSucc 58675786592, Int.negSucc 11558768026,
    Int.ofNat 1735843943, Int.negSucc 22897979264, Int.negSucc 3599094520, Int.ofNat 13891500390, Int.ofNat 5935542912, Int.ofNat 19368148061, Int.ofNat 28855212005, Int.negSucc 5476442463,
    Int.negSucc 14719548763, Int.ofNat 7080292233, Int.negSucc 6491977695, Int.negSucc 44721580532, Int.negSucc 10956082391, Int.ofNat 31078109473, Int.ofNat 27819143989, Int.ofNat 20676961322,
    Int.negSucc 2679897953, Int.negSucc 15951163200, Int.negSucc 11811280287, Int.negSucc 7998846269, Int.negSucc 3293212312, Int.negSucc 1043887836, Int.negSucc 308691070, Int.negSucc 40404151,
    Int.negSucc 9130184, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1053152230512, Int.negSucc 2251146694609, Int.ofNat 2685628460874, Int.negSucc 3382032968338, Int.ofNat 4307983556448, Int.negSucc 5384840075797, Int.ofNat 6521856240842, Int.negSucc 7558240506333,
    Int.ofNat 8333270100784, Int.negSucc 8618273693962, Int.ofNat 8253089456391, Int.negSucc 7069564790954, Int.ofNat 5102778400783, Int.negSucc 2465025537466, Int.negSucc 423437019397, Int.ofNat 3109240491664,
    Int.negSucc 4943828865612, Int.ofNat 5550934002955, Int.negSucc 4684252291942, Int.ofNat 2689391738431, Int.negSucc 128854632071, Int.negSucc 2058335521488, Int.ofNat 3212007719897, Int.negSucc 2955694721912,
    Int.ofNat 1605416793196, Int.ofNat 146362082338, Int.negSucc 1455335550699, Int.ofNat 1781784317938, Int.negSucc 1174105484792, Int.ofNat 94114751923, Int.ofNat 735969429573, Int.negSucc 960608282319,
    Int.ofNat 533018473713, Int.ofNat 78821013532, Int.negSucc 504562549454, Int.ofNat 466657694032, Int.negSucc 141774874760, Int.negSucc 196778521573, Int.ofNat 320839703881, Int.negSucc 160473348252,
    Int.negSucc 31897806088, Int.ofNat 188976821070, Int.negSucc 130086358763, Int.ofNat 19386316240, Int.ofNat 73777479347, Int.negSucc 91253272378, Int.ofNat 7979031042, Int.ofNat 17108901316,
    Int.negSucc 52312071784, Int.negSucc 6200583921, Int.ofNat 32244241992, Int.negSucc 8628817112, Int.ofNat 8128433703, Int.ofNat 45480199329, Int.ofNat 519987789, Int.negSucc 22132533120,
    Int.ofNat 10448666541, Int.ofNat 2723814269, Int.negSucc 40735568221, Int.negSucc 20430429802, Int.ofNat 9411434453, Int.ofNat 24676522387, Int.ofNat 36116741306, Int.ofNat 6934963231,
    Int.negSucc 12961854846, Int.negSucc 13331244241, Int.negSucc 11546484731, Int.negSucc 5184794925, Int.negSucc 1898036559, Int.negSucc 593633872, Int.negSucc 86884310, Int.negSucc 20542914,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3778128009676, Int.ofNat 7563552045179, Int.negSucc 7530782593322, Int.ofNat 7473360730012, Int.negSucc 7296184260648, Int.ofNat 6985937393136, Int.negSucc 6419976450848, Int.ofNat 5588275853106,
    Int.negSucc 4385138908096, Int.ofNat 2872253163449, Int.negSucc 1040978176581, Int.negSucc 892112023935, Int.ofNat 2780203158445, Int.negSucc 4254591425797, Int.ofNat 5106145209529, Int.negSucc 5027311615322,
    Int.ofNat 4045606928780, Int.negSucc 2249425860710, Int.ofNat 126578612727, Int.ofNat 1833554834548, Int.negSucc 3017030931993, Int.ofNat 3145362379039, Int.negSucc 2209535455940, Int.ofNat 663537875754,
    Int.ofNat 859655932784, Int.negSucc 1745372893656, Int.ofNat 1703885045870, Int.negSucc 916955230589, Int.negSucc 142157852323, Int.ofNat 857110265728, Int.negSucc 975947168632, Int.ofNat 494496693472,
    Int.ofNat 117209707038, Int.negSucc 537907689670, Int.ofNat 494959280958, Int.negSucc 160298292784, Int.negSucc 194438765922, Int.ofNat 345706342282, Int.negSucc 194689786404, Int.negSucc 16326583274,
    Int.ofNat 196204779845, Int.negSucc 154337407925, Int.ofNat 39198163673, Int.ofNat 79793831784, Int.negSucc 99445226200, Int.ofNat 13700442945, Int.ofNat 17493232549, Int.negSucc 57122085350,
    Int.negSucc 11443513681, Int.ofNat 34832133213, Int.negSucc 7464208837, Int.negSucc 890463569, Int.ofNat 41283186992, Int.ofNat 12842370589, Int.negSucc 12018610467, Int.ofNat 1734925930,
    Int.negSucc 1144360959, Int.negSucc 23259469967, Int.negSucc 17944383923, Int.negSucc 17233488964, Int.ofNat 13249499293, Int.ofNat 46402599329, Int.ofNat 17590608563, Int.negSucc 5003790257,
    Int.negSucc 12781160170, Int.negSucc 15385083189, Int.negSucc 7627408855, Int.negSucc 3275188698, Int.negSucc 1084689318, Int.negSucc 178785101, Int.negSucc 44198391, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1028407262353, Int.negSucc 1960442331137, Int.ofNat 1731737917995, Int.negSucc 1306924928737, Int.ofNat 748472055463, Int.negSucc 938308960, Int.negSucc 849774753582, Int.ofNat 1825245614245,
    Int.negSucc 2787714330367, Int.ofNat 3702476646888, Int.negSucc 4373127015917, Int.ofNat 4729501873996, Int.negSucc 4578138694024, Int.ofNat 3917446361032, Int.negSucc 2697877097438, Int.ofNat 1129709105048,
    Int.ofNat 591814924113, Int.negSucc 2053448447536, Int.ofNat 2974225356243, Int.negSucc 3059869689478, Int.ofNat 2348568858191, Int.negSucc 1029337796419, Int.negSucc 411472258938, Int.ofNat 1502330397111,
    Int.negSucc 1869322155776, Int.ofNat 1447140017873, Int.negSucc 531766016721, Int.negSucc 450871260526, Int.ofNat 985221306384, Int.negSucc 961367065316, Int.ofNat 416931221752, Int.ofNat 187386412326,
    Int.negSucc 573530355209, Int.ofNat 518266810261, Int.negSucc 176025301463, Int.negSucc 186292277867, Int.ofNat 354809670530, Int.negSucc 230243661119, Int.ofNat 17884445284, Int.ofNat 182663838706,
    Int.negSucc 167065891057, Int.ofNat 75550883797, Int.ofNat 55405081749, Int.negSucc 97629550568, Int.ofNat 31776779755, Int.negSucc 6456016047, Int.negSucc 46694312711, Int.ofNat 74316330,
    Int.ofNat 12377580052, Int.negSucc 5867885981, Int.ofNat 9549469318, Int.ofNat 24475754472, Int.ofNat 15321899657, Int.ofNat 12212897925, Int.negSucc 5872263837, Int.negSucc 16647238734,
    Int.negSucc 4544391618, Int.negSucc 5987236094, Int.negSucc 38421549496, Int.negSucc 2215301062, Int.ofNat 46383945440, Int.ofNat 25852174233, Int.ofNat 8168606916, Int.negSucc 9186300785,
    Int.negSucc 18670965938, Int.negSucc 10425429796, Int.negSucc 5358648811, Int.negSucc 1882399879, Int.negSucc 352276030, Int.negSucc 90996688, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1786383508415, Int.negSucc 3589287100932, Int.ofNat 3698264492519, Int.negSucc 3820356000555, Int.ofNat 3995964289095, Int.negSucc 4122369854148, Int.ofNat 4221619612648, Int.negSucc 4168951103678,
    Int.ofNat 3979791575115, Int.negSucc 3528225237379, Int.ofNat 2860123994944, Int.negSucc 1898581993980, Int.ofNat 778135359243, Int.ofNat 474129380543, Int.negSucc 1609293817411, Int.ofNat 2514296405369,
    Int.negSucc 2922751985377, Int.ofNat 2792535479600, Int.negSucc 2059276911365, Int.ofNat 937408425318, Int.ofNat 324985433658, Int.negSucc 1346212941596, Int.ofNat 1833937539200, Int.negSucc 1672716828409,
    Int.ofNat 939357004958, Int.negSucc 5687559678, Int.negSucc 796246916615, Int.ofNat 1082075458668, Int.negSucc 866973486140, Int.ofNat 258333790384, Int.ofNat 322720282877, Int.negSucc 640028319672,
    Int.ofNat 531331963521, Int.negSucc 165962035666, Int.negSucc 213078469251, Int.ofNat 388649491822, Int.negSucc 271137112320, Int.ofNat 51128460618, Int.ofNat 185043984042, Int.negSucc 199430216952,
    Int.ofNat 121112275059, Int.ofNat 28057716844, Int.negSucc 110773389381, Int.ofNat 70627123298, Int.negSucc 32418039992, Int.negSucc 48118817609, Int.ofNat 26469805255, Int.negSucc 15158234112,
    Int.negSucc 17371291989, Int.ofNat 35101579630, Int.ofNat 13501071086, Int.ofNat 1622054150, Int.ofNat 34315118954, Int.negSucc 1474275214, Int.negSucc 31654332794, Int.ofNat 3643333974,
    Int.ofNat 5972715601, Int.negSucc 45670848400, Int.negSucc 14488626196, Int.ofNat 33744534226, Int.ofNat 28117322044, Int.ofNat 25022101894, Int.negSucc 2167643450, Int.negSucc 20128446733,
    Int.negSucc 13121913315, Int.negSucc 8301402095, Int.negSucc 3100463030, Int.negSucc 665058896, Int.negSucc 179393471, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1395791698694, Int.ofNat 2783198787206, Int.negSucc 2662287970058, Int.ofNat 2514742850903, Int.negSucc 2236418371916, Int.ofNat 1909140031101, Int.negSucc 1430246291007, Int.ofNat 891389285408,
    Int.negSucc 211055793216, Int.negSucc 489459593955, Int.ofNat 1247336585301, Int.negSucc 1900753299286, Int.ofNat 2438965223226, Int.negSucc 2688657926253, Int.ofNat 2639212873442, Int.negSucc 2195127147772,
    Int.ofNat 1439391898183, Int.negSucc 451260821327, Int.negSucc 554253743798, Int.ofNat 1359718079338, Int.negSucc 1766242818055, Int.ofNat 1652229425293, Int.negSucc 1091487310080, Int.ofNat 244394829126,
    Int.ofNat 542793857421, Int.negSucc 1042162770920, Int.ofNat 1034321646275, Int.negSucc 636543212260, Int.ofNat 1633401294, Int.ofNat 489023429897, Int.negSucc 687795557498, Int.ofNat 484586863120,
    Int.negSucc 87953048004, Int.negSucc 278770182688, Int.ofNat 431001199354, Int.negSucc 280948083782, Int.ofNat 43101761786, Int.ofNat 210908353168, Int.negSucc 236370800848, Int.ofNat 143875557819,
    Int.ofNat 27406940818, Int.negSucc 131618789969, Int.ofNat 102684569813, Int.negSucc 39723640698, Int.negSucc 64652670994, Int.ofNat 44492869625, Int.negSucc 24332344326, Int.negSucc 33669880526,
    Int.ofNat 52838238149, Int.ofNat 15212089414, Int.negSucc 15556983951, Int.ofNat 40911911313, Int.ofNat 12068788673, Int.negSucc 33120857657, Int.negSucc 901228667, Int.ofNat 7577961332,
    Int.negSucc 37771908502, Int.negSucc 17065208789, Int.ofNat 10995364297, Int.ofNat 22396623420, Int.ofNat 42042192086, Int.ofNat 7562749813, Int.negSucc 18232470904, Int.negSucc 14979953230,
    Int.negSucc 12150989900, Int.negSucc 4841227153, Int.negSucc 1203659551, Int.negSucc 338854334, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 461178855049, Int.ofNat 972709668272, Int.negSucc 1052078152592, Int.ofNat 1225488756331, Int.negSucc 1414993290583, Int.ofNat 1674046885570, Int.negSucc 1915387528233, Int.ofNat 2174227739791,
    Int.negSucc 2352723473959, Int.ofNat 2467104900982, Int.negSucc 2419504334636, Int.ofNat 2223699178539, Int.negSucc 1813591701042, Int.ofNat 1237879015929, Int.negSucc 506382684632, Int.negSucc 265149537716,
    Int.ofNat 980001540738, Int.negSucc 1488293723368, Int.ofNat 1685188373423, Int.negSucc 1514095277492, Int.ofNat 999231275119, Int.negSucc 291873830119, Int.negSucc 437199713874, Int.ofNat 924017246818,
    Int.negSucc 1078724191415, Int.ofNat 800891977967, Int.negSucc 305209623024, Int.negSucc 277348265250, Int.ofNat 614492062235, Int.negSucc 659609067537, Int.ofNat 373738282479, Int.ofNat 33591364477,
    Int.negSucc 342221837449, Int.ofNat 439132419484, Int.negSucc 251615463582, Int.ofNat 4098693879, Int.ofNat 231607143978, Int.negSucc 245526770086, Int.ofNat 141488705485, Int.ofNat 38997663137,
    Int.negSucc 136028245143, Int.ofNat 107045723449, Int.negSucc 39435141773, Int.negSucc 71380598713, Int.ofNat 42286853042, Int.negSucc 19217770013, Int.negSucc 35382686682, Int.ofNat 48331574031,
    Int.ofNat 17514056971, Int.negSucc 16967900503, Int.ofNat 34703721163, Int.ofNat 20053956822, Int.negSucc 18616707536, Int.negSucc 9004509634, Int.negSucc 4668489386, Int.negSucc 22111668635,
    Int.negSucc 8343282652, Int.negSucc 14645342309, Int.ofNat 9871839595, Int.ofNat 54403586766, Int.ofNat 17976203254, Int.negSucc 11613243947, Int.negSucc 15071273977, Int.negSucc 16752304876,
    Int.negSucc 7154105708, Int.negSucc 2089461459, Int.negSucc 613601091, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1101662838253, Int.negSucc 2183259855445, Int.ofNat 2185040038731, Int.negSucc 2138563522162, Int.ofNat 2097555589625, Int.negSucc 1985912779736, Int.ofNat 1851431928157, Int.negSucc 1618252981328,
    Int.ofNat 1335415459527, Int.negSucc 940603947845, Int.ofNat 497025258158, Int.ofNat 25076771414, Int.negSucc 536937125872, Int.ofNat 1023751442035, Int.negSucc 1381627228395, Int.ofNat 1569347440658,
    Int.negSucc 1521076345958, Int.ofNat 1225512108895, Int.negSucc 732664594524, Int.ofNat 106804229144, Int.ofNat 469363585582, Int.negSucc 913043509215, Int.ofNat 1031363876568, Int.negSucc 882136315406,
    Int.ofNat 430960091840, Int.ofNat 65740434072, Int.negSucc 512448930919, Int.ofNat 674420841505, Int.negSucc 565109724635, Int.ofNat 227351117920, Int.ofNat 157023124387, Int.negSucc 393165541529,
    Int.ofNat 421077237219, Int.negSucc 210652471603, Int.negSucc 31777092724, Int.ofNat 243068483944, Int.negSucc 238213643525, Int.ofNat 140654628302, Int.ofNat 35691642529, Int.negSucc 128582126745,
    Int.ofNat 102949406816, Int.negSucc 52628121568, Int.negSucc 55567991856, Int.ofNat 36307735470, Int.negSucc 24217911961, Int.negSucc 19465517730, Int.ofNat 33619395704, Int.ofNat 5842736257,
    Int.ofNat 1558543584, Int.ofNat 30713588077, Int.ofNat 10621286452, Int.ofNat 1206108547, Int.negSucc 8046690119, Int.negSucc 24136663170, Int.negSucc 10220807582, Int.ofNat 6593665551,
    Int.negSucc 34098185207, Int.negSucc 4827353679, Int.ofNat 57557901843, Int.ofNat 26038519746, Int.ofNat 372046747, Int.negSucc 12502551552, Int.negSucc 21650786922, Int.negSucc 9979858919,
    Int.negSucc 3480593880, Int.negSucc 1065728211, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 207253313678, Int.ofNat 408086427576, Int.negSucc 329066366641, Int.ofNat 236382439432, Int.negSucc 73297132395, Int.negSucc 102806953947, Int.ofNat 338448176354, Int.negSucc 576428384481,
    Int.ofNat 843607311217, Int.negSucc 1082472956215, Int.ofNat 1292928696504, Int.negSucc 1423924339277, Int.ofNat 1451614048743, Int.negSucc 1353058851881, Int.ofNat 1101013378638, Int.negSucc 735074017063,
    Int.ofNat 252360526153, Int.ofNat 224838220915, Int.negSucc 675454814332, Int.ofNat 933593023598, Int.negSucc 1014960927596, Int.ofNat 813021249467, Int.negSucc 458948282382, Int.negSucc 25649741608,
    Int.ofNat 423086033815, Int.negSucc 671664102223, Int.ofNat 643573542566, Int.negSucc 405996370645, Int.ofNat 37433808593, Int.ofNat 290939937887, Int.negSucc 443488745854, Int.ofNat 397525707059,
    Int.negSucc 154203940417, Int.negSucc 76310666286, Int.ofNat 271533133630, Int.negSucc 245010032482, Int.ofNat 142569871723, Int.ofNat 30722339046, Int.negSucc 136943900330, Int.ofNat 117152357912,
    Int.negSucc 72672250175, Int.negSucc 39426679639, Int.ofNat 46333142789, Int.negSucc 47930184091, Int.negSucc 4986666583, Int.ofNat 32289935938, Int.negSucc 16994081296, Int.ofNat 23175243000,
    Int.ofNat 39184449764, Int.negSucc 12091291210, Int.ofNat 12315641556, Int.ofNat 6434761063, Int.negSucc 38671885044, Int.negSucc 9892112178, Int.ofNat 18433464821, Int.negSucc 40964872052,
    Int.negSucc 15241768362, Int.ofNat 49260714951, Int.ofNat 28644566064, Int.ofNat 17074016738, Int.negSucc 6758077881, Int.negSucc 26034336096, Int.negSucc 13092273266, Int.negSucc 5566003193,
    Int.negSucc 1776213685, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 590870267904, Int.ofNat 1189559839050, Int.negSucc 1208673171816, Int.ofNat 1237919307436, Int.negSucc 1270649797645, Int.ofNat 1296712764373, Int.negSucc 1310304828497, Int.ofNat 1289960103152,
    Int.negSucc 1235560846745, Int.ofNat 1116012703211, Int.negSucc 945771710347, Int.ofNat 692293820924, Int.negSucc 397549336757, Int.ofNat 39854589062, Int.ofNat 301692863707, Int.negSucc 633650307946,
    Int.ofNat 849730865514, Int.negSucc 962959976885, Int.ofNat 880647897641, Int.negSucc 669446166670, Int.ofNat 298672948447, Int.ofNat 84562816494, Int.negSucc 456480158077, Int.ofNat 647881244520,
    Int.negSucc 673653146101, Int.ofNat 465914314017, Int.negSucc 152684693542, Int.negSucc 191480655102, Int.ofNat 425724927349, Int.negSucc 456879834727, Int.ofNat 333929601954, Int.negSucc 50818164417,
    Int.negSucc 157309242628, Int.ofNat 312268053503, Int.negSucc 251257387090, Int.ofNat 116974848346, Int.ofNat 56748648684, Int.negSucc 164017826348, Int.ofNat 138140934704, Int.negSucc 73635983078,
    Int.negSucc 48743796724, Int.ofNat 65931109861, Int.negSucc 69171541064, Int.negSucc 8370798878, Int.ofNat 49638364474, Int.negSucc 33072919502, Int.ofNat 28013643384, Int.ofNat 54084330968,
    Int.negSucc 30545922823, Int.ofNat 10383164343, Int.ofNat 25775044481, Int.negSucc 40074140798, Int.negSucc 19384341999, Int.ofNat 19367974862, Int.negSucc 35289996299, Int.negSucc 16153583946,
    Int.ofNat 31108342223, Int.ofNat 23938010453, Int.ofNat 36254978192, Int.ofNat 1934684769, Int.negSucc 28760391710, Int.negSucc 16058011703, Int.negSucc 8548110713, Int.negSucc 2841941896,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 385824225522, Int.negSucc 763733811372, Int.ofNat 731967911174, Int.negSucc 682773106559, Int.ofNat 605142967268, Int.negSucc 506921348959, Int.ofNat 374377005995, Int.negSucc 221719541359,
    Int.ofNat 34392480593, Int.ofNat 160319032159, Int.negSucc 375554034533, Int.ofNat 564683013766, Int.negSucc 740998217852, Int.ofNat 838126176894, Int.negSucc 881292221783, Int.ofNat 795932720140,
    Int.negSucc 643098486208, Int.ofNat 361176016720, Int.negSucc 68266343520, Int.negSucc 273508490242, Int.ofNat 504033614631, Int.negSucc 662296376750, Int.ofNat 617586903404, Int.negSucc 456620656547,
    Int.ofNat 159483807377, Int.ofNat 147349531779, Int.negSucc 379634816791, Int.ofNat 484118253834, Int.negSucc 380766897372, Int.ofNat 195468018464, Int.ofNat 86652614938, Int.negSucc 246432123615,
    Int.ofNat 323245120433, Int.negSucc 215657742290, Int.ofNat 56260783930, Int.ofNat 106988925634, Int.negSucc 181507138471, Int.ofNat 133163412690, Int.negSucc 50792977950, Int.negSucc 74782615600,
    Int.ofNat 72901839339, Int.negSucc 65711641232, Int.negSucc 22261328021, Int.ofNat 66249361120, Int.negSucc 31318042679, Int.ofNat 15307838610, Int.ofNat 60462355700, Int.negSucc 30779948930,
    Int.ofNat 4396336330, Int.ofNat 35128869394, Int.negSucc 30771932017, Int.negSucc 28465534093, Int.ofNat 8431551477, Int.negSucc 23980313150, Int.negSucc 6566663221, Int.ofNat 8607761513,
    Int.ofNat 12456076669, Int.ofNat 54315100878, Int.ofNat 12371267145, Int.negSucc 28506023703, Int.negSucc 18240956296, Int.negSucc 12611954931, Int.negSucc 4366886328, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 202627187728, Int.negSucc 422188576754, Int.ofNat 438137071557, Int.negSucc 487104353592, Int.ofNat 529251066254, Int.negSucc 601000354382, Int.ofNat 652694888198, Int.negSucc 726116643142,
    Int.ofNat 757374316832, Int.negSucc 797460917892, Int.ofNat 766600612456, Int.negSucc 731332162947, Int.ofNat 600103491505, Int.negSucc 463865374361, Int.ofNat 230104569786, Int.negSucc 20400331681,
    Int.negSucc 246492934910, Int.ofNat 427435369701, Int.negSucc 590478428217, Int.ofNat 607650096262, Int.negSucc 548197583441, Int.ofNat 354007450154, Int.negSucc 106797476146, Int.negSucc 155293607937,
    Int.ofNat 368784116915, Int.negSucc 446833829463, Int.ofNat 416110445950, Int.negSucc 226495080666, Int.ofNat 21499658105, Int.ofNat 205048154128, Int.negSucc 288186402071, Int.ofNat 287459793774,
    Int.negSucc 139547456173, Int.negSucc 10150090133, Int.ofNat 142311389505, Int.negSucc 175132087836, Int.ofNat 99875546536, Int.negSucc 26556188012, Int.negSucc 88178553088, Int.ofNat 63003808032,
    Int.negSucc 44999495853, Int.negSucc 27518708304, Int.ofNat 63762138114, Int.negSucc 21086216385, Int.ofNat 3729506641, Int.ofNat 52388473087, Int.negSucc 16735942425, Int.ofNat 6907150957,
    Int.ofNat 26867868172, Int.negSucc 21722646194, Int.negSucc 26194413057, Int.negSucc 7539054836, Int.negSucc 17054141463, Int.ofNat 9283545569, Int.negSucc 10652370880, Int.negSucc 2564192853,
    Int.ofNat 67144057345, Int.ofNat 22431319776, Int.negSucc 24048298481, Int.negSucc 18874095197, Int.negSucc 17881894989, Int.negSucc 6446356008, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 346681531923, Int.ofNat 667951098130, Int.negSucc 683294973951, Int.ofNat 645314909985, Int.negSucc 645133389940, Int.ofNat 584816520459, Int.negSucc 557263142997, Int.ofNat 461004250425,
    Int.negSucc 392988504826, Int.ofNat 251364862955, Int.negSucc 139067510991, Int.negSucc 39789623990, Int.ofNat 176324652717, Int.negSucc 352923607125, Int.ofNat 460476797209, Int.negSucc 564273725997,
    Int.ofNat 570609440509, Int.negSucc 533174850765, Int.ofNat 397714603624, Int.negSucc 217728150316, Int.negSucc 4124842259, Int.ofNat 214796587718, Int.negSucc 367393143419, Int.ofNat 439743898416,
    Int.negSucc 385661456714, Int.ofNat 259237470724, Int.negSucc 44490627389, Int.negSucc 125655837973, Int.ofNat 278931324759, Int.negSucc 275493992565, Int.ofNat 225708829602, Int.negSucc 60826006166,
    Int.negSucc 64300580322, Int.ofNat 150864383566, Int.negSucc 161740184254, Int.ofNat 67219807270, Int.negSucc 13231437391, Int.negSucc 83084706783, Int.ofNat 54864737897, Int.negSucc 32669431653,
    Int.negSucc 21119480774, Int.ofNat 49294811880, Int.negSucc 19637132419, Int.ofNat 8900567329, Int.ofNat 40597267744, Int.negSucc 6542074543, Int.ofNat 20629822753, Int.ofNat 8309164529,
    Int.negSucc 22964319737, Int.negSucc 9839593054, Int.negSucc 18468324944, Int.negSucc 21598369596, Int.ofNat 23872283182, Int.negSucc 20183598895, Int.negSucc 16115203998, Int.ofNat 71436100921,
    Int.ofNat 29523994934, Int.negSucc 14633311021, Int.negSucc 17206565951, Int.negSucc 24371470982, Int.negSucc 9144830616, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3586485844, Int.negSucc 19736204716, Int.negSucc 19145590175, Int.ofNat 32827315790, Int.negSucc 96987467007, Int.ofNat 135022103010, Int.negSucc 220071009376, Int.ofNat 275287382260,
    Int.negSucc 369023694702, Int.ofNat 424154266733, Int.negSucc 502340331580, Int.ofNat 527664864532, Int.negSucc 555338055771, Int.ofNat 515406855040, Int.negSucc 460608988968, Int.ofNat 335731031205,
    Int.negSucc 197166558903, Int.ofNat 14276920794, Int.ofNat 152658404401, Int.negSucc 306392327043, Int.ofNat 400491977198, Int.negSucc 418717373639, Int.ofNat 366000049842, Int.negSucc 218947171147,
    Int.ofNat 65284441412, Int.ofNat 134893957155, Int.negSucc 229263414294, Int.ofNat 308476594739, Int.negSucc 231695031713, Int.ofNat 144912688969, Int.ofNat 10135658366, Int.negSucc 117745927509,
    Int.ofNat 155074882514, Int.negSucc 150814963215, Int.ofNat 45805009548, Int.ofNat 4653836358, Int.negSucc 82942247316, Int.ofNat 59044788318, Int.negSucc 35146605390, Int.negSucc 20282951205,
    Int.ofNat 46182956082, Int.negSucc 29483836962, Int.ofNat 24290886696, Int.ofNat 40662053810, Int.negSucc 13844483927, Int.ofNat 35169855454, Int.negSucc 3901447980, Int.negSucc 34955927757,
    Int.ofNat 12162991496, Int.negSucc 18107164275, Int.negSucc 37166702276, Int.ofNat 30480423266, Int.negSucc 17683067427, Int.negSucc 23391707528, Int.ofNat 66031012081, Int.ofNat 31356812057,
    Int.negSucc 340146757, Int.negSucc 12707183842, Int.negSucc 31936752059, Int.negSucc 12470223567, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 245582116916, Int.negSucc 512227254173, Int.ofNat 496270614293, Int.negSucc 521209499984, Int.ofNat 505987508953, Int.negSucc 527890403034, Int.ofNat 503548626920, Int.negSucc 510116072637,
    Int.ofNat 462582384776, Int.negSucc 438468384052, Int.ofNat 354057889046, Int.negSucc 287516858137, Int.ofNat 162713724039, Int.negSucc 57112814518, Int.negSucc 88319858885, Int.ofNat 203198607438,
    Int.negSucc 319319275741, Int.ofNat 389246558494, Int.negSucc 411343189060, Int.ofNat 386906282235, Int.negSucc 281233823296, Int.ofNat 168132573022, Int.ofNat 17180406713, Int.negSucc 132187558349,
    Int.ofNat 272626365086, Int.negSucc 277644543956, Int.ofNat 271436658042, Int.negSucc 149690863708, Int.ofNat 33305289118, Int.ofNat 89318867487, Int.negSucc 167665662264, Int.ofNat 157179704925,
    Int.negSucc 122000696635, Int.ofNat 12246919510, Int.ofNat 39320548635, Int.negSucc 99323194088, Int.ofNat 59555514400, Int.negSucc 30125275924, Int.negSucc 37146662104, Int.ofNat 62767030786,
    Int.negSucc 34771389532, Int.ofNat 28252764624, Int.ofNat 55304558518, Int.negSucc 33409280581, Int.ofNat 37337741837, Int.ofNat 1760532398, Int.negSucc 48447774899, Int.ofNat 26010883432,
    Int.negSucc 8370973394, Int.negSucc 55819118595, Int.ofNat 27091996989, Int.negSucc 6345429022, Int.negSucc 21985000016, Int.ofNat 52706478892, Int.ofNat 26795468465, Int.ofNat 17686227783,
    Int.negSucc 5276238908, Int.negSucc 40246701472, Int.negSucc 16349848677, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 134866944051, Int.ofNat 242425307148, Int.negSucc 253396503853, Int.ofNat 209902215241, Int.negSucc 202466317320, Int.ofNat 141668362533, Int.negSucc 113038476675, Int.ofNat 35074628888,
    Int.ofNat 15103450734, Int.negSucc 104521744252, Int.ofNat 169453070490, Int.negSucc 254160230385, Int.ofNat 315742675609, Int.negSucc 367365434346, Int.ofNat 397394851646, Int.negSucc 382775013527,
    Int.ofNat 355279209943, Int.negSucc 257134226145, Int.ofNat 171747314362, Int.negSucc 15246896753, Int.negSucc 83632360925, Int.ofNat 223557308047, Int.negSucc 260626103239, Int.ofNat 299700514862,
    Int.negSucc 229147908647, Int.ofNat 151135096549, Int.negSucc 20134583365, Int.negSucc 85975990853, Int.ofNat 158096915082, Int.negSucc 178696183204, Int.ofNat 124592824717, Int.negSucc 60797469339,
    Int.negSucc 45564953847, Int.ofNat 71869898331, Int.negSucc 108290080925, Int.ofNat 36515811686, Int.ofNat 1090357555, Int.negSucc 59914481755, Int.ofNat 79904738725, Int.negSucc 21100477345,
    Int.ofNat 9159627767, Int.ofNat 71322076279, Int.negSucc 46167397827, Int.ofNat 24311513546, Int.ofNat 21490598397, Int.negSucc 53008878265, Int.ofNat 22876846134, Int.ofNat 2458204568,
    Int.negSucc 67110865308, Int.ofNat 17591811918, Int.ofNat 6535321025, Int.negSucc 13190927619, Int.ofNat 35963944945, Int.ofNat 16474847080, Int.ofNat 37249655535, Int.ofNat 4603026367,
    Int.negSucc 48783903891, Int.negSucc 20615026593, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 120536500917, Int.ofNat 239592798583, Int.negSucc 252133208567, Int.ofNat 262352004987, Int.negSucc 282500032544, Int.ofNat 302020669337, Int.negSucc 322926296953, Int.ofNat 345429769199,
    Int.negSucc 356104751214, Int.ofNat 370783120310, Int.negSucc 356718379850, Int.ofNat 349891293185, Int.negSucc 297172659612, Int.ofNat 258182030108, Int.negSucc 162441257540, Int.ofNat 93936348151,
    Int.ofNat 28417179900, Int.negSucc 101142711460, Int.ofNat 208750088707, Int.negSucc 241255093024, Int.ofNat 283779760622, Int.negSucc 239240169644, Int.ofNat 195646015038, Int.negSucc 85356050135,
    Int.negSucc 2803969493, Int.ofNat 105278428510, Int.negSucc 153977426123, Int.ofNat 164732104252, Int.negSucc 131312776570, Int.ofNat 45621217256, Int.ofNat 8306369723, Int.negSucc 96951008656,
    Int.ofNat 73828461743, Int.negSucc 81690974235, Int.negSucc 4162339446, Int.ofNat 44838673627, Int.negSucc 66553417355, Int.ofNat 73468922622, Int.ofNat 6834257297, Int.negSucc 20745649747,
    Int.ofNat 74330453699, Int.negSucc 38462406332, Int.ofNat 5970008629, Int.ofNat 39663982197, Int.negSucc 46377731915, Int.ofNat 5632413634, Int.ofNat 6375795605, Int.negSucc 64934186797,
    Int.ofNat 9320863858, Int.ofNat 13193142176, Int.negSucc 1635135652, Int.ofNat 21720217606, Int.ofNat 2854392259, Int.ofNat 55421720322, Int.ofNat 15840552897, Int.negSucc 56884308059,
    Int.negSucc 25001202464, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 154749725094, Int.negSucc 299825200157, Int.ofNat 304576762028, Int.negSucc 288721221190, Int.ofNat 287273056319, Int.negSucc 261683967104, Int.ofNat 250725471465, Int.negSucc 210644869796,
    Int.ofNat 186400716718, Int.negSucc 128216059102, Int.ofNat 89522350262, Int.negSucc 14562733784, Int.negSucc 32803713484, Int.ofNat 114096551734, Int.negSucc 153975110999, Int.ofNat 220803506845,
    Int.negSucc 228669602037, Int.ofNat 256422416445, Int.negSucc 211606493663, Int.ofNat 188124418537, Int.negSucc 94459711519, Int.ofNat 37584065950, Int.ofNat 62858714320, Int.negSucc 106959353823,
    Int.ofNat 150744101402, Int.negSucc 143503332395, Int.ofNat 97822581215, Int.negSucc 55613153010, Int.negSucc 38055101760, Int.ofNat 47765260532, Int.negSucc 103469148337, Int.ofNat 44408234402,
    Int.negSucc 27317843490, Int.negSucc 37431756526, Int.ofNat 69712358909, Int.negSucc 51236417384, Int.ofNat 42951753267, Int.ofNat 31665849207, Int.negSucc 38578018655, Int.ofNat 63772165230,
    Int.negSucc 15359305613, Int.negSucc 5736045103, Int.ofNat 42826846163, Int.negSucc 36035504124, Int.negSucc 13527675188, Int.ofNat 1979023710, Int.negSucc 51648411562, Int.ofNat 8400585819,
    Int.ofNat 9455319476, Int.ofNat 6760787785, Int.ofNat 15298867215, Int.negSucc 10399641540, Int.ofNat 69124538616, Int.ofNat 26881578451, Int.negSucc 63815783406, Int.negSucc 29168069541,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3824207468, Int.ofNat 15879181345, Int.ofNat 2334350221, Int.negSucc 3166562702, Int.ofNat 31833075989, Int.negSucc 40109735011, Int.ofNat 78673514733, Int.negSucc 91082887488,
    Int.ofNat 136728987415, Int.negSucc 146940216917, Int.ofNat 193287379478, Int.negSucc 191311143061, Int.ofNat 228259472095, Int.negSucc 202217954311, Int.ofNat 218628755358, Int.negSucc 160600705030,
    Int.ofNat 150630346773, Int.negSucc 65946287428, Int.ofNat 36538239572, Int.ofNat 49254312062, Int.negSucc 77008700308, Int.ofNat 124049036717, Int.negSucc 127594137600, Int.ofNat 106830778598,
    Int.negSucc 85503414217, Int.ofNat 9867718616, Int.ofNat 4558937337, Int.negSucc 77802793583, Int.ofNat 49507418429, Int.negSucc 67343759340, Int.ofNat 7410145298, Int.ofNat 20007918802,
    Int.negSucc 49880458882, Int.ofNat 63548331048, Int.negSucc 27557120262, Int.ofNat 10579161446, Int.ofNat 44105604498, Int.negSucc 35064594488, Int.ofNat 51033617304, Int.ofNat 5490858524,
    Int.negSucc 8853064822, Int.ofNat 31190024086, Int.negSucc 31667870842, Int.negSucc 22734811136, Int.negSucc 4513034029, Int.negSucc 36613733343, Int.ofNat 15780355155, Int.negSucc 2927530606,
    Int.ofNat 7546232408, Int.ofNat 19478154266, Int.negSucc 19543660264, Int.ofNat 75836605684, Int.ofNat 36002099112, Int.negSucc 68884379938, Int.negSucc 32739669893, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 83494850908, Int.ofNat 196720408466, Int.negSucc 169061774777, Int.ofNat 201416393212, Int.negSucc 173638450129, Int.ofNat 207362097824, Int.negSucc 175833357805, Int.ofNat 207759341025,
    Int.negSucc 167950632858, Int.ofNat 193320212049, Int.negSucc 141239170875, Int.ofNat 154996580977, Int.negSucc 89952650924, Int.ofNat 89312410433, Int.negSucc 17587012567, Int.ofNat 5123599519,
    Int.ofNat 57684915996, Int.negSucc 72872140840, Int.ofNat 104879059609, Int.negSucc 111219112394, Int.ofNat 95758451069, Int.negSucc 88970514769, Int.ofNat 30816352722, Int.negSucc 22401596798,
    Int.negSucc 45690913477, Int.ofNat 34025255912, Int.negSucc 70424071159, Int.ofNat 30264106041, Int.negSucc 22604775458, Int.negSucc 21574423741, Int.ofNat 40553687124, Int.negSucc 48891279527,
    Int.ofNat 43023622758, Int.negSucc 7036516816, Int.negSucc 5835547653, Int.ofNat 50745663139, Int.negSucc 21832900703, Int.ofNat 43980436610, Int.ofNat 12207654830, Int.negSucc 12200819001,
    Int.ofNat 17180796601, Int.negSucc 35647495563, Int.negSucc 19643384588, Int.negSucc 4337183986, Int.negSucc 30008911633, Int.ofNat 26562226299, Int.negSucc 17004464135, Int.negSucc 137159100,
    Int.ofNat 33396193069, Int.negSucc 21995535219, Int.ofNat 74219000120, Int.ofNat 41689185194, Int.negSucc 71547624142, Int.negSucc 35358843485, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 67936983413, Int.negSucc 99258728392, Int.ofNat 131447761223, Int.negSucc 90820695665, Int.ofNat 117484881611, Int.negSucc 72946540085, Int.ofNat 92394373189, Int.negSucc 44541404219,
    Int.ofNat 55099855892, Int.negSucc 6214573156, Int.ofNat 7348480936, Int.ofNat 37359685420, Int.negSucc 43759142091, Int.ofNat 75728346562, Int.negSucc 84800268270, Int.ofNat 93893753275,
    Int.negSucc 99331173524, Int.ofNat 78853106034, Int.negSucc 77125821795, Int.ofNat 30804595716, Int.negSucc 26133433672, Int.negSucc 28238075007, Int.ofNat 23443182480, Int.negSucc 61028386975,
    Int.ofNat 35223534073, Int.negSucc 42583628622, Int.ofNat 58093900, Int.ofNat 9989538102, Int.negSucc 43911153259, Int.ofNat 44115706690, Int.negSucc 41287499223, Int.ofNat 26894434285,
    Int.ofNat 14463320525, Int.negSucc 10690341058, Int.ofNat 60025611217, Int.negSucc 14842600372, Int.ofNat 36992041239, Int.ofNat 9636534738, Int.negSucc 24336479714, Int.ofNat 12852456803,
    Int.negSucc 40392368754, Int.negSucc 12868840498, Int.ofNat 6655199817, Int.negSucc 36024303425, Int.ofNat 33029614838, Int.negSucc 24072328379, Int.negSucc 13162377197, Int.ofNat 52788132611,
    Int.negSucc 17202078673, Int.ofNat 64466747183, Int.ofNat 42999598451, Int.negSucc 71509520114, Int.negSucc 36745464798, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19808439313, Int.negSucc 26334226844, Int.ofNat 42832300114, Int.negSucc 33884936168, Int.ofNat 51863613325, Int.negSucc 47709563134, Int.ofNat 64668177242, Int.negSucc 64849737873,
    Int.ofNat 77349198350, Int.negSucc 80210962100, Int.ofNat 84025142762, Int.negSucc 86799522320, Int.ofNat 77843506041, Int.negSucc 77626026562, Int.ofNat 53936726067, Int.negSucc 49806962138,
    Int.ofNat 14087603685, Int.negSucc 9636780052, Int.negSucc 29452413716, Int.ofNat 25470927298, Int.negSucc 55958398925, Int.ofNat 33814489274, Int.negSucc 47922814440, Int.ofNat 6283452446,
    Int.negSucc 8129743924, Int.negSucc 37540445381, Int.ofNat 34012170081, Int.negSucc 55283978032, Int.ofNat 42840955015, Int.negSucc 19345034839, Int.ofNat 13298990756, Int.ofNat 43521889778,
    Int.negSucc 18171874075, Int.ofNat 66348909413, Int.negSucc 14917124600, Int.ofNat 18434657490, Int.ofNat 11923241290, Int.negSucc 42568904340, Int.ofNat 18140412080, Int.negSucc 35006136014,
    Int.negSucc 14668964095, Int.ofNat 24321419625, Int.negSucc 49912263730, Int.ofNat 29407369789, Int.negSucc 18041897053, Int.negSucc 25933694289, Int.ofNat 71473815229, Int.negSucc 6790509935,
    Int.ofNat 48270499282, Int.ofNat 39787897173, Int.negSucc 68774381516, Int.negSucc 36745464798, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34871095445, Int.ofNat 71692181350, Int.negSucc 69145630877, Int.ofNat 69675318099, Int.negSucc 66754162254, Int.ofNat 64491225280, Int.negSucc 60925079634, Int.ofNat 54175497208,
    Int.negSucc 49554690825, Int.ofNat 36781142714, Int.negSucc 31265339147, Int.ofNat 11856047135, Int.negSucc 7207758292, Int.negSucc 17645797494, Int.ofNat 17152080327, Int.negSucc 44037603507,
    Int.ofNat 31898440246, Int.negSucc 56069784256, Int.ofNat 26391327682, Int.negSucc 44343939076, Int.negSucc 2447776686, Int.negSucc 9959794004, Int.negSucc 41407736679, Int.ofNat 29835421999,
    Int.negSucc 61746294094, Int.ofNat 48271108970, Int.negSucc 38105811191, Int.ofNat 30142169629, Int.ofNat 22112313778, Int.negSucc 8508844770, Int.ofNat 69851498368, Int.negSucc 28619860622,
    Int.ofNat 54278677291, Int.negSucc 8335364350, Int.negSucc 13220306802, Int.ofNat 25316053539, Int.negSucc 53590668760, Int.ofNat 20725677152, Int.negSucc 15206039203, Int.negSucc 30766755787,
    Int.ofNat 38754937995, Int.negSucc 60733174789, Int.ofNat 15345809901, Int.ofNat 1535676907, Int.negSucc 33002552760, Int.ofNat 83491522642, Int.ofNat 6046636168, Int.ofNat 28398848629,
    Int.ofNat 32732851092, Int.negSucc 63646032755, Int.negSucc 35358843485, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12694168575, Int.negSucc 20640350352, Int.ofNat 24154356139, Int.negSucc 18740648635, Int.ofNat 20680266770, Int.negSucc 15564848849, Int.ofNat 15797819539, Int.negSucc 12641342739,
    Int.ofNat 11294866578, Int.negSucc 12743143872, Int.ofNat 10159129340, Int.negSucc 19781785870, Int.ofNat 16142780741, Int.negSucc 37502235065, Int.ofNat 31980970298, Int.negSucc 66391784122,
    Int.ofNat 56125619792, Int.negSucc 99408557463, Int.ofNat 79462600460, Int.negSucc 119592548744, Int.ofNat 85738131923, Int.negSucc 104914822059, Int.ofNat 59912610044, Int.negSucc 43866915320,
    Int.ofNat 3552655943, Int.ofNat 44755344964, Int.negSucc 54737993594, Int.ofNat 108820197931, Int.negSucc 72689746094, Int.ofNat 97636916023, Int.negSucc 34672085534, Int.ofNat 20630771141,
    Int.ofNat 16893176151, Int.negSucc 36514796366, Int.ofNat 12391338131, Int.ofNat 3183361496, Int.negSucc 57924802431, Int.ofNat 88298578520, Int.negSucc 104417660612, Int.ofNat 71644916046,
    Int.negSucc 35905647960, Int.negSucc 63329899409, Int.ofNat 94968282586, Int.negSucc 115957805958, Int.ofNat 121166572743, Int.ofNat 381658316, Int.ofNat 6814746819, Int.ofNat 48156772076,
    Int.negSucc 56672582702, Int.negSucc 32739669893, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_6_r3_e0_M : List (List Int) := c2_HH_6_r3_e0_p0 ++ c2_HH_6_r3_e0_p1 ++ c2_HH_6_r3_e0_p2 ++ c2_HH_6_r3_e0_p3 ++ c2_HH_6_r3_e0_p4 ++ c2_HH_6_r3_e0_p5 ++ c2_HH_6_r3_e0_p6
private def c2_HH_6_r3_e0 : List (List Int) × Nat := (c2_HH_6_r3_e0_M, 494482339693796451)
private def c2_HH_6_r3 : List (List (List Int) × Nat) := [c2_HH_6_r3_e0]

private def c2_HH_6_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x1390ce70ac9218e3b940 0x2dc28e0c4fea27941699 true 0x3ea354ecd19293ef3e06931056771d6b9200e507f293669a49ba9100519fcbd389000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102a299da424d7f262a62e84ec224df23d6a59c7c18ae60c6d8fc67cba1d04bb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c1db67feb1db35a0ddd9ea9dabc9dd9e3ac707cc8f4aa1ec17fe66dab37e4787c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000243a5c41d7b4e6178654c573c8c862bbb281836b6ee8fe53225241d8c37f91e4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002773e3cc0818600e12f4b06620f5602067829439b2ab326d15121b66f856a1b7a9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce41f6cd238086f1aa9dd48206a7f40f29596a6456a32920bab667b4ba9c5a29c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d17a558f21b6f15f512fe06e0cfe8ef4c73e28a766c8cdd3f22b4b7d4bcdddd5e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf33a63090ab1e318b621362c1a5b2d1300b47a633cf844cdd7ccf565c1d0b58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d57231447d53ab1f0048516cf268511817fd4d737de1e5a5ab8ece258e4f2dc518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001edf14cd8f72e28bdfe32a134aa1eacca93e3f1e2a3a87d6a496c59e5668bac92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e27724d37a8c338f586d40fc9c89fda0aea5ee3b6c8795cdace68b40d8d687ecc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001423fe32e6c2f73c6a9bb31c4a92a925b79c18318a56655d390f591bda6f8e6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e7d0b31c70a7b1a2ea4a1cb5dfb2c75b7b77db4bdd548ae923c37e59a4933550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087c620fad2b25dd0cf56dbf94f651443bdefd242ba0b8a59655c3fbf12b1e9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ca2678d60aa01cbc901e92eab58ab1d98d45b034dffaa674e7bffbd12ee9050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002731b69de2b46ea62db709708a2908f66a62099be83f89786a28baf173ee58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebb40e8a394e8b06da149dd5682449510ad002484e6d99103b16e5f74584a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081468f8225ea760635b145895a2f11020b0c7a5ac49730b139e2a54dc18bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218eacba8dbaaaaf743436eb7ae7b4ccd0963bc4964b96f6c9a9792692c2580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139c69ced5f3b5266779dfca50675f997d4a2f4d9f30494932a0fa280f8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e6346b5670fa8bcd202a8147ba417e13c1a52ea43642bf8ab545caccf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023cfba0b3e4ee903489cb87ee163a2e683d98f76dc5df55d6517c9ebbf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cf30252b35913b0391e00913fb82ecd9f38fc5e139bd51eee7e78f70a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003202706bff34a06409db92d693d5798594fb9c359a1c49f390388dd28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fc37c7806381161788f546ffaeabe46472409b2a9d613b2a855c873e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360a54c93e1d1c16deaa7938cdd99cfe3d7c76023757fb20dfe007f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000411195bdf7591702b4498322cc47dc998f0cad2979e56fa0be71cee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d8dceb523627dcb33a1b3ec104fc3265dc014bcb40201a2ef0fea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0617ec38c77fbbe37a74d0715dd0ef7cb0a1d1222a7d142421990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e19b2ad3374badd447632d84a4bb3c72ff88438183a6020a0f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000158e5bf60f67b077ded7f87848b11261e9965b7e53133535cddc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9e61b40fe289912ce20c32b1ec8d8982395a6a43be5469eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c9668bedbe5dc58eb74d9f7290f205b783da10ff503b27c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065b5977b606253e7bca843104802b37bc63af439540beee3400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d6f8703418fe6b4e639666a8178b610f0362303a800269e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002054f277e3f572bed26caa533ba77612f45d26604d8c7a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9442e701a0b6a725670b885fb4378541b2e75b9b3df44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f73b62aa677a38e1fbc50e63f8889d45b641d293d5f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e33f3d723e4788334c844f204dd3950b161193b1590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180dc8b589f62599917373f1fb34bbead9e56b549bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a8409b9018463d2b790b5d7c72946ec32e40b794900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036b942cd7c840f5cf4d02e8632c0ee1a1395f30800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7897ba1d36de47cc3a3e1d32345bed16cc75920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005baddfefdc1f2969577f88e8d921ce326328140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2d8d4323b0ace2b4520390d00e8b1b2cd0be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d99ba8b170dff869f668187644294de61c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6bbc2ce305c47505c7033a437ce309a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005968d3669a3a2bfbea66166bf71fc102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084a5b26b416a04d60f4bf0d007e7c92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e6e05e7d3e82bd972d447c4e202838000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff0d5f15a3313ea7d3cdd71a27ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d832272fa19367195d29bbc173800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086ac51fea8bb95118eee1b03a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a73d55aa64fb0b06830534b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bfb915cf9cc1a8588c19c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002215041f1353b3e6b7f5 0x1f51aa7668c949f79f0349882b3b8eb5c9007283f949b34d24dd488028cfe5e9c4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089b987308025341eb7f66d60e0bf829b9bc897fd6db58a3438fc5cadf8e367324000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144cbb390a80628427b57fbbc2865416e0fa810f6afd5ac38e8483e1b2212555932000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000646cb4d44fb91aa18047b6a2c73ac29981bcea7cf6c34f71c9e387ac7a1451add00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cba12841f64d894da679c919b09c94064910e2b56331708cc3ee1fef376d5362800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ec401b5ab77564f5afae32e2e499766df9f22f5db25db36b96cb7f0b68b015280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000530002bda5a469a83d75e04245199021b2ab953114cb13497fdf15a8ce45f6a67a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f9a9352556342e8de4c561668226fdec51c02aabe1f59a547c59e77ddc326fcb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f57d3680993b9d491b8a2a15c82ce17df4b1b502071d4a63afddbae42304c1b6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a75819f2af83cfc629f8a393ce1c7dba91645f16d89eede6b57de4cb897f5fa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e35dc4d8f6dc5a61b91fde098f9010aefd562da20b73a62de63810ba7e779ffa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbfe8c7630cb05fea12ca0ba9978bdfa8c66aa00e20edc071401c2137b072e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ac5238c8faef502d3d3bfd64edf1850241c23aadf4bde53c79f011c94b86344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c41e6cdbb21d5cd1f6c741cd811b225020f6c27db83ca791fc3c3029407d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f16b9ee9610b411b50c4131b0c5cde60bd2cd8354b6cf8c3bbe5d2d5b09c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128588b2cf8c90fc448429dc5f5946c7c894aa0b0f407ae4b2cb68a035af7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c319e6173759ae32902962a16749c4824925c3f4409617c6452b8fe8a0d2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000343cff86c914358ef64af9689c20ca1e24234a159c49fcad9c5546cf25b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6555bb872b8e597913b3ce91bc0e130e0dc4944a065593330c90c16adae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006db78aeb22507f943b60f02a5e15453e51a0078ec8d68567855f7f15624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001139b53e24abe6963f65ae0e8e15581acadcd95d3f78619ae9985d0d6d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aee726e1236c4e366020c5dfb95d77624116b35419aa56870380747cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001430eb44b04230fee176339ed012e2b27ee0a3472a9b969924a68d7db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6975bcaaf89585f32c5c902ef5541c790a966fd7b0f85aeeed9340e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128cc72931d882b18f6b5a5189c66208eeee2f8a385640255dd12baa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cca533a71e115807ae61b27afbe7437cd50ee16e708531a04ca495c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d74ecb78f4f25f1ef7864393c0e5bae328ce2a2217bc907ca6a22800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098ab2c71faae7beeb61e82b315149807a3d5647bd56299e7562ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007be55757f2307fea0026e5cb033f011d8de67861577aef6c614c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005963eebdd5d9f78eae1f96f513aec386333c4e298d987a807978000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a8a90711dd30b6282cd172b9bdb1ef85275ae43370e03f56e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002917db4f003cd647ac1bdfede9bbe57d4e3de7c20500f20568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149306ddb0e8492c6fbcb5fd936ee122e33916cfa20928802800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecab8446c440f50fa4f5b2c6be351cf4331f8c4e3ac40548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e8f0074d90f1394f42b83a79900bc7ac877e6fa6e8dd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000425005484027e7085a30837a9ef78742d5df29dc57963600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001554ac3a5ead982596737a0b2e016a1ffd056b40355168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e52ff10c7510e84c98a28556ead502b8ab90611869800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bc4550e72fe54db23c3b1a54a5d1757b0bb91b0a840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a2b4a1218e011b4629029e389f419b4d31eb26660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc5ca26809406789db021ada9f97b546a5d948c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b84caffc7e17f0ba310088267619f375a6069800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb35188daa79d7b89772f0a5402d49b7cab5ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068cf68f988f3aca54424470b7287ac4c43e8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7a43653ffebf68133ec081d0672820d1a78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000683417c6957aa35f96a58dd4fb100d5ef200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b30511621548eec6918b2dc591321fab40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004494382e4535339fbbce91a82eadfca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000560e16b0a947a039f66ebe328fbe7b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4187948e6a86f9b7e13c6314c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000165a09eea2c04d7fa073722a251c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056dedc2aace7b0e2de0fcdbbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d1c80a62072652732694d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056f43ec77f1091e7fb6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025388cd4ca0c31f443ce 0x469f6c6d5a5e03832d5dd3674e57728ed441af55d13248456d850ab219f73530dc601de22eab915659b166458aa0180e37d25a60c1 0x20a34855006fc1373c02113b748673c173f07a6fd3478080aa6b2a11323d0d182c07cad2c068fc279becc06361515ffe0cd87d585e,
  BSMonomPM.mk 56 0x15041bc009368703cd13 0x2a7d78ca9c22854a1990 true 0x97c0bb34d049a3f6e8114e8473df10d3f4be59abf0cb7543c2d18eff38d3aca45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134467ac32adea6e7d7656e43b1dad6d4a47449e7164564c2686f9ff05c4b5664ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a0df26045340346b628e0ba3aa0aa41c26411e077bc1178a6c8f51bdc6fcce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000647c1cf3eeea97187e7b821573789170e48076e0d5b2f7396c350bbfcb4374cb538000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301ef42a9bbf58e59fa205a9d36d0661dae6ecbe0991bd6f3b7167d028c0124a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c95cea88017ea2810640e7ccba7bcc1ab518c01a5b6a9d96eb4767fda238d2774a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000901a1537e944f5b36c7d7fb008d0ed8771b7729fe8ee5f45a322f8c161bd7ef200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf23ba9d338bdf5eac858bacf55fbcfd4fe3eb0058bc77daf872bbded51fbc3ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4d12b66be33949cd04d18be97f36da47aa76f038bdaec9a82b909a0d106b52c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eb450b961254c5bf62e68a6c7988a0b27864edbffe9cdbc9ff932e36616f37984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095cda3006332cc37386a05c274b1e2abe4509302abfbbd3eb91e4ca09203e690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003259803e19def58ff19b9941689a61c3a6036408d832705ff466f754aab13f13600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471830fb4913d8494aba8fa656e734f52b37502c259617611ff06fe744fa9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc7ef93426fbb0dc51ce14b292348acd0b5aaa05c928abe4bb36675a67e1bb70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001697f2519aa01fef43db9908ae12f332d29cfe476644adb0eba357e06567c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4df52748599613551c91861bbc6f3d09abd81dd247973ff7389222df18881000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c47d1ad4bdb8648b73c218bb12c6888b0963582a397e4ecf94fb93092f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064931a086e1d6b2a78ee3eb20076aa8d0288846ffb309491614280fd22e7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d22c091e48295f3c643f2fb5f88ef338bf399ffbe2a7802f45a2066b87e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b07127b74ea187eeb63caea69372303b0879410eb257af84bd9e69f816fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019860f2808634ab3e8e6dafd1da0ce6526159e15071fa674dcc9f8d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed97400dd8365d6d8e3a55d44c6c25e065a5ef041d5241b3d8edb073530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025bcb4b0c2f86dcb19bc1c2e13f848a81a1daf1fc9be58c1897f3a3a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f86a80092d653db06b67448943508c35344f82a6a834cd6eb02b7de498000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b0c0b7f0a2ceae02789c5b19fd9bf202dcddfe22034cbb3c1124510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb42f7d22fe7aa0d95299a2b9e45fdc7d4a15958e8ed1f6d842e4ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026423eba21d0fc6a3c9f8e0343667d3872088968a11b145bfc449e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082c14aeb6bb0ba713246311dec0961aa8335fceba9756094c2c4370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa99ec0237399f1d15213cbcd27608f107639299fa19f14f67d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000423c33f94a0d0b8928c703d2627f94fab6eca626e85b704de3da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9defc16f879ceb105cb2ac1dc6080aaf1bb9486ec045f6a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a6290a207072ecae85f232e5ff94d7ba4cfa88c89630b79f18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064de5684d2b4bae06d7fe4e6ba4802031c692f6362c90c2d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a7cd03147554d86b82407df56d98f5b9f8cb91d9b29cf5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221d769b5d6ee1f44b78d77480b0255b33d5863b31727b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe35302eefacbdc2ebe79f675b467923b9cea14ff7b60e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fbd67b9ba38bbb577c8eba0dc15c6c79dadaba712ae8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ed1a333eb8b3455fdf17af0539b9153ddb2d4ef0f6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1fa4e5f6aea57f699f872a83312a5d60f5f40b2c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d49fcabef66e797ef1f8b93d9f45021057084d755e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000475684fbe9843b63238bf9db3c6fbc103a076ffcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f0a71a06b422bcc60f3c7b4b95bac4ca92870f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808ce7ab0cf462c758b36ac38950e8dd2c175200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019cdc2db166b903b0d0d8842332738e1d9a28400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3d5e38c67efd73fa8db2b05ae7c811cf8b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a9c7d68bf5b3133d2a44582da0b7312f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b2e649f8b63e0fca35b08c5f981b8560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a97f2d2cc7541114c258212d744fd188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047c0989408cbf851f93a6d2664256a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000332ec0bc8e3024ef8c65f4d6db7ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131512ce3500ad7f0b9b437859cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000804fa4a753140237162a2b878c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e30d3505fd50e532163a94700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007450a537e861d89766bc1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0aab9fe2e031493f15 0x4cd2eb9e04945687b908bfd0fe2273d72bca6a87ad2b6ac66f6532bd419428bad0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093d8cf1597ed7d4c2f79927a59d8ead333fc5f915bebc5e05fcda35f18d88800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330e664c03e2ba585b6b695c093d95009223242a4077d3832fdd32b2fcd4040b646000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125e6183df1ecdd3478cc9e0c020f5081253b92f6d7f5b25dafe86dc153c92d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ca18abbc8303ae4e0c2f045efa85c2a1bf4b68c3e5e9a7225017ed45faa101009c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d97183d6a30f47d8937b61ed3e746ce6697da98f437db7c5a217bb67f8a9ef500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db88fd4c4ef77fa60539442d91b052ec3f9a5bc71a24c95ed9c77794841686e49c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6ea1f6c47d4c5c25e67b55cf7587d7c2164834cfd9a914e0baf526de10dc88b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abc505b15637033022d44e67dda82adc90882cddf70d57534eb715093263812ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7330dff0f79af4db4030ae90cc1a5ede3115fc5fede2fa3790d411dd86b552c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053f214d3365038b79bc817c6433c9fa4dde7044c8f512e0d02ad5b500eb915ca2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cea8288b8d6bd61f9a6c07e555ddbd48e37de37be7c94784d83608b3625cea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b84cdb2fc6e6eb4428a8c7add40bc4d323a0659984b54ddbf49466a775e31b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029fe68a56c738d909386dc55e0e0c49cadf9cd8e36a9fe50b7d4d70c4ef3f58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065a54e1e80c6c2bd9ee4bd67b4284345fc7e45f72b2d74d94c51a29160554b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b221b34c65ece4523d6ed2779072deb1cb8612012b0e1582e5556bf63232e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111bb4cfdd2c37c5339ca1db8b1f47da91b7bcdf7de127d002742d63d2eaeb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d4bfd07bf9b9ba7ca1c827212bfbc025fe5e4a200ca7d8ef4ee504f0e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022740632ec6e0e3833cf7ebaf5384e044c9e004522844c23f803f7fdf9ffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bdda3db3475a8c4d94dc869c08bfc9cd6c32e18dbba7fce685bea10fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034dd44e3e105223331dd818e2814d7637a7b05b141b4c4b98fa56099d9c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000805479f6bee1022c92117f9ed17c331227b01cdefb1fed06c3c26a73500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea6cd5250b0ff5a0ec8e8618888b4b39169e1b0fbf9babfad16e2f768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a66a5dd7d665a91bb42132ada07022329de45786b6e79634e3eecd330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e77c9417b95841def6d82b27a91a195ec6b2adca5ddcf1f03bf823c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a764d0a8b5f5b6d55a9138ff8fc96cfa64cd2d2d21d29c307ad183400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029fe5777d2407175ac220b933959d4610c568908e463b94a494c72900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a969b837125f4050243b917fb8d66fe47c815ad10da54c4c1d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f8a65c81be799be1cabad864be13fc1d6f39b18a738720f73ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515d24086604b16863686ddc59008e00d38f734bf8370ec583f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac5a237b46064ce90ea4bc6cacc63e02a32d355dea77e1c19e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002792400686464661f9d6221d4ecbfad6692f708fee9d4b6eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ccb6a558ed49c6146ad8e0514c9e27897c369fa6d2f1ff5a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1f814ccdbe97339f50535efa5527842332cca331a68ce40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bab27828aebffeaf8d47d656ae1fece801755be95765a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484bcf0a508daf4f8f309cdfb7b22f6f2bcf406096102e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e45ad8af27c7e5355fd57118ffb8fa82cff93593d5980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010baec57b93d6076c839a06307fdb8194ff87f5067c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009347dd11dd90cbac15bfde33697faaa0d835b16da0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f460df4332c9773a40cf70f0da3347bf6169d63d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c60d64905fd712642eab83ccfa86dd4d9e2ebe34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063b7e1c43acfa8f27ecfa91686546954b097cfe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018e2d3ec0dd27383fc57437a09f0599a0f996dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009804ceb3563673fb4c1bdd48d9c4f02c6c99e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184f66d0e03d559a34b41fc318dfbd0e8d9f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f9fd85a95d7a68d21df9296c86181276700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb73719d7d758c2336ba8c9b361971f8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b372cb1d2fd453f11f60de131c6194000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006424a4e1c7b98e7dad124a1a12e3a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c963727f8d442ee84ba7081446200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001640594412d8333c35aaea9de83c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007044010677a69d0d7b96fcd0d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002477d7b289a13367c7dc9968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054603849eb2fdf4a17d5a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e9ee9bcb1785d2520e3 0xab6ab64373aa8625066a674cb5f93571cb4055cf7884ffb12554d63ecba66a320c12184fa9279c3ad3039bc887423e95121269a461 0x500e50744148733adc86a634ec17cae9aa5d98df1883675ba13eefa14ec962d1294ace2373b7e7fd022e2cffc9718d606a73a4f649,
  BSMonomPM.mk 56 0x129408e715c702d7eb65 0x258549a17b58f0bebce5 true 0x7a86668efe104ddb6baef29c878c4daaafc05003014c134068c1c95054ee6e04bd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fc0435acc6bfa4d55219861d63d03c4292aba50664729bab5b9d03e254a9f2ed90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efb2ed4364b326b61ebe8a073596df8277917e2c9ddd6220da2f05384e9eb15a68400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149484fff78132f505bcfd26fafb247c15656be18f2330cdbba661595512667f10c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5b6225381cfe2cd229173e5568d6c570964abdf45b557fa02f434c4af80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fca3b4731fc20321ef0f8f83ac3b1cbeae5dbb9479472a2980027a20fc26df7d4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d36d34c61400fe564481b9b39f568f1bfe2b6a8f362062dd89a86d4ecc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007924d73f752e20d1ce3b851beed4357ea34bedc86d6050b82365526b5bc1840f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354e708e163b0e0fe4e08a495308f278c49f4043dbb4e6f4c4d223843ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026fe4d941b1a786dc8ee59bc0a5d1dfb274bf77f5d6351d9b8065f81f22eae0a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000485ab764063e6210c0ae37d98e45c2786d57c8e1938867e6affe3b5d59800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d8a2f94e9f820a930d03dce45c81ab711edc576f9562d4f529cb89033c45200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000366bd73e0e875a8d54139f7c7670e92d8f4bd477fd19ec54c33a5686ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176f4b932f41392274854eb31304ba36cc84a10e63463131646e1ff1691c93c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195af4d88cb8896b492085ccf8f436bf355f141fcc94e4fa328ef2ef380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e7af9d5ad76bff8b50722d826bdb81f1442d7a2a30e88aeda23d4d9183880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d98174f63c45ff5ac4e9c41faaa97afad16f2b626b660649097a266000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004656f242d27eba410d73ef17bf412be2d543238e84861e96373918f796a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b16b833f0824ddc9ce5f464df41e08300c527be90634e19b32a3ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000525ae999f15f6ab014a25c195b01cd61e592eecc976f184ac95ea06cd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043526c73bd4ecef5b16573446b5bb2a0bcacf692f6e61e65ac458a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b57e76a8764dff8aaedc629137af87ddce4b31ba8c0474e0d4375a3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b5ae8f35b76f12bda587ee4b98b59863f1bfbcd4e67b76e6f330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363682c5c2e6d75c8ceb596ec09d54e32b80bb241fa4bed9381125400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9688092faeb628703503520c3501d275e08acae0f1ae10a91a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec9eebd9681e2a2b2b1f7307d5d032ae0c83147083ec2bf5e4fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b04a6e2ed2b22d7367295a0fb7a17a74ea0ac2de9945b099400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcf5d2ef2fb5125daa68ab1fd4f7c046380afa5c2f15467e814000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008be0e7c69ace199f4fc5f5d6f13f008f6fbf22c1e9f891980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e18f2d67a07415f201e0bf02608f39389bda95997e17fe59400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054ca82ae7d74d52fc167e37dadd368eb4b9cc1159ebfba8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a1fe0c8b509c9c08cfb184e46c256b800b2276c20251fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000272d503be5de091370e3489873dc2507faf89c10e724e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a749ccfcd51a427332dc25babba49d34ff4f2733193780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db3d6dc0195a2d0a582735a97afc340258095578d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c44f5f3974e3905d831e7335e1e1c58c72a501bcce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003955b29f12e4be9943d1fb408e0c114d7e8e0cc3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184d346cadcf3f4565d37e90ab65ffd349b8022fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aff11bb8cff96b8a18b9f0d9f7eb225aaf6fb580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000232b447307adb7cc51dab3ff07230ebc00ccc9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180989f96033f35a53d1dcfe83ef41d0cef7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023bc7c74f28616a752f11aba13ea001815b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023d10a4bde1a8b5b268a358fd07207bd580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180abd96eab7ce20091c623d7e1492c11000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f481ad2744dcf9b76a30e3d91f367c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c7e34749f37fb1627e5cc0d45e1f9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123e8bd872d0e4edcf709264ad3c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212a33a1f23f015ece9773e4c848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476dbb6cd386b405f00890ffdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c7c36fdb4d248279a9a737f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bbd12fb9e5c110377d47c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab9de058a694ad60f31 0xf495bac1a5868e142d4ba1d0167d2232fb404996fa10e337f72fce37021ee735aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e68dbfa5c699e3893c22bbbe2188233a9f62daf55c5db53272ac9cecf5a18d650fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b5a454011170e7973dcb1b4130a0f2bc07e1000bdcf09e4a06a12313bcc345ac65000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001310ebe2cc69921efa6ec21b89fd89ec57aaee9d9e1536b776306e188900ccc8d49000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036776a642cc8a9cdb63480a564646afe02911c4ae040a07f6ac9ee0f660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133a3f3f5d17006d77cde08fdacf54ae70e0e024d9e74c73aa96dd59dd50f205ef88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cc618dc0f4eb4e269cf8cd728e1f8d7fc8d40fdfc7a6ae708b19cf6c9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8948fa6ef233dac01ceeaef33803b86e836de38695e9c5d0a8451c9fca5be97c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022aa27aa61b67eacf78e957fd4f3f17a1475686add2adb91958354e0dc500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047fe0d3c364944f5187e89765d5a796ae6427bdcff2443456cfcfea5baa5cb8b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000437f53d5ee3a3e83343df184935e30d3154ee3efa8820746a3355b3d69c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135b07268544382cbb4d82597b2e3064b5fe989bf6205995dc5fc460a575ed3980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004300274baad939f9d2ac891efd1df14c2835cf8f4ce90ade34287ca8b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bcc9ea32152495134210c973482750d12533fceb983ac0daf17daf7a5148730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000273d304c0004fe794f9493c9784de0f9e552008646e59b2accb42fe27c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088b2f59b98e0489e59b001cbcc255a1d2b9e1af283a67731d989e79fbd5fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecc27019067acc6896f7302fdbd4bae66e4a943552508ebc35df74d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec59dbb84b08fd8cef34056671b69692b191faad824681b3f96802a17df80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ce19f011c5a7b02c29869dce615d41fb211b9ba6914085ffddd0ab80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a2501a7ed75bd188efde930cdada3b6ab559c670bd863d3ae081d78d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1adaa9471603c576a0f0b5bb2ecc217673b49f9caaefd02ab33640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144cbb73df6a65c057afa69ac9e2a889c42f162ace3b5a18f5c0c355d78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a3a7443400d8d6775bb498ae965e17a2ccefe35d946e89806c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001075b8e69c8fa41a1751fe09f09dd923104a377ca7fece844f1eaa538000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256fa9856d1d9dcd7abddf1ecc772a90e21a17a9ea38af01d2ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a84f17c3bb6943be992b1a3d10242903ad4f84580ca1b9f927c561000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb4ccad0fcc6af4ee284b7f21088eeced9724951c6ae04fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054f4d312f0467d080351e5460eb35b72d1399460a68716bea65a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289a52377b02ee0e07210bf08be4964388d00afc24847a4700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d7b6dbed0553bd5c4e5f8acc5f9b9cbcbbd4dbbd60e5d0c8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c28d08c5fcd124adc823a02154e83affdefe833e26c8cbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a99442e901b8c78d798883f1b3cbbed1bd86285810820e1980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee9393a35ade5eca05f25f9063961d2bd02c07a8d91320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002973d15e9cd00258dc3953523093779513f9f2583fb63060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006005319995766a303c28688c97606973ea4097477878000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d2055b41f8adcdc58203f2f9c26456cdb9718662e79000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d189ca846ef1f040d7523ae1702c34bb93eec622c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ec4e35075561aef5c7b4a4aee69ae38f740d9bac60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689162167cfdf78c89bee95ecfdc5bcb524c80380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e782dceaff4790f66411d9e3e92b61903f0ac398000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100656e3935a2d974eb60f8e81e4a59ffb11a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252b5ce0eadb9d142b4f5a17ce52c1ca310d04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee41c8a76e536decc0d5449998c5c0df128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f01ee70195e47a21ff346c781e1b26d87200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000251d1bfecace4d0ebe4f0bc3bc06d5174000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001073d2c0fc9240b5ccd2a0a155cf7f11800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afe204206bcd2c4a057eba75e9b248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f2c79fd490c909bdb3257711ccb900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2b0760f308978c38bd93a42e14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b12577131c51105d3a8680379c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f566c9cd642db14cdd8337000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078b3eb3890b7141e6b9fd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001821c6fe8146f5be9749 0x7f917a97d5dd57140cd51621904bda6b8cb213b6a6e273b5d40c0f7e00a68e50ef81bf5d7294639449be7a1cc80108f0a0a47eb15d 0x1139b23445cfea4af27e8a200ec8cd125d8d4015d0ace22c3fb5e1f684cee31236392cb14b730d75fff1b112ba2fa1b4b14887c0851,
  BSMonomPM.mk 56 0x1139579aa0c3e395204d 0x20663accd3dc7e0be583 true 0x50f8ba452f4371cf69a99e51b69ec95a43ed163d90bbc383bc87a91cd5887cc8a020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034f3af19f4beff5a5bf1e5c20ce1c6a9e30860ce715ff1c967b5cca91389e1e46da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ac0e650147512fb1b5b5d27900dea0d0c9fa57f0a24c71df9762bc1fda3a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fe7cbe5ee65ad0b76a87537fd28ed64b5f423d7b792bdcc9ece112633af4c3ea84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005400fba284f67bdc739b942d8b2fae83f9e8aecffadf850437025808a96c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcb4b2cc153b59cc56219dceaec4ef38137556c5ceb772dc5bc43f7123c2cb37c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b3f74659947d8c27ff5889707824a58a7f64e2add15b7acec7275f386e03d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa1ff7055bbaa4f0bf5344b8b5a6e18946168c9ef82e9564c51c5346e801346b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002381cbcd16ab0daa4b02db1576cb7c8f29618f039711cc5005156d9380863680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051f2884afac48aa49fe9be7ff954afe460cac98973807c456f028939a7976136100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020dea4b6e8c1ea3cecc08b3e5ee1b95d7fa6c5e0900a054c1e24729b9865fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7dc661bd25ee25e91529d7daa5946aded96268b24f87022856e6d6df803e5f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128a3ca4afd1250c47d3048a7be2b4cabe23f97094c2a40bac4f873ab78ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000608c32e767cf95cdae6c55724edaab84a7a5857053d9de1283ce7645f3601e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e1443f29a7106eedd6b8d30a3d57746b29d6dd8c8966abac1e6537b136200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100b1bd75ac220ec82d1c5b8ace616affb789f4631be0da165f74bc578d4668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c504ad1ca501778982ff0c4cdece68792f35c574e74a968f322b02f40e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001feb1b2cebe9e0bf59acc5a511e3bbddaac42f3d77eea1c8a851b11864026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053cf26765c4c33b41943554c4f926d7bf194d772a0f5c0c47df1f6e4ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306ab6b8987f68271f347fbadb8d454af2ca8c16e5312a6b05de8e2bcc5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b74a974dd0ac9576e8bdb15108907a2f1c60026214f124b79d5b2dba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c4f1655531d78c031cfcbee285fe1b366f67b505b98ea217d6b25bb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e0b11f1e44863cb686e126249fdceeb396c33a8ad1eb516955aef20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033f3451041bdacdd716ab8f77461a5806a8bcca8dc8c50f7f72b5e924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c5dc0cb7b1be13f9a942ca391e487a48bfe67abc6a2c4db0e98f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002555fc18d1404b285e351ebbf61a75610920e24a560487e2a6eda540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001719a66e4235eeef5b636bc7c7d8a34031c2556e626c529484bb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001523b888925617125c9bad54c3560d263767b666ab2ef60f9ca4500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000116bd7912cc311483a9800b3a47f63b3c6b6a195c7b042f28428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096e6e9edcdb8e63526ff56f13fba2137e9a119fe5dc944d7bfa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3868eb1ae9b4e31dcf72c320394414cef9be2bb8418f2f8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e63864dc5aacc328f08155452ed5ac730071e6e204cec078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a89015b9fff461e243dc3a13b17a9c8e8a3de97207f950800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7b3f3145eb43d5d855a4b4e496b582e6798bb3fd5bf09600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a4392b96d991fe1514c34ef8064a85b4e3fc34e83d3ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310adb80f2db1f450d593fec74fc2683e0f8dcd5aa2828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000716924ff5d7318786c045e3206cfb434f7a44f5ee4b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e8bd2ea9f0426742578a18cae0bef3b9d1afb87950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001719becbf8701e37b69df1260ec7169cbac6074df7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3b355cd428ee6252223d0481d6ff063d4bc6804c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000379822d66445e744966ddb5d0f29dfb35806f63000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001544c59551928afad8cfca3f61907ce9349a09e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fb18ea8353a1185d0f8ed89b7d2b20b2a238000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014af33dae2a073109d4763a99666e418c25a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000705a3c71f4dd3c83e902bbe90b16612ad400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3e0eacdc3293c47cba3074b95fd3d314000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000539ec84b987475290b696725e8ac9b94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052a468bf9f9f8494934b8ba08bb22880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022edc11c16b14e63618b0b1c1650f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c6bd30b06246f99637ea13a80c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067fc5e59cca0fd4ed205cf72d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd9cc09860b6e95cb54093400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d79605cf56489f938573600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000158e3aeaa567e9659c3d 0xa142d20c3ea827370cbbf8b950a3ecfdb1d56a8ebf11f2eb5ae4f3e27f1533068a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001424bb16ff2e921ac34c422ac61a402f0837419353910c4cb6bc07e5ed3fc07be25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090750edc4a2b9eb5ba278f5db9d3d2f4276e4d7adebae2ccaf46b2252b315000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067647a3e97bc43cdf783af7a4b4d95a07c5a6655623c88093988460c3a45630621c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b371b28e89d945967a40d1edfd58421aba36baa86d556f01ec7205f1d6aec80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbfcf4ccd66bc793afdc4340e1b1cb2a90bfcaf426161f2e1a89975b70c2413762000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcdc97f8bf40da6a66c11061e1835b32e143c65dd537cbb7a3fef72f0c8fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ceaeca394c11c106681aa9c37494d95dac9148c9adbc35da72d70409cb4eb11328000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d968c6f8ef3e901d7fce06ee29b811f3ed4e1aad595c57420e326abd28bc56000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c942d3ecfc16dc5281e59adb733a3fcfabe8f6ef0472fe6d1d051eba8806f27400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024921e905babf26194b431ac1f359b19067f1cb8025040dcb4fea94c98dd2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030ce54929dd20d2aba1972127009eb6536808a400082e46be8aa13c546c9e20b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1e4fd4dc3faec977eacb40eb00dd50b1586a967ace635d2ae75d6a2be7840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2d48bd75573710df45af0107da9348cd8d31ef7fb2822ad7938383b3b3481a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdb5f46d8ed2de01e9f1406a1f901e339d715319fdb38d805f27dbe8a2380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028ddeada583bb41e693fd5a2fe57893974004853b1185c53d50dfb2f61f9109000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4b2edb787999c3c31feca6614357b39c89fd2d2d69ee1c6aa701317b480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dbc3abca904ee6f4cb323ef27ba3330e141e7156d3e2c116e0954b42dfad8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000caaa315115ac005121f3a6c064d9978d1d2b2821ab772c7fd30555cbba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2830c9239a985e48c3327c5bf09b2e0262f90f7e729b2c2bfccd75a497800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022d078ee94501de32ede552c1b4fa39ca0fc907c6978e66666567758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d86b412a0a8a291f8557ae7601372dfbf759ded1f848b8a14369b22ae80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ce169a217b2cef0017f3fd53f0ba287de330a69ea123904e631d99000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dff4ef2285a96d14afe5715b47b46ce7a9f1800611fd31b35bb4f7e6b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005792bd24df32a62f7c7fc320cf606b26ab0a57e016c9b43fc7f986a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b58475347e2583b86682d2eef38151ca0cf21fbc7663a106fcb2eb080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060c7dacac86978facbf61b5ff34f4074d213f60948926e7dbe0be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073c42960729f41e3ead8d0f12396a6c225b99f8c03cf089b5c1966000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052ceaf5a60ca372de524f5f0e742617b4ef400c285a9fa710f9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a319e19b8aaaf49ac6b81383b378a0c4a04df7570e736b65cdf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037138466a7f6713bc0ef6fcb7a4e865f617940b44cd536cbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001706de7e3fdc314f41b4b5f3aca02e5d389ad0c3a905db4469d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c7dbb81031c15560303643f67cd7de8c11b22dbf5015fa780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000723f1b6d5bf76c3aeaad8ae41dcfe11072f44890907a8d0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6d9e23df0cde5a37a863c60b7e688a1fa248def96ea820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8ad811788dea00c67796cdd76e4fc19a4f5acf7e860c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000387878ce934f372e76707a96ee4e6c623fda0cf6405e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005198407227427cec006f20d5f15515174eeaf77737d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d450caa73040a0ae1e0b62854b47c83c8dd7136c8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b670f51076fb891cbca949571673514e161ec086a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548de89617226ffa8c93e04b23a995458e2feda400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c71f1942df8493f00584c6103917355a2d34b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c40225e6da28fbcd9c11cd544859fc1b5ad5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016032ccd05845de91bf610198dfad999ad6b26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d2e9865352b83327a0cda49f5a8cecf25700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011836b96faa1371d9fe0ba4e03c1465c60900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000673c18d79c7c5826df9a8cea9c38303800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d9787faf5000e826926d368972f9bee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab67700e0dfa133ecbbf363b019b78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002994d1afc2c6b9ad44c4508268c430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110bc063cd5b8f8e7706c85aaac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006553a833c6ed31fabe5c030bdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9224224b8f02b6d6b639f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cab8e181a833d814c5d920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d0e5512f531206fbfe 0x5452018f809824cf057f20560f0731070a0a1c0426301c87c275a3d1e6e7fd37b53ccb92d3dddb960c0a489a50330653ec91cb2fb3 0xb5cfbe746378b31c218305d94a8ef73f23a1304e9cf184fb7bed223cd7a61c5366b23502dd3f9e6d8dbf7c5f12a01ad7e848fc26c0
]

private theorem c2_HH_6_hne :
    (bsSlice 24 4 raw_sep_bpH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_HH_6_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 24 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_6_r0) = true := by decide +kernel

private theorem c2_HH_6_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (24 + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_6_r1) = true := by decide +kernel

private theorem c2_HH_6_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (24 + 2) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_6_r2) = true := by decide +kernel

private theorem c2_HH_6_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((24 + 2) + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_6_r3) = true := by decide +kernel

private theorem c2_HH_6_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 24 4 raw_sep_bpH_cH_2a_uvs) c2_HH_6_pms = true := by decide +kernel

private theorem c2_HH_6_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 208111410730304690 = true := by decide +kernel

private theorem c2_HH_6_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 21755990097542132 = true := by decide +kernel

private theorem c2_HH_6_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 729681204625711 = true := by decide +kernel

private theorem c2_HH_6_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 7985172013777 = true := by decide +kernel

private theorem c2_HH_6_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 687326785546 = true := by decide +kernel

private theorem c2_HH_6_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 110286763930 = true := by decide +kernel

private theorem c2_HH_6_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 28231167451 = true := by decide +kernel

private theorem c2_HH_6_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 9506886978 = true := by decide +kernel

private theorem c2_HH_6_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 5497383992 = true := by decide +kernel

private theorem c2_HH_6_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6.1 852855611 = true := by decide +kernel

private theorem c2_HH_6_hj :
    bsCheckConv80JoinFast c2_HH_6_pms ((c2_HH_6_r0 ++ c2_HH_6_r1) ++ (c2_HH_6_r2 ++ c2_HH_6_r3)) st_HH_ccc6 (208111410730304690 + 21755990097542132) (729681204625711 + 7985172013777) (687326785546 + 110286763930) (28231167451 + 9506886978) (5497383992 + 852855611) = true := by decide +kernel

theorem cert_HH_ccc6 :
    bTube2DEq (fStageC2Chunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_HH_ccc6 = true :=
  cert_fStageC2Chunk_v10 false 24 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a
    c2_HH_6_r0 c2_HH_6_r1 c2_HH_6_r2 c2_HH_6_r3 c2_HH_6_pms st_HH_ccc6 208111410730304690 21755990097542132 729681204625711 7985172013777 687326785546 110286763930 28231167451 9506886978 5497383992 852855611
    eq_pURev_bpH_cH_2a c2_HH_6_hne c2_HH_6_hp0 c2_HH_6_hp1 c2_HH_6_hp2 c2_HH_6_hp3 c2_HH_6_hpm c2_HH_6_hs0 c2_HH_6_hs1 c2_HH_6_hs2 c2_HH_6_hs3 c2_HH_6_hs4 c2_HH_6_hs5 c2_HH_6_hs6 c2_HH_6_hs7 c2_HH_6_hs8 c2_HH_6_hs9 c2_HH_6_hj

end TruthMines.UnconditionalPrimeGaps
