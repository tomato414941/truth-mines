import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_bxc4_p0 : List (List Int) := [
  [
    Int.negSucc 3516063714616, Int.ofNat 7187574946540, Int.negSucc 6916481611172, Int.ofNat 5025785546881, Int.negSucc 1611810596673, Int.negSucc 1677887741830, Int.ofNat 3156542614111, Int.negSucc 2575092182063,
    Int.ofNat 1046430231191, Int.ofNat 171486007184, Int.negSucc 599691548759, Int.ofNat 485427046657, Int.negSucc 242470547230, Int.ofNat 83494296473, Int.negSucc 20557421206, Int.ofNat 3808917326,
    Int.negSucc 504360921, Int.negSucc 24025251, Int.ofNat 65006256, Int.negSucc 35276682, Int.negSucc 29864649, Int.ofNat 57686437, Int.negSucc 9045915, Int.negSucc 34701165,
    Int.ofNat 21718655, Int.ofNat 7598415, Int.negSucc 14372716, Int.ofNat 4945186, Int.ofNat 4035207, Int.negSucc 6241910, Int.ofNat 1511834, Int.ofNat 3641444,
    Int.negSucc 2619143, Int.negSucc 1212213, Int.ofNat 1893911, Int.ofNat 43, Int.negSucc 1038921, Int.ofNat 309032, Int.ofNat 522093, Int.negSucc 249576,
    Int.negSucc 266489, Int.ofNat 137981, Int.ofNat 140172, Int.negSucc 71578, Int.negSucc 73399, Int.ofNat 46321, Int.ofNat 36123, Int.negSucc 37529,
    Int.negSucc 14377, Int.ofNat 28656, Int.ofNat 2225, Int.negSucc 14983, Int.ofNat 2135, Int.ofNat 1657, Int.negSucc 1492, Int.ofNat 3866,
    Int.ofNat 107, Int.negSucc 2006, Int.ofNat 148, Int.negSucc 324, Int.ofNat 14, Int.ofNat 307, Int.negSucc 16, Int.ofNat 56,
    Int.negSucc 7, Int.negSucc 14, Int.negSucc 0, Int.negSucc 6, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2658781550306, Int.ofNat 5652333891211, Int.negSucc 5841681007847, Int.ofNat 4462982890990, Int.negSucc 1318630891554, Int.negSucc 2087409502263, Int.ofNat 3914894634580, Int.negSucc 3591253067369,
    Int.ofNat 2025207103186, Int.negSucc 530314059746, Int.negSucc 218991884298, Int.ofNat 328699691081, Int.negSucc 193560603513, Int.ofNat 72117776320, Int.negSucc 18994864939, Int.ofNat 4033240954,
    Int.negSucc 678438178, Int.negSucc 40178589, Int.ofNat 129400057, Int.negSucc 72573182, Int.negSucc 56175492, Int.ofNat 115866744, Int.negSucc 24371826, Int.negSucc 70869263,
    Int.ofNat 53126167, Int.ofNat 11728721, Int.negSucc 35371590, Int.ofNat 16446871, Int.ofNat 9028883, Int.negSucc 17527729, Int.ofNat 5250599, Int.ofNat 9611089,
    Int.negSucc 7944234, Int.negSucc 3172213, Int.ofNat 5848767, Int.ofNat 282948, Int.negSucc 3372662, Int.ofNat 367498, Int.ofNat 1766234, Int.negSucc 240826,
    Int.negSucc 899779, Int.ofNat 53924, Int.ofNat 456328, Int.ofNat 21411, Int.negSucc 234182, Int.negSucc 18426, Int.ofNat 125157, Int.negSucc 6290,
    Int.negSucc 70898, Int.ofNat 22817, Int.ofNat 39900, Int.negSucc 22283, Int.negSucc 19115, Int.ofNat 10471, Int.ofNat 5384, Int.negSucc 767,
    Int.ofNat 1687, Int.negSucc 1249, Int.negSucc 2335, Int.ofNat 253, Int.ofNat 315, Int.ofNat 75, Int.ofNat 314, Int.negSucc 11,
    Int.negSucc 9, Int.negSucc 1, Int.negSucc 25, Int.ofNat 1, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1240588912458, Int.negSucc 2101414509588, Int.ofNat 1192639519811, Int.negSucc 357672798919, Int.ofNat 230448030899, Int.negSucc 965056556680, Int.ofNat 2031671795762, Int.negSucc 2645155506456,
    Int.ofNat 2435253137976, Int.negSucc 1663886194611, Int.ofNat 853243179631, Int.negSucc 325725335172, Int.ofNat 91004529762, Int.negSucc 18027447569, Int.ofNat 1746194133, Int.ofNat 698414893,
    Int.negSucc 396344250, Int.negSucc 24304396, Int.ofNat 128602378, Int.negSucc 78986958, Int.negSucc 45171355, Int.ofNat 115788775, Int.negSucc 36132990, Int.negSucc 69695552,
    Int.ofNat 64643536, Int.ofNat 6184952, Int.negSucc 41938452, Int.ofNat 23960812, Int.ofNat 9594443, Int.negSucc 22959544, Int.ofNat 7819704, Int.ofNat 12267124,
    Int.negSucc 11020698, Int.negSucc 4318249, Int.ofNat 8288290, Int.ofNat 968898, Int.negSucc 4957108, Int.negSucc 218994, Int.ofNat 2650084, Int.ofNat 263625,
    Int.negSucc 1330349, Int.negSucc 335486, Int.ofNat 645445, Int.ofNat 297130, Int.negSucc 318912, Int.negSucc 204594, Int.ofNat 178575, Int.ofNat 112744,
    Int.negSucc 123030, Int.negSucc 40687, Int.ofNat 91445, Int.negSucc 4498, Int.negSucc 56335, Int.ofNat 19692, Int.ofNat 19614, Int.negSucc 13844,
    Int.ofNat 3499, Int.ofNat 3129, Int.negSucc 6268, Int.ofNat 1545, Int.ofNat 769, Int.negSucc 713, Int.ofNat 805, Int.negSucc 184,
    Int.negSucc 4, Int.ofNat 38, Int.negSucc 59, Int.ofNat 19, Int.negSucc 14, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3214561152020, Int.negSucc 6224450527385, Int.ofNat 5425080074004, Int.negSucc 3907861841445, Int.ofNat 2194225000623, Int.negSucc 1162440906096, Int.ofNat 1160916375329, Int.negSucc 1678229345620,
    Int.ofNat 1944281174198, Int.negSucc 1656487094906, Int.ofNat 1058478497047, Int.negSucc 517513277783, Int.ofNat 196367632670, Int.negSucc 58055321948, Int.ofNat 12634667872, Int.negSucc 1373949331,
    Int.negSucc 188023568, Int.ofNat 924626, Int.ofNat 122526665, Int.negSucc 90528871, Int.negSucc 34866624, Int.ofNat 116225824, Int.negSucc 44022536, Int.negSucc 65732988,
    Int.ofNat 67402170, Int.ofNat 3000395, Int.negSucc 41522624, Int.ofNat 24985161, Int.ofNat 8352284, Int.negSucc 22479181, Int.ofNat 8708351, Int.ofNat 11213099,
    Int.negSucc 11350235, Int.negSucc 3295362, Int.ofNat 8300363, Int.ofNat 211170, Int.negSucc 4906821, Int.ofNat 267121, Int.ofNat 2643039, Int.negSucc 24102,
    Int.negSucc 1364338, Int.negSucc 171838, Int.ofNat 691222, Int.ofNat 203014, Int.negSucc 356437, Int.negSucc 146249, Int.ofNat 200123, Int.ofNat 73622,
    Int.negSucc 128781, Int.negSucc 15365, Int.ofNat 86358, Int.negSucc 16980, Int.negSucc 48222, Int.ofNat 22043, Int.ofNat 14837, Int.negSucc 11981,
    Int.ofNat 4139, Int.ofNat 1832, Int.negSucc 5627, Int.ofNat 1584, Int.ofNat 579, Int.negSucc 569, Int.ofNat 746, Int.negSucc 184,
    Int.ofNat 4, Int.ofNat 29, Int.negSucc 54, Int.ofNat 18, Int.negSucc 13, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 319049211464, Int.negSucc 1072719180129, Int.ofNat 2120266051580, Int.negSucc 3215009815170, Int.ofNat 3869687696481, Int.negSucc 3886321015918, Int.ofNat 3324828494750, Int.negSucc 2405649496754,
    Int.ofNat 1430252149132, Int.negSucc 668410613735, Int.ofNat 233935969028, Int.negSucc 63738022946, Int.ofNat 21979439018, Int.negSucc 12645024847, Int.ofNat 5618380585, Int.negSucc 1073091501,
    Int.negSucc 102736468, Int.ofNat 12440919, Int.ofNat 110149706, Int.negSucc 105738590, Int.negSucc 18746602, Int.ofNat 115670248, Int.negSucc 52132081, Int.negSucc 56824772,
    Int.ofNat 62547359, Int.ofNat 540786, Int.negSucc 34197147, Int.ofNat 20480507, Int.ofNat 5518905, Int.negSucc 16988248, Int.ofNat 7659773, Int.ofNat 7664443,
    Int.negSucc 8984934, Int.negSucc 1460037, Int.ofNat 6162997, Int.negSucc 805632, Int.negSucc 3465821, Int.ofNat 961681, Int.ofNat 1837255, Int.negSucc 540955,
    Int.negSucc 976706, Int.ofNat 198416, Int.ofNat 523924, Int.negSucc 46976, Int.negSucc 282078, Int.ofNat 15908, Int.ofNat 153524, Int.negSucc 26771,
    Int.negSucc 84711, Int.ofNat 37742, Int.ofNat 43976, Int.negSucc 32984, Int.negSucc 17989, Int.ofNat 16078, Int.ofNat 3172, Int.negSucc 2036,
    Int.ofNat 2868, Int.negSucc 1851, Int.negSucc 2472, Int.ofNat 714, Int.ofNat 171, Int.ofNat 72, Int.ofNat 350, Int.negSucc 61,
    Int.ofNat 4, Int.negSucc 4, Int.negSucc 27, Int.ofNat 3, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4888804605663, Int.ofNat 9093178646049, Int.negSucc 6915051072750, Int.ofNat 3303112985809, Int.ofNat 842875959253, Int.negSucc 3971997918695, Int.ofNat 4947939726504, Int.negSucc 3904129280277,
    Int.ofNat 2010446549742, Int.negSucc 471285756926, Int.negSucc 230701511527, Int.ofNat 305513257884, Int.negSucc 164435528689, Int.ofNat 51690189426, Int.negSucc 9065460882, Int.ofNat 866913909,
    Int.negSucc 220879730, Int.ofNat 45812642, Int.ofNat 93447929, Int.negSucc 119718487, Int.ofNat 3644627, Int.ofNat 111129772, Int.negSucc 63977807, Int.negSucc 46222376,
    Int.ofNat 61098403, Int.negSucc 3522202, Int.negSucc 29309857, Int.ofNat 18252993, Int.ofNat 3191458, Int.negSucc 13275094, Int.ofNat 7351955, Int.ofNat 4889638,
    Int.negSucc 7565683, Int.ofNat 217497, Int.ofNat 4708158, Int.negSucc 1829655, Int.negSucc 2420973, Int.ofNat 1645592, Int.ofNat 1242752, Int.negSucc 1017153,
    Int.negSucc 699149, Int.ofNat 523053, Int.ofNat 414714, Int.negSucc 261073, Int.negSucc 240151, Int.ofNat 155055, Int.ofNat 126516, Int.negSucc 114856,
    Int.negSucc 53317, Int.ofNat 86140, Int.ofNat 9728, Int.negSucc 48990, Int.ofNat 7854, Int.ofNat 12051, Int.negSucc 7032, Int.ofNat 6143,
    Int.ofNat 1859, Int.negSucc 4926, Int.ofNat 134, Int.ofNat 30, Int.negSucc 148, Int.ofNat 579, Int.ofNat 34, Int.ofNat 32,
    Int.ofNat 4, Int.negSucc 30, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6172526265614, Int.ofNat 12169095776800, Int.negSucc 11223763490737, Int.ofNat 8760987585199, Int.negSucc 4717013160283, Int.ofNat 197949542239, Int.ofNat 3138380224644, Int.negSucc 4280142071975,
    Int.ofNat 3512907664006, Int.negSucc 1982629471235, Int.ofNat 728038967341, Int.negSucc 111471668314, Int.negSucc 45366195258, Int.ofNat 33575306678, Int.negSucc 9090632265, Int.ofNat 1252588183,
    Int.negSucc 286848173, Int.ofNat 102933512, Int.ofNat 63676668, Int.negSucc 129281009, Int.ofNat 38457172, Int.ofNat 99152828, Int.negSucc 85269606, Int.negSucc 32401219,
    Int.ofNat 70423376, Int.negSucc 13667327, Int.negSucc 31630915, Int.ofNat 24447524, Int.ofNat 2016251, Int.negSucc 16039444, Int.ofNat 9492299, Int.ofNat 5674920,
    Int.negSucc 9411827, Int.negSucc 3747, Int.ofNat 5962574, Int.negSucc 1557905, Int.negSucc 3162336, Int.ofNat 1289887, Int.ofNat 1625978, Int.negSucc 683865,
    Int.negSucc 867960, Int.ofNat 266873, Int.ofNat 476030, Int.negSucc 81259, Int.negSucc 259862, Int.ofNat 31719, Int.ofNat 139926, Int.negSucc 32363,
    Int.negSucc 75279, Int.ofNat 38858, Int.ofNat 38584, Int.negSucc 33183, Int.negSucc 16359, Int.ofNat 16653, Int.ofNat 3643, Int.negSucc 2705,
    Int.ofNat 2323, Int.negSucc 1668, Int.negSucc 2450, Int.ofNat 856, Int.ofNat 237, Int.ofNat 17, Int.ofNat 355, Int.negSucc 82,
    Int.ofNat 1, Int.negSucc 2, Int.negSucc 28, Int.ofNat 5, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1653299267220, Int.ofNat 4051076183980, Int.negSucc 6067996444493, Int.ofNat 8377590308317, Int.negSucc 9175243807252, Int.ofNat 7087289260265, Int.negSucc 2684589261382, Int.negSucc 1724688479539,
    Int.ofNat 4031383197063, Int.negSucc 3897603824098, Int.ofNat 2493618099348, Int.negSucc 1129932857083, Int.ofNat 359832933693, Int.negSucc 77360911762, Int.ofNat 11106055213, Int.negSucc 1214957039,
    Int.negSucc 95488887, Int.ofNat 161779306, Int.ofNat 16645432, Int.negSucc 125791233, Int.ofNat 75253079, Int.ofNat 74105840, Int.negSucc 102886600, Int.negSucc 12552324,
    Int.ofNat 77105673, Int.negSucc 25996069, Int.negSucc 32595450, Int.ofNat 31541995, Int.negSucc 377017, Int.negSucc 18785231, Int.ofNat 12777758, Int.ofNat 5729476,
    Int.negSucc 12098034, Int.ofNat 700811, Int.ofNat 7770504, Int.negSucc 2014093, Int.negSucc 4293250, Int.ofNat 1367745, Int.ofNat 2303733, Int.negSucc 563100,
    Int.negSucc 1254423, Int.ofNat 101028, Int.ofNat 688694, Int.ofNat 61125, Int.negSucc 379436, Int.negSucc 70116, Int.ofNat 215213, Int.ofNat 30242,
    Int.negSucc 130733, Int.ofNat 11309, Int.ofNat 79915, Int.negSucc 32636, Int.negSucc 40461, Int.ofNat 28696, Int.ofNat 10622, Int.negSucc 12840,
    Int.ofNat 4921, Int.ofNat 810, Int.negSucc 5320, Int.ofNat 2167, Int.ofNat 405, Int.negSucc 551, Int.ofNat 744, Int.negSucc 251,
    Int.ofNat 20, Int.ofNat 23, Int.negSucc 53, Int.ofNat 21, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p1 : List (List Int) := [
  [
    Int.ofNat 5582401229938, Int.negSucc 9901364767613, Int.ofNat 5720932158847, Int.ofNat 1123028235180, Int.negSucc 7909551877208, Int.ofNat 10763217098702, Int.negSucc 8186569439918, Int.ofNat 2545946862769,
    Int.ofNat 2240780853977, Int.negSucc 4011087618512, Int.ofNat 3295836604924, Int.negSucc 1799848666165, Int.ofNat 692683543893, Int.negSucc 187083143256, Int.ofNat 34872752931, Int.negSucc 4590788055,
    Int.ofNat 303417621, Int.ofNat 163417991, Int.negSucc 47294472, Int.negSucc 105557358, Int.ofNat 107916707, Int.ofNat 38327262, Int.negSucc 108088168, Int.ofNat 14574867,
    Int.ofNat 67092315, Int.negSucc 35596310, Int.negSucc 22237279, Int.ofNat 29737235, Int.negSucc 5200349, Int.negSucc 13790686, Int.ofNat 13165464, Int.ofNat 1756249,
    Int.negSucc 10714194, Int.ofNat 2883154, Int.ofNat 6319157, Int.negSucc 2996227, Int.negSucc 3340748, Int.ofNat 1797742, Int.ofNat 1817218, Int.negSucc 782935,
    Int.negSucc 1047540, Int.ofNat 232257, Int.ofNat 612159, Int.negSucc 19082, Int.negSucc 351425, Int.negSucc 23851, Int.ofNat 201192, Int.ofNat 5618,
    Int.negSucc 120135, Int.ofNat 23354, Int.ofNat 71322, Int.negSucc 37766, Int.negSucc 34790, Int.ofNat 30145, Int.ofNat 8103, Int.negSucc 12524,
    Int.ofNat 5323, Int.ofNat 145, Int.negSucc 5016, Int.ofNat 2390, Int.ofNat 247, Int.negSucc 489, Int.ofNat 725, Int.negSucc 277,
    Int.ofNat 34, Int.ofNat 16, Int.negSucc 50, Int.ofNat 21, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9026470622982, Int.negSucc 17104700432843, Int.ofNat 13397895118824, Int.negSucc 6160583674465, Int.negSucc 2567759115482, Int.ofNat 8549335516535, Int.negSucc 9029781621612, Int.ofNat 5153039547355,
    Int.negSucc 513187643415, Int.negSucc 2116158534979, Int.ofNat 2393649795994, Int.negSucc 1525350943661, Int.ofNat 660511046400, Int.negSucc 199336464338, Int.ofNat 41191806417, Int.negSucc 5807577338,
    Int.ofNat 572986959, Int.ofNat 81231301, Int.negSucc 99196061, Int.negSucc 57870826, Int.ofNat 126640199, Int.negSucc 9339165, Int.negSucc 94820355, Int.ofNat 45302411,
    Int.ofNat 37866756, Int.negSucc 38324418, Int.negSucc 1152367, Int.ofNat 17162873, Int.negSucc 11073615, Int.negSucc 1145703, Int.ofNat 9935012, Int.negSucc 5660952,
    Int.negSucc 5170434, Int.ofNat 6243765, Int.ofNat 1722170, Int.negSucc 4504265, Int.negSucc 410891, Int.ofNat 2687217, Int.ofNat 240884, Int.negSucc 1445678,
    Int.negSucc 306710, Int.ofNat 732576, Int.ofNat 297095, Int.negSucc 371632, Int.negSucc 216410, Int.ofNat 210313, Int.ofNat 123884, Int.negSucc 141212,
    Int.negSucc 51706, Int.ofNat 101729, Int.ofNat 6451, Int.negSucc 61835, Int.ofNat 11714, Int.ofNat 21727, Int.negSucc 10192, Int.ofNat 2115,
    Int.ofNat 3669, Int.negSucc 5419, Int.negSucc 243, Int.ofNat 1172, Int.negSucc 421, Int.ofNat 465, Int.ofNat 137, Int.negSucc 104,
    Int.ofNat 41, Int.negSucc 35, Int.negSucc 8, Int.ofNat 0, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6852224088610, Int.negSucc 13423058536364, Int.ofNat 11737660986188, Int.negSucc 7481898642770, Int.ofNat 1395119496325, Int.ofNat 3806885829078, Int.negSucc 5749409145022, Int.ofNat 4409081400928,
    Int.negSucc 1740343949997, Int.negSucc 273202988561, Int.ofNat 959742765234, Int.negSucc 772098958006, Int.ofNat 383010922223, Int.negSucc 129139864534, Int.ofNat 29313302795, Int.negSucc 4307204734,
    Int.ofNat 502942897, Int.negSucc 32513308, Int.negSucc 107398625, Int.ofNat 6172260, Int.ofNat 124299448, Int.negSucc 58854294, Int.negSucc 69409678, Int.ofNat 69622446,
    Int.ofNat 6257186, Int.negSucc 36031421, Int.ofNat 16981247, Int.ofNat 3894579, Int.negSucc 13609234, Int.ofNat 9660549, Int.ofNat 4784948, Int.negSucc 10531541,
    Int.ofNat 1070793, Int.ofNat 7227713, Int.negSucc 3025849, Int.negSucc 4166524, Int.ofNat 2594095, Int.ofNat 2334983, Int.negSucc 1485071, Int.negSucc 1362946,
    Int.ofNat 628689, Int.ofNat 815755, Int.negSucc 198864, Int.negSucc 490008, Int.ofNat 54427, Int.ofNat 299117, Int.negSucc 36018, Int.negSucc 185869,
    Int.ofNat 49538, Int.ofNat 108942, Int.negSucc 54007, Int.negSucc 47742, Int.ofNat 38348, Int.ofNat 4516, Int.negSucc 14008, Int.ofNat 11692,
    Int.negSucc 940, Int.negSucc 6900, Int.ofNat 2797, Int.negSucc 190, Int.negSucc 416, Int.ofNat 938, Int.negSucc 275, Int.ofNat 56,
    Int.ofNat 15, Int.negSucc 58, Int.ofNat 18, Int.negSucc 15, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2933552101687, Int.negSucc 5857968698306, Int.ofNat 5297757829934, Int.negSucc 3391810900662, Int.ofNat 419310869025, Int.ofNat 2175328692697, Int.negSucc 3084141103202, Int.ofNat 2281787594332,
    Int.negSucc 824284029083, Int.negSucc 233384994557, Int.ofNat 563046016761, Int.negSucc 435063255422, Int.ofNat 214780432915, Int.negSucc 74166898061, Int.ofNat 17614278422, Int.negSucc 2474392872,
    Int.ofNat 196802757, Int.negSucc 97046922, Int.negSucc 63872704, Int.ofNat 71465137, Int.ofNat 95668441, Int.negSucc 105573193, Int.negSucc 33609701, Int.ofNat 83523585,
    Int.negSucc 18770630, Int.negSucc 31696967, Int.ofNat 25663324, Int.negSucc 2625639, Int.negSucc 12804066, Int.ofNat 12715911, Int.ofNat 1589904, Int.negSucc 10489904,
    Int.ofNat 3488757, Int.ofNat 5755734, Int.negSucc 4269505, Int.negSucc 2525467, Int.ofNat 3160335, Int.ofNat 1095461, Int.negSucc 1787792, Int.negSucc 598077,
    Int.ofNat 833060, Int.ofNat 392259, Int.negSucc 343687, Int.negSucc 258281, Int.ofNat 147363, Int.ofNat 162190, Int.negSucc 84179, Int.negSucc 98462,
    Int.ofNat 63342, Int.ofNat 55688, Int.negSucc 46428, Int.negSucc 23786, Int.ofNat 24490, Int.ofNat 1552, Int.negSucc 5389, Int.ofNat 7163,
    Int.negSucc 2449, Int.negSucc 4316, Int.ofNat 1783, Int.negSucc 120, Int.negSucc 43, Int.ofNat 627, Int.negSucc 182, Int.ofNat 40,
    Int.negSucc 3, Int.negSucc 41, Int.ofNat 11, Int.negSucc 11, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1930777098840, Int.negSucc 3583326029477, Int.ofNat 2379154329673, Int.ofNat 95102713920, Int.negSucc 3025400009677, Int.ofNat 4728670583529, Int.negSucc 4207259983080, Int.ofNat 2099144635208,
    Int.ofNat 30467696821, Int.negSucc 1098163056764, Int.ofNat 1106646984959, Int.negSucc 665882679561, Int.ofNat 277863614731, Int.negSucc 83565165265, Int.ofNat 18220446812, Int.negSucc 2438060679,
    Int.negSucc 35963484, Int.negSucc 50216581, Int.ofNat 9331143, Int.ofNat 106584541, Int.ofNat 33231282, Int.negSucc 130928059, Int.ofNat 17357775, Int.ofNat 80790399,
    Int.negSucc 42162378, Int.negSucc 22188195, Int.ofNat 29773056, Int.negSucc 7274681, Int.negSucc 10511559, Int.ofNat 13029017, Int.negSucc 886113, Int.negSucc 8924209,
    Int.ofNat 4661350, Int.ofNat 3677755, Int.negSucc 4456220, Int.negSucc 630080, Int.ofNat 3009319, Int.negSucc 306876, Int.negSucc 1676035, Int.ofNat 298690,
    Int.ofNat 831790, Int.negSucc 134718, Int.negSucc 399618, Int.ofNat 48744, Int.ofNat 205168, Int.negSucc 28394, Int.negSucc 115850, Int.ofNat 27327,
    Int.ofNat 62460, Int.negSucc 21852, Int.negSucc 22143, Int.ofNat 9478, Int.negSucc 3415, Int.ofNat 803, Int.ofNat 9382, Int.negSucc 2669,
    Int.negSucc 3338, Int.ofNat 330, Int.negSucc 979, Int.ofNat 493, Int.ofNat 528, Int.negSucc 50, Int.ofNat 141, Int.negSucc 57,
    Int.negSucc 17, Int.negSucc 6, Int.negSucc 12, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3360855424129, Int.negSucc 6248705567157, Int.ofNat 4437062650322, Int.negSucc 943089525209, Int.negSucc 3254564905001, Int.ofNat 6100592003197, Int.negSucc 6189517931571, Int.ofNat 3998899687389,
    Int.negSucc 1301744924158, Int.negSucc 419758405956, Int.ofNat 876039952882, Int.negSucc 628233400968, Int.ofNat 283153480072, Int.negSucc 87424194095, Int.ofNat 19238854940, Int.negSucc 2907638632,
    Int.negSucc 26856651, Int.ofNat 64766801, Int.ofNat 52097922, Int.ofNat 92923619, Int.negSucc 42830018, Int.negSucc 117554419, Int.ofNat 76256944, Int.ofNat 58085863,
    Int.negSucc 70097149, Int.negSucc 2815193, Int.ofNat 36967929, Int.negSucc 18502104, Int.negSucc 8444205, Int.ofNat 17294370, Int.negSucc 5014215, Int.negSucc 9160708,
    Int.ofNat 7655875, Int.ofNat 2487243, Int.negSucc 5886080, Int.ofNat 548713, Int.ofNat 3515637, Int.negSucc 1052872, Int.negSucc 1835318, Int.ofNat 674445,
    Int.ofNat 895775, Int.negSucc 299440, Int.negSucc 434328, Int.ofNat 118136, Int.ofNat 221611, Int.negSucc 59420, Int.negSucc 120003, Int.ofNat 40875,
    Int.ofNat 62871, Int.negSucc 26032, Int.negSucc 24300, Int.ofNat 9357, Int.ofNat 624, Int.ofNat 1320, Int.ofNat 6362, Int.negSucc 1987,
    Int.negSucc 3039, Int.negSucc 367, Int.negSucc 180, Int.ofNat 420, Int.ofNat 338, Int.ofNat 101, Int.ofNat 22, Int.negSucc 30,
    Int.negSucc 12, Int.negSucc 16, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2789848351464, Int.negSucc 5570708477378, Int.ofNat 5298467669161, Int.negSucc 4214594100898, Int.ofNat 1991996055861, Int.ofNat 937346614335, Int.negSucc 3434772722512, Int.ofNat 4455068275637,
    Int.negSucc 3865517187562, Int.ofNat 2442417729015, Int.negSucc 1125034500345, Int.ofNat 360629695744, Int.negSucc 71107197800, Int.ofNat 4935148557, Int.ofNat 1831445032, Int.negSucc 1009202241,
    Int.ofNat 70451939, Int.ofNat 127626049, Int.ofNat 38552722, Int.ofNat 44827995, Int.negSucc 103641349, Int.negSucc 57831275, Int.ofNat 119969040, Int.ofNat 10422968,
    Int.negSucc 87765273, Int.ofNat 26716714, Int.ofNat 39066255, Int.negSucc 34069861, Int.negSucc 3107593, Int.ofNat 22967633, Int.negSucc 11819331, Int.negSucc 9289295,
    Int.ofNat 12822972, Int.ofNat 932864, Int.negSucc 8997906, Int.ofNat 1770459, Int.ofNat 5246009, Int.negSucc 1545086, Int.negSucc 2807713, Int.ofNat 697530,
    Int.ofNat 1450040, Int.negSucc 145616, Int.negSucc 748469, Int.negSucc 51868, Int.ofNat 403474, Int.ofNat 69006, Int.negSucc 236943, Int.negSucc 35780,
    Int.ofNat 149874, Int.ofNat 3015, Int.negSucc 88303, Int.ofNat 14262, Int.ofNat 36498, Int.negSucc 16323, Int.negSucc 3061, Int.ofNat 10759,
    Int.negSucc 7252, Int.negSucc 3100, Int.ofNat 3899, Int.negSucc 1269, Int.ofNat 155, Int.ofNat 780, Int.negSucc 516, Int.ofNat 180,
    Int.negSucc 39, Int.negSucc 47, Int.ofNat 32, Int.negSucc 23, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2823934445739, Int.ofNat 4778553282559, Int.negSucc 1771262122937, Int.negSucc 3233741904182, Int.ofNat 7885033294204, Int.negSucc 8924521512138, Int.ofNat 5432303485641, Int.ofNat 66082264043,
    Int.negSucc 4019852345114, Int.ofNat 4865231956447, Int.negSucc 3543317783356, Int.ofNat 1809563238835, Int.negSucc 669337062211, Int.ofNat 179590889775, Int.negSucc 34415997906, Int.ofNat 4043828999,
    Int.negSucc 33454943, Int.ofNat 73954274, Int.negSucc 8726089, Int.negSucc 13126625, Int.negSucc 112434064, Int.ofNat 32972115, Int.ofNat 109321183, Int.negSucc 50716736,
    Int.negSucc 63715101, Int.ofNat 49825027, Int.ofNat 19225079, Int.negSucc 35166226, Int.ofNat 7758034, Int.ofNat 16282857, Int.negSucc 15714437, Int.negSucc 2185272,
    Int.ofNat 12876192, Int.negSucc 4016600, Int.negSucc 7796583, Int.ofNat 4524226, Int.ofNat 4225461, Int.negSucc 2891499, Int.negSucc 2321524, Int.ofNat 1325863,
    Int.ofNat 1331272, Int.negSucc 441269, Int.negSucc 775935, Int.ofNat 93622, Int.ofNat 454612, Int.negSucc 8531, Int.negSucc 272570, Int.ofNat 9261,
    Int.ofNat 168907, Int.negSucc 24886, Int.negSucc 97225, Int.ofNat 31146, Int.ofNat 39416, Int.negSucc 24925, Int.negSucc 2015, Int.ofNat 13535,
    Int.negSucc 9841, Int.negSucc 2655, Int.ofNat 5227, Int.negSucc 2206, Int.ofNat 341, Int.ofNat 919, Int.negSucc 746, Int.ofNat 304,
    Int.negSucc 76, Int.negSucc 47, Int.ofNat 44, Int.negSucc 31, Int.ofNat 14, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc4_p2 : List (List Int) := [
  [
    Int.negSucc 8329278752287, Int.ofNat 15412966912028, Int.negSucc 10685614373542, Int.ofNat 1802696199994, Int.ofNat 8279686843874, Int.negSucc 14104499443357, Int.ofNat 12630425189449, Int.negSucc 6062606078620,
    Int.negSucc 547403725169, Int.ofNat 3776812916334, Int.negSucc 3671678224113, Int.ofNat 2182189021871, Int.negSucc 899277962050, Int.ofNat 262906798610, Int.negSucc 54477542859, Int.ofNat 7503565062,
    Int.negSucc 228971059, Int.negSucc 49917329, Int.negSucc 45914392, Int.negSucc 46118012, Int.negSucc 62014296, Int.ofNat 105266353, Int.ofNat 37298244, Int.negSucc 92589994,
    Int.ofNat 5836405, Int.ofNat 47134910, Int.negSucc 21467109, Int.negSucc 11007578, Int.ofNat 18402048, Int.negSucc 6025314, Int.negSucc 10161723, Int.ofNat 10401212,
    Int.ofNat 3182119, Int.negSucc 9007977, Int.ofNat 334317, Int.ofNat 5994831, Int.negSucc 988813, Int.negSucc 3364394, Int.ofNat 501595, Int.ofNat 1677832,
    Int.negSucc 26601, Int.negSucc 782849, Int.negSucc 161212, Int.ofNat 371168, Int.ofNat 168939, Int.negSucc 198881, Int.negSucc 121291, Int.ofNat 123992,
    Int.ofNat 72882, Int.negSucc 81077, Int.negSucc 32156, Int.ofNat 44714, Int.ofNat 1951, Int.negSucc 15071, Int.ofNat 10947, Int.ofNat 225,
    Int.negSucc 8114, Int.ofNat 2493, Int.ofNat 1312, Int.negSucc 1170, Int.ofNat 959, Int.negSucc 3, Int.negSucc 245, Int.ofNat 156,
    Int.negSucc 93, Int.ofNat 7, Int.ofNat 5, Int.negSucc 10, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9678463644734, Int.ofNat 18705823092937, Int.negSucc 15607650816970, Int.ofNat 8554792945661, Int.ofNat 1138207925087, Int.negSucc 9237677876063, Int.ofNat 12026088706836, Int.negSucc 9413142654137,
    Int.ofNat 4506303433840, Int.negSucc 615230840640, Int.negSucc 1003311665734, Int.ofNat 1006396520004, Int.negSucc 525446446853, Int.ofNat 178724973342, Int.negSucc 41541927673, Int.ofNat 6701763159,
    Int.negSucc 408628767, Int.negSucc 147316964, Int.negSucc 31823330, Int.negSucc 41268616, Int.ofNat 15759886, Int.ofNat 114877455, Int.negSucc 59610499, Int.negSucc 80995791,
    Int.ofNat 80871077, Int.ofNat 11595410, Int.negSucc 54457170, Int.ofNat 26910963, Int.ofNat 18032954, Int.negSucc 29807217, Int.ofNat 3750924, Int.ofNat 19298749,
    Int.negSucc 11199477, Int.negSucc 9753468, Int.ofNat 10769629, Int.ofNat 4496488, Int.negSucc 7419482, Int.negSucc 2271470, Int.ofNat 4088303, Int.ofNat 1389315,
    Int.negSucc 1900030, Int.negSucc 942961, Int.ofNat 794485, Int.ofNat 641136, Int.negSucc 338305, Int.negSucc 421450, Int.ofNat 178530, Int.ofNat 258659,
    Int.negSucc 125562, Int.negSucc 130153, Int.ofNat 95041, Int.ofNat 32800, Int.negSucc 59374, Int.ofNat 18906, Int.ofNat 22805, Int.negSucc 23761,
    Int.ofNat 832, Int.ofNat 7649, Int.negSucc 5532, Int.ofNat 1883, Int.ofNat 1114, Int.negSucc 1263, Int.ofNat 668, Int.negSucc 214,
    Int.negSucc 45, Int.ofNat 69, Int.negSucc 55, Int.ofNat 26, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 512764979220, Int.ofNat 1623191734621, Int.negSucc 3363483873300, Int.ofNat 5563250627935, Int.negSucc 6529341878901, Int.ofNat 4775304042721, Int.negSucc 747397538345, Int.negSucc 3258156712724,
    Int.ofNat 5118084763335, Int.negSucc 4553449954097, Int.ofNat 2825481104332, Int.negSucc 1275842846266, Int.ofNat 419335768542, Int.negSucc 98985462865, Int.ofNat 16253037274, Int.negSucc 1339955500,
    Int.negSucc 83605540, Int.negSucc 99386619, Int.ofNat 20028805, Int.negSucc 19258912, Int.ofNat 63646637, Int.ofNat 51881699, Int.negSucc 107070895, Int.negSucc 16271996,
    Int.ofNat 96326600, Int.negSucc 30374974, Int.negSucc 46874120, Int.ofNat 44106462, Int.ofNat 3480228, Int.negSucc 30722562, Int.ofNat 15639991, Int.ofNat 12551569,
    Int.negSucc 18058975, Int.negSucc 1326497, Int.ofNat 14062657, Int.negSucc 2376825, Int.negSucc 9111650, Int.ofNat 2152916, Int.ofNat 5235349, Int.negSucc 1036209,
    Int.negSucc 2790009, Int.ofNat 266052, Int.ofNat 1457130, Int.ofNat 38230, Int.negSucc 785354, Int.negSucc 82680, Int.ofNat 441345, Int.ofNat 37946,
    Int.negSucc 245298, Int.ofNat 17497, Int.ofNat 116078, Int.negSucc 48339, Int.negSucc 33813, Int.ofNat 44432, Int.negSucc 3070, Int.negSucc 21398,
    Int.ofNat 9853, Int.ofNat 1997, Int.negSucc 4897, Int.ofNat 3381, Int.negSucc 154, Int.negSucc 925, Int.ofNat 766, Int.negSucc 379,
    Int.ofNat 52, Int.ofNat 42, Int.negSucc 55, Int.ofNat 33, Int.negSucc 16, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5323127219385, Int.negSucc 9594544779727, Int.ofNat 5810686989308, Int.ofNat 894587719729, Int.negSucc 7956976393004, Int.ofNat 11232271777226, Int.negSucc 8851224900083, Int.ofNat 3070533874824,
    Int.ofNat 2013477740574, Int.negSucc 4014773701838, Int.ofNat 3385241530160, Int.negSucc 1880065149112, Int.ofNat 739286258446, Int.negSucc 207920543615, Int.ofNat 41502860149, Int.negSucc 5406651636,
    Int.ofNat 134436986, Int.ofNat 2517435, Int.ofNat 45709706, Int.ofNat 1802114, Int.ofNat 67207880, Int.negSucc 33457598, Int.negSucc 78720233, Int.ofNat 56439599,
    Int.ofNat 38290502, Int.negSucc 48648997, Int.negSucc 195003, Int.ofNat 25464255, Int.negSucc 14884369, Int.negSucc 6143164, Int.ofNat 14248335, Int.negSucc 4175128,
    Int.negSucc 9245263, Int.ofNat 7436048, Int.ofNat 5131578, Int.negSucc 6575212, Int.negSucc 2747589, Int.ofNat 4277240, Int.ofNat 1535347, Int.negSucc 2257181,
    Int.negSucc 913908, Int.ofNat 1031539, Int.ofNat 568025, Int.negSucc 442520, Int.negSucc 353734, Int.ofNat 198032, Int.ofNat 208573, Int.negSucc 101838,
    Int.negSucc 105725, Int.ofNat 63670, Int.ofNat 33076, Int.negSucc 43302, Int.ofNat 6753, Int.ofNat 24318, Int.negSucc 14475, Int.negSucc 7170,
    Int.ofNat 7274, Int.negSucc 1807, Int.negSucc 1053, Int.ofNat 2103, Int.negSucc 713, Int.negSucc 127, Int.ofNat 288, Int.negSucc 233,
    Int.ofNat 70, Int.negSucc 7, Int.negSucc 16, Int.ofNat 14, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10512272644938, Int.negSucc 20187268351121, Int.ofNat 16387124090413, Int.negSucc 8077423232580, Int.negSucc 2851277629699, Int.ofNat 11292339220609, Int.negSucc 13245032527150, Int.ofNat 9256132188578,
    Int.negSucc 3361062241324, Int.negSucc 716780914791, Int.ofNat 1965090215733, Int.negSucc 1498775827817, Int.ofNat 709701947326, Int.negSucc 229107447219, Int.ofNat 51332780356, Int.negSucc 7883429113,
    Int.ofNat 482942049, Int.ofNat 113081039, Int.ofNat 37330635, Int.ofNat 14431704, Int.ofNat 15809741, Int.negSucc 84166536, Int.ofNat 8988112, Int.ofNat 76286178,
    Int.negSucc 43676187, Int.negSucc 23055612, Int.ofNat 39957677, Int.negSucc 13865023, Int.negSucc 17753241, Int.ofNat 21302891, Int.ofNat 1273286, Int.negSucc 16536132,
    Int.ofNat 5412685, Int.ofNat 11138905, Int.negSucc 6097046, Int.negSucc 7246304, Int.ofNat 4341509, Int.ofNat 4492583, Int.negSucc 2318442, Int.negSucc 2640452,
    Int.ofNat 939561, Int.ofNat 1511916, Int.negSucc 254877, Int.negSucc 878774, Int.ofNat 12943, Int.ofNat 530916, Int.ofNat 13612, Int.negSucc 322967,
    Int.ofNat 36753, Int.ofNat 176341, Int.negSucc 83709, Int.negSucc 65257, Int.ofNat 83163, Int.negSucc 2619, Int.negSucc 41081, Int.ofNat 21289,
    Int.ofNat 2170, Int.negSucc 10129, Int.ofNat 7127, Int.negSucc 829, Int.negSucc 1544, Int.ofNat 1457, Int.negSucc 730, Int.ofNat 127,
    Int.ofNat 62, Int.negSucc 88, Int.ofNat 53, Int.negSucc 25, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1553186046634, Int.negSucc 3509716458386, Int.ofNat 4533142984826, Int.negSucc 5459839290120, Int.ofNat 5146650645834, Int.negSucc 2947558570057, Int.negSucc 395653248936, Int.ofNat 3162387935103,
    Int.negSucc 4101014361511, Int.ofNat 3342166937497, Int.negSucc 1940956189301, Int.ofNat 819912416605, Int.negSucc 248070988675, Int.ofNat 52016316937, Int.negSucc 7032564295, Int.ofNat 221513438,
    Int.ofNat 111542104, Int.ofNat 81450303, Int.negSucc 16100435, Int.ofNat 3710479, Int.negSucc 21158223, Int.negSucc 54141051, Int.ofNat 66633602, Int.ofNat 32912144,
    Int.negSucc 76845992, Int.ofNat 16212161, Int.ofNat 41970401, Int.negSucc 35993875, Int.negSucc 4659468, Int.ofNat 26471474, Int.negSucc 12647412, Int.negSucc 11293753,
    Int.ofNat 15278009, Int.ofNat 2196100, Int.negSucc 12332957, Int.ofNat 941164, Int.ofNat 8369379, Int.negSucc 1187961, Int.negSucc 5062255, Int.ofNat 660805,
    Int.ofNat 2835898, Int.negSucc 212739, Int.negSucc 1541687, Int.ofNat 18040, Int.ofNat 847302, Int.negSucc 5168, Int.negSucc 470881, Int.ofNat 61754,
    Int.ofNat 248079, Int.negSucc 106887, Int.negSucc 103197, Int.ofNat 99102, Int.ofNat 17055, Int.negSucc 51018, Int.ofNat 14417, Int.ofNat 9478,
    Int.negSucc 11978, Int.ofNat 4005, Int.ofNat 2657, Int.negSucc 2533, Int.ofNat 931, Int.ofNat 134, Int.negSucc 437, Int.ofNat 245,
    Int.negSucc 83, Int.negSucc 7, Int.ofNat 24, Int.negSucc 18, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4885173615185, Int.ofNat 9053272912198, Int.negSucc 6320863230601, Int.ofNat 1186233820842, Int.ofNat 4602428088725, Int.negSucc 7860903116379, Int.ofNat 6874138713438, Int.negSucc 3010561599411,
    Int.negSucc 757036897457, Int.ofNat 2486287722003, Int.negSucc 2283402340763, Int.ofNat 1327424557426, Int.negSucc 540710745011, Int.ofNat 156948314445, Int.negSucc 32255842757, Int.ofNat 4406248936,
    Int.negSucc 188264950, Int.negSucc 3907701, Int.negSucc 44204389, Int.ofNat 11804626, Int.negSucc 33347628, Int.ofNat 5216391, Int.ofNat 55778312, Int.negSucc 31177052,
    Int.negSucc 29962675, Int.ofNat 33314109, Int.ofNat 62288, Int.negSucc 17340251, Int.ofNat 10884826, Int.ofNat 2611506, Int.negSucc 9251035, Int.ofNat 4006678,
    Int.ofNat 5550688, Int.negSucc 5168801, Int.negSucc 3153488, Int.ofNat 4233233, Int.ofNat 1771988, Int.negSucc 2871023, Int.negSucc 937304, Int.ofNat 1709760,
    Int.ofNat 465636, Int.negSucc 920906, Int.negSucc 220630, Int.ofNat 466481, Int.ofNat 85227, Int.negSucc 230717, Int.negSucc 6182, Int.ofNat 113120,
    Int.negSucc 27962, Int.negSucc 54766, Int.ofNat 27210, Int.ofNat 23428, Int.negSucc 11832, Int.negSucc 6072, Int.ofNat 2033, Int.negSucc 485,
    Int.negSucc 909, Int.ofNat 1160, Int.ofNat 725, Int.negSucc 589, Int.ofNat 177, Int.ofNat 53, Int.negSucc 175, Int.ofNat 92,
    Int.negSucc 36, Int.negSucc 1, Int.ofNat 10, Int.negSucc 8, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3894278478521, Int.ofNat 7478915446743, Int.negSucc 6040771941186, Int.ofNat 2835804274934, Int.ofNat 1458977829736, Int.negSucc 4873260620031, Int.ofNat 5775793756724, Int.negSucc 4265423511391,
    Int.ofNat 1866451114237, Int.negSucc 87132512234, Int.negSucc 580038051746, Int.ofNat 512763771490, Int.negSucc 256266872044, Int.ofNat 85080830615, Int.negSucc 19402965725, Int.ofNat 3024699845,
    Int.negSucc 174567175, Int.negSucc 53644106, Int.negSucc 17983513, Int.ofNat 1759985, Int.negSucc 17698052, Int.ofNat 42994169, Int.ofNat 3011933, Int.negSucc 47986917,
    Int.ofNat 26069625, Int.ofNat 17274690, Int.negSucc 29042421, Int.ofNat 8778564, Int.ofNat 14023870, Int.negSucc 15354865, Int.negSucc 1148952, Int.ofNat 11879642,
    Int.negSucc 3717761, Int.negSucc 7405913, Int.ofNat 3786503, Int.ofNat 4393472, Int.negSucc 2492811, Int.negSucc 2566986, Int.ofNat 1299825, Int.ofNat 1463888,
    Int.negSucc 535141, Int.negSucc 812880, Int.ofNat 144597, Int.ofNat 449281, Int.ofNat 3570, Int.negSucc 264834, Int.negSucc 20063, Int.ofNat 177692,
    Int.negSucc 16968, Int.negSucc 123637, Int.ofNat 52156, Int.ofNat 65815, Int.negSucc 54702, Int.negSucc 9973, Int.ofNat 28690, Int.negSucc 15482,
    Int.negSucc 2409, Int.ofNat 9340, Int.negSucc 5073, Int.ofNat 583, Int.ofNat 1290, Int.negSucc 1271, Int.ofNat 570, Int.negSucc 126,
    Int.negSucc 55, Int.ofNat 72, Int.negSucc 46, Int.ofNat 22, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p3 : List (List Int) := [
  [
    Int.negSucc 4686709124871, Int.ofNat 9314904189574, Int.negSucc 8583817863373, Int.ofNat 6268512616229, Int.negSucc 2459353167626, Int.negSucc 1412959588472, Int.ofNat 3675622427024, Int.negSucc 3755010565940,
    Int.ofNat 2428110735019, Int.negSucc 945328399232, Int.ofNat 63453100471, Int.ofNat 191982141461, Int.negSucc 145354577845, Int.ofNat 58745612488, Int.negSucc 15193165199, Int.ofNat 2702352170,
    Int.negSucc 258185019, Int.negSucc 66474251, Int.ofNat 4112844, Int.ofNat 724154, Int.ofNat 6103473, Int.ofNat 35935576, Int.negSucc 35835588, Int.negSucc 16891154,
    Int.ofNat 41310990, Int.negSucc 15576227, Int.negSucc 17953759, Int.ofNat 23931228, Int.negSucc 4215224, Int.negSucc 14195401, Int.ofNat 11559643, Int.ofNat 3898915,
    Int.negSucc 9595914, Int.ofNat 665496, Int.ofNat 5909891, Int.negSucc 1364128, Int.negSucc 3381213, Int.ofNat 854871, Int.ofNat 1988116, Int.negSucc 337057,
    Int.negSucc 1198340, Int.ofNat 58815, Int.ofNat 725324, Int.ofNat 28690, Int.negSucc 453431, Int.negSucc 10411, Int.ofNat 299116, Int.negSucc 41591,
    Int.negSucc 190316, Int.ofNat 75568, Int.ofNat 90513, Int.negSucc 68939, Int.negSucc 11951, Int.ofNat 34607, Int.negSucc 18515, Int.negSucc 4472,
    Int.ofNat 11072, Int.negSucc 4577, Int.negSucc 216, Int.ofNat 1694, Int.negSucc 1186, Int.ofNat 309, Int.ofNat 43, Int.negSucc 118,
    Int.ofNat 68, Int.negSucc 26, Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6528483236486, Int.negSucc 12353769046727, Int.ofNat 9433945683638, Int.negSucc 3528814261866, Int.negSucc 3603434612564, Int.ofNat 8246850250847, Int.negSucc 8065992312771, Int.ofNat 4227868455283,
    Int.ofNat 1650325741, Int.negSucc 2231427996301, Int.ofNat 2310274105829, Int.negSucc 1420347318637, Int.ofNat 602606260206, Int.negSucc 181212590271, Int.ofNat 38446976298, Int.negSucc 5502866993,
    Int.ofNat 327958884, Int.ofNat 13902366, Int.ofNat 43288085, Int.negSucc 10121856, Int.ofNat 10764987, Int.ofNat 1819945, Int.negSucc 30480090, Int.ofNat 11928255,
    Int.ofNat 18531035, Int.negSucc 13514340, Int.negSucc 3092253, Int.ofNat 6345149, Int.negSucc 3743571, Int.ofNat 690719, Int.ofNat 3819485, Int.negSucc 3656132,
    Int.negSucc 2139039, Int.ofNat 3716537, Int.ofNat 1176647, Int.negSucc 2979132, Int.negSucc 923896, Int.ofNat 2272704, Int.ofNat 819578, Int.negSucc 1647451,
    Int.negSucc 644439, Int.ofNat 1113252, Int.ofNat 433018, Int.negSucc 731755, Int.negSucc 235770, Int.ofNat 489536, Int.ofNat 78974, Int.negSucc 318458,
    Int.ofNat 20649, Int.ofNat 173243, Int.negSucc 61438, Int.negSucc 55821, Int.ofNat 53157, Int.negSucc 6987, Int.negSucc 21870, Int.ofNat 15507,
    Int.ofNat 108, Int.negSucc 4650, Int.ofNat 3188, Int.negSucc 667, Int.negSucc 535, Int.ofNat 469, Int.negSucc 204, Int.ofNat 21,
    Int.ofNat 23, Int.negSucc 18, Int.ofNat 6, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1842515006782, Int.negSucc 3617347414198, Int.ofNat 3206437591822, Int.negSucc 2124915465909, Int.ofNat 458963870843, Int.ofNat 1166136473443, Int.negSucc 2044528319639, Int.ofNat 1952560074410,
    Int.negSucc 1253887525816, Int.ofNat 514754517514, Int.negSucc 73720238462, Int.negSucc 64956298331, Int.ofNat 55963434518, Int.negSucc 22965542888, Int.ofNat 5923374468, Int.negSucc 1028039645,
    Int.ofNat 55677113, Int.ofNat 38671716, Int.ofNat 10404058, Int.negSucc 17773938, Int.ofNat 25534781, Int.negSucc 27927034, Int.negSucc 7223901, Int.ofNat 34354857,
    Int.negSucc 17495740, Int.negSucc 12073094, Int.ofNat 18293400, Int.negSucc 5698042, Int.negSucc 7413142, Int.ofNat 9925056, Int.negSucc 921922, Int.negSucc 6380925,
    Int.ofNat 3830874, Int.ofNat 1910179, Int.negSucc 3753711, Int.ofNat 476327, Int.ofNat 2891472, Int.negSucc 1005226, Int.negSucc 2055625, Int.ofNat 788071,
    Int.ofNat 1391666, Int.negSucc 501834, Int.negSucc 907411, Int.ofNat 334825, Int.ofNat 562333, Int.negSucc 257068, Int.negSucc 302844, Int.ofNat 202411,
    Int.ofNat 107709, Int.negSucc 138406, Int.ofNat 10757, Int.ofNat 66945, Int.negSucc 43492, Int.negSucc 11725, Int.ofNat 23549, Int.negSucc 8517,
    Int.negSucc 2117, Int.ofNat 4884, Int.negSucc 2444, Int.ofNat 124, Int.ofNat 502, Int.negSucc 414, Int.ofNat 149, Int.negSucc 22,
    Int.negSucc 12, Int.ofNat 9, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 43075684924, Int.negSucc 308753893413, Int.ofNat 929231177399, Int.negSucc 1668311437564, Int.ofNat 1953586700261, Int.negSucc 1336869345557, Int.ofNat 16505635657, Int.ofNat 1241532964205,
    Int.negSucc 1772229022743, Int.ofNat 1523600869704, Int.negSucc 925430100159, Int.ofNat 409930183274, Int.negSucc 131519177712, Int.ofNat 29870268218, Int.negSucc 4601877715, Int.ofNat 336558481,
    Int.ofNat 25224010, Int.ofNat 44970277, Int.negSucc 29524116, Int.ofNat 15733826, Int.negSucc 5728874, Int.negSucc 35508596, Int.ofNat 36846214, Int.ofNat 14348315,
    Int.negSucc 38209394, Int.ofNat 8745427, Int.ofNat 21230660, Int.negSucc 17044421, Int.negSucc 3488667, Int.ofNat 13809658, Int.negSucc 5836579, Int.negSucc 7001266,
    Int.ofNat 6767315, Int.ofNat 2056364, Int.negSucc 4073806, Int.negSucc 88972, Int.ofNat 1542912, Int.negSucc 171622, Int.negSucc 221296, Int.negSucc 13847,
    Int.negSucc 238201, Int.ofNat 145864, Int.ofNat 311885, Int.negSucc 194932, Int.negSucc 246263, Int.ofNat 218641, Int.ofNat 132910, Int.negSucc 217398,
    Int.negSucc 20981, Int.ofNat 164954, Int.negSucc 49240, Int.negSucc 73413, Int.ofNat 59348, Int.negSucc 337, Int.negSucc 28726, Int.ofNat 20132,
    Int.negSucc 78, Int.negSucc 7702, Int.ofNat 5591, Int.negSucc 1516, Int.negSucc 792, Int.ofNat 1059, Int.negSucc 615, Int.ofNat 194,
    Int.ofNat 1, Int.negSucc 48, Int.ofNat 38, Int.negSucc 20, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2597147619405, Int.ofNat 4951219249359, Int.negSucc 3817369081852, Int.ofNat 1297140593103, Int.ofNat 2037681437766, Int.negSucc 4589290253671, Int.ofNat 5073392283312, Int.negSucc 3632744414413,
    Int.ofNat 1550674458417, Int.negSucc 53542844781, Int.negSucc 491400983590, Int.ofNat 426170519470, Int.negSucc 210732427816, Int.ofNat 69452704230, Int.negSucc 15737438561, Int.ofNat 2411525025,
    Int.negSucc 137626773, Int.negSucc 24869133, Int.negSucc 27034329, Int.ofNat 15421310, Int.negSucc 23508100, Int.ofNat 19647957, Int.ofNat 26725748, Int.negSucc 44420716,
    Int.ofNat 5441510, Int.ofNat 30213160, Int.negSucc 24048605, Int.negSucc 4410860, Int.ofNat 22131189, Int.negSucc 11474065, Int.negSucc 11280336, Int.ofNat 15187360,
    Int.ofNat 1400966, Int.negSucc 11967261, Int.ofNat 2968770, Int.ofNat 7298713, Int.negSucc 2829961, Int.negSucc 3902562, Int.ofNat 1232080, Int.ofNat 2042329,
    Int.negSucc 38671, Int.negSucc 1136544, Int.negSucc 448349, Int.ofNat 717904, Int.ofNat 504305, Int.negSucc 535469, Int.negSucc 362583, Int.ofNat 432209,
    Int.ofNat 148660, Int.negSucc 312599, Int.ofNat 35541, Int.ofNat 158700, Int.negSucc 105484, Int.negSucc 25220, Int.ofNat 66828, Int.negSucc 29099,
    Int.negSucc 8378, Int.ofNat 17555, Int.negSucc 9544, Int.ofNat 774, Int.ofNat 2506, Int.negSucc 2191, Int.ofNat 985, Int.negSucc 191,
    Int.negSucc 93, Int.ofNat 118, Int.negSucc 73, Int.ofNat 34, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3476691014052, Int.ofNat 6927891827210, Int.negSucc 6491036206492, Int.ofNat 5044499483619, Int.negSucc 2618137693869, Int.ofNat 87613073716, Int.ofNat 1506664448813, Int.negSucc 1784428838753,
    Int.ofNat 1181419298159, Int.negSucc 428144771778, Int.negSucc 22229785286, Int.ofNat 138457464162, Int.negSucc 95540389409, Int.ofNat 37887072515, Int.negSucc 9743082714, Int.ofNat 1715744574,
    Int.negSucc 156203286, Int.negSucc 57230849, Int.ofNat 9456922, Int.ofNat 9359159, Int.negSucc 14476331, Int.ofNat 44605477, Int.negSucc 40795105, Int.negSucc 13437828,
    Int.ofNat 50583756, Int.negSucc 29419047, Int.negSucc 14161977, Int.ofNat 33630437, Int.negSucc 14393393, Int.negSucc 16583309, Int.ofNat 20633888, Int.ofNat 228051,
    Int.negSucc 15545060, Int.ofNat 7769821, Int.ofNat 9068461, Int.negSucc 8367989, Int.negSucc 4836152, Int.ofNat 5638136, Int.ofNat 2777572, Int.negSucc 2849862,
    Int.negSucc 1848217, Int.ofNat 1149390, Int.ofNat 1342000, Int.negSucc 408739, Int.negSucc 980714, Int.ofNat 220999, Int.ofNat 661792, Int.negSucc 254705,
    Int.negSucc 355050, Int.ofNat 284486, Int.ofNat 94884, Int.negSucc 208542, Int.ofNat 51592, Int.ofNat 74143, Int.negSucc 66279, Int.ofNat 10884,
    Int.ofNat 20245, Int.negSucc 18238, Int.ofNat 5657, Int.ofNat 1891, Int.negSucc 3233, Int.ofNat 1906, Int.negSucc 596, Int.negSucc 18,
    Int.ofNat 153, Int.negSucc 115, Int.ofNat 59, Int.negSucc 24, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6565044285969, Int.negSucc 12681662714404, Int.ofNat 10500522009237, Int.negSucc 5545789003549, Int.negSucc 1084653969367, Int.ofNat 6267718765829, Int.negSucc 7537032185769, Int.ofNat 5214013377668,
    Int.negSucc 1748467282157, Int.negSucc 614987722719, Int.ofNat 1285812414243, Int.negSucc 950692384468, Int.ofNat 446646248154, Int.negSucc 144326139333, Int.ofNat 32416552469, Int.negSucc 4973079870,
    Int.ofNat 366988776, Int.ofNat 18525865, Int.ofNat 57011812, Int.negSucc 34655933, Int.ofNat 19688289, Int.negSucc 14442842, Int.negSucc 27126782, Int.ofNat 52554159,
    Int.negSucc 24223657, Int.negSucc 17776270, Int.ofNat 35695820, Int.negSucc 20280613, Int.negSucc 13359831, Int.ofNat 25714455, Int.negSucc 5577915, Int.negSucc 15996196,
    Int.ofNat 11942889, Int.ofNat 7872665, Int.negSucc 10976702, Int.negSucc 4153819, Int.ofNat 7609331, Int.ofNat 2785896, Int.negSucc 4391927, Int.negSucc 2152928,
    Int.ofNat 2231063, Int.ofNat 1659044, Int.negSucc 1099413, Int.negSucc 1195612, Int.ofNat 647794, Int.ofNat 759071, Int.negSucc 509427, Int.negSucc 370436,
    Int.ofNat 416425, Int.ofNat 80118, Int.negSucc 262390, Int.ofNat 66023, Int.ofNat 92969, Int.negSucc 76731, Int.ofNat 4821, Int.ofNat 28475,
    Int.negSucc 19219, Int.ofNat 2176, Int.ofNat 4714, Int.negSucc 3865, Int.ofNat 1292, Int.ofNat 108, Int.negSucc 385, Int.ofNat 243,
    Int.negSucc 91, Int.ofNat 18, Int.ofNat 2, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1742133162015, Int.ofNat 3244010128881, Int.negSucc 2207821151488, Int.ofNat 55738725945, Int.ofNat 2580574344590, Int.negSucc 4289627659726, Int.ofNat 4129732583829, Int.negSucc 2488727404051,
    Int.ofNat 619595282620, Int.ofNat 492403436383, Int.negSucc 716646956395, Int.ofNat 483449242999, Int.negSucc 214326124413, Int.ofNat 66139453836, Int.negSucc 14317301792, Int.ofNat 2119180371,
    Int.negSucc 168430560, Int.ofNat 29476823, Int.negSucc 25205372, Int.negSucc 15976894, Int.ofNat 32659622, Int.negSucc 40094020, Int.ofNat 40659425, Int.negSucc 4483561,
    Int.negSucc 39835977, Int.ofNat 43130286, Int.negSucc 10898435, Int.negSucc 23608188, Int.ofNat 30191257, Int.negSucc 6161456, Int.negSucc 18344446, Int.ofNat 17440310,
    Int.ofNat 5057713, Int.negSucc 16400328, Int.negSucc 250153, Int.ofNat 12488888, Int.ofNat 181945, Int.negSucc 8811589, Int.negSucc 902575, Int.ofNat 5820142,
    Int.ofNat 1163396, Int.negSucc 3654761, Int.negSucc 989998, Int.ofNat 2302476, Int.ofNat 603583, Int.negSucc 1509187, Int.negSucc 185275, Int.ofNat 964888,
    Int.negSucc 123910, Int.negSucc 507628, Int.ofNat 244276, Int.ofNat 153909, Int.negSucc 189849, Int.ofNat 27088, Int.ofNat 69723, Int.negSucc 51427,
    Int.ofNat 3972, Int.ofNat 16430, Int.negSucc 12454, Int.ofNat 3147, Int.ofNat 1625, Int.negSucc 2108, Int.ofNat 1122, Int.negSucc 308,
    Int.negSucc 31, Int.ofNat 90, Int.negSucc 61, Int.ofNat 29, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p4 : List (List Int) := [
  [
    Int.negSucc 3037925849421, Int.ofNat 5920750065297, Int.negSucc 5164135528574, Int.ofNat 3435764797755, Int.negSucc 1088618082422, Int.negSucc 838614448558, Int.ofNat 1519397462638, Int.negSucc 1037525380198,
    Int.ofNat 160284952057, Int.ofNat 415726049197, Int.negSucc 513585762768, Int.ofNat 344660118855, Int.negSucc 156531544657, Int.ofNat 49943465463, Int.negSucc 11146405092, Int.ofNat 1704022363,
    Int.negSucc 135204400, Int.ofNat 3351618, Int.negSucc 43663779, Int.ofNat 44181975, Int.negSucc 27590838, Int.ofNat 10836586, Int.ofNat 15647846, Int.negSucc 39697057,
    Int.ofNat 37163213, Int.negSucc 5395678, Int.negSucc 29177499, Int.ofNat 35907466, Int.negSucc 8387761, Int.negSucc 23013914, Int.ofNat 24240282, Int.ofNat 741810,
    Int.negSucc 19244178, Int.ofNat 9080686, Int.ofNat 11364473, Int.negSucc 8825950, Int.negSucc 7226919, Int.ofNat 5793283, Int.ofNat 5372484, Int.negSucc 3333944,
    Int.negSucc 4048553, Int.ofNat 1927767, Int.ofNat 2863834, Int.negSucc 1270667, Int.negSucc 1858284, Int.ofNat 997537, Int.ofNat 1023805, Int.negSucc 816632,
    Int.negSucc 368121, Int.ofNat 572860, Int.negSucc 34129, Int.negSucc 277276, Int.ofNat 152918, Int.ofNat 48631, Int.negSucc 93286, Int.ofNat 35800,
    Int.ofNat 13641, Int.negSucc 22376, Int.ofNat 10609, Int.negSucc 214, Int.negSucc 3133, Int.ofNat 2412, Int.negSucc 989, Int.ofNat 151,
    Int.ofNat 115, Int.negSucc 122, Int.ofNat 71, Int.negSucc 32, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3139156727077, Int.negSucc 6048566870041, Int.ofNat 4985457120746, Int.negSucc 2651952169674, Int.negSucc 382437437410, Int.ofNat 2653910917634, Int.negSucc 3087331425493, Int.ofNat 1936410463485,
    Int.negSucc 384333000449, Int.negSucc 572700456529, Int.ofNat 743479304862, Int.negSucc 497137351733, Int.ofNat 222697243379, Int.negSucc 69921580158, Int.ofNat 15404614830, Int.negSucc 2338561283,
    Int.ofNat 198242228, Int.negSucc 15560351, Int.ofNat 28843401, Int.negSucc 599662, Int.negSucc 19569627, Int.ofNat 25590846, Int.negSucc 26059777, Int.ofNat 11603018,
    Int.ofNat 13570702, Int.negSucc 28389676, Int.ofNat 20915232, Int.ofNat 1214576, Int.negSucc 22421341, Int.ofNat 21540399, Int.ofNat 2388902, Int.negSucc 19890271,
    Int.ofNat 11255272, Int.ofNat 9471227, Int.negSucc 12962667, Int.negSucc 3348560, Int.ofNat 9634296, Int.ofNat 1930694, Int.negSucc 6281591, Int.negSucc 1911995,
    Int.ofNat 4062862, Int.ofNat 1687096, Int.negSucc 2717771, Int.negSucc 1132077, Int.ofNat 1860090, Int.ofNat 484610, Int.negSucc 1216641, Int.ofNat 29576,
    Int.ofNat 665417, Int.negSucc 263781, Int.negSucc 232194, Int.ofNat 232351, Int.negSucc 6344, Int.negSucc 95114, Int.ofNat 56203, Int.ofNat 2787,
    Int.negSucc 22250, Int.ofNat 13537, Int.negSucc 2058, Int.negSucc 2662, Int.ofNat 2503, Int.negSucc 1137, Int.ofNat 230, Int.ofNat 88,
    Int.negSucc 117, Int.ofNat 72, Int.negSucc 33, Int.ofNat 13, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1020920485976, Int.ofNat 1954637795273, Int.negSucc 1529768796724, Int.ofNat 569132229353, Int.ofNat 696656290364, Int.negSucc 1639377466197, Int.ofNat 1777052192965, Int.negSucc 1198742552074,
    Int.ofNat 419416279172, Int.ofNat 101837601468, Int.negSucc 254536417314, Int.ofNat 191054411811, Int.negSucc 89815954762, Int.ofNat 28950119189, Int.negSucc 6496712879, Int.ofNat 1002428347,
    Int.negSucc 78099798, Int.negSucc 8148468, Int.ofNat 10462151, Int.negSucc 20856589, Int.ofNat 18719507, Int.negSucc 5798949, Int.negSucc 6087958, Int.ofNat 16111826,
    Int.negSucc 21404357, Int.ofNat 7884862, Int.ofNat 12710463, Int.negSucc 21378402, Int.ofNat 12656271, Int.ofNat 9181515, Int.negSucc 20316895, Int.ofNat 8122377,
    Int.ofNat 11334646, Int.negSucc 15539847, Int.negSucc 1845243, Int.ofNat 14420339, Int.negSucc 1662872, Int.negSucc 10592374, Int.ofNat 1480453, Int.ofNat 7131541,
    Int.negSucc 666580, Int.negSucc 4647512, Int.ofNat 343665, Int.ofNat 2927910, Int.negSucc 440316, Int.negSucc 1691802, Int.ofNat 592856, Int.ofNat 793093,
    Int.negSucc 559721, Int.negSucc 213423, Int.ofNat 349878, Int.negSucc 49035, Int.negSucc 125403, Int.ofNat 81791, Int.ofNat 5164, Int.negSucc 32674,
    Int.ofNat 16942, Int.ofNat 416, Int.negSucc 5464, Int.ofNat 3374, Int.negSucc 728, Int.negSucc 374, Int.ofNat 429, Int.negSucc 212,
    Int.ofNat 58, Int.ofNat 0, Int.negSucc 10, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 378931892159, Int.ofNat 734976716793, Int.negSucc 662832585018, Int.ofNat 552319855453, Int.negSucc 448730358548, Int.ofNat 397304687961, Int.negSucc 391305976225, Int.ofNat 377331474032,
    Int.negSucc 314511017536, Int.ofNat 213138956219, Int.negSucc 114310282671, Int.ofNat 47680249535, Int.negSucc 15191897294, Int.ofNat 3614254469, Int.negSucc 615208440, Int.ofNat 71167021,
    Int.negSucc 10494964, Int.ofNat 8949197, Int.negSucc 8370211, Int.ofNat 3586278, Int.ofNat 2517193, Int.negSucc 9367813, Int.ofNat 7026826, Int.negSucc 2910398,
    Int.negSucc 2197006, Int.ofNat 10065329, Int.negSucc 9652751, Int.ofNat 2148886, Int.ofNat 9986938, Int.negSucc 14685464, Int.ofNat 1605054, Int.ofNat 12200749,
    Int.negSucc 12145263, Int.negSucc 1741801, Int.ofNat 14984987, Int.negSucc 5444202, Int.negSucc 12501335, Int.ofNat 6830265, Int.ofNat 8723182, Int.negSucc 5322686,
    Int.negSucc 5563483, Int.ofNat 3573564, Int.ofNat 3283649, Int.negSucc 2426749, Int.negSucc 1672001, Int.ofNat 1696809, Int.ofNat 584147, Int.negSucc 1078694,
    Int.ofNat 21557, Int.ofNat 522222, Int.negSucc 212022, Int.negSucc 139265, Int.ofNat 155317, Int.negSucc 21064, Int.negSucc 49028, Int.ofNat 35001,
    Int.negSucc 3335, Int.negSucc 9739, Int.ofNat 7317, Int.negSucc 1901, Int.negSucc 815, Int.ofNat 1102, Int.negSucc 588, Int.ofNat 165,
    Int.ofNat 10, Int.negSucc 43, Int.ofNat 30, Int.negSucc 14, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 607176451235, Int.negSucc 1172170521938, Int.ofNat 994566350270, Int.negSucc 629979576711, Int.ofNat 177873964365, Int.ofNat 144882794816, Int.negSucc 201067244594, Int.ofNat 53782376360,
    Int.ofNat 118610078279, Int.negSucc 190619504827, Int.ofNat 159809012980, Int.negSucc 91289696354, Int.ofNat 37550044253, Int.negSucc 11164517678, Int.ofNat 2362360353, Int.negSucc 344448539,
    Int.ofNat 26474036, Int.negSucc 740467, Int.ofNat 743018, Int.ofNat 508587, Int.negSucc 1790136, Int.negSucc 132283, Int.ofNat 4135007, Int.negSucc 3607984,
    Int.ofNat 3099123, Int.ofNat 1523343, Int.negSucc 6052932, Int.ofNat 5816103, Int.negSucc 3728188, Int.negSucc 4921547, Int.ofNat 10686623, Int.negSucc 4291032,
    Int.negSucc 5728536, Int.ofNat 11407211, Int.negSucc 3541207, Int.negSucc 11940777, Int.ofNat 8676020, Int.ofNat 8672484, Int.negSucc 8751675, Int.negSucc 5077459,
    Int.ofNat 6621409, Int.ofNat 2464778, Int.negSucc 4423519, Int.negSucc 807275, Int.ofNat 2726591, Int.negSucc 131009, Int.negSucc 1447320, Int.ofNat 492851,
    Int.ofNat 545051, Int.negSucc 439777, Int.negSucc 57766, Int.ofNat 217064, Int.negSucc 82606, Int.negSucc 42587, Int.ofNat 54379, Int.negSucc 16324,
    Int.negSucc 8801, Int.ofNat 10977, Int.negSucc 4517, Int.negSucc 182, Int.ofNat 1416, Int.negSucc 982, Int.ofNat 369, Int.negSucc 43,
    Int.negSucc 49, Int.ofNat 47, Int.negSucc 26, Int.ofNat 11, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 354494508302, Int.ofNat 685742131588, Int.negSucc 576578018115, Int.ofNat 334285247374, Int.negSucc 15405850174, Int.negSucc 229765176321, Int.ofNat 288551280974, Int.negSucc 183508290864,
    Int.ofNat 33362153928, Int.ofNat 60218813834, Int.negSucc 76286357050, Int.ofNat 50903051576, Int.negSucc 22858924399, Int.ofNat 7207086250, Int.negSucc 1596774369, Int.ofNat 244038620,
    Int.negSucc 21358897, Int.ofNat 845531, Int.negSucc 2141226, Int.ofNat 1408514, Int.ofNat 700181, Int.ofNat 611281, Int.ofNat 1618166, Int.negSucc 3247295,
    Int.ofNat 3023633, Int.negSucc 3542128, Int.negSucc 449345, Int.ofNat 3798084, Int.negSucc 5733999, Int.ofNat 5277829, Int.ofNat 2587218, Int.negSucc 8318968,
    Int.ofNat 6227532, Int.ofNat 1256997, Int.negSucc 10628136, Int.ofNat 7018970, Int.ofNat 8808654, Int.negSucc 10186968, Int.negSucc 4740206, Int.ofNat 8926893,
    Int.ofNat 1468333, Int.negSucc 6148915, Int.ofNat 347931, Int.ofNat 3563783, Int.negSucc 1046287, Int.negSucc 1642745, Int.ofNat 1030467, Int.ofNat 451286,
    Int.negSucc 654037, Int.ofNat 71282, Int.ofNat 250258, Int.negSucc 148468, Int.negSucc 22772, Int.ofNat 67236, Int.negSucc 29778, Int.negSucc 5321,
    Int.ofNat 12911, Int.negSucc 6622, Int.ofNat 597, Int.ofNat 1440, Int.negSucc 1172, Int.ofNat 485, Int.negSucc 80, Int.negSucc 47,
    Int.ofNat 52, Int.negSucc 30, Int.ofNat 13, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 117827230571, Int.negSucc 229170707328, Int.ofNat 190099389356, Int.negSucc 90833705247, Int.negSucc 51761264845, Int.ofNat 172512023668, Int.negSucc 211705193818, Int.ofNat 165946467122,
    Int.negSucc 83446683946, Int.ofNat 17083018120, Int.ofNat 12280082482, Int.negSucc 14596093208, Int.ofNat 7999287435, Int.negSucc 2807606717, Int.ofNat 668310347, Int.negSucc 108786245,
    Int.ofNat 9310127, Int.ofNat 2514924, Int.negSucc 1427765, Int.ofNat 3343154, Int.negSucc 3431136, Int.ofNat 2173437, Int.negSucc 2303447, Int.negSucc 428374,
    Int.ofNat 2347311, Int.negSucc 4377061, Int.ofNat 4663872, Int.negSucc 1168182, Int.negSucc 1697877, Int.ofNat 5532014, Int.negSucc 6306481, Int.ofNat 158125,
    Int.ofNat 5489333, Int.negSucc 7384902, Int.ofNat 2686661, Int.ofNat 8313498, Int.negSucc 9014911, Int.negSucc 4543043, Int.ofNat 9882218, Int.ofNat 544966,
    Int.negSucc 7351844, Int.ofNat 1632757, Int.ofNat 4160424, Int.negSucc 2118554, Int.negSucc 1672594, Int.ofNat 1647211, Int.ofNat 247099, Int.negSucc 879801,
    Int.ofNat 254226, Int.ofNat 271812, Int.negSucc 231376, Int.ofNat 6545, Int.ofNat 82941, Int.negSucc 47199, Int.negSucc 1637, Int.ofNat 16204,
    Int.negSucc 9333, Int.ofNat 1120, Int.ofNat 1859, Int.negSucc 1522, Int.ofNat 571, Int.negSucc 41, Int.negSucc 93, Int.ofNat 73,
    Int.negSucc 33, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9872420662, Int.ofNat 20008309938, Int.negSucc 13291122050, Int.negSucc 13087193238, Int.ofNat 58435794007, Int.negSucc 102711404123, Int.ofNat 121205746189, Int.negSucc 105305237927,
    Int.ofNat 68201379120, Int.negSucc 31569556904, Int.ofNat 8789574246, Int.negSucc 4693192, Int.negSucc 1310836715, Int.ofNat 669194783, Int.negSucc 186624847, Int.ofNat 32182858,
    Int.negSucc 60475, Int.negSucc 3094872, Int.ofNat 1447472, Int.negSucc 971607, Int.negSucc 1169605, Int.ofNat 2128298, Int.negSucc 3135139, Int.ofNat 3279635,
    Int.negSucc 2071188, Int.ofNat 624262, Int.ofNat 2993317, Int.negSucc 4804666, Int.ofNat 3803329, Int.negSucc 1298484, Int.negSucc 4018528, Int.ofNat 6489964,
    Int.negSucc 3113246, Int.negSucc 2238666, Int.ofNat 7238410, Int.negSucc 5401198, Int.negSucc 4969526, Int.ofNat 8944939, Int.ofNat 459350, Int.negSucc 7644748,
    Int.ofNat 2453694, Int.ofNat 4368334, Int.negSucc 3031538, Int.negSucc 1492345, Int.ofNat 2203173, Int.negSucc 84941, Int.negSucc 1053660, Int.ofNat 497722,
    Int.ofNat 248689, Int.negSucc 328806, Int.ofNat 61715, Int.ofNat 94477, Int.negSucc 73432, Int.ofNat 7750, Int.ofNat 20018, Int.negSucc 14393,
    Int.ofNat 2766, Int.ofNat 2406, Int.negSucc 2314, Int.ofNat 904, Int.negSucc 39, Int.negSucc 181, Int.ofNat 133, Int.negSucc 54,
    Int.ofNat 12, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p5 : List (List Int) := [
  [
    Int.negSucc 15811541822, Int.ofNat 30229831031, Int.negSucc 28392997880, Int.ofNat 30994682724, Int.negSucc 40337607852, Int.ofNat 52317841739, Int.negSucc 58478693940, Int.ofNat 53091863014,
    Int.negSucc 38170953395, Int.ofNat 21229983909, Int.negSucc 8778821194, Int.ofNat 2478210776, Int.negSucc 361439969, Int.negSucc 31095504, Int.ofNat 29384129, Int.negSucc 8164094,
    Int.ofNat 1627943, Int.negSucc 1917956, Int.ofNat 2396267, Int.negSucc 2769031, Int.ofNat 2359655, Int.negSucc 1208785, Int.negSucc 26488, Int.ofNat 2098803,
    Int.negSucc 2879425, Int.ofNat 3209815, Int.negSucc 2523106, Int.negSucc 376506, Int.ofNat 2828235, Int.negSucc 4500544, Int.ofNat 3684898, Int.ofNat 990142,
    Int.negSucc 4858885, Int.ofNat 5040685, Int.negSucc 1196191, Int.negSucc 5455048, Int.ofNat 6697456, Int.ofNat 1330454, Int.negSucc 7239568, Int.ofNat 2418304,
    Int.ofNat 4405833, Int.negSucc 3499619, Int.negSucc 1299266, Int.ofNat 2573165, Int.negSucc 418436, Int.negSucc 1139198, Int.ofNat 736226, Int.ofNat 177832,
    Int.negSucc 410534, Int.ofNat 135928, Int.ofNat 90550, Int.negSucc 101260, Int.ofNat 24559, Int.ofNat 20576, Int.negSucc 20494, Int.ofNat 6206,
    Int.ofNat 2223, Int.negSucc 3232, Int.ofNat 1545, Int.negSucc 207, Int.negSucc 238, Int.ofNat 215, Int.negSucc 99, Int.ofNat 25,
    Int.ofNat 1, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 12839699018, Int.negSucc 24761566820, Int.ofNat 22626926627, Int.negSucc 20908241189, Int.ofNat 21162025342, Int.negSucc 23131498935, Int.ofNat 24361983537, Int.negSucc 22287464205,
    Int.ofNat 16731533129, Int.negSucc 9984017776, Int.ofNat 4605678216, Int.negSucc 1583078044, Int.ofNat 381006857, Int.negSucc 55520529, Int.ofNat 363512, Int.ofNat 3197937,
    Int.negSucc 2129986, Int.ofNat 1192913, Int.negSucc 177104, Int.negSucc 775058, Int.ofNat 2077890, Int.negSucc 2524036, Int.ofNat 2742293, Int.negSucc 2010740,
    Int.ofNat 256450, Int.ofNat 1305654, Int.negSucc 3009643, Int.ofNat 3346504, Int.negSucc 1908286, Int.negSucc 382280, Int.ofNat 3370520, Int.negSucc 4370596,
    Int.ofNat 1801378, Int.ofNat 2107158, Int.negSucc 4977344, Int.ofNat 3692905, Int.ofNat 2480744, Int.negSucc 6186398, Int.ofNat 1654939, Int.ofNat 4350884,
    Int.negSucc 3488614, Int.negSucc 1234472, Int.ofNat 2762278, Int.negSucc 648475, Int.negSucc 1175985, Int.ofNat 925544, Int.ofNat 94492, Int.negSucc 468183,
    Int.ofNat 210348, Int.ofNat 74693, Int.negSucc 124216, Int.ofNat 44536, Int.ofNat 17318, Int.negSucc 25730, Int.ofNat 10608, Int.ofNat 1123,
    Int.negSucc 3888, Int.ofNat 2310, Int.negSucc 540, Int.negSucc 216, Int.ofNat 286, Int.negSucc 155, Int.ofNat 49, Int.negSucc 3,
    Int.negSucc 7, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6317616465, Int.ofNat 12224260735, Int.negSucc 11135736647, Int.ofNat 9857622890, Int.negSucc 9051185700, Int.ofNat 8926329269, Int.negSucc 8869887910, Int.ofNat 7993272110,
    Int.negSucc 6064316833, Int.ofNat 3715356224, Int.negSucc 1787246117, Int.ofNat 655911860, Int.negSucc 177140944, Int.ofNat 33435181, Int.negSucc 4245267, Int.ofNat 1124929,
    Int.negSucc 1504980, Int.ofNat 2157263, Int.negSucc 2163057, Int.ofNat 2011962, Int.negSucc 1275910, Int.ofNat 124083, Int.ofNat 989731, Int.negSucc 2212742,
    Int.ofNat 2593478, Int.negSucc 2176621, Int.ofNat 886284, Int.ofNat 1198761, Int.negSucc 2701039, Int.ofNat 3072110, Int.negSucc 1793799, Int.negSucc 1151505,
    Int.ofNat 3500179, Int.negSucc 3345362, Int.ofNat 663168, Int.ofNat 3255503, Int.negSucc 4518216, Int.ofNat 437865, Int.ofNat 4109265, Int.negSucc 3007158,
    Int.negSucc 1309204, Int.ofNat 2764353, Int.negSucc 731519, Int.negSucc 1190691, Int.ofNat 1050143, Int.ofNat 24054, Int.negSucc 507248, Int.ofNat 275295,
    Int.ofNat 54512, Int.negSucc 142050, Int.ofNat 64397, Int.ofNat 11905, Int.negSucc 29764, Int.ofNat 15176, Int.negSucc 543, Int.negSucc 4232,
    Int.ofNat 3055, Int.negSucc 959, Int.negSucc 127, Int.ofNat 333, Int.negSucc 211, Int.ofNat 79, Int.negSucc 13, Int.negSucc 6,
    Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2412315604, Int.negSucc 4677206438, Int.ofNat 4266204878, Int.negSucc 3724916990, Int.ofNat 3270936124, Int.negSucc 3021347371, Int.ofNat 2843904847, Int.negSucc 2489798289,
    Int.ofNat 1871802054, Int.negSucc 1151470168, Int.ofNat 562449264, Int.negSucc 212884581, Int.ofNat 61449468, Int.negSucc 13901018, Int.ofNat 3400364, Int.negSucc 1497915,
    Int.ofNat 977826, Int.negSucc 299640, Int.negSucc 497380, Int.ofNat 1209047, Int.negSucc 1870576, Int.ofNat 1997546, Int.negSucc 1740390, Int.ofNat 881891,
    Int.ofNat 383391, Int.negSucc 1556207, Int.ofNat 2381113, Int.negSucc 2199849, Int.ofNat 923568, Int.ofNat 894883, Int.negSucc 2532945, Int.ofNat 2823735,
    Int.negSucc 1097631, Int.negSucc 1515024, Int.ofNat 3194002, Int.negSucc 2516891, Int.negSucc 818224, Int.ofNat 3600285, Int.negSucc 2146034, Int.negSucc 1478986,
    Int.ofNat 2568177, Int.negSucc 646628, Int.negSucc 1191319, Int.ofNat 1094406, Int.negSucc 17103, Int.negSucc 529752, Int.ofNat 324307, Int.ofNat 34906,
    Int.negSucc 155260, Int.ofNat 82577, Int.ofNat 5550, Int.negSucc 32829, Int.ofNat 19630, Int.negSucc 2506, Int.negSucc 4355, Int.ofNat 3758,
    Int.negSucc 1421, Int.ofNat 5, Int.ofNat 361, Int.negSucc 266, Int.ofNat 113, Int.negSucc 25, Int.negSucc 4, Int.ofNat 8,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 771094765, Int.ofNat 1497010315, Int.negSucc 1368231223, Int.ofNat 1189387394, Int.negSucc 1020336469, Int.ofNat 900666072, Int.negSucc 806549974, Int.ofNat 680597649,
    Int.negSucc 500745437, Int.ofNat 305133715, Int.negSucc 148867327, Int.ofNat 56696189, Int.negSucc 16250016, Int.ofNat 3125188, Int.ofNat 221274, Int.negSucc 1094519,
    Int.ofNat 1410295, Int.negSucc 1596666, Int.ofNat 1436223, Int.negSucc 1100549, Int.ofNat 414183, Int.ofNat 393579, Int.negSucc 1184879, Int.ofNat 1767344,
    Int.negSucc 1792600, Int.ofNat 1258608, Int.negSucc 161140, Int.negSucc 1132466, Int.ofNat 2045936, Int.negSucc 2042788, Int.ofNat 968139, Int.ofNat 833322,
    Int.negSucc 2324603, Int.ofNat 2249841, Int.negSucc 608714, Int.negSucc 1675847, Int.ofNat 2791651, Int.negSucc 1103554, Int.negSucc 1640183, Int.ofNat 2189173,
    Int.negSucc 413502, Int.negSucc 1177515, Int.ofNat 1050562, Int.negSucc 17166, Int.negSucc 536918, Int.ofNat 350743, Int.ofNat 20467, Int.negSucc 163743,
    Int.ofNat 97334, Int.negSucc 777, Int.negSucc 34970, Int.ofNat 23731, Int.negSucc 4602, Int.negSucc 4302, Int.ofNat 4410, Int.negSucc 1908,
    Int.ofNat 170, Int.ofNat 374, Int.negSucc 319, Int.ofNat 149, Int.negSucc 40, Int.negSucc 1, Int.ofNat 9, Int.negSucc 6,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 212991766, Int.negSucc 413683172, Int.ofNat 378517915, Int.negSucc 328092698, Int.ofNat 277032891, Int.negSucc 235833116, Int.ofNat 201546501, Int.negSucc 162987641,
    Int.ofNat 116133677, Int.negSucc 68929385, Int.ofNat 32610142, Int.negSucc 11576245, Int.ofNat 2450621, Int.ofNat 346261, Int.negSucc 886796, Int.ofNat 653054,
    Int.negSucc 299783, Int.negSucc 228377, Int.ofNat 714996, Int.negSucc 1155903, Int.ofNat 1416878, Int.negSucc 1353078, Int.ofNat 1005410, Int.negSucc 282878,
    Int.negSucc 544728, Int.ofNat 1314958, Int.negSucc 1668936, Int.ofNat 1399161, Int.negSucc 505433, Int.negSucc 742905, Int.ofNat 1686045, Int.negSucc 1848374,
    Int.ofNat 848729, Int.ofNat 772111, Int.negSucc 1885188, Int.ofNat 1758312, Int.negSucc 119533, Int.negSucc 1670387, Int.ofNat 1667036, Int.negSucc 94727,
    Int.negSucc 1135397, Int.ofNat 924332, Int.ofNat 24381, Int.negSucc 529835, Int.ofNat 350762, Int.ofNat 15143, Int.negSucc 167781, Int.ofNat 106932,
    Int.negSucc 5903, Int.negSucc 36262, Int.ofNat 27145, Int.negSucc 6619, Int.negSucc 4110, Int.ofNat 4981, Int.negSucc 2397, Int.ofNat 359,
    Int.ofNat 373, Int.negSucc 370, Int.ofNat 188, Int.negSucc 57, Int.ofNat 2, Int.ofNat 9, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 51463877, Int.ofNat 99928978, Int.negSucc 91371532, Int.ofNat 78879030, Int.negSucc 65677705, Int.ofNat 54175367, Int.negSucc 44349912, Int.ofNat 34331778,
    Int.negSucc 23664201, Int.ofNat 13689307, Int.negSucc 6493709, Int.ofNat 2479247, Int.negSucc 985122, Int.ofNat 652006, Int.negSucc 807218, Int.ofNat 978872,
    Int.negSucc 1097123, Int.ofNat 1090544, Int.negSucc 883912, Int.ofNat 562140, Int.negSucc 30057, Int.negSucc 488256, Int.ofNat 1004846, Int.negSucc 1265736,
    Int.ofNat 1203066, Int.negSucc 765457, Int.negSucc 14119, Int.ofNat 806012, Int.negSucc 1396776, Int.ofNat 1358365, Int.negSucc 690248, Int.negSucc 382355,
    Int.ofNat 1360656, Int.negSucc 1478059, Int.ofNat 696276, Int.ofNat 594184, Int.negSucc 1494075, Int.ofNat 1069373, Int.ofNat 225637, Int.negSucc 1044466,
    Int.ofNat 732985, Int.ofNat 95458, Int.negSucc 507495, Int.ofNat 324363, Int.ofNat 20455, Int.negSucc 167780, Int.ofNat 110254, Int.negSucc 8766,
    Int.negSucc 36905, Int.ofNat 29580, Int.negSucc 8297, Int.negSucc 3849, Int.ofNat 5440, Int.negSucc 2848, Int.ofNat 557, Int.ofNat 359,
    Int.negSucc 416, Int.ofNat 227, Int.negSucc 76, Int.ofNat 7, Int.ofNat 10, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 11410112, Int.negSucc 22208994, Int.ofNat 20307588, Int.negSucc 17621226, Int.ofNat 14620758, Int.negSucc 11970063, Int.ofNat 9594434, Int.negSucc 7402733,
    Int.ofNat 5211977, Int.negSucc 3361486, Int.ofNat 2033133, Int.negSucc 1305176, Int.ofNat 958335, Int.negSucc 747284, Int.ofNat 574188, Int.negSucc 295442,
    Int.ofNat 25475, Int.ofNat 349339, Int.negSucc 635578, Int.ofNat 910963, Int.negSucc 998323, Int.ofNat 912741, Int.negSucc 619294, Int.ofNat 112396,
    Int.ofNat 415066, Int.negSucc 925255, Int.ofNat 1111500, Int.negSucc 956425, Int.ofNat 402025, Int.ofNat 377871, Int.negSucc 983128, Int.ofNat 1195086,
    Int.negSucc 726453, Int.negSucc 153985, Int.ofNat 918455, Int.negSucc 1120421, Int.ofNat 487615, Int.ofNat 467617, Int.negSucc 891808, Int.ofNat 503693,
    Int.ofNat 175508, Int.negSucc 467434, Int.ofNat 275090, Int.ofNat 34955, Int.negSucc 163753, Int.ofNat 106934, Int.negSucc 8766, Int.negSucc 37093,
    Int.ofNat 30844, Int.negSucc 9407, Int.negSucc 3609, Int.ofNat 5771, Int.negSucc 3225, Int.ofNat 743, Int.ofNat 335, Int.negSucc 455,
    Int.ofNat 265, Int.negSucc 96, Int.ofNat 13, Int.ofNat 9, Int.negSucc 10, Int.ofNat 6, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p6 : List (List Int) := [
  [
    Int.negSucc 2507859, Int.ofNat 4883264, Int.negSucc 4496999, Int.ofNat 3937869, Int.negSucc 3298561, Int.ofNat 2696053, Int.negSucc 2115141, Int.ofNat 1587121,
    Int.negSucc 1045709, Int.ofNat 610813, Int.negSucc 212498, Int.negSucc 36433, Int.ofNat 295656, Int.negSucc 450685, Int.ofNat 644216, Int.negSucc 729807,
    Int.ofNat 796750, Int.negSucc 738165, Int.ofNat 584394, Int.negSucc 336989, Int.negSucc 23914, Int.ofNat 358406, Int.negSucc 703720, Int.ofNat 847095,
    Int.negSucc 828770, Int.ofNat 543743, Int.negSucc 70774, Int.negSucc 428770, Int.ofNat 842586, Int.negSucc 886315, Int.ofNat 589940, Int.ofNat 6870,
    Int.negSucc 620765, Int.ofNat 864711, Int.negSucc 639661, Int.ofNat 15624, Int.ofNat 579207, Int.negSucc 682866, Int.ofNat 270255, Int.ofNat 241784,
    Int.negSucc 408088, Int.ofNat 209614, Int.ofNat 54701, Int.negSucc 155303, Int.ofNat 97343, Int.negSucc 5905, Int.negSucc 36904, Int.ofNat 30844,
    Int.negSucc 9795, Int.negSucc 3467, Int.ofNat 5970, Int.negSucc 3496, Int.ofNat 895, Int.ofNat 309, Int.negSucc 485, Int.ofNat 299,
    Int.negSucc 114, Int.ofNat 20, Int.ofNat 9, Int.negSucc 11, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 241050, Int.negSucc 421839, Int.ofNat 370736, Int.negSucc 217972, Int.ofNat 108018, Int.ofNat 70528, Int.negSucc 184089, Int.ofNat 352920,
    Int.negSucc 444963, Int.ofNat 564478, Int.negSucc 593426, Int.ofNat 622668, Int.negSucc 573601, Int.ofNat 499151, Int.negSucc 370959, Int.ofNat 187876,
    Int.ofNat 4788, Int.negSucc 253844, Int.ofNat 438102, Int.negSucc 628346, Int.ofNat 672887, Int.negSucc 641926, Int.ofNat 447176, Int.negSucc 148014,
    Int.negSucc 192724, Int.ofNat 531052, Int.negSucc 685134, Int.ofNat 667858, Int.negSucc 382919, Int.negSucc 40271, Int.ofNat 445970, Int.negSucc 679646,
    Int.ofNat 560470, Int.negSucc 181498, Int.negSucc 280158, Int.ofNat 551176, Int.negSucc 443681, Int.ofNat 66817, Int.ofNat 276176, Int.negSucc 331190,
    Int.ofNat 136904, Int.ofNat 74368, Int.negSucc 141959, Int.ofNat 82555, Int.negSucc 772, Int.negSucc 36263, Int.ofNat 29580, Int.negSucc 9407,
    Int.negSucc 3467, Int.ofNat 6036, Int.negSucc 3637, Int.ofNat 995, Int.ofNat 287, Int.negSucc 507, Int.ofNat 326, Int.negSucc 131,
    Int.ofNat 26, Int.ofNat 8, Int.negSucc 12, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 166848, Int.negSucc 323112, Int.ofNat 337029, Int.negSucc 326687, Int.ofNat 330110, Int.negSucc 309247, Int.ofNat 289717, Int.negSucc 250559,
    Int.ofNat 193496, Int.negSucc 124494, Int.ofNat 19857, Int.ofNat 75443, Int.negSucc 212598, Int.ofNat 308581, Int.negSucc 438144, Int.ofNat 491191,
    Int.negSucc 549864, Int.ofNat 506774, Int.negSucc 431750, Int.ofNat 267649, Int.negSucc 57033, Int.negSucc 166562, Int.ofNat 394280, Int.negSucc 513632,
    Int.ofNat 555114, Int.negSucc 419670, Int.ofNat 185447, Int.ofNat 120042, Int.negSucc 397040, Int.ofNat 513866, Int.negSucc 454140, Int.ofNat 187576,
    Int.ofNat 142313, Int.negSucc 383532, Int.ofNat 416402, Int.negSucc 213278, Int.negSucc 80016, Int.ofNat 270470, Int.negSucc 242959, Int.ofNat 66804,
    Int.ofNat 88721, Int.negSucc 123661, Int.ofNat 64252, Int.ofNat 5583, Int.negSucc 34977, Int.ofNat 27146, Int.negSucc 8297, Int.negSucc 3609,
    Int.ofNat 5970, Int.negSucc 3637, Int.ofNat 1029, Int.ofNat 274, Int.negSucc 520, Int.ofNat 345, Int.negSucc 144, Int.ofNat 31,
    Int.ofNat 7, Int.negSucc 13, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 100992, Int.negSucc 221060, Int.ofNat 215301, Int.negSucc 249122, Int.ofNat 255653, Int.negSucc 302372, Int.ofNat 314971, Int.negSucc 367587,
    Int.ofNat 378559, Int.negSucc 426363, Int.ofNat 422866, Int.negSucc 444338, Int.ofNat 406371, Int.negSucc 375044, Int.ofNat 287243, Int.negSucc 187933,
    Int.ofNat 55678, Int.ofNat 94117, Int.negSucc 227679, Int.ofNat 361167, Int.negSucc 416361, Int.ofNat 436707, Int.negSucc 345348, Int.ofNat 204313,
    Int.ofNat 834, Int.negSucc 207660, Int.ofNat 352249, Int.negSucc 411441, Int.ofNat 320637, Int.negSucc 139366, Int.negSucc 97473, Int.ofNat 282191,
    Int.negSucc 331652, Int.ofNat 233858, Int.negSucc 29669, Int.negSucc 157922, Int.ofNat 228230, Int.negSucc 153354, Int.ofNat 8200, Int.ofNat 94044,
    Int.negSucc 101177, Int.ofNat 44528, Int.ofNat 11903, Int.negSucc 32828, Int.ofNat 23730, Int.negSucc 6619, Int.negSucc 3849, Int.ofNat 5771,
    Int.negSucc 3496, Int.ofNat 995, Int.ofNat 274, Int.negSucc 524, Int.ofNat 355, Int.negSucc 153, Int.ofNat 35, Int.ofNat 7,
    Int.negSucc 13, Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 161302, Int.ofNat 306847, Int.negSucc 317033, Int.ofNat 295895, Int.negSucc 297885, Int.ofNat 268524, Int.negSucc 256135, Int.ofNat 214181,
    Int.negSucc 181202, Int.ofNat 124312, Int.negSucc 66751, Int.negSucc 3640, Int.ofNat 82945, Int.negSucc 155676, Int.ofNat 239020, Int.negSucc 288901,
    Int.ofNat 341590, Int.negSucc 334801, Int.ofNat 317064, Int.negSucc 232129, Int.ofNat 130291, Int.ofNat 8673, Int.negSucc 145975, Int.ofNat 253018,
    Int.negSucc 319060, Int.ofNat 294694, Int.negSucc 212427, Int.ofNat 58568, Int.ofNat 99465, Int.negSucc 221777, Int.ofNat 262600, Int.negSucc 197373,
    Int.ofNat 65182, Int.ofNat 83429, Int.negSucc 171302, Int.ofNat 162607, Int.negSucc 73544, Int.negSucc 32797, Int.ofNat 89076, Int.negSucc 76228,
    Int.ofNat 25588, Int.ofNat 17000, Int.negSucc 29680, Int.ofNat 19610, Int.negSucc 4598, Int.negSucc 4111, Int.ofNat 5440, Int.negSucc 3225,
    Int.ofNat 895, Int.ofNat 287, Int.negSucc 520, Int.ofNat 355, Int.negSucc 155, Int.ofNat 38, Int.ofNat 6, Int.negSucc 14,
    Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 37316, Int.ofNat 79892, Int.negSucc 84491, Int.ofNat 100229, Int.negSucc 113187, Int.ofNat 139120, Int.negSucc 157881, Int.ofNat 191466,
    Int.negSucc 210589, Int.ofNat 244981, Int.negSucc 255419, Int.ofNat 279001, Int.negSucc 268799, Int.ofNat 266339, Int.negSucc 224150, Int.ofNat 183031,
    Int.negSucc 106994, Int.ofNat 29386, Int.ofNat 61516, Int.negSucc 146839, Int.ofNat 209282, Int.negSucc 250468, Int.ofNat 236612, Int.negSucc 192735,
    Int.ofNat 96476, Int.ofNat 9771, Int.negSucc 116819, Int.ofNat 187905, Int.negSucc 199408, Int.ofNat 153722, Int.negSucc 55732, Int.negSucc 48254,
    Int.ofNat 124145, Int.negSucc 138545, Int.ofNat 91218, Int.negSucc 12670, Int.negSucc 54073, Int.ofNat 75182, Int.negSucc 51238, Int.ofNat 9390,
    Int.ofNat 20018, Int.negSucc 25568, Int.ofNat 15135, Int.negSucc 2497, Int.negSucc 4304, Int.ofNat 4981, Int.negSucc 2848, Int.ofNat 743,
    Int.ofNat 309, Int.negSucc 507, Int.ofNat 345, Int.negSucc 153, Int.ofNat 38, Int.ofNat 6, Int.negSucc 14, Int.ofNat 10,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 104405, Int.negSucc 200098, Int.ofNat 207124, Int.negSucc 196386, Int.ofNat 200365, Int.negSucc 185795, Int.ofNat 183786, Int.negSucc 162486,
    Int.ofNat 150295, Int.negSucc 119227, Int.ofNat 92982, Int.negSucc 51209, Int.ofNat 10335, Int.ofNat 37940, Int.negSucc 86904, Int.ofNat 129563,
    Int.negSucc 170357, Int.ofNat 188102, Int.negSucc 198107, Int.ofNat 173194, Int.negSucc 137012, Int.ofNat 70461, Int.ofNat 17, Int.negSucc 73999,
    Int.ofNat 131999, Int.negSucc 157825, Int.ofNat 151475, Int.negSucc 102045, Int.ofNat 34114, Int.ofNat 41939, Int.negSucc 94963, Int.ofNat 110315,
    Int.negSucc 84829, Int.ofNat 30299, Int.ofNat 24684, Int.negSucc 57572, Int.ofNat 55721, Int.negSucc 28779, Int.negSucc 2697, Int.ofNat 20602,
    Int.negSucc 20733, Int.ofNat 10687, Int.negSucc 565, Int.negSucc 4350, Int.ofNat 4409, Int.negSucc 2396, Int.ofNat 557, Int.ofNat 335,
    Int.negSucc 485, Int.ofNat 326, Int.negSucc 144, Int.ofNat 35, Int.ofNat 6, Int.negSucc 14, Int.ofNat 10, Int.negSucc 5,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5663, Int.ofNat 10395, Int.negSucc 5625, Int.negSucc 1491, Int.ofNat 11438, Int.negSucc 25036, Int.ofNat 39242, Int.negSucc 58821,
    Int.ofNat 75290, Int.negSucc 98539, Int.ofNat 113297, Int.negSucc 134987, Int.ofNat 141650, Int.negSucc 153498, Int.ofNat 144435, Int.negSucc 137319,
    Int.ofNat 107490, Int.negSucc 77053, Int.ofNat 30298, Int.ofNat 15622, Int.negSucc 61742, Int.ofNat 100222, Int.negSucc 118824, Int.ofNat 122524,
    Int.negSucc 96534, Int.ofNat 58667, Int.negSucc 4539, Int.negSucc 43037, Int.ofNat 77223, Int.negSucc 86343, Int.ofNat 67620, Int.negSucc 31637,
    Int.negSucc 10671, Int.ofNat 39919, Int.negSucc 48361, Int.ofNat 34970, Int.negSucc 10916, Int.negSucc 10115, Int.ofNat 18932, Int.negSucc 15583,
    Int.ofNat 6633, Int.ofNat 993, Int.negSucc 4199, Int.ofNat 3750, Int.negSucc 1907, Int.ofNat 359, Int.ofNat 359, Int.negSucc 455,
    Int.ofNat 299, Int.negSucc 131, Int.ofNat 31, Int.ofNat 7, Int.negSucc 14, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p7 : List (List Int) := [
  [
    Int.negSucc 53403, Int.ofNat 103123, Int.negSucc 107332, Int.ofNat 103991, Int.negSucc 108086, Int.ofNat 104128, Int.negSucc 106589, Int.ofNat 100363,
    Int.negSucc 98858, Int.ofNat 88303, Int.negSucc 80134, Int.ofNat 63518, Int.negSucc 46791, Int.ofNat 24121, Int.ofNat 293, Int.negSucc 25463,
    Int.ofNat 51876, Int.negSucc 71473, Int.ofNat 89191, Int.negSucc 92679, Int.ofNat 90327, Int.negSucc 71444, Int.ofNat 46219, Int.negSucc 11914,
    Int.negSucc 22194, Int.ofNat 49815, Int.negSucc 66855, Int.ofNat 65434, Int.negSucc 50592, Int.ofNat 22636, Int.ofNat 6550, Int.negSucc 29489,
    Int.ofNat 38848, Int.negSucc 32771, Int.ofNat 16887, Int.ofNat 1274, Int.negSucc 13117, Int.ofNat 15610, Int.negSucc 10604, Int.ofNat 3263,
    Int.ofNat 2061, Int.negSucc 3843, Int.ofNat 3044, Int.negSucc 1419, Int.ofNat 170, Int.ofNat 373, Int.negSucc 416, Int.ofNat 265,
    Int.negSucc 114, Int.ofNat 26, Int.ofNat 7, Int.negSucc 13, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 22395, Int.negSucc 43742, Int.ofNat 42330, Int.negSucc 38512, Int.ofNat 34687, Int.negSucc 27592, Int.ofNat 21280, Int.negSucc 10510,
    Int.ofNat 1864, Int.ofNat 12317, Int.negSucc 22372, Int.ofNat 38308, Int.negSucc 47528, Int.ofNat 61599, Int.negSucc 66287, Int.ofNat 73219,
    Int.negSucc 69235, Int.ofNat 64124, Int.negSucc 49489, Int.ofNat 31604, Int.negSucc 9907, Int.negSucc 13760, Int.ofNat 32176, Int.negSucc 48008,
    Int.ofNat 51026, Int.negSucc 47786, Int.ofNat 32382, Int.negSucc 13379, Int.negSucc 7312, Int.ofNat 23326, Int.negSucc 29885, Int.ofNat 27594,
    Int.negSucc 16543, Int.ofNat 3426, Int.ofNat 7798, Int.negSucc 12744, Int.ofNat 11442, Int.negSucc 6257, Int.ofNat 747, Int.ofNat 2607,
    Int.negSucc 3314, Int.ofNat 2336, Int.negSucc 967, Int.ofNat 7, Int.ofNat 374, Int.negSucc 370, Int.ofNat 227, Int.negSucc 96,
    Int.ofNat 20, Int.ofNat 8, Int.negSucc 13, Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 15496, Int.negSucc 29511, Int.ofNat 32010, Int.negSucc 31576, Int.ofNat 34814, Int.negSucc 35216, Int.ofNat 38595, Int.negSucc 39316,
    Int.ofNat 41832, Int.negSucc 41987, Int.ofNat 42226, Int.negSucc 40612, Int.ofNat 37029, Int.negSucc 32472, Int.ofNat 24112, Int.negSucc 16236,
    Int.ofNat 3867, Int.ofNat 5897, Int.negSucc 18816, Int.ofNat 26747, Int.negSucc 34495, Int.ofNat 35836, Int.negSucc 33427, Int.ofNat 25930,
    Int.negSucc 13881, Int.ofNat 1544, Int.ofNat 11867, Int.negSucc 19731, Int.ofNat 23856, Int.negSucc 20767, Int.ofNat 13475, Int.negSucc 3980,
    Int.negSucc 4852, Int.ofNat 9618, Int.negSucc 10399, Int.ofNat 7244, Int.negSucc 2877, Int.negSucc 879, Int.ofNat 2687, Int.negSucc 2677,
    Int.ofNat 1674, Int.negSucc 579, Int.negSucc 116, Int.ofNat 358, Int.negSucc 319, Int.ofNat 188, Int.negSucc 76, Int.ofNat 13,
    Int.ofNat 9, Int.negSucc 12, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 16717, Int.ofNat 32284, Int.negSucc 32796, Int.ofNat 30902, Int.negSucc 30668, Int.ofNat 27744, Int.negSucc 26476, Int.ofNat 22156,
    Int.negSucc 19496, Int.ofNat 13539, Int.negSucc 9279, Int.ofNat 1886, Int.ofNat 3689, Int.negSucc 11520, Int.ofNat 17296, Int.negSucc 23596,
    Int.ofNat 27575, Int.negSucc 29807, Int.ofNat 29738, Int.negSucc 26075, Int.ofNat 20925, Int.negSucc 12082, Int.ofNat 3664, Int.ofNat 6138,
    Int.negSucc 13089, Int.ofNat 17933, Int.negSucc 18720, Int.ofNat 15674, Int.negSucc 10213, Int.ofNat 2907, Int.ofNat 3167, Int.negSucc 7471,
    Int.ofNat 8501, Int.negSucc 6911, Int.ofNat 3779, Int.negSucc 490, Int.negSucc 1675, Int.ofNat 2427, Int.negSucc 2004, Int.ofNat 1098,
    Int.negSucc 272, Int.negSucc 197, Int.ofNat 328, Int.negSucc 265, Int.ofNat 149, Int.negSucc 57, Int.ofNat 7, Int.ofNat 9,
    Int.negSucc 11, Int.ofNat 8, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1698, Int.negSucc 3429, Int.ofNat 2744, Int.negSucc 2063, Int.ofNat 780, Int.ofNat 664, Int.negSucc 2455, Int.ofNat 4643,
    Int.negSucc 6739, Int.ofNat 9463, Int.negSucc 11448, Int.ofNat 14192, Int.negSucc 15391, Int.ofNat 17296, Int.negSucc 16874, Int.ofNat 16927,
    Int.negSucc 14264, Int.ofNat 11818, Int.negSucc 7113, Int.ofNat 2615, Int.ofNat 2613, Int.negSucc 7236, Int.ofNat 10450, Int.negSucc 12531,
    Int.ofNat 11726, Int.negSucc 9865, Int.ofNat 5609, Int.negSucc 1442, Int.negSucc 2823, Int.ofNat 5568, Int.negSucc 6459, Int.ofNat 5724,
    Int.negSucc 3503, Int.ofNat 1162, Int.ofNat 896, Int.negSucc 1880, Int.ofNat 1956, Int.negSucc 1376, Int.ofNat 633, Int.negSucc 53,
    Int.negSucc 236, Int.ofNat 286, Int.negSucc 211, Int.ofNat 113, Int.negSucc 40, Int.ofNat 2, Int.ofNat 10, Int.negSucc 10,
    Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 5753, Int.negSucc 11000, Int.ofNat 11553, Int.negSucc 11098, Int.ofNat 11619, Int.negSucc 11148, Int.ofNat 11475, Int.negSucc 10862,
    Int.ofNat 10761, Int.negSucc 9839, Int.ofNat 9040, Int.negSucc 7661, Int.ofNat 5964, Int.negSucc 4098, Int.ofNat 1543, Int.ofNat 589,
    Int.negSucc 3540, Int.ofNat 5385, Int.negSucc 7806, Int.ofNat 8577, Int.negSucc 9369, Int.ofNat 8470, Int.negSucc 7050, Int.ofNat 4674,
    Int.negSucc 1706, Int.negSucc 886, Int.ofNat 3537, Int.negSucc 4686, Int.ofNat 5267, Int.negSucc 4358, Int.ofNat 2916, Int.negSucc 1139,
    Int.negSucc 488, Int.ofNat 1380, Int.negSucc 1727, Int.ofNat 1390, Int.negSucc 856, Int.ofNat 286, Int.ofNat 82, Int.negSucc 240,
    Int.ofNat 236, Int.negSucc 161, Int.ofNat 81, Int.negSucc 26, Int.negSucc 1, Int.ofNat 9, Int.negSucc 9, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3895, Int.ofNat 7455, Int.negSucc 7571, Int.ofNat 7009, Int.negSucc 6871, Int.ofNat 6040, Int.negSucc 5581, Int.ofNat 4434,
    Int.negSucc 3586, Int.ofNat 2120, Int.negSucc 878, Int.negSucc 795, Int.ofNat 2300, Int.negSucc 3896, Int.ofNat 5337, Int.negSucc 6397,
    Int.ofNat 7279, Int.negSucc 7314, Int.ofNat 7162, Int.negSucc 5943, Int.ofNat 4638, Int.negSucc 2525, Int.ofNat 582, Int.ofNat 1433,
    Int.negSucc 2976, Int.ofNat 3794, Int.negSucc 4054, Int.ofNat 3343, Int.negSucc 2387, Int.ofNat 987, Int.ofNat 151, Int.negSucc 991,
    Int.ofNat 1362, Int.negSucc 1237, Int.ofNat 901, Int.negSucc 425, Int.ofNat 68, Int.ofNat 155, Int.negSucc 216, Int.ofNat 186,
    Int.negSucc 117, Int.ofNat 54, Int.negSucc 14, Int.negSucc 4, Int.ofNat 9, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 207, Int.negSucc 355, Int.ofNat 276, Int.negSucc 75, Int.negSucc 139, Int.ofNat 476, Int.negSucc 815, Int.ofNat 1268,
    Int.negSucc 1694, Int.ofNat 2204, Int.negSucc 2637, Int.ofNat 3091, Int.negSucc 3398, Int.ofNat 3628, Int.negSucc 3641, Int.ofNat 3474,
    Int.negSucc 3060, Int.ofNat 2415, Int.negSucc 1593, Int.ofNat 606, Int.ofNat 365, Int.negSucc 1301, Int.ofNat 1975, Int.negSucc 2376,
    Int.ofNat 2379, Int.negSucc 2027, Int.ofNat 1405, Int.negSucc 617, Int.negSucc 110, Int.ofNat 688, Int.negSucc 970, Int.ofNat 978,
    Int.negSucc 768, Int.ofNat 447, Int.negSucc 147, Int.negSucc 71, Int.ofNat 172, Int.negSucc 181, Int.ofNat 137, Int.negSucc 80,
    Int.ofNat 34, Int.negSucc 6, Int.negSucc 5, Int.ofNat 8, Int.negSucc 6, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc4_p8 : List (List Int) := [
  [
    Int.ofNat 1315, Int.negSucc 2565, Int.ofNat 2640, Int.negSucc 2583, Int.ofNat 2653, Int.negSucc 2587, Int.ofNat 2619, Int.negSucc 2514,
    Int.ofNat 2463, Int.negSucc 2281, Int.ofNat 2094, Int.negSucc 1801, Int.ofNat 1444, Int.negSucc 1034, Int.ofNat 519, Int.negSucc 41,
    Int.negSucc 541, Int.ofNat 974, Int.negSucc 1452, Int.ofNat 1681, Int.negSucc 1860, Int.ofNat 1765, Int.negSucc 1546, Int.ofNat 1150,
    Int.negSucc 644, Int.ofNat 158, Int.ofNat 332, Int.negSucc 624, Int.ofNat 811, Int.negSucc 775, Int.ofNat 631, Int.negSucc 403,
    Int.ofNat 162, Int.ofNat 13, Int.negSucc 129, Int.ofNat 156, Int.negSucc 140, Int.ofNat 95, Int.negSucc 51, Int.ofNat 18,
    Int.negSucc 0, Int.negSucc 6, Int.ofNat 7, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1047, Int.ofNat 2029, Int.negSucc 2056, Int.ofNat 1952, Int.negSucc 1928, Int.ofNat 1775, Int.negSucc 1681, Int.ofNat 1465,
    Int.negSucc 1278, Int.ofNat 990, Int.negSucc 699, Int.ofNat 352, Int.ofNat 23, Int.negSucc 381, Int.ofNat 778, Int.negSucc 1060,
    Int.ofNat 1367, Int.negSucc 1468, Int.ofNat 1566, Int.negSucc 1422, Int.ofNat 1252, Int.negSucc 901, Int.ofNat 533, Int.negSucc 140,
    Int.negSucc 232, Int.ofNat 465, Int.negSucc 642, Int.ofNat 619, Int.negSucc 552, Int.ofNat 371, Int.negSucc 194, Int.ofNat 38,
    Int.ofNat 77, Int.negSucc 117, Int.ofNat 127, Int.negSucc 95, Int.ofNat 62, Int.negSucc 29, Int.ofNat 8, Int.ofNat 2,
    Int.negSucc 6, Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 379, Int.negSucc 731, Int.ofNat 729, Int.negSucc 672, Int.ofNat 636, Int.negSucc 548, Int.ofNat 473, Int.negSucc 352,
    Int.ofNat 233, Int.negSucc 84, Int.negSucc 72, Int.ofNat 231, Int.negSucc 403, Int.ofNat 537, Int.negSucc 683, Int.ofNat 746,
    Int.negSucc 812, Int.ofNat 765, Int.negSucc 712, Int.ofNat 551, Int.negSucc 388, Int.ofNat 172, Int.ofNat 27, Int.negSucc 193,
    Int.ofNat 325, Int.negSucc 360, Int.ofNat 363, Int.negSucc 275, Int.ofNat 185, Int.negSucc 71, Int.negSucc 14, Int.ofNat 66,
    Int.negSucc 91, Int.ofNat 78, Int.negSucc 60, Int.ofNat 33, Int.negSucc 14, Int.ofNat 1, Int.ofNat 4, Int.negSucc 5,
    Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 16, Int.negSucc 35, Int.ofNat 43, Int.negSucc 55, Int.ofNat 73, Int.negSucc 94, Int.ofNat 121, Int.negSucc 148,
    Int.ofNat 181, Int.negSucc 208, Int.ofNat 239, Int.negSucc 258, Int.ofNat 278, Int.negSucc 277, Int.ofNat 274, Int.negSucc 244,
    Int.ofNat 209, Int.negSucc 150, Int.ofNat 88, Int.negSucc 14, Int.negSucc 54, Int.ofNat 113, Int.negSucc 158, Int.ofNat 173,
    Int.negSucc 171, Int.ofNat 138, Int.negSucc 96, Int.ofNat 42, Int.ofNat 3, Int.negSucc 38, Int.ofNat 56, Int.negSucc 56,
    Int.ofNat 47, Int.negSucc 30, Int.ofNat 16, Int.negSucc 4, Int.negSucc 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 121, Int.ofNat 237, Int.negSucc 243, Int.ofNat 237, Int.negSucc 241, Int.ofNat 232, Int.negSucc 232, Int.ofNat 219,
    Int.negSucc 211, Int.ofNat 191, Int.negSucc 171, Int.ofNat 142, Int.negSucc 108, Int.ofNat 71, Int.negSucc 26, Int.negSucc 12,
    Int.ofNat 59, Int.negSucc 91, Int.ofNat 126, Int.negSucc 139, Int.ofNat 149, Int.negSucc 137, Int.ofNat 117, Int.negSucc 86,
    Int.ofNat 48, Int.negSucc 15, Int.negSucc 17, Int.ofNat 35, Int.negSucc 48, Int.ofNat 46, Int.negSucc 39, Int.ofNat 28,
    Int.negSucc 15, Int.ofNat 6, Int.ofNat 0, Int.negSucc 3, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 97, Int.negSucc 189, Int.ofNat 192, Int.negSucc 183, Int.ofNat 182, Int.negSucc 170, Int.ofNat 163, Int.negSucc 146,
    Int.ofNat 130, Int.negSucc 108, Int.ofNat 82, Int.negSucc 55, Int.ofNat 21, Int.ofNat 7, Int.negSucc 45, Int.ofNat 69,
    Int.negSucc 100, Int.ofNat 111, Int.negSucc 125, Int.ofNat 117, Int.negSucc 109, Int.ofNat 85, Int.negSucc 58, Int.ofNat 30,
    Int.ofNat 0, Int.negSucc 18, Int.ofNat 36, Int.negSucc 37, Int.ofNat 37, Int.negSucc 28, Int.ofNat 19, Int.negSucc 10,
    Int.ofNat 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 52, Int.ofNat 102, Int.negSucc 103, Int.ofNat 97, Int.negSucc 96, Int.ofNat 88, Int.negSucc 82, Int.ofNat 72,
    Int.negSucc 61, Int.ofNat 47, Int.negSucc 31, Int.ofNat 16, Int.ofNat 4, Int.negSucc 19, Int.ofNat 40, Int.negSucc 51,
    Int.ofNat 66, Int.negSucc 68, Int.ofNat 73, Int.negSucc 64, Int.ofNat 56, Int.negSucc 40, Int.ofNat 23, Int.negSucc 7,
    Int.negSucc 9, Int.ofNat 16, Int.negSucc 24, Int.ofNat 21, Int.negSucc 19, Int.ofNat 13, Int.negSucc 7, Int.ofNat 3,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 22, Int.negSucc 43, Int.ofNat 44, Int.negSucc 41, Int.ofNat 40, Int.negSucc 37, Int.ofNat 34, Int.negSucc 29,
    Int.ofNat 23, Int.negSucc 17, Int.ofNat 9, Int.negSucc 3, Int.negSucc 6, Int.ofNat 12, Int.negSucc 21, Int.ofNat 25,
    Int.negSucc 31, Int.ofNat 31, Int.negSucc 32, Int.ofNat 27, Int.negSucc 23, Int.ofNat 15, Int.negSucc 7, Int.ofNat 0,
    Int.ofNat 6, Int.negSucc 8, Int.ofNat 11, Int.negSucc 9, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc4_p9 : List (List Int) := [
  [
    Int.negSucc 8, Int.ofNat 15, Int.negSucc 16, Int.ofNat 15, Int.negSucc 14, Int.ofNat 13, Int.negSucc 11, Int.ofNat 10,
    Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 3, Int.negSucc 5, Int.ofNat 9, Int.negSucc 10,
    Int.ofNat 12, Int.negSucc 12, Int.ofNat 12, Int.negSucc 10, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 2, Int.ofNat 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2, Int.negSucc 5, Int.ofNat 5, Int.negSucc 4, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3,
    Int.negSucc 4, Int.ofNat 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_bxc4_M : List (List Int) := st_LL_bxc4_p0 ++ st_LL_bxc4_p1 ++ st_LL_bxc4_p2 ++ st_LL_bxc4_p3 ++ st_LL_bxc4_p4 ++ st_LL_bxc4_p5 ++ st_LL_bxc4_p6 ++ st_LL_bxc4_p7 ++ st_LL_bxc4_p8 ++ st_LL_bxc4_p9
def st_LL_bxc4 : List (List Int) × Nat := (st_LL_bxc4_M, 111387938333)
private def bx_LL_4_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 3878157066431731315, Int.ofNat 7791970584772908434, Int.negSucc 7254957731999954516, Int.ofNat 5185909877473530397, Int.negSucc 1899129378970241815, Int.negSucc 958611969364971800, Int.ofNat 1967484612392604856, Int.negSucc 1199434952344334291,
    Int.negSucc 130958045912522870, Int.ofNat 932719474480817467, Int.negSucc 970949826602448712, Int.ofNat 619802043688820341, Int.negSucc 277699003954910422, Int.ofNat 89854570076567656, Int.negSucc 20926363046825294, Int.ofNat 3415023785646562,
    Int.negSucc 334594126329126, Int.ofNat 3082721306432, Int.negSucc 1060170531899, Int.ofNat 1626757107626, Int.negSucc 1103515955634, Int.negSucc 3490416195247, Int.ofNat 4344093899524, Int.ofNat 6910520557313,
    Int.negSucc 11466107054445, Int.negSucc 589487986086, Int.ofNat 11127362616810, Int.negSucc 5908146897153, Int.negSucc 5215439068283, Int.ofNat 6713654335602, Int.ofNat 367137355409, Int.negSucc 4590743584509,
    Int.ofNat 1586217860557, Int.ofNat 2593046100447, Int.negSucc 1703900756956, Int.negSucc 1440068919650, Int.ofNat 1159537179440, Int.ofNat 845634582842, Int.negSucc 594870659889, Int.negSucc 515748449034,
    Int.ofNat 229886712220, Int.ofNat 316939836767, Int.negSucc 57114363412, Int.negSucc 196149945438, Int.negSucc 1056421831, Int.ofNat 125416890980, Int.ofNat 8011100081, Int.negSucc 84260781140,
    Int.ofNat 3660541071, Int.ofNat 55238194101, Int.negSucc 16889993398, Int.negSucc 28782894573, Int.ofNat 20631597765, Int.ofNat 6690570091, Int.negSucc 12778365102, Int.ofNat 4686990757,
    Int.ofNat 1197916456, Int.negSucc 4459738287, Int.ofNat 3591056788, Int.ofNat 628217308, Int.negSucc 1041902029, Int.ofNat 367229034, Int.negSucc 746718287, Int.negSucc 73105426,
    Int.ofNat 68385262, Int.ofNat 16689863, Int.ofNat 108701348, Int.ofNat 22657189, Int.ofNat 29630856, Int.ofNat 5811531, Int.ofNat 4253804, Int.ofNat 758084,
    Int.ofNat 380664, Int.ofNat 60865, Int.ofNat 22621, Int.ofNat 3343, Int.ofNat 908, Int.ofNat 145, Int.ofNat 23, Int.ofNat 6
],
  [
    Int.ofNat 7791970584772908434, Int.negSucc 15443087621550527290, Int.ofNat 13924750998913705621, Int.negSucc 9499272326732688951, Int.ofNat 3020562039789860251, Int.ofNat 2321696807071546159, Int.negSucc 3967205810538476732, Int.ofNat 2252666694723575090,
    Int.ofNat 396402679728939191, Int.negSucc 1914166171440718522, Int.ofNat 1927324304603727146, Int.negSucc 1208225642308259284, Int.ofNat 533106195714884116, Int.negSucc 169646293268175566, Int.ofNat 38677684340512047, Int.negSucc 6115879726331677,
    Int.ofNat 556309151045237, Int.ofNat 4652621361015, Int.ofNat 2066318857998, Int.negSucc 3351916026902, Int.ofNat 2279102946649, Int.ofNat 6984196861960, Int.negSucc 8347567664074, Int.negSucc 14165412501046,
    Int.ofNat 22653445527003, Int.ofNat 1752885022513, Int.negSucc 22535108239623, Int.ofNat 11535899532522, Int.ofNat 10739112832868, Int.negSucc 13448613443518, Int.negSucc 758160430766, Int.ofNat 9238256708406,
    Int.negSucc 3182531222865, Int.negSucc 5153908590364, Int.ofNat 3280402433015, Int.ofNat 2784905123519, Int.negSucc 2141418214943, Int.negSucc 1590109265737, Int.ofNat 1069554475852, Int.ofNat 954011691123,
    Int.negSucc 408594069064, Int.negSucc 581330015548, Int.ofNat 97337962420, Int.ofNat 355860678462, Int.ofNat 10479801519, Int.negSucc 223715582549, Int.negSucc 23734985403, Int.ofNat 147653890107,
    Int.negSucc 531568013, Int.negSucc 94321437331, Int.ofNat 29491193015, Int.ofNat 44932647074, Int.negSucc 40506987321, Int.negSucc 3741523357, Int.ofNat 28507532752, Int.negSucc 15343348111,
    Int.negSucc 7727042301, Int.ofNat 10054309160, Int.negSucc 2819088022, Int.ofNat 1345237110, Int.ofNat 1720760193, Int.negSucc 2521473742, Int.ofNat 9277658, Int.negSucc 421172622,
    Int.negSucc 54835052, Int.ofNat 274825017, Int.ofNat 58273409, Int.ofNat 124885958, Int.ofNat 25387425, Int.ofNat 23790529, Int.ofNat 4459977, Int.ofNat 2658478,
    Int.ofNat 448457, Int.ofNat 192461, Int.ofNat 29321, Int.ofNat 9383, Int.ofNat 1394, Int.ofNat 305, Int.ofNat 58, Int.ofNat 5
],
  [
    Int.negSucc 7254957731999954516, Int.ofNat 13924750998913705621, Int.negSucc 11538007816590989863, Int.ofNat 6737090101905779004, Int.negSucc 843016474489424852, Int.negSucc 3314777508795610997, Int.ofNat 3923464206060547868, Int.negSucc 1775497263221894879,
    Int.negSucc 782770200095582442, Int.ofNat 2035541351725500263, Int.negSucc 1871305600291651501, Int.ofNat 1112856986569564043, Int.negSucc 468849728823147200, Int.ofNat 141676177739722077, Int.negSucc 30171982269233167, Int.ofNat 4288622558662003,
    Int.negSucc 286654980927458, Int.negSucc 26437076927560, Int.negSucc 2565037585350, Int.ofNat 3264713377813, Int.negSucc 1690226266826, Int.negSucc 7486864324339, Int.ofNat 7726841918912, Int.ofNat 15168911253369,
    Int.negSucc 22268951712075, Int.negSucc 2986518122837, Int.ofNat 22630995022467, Int.negSucc 10583915236066, Int.negSucc 11323182171425, Int.ofNat 13030850972459, Int.ofNat 1490503715883, Int.negSucc 9259692678440,
    Int.ofNat 2722680555528, Int.ofNat 5381938675316, Int.negSucc 3174306992916, Int.negSucc 3035047000671, Int.ofNat 2197546181402, Int.ofNat 1778052211383, Int.negSucc 1122790768282, Int.negSucc 1069398142810,
    Int.ofNat 421389881774, Int.ofNat 646219479181, Int.negSucc 91914662682, Int.negSucc 394319848106, Int.negSucc 15285031413, Int.ofNat 250073453362, Int.ofNat 24095449569, Int.negSucc 168027872548,
    Int.ofNat 2279929487, Int.ofNat 111089097611, Int.negSucc 30994905108, Int.negSucc 58938302487, Int.ofNat 40327153791, Int.ofNat 14683300939, Int.negSucc 25771578812, Int.ofNat 8715171059,
    Int.ofNat 2849362506, Int.negSucc 8833372113, Int.ofNat 7031957162, Int.ofNat 1333381197, Int.negSucc 2148249240, Int.ofNat 706400978, Int.negSucc 1459560750, Int.negSucc 147228515,
    Int.ofNat 147645488, Int.ofNat 35119856, Int.ofNat 215130893, Int.ofNat 44823544, Int.ofNat 57775016, Int.ofNat 11319766, Int.ofNat 8205722, Int.ofNat 1459669,
    Int.ofNat 727078, Int.ofNat 115988, Int.ofNat 42768, Int.ofNat 6315, Int.ofNat 1698, Int.ofNat 272, Int.ofNat 43, Int.ofNat 11
],
  [
    Int.ofNat 5185909877473530397, Int.negSucc 9499272326732688951, Int.ofNat 6737090101905779004, Int.negSucc 2369278098664978944, Int.negSucc 2005371765560834749, Int.ofNat 4228289079291535247, Int.negSucc 3454112395347238026, Int.ofNat 908028292964680716,
    Int.ofNat 1349162333465787977, Int.negSucc 2156062927039844980, Int.ofNat 1742787431572539902, Int.negSucc 953233665677622139, Int.ofNat 371242727576577122, Int.negSucc 102157409182958023, Int.ofNat 19050890743217751, Int.negSucc 2131169421224249,
    Int.ofNat 16926696596542, Int.ofNat 38074967636557, Int.ofNat 5366517780818, Int.negSucc 3259830624952, Int.ofNat 1203945176434, Int.ofNat 7881060498697, Int.negSucc 6287951702464, Int.negSucc 16773742382002,
    Int.ofNat 21140493078986, Int.ofNat 5344880761277, Int.negSucc 23119523402179, Int.ofNat 9020775295937, Int.ofNat 12425881847763, Int.negSucc 12564910968531, Int.negSucc 2244196674159, Int.ofNat 9317751988383,
    Int.negSucc 2267429263255, Int.negSucc 5511301775118, Int.ofNat 2785285628545, Int.ofNat 3091868162052, Int.negSucc 1874023814273, Int.negSucc 1769586938693, Int.ofNat 919688667737, Int.ofNat 1033200442408,
    Int.negSucc 322813187965, Int.negSucc 606369261619, Int.ofNat 47788470645, Int.ofNat 359424847358, Int.ofNat 39770406131, Int.negSucc 221965338950, Int.negSucc 41913303921, Int.ofNat 146725570103,
    Int.ofNat 11098305743, Int.negSucc 95679593845, Int.ofNat 22690097011, Int.ofNat 47729590560, Int.negSucc 37675387189, Int.negSucc 6235815153, Int.ofNat 28286490905, Int.negSucc 14302586608,
    Int.negSucc 8353775985, Int.ofNat 10201066867, Int.negSucc 2468510322, Int.ofNat 1034043673, Int.ofNat 1699860852, Int.negSucc 2498893791, Int.negSucc 18258776, Int.negSucc 370150202,
    Int.negSucc 49136665, Int.ofNat 276901491, Int.ofNat 58567461, Int.ofNat 120188768, Int.ofNat 24402019, Int.ofNat 22353738, Int.ofNat 4178260, Int.ofNat 2447812,
    Int.ofNat 411133, Int.ofNat 173713, Int.ofNat 26357, Int.ofNat 8288, Int.ofNat 1235, Int.ofNat 262, Int.ofNat 51, Int.ofNat 4
],
  [
    Int.negSucc 1899129378970241815, Int.ofNat 3020562039789860251, Int.negSucc 843016474489424852, Int.negSucc 2005371765560834749, Int.ofNat 4105158908977960791, Int.negSucc 4184021886667452963, Int.ofNat 2263333812897120602, Int.ofNat 283049049126544836,
    Int.negSucc 1931804407597279578, Int.ofNat 2166749717761084238, Int.negSucc 1510456821882984648, Int.ofNat 738799340025210557, Int.negSucc 256080664699481171, Int.ofNat 60401138470485299, Int.negSucc 8737788034575930, Int.ofNat 481829749337761,
    Int.ofNat 120078341983942, Int.negSucc 28477108483276, Int.negSucc 9454170628935, Int.ofNat 2607465071857, Int.negSucc 19092598279, Int.negSucc 8557135307039, Int.ofNat 4364823344272, Int.ofNat 18746534485732,
    Int.negSucc 19504123819165, Int.negSucc 8297720100577, Int.ofNat 23055136699543, Int.negSucc 6634425763850, Int.negSucc 13635934271189, Int.ofNat 11513256642605, Int.ofNat 3678770011575, Int.negSucc 9261940993514,
    Int.ofNat 1332456765199, Int.ofNat 5841276392753, Int.negSucc 2415203763165, Int.negSucc 3434416381484, Int.ofNat 1792424923007, Int.ofNat 2004569439654, Int.negSucc 901518080300, Int.negSucc 1164975208633,
    Int.ofNat 298422153972, Int.ofNat 673336673713, Int.negSucc 22929369183, Int.negSucc 394879247956, Int.negSucc 54925271389, Int.ofNat 244627872692, Int.ofNat 48140508855, Int.negSucc 164644152782,
    Int.negSucc 12870393258, Int.ofNat 111798799117, Int.negSucc 22390354043, Int.negSucc 62489213322, Int.ofNat 37213764999, Int.ofNat 18416992152, Int.negSucc 26219732782, Int.ofNat 6716611047,
    Int.ofNat 4162058228, Int.negSucc 8523621288, Int.ofNat 6557800789, Int.ofNat 1545332273, Int.negSucc 2324896113, Int.ofNat 621903291, Int.negSucc 1356557028, Int.negSucc 148698890,
    Int.ofNat 177976037, Int.ofNat 40090815, Int.ofNat 208007587, Int.ofNat 43293748, Int.ofNat 53458764, Int.ofNat 10440472, Int.ofNat 7352611, Int.ofNat 1300494,
    Int.ofNat 632324, Int.ofNat 100176, Int.ofNat 36061, Int.ofNat 5310, Int.ofNat 1381, Int.ofNat 226, Int.ofNat 33, Int.ofNat 9
],
  [
    Int.negSucc 958611969364971800, Int.ofNat 2321696807071546159, Int.negSucc 3314777508795610997, Int.ofNat 4228289079291535247, Int.negSucc 4184021886667452963, Int.ofNat 2754829002426863096, Int.negSucc 476065104817906160, Int.negSucc 1489193547317833672,
    Int.ofNat 2291012667783057678, Int.negSucc 1968797333389047233, Int.ofNat 1171607280478190430, Int.negSucc 497096881247257238, Int.ofNat 145109993725002036, Int.negSucc 26051908670679487, Int.ofNat 1931088251461312, Int.ofNat 230928279191716,
    Int.negSucc 110650017858717, Int.ofNat 7596729374703, Int.ofNat 12274200793070, Int.negSucc 1273498407972, Int.negSucc 1028974899345, Int.ofNat 8716092106802, Int.negSucc 1323648103778, Int.negSucc 20924863627817,
    Int.ofNat 16633117314601, Int.ofNat 12154362444270, Int.negSucc 22863631965760, Int.ofNat 3585061078051, Int.ofNat 15018407905828, Int.negSucc 10176675895046, Int.negSucc 5014223025642, Int.ofNat 9015001892077,
    Int.negSucc 379527089971, Int.negSucc 5965563657344, Int.ofNat 1694027655106, Int.ofNat 3572740011900, Int.negSucc 1269692056369, Int.negSucc 2060824020132, Int.ofNat 586052388970, Int.ofNat 1156271235667,
    Int.negSucc 138981999730, Int.negSucc 637720629732, Int.negSucc 53946379037, Int.ofNat 356448484363, Int.ofNat 97907417099, Int.negSucc 212803936262, Int.negSucc 77502175702, Int.ofNat 141533152902,
    Int.ofNat 34135218401, Int.negSucc 96456733501, Int.ofNat 8747056016, Int.ofNat 52404423426, Int.negSucc 31451832921, Int.negSucc 11023248948, Int.ofNat 27419796008, Int.negSucc 12093001808,
    Int.negSucc 9442364009, Int.ofNat 10369189153, Int.negSucc 1774099732, Int.ofNat 431826934, Int.ofNat 1638298920, Int.negSucc 2435396146, Int.negSucc 67975046, Int.negSucc 272719531,
    Int.negSucc 37337308, Int.ofNat 278749587, Int.ofNat 58761578, Int.ofNat 110961972, Int.ofNat 22469474, Int.ofNat 19680918, Int.ofNat 3655975, Int.ofNat 2069205,
    Int.ofNat 344448, Int.ofNat 141041, Int.ofNat 21229, Int.ofNat 6438, Int.ofNat 968, Int.ofNat 192, Int.ofNat 40, Int.ofNat 3
],
  [
    Int.ofNat 1967484612392604856, Int.negSucc 3967205810538476732, Int.ofNat 3923464206060547868, Int.negSucc 3454112395347238026, Int.ofNat 2263333812897120602, Int.negSucc 476065104817906160, Int.negSucc 1273351645223460038, Int.ofNat 2259533172412947577,
    Int.negSucc 2231556773891788054, Int.ofNat 1544857835925046878, Int.negSucc 774606595812089651, Int.ofNat 272209664228306742, Int.negSucc 59811926125907108, Int.ofNat 5332328672969636, Int.ofNat 648939447520928, Int.negSucc 198749673768915,
    Int.ofNat 50287232666125, Int.ofNat 7677073473131, Int.negSucc 11918122790790, Int.negSucc 893370636672, Int.ofNat 2478305030414, Int.negSucc 8627295593808, Int.negSucc 2371757504505, Int.ofNat 22650179141902,
    Int.negSucc 12612618387480, Int.negSucc 16197069956650, Int.ofNat 21407194129116, Int.ofNat 380766804962, Int.negSucc 16093387302100, Int.ofNat 8059354757869, Int.ofNat 6877382976096, Int.negSucc 8514409390987,
    Int.negSucc 1008256601897, Int.ofNat 6155451354128, Int.negSucc 1012512047100, Int.negSucc 3857804911695, Int.ofNat 1009985474113, Int.ofNat 2255345716051, Int.negSucc 478216072958, Int.negSucc 1257928335390,
    Int.ofNat 74173170797, Int.ofNat 683706871358, Int.ofNat 95424096779, Int.negSucc 377221829800, Int.negSucc 119613046460, Int.ofNat 225137917936, Int.ofNat 86655409851, Int.negSucc 152767834261,
    Int.negSucc 37661006425, Int.ofNat 109208170302, Int.negSucc 7504238350, Int.negSucc 66430280865, Int.ofNat 31114950348, Int.ofNat 23970919410, Int.negSucc 26318783972, Int.ofNat 3365505591,
    Int.ofNat 6167610992, Int.negSucc 7850966527, Int.ofNat 5701131633, Int.ofNat 1834518600, Int.negSucc 2563831370, Int.ofNat 482044769, Int.negSucc 1182147623, Int.negSucc 146267324,
    Int.ofNat 221059561, Int.ofNat 47483038, Int.ofNat 195296404, Int.ofNat 40585382, Int.ofNat 46746922, Int.ofNat 9077175, Int.ofNat 6094632, Int.ofNat 1067288,
    Int.ofNat 498424, Int.ofNat 78038, Int.ofNat 26966, Int.ofNat 3959, Int.ofNat 970, Int.ofNat 166, Int.ofNat 21, Int.ofNat 7
],
  [
    Int.negSucc 1199434952344334291, Int.ofNat 2252666694723575090, Int.negSucc 1775497263221894879, Int.ofNat 908028292964680716, Int.ofNat 283049049126544836, Int.negSucc 1489193547317833672, Int.ofNat 2259533172412947577, Int.negSucc 2310512229033543400,
    Int.ofNat 1755006165417132153, Int.negSucc 997497214669248298, Int.ofNat 408018377460146348, Int.negSucc 107208879600248579, Int.ofNat 11671325947333483, Int.ofNat 1853106209364222, Int.negSucc 439373897140924, Int.negSucc 8532606750204,
    Int.negSucc 33239987642950, Int.negSucc 14358101963031, Int.ofNat 9417386089802, Int.ofNat 3272741956618, Int.negSucc 3349152386486, Int.ofNat 7330359953968, Int.ofNat 7206572278687, Int.negSucc 23596392553811,
    Int.ofNat 6921305039963, Int.ofNat 20319117448254, Int.negSucc 19037977328465, Int.negSucc 4748401462219, Int.ofNat 16663819610022, Int.negSucc 5424102734040, Int.negSucc 8328975855413, Int.ofNat 7488749070530,
    Int.ofNat 2371071799737, Int.negSucc 5966337374654, Int.negSucc 73017568274, Int.ofNat 3919453872680, Int.negSucc 250833618411, Int.negSucc 2302154000738, Int.ofNat 31324907163, Int.ofNat 1241254196245,
    Int.ofNat 152263281281, Int.negSucc 634610738125, Int.negSucc 205507622060, Int.ofNat 326443301585, Int.ofNat 180047382700, Int.negSucc 185301475420, Int.negSucc 126794230336, Int.ofNat 125662972101,
    Int.ofNat 66882218972, Int.negSucc 92764068022, Int.negSucc 12329558124, Int.ofNat 56947857391, Int.negSucc 21020925197, Int.negSucc 17525181135, Int.ofNat 25130305584, Int.negSucc 8549031448,
    Int.negSucc 10644128879, Int.ofNat 10320086062, Int.negSucc 772152994, Int.negSucc 408677777, Int.ofNat 1503051537, Int.negSucc 2299492827, Int.negSucc 128779442, Int.negSucc 139080752,
    Int.negSucc 19173212, Int.ofNat 276371449, Int.ofNat 58134518, Int.ofNat 97659034, Int.ofNat 19689338, Int.ofNat 16145936, Int.ofNat 2969414, Int.ofNat 1596286,
    Int.ofNat 262011, Int.ofNat 102291, Int.ofNat 15223, Int.ofNat 4359, Int.ofNat 668, Int.ofNat 118, Int.ofNat 28, Int.ofNat 1
]
]

private def bx_LL_4_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 130958045912522870, Int.ofNat 396402679728939191, Int.negSucc 782770200095582442, Int.ofNat 1349162333465787977, Int.negSucc 1931804407597279578, Int.ofNat 2291012667783057678, Int.negSucc 2231556773891788054, Int.ofNat 1755006165417132153,
    Int.negSucc 1082668636323029839, Int.ofNat 497200667514057918, Int.negSucc 151404761263789847, Int.ofNat 19988813265607646, Int.ofNat 3807565596367025, Int.negSucc 1188817397131967, Int.negSucc 281879960536284, Int.negSucc 9220516003193,
    Int.ofNat 47738578510514, Int.ofNat 25241874421911, Int.negSucc 5061683488704, Int.negSucc 5596832180568, Int.ofNat 3898471329486, Int.negSucc 5108720705417, Int.negSucc 12212087847889, Int.ofNat 22563358677942,
    Int.ofNat 196072029788, Int.negSucc 23465669019810, Int.ofNat 14658246730143, Int.ofNat 9636788233459, Int.negSucc 16262312620055, Int.ofNat 2026611024833, Int.ofNat 9890381730495, Int.negSucc 6098269597888,
    Int.negSucc 3951556761781, Int.ofNat 5637008154853, Int.ofNat 1022797915586, Int.negSucc 3893368121723, Int.negSucc 199771612384, Int.ofNat 2308727058727, Int.ofNat 174517015959, Int.negSucc 1236221447727,
    Int.negSucc 254103192717, Int.ofNat 622624034202, Int.ofNat 255599770064, Int.negSucc 314457061583, Int.negSucc 201026988256, Int.ofNat 177407000352, Int.ofNat 133976086648, Int.negSucc 123922405640,
    Int.negSucc 69514949777, Int.ofNat 97892202145, Int.ofNat 13455431207, Int.negSucc 67623213601, Int.ofNat 21089733623, Int.ofNat 30066364985, Int.negSucc 25155209013, Int.negSucc 1187604249,
    Int.ofNat 8526250681, Int.negSucc 6638618611, Int.ofNat 4406280824, Int.ofNat 2104458121, Int.negSucc 2784426459, Int.ofNat 294785476, Int.negSucc 938230131, Int.negSucc 134088854,
    Int.ofNat 266499646, Int.ofNat 55808485, Int.ofNat 176342057, Int.ofNat 36568721, Int.ofNat 38355868, Int.ofNat 7380951, Int.ofNat 4639667, Int.ofNat 800361,
    Int.ofNat 353174, Int.ofNat 54373, Int.ofNat 17702, Int.ofNat 2600, Int.ofNat 580, Int.ofNat 108, Int.ofNat 10, Int.ofNat 5
],
  [
    Int.ofNat 932719474480817467, Int.negSucc 1914166171440718522, Int.ofNat 2035541351725500263, Int.negSucc 2156062927039844980, Int.ofNat 2166749717761084238, Int.negSucc 1968797333389047233, Int.ofNat 1544857835925046878, Int.negSucc 997497214669248298,
    Int.ofNat 497200667514057918, Int.negSucc 169707103505479416, Int.ofNat 26248894061386130, Int.ofNat 5672812661683692, Int.negSucc 2447094494492925, Int.negSucc 663475671807045, Int.ofNat 234681463504089, Int.ofNat 167263947408088,
    Int.negSucc 16008792430397, Int.negSucc 39205284080310, Int.negSucc 4288705733522, Int.ofNat 7045438722172, Int.negSucc 3153907796425, Int.ofNat 1193004076872, Int.ofNat 17269146599909, Int.negSucc 19280510857227,
    Int.negSucc 8421704192620, Int.ofNat 24947013352367, Int.negSucc 8852605865920, Int.negSucc 13910048677092, Int.ofNat 14489483264700, Int.ofNat 1790433638525, Int.negSucc 10495610688139, Int.ofNat 3916635911232,
    Int.ofNat 5304891237922, Int.negSucc 4760433210444, Int.negSucc 2315459045116, Int.ofNat 3640009409144, Int.ofNat 1127409755022, Int.negSucc 2221226729745, Int.negSucc 714980041564, Int.ofNat 1153332102157,
    Int.ofNat 524032377668, Int.negSucc 535156501485, Int.negSucc 383999259353, Int.ofNat 241489486083, Int.ofNat 269477212143, Int.negSucc 125745373215, Int.negSucc 179199344422, Int.ofNat 91026199943,
    Int.ofNat 103851320270, Int.negSucc 79217883372, Int.negSucc 38812024643, Int.ofNat 58145395025, Int.negSucc 5991759261, Int.negSucc 24505549835, Int.ofNat 20500087919, Int.negSucc 3649910038,
    Int.negSucc 11422845217, Int.ofNat 9741844679, Int.ofNat 433788623, Int.negSucc 1383688935, Int.ofNat 1261761851, Int.negSucc 2057368718, Int.negSucc 184118066, Int.ofNat 13900806,
    Int.ofNat 4563955, Int.ofNat 265275130, Int.ofNat 55802425, Int.ofNat 81183071, Int.ofNat 16255483, Int.ofNat 12236811, Int.ofNat 2217346, Int.ofNat 1113301,
    Int.ofNat 179123, Int.ofNat 65527, Int.ofNat 9626, Int.ofNat 2532, Int.ofNat 406, Int.ofNat 59, Int.ofNat 17, Int.ofNat 0
],
  [
    Int.negSucc 970949826602448712, Int.ofNat 1927324304603727146, Int.negSucc 1871305600291651501, Int.ofNat 1742787431572539902, Int.negSucc 1510456821882984648, Int.ofNat 1171607280478190430, Int.negSucc 774606595812089651, Int.ofNat 408018377460146348,
    Int.negSucc 151404761263789847, Int.ofNat 26248894061386130, Int.ofNat 6437163286656950, Int.negSucc 3489722825566127, Int.negSucc 944650653751028, Int.ofNat 667796727635196, Int.ofNat 252166937530586, Int.negSucc 159634669563885,
    Int.negSucc 68400364201710, Int.ofNat 31446626202610, Int.ofNat 18063677912537, Int.negSucc 5059296315628, Int.ofNat 1264875739101, Int.ofNat 3644016893012, Int.negSucc 20587616684567, Int.ofNat 12510417063474,
    Int.ofNat 16781393608386, Int.negSucc 23620793622198, Int.ofNat 1207725258406, Int.ofNat 17417484610333, Int.negSucc 11215729018606, Int.negSucc 5727383650186, Int.ofNat 10528242412308, Int.negSucc 1511027103225,
    Int.negSucc 6391982452253, Int.ofNat 3558730804933, Int.ofNat 3246444491359, Int.negSucc 3008059001687, Int.negSucc 1665080647106, Int.ofNat 1860578189287, Int.ofNat 973754634041, Int.negSucc 950295504828,
    Int.negSucc 634013128537, Int.ofNat 423300016320, Int.ofNat 422023910258, Int.negSucc 177682916386, Int.negSucc 276143209476, Int.ofNat 87671689039, Int.ofNat 176387916179, Int.negSucc 69721214529,
    Int.negSucc 101435715398, Int.ofNat 71688730631, Int.ofNat 38180821318, Int.negSucc 61831402063, Int.ofNat 6784762397, Int.ofNat 34564980544, Int.negSucc 21679269047, Int.negSucc 6411356944,
    Int.ofNat 10678496975, Int.negSucc 4766518531, Int.ofNat 2679904919, Int.ofNat 2230759121, Int.negSucc 2885478426, Int.ofNat 81458931, Int.negSucc 637561974, Int.negSucc 107134279,
    Int.ofNat 301849160, Int.ofNat 62903043, Int.ofNat 151238594, Int.ofNat 31256445, Int.ofNat 29230628, Int.ofNat 5549889, Int.ofNat 3209501, Int.ofNat 541995,
    Int.ofNat 222203, Int.ofNat 33476, Int.ofNat 10041, Int.ofNat 1494, Int.ofNat 287, Int.ofNat 62, Int.ofNat 3, Int.ofNat 3
],
  [
    Int.ofNat 619802043688820341, Int.negSucc 1208225642308259284, Int.ofNat 1112856986569564043, Int.negSucc 953233665677622139, Int.ofNat 738799340025210557, Int.negSucc 497096881247257238, Int.ofNat 272209664228306742, Int.negSucc 107208879600248579,
    Int.ofNat 19988813265607646, Int.ofNat 5672812661683692, Int.negSucc 3489722825566127, Int.negSucc 1037927284141742, Int.ofNat 1017505133174844, Int.ofNat 257153244563427, Int.negSucc 356340963066683, Int.negSucc 46447587080109,
    Int.ofNat 103417017423662, Int.ofNat 11655917163364, Int.negSucc 24569773799210, Int.negSucc 1796036105951, Int.ofNat 1197748807894, Int.negSucc 9212944696303, Int.ofNat 21299328495574, Int.negSucc 3033115077682,
    Int.negSucc 23476375311651, Int.ofNat 18717546012375, Int.ofNat 6931347300437, Int.negSucc 18511328038949, Int.ofNat 6223458885943, Int.ofNat 9288354821599, Int.negSucc 9090158505818, Int.negSucc 1541501141851,
    Int.ofNat 6889190584222, Int.negSucc 1839697772985, Int.negSucc 4246867811769, Int.ofNat 2236716512439, Int.ofNat 2479808974737, Int.negSucc 1508028005110, Int.negSucc 1454683645278, Int.ofNat 741083957906,
    Int.ofNat 867431257955, Int.negSucc 277586492022, Int.negSucc 527090433807, Int.ofNat 79125039633, Int.ofNat 329785077012, Int.negSucc 25182900847, Int.negSucc 213415193024, Int.ofNat 31914788969,
    Int.ofNat 133311725511, Int.negSucc 50724712613, Int.negSucc 65516051182, Int.ofNat 51989305040, Int.ofNat 12546006624, Int.negSucc 29876121806, Int.ofNat 12911877273, Int.ofNat 2233320147,
    Int.negSucc 11129124071, Int.ofNat 8338582914, Int.ofNat 1640215805, Int.negSucc 2326974247, Int.ofNat 903545153, Int.negSucc 1688857825, Int.negSucc 214536325, Int.ofNat 163013685,
    Int.ofNat 31132287, Int.ofNat 242104274, Int.ofNat 51007486, Int.ofNat 62972926, Int.ofNat 12475107, Int.ofNat 8465633, Int.ofNat 1501933, Int.ofNat 692554,
    Int.ofNat 108495, Int.ofNat 36464, Int.ofNat 5304, Int.ofNat 1232, Int.ofNat 217, Int.ofNat 22, Int.ofNat 10, Int.negSucc 0
],
  [
    Int.negSucc 277699003954910422, Int.ofNat 533106195714884116, Int.negSucc 468849728823147200, Int.ofNat 371242727576577122, Int.negSucc 256080664699481171, Int.ofNat 145109993725002036, Int.negSucc 59811926125907108, Int.ofNat 11671325947333483,
    Int.ofNat 3807565596367025, Int.negSucc 2447094494492925, Int.negSucc 944650653751028, Int.ofNat 1017505133174844, Int.ofNat 242506497562044, Int.negSucc 494688430723019, Int.ofNat 13623426953521, Int.ofNat 177521182795701,
    Int.negSucc 28454205034321, Int.negSucc 51368356353366, Int.ofNat 9843039803511, Int.ofNat 9858743088484, Int.negSucc 2814423985591, Int.ofNat 14173415777035, Int.negSucc 17497701875256, Int.negSucc 8904049974764,
    Int.ofNat 26750446607996, Int.negSucc 10241395672879, Int.negSucc 14542952224846, Int.ofNat 17129085626650, Int.negSucc 294425037676, Int.negSucc 11535997143613, Int.ofNat 6557295225709, Int.ofNat 4159064509369,
    Int.negSucc 6494487544205, Int.negSucc 153288660397, Int.ofNat 4565284407232, Int.negSucc 893960583071, Int.negSucc 2809308138580, Int.ofNat 690864167120, Int.ofNat 1624813360178, Int.negSucc 295340019300,
    Int.negSucc 914147502267, Int.ofNat 49160050237, Int.ofNat 515448359025, Int.ofNat 41517795683, Int.negSucc 302220194597, Int.negSucc 45110599191, Int.ofNat 190041711570, Int.ofNat 11427638745,
    Int.negSucc 120373934511, Int.ofNat 27053923618, Int.ofNat 60777905202, Int.negSucc 44994487634, Int.negSucc 10532924051, Int.ofNat 34640915962, Int.negSucc 15138456797, Int.negSucc 11219557214,
    Int.ofNat 11877745019, Int.negSucc 2302259958, Int.ofNat 657126836, Int.ofNat 2093413746, Int.negSucc 2768490415, Int.negSucc 120162318, Int.negSucc 309004125, Int.negSucc 64239760,
    Int.ofNat 315442855, Int.ofNat 66266538, Int.ofNat 121383370, Int.ofNat 24930234, Int.ofNat 20413271, Int.ofNat 3800543, Int.ofNat 1988017, Int.ofNat 326110,
    Int.ofNat 121967, Int.ofNat 17927, Int.ofNat 4804, Int.ofNat 748, Int.ofNat 112, Int.ofNat 33, Int.ofNat 0, Int.ofNat 1
],
  [
    Int.ofNat 89854570076567656, Int.negSucc 169646293268175566, Int.ofNat 141676177739722077, Int.negSucc 102157409182958023, Int.ofNat 60401138470485299, Int.negSucc 26051908670679487, Int.ofNat 5332328672969636, Int.ofNat 1853106209364222,
    Int.negSucc 1188817397131967, Int.negSucc 663475671807045, Int.ofNat 667796727635196, Int.ofNat 257153244563427, Int.negSucc 494688430723019, Int.ofNat 45876564001714, Int.ofNat 219838705663648, Int.negSucc 80109692670384,
    Int.negSucc 68250136938138, Int.ofNat 38689266460658, Int.ofNat 16248292495357, Int.negSucc 9790223762226, Int.ofNat 3786552421024, Int.negSucc 17603389204683, Int.ofNat 8711619903684, Int.ofNat 20052875435319,
    Int.negSucc 24145048160708, Int.negSucc 1103285427388, Int.ofNat 19563877130989, Int.negSucc 12178649289096, Int.negSucc 6061576587026, Int.ofNat 12123549413345, Int.negSucc 2812133844625, Int.negSucc 6593804149560,
    Int.ofNat 5272058145559, Int.ofNat 2182037482082, Int.negSucc 4508281431536, Int.negSucc 291715217553, Int.ofNat 3008083891468, Int.negSucc 69934546053, Int.negSucc 1766116546253, Int.negSucc 40134768999,
    Int.ofNat 970781278816, Int.ofNat 140831808843, Int.negSucc 529273935108, Int.negSucc 149061533470, Int.ofNat 306159151137, Int.ofNat 106086940797, Int.negSucc 198666087475, Int.negSucc 47340269604,
    Int.ofNat 137218296730, Int.negSucc 6360996764, Int.negSucc 82807669883, Int.ofNat 35210286393, Int.ofNat 30923407454, Int.negSucc 30918883937, Int.ofNat 2720661012, Int.ofNat 8127764180,
    Int.negSucc 9218274660, Int.ofNat 5976347507, Int.ofNat 2549665537, Int.negSucc 3023709960, Int.ofNat 460829940, Int.negSucc 1205024456, Int.negSucc 203712604, Int.ofNat 281955967,
    Int.ofNat 55602218, Int.ofNat 206277908, Int.ofNat 43491795, Int.ofNat 44888730, Int.ofNat 8746338, Int.ofNat 5261241, Int.ofNat 906316, Int.ofNat 377166,
    Int.ofNat 57132, Int.ofNat 17204, Int.ofNat 2518, Int.ofNat 481, Int.ofNat 105, Int.ofNat 5, Int.ofNat 5, Int.negSucc 0
],
  [
    Int.negSucc 20926363046825294, Int.ofNat 38677684340512047, Int.negSucc 30171982269233167, Int.ofNat 19050890743217751, Int.negSucc 8737788034575930, Int.ofNat 1931088251461312, Int.ofNat 648939447520928, Int.negSucc 439373897140924,
    Int.negSucc 281879960536284, Int.ofNat 234681463504089, Int.ofNat 252166937530586, Int.negSucc 356340963066683, Int.ofNat 13623426953521, Int.ofNat 219838705663648, Int.negSucc 103363811384855, Int.negSucc 72155814125846,
    Int.ofNat 68069949259650, Int.ofNat 13248089684012, Int.negSucc 25169925357461, Int.ofNat 1332289353414, Int.negSucc 7892981523188, Int.ofNat 17222267075824, Int.ofNat 4753727230199, Int.negSucc 27475210185072,
    Int.ofNat 15290859474029, Int.ofNat 12487245478803, Int.negSucc 20080634155700, Int.ofNat 4790904206865, Int.ofNat 10988738645599, Int.negSucc 10079350397020, Int.negSucc 1553557984883, Int.ofNat 7549209537512,
    Int.negSucc 2929301881350, Int.negSucc 4006149705919, Int.ofNat 3619437786783, Int.ofNat 1897832251187, Int.negSucc 2729220673871, Int.negSucc 986557608295, Int.ofNat 1635008020749, Int.ofNat 616959255722,
    Int.negSucc 855333364468, Int.negSucc 426467212714, Int.ofNat 425719467356, Int.ofNat 294090589199, Int.negSucc 226835418108, Int.negSucc 190949001457, Int.ofNat 146681847760, Int.ofNat 104331830121,
    Int.negSucc 109275381450, Int.negSucc 31320312422, Int.ofNat 71586438823, Int.negSucc 16004213018, Int.negSucc 27065216633, Int.ofNat 27723261174, Int.negSucc 5738337805, Int.negSucc 14041487463,
    Int.ofNat 11378309005, Int.ofNat 381656226, Int.negSucc 1360127423, Int.ofNat 1633161834, Int.negSucc 2374441890, Int.negSucc 261786139, Int.ofNat 2782092, Int.negSucc 10730352,
    Int.ofNat 300070750, Int.ofNat 63844454, Int.ofNat 89594592, Int.ofNat 18188578, Int.ofNat 12837428, Int.ofNat 2323437, Int.ofNat 1080975, Int.ofNat 170626,
    Int.ofNat 56974, Int.ofNat 8201, Int.ofNat 1866, Int.ofNat 330, Int.ofNat 30, Int.ofNat 16, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3415023785646562, Int.negSucc 6115879726331677, Int.ofNat 4288622558662003, Int.negSucc 2131169421224249, Int.ofNat 481829749337761, Int.ofNat 230928279191716, Int.negSucc 198749673768915, Int.negSucc 8532606750204,
    Int.negSucc 9220516003193, Int.ofNat 167263947408088, Int.negSucc 159634669563885, Int.negSucc 46447587080109, Int.ofNat 177521182795701, Int.negSucc 80109692670384, Int.negSucc 72155814125846, Int.ofNat 79895150597821,
    Int.ofNat 6478278895488, Int.negSucc 38096512635787, Int.ofNat 6980447793781, Int.ofNat 2940155905132, Int.ofNat 14909536826710, Int.negSucc 9172250035758, Int.negSucc 19732229262341, Int.ofNat 26466782018520,
    Int.negSucc 833615690113, Int.negSucc 20911321860037, Int.ofNat 15419693369176, Int.ofNat 3931395867133, Int.negSucc 13496703888968, Int.ofNat 6068647591732, Int.ofNat 5414527458156, Int.negSucc 7215107844739,
    Int.ofNat 216588476558, Int.ofNat 4960290674624, Int.negSucc 2077230037433, Int.negSucc 2831178601815, Int.ofNat 1886376723891, Int.ofNat 1581395230289, Int.negSucc 1175347175299, Int.negSucc 934103471385,
    Int.ofNat 605582014863, Int.ofNat 578264483125, Int.negSucc 289088001137, Int.negSucc 361521263622, Int.ofNat 151828372292, Int.ofNat 222292312401, Int.negSucc 108798008299, Int.negSucc 123582848518,
    Int.ofNat 97653088488, Int.ofNat 45313809027, Int.negSucc 78519162050, Int.ofNat 8129439796, Int.ofNat 42696188968, Int.negSucc 25285368775, Int.negSucc 8107236782, Int.ofNat 12484728823,
    Int.negSucc 5612488737, Int.ofNat 2847608735, Int.ofNat 2851753098, Int.negSucc 3264394749, Int.ofNat 18675412, Int.negSucc 659432067, Int.negSucc 147022588, Int.ofNat 348020113,
    Int.ofNat 71915456, Int.ofNat 160944581, Int.ofNat 33807215, Int.ofNat 28849919, Int.ofNat 5479985, Int.ofNat 2875874, Int.ofNat 475753, Int.ofNat 175250,
    Int.ofNat 25549, Int.ofNat 6636, Int.ofNat 1029, Int.ofNat 138, Int.ofNat 47, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0
]
]

private def bx_LL_4_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 334594126329126, Int.ofNat 556309151045237, Int.negSucc 286654980927458, Int.ofNat 16926696596542, Int.ofNat 120078341983942, Int.negSucc 110650017858717, Int.ofNat 50287232666125, Int.negSucc 33239987642950,
    Int.ofNat 47738578510514, Int.negSucc 16008792430397, Int.negSucc 68400364201710, Int.ofNat 103417017423662, Int.negSucc 28454205034321, Int.negSucc 68250136938138, Int.ofNat 68069949259650, Int.ofNat 6478278895488,
    Int.negSucc 42547235021857, Int.ofNat 13691179888388, Int.ofNat 9027298426638, Int.ofNat 7592096484675, Int.negSucc 16977285978856, Int.negSucc 7521851559213, Int.ofNat 29053067267207, Int.negSucc 15150027420576,
    Int.negSucc 14320455450069, Int.ofNat 22239230914377, Int.negSucc 5748297005409, Int.negSucc 11273760936548, Int.ofNat 12133694926635, Int.negSucc 297679010576, Int.negSucc 8195435703119, Int.ofNat 5034077772222,
    Int.ofNat 2777916174601, Int.negSucc 5048794485007, Int.ofNat 182024870706, Int.ofNat 3596520863184, Int.negSucc 890648243828, Int.negSucc 2227797026886, Int.ofNat 642048006930, Int.ofNat 1301932021170,
    Int.negSucc 288195381527, Int.negSucc 753785511251, Int.ofNat 90081700661, Int.ofNat 447898626442, Int.negSucc 27808062646, Int.negSucc 277824461654, Int.ofNat 33896469200, Int.ofNat 170220478032,
    Int.negSucc 56495175967, Int.negSucc 85250593199, Int.ofNat 60431128054, Int.ofNat 19647360810, Int.negSucc 36704103721, Int.ofNat 13344933131, Int.ofNat 4753355971, Int.negSucc 13361101633,
    Int.ofNat 8796937553, Int.ofNat 2609088288, Int.negSucc 2940817979, Int.ofNat 912887846, Int.negSucc 1723201219, Int.negSucc 302531549, Int.ofNat 246520523, Int.ofNat 41397753,
    Int.ofNat 256224922, Int.ofNat 55050244, Int.ofNat 59573078, Int.ofNat 11846661, Int.ofNat 7107859, Int.ofNat 1235561, Int.ofNat 502269, Int.ofNat 75512,
    Int.ofNat 21846, Int.ofNat 3163, Int.ofNat 549, Int.ofNat 133, Int.ofNat 3, Int.ofNat 7, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3082721306432, Int.ofNat 4652621361015, Int.negSucc 26437076927560, Int.ofNat 38074967636557, Int.negSucc 28477108483276, Int.ofNat 7596729374703, Int.ofNat 7677073473131, Int.negSucc 14358101963031,
    Int.ofNat 25241874421911, Int.negSucc 39205284080310, Int.ofNat 31446626202610, Int.ofNat 11655917163364, Int.negSucc 51368356353366, Int.ofNat 38689266460658, Int.ofNat 13248089684012, Int.negSucc 38096512635787,
    Int.ofNat 13691179888388, Int.ofNat 10444224727502, Int.ofNat 1559040323813, Int.negSucc 18958441488967, Int.ofNat 2818378391600, Int.ofNat 25898495294576, Int.negSucc 25279993525151, Int.negSucc 3706103350019,
    Int.ofNat 24092556533189, Int.negSucc 15425140455455, Int.negSucc 5203686231394, Int.ofNat 14528131826863, Int.negSucc 7224657074127, Int.negSucc 5147424479856, Int.ofNat 8258131075648, Int.negSucc 1551442359464,
    Int.negSucc 4824847652056, Int.ofNat 3701676709099, Int.ofNat 1991153655833, Int.negSucc 3321543454174, Int.negSucc 702209005028, Int.ofNat 2244182798185, Int.ofNat 310854529144, Int.negSucc 1315741784598,
    Int.negSucc 216704998105, Int.ofNat 725884807881, Int.ofNat 168696432269, Int.negSucc 405387222062, Int.negSucc 112070932470, Int.ofNat 244231701502, Int.ofNat 47043709852, Int.negSucc 154354472405,
    Int.ofNat 12496064744, Int.ofNat 83493826667, Int.negSucc 44951816767, Int.negSucc 22344358407, Int.ofNat 40756980451, Int.negSucc 12769909245, Int.negSucc 16020135972, Int.ofNat 13661043465,
    Int.negSucc 1049577331, Int.negSucc 447199835, Int.ofNat 2383835734, Int.negSucc 2934193593, Int.negSucc 305436426, Int.negSucc 142783741, Int.negSucc 58266638, Int.ofNat 350484723,
    Int.ofNat 75328579, Int.ofNat 112537974, Int.ofNat 23333619, Int.ofNat 16320912, Int.ofNat 2983256, Int.ofNat 1344143, Int.ofNat 210599, Int.ofNat 66985,
    Int.ofNat 9471, Int.ofNat 1968, Int.ofNat 374, Int.ofNat 22, Int.ofNat 20, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 1060170531899, Int.ofNat 2066318857998, Int.negSucc 2565037585350, Int.ofNat 5366517780818, Int.negSucc 9454170628935, Int.ofNat 12274200793070, Int.negSucc 11918122790790, Int.ofNat 9417386089802,
    Int.negSucc 5061683488704, Int.negSucc 4288705733522, Int.ofNat 18063677912537, Int.negSucc 24569773799210, Int.ofNat 9843039803511, Int.ofNat 16248292495357, Int.negSucc 25169925357461, Int.ofNat 6980447793781,
    Int.ofNat 9027298426638, Int.ofNat 1559040323813, Int.negSucc 18741886333361, Int.ofNat 8718872650589, Int.ofNat 21151110287156, Int.negSucc 30268152634678, Int.ofNat 6176786496383, Int.ofNat 21342726970370,
    Int.negSucc 22621440066419, Int.ofNat 2317785834461, Int.ofNat 13836534871491, Int.negSucc 12546224059751, Int.ofNat 187821454698, Int.ofNat 8778438180672, Int.negSucc 6157712501563, Int.negSucc 2140458949422,
    Int.ofNat 5568635679775, Int.negSucc 1537521083972, Int.negSucc 3329585210930, Int.ofNat 2288316142194, Int.ofNat 1737611375341, Int.negSucc 1762335403076, Int.negSucc 950549832736, Int.ofNat 1071970175958,
    Int.ofNat 579495920277, Int.negSucc 593984918168, Int.negSucc 367814120982, Int.ofNat 336897575266, Int.ofNat 223181066912, Int.negSucc 217714485666, Int.negSucc 113407116809, Int.ofNat 157724521290,
    Int.ofNat 27742763287, Int.negSucc 105181490866, Int.ofNat 24446145128, Int.ofNat 48216959883, Int.negSucc 33573995341, Int.negSucc 4866594778, Int.ofNat 13074211454, Int.negSucc 8733838053,
    Int.ofNat 4514077980, Int.ofNat 3633088676, Int.negSucc 3669764426, Int.ofNat 138012817, Int.negSucc 932301761, Int.negSucc 233648166, Int.ofNat 381771553, Int.ofNat 77447257,
    Int.ofNat 193020317, Int.ofNat 41451562, Int.ofNat 34789896, Int.ofNat 6683136, Int.ofNat 3363667, Int.ofNat 552442, Int.ofNat 192103, Int.ofNat 27355,
    Int.ofNat 6494, Int.ofNat 1044, Int.ofNat 102, Int.ofNat 53, Int.negSucc 1, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1626757107626, Int.negSucc 3351916026902, Int.ofNat 3264713377813, Int.negSucc 3259830624952, Int.ofNat 2607465071857, Int.negSucc 1273498407972, Int.negSucc 893370636672, Int.ofNat 3272741956618,
    Int.negSucc 5596832180568, Int.ofNat 7045438722172, Int.negSucc 5059296315628, Int.negSucc 1796036105951, Int.ofNat 9858743088484, Int.negSucc 9790223762226, Int.ofNat 1332289353414, Int.ofNat 2940155905132,
    Int.ofNat 7592096484675, Int.negSucc 18958441488967, Int.ofNat 8718872650589, Int.ofNat 18834923730470, Int.negSucc 32269944365140, Int.ofNat 13063360616770, Int.ofNat 16947089788071, Int.negSucc 26243845877430,
    Int.ofNat 9823850681257, Int.ofNat 10824601499840, Int.negSucc 15494154619695, Int.ofNat 5428989549001, Int.ofNat 6484054366144, Int.negSucc 9086031763053, Int.ofNat 1706792797592, Int.ofNat 5257404971636,
    Int.negSucc 4485695102741, Int.negSucc 1151898322194, Int.ofNat 4016596893215, Int.negSucc 715556638377, Int.negSucc 2727534777664, Int.ofNat 936428696957, Int.ofNat 1653420329740, Int.negSucc 609566821669,
    Int.negSucc 966384790462, Int.ofNat 309992594645, Int.ofNat 567646072313, Int.negSucc 157993887594, Int.negSucc 338957684670, Int.ofNat 109596428013, Int.ofNat 193954625618, Int.negSucc 100297071517,
    Int.negSucc 86093689814, Int.ofNat 82282824078, Int.ofNat 10271625502, Int.negSucc 42822055044, Int.ofNat 22381903838, Int.ofNat 3072877968, Int.negSucc 17309217064, Int.ofNat 10859545237,
    Int.ofNat 2925506260, Int.negSucc 3031571121, Int.ofNat 1299157019, Int.negSucc 2099035492, Int.negSucc 416934721, Int.ofNat 244975597, Int.ofNat 32051387, Int.ofNat 296555798,
    Int.ofNat 65204790, Int.ofNat 68720319, Int.ofNat 13851321, Int.ofNat 7878044, Int.ofNat 1360425, Int.ofNat 516778, Int.ofNat 75577, Int.ofNat 19930,
    Int.ofNat 2894, Int.ofNat 392, Int.ofNat 133, Int.negSucc 2, Int.ofNat 8, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1103515955634, Int.ofNat 2279102946649, Int.negSucc 1690226266826, Int.ofNat 1203945176434, Int.negSucc 19092598279, Int.negSucc 1028974899345, Int.ofNat 2478305030414, Int.negSucc 3349152386486,
    Int.ofNat 3898471329486, Int.negSucc 3153907796425, Int.ofNat 1264875739101, Int.ofNat 1197748807894, Int.negSucc 2814423985591, Int.ofNat 3786552421024, Int.negSucc 7892981523188, Int.ofNat 14909536826710,
    Int.negSucc 16977285978856, Int.ofNat 2818378391600, Int.ofNat 21151110287156, Int.negSucc 32269944365140, Int.ofNat 15668125329141, Int.ofNat 14261544932513, Int.negSucc 27770346384972, Int.ofNat 15458312056046,
    Int.ofNat 6724414107253, Int.negSucc 16923898194262, Int.ofNat 9893587676647, Int.ofNat 2919923004358, Int.negSucc 9661657292767, Int.ofNat 5648508187482, Int.ofNat 2926464097072, Int.negSucc 5935854759304,
    Int.ofNat 1763111849063, Int.ofNat 3357737944002, Int.negSucc 3085747211150, Int.negSucc 1372783907711, Int.ofNat 2609492524546, Int.ofNat 487344246671, Int.negSucc 1723547592050, Int.negSucc 204345139011,
    Int.ofNat 1016286643026, Int.ofNat 116907432873, Int.negSucc 579522291519, Int.negSucc 63694782470, Int.ofNat 338731430470, Int.ofNat 7292934233, Int.negSucc 200102257919, Int.ofNat 44513500158,
    Int.ofNat 100013971960, Int.negSucc 67815348192, Int.negSucc 23093708937, Int.ofNat 52728632204, Int.negSucc 16804692894, Int.negSucc 19095487177, Int.ofNat 15813964753, Int.negSucc 1743660904,
    Int.negSucc 198979355, Int.ofNat 3090972263, Int.negSucc 3364278617, Int.negSucc 414626896, Int.negSucc 190031582, Int.negSucc 93800034, Int.ofNat 397578389, Int.ofNat 87445902,
    Int.ofNat 125381659, Int.ofNat 26440548, Int.ofNat 17274695, Int.ofNat 3140942, Int.ofNat 1306843, Int.ofNat 198644, Int.ofNat 57244, Int.ofNat 7904,
    Int.ofNat 1338, Int.ofNat 326, Int.ofNat 1, Int.ofNat 21, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3490416195247, Int.ofNat 6984196861960, Int.negSucc 7486864324339, Int.ofNat 7881060498697, Int.negSucc 8557135307039, Int.ofNat 8716092106802, Int.negSucc 8627295593808, Int.ofNat 7330359953968,
    Int.negSucc 5108720705417, Int.ofNat 1193004076872, Int.ofNat 3644016893012, Int.negSucc 9212944696303, Int.ofNat 14173415777035, Int.negSucc 17603389204683, Int.ofNat 17222267075824, Int.negSucc 9172250035758,
    Int.negSucc 7521851559213, Int.ofNat 25898495294576, Int.negSucc 30268152634678, Int.ofNat 13063360616770, Int.ofNat 14261544932513, Int.negSucc 28306612444290, Int.ofNat 18035059900374, Int.ofNat 3751598028852,
    Int.negSucc 17161324527333, Int.ofNat 13359940355355, Int.negSucc 229676774602, Int.negSucc 9056377095009, Int.ofNat 8433043782662, Int.negSucc 404568735577, Int.negSucc 6016115833598, Int.ofNat 4506855134211,
    Int.ofNat 1322800336825, Int.negSucc 4090600782930, Int.ofNat 1233936980442, Int.ofNat 2538866067734, Int.negSucc 1694130247451, Int.negSucc 1405755149851, Int.ofNat 1289373284644, Int.ofNat 795476375805,
    Int.negSucc 805758504519, Int.negSucc 468450788059, Int.ofNat 481645017387, Int.ofNat 269100866819, Int.negSucc 306690540713, Int.negSucc 129885211271, Int.ofNat 210137480368, Int.ofNat 27411962474,
    Int.negSucc 132897376627, Int.ofNat 32034791058, Int.ofNat 58489217661, Int.negSucc 40355774242, Int.negSucc 5242757462, Int.ofNat 15381805383, Int.negSucc 10882614741, Int.ofNat 5036656470,
    Int.ofNat 4652160963, Int.negSucc 4142202441, Int.ofNat 90329723, Int.negSucc 1023019548, Int.negSucc 309992434, Int.ofNat 437634605, Int.ofNat 90517818, Int.ofNat 210144138,
    Int.ofNat 46140617, Int.ofNat 35456638, Int.ofNat 6790834, Int.ofNat 3111521, Int.ofNat 495044, Int.ofNat 154576, Int.ofNat 21080, Int.ofNat 4182,
    Int.ofNat 788, Int.ofNat 25, Int.ofNat 51, Int.negSucc 3, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4344093899524, Int.negSucc 8347567664074, Int.ofNat 7726841918912, Int.negSucc 6287951702464, Int.ofNat 4364823344272, Int.negSucc 1323648103778, Int.negSucc 2371757504505, Int.ofNat 7206572278687,
    Int.negSucc 12212087847889, Int.ofNat 17269146599909, Int.negSucc 20587616684567, Int.ofNat 21299328495574, Int.negSucc 17497701875256, Int.ofNat 8711619903684, Int.ofNat 4753727230199, Int.negSucc 19732229262341,
    Int.ofNat 29053067267207, Int.negSucc 25279993525151, Int.ofNat 6176786496383, Int.ofNat 16947089788071, Int.negSucc 27770346384972, Int.ofNat 18035059900374, Int.ofNat 2830672703027, Int.negSucc 16677517204034,
    Int.ofNat 15131713642943, Int.negSucc 2701314081968, Int.negSucc 8211899494801, Int.ofNat 9657594548897, Int.negSucc 3172801023193, Int.negSucc 4814676362223, Int.ofNat 6364460805924, Int.negSucc 964330901920,
    Int.negSucc 3878968596560, Int.ofNat 3301188535395, Int.ofNat 1008923490731, Int.negSucc 3129624244448, Int.ofNat 308463480954, Int.ofNat 2180684089212, Int.negSucc 507077538397, Int.negSucc 1332493025484,
    Int.ofNat 352724881997, Int.ofNat 776309236777, Int.negSucc 210746464080, Int.negSucc 448695868985, Int.ofNat 148306256836, Int.ofNat 248479344071, Int.negSucc 128292678601, Int.negSucc 108757393392,
    Int.ofNat 102036459466, Int.ofNat 14207477931, Int.negSucc 53497746364, Int.ofNat 26486054212, Int.ofNat 5704714261, Int.negSucc 21330147608, Int.ofNat 11790851287, Int.ofNat 4187798909,
    Int.negSucc 3641051447, Int.ofNat 1410297595, Int.negSucc 2234919293, Int.negSucc 557114443, Int.ofNat 321197370, Int.ofNat 44080544, Int.ofNat 320525166, Int.ofNat 72653502,
    Int.ofNat 68062323, Int.ofNat 13727541, Int.ofNat 6983067, Int.ofNat 1167634, Int.ofNat 393668, Int.ofNat 54394, Int.ofNat 12125, Int.ofNat 1903,
    Int.ofNat 126, Int.ofNat 113, Int.negSucc 7, Int.ofNat 8, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6910520557313, Int.negSucc 14165412501046, Int.ofNat 15168911253369, Int.negSucc 16773742382002, Int.ofNat 18746534485732, Int.negSucc 20924863627817, Int.ofNat 22650179141902, Int.negSucc 23596392553811,
    Int.ofNat 22563358677942, Int.negSucc 19280510857227, Int.ofNat 12510417063474, Int.negSucc 3033115077682, Int.negSucc 8904049974764, Int.ofNat 20052875435319, Int.negSucc 27475210185072, Int.ofNat 26466782018520,
    Int.negSucc 15150027420576, Int.negSucc 3706103350019, Int.ofNat 21342726970370, Int.negSucc 26243845877430, Int.ofNat 15458312056046, Int.ofNat 3751598028852, Int.negSucc 16677517204034, Int.ofNat 15517811101815,
    Int.negSucc 4349804998772, Int.negSucc 7182439205859, Int.ofNat 10227861297668, Int.negSucc 4950445007032, Int.negSucc 2938026218932, Int.ofNat 6830595410649, Int.negSucc 3192529162709, Int.negSucc 2762675409487,
    Int.ofNat 4255344949979, Int.negSucc 832006058069, Int.negSucc 2927177171220, Int.ofNat 2098576918732, Int.ofNat 1551058178674, Int.negSucc 1890671431628, Int.negSucc 744571360706, Int.ofNat 1280493125772,
    Int.ofNat 354082739724, Int.negSucc 770801266442, Int.negSucc 160024323726, Int.ofNat 452802258916, Int.ofNat 41897065814, Int.negSucc 265111357485, Int.ofNat 39285127667, Int.ofNat 135225601570,
    Int.negSucc 76538477270, Int.negSucc 37796893191, Int.ofNat 63891791224, Int.negSucc 14817457894, Int.negSucc 25472689001, Int.ofNat 17908126412, Int.negSucc 486414307, Int.negSucc 1136104623,
    Int.ofNat 3560999732, Int.negSucc 3599484767, Int.negSucc 655930015, Int.negSucc 69891300, Int.negSucc 89554272, Int.ofNat 437392170, Int.ofNat 100656609, Int.ofNat 121982510,
    Int.ofNat 25884818, Int.ofNat 14783659, Int.ofNat 2604198, Int.ofNat 947838, Int.ofNat 134878, Int.ofNat 32924, Int.ofNat 4583, Int.ofNat 464,
    Int.ofNat 242, Int.negSucc 14, Int.ofNat 19, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def bx_LL_4_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 11466107054445, Int.ofNat 22653445527003, Int.negSucc 22268951712075, Int.ofNat 21140493078986, Int.negSucc 19504123819165, Int.ofNat 16633117314601, Int.negSucc 12612618387480, Int.ofNat 6921305039963,
    Int.ofNat 196072029788, Int.negSucc 8421704192620, Int.ofNat 16781393608386, Int.negSucc 23476375311651, Int.ofNat 26750446607996, Int.negSucc 24145048160708, Int.ofNat 15290859474029, Int.negSucc 833615690113,
    Int.negSucc 14320455450069, Int.ofNat 24092556533189, Int.negSucc 22621440066419, Int.ofNat 9823850681257, Int.ofNat 6724414107253, Int.negSucc 17161324527333, Int.ofNat 15131713642943, Int.negSucc 4349804998772,
    Int.negSucc 6622692901912, Int.ofNat 10710138910757, Int.negSucc 6237443088146, Int.negSucc 1557791113392, Int.ofNat 6504482177046, Int.negSucc 5016523524529, Int.negSucc 990380156180, Int.ofNat 4561511181687,
    Int.negSucc 2491300000227, Int.negSucc 1704811730895, Int.ofNat 2991376680920, Int.negSucc 186783871659, Int.negSucc 2240222965109, Int.ofNat 753671132299, Int.ofNat 1412311535818, Int.negSucc 684568812409,
    Int.negSucc 826769393526, Int.ofNat 487907713378, Int.ofNat 459322133140, Int.negSucc 340691404812, Int.negSucc 226966769919, Int.ofNat 247144353463, Int.ofNat 71875800926, Int.negSucc 165437029852,
    Int.ofNat 19129847393, Int.ofNat 80123726408, Int.negSucc 42927206127, Int.negSucc 13815574125, Int.ofNat 20179491935, Int.negSucc 10487047269, Int.ofNat 3679419549, Int.ofNat 5880353872,
    Int.negSucc 4652796864, Int.negSucc 291270548, Int.negSucc 835252919, Int.negSucc 336323899, Int.ofNat 515656035, Int.ofNat 115799401, Int.ofNat 203518357, Int.ofNat 45355864,
    Int.ofNat 29537736, Int.ofNat 5489784, Int.ofNat 2161493, Int.ofNat 319957, Int.ofNat 84212, Int.ofNat 10962, Int.ofNat 1460, Int.ofNat 496,
    Int.negSucc 26, Int.ofNat 43, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 589487986086, Int.ofNat 1752885022513, Int.negSucc 2986518122837, Int.ofNat 5344880761277, Int.negSucc 8297720100577, Int.ofNat 12154362444270, Int.negSucc 16197069956650, Int.ofNat 20319117448254,
    Int.negSucc 23465669019810, Int.ofNat 24947013352367, Int.negSucc 23620793622198, Int.ofNat 18717546012375, Int.negSucc 10241395672879, Int.negSucc 1103285427388, Int.ofNat 12487245478803, Int.negSucc 20911321860037,
    Int.ofNat 22239230914377, Int.negSucc 15425140455455, Int.ofNat 2317785834461, Int.ofNat 10824601499840, Int.negSucc 16923898194262, Int.ofNat 13359940355355, Int.negSucc 2701314081968, Int.negSucc 7182439205859,
    Int.ofNat 10710138910757, Int.negSucc 6812599384644, Int.negSucc 1096381801547, Int.ofNat 6375710784249, Int.negSucc 5902653999907, Int.ofNat 627950721082, Int.ofNat 4469898602264, Int.negSucc 3924677869395,
    Int.negSucc 444397234458, Int.ofNat 3155395164584, Int.negSucc 1855628094112, Int.negSucc 1488805695687, Int.ofNat 2178028181314, Int.ofNat 478540136541, Int.negSucc 1652933431049, Int.negSucc 97402830747,
    Int.ofNat 1057568655197, Int.negSucc 17967202052, Int.negSucc 633509534120, Int.ofNat 69757289766, Int.ofNat 362534752146, Int.negSucc 105728653034, Int.negSucc 175974724496, Int.ofNat 108291497638,
    Int.ofNat 46241900859, Int.negSucc 68192184712, Int.ofNat 18800926968, Int.ofNat 14879811782, Int.negSucc 23936445837, Int.ofNat 10436395520, Int.ofNat 6787986199, Int.negSucc 4771980876,
    Int.ofNat 916017838, Int.negSucc 1992097843, Int.negSucc 674572781, Int.ofNat 479630985, Int.ofNat 91295048, Int.ofNat 314583903, Int.ofNat 73388143, Int.ofNat 55704178,
    Int.ofNat 10935038, Int.ofNat 4675508, Int.ofNat 724261, Int.ofNat 203737, Int.ofNat 25821, Int.ofNat 4141, Int.ofNat 994, Int.negSucc 38,
    Int.ofNat 91, Int.negSucc 6, Int.ofNat 6, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11127362616810, Int.negSucc 22535108239623, Int.ofNat 22630995022467, Int.negSucc 23119523402179, Int.ofNat 23055136699543, Int.negSucc 22863631965760, Int.ofNat 21407194129116, Int.negSucc 19037977328465,
    Int.ofNat 14658246730143, Int.negSucc 8852605865920, Int.ofNat 1207725258406, Int.ofNat 6931347300437, Int.negSucc 14542952224846, Int.ofNat 19563877130989, Int.negSucc 20080634155700, Int.ofNat 15419693369176,
    Int.negSucc 5748297005409, Int.negSucc 5203686231394, Int.ofNat 13836534871491, Int.negSucc 15494154619695, Int.ofNat 9893587676647, Int.negSucc 229676774602, Int.negSucc 8211899494801, Int.ofNat 10227861297668,
    Int.negSucc 6237443088146, Int.negSucc 1096381801547, Int.ofNat 6443624381944, Int.negSucc 6008043148911, Int.ofNat 1372553549218, Int.ofNat 3925332166997, Int.negSucc 4784237314912, Int.ofNat 598369377879,
    Int.ofNat 3040007057568, Int.negSucc 2773926018513, Int.negSucc 423476892808, Int.ofNat 2694399182216, Int.negSucc 874010581616, Int.negSucc 1834816443621, Int.ofNat 1033401688918, Int.ofNat 1052932524927,
    Int.negSucc 777122125591, Int.negSucc 543237524010, Int.ofNat 511539092556, Int.ofNat 238404110459, Int.negSucc 326674691965, Int.negSucc 52027578005, Int.ofNat 188191100204, Int.negSucc 47236697215,
    Int.negSucc 72788737164, Int.ofNat 66123229525, Int.negSucc 1391207880, Int.negSucc 34765266677, Int.ofNat 18043234117, Int.ofNat 4005609351, Int.negSucc 3361495449, Int.ofNat 3211277344,
    Int.negSucc 3411777652, Int.negSucc 988898013, Int.ofNat 230147438, Int.negSucc 11803632, Int.ofNat 446886417, Int.ofNat 108460506, Int.ofNat 99131371, Int.ofNat 20572885,
    Int.ofNat 9604662, Int.ofNat 1562562, Int.ofNat 467641, Int.ofNat 59345, Int.ofNat 10831, Int.ofNat 1967, Int.negSucc 32, Int.ofNat 178,
    Int.negSucc 15, Int.ofNat 14, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5908146897153, Int.ofNat 11535899532522, Int.negSucc 10583915236066, Int.ofNat 9020775295937, Int.negSucc 6634425763850, Int.ofNat 3585061078051, Int.ofNat 380766804962, Int.negSucc 4748401462219,
    Int.ofNat 9636788233459, Int.negSucc 13910048677092, Int.ofNat 17417484610333, Int.negSucc 18511328038949, Int.ofNat 17129085626650, Int.negSucc 12178649289096, Int.ofNat 4790904206865, Int.ofNat 3931395867133,
    Int.negSucc 11273760936548, Int.ofNat 14528131826863, Int.negSucc 12546224059751, Int.ofNat 5428989549001, Int.ofNat 2919923004358, Int.negSucc 9056377095009, Int.ofNat 9657594548897, Int.negSucc 4950445007032,
    Int.negSucc 1557791113392, Int.ofNat 6375710784249, Int.negSucc 6008043148911, Int.ofNat 1492457389772, Int.ofNat 3321194507722, Int.negSucc 4891930743310, Int.ofNat 1586530851695, Int.ofNat 2637591604298,
    Int.negSucc 3184387244027, Int.ofNat 426589627923, Int.ofNat 2326032353504, Int.negSucc 1823487864516, Int.negSucc 1093071992902, Int.ofNat 1818883894214, Int.ofNat 322894810589, Int.negSucc 1304418707087,
    Int.ofNat 20058123387, Int.ofNat 799232594822, Int.negSucc 149636141353, Int.negSucc 437069649711, Int.ofNat 190916027144, Int.ofNat 191749360219, Int.negSucc 173266835354, Int.negSucc 36080327289,
    Int.ofNat 107645194511, Int.negSucc 30307781418, Int.negSucc 33661091056, Int.ofNat 24787566526, Int.negSucc 4551007822, Int.negSucc 64037851, Int.ofNat 6405530047, Int.negSucc 4795750645,
    Int.negSucc 1034063577, Int.negSucc 330868854, Int.negSucc 236564955, Int.ofNat 575143078, Int.ofNat 143409508, Int.ofNat 166360441, Int.ofNat 36532044, Int.ofNat 18756647,
    Int.ofNat 3212094, Int.ofNat 1020700, Int.ofNat 132085, Int.ofNat 26468, Int.ofNat 3882, Int.ofNat 47, Int.ofNat 330, Int.negSucc 32,
    Int.ofNat 32, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5215439068283, Int.ofNat 10739112832868, Int.negSucc 11323182171425, Int.ofNat 12425881847763, Int.negSucc 13635934271189, Int.ofNat 15018407905828, Int.negSucc 16093387302100, Int.ofNat 16663819610022,
    Int.negSucc 16262312620055, Int.ofNat 14489483264700, Int.negSucc 11215729018606, Int.ofNat 6223458885943, Int.negSucc 294425037676, Int.negSucc 6061576587026, Int.ofNat 10988738645599, Int.negSucc 13496703888968,
    Int.ofNat 12133694926635, Int.negSucc 7224657074127, Int.ofNat 187821454698, Int.ofNat 6484054366144, Int.negSucc 9661657292767, Int.ofNat 8433043782662, Int.negSucc 3172801023193, Int.negSucc 2938026218932,
    Int.ofNat 6504482177046, Int.negSucc 5902653999907, Int.ofNat 1372553549218, Int.ofNat 3321194507722, Int.negSucc 4783820721969, Int.ofNat 2310300487248, Int.ofNat 1992332797935, Int.negSucc 3556946382910,
    Int.ofNat 1174474140001, Int.ofNat 1734599106739, Int.negSucc 2210303136805, Int.ofNat 56804400702, Int.ofNat 1857768237431, Int.negSucc 801543370802, Int.negSucc 1185787001480, Int.ofNat 843276356864,
    Int.ofNat 642842503197, Int.negSucc 654987405669, Int.negSucc 283226636072, Int.ofNat 452239193005, Int.ofNat 59191518674, Int.negSucc 270537295504, Int.ofNat 54464979275, Int.ofNat 114138298664,
    Int.negSucc 69541680112, Int.negSucc 11739417624, Int.ofNat 28360280010, Int.negSucc 19354046141, Int.ofNat 5139516459, Int.ofNat 9587241851, Int.negSucc 5727351846, Int.negSucc 440886798,
    Int.negSucc 1259066789, Int.negSucc 611135508, Int.ofNat 651911613, Int.ofNat 162082986, Int.ofNat 262934231, Int.ofNat 61154087, Int.ofNat 34852299, Int.ofNat 6292907,
    Int.ofNat 2122309, Int.ofNat 283173, Int.ofNat 60910, Int.ofNat 7681, Int.ofNat 341, Int.ofNat 577, Int.negSucc 63, Int.ofNat 65,
    Int.negSucc 4, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6713654335602, Int.negSucc 13448613443518, Int.ofNat 13030850972459, Int.negSucc 12564910968531, Int.ofNat 11513256642605, Int.negSucc 10176675895046, Int.ofNat 8059354757869, Int.negSucc 5424102734040,
    Int.ofNat 2026611024833, Int.ofNat 1790433638525, Int.negSucc 5727383650186, Int.ofNat 9288354821599, Int.negSucc 11535997143613, Int.ofNat 12123549413345, Int.negSucc 10079350397020, Int.ofNat 6068647591732,
    Int.negSucc 297679010576, Int.negSucc 5147424479856, Int.ofNat 8778438180672, Int.negSucc 9086031763053, Int.ofNat 5648508187482, Int.negSucc 404568735577, Int.negSucc 4814676362223, Int.ofNat 6830595410649,
    Int.negSucc 5016523524529, Int.ofNat 627950721082, Int.ofNat 3925332166997, Int.negSucc 4891930743310, Int.ofNat 2310300487248, Int.ofNat 1650562310390, Int.negSucc 3889566227119, Int.ofNat 1898880558422,
    Int.ofNat 1445715059417, Int.negSucc 2445342606943, Int.ofNat 944319066179, Int.ofNat 1430969234872, Int.negSucc 1760675815185, Int.negSucc 484347097394, Int.ofNat 1534867241502, Int.ofNat 8443501399,
    Int.negSucc 1028726510386, Int.ofNat 166795133857, Int.ofNat 588514924429, Int.negSucc 214099688481, Int.negSucc 269032647361, Int.ofNat 188808402371, Int.ofNat 60883526313, Int.negSucc 109956635009,
    Int.ofNat 34216526676, Int.ofNat 25636195794, Int.negSucc 37925283026, Int.ofNat 12038912028, Int.ofNat 11032762635, Int.negSucc 5805024881, Int.ofNat 1205759636, Int.negSucc 2520987344,
    Int.negSucc 1119187932, Int.ofNat 607857378, Int.ofNat 136712938, Int.ofNat 390543642, Int.ofNat 96309356, Int.ofNat 61667095, Int.ofNat 11756027, Int.ofNat 4209985,
    Int.ofNat 582836, Int.ofNat 132712, Int.ofNat 15209, Int.ofNat 1155, Int.ofNat 957, Int.negSucc 116, Int.ofNat 125, Int.negSucc 8,
    Int.ofNat 8, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 367137355409, Int.negSucc 758160430766, Int.ofNat 1490503715883, Int.negSucc 2244196674159, Int.ofNat 3678770011575, Int.negSucc 5014223025642, Int.ofNat 6877382976096, Int.negSucc 8328975855413,
    Int.ofNat 9890381730495, Int.negSucc 10495610688139, Int.ofNat 10528242412308, Int.negSucc 9090158505818, Int.ofNat 6557295225709, Int.negSucc 2812133844625, Int.negSucc 1553557984883, Int.ofNat 5414527458156,
    Int.negSucc 8195435703119, Int.ofNat 8258131075648, Int.negSucc 6157712501563, Int.ofNat 1706792797592, Int.ofNat 2926464097072, Int.negSucc 6016115833598, Int.ofNat 6364460805924, Int.negSucc 3192529162709,
    Int.negSucc 990380156180, Int.ofNat 4469898602264, Int.negSucc 4784237314912, Int.ofNat 1586530851695, Int.ofNat 1992332797935, Int.negSucc 3889566227119, Int.ofNat 2232373771033, Int.ofNat 1434123207720,
    Int.negSucc 2762478103611, Int.ofNat 1293978385409, Int.ofNat 1095962845920, Int.negSucc 2184477072427, Int.ofNat 314874525326, Int.ofNat 1781449835790, Int.negSucc 809709965558, Int.negSucc 1062985663771,
    Int.ofNat 757647436729, Int.ofNat 488915072615, Int.negSucc 546225441973, Int.negSucc 126106843784, Int.ofNat 324744578554, Int.negSucc 57924650247, Int.negSucc 133886892116, Int.ofNat 97684192505,
    Int.ofNat 12378988498, Int.negSucc 54435590713, Int.ofNat 20473855426, Int.ofNat 8484842567, Int.negSucc 4811909893, Int.ofNat 4210202475, Int.negSucc 3963702057, Int.negSucc 1666768244,
    Int.ofNat 361227799, Int.ofNat 27831601, Int.ofNat 543254745, Int.ofNat 142223598, Int.ofNat 103977233, Int.ofNat 20956603, Int.ofNat 7977199, Int.ofNat 1149691,
    Int.ofNat 274794, Int.ofNat 29925, Int.ofNat 3104, Int.ofNat 1512, Int.negSucc 201, Int.ofNat 227, Int.negSucc 18, Int.ofNat 17,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4590743584509, Int.ofNat 9238256708406, Int.negSucc 9259692678440, Int.ofNat 9317751988383, Int.negSucc 9261940993514, Int.ofNat 9015001892077, Int.negSucc 8514409390987, Int.ofNat 7488749070530,
    Int.negSucc 6098269597888, Int.ofNat 3916635911232, Int.negSucc 1511027103225, Int.negSucc 1541501141851, Int.ofNat 4159064509369, Int.negSucc 6593804149560, Int.ofNat 7549209537512, Int.negSucc 7215107844739,
    Int.ofNat 5034077772222, Int.negSucc 1551442359464, Int.negSucc 2140458949422, Int.ofNat 5257404971636, Int.negSucc 5935854759304, Int.ofNat 4506855134211, Int.negSucc 964330901920, Int.negSucc 2762675409487,
    Int.ofNat 4561511181687, Int.negSucc 3924677869395, Int.ofNat 598369377879, Int.ofNat 2637591604298, Int.negSucc 3556946382910, Int.ofNat 1898880558422, Int.ofNat 1434123207720, Int.negSucc 2934847062201,
    Int.ofNat 1314329288500, Int.ofNat 1062330983539, Int.negSucc 2124906337794, Int.ofNat 761464960078, Int.ofNat 1544263274996, Int.negSucc 1396172360275, Int.negSucc 710739731835, Int.ofNat 1214103041621,
    Int.ofNat 135199041903, Int.negSucc 787258192022, Int.ofNat 149213555572, Int.ofNat 393553814212, Int.negSucc 222544788131, Int.negSucc 116945911409, Int.ofNat 162367554196, Int.negSucc 16595434617,
    Int.negSucc 60858337835, Int.ofNat 30592236770, Int.negSucc 173023057, Int.negSucc 2835067571, Int.ofNat 8566624120, Int.negSucc 5324907238, Int.negSucc 2059224096, Int.negSucc 161934694,
    Int.negSucc 211366586, Int.ofNat 703661034, Int.ofNat 195881212, Int.ofNat 167182195, Int.ofNat 35675858, Int.ofNat 14453964, Int.ofNat 2172038, Int.ofNat 542173,
    Int.ofNat 57945, Int.ofNat 7317, Int.ofNat 2294, Int.negSucc 324, Int.ofNat 390, Int.negSucc 37, Int.ofNat 35, Int.negSucc 1,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 1586217860557, Int.negSucc 3182531222865, Int.ofNat 2722680555528, Int.negSucc 2267429263255, Int.ofNat 1332456765199, Int.negSucc 379527089971, Int.negSucc 1008256601897, Int.ofNat 2371071799737,
    Int.negSucc 3951556761781, Int.ofNat 5304891237922, Int.negSucc 6391982452253, Int.ofNat 6889190584222, Int.negSucc 6494487544205, Int.ofNat 5272058145559, Int.negSucc 2929301881350, Int.ofNat 216588476558,
    Int.ofNat 2777916174601, Int.negSucc 4824847652056, Int.ofNat 5568635679775, Int.negSucc 4485695102741, Int.ofNat 1763111849063, Int.ofNat 1322800336825, Int.negSucc 3878968596560, Int.ofNat 4255344949979,
    Int.negSucc 2491300000227, Int.negSucc 444397234458, Int.ofNat 3040007057568, Int.negSucc 3184387244027, Int.ofNat 1174474140001, Int.ofNat 1445715059417, Int.negSucc 2762478103611, Int.ofNat 1314329288500,
    Int.ofNat 1109788128200, Int.negSucc 1936818718080, Int.ofNat 821643824528, Int.ofNat 1065358870330, Int.negSucc 1543090944977, Int.negSucc 107877007771, Int.ofNat 1319725230725, Int.negSucc 390572792337,
    Int.negSucc 793407519343, Int.ofNat 499511412218, Int.ofNat 325326276914, Int.negSucc 394118672966, Int.negSucc 34925682679, Int.ofNat 207237185578, Int.negSucc 66259396887, Int.negSucc 49549906494,
    Int.ofNat 42854359602, Int.negSucc 16042840547, Int.negSucc 251073265, Int.ofNat 13797177126, Int.negSucc 6296237387, Int.negSucc 2004916293, Int.negSucc 999773375, Int.negSucc 625248556,
    Int.ofNat 840396863, Int.ofNat 249317246, Int.ofNat 256516055, Int.ofNat 58047904, Int.ofNat 25067647, Int.ofNat 3930072, Int.ofNat 1021304, Int.ofNat 109424,
    Int.ofNat 15724, Int.ofNat 3384, Int.negSucc 484, Int.ofNat 631, Int.negSucc 70, Int.ofNat 68, Int.negSucc 2, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2593046100447, Int.negSucc 5153908590364, Int.ofNat 5381938675316, Int.negSucc 5511301775118, Int.ofNat 5841276392753, Int.negSucc 5965563657344, Int.ofNat 6155451354128, Int.negSucc 5966337374654,
    Int.ofNat 5637008154853, Int.negSucc 4760433210444, Int.ofNat 3558730804933, Int.negSucc 1839697772985, Int.negSucc 153288660397, Int.ofNat 2182037482082, Int.negSucc 4006149705919, Int.ofNat 4960290674624,
    Int.negSucc 5048794485007, Int.ofNat 3701676709099, Int.negSucc 1537521083972, Int.negSucc 1151898322194, Int.ofNat 3357737944002, Int.negSucc 4090600782930, Int.ofNat 3301188535395, Int.negSucc 832006058069,
    Int.negSucc 1704811730895, Int.ofNat 3155395164584, Int.negSucc 2773926018513, Int.ofNat 426589627923, Int.ofNat 1734599106739, Int.negSucc 2445342606943, Int.ofNat 1293978385409, Int.ofNat 1062330983539,
    Int.negSucc 1936818718080, Int.ofNat 782918325434, Int.ofNat 700672568944, Int.negSucc 1400578257756, Int.ofNat 501386938906, Int.ofNat 1079776764656, Int.negSucc 948799339891, Int.negSucc 519749471255,
    Int.ofNat 847266405548, Int.ofNat 85899892862, Int.negSucc 531647461711, Int.ofNat 125459332654, Int.ofNat 214804927173, Int.negSucc 139227663735, Int.negSucc 16266944637, Int.ofNat 57694782567,
    Int.negSucc 38520293871, Int.ofNat 2441749998, Int.ofNat 18924588254, Int.negSucc 6628111726, Int.negSucc 1157741061, Int.negSucc 2127042174, Int.negSucc 1241643215, Int.ofNat 908709807,
    Int.ofNat 288385301, Int.ofNat 375868300, Int.ofNat 90353299, Int.ofNat 41650855, Int.ofNat 6813014, Int.ofNat 1839489, Int.ofNat 200090, Int.ofNat 31402,
    Int.ofNat 4925, Int.negSucc 662, Int.ofNat 960, Int.negSucc 126, Int.ofNat 125, Int.negSucc 5, Int.ofNat 5, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1703900756956, Int.ofNat 3280402433015, Int.negSucc 3174306992916, Int.ofNat 2785285628545, Int.negSucc 2415203763165, Int.ofNat 1694027655106, Int.negSucc 1012512047100, Int.negSucc 73017568274,
    Int.ofNat 1022797915586, Int.negSucc 2315459045116, Int.ofNat 3246444491359, Int.negSucc 4246867811769, Int.ofNat 4565284407232, Int.negSucc 4508281431536, Int.ofNat 3619437786783, Int.negSucc 2077230037433,
    Int.ofNat 182024870706, Int.ofNat 1991153655833, Int.negSucc 3329585210930, Int.ofNat 4016596893215, Int.negSucc 3085747211150, Int.ofNat 1233936980442, Int.ofNat 1008923490731, Int.negSucc 2927177171220,
    Int.ofNat 2991376680920, Int.negSucc 1855628094112, Int.negSucc 423476892808, Int.ofNat 2326032353504, Int.negSucc 2210303136805, Int.ofNat 944319066179, Int.ofNat 1095962845920, Int.negSucc 2124906337794,
    Int.ofNat 821643824528, Int.ofNat 700672568944, Int.negSucc 1297632270920, Int.ofNat 877460990580, Int.ofNat 730567825567, Int.negSucc 1401286391563, Int.negSucc 69337026777, Int.ofNat 1129175146111,
    Int.negSucc 293746793946, Int.negSucc 610346090697, Int.ofNat 356408693894, Int.ofNat 178740137108, Int.negSucc 233440929971, Int.ofNat 37784479583, Int.ofNat 75011053721, Int.negSucc 65174598509,
    Int.ofNat 4867899711, Int.ofNat 22644529046, Int.negSucc 6237182004, Int.ofNat 802728746, Int.negSucc 3439789402, Int.negSucc 2057157257, Int.ofNat 855408391, Int.ofNat 292768553,
    Int.ofNat 526400975, Int.ofNat 134667140, Int.ofNat 66357854, Int.ofNat 11321982, Int.ofNat 3171396, Int.ofNat 352588, Int.ofNat 58935, Int.ofNat 7194,
    Int.negSucc 809, Int.ofNat 1371, Int.negSucc 216, Int.ofNat 220, Int.negSucc 11, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1440068919650, Int.ofNat 2784905123519, Int.negSucc 3035047000671, Int.ofNat 3091868162052, Int.negSucc 3434416381484, Int.ofNat 3572740011900, Int.negSucc 3857804911695, Int.ofNat 3919453872680,
    Int.negSucc 3893368121723, Int.ofNat 3640009409144, Int.negSucc 3008059001687, Int.ofNat 2236716512439, Int.negSucc 893960583071, Int.negSucc 291715217553, Int.ofNat 1897832251187, Int.negSucc 2831178601815,
    Int.ofNat 3596520863184, Int.negSucc 3321543454174, Int.ofNat 2288316142194, Int.negSucc 715556638377, Int.negSucc 1372783907711, Int.ofNat 2538866067734, Int.negSucc 3129624244448, Int.ofNat 2098576918732,
    Int.negSucc 186783871659, Int.negSucc 1488805695687, Int.ofNat 2694399182216, Int.negSucc 1823487864516, Int.ofNat 56804400702, Int.ofNat 1430969234872, Int.negSucc 2184477072427, Int.ofNat 761464960078,
    Int.ofNat 1065358870330, Int.negSucc 1400578257756, Int.ofNat 877460990580, Int.ofNat 569673264546, Int.negSucc 1650763366451, Int.ofNat 344729062501, Int.ofNat 1315297825396, Int.negSucc 715388755453,
    Int.negSucc 631326645738, Int.ofNat 625053224242, Int.ofNat 107136627464, Int.negSucc 340933393192, Int.ofNat 105884646359, Int.ofNat 93824946165, Int.negSucc 92367132793, Int.ofNat 6952926475,
    Int.ofNat 23684921481, Int.negSucc 5263816906, Int.ofNat 4072164049, Int.negSucc 4763183324, Int.negSucc 3027666525, Int.ofNat 628367731, Int.ofNat 237939702, Int.ofNat 705323405,
    Int.ofNat 192395157, Int.ofNat 101456614, Int.ofNat 18047517, Int.ofNat 5238320, Int.ofNat 597025, Int.ofNat 104675, Int.ofNat 10681, Int.negSucc 840,
    Int.ofNat 1831, Int.negSucc 352, Int.ofNat 367, Int.negSucc 22, Int.ofNat 20, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1159537179440, Int.negSucc 2141418214943, Int.ofNat 2197546181402, Int.negSucc 1874023814273, Int.ofNat 1792424923007, Int.negSucc 1269692056369, Int.ofNat 1009985474113, Int.negSucc 250833618411,
    Int.negSucc 199771612384, Int.ofNat 1127409755022, Int.negSucc 1665080647106, Int.ofNat 2479808974737, Int.negSucc 2809308138580, Int.ofNat 3008083891468, Int.negSucc 2729220673871, Int.ofNat 1886376723891,
    Int.negSucc 890648243828, Int.negSucc 702209005028, Int.ofNat 1737611375341, Int.negSucc 2727534777664, Int.ofNat 2609492524546, Int.negSucc 1694130247451, Int.ofNat 308463480954, Int.ofNat 1551058178674,
    Int.negSucc 2240222965109, Int.ofNat 2178028181314, Int.negSucc 874010581616, Int.negSucc 1093071992902, Int.ofNat 1857768237431, Int.negSucc 1760675815185, Int.ofNat 314874525326, Int.ofNat 1544263274996,
    Int.negSucc 1543090944977, Int.ofNat 501386938906, Int.ofNat 730567825567, Int.negSucc 1650763366451, Int.ofNat 511872073579, Int.ofNat 1404447168293, Int.negSucc 1045761332789, Int.negSucc 617795533113,
    Int.ofNat 879139938287, Int.ofNat 20049386427, Int.negSucc 448580153968, Int.ofNat 177721082720, Int.ofNat 112389567245, Int.negSucc 116411348646, Int.ofNat 8912777869, Int.ofNat 21247144035,
    Int.negSucc 4040142337, Int.ofNat 8635416595, Int.negSucc 5886738497, Int.negSucc 4069704001, Int.ofNat 189139192, Int.ofNat 99375156, Int.ofNat 905287069, Int.ofNat 263785661,
    Int.ofNat 148984230, Int.ofNat 27611572, Int.ofNat 8295090, Int.ofNat 969995, Int.ofNat 176769, Int.ofNat 16161, Int.negSucc 629, Int.ofNat 2278,
    Int.negSucc 542, Int.ofNat 582, Int.negSucc 42, Int.ofNat 39, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 845634582842, Int.negSucc 1590109265737, Int.ofNat 1778052211383, Int.negSucc 1769586938693, Int.ofNat 2004569439654, Int.negSucc 2060824020132, Int.ofNat 2255345716051, Int.negSucc 2302154000738,
    Int.ofNat 2308727058727, Int.negSucc 2221226729745, Int.ofNat 1860578189287, Int.negSucc 1508028005110, Int.ofNat 690864167120, Int.negSucc 69934546053, Int.negSucc 986557608295, Int.ofNat 1581395230289,
    Int.negSucc 2227797026886, Int.ofNat 2244182798185, Int.negSucc 1762335403076, Int.ofNat 936428696957, Int.ofNat 487344246671, Int.negSucc 1405755149851, Int.ofNat 2180684089212, Int.negSucc 1890671431628,
    Int.ofNat 753671132299, Int.ofNat 478540136541, Int.negSucc 1834816443621, Int.ofNat 1818883894214, Int.negSucc 801543370802, Int.negSucc 484347097394, Int.ofNat 1781449835790, Int.negSucc 1396172360275,
    Int.negSucc 107877007771, Int.ofNat 1079776764656, Int.negSucc 1401286391563, Int.ofNat 344729062501, Int.ofNat 1404447168293, Int.negSucc 1170806143695, Int.negSucc 600511049619, Int.ofNat 1061443187078,
    Int.negSucc 57266218152, Int.negSucc 540749783592, Int.ofNat 242283795715, Int.ofNat 128715675730, Int.negSucc 134769161122, Int.ofNat 11043514665, Int.ofNat 15365600609, Int.negSucc 2968459215,
    Int.ofNat 14226125901, Int.negSucc 6620499799, Int.negSucc 5075522780, Int.negSucc 474328484, Int.negSucc 141380953, Int.ofNat 1114807798, Int.ofNat 347546705, Int.ofNat 210288820,
    Int.ofNat 40568957, Int.ofNat 12600315, Int.ofNat 1511366, Int.ofNat 284768, Int.ofNat 24725, Int.negSucc 19, Int.ofNat 2619, Int.negSucc 790,
    Int.ofNat 877, Int.negSucc 75, Int.ofNat 71, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 594870659889, Int.ofNat 1069554475852, Int.negSucc 1122790768282, Int.ofNat 919688667737, Int.negSucc 901518080300, Int.ofNat 586052388970, Int.negSucc 478216072958, Int.ofNat 31324907163,
    Int.ofNat 174517015959, Int.negSucc 714980041564, Int.ofNat 973754634041, Int.negSucc 1454683645278, Int.ofNat 1624813360178, Int.negSucc 1766116546253, Int.ofNat 1635008020749, Int.negSucc 1175347175299,
    Int.ofNat 642048006930, Int.ofNat 310854529144, Int.negSucc 950549832736, Int.ofNat 1653420329740, Int.negSucc 1723547592050, Int.ofNat 1289373284644, Int.negSucc 507077538397, Int.negSucc 744571360706,
    Int.ofNat 1412311535818, Int.negSucc 1652933431049, Int.ofNat 1033401688918, Int.ofNat 322894810589, Int.negSucc 1185787001480, Int.ofNat 1534867241502, Int.negSucc 809709965558, Int.negSucc 710739731835,
    Int.ofNat 1319725230725, Int.negSucc 948799339891, Int.negSucc 69337026777, Int.ofNat 1315297825396, Int.negSucc 1045761332789, Int.negSucc 600511049619, Int.ofNat 1127744594543, Int.negSucc 102409410952,
    Int.negSucc 602888559583, Int.ofNat 290375008698, Int.ofNat 141187036387, Int.negSucc 146719833628, Int.ofNat 13437977258, Int.ofNat 7032788777, Int.negSucc 2357722860, Int.ofNat 20350110754,
    Int.negSucc 6855256954, Int.negSucc 5939297715, Int.negSucc 1338571724, Int.negSucc 490032480, Int.ofNat 1319870778, Int.ofNat 440702013, Int.ofNat 285524065, Int.ofNat 57273358,
    Int.ofNat 18368611, Int.ofNat 2258398, Int.ofNat 438621, Int.ofNat 37694, Int.ofNat 1150, Int.ofNat 2753, Int.negSucc 1089, Int.ofNat 1255,
    Int.negSucc 128, Int.ofNat 123, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 515748449034, Int.ofNat 954011691123, Int.negSucc 1069398142810, Int.ofNat 1033200442408, Int.negSucc 1164975208633, Int.ofNat 1156271235667, Int.negSucc 1257928335390, Int.ofNat 1241254196245,
    Int.negSucc 1236221447727, Int.ofNat 1153332102157, Int.negSucc 950295504828, Int.ofNat 741083957906, Int.negSucc 295340019300, Int.negSucc 40134768999, Int.ofNat 616959255722, Int.negSucc 934103471385,
    Int.ofNat 1301932021170, Int.negSucc 1315741784598, Int.ofNat 1071970175958, Int.negSucc 609566821669, Int.negSucc 204345139011, Int.ofNat 795476375805, Int.negSucc 1332493025484, Int.ofNat 1280493125772,
    Int.negSucc 684568812409, Int.negSucc 97402830747, Int.ofNat 1052932524927, Int.negSucc 1304418707087, Int.ofNat 843276356864, Int.ofNat 8443501399, Int.negSucc 1062985663771, Int.ofNat 1214103041621,
    Int.negSucc 390572792337, Int.negSucc 519749471255, Int.ofNat 1129175146111, Int.negSucc 715388755453, Int.negSucc 617795533113, Int.ofNat 1061443187078, Int.negSucc 102409410952, Int.negSucc 624814757967,
    Int.ofNat 315878980515, Int.ofNat 148881256575, Int.negSucc 153182966389, Int.ofNat 15821158361, Int.negSucc 1982805407, Int.negSucc 2295076546, Int.ofNat 26366866590, Int.negSucc 6604763376,
    Int.negSucc 6586322470, Int.negSucc 2342254111, Int.negSucc 934081201, Int.ofNat 1506471811, Int.ofNat 538771176, Int.ofNat 373200721, Int.ofNat 77726540, Int.ofNat 25708688,
    Int.ofNat 3237377, Int.ofNat 646988, Int.ofNat 56422, Int.ofNat 3007, Int.ofNat 2595, Int.negSucc 1415, Int.ofNat 1701, Int.negSucc 210,
    Int.ofNat 205, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 229886712220, Int.negSucc 408594069064, Int.ofNat 421389881774, Int.negSucc 322813187965, Int.ofNat 298422153972, Int.negSucc 138981999730, Int.ofNat 74173170797, Int.ofNat 152263281281,
    Int.negSucc 254103192717, Int.ofNat 524032377668, Int.negSucc 634013128537, Int.ofNat 867431257955, Int.negSucc 914147502267, Int.ofNat 970781278816, Int.negSucc 855333364468, Int.ofNat 605582014863,
    Int.negSucc 288195381527, Int.negSucc 216704998105, Int.ofNat 579495920277, Int.negSucc 966384790462, Int.ofNat 1016286643026, Int.negSucc 805758504519, Int.ofNat 352724881997, Int.ofNat 354082739724,
    Int.negSucc 826769393526, Int.ofNat 1057568655197, Int.negSucc 777122125591, Int.ofNat 20058123387, Int.ofNat 642842503197, Int.negSucc 1028726510386, Int.ofNat 757647436729, Int.ofNat 135199041903,
    Int.negSucc 793407519343, Int.ofNat 847266405548, Int.negSucc 293746793946, Int.negSucc 631326645738, Int.ofNat 879139938287, Int.negSucc 57266218152, Int.negSucc 602888559583, Int.ofNat 315878980515,
    Int.ofNat 151465054596, Int.negSucc 155805867626, Int.ofNat 17631230902, Int.negSucc 9584803900, Int.negSucc 2619594590, Int.ofNat 31602504509, Int.negSucc 6011587781, Int.negSucc 6994024848,
    Int.negSucc 3391968175, Int.negSucc 1440575072, Int.ofNat 1663434495, Int.ofNat 636266396, Int.ofNat 469917460, Int.ofNat 101442753, Int.ofNat 34557597, Int.ofNat 4453770,
    Int.ofNat 914927, Int.ofNat 81955, Int.ofNat 5599, Int.ofNat 2114, Int.negSucc 1724, Int.ofNat 2181, Int.negSucc 332, Int.ofNat 329,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 316939836767, Int.negSucc 581330015548, Int.ofNat 646219479181, Int.negSucc 606369261619, Int.ofNat 673336673713, Int.negSucc 637720629732, Int.ofNat 683706871358, Int.negSucc 634610738125,
    Int.ofNat 622624034202, Int.negSucc 535156501485, Int.ofNat 423300016320, Int.negSucc 277586492022, Int.ofNat 49160050237, Int.ofNat 140831808843, Int.negSucc 426467212714, Int.ofNat 578264483125,
    Int.negSucc 753785511251, Int.ofNat 725884807881, Int.negSucc 593984918168, Int.ofNat 309992594645, Int.ofNat 116907432873, Int.negSucc 468450788059, Int.ofNat 776309236777, Int.negSucc 770801266442,
    Int.ofNat 487907713378, Int.negSucc 17967202052, Int.negSucc 543237524010, Int.ofNat 799232594822, Int.negSucc 654987405669, Int.ofNat 166795133857, Int.ofNat 488915072615, Int.negSucc 787258192022,
    Int.ofNat 499511412218, Int.ofNat 85899892862, Int.negSucc 610346090697, Int.ofNat 625053224242, Int.ofNat 20049386427, Int.negSucc 540749783592, Int.ofNat 290375008698, Int.ofNat 148881256575,
    Int.negSucc 155805867626, Int.ofNat 18311672484, Int.negSucc 13924810460, Int.negSucc 3016818842, Int.ofNat 35460202237, Int.negSucc 5310181604, Int.negSucc 7195332851, Int.negSucc 4375299882,
    Int.negSucc 1958447656, Int.ofNat 1784605212, Int.ofNat 727391974, Int.ofNat 570380019, Int.ofNat 127368373, Int.ofNat 44627239, Int.ofNat 5882849, Int.ofNat 1241291,
    Int.ofNat 114652, Int.ofNat 8863, Int.ofNat 1359, Int.negSucc 1957, Int.ofNat 2640, Int.negSucc 502, Int.ofNat 506, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57114363412, Int.ofNat 97337962420, Int.negSucc 91914662682, Int.ofNat 47788470645, Int.negSucc 22929369183, Int.negSucc 53946379037, Int.ofNat 95424096779, Int.negSucc 205507622060,
    Int.ofNat 255599770064, Int.negSucc 383999259353, Int.ofNat 422023910258, Int.negSucc 527090433807, Int.ofNat 515448359025, Int.negSucc 529273935108, Int.ofNat 425719467356, Int.negSucc 289088001137,
    Int.ofNat 90081700661, Int.ofNat 168696432269, Int.negSucc 367814120982, Int.ofNat 567646072313, Int.negSucc 579522291519, Int.ofNat 481645017387, Int.negSucc 210746464080, Int.negSucc 160024323726,
    Int.ofNat 459322133140, Int.negSucc 633509534120, Int.ofNat 511539092556, Int.negSucc 149636141353, Int.negSucc 283226636072, Int.ofNat 588514924429, Int.negSucc 546225441973, Int.ofNat 149213555572,
    Int.ofNat 325326276914, Int.negSucc 531647461711, Int.ofNat 356408693894, Int.ofNat 107136627464, Int.negSucc 448580153968, Int.ofNat 242283795715, Int.ofNat 141187036387, Int.negSucc 153182966389,
    Int.ofNat 17631230902, Int.negSucc 13924810460, Int.negSucc 3189439201, Int.ofNat 37503231463, Int.negSucc 4756591710, Int.negSucc 7261427460, Int.negSucc 5178323637, Int.negSucc 2425678189,
    Int.ofNat 1869617426, Int.ofNat 806760128, Int.ofNat 667769837, Int.ofNat 153894482, Int.ofNat 55381614, Int.ofNat 7463385, Int.ofNat 1616414, Int.ofNat 153841,
    Int.ofNat 12614, Int.ofNat 463, Int.negSucc 2049, Int.ofNat 3004, Int.negSucc 729, Int.ofNat 747, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 196149945438, Int.ofNat 355860678462, Int.negSucc 394319848106, Int.ofNat 359424847358, Int.negSucc 394879247956, Int.ofNat 356448484363, Int.negSucc 377221829800, Int.ofNat 326443301585,
    Int.negSucc 314457061583, Int.ofNat 241489486083, Int.negSucc 177682916386, Int.ofNat 79125039633, Int.ofNat 41517795683, Int.negSucc 149061533470, Int.ofNat 294090589199, Int.negSucc 361521263622,
    Int.ofNat 447898626442, Int.negSucc 405387222062, Int.ofNat 336897575266, Int.negSucc 157993887594, Int.negSucc 63694782470, Int.ofNat 269100866819, Int.negSucc 448695868985, Int.ofNat 452802258916,
    Int.negSucc 340691404812, Int.ofNat 69757289766, Int.ofNat 238404110459, Int.negSucc 437069649711, Int.ofNat 452239193005, Int.negSucc 214099688481, Int.negSucc 126106843784, Int.ofNat 393553814212,
    Int.negSucc 394118672966, Int.ofNat 125459332654, Int.ofNat 178740137108, Int.negSucc 340933393192, Int.ofNat 177721082720, Int.ofNat 128715675730, Int.negSucc 146719833628, Int.ofNat 15821158361,
    Int.negSucc 9584803900, Int.negSucc 3016818842, Int.ofNat 37503231463, Int.negSucc 4547525943, Int.negSucc 7269699462, Int.negSucc 5703798070, Int.negSucc 2780083517, Int.ofNat 1922860217,
    Int.ofNat 869935871, Int.ofNat 754450136, Int.ofNat 178984831, Int.ofNat 66060306, Int.ofNat 9097102, Int.ofNat 2020855, Int.ofNat 197648, Int.ofNat 16571,
    Int.negSucc 380, Int.negSucc 1941, Int.ofNat 3199, Int.negSucc 1018, Int.ofNat 1060, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1056421831, Int.ofNat 10479801519, Int.negSucc 15285031413, Int.ofNat 39770406131, Int.negSucc 54925271389, Int.ofNat 97907417099, Int.negSucc 119613046460, Int.ofNat 180047382700,
    Int.negSucc 201026988256, Int.ofNat 269477212143, Int.negSucc 276143209476, Int.ofNat 329785077012, Int.negSucc 302220194597, Int.ofNat 306159151137, Int.negSucc 226835418108, Int.ofNat 151828372292,
    Int.negSucc 27808062646, Int.negSucc 112070932470, Int.ofNat 223181066912, Int.negSucc 338957684670, Int.ofNat 338731430470, Int.negSucc 306690540713, Int.ofNat 148306256836, Int.ofNat 41897065814,
    Int.negSucc 226966769919, Int.ofNat 362534752146, Int.negSucc 326674691965, Int.ofNat 190916027144, Int.ofNat 59191518674, Int.negSucc 269032647361, Int.ofNat 324744578554, Int.negSucc 222544788131,
    Int.negSucc 34925682679, Int.ofNat 214804927173, Int.negSucc 233440929971, Int.ofNat 105884646359, Int.ofNat 112389567245, Int.negSucc 134769161122, Int.ofNat 13437977258, Int.negSucc 1982805407,
    Int.negSucc 2619594590, Int.ofNat 35460202237, Int.negSucc 4756591710, Int.negSucc 7269699462, Int.negSucc 5886584925, Int.negSucc 2971350001, Int.ofNat 1950943891, Int.ofNat 913701250,
    Int.ofNat 822916728, Int.ofNat 200415337, Int.ofNat 75754583, Int.ofNat 10655809, Int.ofNat 2425913, Int.ofNat 243073, Int.ofNat 20411, Int.negSucc 981,
    Int.negSucc 1600, Int.ofNat 3164, Int.negSucc 1365, Int.ofNat 1445, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 125416890980, Int.negSucc 223715582549, Int.ofNat 250073453362, Int.negSucc 221965338950, Int.ofNat 244627872692, Int.negSucc 212803936262, Int.ofNat 225137917936, Int.negSucc 185301475420,
    Int.ofNat 177407000352, Int.negSucc 125745373215, Int.ofNat 87671689039, Int.negSucc 25182900847, Int.negSucc 45110599191, Int.ofNat 106086940797, Int.negSucc 190949001457, Int.ofNat 222292312401,
    Int.negSucc 277824461654, Int.ofNat 244231701502, Int.negSucc 217714485666, Int.ofNat 109596428013, Int.ofNat 7292934233, Int.negSucc 129885211271, Int.ofNat 248479344071, Int.negSucc 265111357485,
    Int.ofNat 247144353463, Int.negSucc 105728653034, Int.negSucc 52027578005, Int.ofNat 191749360219, Int.negSucc 270537295504, Int.ofNat 188808402371, Int.negSucc 57924650247, Int.negSucc 116945911409,
    Int.ofNat 207237185578, Int.negSucc 139227663735, Int.ofNat 37784479583, Int.ofNat 93824946165, Int.negSucc 116411348646, Int.ofNat 11043514665, Int.ofNat 7032788777, Int.negSucc 2295076546,
    Int.ofNat 31602504509, Int.negSucc 5310181604, Int.negSucc 7261427460, Int.negSucc 5703798070, Int.negSucc 2971350001, Int.ofNat 1959563439, Int.ofNat 936052463, Int.ofNat 866834788,
    Int.ofNat 216090451, Int.ofNat 83529026, Int.ofNat 11996446, Int.ofNat 2796356, Int.ofNat 286326, Int.ofNat 23833, Int.negSucc 1210, Int.negSucc 1038,
    Int.ofNat 2876, Int.negSucc 1759, Int.ofNat 1895, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8011100081, Int.negSucc 23734985403, Int.ofNat 24095449569, Int.negSucc 41913303921, Int.ofNat 48140508855, Int.negSucc 77502175702, Int.ofNat 86655409851, Int.negSucc 126794230336,
    Int.ofNat 133976086648, Int.negSucc 179199344422, Int.ofNat 176387916179, Int.negSucc 213415193024, Int.ofNat 190041711570, Int.negSucc 198666087475, Int.ofNat 146681847760, Int.negSucc 108798008299,
    Int.ofNat 33896469200, Int.ofNat 47043709852, Int.negSucc 113407116809, Int.ofNat 193954625618, Int.negSucc 200102257919, Int.ofNat 210137480368, Int.negSucc 128292678601, Int.ofNat 39285127667,
    Int.ofNat 71875800926, Int.negSucc 175974724496, Int.ofNat 188191100204, Int.negSucc 173266835354, Int.ofNat 54464979275, Int.ofNat 60883526313, Int.negSucc 133886892116, Int.ofNat 162367554196,
    Int.negSucc 66259396887, Int.negSucc 16266944637, Int.ofNat 75011053721, Int.negSucc 92367132793, Int.ofNat 8912777869, Int.ofNat 15365600609, Int.negSucc 2357722860, Int.ofNat 26366866590,
    Int.negSucc 6011587781, Int.negSucc 7195332851, Int.negSucc 5178323637, Int.negSucc 2780083517, Int.ofNat 1950943891, Int.ofNat 936052463, Int.ofNat 881970210, Int.ofNat 224375919,
    Int.ofNat 88567577, Int.ofNat 12982067, Int.ofNat 3095180, Int.ofNat 323350, Int.ofNat 26615, Int.negSucc 1061, Int.negSucc 315, Int.ofNat 2363,
    Int.negSucc 2180, Int.ofNat 2390, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 84260781140, Int.ofNat 147653890107, Int.negSucc 168027872548, Int.ofNat 146725570103, Int.negSucc 164644152782, Int.ofNat 141533152902, Int.negSucc 152767834261, Int.ofNat 125662972101,
    Int.negSucc 123922405640, Int.ofNat 91026199943, Int.negSucc 69721214529, Int.ofNat 31914788969, Int.ofNat 11427638745, Int.negSucc 47340269604, Int.ofNat 104331830121, Int.negSucc 123582848518,
    Int.ofNat 170220478032, Int.negSucc 154354472405, Int.ofNat 157724521290, Int.negSucc 100297071517, Int.ofNat 44513500158, Int.ofNat 27411962474, Int.negSucc 108757393392, Int.ofNat 135225601570,
    Int.negSucc 165437029852, Int.ofNat 108291497638, Int.negSucc 47236697215, Int.negSucc 36080327289, Int.ofNat 114138298664, Int.negSucc 109956635009, Int.ofNat 97684192505, Int.negSucc 16595434617,
    Int.negSucc 49549906494, Int.ofNat 57694782567, Int.negSucc 65174598509, Int.ofNat 6952926475, Int.ofNat 21247144035, Int.negSucc 2968459215, Int.ofNat 20350110754, Int.negSucc 6604763376,
    Int.negSucc 6994024848, Int.negSucc 4375299882, Int.negSucc 2425678189, Int.ofNat 1922860217, Int.ofNat 913701250, Int.ofNat 866834788, Int.ofNat 224375919, Int.ofNat 90313061,
    Int.ofNat 13504676, Int.ofNat 3289633, Int.ofNat 350426, Int.ofNat 28631, Int.negSucc 653, Int.ofNat 459, Int.ofNat 1706, Int.negSucc 2597,
    Int.ofNat 2898, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 3660541071, Int.negSucc 531568013, Int.ofNat 2279929487, Int.ofNat 11098305743, Int.negSucc 12870393258, Int.ofNat 34135218401, Int.negSucc 37661006425, Int.ofNat 66882218972,
    Int.negSucc 69514949777, Int.ofNat 103851320270, Int.negSucc 101435715398, Int.ofNat 133311725511, Int.negSucc 120373934511, Int.ofNat 137218296730, Int.negSucc 109275381450, Int.ofNat 97653088488,
    Int.negSucc 56495175967, Int.ofNat 12496064744, Int.ofNat 27742763287, Int.negSucc 86093689814, Int.ofNat 100013971960, Int.negSucc 132897376627, Int.ofNat 102036459466, Int.negSucc 76538477270,
    Int.ofNat 19129847393, Int.ofNat 46241900859, Int.negSucc 72788737164, Int.ofNat 107645194511, Int.negSucc 69541680112, Int.ofNat 34216526676, Int.ofNat 12378988498, Int.negSucc 60858337835,
    Int.ofNat 42854359602, Int.negSucc 38520293871, Int.ofNat 4867899711, Int.ofNat 23684921481, Int.negSucc 4040142337, Int.ofNat 14226125901, Int.negSucc 6855256954, Int.negSucc 6586322470,
    Int.negSucc 3391968175, Int.negSucc 1958447656, Int.ofNat 1869617426, Int.ofNat 869935871, Int.ofNat 822916728, Int.ofNat 216090451, Int.ofNat 88567577, Int.ofNat 13504676,
    Int.ofNat 3357137, Int.ofNat 364725, Int.ofNat 29838, Int.negSucc 193, Int.ofNat 1152, Int.ofNat 1031, Int.negSucc 2976, Int.ofNat 3381,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55238194101, Int.negSucc 94321437331, Int.ofNat 111089097611, Int.negSucc 95679593845, Int.ofNat 111798799117, Int.negSucc 96456733501, Int.ofNat 109208170302, Int.negSucc 92764068022,
    Int.ofNat 97892202145, Int.negSucc 79217883372, Int.ofNat 71688730631, Int.negSucc 50724712613, Int.ofNat 27053923618, Int.negSucc 6360996764, Int.negSucc 31320312422, Int.ofNat 45313809027,
    Int.negSucc 85250593199, Int.ofNat 83493826667, Int.negSucc 105181490866, Int.ofNat 82282824078, Int.negSucc 67815348192, Int.ofNat 32034791058, Int.ofNat 14207477931, Int.negSucc 37796893191,
    Int.ofNat 80123726408, Int.negSucc 68192184712, Int.ofNat 66123229525, Int.negSucc 30307781418, Int.negSucc 11739417624, Int.ofNat 25636195794, Int.negSucc 54435590713, Int.ofNat 30592236770,
    Int.negSucc 16042840547, Int.ofNat 2441749998, Int.ofNat 22644529046, Int.negSucc 5263816906, Int.ofNat 8635416595, Int.negSucc 6620499799, Int.negSucc 5939297715, Int.negSucc 2342254111,
    Int.negSucc 1440575072, Int.ofNat 1784605212, Int.ofNat 806760128, Int.ofNat 754450136, Int.ofNat 200415337, Int.ofNat 83529026, Int.ofNat 12982067, Int.ofNat 3289633,
    Int.ofNat 364725, Int.ofNat 30238, Int.ofNat 103, Int.ofNat 1633, Int.ofNat 477, Int.negSucc 3280, Int.ofNat 3795, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16889993398, Int.ofNat 29491193015, Int.negSucc 30994905108, Int.ofNat 22690097011, Int.negSucc 22390354043, Int.ofNat 8747056016, Int.negSucc 7504238350, Int.negSucc 12329558124,
    Int.ofNat 13455431207, Int.negSucc 38812024643, Int.ofNat 38180821318, Int.negSucc 65516051182, Int.ofNat 60777905202, Int.negSucc 82807669883, Int.ofNat 71586438823, Int.negSucc 78519162050,
    Int.ofNat 60431128054, Int.negSucc 44951816767, Int.ofNat 24446145128, Int.ofNat 10271625502, Int.negSucc 23093708937, Int.ofNat 58489217661, Int.negSucc 53497746364, Int.ofNat 63891791224,
    Int.negSucc 42927206127, Int.ofNat 18800926968, Int.negSucc 1391207880, Int.negSucc 33661091056, Int.ofNat 28360280010, Int.negSucc 37925283026, Int.ofNat 20473855426, Int.negSucc 173023057,
    Int.negSucc 251073265, Int.ofNat 18924588254, Int.negSucc 6237182004, Int.ofNat 4072164049, Int.negSucc 5886738497, Int.negSucc 5075522780, Int.negSucc 1338571724, Int.negSucc 934081201,
    Int.ofNat 1663434495, Int.ofNat 727391974, Int.ofNat 667769837, Int.ofNat 178984831, Int.ofNat 75754583, Int.ofNat 11996446, Int.ofNat 3095180, Int.ofNat 350426,
    Int.ofNat 29838, Int.ofNat 103, Int.ofNat 1804, Int.ofNat 165, Int.negSucc 3477, Int.ofNat 4099, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28782894573, Int.ofNat 44932647074, Int.negSucc 58938302487, Int.ofNat 47729590560, Int.negSucc 62489213322, Int.ofNat 52404423426, Int.negSucc 66430280865, Int.ofNat 56947857391,
    Int.negSucc 67623213601, Int.ofNat 58145395025, Int.negSucc 61831402063, Int.ofNat 51989305040, Int.negSucc 44994487634, Int.ofNat 35210286393, Int.negSucc 16004213018, Int.ofNat 8129439796,
    Int.ofNat 19647360810, Int.negSucc 22344358407, Int.ofNat 48216959883, Int.negSucc 42822055044, Int.ofNat 52728632204, Int.negSucc 40355774242, Int.ofNat 26486054212, Int.negSucc 14817457894,
    Int.negSucc 13815574125, Int.ofNat 14879811782, Int.negSucc 34765266677, Int.ofNat 24787566526, Int.negSucc 19354046141, Int.ofNat 12038912028, Int.ofNat 8484842567, Int.negSucc 2835067571,
    Int.ofNat 13797177126, Int.negSucc 6628111726, Int.ofNat 802728746, Int.negSucc 4763183324, Int.negSucc 4069704001, Int.negSucc 474328484, Int.negSucc 490032480, Int.ofNat 1506471811,
    Int.ofNat 636266396, Int.ofNat 570380019, Int.ofNat 153894482, Int.ofNat 66060306, Int.ofNat 10655809, Int.ofNat 2796356, Int.ofNat 323350, Int.ofNat 28631,
    Int.negSucc 193, Int.ofNat 1633, Int.ofNat 165, Int.negSucc 3545, Int.ofNat 4260, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20631597765, Int.negSucc 40506987321, Int.ofNat 40327153791, Int.negSucc 37675387189, Int.ofNat 37213764999, Int.negSucc 31451832921, Int.ofNat 31114950348, Int.negSucc 21020925197,
    Int.ofNat 21089733623, Int.negSucc 5991759261, Int.ofNat 6784762397, Int.ofNat 12546006624, Int.negSucc 10532924051, Int.ofNat 30923407454, Int.negSucc 27065216633, Int.ofNat 42696188968,
    Int.negSucc 36704103721, Int.ofNat 40756980451, Int.negSucc 33573995341, Int.ofNat 22381903838, Int.negSucc 16804692894, Int.negSucc 5242757462, Int.ofNat 5704714261, Int.negSucc 25472689001,
    Int.ofNat 20179491935, Int.negSucc 23936445837, Int.ofNat 18043234117, Int.negSucc 4551007822, Int.ofNat 5139516459, Int.ofNat 11032762635, Int.negSucc 4811909893, Int.ofNat 8566624120,
    Int.negSucc 6296237387, Int.negSucc 1157741061, Int.negSucc 3439789402, Int.negSucc 3027666525, Int.ofNat 189139192, Int.negSucc 141380953, Int.ofNat 1319870778, Int.ofNat 538771176,
    Int.ofNat 469917460, Int.ofNat 127368373, Int.ofNat 55381614, Int.ofNat 9097102, Int.ofNat 2425913, Int.ofNat 286326, Int.ofNat 26615, Int.negSucc 653,
    Int.ofNat 1152, Int.ofNat 477, Int.negSucc 3477, Int.ofNat 4260, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6690570091, Int.negSucc 3741523357, Int.ofNat 14683300939, Int.negSucc 6235815153, Int.ofNat 18416992152, Int.negSucc 11023248948, Int.ofNat 23970919410, Int.negSucc 17525181135,
    Int.ofNat 30066364985, Int.negSucc 24505549835, Int.ofNat 34564980544, Int.negSucc 29876121806, Int.ofNat 34640915962, Int.negSucc 30918883937, Int.ofNat 27723261174, Int.negSucc 25285368775,
    Int.ofNat 13344933131, Int.negSucc 12769909245, Int.negSucc 4866594778, Int.ofNat 3072877968, Int.negSucc 19095487177, Int.ofNat 15381805383, Int.negSucc 21330147608, Int.ofNat 17908126412,
    Int.negSucc 10487047269, Int.ofNat 10436395520, Int.ofNat 4005609351, Int.negSucc 64037851, Int.ofNat 9587241851, Int.negSucc 5805024881, Int.ofNat 4210202475, Int.negSucc 5324907238,
    Int.negSucc 2004916293, Int.negSucc 2127042174, Int.negSucc 2057157257, Int.ofNat 628367731, Int.ofNat 99375156, Int.ofNat 1114807798, Int.ofNat 440702013, Int.ofNat 373200721,
    Int.ofNat 101442753, Int.ofNat 44627239, Int.ofNat 7463385, Int.ofNat 2020855, Int.ofNat 243073, Int.ofNat 23833, Int.negSucc 1061, Int.ofNat 459,
    Int.ofNat 1031, Int.negSucc 3280, Int.ofNat 4099, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12778365102, Int.ofNat 28507532752, Int.negSucc 25771578812, Int.ofNat 28286490905, Int.negSucc 26219732782, Int.ofNat 27419796008, Int.negSucc 26318783972, Int.ofNat 25130305584,
    Int.negSucc 25155209013, Int.ofNat 20500087919, Int.negSucc 21679269047, Int.ofNat 12911877273, Int.negSucc 15138456797, Int.ofNat 2720661012, Int.negSucc 5738337805, Int.negSucc 8107236782,
    Int.ofNat 4753355971, Int.negSucc 16020135972, Int.ofNat 13074211454, Int.negSucc 17309217064, Int.ofNat 15813964753, Int.negSucc 10882614741, Int.ofNat 11790851287, Int.negSucc 486414307,
    Int.ofNat 3679419549, Int.ofNat 6787986199, Int.negSucc 3361495449, Int.ofNat 6405530047, Int.negSucc 5727351846, Int.ofNat 1205759636, Int.negSucc 3963702057, Int.negSucc 2059224096,
    Int.negSucc 999773375, Int.negSucc 1241643215, Int.ofNat 855408391, Int.ofNat 237939702, Int.ofNat 905287069, Int.ofNat 347546705, Int.ofNat 285524065, Int.ofNat 77726540,
    Int.ofNat 34557597, Int.ofNat 5882849, Int.ofNat 1616414, Int.ofNat 197648, Int.ofNat 20411, Int.negSucc 1210, Int.negSucc 315, Int.ofNat 1706,
    Int.negSucc 2976, Int.ofNat 3795, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4686990757, Int.negSucc 15343348111, Int.ofNat 8715171059, Int.negSucc 14302586608, Int.ofNat 6716611047, Int.negSucc 12093001808, Int.ofNat 3365505591, Int.negSucc 8549031448,
    Int.negSucc 1187604249, Int.negSucc 3649910038, Int.negSucc 6411356944, Int.ofNat 2233320147, Int.negSucc 11219557214, Int.ofNat 8127764180, Int.negSucc 14041487463, Int.ofNat 12484728823,
    Int.negSucc 13361101633, Int.ofNat 13661043465, Int.negSucc 8733838053, Int.ofNat 10859545237, Int.negSucc 1743660904, Int.ofNat 5036656470, Int.ofNat 4187798909, Int.negSucc 1136104623,
    Int.ofNat 5880353872, Int.negSucc 4771980876, Int.ofNat 3211277344, Int.negSucc 4795750645, Int.negSucc 440886798, Int.negSucc 2520987344, Int.negSucc 1666768244, Int.negSucc 161934694,
    Int.negSucc 625248556, Int.ofNat 908709807, Int.ofNat 292768553, Int.ofNat 705323405, Int.ofNat 263785661, Int.ofNat 210288820, Int.ofNat 57273358, Int.ofNat 25708688,
    Int.ofNat 4453770, Int.ofNat 1241291, Int.ofNat 153841, Int.ofNat 16571, Int.negSucc 981, Int.negSucc 1038, Int.ofNat 2363, Int.negSucc 2597,
    Int.ofNat 3381, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r0_e0_M : List (List Int) := bx_LL_4_r0_e0_p0 ++ bx_LL_4_r0_e0_p1 ++ bx_LL_4_r0_e0_p2 ++ bx_LL_4_r0_e0_p3 ++ bx_LL_4_r0_e0_p4 ++ bx_LL_4_r0_e0_p5 ++ bx_LL_4_r0_e0_p6
private def bx_LL_4_r0_e0 : List (List Int) × Nat := (bx_LL_4_r0_e0_M, 85513787158091)
private def bx_LL_4_r0 : List (List (List Int) × Nat) := [bx_LL_4_r0_e0]

private def bx_LL_4_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 3574723605520236341, Int.negSucc 7206058046533708828, Int.ofNat 6764482183635975490, Int.negSucc 4897147276747654957, Int.ofNat 1853721585465489570, Int.ofNat 852311324615827269, Int.negSucc 1873814342257402373, Int.ofNat 1225893076403193324,
    Int.negSucc 4292683240411560, Int.negSucc 770021313863936384, Int.ofNat 848344581712091008, Int.negSucc 554120582165894925, Int.ofNat 251900580705768855, Int.negSucc 82420741059095915, Int.ofNat 19374265899879919, Int.negSucc 3189796800720862,
    Int.ofNat 314482784392571, Int.negSucc 605309388187, Int.ofNat 1823498107316, Int.negSucc 2736231577401, Int.ofNat 1905080871012, Int.negSucc 4226935551096, Int.ofNat 6574059608173, Int.negSucc 4202046913425,
    Int.negSucc 5927492964279, Int.ofNat 10907421216993, Int.negSucc 2155213763208, Int.negSucc 7484852495918, Int.ofNat 5803373106404, Int.ofNat 1477948314846, Int.negSucc 4033978232342, Int.ofNat 1668900475604,
    Int.ofNat 1214641256234, Int.negSucc 2248286715489, Int.ofNat 323145713305, Int.ofNat 1844154003930, Int.negSucc 641441597787, Int.negSucc 1284761897873, Int.ofNat 450532147056, Int.ofNat 816090206966,
    Int.negSucc 209272354148, Int.negSucc 491154829980, Int.ofNat 66292164852, Int.ofNat 291713382674, Int.negSucc 13502504302, Int.negSucc 176211849876, Int.ofNat 7102739390, Int.ofNat 109077411241,
    Int.negSucc 18512453711, Int.negSucc 61986727179, Int.ofNat 27729757706, Int.ofNat 23585900740, Int.negSucc 23455831723, Int.ofNat 1438607241, Int.ofNat 10550907949, Int.negSucc 9901708294,
    Int.negSucc 367397515, Int.ofNat 6359618644, Int.negSucc 1380803986, Int.ofNat 31733207, Int.negSucc 277691606, Int.negSucc 1577746814, Int.ofNat 18902949, Int.negSucc 27349813,
    Int.ofNat 163960155, Int.ofNat 227323741, Int.ofNat 80789499, Int.ofNat 74404852, Int.ofNat 17633785, Int.ofNat 11792734, Int.ofNat 2172902, Int.ofNat 1128778,
    Int.ofNat 166690, Int.ofNat 69803, Int.ofNat 8396, Int.ofNat 2678, Int.ofNat 295, Int.ofNat 28, Int.ofNat 8, Int.negSucc 4
],
  [
    Int.negSucc 7206058046533708828, Int.ofNat 14323829403354120483, Int.negSucc 13015355712075247239, Int.ofNat 8996046971394075334, Int.negSucc 2980730844746929552, Int.negSucc 2093631802361370800, Int.ofNat 3790179444643772429, Int.negSucc 2321906619763997581,
    Int.negSucc 117136330214335515, Int.ofNat 1589276999148020645, Int.negSucc 1686907375533440349, Int.ofNat 1081286019971786498, Int.negSucc 483972313237579389, Int.ofNat 155733060923758370, Int.negSucc 35839524458921700, Int.ofNat 5718888746071591,
    Int.negSucc 523579707891624, Int.negSucc 8870677991345, Int.negSucc 3782814429563, Int.ofNat 5614587092540, Int.negSucc 4083895864785, Int.ofNat 8674948597655, Int.negSucc 13205380157661, Int.ofNat 8067678805247,
    Int.ofNat 12381189580828, Int.negSucc 21884133965036, Int.ofNat 4126211469913, Int.ofNat 15166701649917, Int.negSucc 11616227924111, Int.negSucc 2980132400064, Int.ofNat 7908564853745, Int.negSucc 3372205879995,
    Int.negSucc 2284705092867, Int.ofNat 4404480596136, Int.negSucc 562402019796, Int.negSucc 3478492013177, Int.ofNat 1054173080445, Int.ofNat 2363249405582, Int.negSucc 694243600192, Int.negSucc 1505068763812,
    Int.ofNat 299285434132, Int.ofNat 929047329064, Int.negSucc 83525171556, Int.negSucc 567594382500, Int.ofNat 14764752740, Int.ofNat 347407829066, Int.negSucc 17500883476, Int.negSucc 214166586897,
    Int.ofNat 46444725437, Int.ofNat 120383842406, Int.negSucc 67494762265, Int.negSucc 46041446381, Int.ofNat 59510620363, Int.ofNat 540590009, Int.negSucc 31101379569, Int.ofNat 11641844324,
    Int.ofNat 3725623063, Int.negSucc 4306470287, Int.ofNat 7717253481, Int.negSucc 1152328454, Int.negSucc 3567232467, Int.negSucc 266895067, Int.negSucc 1373866618, Int.ofNat 269256461,
    Int.ofNat 457831042, Int.ofNat 261540884, Int.ofNat 291796170, Int.ofNat 81383917, Int.ofNat 63135234, Int.ofNat 13082006, Int.ofNat 7647634, Int.ofNat 1258055,
    Int.ofNat 584901, Int.ofNat 77546, Int.ofNat 28886, Int.ofNat 3219, Int.ofNat 761, Int.ofNat 100, Int.negSucc 15, Int.ofNat 3
],
  [
    Int.ofNat 6764482183635975490, Int.negSucc 13015355712075247239, Int.ofNat 10865073151291928405, Int.negSucc 6449419597719204019, Int.ofNat 935023477492117607, Int.ofNat 3058804707109794934, Int.negSucc 3785674487415242543, Int.ofNat 1893598184969514084,
    Int.ofNat 480312585883179157, Int.negSucc 1714461632763328862, Int.ofNat 1645890065506558602, Int.negSucc 998883431395802491, Int.ofNat 426671748157535367, Int.negSucc 130369729135218161, Int.ofNat 28033233787067926, Int.negSucc 4025197284706385,
    Int.ofNat 270980604781209, Int.ofNat 29365669074335, Int.ofNat 4451733163736, Int.negSucc 5488309546130, Int.ofNat 3963179817280, Int.negSucc 8888227497092, Int.ofNat 13120516043964, Int.negSucc 7291634273004,
    Int.negSucc 13102978127320, Int.ofNat 21484643309551, Int.negSucc 2885395387380, Int.negSucc 15552758302727, Int.ofNat 10958644996738, Int.ofNat 3629165346171, Int.negSucc 8081025580682, Int.ofNat 3008985791640,
    Int.ofNat 2672303964847, Int.negSucc 4444382428764, Int.ofNat 414439291042, Int.ofNat 3734495867867, Int.negSucc 1120612600608, Int.negSucc 2616778300629, Int.ofNat 799266447550, Int.ofNat 1657655517377,
    Int.negSucc 357691805975, Int.negSucc 991646504002, Int.ofNat 96950003238, Int.ofNat 585712577541, Int.negSucc 6209503795, Int.negSucc 353140713890, Int.ofNat 1997339303, Int.ofNat 219515367353,
    Int.negSucc 30055106813, Int.negSucc 126298750026, Int.ofNat 52131009636, Int.ofNat 49662103100, Int.negSucc 46015855055, Int.ofNat 1167554105, Int.ofNat 21307394682, Int.negSucc 19170198359,
    Int.negSucc 1019586362, Int.ofNat 12789265893, Int.negSucc 2707226217, Int.negSucc 127796058, Int.negSucc 540625989, Int.negSucc 3119536811, Int.ofNat 46453504, Int.negSucc 25625061,
    Int.ofNat 327799755, Int.ofNat 452093100, Int.ofNat 158849347, Int.ofNat 145396854, Int.ofNat 34263131, Int.ofNat 22781301, Int.ofNat 4176891, Int.ofNat 2158082,
    Int.ofNat 316985, Int.ofNat 131990, Int.ofNat 15789, Int.ofNat 4981, Int.ofNat 550, Int.ofNat 47, Int.ofNat 16, Int.negSucc 9
],
  [
    Int.negSucc 4897147276747654957, Int.ofNat 8996046971394075334, Int.negSucc 6449419597719204019, Int.ofNat 2376013855527534803, Int.ofNat 1773381307667569924, Int.negSucc 3981910988324314860, Int.ofNat 3401777270597012146, Int.negSucc 1103053170250162809,
    Int.negSucc 1019151284647546251, Int.ofNat 1848294216842104966, Int.negSucc 1543791735259935075, Int.ofNat 859609962271964092, Int.negSucc 339220029527482001, Int.ofNat 94404058712917226, Int.negSucc 17790305623134304, Int.ofNat 2017254988433362,
    Int.negSucc 16759338669034, Int.negSucc 40227015828695, Int.negSucc 7655478720725, Int.ofNat 5563160424492, Int.negSucc 4423887659881, Int.ofNat 9547075857339, Int.negSucc 13060235319108, Int.ofNat 5787374964265,
    Int.ofNat 14779212712708, Int.negSucc 21066727345841, Int.ofNat 1277180576661, Int.ofNat 16192186122815, Int.negSucc 10246090520618, Int.negSucc 4293213129541, Int.ofNat 7867219550110, Int.negSucc 2678442683510,
    Int.negSucc 2750540606643, Int.ofNat 4267640312875, Int.negSucc 81291531759, Int.negSucc 3566209264128, Int.ofNat 701324515529, Int.ofNat 2467026651429, Int.negSucc 469273399244, Int.negSucc 1564399956300,
    Int.ofNat 166820333063, Int.ofNat 951224978294, Int.negSucc 8412834340, Int.negSucc 572392499106, Int.negSucc 27910396870, Int.ofNat 347772577649, Int.ofNat 7397207012, Int.negSucc 215530520774,
    Int.ofNat 32035803879, Int.ofNat 123738377771, Int.negSucc 60456328140, Int.negSucc 49890343036, Int.ofNat 57645445402, Int.ofNat 3081089999, Int.negSucc 31854629660, Int.ofNat 10829954104,
    Int.ofNat 4867032501, Int.negSucc 4365685721, Int.ofNat 7271837552, Int.negSucc 1078884378, Int.negSucc 3666957159, Int.negSucc 247646559, Int.negSucc 1274063014, Int.ofNat 278188088,
    Int.ofNat 472759735, Int.ofNat 256342410, Int.ofNat 282502344, Int.ofNat 77664925, Int.ofNat 59528894, Int.ofNat 12209941, Int.ofNat 7058400, Int.ofNat 1149326,
    Int.ofNat 528621, Int.ofNat 69294, Int.ofNat 25453, Int.ofNat 2813, Int.ofNat 631, Int.ofNat 86, Int.negSucc 17, Int.ofNat 2
],
  [
    Int.ofNat 1853721585465489570, Int.negSucc 2980730844746929552, Int.ofNat 935023477492117607, Int.ofNat 1773381307667569924, Int.negSucc 3833420155396769640, Int.ofNat 4035842284867460268, Int.negSucc 2346245578378166517, Int.negSucc 1085481563868086,
    Int.ofNat 1587067856042779573, Int.negSucc 1889341782967458469, Int.ofNat 1349284789135516340, Int.negSucc 670363875286951653, Int.ofNat 235370272267773651, Int.negSucc 56193639003445616, Int.ofNat 8236061560392813, Int.negSucc 470488027813331,
    Int.negSucc 114797271017926, Int.ofNat 30972232594625, Int.ofNat 12083429205934, Int.negSucc 4978058325996, Int.ofNat 4560767132207, Int.negSucc 10121991448410, Int.ofNat 12607829558545, Int.negSucc 3660401921028,
    Int.negSucc 16459740916084, Int.ofNat 19864399453225, Int.ofNat 1413710012849, Int.negSucc 16833121757980, Int.ofNat 8763780791129, Int.ofNat 5502956043143, Int.negSucc 7919548536079, Int.ofNat 1981460615180,
    Int.ofNat 3323499245759, Int.negSucc 4201723421957, Int.negSucc 276782730457, Int.ofNat 3801577243349, Int.negSucc 617842940978, Int.negSucc 2711691645070, Int.ofNat 480995925887, Int.ofNat 1706585804478,
    Int.negSucc 169019935881, Int.negSucc 1004468443080, Int.negSucc 11879816575, Int.ofNat 584352282481, Int.ofNat 56529024164, Int.negSucc 350786873631, Int.negSucc 34739819289, Int.ofNat 221088043749,
    Int.negSucc 8850800653, Int.negSucc 131961533619, Int.ofNat 41713286388, Int.ofNat 56609266250, Int.negSucc 42959810841, Int.negSucc 3898487878, Int.ofNat 21737887133, Int.negSucc 17167198605,
    Int.negSucc 1833638496, Int.ofNat 12915834580, Int.negSucc 2537219251, Int.negSucc 684005959, Int.negSucc 499064098, Int.negSucc 3001853493, Int.ofNat 71897116, Int.ofNat 57556974,
    Int.ofNat 326775739, Int.ofNat 443311990, Int.ofNat 150727643, Int.ofNat 135412968, Int.ofNat 31375412, Int.ofNat 20499975, Int.ofNat 3702865, Int.ofNat 1882176,
    Int.ofNat 271984, Int.ofNat 111312, Int.ofNat 13094, Int.ofNat 3988, Int.ofNat 442, Int.ofNat 22, Int.ofNat 13, Int.negSucc 8
],
  [
    Int.ofNat 852311324615827269, Int.negSucc 2093631802361370800, Int.ofNat 3058804707109794934, Int.negSucc 3981910988324314860, Int.ofNat 4035842284867460268, Int.negSucc 2792171326709432362, Int.ofNat 710492092976126577, Int.ofNat 1144554506561806385,
    Int.negSucc 1963279435349341443, Int.ofNat 1742612853772210196, Int.negSucc 1056200572187732348, Int.ofNat 454550137956421296, Int.negSucc 134496617432979989, Int.ofNat 24516609264492352, Int.negSucc 1869405344382222, Int.negSucc 209640699942834,
    Int.ofNat 108605726432954, Int.negSucc 10372733423080, Int.negSucc 15644432258641, Int.ofNat 3979442093181, Int.negSucc 5452674284364, Int.ofNat 11079849652832, Int.negSucc 11885400859583, Int.ofNat 732145316504,
    Int.ofNat 18700012941750, Int.negSucc 18206975197211, Int.negSucc 4368591917369, Int.ofNat 17281085497375, Int.negSucc 7055222263315, Int.negSucc 6594362002259, Int.ofNat 7397686826381, Int.negSucc 1227726840692,
    Int.negSucc 3523438611285, Int.ofNat 3831242497576, Int.ofNat 860273252394, Int.negSucc 3605187573902, Int.negSucc 22372027628, Int.ofNat 2585820042441, Int.negSucc 4191562449, Int.negSucc 1631068249815,
    Int.negSucc 104285091692, Int.ofNat 966555721641, Int.ofNat 142903425236, Int.negSucc 566028886014, Int.negSucc 112923047425, Int.ofNat 339659791564, Int.ofNat 57125460698, Int.negSucc 213327200039,
    Int.ofNat 2615005765, Int.ofNat 127866058346, Int.negSucc 45370664150, Int.negSucc 56531370269, Int.ofNat 52991002776, Int.ofNat 7963935129, Int.negSucc 32837497122, Int.ofNat 9115661331,
    Int.ofNat 7015820585, Int.negSucc 4415059809, Int.ofNat 6333917514, Int.negSucc 940704368, Int.negSucc 3821480328, Int.negSucc 210206479, Int.negSucc 1076681693, Int.ofNat 294370858,
    Int.ofNat 496869423, Int.ofNat 245508681, Int.ofNat 263841797, Int.ofNat 70539419, Int.ofNat 52769306, Int.ofNat 10605735, Int.ofNat 5994525, Int.ofNat 956036,
    Int.ofNat 430239, Int.ofNat 55109, Int.ofNat 19652, Int.ofNat 2138, Int.ofNat 423, Int.ofNat 63, Int.negSucc 18, Int.ofNat 2
],
  [
    Int.negSucc 1873814342257402373, Int.ofNat 3790179444643772429, Int.negSucc 3785674487415242543, Int.ofNat 3401777270597012146, Int.negSucc 2346245578378166517, Int.ofNat 710492092976126577, Int.ofNat 934359282681199105, Int.negSucc 1910922287510630958,
    Int.ofNat 1960854323049281955, Int.negSucc 1385409081211008972, Int.ofNat 705253431227621890, Int.negSucc 251407532216609672, Int.ofNat 56189635312803258, Int.negSucc 5183172815523398, Int.negSucc 594741998334039, Int.ofNat 188848995791727,
    Int.negSucc 52526031480503, Int.negSucc 5571931726432, Int.ofNat 16070144627118, Int.negSucc 2296016753818, Int.ofNat 6335869022120, Int.negSucc 11653593013939, Int.ofNat 10256078573016, Int.ofNat 2988601079262,
    Int.negSucc 20405391023108, Int.ofNat 15250678481401, Int.ofNat 8238337069500, Int.negSucc 17330645896118, Int.ofNat 4500308023337, Int.ofNat 7994836920677, Int.negSucc 7025109342484, Int.ofNat 219988770395,
    Int.ofNat 4113963204863, Int.negSucc 3537524654732, Int.negSucc 1370375388028, Int.ofNat 3675485060488, Int.ofNat 242019227957, Int.negSucc 2709234825451, Int.negSucc 73857796778, Int.ofNat 1693753300729,
    Int.ofNat 155683060551, Int.negSucc 974323501991, Int.negSucc 194330365106, Int.ofNat 554605018218, Int.ofNat 159448192071, Int.negSucc 331892594950, Int.negSucc 94847100985, Int.ofNat 215289059181,
    Int.ofNat 26690163761, Int.negSucc 136858030550, Int.ofNat 23273543526, Int.ofNat 66252566929, Int.negSucc 36758339168, Int.negSucc 11995516171, Int.ofNat 21844528448, Int.negSucc 13544169722,
    Int.negSucc 3041738598, Int.ofNat 12856018521, Int.negSucc 2237705851, Int.negSucc 1544632894, Int.negSucc 438189274, Int.negSucc 2776869998, Int.ofNat 112588837, Int.ofNat 182441983,
    Int.ofNat 322958382, Int.ofNat 425386788, Int.ofNat 137472396, Int.ofNat 119661290, Int.ofNat 26968523, Int.ofNat 17110498, Int.ofNat 3013601, Int.ofNat 1490325,
    Int.ofNat 209419, Int.ofNat 83190, Int.ofNat 9514, Int.ofNat 2706, Int.ofNat 306, Int.negSucc 6, Int.ofNat 9, Int.negSucc 7
],
  [
    Int.ofNat 1225893076403193324, Int.negSucc 2321906619763997581, Int.ofNat 1893598184969514084, Int.negSucc 1103053170250162809, Int.negSucc 1085481563868086, Int.ofNat 1144554506561806385, Int.negSucc 1910922287510630958, Int.ofNat 2024407398305877398,
    Int.negSucc 1569144530624624954, Int.ofNat 905545592557770153, Int.negSucc 375799642791092768, Int.ofNat 100515340184702042, Int.negSucc 11384437732436852, Int.negSucc 1691564879109476, Int.ofNat 432889717609973, Int.ofNat 7245686798580,
    Int.ofNat 35697878613644, Int.ofNat 13837681673726, Int.negSucc 14552460601103, Int.ofNat 905460323182, Int.negSucc 8259947162400, Int.ofNat 12199909524517, Int.negSucc 7892075197801, Int.negSucc 7266498925963,
    Int.ofNat 21765532292285, Int.negSucc 11332480454985, Int.negSucc 11887359081413, Int.ofNat 16450412376005, Int.negSucc 1628333088287, Int.negSucc 8978931112429, Int.ofNat 5842717196325, Int.ofNat 928222684600,
    Int.negSucc 4227972378496, Int.ofNat 2834090026141, Int.ofNat 2133157319786, Int.negSucc 3328777068305, Int.negSucc 1086492008618, Int.ofNat 2534596741133, Int.ofNat 691017089052, Int.negSucc 1595754271764,
    Int.negSucc 504496612100, Int.ofNat 915334244716, Int.ofNat 361321785266, Int.negSucc 516664436175, Int.negSucc 233809085585, Int.ofNat 305753752490, Int.ofNat 128496980802, Int.negSucc 197811804540,
    Int.negSucc 41403380450, Int.ofNat 127447696685, Int.negSucc 20997392453, Int.negSucc 63593944704, Int.ofNat 43962377803, Int.ofNat 14598222029, Int.negSucc 33009569738, Int.ofNat 6400795835,
    Int.ofNat 9844412183, Int.negSucc 4330424783, Int.ofNat 4844194954, Int.negSucc 757702682, Int.negSucc 3944704038, Int.negSucc 156031583, Int.negSucc 790296662, Int.ofNat 314406053,
    Int.ofNat 519645499, Int.ofNat 228386897, Int.ofNat 236048570, Int.ofNat 60643550, Int.ofNat 43720707, Int.ofNat 8522699, Int.ofNat 4655653, Int.ofNat 719063,
    Int.ofNat 312978, Int.ofNat 38678, Int.ofNat 13126, Int.ofNat 1401, Int.ofNat 209, Int.ofNat 40, Int.negSucc 18, Int.ofNat 1
]
]

private def bx_LL_4_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 4292683240411560, Int.negSucc 117136330214335515, Int.ofNat 480312585883179157, Int.negSucc 1019151284647546251, Int.ofNat 1587067856042779573, Int.negSucc 1963279435349341443, Int.ofNat 1960854323049281955, Int.negSucc 1569144530624624954,
    Int.ofNat 981850243019688115, Int.negSucc 457251946229372827, Int.ofNat 141732254566474212, Int.negSucc 19506947179283180, Int.negSucc 3431059307753461, Int.ofNat 1180003503732584, Int.ofNat 254663284619989, Int.ofNat 3492804260107,
    Int.negSucc 49642033722626, Int.negSucc 26263247873682, Int.ofNat 11040947435240, Int.ofNat 22277670966, Int.ofNat 10288926242587, Int.negSucc 11530969025739, Int.ofNat 4062221338772, Int.ofNat 12014829445810,
    Int.negSucc 21591302302406, Int.ofNat 5827868896765, Int.ofNat 15718346677844, Int.negSucc 14670898416419, Int.negSucc 1857027848771, Int.ofNat 9798193885928, Int.negSucc 4713440123177, Int.negSucc 2054037907790,
    Int.ofNat 4530871685825, Int.negSucc 2188194112672, Int.negSucc 2639200966296, Int.ofNat 3031555194807, Int.ofNat 1382119690904, Int.negSucc 2372949320486, Int.negSucc 834711930733, Int.ofNat 1479173918470,
    Int.ofNat 595123550935, Int.negSucc 826500848782, Int.negSucc 432996811921, Int.ofNat 457723248544, Int.ofNat 290287449359, Int.negSucc 275533873512, Int.negSucc 171476642272, Int.ofNat 189984750059,
    Int.ofNat 74123841023, Int.negSucc 133942889407, Int.negSucc 3472286267, Int.ofNat 75168613827, Int.negSucc 26232470569, Int.negSucc 22161622450, Int.ofNat 20781899126, Int.negSucc 8090026568,
    Int.negSucc 4383141175, Int.ofNat 12241956756, Int.negSucc 1806515252, Int.negSucc 2587383622, Int.negSucc 367994312, Int.negSucc 2414888824, Int.ofNat 165702764, Int.ofNat 327991112,
    Int.ofNat 313550037, Int.ofNat 394845580, Int.ofNat 119681435, Int.ofNat 99567334, Int.ofNat 21603141, Int.ofNat 13147377, Int.ofNat 2233237, Int.ofNat 1062174,
    Int.ofNat 143271, Int.ofNat 54437, Int.ofNat 5988, Int.ofNat 1500, Int.ofNat 181, Int.negSucc 26, Int.ofNat 5, Int.negSucc 6
],
  [
    Int.negSucc 770021313863936384, Int.ofNat 1589276999148020645, Int.negSucc 1714461632763328862, Int.ofNat 1848294216842104966, Int.negSucc 1889341782967458469, Int.ofNat 1742612853772210196, Int.negSucc 1385409081211008972, Int.ofNat 905545592557770153,
    Int.negSucc 457251946229372827, Int.ofNat 158774047266024462, Int.negSucc 25603643551021050, Int.negSucc 5057978996554447, Int.ofNat 2406862722906991, Int.ofNat 576572100812646, Int.negSucc 239402110660013, Int.negSucc 155050482984148,
    Int.ofNat 20819852546750, Int.ofNat 42394378689193, Int.negSucc 2870004803482, Int.ofNat 588819821012, Int.negSucc 12881245841083, Int.ofNat 9827831465920, Int.ofNat 670033337307, Int.negSucc 16189463670721,
    Int.ofNat 19703212109270, Int.ofNat 606607218694, Int.negSucc 18194672100854, Int.ofNat 11242893997748, Int.ofNat 5362836140954, Int.negSucc 9766906912266, Int.ofNat 2682122051333, Int.ofNat 3313851538537,
    Int.negSucc 4261511429717, Int.ofNat 1095890595323, Int.ofNat 3361333627428, Int.negSucc 2409618060945, Int.negSucc 2287493012017, Int.ofNat 2055281795914, Int.ofNat 1501990402517, Int.negSucc 1302454685781,
    Int.negSucc 965631565551, Int.ofNat 714725393427, Int.ofNat 605935899043, Int.negSucc 382099922448, Int.negSucc 367128562323, Int.ofNat 223662358422, Int.ofNat 209456741423, Int.negSucc 156007466957,
    Int.negSucc 95391320361, Int.ofNat 114778941209, Int.ofNat 12460448064, Int.negSucc 67164169693, Int.ofNat 28988495299, Int.ofNat 21694730663, Int.negSucc 30924888867, Int.ofNat 2740426336,
    Int.ofNat 12748981229, Int.negSucc 3968793074, Int.ofNat 2798768695, Int.negSucc 562648995, Int.negSucc 3921704732, Int.negSucc 86038524, Int.negSucc 436376671, Int.ofNat 333180309,
    Int.ofNat 528002307, Int.ofNat 204526146, Int.ofNat 200257268, Int.ofNat 48932709, Int.ofNat 33553653, Int.ofNat 6276913, Int.ofNat 3274487, Int.ofNat 483574,
    Int.ofNat 201007, Int.ofNat 23634, Int.ofNat 7404, Int.ofNat 782, Int.ofNat 48, Int.ofNat 22, Int.negSucc 16, Int.ofNat 0
],
  [
    Int.ofNat 848344581712091008, Int.negSucc 1686907375533440349, Int.ofNat 1645890065506558602, Int.negSucc 1543791735259935075, Int.ofNat 1349284789135516340, Int.negSucc 1056200572187732348, Int.ofNat 705253431227621890, Int.negSucc 375799642791092768,
    Int.ofNat 141732254566474212, Int.negSucc 25603643551021050, Int.negSucc 5716569069846806, Int.ofNat 3410739772112490, Int.ofNat 794854015271859, Int.negSucc 652025996429187, Int.negSucc 215665519249378, Int.ofNat 159625982184165,
    Int.ofNat 61420700968628, Int.negSucc 38804937059099, Int.negSucc 9861831998850, Int.negSucc 4719889136318, Int.ofNat 14446481482796, Int.negSucc 5723277949286, Int.negSucc 6581217580762, Int.ofNat 19462595052230,
    Int.negSucc 15292775718875, Int.negSucc 7815369418879, Int.ofNat 19400138255209, Int.negSucc 6818395669149, Int.negSucc 8610178141276, Int.ofNat 8966248133977, Int.negSucc 789212587936, Int.negSucc 4069931499063,
    Int.ofNat 3907070170546, Int.negSucc 109236369814, Int.negSucc 3567129728250, Int.ofNat 1578999773235, Int.ofNat 2498344655119, Int.negSucc 1451183084519, Int.negSucc 1629965307976, Int.ofNat 909722695070,
    Int.ofNat 1048989068757, Int.negSucc 481522624847, Int.negSucc 668030808180, Int.ofNat 254058593839, Int.ofNat 414193370446, Int.negSucc 160216812763, Int.negSucc 245759868977, Int.ofNat 131609589291,
    Int.ofNat 124896292554, Int.negSucc 114133380921, Int.negSucc 36222046230, Int.ofNat 78085328045, Int.negSucc 10853045507, Int.negSucc 32335593346, Int.ofNat 17622848405, Int.negSucc 943393280,
    Int.negSucc 5461408580, Int.ofNat 10670870567, Int.negSucc 1277975654, Int.negSucc 3612540586, Int.negSucc 296502742, Int.negSucc 1900660094, Int.ofNat 226557110, Int.ofNat 465759538,
    Int.ofNat 295458045, Int.ofNat 349465497, Int.ofNat 98464148, Int.ofNat 77174311, Int.ofNat 15957521, Int.ofNat 9197920, Int.ofNat 1488380, Int.ofNat 672577,
    Int.ofNat 85778, Int.ofNat 30568, Int.ofNat 3209, Int.ofNat 618, Int.ofNat 91, Int.negSucc 34, Int.ofNat 3, Int.negSucc 4
],
  [
    Int.negSucc 554120582165894925, Int.ofNat 1081286019971786498, Int.negSucc 998883431395802491, Int.ofNat 859609962271964092, Int.negSucc 670363875286951653, Int.ofNat 454550137956421296, Int.negSucc 251407532216609672, Int.ofNat 100515340184702042,
    Int.negSucc 19506947179283180, Int.negSucc 5057978996554447, Int.ofNat 3410739772112490, Int.ofNat 861496535371611, Int.negSucc 978775417544406, Int.negSucc 200750618049844, Int.ofNat 340349302635238, Int.ofNat 29673663827856,
    Int.negSucc 103199471980290, Int.ofNat 463476943618, Int.ofNat 16066132931396, Int.ofNat 13382669021879, Int.negSucc 13382940247567, Int.negSucc 185358564345, Int.ofNat 12118157428906, Int.negSucc 19977097643813,
    Int.ofNat 8337393579641, Int.ofNat 14483772808328, Int.negSucc 17811220658650, Int.ofNat 868702739791, Int.ofNat 11000208927786, Int.negSucc 7070022238700, Int.negSucc 1663271159679, Int.ofNat 4828781460628,
    Int.negSucc 3023794201827, Int.negSucc 1169018464917, Int.ofNat 3857873669502, Int.negSucc 676625379982, Int.negSucc 3129210472504, Int.ofNat 939522346429, Int.ofNat 2123281397146, Int.negSucc 615543307131,
    Int.negSucc 1313442895530, Int.ofNat 295940057588, Int.ofNat 781074284445, Int.negSucc 130419880907, Int.negSucc 461282063823, Int.ofNat 77006082994, Int.ofNat 272897263609, Int.negSucc 77144453865,
    Int.negSucc 146587772489, Int.ofNat 81897647579, Int.ofNat 50904189857, Int.negSucc 62189855825, Int.ofNat 7753702724, Int.ofNat 27067540835, Int.negSucc 25111518484, Int.negSucc 1456711296,
    Int.ofNat 14822956916, Int.negSucc 3234857473, Int.ofNat 336111599, Int.negSucc 396297654, Int.negSucc 3636391316, Int.negSucc 291007, Int.negSucc 54696085, Int.ofNat 344116966,
    Int.ofNat 509831363, Int.ofNat 174219393, Int.ofNat 159001027, Int.ofNat 36618287, Int.ofNat 23557125, Int.ofNat 4179936, Int.ofNat 2056581, Int.ofNat 286025,
    Int.ofNat 111839, Int.ofNat 12323, Int.ofNat 3356, Int.ofNat 366, Int.negSucc 37, Int.ofNat 11, Int.negSucc 12, Int.ofNat 0
],
  [
    Int.ofNat 251900580705768855, Int.negSucc 483972313237579389, Int.ofNat 426671748157535367, Int.negSucc 339220029527482001, Int.ofNat 235370272267773651, Int.negSucc 134496617432979989, Int.ofNat 56189635312803258, Int.negSucc 11384437732436852,
    Int.negSucc 3431059307753461, Int.ofNat 2406862722906991, Int.ofNat 794854015271859, Int.negSucc 978775417544406, Int.negSucc 178872542031142, Int.ofNat 464156459107435, Int.negSucc 34617869202613, Int.negSucc 165643119200555,
    Int.ofNat 41338697485714, Int.ofNat 38366924942580, Int.negSucc 1966770173246, Int.negSucc 21769352555718, Int.ofNat 6984066310372, Int.ofNat 7634439881247, Int.negSucc 16477087120496, Int.ofNat 17654403646060,
    Int.ofNat 501789905022, Int.negSucc 19320759683727, Int.ofNat 13639916303136, Int.ofNat 4919594162361, Int.negSucc 11728962954255, Int.ofNat 4162859135283, Int.ofNat 3573682101817, Int.negSucc 4552697739825,
    Int.ofNat 1845326446140, Int.ofNat 2184652920628, Int.negSucc 3407826083124, Int.negSucc 616940957109, Int.ofNat 2992167571522, Int.ofNat 110368552404, Int.negSucc 2080115891902, Int.negSucc 59609797735,
    Int.ofNat 1299646994055, Int.ofNat 80421008804, Int.negSucc 779696506358, Int.negSucc 63753495252, Int.ofNat 466049861422, Int.ofNat 19249245053, Int.negSucc 282621953878, Int.ofNat 33432240417,
    Int.ofNat 161343440802, Int.negSucc 69798450598, Int.negSucc 67921296979, Int.ofNat 68778360232, Int.ofNat 8028326862, Int.negSucc 39156676993, Int.ofNat 11812352600, Int.ofNat 7043501800,
    Int.negSucc 5810687294, Int.ofNat 7875163576, Int.negSucc 739628102, Int.negSucc 4353176723, Int.negSucc 223901523, Int.negSucc 1254780626, Int.ofNat 287661751, Int.ofNat 564327823,
    Int.ofNat 266256900, Int.ofNat 290094210, Int.ofNat 75530631, Int.ofNat 54937252, Int.ofNat 10710141, Int.ofNat 5770297, Int.ofNat 876479, Int.ofNat 371279,
    Int.ofNat 43963, Int.ofNat 14221, Int.ofNat 1432, Int.ofNat 120, Int.ofNat 39, Int.negSucc 31, Int.ofNat 1, Int.negSucc 2
],
  [
    Int.negSucc 82420741059095915, Int.ofNat 155733060923758370, Int.negSucc 130369729135218161, Int.ofNat 94404058712917226, Int.negSucc 56193639003445616, Int.ofNat 24516609264492352, Int.negSucc 5183172815523398, Int.negSucc 1691564879109476,
    Int.ofNat 1180003503732584, Int.ofNat 576572100812646, Int.negSucc 652025996429187, Int.negSucc 200750618049844, Int.ofNat 464156459107435, Int.negSucc 67592458515818, Int.negSucc 199478907343039, Int.ofNat 90438917178518,
    Int.ofNat 49808061127061, Int.negSucc 30105088462706, Int.negSucc 24024718734135, Int.ofNat 19035828906270, Int.ofNat 4259335214611, Int.negSucc 13591731953414, Int.ofNat 17583592209713, Int.negSucc 11118553108759,
    Int.negSucc 10150188085252, Int.ofNat 20790073479423, Int.negSucc 6623365037378, Int.negSucc 10406354707938, Int.ofNat 10675893916180, Int.negSucc 737893249980, Int.negSucc 5149493909723, Int.ofNat 4159740561656,
    Int.negSucc 497287704157, Int.negSucc 3079255748286, Int.ofNat 2869075830301, Int.ofNat 1517658158753, Int.negSucc 2886773969333, Int.negSucc 705542560627, Int.ofNat 2069604023417, Int.ofNat 424383734701,
    Int.negSucc 1271433653568, Int.negSucc 312648283996, Int.ofNat 739881569000, Int.ofNat 217230268240, Int.negSucc 438644952831, Int.negSucc 122639734418, Int.ofNat 276597175443, Int.ofNat 36208412861,
    Int.negSucc 172395445243, Int.ofNat 25751181184, Int.ofNat 84162624456, Int.negSucc 44319356098, Int.negSucc 17154382789, Int.ofNat 27924301379, Int.negSucc 14844812086, Int.negSucc 5301738183,
    Int.ofNat 15001170154, Int.negSucc 2167266064, Int.negSucc 2193889841, Int.negSucc 291404113, Int.negSucc 3016712097, Int.ofNat 100344390, Int.ofNat 297389421, Int.ofNat 340039851,
    Int.ofNat 458412561, Int.ofNat 139008390, Int.ofNat 116245217, Int.ofNat 25008647, Int.ofNat 14880604, Int.ofNat 2469734, Int.ofNat 1131035, Int.ofNat 145318,
    Int.ofNat 52329, Int.ofNat 5331, Int.ofNat 1070, Int.ofNat 143, Int.negSucc 61, Int.ofNat 5, Int.negSucc 8, Int.ofNat 0
],
  [
    Int.ofNat 19374265899879919, Int.negSucc 35839524458921700, Int.ofNat 28033233787067926, Int.negSucc 17790305623134304, Int.ofNat 8236061560392813, Int.negSucc 1869405344382222, Int.negSucc 594741998334039, Int.ofNat 432889717609973,
    Int.ofNat 254663284619989, Int.negSucc 239402110660013, Int.negSucc 215665519249378, Int.ofNat 340349302635238, Int.negSucc 34617869202613, Int.negSucc 199478907343039, Int.ofNat 112125551084985, Int.ofNat 50405586806865,
    Int.negSucc 56603307097781, Int.negSucc 18093436127747, Int.ofNat 33523892371015, Int.negSucc 2417105117101, Int.negSucc 14223848248421, Int.ofNat 15882789449643, Int.negSucc 15015663257746, Int.ofNat 1978788696732,
    Int.ofNat 17785629306955, Int.negSucc 17486811698833, Int.negSucc 1958297790544, Int.ofNat 13248866991853, Int.negSucc 7240034420203, Int.negSucc 2931280234949, Int.ofNat 5695990086860, Int.negSucc 2601772556845,
    Int.negSucc 1095515804774, Int.ofNat 3510796131172, Int.negSucc 1650182530432, Int.negSucc 2754828025545, Int.ofNat 2189345089523, Int.ofNat 1851798657965, Int.negSucc 1693562159289, Int.negSucc 1173289023397,
    Int.ofNat 1060111587978, Int.ofNat 718155103765, Int.negSucc 615686478285, Int.negSucc 420052211154, Int.ofNat 365633724272, Int.ofNat 225874748777, Int.negSucc 237730086169, Int.negSucc 90757207857,
    Int.ofNat 158511273890, Int.negSucc 1732023943, Int.negSucc 86139636672, Int.ofNat 42952456424, Int.ofNat 26089241232, Int.negSucc 38590178519, Int.ofNat 3813491224, Int.ofNat 14098006693,
    Int.negSucc 5083041981, Int.ofNat 3953483226, Int.negSucc 319176285, Int.negSucc 4534476542, Int.negSucc 139022681, Int.negSucc 548496696, Int.ofNat 337920477, Int.ofNat 597554820,
    Int.ofNat 225422384, Int.ofNat 221660741, Int.ofNat 53076136, Int.ofNat 35269492, Int.ofNat 6401231, Int.ofNat 3179799, Int.ofNat 444802, Int.ofNat 173770,
    Int.ofNat 18687, Int.ofNat 5093, Int.ofNat 520, Int.negSucc 75, Int.ofNat 15, Int.negSucc 22, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.negSucc 3189796800720862, Int.ofNat 5718888746071591, Int.negSucc 4025197284706385, Int.ofNat 2017254988433362, Int.negSucc 470488027813331, Int.negSucc 209640699942834, Int.ofNat 188848995791727, Int.ofNat 7245686798580,
    Int.ofNat 3492804260107, Int.negSucc 155050482984148, Int.ofNat 159625982184165, Int.ofNat 29673663827856, Int.negSucc 165643119200555, Int.ofNat 90438917178518, Int.ofNat 50405586806865, Int.negSucc 67041350458730,
    Int.negSucc 10128583940724, Int.ofNat 44117311099831, Int.negSucc 11832016836966, Int.negSucc 16146716813314, Int.ofNat 17069261411333, Int.negSucc 14119608626297, Int.ofNat 8735591730587, Int.ofNat 8847451061058,
    Int.negSucc 21505121649332, Int.ofNat 9733474304823, Int.ofNat 9926615796068, Int.negSucc 13145032960354, Int.ofNat 2585820302779, Int.ofNat 5507084098256, Int.negSucc 4995723659941, Int.ofNat 1092608868660,
    Int.ofNat 2176961096850, Int.negSucc 3314568904626, Int.ofNat 289112942240, Int.ofNat 3053469206736, Int.negSucc 1095308036857, Int.negSucc 2174750708827, Int.ofNat 955098035547, Int.ofNat 1412882002951,
    Int.negSucc 609428209061, Int.negSucc 884872013939, Int.ofNat 360479130693, Int.ofNat 536729869073, Int.negSucc 233122738307, Int.negSucc 310352919889, Int.ofNat 180230927771, Int.ofNat 154237754155,
    Int.negSucc 146429766601, Int.negSucc 44149078976, Int.ofNat 96674278959, Int.negSucc 13511428830, Int.negSucc 39108169120, Int.ofNat 22040141000, Int.negSucc 1184912216, Int.negSucc 7566310271,
    Int.ofNat 12465039287, Int.negSucc 997193788, Int.negSucc 4242707716, Int.negSucc 248655800, Int.negSucc 2086650133, Int.ofNat 209806755, Int.ofNat 556175247, Int.ofNat 315040275,
    Int.ofNat 376185731, Int.ofNat 101887659, Int.ofNat 76707679, Int.ofNat 15255682, Int.ofNat 8273902, Int.ofNat 1261183, Int.ofNat 529830, Int.ofNat 61295,
    Int.ofNat 19531, Int.ofNat 1847, Int.ofNat 92, Int.ofNat 49, Int.negSucc 51, Int.ofNat 2, Int.negSucc 4, Int.ofNat 0
]
]

private def bx_LL_4_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 314482784392571, Int.negSucc 523579707891624, Int.ofNat 270980604781209, Int.negSucc 16759338669034, Int.negSucc 114797271017926, Int.ofNat 108605726432954, Int.negSucc 52526031480503, Int.ofNat 35697878613644,
    Int.negSucc 49642033722626, Int.ofNat 20819852546750, Int.ofNat 61420700968628, Int.negSucc 103199471980290, Int.ofNat 41338697485714, Int.ofNat 49808061127061, Int.negSucc 56603307097781, Int.negSucc 10128583940724,
    Int.ofNat 47607938113370, Int.negSucc 19596465153843, Int.negSucc 16696130889940, Int.ofNat 20399693499977, Int.negSucc 12703517108158, Int.ofNat 9930168249111, Int.ofNat 643695619996, Int.negSucc 17743415681477,
    Int.ofNat 18339393834307, Int.ofNat 1372230768407, Int.negSucc 15157436597377, Int.ofNat 9170647273359, Int.ofNat 2752171146909, Int.negSucc 6852768491529, Int.ofNat 3488752472062, Int.ofNat 868881357731,
    Int.negSucc 3161380386002, Int.ofNat 2652683333622, Int.ofNat 1159246048109, Int.negSucc 3348151302301, Int.ofNat 10920124705, Int.ofNat 2683044362994, Int.negSucc 277391352008, Int.negSucc 1775029886708,
    Int.ofNat 198453831644, Int.ofNat 1072999252456, Int.negSucc 107971520066, Int.negSucc 627122630573, Int.ofNat 76855500762, Int.ofNat 363659304137, Int.negSucc 86233127241, Int.negSucc 195010620955,
    Int.ofNat 96515388536, Int.ofNat 72687581841, Int.negSucc 76948341629, Int.ofNat 3016442282, Int.ofNat 36344501760, Int.negSucc 27857181282, Int.negSucc 4410523017, Int.ofNat 17820720740,
    Int.negSucc 3323457208, Int.negSucc 443292301, Int.negSucc 125588874, Int.negSucc 3986326309, Int.negSucc 24407042, Int.ofNat 101378397, Int.ofNat 363380199, Int.ofNat 554700173,
    Int.ofNat 175464740, Int.ofNat 152550421, Int.ofNat 33387050, Int.ofNat 19948497, Int.ofNat 3314209, Int.ofNat 1496305, Int.ofNat 187683, Int.ofNat 65960,
    Int.ofNat 6302, Int.ofNat 1098, Int.ofNat 156, Int.negSucc 104, Int.ofNat 6, Int.negSucc 12, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 605309388187, Int.negSucc 8870677991345, Int.ofNat 29365669074335, Int.negSucc 40227015828695, Int.ofNat 30972232594625, Int.negSucc 10372733423080, Int.negSucc 5571931726432, Int.ofNat 13837681673726,
    Int.negSucc 26263247873682, Int.ofNat 42394378689193, Int.negSucc 38804937059099, Int.ofNat 463476943618, Int.ofNat 38366924942580, Int.negSucc 30105088462706, Int.negSucc 18093436127747, Int.ofNat 44117311099831,
    Int.negSucc 19596465153843, Int.negSucc 16404165609166, Int.ofNat 23720124188652, Int.negSucc 12784515733919, Int.ofNat 8693641210640, Int.negSucc 3950303690560, Int.negSucc 11390651128021, Int.ofNat 21157501992753,
    Int.negSucc 8761357349409, Int.negSucc 11704497171455, Int.ofNat 14725641337577, Int.negSucc 2531932074850, Int.negSucc 6570417277157, Int.ofNat 5913473794893, Int.negSucc 877510407002, Int.negSucc 2339717767759,
    Int.ofNat 3068862084796, Int.negSucc 1219719724450, Int.negSucc 2534809239370, Int.ofNat 2528520213179, Int.ofNat 1585223369940, Int.negSucc 2299425942001, Int.negSucc 921985859064, Int.ofNat 1608100539834,
    Int.ofNat 529783446604, Int.negSucc 1004452638997, Int.negSucc 287186348556, Int.ofNat 605502714032, Int.ofNat 127161601587, Int.negSucc 368339987624, Int.negSucc 14089046173, Int.ofNat 216450014845,
    Int.negSucc 57197032336, Int.negSucc 100790296989, Int.ofNat 74379514301, Int.ofNat 22031423997, Int.negSucc 48607745602, Int.ofNat 9736737293, Int.ofNat 12349280975, Int.negSucc 7250072945,
    Int.ofNat 7246749847, Int.negSucc 99546537, Int.negSucc 5220096408, Int.negSucc 221216659, Int.negSucc 996595544, Int.ofNat 311521441, Int.ofNat 673161512, Int.ofNat 267315714,
    Int.ofNat 275648293, Int.ofNat 66914689, Int.ofNat 44561758, Int.ofNat 8074108, Int.ofNat 3932210, Int.ofNat 536191, Int.ofNat 202894, Int.ofNat 20420,
    Int.ofNat 5117, Int.ofNat 500, Int.negSucc 168, Int.ofNat 17, Int.negSucc 32, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 1823498107316, Int.negSucc 3782814429563, Int.ofNat 4451733163736, Int.negSucc 7655478720725, Int.ofNat 12083429205934, Int.negSucc 15644432258641, Int.ofNat 16070144627118, Int.negSucc 14552460601103,
    Int.ofNat 11040947435240, Int.negSucc 2870004803482, Int.negSucc 9861831998850, Int.ofNat 16066132931396, Int.negSucc 1966770173246, Int.negSucc 24024718734135, Int.ofNat 33523892371015, Int.negSucc 11832016836966,
    Int.negSucc 16696130889940, Int.ofNat 23720124188652, Int.negSucc 13277572674429, Int.ofNat 6954945572282, Int.negSucc 5194436871302, Int.negSucc 6328544596472, Int.ofNat 20045181829829, Int.negSucc 15800024627720,
    Int.negSucc 4937855573673, Int.ofNat 17343389875558, Int.negSucc 9159990188058, Int.negSucc 4237982224806, Int.ofNat 7879738996396, Int.negSucc 3515547222818, Int.negSucc 1188056080107, Int.ofNat 3033021111298,
    Int.negSucc 2566381425494, Int.negSucc 234056439433, Int.ofNat 3033366016925, Int.negSucc 1346992606350, Int.negSucc 2268943337463, Int.ofNat 1531083365883, Int.ofNat 1470712600391, Int.negSucc 1142207368852,
    Int.negSucc 911881269359, Int.ofNat 734255678853, Int.ofNat 543677075207, Int.negSucc 463310650284, Int.negSucc 299401906695, Int.ofNat 310297948316, Int.ofNat 129884917149, Int.negSucc 210602871269,
    Int.negSucc 15840555238, Int.ofNat 118336587817, Int.negSucc 35188956493, Int.negSucc 37979311018, Int.ofNat 32325084953, Int.negSucc 8304927474, Int.negSucc 9758222537, Int.ofNat 16243574755,
    Int.negSucc 1152761691, Int.negSucc 4161474517, Int.negSucc 161250807, Int.negSucc 2769385382, Int.ofNat 126535419, Int.ofNat 566720528, Int.ofNat 351259274, Int.ofNat 447434702,
    Int.ofNat 122233217, Int.ofNat 92112404, Int.ofNat 18231142, Int.ofNat 9639507, Int.ofNat 1429730, Int.ofNat 577488, Int.ofNat 62425, Int.ofNat 18605,
    Int.ofNat 1599, Int.negSucc 132, Int.ofNat 45, Int.negSucc 73, Int.ofNat 2, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2736231577401, Int.ofNat 5614587092540, Int.negSucc 5488309546130, Int.ofNat 5563160424492, Int.negSucc 4978058325996, Int.ofNat 3979442093181, Int.negSucc 2296016753818, Int.ofNat 905460323182,
    Int.ofNat 22277670966, Int.ofNat 588819821012, Int.negSucc 4719889136318, Int.ofNat 13382669021879, Int.negSucc 21769352555718, Int.ofNat 19035828906270, Int.negSucc 2417105117101, Int.negSucc 16146716813314,
    Int.ofNat 20399693499977, Int.negSucc 12784515733919, Int.ofNat 6954945572282, Int.negSucc 5126808130957, Int.negSucc 3261499941239, Int.ofNat 17683655196125, Int.negSucc 19140043880861, Int.ofNat 1605559676968,
    Int.ofNat 16096203528049, Int.negSucc 14744434093812, Int.negSucc 215308578059, Int.ofNat 8827887381453, Int.negSucc 6105994775879, Int.ofNat 285187195683, Int.ofNat 3051630593467, Int.negSucc 3140035710242,
    Int.ofNat 1231130962510, Int.ofNat 1834687971414, Int.negSucc 3124010739503, Int.negSucc 198381740505, Int.ofNat 3024261356057, Int.negSucc 480133864125, Int.negSucc 2188281470255, Int.ofNat 508441830718,
    Int.ofNat 1374191818072, Int.negSucc 365427024309, Int.negSucc 800429061043, Int.ofNat 252585930910, Int.ofNat 443637846469, Int.negSucc 196625258086, Int.negSucc 217919801663, Int.ofNat 160640259462,
    Int.ofNat 66155264821, Int.negSucc 107897872960, Int.ofNat 18105790720, Int.ofNat 45859909214, Int.negSucc 38335843606, Int.negSucc 4555706759, Int.ofNat 20532115051, Int.negSucc 4433740305,
    Int.ofNat 687984009, Int.ofNat 213562163, Int.negSucc 4788068745, Int.negSucc 133417471, Int.ofNat 4236228, Int.ofNat 377833398, Int.ofNat 638530143, Int.ofNat 201879698,
    Int.ofNat 175713897, Int.ofNat 38114115, Int.ofNat 22069150, Int.ofNat 3560295, Int.ofNat 1533440, Int.ofNat 179503, Int.ofNat 59181, Int.ofNat 5000,
    Int.ofNat 433, Int.ofNat 117, Int.negSucc 153, Int.ofNat 7, Int.negSucc 16, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1905080871012, Int.negSucc 4083895864785, Int.ofNat 3963179817280, Int.negSucc 4423887659881, Int.ofNat 4560767132207, Int.negSucc 5452674284364, Int.ofNat 6335869022120, Int.negSucc 8259947162400,
    Int.ofNat 10288926242587, Int.negSucc 12881245841083, Int.ofNat 14446481482796, Int.negSucc 13382940247567, Int.ofNat 6984066310372, Int.ofNat 4259335214611, Int.negSucc 14223848248421, Int.ofNat 17069261411333,
    Int.negSucc 12703517108158, Int.ofNat 8693641210640, Int.negSucc 5194436871302, Int.negSucc 3261499941239, Int.ofNat 16475503289425, Int.negSucc 20694846256130, Int.ofNat 6159553881467, Int.ofNat 13308179753553,
    Int.negSucc 17881600642209, Int.ofNat 4946640674915, Int.ofNat 8065937043866, Int.negSucc 8383279919568, Int.ofNat 2082906727481, Int.ofNat 2484276295029, Int.negSucc 3357363920527, Int.ofNat 1917231014905,
    Int.ofNat 387360760489, Int.negSucc 2741562267864, Int.ofNat 1897238824969, Int.ofNat 1990640816954, Int.negSucc 2417645847151, Int.negSucc 1145627815196, Int.ofNat 1965000447814, Int.ofNat 593356540845,
    Int.negSucc 1326968975498, Int.negSucc 273495460249, Int.ofNat 823254364474, Int.ofNat 86393332105, Int.negSucc 493379465580, Int.ofNat 30973607993, Int.ofNat 277451109180, Int.negSucc 95764014605,
    Int.negSucc 122136899323, Int.ofNat 99705159084, Int.ofNat 23239000733, Int.negSucc 59006586551, Int.ofNat 13903994501, Int.ofNat 12798680346, Int.negSucc 9715308414, Int.ofNat 9388329485,
    Int.ofNat 424001645, Int.negSucc 5986825436, Int.negSucc 274916549, Int.negSucc 1226100729, Int.ofNat 288431528, Int.ofNat 764287485, Int.ofNat 297337979, Int.ofNat 307855199,
    Int.ofNat 73615310, Int.ofNat 47200863, Int.ofNat 8283831, Int.ofNat 3815948, Int.ofNat 485097, Int.ofNat 171532, Int.ofNat 15059, Int.ofNat 2884,
    Int.ofNat 310, Int.negSucc 285, Int.ofNat 17, Int.negSucc 39, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4226935551096, Int.ofNat 8674948597655, Int.negSucc 8888227497092, Int.ofNat 9547075857339, Int.negSucc 10121991448410, Int.ofNat 11079849652832, Int.negSucc 11653593013939, Int.ofNat 12199909524517,
    Int.negSucc 11530969025739, Int.ofNat 9827831465920, Int.negSucc 5723277949286, Int.negSucc 185358564345, Int.ofNat 7634439881247, Int.negSucc 13591731953414, Int.ofNat 15882789449643, Int.negSucc 14119608626297,
    Int.ofNat 9930168249111, Int.negSucc 3950303690560, Int.negSucc 6328544596472, Int.ofNat 17683655196125, Int.negSucc 20694846256130, Int.ofNat 7858941474260, Int.ofNat 11771797946123, Int.negSucc 19299792082750,
    Int.ofNat 9128254295851, Int.ofNat 6013596055047, Int.negSucc 10469093650739, Int.ofNat 4396013073019, Int.ofNat 1656545377404, Int.negSucc 3466723596046, Int.ofNat 2673600406717, Int.negSucc 724084303134,
    Int.negSucc 1680614839221, Int.ofNat 2749765586251, Int.negSucc 340361866080, Int.negSucc 2664030124575, Int.ofNat 1281889893751, Int.ofNat 1888864133152, Int.negSucc 1273026546023, Int.negSucc 1179747617133,
    Int.ofNat 940765817524, Int.ofNat 683462409823, Int.negSucc 629053445636, Int.negSucc 359801897021, Int.ofNat 418447062782, Int.ofNat 145966108474, Int.negSucc 273023115837, Int.negSucc 9397190964,
    Int.ofNat 147600753858, Int.negSucc 48560770896, Int.negSucc 45378907533, Int.ofNat 42199122456, Int.negSucc 10718433260, Int.negSucc 13468651256, Int.ofNat 19269022140, Int.negSucc 746718465,
    Int.negSucc 4803142748, Int.negSucc 31672291, Int.negSucc 3146439536, Int.ofNat 57547978, Int.ofNat 667698966, Int.ofNat 380753546, Int.ofNat 491293922, Int.ofNat 130856628,
    Int.ofNat 94259417, Int.ofNat 18012121, Int.ofNat 8922206, Int.ofNat 1232315, Int.ofNat 461553, Int.ofNat 43260, Int.ofNat 10996, Int.ofNat 845,
    Int.negSucc 447, Int.ofNat 36, Int.negSucc 87, Int.ofNat 3, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6574059608173, Int.negSucc 13205380157661, Int.ofNat 13120516043964, Int.negSucc 13060235319108, Int.ofNat 12607829558545, Int.negSucc 11885400859583, Int.ofNat 10256078573016, Int.negSucc 7892075197801,
    Int.ofNat 4062221338772, Int.ofNat 670033337307, Int.negSucc 6581217580762, Int.ofNat 12118157428906, Int.negSucc 16477087120496, Int.ofNat 17583592209713, Int.negSucc 15015663257746, Int.ofNat 8735591730587,
    Int.ofNat 643695619996, Int.negSucc 11390651128021, Int.ofNat 20045181829829, Int.negSucc 19140043880861, Int.ofNat 6159553881467, Int.ofNat 11771797946123, Int.negSucc 19764691786587, Int.ofNat 10894509464173,
    Int.ofNat 4267613978363, Int.negSucc 11515131600220, Int.ofNat 6759427712228, Int.ofNat 1047772657877, Int.negSucc 3814145774318, Int.ofNat 3220764419704, Int.negSucc 1437516415488, Int.negSucc 1032398667827,
    Int.ofNat 2667074750398, Int.negSucc 1888674012229, Int.negSucc 1446576172893, Int.ofNat 2963991872853, Int.ofNat 238209136522, Int.negSucc 2595715524257, Int.ofNat 269188691076, Int.ofNat 1785398582755,
    Int.negSucc 348783711345, Int.negSucc 1077549229185, Int.ofNat 301622211051, Int.ofNat 597963347844, Int.negSucc 251990190230, Int.negSucc 291712475362, Int.ofNat 206524385523, Int.ofNat 92174310152,
    Int.negSucc 139270965543, Int.ofNat 16999589915, Int.ofNat 61358155941, Int.negSucc 44734626556, Int.negSucc 8577221805, Int.ofNat 24680502298, Int.negSucc 4767890107, Int.ofNat 197139255,
    Int.ofNat 692143960, Int.negSucc 5376461095, Int.negSucc 242612658, Int.ofNat 131473991, Int.ofNat 401553477, Int.ofNat 703557879, Int.ofNat 212695474, Int.ofNat 175510364,
    Int.ofNat 36588206, Int.ofNat 19630379, Int.ofNat 2944802, Int.ofNat 1164101, Int.ofNat 117889, Int.ofNat 34406, Int.ofNat 2335, Int.negSucc 500,
    Int.ofNat 74, Int.negSucc 181, Int.ofNat 7, Int.negSucc 16, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4202046913425, Int.ofNat 8067678805247, Int.negSucc 7291634273004, Int.ofNat 5787374964265, Int.negSucc 3660401921028, Int.ofNat 732145316504, Int.ofNat 2988601079262, Int.negSucc 7266498925963,
    Int.ofNat 12014829445810, Int.negSucc 16189463670721, Int.ofNat 19462595052230, Int.negSucc 19977097643813, Int.ofNat 17654403646060, Int.negSucc 11118553108759, Int.ofNat 1978788696732, Int.ofNat 8847451061058,
    Int.negSucc 17743415681477, Int.ofNat 21157501992753, Int.negSucc 15800024627720, Int.ofNat 1605559676968, Int.ofNat 13308179753553, Int.negSucc 19299792082750, Int.ofNat 10894509464173, Int.ofNat 3687630822855,
    Int.negSucc 11413916679843, Int.ofNat 8206392140848, Int.ofNat 161056106112, Int.negSucc 4219491249352, Int.ofNat 3363896047411, Int.negSucc 1663763392796, Int.negSucc 445385857472, Int.ofNat 2188851362979,
    Int.negSucc 2269304138497, Int.ofNat 7331637389, Int.ofNat 2799598412503, Int.negSucc 1605022215799, Int.negSucc 2115709071149, Int.ofNat 1907284408833, Int.ofNat 1263407936984, Int.negSucc 1528347433884,
    Int.negSucc 633855479043, Int.ofNat 1032460709646, Int.ofNat 248595999474, Int.negSucc 643045451165, Int.negSucc 26390848820, Int.ofNat 370128789954, Int.negSucc 89425087982, Int.negSucc 171258844655,
    Int.ofNat 113145673750, Int.ofNat 41517610178, Int.negSucc 72541962781, Int.ofNat 12030920290, Int.ofNat 18649505870, Int.negSucc 11887419230, Int.ofNat 9294318678, Int.ofNat 1437295162,
    Int.negSucc 6992771457, Int.negSucc 392455547, Int.negSucc 1057222779, Int.ofNat 297745521, Int.ofNat 877463059, Int.ofNat 312640824, Int.ofNat 303922223, Int.ofNat 69358852,
    Int.ofNat 40675672, Int.ofNat 6625123, Int.ofNat 2766780, Int.ofNat 304075, Int.ofNat 96064, Int.ofNat 6417, Int.ofNat 25, Int.ofNat 145,
    Int.negSucc 349, Int.ofNat 16, Int.negSucc 38, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def bx_LL_4_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 5927492964279, Int.ofNat 12381189580828, Int.negSucc 13102978127320, Int.ofNat 14779212712708, Int.negSucc 16459740916084, Int.ofNat 18700012941750, Int.negSucc 20405391023108, Int.ofNat 21765532292285,
    Int.negSucc 21591302302406, Int.ofNat 19703212109270, Int.negSucc 15292775718875, Int.ofNat 8337393579641, Int.ofNat 501789905022, Int.negSucc 10150188085252, Int.ofNat 17785629306955, Int.negSucc 21505121649332,
    Int.ofNat 18339393834307, Int.negSucc 8761357349409, Int.negSucc 4937855573673, Int.ofNat 16096203528049, Int.negSucc 17881600642209, Int.ofNat 9128254295851, Int.ofNat 4267613978363, Int.negSucc 11413916679843,
    Int.ofNat 8598093574773, Int.negSucc 866156637140, Int.negSucc 4232699902179, Int.ofNat 3776117793058, Int.negSucc 1714797892148, Int.ofNat 199609805486, Int.ofNat 1516154897272, Int.negSucc 2385628360201,
    Int.ofNat 1099107447631, Int.ofNat 1644197462710, Int.negSucc 2537286132403, Int.negSucc 266067330689, Int.ofNat 2482182813371, Int.negSucc 495183330012, Int.negSucc 1810272687410, Int.ofNat 666499645098,
    Int.ofNat 1123680971184, Int.negSucc 582515472944, Int.negSucc 615916877012, Int.ofNat 450877359221, Int.ofNat 277623617628, Int.negSucc 323929975378, Int.negSucc 64169431781, Int.ofNat 191304682915,
    Int.negSucc 37315580935, Int.negSucc 70159912946, Int.ofNat 47794278593, Int.negSucc 3609062262, Int.negSucc 19156487363, Int.ofNat 20620704082, Int.ofNat 907451208, Int.negSucc 6613825710,
    Int.negSucc 59360795, Int.negSucc 2981415137, Int.ofNat 31087765, Int.ofNat 885673555, Int.ofNat 407263343, Int.ofNat 487304777, Int.ofNat 122445711, Int.ofNat 79404480,
    Int.ofNat 14043272, Int.ofNat 6216463, Int.ofNat 742012, Int.ofNat 247288, Int.ofNat 17210, Int.ofNat 2393, Int.ofNat 274, Int.negSucc 621,
    Int.ofNat 33, Int.negSucc 83, Int.ofNat 2, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10907421216993, Int.negSucc 21884133965036, Int.ofNat 21484643309551, Int.negSucc 21066727345841, Int.ofNat 19864399453225, Int.negSucc 18206975197211, Int.ofNat 15250678481401, Int.negSucc 11332480454985,
    Int.ofNat 5827868896765, Int.ofNat 606607218694, Int.negSucc 7815369418879, Int.ofNat 14483772808328, Int.negSucc 19320759683727, Int.ofNat 20790073479423, Int.negSucc 17486811698833, Int.ofNat 9733474304823,
    Int.ofNat 1372230768407, Int.negSucc 11704497171455, Int.ofNat 17343389875558, Int.negSucc 14744434093812, Int.ofNat 4946640674915, Int.ofNat 6013596055047, Int.negSucc 11515131600220, Int.ofNat 8206392140848,
    Int.negSucc 866156637140, Int.negSucc 4111169597026, Int.ofNat 4446232503219, Int.negSucc 1981356129324, Int.ofNat 298317772349, Int.ofNat 1010128570861, Int.negSucc 2513576390022, Int.ofNat 1865975918095,
    Int.ofNat 753065228686, Int.negSucc 2637318238999, Int.ofNat 1451176205397, Int.ofNat 1836899347017, Int.negSucc 2268453070697, Int.negSucc 877011051133, Int.ofNat 1997102447580, Int.ofNat 277162509866,
    Int.negSucc 1383264549868, Int.ofNat 14159530213, Int.ofNat 839106189283, Int.negSucc 144325175087, Int.negSucc 449013031330, Int.ofNat 187839163602, Int.ofNat 179392994605, Int.negSucc 157546239968,
    Int.negSucc 17586624180, Int.ofNat 83204071988, Int.negSucc 40597554453, Int.negSucc 19475322512, Int.ofNat 29832474952, Int.negSucc 2801862141, Int.negSucc 2809916784, Int.ofNat 1015413560,
    Int.negSucc 5436024068, Int.negSucc 354371943, Int.ofNat 542951852, Int.ofNat 450766095, Int.ofNat 718115547, Int.ofNat 200581428, Int.ofNat 146025334, Int.ofNat 28062685,
    Int.ofNat 13230166, Int.ofNat 1713888, Int.ofNat 596171, Int.ofNat 44444, Int.ofNat 9630, Int.ofNat 526, Int.negSucc 1008, Int.ofNat 63,
    Int.negSucc 170, Int.ofNat 6, Int.negSucc 12, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2155213763208, Int.ofNat 4126211469913, Int.negSucc 2885395387380, Int.ofNat 1277180576661, Int.ofNat 1413710012849, Int.negSucc 4368591917369, Int.ofNat 8238337069500, Int.negSucc 11887359081413,
    Int.ofNat 15718346677844, Int.negSucc 18194672100854, Int.ofNat 19400138255209, Int.negSucc 17811220658650, Int.ofNat 13639916303136, Int.negSucc 6623365037378, Int.negSucc 1958297790544, Int.ofNat 9926615796068,
    Int.negSucc 15157436597377, Int.ofNat 14725641337577, Int.negSucc 9159990188058, Int.negSucc 215308578059, Int.ofNat 8065937043866, Int.negSucc 10469093650739, Int.ofNat 6759427712228, Int.ofNat 161056106112,
    Int.negSucc 4232699902179, Int.ofNat 4446232503219, Int.negSucc 2184802337081, Int.negSucc 64543994783, Int.ofNat 956170590160, Int.negSucc 2224436886214, Int.ofNat 2229361019967, Int.ofNat 248760041982,
    Int.negSucc 2419091112599, Int.ofNat 2173069414764, Int.ofNat 752579739668, Int.negSucc 2922945385043, Int.ofNat 597522814655, Int.ofNat 2386948776932, Int.negSucc 1050947976226, Int.negSucc 1500402276343,
    Int.ofNat 959304108901, Int.ofNat 772588636294, Int.negSucc 710253011120, Int.negSucc 298029164390, Int.ofNat 466353355520, Int.ofNat 25184483474, Int.negSucc 251878890243, Int.ofNat 86528289944,
    Int.ofNat 88075206541, Int.negSucc 81900183494, Int.negSucc 3545418656, Int.ofNat 30915461956, Int.negSucc 11140400646, Int.ofNat 5223349489, Int.ofNat 2674708477, Int.negSucc 7807510839,
    Int.negSucc 670872180, Int.negSucc 359057277, Int.ofNat 378130023, Int.ofNat 959895460, Int.ofNat 303019732, Int.ofNat 252841575, Int.ofNat 52881702, Int.ofNat 26707985,
    Int.ofNat 3750773, Int.ofNat 1357234, Int.ofNat 109647, Int.ofNat 28430, Int.ofNat 1064, Int.negSucc 1460, Int.ofNat 109, Int.negSucc 326,
    Int.ofNat 13, Int.negSucc 29, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7484852495918, Int.ofNat 15166701649917, Int.negSucc 15552758302727, Int.ofNat 16192186122815, Int.negSucc 16833121757980, Int.ofNat 17281085497375, Int.negSucc 17330645896118, Int.ofNat 16450412376005,
    Int.negSucc 14670898416419, Int.ofNat 11242893997748, Int.negSucc 6818395669149, Int.ofNat 868702739791, Int.ofNat 4919594162361, Int.negSucc 10406354707938, Int.ofNat 13248866991853, Int.negSucc 13145032960354,
    Int.ofNat 9170647273359, Int.negSucc 2531932074850, Int.negSucc 4237982224806, Int.ofNat 8827887381453, Int.negSucc 8383279919568, Int.ofNat 4396013073019, Int.ofNat 1047772657877, Int.negSucc 4219491249352,
    Int.ofNat 3776117793058, Int.negSucc 1981356129324, Int.negSucc 64543994783, Int.ofNat 1043284467279, Int.negSucc 1707297055406, Int.ofNat 2151609645860, Int.negSucc 370139052251, Int.negSucc 2032725870508,
    Int.ofNat 2316566594071, Int.negSucc 138426052364, Int.negSucc 2445776288573, Int.ofNat 1721714202722, Int.ofNat 1566470490729, Int.negSucc 2035395931212, Int.negSucc 662664062555, Int.ofNat 1617330566618,
    Int.ofNat 94179543346, Int.negSucc 1044584009312, Int.ofNat 176342788858, Int.ofNat 567111232648, Int.negSucc 258023148500, Int.negSucc 227139467283, Int.ofNat 214065580870, Int.ofNat 30513473146,
    Int.negSucc 108818713959, Int.ofNat 34589046372, Int.ofNat 18066581180, Int.negSucc 23347274114, Int.ofNat 16986418719, Int.ofNat 3975361202, Int.negSucc 9084034721, Int.negSucc 566133659,
    Int.negSucc 1977813486, Int.ofNat 124120289, Int.ofNat 1134206527, Int.ofNat 417666644, Int.ofNat 411725530, Int.ofNat 93965218, Int.ofNat 51195119, Int.ofNat 7786429,
    Int.ofNat 2931423, Int.ofNat 257438, Int.ofNat 72702, Int.ofNat 2308, Int.negSucc 1798, Int.ofNat 166, Int.negSucc 587, Int.ofNat 28,
    Int.negSucc 63, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5803373106404, Int.negSucc 11616227924111, Int.ofNat 10958644996738, Int.negSucc 10246090520618, Int.ofNat 8763780791129, Int.negSucc 7055222263315, Int.ofNat 4500308023337, Int.negSucc 1628333088287,
    Int.negSucc 1857027848771, Int.ofNat 5362836140954, Int.negSucc 8610178141276, Int.ofNat 11000208927786, Int.negSucc 11728962954255, Int.ofNat 10675893916180, Int.negSucc 7240034420203, Int.ofNat 2585820302779,
    Int.ofNat 2752171146909, Int.negSucc 6570417277157, Int.ofNat 7879738996396, Int.negSucc 6105994775879, Int.ofNat 2082906727481, Int.ofNat 1656545377404, Int.negSucc 3814145774318, Int.ofNat 3363896047411,
    Int.negSucc 1714797892148, Int.ofNat 298317772349, Int.ofNat 956170590160, Int.negSucc 1707297055406, Int.ofNat 2024912726650, Int.negSucc 979496676379, Int.negSucc 1536540944765, Int.ofNat 2588793992005,
    Int.negSucc 820775641040, Int.negSucc 1723392943762, Int.ofNat 2229749942237, Int.ofNat 172216416133, Int.negSucc 2220309785796, Int.ofNat 760283021833, Int.ofNat 1544410324863, Int.negSucc 976433626103,
    Int.negSucc 837488229851, Int.ofNat 826696139437, Int.ofNat 325836787283, Int.negSucc 570770566918, Int.negSucc 21027755801, Int.ofNat 308437721097, Int.negSucc 100647816513, Int.negSucc 98958432617,
    Int.ofNat 90367716481, Int.negSucc 11983796376, Int.negSucc 34831031720, Int.ofNat 30343611241, Int.ofNat 3046352306, Int.negSucc 8057824904, Int.ofNat 403961046, Int.negSucc 4319002233,
    Int.negSucc 338071169, Int.ofNat 1115057466, Int.ofNat 514780912, Int.ofNat 629268563, Int.ofNat 157354090, Int.ofNat 93262540, Int.ofNat 15352229, Int.ofNat 6023544,
    Int.ofNat 574480, Int.ofNat 169766, Int.ofNat 5276, Int.negSucc 1592, Int.ofNat 213, Int.negSucc 986, Int.ofNat 56, Int.negSucc 127,
    Int.ofNat 3, Int.negSucc 7, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1477948314846, Int.negSucc 2980132400064, Int.ofNat 3629165346171, Int.negSucc 4293213129541, Int.ofNat 5502956043143, Int.negSucc 6594362002259, Int.ofNat 7994836920677, Int.negSucc 8978931112429,
    Int.ofNat 9798193885928, Int.negSucc 9766906912266, Int.ofNat 8966248133977, Int.negSucc 7070022238700, Int.ofNat 4162859135283, Int.negSucc 737893249980, Int.negSucc 2931280234949, Int.ofNat 5507084098256,
    Int.negSucc 6852768491529, Int.ofNat 5913473794893, Int.negSucc 3515547222818, Int.ofNat 285187195683, Int.ofNat 2484276295029, Int.negSucc 3466723596046, Int.ofNat 3220764419704, Int.negSucc 1663763392796,
    Int.ofNat 199609805486, Int.ofNat 1010128570861, Int.negSucc 2224436886214, Int.ofNat 2151609645860, Int.negSucc 979496676379, Int.negSucc 1287035278264, Int.ofNat 2960265571574, Int.negSucc 1386228176821,
    Int.negSucc 1456596974726, Int.ofNat 2449898684961, Int.negSucc 884686227482, Int.negSucc 1838333579703, Int.ofNat 2023855628496, Int.ofNat 813581449827, Int.negSucc 1942350013667, Int.negSucc 92750447023,
    Int.ofNat 1356370379225, Int.negSucc 250118143952, Int.negSucc 755301682045, Int.ofNat 341245948779, Int.ofNat 301473034782, Int.negSucc 276680838392, Int.negSucc 33914686608, Int.ofNat 144309960888,
    Int.negSucc 58083509485, Int.negSucc 36953095456, Int.ofNat 41769929446, Int.negSucc 2551847590, Int.negSucc 3691277666, Int.ofNat 2579380914, Int.negSucc 7145385928, Int.negSucc 943895515,
    Int.ofNat 739216363, Int.ofNat 543065172, Int.ofNat 899687747, Int.ofNat 248040356, Int.ofNat 161589386, Int.ofNat 28784036, Int.ofNat 11796862, Int.ofNat 1218541,
    Int.ofNat 370395, Int.ofNat 12242, Int.ofNat 5, Int.ofNat 192, Int.negSucc 1549, Int.ofNat 102, Int.negSucc 243, Int.ofNat 8,
    Int.negSucc 16, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4033978232342, Int.ofNat 7908564853745, Int.negSucc 8081025580682, Int.ofNat 7867219550110, Int.negSucc 7919548536079, Int.ofNat 7397686826381, Int.negSucc 7025109342484, Int.ofNat 5842717196325,
    Int.negSucc 4713440123177, Int.ofNat 2682122051333, Int.negSucc 789212587936, Int.negSucc 1663271159679, Int.ofNat 3573682101817, Int.negSucc 5149493909723, Int.ofNat 5695990086860, Int.negSucc 4995723659941,
    Int.ofNat 3488752472062, Int.negSucc 877510407002, Int.negSucc 1188056080107, Int.ofNat 3051630593467, Int.negSucc 3357363920527, Int.ofNat 2673600406717, Int.negSucc 1437516415488, Int.negSucc 445385857472,
    Int.ofNat 1516154897272, Int.negSucc 2513576390022, Int.ofNat 2229361019967, Int.negSucc 370139052251, Int.negSucc 1536540944765, Int.ofNat 2960265571574, Int.negSucc 1632427413370, Int.negSucc 1543109680340,
    Int.ofNat 2655714327451, Int.negSucc 1220804711336, Int.negSucc 1427859930565, Int.ofNat 2582151096800, Int.negSucc 84044900895, Int.negSucc 2348364643646, Int.ofNat 852735982530, Int.ofNat 1476461025021,
    Int.negSucc 951579810124, Int.negSucc 666925562436, Int.ofNat 734159613216, Int.ofNat 141937963034, Int.negSucc 428297683710, Int.ofNat 92298967312, Int.ofNat 164759426511, Int.negSucc 113871110563,
    Int.negSucc 19145380060, Int.ofNat 47113136868, Int.negSucc 14878307957, Int.ofNat 4493120922, Int.ofNat 5907998972, Int.negSucc 9947808670, Int.negSucc 1488168887, Int.negSucc 161666479,
    Int.ofNat 431962043, Int.ofNat 1196700802, Int.ofNat 367268504, Int.ofNat 266474454, Int.ofNat 51380202, Int.ofNat 22049701, Int.ofNat 2458691, Int.ofNat 763742,
    Int.ofNat 27876, Int.ofNat 4515, Int.negSucc 18, Int.negSucc 2265, Int.ofNat 175, Int.negSucc 438, Int.ofNat 16, Int.negSucc 34,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1668900475604, Int.negSucc 3372205879995, Int.ofNat 3008985791640, Int.negSucc 2678442683510, Int.ofNat 1981460615180, Int.negSucc 1227726840692, Int.ofNat 219988770395, Int.ofNat 928222684600,
    Int.negSucc 2054037907790, Int.ofNat 3313851538537, Int.negSucc 4069931499063, Int.ofNat 4828781460628, Int.negSucc 4552697739825, Int.ofNat 4159740561656, Int.negSucc 2601772556845, Int.ofNat 1092608868660,
    Int.ofNat 868881357731, Int.negSucc 2339717767759, Int.ofNat 3033021111298, Int.negSucc 3140035710242, Int.ofNat 1917231014905, Int.negSucc 724084303134, Int.negSucc 1032398667827, Int.ofNat 2188851362979,
    Int.negSucc 2385628360201, Int.ofNat 1865975918095, Int.ofNat 248760041982, Int.negSucc 2032725870508, Int.ofNat 2588793992005, Int.negSucc 1386228176821, Int.negSucc 1543109680340, Int.ofNat 2763586411070,
    Int.negSucc 1154436066284, Int.negSucc 1262441549598, Int.ofNat 2470863014991, Int.negSucc 686492125701, Int.negSucc 2084907488543, Int.ofNat 1573133517470, Int.ofNat 1077249198438, Int.negSucc 1480685672142,
    Int.negSucc 251169561368, Int.ofNat 983349726785, Int.negSucc 177542020994, Int.negSucc 469770770007, Int.ofNat 267628264971, Int.ofNat 118690568422, Int.negSucc 168373433048, Int.ofNat 26923914140,
    Int.ofNat 42531645159, Int.negSucc 34340602332, Int.ofNat 16197919878, Int.ofNat 9675391780, Int.negSucc 12022583201, Int.negSucc 1607129195, Int.negSucc 1708640266, Int.ofNat 103448629,
    Int.ofNat 1466913121, Int.ofNat 509015941, Int.ofNat 418536188, Int.ofNat 87419185, Int.ofNat 39377010, Int.ofNat 4724277, Int.ofNat 1497205, Int.ofNat 61010,
    Int.ofNat 14507, Int.negSucc 632, Int.negSucc 3076, Int.ofNat 279, Int.negSucc 743, Int.ofNat 33, Int.negSucc 70, Int.ofNat 1,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 1214641256234, Int.negSucc 2284705092867, Int.ofNat 2672303964847, Int.negSucc 2750540606643, Int.ofNat 3323499245759, Int.negSucc 3523438611285, Int.ofNat 4113963204863, Int.negSucc 4227972378496,
    Int.ofNat 4530871685825, Int.negSucc 4261511429717, Int.ofNat 3907070170546, Int.negSucc 3023794201827, Int.ofNat 1845326446140, Int.negSucc 497287704157, Int.negSucc 1095515804774, Int.ofNat 2176961096850,
    Int.negSucc 3161380386002, Int.ofNat 3068862084796, Int.negSucc 2566381425494, Int.ofNat 1231130962510, Int.ofNat 387360760489, Int.negSucc 1680614839221, Int.ofNat 2667074750398, Int.negSucc 2269304138497,
    Int.ofNat 1099107447631, Int.ofNat 753065228686, Int.negSucc 2419091112599, Int.ofNat 2316566594071, Int.negSucc 820775641040, Int.negSucc 1456596974726, Int.ofNat 2655714327451, Int.negSucc 1154436066284,
    Int.negSucc 1244500259447, Int.ofNat 2184779274105, Int.negSucc 902729573482, Int.negSucc 1452959920615, Int.ofNat 1861743847390, Int.ofNat 301009877879, Int.negSucc 1638537566890, Int.ofNat 420538421072,
    Int.ofNat 958047624044, Int.negSucc 611255958739, Int.negSucc 338381705844, Int.ofNat 462874680824, Int.negSucc 13699922544, Int.negSucc 208057757990, Int.ofNat 102916681234, Int.ofNat 25236494212,
    Int.negSucc 58712046948, Int.ofNat 30453024956, Int.ofNat 12411608392, Int.negSucc 12660518204, Int.negSucc 818119301, Int.negSucc 3915125067, Int.negSucc 506170506, Int.ofNat 1628190885,
    Int.ofNat 656472520, Int.ofNat 626530890, Int.ofNat 141932307, Int.ofNat 67255225, Int.ofNat 8654499, Int.ofNat 2799308, Int.ofNat 127057, Int.ofNat 34160,
    Int.negSucc 1981, Int.negSucc 3871, Int.ofNat 409, Int.negSucc 1185, Int.ofNat 63, Int.negSucc 135, Int.ofNat 2, Int.negSucc 4,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2248286715489, Int.ofNat 4404480596136, Int.negSucc 4444382428764, Int.ofNat 4267640312875, Int.negSucc 4201723421957, Int.ofNat 3831242497576, Int.negSucc 3537524654732, Int.ofNat 2834090026141,
    Int.negSucc 2188194112672, Int.ofNat 1095890595323, Int.negSucc 109236369814, Int.negSucc 1169018464917, Int.ofNat 2184652920628, Int.negSucc 3079255748286, Int.ofNat 3510796131172, Int.negSucc 3314568904626,
    Int.ofNat 2652683333622, Int.negSucc 1219719724450, Int.negSucc 234056439433, Int.ofNat 1834687971414, Int.negSucc 2741562267864, Int.ofNat 2749765586251, Int.negSucc 1888674012229, Int.ofNat 7331637389,
    Int.ofNat 1644197462710, Int.negSucc 2637318238999, Int.ofNat 2173069414764, Int.negSucc 138426052364, Int.negSucc 1723392943762, Int.ofNat 2449898684961, Int.negSucc 1220804711336, Int.negSucc 1262441549598,
    Int.ofNat 2184779274105, Int.negSucc 931027551087, Int.negSucc 952891521216, Int.ofNat 1841026430525, Int.negSucc 525823223214, Int.negSucc 1454136894881, Int.ofNat 1177904813758, Int.ofNat 649845766573,
    Int.negSucc 1076605065217, Int.negSucc 28497555078, Int.ofNat 640843228197, Int.negSucc 228147117318, Int.negSucc 220322599620, Int.ofNat 201617931109, Int.negSucc 6081779341, Int.negSucc 83121177389,
    Int.ofNat 46009332322, Int.ofNat 12107499114, Int.negSucc 11394747744, Int.ofNat 1374386168, Int.negSucc 6640802809, Int.negSucc 1418782753, Int.ofNat 1576287705, Int.ofNat 779895481,
    Int.ofNat 894535981, Int.ofNat 220151260, Int.ofNat 109970303, Int.ofNat 15132916, Int.ofNat 5000521, Int.ofNat 250865, Int.ofNat 70032, Int.negSucc 4533,
    Int.negSucc 4508, Int.ofNat 545, Int.negSucc 1774, Int.ofNat 114, Int.negSucc 249, Int.ofNat 5, Int.negSucc 10, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 323145713305, Int.negSucc 562402019796, Int.ofNat 414439291042, Int.negSucc 81291531759, Int.negSucc 276782730457, Int.ofNat 860273252394, Int.negSucc 1370375388028, Int.ofNat 2133157319786,
    Int.negSucc 2639200966296, Int.ofNat 3361333627428, Int.negSucc 3567129728250, Int.ofNat 3857873669502, Int.negSucc 3407826083124, Int.ofNat 2869075830301, Int.negSucc 1650182530432, Int.ofNat 289112942240,
    Int.ofNat 1159246048109, Int.negSucc 2534809239370, Int.ofNat 3033366016925, Int.negSucc 3124010739503, Int.ofNat 1897238824969, Int.negSucc 340361866080, Int.negSucc 1446576172893, Int.ofNat 2799598412503,
    Int.negSucc 2537286132403, Int.ofNat 1451176205397, Int.ofNat 752579739668, Int.negSucc 2445776288573, Int.ofNat 2229749942237, Int.negSucc 884686227482, Int.negSucc 1427859930565, Int.ofNat 2470863014991,
    Int.negSucc 902729573482, Int.negSucc 952891521216, Int.ofNat 1787793408671, Int.negSucc 1050295525356, Int.negSucc 1158822534232, Int.ofNat 1820551100044, Int.ofNat 188605270688, Int.negSucc 1487123784215,
    Int.ofNat 398414383681, Int.ofNat 771080472545, Int.negSucc 495249219032, Int.negSucc 198020024245, Int.ofNat 308623863776, Int.negSucc 50947823119, Int.negSucc 101352679210, Int.ofNat 61811104530,
    Int.ofNat 6757668147, Int.negSucc 8206865701, Int.ofNat 5327753848, Int.negSucc 9584436187, Int.negSucc 2590707271, Int.ofNat 1201176573, Int.ofNat 837466192, Int.ofNat 1219139851,
    Int.ofNat 326623247, Int.ofNat 172308656, Int.ofNat 25283939, Int.ofNat 8543313, Int.ofNat 469371, Int.ofNat 131994, Int.negSucc 8879, Int.negSucc 4884,
    Int.ofNat 637, Int.negSucc 2483, Int.ofNat 194, Int.negSucc 434, Int.ofNat 10, Int.negSucc 21, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1844154003930, Int.negSucc 3478492013177, Int.ofNat 3734495867867, Int.negSucc 3566209264128, Int.ofNat 3801577243349, Int.negSucc 3605187573902, Int.ofNat 3675485060488, Int.negSucc 3328777068305,
    Int.ofNat 3031555194807, Int.negSucc 2409618060945, Int.ofNat 1578999773235, Int.negSucc 676625379982, Int.negSucc 616940957109, Int.ofNat 1517658158753, Int.negSucc 2754828025545, Int.ofNat 3053469206736,
    Int.negSucc 3348151302301, Int.ofNat 2528520213179, Int.negSucc 1346992606350, Int.negSucc 198381740505, Int.ofNat 1990640816954, Int.negSucc 2664030124575, Int.ofNat 2963991872853, Int.negSucc 1605022215799,
    Int.negSucc 266067330689, Int.ofNat 1836899347017, Int.negSucc 2922945385043, Int.ofNat 1721714202722, Int.ofNat 172216416133, Int.negSucc 1838333579703, Int.ofNat 2582151096800, Int.negSucc 686492125701,
    Int.negSucc 1452959920615, Int.ofNat 1841026430525, Int.negSucc 1050295525356, Int.negSucc 1021400485438, Int.ofNat 2185531922998, Int.negSucc 215959993062, Int.negSucc 1781593766894, Int.ofNat 832756275336,
    Int.ofNat 842868553029, Int.negSucc 769584445134, Int.negSucc 143666697776, Int.ofNat 407473459786, Int.negSucc 106675898750, Int.negSucc 108142123591, Int.ofNat 77261775877, Int.negSucc 4913692066,
    Int.negSucc 3586729924, Int.ofNat 11115313682, Int.negSucc 12331495675, Int.negSucc 3904587911, Int.ofNat 411328611, Int.ofNat 780422864, Int.ofNat 1587597917, Int.ofNat 464101660,
    Int.ofNat 258959899, Int.ofNat 40405006, Int.ofNat 13969930, Int.ofNat 832995, Int.ofNat 234107, Int.negSucc 15701, Int.negSucc 5030, Int.ofNat 602,
    Int.negSucc 3232, Int.ofNat 313, Int.negSucc 718, Int.ofNat 21, Int.negSucc 42, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 641441597787, Int.ofNat 1054173080445, Int.negSucc 1120612600608, Int.ofNat 701324515529, Int.negSucc 617842940978, Int.negSucc 22372027628, Int.ofNat 242019227957, Int.negSucc 1086492008618,
    Int.ofNat 1382119690904, Int.negSucc 2287493012017, Int.ofNat 2498344655119, Int.negSucc 3129210472504, Int.ofNat 2992167571522, Int.negSucc 2886773969333, Int.ofNat 2189345089523, Int.negSucc 1095308036857,
    Int.ofNat 10920124705, Int.ofNat 1585223369940, Int.negSucc 2268943337463, Int.ofNat 3024261356057, Int.negSucc 2417645847151, Int.ofNat 1281889893751, Int.ofNat 238209136522, Int.negSucc 2115709071149,
    Int.ofNat 2482182813371, Int.negSucc 2268453070697, Int.ofNat 597522814655, Int.ofNat 1566470490729, Int.negSucc 2220309785796, Int.ofNat 2023855628496, Int.negSucc 84044900895, Int.negSucc 2084907488543,
    Int.ofNat 1861743847390, Int.negSucc 525823223214, Int.negSucc 1158822534232, Int.ofNat 2185531922998, Int.negSucc 375755388866, Int.negSucc 1932135363367, Int.ofNat 1154528149476, Int.ofNat 868162913152,
    Int.negSucc 1003633746731, Int.negSucc 71083765947, Int.ofNat 485632368401, Int.negSucc 167911234340, Int.negSucc 101524895728, Int.ofNat 92114812702, Int.negSucc 22809307397, Int.ofNat 1604770422,
    Int.ofNat 18445484839, Int.negSucc 14453126951, Int.negSucc 5186177267, Int.negSucc 839360696, Int.ofNat 562665366, Int.ofNat 1977958190, Int.ofNat 632443189, Int.ofNat 373642930,
    Int.ofNat 61812838, Int.ofNat 21876219, Int.ofNat 1404277, Int.ofNat 394943, Int.negSucc 25702, Int.negSucc 5215, Int.ofNat 323, Int.negSucc 3885,
    Int.ofNat 478, Int.negSucc 1129, Int.ofNat 39, Int.negSucc 81, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1284761897873, Int.ofNat 2363249405582, Int.negSucc 2616778300629, Int.ofNat 2467026651429, Int.negSucc 2711691645070, Int.ofNat 2585820042441, Int.negSucc 2709234825451, Int.ofNat 2534596741133,
    Int.negSucc 2372949320486, Int.ofNat 2055281795914, Int.negSucc 1451183084519, Int.ofNat 939522346429, Int.ofNat 110368552404, Int.negSucc 705542560627, Int.ofNat 1851798657965, Int.negSucc 2174750708827,
    Int.ofNat 2683044362994, Int.negSucc 2299425942001, Int.ofNat 1531083365883, Int.negSucc 480133864125, Int.negSucc 1145627815196, Int.ofNat 1888864133152, Int.negSucc 2595715524257, Int.ofNat 1907284408833,
    Int.negSucc 495183330012, Int.negSucc 877011051133, Int.ofNat 2386948776932, Int.negSucc 2035395931212, Int.ofNat 760283021833, Int.ofNat 813581449827, Int.negSucc 2348364643646, Int.ofNat 1573133517470,
    Int.ofNat 301009877879, Int.negSucc 1454136894881, Int.ofNat 1820551100044, Int.negSucc 215959993062, Int.negSucc 1932135363367, Int.ofNat 1272964530731, Int.ofNat 871320389808, Int.negSucc 1159393167316,
    Int.negSucc 2453458160, Int.ofNat 538063851079, Int.negSucc 226661670684, Int.negSucc 84100063671, Int.ofNat 106072685193, Int.negSucc 45169652926, Int.ofNat 6427829744, Int.ofNat 26685723264,
    Int.negSucc 15630152954, Int.negSucc 6246723783, Int.negSucc 2529583971, Int.ofNat 153418653, Int.ofNat 2361780148, Int.ofNat 827819122, Int.ofNat 518054410, Int.ofNat 90598158,
    Int.ofNat 32824155, Int.ofNat 2252231, Int.ofNat 636725, Int.negSucc 39534, Int.negSucc 5987, Int.negSucc 341, Int.negSucc 4258, Int.ofNat 691,
    Int.negSucc 1682, Int.ofNat 69, Int.negSucc 146, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 450532147056, Int.negSucc 694243600192, Int.ofNat 799266447550, Int.negSucc 469273399244, Int.ofNat 480995925887, Int.negSucc 4191562449, Int.negSucc 73857796778, Int.ofNat 691017089052,
    Int.negSucc 834711930733, Int.ofNat 1501990402517, Int.negSucc 1629965307976, Int.ofNat 2123281397146, Int.negSucc 2080115891902, Int.ofNat 2069604023417, Int.negSucc 1693562159289, Int.ofNat 955098035547,
    Int.negSucc 277391352008, Int.negSucc 921985859064, Int.ofNat 1470712600391, Int.negSucc 2188281470255, Int.ofNat 1965000447814, Int.negSucc 1273026546023, Int.ofNat 269188691076, Int.ofNat 1263407936984,
    Int.negSucc 1810272687410, Int.ofNat 1997102447580, Int.negSucc 1050947976226, Int.negSucc 662664062555, Int.ofNat 1544410324863, Int.negSucc 1942350013667, Int.ofNat 852735982530, Int.ofNat 1077249198438,
    Int.negSucc 1638537566890, Int.ofNat 1177904813758, Int.ofNat 188605270688, Int.negSucc 1781593766894, Int.ofNat 1154528149476, Int.ofNat 871320389808, Int.negSucc 1213820135464, Int.ofNat 39197980464,
    Int.ofNat 566513995285, Int.negSucc 273418006518, Int.negSucc 62464413640, Int.ofNat 118395071880, Int.negSucc 68787959420, Int.ofNat 10184598222, Int.ofNat 34987408233, Int.negSucc 15760024469,
    Int.negSucc 6939943093, Int.negSucc 4560860576, Int.negSucc 450071863, Int.ofNat 2709276018, Int.ofNat 1042527237, Int.ofNat 690828901, Int.ofNat 127310306, Int.ofNat 47215304,
    Int.ofNat 3441422, Int.ofNat 982623, Int.negSucc 57710, Int.negSucc 8113, Int.negSucc 1533, Int.negSucc 4166, Int.ofNat 940, Int.negSucc 2372,
    Int.ofNat 119, Int.negSucc 255, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 816090206966, Int.negSucc 1505068763812, Int.ofNat 1657655517377, Int.negSucc 1564399956300, Int.ofNat 1706585804478, Int.negSucc 1631068249815, Int.ofNat 1693753300729, Int.negSucc 1595754271764,
    Int.ofNat 1479173918470, Int.negSucc 1302454685781, Int.ofNat 909722695070, Int.negSucc 615543307131, Int.negSucc 59609797735, Int.ofNat 424383734701, Int.negSucc 1173289023397, Int.ofNat 1412882002951,
    Int.negSucc 1775029886708, Int.ofNat 1608100539834, Int.negSucc 1142207368852, Int.ofNat 508441830718, Int.ofNat 593356540845, Int.negSucc 1179747617133, Int.ofNat 1785398582755, Int.negSucc 1528347433884,
    Int.ofNat 666499645098, Int.ofNat 277162509866, Int.negSucc 1500402276343, Int.ofNat 1617330566618, Int.negSucc 976433626103, Int.negSucc 92750447023, Int.ofNat 1476461025021, Int.negSucc 1480685672142,
    Int.ofNat 420538421072, Int.ofNat 649845766573, Int.negSucc 1487123784215, Int.ofNat 832756275336, Int.ofNat 868162913152, Int.negSucc 1159393167316, Int.ofNat 39197980464, Int.ofNat 575291370337,
    Int.negSucc 299438645793, Int.negSucc 44891747437, Int.ofNat 127835876437, Int.negSucc 89688313430, Int.ofNat 12618185216, Int.ofNat 42462879759, Int.negSucc 15004684652, Int.negSucc 7212986319,
    Int.negSucc 6764148206, Int.negSucc 1213762422, Int.ofNat 2995719840, Int.ofNat 1265551317, Int.ofNat 886761101, Int.ofNat 171625850, Int.ofNat 65141138, Int.ofNat 5016020,
    Int.ofNat 1451979, Int.negSucc 80524, Int.negSucc 12378, Int.negSucc 3352, Int.negSucc 3488, Int.ofNat 1199, Int.negSucc 3158, Int.ofNat 196,
    Int.negSucc 425, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 209272354148, Int.ofNat 299285434132, Int.negSucc 357691805975, Int.ofNat 166820333063, Int.negSucc 169019935881, Int.negSucc 104285091692, Int.ofNat 155683060551, Int.negSucc 504496612100,
    Int.ofNat 595123550935, Int.negSucc 965631565551, Int.ofNat 1048989068757, Int.negSucc 1313442895530, Int.ofNat 1299646994055, Int.negSucc 1271433653568, Int.ofNat 1060111587978, Int.negSucc 609428209061,
    Int.ofNat 198453831644, Int.ofNat 529783446604, Int.negSucc 911881269359, Int.ofNat 1374191818072, Int.negSucc 1326968975498, Int.ofNat 940765817524, Int.negSucc 348783711345, Int.negSucc 633855479043,
    Int.ofNat 1123680971184, Int.negSucc 1383264549868, Int.ofNat 959304108901, Int.ofNat 94179543346, Int.negSucc 837488229851, Int.ofNat 1356370379225, Int.negSucc 951579810124, Int.negSucc 251169561368,
    Int.ofNat 958047624044, Int.negSucc 1076605065217, Int.ofNat 398414383681, Int.ofNat 842868553029, Int.negSucc 1003633746731, Int.negSucc 2453458160, Int.ofNat 566513995285, Int.negSucc 299438645793,
    Int.negSucc 38164544544, Int.ofNat 133013856092, Int.negSucc 104061224920, Int.ofNat 13895305423, Int.ofNat 48346052724, Int.negSucc 13755222330, Int.negSucc 7129086919, Int.negSucc 8922132524,
    Int.negSucc 2065573676, Int.ofNat 3207197664, Int.ofNat 1483792853, Int.ofNat 1096542865, Int.ofNat 222083137, Int.ofNat 86240626, Int.ofNat 6980984, Int.ofNat 2053900,
    Int.negSucc 107956, Int.negSucc 19305, Int.negSucc 5819, Int.negSucc 2236, Int.ofNat 1425, Int.negSucc 3955, Int.ofNat 309, Int.negSucc 680,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 491154829980, Int.ofNat 929047329064, Int.negSucc 991646504002, Int.ofNat 951224978294, Int.negSucc 1004468443080, Int.ofNat 966555721641, Int.negSucc 974323501991, Int.ofNat 915334244716,
    Int.negSucc 826500848782, Int.ofNat 714725393427, Int.negSucc 481522624847, Int.ofNat 295940057588, Int.ofNat 80421008804, Int.negSucc 312648283996, Int.ofNat 718155103765, Int.negSucc 884872013939,
    Int.ofNat 1072999252456, Int.negSucc 1004452638997, Int.ofNat 734255678853, Int.negSucc 365427024309, Int.negSucc 273495460249, Int.ofNat 683462409823, Int.negSucc 1077549229185, Int.ofNat 1032460709646,
    Int.negSucc 582515472944, Int.ofNat 14159530213, Int.ofNat 772588636294, Int.negSucc 1044584009312, Int.ofNat 826696139437, Int.negSucc 250118143952, Int.negSucc 666925562436, Int.ofNat 983349726785,
    Int.negSucc 611255958739, Int.negSucc 28497555078, Int.ofNat 771080472545, Int.negSucc 769584445134, Int.negSucc 71083765947, Int.ofNat 538063851079, Int.negSucc 273418006518, Int.negSucc 44891747437,
    Int.ofNat 133013856092, Int.negSucc 109181191705, Int.ofNat 14389637705, Int.ofNat 52085898332, Int.negSucc 12518658196, Int.negSucc 6848355480, Int.negSucc 10801997864, Int.negSucc 2903613346,
    Int.ofNat 3343626951, Int.ofNat 1683679643, Int.ofNat 1307196000, Int.ofNat 275975070, Int.ofNat 109605533, Int.ofNat 9284603, Int.ofNat 2780601, Int.negSucc 139573,
    Int.negSucc 28882, Int.negSucc 8849, Int.negSucc 606, Int.ofNat 1559, Int.negSucc 4634, Int.ofNat 467, Int.negSucc 1045, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 66292164852, Int.negSucc 83525171556, Int.ofNat 96950003238, Int.negSucc 8412834340, Int.negSucc 11879816575, Int.ofNat 142903425236, Int.negSucc 194330365106, Int.ofNat 361321785266,
    Int.negSucc 432996811921, Int.ofNat 605935899043, Int.negSucc 668030808180, Int.ofNat 781074284445, Int.negSucc 779696506358, Int.ofNat 739881569000, Int.negSucc 615686478285, Int.ofNat 360479130693,
    Int.negSucc 107971520066, Int.negSucc 287186348556, Int.ofNat 543677075207, Int.negSucc 800429061043, Int.ofNat 823254364474, Int.negSucc 629053445636, Int.ofNat 301622211051, Int.ofNat 248595999474,
    Int.negSucc 615916877012, Int.ofNat 839106189283, Int.negSucc 710253011120, Int.ofNat 176342788858, Int.ofNat 325836787283, Int.negSucc 755301682045, Int.ofNat 734159613216, Int.negSucc 177542020994,
    Int.negSucc 338381705844, Int.ofNat 640843228197, Int.negSucc 495249219032, Int.negSucc 143666697776, Int.ofNat 485632368401, Int.negSucc 226661670684, Int.negSucc 62464413640, Int.ofNat 127835876437,
    Int.negSucc 104061224920, Int.ofNat 14389637705, Int.ofNat 53366172497, Int.negSucc 11761441832, Int.negSucc 6569956509, Int.negSucc 12191154028, Int.negSucc 3613121104, Int.ofNat 3417667846,
    Int.ofNat 1852739085, Int.ofNat 1503245236, Int.ofNat 329475103, Int.ofNat 133774058, Int.ofNat 11807962, Int.ofNat 3602471, Int.negSucc 174408, Int.negSucc 40441,
    Int.negSucc 12247, Int.ofNat 1032, Int.ofNat 1538, Int.negSucc 5035, Int.ofNat 679, Int.negSucc 1543, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 291713382674, Int.negSucc 567594382500, Int.ofNat 585712577541, Int.negSucc 572392499106, Int.ofNat 584352282481, Int.negSucc 566028886014, Int.ofNat 554605018218, Int.negSucc 516664436175,
    Int.ofNat 457723248544, Int.negSucc 382099922448, Int.ofNat 254058593839, Int.negSucc 130419880907, Int.negSucc 63753495252, Int.ofNat 217230268240, Int.negSucc 420052211154, Int.ofNat 536729869073,
    Int.negSucc 627122630573, Int.ofNat 605502714032, Int.negSucc 463310650284, Int.ofNat 252585930910, Int.ofNat 86393332105, Int.negSucc 359801897021, Int.ofNat 597963347844, Int.negSucc 643045451165,
    Int.ofNat 450877359221, Int.negSucc 144325175087, Int.negSucc 298029164390, Int.ofNat 567111232648, Int.negSucc 570770566918, Int.ofNat 341245948779, Int.ofNat 141937963034, Int.negSucc 469770770007,
    Int.ofNat 462874680824, Int.negSucc 228147117318, Int.negSucc 198020024245, Int.ofNat 407473459786, Int.negSucc 167911234340, Int.negSucc 84100063671, Int.ofNat 118395071880, Int.negSucc 89688313430,
    Int.ofNat 13895305423, Int.ofNat 52085898332, Int.negSucc 11761441832, Int.negSucc 6456367209, Int.negSucc 12928838020, Int.negSucc 4088642435, Int.ofNat 3449535151, Int.ofNat 1980772355,
    Int.ofNat 1668507167, Int.ofNat 378024801, Int.ofNat 156840211, Int.ofNat 14366835, Int.ofNat 4466944, Int.negSucc 210860, Int.negSucc 52775, Int.negSucc 15741,
    Int.ofNat 2223, Int.ofNat 1308, Int.negSucc 5001, Int.ofNat 947, Int.negSucc 2190, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13502504302, Int.ofNat 14764752740, Int.negSucc 6209503795, Int.negSucc 27910396870, Int.ofNat 56529024164, Int.negSucc 112923047425, Int.ofNat 159448192071, Int.negSucc 233809085585,
    Int.ofNat 290287449359, Int.negSucc 367128562323, Int.ofNat 414193370446, Int.negSucc 461282063823, Int.ofNat 466049861422, Int.negSucc 438644952831, Int.ofNat 365633724272, Int.negSucc 233122738307,
    Int.ofNat 76855500762, Int.ofNat 127161601587, Int.negSucc 299401906695, Int.ofNat 443637846469, Int.negSucc 493379465580, Int.ofNat 418447062782, Int.negSucc 251990190230, Int.negSucc 26390848820,
    Int.ofNat 277623617628, Int.negSucc 449013031330, Int.ofNat 466353355520, Int.negSucc 258023148500, Int.negSucc 21027755801, Int.ofNat 301473034782, Int.negSucc 428297683710, Int.ofNat 267628264971,
    Int.negSucc 13699922544, Int.negSucc 220322599620, Int.ofNat 308623863776, Int.negSucc 106675898750, Int.negSucc 101524895728, Int.ofNat 106072685193, Int.negSucc 68787959420, Int.ofNat 12618185216,
    Int.ofNat 48346052724, Int.negSucc 12518658196, Int.negSucc 6569956509, Int.negSucc 12928838020, Int.negSucc 4256043662, Int.ofNat 3459291446, Int.ofNat 2060462287, Int.ofNat 1788216712,
    Int.ofNat 416944401, Int.ofNat 176680356, Int.ofNat 16729253, Int.ofNat 5302480, Int.negSucc 246671, Int.negSucc 64470, Int.negSucc 19035, Int.ofNat 2557,
    Int.ofNat 844, Int.negSucc 4417, Int.ofNat 1270, Int.negSucc 2986, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 176211849876, Int.ofNat 347407829066, Int.negSucc 353140713890, Int.ofNat 347772577649, Int.negSucc 350786873631, Int.ofNat 339659791564, Int.negSucc 331892594950, Int.ofNat 305753752490,
    Int.negSucc 275533873512, Int.ofNat 223662358422, Int.negSucc 160216812763, Int.ofNat 77006082994, Int.ofNat 19249245053, Int.negSucc 122639734418, Int.ofNat 225874748777, Int.negSucc 310352919889,
    Int.ofNat 363659304137, Int.negSucc 368339987624, Int.ofNat 310297948316, Int.negSucc 196625258086, Int.ofNat 30973607993, Int.ofNat 145966108474, Int.negSucc 291712475362, Int.ofNat 370128789954,
    Int.negSucc 323929975378, Int.ofNat 187839163602, Int.ofNat 25184483474, Int.negSucc 227139467283, Int.ofNat 308437721097, Int.negSucc 276680838392, Int.ofNat 92298967312, Int.ofNat 118690568422,
    Int.negSucc 208057757990, Int.ofNat 201617931109, Int.negSucc 50947823119, Int.negSucc 108142123591, Int.ofNat 92114812702, Int.negSucc 45169652926, Int.ofNat 10184598222, Int.ofNat 42462879759,
    Int.negSucc 13755222330, Int.negSucc 6848355480, Int.negSucc 12191154028, Int.negSucc 4088642435, Int.ofNat 3459291446, Int.ofNat 2087496714, Int.ofNat 1851115840, Int.ofNat 442159866,
    Int.ofNat 191265508, Int.ofNat 18647933, Int.ofNat 6027680, Int.negSucc 279059, Int.negSucc 74322, Int.negSucc 21879, Int.ofNat 1840, Int.ofNat 163,
    Int.negSucc 3257, Int.ofNat 1637, Int.negSucc 3916, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7102739390, Int.negSucc 17500883476, Int.ofNat 1997339303, Int.ofNat 7397207012, Int.negSucc 34739819289, Int.ofNat 57125460698, Int.negSucc 94847100985, Int.ofNat 128496980802,
    Int.negSucc 171476642272, Int.ofNat 209456741423, Int.negSucc 245759868977, Int.ofNat 272897263609, Int.negSucc 282621953878, Int.ofNat 276597175443, Int.negSucc 237730086169, Int.ofNat 180230927771,
    Int.negSucc 86233127241, Int.negSucc 14089046173, Int.ofNat 129884917149, Int.negSucc 217919801663, Int.ofNat 277451109180, Int.negSucc 273023115837, Int.ofNat 206524385523, Int.negSucc 89425087982,
    Int.negSucc 64169431781, Int.ofNat 179392994605, Int.negSucc 251878890243, Int.ofNat 214065580870, Int.negSucc 100647816513, Int.negSucc 33914686608, Int.ofNat 164759426511, Int.negSucc 168373433048,
    Int.ofNat 102916681234, Int.negSucc 6081779341, Int.negSucc 101352679210, Int.ofNat 77261775877, Int.negSucc 22809307397, Int.ofNat 6427829744, Int.ofNat 34987408233, Int.negSucc 15004684652,
    Int.negSucc 7129086919, Int.negSucc 10801997864, Int.negSucc 3613121104, Int.ofNat 3449535151, Int.ofNat 2060462287, Int.ofNat 1851115840, Int.ofNat 450893631, Int.ofNat 198998309,
    Int.ofNat 19901964, Int.ofNat 6563984, Int.negSucc 305040, Int.negSucc 81639, Int.negSucc 24111, Int.ofNat 195, Int.negSucc 666, Int.negSucc 1612,
    Int.ofNat 2029, Int.negSucc 4937, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 109077411241, Int.negSucc 214166586897, Int.ofNat 219515367353, Int.negSucc 215530520774, Int.ofNat 221088043749, Int.negSucc 213327200039, Int.ofNat 215289059181, Int.negSucc 197811804540,
    Int.ofNat 189984750059, Int.negSucc 156007466957, Int.ofNat 131609589291, Int.negSucc 77144453865, Int.ofNat 33432240417, Int.ofNat 36208412861, Int.negSucc 90757207857, Int.ofNat 154237754155,
    Int.negSucc 195010620955, Int.ofNat 216450014845, Int.negSucc 210602871269, Int.ofNat 160640259462, Int.negSucc 95764014605, Int.negSucc 9397190964, Int.ofNat 92174310152, Int.negSucc 171258844655,
    Int.ofNat 191304682915, Int.negSucc 157546239968, Int.ofNat 86528289944, Int.ofNat 30513473146, Int.negSucc 98958432617, Int.ofNat 144309960888, Int.negSucc 113871110563, Int.ofNat 26923914140,
    Int.ofNat 25236494212, Int.negSucc 83121177389, Int.ofNat 61811104530, Int.negSucc 4913692066, Int.ofNat 1604770422, Int.ofNat 26685723264, Int.negSucc 15760024469, Int.negSucc 7212986319,
    Int.negSucc 8922132524, Int.negSucc 2903613346, Int.ofNat 3417667846, Int.ofNat 1980772355, Int.ofNat 1788216712, Int.ofNat 442159866, Int.ofNat 198998309, Int.ofNat 20338234,
    Int.ofNat 6849279, Int.negSucc 321907, Int.negSucc 86293, Int.negSucc 25672, Int.negSucc 1929, Int.negSucc 1531, Int.ofNat 299, Int.ofNat 2418,
    Int.negSucc 5988, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 18512453711, Int.ofNat 46444725437, Int.negSucc 30055106813, Int.ofNat 32035803879, Int.negSucc 8850800653, Int.ofNat 2615005765, Int.ofNat 26690163761, Int.negSucc 41403380450,
    Int.ofNat 74123841023, Int.negSucc 95391320361, Int.ofNat 124896292554, Int.negSucc 146587772489, Int.ofNat 161343440802, Int.negSucc 172395445243, Int.ofNat 158511273890, Int.negSucc 146429766601,
    Int.ofNat 96515388536, Int.negSucc 57197032336, Int.negSucc 15840555238, Int.ofNat 66155264821, Int.negSucc 122136899323, Int.ofNat 147600753858, Int.negSucc 139270965543, Int.ofNat 113145673750,
    Int.negSucc 37315580935, Int.negSucc 17586624180, Int.ofNat 88075206541, Int.negSucc 108818713959, Int.ofNat 90367716481, Int.negSucc 58083509485, Int.negSucc 19145380060, Int.ofNat 42531645159,
    Int.negSucc 58712046948, Int.ofNat 46009332322, Int.ofNat 6757668147, Int.negSucc 3586729924, Int.ofNat 18445484839, Int.negSucc 15630152954, Int.negSucc 6939943093, Int.negSucc 6764148206,
    Int.negSucc 2065573676, Int.ofNat 3343626951, Int.ofNat 1852739085, Int.ofNat 1668507167, Int.ofNat 416944401, Int.ofNat 191265508, Int.ofNat 19901964, Int.ofNat 6849279,
    Int.negSucc 327758, Int.negSucc 88504, Int.negSucc 26579, Int.negSucc 3892, Int.negSucc 2291, Int.ofNat 2172, Int.ofNat 2770, Int.negSucc 6986,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 61986727179, Int.ofNat 120383842406, Int.negSucc 126298750026, Int.ofNat 123738377771, Int.negSucc 131961533619, Int.ofNat 127866058346, Int.negSucc 136858030550, Int.ofNat 127447696685,
    Int.negSucc 133942889407, Int.ofNat 114778941209, Int.negSucc 114133380921, Int.ofNat 81897647579, Int.negSucc 69798450598, Int.ofNat 25751181184, Int.negSucc 1732023943, Int.negSucc 44149078976,
    Int.ofNat 72687581841, Int.negSucc 100790296989, Int.ofNat 118336587817, Int.negSucc 107897872960, Int.ofNat 99705159084, Int.negSucc 48560770896, Int.ofNat 16999589915, Int.ofNat 41517610178,
    Int.negSucc 70159912946, Int.ofNat 83204071988, Int.negSucc 81900183494, Int.ofNat 34589046372, Int.negSucc 11983796376, Int.negSucc 36953095456, Int.ofNat 47113136868, Int.negSucc 34340602332,
    Int.ofNat 30453024956, Int.ofNat 12107499114, Int.negSucc 8206865701, Int.ofNat 11115313682, Int.negSucc 14453126951, Int.negSucc 6246723783, Int.negSucc 4560860576, Int.negSucc 1213762422,
    Int.ofNat 3207197664, Int.ofNat 1683679643, Int.ofNat 1503245236, Int.ofNat 378024801, Int.ofNat 176680356, Int.ofNat 18647933, Int.ofNat 6563984, Int.negSucc 321907,
    Int.negSucc 88504, Int.negSucc 26875, Int.negSucc 5065, Int.negSucc 2813, Int.ofNat 3669, Int.ofNat 3053, Int.negSucc 7841, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27729757706, Int.negSucc 67494762265, Int.ofNat 52131009636, Int.negSucc 60456328140, Int.ofNat 41713286388, Int.negSucc 45370664150, Int.ofNat 23273543526, Int.negSucc 20997392453,
    Int.negSucc 3472286267, Int.ofNat 12460448064, Int.negSucc 36222046230, Int.ofNat 50904189857, Int.negSucc 67921296979, Int.ofNat 84162624456, Int.negSucc 86139636672, Int.ofNat 96674278959,
    Int.negSucc 76948341629, Int.ofNat 74379514301, Int.negSucc 35188956493, Int.ofNat 18105790720, Int.ofNat 23239000733, Int.negSucc 45378907533, Int.ofNat 61358155941, Int.negSucc 72541962781,
    Int.ofNat 47794278593, Int.negSucc 40597554453, Int.negSucc 3545418656, Int.ofNat 18066581180, Int.negSucc 34831031720, Int.ofNat 41769929446, Int.negSucc 14878307957, Int.ofNat 16197919878,
    Int.ofNat 12411608392, Int.negSucc 11394747744, Int.ofNat 5327753848, Int.negSucc 12331495675, Int.negSucc 5186177267, Int.negSucc 2529583971, Int.negSucc 450071863, Int.ofNat 2995719840,
    Int.ofNat 1483792853, Int.ofNat 1307196000, Int.ofNat 329475103, Int.ofNat 156840211, Int.ofNat 16729253, Int.ofNat 6027680, Int.negSucc 305040, Int.negSucc 86293,
    Int.negSucc 26579, Int.negSucc 5065, Int.negSucc 2998, Int.ofNat 4499, Int.ofNat 3236, Int.negSucc 8468, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23585900740, Int.negSucc 46041446381, Int.ofNat 49662103100, Int.negSucc 49890343036, Int.ofNat 56609266250, Int.negSucc 56531370269, Int.ofNat 66252566929, Int.negSucc 63593944704,
    Int.ofNat 75168613827, Int.negSucc 67164169693, Int.ofNat 78085328045, Int.negSucc 62189855825, Int.ofNat 68778360232, Int.negSucc 44319356098, Int.ofNat 42952456424, Int.negSucc 13511428830,
    Int.ofNat 3016442282, Int.ofNat 22031423997, Int.negSucc 37979311018, Int.ofNat 45859909214, Int.negSucc 59006586551, Int.ofNat 42199122456, Int.negSucc 44734626556, Int.ofNat 12030920290,
    Int.negSucc 3609062262, Int.negSucc 19475322512, Int.ofNat 30915461956, Int.negSucc 23347274114, Int.ofNat 30343611241, Int.negSucc 2551847590, Int.ofNat 4493120922, Int.ofNat 9675391780,
    Int.negSucc 12660518204, Int.ofNat 1374386168, Int.negSucc 9584436187, Int.negSucc 3904587911, Int.negSucc 839360696, Int.ofNat 153418653, Int.ofNat 2709276018, Int.ofNat 1265551317,
    Int.ofNat 1096542865, Int.ofNat 275975070, Int.ofNat 133774058, Int.ofNat 14366835, Int.ofNat 5302480, Int.negSucc 279059, Int.negSucc 81639, Int.negSucc 25672,
    Int.negSucc 3892, Int.negSucc 2813, Int.ofNat 4499, Int.ofNat 3300, Int.negSucc 8801, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23455831723, Int.ofNat 59510620363, Int.negSucc 46015855055, Int.ofNat 57645445402, Int.negSucc 42959810841, Int.ofNat 52991002776, Int.negSucc 36758339168, Int.ofNat 43962377803,
    Int.negSucc 26232470569, Int.ofNat 28988495299, Int.negSucc 10853045507, Int.ofNat 7753702724, Int.ofNat 8028326862, Int.negSucc 17154382789, Int.ofNat 26089241232, Int.negSucc 39108169120,
    Int.ofNat 36344501760, Int.negSucc 48607745602, Int.ofNat 32325084953, Int.negSucc 38335843606, Int.ofNat 13903994501, Int.negSucc 10718433260, Int.negSucc 8577221805, Int.ofNat 18649505870,
    Int.negSucc 19156487363, Int.ofNat 29832474952, Int.negSucc 11140400646, Int.ofNat 16986418719, Int.ofNat 3046352306, Int.negSucc 3691277666, Int.ofNat 5907998972, Int.negSucc 12022583201,
    Int.negSucc 818119301, Int.negSucc 6640802809, Int.negSucc 2590707271, Int.ofNat 411328611, Int.ofNat 562665366, Int.ofNat 2361780148, Int.ofNat 1042527237, Int.ofNat 886761101,
    Int.ofNat 222083137, Int.ofNat 109605533, Int.ofNat 11807962, Int.ofNat 4466944, Int.negSucc 246671, Int.negSucc 74322, Int.negSucc 24111, Int.negSucc 1929,
    Int.negSucc 2291, Int.ofNat 3669, Int.ofNat 3236, Int.negSucc 8801, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1438607241, Int.ofNat 540590009, Int.ofNat 1167554105, Int.ofNat 3081089999, Int.negSucc 3898487878, Int.ofNat 7963935129, Int.negSucc 11995516171, Int.ofNat 14598222029,
    Int.negSucc 22161622450, Int.ofNat 21694730663, Int.negSucc 32335593346, Int.ofNat 27067540835, Int.negSucc 39156676993, Int.ofNat 27924301379, Int.negSucc 38590178519, Int.ofNat 22040141000,
    Int.negSucc 27857181282, Int.ofNat 9736737293, Int.negSucc 8304927474, Int.negSucc 4555706759, Int.ofNat 12798680346, Int.negSucc 13468651256, Int.ofNat 24680502298, Int.negSucc 11887419230,
    Int.ofNat 20620704082, Int.negSucc 2801862141, Int.ofNat 5223349489, Int.ofNat 3975361202, Int.negSucc 8057824904, Int.ofNat 2579380914, Int.negSucc 9947808670, Int.negSucc 1607129195,
    Int.negSucc 3915125067, Int.negSucc 1418782753, Int.ofNat 1201176573, Int.ofNat 780422864, Int.ofNat 1977958190, Int.ofNat 827819122, Int.ofNat 690828901, Int.ofNat 171625850,
    Int.ofNat 86240626, Int.ofNat 9284603, Int.ofNat 3602471, Int.negSucc 210860, Int.negSucc 64470, Int.negSucc 21879, Int.ofNat 195, Int.negSucc 1531,
    Int.ofNat 2172, Int.ofNat 3053, Int.negSucc 8468, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10550907949, Int.negSucc 31101379569, Int.ofNat 21307394682, Int.negSucc 31854629660, Int.ofNat 21737887133, Int.negSucc 32837497122, Int.ofNat 21844528448, Int.negSucc 33009569738,
    Int.ofNat 20781899126, Int.negSucc 30924888867, Int.ofNat 17622848405, Int.negSucc 25111518484, Int.ofNat 11812352600, Int.negSucc 14844812086, Int.ofNat 3813491224, Int.negSucc 1184912216,
    Int.negSucc 4410523017, Int.ofNat 12349280975, Int.negSucc 9758222537, Int.ofNat 20532115051, Int.negSucc 9715308414, Int.ofNat 19269022140, Int.negSucc 4767890107, Int.ofNat 9294318678,
    Int.ofNat 907451208, Int.negSucc 2809916784, Int.ofNat 2674708477, Int.negSucc 9084034721, Int.ofNat 403961046, Int.negSucc 7145385928, Int.negSucc 1488168887, Int.negSucc 1708640266,
    Int.negSucc 506170506, Int.ofNat 1576287705, Int.ofNat 837466192, Int.ofNat 1587597917, Int.ofNat 632443189, Int.ofNat 518054410, Int.ofNat 127310306, Int.ofNat 65141138,
    Int.ofNat 6980984, Int.ofNat 2780601, Int.negSucc 174408, Int.negSucc 52775, Int.negSucc 19035, Int.ofNat 1840, Int.negSucc 666, Int.ofNat 299,
    Int.ofNat 2770, Int.negSucc 7841, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9901708294, Int.ofNat 11641844324, Int.negSucc 19170198359, Int.ofNat 10829954104, Int.negSucc 17167198605, Int.ofNat 9115661331, Int.negSucc 13544169722, Int.ofNat 6400795835,
    Int.negSucc 8090026568, Int.ofNat 2740426336, Int.negSucc 943393280, Int.negSucc 1456711296, Int.ofNat 7043501800, Int.negSucc 5301738183, Int.ofNat 14098006693, Int.negSucc 7566310271,
    Int.ofNat 17820720740, Int.negSucc 7250072945, Int.ofNat 16243574755, Int.negSucc 4433740305, Int.ofNat 9388329485, Int.negSucc 746718465, Int.ofNat 197139255, Int.ofNat 1437295162,
    Int.negSucc 6613825710, Int.ofNat 1015413560, Int.negSucc 7807510839, Int.negSucc 566133659, Int.negSucc 4319002233, Int.negSucc 943895515, Int.negSucc 161666479, Int.ofNat 103448629,
    Int.ofNat 1628190885, Int.ofNat 779895481, Int.ofNat 1219139851, Int.ofNat 464101660, Int.ofNat 373642930, Int.ofNat 90598158, Int.ofNat 47215304, Int.ofNat 5016020,
    Int.ofNat 2053900, Int.negSucc 139573, Int.negSucc 40441, Int.negSucc 15741, Int.ofNat 2557, Int.ofNat 163, Int.negSucc 1612, Int.ofNat 2418,
    Int.negSucc 6986, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r1_e0_M : List (List Int) := bx_LL_4_r1_e0_p0 ++ bx_LL_4_r1_e0_p1 ++ bx_LL_4_r1_e0_p2 ++ bx_LL_4_r1_e0_p3 ++ bx_LL_4_r1_e0_p4 ++ bx_LL_4_r1_e0_p5 ++ bx_LL_4_r1_e0_p6
private def bx_LL_4_r1_e0 : List (List Int) × Nat := (bx_LL_4_r1_e0_M, 160408878197811)
private def bx_LL_4_r1 : List (List (List Int) × Nat) := [bx_LL_4_r1_e0]

private def bx_LL_4_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 8604980320045504323, Int.negSucc 17804187794850436298, Int.ofNat 17793903694837870421, Int.negSucc 14137641093525971057, Int.ofNat 6632983587444284895, Int.ofNat 1235670500884810998, Int.negSucc 5522246008085308464, Int.ofNat 5235463874574338599,
    Int.negSucc 2479260403027643197, Int.negSucc 33594321332586012, Int.ofNat 1071002946919761822, Int.negSucc 963110896916802598, Int.ofNat 512302763234091117, Int.negSucc 186217792595838819, Int.ofNat 47463281197749176, Int.negSucc 8444659426906754,
    Int.ofNat 950091174249495, Int.negSucc 8221743347546, Int.negSucc 2193270453992, Int.negSucc 2513337348505, Int.negSucc 8034254752591, Int.ofNat 973304844761, Int.ofNat 3522850484473, Int.negSucc 4765838175645,
    Int.ofNat 4431810824920, Int.ofNat 2207328796466, Int.negSucc 6224644219995, Int.ofNat 1808633760438, Int.ofNat 3073151897337, Int.negSucc 2604776967937, Int.negSucc 32946615199, Int.ofNat 1057966719455,
    Int.negSucc 1181314050568, Int.ofNat 515729320290, Int.ofNat 1299837523625, Int.negSucc 1148071131574, Int.negSucc 1096840646584, Int.ofNat 1046229621760, Int.ofNat 850678151623, Int.negSucc 698194563310,
    Int.negSucc 617609530957, Int.ofNat 394053160552, Int.ofNat 424831781498, Int.negSucc 214423769924, Int.negSucc 280524280365, Int.ofNat 136850663659, Int.ofNat 170810963043, Int.negSucc 109354794380,
    Int.negSucc 82850809775, Int.ofNat 90606547248, Int.ofNat 14325884279, Int.negSucc 59058586656, Int.ofNat 23969313830, Int.ofNat 19976066169, Int.negSucc 25501606726, Int.ofNat 3591499839,
    Int.ofNat 8202509219, Int.negSucc 4662578660, Int.ofNat 2828159486, Int.ofNat 44551511, Int.negSucc 2224565074, Int.ofNat 161844524, Int.negSucc 363334208, Int.ofNat 113484832,
    Int.ofNat 248130863, Int.ofNat 87950413, Int.ofNat 98341284, Int.ofNat 26574916, Int.ofNat 15867571, Int.ofNat 4099539, Int.ofNat 1395918, Int.ofNat 369374,
    Int.ofNat 66745, Int.ofNat 20520, Int.ofNat 930, Int.ofNat 742, Int.negSucc 101, Int.ofNat 25, Int.negSucc 9, Int.ofNat 1
],
  [
    Int.negSucc 17804187794850436298, Int.ofNat 36204484549236089483, Int.negSucc 34869718615556802435, Int.ofNat 26496218674087612421, Int.negSucc 11342058755412156761, Int.negSucc 3722104983298037945, Int.ofNat 11408895983049751208, Int.negSucc 10267484360585448567,
    Int.ofNat 4630034028180815533, Int.ofNat 268107456975308062, Int.negSucc 2191384428434344464, Int.ofNat 1901855971965880258, Int.negSucc 992212798160782950, Int.ofNat 354313425511597365, Int.negSucc 88425370215498455, Int.ofNat 15283338029036130,
    Int.negSucc 1622802732314661, Int.negSucc 14155386355135, Int.ofNat 5015727492711, Int.ofNat 4728303627425, Int.ofNat 16275471683567, Int.negSucc 1559794282505, Int.negSucc 7264850841277, Int.ofNat 9807249467982,
    Int.negSucc 8877297267335, Int.negSucc 4591540692703, Int.ofNat 12465051890400, Int.negSucc 3711570491026, Int.negSucc 6098851689113, Int.ofNat 5088268593215, Int.ofNat 65297406317, Int.negSucc 1841829901774,
    Int.ofNat 2298595050262, Int.negSucc 1066546588201, Int.negSucc 2497421529038, Int.ofNat 2031543611812, Int.ofNat 2076602054051, Int.negSucc 1745828478557, Int.negSucc 1598246148051, Int.ofNat 1141586018910,
    Int.ofNat 1166131009326, Int.negSucc 657749269823, Int.negSucc 814889616578, Int.ofNat 383556283487, Int.ofNat 549898989294, Int.negSucc 269772485452, Int.negSucc 343542966913, Int.ofNat 229628351963,
    Int.ofNat 174216197852, Int.negSucc 194595737866, Int.negSucc 40567753404, Int.ofNat 128320678667, Int.negSucc 34614114368, Int.negSucc 43634405505, Int.ofNat 39108756150, Int.negSucc 11177488274,
    Int.negSucc 10476868155, Int.ofNat 16986704411, Int.negSucc 3165696511, Int.negSucc 2732541894, Int.ofNat 594012475, Int.negSucc 2695147955, Int.ofNat 204253334, Int.ofNat 293973483,
    Int.ofNat 228698700, Int.ofNat 364676248, Int.ofNat 106137834, Int.ofNat 85262656, Int.ofNat 22290294, Int.ofNat 10003048, Int.ofNat 2593420, Int.ofNat 655655,
    Int.ofNat 182198, Int.ofNat 20544, Int.ofNat 8029, Int.negSucc 286, Int.ofNat 258, Int.negSucc 69, Int.ofNat 12, Int.negSucc 4
],
  [
    Int.ofNat 17793903694837870421, Int.negSucc 34869718615556802435, Int.ofNat 30733674452101502312, Int.negSucc 20432728900337060223, Int.ofNat 5711386260542157199, Int.ofNat 7021531949462003590, Int.negSucc 12135388579051852032, Int.ofNat 9502518898453114959,
    Int.negSucc 3641571828860191816, Int.negSucc 825124026733523135, Int.ofNat 2305380745338580865, Int.negSucc 1817206191081463241, Int.ofNat 895643647596991993, Int.negSucc 302913475349732678, Int.ofNat 70710127575315408, Int.negSucc 11102481021601255,
    Int.ofNat 944089010037036, Int.ofNat 79310540352399, Int.negSucc 3337447020065, Int.negSucc 4434056581703, Int.negSucc 16382914400680, Int.ofNat 825641950244, Int.ofNat 7562384775788, Int.negSucc 9601782717640,
    Int.ofNat 8263672059812, Int.ofNat 5268351559241, Int.negSucc 12415443432233, Int.ofNat 2929715536449, Int.ofNat 6460583761969, Int.negSucc 4996997070515, Int.negSucc 296896513564, Int.ofNat 2187975298393,
    Int.negSucc 2338400497586, Int.ofNat 886124804844, Int.ofNat 2690795347251, Int.negSucc 2165455875060, Int.negSucc 2298608295678, Int.ofNat 1993139021842, Int.ofNat 1777340895285, Int.negSucc 1325507661046,
    Int.negSucc 1280202444132, Int.ofNat 739788744864, Int.ofNat 874456552362, Int.negSucc 397108269945, Int.negSucc 575896941843, Int.ofNat 253847061625, Int.ofNat 352478466030, Int.negSucc 207693436318,
    Int.negSucc 174539621422, Int.ofNat 176829748553, Int.ofNat 35110096890, Int.negSucc 118000435293, Int.ofNat 44631799118, Int.ofNat 41343129896, Int.negSucc 50402159430, Int.ofNat 6281442874,
    Int.ofNat 16907950452, Int.negSucc 9196891150, Int.ofNat 5316331967, Int.ofNat 152826904, Int.negSucc 4448506917, Int.ofNat 317299554, Int.negSucc 678456781, Int.ofNat 227357686,
    Int.ofNat 497366457, Int.ofNat 174015275, Int.ofNat 192449029, Int.ofNat 51898376, Int.ofNat 30628384, Int.ofNat 7913617, Int.ofNat 2658303, Int.ofNat 704788,
    Int.ofNat 124669, Int.ofNat 38654, Int.ofNat 1580, Int.ofNat 1380, Int.negSucc 201, Int.ofNat 48, Int.negSucc 18, Int.ofNat 3
],
  [
    Int.negSucc 14137641093525971057, Int.ofNat 26496218674087612421, Int.negSucc 20432728900337060223, Int.ofNat 9814693213048049012, Int.ofNat 2385071669487375145, Int.negSucc 10860814919135641638, Int.ofNat 12235891632713454998, Int.negSucc 7840679574816402791,
    Int.ofNat 2048123296884156009, Int.ofNat 1589652473463924213, Int.negSucc 2389800861303932485, Int.ofNat 1645540136012864100, Int.negSucc 739830678872161189, Int.ofNat 227400576277493275, Int.negSucc 46738085311479681, Int.ofNat 5981199553665681,
    Int.negSucc 225078787070454, Int.negSucc 125617322479500, Int.negSucc 4289227722189, Int.ofNat 3355096534728, Int.ofNat 16801441536762, Int.ofNat 720710400967, Int.negSucc 8212798538358, Int.ofNat 9868230970941,
    Int.negSucc 7638119410928, Int.negSucc 6245869932066, Int.ofNat 12285156811724, Int.negSucc 2313346254418, Int.negSucc 6665045446754, Int.ofNat 4622235470764, Int.ofNat 544295564244, Int.negSucc 1973539836227,
    Int.ofNat 2217229394415, Int.negSucc 761746840029, Int.negSucc 2676926274915, Int.ofNat 1746434832216, Int.ofNat 2307635103879, Int.negSucc 1525506900667, Int.negSucc 1772911762940, Int.ofNat 984788924581,
    Int.ofNat 1269395829622, Int.negSucc 552643952921, Int.negSucc 869027569664, Int.ofNat 316097981431, Int.ofNat 579487868002, Int.negSucc 228511356213, Int.negSucc 363609945084, Int.ofNat 207202050370,
    Int.ofNat 190237997222, Int.negSucc 186038606506, Int.negSucc 52360960758, Int.ofNat 128694078754, Int.negSucc 28485515707, Int.negSucc 47220592620, Int.ofNat 37810175149, Int.negSucc 8729847914,
    Int.negSucc 11029665799, Int.ofNat 16579980955, Int.negSucc 2843292440, Int.negSucc 3063553382, Int.ofNat 599494896, Int.negSucc 2571539754, Int.ofNat 201351983, Int.ofNat 331301204,
    Int.ofNat 227031750, Int.ofNat 355294173, Int.ofNat 102437322, Int.ofNat 80432189, Int.ofNat 20996624, Int.ofNat 9192321, Int.ofNat 2387454, Int.ofNat 584285,
    Int.ofNat 163694, Int.ofNat 17172, Int.ofNat 7021, Int.negSucc 334, Int.ofNat 223, Int.negSucc 64, Int.ofNat 11, Int.negSucc 4
],
  [
    Int.ofNat 6632983587444284895, Int.negSucc 11342058755412156761, Int.ofNat 5711386260542157199, Int.ofNat 2385071669487375145, Int.negSucc 9795244838595610788, Int.ofNat 12932023927397651502, Int.negSucc 10625320906892232609, Int.ofNat 5136332468811986821,
    Int.negSucc 105197310755069189, Int.negSucc 2304432079462885967, Int.ofNat 2322147044103262831, Int.negSucc 1367214323145525615, Int.ofNat 541108757663149287, Int.negSucc 142969030681883099, Int.ofNat 23263118277352352, Int.negSucc 1799879716719410,
    Int.negSucc 200939154240184, Int.ofNat 118273403766799, Int.ofNat 18157956148972, Int.negSucc 1103950909237, Int.negSucc 16778072320744, Int.negSucc 2747820917629, Int.ofNat 8809773944421, Int.negSucc 9526824570584,
    Int.ofNat 6249409446936, Int.ofNat 7659144705959, Int.negSucc 11961690700197, Int.ofNat 824137507729, Int.ofNat 7203681803953, Int.negSucc 4251203172825, Int.negSucc 956474044264, Int.ofNat 2349872120668,
    Int.negSucc 2224794904193, Int.ofNat 441201562177, Int.ofNat 2912105494802, Int.negSucc 1738207756878, Int.negSucc 2571270106752, Int.ofNat 1662283870478, Int.ofNat 1975522144647, Int.negSucc 1091484000080,
    Int.negSucc 1395509909945, Int.ofNat 583318740038, Int.ofNat 936509547673, Int.negSucc 296049053363, Int.negSucc 613029396682, Int.ofNat 190973874086, Int.ofNat 380894557764, Int.negSucc 172341440001,
    Int.negSucc 199117162477, Int.ofNat 161976751125, Int.ofNat 53994058005, Int.negSucc 116595997349, Int.ofNat 34482875770, Int.ofNat 45095716171, Int.negSucc 48263784724, Int.ofNat 3617451549,
    Int.ofNat 18263834141, Int.negSucc 8766029395, Int.ofNat 4300287087, Int.ofNat 327883887, Int.negSucc 4423906235, Int.ofNat 297718755, Int.negSucc 537996735, Int.ofNat 228580532,
    Int.ofNat 498491127, Int.ofNat 168264763, Int.ofNat 179955302, Int.ofNat 48251777, Int.ofNat 27485449, Int.ofNat 7104523, Int.ofNat 2289387, Int.ofNat 610827,
    Int.ofNat 101040, Int.ofNat 32216, Int.ofNat 870, Int.ofNat 1109, Int.negSucc 190, Int.ofNat 40, Int.negSucc 15, Int.ofNat 3
],
  [
    Int.ofNat 1235670500884810998, Int.negSucc 3722104983298037945, Int.ofNat 7021531949462003590, Int.negSucc 10860814919135641638, Int.ofNat 12932023927397651502, Int.negSucc 11524875773772939094, Int.ofNat 7038763993656345210, Int.negSucc 1829180377023737980,
    Int.negSucc 1672258977253280384, Int.ofNat 2668472186734294000, Int.negSucc 2014913758776988344, Int.ofNat 997889850034640993, Int.negSucc 331748914717613684, Int.ofNat 68063456466478833, Int.negSucc 6404042178575769, Int.negSucc 275882428092328,
    Int.ofNat 254459493051097, Int.negSucc 74065061211463, Int.negSucc 30817528761308, Int.negSucc 3999856827316, Int.ofNat 16472667535083, Int.ofNat 5594585880046, Int.negSucc 9445344657077, Int.ofNat 9422950188769,
    Int.negSucc 4773791198170, Int.negSucc 9159645955608, Int.ofNat 11233617242766, Int.ofNat 525968190640, Int.negSucc 7390094115404, Int.ofNat 3496696733079, Int.ofNat 1424438936710, Int.negSucc 2137194140734,
    Int.ofNat 1978645574604, Int.negSucc 139092246211, Int.negSucc 2933327371274, Int.ofNat 1119763334895, Int.ofNat 2685467506918, Int.negSucc 1033961792408, Int.negSucc 2062782065104, Int.ofNat 639042047186,
    Int.ofNat 1436876103633, Int.negSucc 325129859495, Int.negSucc 952776883321, Int.ofNat 171954823817, Int.ofNat 623762679588, Int.negSucc 140162560263, Int.negSucc 395202581092, Int.ofNat 157839350775,
    Int.ofNat 218097846483, Int.negSucc 165376466059, Int.negSucc 74646780636, Int.ofNat 127163789952, Int.negSucc 16047691590, Int.negSucc 53465623601, Int.ofNat 34737711103, Int.negSucc 3891475633,
    Int.negSucc 11914200152, Int.ofNat 15600082916, Int.negSucc 2216126007, Int.negSucc 3655024116, Int.ofNat 597483888, Int.negSucc 2316726016, Int.ofNat 196891453, Int.ofNat 397109958,
    Int.ofNat 223262014, Int.ofNat 335691968, Int.ofNat 95163808, Int.ofNat 71329511, Int.ofNat 18576198, Int.ofNat 7731680, Int.ofNat 2016385, Int.ofNat 460997,
    Int.ofNat 131549, Int.ofNat 11683, Int.ofNat 5340, Int.negSucc 390, Int.ofNat 167, Int.negSucc 55, Int.ofNat 9, Int.negSucc 3
],
  [
    Int.negSucc 5522246008085308464, Int.ofNat 11408895983049751208, Int.negSucc 12135388579051852032, Int.ofNat 12235891632713454998, Int.negSucc 10625320906892232609, Int.ofNat 7038763993656345210, Int.negSucc 2545574742934565014, Int.negSucc 1085826796123460032,
    Int.ofNat 2705835541593700798, Int.negSucc 2494795846976057056, Int.ofNat 1486855875753436327, Int.negSucc 602139394027628042, Int.ofNat 153681093676415054, Int.negSucc 17836387397637748, Int.negSucc 1143788470708777, Int.ofNat 419620840489545,
    Int.negSucc 137871227089914, Int.ofNat 34368397351385, Int.ofNat 37620512922346, Int.ofNat 11340837589813, Int.negSucc 14379461643903, Int.negSucc 8918776201477, Int.ofNat 9679856741858, Int.negSucc 8511269470822,
    Int.ofNat 2378035250190, Int.ofNat 10860626394147, Int.negSucc 10099072595149, Int.negSucc 2624697928968, Int.ofNat 7734169043674, Int.negSucc 2731456094874, Int.negSucc 1895455856566, Int.ofNat 2439260288070,
    Int.negSucc 1912591483173, Int.negSucc 303036762955, Int.ofNat 3097231315553, Int.negSucc 935522774279, Int.negSucc 2870398596655, Int.ofNat 1020628522908, Int.ofNat 2195654228804, Int.negSucc 642809875883,
    Int.negSucc 1516031398280, Int.ofNat 291897644068, Int.ofNat 995686295686, Int.negSucc 112730499536, Int.negSucc 648497281237, Int.ofNat 77755511788, Int.ofNat 413286069833, Int.negSucc 107096713663,
    Int.negSucc 232785476730, Int.ofNat 132104850399, Int.ofNat 83248083606, Int.negSucc 110850988619, Int.ofNat 17114662928, Int.ofNat 49886791897, Int.negSucc 43673585838, Int.negSucc 623631291,
    Int.ofNat 20004151869, Int.negSucc 7915321136, Int.ofNat 2640364067, Int.ofNat 566325404, Int.negSucc 4312381394, Int.ofNat 264883310, Int.negSucc 319138995, Int.ofNat 230673433,
    Int.ofNat 493692847, Int.ofNat 158411055, Int.ofNat 159927843, Int.ofNat 42536284, Int.ofNat 22809137, Int.ofNat 5904537, Int.ofNat 1770053, Int.ofNat 478092,
    Int.ofNat 69837, Int.ofNat 23571, Int.ofNat 54, Int.ofNat 764, Int.negSucc 168, Int.ofNat 30, Int.negSucc 12, Int.ofNat 2
],
  [
    Int.ofNat 5235463874574338599, Int.negSucc 10267484360585448567, Int.ofNat 9502518898453114959, Int.negSucc 7840679574816402791, Int.ofNat 5136332468811986821, Int.negSucc 1829180377023737980, Int.negSucc 1085826796123460032, Int.ofNat 2672028438286204144,
    Int.negSucc 2728985765392728152, Int.ofNat 1855819076174117686, Int.negSucc 879319887007930936, Int.ofNat 270703605265356662, Int.negSucc 39597411402618537, Int.negSucc 3394181447578319, Int.ofNat 1419961352050213, Int.ofNat 126484469355216,
    Int.ofNat 109989826874287, Int.negSucc 12126800030665, Int.negSucc 38493382015165, Int.negSucc 20420901427185, Int.ofNat 10394783397696, Int.ofNat 12468676847407, Int.negSucc 9334206457807, Int.ofNat 7518127190943,
    Int.ofNat 69182768071, Int.negSucc 12154151838490, Int.ofNat 8121619322047, Int.ofNat 4488910777046, Int.negSucc 7412970865242, Int.ofNat 1504360546822, Int.ofNat 2458582213299, Int.negSucc 2140510713626,
    Int.ofNat 1464464877537, Int.ofNat 771784626284, Int.negSucc 3044942549743, Int.ofNat 96741064231, Int.ofNat 3011492723116, Int.negSucc 212439712603, Int.negSucc 2325430233335, Int.ofNat 68013489173,
    Int.ofNat 1577082231626, Int.ofNat 42438583524, Int.negSucc 1010580903836, Int.negSucc 57466140404, Int.ofNat 649738044769, Int.ofNat 1408553213, Int.negSucc 419313740933, Int.ofNat 75362132064,
    Int.ofNat 247998041991, Int.negSucc 126678479078, Int.negSucc 103801481318, Int.ofNat 119383387519, Int.ofNat 2498975391, Int.negSucc 60347312141, Int.ofNat 29125441860, Int.ofNat 3055186661,
    Int.negSucc 12695452635, Int.ofNat 13772315779, Int.negSucc 1338714296, Int.negSucc 4362082976, Int.ofNat 567339678, Int.negSucc 1923948075, Int.ofNat 193580819, Int.ofNat 474522514,
    Int.ofNat 216487416, Int.ofNat 304882891, Int.ofNat 84629738, Int.ofNat 59050224, Int.ofNat 15343985, Int.ofNat 5902194, Int.ofNat 1551262, Int.ofNat 317317,
    Int.ofNat 93672, Int.ofNat 5948, Int.ofNat 3491, Int.negSucc 408, Int.ofNat 109, Int.negSucc 43, Int.ofNat 7, Int.negSucc 2
]
]

private def bx_LL_4_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 2479260403027643197, Int.ofNat 4630034028180815533, Int.negSucc 3641571828860191816, Int.ofNat 2048123296884156009, Int.negSucc 105197310755069189, Int.negSucc 1672258977253280384, Int.ofNat 2705835541593700798, Int.negSucc 2728985765392728152,
    Int.ofNat 1991652349745625147, Int.negSucc 1056166830454548110, Int.ofNat 377275046117303611, Int.negSucc 67770545915156515, Int.negSucc 6209281906130351, Int.ofNat 4249890239491579, Int.ofNat 616544487757990, Int.negSucc 191699204592552,
    Int.negSucc 198513657446237, Int.negSucc 26771747485448, Int.ofNat 34395029045921, Int.ofNat 29352266952446, Int.negSucc 2868109247796, Int.negSucc 15495106153312, Int.ofNat 8104681851165, Int.negSucc 5649368402076,
    Int.negSucc 3359712800060, Int.ofNat 13115308629260, Int.negSucc 5618248044812, Int.negSucc 6652184273821, Int.ofNat 6988031486119, Int.negSucc 348667420744, Int.negSucc 2745925817338, Int.ofNat 2214782179995,
    Int.negSucc 1275526877568, Int.negSucc 1259577732378, Int.ofNat 2958251758660, Int.ofNat 275764280292, Int.negSucc 2930517081039, Int.ofNat 10940396011, Int.ofNat 2247316660710, Int.ofNat 57641079366,
    Int.negSucc 1520507006769, Int.negSucc 149898501010, Int.ofNat 979035508364, Int.ofNat 157553980468, Int.negSucc 639130852707, Int.negSucc 88541432654, Int.ofNat 424539875311, Int.negSucc 7709852377,
    Int.negSucc 262249732522, Int.ofNat 81847775640, Int.ofNat 117696744930, Int.negSucc 96260729855, Int.negSucc 7079854333, Int.ofNat 53403495016, Int.negSucc 35454743401, Int.negSucc 5946290591,
    Int.ofNat 21343793009, Int.negSucc 6520633972, Int.ofNat 451729734, Int.ofNat 792467401, Int.negSucc 4027932322, Int.ofNat 221992949, Int.negSucc 48343928, Int.ofNat 233218611,
    Int.ofNat 475138513, Int.ofNat 144210998, Int.ofNat 133854682, Int.ofNat 35297474, Int.ofNat 17338017, Int.ofNat 4505275, Int.ofNat 1211565, Int.ofNat 334386,
    Int.ofNat 39565, Int.ofNat 14924, Int.negSucc 546, Int.ofNat 448, Int.negSucc 134, Int.ofNat 20, Int.negSucc 8, Int.ofNat 1
],
  [
    Int.negSucc 33594321332586012, Int.ofNat 268107456975308062, Int.negSucc 825124026733523135, Int.ofNat 1589652473463924213, Int.negSucc 2304432079462885967, Int.ofNat 2668472186734294000, Int.negSucc 2494795846976057056, Int.ofNat 1855819076174117686,
    Int.negSucc 1056166830454548110, Int.ofNat 420817028504498542, Int.negSucc 88602859376417660, Int.negSucc 8194087842595310, Int.ofNat 8416212700480192, Int.ofNat 806327102506814, Int.negSucc 1118089758855005, Int.negSucc 308213208087038,
    Int.ofNat 192453555427839, Int.ofNat 97477287730351, Int.negSucc 13549375598323, Int.negSucc 36110643866645, Int.negSucc 7544165844606, Int.ofNat 16648787742249, Int.negSucc 5753938184631, Int.ofNat 3530511660082,
    Int.ofNat 6324075111850, Int.negSucc 12876883116810, Int.ofNat 2039313813406, Int.ofNat 8224104712137, Int.negSucc 5611966050077, Int.negSucc 1180869054131, Int.ofNat 3142168773496, Int.negSucc 1761052922718,
    Int.ofNat 595874899443, Int.ofNat 1798155204764, Int.negSucc 2683685605585, Int.negSucc 1249263241985, Int.ofNat 2952642971054, Int.ofNat 907091907234, Int.negSucc 2315598510523, Int.negSucc 704873416975,
    Int.ofNat 1535574315551, Int.ofNat 530154196233, Int.negSucc 952018526411, Int.negSucc 358520347115, Int.ofNat 604993424201, Int.ofNat 190505571527, Int.negSucc 405256074798, Int.negSucc 41538226715,
    Int.ofNat 262924313327, Int.negSucc 64646401127, Int.negSucc 132298842197, Int.ofNat 99810587634, Int.ofNat 25524240756, Int.negSucc 64630314264, Int.ofNat 20332881029, Int.ofNat 11316791957,
    Int.negSucc 12777501690, Int.ofNat 10840096373, Int.negSucc 330010658, Int.negSucc 4969494781, Int.ofNat 491276418, Int.negSucc 1402034843, Int.ofNat 195029292, Int.ofNat 540996475,
    Int.ofNat 205361465, Int.ofNat 262878727, Int.ofNat 71428099, Int.ofNat 45137786, Int.ofNat 11721373, Int.ofNat 4032461, Int.ofNat 1074589, Int.ofNat 185261,
    Int.ofNat 58176, Int.ofNat 1552, Int.ofNat 1926, Int.negSucc 364, Int.ofNat 64, Int.negSucc 30, Int.ofNat 5, Int.negSucc 1
],
  [
    Int.ofNat 1071002946919761822, Int.negSucc 2191384428434344464, Int.ofNat 2305380745338580865, Int.negSucc 2389800861303932485, Int.ofNat 2322147044103262831, Int.negSucc 2014913758776988344, Int.ofNat 1486855875753436327, Int.negSucc 879319887007930936,
    Int.ofNat 377275046117303611, Int.negSucc 88602859376417660, Int.negSucc 8834958595080856, Int.ofNat 11608694875032636, Int.ofNat 541029302696241, Int.negSucc 2350780693894327, Int.negSucc 99945711909486, Int.ofNat 594626783977154,
    Int.ofNat 29687246451043, Int.negSucc 135832122734593, Int.negSucc 32398936752576, Int.ofNat 32196839993681, Int.ofNat 20873634976206, Int.negSucc 14727865727608, Int.ofNat 2738114363005, Int.negSucc 923189286061,
    Int.negSucc 9512485841395, Int.ofNat 11572794561820, Int.ofNat 1685940049822, Int.negSucc 9202610894982, Int.ofNat 3965004204104, Int.ofNat 2368133041744, Int.negSucc 2919980977914, Int.ofNat 1475535571399,
    Int.negSucc 274499591713, Int.negSucc 2154003324659, Int.ofNat 2151582169814, Int.ofNat 1725105914286, Int.negSucc 2391428293734, Int.negSucc 1270523748155, Int.ofNat 1865535399713, Int.ofNat 946373269999,
    Int.negSucc 1242625793797, Int.negSucc 695955466319, Int.ofNat 788605249075, Int.ofNat 483440202690, Int.negSucc 526830096621, Int.negSucc 290591332454, Int.ofNat 379140001741, Int.ofNat 120239583647,
    Int.negSucc 266582515224, Int.ofNat 9255767483, Int.ofNat 147299002907, Int.negSucc 68409597568, Int.negSucc 35540779662, Int.ofNat 52521943364, Int.negSucc 22796892364, Int.negSucc 11364353218,
    Int.ofNat 21267181218, Int.negSucc 4555240651, Int.negSucc 2001482685, Int.ofNat 917748480, Int.negSucc 3492813331, Int.ofNat 178284356, Int.ofNat 233709004, Int.ofNat 234694635,
    Int.ofNat 436028205, Int.ofNat 125666378, Int.ofNat 104162735, Int.ofNat 27277168, Int.ofNat 11897606, Int.ofNat 3116564, Int.ofNat 716925, Int.ofNat 205545,
    Int.ofNat 16602, Int.ofNat 7989, Int.negSucc 779, Int.ofNat 225, Int.negSucc 95, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1
],
  [
    Int.negSucc 963110896916802598, Int.ofNat 1901855971965880258, Int.negSucc 1817206191081463241, Int.ofNat 1645540136012864100, Int.negSucc 1367214323145525615, Int.ofNat 997889850034640993, Int.negSucc 602139394027628042, Int.ofNat 270703605265356662,
    Int.negSucc 67770545915156515, Int.negSucc 8194087842595310, Int.ofNat 11608694875032636, Int.ofNat 329537519020233, Int.negSucc 3216683606958943, Int.ofNat 313269398963946, Int.ofNat 985772725338910, Int.negSucc 221791235846685,
    Int.negSucc 264083261267002, Int.ofNat 60956003492927, Int.ofNat 79800048139606, Int.negSucc 8072448219917, Int.negSucc 31006518705251, Int.ofNat 8012825545487, Int.ofNat 520914743344, Int.negSucc 1795836254874,
    Int.ofNat 11530735048468, Int.negSucc 8397512760323, Int.negSucc 5951226746902, Int.ofNat 9068202547056, Int.negSucc 1479557501246, Int.negSucc 3555001875516, Int.ofNat 2844636283381, Int.negSucc 907671830395,
    Int.negSucc 538356005574, Int.ofNat 2533331496136, Int.negSucc 1542771123543, Int.negSucc 2547266231571, Int.ofNat 2120523620376, Int.ofNat 2057622635193, Int.negSucc 1732204558377, Int.negSucc 1501837825568,
    Int.ofNat 1124992131471, Int.ofNat 1025576401811, Int.negSucc 671210033790, Int.negSucc 664435543789, Int.ofNat 429077166214, Int.ofNat 391832260052, Int.negSucc 315945006080, Int.negSucc 178925996282,
    Int.ofNat 239802684959, Int.ofNat 19819214817, Int.negSucc 147831915208, Int.ofNat 63959649876, Int.ofNat 48780306320, Int.negSucc 62225807227, Int.ofNat 8502085366, Int.ofNat 19328441700,
    Int.negSucc 11561588731, Int.ofNat 6757874635, Int.ofNat 613608157, Int.negSucc 5222262687, Int.ofNat 368032397, Int.negSucc 791129542, Int.ofNat 204127724, Int.ofNat 573110634,
    Int.ofNat 188325800, Int.ofNat 211822501, Int.ofNat 56520643, Int.ofNat 31366871, Int.ofNat 8168343, Int.ofNat 2412072, Int.ofNat 658729, Int.ofNat 86624,
    Int.ofNat 30738, Int.negSucc 828, Int.ofNat 877, Int.negSucc 273, Int.ofNat 36, Int.negSucc 18, Int.ofNat 3, Int.negSucc 0
],
  [
    Int.ofNat 512302763234091117, Int.negSucc 992212798160782950, Int.ofNat 895643647596991993, Int.negSucc 739830678872161189, Int.ofNat 541108757663149287, Int.negSucc 331748914717613684, Int.ofNat 153681093676415054, Int.negSucc 39597411402618537,
    Int.negSucc 6209281906130351, Int.ofNat 8416212700480192, Int.ofNat 541029302696241, Int.negSucc 3216683606958943, Int.ofNat 526116859311312, Int.ofNat 1205143894973087, Int.negSucc 520350496403554, Int.negSucc 321934272867181,
    Int.ofNat 224075973497027, Int.ofNat 86680606881447, Int.negSucc 74582990577092, Int.negSucc 31954330284921, Int.ofNat 29720535547179, Int.ofNat 1786504174037, Int.negSucc 2166216537175, Int.ofNat 4342376946823,
    Int.negSucc 12538254239726, Int.ofNat 3880731371857, Int.ofNat 9075281141406, Int.negSucc 7380819720826, Int.negSucc 994111819049, Int.ofNat 4008344477292, Int.negSucc 1949293294703, Int.ofNat 275118952737,
    Int.ofNat 908345301781, Int.negSucc 2488808363982, Int.ofNat 507859375556, Int.ofNat 2876427119517, Int.negSucc 984378917779, Int.negSucc 2415929422920, Int.ofNat 835165266335, Int.ofNat 1752249259443,
    Int.negSucc 547586881267, Int.negSucc 1177863364316, Int.ofNat 345983072846, Int.ofNat 764909021295, Int.negSucc 262763145660, Int.negSucc 472707863459, Int.ofNat 242654331748, Int.ofNat 250308192188,
    Int.negSucc 221036737680, Int.negSucc 77764244799, Int.ofNat 157009898620, Int.negSucc 26003039984, Int.negSucc 62233857126, Int.ofNat 44162312600, Int.negSucc 6183989805, Int.negSucc 15377088037,
    Int.ofNat 18797962688, Int.negSucc 2205641251, Int.negSucc 4273577695, Int.ofNat 871963169, Int.negSucc 2680438921, Int.ofNat 148727776, Int.ofNat 475751616, Int.ofNat 231935569,
    Int.ofNat 373931807, Int.ofNat 103360890, Int.ofNat 74086797, Int.ofNat 19338730, Int.ofNat 7213741, Int.ofNat 1919379, Int.ofNat 351498, Int.ofNat 108250,
    Int.ofNat 3241, Int.ofNat 3489, Int.negSucc 697, Int.ofNat 101, Int.negSucc 58, Int.ofNat 9, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 186217792595838819, Int.ofNat 354313425511597365, Int.negSucc 302913475349732678, Int.ofNat 227400576277493275, Int.negSucc 142969030681883099, Int.ofNat 68063456466478833, Int.negSucc 17836387397637748, Int.negSucc 3394181447578319,
    Int.ofNat 4249890239491579, Int.ofNat 806327102506814, Int.negSucc 2350780693894327, Int.ofNat 313269398963946, Int.ofNat 1205143894973087, Int.negSucc 652700467849776, Int.negSucc 323151418524178, Int.ofNat 373749940073780,
    Int.ofNat 42377898544469, Int.negSucc 149862088794687, Int.ofNat 710090028694, Int.ofNat 57803463016464, Int.negSucc 10762018029876, Int.negSucc 10208175645572, Int.ofNat 1915027164864, Int.negSucc 7207334186640,
    Int.ofNat 11299912260985, Int.ofNat 1976984222620, Int.negSucc 11148865712756, Int.ofNat 4592916786853, Int.ofNat 3401512869376, Int.negSucc 3950249382683, Int.ofNat 1351346073559, Int.ofNat 198510852114,
    Int.negSucc 1574828749344, Int.ofNat 2387700250236, Int.ofNat 350841400044, Int.negSucc 3058890789286, Int.ofNat 356404772896, Int.ofNat 2647745073284, Int.negSucc 415937606052, Int.negSucc 1927300024830,
    Int.ofNat 245958344343, Int.ofNat 1287109071308, Int.negSucc 116132209329, Int.negSucc 834318209419, Int.ofNat 91545288553, Int.ofNat 526610254028, Int.negSucc 127332121998, Int.negSucc 297315205498,
    Int.ofNat 157784575712, Int.ofNat 112402064524, Int.negSucc 135409226052, Int.ofNat 12372883817, Int.ofNat 64972310763, Int.negSucc 49535271229, Int.negSucc 4728892553, Int.ofNat 24779049516,
    Int.negSucc 8739135849, Int.ofNat 1900708238, Int.ofNat 1250353899, Int.negSucc 4898234462, Int.ofNat 223385319, Int.negSucc 170239600, Int.ofNat 220232458, Int.ofNat 553716384,
    Int.ofNat 164218047, Int.ofNat 156466499, Int.ofNat 41243886, Int.ofNat 19389608, Int.ofNat 5094340, Int.ofNat 1218639, Int.ofNat 348250, Int.ofNat 27763,
    Int.ofNat 13278, Int.negSucc 1476, Int.ofNat 327, Int.negSucc 171, Int.ofNat 21, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0
],
  [
    Int.ofNat 47463281197749176, Int.negSucc 88425370215498455, Int.ofNat 70710127575315408, Int.negSucc 46738085311479681, Int.ofNat 23263118277352352, Int.negSucc 6404042178575769, Int.negSucc 1143788470708777, Int.ofNat 1419961352050213,
    Int.ofNat 616544487757990, Int.negSucc 1118089758855005, Int.negSucc 99945711909486, Int.ofNat 985772725338910, Int.negSucc 520350496403554, Int.negSucc 323151418524178, Int.ofNat 432782025239748, Int.negSucc 5142198074353,
    Int.negSucc 201358799958602, Int.ofNat 54816988604678, Int.ofNat 75397685730961, Int.negSucc 39803667377627, Int.negSucc 14487029583144, Int.ofNat 9634198818400, Int.negSucc 392992038715, Int.ofNat 9646877218543,
    Int.negSucc 7563415101376, Int.negSucc 7792633174488, Int.ofNat 10383247423523, Int.negSucc 375081884984, Int.negSucc 4960581826334, Int.ofNat 3089304189512, Int.negSucc 151497192957, Int.negSucc 951986618157,
    Int.ofNat 1797703494768, Int.negSucc 1730211032404, Int.negSucc 1574660727790, Int.ofNat 2878493515148, Int.ofNat 1076350699260, Int.negSucc 2687292961470, Int.negSucc 729981740914, Int.ofNat 1972881242908,
    Int.ofNat 497096074977, Int.negSucc 1292672564262, Int.negSucc 310649180711, Int.ofNat 827695241586, Int.ofNat 139329354903, Int.negSucc 535939115397, Int.ofNat 9805832317, Int.ofNat 329170257512,
    Int.negSucc 110071643716, Int.negSucc 155550355471, Int.ofNat 131002311636, Int.ofNat 25074606655, Int.negSucc 77710895888, Int.ofNat 27065791032, Int.ofNat 11706494819, Int.negSucc 16324963726,
    Int.ofNat 13486919177, Int.ofNat 72663427, Int.negSucc 5797478645, Int.ofNat 645681957, Int.negSucc 1656040035, Int.ofNat 148055855, Int.ofNat 627548839, Int.ofNat 220377040,
    Int.ofNat 293240424, Int.ofNat 78766057, Int.ofNat 47086803, Int.ofNat 12324639, Int.ofNat 3739880, Int.ofNat 1025188, Int.ofNat 130335, Int.ofNat 46918,
    Int.negSucc 2038, Int.ofNat 1183, Int.negSucc 467, Int.ofNat 48, Int.negSucc 30, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 8444659426906754, Int.ofNat 15283338029036130, Int.negSucc 11102481021601255, Int.ofNat 5981199553665681, Int.negSucc 1799879716719410, Int.negSucc 275882428092328, Int.ofNat 419620840489545, Int.ofNat 126484469355216,
    Int.negSucc 191699204592552, Int.negSucc 308213208087038, Int.ofNat 594626783977154, Int.negSucc 221791235846685, Int.negSucc 321934272867181, Int.ofNat 373749940073780, Int.negSucc 5142198074353, Int.negSucc 218114830111346,
    Int.ofNat 94842186888622, Int.ofNat 78055017067306, Int.negSucc 72883753513098, Int.negSucc 8427379846560, Int.ofNat 23844488307343, Int.negSucc 812150615952, Int.ofNat 1923095237682, Int.negSucc 11571939529129,
    Int.ofNat 1126864531716, Int.ofNat 12027115236564, Int.negSucc 7154799633793, Int.negSucc 3363142824183, Int.ofNat 5133705906624, Int.negSucc 1628622318294, Int.negSucc 534589636686, Int.ofNat 1078795033668,
    Int.negSucc 1915301930577, Int.ofNat 957000277029, Int.ofNat 2248543272566, Int.negSucc 1998486218466, Int.negSucc 1808067745788, Int.ofNat 1964267933758, Int.ofNat 1300968679771, Int.negSucc 1486810552459,
    Int.negSucc 896985488166, Int.ofNat 1011293618146, Int.ofNat 590657059286, Int.negSucc 687813569916, Int.negSucc 342338370486, Int.ofNat 486314047001, Int.ofNat 135962034974, Int.negSucc 333023389849,
    Int.ofNat 16407730258, Int.ofNat 181280337482, Int.negSucc 84834236656, Int.negSucc 44920937855, Int.ofNat 65508398864, Int.negSucc 25915583118, Int.negSucc 15978347490, Int.ofNat 25232248444,
    Int.negSucc 4639729060, Int.negSucc 2835810524, Int.ofNat 1388668717, Int.negSucc 3915520215, Int.ofNat 107272562, Int.ofNat 353862764, Int.ofNat 236563048, Int.ofNat 479425625,
    Int.ofNat 133240645, Int.ofNat 103448796, Int.ofNat 27150252, Int.ofNat 10332042, Int.ofNat 2767982, Int.ofNat 486267, Int.ofNat 152596, Int.ofNat 1662,
    Int.ofNat 4385, Int.negSucc 1174, Int.ofNat 113, Int.negSucc 89, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0
]
]

private def bx_LL_4_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 950091174249495, Int.negSucc 1622802732314661, Int.ofNat 944089010037036, Int.negSucc 225078787070454, Int.negSucc 200939154240184, Int.ofNat 254459493051097, Int.negSucc 137871227089914, Int.ofNat 109989826874287,
    Int.negSucc 198513657446237, Int.ofNat 192453555427839, Int.ofNat 29687246451043, Int.negSucc 264083261267002, Int.ofNat 224075973497027, Int.ofNat 42377898544469, Int.negSucc 201358799958602, Int.ofNat 94842186888622,
    Int.ofNat 76300431771385, Int.negSucc 93176488220370, Int.ofNat 3329021636072, Int.ofNat 36560734059563, Int.negSucc 8775607660188, Int.negSucc 6023939088499, Int.negSucc 7729211752245, Int.ofNat 9127596323348,
    Int.ofNat 7185994127182, Int.negSucc 12761631673793, Int.ofNat 1504252388476, Int.ofNat 6451865637469, Int.negSucc 4031374412465, Int.ofNat 157427184351, Int.ofNat 1202211483024, Int.negSucc 1620073211975,
    Int.ofNat 1740612202594, Int.ofNat 162445878115, Int.negSucc 2878551828744, Int.ofNat 1139945935853, Int.ofNat 2727498262687, Int.negSucc 1426872788945, Int.negSucc 2092249564421, Int.ofNat 1127514255240,
    Int.ofNat 1433885138954, Int.negSucc 748413095681, Int.negSucc 917473176448, Int.ofNat 502231719572, Int.ofNat 539600133398, Int.negSucc 376505646910, Int.negSucc 257369418829, Int.ofNat 291014628348,
    Int.ofNat 50648271074, Int.negSucc 186542794323, Int.ofNat 63141929035, Int.ofNat 69293028867, Int.negSucc 72228582021, Int.ofNat 4003504327, Int.ofNat 25914225808, Int.negSucc 13232613245,
    Int.ofNat 5968689096, Int.ofNat 1659083895, Int.negSucc 6076713910, Int.ofNat 319903273, Int.negSucc 588694290, Int.ofNat 179848598, Int.ofNat 657926951, Int.ofNat 195776468,
    Int.ofNat 205120855, Int.ofNat 54283659, Int.ofNat 25923904, Int.ofNat 6865922, Int.ofNat 1568018, Int.ofNat 456626, Int.ofNat 26491, Int.ofNat 15606,
    Int.negSucc 2629, Int.ofNat 305, Int.negSucc 247, Int.ofNat 29, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8221743347546, Int.negSucc 14155386355135, Int.ofNat 79310540352399, Int.negSucc 125617322479500, Int.ofNat 118273403766799, Int.negSucc 74065061211463, Int.ofNat 34368397351385, Int.negSucc 12126800030665,
    Int.negSucc 26771747485448, Int.ofNat 97477287730351, Int.negSucc 135832122734593, Int.ofNat 60956003492927, Int.ofNat 86680606881447, Int.negSucc 149862088794687, Int.ofNat 54816988604678, Int.ofNat 78055017067306,
    Int.negSucc 93176488220370, Int.ofNat 9376042822306, Int.ofNat 42438221846842, Int.negSucc 18620751885517, Int.negSucc 10223250211107, Int.negSucc 14896590852, Int.ofNat 12942393719026, Int.negSucc 1196144134745,
    Int.negSucc 13465954133045, Int.ofNat 8390800523792, Int.ofNat 4668891019292, Int.negSucc 6643514261778, Int.ofNat 1536883933414, Int.ofNat 1258873348182, Int.negSucc 1482589848061, Int.ofNat 1356679276026,
    Int.negSucc 1024042385531, Int.negSucc 1282594404831, Int.ofNat 2708543299737, Int.ofNat 564279537617, Int.negSucc 2948876067921, Int.negSucc 119947342828, Int.ofNat 2376500066797, Int.negSucc 40191186971,
    Int.negSucc 1647356428535, Int.ofNat 93690373110, Int.ofNat 1067093179383, Int.negSucc 145646756950, Int.negSucc 661879231025, Int.ofNat 202947095098, Int.ofNat 368143000281, Int.negSucc 228166303924,
    Int.negSucc 142778077298, Int.ofNat 185359899265, Int.negSucc 2966773235, Int.negSucc 87390117795, Int.ofNat 45419314391, Int.ofNat 3712434339, Int.negSucc 21085345289, Int.ofNat 19429910491,
    Int.negSucc 384958448, Int.negSucc 6216976280, Int.ofNat 1019239580, Int.negSucc 2427243708, Int.ofNat 69924648, Int.ofNat 680845384, Int.ofNat 240673466, Int.ofNat 364427252,
    Int.ofNat 97867442, Int.ofNat 59338778, Int.ofNat 15655043, Int.ofNat 4515711, Int.ofNat 1259912, Int.ofNat 128812, Int.ofNat 51791, Int.negSucc 4900,
    Int.ofNat 985, Int.negSucc 652, Int.ofNat 53, Int.negSucc 39, Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2193270453992, Int.ofNat 5015727492711, Int.negSucc 3337447020065, Int.negSucc 4289227722189, Int.ofNat 18157956148972, Int.negSucc 30817528761308, Int.ofNat 37620512922346, Int.negSucc 38493382015165,
    Int.ofNat 34395029045921, Int.negSucc 13549375598323, Int.negSucc 32398936752576, Int.ofNat 79800048139606, Int.negSucc 74582990577092, Int.ofNat 710090028694, Int.ofNat 75397685730961, Int.negSucc 72883753513098,
    Int.ofNat 3329021636072, Int.ofNat 42438221846842, Int.negSucc 23112395587983, Int.negSucc 10557425150180, Int.ofNat 7039369340275, Int.ofNat 12729201235894, Int.negSucc 8641993945253, Int.negSucc 10391617306443,
    Int.ofNat 13976746593646, Int.negSucc 429936970204, Int.negSucc 8325876509781, Int.ofNat 4479861175991, Int.ofNat 766503779296, Int.negSucc 1612609170306, Int.ofNat 1257634842136, Int.negSucc 1368611700266,
    Int.ofNat 338498059638, Int.ofNat 2085293049314, Int.negSucc 1955114857520, Int.negSucc 1607943471295, Int.ofNat 2404391124699, Int.ofNat 1019921651330, Int.negSucc 2056569178906, Int.negSucc 626474473494,
    Int.ofNat 1490784801989, Int.ofNat 377090400284, Int.negSucc 1014347729092, Int.negSucc 181315512449, Int.ofNat 674284121690, Int.ofNat 12613862694, Int.negSucc 416693935859, Int.ofNat 106213387521,
    Int.ofNat 197105468037, Int.negSucc 138036831689, Int.negSucc 29593076765, Int.ofNat 85421724742, Int.negSucc 42445055362, Int.negSucc 17328178966, Int.ofNat 30862320152, Int.negSucc 6834311857,
    Int.negSucc 1816972959, Int.ofNat 2077879799, Int.negSucc 4965930225, Int.ofNat 46371852, Int.ofNat 291930953, Int.ofNat 227434334, Int.ofNat 571167140, Int.ofNat 157241509,
    Int.ofNat 124081729, Int.ofNat 32781955, Int.ofNat 11802811, Int.ofNat 3213426, Int.ofNat 471293, Int.ofNat 158973, Int.negSucc 5981, Int.ofNat 3441,
    Int.negSucc 1626, Int.ofNat 88, Int.negSucc 106, Int.ofNat 18, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2513337348505, Int.ofNat 4728303627425, Int.negSucc 4434056581703, Int.ofNat 3355096534728, Int.negSucc 1103950909237, Int.negSucc 3999856827316, Int.ofNat 11340837589813, Int.negSucc 20420901427185,
    Int.ofNat 29352266952446, Int.negSucc 36110643866645, Int.ofNat 32196839993681, Int.negSucc 8072448219917, Int.negSucc 31954330284921, Int.ofNat 57803463016464, Int.negSucc 39803667377627, Int.negSucc 8427379846560,
    Int.ofNat 36560734059563, Int.negSucc 18620751885517, Int.negSucc 10557425150180, Int.ofNat 9944078046517, Int.ofNat 10734713536360, Int.negSucc 13456065121306, Int.negSucc 5974639633795, Int.ofNat 16505478895697,
    Int.negSucc 5994693880865, Int.negSucc 7667088110676, Int.ofNat 8067982043581, Int.negSucc 581927402393, Int.negSucc 2379704146348, Int.ofNat 1563713318220, Int.negSucc 1336191366036, Int.ofNat 822986950705,
    Int.ofNat 918779036107, Int.negSucc 2533655996009, Int.ofNat 753300435885, Int.ofNat 2806311185615, Int.negSucc 1634943506608, Int.negSucc 2290144247285, Int.ofNat 1596628218196, Int.ofNat 1597049111903,
    Int.negSucc 1195752235334, Int.negSucc 1006123908827, Int.ofNat 827776359639, Int.ofNat 561222389888, Int.negSucc 582544486648, Int.negSucc 233444127921, Int.ofNat 404768901300, Int.ofNat 6905808206,
    Int.negSucc 234371909502, Int.ofNat 102082882807, Int.ofNat 77478307080, Int.negSucc 91926110241, Int.ofNat 9852040030, Int.ofNat 28609278854, Int.negSucc 17587389587, Int.ofNat 8734869109,
    Int.ofNat 2479674583, Int.negSucc 7211383838, Int.ofNat 388771596, Int.negSucc 823150467, Int.ofNat 124243393, Int.ofNat 763242948, Int.ofNat 220294904, Int.ofNat 236688563,
    Int.ofNat 62863193, Int.ofNat 28246154, Int.ofNat 7590899, Int.ofNat 1471422, Int.ofNat 451381, Int.ofNat 4305, Int.ofNat 11797, Int.negSucc 3796,
    Int.ofNat 147, Int.negSucc 278, Int.ofNat 36, Int.negSucc 15, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 8034254752591, Int.ofNat 16275471683567, Int.negSucc 16382914400680, Int.ofNat 16801441536762, Int.negSucc 16778072320744, Int.ofNat 16472667535083, Int.negSucc 14379461643903, Int.ofNat 10394783397696,
    Int.negSucc 2868109247796, Int.negSucc 7544165844606, Int.ofNat 20873634976206, Int.negSucc 31006518705251, Int.ofNat 29720535547179, Int.negSucc 10762018029876, Int.negSucc 14487029583144, Int.ofNat 23844488307343,
    Int.negSucc 8775607660188, Int.negSucc 10223250211107, Int.ofNat 7039369340275, Int.ofNat 10734713536360, Int.negSucc 15190766669156, Int.negSucc 2388784965675, Int.ofNat 17233884978523, Int.negSucc 10408183858371,
    Int.negSucc 5159868953066, Int.ofNat 10257696732375, Int.negSucc 3148259069113, Int.negSucc 2872214290996, Int.ofNat 2222474268284, Int.negSucc 928928383205, Int.ofNat 788508142709, Int.ofNat 13466933306,
    Int.negSucc 1654508689973, Int.ofNat 1990017491611, Int.ofNat 1028984449858, Int.negSucc 2904418754363, Int.negSucc 285404798221, Int.ofNat 2679377401905, Int.negSucc 112972499311, Int.negSucc 1986864950855,
    Int.ofNat 254277617142, Int.ofNat 1314823163809, Int.negSucc 305310117768, Int.negSucc 804480537554, Int.ofNat 331132670817, Int.ofNat 429479515384, Int.negSucc 317418962241, Int.negSucc 152162684930,
    Int.ofNat 234779726733, Int.negSucc 17115319137, Int.negSucc 103316494123, Int.ofNat 60227625253, Int.ofNat 1596721422, Int.negSucc 27164955621, Int.ofNat 23869472279, Int.ofNat 97946673,
    Int.negSucc 7227308781, Int.ofNat 1380912136, Int.negSucc 2873233086, Int.negSucc 38815196, Int.ofNat 794288868, Int.ofNat 257352018, Int.ofNat 409803699, Int.ofNat 109762104,
    Int.ofNat 62200389, Int.ofNat 16625438, Int.ofNat 4094934, Int.ofNat 1188787, Int.ofNat 61363, Int.ofNat 37928, Int.negSucc 8180, Int.ofNat 323,
    Int.negSucc 698, Int.ofNat 59, Int.negSucc 39, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 973304844761, Int.negSucc 1559794282505, Int.ofNat 825641950244, Int.ofNat 720710400967, Int.negSucc 2747820917629, Int.ofNat 5594585880046, Int.negSucc 8918776201477, Int.ofNat 12468676847407,
    Int.negSucc 15495106153312, Int.ofNat 16648787742249, Int.negSucc 14727865727608, Int.ofNat 8012825545487, Int.ofNat 1786504174037, Int.negSucc 10208175645572, Int.ofNat 9634198818400, Int.negSucc 812150615952,
    Int.negSucc 6023939088499, Int.negSucc 14896590852, Int.ofNat 12729201235894, Int.negSucc 13456065121306, Int.negSucc 2388784965675, Int.ofNat 17424555495531, Int.negSucc 13265002263519, Int.negSucc 2967350610031,
    Int.ofNat 11226873278089, Int.negSucc 6057800203514, Int.negSucc 2031949512858, Int.ofNat 3396393588272, Int.negSucc 991642783640, Int.ofNat 574771162651, Int.negSucc 707927821695, Int.negSucc 753152941348,
    Int.ofNat 2154123135047, Int.negSucc 907296517323, Int.negSucc 2125779708805, Int.ofNat 2055231615284, Int.ofNat 1467165469096, Int.negSucc 2196937599226, Int.negSucc 859288809573, Int.ofNat 1785382504957,
    Int.ofNat 455091821997, Int.negSucc 1279093535613, Int.negSucc 181415879104, Int.ofNat 857242291556, Int.negSucc 21653553494, Int.negSucc 521689298170, Int.ofNat 151880988120, Int.ofNat 241883973728,
    Int.negSucc 178102173755, Int.negSucc 35915574685, Int.ofNat 108415484836, Int.negSucc 50783672772, Int.negSucc 23760491075, Int.ofNat 37014090498, Int.negSucc 7490018366, Int.negSucc 2573051276,
    Int.ofNat 2937876534, Int.negSucc 5683637980, Int.negSucc 100789552, Int.ofNat 420077313, Int.ofNat 222965797, Int.ofNat 637182237, Int.ofNat 172685255, Int.ofNat 126338305,
    Int.ofNat 33757985, Int.ofNat 10367553, Int.ofNat 2913126, Int.ofNat 267371, Int.ofNat 112893, Int.negSucc 15852, Int.ofNat 1053, Int.negSucc 1688,
    Int.ofNat 73, Int.negSucc 97, Int.ofNat 23, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3522850484473, Int.negSucc 7264850841277, Int.ofNat 7562384775788, Int.negSucc 8212798538358, Int.ofNat 8809773944421, Int.negSucc 9445344657077, Int.ofNat 9679856741858, Int.negSucc 9334206457807,
    Int.ofNat 8104681851165, Int.negSucc 5753938184631, Int.ofNat 2738114363005, Int.ofNat 520914743344, Int.negSucc 2166216537175, Int.ofNat 1915027164864, Int.negSucc 392992038715, Int.ofNat 1923095237682,
    Int.negSucc 7729211752245, Int.ofNat 12942393719026, Int.negSucc 8641993945253, Int.negSucc 5974639633795, Int.ofNat 17233884978523, Int.negSucc 13265002263519, Int.negSucc 2231116304060, Int.ofNat 11953963375272,
    Int.negSucc 7864012347363, Int.negSucc 879714412021, Int.ofNat 4487820531944, Int.negSucc 2063086834938, Int.ofNat 106257449069, Int.negSucc 723479617659, Int.negSucc 141038730090, Int.ofNat 1952275645939,
    Int.negSucc 1755665411706, Int.negSucc 733557045386, Int.ofNat 2858781237645, Int.negSucc 748651647621, Int.negSucc 2765836840019, Int.ofNat 1358957405904, Int.ofNat 2087783347737, Int.negSucc 1279121533856,
    Int.negSucc 1354572304157, Int.ofNat 988807024220, Int.ofNat 762857795816, Int.negSucc 726457076209, Int.negSucc 326993769734, Int.ofNat 510462301471, Int.ofNat 31168835799, Int.negSucc 299601970024,
    Int.ofNat 113242424302, Int.ofNat 105677963116, Int.negSucc 109561095319, Int.ofNat 5802223407, Int.ofNat 37053510435, Int.negSucc 20718164548, Int.ofNat 8474472700, Int.ofNat 4079506545,
    Int.negSucc 8393778795, Int.ofNat 261403578, Int.negSucc 663267204, Int.ofNat 76419759, Int.ofNat 870275591, Int.ofNat 240042323, Int.ofNat 236775916, Int.ofNat 63453014,
    Int.ofNat 24147486, Int.ofNat 6660176, Int.ofNat 881240, Int.ofNat 311102, Int.negSucc 26102, Int.ofNat 3890, Int.negSucc 3931, Int.ofNat 33,
    Int.negSucc 234, Int.ofNat 45, Int.negSucc 13, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4765838175645, Int.ofNat 9807249467982, Int.negSucc 9601782717640, Int.ofNat 9868230970941, Int.negSucc 9526824570584, Int.ofNat 9422950188769, Int.negSucc 8511269470822, Int.ofNat 7518127190943,
    Int.negSucc 5649368402076, Int.ofNat 3530511660082, Int.negSucc 923189286061, Int.negSucc 1795836254874, Int.ofNat 4342376946823, Int.negSucc 7207334186640, Int.ofNat 9646877218543, Int.negSucc 11571939529129,
    Int.ofNat 9127596323348, Int.negSucc 1196144134745, Int.negSucc 10391617306443, Int.ofNat 16505478895697, Int.negSucc 10408183858371, Int.negSucc 2967350610031, Int.ofNat 11953963375272, Int.negSucc 8355338129712,
    Int.negSucc 537331360262, Int.ofNat 4811812730276, Int.negSucc 3033264639942, Int.negSucc 173768923700, Int.ofNat 60905744221, Int.ofNat 387167164668, Int.ofNat 1254292704943, Int.negSucc 1899017037979,
    Int.ofNat 307613159761, Int.ofNat 2169001248911, Int.negSucc 2135546804369, Int.negSucc 1480242604961, Int.ofNat 2755148779584, Int.ofNat 688998728628, Int.negSucc 2386597669434, Int.negSucc 156459144829,
    Int.ofNat 1702452528939, Int.negSucc 142911530749, Int.negSucc 1079887550758, Int.ofNat 299643816158, Int.ofNat 596806135345, Int.negSucc 346587579909, Int.negSucc 235541054769, Int.ofNat 280301398134,
    Int.ofNat 7651128933, Int.negSucc 135949807985, Int.ofNat 64470159364, Int.ofNat 12461843436, Int.negSucc 34980655210, Int.ofNat 25151093702, Int.ofNat 2612736523, Int.negSucc 9320351874,
    Int.ofNat 1437907512, Int.negSucc 2699931752, Int.negSucc 170955828, Int.ofNat 991906830, Int.ofNat 282960738, Int.ofNat 408706944, Int.ofNat 110024532, Int.ofNat 52087107,
    Int.ofNat 14235447, Int.ofNat 2492823, Int.ofNat 796768, Int.negSucc 30561, Int.ofNat 13501, Int.negSucc 8783, Int.negSucc 158, Int.negSucc 542,
    Int.ofNat 77, Int.negSucc 31, Int.ofNat 11, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def bx_LL_4_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 4431810824920, Int.negSucc 8877297267335, Int.ofNat 8263672059812, Int.negSucc 7638119410928, Int.ofNat 6249409446936, Int.negSucc 4773791198170, Int.ofNat 2378035250190, Int.ofNat 69182768071,
    Int.negSucc 3359712800060, Int.ofNat 6324075111850, Int.negSucc 9512485841395, Int.ofNat 11530735048468, Int.negSucc 12538254239726, Int.ofNat 11299912260985, Int.negSucc 7563415101376, Int.ofNat 1126864531716,
    Int.ofNat 7185994127182, Int.negSucc 13465954133045, Int.ofNat 13976746593646, Int.negSucc 5994693880865, Int.negSucc 5159868953066, Int.ofNat 11226873278089, Int.negSucc 7864012347363, Int.negSucc 537331360262,
    Int.ofNat 4754507226793, Int.negSucc 3175973029326, Int.ofNat 77498299580, Int.ofNat 572687936756, Int.ofNat 567026378801, Int.ofNat 222999696016, Int.negSucc 1893779952120, Int.ofNat 1249900499513,
    Int.ofNat 1168222731996, Int.negSucc 2436365505235, Int.ofNat 390175101201, Int.ofNat 2465234021833, Int.negSucc 1379932654669, Int.negSucc 1837263359702, Int.ofNat 1576058845380, Int.ofNat 1132369608774,
    Int.negSucc 1346782426061, Int.negSucc 572017898537, Int.ofNat 1005209533409, Int.ofNat 170379081474, Int.negSucc 664796544951, Int.ofNat 85040404301, Int.ofNat 344613324821, Int.negSucc 180593029063,
    Int.negSucc 86211278629, Int.ofNat 132348120257, Int.negSucc 41291735665, Int.negSucc 39048143949, Int.ofNat 42666063438, Int.negSucc 4404051154, Int.negSucc 6207809675, Int.ofNat 3588214413,
    Int.negSucc 5674677673, Int.negSucc 387786892, Int.ofNat 800737751, Int.ofNat 253370285, Int.ofNat 646715635, Int.ofNat 174836868, Int.ofNat 104481461, Int.ofNat 28482395,
    Int.ofNat 6324540, Int.ofNat 1904951, Int.ofNat 1878, Int.ofNat 42219, Int.negSucc 18736, Int.negSucc 663, Int.negSucc 1224, Int.ofNat 110,
    Int.negSucc 70, Int.ofNat 24, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2207328796466, Int.negSucc 4591540692703, Int.ofNat 5268351559241, Int.negSucc 6245869932066, Int.ofNat 7659144705959, Int.negSucc 9159645955608, Int.ofNat 10860626394147, Int.negSucc 12154151838490,
    Int.ofNat 13115308629260, Int.negSucc 12876883116810, Int.ofNat 11572794561820, Int.negSucc 8397512760323, Int.ofNat 3880731371857, Int.ofNat 1976984222620, Int.negSucc 7792633174488, Int.ofNat 12027115236564,
    Int.negSucc 12761631673793, Int.ofNat 8390800523792, Int.negSucc 429936970204, Int.negSucc 7667088110676, Int.ofNat 10257696732375, Int.negSucc 6057800203514, Int.negSucc 879714412021, Int.ofNat 4811812730276,
    Int.negSucc 3175973029326, Int.ofNat 321884160152, Int.ofNat 427037790288, Int.ofNat 261367146717, Int.negSucc 238827033555, Int.negSucc 1649362212645, Int.ofNat 2075813347741, Int.ofNat 471565685207,
    Int.negSucc 2457086343800, Int.ofNat 1603148426515, Int.ofNat 1324405802973, Int.negSucc 2694030780416, Int.negSucc 113182808105, Int.ofNat 2606398620553, Int.negSucc 511040005133, Int.negSucc 1955130696486,
    Int.ofNat 679820024552, Int.ofNat 1233864250403, Int.negSucc 655660705037, Int.negSucc 632452599670, Int.ofNat 550257765979, Int.ofNat 191764350635, Int.negSucc 374132411307, Int.ofNat 60305855946,
    Int.ofNat 164121703594, Int.negSucc 113948399187, Int.negSucc 17800047454, Int.ofNat 51971395955, Int.negSucc 18991073920, Int.ofNat 3019528519, Int.ofNat 6164854553, Int.negSucc 9087712455,
    Int.negSucc 266093047, Int.ofNat 26558952, Int.ofNat 94350589, Int.ofNat 929253766, Int.ofNat 251547371, Int.ofNat 195368909, Int.ofNat 53371188, Int.ofNat 14693995,
    Int.ofNat 4268905, Int.ofNat 158302, Int.ofNat 119411, Int.negSucc 37945, Int.negSucc 1633, Int.negSucc 2691, Int.ofNat 106, Int.negSucc 152,
    Int.ofNat 48, Int.negSucc 9, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6224644219995, Int.ofNat 12465051890400, Int.negSucc 12415443432233, Int.ofNat 12285156811724, Int.negSucc 11961690700197, Int.ofNat 11233617242766, Int.negSucc 10099072595149, Int.ofNat 8121619322047,
    Int.negSucc 5618248044812, Int.ofNat 2039313813406, Int.ofNat 1685940049822, Int.negSucc 5951226746902, Int.ofNat 9075281141406, Int.negSucc 11148865712756, Int.ofNat 10383247423523, Int.negSucc 7154799633793,
    Int.ofNat 1504252388476, Int.ofNat 4668891019292, Int.negSucc 8325876509781, Int.ofNat 8067982043581, Int.negSucc 3148259069113, Int.negSucc 2031949512858, Int.ofNat 4487820531944, Int.negSucc 3033264639942,
    Int.ofNat 77498299580, Int.ofNat 427037790288, Int.ofNat 19308863585, Int.negSucc 43853566802, Int.negSucc 1138981977773, Int.ofNat 2218379335065, Int.negSucc 126340037242, Int.negSucc 2405663767858,
    Int.ofNat 2052271748643, Int.ofNat 428401272623, Int.negSucc 2769515492130, Int.ofNat 1438385013919, Int.ofNat 2300921096003, Int.negSucc 2106085790125, Int.negSucc 1424947284250, Int.ofNat 1895741422675,
    Int.ofNat 646339415745, Int.negSucc 1386335416580, Int.negSucc 105693353539, Int.ofNat 871494471600, Int.negSucc 196491459549, Int.negSucc 428509694190, Int.ofNat 273168490750, Int.ofNat 105712351203,
    Int.negSucc 176968703178, Int.ofNat 39530900334, Int.ofNat 41668161905, Int.negSucc 39631980452, Int.ofNat 19131511786, Int.ofNat 7461952842, Int.negSucc 11813013830, Int.ofNat 665056413,
    Int.negSucc 1605806509, Int.negSucc 229697578, Int.ofNat 1189830343, Int.ofNat 319979091, Int.ofNat 340930277, Int.ofNat 93617121, Int.ofNat 31628673, Int.ofNat 8997363,
    Int.ofNat 646535, Int.ofNat 308992, Int.negSucc 72458, Int.negSucc 2946, Int.negSucc 5775, Int.negSucc 32, Int.negSucc 317, Int.ofNat 89,
    Int.negSucc 20, Int.ofNat 9, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1808633760438, Int.negSucc 3711570491026, Int.ofNat 2929715536449, Int.negSucc 2313346254418, Int.ofNat 824137507729, Int.ofNat 525968190640, Int.negSucc 2624697928968, Int.ofNat 4488910777046,
    Int.negSucc 6652184273821, Int.ofNat 8224104712137, Int.negSucc 9202610894982, Int.ofNat 9068202547056, Int.negSucc 7380819720826, Int.ofNat 4592916786853, Int.negSucc 375081884984, Int.negSucc 3363142824183,
    Int.ofNat 6451865637469, Int.negSucc 6643514261778, Int.ofNat 4479861175991, Int.negSucc 581927402393, Int.negSucc 2872214290996, Int.ofNat 3396393588272, Int.negSucc 2063086834938, Int.negSucc 173768923700,
    Int.ofNat 572687936756, Int.ofNat 261367146717, Int.negSucc 43853566802, Int.negSucc 854024033850, Int.ofNat 1861817803893, Int.negSucc 741476334928, Int.negSucc 1931690674793, Int.ofNat 2298788473369,
    Int.negSucc 154408498409, Int.negSucc 2195835460154, Int.ofNat 2096746311023, Int.ofNat 1072579256483, Int.negSucc 2673078388805, Int.negSucc 11779160165, Int.ofNat 2227052298362, Int.negSucc 574272896489,
    Int.negSucc 1453529920963, Int.ofNat 756965421101, Int.ofNat 742043511454, Int.negSucc 687353780048, Int.negSucc 217926513806, Int.ofNat 463123433031, Int.negSucc 72180820432, Int.negSucc 188706208780,
    Int.ofNat 128273417706, Int.ofNat 2062998612, Int.negSucc 58964745464, Int.ofNat 40482123345, Int.ofNat 4555892727, Int.negSucc 12160804801, Int.ofNat 2892274790, Int.negSucc 4262487176,
    Int.negSucc 681514543, Int.ofNat 1301761727, Int.ofNat 340757372, Int.ofNat 555162212, Int.ofNat 153457184, Int.ofNat 63535438, Int.ofNat 17885483, Int.ofNat 1907716,
    Int.ofNat 739255, Int.negSucc 129294, Int.negSucc 3473, Int.negSucc 12068, Int.negSucc 519, Int.negSucc 635, Int.ofNat 151, Int.negSucc 44,
    Int.ofNat 19, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3073151897337, Int.negSucc 6098851689113, Int.ofNat 6460583761969, Int.negSucc 6665045446754, Int.ofNat 7203681803953, Int.negSucc 7390094115404, Int.ofNat 7734169043674, Int.negSucc 7412970865242,
    Int.ofNat 6988031486119, Int.negSucc 5611966050077, Int.ofNat 3965004204104, Int.negSucc 1479557501246, Int.negSucc 994111819049, Int.ofNat 3401512869376, Int.negSucc 4960581826334, Int.ofNat 5133705906624,
    Int.negSucc 4031374412465, Int.ofNat 1536883933414, Int.ofNat 766503779296, Int.negSucc 2379704146348, Int.ofNat 2222474268284, Int.negSucc 991642783640, Int.ofNat 106257449069, Int.ofNat 60905744221,
    Int.ofNat 567026378801, Int.negSucc 238827033555, Int.negSucc 1138981977773, Int.ofNat 1861817803893, Int.negSucc 1030453839527, Int.negSucc 1313507869228, Int.ofNat 2609898290225, Int.negSucc 857708323910,
    Int.negSucc 1740067195268, Int.ofNat 2270255207613, Int.negSucc 174009687741, Int.negSucc 2241194040234, Int.ofNat 1487652283516, Int.ofNat 1469685251861, Int.negSucc 1824613886375, Int.negSucc 652353959934,
    Int.ofNat 1544925280118, Int.ofNat 59530014524, Int.negSucc 1034184268564, Int.ofNat 268722595273, Int.ofNat 509483193931, Int.negSucc 341062278166, Int.negSucc 109427168573, Int.ofNat 220866913538,
    Int.negSucc 69661024019, Int.negSucc 63641148759, Int.ofNat 62414489261, Int.negSucc 6003407292, Int.negSucc 8202316290, Int.ofNat 6614449365, Int.negSucc 7863855017, Int.negSucc 1089349260,
    Int.ofNat 1076956355, Int.ofNat 254536487, Int.ofNat 842275396, Int.ofNat 234265445, Int.ofNat 119698229, Int.ofNat 33609974, Int.ofNat 4790794, Int.ofNat 1648979,
    Int.negSucc 212828, Int.ofNat 473, Int.negSucc 24502, Int.negSucc 1756, Int.negSucc 1235, Int.ofNat 230, Int.negSucc 89, Int.ofNat 39,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2604776967937, Int.ofNat 5088268593215, Int.negSucc 4996997070515, Int.ofNat 4622235470764, Int.negSucc 4251203172825, Int.ofNat 3496696733079, Int.negSucc 2731456094874, Int.ofNat 1504360546822,
    Int.negSucc 348667420744, Int.negSucc 1180869054131, Int.ofNat 2368133041744, Int.negSucc 3555001875516, Int.ofNat 4008344477292, Int.negSucc 3950249382683, Int.ofNat 3089304189512, Int.negSucc 1628622318294,
    Int.ofNat 157427184351, Int.ofNat 1258873348182, Int.negSucc 1612609170306, Int.ofNat 1563713318220, Int.negSucc 928928383205, Int.ofNat 574771162651, Int.negSucc 723479617659, Int.ofNat 387167164668,
    Int.ofNat 222999696016, Int.negSucc 1649362212645, Int.ofNat 2218379335065, Int.negSucc 741476334928, Int.negSucc 1313507869228, Int.ofNat 2773346411039, Int.negSucc 1506277765829, Int.negSucc 1630212610302,
    Int.ofNat 2582559591675, Int.negSucc 867059393162, Int.negSucc 1618564834262, Int.ofNat 2401908833490, Int.ofNat 213161060602, Int.negSucc 2518358964408, Int.ofNat 663444458091, Int.ofNat 1844883428172,
    Int.negSucc 955211138841, Int.negSucc 1004377685316, Int.ofNat 881505231953, Int.ofNat 317825032739, Int.negSucc 605971433267, Int.ofNat 78023651917, Int.ofNat 269863035388, Int.negSucc 165015739684,
    Int.negSucc 37689618633, Int.ofNat 77534720487, Int.negSucc 26687610242, Int.ofNat 1712112454, Int.ofNat 11350123235, Int.negSucc 11981995072, Int.negSucc 1102287459, Int.ofNat 289198613,
    Int.negSucc 9571669, Int.ofNat 1186479853, Int.ofNat 330971352, Int.ofNat 212244234, Int.ofNat 59817964, Int.ofNat 10791041, Int.ofNat 3451485, Int.negSucc 316116,
    Int.ofNat 18033, Int.negSucc 48169, Int.negSucc 4420, Int.negSucc 2345, Int.ofNat 298, Int.negSucc 170, Int.ofNat 75, Int.negSucc 11,
    Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32946615199, Int.ofNat 65297406317, Int.negSucc 296896513564, Int.ofNat 544295564244, Int.negSucc 956474044264, Int.ofNat 1424438936710, Int.negSucc 1895455856566, Int.ofNat 2458582213299,
    Int.negSucc 2745925817338, Int.ofNat 3142168773496, Int.negSucc 2919980977914, Int.ofNat 2844636283381, Int.negSucc 1949293294703, Int.ofNat 1351346073559, Int.negSucc 151497192957, Int.negSucc 534589636686,
    Int.ofNat 1202211483024, Int.negSucc 1482589848061, Int.ofNat 1257634842136, Int.negSucc 1336191366036, Int.ofNat 788508142709, Int.negSucc 707927821695, Int.negSucc 141038730090, Int.ofNat 1254292704943,
    Int.negSucc 1893779952120, Int.ofNat 2075813347741, Int.negSucc 126340037242, Int.negSucc 1931690674793, Int.ofNat 2609898290225, Int.negSucc 1506277765829, Int.negSucc 1646875430404, Int.ofNat 2967333075045,
    Int.negSucc 1048459592235, Int.negSucc 1421642015180, Int.ofNat 2614227917344, Int.negSucc 723478298774, Int.negSucc 2475896775901, Int.ofNat 1822610076920, Int.ofNat 1505228992173, Int.negSucc 1855969660218,
    Int.negSucc 520789027161, Int.ofNat 1358670862160, Int.negSucc 121234772764, Int.negSucc 734459341736, Int.ofNat 351432283844, Int.ofNat 223364379412, Int.negSucc 262647654583, Int.ofNat 31100382333,
    Int.ofNat 76879879000, Int.negSucc 57129756038, Int.ofNat 18437376602, Int.ofNat 15625892136, Int.negSucc 15839414719, Int.negSucc 199133844, Int.negSucc 1273769519, Int.negSucc 513190025,
    Int.ofNat 1541619854, Int.ofNat 427795217, Int.ofNat 355157587, Int.ofNat 100986662, Int.ofNat 22329186, Int.ofNat 6812796, Int.negSucc 404489, Int.ofNat 68501,
    Int.negSucc 91415, Int.negSucc 9543, Int.negSucc 4367, Int.ofNat 285, Int.negSucc 307, Int.ofNat 136, Int.negSucc 23, Int.ofNat 10,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1057966719455, Int.negSucc 1841829901774, Int.ofNat 2187975298393, Int.negSucc 1973539836227, Int.ofNat 2349872120668, Int.negSucc 2137194140734, Int.ofNat 2439260288070, Int.negSucc 2140510713626,
    Int.ofNat 2214782179995, Int.negSucc 1761052922718, Int.ofNat 1475535571399, Int.negSucc 907671830395, Int.ofNat 275118952737, Int.ofNat 198510852114, Int.negSucc 951986618157, Int.ofNat 1078795033668,
    Int.negSucc 1620073211975, Int.ofNat 1356679276026, Int.negSucc 1368611700266, Int.ofNat 822986950705, Int.ofNat 13466933306, Int.negSucc 753152941348, Int.ofNat 1952275645939, Int.negSucc 1899017037979,
    Int.ofNat 1249900499513, Int.ofNat 471565685207, Int.negSucc 2405663767858, Int.ofNat 2298788473369, Int.negSucc 857708323910, Int.negSucc 1630212610302, Int.ofNat 2967333075045, Int.negSucc 1051100508847,
    Int.negSucc 1532104555411, Int.ofNat 2462656524637, Int.negSucc 1002538025669, Int.negSucc 1961055189291, Int.ofNat 2334901373681, Int.ofNat 709580847544, Int.negSucc 2240697439650, Int.ofNat 286408028684,
    Int.ofNat 1455769252942, Int.negSucc 712020913806, Int.negSucc 613587770830, Int.ofNat 647592746652, Int.ofNat 47090194788, Int.negSucc 331362973700, Int.ofNat 144473472075, Int.ofNat 51703962603,
    Int.negSucc 92833455116, Int.ofNat 41753596570, Int.ofNat 16965778662, Int.negSucc 18450705969, Int.ofNat 2220300554, Int.negSucc 3737290242, Int.negSucc 1276763115, Int.ofNat 1824865544,
    Int.ofNat 494527567, Int.ofNat 562026028, Int.ofNat 161932444, Int.ofNat 43009454, Int.ofNat 12731031, Int.negSucc 389454, Int.ofNat 188117, Int.negSucc 167033,
    Int.negSucc 18550, Int.negSucc 7993, Int.ofNat 48, Int.negSucc 527, Int.ofNat 232, Int.negSucc 46, Int.ofNat 21, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 1181314050568, Int.ofNat 2298595050262, Int.negSucc 2338400497586, Int.ofNat 2217229394415, Int.negSucc 2224794904193, Int.ofNat 1978645574604, Int.negSucc 1912591483173, Int.ofNat 1464464877537,
    Int.negSucc 1275526877568, Int.ofNat 595874899443, Int.negSucc 274499591713, Int.negSucc 538356005574, Int.ofNat 908345301781, Int.negSucc 1574828749344, Int.ofNat 1797703494768, Int.negSucc 1915301930577,
    Int.ofNat 1740612202594, Int.negSucc 1024042385531, Int.ofNat 338498059638, Int.ofNat 918779036107, Int.negSucc 1654508689973, Int.ofNat 2154123135047, Int.negSucc 1755665411706, Int.ofNat 307613159761,
    Int.ofNat 1168222731996, Int.negSucc 2457086343800, Int.ofNat 2052271748643, Int.negSucc 154408498409, Int.negSucc 1740067195268, Int.ofNat 2582559591675, Int.negSucc 1048459592235, Int.negSucc 1532104555411,
    Int.ofNat 2355492533953, Int.negSucc 924170426634, Int.negSucc 1419156292414, Int.ofNat 2232539454936, Int.negSucc 176182410847, Int.negSucc 2010999739654, Int.ofNat 1160009060998, Int.ofNat 1082247454406,
    Int.negSucc 1294571457592, Int.negSucc 205964936301, Int.ofNat 882289595669, Int.negSucc 258156622337, Int.negSucc 338286519131, Int.ofNat 290450637099, Int.negSucc 4493849682, Int.negSucc 125421207942,
    Int.ofNat 70453600937, Int.ofNat 12335065331, Int.negSucc 18889290972, Int.ofNat 6662954462, Int.negSucc 7067955343, Int.negSucc 2244586180, Int.ofNat 1919319913, Int.ofNat 485173814,
    Int.ofNat 842547979, Int.ofNat 246910150, Int.ofNat 77752177, Int.ofNat 22592699, Int.negSucc 93583, Int.ofNat 438527, Int.negSucc 293278, Int.negSucc 33191,
    Int.negSucc 14380, Int.negSucc 674, Int.negSucc 860, Int.ofNat 371, Int.negSucc 88, Int.ofNat 41, Int.negSucc 3, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 515729320290, Int.negSucc 1066546588201, Int.ofNat 886124804844, Int.negSucc 761746840029, Int.ofNat 441201562177, Int.negSucc 139092246211, Int.negSucc 303036762955, Int.ofNat 771784626284,
    Int.negSucc 1259577732378, Int.ofNat 1798155204764, Int.negSucc 2154003324659, Int.ofNat 2533331496136, Int.negSucc 2488808363982, Int.ofNat 2387700250236, Int.negSucc 1730211032404, Int.ofNat 957000277029,
    Int.ofNat 162445878115, Int.negSucc 1282594404831, Int.ofNat 2085293049314, Int.negSucc 2533655996009, Int.ofNat 1990017491611, Int.negSucc 907296517323, Int.negSucc 733557045386, Int.ofNat 2169001248911,
    Int.negSucc 2436365505235, Int.ofNat 1603148426515, Int.ofNat 428401272623, Int.negSucc 2195835460154, Int.ofNat 2270255207613, Int.negSucc 867059393162, Int.negSucc 1421642015180, Int.ofNat 2462656524637,
    Int.negSucc 924170426634, Int.negSucc 1197609003961, Int.ofNat 1968483039339, Int.negSucc 824621926145, Int.negSucc 1437133465955, Int.ofNat 1865205904276, Int.ofNat 364142302716, Int.negSucc 1727606755799,
    Int.ofNat 425199340376, Int.ofNat 986992591178, Int.negSucc 653352864952, Int.negSucc 260742966688, Int.ofNat 446077292560, Int.negSucc 93999297648, Int.negSucc 144828680996, Int.ofNat 102732014089,
    Int.negSucc 995939600, Int.negSucc 16592781819, Int.ofNat 13335627705, Int.negSucc 11033397339, Int.negSucc 3261262918, Int.ofNat 1688989157, Int.ofNat 340872436, Int.ofNat 1198380055,
    Int.ofNat 358376902, Int.ofNat 132666981, Int.ofNat 38171092, Int.ofNat 788024, Int.ofNat 915473, Int.negSucc 494212, Int.negSucc 55350, Int.negSucc 25370,
    Int.negSucc 2291, Int.negSucc 1337, Int.ofNat 554, Int.negSucc 158, Int.ofNat 77, Int.negSucc 7, Int.ofNat 3, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1299837523625, Int.negSucc 2497421529038, Int.ofNat 2690795347251, Int.negSucc 2676926274915, Int.ofNat 2912105494802, Int.negSucc 2933327371274, Int.ofNat 3097231315553, Int.negSucc 3044942549743,
    Int.ofNat 2958251758660, Int.negSucc 2683685605585, Int.ofNat 2151582169814, Int.negSucc 1542771123543, Int.ofNat 507859375556, Int.ofNat 350841400044, Int.negSucc 1574660727790, Int.ofNat 2248543272566,
    Int.negSucc 2878551828744, Int.ofNat 2708543299737, Int.negSucc 1955114857520, Int.ofNat 753300435885, Int.ofNat 1028984449858, Int.negSucc 2125779708805, Int.ofNat 2858781237645, Int.negSucc 2135546804369,
    Int.ofNat 390175101201, Int.ofNat 1324405802973, Int.negSucc 2769515492130, Int.ofNat 2096746311023, Int.negSucc 174009687741, Int.negSucc 1618564834262, Int.ofNat 2614227917344, Int.negSucc 1002538025669,
    Int.negSucc 1419156292414, Int.ofNat 1968483039339, Int.negSucc 1057139422768, Int.negSucc 978470392912, Int.ofNat 2289493100371, Int.negSucc 404456486514, Int.negSucc 1960065091173, Int.ofNat 1133911101656,
    Int.ofNat 944973003664, Int.negSucc 1074067930834, Int.negSucc 98074056939, Int.ofNat 585592103195, Int.negSucc 213228767351, Int.negSucc 142880410175, Int.ofNat 136639482650, Int.negSucc 24432261855,
    Int.negSucc 11582196250, Int.ofNat 21986937191, Int.negSucc 15220097215, Int.negSucc 4076210058, Int.ofNat 1005866856, Int.negSucc 1747185, Int.ofNat 1619503240, Int.ofNat 495676494,
    Int.ofNat 214538489, Int.ofNat 61527839, Int.ofNat 2717598, Int.ofNat 1754811, Int.negSucc 798814, Int.negSucc 86672, Int.negSucc 43733, Int.negSucc 5398,
    Int.negSucc 1988, Int.ofNat 771, Int.negSucc 271, Int.ofNat 136, Int.negSucc 14, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1148071131574, Int.ofNat 2031543611812, Int.negSucc 2165455875060, Int.ofNat 1746434832216, Int.negSucc 1738207756878, Int.ofNat 1119763334895, Int.negSucc 935522774279, Int.ofNat 96741064231,
    Int.ofNat 275764280292, Int.negSucc 1249263241985, Int.ofNat 1725105914286, Int.negSucc 2547266231571, Int.ofNat 2876427119517, Int.negSucc 3058890789286, Int.ofNat 2878493515148, Int.negSucc 1998486218466,
    Int.ofNat 1139945935853, Int.ofNat 564279537617, Int.negSucc 1607943471295, Int.ofNat 2806311185615, Int.negSucc 2904418754363, Int.ofNat 2055231615284, Int.negSucc 748651647621, Int.negSucc 1480242604961,
    Int.ofNat 2465234021833, Int.negSucc 2694030780416, Int.ofNat 1438385013919, Int.ofNat 1072579256483, Int.negSucc 2241194040234, Int.ofNat 2401908833490, Int.negSucc 723478298774, Int.negSucc 1961055189291,
    Int.ofNat 2232539454936, Int.negSucc 824621926145, Int.negSucc 978470392912, Int.ofNat 2426392524905, Int.negSucc 895009221024, Int.negSucc 2039793514981, Int.ofNat 1740576460554, Int.ofNat 804990557648,
    Int.negSucc 1451582837241, Int.ofNat 122026736042, Int.ofNat 690181448310, Int.negSucc 351795528409, Int.negSucc 116833285953, Int.ofNat 170345602353, Int.negSucc 57280049629, Int.negSucc 4492179158,
    Int.ofNat 31884326391, Int.negSucc 19117039632, Int.negSucc 4387312424, Int.negSucc 216087957, Int.negSucc 597191039, Int.ofNat 2082642686, Int.ofNat 654065123, Int.ofNat 329856391,
    Int.ofNat 94786648, Int.ofNat 6317678, Int.ofNat 3131730, Int.negSucc 1238382, Int.negSucc 128033, Int.negSucc 73348, Int.negSucc 10781, Int.negSucc 2841,
    Int.ofNat 986, Int.negSucc 439, Int.ofNat 227, Int.negSucc 28, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1096840646584, Int.ofNat 2076602054051, Int.negSucc 2298608295678, Int.ofNat 2307635103879, Int.negSucc 2571270106752, Int.ofNat 2685467506918, Int.negSucc 2870398596655, Int.ofNat 3011492723116,
    Int.negSucc 2930517081039, Int.ofNat 2952642971054, Int.negSucc 2391428293734, Int.ofNat 2120523620376, Int.negSucc 984378917779, Int.ofNat 356404772896, Int.ofNat 1076350699260, Int.negSucc 1808067745788,
    Int.ofNat 2727498262687, Int.negSucc 2948876067921, Int.ofNat 2404391124699, Int.negSucc 1634943506608, Int.negSucc 285404798221, Int.ofNat 1467165469096, Int.negSucc 2765836840019, Int.ofNat 2755148779584,
    Int.negSucc 1379932654669, Int.negSucc 113182808105, Int.ofNat 2300921096003, Int.negSucc 2673078388805, Int.ofNat 1487652283516, Int.ofNat 213161060602, Int.negSucc 2475896775901, Int.ofNat 2334901373681,
    Int.negSucc 176182410847, Int.negSucc 1437133465955, Int.ofNat 2289493100371, Int.negSucc 895009221024, Int.negSucc 2052632216185, Int.ofNat 2088665104167, Int.ofNat 660130765196, Int.negSucc 1730847242519,
    Int.ofNat 347379659759, Int.ofNat 754267434880, Int.negSucc 492925943983, Int.negSucc 71280354926, Int.ofNat 202110768482, Int.negSucc 96561226367, Int.ofNat 3610735848, Int.ofNat 41966741564,
    Int.negSucc 22246157013, Int.negSucc 3921376248, Int.negSucc 1989431043, Int.negSucc 1475146363, Int.ofNat 2553089406, Int.ofNat 824554054, Int.ofNat 483438048, Int.ofNat 139772009,
    Int.ofNat 12326793, Int.ofNat 5248504, Int.negSucc 1842093, Int.negSucc 178947, Int.negSucc 119210, Int.negSucc 19396, Int.negSucc 3931, Int.ofNat 1139,
    Int.negSucc 674, Int.ofNat 362, Int.negSucc 53, Int.ofNat 23, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1046229621760, Int.negSucc 1745828478557, Int.ofNat 1993139021842, Int.negSucc 1525506900667, Int.ofNat 1662283870478, Int.negSucc 1033961792408, Int.ofNat 1020628522908, Int.negSucc 212439712603,
    Int.ofNat 10940396011, Int.ofNat 907091907234, Int.negSucc 1270523748155, Int.ofNat 2057622635193, Int.negSucc 2415929422920, Int.ofNat 2647745073284, Int.negSucc 2687292961470, Int.ofNat 1964267933758,
    Int.negSucc 1426872788945, Int.negSucc 119947342828, Int.ofNat 1019921651330, Int.negSucc 2290144247285, Int.ofNat 2679377401905, Int.negSucc 2196937599226, Int.ofNat 1358957405904, Int.ofNat 688998728628,
    Int.negSucc 1837263359702, Int.ofNat 2606398620553, Int.negSucc 2106085790125, Int.negSucc 11779160165, Int.ofNat 1469685251861, Int.negSucc 2518358964408, Int.ofNat 1822610076920, Int.ofNat 709580847544,
    Int.negSucc 2010999739654, Int.ofNat 1865205904276, Int.negSucc 404456486514, Int.negSucc 2039793514981, Int.ofNat 2088665104167, Int.ofNat 599651547984, Int.negSucc 1877908920517, Int.ofNat 516297229553,
    Int.ofNat 785020372417, Int.negSucc 615802574560, Int.negSucc 17430942952, Int.ofNat 230095672724, Int.negSucc 137517635315, Int.ofNat 11545576246, Int.ofNat 51133142665, Int.negSucc 24297458796,
    Int.negSucc 2531761968, Int.negSucc 4234547083, Int.negSucc 2626026906, Int.ofNat 2990397065, Int.ofNat 994909249, Int.ofNat 676841764, Int.ofNat 197543760, Int.ofNat 21492660,
    Int.ofNat 8307251, Int.negSucc 2631092, Int.negSucc 237032, Int.negSucc 187132, Int.negSucc 32303, Int.negSucc 5314, Int.ofNat 1142, Int.negSucc 980,
    Int.ofNat 549, Int.negSucc 95, Int.ofNat 42, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 850678151623, Int.negSucc 1598246148051, Int.ofNat 1777340895285, Int.negSucc 1772911762940, Int.ofNat 1975522144647, Int.negSucc 2062782065104, Int.ofNat 2195654228804, Int.negSucc 2325430233335,
    Int.ofNat 2247316660710, Int.negSucc 2315598510523, Int.ofNat 1865535399713, Int.negSucc 1732204558377, Int.ofNat 835165266335, Int.negSucc 415937606052, Int.negSucc 729981740914, Int.ofNat 1300968679771,
    Int.negSucc 2092249564421, Int.ofNat 2376500066797, Int.negSucc 2056569178906, Int.ofNat 1596628218196, Int.negSucc 112972499311, Int.negSucc 859288809573, Int.ofNat 2087783347737, Int.negSucc 2386597669434,
    Int.ofNat 1576058845380, Int.negSucc 511040005133, Int.negSucc 1424947284250, Int.ofNat 2227052298362, Int.negSucc 1824613886375, Int.ofNat 663444458091, Int.ofNat 1505228992173, Int.negSucc 2240697439650,
    Int.ofNat 1160009060998, Int.ofNat 364142302716, Int.negSucc 1960065091173, Int.ofNat 1740576460554, Int.ofNat 660130765196, Int.negSucc 1877908920517, Int.ofNat 578969981460, Int.ofNat 795521573855,
    Int.negSucc 699812659045, Int.ofNat 30104052716, Int.ofNat 252270131006, Int.negSucc 174610764633, Int.ofNat 18330005534, Int.ofNat 58551635527, Int.negSucc 25219531468, Int.negSucc 280098253,
    Int.negSucc 6780995900, Int.negSucc 3992555896, Int.ofNat 3357027626, Int.ofNat 1151807318, Int.ofNat 906905826, Int.ofNat 267902674, Int.ofNat 34402551, Int.ofNat 12467449,
    Int.negSucc 3612114, Int.negSucc 297785, Int.negSucc 283015, Int.negSucc 50558, Int.negSucc 7089, Int.ofNat 890, Int.negSucc 1344, Int.ofNat 790,
    Int.negSucc 163, Int.ofNat 74, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 698194563310, Int.ofNat 1141586018910, Int.negSucc 1325507661046, Int.ofNat 984788924581, Int.negSucc 1091484000080, Int.ofNat 639042047186, Int.negSucc 642809875883, Int.ofNat 68013489173,
    Int.ofNat 57641079366, Int.negSucc 704873416975, Int.ofNat 946373269999, Int.negSucc 1501837825568, Int.ofNat 1752249259443, Int.negSucc 1927300024830, Int.ofNat 1972881242908, Int.negSucc 1486810552459,
    Int.ofNat 1127514255240, Int.negSucc 40191186971, Int.negSucc 626474473494, Int.ofNat 1597049111903, Int.negSucc 1986864950855, Int.ofNat 1785382504957, Int.negSucc 1279121533856, Int.negSucc 156459144829,
    Int.ofNat 1132369608774, Int.negSucc 1955130696486, Int.ofNat 1895741422675, Int.negSucc 574272896489, Int.negSucc 652353959934, Int.ofNat 1844883428172, Int.negSucc 1855969660218, Int.ofNat 286408028684,
    Int.ofNat 1082247454406, Int.negSucc 1727606755799, Int.ofNat 1133911101656, Int.ofNat 804990557648, Int.negSucc 1730847242519, Int.ofNat 516297229553, Int.ofNat 795521573855, Int.negSucc 729696112478,
    Int.ofNat 57873727336, Int.ofNat 266615621097, Int.negSucc 202649111031, Int.ofNat 23357887424, Int.ofNat 63849892096, Int.negSucc 25229588334, Int.ofNat 2533014759, Int.negSucc 9389706635,
    Int.negSucc 5470790935, Int.ofNat 3627593611, Int.ofNat 1283689136, Int.ofNat 1164816116, Int.ofNat 348978933, Int.ofNat 51273378, Int.ofNat 17793046, Int.negSucc 4772017,
    Int.negSucc 354871, Int.negSucc 411692, Int.negSucc 75055, Int.negSucc 9417, Int.ofNat 280, Int.negSucc 1735, Int.ofNat 1081, Int.negSucc 267,
    Int.ofNat 123, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 617609530957, Int.ofNat 1166131009326, Int.negSucc 1280202444132, Int.ofNat 1269395829622, Int.negSucc 1395509909945, Int.ofNat 1436876103633, Int.negSucc 1516031398280, Int.ofNat 1577082231626,
    Int.negSucc 1520507006769, Int.ofNat 1535574315551, Int.negSucc 1242625793797, Int.ofNat 1124992131471, Int.negSucc 547586881267, Int.ofNat 245958344343, Int.ofNat 497096074977, Int.negSucc 896985488166,
    Int.ofNat 1433885138954, Int.negSucc 1647356428535, Int.ofNat 1490784801989, Int.negSucc 1195752235334, Int.ofNat 254277617142, Int.ofNat 455091821997, Int.negSucc 1354572304157, Int.ofNat 1702452528939,
    Int.negSucc 1346782426061, Int.ofNat 679820024552, Int.ofNat 646339415745, Int.negSucc 1453529920963, Int.ofNat 1544925280118, Int.negSucc 955211138841, Int.negSucc 520789027161, Int.ofNat 1455769252942,
    Int.negSucc 1294571457592, Int.ofNat 425199340376, Int.ofNat 944973003664, Int.negSucc 1451582837241, Int.ofNat 347379659759, Int.ofNat 785020372417, Int.negSucc 699812659045, Int.ofNat 57873727336,
    Int.ofNat 271591281190, Int.negSucc 217710354510, Int.ofNat 26387949738, Int.ofNat 67097633551, Int.negSucc 24736166160, Int.ofNat 5410341834, Int.negSucc 11790066549, Int.negSucc 6921554042,
    Int.ofNat 3795560549, Int.ofNat 1383458854, Int.ofNat 1436061180, Int.ofNat 437028928, Int.ofNat 71748773, Int.ofNat 24199852, Int.negSucc 6074679, Int.negSucc 401074,
    Int.negSucc 575459, Int.negSucc 106332, Int.negSucc 12519, Int.negSucc 759, Int.negSucc 2096, Int.ofNat 1402, Int.negSucc 421, Int.ofNat 198,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 394053160552, Int.negSucc 657749269823, Int.ofNat 739788744864, Int.negSucc 552643952921, Int.ofNat 583318740038, Int.negSucc 325129859495, Int.ofNat 291897644068, Int.ofNat 42438583524,
    Int.negSucc 149898501010, Int.ofNat 530154196233, Int.negSucc 695955466319, Int.ofNat 1025576401811, Int.negSucc 1177863364316, Int.ofNat 1287109071308, Int.negSucc 1292672564262, Int.ofNat 1011293618146,
    Int.negSucc 748413095681, Int.ofNat 93690373110, Int.ofNat 377090400284, Int.negSucc 1006123908827, Int.ofNat 1314823163809, Int.negSucc 1279093535613, Int.ofNat 988807024220, Int.negSucc 142911530749,
    Int.negSucc 572017898537, Int.ofNat 1233864250403, Int.negSucc 1386335416580, Int.ofNat 756965421101, Int.ofNat 59530014524, Int.negSucc 1004377685316, Int.ofNat 1358670862160, Int.negSucc 712020913806,
    Int.negSucc 205964936301, Int.ofNat 986992591178, Int.negSucc 1074067930834, Int.ofNat 122026736042, Int.ofNat 754267434880, Int.negSucc 615802574560, Int.ofNat 30104052716, Int.ofNat 266615621097,
    Int.negSucc 217710354510, Int.ofNat 27392858705, Int.ofNat 68596591885, Int.negSucc 24199429691, Int.ofNat 7770535990, Int.negSucc 13721944236, Int.negSucc 8190372960, Int.ofNat 3874656853,
    Int.ofNat 1450053145, Int.ofNat 1701471677, Int.ofNat 526545195, Int.ofNat 94767169, Int.ofNat 31418105, Int.negSucc 7461302, Int.negSucc 429862, Int.negSucc 772585,
    Int.negSucc 144341, Int.negSucc 16647, Int.negSucc 2246, Int.negSucc 2351, Int.ofNat 1721, Int.negSucc 637, Int.ofNat 304, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 424831781498, Int.negSucc 814889616578, Int.ofNat 874456552362, Int.negSucc 869027569664, Int.ofNat 936509547673, Int.negSucc 952776883321, Int.ofNat 995686295686, Int.negSucc 1010580903836,
    Int.ofNat 979035508364, Int.negSucc 952018526411, Int.ofNat 788605249075, Int.negSucc 671210033790, Int.ofNat 345983072846, Int.negSucc 116132209329, Int.negSucc 310649180711, Int.ofNat 590657059286,
    Int.negSucc 917473176448, Int.ofNat 1067093179383, Int.negSucc 1014347729092, Int.ofNat 827776359639, Int.negSucc 305310117768, Int.negSucc 181415879104, Int.ofNat 762857795816, Int.negSucc 1079887550758,
    Int.ofNat 1005209533409, Int.negSucc 655660705037, Int.negSucc 105693353539, Int.ofNat 742043511454, Int.negSucc 1034184268564, Int.ofNat 881505231953, Int.negSucc 121234772764, Int.negSucc 613587770830,
    Int.ofNat 882289595669, Int.negSucc 653352864952, Int.negSucc 98074056939, Int.ofNat 690181448310, Int.negSucc 492925943983, Int.negSucc 17430942952, Int.ofNat 252270131006, Int.negSucc 202649111031,
    Int.ofNat 26387949738, Int.ofNat 68596591885, Int.negSucc 23975950838, Int.ofNat 9100696535, Int.negSucc 14973054713, Int.negSucc 9131819653, Int.ofNat 3893860508, Int.ofNat 1488179369,
    Int.ofNat 1939298211, Int.ofNat 610727712, Int.ofNat 118563484, Int.ofNat 38985581, Int.negSucc 8854444, Int.negSucc 437255, Int.negSucc 996208, Int.negSucc 188231,
    Int.negSucc 22004, Int.negSucc 4123, Int.negSucc 2414, Int.ofNat 1998, Int.negSucc 925, Int.ofNat 449, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 214423769924, Int.ofNat 383556283487, Int.negSucc 397108269945, Int.ofNat 316097981431, Int.negSucc 296049053363, Int.ofNat 171954823817, Int.negSucc 112730499536, Int.negSucc 57466140404,
    Int.ofNat 157553980468, Int.negSucc 358520347115, Int.ofNat 483440202690, Int.negSucc 664435543789, Int.ofNat 764909021295, Int.negSucc 834318209419, Int.ofNat 827695241586, Int.negSucc 687813569916,
    Int.ofNat 502231719572, Int.negSucc 145646756950, Int.negSucc 181315512449, Int.ofNat 561222389888, Int.negSucc 804480537554, Int.ofNat 857242291556, Int.negSucc 726457076209, Int.ofNat 299643816158,
    Int.ofNat 170379081474, Int.negSucc 632452599670, Int.ofNat 871494471600, Int.negSucc 687353780048, Int.ofNat 268722595273, Int.ofNat 317825032739, Int.negSucc 734459341736, Int.ofNat 647592746652,
    Int.negSucc 258156622337, Int.negSucc 260742966688, Int.ofNat 585592103195, Int.negSucc 351795528409, Int.negSucc 71280354926, Int.ofNat 230095672724, Int.negSucc 174610764633, Int.ofNat 23357887424,
    Int.ofNat 67097633551, Int.negSucc 24199429691, Int.ofNat 9100696535, Int.negSucc 15405903243, Int.negSucc 9633229462, Int.ofNat 3887176637, Int.ofNat 1506147886, Int.ofNat 2128026716,
    Int.ofNat 682282946, Int.ofNat 140841911, Int.ofNat 46281805, Int.negSucc 10165242, Int.negSucc 423416, Int.negSucc 1234021, Int.negSucc 236177, Int.negSucc 28647,
    Int.negSucc 6260, Int.negSucc 2211, Int.ofNat 2186, Int.negSucc 1291, Int.ofNat 637, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 280524280365, Int.ofNat 549898989294, Int.negSucc 575896941843, Int.ofNat 579487868002, Int.negSucc 613029396682, Int.ofNat 623762679588, Int.negSucc 648497281237, Int.ofNat 649738044769,
    Int.negSucc 639130852707, Int.ofNat 604993424201, Int.negSucc 526830096621, Int.ofNat 429077166214, Int.negSucc 262763145660, Int.ofNat 91545288553, Int.ofNat 139329354903, Int.negSucc 342338370486,
    Int.ofNat 539600133398, Int.negSucc 661879231025, Int.ofNat 674284121690, Int.negSucc 582544486648, Int.ofNat 331132670817, Int.negSucc 21653553494, Int.negSucc 326993769734, Int.ofNat 596806135345,
    Int.negSucc 664796544951, Int.ofNat 550257765979, Int.negSucc 196491459549, Int.negSucc 217926513806, Int.ofNat 509483193931, Int.negSucc 605971433267, Int.ofNat 351432283844, Int.ofNat 47090194788,
    Int.negSucc 338286519131, Int.ofNat 446077292560, Int.negSucc 213228767351, Int.negSucc 116833285953, Int.ofNat 202110768482, Int.negSucc 137517635315, Int.ofNat 18330005534, Int.ofNat 63849892096,
    Int.negSucc 24736166160, Int.ofNat 7770535990, Int.negSucc 14973054713, Int.negSucc 9633229462, Int.ofNat 3881546079, Int.ofNat 1512474257, Int.ofNat 2249437755, Int.ofNat 734430594,
    Int.ofNat 159111823, Int.ofNat 52604262, Int.negSucc 11302667, Int.negSucc 393330, Int.negSucc 1469011, Int.negSucc 285344, Int.negSucc 36374, Int.negSucc 8478,
    Int.negSucc 1705, Int.ofNat 2248, Int.negSucc 1731, Int.ofNat 869, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 136850663659, Int.negSucc 269772485452, Int.ofNat 253847061625, Int.negSucc 228511356213, Int.ofNat 190973874086, Int.negSucc 140162560263, Int.ofNat 77755511788, Int.ofNat 1408553213,
    Int.negSucc 88541432654, Int.ofNat 190505571527, Int.negSucc 290591332454, Int.ofNat 391832260052, Int.negSucc 472707863459, Int.ofNat 526610254028, Int.negSucc 535939115397, Int.ofNat 486314047001,
    Int.negSucc 376505646910, Int.ofNat 202947095098, Int.ofNat 12613862694, Int.negSucc 233444127921, Int.ofNat 429479515384, Int.negSucc 521689298170, Int.ofNat 510462301471, Int.negSucc 346587579909,
    Int.ofNat 85040404301, Int.ofNat 191764350635, Int.negSucc 428509694190, Int.ofNat 463123433031, Int.negSucc 341062278166, Int.ofNat 78023651917, Int.ofNat 223364379412, Int.negSucc 331362973700,
    Int.ofNat 290450637099, Int.negSucc 93999297648, Int.negSucc 142880410175, Int.ofNat 170345602353, Int.negSucc 96561226367, Int.ofNat 11545576246, Int.ofNat 58551635527, Int.negSucc 25229588334,
    Int.ofNat 5410341834, Int.negSucc 13721944236, Int.negSucc 9131819653, Int.ofNat 3887176637, Int.ofNat 1512474257, Int.ofNat 2291337387, Int.ofNat 761932208, Int.ofNat 171125844,
    Int.ofNat 57275475, Int.negSucc 12183346, Int.negSucc 356076, Int.negSucc 1681303, Int.negSucc 332043, Int.negSucc 44662, Int.negSucc 10583, Int.negSucc 912,
    Int.ofNat 2167, Int.negSucc 2232, Int.ofNat 1140, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 170810963043, Int.negSucc 343542966913, Int.ofNat 352478466030, Int.negSucc 363609945084, Int.ofNat 380894557764, Int.negSucc 395202581092, Int.ofNat 413286069833, Int.negSucc 419313740933,
    Int.ofNat 424539875311, Int.negSucc 405256074798, Int.ofNat 379140001741, Int.negSucc 315945006080, Int.ofNat 242654331748, Int.negSucc 127332121998, Int.ofNat 9805832317, Int.ofNat 135962034974,
    Int.negSucc 257369418829, Int.ofNat 368143000281, Int.negSucc 416693935859, Int.ofNat 404768901300, Int.negSucc 317418962241, Int.ofNat 151880988120, Int.ofNat 31168835799, Int.negSucc 235541054769,
    Int.ofNat 344613324821, Int.negSucc 374132411307, Int.ofNat 273168490750, Int.negSucc 72180820432, Int.negSucc 109427168573, Int.ofNat 269863035388, Int.negSucc 262647654583, Int.ofNat 144473472075,
    Int.negSucc 4493849682, Int.negSucc 144828680996, Int.ofNat 136639482650, Int.negSucc 57280049629, Int.ofNat 3610735848, Int.ofNat 51133142665, Int.negSucc 25219531468, Int.ofNat 2533014759,
    Int.negSucc 11790066549, Int.negSucc 8190372960, Int.ofNat 3893860508, Int.ofNat 1506147886, Int.ofNat 2249437755, Int.ofNat 761932208, Int.ofNat 175317767, Int.ofNat 59759254,
    Int.negSucc 12740542, Int.negSucc 322673, Int.negSucc 1850829, Int.negSucc 372124, Int.negSucc 52686, Int.negSucc 12406, Int.ofNat 83, Int.ofNat 1954,
    Int.negSucc 2765, Int.ofNat 1437, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 109354794380, Int.ofNat 229628351963, Int.negSucc 207693436318, Int.ofNat 207202050370, Int.negSucc 172341440001, Int.ofNat 157839350775, Int.negSucc 107096713663, Int.ofNat 75362132064,
    Int.negSucc 7709852377, Int.negSucc 41538226715, Int.ofNat 120239583647, Int.negSucc 178925996282, Int.ofNat 250308192188, Int.negSucc 297315205498, Int.ofNat 329170257512, Int.negSucc 333023389849,
    Int.ofNat 291014628348, Int.negSucc 228166303924, Int.ofNat 106213387521, Int.ofNat 6905808206, Int.negSucc 152162684930, Int.ofNat 241883973728, Int.negSucc 299601970024, Int.ofNat 280301398134,
    Int.negSucc 180593029063, Int.ofNat 60305855946, Int.ofNat 105712351203, Int.negSucc 188706208780, Int.ofNat 220866913538, Int.negSucc 165015739684, Int.ofNat 31100382333, Int.ofNat 51703962603,
    Int.negSucc 125421207942, Int.ofNat 102732014089, Int.negSucc 24432261855, Int.negSucc 4492179158, Int.ofNat 41966741564, Int.negSucc 24297458796, Int.negSucc 280098253, Int.negSucc 9389706635,
    Int.negSucc 6921554042, Int.ofNat 3874656853, Int.ofNat 1488179369, Int.ofNat 2128026716, Int.ofNat 734430594, Int.ofNat 171125844, Int.ofNat 59759254, Int.negSucc 12931225,
    Int.negSucc 303038, Int.negSucc 1960350, Int.negSucc 401572, Int.negSucc 59450, Int.negSucc 13830, Int.ofNat 1138, Int.ofNat 1649, Int.negSucc 3295,
    Int.ofNat 1743, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 82850809775, Int.ofNat 174216197852, Int.negSucc 174539621422, Int.ofNat 190237997222, Int.negSucc 199117162477, Int.ofNat 218097846483, Int.negSucc 232785476730, Int.ofNat 247998041991,
    Int.negSucc 262249732522, Int.ofNat 262924313327, Int.negSucc 266582515224, Int.ofNat 239802684959, Int.negSucc 221036737680, Int.ofNat 157784575712, Int.negSucc 110071643716, Int.ofNat 16407730258,
    Int.ofNat 50648271074, Int.negSucc 142778077298, Int.ofNat 197105468037, Int.negSucc 234371909502, Int.ofNat 234779726733, Int.negSucc 178102173755, Int.ofNat 113242424302, Int.ofNat 7651128933,
    Int.negSucc 86211278629, Int.ofNat 164121703594, Int.negSucc 176968703178, Int.ofNat 128273417706, Int.negSucc 69661024019, Int.negSucc 37689618633, Int.ofNat 76879879000, Int.negSucc 92833455116,
    Int.ofNat 70453600937, Int.negSucc 995939600, Int.negSucc 11582196250, Int.ofNat 31884326391, Int.negSucc 22246157013, Int.negSucc 2531761968, Int.negSucc 6780995900, Int.negSucc 5470790935,
    Int.ofNat 3795560549, Int.ofNat 1450053145, Int.ofNat 1939298211, Int.ofNat 682282946, Int.ofNat 159111823, Int.ofNat 57275475, Int.negSucc 12740542, Int.negSucc 303038,
    Int.negSucc 1998228, Int.negSucc 417185, Int.negSucc 63982, Int.negSucc 14794, Int.ofNat 2075, Int.ofNat 1321, Int.negSucc 3775, Int.ofNat 2034,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 90606547248, Int.negSucc 194595737866, Int.ofNat 176829748553, Int.negSucc 186038606506, Int.ofNat 161976751125, Int.negSucc 165376466059, Int.ofNat 132104850399, Int.negSucc 126678479078,
    Int.ofNat 81847775640, Int.negSucc 64646401127, Int.ofNat 9255767483, Int.ofNat 19819214817, Int.negSucc 77764244799, Int.ofNat 112402064524, Int.negSucc 155550355471, Int.ofNat 181280337482,
    Int.negSucc 186542794323, Int.ofNat 185359899265, Int.negSucc 138036831689, Int.ofNat 102082882807, Int.negSucc 17115319137, Int.negSucc 35915574685, Int.ofNat 105677963116, Int.negSucc 135949807985,
    Int.ofNat 132348120257, Int.negSucc 113948399187, Int.ofNat 39530900334, Int.ofNat 2062998612, Int.negSucc 63641148759, Int.ofNat 77534720487, Int.negSucc 57129756038, Int.ofNat 41753596570,
    Int.ofNat 12335065331, Int.negSucc 16592781819, Int.ofNat 21986937191, Int.negSucc 19117039632, Int.negSucc 3921376248, Int.negSucc 4234547083, Int.negSucc 3992555896, Int.ofNat 3627593611,
    Int.ofNat 1383458854, Int.ofNat 1701471677, Int.ofNat 610727712, Int.ofNat 140841911, Int.ofNat 52604262, Int.negSucc 12183346, Int.negSucc 322673, Int.negSucc 1960350,
    Int.negSucc 417185, Int.negSucc 65579, Int.negSucc 15277, Int.ofNat 2722, Int.ofNat 1045, Int.negSucc 4161, Int.ofNat 2283, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14325884279, Int.negSucc 40567753404, Int.ofNat 35110096890, Int.negSucc 52360960758, Int.ofNat 53994058005, Int.negSucc 74646780636, Int.ofNat 83248083606, Int.negSucc 103801481318,
    Int.ofNat 117696744930, Int.negSucc 132298842197, Int.ofNat 147299002907, Int.negSucc 147831915208, Int.ofNat 157009898620, Int.negSucc 135409226052, Int.ofNat 131002311636, Int.negSucc 84834236656,
    Int.ofNat 63141929035, Int.negSucc 2966773235, Int.negSucc 29593076765, Int.ofNat 77478307080, Int.negSucc 103316494123, Int.ofNat 108415484836, Int.negSucc 109561095319, Int.ofNat 64470159364,
    Int.negSucc 41291735665, Int.negSucc 17800047454, Int.ofNat 41668161905, Int.negSucc 58964745464, Int.ofNat 62414489261, Int.negSucc 26687610242, Int.ofNat 18437376602, Int.ofNat 16965778662,
    Int.negSucc 18889290972, Int.ofNat 13335627705, Int.negSucc 15220097215, Int.negSucc 4387312424, Int.negSucc 1989431043, Int.negSucc 2626026906, Int.ofNat 3357027626, Int.ofNat 1283689136,
    Int.ofNat 1436061180, Int.ofNat 526545195, Int.ofNat 118563484, Int.ofNat 46281805, Int.negSucc 11302667, Int.negSucc 356076, Int.negSucc 1850829, Int.negSucc 401572,
    Int.negSucc 63982, Int.negSucc 15277, Int.ofNat 2953, Int.ofNat 888, Int.negSucc 4410, Int.ofNat 2465, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59058586656, Int.ofNat 128320678667, Int.negSucc 118000435293, Int.ofNat 128694078754, Int.negSucc 116595997349, Int.ofNat 127163789952, Int.negSucc 110850988619, Int.ofNat 119383387519,
    Int.negSucc 96260729855, Int.ofNat 99810587634, Int.negSucc 68409597568, Int.ofNat 63959649876, Int.negSucc 26003039984, Int.ofNat 12372883817, Int.ofNat 25074606655, Int.negSucc 44920937855,
    Int.ofNat 69293028867, Int.negSucc 87390117795, Int.ofNat 85421724742, Int.negSucc 91926110241, Int.ofNat 60227625253, Int.negSucc 50783672772, Int.ofNat 5802223407, Int.ofNat 12461843436,
    Int.negSucc 39048143949, Int.ofNat 51971395955, Int.negSucc 39631980452, Int.ofNat 40482123345, Int.negSucc 6003407292, Int.ofNat 1712112454, Int.ofNat 15625892136, Int.negSucc 18450705969,
    Int.ofNat 6662954462, Int.negSucc 11033397339, Int.negSucc 4076210058, Int.negSucc 216087957, Int.negSucc 1475146363, Int.ofNat 2990397065, Int.ofNat 1151807318, Int.ofNat 1164816116,
    Int.ofNat 437028928, Int.ofNat 94767169, Int.ofNat 38985581, Int.negSucc 10165242, Int.negSucc 393330, Int.negSucc 1681303, Int.negSucc 372124, Int.negSucc 59450,
    Int.negSucc 14794, Int.ofNat 2722, Int.ofNat 888, Int.negSucc 4497, Int.ofNat 2562, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23969313830, Int.negSucc 34614114368, Int.ofNat 44631799118, Int.negSucc 28485515707, Int.ofNat 34482875770, Int.negSucc 16047691590, Int.ofNat 17114662928, Int.ofNat 2498975391,
    Int.negSucc 7079854333, Int.ofNat 25524240756, Int.negSucc 35540779662, Int.ofNat 48780306320, Int.negSucc 62233857126, Int.ofNat 64972310763, Int.negSucc 77710895888, Int.ofNat 65508398864,
    Int.negSucc 72228582021, Int.ofNat 45419314391, Int.negSucc 42445055362, Int.ofNat 9852040030, Int.ofNat 1596721422, Int.negSucc 23760491075, Int.ofNat 37053510435, Int.negSucc 34980655210,
    Int.ofNat 42666063438, Int.negSucc 18991073920, Int.ofNat 19131511786, Int.ofNat 4555892727, Int.negSucc 8202316290, Int.ofNat 11350123235, Int.negSucc 15839414719, Int.ofNat 2220300554,
    Int.negSucc 7067955343, Int.negSucc 3261262918, Int.ofNat 1005866856, Int.negSucc 597191039, Int.ofNat 2553089406, Int.ofNat 994909249, Int.ofNat 906905826, Int.ofNat 348978933,
    Int.ofNat 71748773, Int.ofNat 31418105, Int.negSucc 8854444, Int.negSucc 423416, Int.negSucc 1469011, Int.negSucc 332043, Int.negSucc 52686, Int.negSucc 13830,
    Int.ofNat 2075, Int.ofNat 1045, Int.negSucc 4410, Int.ofNat 2562, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19976066169, Int.negSucc 43634405505, Int.ofNat 41343129896, Int.negSucc 47220592620, Int.ofNat 45095716171, Int.negSucc 53465623601, Int.ofNat 49886791897, Int.negSucc 60347312141,
    Int.ofNat 53403495016, Int.negSucc 64630314264, Int.ofNat 52521943364, Int.negSucc 62225807227, Int.ofNat 44162312600, Int.negSucc 49535271229, Int.ofNat 27065791032, Int.negSucc 25915583118,
    Int.ofNat 4003504327, Int.ofNat 3712434339, Int.negSucc 17328178966, Int.ofNat 28609278854, Int.negSucc 27164955621, Int.ofNat 37014090498, Int.negSucc 20718164548, Int.ofNat 25151093702,
    Int.negSucc 4404051154, Int.ofNat 3019528519, Int.ofNat 7461952842, Int.negSucc 12160804801, Int.ofNat 6614449365, Int.negSucc 11981995072, Int.negSucc 199133844, Int.negSucc 3737290242,
    Int.negSucc 2244586180, Int.ofNat 1688989157, Int.negSucc 1747185, Int.ofNat 2082642686, Int.ofNat 824554054, Int.ofNat 676841764, Int.ofNat 267902674, Int.ofNat 51273378,
    Int.ofNat 24199852, Int.negSucc 7461302, Int.negSucc 437255, Int.negSucc 1234021, Int.negSucc 285344, Int.negSucc 44662, Int.negSucc 12406, Int.ofNat 1138,
    Int.ofNat 1321, Int.negSucc 4161, Int.ofNat 2465, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25501606726, Int.ofNat 39108756150, Int.negSucc 50402159430, Int.ofNat 37810175149, Int.negSucc 48263784724, Int.ofNat 34737711103, Int.negSucc 43673585838, Int.ofNat 29125441860,
    Int.negSucc 35454743401, Int.ofNat 20332881029, Int.negSucc 22796892364, Int.ofNat 8502085366, Int.negSucc 6183989805, Int.negSucc 4728892553, Int.ofNat 11706494819, Int.negSucc 15978347490,
    Int.ofNat 25914225808, Int.negSucc 21085345289, Int.ofNat 30862320152, Int.negSucc 17587389587, Int.ofNat 23869472279, Int.negSucc 7490018366, Int.ofNat 8474472700, Int.ofNat 2612736523,
    Int.negSucc 6207809675, Int.ofNat 6164854553, Int.negSucc 11813013830, Int.ofNat 2892274790, Int.negSucc 7863855017, Int.negSucc 1102287459, Int.negSucc 1273769519, Int.negSucc 1276763115,
    Int.ofNat 1919319913, Int.ofNat 340872436, Int.ofNat 1619503240, Int.ofNat 654065123, Int.ofNat 483438048, Int.ofNat 197543760, Int.ofNat 34402551, Int.ofNat 17793046,
    Int.negSucc 6074679, Int.negSucc 429862, Int.negSucc 996208, Int.negSucc 236177, Int.negSucc 36374, Int.negSucc 10583, Int.ofNat 83, Int.ofNat 1649,
    Int.negSucc 3775, Int.ofNat 2283, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3591499839, Int.negSucc 11177488274, Int.ofNat 6281442874, Int.negSucc 8729847914, Int.ofNat 3617451549, Int.negSucc 3891475633, Int.negSucc 623631291, Int.ofNat 3055186661,
    Int.negSucc 5946290591, Int.ofNat 11316791957, Int.negSucc 11364353218, Int.ofNat 19328441700, Int.negSucc 15377088037, Int.ofNat 24779049516, Int.negSucc 16324963726, Int.ofNat 25232248444,
    Int.negSucc 13232613245, Int.ofNat 19429910491, Int.negSucc 6834311857, Int.ofNat 8734869109, Int.ofNat 97946673, Int.negSucc 2573051276, Int.ofNat 4079506545, Int.negSucc 9320351874,
    Int.ofNat 3588214413, Int.negSucc 9087712455, Int.ofNat 665056413, Int.negSucc 4262487176, Int.negSucc 1089349260, Int.ofNat 289198613, Int.negSucc 513190025, Int.ofNat 1824865544,
    Int.ofNat 485173814, Int.ofNat 1198380055, Int.ofNat 495676494, Int.ofNat 329856391, Int.ofNat 139772009, Int.ofNat 21492660, Int.ofNat 12467449, Int.negSucc 4772017,
    Int.negSucc 401074, Int.negSucc 772585, Int.negSucc 188231, Int.negSucc 28647, Int.negSucc 8478, Int.negSucc 912, Int.ofNat 1954, Int.negSucc 3295,
    Int.ofNat 2034, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r2_e0_M : List (List Int) := bx_LL_4_r2_e0_p0 ++ bx_LL_4_r2_e0_p1 ++ bx_LL_4_r2_e0_p2 ++ bx_LL_4_r2_e0_p3 ++ bx_LL_4_r2_e0_p4 ++ bx_LL_4_r2_e0_p5 ++ bx_LL_4_r2_e0_p6
private def bx_LL_4_r2_e0 : List (List Int) × Nat := (bx_LL_4_r2_e0_M, 589313818787187)
private def bx_LL_4_r2 : List (List (List Int) × Nat) := [bx_LL_4_r2_e0]

private def bx_LL_4_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 366243954312617363, Int.negSucc 849428431388428159, Int.ofNat 1063507886967286297, Int.negSucc 1088611400667982146, Int.ofNat 751656565699996623, Int.negSucc 157170656057230774, Int.negSucc 395002160933379063, Int.ofNat 654138795072552575,
    Int.negSucc 591996309538793195, Int.ofNat 366233062488763030, Int.negSucc 154856109095241938, Int.ofNat 37501222347070277, Int.ofNat 1017213545358026, Int.negSucc 4857956069681418, Int.ofNat 2037695849780268, Int.negSucc 485014955623352,
    Int.ofNat 74815553297579, Int.negSucc 2691925086198, Int.ofNat 3487750274122, Int.negSucc 6916319014375, Int.ofNat 3850404441853, Int.negSucc 979509912619, Int.negSucc 2436750089810, Int.ofNat 4537117406797,
    Int.negSucc 3359191576468, Int.ofNat 408872814455, Int.ofNat 2555110020944, Int.negSucc 3807490275278, Int.ofNat 1847649867197, Int.ofNat 2161787799123, Int.negSucc 3502373810512, Int.ofNat 630397808200,
    Int.ofNat 2034113576627, Int.negSucc 1705335163714, Int.negSucc 156549378155, Int.ofNat 1360985118321, Int.negSucc 684046126458, Int.negSucc 729416556913, Int.ofNat 685403195391, Int.ofNat 330933598218,
    Int.negSucc 432431537327, Int.negSucc 159473417978, Int.ofNat 230216209730, Int.ofNat 91871814599, Int.negSucc 125476540485, Int.negSucc 57076418518, Int.ofNat 83178039435, Int.ofNat 27101449665,
    Int.negSucc 63574997393, Int.ofNat 2964869018, Int.ofNat 40111877073, Int.negSucc 20383627199, Int.negSucc 12063577727, Int.ofNat 16616894860, Int.negSucc 5459395093, Int.negSucc 2279204030,
    Int.ofNat 6026038595, Int.negSucc 4543224686, Int.negSucc 732773898, Int.ofNat 1176997444, Int.negSucc 491333309, Int.ofNat 1081176003, Int.ofNat 95387486, Int.negSucc 27888133,
    Int.negSucc 46206622, Int.negSucc 151105494, Int.negSucc 47167697, Int.negSucc 47877776, Int.negSucc 12615936, Int.negSucc 7727572, Int.negSucc 1778809, Int.negSucc 774391,
    Int.negSucc 156231, Int.negSucc 52125, Int.negSucc 9204, Int.negSucc 2490, Int.negSucc 378, Int.negSucc 92, Int.negSucc 11, Int.negSucc 3
],
  [
    Int.negSucc 849428431388428159, Int.ofNat 1887323817056940767, Int.negSucc 2203974928140336194, Int.ofNat 2135112706205121113, Int.negSucc 1390308879159087293, Int.ofNat 199088152717235085, Int.ofNat 859580117115892000, Int.negSucc 1323953474934371593,
    Int.ofNat 1166695096220065076, Int.negSucc 708211140240913331, Int.ofNat 293072440646091623, Int.negSucc 67745566012590024, Int.negSucc 3878943645607775, Int.ofNat 9776585746302091, Int.negSucc 3920855641589129, Int.ofNat 903317864506761,
    Int.negSucc 133894443310795, Int.ofNat 3025561008125, Int.negSucc 7066649401517, Int.ofNat 13887263391445, Int.negSucc 7697970644541, Int.ofNat 1990141007452, Int.ofNat 4858911142276, Int.negSucc 8989696200460,
    Int.ofNat 6689313448763, Int.negSucc 808430317957, Int.negSucc 5022024049788, Int.ofNat 7473003866760, Int.negSucc 3618876011768, Int.negSucc 4329852903426, Int.ofNat 6812593522411, Int.negSucc 1089370179996,
    Int.negSucc 4009905214694, Int.ofNat 3273732536445, Int.ofNat 451845870050, Int.negSucc 2696281166068, Int.ofNat 1164259931977, Int.ofNat 1487506116837, Int.negSucc 1221474123681, Int.negSucc 690265049391,
    Int.ofNat 791377449822, Int.ofNat 335664592147, Int.negSucc 431418778909, Int.negSucc 194405988241, Int.ofNat 236795991781, Int.ofNat 122417323195, Int.negSucc 154557039491, Int.negSucc 60299353471,
    Int.ofNat 115677226689, Int.negSucc 2704146866, Int.negSucc 69815487846, Int.ofNat 41010482027, Int.ofNat 15602533441, Int.negSucc 37031477923, Int.ofNat 16323052723, Int.ofNat 10691394888,
    Int.negSucc 12682601784, Int.ofNat 4054962005, Int.negSucc 2082766422, Int.negSucc 2244417526, Int.ofNat 3263082269, Int.negSucc 8907013, Int.ofNat 775627792, Int.ofNat 42815157,
    Int.negSucc 332390209, Int.negSucc 124397460, Int.negSucc 188845105, Int.negSucc 53573696, Int.negSucc 40840936, Int.negSucc 10043051, Int.negSucc 5111491, Int.negSucc 1100704,
    Int.negSucc 415840, Int.negSucc 78469, Int.negSucc 23353, Int.negSucc 3838, Int.negSucc 965, Int.negSucc 132, Int.negSucc 34, Int.negSucc 3
],
  [
    Int.ofNat 1063507886967286297, Int.negSucc 2203974928140336194, Int.ofNat 2250910218508662768, Int.negSucc 1906000785008881325, Int.ofNat 1019306993028021740, Int.ofNat 135636487140534310, Int.negSucc 1043844593142025906, Int.ofNat 1352151158588558446,
    Int.negSucc 1107024827240904108, Int.ofNat 635396941024862344, Int.negSucc 245665660767651546, Int.ofNat 48006864303986064, Int.ofNat 8494606403957063, Int.negSucc 9719136139053710, Int.ofNat 3441586850860870, Int.negSucc 717565831361482,
    Int.ofNat 93362837626493, Int.ofNat 2076608292854, Int.ofNat 7578928458429, Int.negSucc 13865865462593, Int.ofNat 7105952764507, Int.negSucc 1361073073486, Int.negSucc 5372583689071, Int.ofNat 9153817522572,
    Int.negSucc 6377497074499, Int.ofNat 349292128968, Int.ofNat 5428736741300, Int.negSucc 7563012104703, Int.ofNat 3273769135458, Int.ofNat 4683281444252, Int.negSucc 6896731530244, Int.ofNat 911682753913,
    Int.ofNat 4204574113143, Int.negSucc 3275465749102, Int.negSucc 488687394620, Int.ofNat 2742324924127, Int.negSucc 1251875939501, Int.negSucc 1523312412629, Int.ofNat 1313496623250, Int.ofNat 713478775244,
    Int.negSucc 839214833616, Int.negSucc 348771134219, Int.ofNat 447811691355, Int.ofNat 199283507587, Int.negSucc 243752551166, Int.negSucc 122849571065, Int.ofNat 162383977204, Int.ofNat 59952564567,
    Int.negSucc 125950094649, Int.ofNat 2144172433, Int.ofNat 81098046725, Int.negSucc 39092391236, Int.negSucc 25627962376, Int.ofNat 33247384424, Int.negSucc 10035033282, Int.negSucc 5085783598,
    Int.ofNat 11933569460, Int.negSucc 8900487348, Int.negSucc 1574157789, Int.ofNat 2444602494, Int.negSucc 945408110, Int.ofNat 2121574064, Int.ofNat 191609202, Int.negSucc 73363854,
    Int.negSucc 95025942, Int.negSucc 300002602, Int.negSucc 93262306, Int.negSucc 93546534, Int.negSucc 24591716, Int.negSucc 14937326, Int.negSucc 3429870, Int.negSucc 1482647,
    Int.negSucc 298265, Int.negSucc 98875, Int.negSucc 17399, Int.negSucc 4682, Int.negSucc 708, Int.negSucc 173, Int.negSucc 20, Int.negSucc 6
],
  [
    Int.negSucc 1088611400667982146, Int.ofNat 2135112706205121113, Int.negSucc 1906000785008881325, Int.ofNat 1314043889218027095, Int.negSucc 369490243084379475, Int.negSucc 626172481750783973, Int.ofNat 1265085007598566713, Int.negSucc 1342004970391193937,
    Int.ofNat 987506541829141050, Int.negSucc 516797992135746095, Int.ofNat 175594425301916367, Int.negSucc 21534608345024823, Int.negSucc 13499943719447737, Int.ofNat 8999198122748831, Int.negSucc 2634917026204525, Int.ofNat 456887996075511,
    Int.negSucc 43939138354002, Int.negSucc 7066663599882, Int.negSucc 8838035374345, Int.ofNat 13837476476296, Int.negSucc 6447491405631, Int.ofNat 801708964254, Int.ofNat 5814810287373, Int.negSucc 9077079973106,
    Int.ofNat 5955602999296, Int.ofNat 136068387306, Int.negSucc 5630662836994, Int.ofNat 7313376636698, Int.negSucc 2744140758271, Int.negSucc 5031266742440, Int.ofNat 6561153609721, Int.negSucc 373156912680,
    Int.negSucc 4271601996133, Int.ofNat 2989292445065, Int.ofNat 805833556710, Int.negSucc 2739891940061, Int.ofNat 927280079935, Int.ofNat 1626174904013, Int.negSucc 1103748271688, Int.negSucc 800660508718,
    Int.ofNat 738264954349, Int.ofNat 398446373853, Int.negSucc 405320938823, Int.negSucc 226571766963, Int.ofNat 222153579115, Int.ofNat 140467835567, Int.negSucc 146609120550, Int.negSucc 72568888443,
    Int.ofNat 113268543683, Int.ofNat 5746797679, Int.negSucc 71464950393, Int.ofNat 36825148337, Int.ofNat 18384832505, Int.negSucc 36443065504, Int.ofNat 14903305759, Int.ofNat 11490253169,
    Int.negSucc 12818841204, Int.ofNat 3581006663, Int.negSucc 1691556427, Int.negSucc 2223103978, Int.ofNat 3252314654, Int.ofNat 28372242, Int.ofNat 704823343, Int.ofNat 33715628,
    Int.negSucc 339472670, Int.negSucc 124343194, Int.negSucc 182588861, Int.negSucc 51523828, Int.negSucc 38528900, Int.negSucc 9429665, Int.negSucc 4727072, Int.negSucc 1012490,
    Int.negSucc 377402, Int.negSucc 70774, Int.negSucc 20807, Int.negSucc 3393, Int.negSucc 847, Int.negSucc 114, Int.negSucc 29, Int.negSucc 2
],
  [
    Int.ofNat 751656565699996623, Int.negSucc 1390308879159087293, Int.ofNat 1019306993028021740, Int.negSucc 369490243084379475, Int.negSucc 435855285198586560, Int.ofNat 1116381637550302023, Int.negSucc 1401760837462230888, Int.ofNat 1233188958973090305,
    Int.negSucc 797572210395111167, Int.ofNat 364759568849120783, Int.negSucc 97086645630435164, Int.negSucc 3564327247295054, Int.ofNat 16128058020900477, Int.negSucc 7211822286766815, Int.ofNat 1611091823716587, Int.negSucc 199370253791378,
    Int.ofNat 6371338937357, Int.ofNat 8270920583382, Int.ofNat 11062951804459, Int.negSucc 13488411151744, Int.ofNat 5150587637701, Int.ofNat 390684311228, Int.negSucc 6719691271438, Int.ofNat 9172181789345,
    Int.negSucc 5225853529448, Int.negSucc 1041059771386, Int.ofNat 6256887693153, Int.negSucc 7242287429290, Int.ofNat 1951128773408, Int.ofNat 5645898103010, Int.negSucc 6430920547268, Int.negSucc 136648433750,
    Int.ofNat 4519803740432, Int.negSucc 2813880698844, Int.negSucc 994203663896, Int.ofNat 2752734626118, Int.negSucc 888037035829, Int.negSucc 1687990387085, Int.ofNat 1121904353824, Int.ofNat 855172100324,
    Int.negSucc 749281817423, Int.negSucc 432448150793, Int.ofNat 403167538440, Int.ofNat 243060799536, Int.negSucc 218727123720, Int.negSucc 147433751042, Int.ofNat 148490277812, Int.ofNat 76540500582,
    Int.negSucc 121055364266, Int.negSucc 9166041489, Int.ofNat 82962747765, Int.negSucc 33807109889, Int.negSucc 29854974713, Int.ofNat 33050316872, Int.negSucc 7372071133, Int.negSucc 6597900705,
    Int.ofNat 11509859826, Int.negSucc 8314840781, Int.negSucc 1874370408, Int.ofNat 2695985769, Int.negSucc 832834299, Int.ofNat 1996287606, Int.ofNat 191867753, Int.negSucc 123092235,
    Int.negSucc 102434949, Int.negSucc 292761810, Int.negSucc 89952335, Int.negSucc 87096088, Int.negSucc 22734621, Int.negSucc 13467682, Int.negSucc 3069134, Int.negSucc 1298858,
    Int.negSucc 259027, Int.negSucc 84220, Int.negSucc 14668, Int.negSucc 3884, Int.negSucc 578, Int.negSucc 141, Int.negSucc 16, Int.negSucc 5
],
  [
    Int.negSucc 157170656057230774, Int.ofNat 199088152717235085, Int.ofNat 135636487140534310, Int.negSucc 626172481750783973, Int.ofNat 1116381637550302023, Int.negSucc 1398896923561699435, Int.ofNat 1342956555213758901, Int.negSucc 996754326352839811,
    Int.ofNat 553291846767156289, Int.negSucc 205471074462556761, Int.ofNat 28264866863350031, Int.ofNat 19634374800915410, Int.negSucc 14715775399271657, Int.ofNat 4532439292846095, Int.negSucc 631359302497257, Int.ofNat 28962533467716,
    Int.ofNat 7971155239687, Int.negSucc 5962754689976, Int.negSucc 13673442426595, Int.ofNat 12592768230662, Int.negSucc 3671672313036, Int.negSucc 1459296542248, Int.ofNat 7411446192485, Int.negSucc 8817282104933,
    Int.ofNat 4253396072507, Int.ofNat 1973306982922, Int.negSucc 6584697861287, Int.ofNat 6675486426365, Int.negSucc 902971396514, Int.negSucc 6187411476327, Int.ofNat 5790147404820, Int.ofNat 1039839769602,
    Int.negSucc 4606256029269, Int.ofNat 2320927911207, Int.ofNat 1460729477294, Int.negSucc 2727758611139, Int.ofNat 433866189579, Int.ofNat 1843465865057, Int.negSucc 836046957224, Int.negSucc 992577039102,
    Int.ofNat 609502929237, Int.ofNat 510880457351, Int.negSucc 340986753078, Int.negSucc 284422433210, Int.ofNat 186654074517, Int.ofNat 173109382370, Int.negSucc 127133098669, Int.negSucc 95508943088,
    Int.ofNat 106126331844, Int.ofNat 22401337437, Int.negSucc 73436235865, Int.ofNat 27976699515, Int.ofNat 23527711487, Int.negSucc 34746242593, Int.ofNat 11966400754, Int.ofNat 12863484512,
    Int.negSucc 12941479781, Int.ofNat 2641762436, Int.negSucc 932189079, Int.negSucc 2152491360, Int.ofNat 3205668110, Int.ofNat 95565819, Int.ofNat 568089159, Int.ofNat 15029742,
    Int.negSucc 350077018, Int.negSucc 123575034, Int.negSucc 170124271, Int.negSucc 47510830, Int.negSucc 34197818, Int.negSucc 8289636, Int.negSucc 4031711, Int.negSucc 854174,
    Int.negSucc 309922, Int.negSucc 57385, Int.negSucc 16464, Int.negSucc 2642, Int.negSucc 650, Int.negSucc 85, Int.negSucc 22, Int.negSucc 1
],
  [
    Int.negSucc 395002160933379063, Int.ofNat 859580117115892000, Int.negSucc 1043844593142025906, Int.ofNat 1265085007598566713, Int.negSucc 1401760837462230888, Int.ofNat 1342956555213758901, Int.negSucc 1066642006454847868, Int.ofNat 669142738654088439,
    Int.negSucc 303020177963684261, Int.ofNat 73077913347006195, Int.ofNat 15466079001300920, Int.negSucc 23100982821214004, Int.ofNat 9835584892538262, Int.negSucc 1794739172622815, Int.ofNat 2707266795738, Int.ofNat 13739898787603,
    Int.negSucc 4542813611921, Int.ofNat 1904862446240, Int.ofNat 16217263726858, Int.negSucc 10856366385018, Int.ofNat 1637571444473, Int.ofNat 3029522050638, Int.negSucc 8391960717503, Int.ofNat 8485649154567,
    Int.negSucc 2977814136144, Int.negSucc 3208678558145, Int.ofNat 7161152970738, Int.negSucc 6190115861739, Int.negSucc 345817280644, Int.ofNat 6799884103240, Int.negSucc 5226378672946, Int.negSucc 1813487697313,
    Int.ofNat 4719973762557, Int.negSucc 1894640470576, Int.negSucc 1736657564241, Int.ofNat 2606039870730, Int.negSucc 253144747468, Int.negSucc 1859600271788, Int.ofNat 748740813803, Int.ofNat 1040499008845,
    Int.negSucc 561349630366, Int.negSucc 548361526685, Int.ofNat 308488622897, Int.ofNat 304414384140, Int.negSucc 166734871950, Int.negSucc 182298992508, Int.ofNat 119292633740, Int.ofNat 101355333616,
    Int.negSucc 108773043378, Int.negSucc 27488752480, Int.ofNat 83520283972, Int.negSucc 24300840541, Int.negSucc 35886026839, Int.ofNat 31959627181, Int.negSucc 2963763068, Int.negSucc 8862253481,
    Int.ofNat 10597206069, Int.negSucc 7261394228, Int.negSucc 2287668149, Int.ofNat 3046651633, Int.negSucc 645496201, Int.ofNat 1780092610, Int.ofNat 185372908, Int.negSucc 195962567,
    Int.negSucc 113263447, Int.negSucc 278919291, Int.negSucc 84189896, Int.negSucc 76952323, Int.negSucc 19850710, Int.negSucc 11281732, Int.negSucc 2538030, Int.negSucc 1036760,
    Int.negSucc 203694, Int.negSucc 64121, Int.negSucc 10969, Int.negSucc 2829, Int.negSucc 410, Int.negSucc 100, Int.negSucc 10, Int.negSucc 3
],
  [
    Int.ofNat 654138795072552575, Int.negSucc 1323953474934371593, Int.ofNat 1352151158588558446, Int.negSucc 1342004970391193937, Int.ofNat 1233188958973090305, Int.negSucc 996754326352839811, Int.ofNat 669142738654088439, Int.negSucc 342221330503271005,
    Int.ofNat 106243227786844606, Int.ofNat 6853096847433360, Int.negSucc 29442470837582088, Int.ofNat 16563196196135778, Int.negSucc 4062653574976063, Int.negSucc 5811919035069, Int.ofNat 143703156678636, Int.ofNat 26062501304652,
    Int.ofNat 3533016611675, Int.ofNat 1364331429593, Int.negSucc 17927185370348, Int.ofNat 7988654878330, Int.ofNat 494094217660, Int.negSucc 4324877159956, Int.ofNat 8899480857193, Int.negSucc 7404896040231,
    Int.ofNat 1329814144329, Int.ofNat 4406659088574, Int.negSucc 7272721854424, Int.ofNat 5007270814947, Int.ofNat 1880600024553, Int.negSucc 7197182798872, Int.ofNat 4067473044709, Int.ofNat 2964940240990,
    Int.negSucc 4621472174256, Int.ofNat 1146994942698, Int.ofNat 2254967184584, Int.negSucc 2473442128263, Int.negSucc 310407167506, Int.ofNat 2005933793911, Int.negSucc 378136544492, Int.negSucc 1194129415128,
    Int.ofNat 371173848907, Int.ofNat 638173860268, Int.negSucc 219161622960, Int.negSucc 350732688305, Int.ofNat 120284068611, Int.ofNat 211246383129, Int.negSucc 90134708305, Int.negSucc 124623710380,
    Int.ofNat 90020821082, Int.ofNat 45947459153, Int.negSucc 73053686432, Int.ofNat 13928898243, Int.ofNat 30019303917, Int.negSucc 31019193864, Int.ofNat 7430636236, Int.ofNat 14342862963,
    Int.negSucc 12769959147, Int.ofNat 1285459886, Int.ofNat 134160492, Int.negSucc 1985490823, Int.ofNat 3079012208, Int.ofNat 177290649, Int.ofNat 376858013, Int.negSucc 13411814,
    Int.negSucc 357854211, Int.negSucc 120891321, Int.negSucc 151763638, Int.negSucc 41749112, Int.negSucc 28403354, Int.negSucc 6784186, Int.negSucc 3153570, Int.negSucc 656906,
    Int.negSucc 228868, Int.negSucc 41544, Int.negSucc 11495, Int.negSucc 1797, Int.negSucc 434, Int.negSucc 54, Int.negSucc 15, Int.negSucc 1
]
]

private def bx_LL_4_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 591996309538793195, Int.ofNat 1166695096220065076, Int.negSucc 1107024827240904108, Int.ofNat 987506541829141050, Int.negSucc 797572210395111167, Int.ofNat 553291846767156289, Int.negSucc 303020177963684261, Int.ofNat 106243227786844606,
    Int.ofNat 2419945968182058, Int.negSucc 32455407805325677, Int.ofNat 22263148545392613, Int.negSucc 6950190017737443, Int.ofNat 170330158688601, Int.ofNat 470222144422022, Int.ofNat 18644476965599, Int.negSucc 51672833243644,
    Int.negSucc 15348262932259, Int.negSucc 6931691311063, Int.ofNat 18793389512478, Int.negSucc 4069579168383, Int.negSucc 2672164768927, Int.ofNat 5831317597149, Int.negSucc 9371966724863, Int.ofNat 6181837546304,
    Int.ofNat 467222776423, Int.negSucc 5617388637796, Int.ofNat 7322856127839, Int.negSucc 3817032411634, Int.negSucc 3396930684098, Int.ofNat 7327750004657, Int.negSucc 2855216630311, Int.negSucc 3775507585466,
    Int.ofNat 4322298228556, Int.negSucc 436001818701, Int.negSucc 2482041667087, Int.ofNat 2092965000312, Int.ofNat 617845015176, Int.negSucc 1872413937704, Int.ofNat 159255485821, Int.ofNat 1174990617917,
    Int.negSucc 240696557172, Int.negSucc 649150509687, Int.ofNat 143670864801, Int.ofNat 359672985093, Int.negSucc 77329110585, Int.negSucc 215030802250, Int.ofNat 68181967337, Int.ofNat 128187008206,
    Int.negSucc 83898081154, Int.negSucc 50785110696, Int.ofNat 79037685445, Int.negSucc 10153567356, Int.negSucc 41936731545, Int.ofNat 28976218242, Int.ofNat 2916503557, Int.negSucc 11433238348,
    Int.ofNat 8965030684, Int.negSucc 5676677781, Int.negSucc 2682438062, Int.ofNat 3396040820, Int.negSucc 393171696, Int.ofNat 1470009342, Int.ofNat 163841984, Int.negSucc 277597258,
    Int.negSucc 125019018, Int.negSucc 256724922, Int.negSucc 75796025, Int.negSucc 64063935, Int.negSucc 16251379, Int.negSucc 8720160, Int.negSucc 1925302, Int.negSucc 748409,
    Int.negSucc 143867, Int.negSucc 43276, Int.negSucc 7209, Int.negSucc 1797, Int.negSucc 250, Int.negSucc 62, Int.negSucc 6, Int.negSucc 2
],
  [
    Int.ofNat 366233062488763030, Int.negSucc 708211140240913331, Int.ofNat 635396941024862344, Int.negSucc 516797992135746095, Int.ofNat 364759568849120783, Int.negSucc 205471074462556761, Int.ofNat 73077913347006195, Int.ofNat 6853096847433360,
    Int.negSucc 32455407805325677, Int.ofNat 24491499138287186, Int.negSucc 9038296607511500, Int.ofNat 495691914896497, Int.ofNat 884287866463580, Int.negSucc 99156953941532, Int.negSucc 154522544844602, Int.ofNat 7933040025794,
    Int.ofNat 25903587577966, Int.ofNat 17430991403588, Int.negSucc 16655135529156, Int.negSucc 1049473240156, Int.ofNat 4454452923873, Int.negSucc 6877182666979, Int.ofNat 9026942656885, Int.negSucc 3982569257175,
    Int.negSucc 2603261250371, Int.ofNat 6600461761027, Int.negSucc 6718766092528, Int.ofNat 1831037685483, Int.ofNat 5064823572065, Int.negSucc 7047744439207, Int.ofNat 1106604354009, Int.ofNat 4817202140053,
    Int.negSucc 3786595732565, Int.negSucc 502542001700, Int.ofNat 2850018200822, Int.negSucc 1764896600889, Int.negSucc 1191602487065, Int.ofNat 1906779301078, Int.ofNat 263422309322, Int.negSucc 1276170859845,
    Int.ofNat 6345623386, Int.ofNat 713172381629, Int.negSucc 27004766811, Int.negSucc 391848962796, Int.ofNat 15792470912, Int.ofNat 237115019204, Int.negSucc 30444654313, Int.negSucc 150509676081,
    Int.ofNat 60192134598, Int.ofNat 72549216966, Int.negSucc 66552639498, Int.negSucc 5047480892, Int.ofNat 36039270932, Int.negSucc 24248894226, Int.ofNat 1444050074, Int.ofNat 15222648727,
    Int.negSucc 11947593351, Int.negSucc 349272569, Int.ofNat 1385569955, Int.negSucc 1675081824, Int.ofNat 2822208011, Int.ofNat 250341624, Int.ofNat 151360387, Int.negSucc 50092577,
    Int.negSucc 355245169, Int.negSucc 114833107, Int.negSucc 128410791, Int.negSucc 34639304, Int.negSucc 21892321, Int.negSucc 5123192, Int.negSucc 2242513, Int.negSucc 456181,
    Int.negSucc 150520, Int.negSucc 26568, Int.negSucc 7011, Int.negSucc 1055, Int.negSucc 252, Int.negSucc 29, Int.negSucc 9, Int.negSucc 0
],
  [
    Int.negSucc 154856109095241938, Int.ofNat 293072440646091623, Int.negSucc 245665660767651546, Int.ofNat 175594425301916367, Int.negSucc 97086645630435164, Int.ofNat 28264866863350031, Int.ofNat 15466079001300920, Int.negSucc 29442470837582088,
    Int.ofNat 22263148545392613, Int.negSucc 9038296607511500, Int.ofNat 666922044340992, Int.ofNat 1168288188242168, Int.negSucc 275806492939920, Int.negSucc 248954294175950, Int.ofNat 87488044516023, Int.ofNat 56582846209896,
    Int.negSucc 10005665282251, Int.negSucc 29462780014835, Int.ofNat 9553157190606, Int.ofNat 5929699572525, Int.negSucc 5294634010997, Int.ofNat 7790956054154, Int.negSucc 8187806693580, Int.ofNat 1630888191291,
    Int.ofNat 4435859408249, Int.negSucc 7098970380973, Int.ofNat 5671901640150, Int.ofNat 110830809896, Int.negSucc 6250824938463, Int.ofNat 6099337143881, Int.ofNat 704267343466, Int.negSucc 5196114062214,
    Int.ofNat 2826120188688, Int.ofNat 1373983799495, Int.negSucc 2816194355107, Int.ofNat 1053691109140, Int.ofNat 1535763990668, Int.negSucc 1518488987231, Int.negSucc 594601131239, Int.ofNat 1115665228855,
    Int.ofNat 206905672159, Int.negSucc 656471327047, Int.negSucc 93119423289, Int.ofNat 368630546477, Int.ofNat 51322613005, Int.negSucc 224278227295, Int.negSucc 7657646957, Int.ofNat 145542989061,
    Int.negSucc 42074538708, Int.negSucc 74064763082, Int.ofNat 65070279830, Int.ofNat 7950887425, Int.negSucc 45260053084, Int.ofNat 23101558096, Int.ofNat 9495094049, Int.negSucc 13624598181,
    Int.ofNat 6462400476, Int.negSucc 3571441470, Int.negSucc 2888167085, Int.ofNat 3615188998, Int.negSucc 104358178, Int.ofNat 1075949856, Int.ofNat 120230568, Int.negSucc 349969481,
    Int.negSucc 134123155, Int.negSucc 225317085, Int.negSucc 64860506, Int.negSucc 49755484, Int.negSucc 12344835, Int.negSucc 6157141, Int.negSucc 1325258, Int.negSucc 483227,
    Int.negSucc 90166, Int.negSucc 25583, Int.negSucc 4106, Int.negSucc 986, Int.negSucc 128, Int.negSucc 34, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.ofNat 37501222347070277, Int.negSucc 67745566012590024, Int.ofNat 48006864303986064, Int.negSucc 21534608345024823, Int.negSucc 3564327247295054, Int.ofNat 19634374800915410, Int.negSucc 23100982821214004, Int.ofNat 16563196196135778,
    Int.negSucc 6950190017737443, Int.ofNat 495691914896497, Int.ofNat 1168288188242168, Int.negSucc 361334028086151, Int.negSucc 296747535551518, Int.ofNat 180300382563040, Int.ofNat 63718269716716, Int.negSucc 57062766506388,
    Int.negSucc 27874928812490, Int.ofNat 28936181093504, Int.ofNat 3007353130487, Int.negSucc 8864100188369, Int.ofNat 5385081164688, Int.negSucc 8254883944399, Int.ofNat 6226911810129, Int.ofNat 1505981221881,
    Int.negSucc 6240702322147, Int.ofNat 7094878653788, Int.negSucc 3945765634501, Int.negSucc 2584786973262, Int.ofNat 7203575834202, Int.negSucc 4649436755782, Int.negSucc 2658546048022, Int.ofNat 5501670799802,
    Int.negSucc 1733440150781, Int.negSucc 2212334287698, Int.ofNat 2755814468365, Int.negSucc 521479930667, Int.negSucc 1906096958280, Int.ofNat 1331004943806, Int.ofNat 956620787240, Int.negSucc 1070656294871,
    Int.negSucc 436688515588, Int.ofNat 639995529080, Int.ofNat 217067107837, Int.negSucc 358257791564, Int.negSucc 118959523127, Int.ofNat 224008294768, Int.ofNat 49951262286, Int.negSucc 157832419006,
    Int.ofNat 14440519568, Int.ofNat 94415506463, Int.negSucc 50149509396, Int.negSucc 26680879503, Int.ofNat 38952861445, Int.negSucc 13917734389, Int.negSucc 5357089976, Int.ofNat 14671249896,
    Int.negSucc 10152386796, Int.negSucc 1989723018, Int.ofNat 2624644173, Int.negSucc 1203249806, Int.ofNat 2399001487, Int.ofNat 287159451, Int.negSucc 78626602, Int.negSucc 90466184,
    Int.negSucc 335768232, Int.negSucc 104177314, Int.negSucc 101810548, Int.negSucc 26801144, Int.negSucc 15480800, Int.negSucc 3526151, Int.negSucc 1431954, Int.negSucc 282224,
    Int.negSucc 86959, Int.negSucc 14779, Int.negSucc 3687, Int.negSucc 524, Int.negSucc 126, Int.negSucc 12, Int.negSucc 4, Int.negSucc 0
],
  [
    Int.ofNat 1017213545358026, Int.negSucc 3878943645607775, Int.ofNat 8494606403957063, Int.negSucc 13499943719447737, Int.ofNat 16128058020900477, Int.negSucc 14715775399271657, Int.ofNat 9835584892538262, Int.negSucc 4062653574976063,
    Int.ofNat 170330158688601, Int.ofNat 884287866463580, Int.negSucc 275806492939920, Int.negSucc 296747535551518, Int.ofNat 220691716821838, Int.ofNat 56055233358710, Int.negSucc 99011572609956, Int.negSucc 10585499378189,
    Int.ofNat 49118611192675, Int.negSucc 9480126992907, Int.negSucc 13547014703871, Int.ofNat 7306278960747, Int.negSucc 4959565076814, Int.ofNat 8231914963671, Int.negSucc 3307374110439, Int.negSucc 4331883785015,
    Int.ofNat 6997437397873, Int.negSucc 6089198238408, Int.ofNat 1576658490244, Int.ofNat 4653155111961, Int.negSucc 7061937353025, Int.ofNat 2358532292003, Int.ofNat 4426340113847, Int.negSucc 4867850679322,
    Int.ofNat 174430939859, Int.ofNat 2870402005877, Int.negSucc 2269153239597, Int.negSucc 411481053519, Int.ofNat 2101801035646, Int.negSucc 667410738563, Int.negSucc 1289818858224, Int.ofNat 722680553698,
    Int.ofNat 677334923746, Int.negSucc 481073476860, Int.negSucc 354566721554, Int.ofNat 282670245533, Int.ofNat 196889134588, Int.negSucc 182988924194, Int.negSucc 98967382860, Int.ofNat 137231964170,
    Int.ofNat 15732277545, Int.negSucc 88564565502, Int.ofNat 38429074918, Int.ofNat 27169045842, Int.negSucc 42560157002, Int.ofNat 13905153084, Int.ofNat 15318776034, Int.negSucc 14583657545,
    Int.ofNat 3189709368, Int.negSucc 1105698651, Int.negSucc 2739008372, Int.ofNat 3573120022, Int.ofNat 168883518, Int.ofNat 629164463, Int.ofNat 53232471, Int.negSucc 394867226,
    Int.negSucc 136479756, Int.negSucc 185724246, Int.negSucc 51964478, Int.negSucc 35581943, Int.negSucc 8579762, Int.negSucc 3917470, Int.negSucc 815498, Int.negSucc 274847,
    Int.negSucc 49306, Int.negSucc 13036, Int.negSucc 1987, Int.negSucc 464, Int.negSucc 54, Int.negSucc 16, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4857956069681418, Int.ofNat 9776585746302091, Int.negSucc 9719136139053710, Int.ofNat 8999198122748831, Int.negSucc 7211822286766815, Int.ofNat 4532439292846095, Int.negSucc 1794739172622815, Int.negSucc 5811919035069,
    Int.ofNat 470222144422022, Int.negSucc 99156953941532, Int.negSucc 248954294175950, Int.ofNat 180300382563040, Int.ofNat 56055233358710, Int.negSucc 114810346143231, Int.ofNat 6597641656517, Int.ofNat 61441380535716,
    Int.negSucc 27045899523529, Int.negSucc 15298378362881, Int.ofNat 14198290432924, Int.negSucc 3440447792333, Int.ofNat 5940462766443, Int.negSucc 7310774820756, Int.negSucc 626069325517, Int.ofNat 6882404617523,
    Int.negSucc 7119359548844, Int.ofNat 4492904778126, Int.ofNat 1012243604131, Int.negSucc 6424162903604, Int.ofNat 6220166054220, Int.ofNat 104333230509, Int.negSucc 5549099236552, Int.ofNat 3855770474387,
    Int.ofNat 1168404606168, Int.negSucc 3100910352956, Int.ofNat 1597502800343, Int.ofNat 977132963702, Int.negSucc 1991406853295, Int.ofNat 231020113361, Int.ofNat 1395596984796, Int.negSucc 465378208111,
    Int.negSucc 797814724756, Int.ofNat 337975535334, Int.ofNat 435279599950, Int.negSucc 204363134036, Int.negSucc 245957478507, Int.ofNat 145113223448, Int.ofNat 133487146207, Int.negSucc 128547399328,
    Int.negSucc 42008612849, Int.ofNat 99973905820, Int.negSucc 22373442673, Int.negSucc 45737169367, Int.ofNat 35891963117, Int.negSucc 813070305, Int.negSucc 11687936783, Int.ofNat 12024908078,
    Int.negSucc 7264252747, Int.negSucc 3237874121, Int.ofNat 3592675623, Int.negSucc 611814167, Int.ofNat 1810210375, Int.ofNat 264408426, Int.negSucc 276826284, Int.negSucc 126601846,
    Int.negSucc 296553924, Int.negSucc 88574494, Int.negSucc 74511948, Int.negSucc 19030747, Int.negSucc 9892952, Int.negSucc 2175845, Int.negSucc 807504, Int.negSucc 152727,
    Int.negSucc 43323, Int.negSucc 7001, Int.negSucc 1648, Int.negSucc 215, Int.negSucc 56, Int.negSucc 4, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 2037695849780268, Int.negSucc 3920855641589129, Int.ofNat 3441586850860870, Int.negSucc 2634917026204525, Int.ofNat 1611091823716587, Int.negSucc 631359302497257, Int.ofNat 2707266795738, Int.ofNat 143703156678636,
    Int.ofNat 18644476965599, Int.negSucc 154522544844602, Int.ofNat 87488044516023, Int.ofNat 63718269716716, Int.negSucc 99011572609956, Int.ofNat 6597641656517, Int.ofNat 64650745020495, Int.negSucc 39743235067562,
    Int.negSucc 13232442912435, Int.ofNat 22059547679674, Int.negSucc 4982953736253, Int.ofNat 1656186346838, Int.negSucc 7475277645290, Int.ofNat 4166918906743, Int.ofNat 5079504648544, Int.negSucc 8002004346026,
    Int.ofNat 5703124984867, Int.negSucc 1860764598861, Int.negSucc 3881875350620, Int.ofNat 7160673328671, Int.negSucc 4030849862186, Int.negSucc 2917345252136, Int.ofNat 6051962919528, Int.negSucc 2050832938826,
    Int.negSucc 2651720646248, Int.ofNat 3039440688431, Int.negSucc 709901383228, Int.negSucc 1744504639156, Int.ofNat 1832371395245, Int.ofNat 522617636982, Int.negSucc 1528060389254, Int.negSucc 8456682819,
    Int.ofNat 938424890366, Int.negSucc 90092349514, Int.negSucc 522433452549, Int.ofNat 76714849720, Int.ofNat 300143512936, Int.negSucc 73371588165, Int.negSucc 176306254515, Int.ofNat 88690584005,
    Int.ofNat 77623464356, Int.negSucc 83355234639, Int.ofNat 544195369, Int.ofNat 42021012024, Int.negSucc 31329132237, Int.ofNat 2234611599, Int.ofNat 18409400459, Int.negSucc 13538059500,
    Int.negSucc 353436499, Int.ofNat 1370442906, Int.negSucc 2150408727, Int.ofNat 3180373442, Int.ofNat 358731747, Int.ofNat 184386158, Int.negSucc 28753553, Int.negSucc 398938009,
    Int.negSucc 128755450, Int.negSucc 141315851, Int.negSucc 38266467, Int.negSucc 23043929, Int.negSucc 5357502, Int.negSucc 2205719, Int.negSucc 439776, Int.negSucc 134927,
    Int.negSucc 22994, Int.negSucc 5614, Int.negSucc 795, Int.negSucc 188, Int.negSucc 18, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 485014955623352, Int.ofNat 903317864506761, Int.negSucc 717565831361482, Int.ofNat 456887996075511, Int.negSucc 199370253791378, Int.ofNat 28962533467716, Int.ofNat 13739898787603, Int.ofNat 26062501304652,
    Int.negSucc 51672833243644, Int.ofNat 7933040025794, Int.ofNat 56582846209896, Int.negSucc 57062766506388, Int.negSucc 10585499378189, Int.ofNat 61441380535716, Int.negSucc 39743235067562, Int.negSucc 11249594868352,
    Int.ofNat 27031535380303, Int.negSucc 8504681394260, Int.negSucc 1670990603725, Int.negSucc 5276896988465, Int.ofNat 7697975558376, Int.ofNat 1059080041799, Int.negSucc 8369929577280, Int.ofNat 7261999604850,
    Int.negSucc 3536969696331, Int.negSucc 874695409747, Int.ofNat 5869940949725, Int.negSucc 6501408946638, Int.ofNat 1181156763816, Int.ofNat 4971898021682, Int.negSucc 5144726823674, Int.negSucc 74925329511,
    Int.ofNat 3395399318093, Int.negSucc 2277108241371, Int.negSucc 372357040428, Int.ofNat 1994042075091, Int.negSucc 1109748190352, Int.negSucc 1040494615909, Int.ofNat 1199938024869, Int.ofNat 420026764060,
    Int.negSucc 826387208099, Int.negSucc 160854142734, Int.ofNat 490881999694, Int.ofNat 63452622168, Int.negSucc 293712254198, Int.negSucc 3115593092, Int.ofNat 182810415998, Int.negSucc 52908759664,
    Int.negSucc 92188643287, Int.ofNat 77951257538, Int.ofNat 12731906392, Int.negSucc 54486710278, Int.ofNat 25180239925, Int.ofNat 12325410029, Int.negSucc 15777147809, Int.ofNat 7248913215,
    Int.negSucc 3537127145, Int.negSucc 3679235721, Int.ofNat 4029555408, Int.negSucc 16424902, Int.ofNat 1111146676, Int.ofNat 175477373, Int.negSucc 408544644, Int.negSucc 148824490,
    Int.negSucc 240199077, Int.negSucc 69084559, Int.negSucc 49423965, Int.negSucc 12154247, Int.negSucc 5602732, Int.negSucc 1178045, Int.negSucc 393346, Int.negSucc 70545,
    Int.negSucc 18179, Int.negSucc 2743, Int.negSucc 621, Int.negSucc 70, Int.negSucc 23, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
]
]

private def bx_LL_4_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 74815553297579, Int.negSucc 133894443310795, Int.ofNat 93362837626493, Int.negSucc 43939138354002, Int.ofNat 6371338937357, Int.ofNat 7971155239687, Int.negSucc 4542813611921, Int.ofNat 3533016611675,
    Int.negSucc 15348262932259, Int.ofNat 25903587577966, Int.negSucc 10005665282251, Int.negSucc 27874928812490, Int.ofNat 49118611192675, Int.negSucc 27045899523529, Int.negSucc 13232442912435, Int.ofNat 27031535380303,
    Int.negSucc 10659086530474, Int.negSucc 3266210541527, Int.negSucc 2293133398090, Int.ofNat 9052738580077, Int.negSucc 2723294872591, Int.negSucc 7310156190154, Int.ofNat 9308767986987, Int.negSucc 4850073988885,
    Int.ofNat 617690600744, Int.ofNat 3783381788773, Int.negSucc 7128056237288, Int.ofNat 4555793225388, Int.ofNat 2115564585128, Int.negSucc 6189354004287, Int.ofNat 3528551243931, Int.ofNat 2081486162029,
    Int.negSucc 3683993886183, Int.ofNat 1326824161830, Int.ofNat 1174429638740, Int.negSucc 2060529417695, Int.ofNat 567981107328, Int.ofNat 1458976913423, Int.negSucc 951538791898, Int.negSucc 787812541653,
    Int.ofNat 720594550318, Int.ofNat 391835409435, Int.negSucc 442323893655, Int.negSucc 196980820242, Int.ofNat 277449803188, Int.ofNat 85469301899, Int.negSucc 192543156658, Int.ofNat 924926786,
    Int.ofNat 118517219732, Int.negSucc 51236699023, Int.negSucc 39187194975, Int.ofNat 45682286593, Int.negSucc 12056405225, Int.negSucc 9357101910, Int.ofNat 16999262456, Int.negSucc 10199872046,
    Int.negSucc 3280619250, Int.ofNat 3361675157, Int.negSucc 1203130067, Int.ofNat 2438405121, Int.ofNat 406707316, Int.negSucc 189308428, Int.negSucc 107213681, Int.negSucc 358855731,
    Int.negSucc 110066404, Int.negSucc 97290825, Int.negSucc 25327760, Int.negSucc 13233206, Int.negSucc 2936281, Int.negSucc 1073244, Int.negSucc 202455, Int.negSucc 55666,
    Int.negSucc 8869, Int.negSucc 2006, Int.negSucc 253, Int.negSucc 68, Int.negSucc 4, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2691925086198, Int.ofNat 3025561008125, Int.ofNat 2076608292854, Int.negSucc 7066663599882, Int.ofNat 8270920583382, Int.negSucc 5962754689976, Int.ofNat 1904862446240, Int.ofNat 1364331429593,
    Int.negSucc 6931691311063, Int.ofNat 17430991403588, Int.negSucc 29462780014835, Int.ofNat 28936181093504, Int.negSucc 9480126992907, Int.negSucc 15298378362881, Int.ofNat 22059547679674, Int.negSucc 8504681394260,
    Int.negSucc 3266210541527, Int.negSucc 630843152017, Int.ofNat 9279186393256, Int.negSucc 5639138230150, Int.negSucc 5392340257808, Int.ofNat 10226366030050, Int.negSucc 6580778885448, Int.ofNat 1216032727463,
    Int.ofNat 2218667488774, Int.negSucc 5831973386088, Int.ofNat 6345271064566, Int.negSucc 1023707718539, Int.negSucc 4958927367426, Int.ofNat 5751476867918, Int.negSucc 733612068305, Int.negSucc 3797529267635,
    Int.ofNat 3018068317994, Int.ofNat 78491043439, Int.negSucc 1966405783734, Int.ofNat 1716808460732, Int.ofNat 454476845700, Int.negSucc 1697584302061, Int.ofNat 253921412205, Int.ofNat 1106030186508,
    Int.negSucc 354528027664, Int.negSucc 614675974529, Int.ofNat 266571055055, Int.ofNat 331275393087, Int.negSucc 191003118874, Int.negSucc 170224201037, Int.ofNat 153403676828, Int.ofNat 52984134425,
    Int.negSucc 109575851891, Int.ofNat 26455938449, Int.ofNat 43745981789, Int.negSucc 45975089964, Int.ofNat 8245043462, Int.ofNat 21096932348, Int.negSucc 16026857479, Int.ofNat 1349311264,
    Int.ofNat 337600626, Int.negSucc 3096080863, Int.ofNat 3774860225, Int.ofNat 420141167, Int.ofNat 410423063, Int.ofNat 40678423, Int.negSucc 452298787, Int.negSucc 149548991,
    Int.negSucc 174807850, Int.negSucc 48225816, Int.negSucc 29046360, Int.negSucc 6807028, Int.negSucc 2741565, Int.negSucc 544114, Int.negSucc 160757, Int.negSucc 26920,
    Int.negSucc 6255, Int.negSucc 855, Int.negSucc 202, Int.negSucc 17, Int.negSucc 9, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3487750274122, Int.negSucc 7066649401517, Int.ofNat 7578928458429, Int.negSucc 8838035374345, Int.ofNat 11062951804459, Int.negSucc 13673442426595, Int.ofNat 16217263726858, Int.negSucc 17927185370348,
    Int.ofNat 18793389512478, Int.negSucc 16655135529156, Int.ofNat 9553157190606, Int.ofNat 3007353130487, Int.negSucc 13547014703871, Int.ofNat 14198290432924, Int.negSucc 4982953736253, Int.negSucc 1670990603725,
    Int.negSucc 2293133398090, Int.ofNat 9279186393256, Int.negSucc 7023189860771, Int.negSucc 4074416844559, Int.ofNat 10762383748579, Int.negSucc 8272225555386, Int.ofNat 2346237707716, Int.ofNat 1653864635539,
    Int.negSucc 4374647063021, Int.ofNat 6589472220311, Int.negSucc 3984190223891, Int.negSucc 2561665046606, Int.ofNat 6229069512620, Int.negSucc 3712445035837, Int.negSucc 1882552232882, Int.ofNat 4138859277097,
    Int.negSucc 1624858095924, Int.negSucc 1240935223908, Int.ofNat 1993588347386, Int.negSucc 884672140541, Int.negSucc 1044371030657, Int.ofNat 1366829822358, Int.ofNat 302709795093, Int.negSucc 1053034092366,
    Int.negSucc 10705568122, Int.ofNat 649364297392, Int.negSucc 59438816287, Int.negSucc 377882237842, Int.ofNat 83688596367, Int.ofNat 215578535832, Int.negSucc 110053119639, Int.negSucc 94195328282,
    Int.ofNat 109121816991, Int.ofNat 1956590212, Int.negSucc 63813744636, Int.ofNat 33848640484, Int.ofNat 9870986684, Int.negSucc 17142428628, Int.ofNat 10782418781, Int.negSucc 5141766814,
    Int.negSucc 4630113289, Int.ofNat 4386822757, Int.negSucc 172513265, Int.ofNat 1468991023, Int.ofNat 299192872, Int.negSucc 429739107, Int.negSucc 159372811, Int.negSucc 283977224,
    Int.negSucc 83152435, Int.negSucc 59168589, Int.negSucc 14659284, Int.negSucc 6558855, Int.negSucc 1370553, Int.negSucc 437393, Int.negSucc 76850, Int.negSucc 18673,
    Int.negSucc 2715, Int.negSucc 597, Int.negSucc 61, Int.negSucc 24, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6916319014375, Int.ofNat 13887263391445, Int.negSucc 13865865462593, Int.ofNat 13837476476296, Int.negSucc 13488411151744, Int.ofNat 12592768230662, Int.negSucc 10856366385018, Int.ofNat 7988654878330,
    Int.negSucc 4069579168383, Int.negSucc 1049473240156, Int.ofNat 5929699572525, Int.negSucc 8864100188369, Int.ofNat 7306278960747, Int.negSucc 3440447792333, Int.ofNat 1656186346838, Int.negSucc 5276896988465,
    Int.ofNat 9052738580077, Int.negSucc 5639138230150, Int.negSucc 4074416844559, Int.ofNat 11210352557655, Int.negSucc 9170368097553, Int.ofNat 3012526566453, Int.ofNat 1540567634399, Int.negSucc 4043790136592,
    Int.ofNat 5920373177352, Int.negSucc 5550844461914, Int.ofNat 9868341314, Int.ofNat 5785132105802, Int.negSucc 5698714503360, Int.ofNat 716677163813, Int.ofNat 3977170519454, Int.negSucc 3647900413917,
    Int.negSucc 8066088821, Int.ofNat 2052189103427, Int.negSucc 1777795916069, Int.ofNat 154429352023, Int.ofNat 1580227827150, Int.negSucc 1042247684128, Int.negSucc 892329915821, Int.ofNat 961376941946,
    Int.ofNat 411551247727, Int.negSucc 636071059089, Int.negSucc 173677460044, Int.ofNat 391189193733, Int.ofNat 51776288538, Int.negSucc 247720887440, Int.ofNat 32187816957, Int.ofNat 136923471858,
    Int.negSucc 73518882455, Int.negSucc 37071410719, Int.ofNat 55227119887, Int.negSucc 19968714204, Int.negSucc 9405711229, Int.ofNat 21406475324, Int.negSucc 12026636874, Int.negSucc 3694790140,
    Int.ofNat 3400361560, Int.negSucc 1688417697, Int.ofNat 2869326239, Int.ofNat 564051514, Int.negSucc 159195976, Int.negSucc 94636040, Int.negSucc 409980821, Int.negSucc 127771741,
    Int.negSucc 111580422, Int.negSucc 29258482, Int.negSucc 14698250, Int.negSucc 3236921, Int.negSucc 1121178, Int.negSucc 206627, Int.negSucc 53086, Int.negSucc 8125,
    Int.negSucc 1736, Int.negSucc 201, Int.negSucc 63, Int.negSucc 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3850404441853, Int.negSucc 7697970644541, Int.ofNat 7105952764507, Int.negSucc 6447491405631, Int.ofNat 5150587637701, Int.negSucc 3671672313036, Int.ofNat 1637571444473, Int.ofNat 494094217660,
    Int.negSucc 2672164768927, Int.ofNat 4454452923873, Int.negSucc 5294634010997, Int.ofNat 5385081164688, Int.negSucc 4959565076814, Int.ofNat 5940462766443, Int.negSucc 7475277645290, Int.ofNat 7697975558376,
    Int.negSucc 2723294872591, Int.negSucc 5392340257808, Int.ofNat 10762383748579, Int.negSucc 9170368097553, Int.ofNat 2974449056936, Int.ofNat 1418621059237, Int.negSucc 3747853990368, Int.ofNat 5271964866674,
    Int.negSucc 5567731737235, Int.ofNat 2097488544922, Int.ofNat 4299792652516, Int.negSucc 6578815937304, Int.ofNat 2789760801985, Int.ofNat 2626927910145, Int.negSucc 4646784698778, Int.ofNat 1696294904282,
    Int.ofNat 1759570054999, Int.negSucc 2259870578990, Int.ofNat 933075545131, Int.ofNat 938255034349, Int.negSucc 1675950577515, Int.ofNat 97138008399, Int.ofNat 1304522108131, Int.negSucc 417809935765,
    Int.negSucc 769493368614, Int.ofNat 378160749888, Int.ofNat 405274155228, Int.negSucc 278263139631, Int.negSucc 192204393230, Int.ofNat 207307847831, Int.ofNat 48821724419, Int.negSucc 136927823789,
    Int.ofNat 40248842637, Int.ofNat 51878509488, Int.negSucc 57314719961, Int.ofNat 9769742616, Int.ofNat 24988844397, Int.negSucc 18082005746, Int.ofNat 1950492043, Int.ofNat 187559918,
    Int.negSucc 3949379782, Int.ofNat 4209810983, Int.ofNat 565364580, Int.ofNat 493704208, Int.ofNat 90608479, Int.negSucc 507852420, Int.negSucc 169527300, Int.negSucc 193983453,
    Int.negSucc 53906311, Int.negSucc 30849185, Int.negSucc 7168229, Int.negSucc 2708640, Int.negSucc 523853, Int.negSucc 143280, Int.negSucc 22971, Int.negSucc 4931,
    Int.negSucc 623, Int.negSucc 161, Int.negSucc 10, Int.negSucc 9, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 979509912619, Int.ofNat 1990141007452, Int.negSucc 1361073073486, Int.ofNat 801708964254, Int.ofNat 390684311228, Int.negSucc 1459296542248, Int.ofNat 3029522050638, Int.negSucc 4324877159956,
    Int.ofNat 5831317597149, Int.negSucc 6877182666979, Int.ofNat 7790956054154, Int.negSucc 8254883944399, Int.ofNat 8231914963671, Int.negSucc 7310774820756, Int.ofNat 4166918906743, Int.ofNat 1059080041799,
    Int.negSucc 7310156190154, Int.ofNat 10226366030050, Int.negSucc 8272225555386, Int.ofNat 3012526566453, Int.ofNat 1418621059237, Int.negSucc 3389666811932, Int.ofNat 5043607459342, Int.negSucc 5626292525171,
    Int.ofNat 3274976242559, Int.ofNat 2343175049886, Int.negSucc 6664212029628, Int.ofNat 4666589994297, Int.ofNat 876816816246, Int.negSucc 4411974905679, Int.ofNat 3356748515546, Int.ofNat 485231685294,
    Int.negSucc 2480669515867, Int.ofNat 1551283339871, Int.ofNat 103454444718, Int.negSucc 1336442718060, Int.ofNat 1112940590511, Int.ofNat 568818632436, Int.negSucc 1163355149592, Int.negSucc 102220738435,
    Int.ofNat 809536590553, Int.negSucc 63013730385, Int.negSucc 486260264578, Int.ofNat 113292194450, Int.ofNat 272490373748, Int.negSucc 140598168485, Int.negSucc 117479866355, Int.ofNat 133275437057,
    Int.ofNat 5150423077, Int.negSucc 76893273004, Int.ofNat 38383613138, Int.ofNat 12307193387, Int.negSucc 20117922138, Int.ofNat 12712757455, Int.negSucc 5260131073, Int.negSucc 5840198077,
    Int.ofNat 4836879798, Int.negSucc 104296868, Int.ofNat 1587910109, Int.ofNat 403117243, Int.negSucc 493048185, Int.negSucc 179926460, Int.negSucc 308732767, Int.negSucc 91066665,
    Int.negSucc 60600963, Int.negSucc 14877533, Int.negSucc 6170812, Int.negSucc 1253525, Int.negSucc 366660, Int.negSucc 61444, Int.negSucc 13558, Int.negSucc 1830,
    Int.negSucc 411, Int.negSucc 32, Int.negSucc 22, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2436750089810, Int.ofNat 4858911142276, Int.negSucc 5372583689071, Int.ofNat 5814810287373, Int.negSucc 6719691271438, Int.ofNat 7411446192485, Int.negSucc 8391960717503, Int.ofNat 8899480857193,
    Int.negSucc 9371966724863, Int.ofNat 9026942656885, Int.negSucc 8187806693580, Int.ofNat 6226911810129, Int.negSucc 3307374110439, Int.negSucc 626069325517, Int.ofNat 5079504648544, Int.negSucc 8369929577280,
    Int.ofNat 9308767986987, Int.negSucc 6580778885448, Int.ofNat 2346237707716, Int.ofNat 1540567634399, Int.negSucc 3747853990368, Int.ofNat 5043607459342, Int.negSucc 5882814898460, Int.ofNat 3657127668742,
    Int.ofNat 1405552390940, Int.negSucc 6251429603715, Int.ofNat 6176397030694, Int.negSucc 713571279401, Int.negSucc 4019162872997, Int.ofNat 4422740519983, Int.negSucc 1218740085097, Int.negSucc 2258085052481,
    Int.ofNat 2459166453315, Int.negSucc 615428058617, Int.negSucc 850519961238, Int.ofNat 1543946721824, Int.negSucc 564548123058, Int.negSucc 1194813627875, Int.ofNat 933684561070, Int.ofNat 644516385852,
    Int.negSucc 748909689388, Int.negSucc 285540078350, Int.ofNat 493427117646, Int.ofNat 92289497690, Int.negSucc 313379339176, Int.ofNat 25321735782, Int.ofNat 173850979123, Int.negSucc 82135566809,
    Int.negSucc 51699968015, Int.ofNat 66121305229, Int.negSucc 19850524076, Int.negSucc 14319124850, Int.ofNat 25152629886, Int.negSucc 12194956455, Int.negSucc 5264546218, Int.ofNat 4042782250,
    Int.negSucc 1798416829, Int.ofNat 3012822150, Int.ofNat 749083482, Int.negSucc 246975863, Int.negSucc 113456816, Int.negSucc 444399571, Int.negSucc 139429627, Int.negSucc 111272852,
    Int.negSucc 28906753, Int.negSucc 13264060, Int.negSucc 2833317, Int.negSucc 889428, Int.negSucc 155710, Int.negSucc 35814, Int.negSucc 5087, Int.negSucc 1043,
    Int.negSucc 99, Int.negSucc 50, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4537117406797, Int.negSucc 8989696200460, Int.ofNat 9153817522572, Int.negSucc 9077079973106, Int.ofNat 9172181789345, Int.negSucc 8817282104933, Int.ofNat 8485649154567, Int.negSucc 7404896040231,
    Int.ofNat 6181837546304, Int.negSucc 3982569257175, Int.ofNat 1630888191291, Int.ofNat 1505981221881, Int.negSucc 4331883785015, Int.ofNat 6882404617523, Int.negSucc 8002004346026, Int.ofNat 7261999604850,
    Int.negSucc 4850073988885, Int.ofNat 1216032727463, Int.ofNat 1653864635539, Int.negSucc 4043790136592, Int.ofNat 5271964866674, Int.negSucc 5626292525171, Int.ofNat 3657127668742, Int.ofNat 1345189229907,
    Int.negSucc 5807867923860, Int.ofNat 6541518332870, Int.negSucc 1978331909055, Int.negSucc 3640903260562, Int.ofNat 4912490372905, Int.negSucc 2287516238996, Int.negSucc 1542523570927, Int.ofNat 3095358906103,
    Int.negSucc 1351342832585, Int.negSucc 655174269831, Int.ofNat 1500696949711, Int.negSucc 1156688991204, Int.negSucc 560746289861, Int.ofNat 1459659687864, Int.negSucc 98479878487, Int.negSucc 1051376469463,
    Int.ofNat 298005535242, Int.ofNat 603606019730, Int.negSucc 288349534270, Int.negSucc 299492504388, Int.ofNat 239006492794, Int.ofNat 97603320461, Int.negSucc 168872489334, Int.ofNat 27698397971,
    Int.ofNat 73101489428, Int.negSucc 62593522664, Int.ofNat 2989823903, Int.ofNat 31720318625, Int.negSucc 19219235510, Int.ofNat 86759826, Int.ofNat 1355243955, Int.negSucc 4453746321,
    Int.ofNat 4432252616, Int.ofNat 878948865, Int.ofNat 351435000, Int.ofNat 81492046, Int.negSucc 565436878, Int.negSucc 189293703, Int.negSucc 190526512, Int.negSucc 52471375,
    Int.negSucc 26910441, Int.negSucc 6052678, Int.negSucc 2045935, Int.negSucc 374311, Int.negSucc 90491, Int.negSucc 13419, Int.negSucc 2630, Int.negSucc 284,
    Int.negSucc 107, Int.negSucc 3, Int.negSucc 8, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def bx_LL_4_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 3359191576468, Int.ofNat 6689313448763, Int.negSucc 6377497074499, Int.ofNat 5955602999296, Int.negSucc 5225853529448, Int.ofNat 4253396072507, Int.negSucc 2977814136144, Int.ofNat 1329814144329,
    Int.ofNat 467222776423, Int.negSucc 2603261250371, Int.ofNat 4435859408249, Int.negSucc 6240702322147, Int.ofNat 6997437397873, Int.negSucc 7119359548844, Int.ofNat 5703124984867, Int.negSucc 3536969696331,
    Int.ofNat 617690600744, Int.ofNat 2218667488774, Int.negSucc 4374647063021, Int.ofNat 5920373177352, Int.negSucc 5567731737235, Int.ofNat 3274976242559, Int.ofNat 1405552390940, Int.negSucc 5807867923860,
    Int.ofNat 6385367781279, Int.negSucc 2728256470095, Int.negSucc 2831129763495, Int.ofNat 5156388442269, Int.negSucc 2907452105282, Int.negSucc 696753297539, Int.ofNat 2908130859479, Int.negSucc 2116241278872,
    Int.negSucc 236529266886, Int.ofNat 1372357244195, Int.negSucc 1189779919814, Int.ofNat 189284021534, Int.ofNat 1107007977457, Int.negSucc 907458831616, Int.negSucc 586153113102, Int.ofNat 878341117025,
    Int.ofNat 202705241898, Int.negSucc 614470971004, Int.negSucc 1126836038, Int.ofNat 374363651702, Int.negSucc 105806521641, Int.negSucc 183149743972, Int.ofNat 138898517878, Int.ofNat 36277231308,
    Int.negSucc 94964846653, Int.ofNat 33211747942, Int.ofNat 23533842917, Int.negSucc 24334975174, Int.ofNat 11160863494, Int.negSucc 3266408763, Int.negSucc 7198465504, Int.ofNat 5329531327,
    Int.ofNat 391797265, Int.ofNat 1366176446, Int.ofNat 432850606, Int.negSucc 604400494, Int.negSucc 217258021, Int.negSucc 303039924, Int.negSucc 88672957, Int.negSucc 51540000,
    Int.negSucc 12225033, Int.negSucc 4465850, Int.negSucc 854492, Int.negSucc 218156, Int.negSucc 33644, Int.negSucc 6527, Int.negSucc 771, Int.negSucc 226,
    Int.negSucc 9, Int.negSucc 18, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 408872814455, Int.negSucc 808430317957, Int.ofNat 349292128968, Int.ofNat 136068387306, Int.negSucc 1041059771386, Int.ofNat 1973306982922, Int.negSucc 3208678558145, Int.ofNat 4406659088574,
    Int.negSucc 5617388637796, Int.ofNat 6600461761027, Int.negSucc 7098970380973, Int.ofNat 7094878653788, Int.negSucc 6089198238408, Int.ofNat 4492904778126, Int.negSucc 1860764598861, Int.negSucc 874695409747,
    Int.ofNat 3783381788773, Int.negSucc 5831973386088, Int.ofNat 6589472220311, Int.negSucc 5550844461914, Int.ofNat 2097488544922, Int.ofNat 2343175049886, Int.negSucc 6251429603715, Int.ofNat 6541518332870,
    Int.negSucc 2728256470095, Int.negSucc 2306319310114, Int.ofNat 5299801856204, Int.negSucc 3708745342150, Int.negSucc 104488261216, Int.ofNat 2525380007702, Int.negSucc 2678113955994, Int.ofNat 660783324400,
    Int.ofNat 1265106059715, Int.negSucc 1348447471960, Int.ofNat 665586439597, Int.ofNat 418251281210, Int.negSucc 1291908191961, Int.ofNat 361393034528, Int.ofNat 1029393773287, Int.negSucc 565925174078,
    Int.negSucc 597681717575, Int.ofNat 484289681426, Int.ofNat 276698821561, Int.negSucc 357918375423, Int.negSucc 65091723027, Int.ofNat 228112674872, Int.negSucc 54388850057, Int.negSucc 91721192427,
    Int.ofNat 71568747744, Int.negSucc 4553348181, Int.negSucc 24632603192, Int.ofNat 25897740074, Int.negSucc 9495281782, Int.negSucc 8226898587, Int.ofNat 5175661773, Int.negSucc 1141631658,
    Int.ofNat 2733671953, Int.ofNat 896234482, Int.negSucc 463976146, Int.negSucc 182958920, Int.negSucc 444892651, Int.negSucc 138702859, Int.negSucc 93171702, Int.negSucc 23348357,
    Int.negSucc 9257635, Int.negSucc 1854324, Int.negSucc 501319, Int.negSucc 80276, Int.negSucc 15798, Int.negSucc 1985, Int.negSucc 469, Int.negSucc 27,
    Int.negSucc 38, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2555110020944, Int.negSucc 5022024049788, Int.ofNat 5428736741300, Int.negSucc 5630662836994, Int.ofNat 6256887693153, Int.negSucc 6584697861287, Int.ofNat 7161152970738, Int.negSucc 7272721854424,
    Int.ofNat 7322856127839, Int.negSucc 6718766092528, Int.ofNat 5671901640150, Int.negSucc 3945765634501, Int.ofNat 1576658490244, Int.ofNat 1012243604131, Int.negSucc 3881875350620, Int.ofNat 5869940949725,
    Int.negSucc 7128056237288, Int.ofNat 6345271064566, Int.negSucc 3984190223891, Int.ofNat 9868341314, Int.ofNat 4299792652516, Int.negSucc 6664212029628, Int.ofNat 6176397030694, Int.negSucc 1978331909055,
    Int.negSucc 2831129763495, Int.ofNat 5299801856204, Int.negSucc 4179616332761, Int.ofNat 152416111324, Int.ofNat 2658731242801, Int.negSucc 2915396137865, Int.ofNat 1354300290060, Int.ofNat 1063774862828,
    Int.negSucc 1806240826543, Int.ofNat 918175713802, Int.ofNat 109263281046, Int.negSucc 1208926429579, Int.ofNat 1067523083928, Int.ofNat 660988442200, Int.negSucc 1196230881922, Int.negSucc 164655992501,
    Int.ofNat 859089526588, Int.negSucc 81312105676, Int.negSucc 502441155591, Int.ofNat 175648218801, Int.ofNat 227165666026, Int.negSucc 177203703433, Int.negSucc 34924236088, Int.ofNat 103275953544,
    Int.negSucc 49564927775, Int.negSucc 15870573964, Int.ofNat 38759387044, Int.negSucc 16914719581, Int.negSucc 5245212785, Int.ofNat 3653847631, Int.negSucc 3918249333, Int.ofNat 4219535954,
    Int.ofNat 1301558935, Int.negSucc 36300790, Int.negSucc 32318963, Int.negSucc 596314267, Int.negSucc 198817995, Int.negSucc 158891995, Int.negSucc 42159045, Int.negSucc 18240767,
    Int.negSucc 3828927, Int.negSucc 1098036, Int.negSucc 182504, Int.negSucc 36992, Int.negSucc 4860, Int.negSucc 973, Int.negSucc 72, Int.negSucc 74,
    Int.negSucc 0, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3807490275278, Int.ofNat 7473003866760, Int.negSucc 7563012104703, Int.ofNat 7313376636698, Int.negSucc 7242287429290, Int.ofNat 6675486426365, Int.negSucc 6190115861739, Int.ofNat 5007270814947,
    Int.negSucc 3817032411634, Int.ofNat 1831037685483, Int.ofNat 110830809896, Int.negSucc 2584786973262, Int.ofNat 4653155111961, Int.negSucc 6424162903604, Int.ofNat 7160673328671, Int.negSucc 6501408946638,
    Int.ofNat 4555793225388, Int.negSucc 1023707718539, Int.negSucc 2561665046606, Int.ofNat 5785132105802, Int.negSucc 6578815937304, Int.ofNat 4666589994297, Int.negSucc 713571279401, Int.negSucc 3640903260562,
    Int.ofNat 5156388442269, Int.negSucc 3708745342150, Int.ofNat 152416111324, Int.ofNat 2876330100983, Int.negSucc 2953171064035, Int.ofNat 1355890188004, Int.ofNat 770500911274, Int.negSucc 1989993095977,
    Int.ofNat 1146806751132, Int.ofNat 160737582504, Int.negSucc 961021081812, Int.ofNat 1130101420494, Int.ofNat 58585882101, Int.negSucc 1229352995529, Int.ofNat 464479160070, Int.ofNat 804288431595,
    Int.negSucc 543508191139, Int.negSucc 379120019468, Int.ofNat 435769498619, Int.ofNat 83239237648, Int.negSucc 273595131621, Int.ofNat 76682953650, Int.ofNat 104143129973, Int.negSucc 99820298466,
    Int.ofNat 7031045344, Int.ofNat 42312614784, Int.negSucc 25175558912, Int.ofNat 3464022513, Int.ofNat 789001823, Int.negSucc 7575935384, Int.ofNat 5448030225, Int.ofNat 1325914068,
    Int.ofNat 757747750, Int.ofNat 287798949, Int.negSucc 715016671, Int.negSucc 256331375, Int.negSucc 255343000, Int.negSucc 71930191, Int.negSucc 34188929, Int.negSucc 7529578,
    Int.negSucc 2293400, Int.negSucc 395755, Int.negSucc 83332, Int.negSucc 11339, Int.negSucc 2027, Int.negSucc 181, Int.negSucc 135, Int.negSucc 0,
    Int.negSucc 14, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1847649867197, Int.negSucc 3618876011768, Int.ofNat 3273769135458, Int.negSucc 2744140758271, Int.ofNat 1951128773408, Int.negSucc 902971396514, Int.negSucc 345817280644, Int.ofNat 1880600024553,
    Int.negSucc 3396930684098, Int.ofNat 5064823572065, Int.negSucc 6250824938463, Int.ofNat 7203575834202, Int.negSucc 7061937353025, Int.ofNat 6220166054220, Int.negSucc 4030849862186, Int.ofNat 1181156763816,
    Int.ofNat 2115564585128, Int.negSucc 4958927367426, Int.ofNat 6229069512620, Int.negSucc 5698714503360, Int.ofNat 2789760801985, Int.ofNat 876816816246, Int.negSucc 4019162872997, Int.ofNat 4912490372905,
    Int.negSucc 2907452105282, Int.negSucc 104488261216, Int.ofNat 2658731242801, Int.negSucc 2953171064035, Int.ofNat 1192592755285, Int.ofNat 551470873629, Int.negSucc 1656994665522, Int.ofNat 1391525110447,
    Int.ofNat 8438183425, Int.negSucc 806410694970, Int.ofNat 879052211214, Int.negSucc 422372485988, Int.negSucc 702067728089, Int.ofNat 957180834231, Int.ofNat 248724868929, Int.negSucc 862493389492,
    Int.ofNat 60288822120, Int.ofNat 563578080262, Int.negSucc 205210204587, Int.negSucc 269766781581, Int.ofNat 223142491754, Int.ofNat 49439253523, Int.negSucc 138523971027, Int.ofNat 47488160246,
    Int.ofNat 30384835928, Int.negSucc 33617070187, Int.ofNat 17781147218, Int.negSucc 3168775661, Int.negSucc 10977498617, Int.ofNat 6027314929, Int.ofNat 532675393, Int.ofNat 1917033648,
    Int.ofNat 801039146, Int.negSucc 733926042, Int.negSucc 285621011, Int.negSucc 385955129, Int.negSucc 115837463, Int.negSucc 61004128, Int.negSucc 14113617, Int.negSucc 4571254,
    Int.negSucc 819345, Int.negSucc 180008, Int.negSucc 25243, Int.negSucc 4227, Int.negSucc 430, Int.negSucc 233, Int.negSucc 2, Int.negSucc 28,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2161787799123, Int.negSucc 4329852903426, Int.ofNat 4683281444252, Int.negSucc 5031266742440, Int.ofNat 5645898103010, Int.negSucc 6187411476327, Int.ofNat 6799884103240, Int.negSucc 7197182798872,
    Int.ofNat 7327750004657, Int.negSucc 7047744439207, Int.ofNat 6099337143881, Int.negSucc 4649436755782, Int.ofNat 2358532292003, Int.ofNat 104333230509, Int.negSucc 2917345252136, Int.ofNat 4971898021682,
    Int.negSucc 6189354004287, Int.ofNat 5751476867918, Int.negSucc 3712445035837, Int.ofNat 716677163813, Int.ofNat 2626927910145, Int.negSucc 4411974905679, Int.ofNat 4422740519983, Int.negSucc 2287516238996,
    Int.negSucc 696753297539, Int.ofNat 2525380007702, Int.negSucc 2915396137865, Int.ofNat 1355890188004, Int.ofNat 551470873629, Int.negSucc 1395435597603, Int.ofNat 1554551532303, Int.negSucc 485731167894,
    Int.negSucc 776387078607, Int.ofNat 899440393962, Int.negSucc 644754321474, Int.negSucc 134794530948, Int.ofNat 1131571797828, Int.negSucc 509834273461, Int.negSucc 876333425832, Int.ofNat 669001013374,
    Int.ofNat 454741837688, Int.negSucc 560436427952, Int.negSucc 119793742609, Int.ofNat 362166574801, Int.negSucc 70464018372, Int.negSucc 148353956525, Int.ofNat 102955507978, Int.ofNat 806224825,
    Int.negSucc 40280339075, Int.ofNat 35110506949, Int.negSucc 8124513978, Int.negSucc 12325037945, Int.ofNat 5740742911, Int.negSucc 1495088737, Int.ofNat 3316773264, Int.ofNat 1462535615,
    Int.negSucc 567732095, Int.negSucc 245999022, Int.negSucc 547030713, Int.negSucc 175756131, Int.negSucc 103699199, Int.negSucc 25237278, Int.negSucc 8703116, Int.negSucc 1621013,
    Int.negSucc 372230, Int.negSucc 53680, Int.negSucc 8758, Int.negSucc 970, Int.negSucc 382, Int.negSucc 7, Int.negSucc 53, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3502373810512, Int.ofNat 6812593522411, Int.negSucc 6896731530244, Int.ofNat 6561153609721, Int.negSucc 6430920547268, Int.ofNat 5790147404820, Int.negSucc 5226378672946, Int.ofNat 4067473044709,
    Int.negSucc 2855216630311, Int.ofNat 1106604354009, Int.ofNat 704267343466, Int.negSucc 2658546048022, Int.ofNat 4426340113847, Int.negSucc 5549099236552, Int.ofNat 6051962919528, Int.negSucc 5144726823674,
    Int.ofNat 3528551243931, Int.negSucc 733612068305, Int.negSucc 1882552232882, Int.ofNat 3977170519454, Int.negSucc 4646784698778, Int.ofNat 3356748515546, Int.negSucc 1218740085097, Int.negSucc 1542523570927,
    Int.ofNat 2908130859479, Int.negSucc 2678113955994, Int.ofNat 1354300290060, Int.ofNat 770500911274, Int.negSucc 1656994665522, Int.ofNat 1554551532303, Int.negSucc 777613716804, Int.negSucc 789030364276,
    Int.ofNat 1263749911358, Int.negSucc 690733423550, Int.negSucc 3089342385, Int.ofNat 1049440584290, Int.negSucc 1004183076224, Int.negSucc 616582719447, Int.ofNat 1148362324671, Int.ofNat 127280524407,
    Int.negSucc 831053322841, Int.ofNat 157199255172, Int.ofNat 431825202075, Int.negSucc 236497897793, Int.negSucc 113336949346, Int.ofNat 161198503838, Int.negSucc 44488204523, Int.negSucc 40891404956,
    Int.ofNat 51110339712, Int.negSucc 14586071660, Int.negSucc 9731468820, Int.ofNat 4715390020, Int.negSucc 4937719251, Int.ofNat 4700991915, Int.ofNat 2121029212, Int.negSucc 131160086,
    Int.negSucc 83737720, Int.negSucc 723393760, Int.negSucc 250499566, Int.negSucc 168046419, Int.negSucc 43086684, Int.negSucc 15842055, Int.negSucc 3067299, Int.negSucc 736402,
    Int.negSucc 109148, Int.negSucc 17844, Int.negSucc 2082, Int.negSucc 601, Int.negSucc 19, Int.negSucc 95, Int.ofNat 0, Int.negSucc 7,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 630397808200, Int.negSucc 1089370179996, Int.ofNat 911682753913, Int.negSucc 373156912680, Int.negSucc 136648433750, Int.ofNat 1039839769602, Int.negSucc 1813487697313, Int.ofNat 2964940240990,
    Int.negSucc 3775507585466, Int.ofNat 4817202140053, Int.negSucc 5196114062214, Int.ofNat 5501670799802, Int.negSucc 4867850679322, Int.ofNat 3855770474387, Int.negSucc 2050832938826, Int.negSucc 74925329511,
    Int.ofNat 2081486162029, Int.negSucc 3797529267635, Int.ofNat 4138859277097, Int.negSucc 3647900413917, Int.ofNat 1696294904282, Int.ofNat 485231685294, Int.negSucc 2258085052481, Int.ofNat 3095358906103,
    Int.negSucc 2116241278872, Int.ofNat 660783324400, Int.ofNat 1063774862828, Int.negSucc 1989993095977, Int.ofNat 1391525110447, Int.negSucc 485731167894, Int.negSucc 789030364276, Int.ofNat 1489782020649,
    Int.negSucc 684233696676, Int.negSucc 252231654896, Int.ofNat 890693332502, Int.negSucc 992874874239, Int.negSucc 256780955287, Int.ofNat 1235472808346, Int.negSucc 289072970156, Int.negSucc 853626407789,
    Int.ofNat 477180885762, Int.ofNat 363621029303, Int.negSucc 401005994729, Int.negSucc 18179112237, Int.ofNat 200692619104, Int.negSucc 102454793309, Int.negSucc 28842258627, Int.ofNat 61826572210,
    Int.negSucc 23839505765, Int.negSucc 2139579906, Int.ofNat 3456363030, Int.negSucc 9505185257, Int.ofNat 5732436312, Int.ofNat 2500429260, Int.ofNat 632244374, Int.ofNat 259935470,
    Int.negSucc 885000134, Int.negSucc 333768415, Int.negSucc 259782088, Int.negSucc 70291954, Int.negSucc 27597017, Int.negSucc 5555614, Int.negSucc 1393929, Int.negSucc 212369,
    Int.negSucc 35406, Int.negSucc 4265, Int.negSucc 921, Int.negSucc 46, Int.negSucc 159, Int.ofNat 1, Int.negSucc 16, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 2034113576627, Int.negSucc 4009905214694, Int.ofNat 4204574113143, Int.negSucc 4271601996133, Int.ofNat 4519803740432, Int.negSucc 4606256029269, Int.ofNat 4719973762557, Int.negSucc 4621472174256,
    Int.ofNat 4322298228556, Int.negSucc 3786595732565, Int.ofNat 2826120188688, Int.negSucc 1733440150781, Int.ofNat 174430939859, Int.ofNat 1168404606168, Int.negSucc 2651720646248, Int.ofNat 3395399318093,
    Int.negSucc 3683993886183, Int.ofNat 3018068317994, Int.negSucc 1624858095924, Int.negSucc 8066088821, Int.ofNat 1759570054999, Int.negSucc 2480669515867, Int.ofNat 2459166453315, Int.negSucc 1351342832585,
    Int.negSucc 236529266886, Int.ofNat 1265106059715, Int.negSucc 1806240826543, Int.ofNat 1146806751132, Int.ofNat 8438183425, Int.negSucc 776387078607, Int.ofNat 1263749911358, Int.negSucc 684233696676,
    Int.negSucc 423825836826, Int.ofNat 788743482648, Int.negSucc 678381689433, Int.ofNat 33106215105, Int.ofNat 914671872668, Int.negSucc 643638191365, Int.negSucc 555902825334, Int.ofNat 736354102189,
    Int.ofNat 112313440906, Int.negSucc 506795703247, Int.ofNat 150020335699, Int.ofNat 197284823806, Int.negSucc 172712997375, Int.ofNat 3074476957, Int.ofNat 66223150500, Int.negSucc 37591716899,
    Int.ofNat 9798866469, Int.ofNat 2682743291, Int.negSucc 14298144137, Int.ofNat 6098885545, Int.ofNat 2219474019, Int.ofNat 1717860781, Int.ofNat 834819814, Int.negSucc 986334264,
    Int.negSucc 412395228, Int.negSucc 383362893, Int.negSucc 109675940, Int.negSucc 46050873, Int.negSucc 9639575, Int.negSucc 2525732, Int.negSucc 395677, Int.negSucc 67923,
    Int.negSucc 8347, Int.negSucc 1397, Int.negSucc 101, Int.negSucc 249, Int.ofNat 1, Int.negSucc 30, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1705335163714, Int.ofNat 3273732536445, Int.negSucc 3275465749102, Int.ofNat 2989292445065, Int.negSucc 2813880698844, Int.ofNat 2320927911207, Int.negSucc 1894640470576, Int.ofNat 1146994942698,
    Int.negSucc 436001818701, Int.negSucc 502542001700, Int.ofNat 1373983799495, Int.negSucc 2212334287698, Int.ofNat 2870402005877, Int.negSucc 3100910352956, Int.ofNat 3039440688431, Int.negSucc 2277108241371,
    Int.ofNat 1326824161830, Int.ofNat 78491043439, Int.negSucc 1240935223908, Int.ofNat 2052189103427, Int.negSucc 2259870578990, Int.ofNat 1551283339871, Int.negSucc 615428058617, Int.negSucc 655174269831,
    Int.ofNat 1372357244195, Int.negSucc 1348447471960, Int.ofNat 918175713802, Int.ofNat 160737582504, Int.negSucc 806410694970, Int.ofNat 899440393962, Int.negSucc 690733423550, Int.negSucc 252231654896,
    Int.ofNat 788743482648, Int.negSucc 499073693787, Int.ofNat 179505315991, Int.ofNat 463631239683, Int.negSucc 858331538816, Int.negSucc 36375579115, Int.ofNat 873025803363, Int.negSucc 305346394464,
    Int.negSucc 517338958587, Int.ofNat 393050800850, Int.ofNat 135436311598, Int.negSucc 258352755455, Int.ofNat 59448730486, Int.ofNat 67455356291, Int.negSucc 57131784788, Int.ofNat 23410038401,
    Int.ofNat 3010134362, Int.negSucc 17876403160, Int.ofNat 5642694072, Int.ofNat 858810449, Int.ofNat 3036421073, Int.ofNat 1664411627, Int.negSucc 970241579, Int.negSucc 465716918,
    Int.negSucc 540445065, Int.negSucc 163820745, Int.negSucc 73678905, Int.negSucc 16034942, Int.negSucc 4383608, Int.negSucc 706356, Int.negSucc 125382, Int.negSucc 15631,
    Int.negSucc 2143, Int.negSucc 205, Int.negSucc 364, Int.ofNat 2, Int.negSucc 56, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 156549378155, Int.ofNat 451845870050, Int.negSucc 488687394620, Int.ofNat 805833556710, Int.negSucc 994203663896, Int.ofNat 1460729477294, Int.negSucc 1736657564241, Int.ofNat 2254967184584,
    Int.negSucc 2482041667087, Int.ofNat 2850018200822, Int.negSucc 2816194355107, Int.ofNat 2755814468365, Int.negSucc 2269153239597, Int.ofNat 1597502800343, Int.negSucc 709901383228, Int.negSucc 372357040428,
    Int.ofNat 1174429638740, Int.negSucc 1966405783734, Int.ofNat 1993588347386, Int.negSucc 1777795916069, Int.ofNat 933075545131, Int.ofNat 103454444718, Int.negSucc 850519961238, Int.ofNat 1500696949711,
    Int.negSucc 1189779919814, Int.ofNat 665586439597, Int.ofNat 109263281046, Int.negSucc 961021081812, Int.ofNat 879052211214, Int.negSucc 644754321474, Int.negSucc 3089342385, Int.ofNat 890693332502,
    Int.negSucc 678381689433, Int.ofNat 179505315991, Int.ofNat 256008393052, Int.negSucc 945425676570, Int.ofNat 456332288770, Int.ofNat 900545384092, Int.negSucc 789482743926, Int.negSucc 440108388691,
    Int.ofNat 688491127040, Int.ofNat 18608782511, Int.negSucc 361796744254, Int.ofNat 138968773185, Int.ofNat 71643086435, Int.negSucc 82417900910, Int.ofNat 34625422449, Int.ofNat 4635588035,
    Int.negSucc 18585562104, Int.ofNat 4455691668, Int.negSucc 1932903155, Int.ofNat 4412473604, Int.ofNat 2730720921, Int.negSucc 776853699, Int.negSucc 466925408, Int.negSucc 728456356,
    Int.negSucc 234492126, Int.negSucc 113129853, Int.negSucc 25590915, Int.negSucc 7292487, Int.negSucc 1208852, Int.negSucc 222101, Int.negSucc 28033, Int.negSucc 3369,
    Int.negSucc 394, Int.negSucc 494, Int.ofNat 3, Int.negSucc 97, Int.ofNat 0, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1360985118321, Int.negSucc 2696281166068, Int.ofNat 2742324924127, Int.negSucc 2739891940061, Int.ofNat 2752734626118, Int.negSucc 2727758611139, Int.ofNat 2606039870730, Int.negSucc 2473442128263,
    Int.ofNat 2092965000312, Int.negSucc 1764896600889, Int.ofNat 1053691109140, Int.negSucc 521479930667, Int.negSucc 411481053519, Int.ofNat 977132963702, Int.negSucc 1744504639156, Int.ofNat 1994042075091,
    Int.negSucc 2060529417695, Int.ofNat 1716808460732, Int.negSucc 884672140541, Int.ofNat 154429352023, Int.ofNat 938255034349, Int.negSucc 1336442718060, Int.ofNat 1543946721824, Int.negSucc 1156688991204,
    Int.ofNat 189284021534, Int.ofNat 418251281210, Int.negSucc 1208926429579, Int.ofNat 1130101420494, Int.negSucc 422372485988, Int.negSucc 134794530948, Int.ofNat 1049440584290, Int.negSucc 992874874239,
    Int.ofNat 33106215105, Int.ofNat 463631239683, Int.negSucc 945425676570, Int.ofNat 658231595522, Int.ofNat 885085574032, Int.negSucc 1181178582134, Int.negSucc 326506519654, Int.ofNat 983143646891,
    Int.negSucc 127429363064, Int.negSucc 477919629004, Int.ofNat 232870589763, Int.ofNat 84367110671, Int.negSucc 111622790406, Int.ofNat 39486454613, Int.ofNat 7212098346, Int.negSucc 15083014254,
    Int.ofNat 2882707768, Int.negSucc 6321496951, Int.ofNat 5613305789, Int.ofNat 3967893166, Int.negSucc 356600625, Int.negSucc 386908658, Int.negSucc 939769177, Int.negSucc 322030889,
    Int.negSucc 166853974, Int.negSucc 39213005, Int.negSucc 11636311, Int.negSucc 1984262, Int.negSucc 377056, Int.negSucc 48194, Int.negSucc 5432, Int.negSucc 714,
    Int.negSucc 616, Int.ofNat 2, Int.negSucc 159, Int.ofNat 1, Int.negSucc 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 684046126458, Int.ofNat 1164259931977, Int.negSucc 1251875939501, Int.ofNat 927280079935, Int.negSucc 888037035829, Int.ofNat 433866189579, Int.negSucc 253144747468, Int.negSucc 310407167506,
    Int.ofNat 617845015176, Int.negSucc 1191602487065, Int.ofNat 1535763990668, Int.negSucc 1906096958280, Int.ofNat 2101801035646, Int.negSucc 1991406853295, Int.ofNat 1832371395245, Int.negSucc 1109748190352,
    Int.ofNat 567981107328, Int.ofNat 454476845700, Int.negSucc 1044371030657, Int.ofNat 1580227827150, Int.negSucc 1675950577515, Int.ofNat 1112940590511, Int.negSucc 564548123058, Int.negSucc 560746289861,
    Int.ofNat 1107007977457, Int.negSucc 1291908191961, Int.ofNat 1067523083928, Int.ofNat 58585882101, Int.negSucc 702067728089, Int.ofNat 1131571797828, Int.negSucc 1004183076224, Int.negSucc 256780955287,
    Int.ofNat 914671872668, Int.negSucc 858331538816, Int.ofNat 456332288770, Int.ofNat 885085574032, Int.negSucc 1331983161729, Int.negSucc 245555245070, Int.ofNat 1203971940702, Int.negSucc 261449402008,
    Int.negSucc 589939239368, Int.ofNat 326181912974, Int.ofNat 106775538808, Int.negSucc 141432815324, Int.ofNat 35942564571, Int.ofNat 10009234786, Int.negSucc 6894825601, Int.ofNat 1411573775,
    Int.negSucc 12196955737, Int.ofNat 6406118826, Int.ofNat 5269669927, Int.ofNat 315479006, Int.negSucc 200395692, Int.negSucc 1161965007, Int.negSucc 424875001, Int.negSucc 236601226,
    Int.negSucc 57730948, Int.negSucc 17820762, Int.negSucc 3125294, Int.negSucc 613268, Int.negSucc 79479, Int.negSucc 8874, Int.negSucc 1230, Int.negSucc 693,
    Int.negSucc 2, Int.negSucc 248, Int.ofNat 2, Int.negSucc 19, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 729416556913, Int.ofNat 1487506116837, Int.negSucc 1523312412629, Int.ofNat 1626174904013, Int.negSucc 1687990387085, Int.ofNat 1843465865057, Int.negSucc 1859600271788, Int.ofNat 2005933793911,
    Int.negSucc 1872413937704, Int.ofNat 1906779301078, Int.negSucc 1518488987231, Int.ofNat 1331004943806, Int.negSucc 667410738563, Int.ofNat 231020113361, Int.ofNat 522617636982, Int.negSucc 1040494615909,
    Int.ofNat 1458976913423, Int.negSucc 1697584302061, Int.ofNat 1366829822358, Int.negSucc 1042247684128, Int.ofNat 97138008399, Int.ofNat 568818632436, Int.negSucc 1194813627875, Int.ofNat 1459659687864,
    Int.negSucc 907458831616, Int.ofNat 361393034528, Int.ofNat 660988442200, Int.negSucc 1229352995529, Int.ofNat 957180834231, Int.negSucc 509834273461, Int.negSucc 616582719447, Int.ofNat 1235472808346,
    Int.negSucc 643638191365, Int.negSucc 36375579115, Int.ofNat 900545384092, Int.negSucc 1181178582134, Int.negSucc 245555245070, Int.ofNat 1286237193205, Int.negSucc 341564142017, Int.negSucc 672774365481,
    Int.ofNat 401438820420, Int.ofNat 133829932321, Int.negSucc 167942034492, Int.ofNat 25065085728, Int.ofNat 12284341502, Int.ofNat 5216542474, Int.ofNat 483494077, Int.negSucc 19144220315,
    Int.ofNat 6628616556, Int.ofNat 6511125986, Int.ofNat 1228045118, Int.ofNat 106670376, Int.negSucc 1379446481, Int.negSucc 539385171, Int.negSucc 322859990, Int.negSucc 81718418,
    Int.negSucc 26209389, Int.negSucc 4725223, Int.negSucc 955798, Int.negSucc 125798, Int.negSucc 14420, Int.negSucc 2014, Int.negSucc 682, Int.negSucc 12,
    Int.negSucc 366, Int.ofNat 4, Int.negSucc 34, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 685403195391, Int.negSucc 1221474123681, Int.ofNat 1313496623250, Int.negSucc 1103748271688, Int.ofNat 1121904353824, Int.negSucc 836046957224, Int.ofNat 748740813803, Int.negSucc 378136544492,
    Int.ofNat 159255485821, Int.ofNat 263422309322, Int.negSucc 594601131239, Int.ofNat 956620787240, Int.negSucc 1289818858224, Int.ofNat 1395596984796, Int.negSucc 1528060389254, Int.ofNat 1199938024869,
    Int.negSucc 951538791898, Int.ofNat 253921412205, Int.ofNat 302709795093, Int.negSucc 892329915821, Int.ofNat 1304522108131, Int.negSucc 1163355149592, Int.ofNat 933684561070, Int.negSucc 98479878487,
    Int.negSucc 586153113102, Int.ofNat 1029393773287, Int.negSucc 1196230881922, Int.ofNat 464479160070, Int.ofNat 248724868929, Int.negSucc 876333425832, Int.ofNat 1148362324671, Int.negSucc 289072970156,
    Int.negSucc 555902825334, Int.ofNat 873025803363, Int.negSucc 789482743926, Int.negSucc 326506519654, Int.ofNat 1203971940702, Int.negSucc 341564142017, Int.negSucc 703486682229, Int.ofNat 443450844406,
    Int.ofNat 156169736099, Int.negSucc 187649590239, Int.ofNat 10958888238, Int.ofNat 13645694252, Int.ofNat 19251744108, Int.ofNat 306315792, Int.negSucc 26489352194, Int.ofNat 6249223386,
    Int.ofNat 7579040370, Int.ofNat 2328136312, Int.ofNat 530372776, Int.negSucc 1576230586, Int.negSucc 660089062, Int.negSucc 424348023, Int.negSucc 111288523, Int.negSucc 37036277,
    Int.negSucc 6860445, Int.negSucc 1428080, Int.negSucc 191178, Int.negSucc 22913, Int.negSucc 3145, Int.negSucc 541, Int.negSucc 35, Int.negSucc 507,
    Int.ofNat 8, Int.negSucc 60, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 330933598218, Int.negSucc 690265049391, Int.ofNat 713478775244, Int.negSucc 800660508718, Int.ofNat 855172100324, Int.negSucc 992577039102, Int.ofNat 1040499008845, Int.negSucc 1194129415128,
    Int.ofNat 1174990617917, Int.negSucc 1276170859845, Int.ofNat 1115665228855, Int.negSucc 1070656294871, Int.ofNat 722680553698, Int.negSucc 465378208111, Int.negSucc 8456682819, Int.ofNat 420026764060,
    Int.negSucc 787812541653, Int.ofNat 1106030186508, Int.negSucc 1053034092366, Int.ofNat 961376941946, Int.negSucc 417809935765, Int.negSucc 102220738435, Int.ofNat 644516385852, Int.negSucc 1051376469463,
    Int.ofNat 878341117025, Int.negSucc 565925174078, Int.negSucc 164655992501, Int.ofNat 804288431595, Int.negSucc 862493389492, Int.ofNat 669001013374, Int.ofNat 127280524407, Int.negSucc 853626407789,
    Int.ofNat 736354102189, Int.negSucc 305346394464, Int.negSucc 440108388691, Int.ofNat 983143646891, Int.negSucc 261449402008, Int.negSucc 672774365481, Int.ofNat 443450844406, Int.ofNat 164839580582,
    Int.negSucc 198106592493, Int.negSucc 755731549, Int.ofNat 14182270523, Int.ofNat 32393656031, Int.ofNat 763969195, Int.negSucc 33409272180, Int.ofNat 5392852524, Int.ofNat 8400437502,
    Int.ofNat 3524422622, Int.ofNat 1044812341, Int.negSucc 1739273723, Int.negSucc 780340405, Int.negSucc 537686147, Int.negSucc 145905539, Int.negSucc 50307280, Int.negSucc 9568109,
    Int.negSucc 2046684, Int.negSucc 279046, Int.negSucc 35171, Int.negSucc 4692, Int.negSucc 251, Int.negSucc 77, Int.negSucc 661, Int.ofNat 13,
    Int.negSucc 100, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 432431537327, Int.ofNat 791377449822, Int.negSucc 839214833616, Int.ofNat 738264954349, Int.negSucc 749281817423, Int.ofNat 609502929237, Int.negSucc 561349630366, Int.ofNat 371173848907,
    Int.negSucc 240696557172, Int.ofNat 6345623386, Int.ofNat 206905672159, Int.negSucc 436688515588, Int.ofNat 677334923746, Int.negSucc 797814724756, Int.ofNat 938424890366, Int.negSucc 826387208099,
    Int.ofNat 720594550318, Int.negSucc 354528027664, Int.negSucc 10705568122, Int.ofNat 411551247727, Int.negSucc 769493368614, Int.ofNat 809536590553, Int.negSucc 748909689388, Int.ofNat 298005535242,
    Int.ofNat 202705241898, Int.negSucc 597681717575, Int.ofNat 859089526588, Int.negSucc 543508191139, Int.ofNat 60288822120, Int.ofNat 454741837688, Int.negSucc 831053322841, Int.ofNat 477180885762,
    Int.ofNat 112313440906, Int.negSucc 517338958587, Int.ofNat 688491127040, Int.negSucc 127429363064, Int.negSucc 589939239368, Int.ofNat 401438820420, Int.ofNat 156169736099, Int.negSucc 198106592493,
    Int.negSucc 5285693229, Int.ofNat 14283718483, Int.ofNat 41740462421, Int.ofNat 1475607001, Int.negSucc 39073578625, Int.ofNat 4318014677, Int.ofNat 8958010362, Int.ofNat 4698824105,
    Int.ofNat 1602594927, Int.negSucc 1861336289, Int.negSucc 893246366, Int.negSucc 657369498, Int.negSucc 184262912, Int.negSucc 65710743, Int.negSucc 12822602, Int.negSucc 2815127,
    Int.negSucc 391275, Int.negSucc 51781, Int.negSucc 6699, Int.ofNat 169, Int.negSucc 145, Int.negSucc 803, Int.ofNat 21, Int.negSucc 160,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 159473417978, Int.ofNat 335664592147, Int.negSucc 348771134219, Int.ofNat 398446373853, Int.negSucc 432448150793, Int.ofNat 510880457351, Int.negSucc 548361526685, Int.ofNat 638173860268,
    Int.negSucc 649150509687, Int.ofNat 713172381629, Int.negSucc 656471327047, Int.ofNat 639995529080, Int.negSucc 481073476860, Int.ofNat 337975535334, Int.negSucc 90092349514, Int.negSucc 160854142734,
    Int.ofNat 391835409435, Int.negSucc 614675974529, Int.ofNat 649364297392, Int.negSucc 636071059089, Int.ofNat 378160749888, Int.negSucc 63013730385, Int.negSucc 285540078350, Int.ofNat 603606019730,
    Int.negSucc 614470971004, Int.ofNat 484289681426, Int.negSucc 81312105676, Int.negSucc 379120019468, Int.ofNat 563578080262, Int.negSucc 560436427952, Int.ofNat 157199255172, Int.ofNat 363621029303,
    Int.negSucc 506795703247, Int.ofNat 393050800850, Int.ofNat 18608782511, Int.negSucc 477919629004, Int.ofNat 326181912974, Int.ofNat 133829932321, Int.negSucc 187649590239, Int.negSucc 755731549,
    Int.ofNat 14283718483, Int.ofNat 45123444694, Int.ofNat 1984069111, Int.negSucc 42782196104, Int.ofNat 3347976174, Int.ofNat 9285473586, Int.ofNat 5723991157, Int.ofNat 2140509472,
    Int.negSucc 1942377707, Int.negSucc 992609122, Int.negSucc 776100290, Int.negSucc 224274951, Int.negSucc 82564028, Int.negSucc 16516625, Int.negSucc 3717934, Int.negSucc 527145,
    Int.negSucc 72865, Int.negSucc 9168, Int.ofNat 656, Int.negSucc 249, Int.negSucc 900, Int.ofNat 32, Int.negSucc 246, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 230216209730, Int.negSucc 431418778909, Int.ofNat 447811691355, Int.negSucc 405320938823, Int.ofNat 403167538440, Int.negSucc 340986753078, Int.ofNat 308488622897, Int.negSucc 219161622960,
    Int.ofNat 143670864801, Int.negSucc 27004766811, Int.negSucc 93119423289, Int.ofNat 217067107837, Int.negSucc 354566721554, Int.ofNat 435279599950, Int.negSucc 522433452549, Int.ofNat 490881999694,
    Int.negSucc 442323893655, Int.ofNat 266571055055, Int.negSucc 59438816287, Int.negSucc 173677460044, Int.ofNat 405274155228, Int.negSucc 486260264578, Int.ofNat 493427117646, Int.negSucc 288349534270,
    Int.negSucc 1126836038, Int.ofNat 276698821561, Int.negSucc 502441155591, Int.ofNat 435769498619, Int.negSucc 205210204587, Int.negSucc 119793742609, Int.ofNat 431825202075, Int.negSucc 401005994729,
    Int.ofNat 150020335699, Int.ofNat 135436311598, Int.negSucc 361796744254, Int.ofNat 232870589763, Int.ofNat 106775538808, Int.negSucc 167942034492, Int.ofNat 10958888238, Int.ofNat 14182270523,
    Int.ofNat 41740462421, Int.ofNat 1984069111, Int.negSucc 44072186930, Int.ofNat 2776076525, Int.ofNat 9444022677, Int.ofNat 6482828329, Int.ofNat 2589672782, Int.negSucc 1988859372,
    Int.negSucc 1073610538, Int.negSucc 885471512, Int.negSucc 263212346, Int.negSucc 99820738, Int.negSucc 20453463, Int.negSucc 4716595, Int.negSucc 682441, Int.negSucc 97894,
    Int.negSucc 12042, Int.ofNat 1102, Int.negSucc 395, Int.negSucc 912, Int.ofNat 46, Int.negSucc 363, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 91871814599, Int.negSucc 194405988241, Int.ofNat 199283507587, Int.negSucc 226571766963, Int.ofNat 243060799536, Int.negSucc 284422433210, Int.ofNat 304414384140, Int.negSucc 350732688305,
    Int.ofNat 359672985093, Int.negSucc 391848962796, Int.ofNat 368630546477, Int.negSucc 358257791564, Int.ofNat 282670245533, Int.negSucc 204363134036, Int.ofNat 76714849720, Int.ofNat 63452622168,
    Int.negSucc 196980820242, Int.ofNat 331275393087, Int.negSucc 377882237842, Int.ofNat 391189193733, Int.negSucc 278263139631, Int.ofNat 113292194450, Int.ofNat 92289497690, Int.negSucc 299492504388,
    Int.ofNat 374363651702, Int.negSucc 357918375423, Int.ofNat 175648218801, Int.ofNat 83239237648, Int.negSucc 269766781581, Int.ofNat 362166574801, Int.negSucc 236497897793, Int.negSucc 18179112237,
    Int.ofNat 197284823806, Int.negSucc 258352755455, Int.ofNat 138968773185, Int.ofNat 84367110671, Int.negSucc 141432815324, Int.ofNat 25065085728, Int.ofNat 13645694252, Int.ofNat 32393656031,
    Int.ofNat 1475607001, Int.negSucc 42782196104, Int.ofNat 2776076525, Int.ofNat 9489450489, Int.ofNat 6886239259, Int.ofNat 2888080351, Int.negSucc 2011028048, Int.negSucc 1133062857,
    Int.negSucc 976913329, Int.negSucc 297982100, Int.negSucc 116153640, Int.negSucc 24355871, Int.negSucc 5749144, Int.negSucc 849022, Int.negSucc 125611, Int.negSucc 15204,
    Int.ofNat 1382, Int.negSucc 585, Int.negSucc 802, Int.ofNat 65, Int.negSucc 516, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 125476540485, Int.ofNat 236795991781, Int.negSucc 243752551166, Int.ofNat 222153579115, Int.negSucc 218727123720, Int.ofNat 186654074517, Int.negSucc 166734871950, Int.ofNat 120284068611,
    Int.negSucc 77329110585, Int.ofNat 15792470912, Int.ofNat 51322613005, Int.negSucc 118959523127, Int.ofNat 196889134588, Int.negSucc 245957478507, Int.ofNat 300143512936, Int.negSucc 293712254198,
    Int.ofNat 277449803188, Int.negSucc 191003118874, Int.ofNat 83688596367, Int.ofNat 51776288538, Int.negSucc 192204393230, Int.ofNat 272490373748, Int.negSucc 313379339176, Int.ofNat 239006492794,
    Int.negSucc 105806521641, Int.negSucc 65091723027, Int.ofNat 227165666026, Int.negSucc 273595131621, Int.ofNat 223142491754, Int.negSucc 70464018372, Int.negSucc 113336949346, Int.ofNat 200692619104,
    Int.negSucc 172712997375, Int.ofNat 59448730486, Int.ofNat 71643086435, Int.negSucc 111622790406, Int.ofNat 35942564571, Int.ofNat 12284341502, Int.ofNat 19251744108, Int.ofNat 763969195,
    Int.negSucc 39073578625, Int.ofNat 3347976174, Int.ofNat 9444022677, Int.ofNat 6886239259, Int.ofNat 2992683678, Int.negSucc 2019004875, Int.negSucc 1169221956, Int.negSucc 1042754417,
    Int.negSucc 325517360, Int.negSucc 130110968, Int.negSucc 27893789, Int.negSucc 6734594, Int.negSucc 1015107, Int.negSucc 154107, Int.negSucc 18474, Int.ofNat 1391,
    Int.negSucc 817, Int.negSucc 545, Int.ofNat 87, Int.negSucc 704, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57076418518, Int.ofNat 122417323195, Int.negSucc 122849571065, Int.ofNat 140467835567, Int.negSucc 147433751042, Int.ofNat 173109382370, Int.negSucc 182298992508, Int.ofNat 211246383129,
    Int.negSucc 215030802250, Int.ofNat 237115019204, Int.negSucc 224278227295, Int.ofNat 224008294768, Int.negSucc 182988924194, Int.ofNat 145113223448, Int.negSucc 73371588165, Int.negSucc 3115593092,
    Int.ofNat 85469301899, Int.negSucc 170224201037, Int.ofNat 215578535832, Int.negSucc 247720887440, Int.ofNat 207307847831, Int.negSucc 140598168485, Int.ofNat 25321735782, Int.ofNat 97603320461,
    Int.negSucc 183149743972, Int.ofNat 228112674872, Int.negSucc 177203703433, Int.ofNat 76682953650, Int.ofNat 49439253523, Int.negSucc 148353956525, Int.ofNat 161198503838, Int.negSucc 102454793309,
    Int.ofNat 3074476957, Int.ofNat 67455356291, Int.negSucc 82417900910, Int.ofNat 39486454613, Int.ofNat 10009234786, Int.ofNat 5216542474, Int.ofNat 306315792, Int.negSucc 33409272180,
    Int.ofNat 4318014677, Int.ofNat 9285473586, Int.ofNat 6482828329, Int.ofNat 2888080351, Int.negSucc 2019004875, Int.negSucc 1181338491, Int.negSucc 1077223262, Int.negSucc 343211746,
    Int.negSucc 140323501, Int.negSucc 30728281, Int.negSucc 7582431, Int.negSucc 1166420, Int.negSucc 181039, Int.negSucc 21629, Int.ofNat 1091, Int.negSucc 1078,
    Int.negSucc 139, Int.ofNat 112, Int.negSucc 923, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 83178039435, Int.negSucc 154557039491, Int.ofNat 162383977204, Int.negSucc 146609120550, Int.ofNat 148490277812, Int.negSucc 127133098669, Int.ofNat 119292633740, Int.negSucc 90134708305,
    Int.ofNat 68181967337, Int.negSucc 30444654313, Int.negSucc 7657646957, Int.ofNat 49951262286, Int.negSucc 98967382860, Int.ofNat 133487146207, Int.negSucc 176306254515, Int.ofNat 182810415998,
    Int.negSucc 192543156658, Int.ofNat 153403676828, Int.negSucc 110053119639, Int.ofNat 32187816957, Int.ofNat 48821724419, Int.negSucc 117479866355, Int.ofNat 173850979123, Int.negSucc 168872489334,
    Int.ofNat 138898517878, Int.negSucc 54388850057, Int.negSucc 34924236088, Int.ofNat 104143129973, Int.negSucc 138523971027, Int.ofNat 102955507978, Int.negSucc 44488204523, Int.negSucc 28842258627,
    Int.ofNat 66223150500, Int.negSucc 57131784788, Int.ofNat 34625422449, Int.ofNat 7212098346, Int.negSucc 6894825601, Int.ofNat 483494077, Int.negSucc 26489352194, Int.ofNat 5392852524,
    Int.ofNat 8958010362, Int.ofNat 5723991157, Int.ofNat 2589672782, Int.negSucc 2011028048, Int.negSucc 1169221956, Int.negSucc 1077223262, Int.negSucc 349315357, Int.negSucc 145722731,
    Int.negSucc 32564111, Int.negSucc 8205903, Int.negSucc 1288114, Int.negSucc 203954, Int.negSucc 24423, Int.ofNat 531, Int.negSucc 1349, Int.ofNat 384,
    Int.ofNat 139, Int.negSucc 1163, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27101449665, Int.negSucc 60299353471, Int.ofNat 59952564567, Int.negSucc 72568888443, Int.ofNat 76540500582, Int.negSucc 95508943088, Int.ofNat 101355333616, Int.negSucc 124623710380,
    Int.ofNat 128187008206, Int.negSucc 150509676081, Int.ofNat 145542989061, Int.negSucc 157832419006, Int.ofNat 137231964170, Int.negSucc 128547399328, Int.ofNat 88690584005, Int.negSucc 52908759664,
    Int.ofNat 924926786, Int.ofNat 52984134425, Int.negSucc 94195328282, Int.ofNat 136923471858, Int.negSucc 136927823789, Int.ofNat 133275437057, Int.negSucc 82135566809, Int.ofNat 27698397971,
    Int.ofNat 36277231308, Int.negSucc 91721192427, Int.ofNat 103275953544, Int.negSucc 99820298466, Int.ofNat 47488160246, Int.ofNat 806224825, Int.negSucc 40891404956, Int.ofNat 61826572210,
    Int.negSucc 37591716899, Int.ofNat 23410038401, Int.ofNat 4635588035, Int.negSucc 15083014254, Int.ofNat 1411573775, Int.negSucc 19144220315, Int.ofNat 6249223386, Int.ofNat 8400437502,
    Int.ofNat 4698824105, Int.ofNat 2140509472, Int.negSucc 1988859372, Int.negSucc 1133062857, Int.negSucc 1042754417, Int.negSucc 343211746, Int.negSucc 145722731, Int.negSucc 33199889,
    Int.negSucc 8536541, Int.negSucc 1367141, Int.negSucc 220638, Int.negSucc 26620, Int.negSucc 147, Int.negSucc 1603, Int.ofNat 965, Int.ofNat 166,
    Int.negSucc 1411, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 63574997393, Int.ofNat 115677226689, Int.negSucc 125950094649, Int.ofNat 113268543683, Int.negSucc 121055364266, Int.ofNat 106126331844, Int.negSucc 108773043378, Int.ofNat 90020821082,
    Int.negSucc 83898081154, Int.ofNat 60192134598, Int.negSucc 42074538708, Int.ofNat 14440519568, Int.ofNat 15732277545, Int.negSucc 42008612849, Int.ofNat 77623464356, Int.negSucc 92188643287,
    Int.ofNat 118517219732, Int.negSucc 109575851891, Int.ofNat 109121816991, Int.negSucc 73518882455, Int.ofNat 40248842637, Int.ofNat 5150423077, Int.negSucc 51699968015, Int.ofNat 73101489428,
    Int.negSucc 94964846653, Int.ofNat 71568747744, Int.negSucc 49564927775, Int.ofNat 7031045344, Int.ofNat 30384835928, Int.negSucc 40280339075, Int.ofNat 51110339712, Int.negSucc 23839505765,
    Int.ofNat 9798866469, Int.ofNat 3010134362, Int.negSucc 18585562104, Int.ofNat 2882707768, Int.negSucc 12196955737, Int.ofNat 6628616556, Int.ofNat 7579040370, Int.ofNat 3524422622,
    Int.ofNat 1602594927, Int.negSucc 1942377707, Int.negSucc 1073610538, Int.negSucc 976913329, Int.negSucc 325517360, Int.negSucc 140323501, Int.negSucc 32564111, Int.negSucc 8536541,
    Int.negSucc 1394546, Int.negSucc 229425, Int.negSucc 28025, Int.negSucc 757, Int.negSucc 1811, Int.ofNat 1519, Int.ofNat 191, Int.negSucc 1646,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2964869018, Int.negSucc 2704146866, Int.ofNat 2144172433, Int.ofNat 5746797679, Int.negSucc 9166041489, Int.ofNat 22401337437, Int.negSucc 27488752480, Int.ofNat 45947459153,
    Int.negSucc 50785110696, Int.ofNat 72549216966, Int.negSucc 74064763082, Int.ofNat 94415506463, Int.negSucc 88564565502, Int.ofNat 99973905820, Int.negSucc 83355234639, Int.ofNat 77951257538,
    Int.negSucc 51236699023, Int.ofNat 26455938449, Int.ofNat 1956590212, Int.negSucc 37071410719, Int.ofNat 51878509488, Int.negSucc 76893273004, Int.ofNat 66121305229, Int.negSucc 62593522664,
    Int.ofNat 33211747942, Int.negSucc 4553348181, Int.negSucc 15870573964, Int.ofNat 42312614784, Int.negSucc 33617070187, Int.ofNat 35110506949, Int.negSucc 14586071660, Int.negSucc 2139579906,
    Int.ofNat 2682743291, Int.negSucc 17876403160, Int.ofNat 4455691668, Int.negSucc 6321496951, Int.ofNat 6406118826, Int.ofNat 6511125986, Int.ofNat 2328136312, Int.ofNat 1044812341,
    Int.negSucc 1861336289, Int.negSucc 992609122, Int.negSucc 885471512, Int.negSucc 297982100, Int.negSucc 130110968, Int.negSucc 30728281, Int.negSucc 8205903, Int.negSucc 1367141,
    Int.negSucc 229425, Int.negSucc 28508, Int.negSucc 1117, Int.negSucc 1948, Int.ofNat 1953, Int.ofNat 210, Int.negSucc 1848, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40111877073, Int.negSucc 69815487846, Int.ofNat 81098046725, Int.negSucc 71464950393, Int.ofNat 82962747765, Int.negSucc 73436235865, Int.ofNat 83520283972, Int.negSucc 73053686432,
    Int.ofNat 79037685445, Int.negSucc 66552639498, Int.ofNat 65070279830, Int.negSucc 50149509396, Int.ofNat 38429074918, Int.negSucc 22373442673, Int.ofNat 544195369, Int.ofNat 12731906392,
    Int.negSucc 39187194975, Int.ofNat 43745981789, Int.negSucc 63813744636, Int.ofNat 55227119887, Int.negSucc 57314719961, Int.ofNat 38383613138, Int.negSucc 19850524076, Int.ofNat 2989823903,
    Int.ofNat 23533842917, Int.negSucc 24632603192, Int.ofNat 38759387044, Int.negSucc 25175558912, Int.ofNat 17781147218, Int.negSucc 8124513978, Int.negSucc 9731468820, Int.ofNat 3456363030,
    Int.negSucc 14298144137, Int.ofNat 5642694072, Int.negSucc 1932903155, Int.ofNat 5613305789, Int.ofNat 5269669927, Int.ofNat 1228045118, Int.ofNat 530372776, Int.negSucc 1739273723,
    Int.negSucc 893246366, Int.negSucc 776100290, Int.negSucc 263212346, Int.negSucc 116153640, Int.negSucc 27893789, Int.negSucc 7582431, Int.negSucc 1288114, Int.negSucc 220638,
    Int.negSucc 28025, Int.negSucc 1117, Int.negSucc 1996, Int.ofNat 2193, Int.ofNat 223, Int.negSucc 1996, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20383627199, Int.ofNat 41010482027, Int.negSucc 39092391236, Int.ofNat 36825148337, Int.negSucc 33807109889, Int.ofNat 27976699515, Int.negSucc 24300840541, Int.ofNat 13928898243,
    Int.negSucc 10153567356, Int.negSucc 5047480892, Int.ofNat 7950887425, Int.negSucc 26680879503, Int.ofNat 27169045842, Int.negSucc 45737169367, Int.ofNat 42021012024, Int.negSucc 54486710278,
    Int.ofNat 45682286593, Int.negSucc 45975089964, Int.ofNat 33848640484, Int.negSucc 19968714204, Int.ofNat 9769742616, Int.ofNat 12307193387, Int.negSucc 14319124850, Int.ofNat 31720318625,
    Int.negSucc 24334975174, Int.ofNat 25897740074, Int.negSucc 16914719581, Int.ofNat 3464022513, Int.negSucc 3168775661, Int.negSucc 12325037945, Int.ofNat 4715390020, Int.negSucc 9505185257,
    Int.ofNat 6098885545, Int.ofNat 858810449, Int.ofNat 4412473604, Int.ofNat 3967893166, Int.ofNat 315479006, Int.ofNat 106670376, Int.negSucc 1576230586, Int.negSucc 780340405,
    Int.negSucc 657369498, Int.negSucc 224274951, Int.negSucc 99820738, Int.negSucc 24355871, Int.negSucc 6734594, Int.negSucc 1166420, Int.negSucc 203954, Int.negSucc 26620,
    Int.negSucc 757, Int.negSucc 1948, Int.ofNat 2193, Int.ofNat 227, Int.negSucc 2074, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12063577727, Int.ofNat 15602533441, Int.negSucc 25627962376, Int.ofNat 18384832505, Int.negSucc 29854974713, Int.ofNat 23527711487, Int.negSucc 35886026839, Int.ofNat 30019303917,
    Int.negSucc 41936731545, Int.ofNat 36039270932, Int.negSucc 45260053084, Int.ofNat 38952861445, Int.negSucc 42560157002, Int.ofNat 35891963117, Int.negSucc 31329132237, Int.ofNat 25180239925,
    Int.negSucc 12056405225, Int.ofNat 8245043462, Int.ofNat 9870986684, Int.negSucc 9405711229, Int.ofNat 24988844397, Int.negSucc 20117922138, Int.ofNat 25152629886, Int.negSucc 19219235510,
    Int.ofNat 11160863494, Int.negSucc 9495281782, Int.negSucc 5245212785, Int.ofNat 789001823, Int.negSucc 10977498617, Int.ofNat 5740742911, Int.negSucc 4937719251, Int.ofNat 5732436312,
    Int.ofNat 2219474019, Int.ofNat 3036421073, Int.ofNat 2730720921, Int.negSucc 356600625, Int.negSucc 200395692, Int.negSucc 1379446481, Int.negSucc 660089062, Int.negSucc 537686147,
    Int.negSucc 184262912, Int.negSucc 82564028, Int.negSucc 20453463, Int.negSucc 5749144, Int.negSucc 1015107, Int.negSucc 181039, Int.negSucc 24423, Int.negSucc 147,
    Int.negSucc 1811, Int.ofNat 1953, Int.ofNat 223, Int.negSucc 2074, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16616894860, Int.negSucc 37031477923, Int.ofNat 33247384424, Int.negSucc 36443065504, Int.ofNat 33050316872, Int.negSucc 34746242593, Int.ofNat 31959627181, Int.negSucc 31019193864,
    Int.ofNat 28976218242, Int.negSucc 24248894226, Int.ofNat 23101558096, Int.negSucc 13917734389, Int.ofNat 13905153084, Int.negSucc 813070305, Int.ofNat 2234611599, Int.ofNat 12325410029,
    Int.negSucc 9357101910, Int.ofNat 21096932348, Int.negSucc 17142428628, Int.ofNat 21406475324, Int.negSucc 18082005746, Int.ofNat 12712757455, Int.negSucc 12194956455, Int.ofNat 86759826,
    Int.negSucc 3266408763, Int.negSucc 8226898587, Int.ofNat 3653847631, Int.negSucc 7575935384, Int.ofNat 6027314929, Int.negSucc 1495088737, Int.ofNat 4700991915, Int.ofNat 2500429260,
    Int.ofNat 1717860781, Int.ofNat 1664411627, Int.negSucc 776853699, Int.negSucc 386908658, Int.negSucc 1161965007, Int.negSucc 539385171, Int.negSucc 424348023, Int.negSucc 145905539,
    Int.negSucc 65710743, Int.negSucc 16516625, Int.negSucc 4716595, Int.negSucc 849022, Int.negSucc 154107, Int.negSucc 21629, Int.ofNat 531, Int.negSucc 1603,
    Int.ofNat 1519, Int.ofNat 210, Int.negSucc 1996, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5459395093, Int.ofNat 16323052723, Int.negSucc 10035033282, Int.ofNat 14903305759, Int.negSucc 7372071133, Int.ofNat 11966400754, Int.negSucc 2963763068, Int.ofNat 7430636236,
    Int.ofNat 2916503557, Int.ofNat 1444050074, Int.ofNat 9495094049, Int.negSucc 5357089976, Int.ofNat 15318776034, Int.negSucc 11687936783, Int.ofNat 18409400459, Int.negSucc 15777147809,
    Int.ofNat 16999262456, Int.negSucc 16026857479, Int.ofNat 10782418781, Int.negSucc 12026636874, Int.ofNat 1950492043, Int.negSucc 5260131073, Int.negSucc 5264546218, Int.ofNat 1355243955,
    Int.negSucc 7198465504, Int.ofNat 5175661773, Int.negSucc 3918249333, Int.ofNat 5448030225, Int.ofNat 532675393, Int.ofNat 3316773264, Int.ofNat 2121029212, Int.ofNat 632244374,
    Int.ofNat 834819814, Int.negSucc 970241579, Int.negSucc 466925408, Int.negSucc 939769177, Int.negSucc 424875001, Int.negSucc 322859990, Int.negSucc 111288523, Int.negSucc 50307280,
    Int.negSucc 12822602, Int.negSucc 3717934, Int.negSucc 682441, Int.negSucc 125611, Int.negSucc 18474, Int.ofNat 1091, Int.negSucc 1349, Int.ofNat 965,
    Int.ofNat 191, Int.negSucc 1848, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2279204030, Int.ofNat 10691394888, Int.negSucc 5085783598, Int.ofNat 11490253169, Int.negSucc 6597900705, Int.ofNat 12863484512, Int.negSucc 8862253481, Int.ofNat 14342862963,
    Int.negSucc 11433238348, Int.ofNat 15222648727, Int.negSucc 13624598181, Int.ofNat 14671249896, Int.negSucc 14583657545, Int.ofNat 12024908078, Int.negSucc 13538059500, Int.ofNat 7248913215,
    Int.negSucc 10199872046, Int.ofNat 1349311264, Int.negSucc 5141766814, Int.negSucc 3694790140, Int.ofNat 187559918, Int.negSucc 5840198077, Int.ofNat 4042782250, Int.negSucc 4453746321,
    Int.ofNat 5329531327, Int.negSucc 1141631658, Int.ofNat 4219535954, Int.ofNat 1325914068, Int.ofNat 1917033648, Int.ofNat 1462535615, Int.negSucc 131160086, Int.ofNat 259935470,
    Int.negSucc 986334264, Int.negSucc 465716918, Int.negSucc 728456356, Int.negSucc 322030889, Int.negSucc 236601226, Int.negSucc 81718418, Int.negSucc 37036277, Int.negSucc 9568109,
    Int.negSucc 2815127, Int.negSucc 527145, Int.negSucc 97894, Int.negSucc 15204, Int.ofNat 1391, Int.negSucc 1078, Int.ofNat 384, Int.ofNat 166,
    Int.negSucc 1646, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_4_r3_e0_M : List (List Int) := bx_LL_4_r3_e0_p0 ++ bx_LL_4_r3_e0_p1 ++ bx_LL_4_r3_e0_p2 ++ bx_LL_4_r3_e0_p3 ++ bx_LL_4_r3_e0_p4 ++ bx_LL_4_r3_e0_p5 ++ bx_LL_4_r3_e0_p6
private def bx_LL_4_r3_e0 : List (List Int) × Nat := (bx_LL_4_r3_e0_M, 158949199581164)
private def bx_LL_4_r3 : List (List (List Int) × Nat) := [bx_LL_4_r3_e0]

private def bx_LL_4_pms : List BSMonomPM := [
  BSMonomPM.mk 56 12410980 0xa9c8fca251a8452a13e true 0x2a064280a89e86e30b66f82186bb14a143ce6e8b84090f518059917200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eebf89e19f8cedf98ac184de860d4991426f6a2491deb980fab6061000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a50b07764b9d944b3892323fae2f04c44c09b27eda81c16c172c8b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e1100fda2d52d2f72c3da5a3f1e854827fc01f10af7b16ba09f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8fe5c763cf5dd3b2d0fad555246b5fa0f91dd05bc796c60607acf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000774e99bb0912ecf7777ed579a9424ca6af176b455a9927c28e04d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000979785ad1653ecc34a102e66a21d1ea840338b29604ba4629cad688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dfa4077f2a727ba34506e8730cd2156afd8db5a3e95a95cd65bf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055bd2124299914c0d2a579068396b96fda609798712e1174813d85000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000398bd69d42de71c10a13736dfa60427e5cb362c5416b90446459e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c7c92c2de152ec64b146bdeafb2d8fb9e4cfbd50149aab83d6e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040fde7028518a63d30ba14bd33e3e63a260a80c2496e8128b9d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e10e04e5734836b0fc81fd5bbe8f29ba6751148ee6bc6dfe060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b4cc90b9605e30383b18f7405e107eb39833a1493af4d3758100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c2dd673c7464d04e8d32339fdda431be9a8b6f7aa060497e24c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a2c468e181e7bb1566a21cc30cffacb56336fa32a1e0d2207f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004312fa1ffd4814d5d30816e6f3b5e88ae2904d1ce4dddaed02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9e201069e70757030521c50eb803278104cc361f8e2218270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079db8476ff35daf1a2c94839dbfbee3ba3553ea2782e2815000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035c88f70693fbc6ff17a40c6c5ab6d1debf98a69de375e0f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab214e4f1c6338b472d08cbf2970ab8eb104fa85fb7cd6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8ce674f61726fc04f404c4b59d54ed75be28de81cde92de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb77040c7d69b734b24c781a58a7d78135bf10460d5c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be2a5bc18f9e91bd1d6710f7839d94c5242883832b278c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a22653e6b6937ecadf5b0135900fb6431f0e9d8d27de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000727b2979bff5afa607df9346a7554b1def63101b2cfa9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d2316d5395b1d720e7a6a9320d90f6002abd3534a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efff07fb10b174d17bf189a484a08bb59e1b7b1fc964800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1a83a1ec22680c1d6bc51216414bc8323679770c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191fc976f910ba058e16836e0d46b4e5f41b9b2df8670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e083c69f6811b224954e5eef54a295fdc6e71f5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002154649e6ed78a46ee81dd3c9f025d6a6f0eaee6e8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ab23d7fa8fd193fdd655cb7622bb6717edd6d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229c74345d60b7bbfea0ef5d9116b3863499a12900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a22c85f8fba8cbb3be508a3f966cd4a81589800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb6a1be754062d0e7d41682ae6f6d6065925b500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002476a9d5901ccadfbed314a52fd67f672366800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c84ff954f473c99ddf6eff3bc741c8e5bc70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002860003e0f29aec80c4d4c20a1a7eae4b6300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077f94375c3706d40fcca70ea650aa1beb2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e63de4a37cf43ccb7cc7236df7a66fc620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000265529c6bbf4e80023cb6d0f974e7af188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2e3d53b9ff497e1164ec602cab91de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086ffb6ad7ec36ddbd83842ebbd07d0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d61ded2dfbbec8052a4e158e806d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013b16ddf2b54f7567b0dc8770b6cb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed79b9726208a700d66e0ef1f15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d72928ce147776ae1d09161a69000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000197bb94f21a69a18e5f863d1ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9890166f04be2ac9637135400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160e701d3ee856a35ee8cbd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb3905bb81a309c0c8e1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f76d23dea8ce056fda9 0x4f3ecabf61c1429b1e2c8ab71990531e3218cd7f94f0a7865d3588d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b12badfd1e1116cdf7fcef1efda314eb9b79bb85273133b90b4b05c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000405439a15ea11d6fc2f51770733320b5419a109a6250a70d07e43a330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc87d2004a46d1c64efb723154658477e7bbdcb7fe2a8bb4a9900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009158432b1bad068bbd48beb330998958a8350478ba8fb21f41855b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e35f5331db16727f14a484d2702d4eb63378a16584397f5990a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa83532575dcfd8b6618a23103264ace98a1a5d75c9342e73c473360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b74a12c1e9335e05ffca51cdd9dd197cb14a81cd51baa67136bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000782a5869f5268d360cf349a9723a6976a96730b071fdb7f9bb313c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cd49d8419ee7197ebf3242dca97a8ddbbd829bbaeb464e24a62e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000377d28408816667b1464eb532b4635cc99744085b8e1bfed4714bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c609cc4a7856823c968ee16286a8c5d09c5e400bda999fa39d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c52e7df4b8fd5beca8e1c9cec1e20000dc5059b927b0cad835d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae48cf3fe67a1ea7ff5fe4d95637d70e3cfbb2445d4080b4db6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041acb0e28704ad84275348466ccd9454f4f8047f80883a52345900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002514fb423121344e7b7e65e6703606bd01c214e71a00e458876400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b40c153389c5cbd07f49e9a98d91978fc0d8cea6accad9ec1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011396d038c69819dfbed09d73061fd7be28149ed2939d2df298000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000175b793e73039454c023dce30b44ed05022f6a0e69ace086680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006272d72e042120e1030c24f66fc69b0bc217c813c4795b6f38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025424d0fcafaad35a2002639c15578cafe12c75682b6ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc1857bdd691164bdaebdbc5bed64a17c36ec132e908cb080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e2afc6470b445b5c4a4ec0f7329c43e0ca20cae398411e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006438172600d39f66032f4bac15dc86dc0bcee673b3aedb5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cd0bcf8977b727208ea448abdec7744b16ed8e586fec8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001234ec819bf2a804f4e3dd987772cae3a0b0a13cdf868210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002342201206398952628cd5bef8e5282903b19bd9a7c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a996e9940373633a5738a5718ad87580ba79b4ca8aec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020f5fbfc8fad648c562c573666ea318ad46d366ac20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fe610ec19bcf30b91f75a1fc96e1756635b78df5bdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bb8745ba4b5f8525af9e0b6dafeedaedf81e1d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077408e607af65d9dea4d4f996fa4d8703858bd13cc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ff2b20d10f579afc257ade689184a173da0ad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c33542f5bf85bed92b8005768e048f553ce4b672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e01c81e9c0c114b27042f3f0e2835b07c820020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000801dabce3f476c8d80572b90b612c7689feec3880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007865832df27dfcfc1e5a546e4a0051c0e796f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000597493ab914f969c703acd3e00c6b0ef5e13f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0e8cb1b81c61fd2898b638215ae37be4d7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002eb1896f92e5fd15cb681679503e2b25a58b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093364456a9b98088fff656b1dac7341e3380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b801f71257142f2f6d59a5d00b456feec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a9f2c10f17d19666bd10b8893d047856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b8de17d507af18ab47bcf8e10227ce08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000245f17db9cf46f6f97512ca6647e64700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d99cbc9319178995452b068ae32300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000910ee20168c08ffc8eada7f2972740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001983c1ba1e240f320748afe38106800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001504851fb6b02f1303688aa2ab90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e06efa191163cc21109a8034400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1f69e4b86d2c3934118c5640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d5021f41bd2ba4c7136ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e28a986fd4a1e6c9ba43a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eaeaefa8a8ce114585a 0x2bfbb1b85093e7996982f7432f6df73b98aa7bc29de482abd3e37ba79e3979b859736f85841ce00db2b5d746bfcc8d5 0x5a926bee6b78928cec45800ba3ab344dc17ec93eb1954196bc5593fb9d30c99929d8983d35d14cc724d65f5437916c4,
  BSMonomPM.mk 56 358586050 0x78e746d9347cfb3fc6b true 0x622ed6bb2404bb1de8f46d0b533ca8cede0cd3bcc8d351621bf2efb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5c75456124a30c55e4ff48e2132ba140946b008733e7ed99069269f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b6dd26ec3295622d797d9d1dc4403d66e1c3785bde765675ee08070a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a57b2bb7748a0f0716355b1a167e326e2c2eddf47ef3649e349bbbc20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140384f499147050205cc324370244b8ba4c1a7a2504b178da9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcc8cdba79843ac9275b2e224b14541c117dd0c1bb1ca9741ca5fb78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000194331c6bb93a1f196cfd86cb0771b578a1c336d84694cb597d2e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081ef206e4f701e6ac94d7773be33f3d7820fe8446f4d0596e72103d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000839ec4638a3966bb5475a4c396f15550d48120483626669a223100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b07f8a23e99b986bfc5a4ef7565af3e72d3a891d7014a7c534211600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012cafaa8bc443eaf77ed6560ef3132a2ca812ce47dbde0fa0f6b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ca4a818a36d0d621dfb87ab8275bb97fca613247235e8cf7e1b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017cc8a3c5d8fc5875b8ff3120914fd7f60c6a6d29bc814a1666e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045e451a7d83c65a1b99e0109aed90bcb5c1ec6f23853ac9e549f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318940500b02ae5c47abd5db651ad0c2d347110c4b8b72323000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c39060205c4269908ba6e7692eab9f99e4e7e44c4906193f2e2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a95632e5762ad7e24e3d01e4abd142a676a19e522e6964a10e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a467de1ae752f9a9f8e5e56ecd7107a16bfe2e1c2b6841b2c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044c343108251c608a9f8fa83b3f5fb4c0807e8a5161d99fb880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c09eb1a91b20a3edf18b364d920161f28808fff93ab2d2430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154c949a6d7f61e4d82fdce741ca82009d969ec6619a69e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a1d03384fb2c9d8a806dabb87fa51b6c8520db5625001e68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052a334475096f9a2c4645f78d2dac82b01e488467d09de4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cbbfe9d9cb326752f5d1c5cbc8be2c0dbd20764bb0e6a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000feb234e9b70cfe9db81595298a3c84205feefd7405918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327b5fc0146190b41b86af03b9e4ebed8ac9454121cde0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000273337526b1951cba48a5a53d1b21b89c8880e9b9098500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002246dbe15c0f131d035218bd87f93ae7f0f9e8d505c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d10528e5343e644c49cc8e9d5a0f63b48be3496274a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018f173b3d2deee2157f6990119fc372bbbbfcd4d150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000784107c9b8b250a4184bbd8c049bee29db3ba1629400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002938c741dc8d92af2c6d691e2e3bdcb81514ad718000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009385fd684758e548f609d8e44c223f27e4ca735ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006734744370794cbda891cd33326258a0756f2ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c6d713a90567481558e104aeeade111b45f1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cac0aafdf2cab5f7d4e8ad0d7791a4d8eb84f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066019fcb9de6987b451f49172976f156ea8f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114b16ce1e65eeaf2778a83d8778f51d596fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003761b247eab03dfb6ecfe8074192e0fd4c854000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001014675ff6dbda9d83cd258506bf9b8df7500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e8e598d6a55738878e17fe8b20d0fcfc2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fd2d4db08b56fa88f545f42a5d9208e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000620b6f16ce32f1acfcb7c8271f97435d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400e449a5b3111ec27ccd3480926306000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b5e93baa92aebb924b1663f94ab10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa1020bb83a8e35c0b7e61814187e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252ff4953edb831ebf34abb82fe48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d984f2e53c27b207d7b851e130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bcfe1dbfd5a9674af34440ae40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230bef0572eb812147796551400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000185a5043e4c2c029ed0079500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d04bcc4f95f2cbd92d326000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a952f66a598c610cc09 0x33664d52bc4e4df144bea7a7fa9237c7924ce4081e1e5e6113f0062ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c9be24dc01725ceb6b6f6cf4ed05bb7d53edbaa073e4674db6405d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ad5ec3778723eb42417c2af33dfc6dc643a35580a2af95ec748b58a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a07764ec4b8bbeaabf1be7dbc81b637a524b4923c9608773c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdab34f379786845577183c1855788079de4e3a50a70926cc244eed800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007115a607d3881676b9c72f545f105cf37546507b92808d762758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5be3213bc223ca2463bd475619287bbeed54d0f95828bf58e9f2c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041536e241ba9b8556aec627735c6aab8df21de1227f7a37a9ee6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bdb0d0e80812f311f61404e855cc80f0df89b66f0df40a4b0160df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8951004140a3dd294ad360a8900445e4644ca51d58e600186ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b7a9f543fa9c4988a32e4b8011ab5dedf2996053e0fec5b2b3a74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168b4fd3a23888daf7b1f17516b669dfb3c4be08975b0776b86d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096737c5d790cc1c8330cc0cd302832edd19da58387d83c56fe3b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166e2b380298c27f13ca138cc1b3bdb2d5e261da08262372a07e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e3de0736d6bf2eab09ee899856b7c1a4effa4fc217a02864625c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed3b4c209fcbd1508f7efbc291430d8277fa5dfeda609c0afa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a01d176531deff66efe5d52a55e2d79672dddae8761627e0260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fdc9c7c432cd952383f7502d05d6d0a1d141456107d5a786e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c4431aa793a001fda815f56257f607f112748997d1db82c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002782ebc73daa1d3b0dbdf7877d4d8b9d94a8c60cff85e994100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d066d614664d48707e76d838a03d28e2690784f50c2591d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acd4954bf48331813d6152f622889b330dabad44d697c532000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f49b4594d12dbd632dc5c08ab0ae89b13aa5d0714800d1600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254ed6a0e3ff88d048dcc554dae09857085806ca24d5f0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3d300a46b3c6bf7b750029087d1dd0d27361a2f54fdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066c13e476bd0bafc528ee55fae7432fac883be4a181763000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9bf71fa6c5978bf5fdfdaea398befab380bd05e8fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e23001a4d7324241a64d87a79c21a7dec52d9316bafa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ef8a92f3abc3b6862a0e86a288fad6a2b9ef5f04e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c8d0767098ed085ee03f77338146deef637ed6d98600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071d71cd9e2146050327328163919425a7fde63840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022570fdcc0ee14251dd5cff8303a223e3fe0fc63aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074d09dc280c56cadcf85d4a802b427714f8fe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252d7b5373a806fb3c0c8deb1d7f2021c4f7546fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c20f158383a2338d09bacafb20450a7b7b18800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001efc9af771828752fa580089307cc024a3f18ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e11ab94c5f1726cefc240b7e726eb67be6900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001383fbfbb870fd86650dd75b9eb2768c36238e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460bbfbdeacee613a1fe5653238fed7e76e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913782dfe7eefc995751fb51e8466e70e3e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035688d4ecb75cb07c6ecf904c71a8d8e4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030807e5e5cdd6ad9829c3129cd10e617f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001acca1d431c587f9b2e23509a02ef5a78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b427b5642f910cb66d4bb7403138ff300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000874fbd4c1c8321674d7ec4c7929fe4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf1a6c83b899e667af1f0a275fa9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018f2b6c5db1ee869c0142af8df4c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b83574a4d951738328ba8d3cfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263fae270c8167c089334155c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b2df67cc2fab63fc288a77400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190f7173c98b59f7a19c96a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf1d289e2513b728179e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae26cd0a598b0b1358d 0x6fd7600b6bf5f2079281b25293f95745375e93c1d6ce79d5a1e1f8e389e07f4f0e228d2e97c2830dec169bb3d757fdbf 0x35baa278e48dd1d229a8da29b4a40d7114bba29efb2304f4286c271517e743fe898b2ece3f6bfcf324dbe358c59fa155,
  BSMonomPM.mk 56 272046021 0x7e0ffb1b2ac134d1b26 true 0x4ae157db53ed3be6900ca850d0887948b91f20dd2311076c8773b3de8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a330ee8affa0928b6a08d1ae9aa105df3c24c26f2dbf261bad7a4fe6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a73ea56b7943e636dd8038f577c35d1ab83572485291b821a75493c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eb7b1948d9567e2d7a9f68e016a2601166af7df0702d77fec70568f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090fa0a11da9056109f356a69b5a4b262cc1b123125e62fa0cf6307ad8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064434b98bc2209f441e5703d62850a8b5685a47b6abceaa9e72880fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002df2a65c066f64ede40c6fe035f12c859bbd53868c73bcf6fd98fc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000edf71d9ca21e67402493949da3056b4fdf5ef031e97eb3120af91800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003943e0d9fa45a23c6ebcd32600b17817108237e75b6076807578f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acd834f6da912687767de358ca88c7173f59e2163c1ba3fbd9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b928e8082f147ec3da110987e316966847bb59d2e6af898958000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee75967a325d9393c8e4db02e753a9fa50351b47800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042d10d4c27dd5dccebdf4807586f7dd0fc04e4a63428884080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037a696a27941821e10031c1be78b43a90ed90efbf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab25ab83bc66ec1f2eb18073e7e7e440068c421fa9fe8cde00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001acc129ab8683854852f05547ebcb40f86bbdb5fd36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca672487a0d428bcbe9e3aa1787917a21ac40762c5c949c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000467b6b32e1a8aac4a96c1db8ae06addc542b0653a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484addc0eb179dc203f034cd5afea2b26376ad0164ba1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005772b776ad880a8ed27b8d65baf6c0566edb91de74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d5c6ff5db0feac3b79daa806e21f727800df86127c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c09d823cba18b10eac2887f3f299393e87e6820800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a0d4e36d26605932d7a1642d5dead9c1540181143c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018ff17ef1db392d361725e99b2210f386da6505e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196274f2c0e7f8cc1fe2450f6deb748fc50ff4dd53000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ac3d68829e0d478ee2fb9cd5c05898aa1d8a4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd939ce621ca5383a917a32d5ad7652bafdbe2940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e5bd4a61f374a070a8ec1b37580756fb098200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196b7041321ad514060d09780ce9f117596db880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241cb8dffacafc348366631d4d0b232dd79f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011034ac50c72e75df3d387d68e12de77c92c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ec192df0b9405f600451388ccce2f2c26040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086f630e9d0f937bc2c57b4ca33f878a8b19800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a3d9c6319b5c6a9a4cfa7f862abdecca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301747410117f845248a1e2715026594020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017231783efc68550f86cd85d406989390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be2fa902241d24b69c64fa3eaf9d4dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083fc68cdcfe5f9b53d38ba76292cd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f5505313706f0ced2d0fb53a5f95c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5eddcdae77c32fd35c07b44c9f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003411fc24d33d9a6f34e071cd7f50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ef76f2218f774fe35e3aac60400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f03ebd1a663373bcdc71b2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021dec3e4aa539b5052d8d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc190dba6e3e7c0f4ebc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd97b8c0975c2843f65 0x273799d7ebbd674233ab8b8e47e363db3aaa2f0c0e3fafbd53d8a2cf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c195e252fb5e578b4e25fe282c83b91613e17cbb3cd978b14009cf9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005df7563a92190e0e9cb07ad8695f74d60a68ee6ae172bafd56307d8040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000916c4026a509d9a4ea6605f8fbed5a7814711d2da5168ecbc1d320c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f8bbf5995a8ea4b55ccaaf5e00070823d265f1319853d9ab9e637ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004723e4fdefe46004638797a47b0a2977409e38735097e39754114890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b361ec14c459a3b2cfe4926017067bdb911dac04103fb114ad2a0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c565d2f6b6edcde4e42be4b276c2310cf02f0cafee8e9e0cb8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198a793c3ee3f5fb07fc08a97a21e655242cc797326ac23fe5508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460d732a670efea9c488145af5d35009c859b7b0acc3b0b293200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab613092d8500f6a6a57473cca7b56a2901c148e57d6d3378000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa4d790007a566ed9a2e53a7238dc585a8aa9f2ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7935376bd2c8820613024a26db3454eb7ab9b498f8fda1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b691903e9e33e6dce12a0791fda3701146869c66bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460ba65f58669e3b06bb30b45639f2608353ca4696efb5620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306de96183020b7ad66f3998b3c1433721a46569ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b89f637a55ce9c83f5722ab5e5f6f46fa7264e7c0a4a0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005531fbe9c853be75250531a972d28a537c9578eba400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b42f7ac72dff3b18c7b90ac0240cd14780f45a5048d98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d7e1ae14db28a0e8007485771b3aa33d55067579000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360fdb26ae062b56bbca527684380b82fffd336eb2960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002911d5a6964f77b1f10980a45af3df2b9b32a3ce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000571074f0db084dc0e5aa8dbab84af5672b64d4e43e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9e502ec263a29e8144ee6766ad9614962a52ff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f9d53d238fd5c8bae572135ebd304ea544c1be70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f37acfdf931a626e1eef3a1ef1e1bd09b2733a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ff4418023eefdda51617958ab8d04aae1d0af200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006db2d49e6c62bea3d300d6329a31c4821b7fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056377242db56db55945d77ef2796f55ea5fbd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac9a67b6bcb2858fe5beac3b91b8a8810876000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d6231e789d32cab430d22b6b7040f94694c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b77a537e57c3264f2c13e4f9f6395e38068000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001508bd8d2c9481d7f454da8d47208c7bcc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000819c2c716692707b2e2971e1291545e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000645953cb2a1c9081b9a58bb3e8cca82800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ad040339f87635a92615230f516ca40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145bb36b67b03b5148c055f854e27dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102d6abd4510dfb3aa9ffeeee39b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b0455a4b581c9df4300336aa3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027502d408be73e2cfc67ed1fe45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000366056ff433ae6c60e0521055400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d63583540fb541976570cd78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f2f611f1f830946440238400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001183dc5ddfc577577070e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a88a0acc975b24d27ea 0x554e8d4bb962aae5440a401b8ccf3a8a81e021a5f432c090925632452e428c86091ddd53a994972a92e3d308b52dfc25 0x28ff184e6394393f421427ff68d264655f99137a6a3a0d33fa238df7a9c12b5df28a68e41ca6c071ec418890c6864c8e,
  BSMonomPM.mk 56 483971126 0x36139cf121a3d4ff135 true 0x8aae05e80000c2114895eef37232f7a5e1303a209ed0e29d34853c2f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f4cbaa112336853e45343be1f38573d0cb30ee80387c2081adbac5100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b98d4ba8cc6ad2b5727c7fb5d293bf812a407e4a09d4b43e27aa332a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eda4fbcb464be7d56af2a82607f155478507398fd98b528abc267f1a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001116e6a79baaf97f63aad1fb8e16316b30c04728dbb224b409ea467af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be5026e8d78e8c86e4ce308407dc07013729fdce5918e0074d2d62b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057cd152ed0f59ac75b8aba19019cccc4ba970ed13abd0e6f6dbeb100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c934594bd185746fb7fa0db18c71416412969b453c14447118fb6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006df9c4d4c9c083869e37d0a500f7fd0b2382f9e9e3f66b173431d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145b35f50c796516ada846e83743ba0d5942e40e6ff2af16095c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030960f1a5c01c0774c88303dfcf8f8e8553bf12a746ab1d8e9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000647d1920e39250a83e3b8e896a0989b122e0ac02abb0eadb6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bff5771034cbd7fa7c07a70afd18a8f7712e9d86400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9c22555029add472946ee095f4b70c8c6fac4f3a234e9b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008480a41fe28517f73c5522611f22f7fb0bf3608b8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1816aaff0cade40b6fedff25d5fc5523b7a53e5fd38144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b48a6c11328aee3fa17947433a27713712ee5c3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cac2031ad907829eac106814294c0f23f9f42d2e05af7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002356f324013cff2e3db771011da81e8e50f9c9d83c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eb765f53dcb8c1fe11f1f488d4896768f0829f04dee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a23667b31df4d5d8a709be0119b1c0f472d7030c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e209f14874107d706340da874a653a526985d20ad880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8d8041d3792ffea9db25b76f2629dd908ac1cd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148aead6639ccef76c22fbbca915c969541ca5f3158000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033f3ad06bd6d6159282679a840e4caedb1946a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017b85a856943026e3d8126fa2a1a1373718b4e7cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a2a2377b9c741a2622f2b3db867345b46da700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154ea70abd78ae63ed2fb44801b800a14ac4ed30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133de6eb436e1d52ed60f22778f38b5d24dcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e91afcf5f08910c28fcb5ee01e8ed300e48c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00454f584813958f8e2430a897fc35f71c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007620df0ece51c04c2d8d21cfc5190c71593800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017934f6c0e6ec32db99f1d3de6f72ff4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ad92d69d432da40ce1c2ff01fc227846e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfef4af681985ef79de24310af777b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9e40c3c9d8ef984d31a7adc69fb0a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000530ee0051e5be0e1f5e2bcf6500f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b066f628619d66e7d0ff918be2afa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b55a9773b70f9415f8da88dd920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c4f6a1794de0f330030d9464f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc17f70c702e65e1e67ae28bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b2e7328e342a59fbdef7b640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ad3312b3f920683c1f11a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b04b907e64c4acf006ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000479c9fb2560bd323133 0x48c0fcfd22a23b3bcfddb6e55e08ec9fb7ff97b274fadb6ea31ba76100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003453e1b2cc8343d5a636f1e9dffbc75901c56695b314ec5217b2903070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afc70731a5b8410f835dce4a5d00a5e1b92befd0d1aea8b37cd0b63c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111784d89b2ddb3cc64434d954a822c7ecab5adf3ff23ba41db1f50fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f14ed729afe426f0fca9a58f6fe7cf3a889d7cf7af507b80256a6d4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000877d4d5ad781680c794fae782ecb8c1a45bae2d2f4a53e8aae18e4300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034283162d7bbca1504eece58afbb241af3dc7b18505add95d9d32880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e846fdb60ed3b07606990fee15aada27e2842f75c923cb6c7ba660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c3dafbe6eeeb6d50d8ca329c58e149f6c33d61d435f29157ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080c4a1b2bf39d9898f81db6e6a230decb519164f11684680328000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ac6f06208d7ff73b120bc8ca6b53f8418ea8c258c9ce9344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170e5953873abb0b323ef1c33b30b9970d2da621c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023723ded76661c59bb974c7175804cc3ce731383a2d0e0a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003136309a5286d44f190bf131a7edee57b04f081d8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000492d9dd6897b4a0536eced2bf73156a6e20619d289ca231200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001073f391dd4de08a952588072f3d81a0f1fff5e5b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2688e4b70b240beb13e9ee0d6753d171ae0da3ceddd0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020de0223a09903bc731369d3bdce631b0c5e2e4a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001642999b3b53586e1c5619e2e982b494aa043a4b9883a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209552cd42044ae684008c6000fb9de92c8d802360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4f7a30ff6e2625515e0dc8295f7209562d1a9781e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127278643aaa3e23897ebe7fc128477001610e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004609cece872e0719b2f06b8da6c9eeafc34b06c9f1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067697932f05df5b17fb812a9243edd08f803bc98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005aff82dd9eed69d22ace763aaa8fd7f2d2a268af40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017878cc449ad4227d025a9ab05357a21c5f4b3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ce95e525645eafef40f556296328a5792355cf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003930fbb6fe05d3743c531f1161562b9a6d5c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490822d714763fe87e2086f6801bc72fad657c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005df6ed889d165f5d3c569721ef148acb0da800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b26ecf8d41f9d080bd1570942b128536e2e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006836bc633c1d387d961f2d9f9504ef2fee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001297efcec6f886ee6624483b1f661f56af4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cc9091aa754590d605f0c93a5235b87e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059cb5c491ba9e8da753e538f3c6ef1088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000244ef60890a33b23fc373d6e4e80f89000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011fcb8b079884a4985ce1ce511afedc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a59b74b04e0b40968edc9021b58e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a3175d0681837e11b5b0243fa3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001970e4a1b5c2c314c70e9cfce9a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e85d600b067eadc76a8b181c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b098a1a254bc77ab2ddded440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015564957ca11140d9a91ec900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000733340766578b668c70660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005203d286560a0596143 0x9e0f591df48e8fe276761ca6ecbfb7f36b5ea56464e052a2cb685ad503730b1bb320409ece02930244ae4f715752abfd 0x4c1148af64c5f1075027c1e20939f919003c9d0835dcad6cd1500439da4fc8355c15b3320f2cf78f51ac18677ea3ce79
]

private theorem bx_LL_4_hne :
    (bsSlice 16 4 raw_sep_bL_cL_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_LL_4_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice 16 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_4_r0) = true := by decide +kernel

private theorem bx_LL_4_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice (16 + 1) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_4_r1) = true := by decide +kernel

private theorem bx_LL_4_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice (16 + 2) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_4_r2) = true := by decide +kernel

private theorem bx_LL_4_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice ((16 + 2) + 1) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_4_r3) = true := by decide +kernel

private theorem bx_LL_4_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 16 4 raw_sep_bL_cL_2a_uvs) bx_LL_4_pms = true := by decide +kernel

private theorem bx_LL_4_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 1501 = true := by decide +kernel

private theorem bx_LL_4_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 482 = true := by decide +kernel

private theorem bx_LL_4_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 361 = true := by decide +kernel

private theorem bx_LL_4_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 350 = true := by decide +kernel

private theorem bx_LL_4_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 350 = true := by decide +kernel

private theorem bx_LL_4_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 357 = true := by decide +kernel

private theorem bx_LL_4_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 360 = true := by decide +kernel

private theorem bx_LL_4_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 354 = true := by decide +kernel

private theorem bx_LL_4_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 348 = true := by decide +kernel

private theorem bx_LL_4_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4.1 354 = true := by decide +kernel

private theorem bx_LL_4_hj :
    bsCheckConv80JoinFast bx_LL_4_pms ((bx_LL_4_r0 ++ bx_LL_4_r1) ++ (bx_LL_4_r2 ++ bx_LL_4_r3)) st_LL_bxc4 (1501 + 482) (361 + 350) (350 + 357) (360 + 354) (348 + 354) = true := by decide +kernel

theorem cert_LL_bxc4 :
    bTube2DEq (fStageBCxChunk true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_bxc4 = true :=
  cert_fStageBCxChunk_v10 true 16 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs lit_pURev_bpL_cL_2a
    bx_LL_4_r0 bx_LL_4_r1 bx_LL_4_r2 bx_LL_4_r3 bx_LL_4_pms st_LL_bxc4 1501 482 361 350 350 357 360 354 348 354
    eq_pURev_bpL_cL_2a bx_LL_4_hne bx_LL_4_hp0 bx_LL_4_hp1 bx_LL_4_hp2 bx_LL_4_hp3 bx_LL_4_hpm bx_LL_4_hs0 bx_LL_4_hs1 bx_LL_4_hs2 bx_LL_4_hs3 bx_LL_4_hs4 bx_LL_4_hs5 bx_LL_4_hs6 bx_LL_4_hs7 bx_LL_4_hs8 bx_LL_4_hs9 bx_LL_4_hj

end TruthMines.UnconditionalPrimeGaps
