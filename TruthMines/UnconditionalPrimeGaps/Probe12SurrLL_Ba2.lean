import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_bxc2_p0 : List (List Int) := [
  [
    Int.ofNat 2408939999846158, Int.negSucc 5733633548873815, Int.ofNat 7295556215715828, Int.negSucc 7272322982312463, Int.ofNat 4814980347490880, Int.negSucc 1273203260881621, Int.negSucc 1262137968837879, Int.ofNat 1839917484739835,
    Int.negSucc 1064336095814692, Int.ofNat 97390337431193, Int.ofNat 385208685830470, Int.negSucc 395173737355070, Int.ofNat 227654320671255, Int.negSucc 89451412854747, Int.ofNat 24809315047544, Int.negSucc 4647100077171,
    Int.ofNat 461748140502, Int.negSucc 120114368413, Int.ofNat 183030413976, Int.negSucc 40527643524, Int.negSucc 82562074587, Int.ofNat 42390051052, Int.ofNat 25931790377, Int.negSucc 19852270845,
    Int.negSucc 8207476892, Int.ofNat 6758957528, Int.ofNat 3576465699, Int.negSucc 1862962596, Int.negSucc 1831803193, Int.ofNat 309097133, Int.ofNat 855019182, Int.ofNat 121686294,
    Int.negSucc 313203574, Int.negSucc 173959309, Int.ofNat 63917057, Int.ofNat 113371309, Int.ofNat 19029422, Int.negSucc 47082714, Int.negSucc 28695077, Int.ofNat 7902521,
    Int.ofNat 17629354, Int.ofNat 6589197, Int.negSucc 6794870, Int.negSucc 8535641, Int.ofNat 953658, Int.ofNat 6664330, Int.ofNat 1012415, Int.negSucc 4580758,
    Int.negSucc 1209692, Int.ofNat 3342118, Int.ofNat 630367, Int.negSucc 2633646, Int.ofNat 262242, Int.ofNat 1754040, Int.negSucc 835138, Int.negSucc 622658,
    Int.ofNat 731114, Int.negSucc 212052, Int.negSucc 215628, Int.ofNat 302721, Int.negSucc 100180, Int.negSucc 30904, Int.ofNat 55611, Int.negSucc 44998,
    Int.ofNat 13700, Int.negSucc 542, Int.negSucc 3206, Int.ofNat 3295, Int.negSucc 1547, Int.ofNat 813, Int.negSucc 256, Int.ofNat 99,
    Int.negSucc 24, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2696497530966784, Int.ofNat 4471540837809529, Int.negSucc 2273395777638275, Int.ofNat 53811011148726, Int.ofNat 1167370578053974, Int.negSucc 1210144670994536, Int.ofNat 604397420011600, Int.negSucc 7777591957981,
    Int.negSucc 252925678598544, Int.ofNat 224806551841296, Int.negSucc 100521918153841, Int.ofNat 12092071907844, Int.ofNat 16384430728144, Int.negSucc 13525591384837, Int.ofNat 5610813079845, Int.negSucc 1419579549790,
    Int.ofNat 216625702895, Int.negSucc 39954599035, Int.ofNat 35237947812, Int.negSucc 24437020961, Int.ofNat 4468570368, Int.ofNat 8169695021, Int.negSucc 8069748878, Int.ofNat 1538230767,
    Int.ofNat 2877009289, Int.negSucc 2297087367, Int.negSucc 135704399, Int.ofNat 953934276, Int.negSucc 266712957, Int.negSucc 208723742, Int.ofNat 112494568, Int.ofNat 16191917,
    Int.negSucc 18979787, Int.negSucc 8040162, Int.ofNat 4719501, Int.ofNat 20290315, Int.negSucc 8504727, Int.negSucc 19389046, Int.ofNat 8334498, Int.ofNat 11986542,
    Int.negSucc 5178517, Int.negSucc 5818083, Int.ofNat 2330278, Int.ofNat 2586566, Int.negSucc 670875, Int.negSucc 1218662, Int.negSucc 88281, Int.ofNat 599606,
    Int.ofNat 359241, Int.negSucc 231859, Int.negSucc 365406, Int.negSucc 21584, Int.ofNat 197728, Int.ofNat 162925, Int.ofNat 30904, Int.negSucc 136191,
    Int.negSucc 142189, Int.ofNat 12171, Int.ofNat 70081, Int.ofNat 35518, Int.ofNat 18298, Int.negSucc 6417, Int.negSucc 14871, Int.negSucc 5216,
    Int.negSucc 3243, Int.negSucc 10, Int.ofNat 820, Int.ofNat 370, Int.ofNat 377, Int.ofNat 90, Int.ofNat 61, Int.ofNat 11,
    Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 8717893229650208, Int.ofNat 18192863266830902, Int.negSucc 18769611837157921, Int.ofNat 16166457140014171, Int.negSucc 9795660430210925, Int.ofNat 2455672383673756, Int.ofNat 2308396216960825, Int.negSucc 3238579588562327,
    Int.ofNat 1752510955776858, Int.negSucc 30170388831144, Int.negSucc 768602191082013, Int.ofNat 730808626159853, Int.negSucc 406659355201472, Int.ofNat 155685518440594, Int.negSucc 42309788200201, Int.ofNat 7836183621548,
    Int.negSucc 709444392331, Int.ofNat 127873265299, Int.negSucc 305666453627, Int.ofNat 86104125251, Int.ofNat 153832361287, Int.negSucc 88390238961, Int.negSucc 53447143471, Int.ofNat 47635009394,
    Int.ofNat 16013220815, Int.negSucc 18993217016, Int.negSucc 5485452939, Int.ofNat 5846770758, Int.ofNat 2662693622, Int.negSucc 1157532109, Int.negSucc 1416997767, Int.negSucc 140987548,
    Int.ofNat 600323939, Int.ofNat 305064974, Int.negSucc 133533639, Int.negSucc 182286209, Int.negSucc 48367557, Int.ofNat 58530168, Int.ofNat 73214743, Int.ofNat 4980429,
    Int.negSucc 46906617, Int.negSucc 23205050, Int.ofNat 19771982, Int.ofNat 21777346, Int.negSucc 4396271, Int.negSucc 15785318, Int.negSucc 1497138, Int.ofNat 10566631,
    Int.ofNat 2664214, Int.negSucc 7333533, Int.negSucc 1626559, Int.ofNat 5279153, Int.negSucc 372814, Int.negSucc 3144518, Int.ofNat 1875856, Int.ofNat 874200,
    Int.negSucc 1781960, Int.ofNat 536890, Int.ofNat 523640, Int.negSucc 539134, Int.ofNat 262748, Int.ofNat 27340, Int.negSucc 131893, Int.ofNat 79025,
    Int.negSucc 36209, Int.ofNat 3418, Int.ofNat 6608, Int.negSucc 5141, Int.ofNat 3550, Int.negSucc 1341, Int.ofNat 599, Int.negSucc 166,
    Int.ofNat 56, Int.negSucc 12, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 503868897411884, Int.ofNat 2597825942870587, Int.negSucc 5966420372949853, Int.ofNat 8210393348269360, Int.negSucc 7499344994878848, Int.ofNat 4413740412521703, Int.negSucc 1032989276501421, Int.negSucc 961641156830970,
    Int.ofNat 1311894857891028, Int.negSucc 784845924880911, Int.ofNat 208953202073672, Int.ofNat 68719807431882, Int.negSucc 105087695302425, Int.ofNat 59633690174440, Int.negSucc 21557741305320, Int.ofNat 5587066667114,
    Int.negSucc 1199975106522, Int.ofNat 191559573218, Int.ofNat 86409297397, Int.negSucc 90958380914, Int.negSucc 4289798379, Int.ofNat 39737350244, Int.negSucc 7254445601, Int.negSucc 12894469260,
    Int.ofNat 2410385846, Int.ofNat 4155529709, Int.ofNat 516809786, Int.negSucc 1707943696, Int.negSucc 856411732, Int.ofNat 709508031, Int.ofNat 513672058, Int.negSucc 191062947,
    Int.negSucc 227291456, Int.negSucc 26026435, Int.ofNat 78919528, Int.ofNat 70266032, Int.negSucc 16404741, Int.negSucc 48531635, Int.negSucc 4012049, Int.ofNat 20320913,
    Int.ofNat 6763042, Int.negSucc 3974430, Int.negSucc 4426465, Int.negSucc 1907595, Int.ofNat 2050742, Int.ofNat 2871127, Int.negSucc 805345, Int.negSucc 2497456,
    Int.ofNat 516299, Int.ofNat 1973844, Int.negSucc 619901, Int.negSucc 1517565, Int.ofNat 745859, Int.ofNat 999911, Int.negSucc 705114, Int.negSucc 279824,
    Int.ofNat 367733, Int.negSucc 243985, Int.ofNat 9439, Int.ofNat 199510, Int.negSucc 86046, Int.ofNat 11098, Int.ofNat 5901, Int.negSucc 27445,
    Int.ofNat 9306, Int.negSucc 4081, Int.ofNat 1358, Int.ofNat 758, Int.ofNat 0, Int.ofNat 269, Int.negSucc 14, Int.ofNat 33,
    Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10662412269220277, Int.negSucc 20460943701431713, Int.ofNat 17339607208254978, Int.negSucc 11468168742183009, Int.ofNat 4105045571244206, Int.ofNat 1945438490822940, Int.negSucc 4497994107008281, Int.ofNat 3682186277596324,
    Int.negSucc 1441013143966690, Int.negSucc 312698878301430, Int.ofNat 908022396914785, Int.negSucc 724715423495109, Int.ofNat 361635625279515, Int.negSucc 123506610414899, Int.ofNat 28282746356658, Int.negSucc 3485493780404,
    Int.negSucc 292551262184, Int.ofNat 58962702039, Int.ofNat 272071183005, Int.negSucc 109409379825, Int.negSucc 113595107316, Int.ofNat 80381792486, Int.ofNat 32994535943, Int.negSucc 35284286687,
    Int.negSucc 10880982477, Int.ofNat 12502299488, Int.ofNat 5440345580, Int.negSucc 3984377823, Int.negSucc 3016211580, Int.ofNat 977023065, Int.ofNat 1474800540, Int.ofNat 29797658,
    Int.negSucc 577393600, Int.negSucc 252341733, Int.ofNat 144768279, Int.ofNat 194852793, Int.ofNat 13124072, Int.negSucc 89638509, Int.negSucc 42282430, Int.ofNat 19672262,
    Int.ofNat 29545304, Int.ofNat 8794805, Int.negSucc 12846496, Int.negSucc 14141350, Int.ofNat 2869649, Int.ofNat 11664145, Int.ofNat 858173, Int.negSucc 8234066,
    Int.negSucc 1438604, Int.ofNat 6023637, Int.ofNat 575996, Int.negSucc 4669277, Int.ofNat 841994, Int.ofNat 3038608, Int.negSucc 1679682, Int.negSucc 1001701,
    Int.ofNat 1323207, Int.negSucc 449321, Int.negSucc 328270, Int.ofNat 545656, Int.negSucc 203790, Int.negSucc 40894, Int.ofNat 92705, Int.negSucc 81508,
    Int.ofNat 27049, Int.negSucc 2539, Int.negSucc 4758, Int.ofNat 5581, Int.negSucc 2646, Int.ofNat 1424, Int.negSucc 452, Int.ofNat 175,
    Int.negSucc 43, Int.ofNat 13, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8505994773126275, Int.negSucc 17757053383982215, Int.ofNat 18559251837371776, Int.negSucc 16737576112389441, Int.ofNat 11384132920742477, Int.negSucc 4481038453465068, Int.negSucc 873797432018577, Int.ofNat 3011624657517935,
    Int.negSucc 2524499136495884, Int.ofNat 1117241487092169, Int.negSucc 78063526424551, Int.negSucc 280849261978622, Int.ofNat 238240361773316, Int.negSucc 111839896339507, Int.ofNat 34225216365346, Int.negSucc 6677208711370,
    Int.ofNat 720056769267, Int.negSucc 61007602062, Int.ofNat 18289556144, Int.ofNat 24964716117, Int.negSucc 17824326015, Int.negSucc 9974127915, Int.ofNat 5486876551, Int.ofNat 8435531873,
    Int.negSucc 3188108184, Int.negSucc 4968626869, Int.ofNat 1985145897, Int.ofNat 2066226059, Int.negSucc 788698643, Int.negSucc 703753885, Int.ofNat 149760845, Int.ofNat 215806511,
    Int.ofNat 30706823, Int.negSucc 62917482, Int.negSucc 29046664, Int.ofNat 18504344, Int.ofNat 1488137, Int.negSucc 5719663, Int.ofNat 10185693, Int.ofNat 1995253,
    Int.negSucc 9720476, Int.negSucc 1319134, Int.ofNat 6119252, Int.ofNat 1370977, Int.negSucc 3127289, Int.negSucc 1343252, Int.ofNat 1342444, Int.ofNat 1140195,
    Int.negSucc 563650, Int.negSucc 686916, Int.ofNat 269968, Int.ofNat 171706, Int.negSucc 182422, Int.ofNat 172077, Int.ofNat 236190, Int.negSucc 285361,
    Int.negSucc 192336, Int.ofNat 157843, Int.ofNat 12685, Int.ofNat 17078, Int.ofNat 51105, Int.negSucc 36291, Int.negSucc 4583, Int.negSucc 3833,
    Int.negSucc 6242, Int.ofNat 3466, Int.negSucc 1101, Int.ofNat 1317, Int.negSucc 86, Int.ofNat 239, Int.negSucc 8, Int.ofNat 27,
    Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5537386164728078, Int.ofNat 9682450981931533, Int.negSucc 5764143474903258, Int.ofNat 393350234254270, Int.ofNat 4393321618133789, Int.negSucc 6561670619453020, Int.ofNat 5561841216440601, Int.negSucc 2721686704343845,
    Int.ofNat 60204752522109, Int.ofNat 1231788670135203, Int.negSucc 1252161530487629, Int.ofNat 743242236594155, Int.negSucc 294463939538361, Int.ofNat 75148293768587, Int.negSucc 9651729137078, Int.negSucc 708676171338,
    Int.ofNat 659471201090, Int.ofNat 41678101026, Int.negSucc 340855686543, Int.ofNat 115631118755, Int.ofNat 154160251363, Int.negSucc 105110877158, Int.negSucc 49613701059, Int.ofNat 55943720827,
    Int.ofNat 12846788748, Int.negSucc 22133662576, Int.negSucc 4217015021, Int.ofNat 6927325885, Int.ofNat 2450687684, Int.negSucc 1550961679, Int.negSucc 1499580039, Int.negSucc 11491007,
    Int.ofNat 684795436, Int.ofNat 288200255, Int.negSucc 167660970, Int.negSucc 201228130, Int.negSucc 46461617, Int.ofNat 77608211, Int.ofNat 81514609, Int.negSucc 5068041,
    Int.negSucc 54610449, Int.negSucc 20173744, Int.ofNat 24481063, Int.ofNat 21992229, Int.negSucc 6776436, Int.negSucc 16949248, Int.negSucc 396987, Int.ofNat 11789466,
    Int.ofNat 2084702, Int.negSucc 8301122, Int.negSucc 1226619, Int.ofNat 5908569, Int.negSucc 706335, Int.negSucc 3431652, Int.ofNat 2171510, Int.ofNat 839498,
    Int.negSucc 1948631, Int.ofNat 702814, Int.ofNat 520607, Int.negSucc 607322, Int.ofNat 306424, Int.ofNat 7144, Int.negSucc 135025, Int.ofNat 88633,
    Int.negSucc 41243, Int.ofNat 6417, Int.ofNat 5815, Int.negSucc 5047, Int.ofNat 3527, Int.negSucc 1397, Int.ofNat 602, Int.negSucc 175,
    Int.ofNat 57, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 10717894352363099, Int.ofNat 21161118923745847, Int.negSucc 19370749991613922, Int.ofNat 14562237216588342, Int.negSucc 7129864840273695, Int.negSucc 201061991906516, Int.ofNat 4502228945117085, Int.negSucc 4951899177409940,
    Int.ofNat 3037744273193161, Int.negSucc 894694821304402, Int.negSucc 283729508998908, Int.ofNat 511850773428133, Int.negSucc 324466911956643, Int.ofNat 126047976156406, Int.negSucc 30910245336933, Int.ofNat 4374327270476,
    Int.negSucc 444419168233, Int.ofNat 118640601395, Int.ofNat 50430790716, Int.negSucc 75088695275, Int.ofNat 1904450400, Int.ofNat 27356928808, Int.negSucc 2242309928, Int.negSucc 9390041700,
    Int.negSucc 2238247899, Int.ofNat 4686117781, Int.ofNat 2395903347, Int.negSucc 2505057313, Int.negSucc 1314204028, Int.ofNat 1029272038, Int.ofNat 574428188, Int.negSucc 256036279,
    Int.negSucc 226775387, Int.negSucc 21333510, Int.ofNat 80390494, Int.ofNat 65838001, Int.negSucc 21361722, Int.negSucc 40843994, Int.ofNat 399803, Int.ofNat 14133478,
    Int.ofNat 3953664, Int.negSucc 529866, Int.negSucc 2848280, Int.negSucc 3364517, Int.ofNat 1127019, Int.ofNat 3300228, Int.negSucc 195005, Int.negSucc 2556526,
    Int.ofNat 173359, Int.ofNat 1894268, Int.negSucc 469702, Int.negSucc 1415365, Int.ofNat 694504, Int.ofNat 992153, Int.negSucc 738034, Int.negSucc 330006,
    Int.ofNat 414025, Int.negSucc 214158, Int.ofNat 12425, Int.ofNat 187616, Int.negSucc 95566, Int.ofNat 12816, Int.ofNat 1237, Int.negSucc 22858,
    Int.ofNat 9767, Int.negSucc 4469, Int.ofNat 2396, Int.negSucc 45, Int.ofNat 361, Int.ofNat 44, Int.ofNat 49, Int.ofNat 1,
    Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p1 : List (List Int) := [
  [
    Int.negSucc 1258232831092098, Int.ofNat 3489468135797839, Int.negSucc 5838163839360748, Int.ofNat 8089624586073744, Int.negSucc 8636301283811603, Int.ofNat 6803705805305114, Int.negSucc 3403440731623826, Int.ofNat 137837019558034,
    Int.ofNat 1676809931695425, Int.negSucc 1893479974989142, Int.ofNat 1249804277610180, Int.negSucc 549258236668739, Int.ofNat 150421415029519, Int.negSucc 16340242712652, Int.negSucc 3643589178294, Int.ofNat 1440296790642,
    Int.negSucc 498286531522, Int.ofNat 201812431198, Int.ofNat 234565110342, Int.negSucc 209297652281, Int.negSucc 70240607700, Int.ofNat 113407813581, Int.ofNat 15288804126, Int.negSucc 48540876368,
    Int.negSucc 5865645035, Int.ofNat 19764430752, Int.ofNat 3984026060, Int.negSucc 7645192708, Int.negSucc 2644535445, Int.ofNat 2474291788, Int.ofNat 1518824968, Int.negSucc 449976229,
    Int.negSucc 716996332, Int.negSucc 151731136, Int.ofNat 245703847, Int.ofNat 199145493, Int.negSucc 30378474, Int.negSucc 106510824, Int.negSucc 33847365, Int.ofNat 28597972,
    Int.ofNat 33854900, Int.ofNat 7119144, Int.negSucc 18594957, Int.negSucc 15713970, Int.ofNat 6764686, Int.ofNat 13909974, Int.negSucc 1299610, Int.negSucc 10157820,
    Int.negSucc 114776, Int.ofNat 7319373, Int.negSucc 480456, Int.negSucc 5343968, Int.ofNat 1792654, Int.ofNat 3218245, Int.negSucc 2433525, Int.negSucc 826105,
    Int.ofNat 1654395, Int.negSucc 700532, Int.negSucc 275021, Int.ofNat 624930, Int.negSucc 304758, Int.negSucc 7982, Int.ofNat 96686, Int.negSucc 93482,
    Int.ofNat 38519, Int.negSucc 6853, Int.negSucc 3346, Int.ofNat 5353, Int.negSucc 2827, Int.ofNat 1482, Int.negSucc 511, Int.ofNat 185,
    Int.negSucc 49, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7796992406278957, Int.negSucc 14843192485626842, Int.ofNat 12101942401656701, Int.negSucc 6915635165963753, Int.ofNat 456013863376451, Int.ofNat 4656701997901702, Int.negSucc 6382442533107882, Int.ofNat 4894113736484365,
    Int.negSucc 2132098466884657, Int.ofNat 16746016476363, Int.ofNat 780389235784073, Int.negSucc 677824548772957, Int.ofNat 336852013016944, Int.negSucc 107491281080544, Int.ofNat 21191078538003, Int.negSucc 2729123725904,
    Int.ofNat 673669435855, Int.negSucc 168815051011, Int.negSucc 106142412141, Int.ofNat 85705655403, Int.ofNat 13690279372, Int.negSucc 42672895670, Int.ofNat 5998135713, Int.ofNat 18278161734,
    Int.negSucc 6169545624, Int.negSucc 6117463303, Int.ofNat 2577879821, Int.ofNat 1824756710, Int.negSucc 534225697, Int.negSucc 588063120, Int.negSucc 65332389, Int.ofNat 200892980,
    Int.ofNat 107202244, Int.negSucc 53357698, Int.negSucc 39325125, Int.ofNat 275012, Int.negSucc 5017747, Int.ofNat 11205150, Int.ofNat 16337118, Int.negSucc 8550043,
    Int.negSucc 12907704, Int.ofNat 3770389, Int.ofNat 7575781, Int.negSucc 735152, Int.negSucc 3915410, Int.negSucc 547678, Int.ofNat 1853362, Int.ofNat 914450,
    Int.negSucc 936259, Int.negSucc 641380, Int.ofNat 467437, Int.ofNat 128184, Int.negSucc 150274, Int.ofNat 224792, Int.ofNat 78504, Int.negSucc 333329,
    Int.negSucc 62906, Int.ofNat 170547, Int.negSucc 19569, Int.ofNat 38636, Int.ofNat 26450, Int.negSucc 45059, Int.ofNat 7845, Int.negSucc 9151,
    Int.negSucc 2291, Int.ofNat 3999, Int.negSucc 2059, Int.ofNat 2042, Int.negSucc 639, Int.ofNat 423, Int.negSucc 112, Int.ofNat 52,
    Int.negSucc 12, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4591686485244438, Int.negSucc 9576572412231639, Int.ofNat 10173059842505401, Int.negSucc 9717398540154580, Int.ofNat 7387539131316588, Int.negSucc 3614052598820993, Int.negSucc 127295816850385, Int.ofNat 2402174898462667,
    Int.negSucc 2801557521646286, Int.ofNat 1988279199808214, Int.negSucc 949094321752062, Int.ofNat 274953043117355, Int.negSucc 18123609805846, Int.negSucc 20598814062390, Int.ofNat 7837733593481, Int.negSucc 1168776476957,
    Int.ofNat 745078853864, Int.negSucc 343038370195, Int.negSucc 305258431439, Int.ofNat 241986765648, Int.ofNat 112537455396, Int.negSucc 145144780471, Int.negSucc 23700188200, Int.ofNat 65308502062,
    Int.ofNat 2942364571, Int.negSucc 23806751356, Int.negSucc 2093225822, Int.ofNat 7619693364, Int.ofNat 2453310728, Int.negSucc 2031073326, Int.negSucc 1742694608, Int.ofNat 207227038,
    Int.ofNat 827110074, Int.ofNat 251694527, Int.negSucc 218982524, Int.negSucc 233072202, Int.negSucc 39705809, Int.ofNat 112260183, Int.ofNat 88740127, Int.negSucc 24214782,
    Int.negSucc 62364058, Int.negSucc 13522786, Int.ofNat 29489440, Int.ofNat 21255636, Int.negSucc 9432728, Int.negSucc 18101918, Int.ofNat 905230, Int.ofNat 13280493,
    Int.ofNat 1335808, Int.negSucc 9583192, Int.negSucc 695208, Int.ofNat 6817906, Int.negSucc 1120476, Int.negSucc 3917171, Int.ofNat 2529877, Int.ofNat 859217,
    Int.negSucc 2158398, Int.ofNat 918182, Int.ofNat 519095, Int.negSucc 710149, Int.ofNat 361426, Int.negSucc 17194, Int.negSucc 138222, Int.ofNat 102128,
    Int.negSucc 47572, Int.ofNat 10341, Int.ofNat 4579, Int.negSucc 4866, Int.ofNat 3403, Int.negSucc 1439, Int.ofNat 589, Int.negSucc 181,
    Int.ofNat 55, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3882116957723064, Int.ofNat 6998427261077048, Int.negSucc 4510034709936469, Int.ofNat 409766442719692, Int.ofNat 3952724785461366, Int.negSucc 6490715806055450, Int.ofNat 6079860234486335, Int.negSucc 3530281567989888,
    Int.ofNat 757879577582989, Int.ofNat 830319391843382, Int.negSucc 1098990582576901, Int.ofNat 711783257813031, Int.negSucc 297736021863554, Int.ofNat 82145925094938, Int.negSucc 15201648775030, Int.ofNat 2844130766226,
    Int.negSucc 677809458761, Int.negSucc 115750395543, Int.ofNat 119255284643, Int.ofNat 29427187283, Int.negSucc 23376462588, Int.negSucc 21409109200, Int.ofNat 18281936549, Int.ofNat 4557380065,
    Int.negSucc 10169941729, Int.ofNat 1472756230, Int.ofNat 3338262551, Int.negSucc 1196314898, Int.negSucc 646427331, Int.ofNat 308593229, Int.negSucc 2115509, Int.ofNat 12420958,
    Int.ofNat 67539645, Int.negSucc 32442394, Int.negSucc 29011023, Int.negSucc 1923898, Int.negSucc 656645, Int.ofNat 16841432, Int.ofNat 9943074, Int.negSucc 14260379,
    Int.negSucc 9263202, Int.ofNat 7628321, Int.ofNat 6196510, Int.negSucc 2711030, Int.negSucc 3722212, Int.ofNat 242546, Int.ofNat 2230162, Int.ofNat 470707,
    Int.negSucc 1170717, Int.negSucc 526941, Int.ofNat 529788, Int.ofNat 285558, Int.negSucc 257272, Int.ofNat 168581, Int.ofNat 66578, Int.negSucc 333739,
    Int.negSucc 544, Int.ofNat 135692, Int.ofNat 29355, Int.ofNat 3245, Int.ofNat 3829, Int.negSucc 9690, Int.negSucc 20728, Int.ofNat 6438,
    Int.negSucc 2772, Int.negSucc 437, Int.ofNat 2925, Int.negSucc 1517, Int.ofNat 1202, Int.negSucc 451, Int.ofNat 215, Int.negSucc 65,
    Int.ofNat 22, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4645622072206045, Int.ofNat 9324976091865088, Int.negSucc 8948207336427767, Int.ofNat 7261302516543016, Int.negSucc 4017808123033692, Int.ofNat 157072875582593, Int.ofNat 2778490300365247, Int.negSucc 3803126195372120,
    Int.ofNat 3125584756940213, Int.negSucc 1759210122534268, Int.ofNat 636825063141904, Int.negSucc 87745855298590, Int.negSucc 46703479817625, Int.ofNat 30757637514749, Int.negSucc 7419863621247, Int.ofNat 1804671021728,
    Int.negSucc 1650712028530, Int.ofNat 525555840672, Int.ofNat 504570361785, Int.negSucc 368226690356, Int.negSucc 139522042678, Int.ofNat 190523584303, Int.ofNat 36398680991, Int.negSucc 89962958417,
    Int.negSucc 8757827807, Int.ofNat 37935620487, Int.ofNat 3280069545, Int.negSucc 13916656681, Int.negSucc 2542751308, Int.ofNat 4211414787, Int.ofNat 1874577326, Int.negSucc 777773159,
    Int.negSucc 1023862443, Int.negSucc 171930927, Int.ofNat 378174286, Int.ofNat 255146129, Int.negSucc 49443728, Int.negSucc 134042988, Int.negSucc 54023627, Int.ofNat 32599922,
    Int.ofNat 55259466, Int.ofNat 13061180, Int.negSucc 31405901, Int.negSucc 23344213, Int.ofNat 12431604, Int.ofNat 20183391, Int.negSucc 3222018, Int.negSucc 14646368,
    Int.ofNat 570771, Int.ofNat 10264222, Int.negSucc 1130349, Int.negSucc 7075667, Int.ofNat 2764319, Int.ofNat 3983557, Int.negSucc 3539527, Int.negSucc 808036,
    Int.ofNat 2328289, Int.negSucc 1046527, Int.negSucc 318705, Int.ofNat 791406, Int.negSucc 447303, Int.ofNat 22324, Int.ofNat 119666, Int.negSucc 115917,
    Int.ofNat 54447, Int.negSucc 11881, Int.negSucc 2535, Int.ofNat 5498, Int.negSucc 3251, Int.ofNat 1619, Int.negSucc 594, Int.ofNat 202,
    Int.negSucc 56, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 752940890732084, Int.negSucc 957061140367157, Int.negSucc 707736860137535, Int.ofNat 3161800792440499, Int.negSucc 5308982535215085, Int.ofNat 5830734578847333, Int.negSucc 4345828852058271, Int.ofNat 1822589299139449,
    Int.ofNat 277644959407290, Int.negSucc 1164958354968750, Int.ofNat 1047194659376865, Int.negSucc 576993733348928, Int.ofNat 214217321758505, Int.negSucc 54461736765966, Int.ofNat 11337759824099, Int.negSucc 3098189472864,
    Int.ofNat 345723277844, Int.ofNat 657648579322, Int.negSucc 381922281400, Int.negSucc 52901434417, Int.ofNat 137162214560, Int.negSucc 24917660374, Int.negSucc 37703723651, Int.ofNat 10860860094,
    Int.ofNat 14303707964, Int.negSucc 3147477474, Int.negSucc 6974878380, Int.ofNat 1028986066, Int.ofNat 3110918860, Int.negSucc 251435198, Int.negSucc 1159153545, Int.negSucc 59894701,
    Int.ofNat 330200827, Int.ofNat 125220561, Int.negSucc 37638506, Int.negSucc 93033997, Int.negSucc 33886642, Int.ofNat 46424451, Int.ofNat 31929095, Int.negSucc 15555720,
    Int.negSucc 16749116, Int.ofNat 1655604, Int.ofNat 6402715, Int.ofNat 2317461, Int.negSucc 1709282, Int.negSucc 2584989, Int.ofNat 42370, Int.ofNat 2191352,
    Int.ofNat 236405, Int.negSucc 1642214, Int.negSucc 203672, Int.ofNat 1051813, Int.ofNat 178076, Int.negSucc 528436, Int.ofNat 8039, Int.ofNat 50921,
    Int.negSucc 144576, Int.ofNat 134008, Int.ofNat 65495, Int.negSucc 27826, Int.ofNat 4975, Int.negSucc 23433, Int.ofNat 686, Int.negSucc 4821,
    Int.ofNat 822, Int.ofNat 2547, Int.negSucc 1558, Int.ofNat 1800, Int.negSucc 804, Int.ofNat 459, Int.negSucc 165, Int.ofNat 64,
    Int.negSucc 18, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3942355029471338, Int.negSucc 7622611475205617, Int.ofNat 6482007628275105, Int.negSucc 3972729261338596, Int.ofNat 458017413042500, Int.ofNat 2717475341595951, Int.negSucc 4215874118332302, Int.ofNat 3767281625763431,
    Int.negSucc 2236682254614311, Int.ofNat 772202197051738, Int.ofNat 20256844878811, Int.negSucc 207600573535734, Int.ofNat 134052370917374, Int.negSucc 46464036608354, Int.ofNat 10106272261509, Int.negSucc 3161273616641,
    Int.ofNat 1969267723744, Int.negSucc 371685227928, Int.negSucc 597521307120, Int.ofNat 432251993476, Int.ofNat 61752777549, Int.negSucc 181547421825, Int.ofNat 17098987123, Int.ofNat 60656357523,
    Int.negSucc 6660567163, Int.negSucc 22174636206, Int.negSucc 462010113, Int.ofNat 8940160227, Int.ofNat 1644178190, Int.negSucc 3312033527, Int.negSucc 1215213056, Int.ofNat 904562061,
    Int.ofNat 633658837, Int.negSucc 47485827, Int.negSucc 228329182, Int.negSucc 138500891, Int.ofNat 29241418, Int.ofNat 103885824, Int.ofNat 32085189, Int.negSucc 41326528,
    Int.negSucc 32662308, Int.ofNat 4591065, Int.ofNat 18896925, Int.ofNat 8299778, Int.negSucc 8017342, Int.negSucc 9887601, Int.ofNat 2556927, Int.ofNat 8177442,
    Int.negSucc 680722, Int.negSucc 6201294, Int.ofNat 557512, Int.ofNat 4443967, Int.negSucc 1178238, Int.negSucc 2485368, Int.ofNat 1704560, Int.ofNat 413771,
    Int.negSucc 1323029, Int.ofNat 714974, Int.ofNat 275252, Int.negSucc 474926, Int.ofNat 244353, Int.negSucc 31830, Int.negSucc 81625, Int.ofNat 67699,
    Int.negSucc 31727, Int.ofNat 8674, Int.ofNat 2012, Int.negSucc 2683, Int.ofNat 1947, Int.negSucc 850, Int.ofNat 338, Int.negSucc 105,
    Int.ofNat 30, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 736868180025759, Int.negSucc 1989311309073618, Int.ofNat 3343689404884579, Int.negSucc 4827174955712072, Int.ofNat 5297873832754309, Int.negSucc 3981294993573974, Int.ofNat 1312366332132433, Int.ofNat 1280497563588446,
    Int.negSucc 2561031845791443, Int.ofNat 2383670259655518, Int.negSucc 1485848015632789, Int.ofNat 654290918555526, Int.negSucc 201689037129880, Int.ofNat 44250903131573, Int.negSucc 8950354529126, Int.ofNat 1167781156475,
    Int.ofNat 1713864273322, Int.negSucc 1255597639803, Int.negSucc 225745034594, Int.ofNat 573936260559, Int.negSucc 78761459282, Int.negSucc 178140513008, Int.ofNat 43107999058, Int.ofNat 56924897583,
    Int.negSucc 8371996676, Int.negSucc 22727587724, Int.negSucc 1458490778, Int.ofNat 9348764194, Int.ofNat 2683855914, Int.negSucc 3150469445, Int.negSucc 1936153883, Int.ofNat 554491995,
    Int.ofNat 977554375, Int.ofNat 255445748, Int.negSucc 311883719, Int.negSucc 318039410, Int.negSucc 678111, Int.ofNat 175788393, Int.ofNat 82179667, Int.negSucc 51864409,
    Int.negSucc 67820246, Int.negSucc 7825173, Int.ofNat 35861429, Int.ofNat 24003351, Int.negSucc 13622186, Int.negSucc 22521890, Int.ofNat 3357744, Int.ofNat 17152728,
    Int.negSucc 315962, Int.negSucc 12627360, Int.ofNat 790915, Int.ofNat 9027115, Int.negSucc 2614689, Int.negSucc 5040430, Int.ofNat 3711146, Int.ofNat 898529,
    Int.negSucc 2688349, Int.ofNat 1354373, Int.ofNat 506131, Int.negSucc 951909, Int.ofNat 497353, Int.negSucc 41528, Int.negSucc 164804, Int.ofNat 140763,
    Int.negSucc 64690, Int.ofNat 15076, Int.ofNat 5328, Int.negSucc 7013, Int.ofNat 4633, Int.negSucc 2137, Int.ofNat 838, Int.negSucc 276,
    Int.ofNat 81, Int.negSucc 21, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc2_p2 : List (List Int) := [
  [
    Int.negSucc 3391999191667667, Int.ofNat 6492955004556837, Int.negSucc 5118690429359741, Int.ofNat 1963730560115735, Int.ofNat 2471313694609840, Int.negSucc 6310977392597714, Int.ofNat 7718881322096243, Int.negSucc 6411354398705735,
    Int.ofNat 3721114527610008, Int.negSucc 1326938770402434, Int.ofNat 55368069260831, Int.ofNat 264384986766640, Int.negSucc 180124008439500, Int.ofNat 65456908591596, Int.negSucc 17325952489905, Int.ofNat 6857439833071,
    Int.negSucc 3184425286856, Int.negSucc 534345404614, Int.ofNat 1939285402673, Int.negSucc 735284397103, Int.negSucc 605520667200, Int.ofNat 538687499723, Int.ofNat 109828373176, Int.negSucc 228985321253,
    Int.negSucc 15306695447, Int.ofNat 78361573766, Int.ofNat 9091868142, Int.negSucc 23864311534, Int.negSucc 8418190657, Int.ofNat 5865179891, Int.ofNat 5386242637, Int.negSucc 312344537,
    Int.negSucc 2408836885, Int.negSucc 883809816, Int.ofNat 615643762, Int.ofNat 693334913, Int.ofNat 107246027, Int.negSucc 291638540, Int.negSucc 238034547, Int.ofNat 38086848,
    Int.ofNat 164012971, Int.ofNat 56789698, Int.negSucc 74604725, Int.negSucc 67903129, Int.ofNat 20990087, Int.ofNat 52919406, Int.ofNat 1019323, Int.negSucc 37067549,
    Int.negSucc 5407492, Int.ofNat 25966778, Int.ofNat 2214909, Int.negSucc 18302065, Int.ofNat 3399845, Int.ofNat 10999098, Int.negSucc 7328771, Int.negSucc 2957493,
    Int.ofNat 5935391, Int.negSucc 2232573, Int.negSucc 1228085, Int.ofNat 1940410, Int.negSucc 997590, Int.ofNat 19791, Int.ofNat 315864, Int.negSucc 264532,
    Int.ofNat 122753, Int.negSucc 27969, Int.negSucc 5333, Int.ofNat 10302, Int.negSucc 6436, Int.ofNat 2984, Int.negSucc 1108, Int.ofNat 356,
    Int.negSucc 99, Int.ofNat 24, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 574919809342231, Int.ofNat 1706025315747814, Int.negSucc 3342369489890146, Int.ofNat 5555253118613323, Int.negSucc 7012859568396328, Int.ofNat 6370753594392452, Int.negSucc 3620348917130347, Int.ofNat 282981223446326,
    Int.ofNat 1903513363506779, Int.negSucc 2344398743550852, Int.ofNat 1668918816279458, Int.negSucc 817156574638430, Int.ofNat 284686591216456, Int.negSucc 73585506749675, Int.ofNat 16557445387433, Int.negSucc 2254655876025,
    Int.negSucc 2478201574765, Int.ofNat 2225628894683, Int.negSucc 5859134475, Int.negSucc 1064425955652, Int.ofNat 504439602343, Int.ofNat 259138214262, Int.negSucc 291282888932, Int.negSucc 26303784656,
    Int.ofNat 108578217204, Int.negSucc 1529202768, Int.negSucc 34064621535, Int.negSucc 2153347174, Int.ofNat 9980886354, Int.ofNat 3410611627, Int.negSucc 2447672126, Int.negSucc 2335415646,
    Int.ofNat 137987656, Int.ofNat 1087598057, Int.ofNat 366918204, Int.negSucc 324868918, Int.negSucc 297139698, Int.ofNat 2031739, Int.ofNat 137714439, Int.ofNat 76523836,
    Int.negSucc 33040685, Int.negSucc 64276082, Int.negSucc 10305581, Int.ofNat 36507608, Int.ofNat 20146200, Int.negSucc 17297933, Int.negSucc 17958103, Int.ofNat 8700267,
    Int.ofNat 12807712, Int.negSucc 5947123, Int.negSucc 8046132, Int.ofNat 5459600, Int.ofNat 4043857, Int.negSucc 5010955, Int.negSucc 382066, Int.ofNat 2864913,
    Int.negSucc 1470533, Int.negSucc 269746, Int.ofNat 881228, Int.negSucc 502772, Int.ofNat 28775, Int.ofNat 108710, Int.negSucc 92976, Int.ofNat 36657,
    Int.negSucc 5307, Int.negSucc 111, Int.ofNat 259, Int.ofNat 1074, Int.negSucc 968, Int.ofNat 630, Int.negSucc 293, Int.ofNat 115,
    Int.negSucc 38, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2524913769303217, Int.negSucc 5015580363783800, Int.ofNat 4462312812420211, Int.negSucc 2587620359891417, Int.negSucc 673183265522550, Int.ofNat 4171001051903401, Int.negSucc 6276487865308131, Int.ofNat 6165528126254777,
    Int.negSucc 4392122792620417, Int.ofNat 2262574923656408, Int.negSucc 770097245278960, Int.ofNat 109308394289424, Int.ofNat 41229853848035, Int.negSucc 29071103939352, Int.ofNat 11033851395617, Int.negSucc 6900711188511,
    Int.ofNat 3966097339948, Int.ofNat 576758720386, Int.negSucc 2669288193309, Int.ofNat 1153967186328, Int.ofNat 858443703825, Int.negSucc 894470927904, Int.negSucc 116936459625, Int.ofNat 408265771854,
    Int.negSucc 21917368912, Int.negSucc 150256700048, Int.ofNat 13665108139, Int.ofNat 50859585060, Int.ofNat 245098070, Int.negSucc 16197876525, Int.negSucc 3905430356, Int.ofNat 4205072964,
    Int.ofNat 2985928146, Int.negSucc 331965510, Int.negSucc 1407112109, Int.negSucc 531184632, Int.ofNat 390729121, Int.ofNat 435113999, Int.ofNat 29934893, Int.negSucc 193014797,
    Int.negSucc 119581714, Int.ofNat 38863046, Int.ofNat 92625369, Int.ofNat 22267695, Int.negSucc 51579860, Int.negSucc 34564801, Int.ofNat 25726267, Int.ofNat 29497327,
    Int.negSucc 14209019, Int.negSucc 21165774, Int.ofNat 10644429, Int.ofNat 13260595, Int.negSucc 9964707, Int.negSucc 5509002, Int.ofNat 8160434, Int.negSucc 825169,
    Int.negSucc 3966490, Int.ofNat 2970629, Int.ofNat 21912, Int.negSucc 1353802, Int.ofNat 949110, Int.negSucc 217027, Int.negSucc 177564, Int.ofNat 209112,
    Int.negSucc 110798, Int.ofNat 32478, Int.ofNat 2484, Int.negSucc 8776, Int.ofNat 6277, Int.negSucc 3049, Int.ofNat 1199, Int.negSucc 398,
    Int.ofNat 116, Int.negSucc 29, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 53335709746986, Int.negSucc 246989923888506, Int.ofNat 1489235983081513, Int.negSucc 3639177564946603, Int.ofNat 5827566630119307, Int.negSucc 6655969324255838, Int.ofNat 5450461649511079, Int.negSucc 2942241888717031,
    Int.ofNat 586064470864667, Int.ofNat 659664784643657, Int.negSucc 833298702118628, Int.ofNat 523908518807178, Int.negSucc 218576673847157, Int.ofNat 66064632522443, Int.negSucc 17011598245929, Int.ofNat 3915640948481,
    Int.ofNat 980282475182, Int.negSucc 2321547303763, Int.ofNat 1000765811864, Int.ofNat 738335680259, Int.negSucc 977056737135, Int.ofNat 50287974899, Int.ofNat 472761677572, Int.negSucc 160491899356,
    Int.negSucc 171357999432, Int.ofNat 90783371709, Int.ofNat 58355862366, Int.negSucc 34395359515, Int.negSucc 22090053981, Int.ofNat 9512695204, Int.ofNat 9202949337, Int.negSucc 1142660299,
    Int.negSucc 3593336408, Int.negSucc 855337892, Int.ofNat 1031577887, Int.ofNat 838139777, Int.negSucc 42096701, Int.negSucc 432767048, Int.negSucc 195770136, Int.ofNat 133554889,
    Int.ofNat 164948660, Int.ofNat 3503750, Int.negSucc 89648291, Int.negSucc 41687049, Int.ofNat 37572977, Int.ofNat 40699623, Int.negSucc 12850226, Int.negSucc 30610247,
    Int.ofNat 4880401, Int.ofNat 20856605, Int.negSucc 4297666, Int.negSucc 12875236, Int.ofNat 5872975, Int.ofNat 5951844, Int.negSucc 6254617, Int.negSucc 330070,
    Int.ofNat 3675075, Int.negSucc 2014117, Int.negSucc 322933, Int.ofNat 1075924, Int.negSucc 691944, Int.ofNat 113154, Int.ofNat 137120, Int.negSucc 139955,
    Int.ofNat 73279, Int.negSucc 21077, Int.ofNat 770, Int.ofNat 3601, Int.negSucc 2556, Int.ofNat 1202, Int.negSucc 439, Int.ofNat 135,
    Int.negSucc 35, Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1418669942349839, Int.ofNat 2911366150060780, Int.negSucc 2966044075249724, Int.ofNat 2610369714850313, Int.negSucc 1551716530940821, Int.negSucc 48189973637274, Int.ofNat 1553110971258790, Int.negSucc 2301950079438259,
    Int.ofNat 2124663166536818, Int.negSucc 1403939054017258, Int.ofNat 675213140916306, Int.negSucc 228716958189392, Int.ofNat 50650261633068, Int.negSucc 6458329662727, Int.negSucc 933443350151, Int.ofNat 3072501409615,
    Int.negSucc 2577245493932, Int.ofNat 90782754239, Int.ofNat 1550272018848, Int.negSucc 997184356229, Int.negSucc 342891675714, Int.ofNat 681339788818, Int.negSucc 87168145968, Int.negSucc 289390088032,
    Int.ofNat 108078067415, Int.ofNat 99564313432, Int.negSucc 54780312490, Int.negSucc 33356727595, Int.ofNat 20489337875, Int.ofNat 12277628043, Int.negSucc 6071417080, Int.negSucc 4893954373,
    Int.ofNat 1165096394, Int.ofNat 1882224506, Int.ofNat 132374602, Int.negSucc 595581928, Int.negSucc 281256743, Int.ofNat 103491696, Int.ofNat 172842252, Int.ofNat 36216964,
    Int.negSucc 70796113, Int.negSucc 48980222, Int.ofNat 17968287, Int.ofNat 32178479, Int.ofNat 1241877, Int.negSucc 17180537, Int.negSucc 5146187, Int.ofNat 8971655,
    Int.ofNat 3704342, Int.negSucc 5047074, Int.negSucc 1446459, Int.ofNat 3004457, Int.ofNat 31821, Int.negSucc 1617461, Int.ofNat 345762, Int.ofNat 542658,
    Int.negSucc 151711, Int.negSucc 84484, Int.ofNat 49296, Int.ofNat 39904, Int.negSucc 87066, Int.ofNat 19843, Int.ofNat 26549, Int.negSucc 31297,
    Int.ofNat 19068, Int.negSucc 4340, Int.negSucc 1670, Int.ofNat 2863, Int.negSucc 1944, Int.ofNat 982, Int.negSucc 401, Int.ofNat 139,
    Int.negSucc 42, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 289611771440253, Int.negSucc 432517719085442, Int.negSucc 107971249521453, Int.ofNat 1104440502446168, Int.negSucc 2225184439966593, Int.ofNat 2844601736717001, Int.negSucc 2574592579714204, Int.ofNat 1624389247222936,
    Int.negSucc 590106476206672, Int.negSucc 56863081922324, Int.ofNat 247283262442783, Int.negSucc 186610230491862, Int.ofNat 85058968419710, Int.negSucc 27352830301846, Int.ofNat 7698207533843, Int.negSucc 2316179263624,
    Int.negSucc 113352405665, Int.ofNat 1276257569789, Int.negSucc 894169669954, Int.negSucc 229701150824, Int.ofNat 706245838122, Int.negSucc 222892944107, Int.negSucc 294970576687, Int.ofNat 216987146137,
    Int.ofNat 79360632574, Int.negSucc 113973457618, Int.negSucc 14807455776, Int.ofNat 46847464355, Int.ofNat 3100169452, Int.negSucc 17172636687, Int.negSucc 1972554635, Int.ofNat 5836621854,
    Int.ofNat 1598768619, Int.negSucc 1747758126, Int.negSucc 1021070313, Int.ofNat 368927673, Int.ofNat 508501594, Int.ofNat 20767839, Int.negSucc 193187672, Int.negSucc 80810895,
    Int.ofNat 46788624, Int.ofNat 57337153, Int.ofNat 3636030, Int.negSucc 29453604, Int.negSucc 13779865, Int.ofNat 13291414, Int.ofNat 11743647, Int.negSucc 6367749,
    Int.negSucc 7808159, Int.ofNat 3884836, Int.ofNat 4440001, Int.negSucc 2691945, Int.negSucc 1870375, Int.ofNat 1549148, Int.ofNat 326255, Int.negSucc 659165,
    Int.ofNat 164944, Int.ofNat 276636, Int.negSucc 181553, Int.negSucc 73420, Int.ofNat 105898, Int.negSucc 52153, Int.negSucc 4690, Int.ofNat 25105,
    Int.negSucc 17002, Int.ofNat 7485, Int.negSucc 1322, Int.negSucc 480, Int.ofNat 625, Int.negSucc 351, Int.ofNat 147, Int.negSucc 50,
    Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 561224103507263, Int.negSucc 1161757453091259, Int.ofNat 1205007878914102, Int.negSucc 1079952839191171, Int.ofNat 659459786754804, Int.negSucc 10195244505416, Int.negSucc 604590048118055, Int.ofNat 913518900221437,
    Int.negSucc 846923988305934, Int.ofNat 559632096986498, Int.negSucc 268082143379551, Int.ofNat 89701209016957, Int.negSucc 19177210817890, Int.ofNat 2243541694451, Int.ofNat 330566601814, Int.negSucc 1180276898053,
    Int.ofNat 1123821780355, Int.negSucc 184121292950, Int.negSucc 589616403561, Int.ofNat 523799024500, Int.ofNat 19570092049, Int.negSucc 305325672422, Int.ofNat 142702797003, Int.ofNat 89512479637,
    Int.negSucc 101685716270, Int.negSucc 6535830008, Int.ofNat 45321467963, Int.negSucc 7620247330, Int.negSucc 16782860095, Int.ofNat 5116544034, Int.ofNat 6180866737, Int.negSucc 2096236505,
    Int.negSucc 2546026406, Int.ofNat 560467926, Int.ofNat 1158669366, Int.ofNat 28578757, Int.negSucc 520628446, Int.negSucc 171264005, Int.ofNat 202086595, Int.ofNat 148144795,
    Int.negSucc 54302458, Int.negSucc 91973107, Int.negSucc 2260198, Int.ofNat 48694660, Int.ofNat 17025779, Int.negSucc 24472882, Int.negSucc 16336191, Int.ofNat 13381162,
    Int.ofNat 11422890, Int.negSucc 9064046, Int.negSucc 5971158, Int.ofNat 7208436, Int.ofNat 1153702, Int.negSucc 4994648, Int.ofNat 1720841, Int.ofNat 1852513,
    Int.negSucc 1845989, Int.ofNat 370626, Int.ofNat 526827, Int.negSucc 562522, Int.ofNat 198475, Int.ofNat 39925, Int.negSucc 93825, Int.ofNat 63927,
    Int.negSucc 23144, Int.ofNat 2814, Int.ofNat 3368, Int.negSucc 3120, Int.ofNat 1746, Int.negSucc 755, Int.ofNat 275, Int.negSucc 87,
    Int.ofNat 24, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 128611506567408, Int.ofNat 195161602912803, Int.ofNat 32491686554261, Int.negSucc 447083584372956, Int.ofNat 900666053956750, Int.negSucc 1128822752393063, Int.ofNat 982636501633877, Int.negSucc 570693062246460,
    Int.ofNat 151517997053920, Int.ofNat 87907184860366, Int.negSucc 136559710849563, Int.ofNat 91067854137433, Int.negSucc 39341802416478, Int.ofNat 12120912411771, Int.negSucc 3212484125573, Int.ofNat 967032566385,
    Int.negSucc 29237241406, Int.negSucc 502963037662, Int.ofNat 445794476257, Int.ofNat 19293900402, Int.negSucc 322307557190, Int.ofNat 183545561307, Int.ofNat 94629976063, Int.negSucc 146376813215,
    Int.ofNat 11611842331, Int.ofNat 66979097027, Int.negSucc 26429314282, Int.negSucc 22208374245, Int.ofNat 16035441896, Int.ofNat 6231064096, Int.negSucc 7159012255, Int.negSucc 1952794419,
    Int.ofNat 2817809275, Int.ofNat 914851813, Int.negSucc 1004056472, Int.negSucc 553066931, Int.ofNat 284421740, Int.ofNat 328988471, Int.negSucc 25605851, Int.negSucc 173397791,
    Int.negSucc 44261720, Int.ofNat 78994750, Int.ofNat 47195876, Int.negSucc 30913405, Int.negSucc 34361508, Int.ofNat 10911111, Int.ofNat 22491547, Int.negSucc 4928134,
    Int.negSucc 14252554, Int.ofNat 4406104, Int.ofNat 8501794, Int.negSucc 4956487, Int.negSucc 3713189, Int.ofNat 4276643, Int.negSucc 69083, Int.negSucc 2006775,
    Int.ofNat 1384305, Int.negSucc 15904, Int.negSucc 596304, Int.ofNat 407279, Int.negSucc 108110, Int.negSucc 51326, Int.ofNat 73984, Int.negSucc 41317,
    Int.ofNat 14935, Int.negSucc 1871, Int.negSucc 1352, Int.ofNat 1314, Int.negSucc 685, Int.ofNat 275, Int.negSucc 91, Int.ofNat 26,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p3 : List (List Int) := [
  [
    Int.negSucc 241420764884101, Int.ofNat 492688604234551, Int.negSucc 479880900722169, Int.ofNat 360142782922777, Int.negSucc 100243425428182, Int.negSucc 223411955294796, Int.ofNat 465660921360111, Int.negSucc 523979395325368,
    Int.ofNat 413831073301952, Int.negSucc 238555028078234, Int.ofNat 97042119646683, Int.negSucc 24159483657438, Int.ofNat 1401063350523, Int.ofNat 1292274497691, Int.negSucc 639974524634, Int.ofNat 491478167948,
    Int.negSucc 391585774524, Int.ofNat 76822353573, Int.ofNat 186251250633, Int.negSucc 201832176816, Int.ofNat 45949416057, Int.ofNat 88245107112, Int.negSucc 94346413193, Int.ofNat 12776572336,
    Int.ofNat 49550967806, Int.negSucc 36178917802, Int.negSucc 11373894709, Int.ofNat 24780008388, Int.negSucc 1773675581, Int.negSucc 12076743812, Int.ofNat 2804304286, Int.ofNat 5315417582,
    Int.negSucc 1354540865, Int.negSucc 2376018714, Int.ofNat 326756203, Int.ofNat 1066801663, Int.ofNat 82704112, Int.negSucc 438384849, Int.negSucc 162437919, Int.ofNat 144985305,
    Int.ofNat 127005538, Int.negSucc 26365159, Int.negSucc 76177904, Int.negSucc 10611920, Int.ofNat 40818072, Int.ofNat 16174876, Int.negSucc 22109843, Int.negSucc 12408117,
    Int.ofNat 13340644, Int.ofNat 7138733, Int.negSucc 8804641, Int.negSucc 2422810, Int.ofNat 5336024, Int.negSucc 755976, Int.negSucc 2189883, Int.ofNat 1527572,
    Int.ofNat 202795, Int.negSucc 728656, Int.ofNat 300623, Int.ofNat 50157, Int.negSucc 132000, Int.ofNat 65802, Int.negSucc 876, Int.negSucc 15672,
    Int.ofNat 11397, Int.negSucc 3552, Int.negSucc 151, Int.ofNat 966, Int.negSucc 696, Int.ofNat 341, Int.negSucc 133, Int.ofNat 43,
    Int.negSucc 12, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 51144922814265, Int.negSucc 71206005016338, Int.negSucc 40587157830332, Int.ofNat 237736359116476, Int.negSucc 440777982093476, Int.ofNat 520778855817465, Int.negSucc 417818428986444, Int.ofNat 201885617372233,
    Int.negSucc 5535713109927, Int.negSucc 88752655344665, Int.ofNat 89872342177860, Int.negSucc 53242052723511, Int.ofNat 21618102394244, Int.negSucc 6307434990484, Int.ofNat 1478381541319, Int.negSucc 350951928693,
    Int.ofNat 2851097395, Int.ofNat 170411864019, Int.negSucc 164445012589, Int.ofNat 14415277323, Int.ofNat 113696354169, Int.negSucc 97992234305, Int.negSucc 6782423899, Int.ofNat 67302740936,
    Int.negSucc 37449589355, Int.negSucc 19093989187, Int.ofNat 31570445823, Int.negSucc 3245196717, Int.negSucc 15896444357, Int.ofNat 6564371861, Int.ofNat 6378783296, Int.negSucc 4256748222,
    Int.negSucc 2555776828, Int.ofNat 2030645872, Int.ofNat 1222293868, Int.negSucc 795761302, Int.negSucc 664517794, Int.ofNat 236861086, Int.ofNat 352653703, Int.negSucc 23531721,
    Int.negSucc 168930443, Int.negSucc 36540233, Int.ofNat 71984606, Int.ofNat 40371434, Int.negSucc 28011706, Int.negSucc 29978135, Int.ofNat 11304806, Int.ofNat 19236601,
    Int.negSucc 6408432, Int.negSucc 10797271, Int.ofNat 5484495, Int.ofNat 4475111, Int.negSucc 4636825, Int.negSucc 430976, Int.ofNat 2575213, Int.negSucc 989165,
    Int.negSucc 509121, Int.ofNat 638621, Int.negSucc 238946, Int.negSucc 76499, Int.ofNat 118181, Int.negSucc 52949, Int.ofNat 6975, Int.ofNat 9068,
    Int.negSucc 7003, Int.ofNat 3051, Int.negSucc 742, Int.ofNat 20, Int.ofNat 85, Int.negSucc 51, Int.ofNat 19, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 108776079735329, Int.negSucc 219405068287391, Int.ofNat 202762771832407, Int.negSucc 126570493270525, Int.negSucc 17343552302531, Int.ofNat 179193424319545, Int.negSucc 282658787846736, Int.ofNat 285185884639135,
    Int.negSucc 208087291999241, Int.ofNat 110447382389826, Int.negSucc 39676299807215, Int.ofNat 6947725811120, Int.ofNat 1381765008913, Int.negSucc 1295572539904, Int.ofNat 468057988680, Int.negSucc 214578209205,
    Int.ofNat 122441576868, Int.negSucc 12375036651, Int.negSucc 60603924685, Int.ofNat 66207957320, Int.negSucc 30809487120, Int.negSucc 15138641907, Int.ofNat 44165031372, Int.negSucc 30358740325,
    Int.negSucc 13151515747, Int.ofNat 33089130535, Int.negSucc 8514381030, Int.negSucc 18232010921, Int.ofNat 11894140362, Int.ofNat 6796184057, Int.negSucc 7953538520, Int.negSucc 1987670505,
    Int.ofNat 4076065485, Int.ofNat 665961086, Int.negSucc 1842028806, Int.negSucc 396914786, Int.ofNat 771812176, Int.ofNat 292781825, Int.negSucc 295555385, Int.negSucc 193569989,
    Int.ofNat 96452325, Int.ofNat 111754034, Int.negSucc 21948037, Int.negSucc 59292937, Int.negSucc 339820, Int.ofNat 31068582, Int.ofNat 3313877, Int.negSucc 17143982,
    Int.negSucc 725473, Int.ofNat 9875270, Int.negSucc 2080697, Int.negSucc 4883834, Int.ofNat 2925871, Int.ofNat 1026313, Int.negSucc 1695201, Int.ofNat 693072,
    Int.ofNat 176194, Int.negSucc 422114, Int.ofNat 229796, Int.negSucc 56925, Int.negSucc 25300, Int.ofNat 44297, Int.negSucc 29547, Int.ofNat 14301,
    Int.negSucc 3760, Int.negSucc 458, Int.ofNat 1345, Int.negSucc 998, Int.ofNat 524, Int.negSucc 222, Int.ofNat 80, Int.negSucc 25,
    Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 29983328773684, Int.ofNat 44439687535913, Int.ofNat 10974955890597, Int.negSucc 107454760442814, Int.ofNat 204421677788350, Int.negSucc 238538583449395, Int.ofNat 183145402056839, Int.negSucc 76219556816308,
    Int.negSucc 16081650056475, Int.ofNat 55601361099090, Int.negSucc 50051219609901, Int.ofNat 28357919186804, Int.negSucc 11229917543270, Int.ofNat 3198454407402, Int.negSucc 690111829881, Int.ofNat 120573384148,
    Int.ofNat 11507552052, Int.negSucc 54853243573, Int.ofNat 50323843059, Int.negSucc 7972103347, Int.negSucc 35729655750, Int.ofNat 42455671868, Int.negSucc 10797859091, Int.negSucc 24352022730,
    Int.ofNat 28055158951, Int.negSucc 1826992360, Int.negSucc 19065392829, Int.ofNat 11467942123, Int.ofNat 6948716187, Int.negSucc 9551464477, Int.negSucc 879734948, Int.ofNat 5391112748,
    Int.negSucc 633735528, Int.negSucc 2588208567, Int.ofNat 514393284, Int.ofNat 1188058515, Int.negSucc 191125663, Int.negSucc 547783074, Int.ofNat 13172532, Int.ofNat 251824612,
    Int.ofNat 41110821, Int.negSucc 113009543, Int.negSucc 41852231, Int.ofNat 50242529, Int.ofNat 29380466, Int.negSucc 24116192, Int.negSucc 17653446, Int.ofNat 13932373,
    Int.ofNat 9071608, Int.negSucc 9311319, Int.negSucc 2897937, Int.ofNat 5611999, Int.negSucc 880584, Int.negSucc 2017772, Int.ofNat 1615739, Int.negSucc 115637,
    Int.negSucc 559240, Int.ofNat 365766, Int.negSucc 100356, Int.negSucc 34214, Int.ofNat 54462, Int.negSucc 30068, Int.ofNat 12610, Int.negSucc 2861,
    Int.negSucc 108, Int.ofNat 679, Int.negSucc 479, Int.ofNat 237, Int.negSucc 92, Int.ofNat 29, Int.negSucc 7, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 41716317489178, Int.ofNat 84221414492977, Int.negSucc 76428812540407, Int.ofNat 41437645978569, Int.ofNat 23939433753262, Int.negSucc 96222268734539, Int.ofNat 140300797623873, Int.negSucc 137425923689428,
    Int.ofNat 98571011660508, Int.negSucc 51616096256837, Int.ofNat 18257818326338, Int.negSucc 3065142137214, Int.negSucc 721904824532, Int.ofNat 641580281459, Int.negSucc 232810637470, Int.ofNat 90630139950,
    Int.negSucc 36402909478, Int.negSucc 5768075418, Int.ofNat 23290386251, Int.negSucc 20611831484, Int.ofNat 12815558715, Int.ofNat 273352534, Int.negSucc 17626363725, Int.ofNat 20177660079,
    Int.ofNat 191599406, Int.negSucc 18338335189, Int.ofNat 11058894264, Int.ofNat 7523660745, Int.negSucc 10765118509, Int.negSucc 397790899, Int.ofNat 6369319956, Int.negSucc 1703935529,
    Int.negSucc 2922396466, Int.ofNat 1508070906, Int.ofNat 1203533781, Int.negSucc 879820785, Int.negSucc 515038116, Int.ofNat 418598776, Int.ofNat 252118127, Int.negSucc 171924543,
    Int.negSucc 137678502, Int.ofNat 61756307, Int.ofNat 78333264, Int.negSucc 19612882, Int.negSucc 45227067, Int.ofNat 6584549, Int.ofNat 26289059, Int.negSucc 4326171,
    Int.negSucc 14603867, Int.ofNat 5087603, Int.ofNat 6438048, Int.negSucc 5171510, Int.negSucc 984050, Int.ofNat 3170950, Int.negSucc 1167105, Int.negSucc 672351,
    Int.ofNat 820608, Int.negSucc 315054, Int.negSucc 81493, Int.ofNat 155561, Int.negSucc 78826, Int.ofNat 14358, Int.ofNat 11170, Int.negSucc 10787,
    Int.ofNat 5066, Int.negSucc 1198, Int.negSucc 192, Int.ofNat 376, Int.negSucc 238, Int.ofNat 108, Int.negSucc 40, Int.ofNat 12,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 18016503822406, Int.negSucc 28779068743546, Int.ofNat 2732467736357, Int.ofNat 42852279549568, Int.negSucc 88886787164019, Int.ofNat 105493746892125, Int.negSucc 80208919358931, Int.ofNat 31054441641915,
    Int.ofNat 10916172084473, Int.negSucc 28099134515413, Int.ofNat 24460442203152, Int.negSucc 13689529504290, Int.ofNat 5391129539926, Int.negSucc 1525816102367, Int.ofNat 315149128209, Int.negSucc 42013764595,
    Int.negSucc 9760005490, Int.ofNat 17244399783, Int.negSucc 13003538360, Int.ofNat 1747357928, Int.ofNat 11492221875, Int.negSucc 16590511299, Int.ofNat 7793846523, Int.ofNat 8011617654,
    Int.negSucc 14687569529, Int.ofNat 5198818547, Int.ofNat 8028172805, Int.negSucc 9045318965, Int.negSucc 599348078, Int.ofNat 6256741723, Int.negSucc 2326713531, Int.negSucc 2810709608,
    Int.ofNat 2301135837, Int.ofNat 898759693, Int.negSucc 1502233218, Int.negSucc 209253260, Int.ofNat 828824750, Int.ofNat 49694468, Int.negSucc 417647186, Int.negSucc 34523874,
    Int.ofNat 198747661, Int.ofNat 34924038, Int.negSucc 92243228, Int.negSucc 28533268, Int.ofNat 44205442, Int.ofNat 18512909, Int.negSucc 23561277, Int.negSucc 8921909,
    Int.ofNat 14226882, Int.ofNat 1628908, Int.negSucc 8349269, Int.ofNat 2242242, Int.ofNat 3249687, Int.negSucc 2464989, Int.ofNat 3402, Int.ofNat 916627,
    Int.negSucc 611964, Int.ofNat 62271, Int.ofNat 144053, Int.negSucc 109514, Int.ofNat 39885, Int.ofNat 443, Int.negSucc 8177, Int.ofNat 5473,
    Int.negSucc 2079, Int.ofNat 464, Int.ofNat 7, Int.negSucc 60, Int.ofNat 32, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 12402219241500, Int.negSucc 25647503791779, Int.ofNat 23933196848958, Int.negSucc 11505135544092, Int.negSucc 14035250792509, Int.ofNat 43869524735241, Int.negSucc 63152414045744, Int.ofNat 62793157349253,
    Int.negSucc 46295158069401, Int.ofNat 25323482900157, Int.negSucc 9749516451638, Int.ofNat 2189883118389, Int.ofNat 13437860409, Int.negSucc 205132622150, Int.ofNat 89784748328, Int.negSucc 36020028471,
    Int.ofNat 10370824913, Int.ofNat 7202600660, Int.negSucc 10413465413, Int.ofNat 6121501658, Int.negSucc 3664725168, Int.ofNat 544806115, Int.ofNat 6707733974, Int.negSucc 9832393188,
    Int.ofNat 1743540207, Int.ofNat 8158804332, Int.negSucc 7298141305, Int.negSucc 1619086360, Int.ofNat 6143805115, Int.negSucc 2165228295, Int.negSucc 2796284494, Int.ofNat 2590617340,
    Int.ofNat 564492518, Int.negSucc 1787257678, Int.ofNat 235725941, Int.ofNat 1021844178, Int.negSucc 313492496, Int.negSucc 546932910, Int.ofNat 197778589, Int.ofNat 285208804,
    Int.negSucc 93319268, Int.negSucc 146303136, Int.ofNat 36878481, Int.ofNat 74890881, Int.negSucc 14640514, Int.negSucc 38941838, Int.ofNat 8715199, Int.ofNat 20255808,
    Int.negSucc 7858379, Int.negSucc 9178010, Int.ofNat 6584503, Int.ofNat 2100143, Int.negSucc 3648557, Int.ofNat 962841, Int.ofNat 867350, Int.negSucc 853841,
    Int.ofNat 171073, Int.ofNat 128500, Int.negSucc 106784, Int.ofNat 33103, Int.ofNat 3188, Int.negSucc 3493, Int.negSucc 796, Int.ofNat 1990,
    Int.negSucc 1026, Int.ofNat 108, Int.ofNat 229, Int.negSucc 219, Int.ofNat 126, Int.negSucc 55, Int.ofNat 20, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 10213955460002, Int.ofNat 17164920579656, Int.negSucc 5073848295547, Int.negSucc 16786434705217, Int.ofNat 39749090051949, Int.negSucc 49415586171673, Int.ofNat 39120150436444, Int.negSucc 16693596208952,
    Int.negSucc 3293850004433, Int.ofNat 12087063761748, Int.negSucc 11026926534625, Int.ofNat 6319770026650, Int.negSucc 2533368511116, Int.ofNat 726576883386, Int.negSucc 148940404283, Int.ofNat 17431071409,
    Int.ofNat 4996882776, Int.negSucc 5398097109, Int.ofNat 2459434382, Int.ofNat 702449099, Int.negSucc 4272381763, Int.ofNat 6056735403, Int.negSucc 3331493261, Int.negSucc 2901742636,
    Int.ofNat 6600008766, Int.negSucc 3475054303, Int.negSucc 2743546857, Int.ofNat 4971342620, Int.negSucc 1439282372, Int.negSucc 2668963287, Int.ofNat 2566774702, Int.ofNat 360952285,
    Int.negSucc 1870281032, Int.ofNat 601813515, Int.ofNat 1000977390, Int.negSucc 667297099, Int.negSucc 482373117, Int.ofNat 455586799, Int.ofNat 236456244, Int.negSucc 255381689,
    Int.negSucc 121650719, Int.ofNat 130181496, Int.ofNat 63784359, Int.negSucc 65444355, Int.negSucc 32524232, Int.ofNat 35086664, Int.ofNat 14731954, Int.negSucc 20292279,
    Int.negSucc 4045672, Int.ofNat 11040887, Int.negSucc 1699867, Int.negSucc 4155139, Int.ofNat 2762561, Int.ofNat 287042, Int.negSucc 1198305, Int.ofNat 516014,
    Int.ofNat 37419, Int.negSucc 153124, Int.ofNat 82065, Int.negSucc 12648, Int.negSucc 4437, Int.ofNat 3147, Int.negSucc 83, Int.negSucc 514,
    Int.ofNat 196, Int.ofNat 55, Int.negSucc 101, Int.ofNat 65, Int.negSucc 29, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p4 : List (List Int) := [
  [
    Int.negSucc 734872569571, Int.ofNat 2481978107282, Int.negSucc 3991109299212, Int.ofNat 2459668756483, Int.ofNat 4680270270706, Int.negSucc 15863116841730, Int.ofNat 25468407765841, Int.negSucc 28098080269494,
    Int.ofNat 23034819693421, Int.negSucc 14269735869872, Int.ofNat 6582654254056, Int.negSucc 2154255537607, Int.ofNat 443810123319, Int.negSucc 32704969788, Int.negSucc 15703250763, Int.ofNat 12363400975,
    Int.negSucc 2877860345, Int.negSucc 5042608545, Int.ofNat 5031392517, Int.negSucc 1376154961, Int.ofNat 181352020, Int.ofNat 116412506, Int.negSucc 2559041576, Int.ofNat 4151109942,
    Int.negSucc 1058021376, Int.negSucc 3487117776, Int.ofNat 3821064270, Int.negSucc 162952236, Int.negSucc 2774772932, Int.ofNat 2126421963, Int.ofNat 511035602, Int.negSucc 1827308891,
    Int.ofNat 742255434, Int.ofNat 887652212, Int.negSucc 911482400, Int.negSucc 278264790, Int.ofNat 656832009, Int.ofNat 50162584, Int.negSucc 386829515, Int.ofNat 1046504,
    Int.ofNat 208250595, Int.negSucc 5028894, Int.negSucc 108590690, Int.ofNat 4299614, Int.ofNat 56373587, Int.negSucc 5525539, Int.negSucc 28471300, Int.ofNat 7284170,
    Int.ofNat 12201889, Int.negSucc 7275022, Int.negSucc 2737076, Int.ofNat 4498112, Int.negSucc 983416, Int.negSucc 1152463, Int.ofNat 897651, Int.negSucc 224394,
    Int.negSucc 102912, Int.ofNat 125648, Int.negSucc 60204, Int.ofNat 20943, Int.negSucc 2047, Int.negSucc 3715, Int.ofNat 4129, Int.negSucc 2558,
    Int.ofNat 1036, Int.negSucc 199, Int.negSucc 81, Int.ofNat 104, Int.negSucc 63, Int.ofNat 28, Int.negSucc 10, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4271590992171, Int.negSucc 7320844326046, Int.ofNat 2279183188337, Int.ofNat 7766846244111, Int.negSucc 19435559418045, Int.ofNat 25893137764551, Int.negSucc 22998745978454, Int.ofNat 13241613303231,
    Int.negSucc 3101544313033, Int.negSucc 2657410993992, Int.ofNat 3708134704502, Int.negSucc 2448332813026, Int.ofNat 1065626255975, Int.negSucc 324242782958, Int.ofNat 70056186960, Int.negSucc 9470266027,
    Int.negSucc 1600940614, Int.ofNat 2129664035, Int.negSucc 262191434, Int.negSucc 1281105161, Int.ofNat 1963548283, Int.negSucc 1917035033, Int.ofNat 808482791, Int.ofNat 1266077636,
    Int.negSucc 2763202918, Int.ofNat 1741186643, Int.ofNat 947931982, Int.negSucc 2402858332, Int.ofNat 1376916655, Int.ofNat 801807595, Int.negSucc 1749032621, Int.ofNat 634441262,
    Int.ofNat 887813817, Int.negSucc 998336332, Int.negSucc 110277929, Int.ofNat 757709434, Int.negSucc 189194243, Int.negSucc 441790460, Int.ofNat 197398587, Int.ofNat 231283315,
    Int.negSucc 128649456, Int.negSucc 117308279, Int.ofNat 72079899, Int.ofNat 58020593, Int.negSucc 40147684, Int.negSucc 25909999, Int.ofNat 23775707, Int.ofNat 7905427,
    Int.negSucc 13780980, Int.ofNat 921496, Int.ofNat 5875111, Int.negSucc 2806488, Int.negSucc 802735, Int.ofNat 1286798, Int.negSucc 532662, Int.negSucc 43222,
    Int.ofNat 157488, Int.negSucc 89204, Int.ofNat 35934, Int.negSucc 7951, Int.negSucc 1942, Int.ofNat 4468, Int.negSucc 3486, Int.ofNat 1759,
    Int.negSucc 556, Int.ofNat 37, Int.ofNat 83, Int.negSucc 67, Int.ofNat 33, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2667877462781, Int.ofNat 4414490561722, Int.negSucc 1868420493466, Int.negSucc 1093271818217, Int.ofNat 2107696973250, Int.ofNat 477912210238, Int.negSucc 5499514599923, Int.ofNat 9618914500256,
    Int.negSucc 10327410454991, Int.ofNat 7905015451327, Int.negSucc 4489470077720, Int.ofNat 1898265379653, Int.negSucc 589018399872, Int.ofNat 130764827208, Int.negSucc 17759642081, Int.negSucc 1733395672,
    Int.ofNat 778311622, Int.ofNat 2535569824, Int.negSucc 2274135804, Int.ofNat 23377300, Int.ofNat 625418279, Int.negSucc 380751614, Int.ofNat 999389519, Int.negSucc 1535044399,
    Int.ofNat 358134722, Int.ofNat 1599001767, Int.negSucc 1827252465, Int.ofNat 305267312, Int.ofNat 1168922050, Int.negSucc 1407345587, Int.ofNat 266280844, Int.ofNat 964497822,
    Int.negSucc 924458487, Int.negSucc 100817652, Int.ofNat 790984069, Int.negSucc 357325399, Int.negSucc 444490477, Int.ofNat 396357478, Int.ofNat 199365558, Int.negSucc 274760507,
    Int.negSucc 80207589, Int.ofNat 156075072, Int.ofNat 29443539, Int.negSucc 81421451, Int.negSucc 6571280, Int.ofNat 41075171, Int.negSucc 4298397, Int.negSucc 18907648,
    Int.ofNat 7486598, Int.ofNat 5836266, Int.negSucc 5250941, Int.ofNat 276699, Int.ofNat 1622479, Int.negSucc 1052270, Int.ofNat 110367, Int.ofNat 216396,
    Int.negSucc 159842, Int.ofNat 60464, Int.negSucc 2928, Int.negSucc 10705, Int.ofNat 8096, Int.negSucc 3056, Int.ofNat 283, Int.ofNat 444,
    Int.negSucc 323, Int.ofNat 102, Int.ofNat 7, Int.negSucc 30, Int.ofNat 21, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 364875292310, Int.negSucc 803756341931, Int.ofNat 1678858998619, Int.negSucc 4349855837562, Int.ofNat 8438082742988, Int.negSucc 11864091422837, Int.ofNat 12476090985774, Int.negSucc 9929083328354,
    Int.ofNat 5857279383470, Int.negSucc 2343708693563, Int.ofNat 408701537792, Int.ofNat 192227597545, Int.negSucc 185381046674, Int.ofNat 76972777238, Int.negSucc 21082964253, Int.ofNat 4668334209,
    Int.negSucc 45752610, Int.negSucc 1283917674, Int.ofNat 228174428, Int.ofNat 1091814743, Int.negSucc 1052076125, Int.ofNat 358370057, Int.ofNat 197718404, Int.negSucc 587946990,
    Int.ofNat 1052250751, Int.negSucc 769658682, Int.negSucc 423981592, Int.ofNat 1166227647, Int.negSucc 858166066, Int.negSucc 186862375, Int.ofNat 1009859180, Int.negSucc 683530011,
    Int.negSucc 272126730, Int.ofNat 763756059, Int.negSucc 358959738, Int.negSucc 436206198, Int.ofNat 522624461, Int.ofNat 146651856, Int.negSucc 404876649, Int.negSucc 11648533,
    Int.ofNat 238984414, Int.negSucc 26107985, Int.negSucc 120896503, Int.ofNat 29032745, Int.ofNat 54756992, Int.negSucc 23748679, Int.negSucc 20598210, Int.ofNat 16103919,
    Int.ofNat 3730582, Int.negSucc 7682174, Int.ofNat 2092661, Int.ofNat 1610600, Int.negSucc 1628568, Int.ofNat 412057, Int.ofNat 196495, Int.negSucc 231711,
    Int.ofNat 115286, Int.negSucc 18389, Int.negSucc 15802, Int.ofNat 16197, Int.negSucc 6996, Int.ofNat 590, Int.ofNat 1390, Int.negSucc 1111,
    Int.ofNat 446, Int.negSucc 60, Int.negSucc 55, Int.ofNat 54, Int.negSucc 29, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1002053940483, Int.negSucc 1605623254095, Int.ofNat 179715441390, Int.ofNat 2273290814659, Int.negSucc 4627530929162, Int.ofNat 5227418227058, Int.negSucc 3519552920044, Int.ofNat 687214947739,
    Int.ofNat 1485932081830, Int.negSucc 2134346786303, Int.ofNat 1644863462619, Int.negSucc 868287376047, Int.ofNat 329606738058, Int.negSucc 90663589375, Int.ofNat 17670417210, Int.negSucc 1840147212,
    Int.negSucc 38705808, Int.negSucc 483791229, Int.ofNat 575138193, Int.ofNat 57306266, Int.negSucc 368988315, Int.ofNat 406338646, Int.negSucc 463274013, Int.ofNat 386652544,
    Int.ofNat 34896600, Int.negSucc 741431268, Int.ofNat 802409513, Int.negSucc 147013709, Int.negSucc 523353830, Int.ofNat 807394096, Int.negSucc 319368327, Int.negSucc 471413836,
    Int.ofNat 663882538, Int.negSucc 194535374, Int.negSucc 446952514, Int.ofNat 523411847, Int.ofNat 122913842, Int.negSucc 480159111, Int.ofNat 53666183, Int.ofNat 302672086,
    Int.negSucc 93133734, Int.negSucc 151067964, Int.ofNat 75600638, Int.ofNat 61609679, Int.negSucc 48669552, Int.negSucc 17616877, Int.ofNat 26078000, Int.negSucc 718855,
    Int.negSucc 9886881, Int.ofNat 4614373, Int.ofNat 1277410, Int.negSucc 2244909, Int.ofNat 792921, Int.ofNat 138832, Int.negSucc 286348, Int.ofNat 163072,
    Int.negSucc 37515, Int.negSucc 11954, Int.ofNat 17767, Int.negSucc 9065, Int.ofNat 1823, Int.ofNat 901, Int.negSucc 987, Int.ofNat 443,
    Int.negSucc 83, Int.negSucc 34, Int.ofNat 39, Int.negSucc 21, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1198030649597, Int.ofNat 2173564232261, Int.negSucc 1611886905644, Int.ofNat 1081587437028, Int.negSucc 1112407061343, Int.ofNat 1914567085857, Int.negSucc 3018435247405, Int.ofNat 3605100062915,
    Int.negSucc 3247401984194, Int.ofNat 2228262096417, Int.negSucc 1162699344828, Int.ofNat 454132106191, Int.negSucc 129013875174, Int.ofNat 25463410843, Int.negSucc 2442716180, Int.negSucc 922573482,
    Int.ofNat 363328960, Int.ofNat 483113653, Int.negSucc 147097020, Int.negSucc 528815429, Int.ofNat 420896350, Int.ofNat 50369633, Int.negSucc 332178583, Int.ofNat 298398141,
    Int.negSucc 359707247, Int.ofNat 265971959, Int.ofNat 257060619, Int.negSucc 566952193, Int.ofNat 433856399, Int.ofNat 55741903, Int.negSucc 551492222, Int.ofNat 457899746,
    Int.ofNat 48677785, Int.negSucc 445003715, Int.ofNat 399166867, Int.ofNat 147672562, Int.negSucc 481300085, Int.ofNat 80240958, Int.ofNat 337472914, Int.negSucc 147310067,
    Int.negSucc 169859922, Int.ofNat 121898409, Int.ofNat 61607391, Int.negSucc 74815683, Int.negSucc 10117344, Int.ofNat 35898303, Int.negSucc 7382478, Int.negSucc 11337674,
    Int.ofNat 7750996, Int.ofNat 444335, Int.negSucc 2856267, Int.ofNat 1324115, Int.ofNat 14051, Int.negSucc 355153, Int.ofNat 232771, Int.negSucc 58882,
    Int.negSucc 14504, Int.ofNat 22468, Int.negSucc 9632, Int.ofNat 536, Int.ofNat 1668, Int.negSucc 867, Int.ofNat 1, Int.ofNat 249,
    Int.negSucc 172, Int.ofNat 60, Int.negSucc 4, Int.negSucc 9, Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 676269045596, Int.negSucc 1328226390646, Int.ofNat 1392271806079, Int.negSucc 1774481503291, Int.ofNat 2455359538613, Int.negSucc 3056728498573, Int.ofNat 3126390452156, Int.negSucc 2537998569794,
    Int.ofNat 1591054247001, Int.negSucc 731019180869, Int.ofNat 212230450312, Int.negSucc 11707426276, Int.negSucc 22686644200, Int.ofNat 12610160000, Int.negSucc 4097178119, Int.ofNat 1206334837,
    Int.negSucc 163119387, Int.negSucc 295893746, Int.ofNat 136318354, Int.ofNat 3553083, Int.ofNat 88911028, Int.negSucc 279714500, Int.ofNat 228218096, Int.ofNat 21276247,
    Int.negSucc 160635636, Int.ofNat 325013137, Int.negSucc 304381234, Int.ofNat 29363694, Int.ofNat 258811282, Int.negSucc 427173254, Int.ofNat 196265791, Int.ofNat 240605771,
    Int.negSucc 388271251, Int.ofNat 197106486, Int.ofNat 200430717, Int.negSucc 405555783, Int.ofNat 53539724, Int.ofNat 337644277, Int.negSucc 168405819, Int.negSucc 178384593,
    Int.ofNat 156306187, Int.ofNat 57885027, Int.negSucc 97915021, Int.negSucc 254403, Int.ofNat 44511381, Int.negSucc 15236768, Int.negSucc 11932601, Int.ofNat 11096851,
    Int.negSucc 806043, Int.negSucc 3324838, Int.ofNat 1925445, Int.negSucc 211640, Int.negSucc 387584, Int.ofNat 319402, Int.negSucc 104820, Int.negSucc 9031,
    Int.ofNat 31938, Int.negSucc 15969, Int.ofNat 1021, Int.ofNat 3337, Int.negSucc 1948, Int.ofNat 114, Int.ofNat 532, Int.negSucc 421,
    Int.ofNat 172, Int.negSucc 27, Int.negSucc 16, Int.ofNat 17, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 103435063622, Int.ofNat 252054071370, Int.negSucc 443072272286, Int.ofNat 818780466441, Int.negSucc 1218361907765, Int.ofNat 1350188347885, Int.negSucc 1070325688672, Int.ofNat 535392960643,
    Int.negSucc 51818403732, Int.negSucc 187390627911, Int.ofNat 202332915955, Int.negSucc 123011911120, Int.ofNat 51010608540, Int.negSucc 15017416347, Int.ofNat 3089272839, Int.negSucc 335527054,
    Int.negSucc 158174533, Int.ofNat 130127151, Int.negSucc 84492799, Int.ofNat 77233034, Int.negSucc 9214940, Int.negSucc 58457872, Int.ofNat 175924597, Int.negSucc 176066522,
    Int.ofNat 124760331, Int.negSucc 27033261, Int.negSucc 180701420, Int.ofNat 256380104, Int.negSucc 179920350, Int.negSucc 37179318, Int.ofNat 290119682, Int.negSucc 255778062,
    Int.negSucc 647834, Int.ofNat 232796938, Int.negSucc 275299523, Int.negSucc 12260672, Int.ofNat 303342372, Int.negSucc 147383611, Int.negSucc 178453940, Int.ofNat 168957982,
    Int.ofNat 54474895, Int.negSucc 113717509, Int.ofNat 9080875, Int.ofNat 51083952, Int.negSucc 23091902, Int.negSucc 11802440, Int.ofNat 14384703, Int.negSucc 2312172,
    Int.negSucc 3671872, Int.ofNat 2541264, Int.negSucc 485098, Int.negSucc 385201, Int.ofNat 395309, Int.negSucc 159611, Int.ofNat 9127, Int.ofNat 36176,
    Int.negSucc 23877, Int.ofNat 4605, Int.ofNat 3409, Int.negSucc 2928, Int.ofNat 652, Int.ofNat 469, Int.negSucc 522, Int.ofNat 256,
    Int.negSucc 63, Int.negSucc 8, Int.ofNat 18, Int.negSucc 11, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc2_p5 : List (List Int) := [
  [
    Int.negSucc 174926382000, Int.ofNat 310296699909, Int.negSucc 191126644223, Int.ofNat 29116304730, Int.ofNat 70105260413, Int.negSucc 9832600645, Int.negSucc 184563476976, Int.ofNat 371914598388,
    Int.negSucc 426799485176, Int.ofNat 341960271232, Int.negSucc 202139954255, Int.ofNat 89144111028, Int.negSucc 29110962269, Int.ofNat 6864753090, Int.negSucc 1012825389, Int.negSucc 61412191,
    Int.ofNat 51958632, Int.ofNat 123509054, Int.negSucc 111478816, Int.ofNat 70352812, Int.negSucc 63449867, Int.ofNat 96624593, Int.negSucc 51562936, Int.negSucc 74594910,
    Int.ofNat 120846410, Int.negSucc 150388705, Int.ofNat 101724492, Int.ofNat 30691225, Int.negSucc 141921465, Int.ofNat 205175907, Int.negSucc 90988869, Int.negSucc 125720319,
    Int.ofNat 208116029, Int.negSucc 127027457, Int.negSucc 80808224, Int.ofNat 238966151, Int.negSucc 92919125, Int.negSucc 170109844, Int.ofNat 156346544, Int.ofNat 54541960,
    Int.negSucc 119350756, Int.ofNat 14682951, Int.ofNat 55132220, Int.negSucc 29412450, Int.negSucc 11230504, Int.ofNat 17227328, Int.negSucc 3889986, Int.negSucc 3875918,
    Int.ofNat 3141266, Int.negSucc 795788, Int.negSucc 359527, Int.ofNat 467257, Int.negSucc 218363, Int.ofNat 31514, Int.ofNat 38234, Int.negSucc 31096,
    Int.ofNat 8240, Int.ofNat 3098, Int.negSucc 3477, Int.ofNat 918, Int.ofNat 475, Int.negSucc 572, Int.ofNat 268, Int.negSucc 53,
    Int.negSucc 18, Int.ofNat 22, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 197076519546, Int.negSucc 373956719204, Int.ofNat 326249296149, Int.negSucc 287664008239, Int.ofNat 298047090293, Int.negSucc 359991518823, Int.ofNat 421982849729, Int.negSucc 419594656548,
    Int.ofNat 335310888862, Int.negSucc 210398153168, Int.ofNat 101513662163, Int.negSucc 36522397333, Int.ofNat 9350614186, Int.negSucc 1550770386, Int.ofNat 89132244, Int.ofNat 65483637,
    Int.ofNat 46780046, Int.negSucc 114044291, Int.ofNat 64171022, Int.ofNat 23525406, Int.negSucc 66290929, Int.ofNat 50673294, Int.negSucc 82379246, Int.ofNat 80093332,
    Int.negSucc 30503901, Int.negSucc 36315442, Int.ofNat 113321778, Int.negSucc 113833757, Int.ofNat 61631092, Int.ofNat 36170228, Int.negSucc 147530960, Int.ofNat 129697866,
    Int.negSucc 3676871, Int.negSucc 117721883, Int.ofNat 155659963, Int.negSucc 25779803, Int.negSucc 151176770, Int.ofNat 121933038, Int.ofNat 57926983, Int.negSucc 113771026,
    Int.ofNat 14688502, Int.ofNat 56525195, Int.negSucc 32950597, Int.negSucc 10675449, Int.ofNat 19319857, Int.negSucc 5254784, Int.negSucc 3967430, Int.ofNat 3655255,
    Int.negSucc 1106237, Int.negSucc 304596, Int.ofNat 525494, Int.negSucc 282944, Int.ofNat 62174, Int.ofNat 38979, Int.negSucc 40747, Int.ofNat 13201,
    Int.ofNat 3230, Int.negSucc 4748, Int.ofNat 1369, Int.ofNat 664, Int.negSucc 813, Int.ofNat 350, Int.negSucc 32, Int.negSucc 56,
    Int.ofNat 43, Int.negSucc 17, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 124147768086, Int.ofNat 240350614798, Int.negSucc 225742385690, Int.ofNat 223694690395, Int.negSucc 243389997945, Int.ofNat 269702503945, Int.negSucc 272003278257, Int.ofNat 231634474327,
    Int.negSucc 159583619278, Int.ofNat 85966341375, Int.negSucc 34528700983, Int.ofNat 9404457782, Int.negSucc 1245555356, Int.negSucc 178013336, Int.ofNat 165529912, Int.negSucc 86376983,
    Int.ofNat 26948736, Int.negSucc 12152624, Int.ofNat 30594383, Int.negSucc 67275763, Int.ofNat 46864089, Int.negSucc 9667811, Int.negSucc 19199575, Int.ofNat 53521348,
    Int.negSucc 65481678, Int.ofNat 68925410, Int.negSucc 27815905, Int.negSucc 40751038, Int.ofNat 81732060, Int.negSucc 92974976, Int.ofNat 34824481, Int.ofNat 65023336,
    Int.negSucc 108033314, Int.ofNat 71065191, Int.ofNat 29803531, Int.negSucc 120660343, Int.ofNat 75320176, Int.ofNat 61703192, Int.negSucc 97913015, Int.ofNat 9057494,
    Int.ofNat 55158131, Int.negSucc 32962626, Int.negSucc 10444710, Int.ofNat 20442165, Int.negSucc 6188348, Int.negSucc 4003848, Int.ofNat 4053588, Int.negSucc 1369587,
    Int.negSucc 241179, Int.ofNat 562057, Int.negSucc 341319, Int.ofNat 99985, Int.ofNat 33854, Int.negSucc 51031, Int.ofNat 20980, Int.ofNat 2260,
    Int.negSucc 6571, Int.ofNat 2543, Int.ofNat 627, Int.negSucc 1162, Int.ofNat 575, Int.negSucc 76, Int.negSucc 89, Int.ofNat 76,
    Int.negSucc 33, Int.ofNat 7, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 57316822186, Int.negSucc 111954163132, Int.ofNat 108082441964, Int.negSucc 110354047253, Int.ofNat 119461539555, Int.negSucc 125771522242, Int.ofNat 117197021496, Int.negSucc 90811869811,
    Int.ofNat 55978182413, Int.negSucc 26008025424, Int.ofNat 8106376795, Int.negSucc 974394529, Int.negSucc 515143461, Int.ofNat 359130931, Int.negSucc 147590883, Int.ofNat 59672386,
    Int.negSucc 25630906, Int.negSucc 1511416, Int.ofNat 9255674, Int.negSucc 15884021, Int.ofNat 35910899, Int.negSucc 43689555, Int.ofNat 44663668, Int.negSucc 21866949,
    Int.negSucc 7363011, Int.ofNat 34902195, Int.negSucc 61342469, Int.ofNat 53212838, Int.negSucc 18215207, Int.negSucc 30580564, Int.ofNat 74479114, Int.negSucc 64113375,
    Int.ofNat 3886446, Int.ofNat 57668778, Int.negSucc 81059046, Int.ofNat 28918525, Int.ofNat 61571382, Int.negSucc 74755726, Int.negSucc 281372, Int.ofNat 51088649,
    Int.negSucc 29413474, Int.negSucc 10675808, Int.ofNat 20443597, Int.negSucc 6524327, Int.negSucc 4010719, Int.ofNat 4310242, Int.negSucc 1563410, Int.negSucc 187110,
    Int.ofNat 584200, Int.negSucc 387196, Int.ofNat 137005, Int.ofNat 23801, Int.negSucc 59016, Int.ofNat 29997, Int.negSucc 335, Int.negSucc 8043,
    Int.ofNat 4161, Int.ofNat 195, Int.negSucc 1418, Int.ofNat 869, Int.negSucc 194, Int.negSucc 89, Int.ofNat 107, Int.negSucc 54,
    Int.ofNat 15, Int.negSucc 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 20941512879, Int.ofNat 41067004992, Int.negSucc 40041273830, Int.ofNat 41052930125, Int.negSucc 43649437622, Int.ofNat 44054008864, Int.negSucc 38646237411, Int.ofNat 27696559355,
    Int.negSucc 15327305839, Int.ofNat 5914339180, Int.negSucc 1065480950, Int.negSucc 396763083, Int.ofNat 397850221, Int.negSucc 162724144, Int.ofNat 34355004, Int.ofNat 8433497,
    Int.negSucc 24516757, Int.ofNat 33387610, Int.negSucc 27951282, Int.ofNat 22014257, Int.negSucc 8220100, Int.negSucc 5809961, Int.ofNat 22292480, Int.negSucc 37392829,
    Int.ofNat 37058085, Int.negSucc 26774448, Int.ofNat 1802304, Int.ofNat 29141186, Int.negSucc 46501562, Int.ofNat 44035493, Int.negSucc 13497374, Int.negSucc 32793215,
    Int.ofNat 55733685, Int.negSucc 39613500, Int.negSucc 6598676, Int.ofNat 54546012, Int.negSucc 48508555, Int.negSucc 10164123, Int.ofNat 44496384, Int.negSucc 23067570,
    Int.negSucc 11245039, Int.ofNat 19326113, Int.negSucc 6190725, Int.negSucc 4010161, Int.ofNat 4398438, Int.negSucc 1667251, Int.negSucc 149978, Int.ofNat 596753,
    Int.negSucc 420568, Int.ofNat 168534, Int.ofNat 12299, Int.negSucc 64550, Int.ofNat 38689, Int.negSucc 3818, Int.negSucc 8952, Int.ofNat 5832,
    Int.negSucc 485, Int.negSucc 1538, Int.ofNat 1157, Int.negSucc 350, Int.negSucc 62, Int.ofNat 129, Int.negSucc 75, Int.ofNat 25,
    Int.negSucc 2, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6267162078, Int.negSucc 12307180172, Int.ofNat 12012913848, Int.negSucc 12236221688, Int.ofNat 12716903111, Int.negSucc 12348584859, Int.ofNat 10261202757, Int.negSucc 6821895168,
    Int.ofNat 3340181522, Int.negSucc 966431377, Int.negSucc 70077263, Int.ofNat 248563670, Int.negSucc 138681678, Int.ofNat 37896348, Int.ofNat 3330828, Int.negSucc 8281225,
    Int.ofNat 5792171, Int.ofNat 3433939, Int.negSucc 12164721, Int.ofNat 20957616, Int.negSucc 26122900, Int.ofNat 24416680, Int.negSucc 18451570, Int.ofNat 4531552,
    Int.ofNat 11993009, Int.negSucc 26324022, Int.ofNat 33423258, Int.negSucc 25854805, Int.ofNat 5081650, Int.ofNat 19621804, Int.negSucc 38135641, Int.ofNat 34118320,
    Int.negSucc 5524858, Int.negSucc 25441855, Int.ofNat 40806237, Int.negSucc 23761489, Int.negSucc 17520341, Int.ofNat 35840396, Int.negSucc 15223874, Int.negSucc 11797617,
    Int.ofNat 17221311, Int.negSucc 5251628, Int.negSucc 4004957, Int.ofNat 4310581, Int.negSucc 1667357, Int.negSucc 136575, Int.ofNat 602005, Int.negSucc 440839,
    Int.ofNat 191723, Int.ofNat 1798, Int.negSucc 68165, Int.ofNat 46370, Int.negSucc 7542, Int.negSucc 9449, Int.ofNat 7427, Int.negSucc 1281,
    Int.negSucc 1565, Int.ofNat 1427, Int.negSucc 524, Int.negSucc 18, Int.ofNat 143, Int.negSucc 96, Int.ofNat 37, Int.negSucc 6,
    Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1561933595, Int.ofNat 3064732871, Int.negSucc 2980902145, Int.ofNat 2999034460, Int.negSucc 3041258434, Int.ofNat 2842917752, Int.negSucc 2237860178, Int.ofNat 1367473747,
    Int.negSucc 563932625, Int.ofNat 73059468, Int.ofNat 100410968, Int.negSucc 95545489, Int.ofNat 52081271, Int.negSucc 23742721, Int.ofNat 17101526, Int.negSucc 16845293,
    Int.ofNat 18474302, Int.negSucc 17829202, Int.ofNat 14473533, Int.negSucc 8806756, Int.negSucc 368027, Int.ofNat 9604007, Int.negSucc 18329144, Int.ofNat 22617388,
    Int.negSucc 20796088, Int.ofNat 11601732, Int.ofNat 2592666, Int.negSucc 18010718, Int.ofNat 26607833, Int.negSucc 23056881, Int.ofNat 8232549, Int.ofNat 14553310,
    Int.negSucc 28015283, Int.ofNat 23565188, Int.negSucc 4377505, Int.negSucc 20446786, Int.ofNat 25994235, Int.negSucc 7370113, Int.negSucc 11916701, Int.ofNat 14368813,
    Int.negSucc 3881197, Int.negSucc 3971003, Int.ofNat 4054741, Int.negSucc 1563725, Int.negSucc 149901, Int.ofNat 601993, Int.negSucc 447587, Int.ofNat 204023,
    Int.negSucc 5611, Int.negSucc 70206, Int.ofNat 52429, Int.negSucc 11014, Int.negSucc 9637, Int.ofNat 8869, Int.negSucc 2122, Int.negSucc 1523,
    Int.ofNat 1676, Int.negSucc 708, Int.ofNat 37, Int.ofNat 154, Int.negSucc 118, Int.ofNat 49, Int.negSucc 10, Int.negSucc 2,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 317052832, Int.negSucc 619722336, Int.ofNat 598696637, Int.negSucc 592395641, Int.ofNat 586267166, Int.negSucc 524661241, Int.ofNat 385533780, Int.negSucc 203062893,
    Int.ofNat 50764240, Int.ofNat 32365410, Int.negSucc 50260271, Int.ofNat 39486691, Int.negSucc 23926657, Int.ofNat 14743314, Int.negSucc 8962659, Int.ofNat 4207482,
    Int.ofNat 675595, Int.negSucc 6562273, Int.ofNat 11141896, Int.negSucc 15453614, Int.ofNat 16235614, Int.negSucc 14715603, Int.ofNat 8735941, Int.negSucc 494402,
    Int.negSucc 9113983, Int.ofNat 16750859, Int.negSucc 18965464, Int.ofNat 15042862, Int.negSucc 3212578, Int.negSucc 9518236, Int.ofNat 19535722, Int.negSucc 19670341,
    Int.ofNat 7428190, Int.ofNat 7507844, Int.negSucc 18738739, Int.ofNat 16155892, Int.negSucc 811337, Int.negSucc 11292329, Int.ofNat 11091609, Int.negSucc 2319766,
    Int.negSucc 3869401, Int.ofNat 3652102, Int.negSucc 1368463, Int.negSucc 187428, Int.ofNat 596826, Int.negSucc 440854, Int.ofNat 204026, Int.negSucc 8286,
    Int.negSucc 71076, Int.ofNat 56299, Int.negSucc 13712, Int.negSucc 9620, Int.ofNat 10051, Int.negSucc 2922, Int.negSucc 1429, Int.ofNat 1895,
    Int.negSucc 892, Int.ofNat 102, Int.ofNat 159, Int.negSucc 138, Int.ofNat 63, Int.negSucc 15, Int.negSucc 1, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p6 : List (List Int) := [
  [
    Int.negSucc 48412949, Int.ofNat 94941165, Int.negSucc 89895678, Int.ofNat 88664694, Int.negSucc 85346903, Int.ofNat 73697108, Int.negSucc 48316452, Int.ofNat 19176206,
    Int.ofNat 3158525, Int.negSucc 11388480, Int.ofNat 9163460, Int.negSucc 2850256, Int.negSucc 3381769, Int.ofNat 7218815, Int.negSucc 10563860, Int.ofNat 11591879,
    Int.negSucc 12713968, Int.ofNat 10945717, Int.negSucc 8778309, Int.ofNat 3879457, Int.ofNat 1361110, Int.negSucc 7220766, Int.ofNat 12060502, Int.negSucc 13843765,
    Int.ofNat 12974297, Int.negSucc 6925978, Int.negSucc 495616, Int.ofNat 9414763, Int.negSucc 14620026, Int.ofNat 13810488, Int.negSucc 7673192, Int.negSucc 3802800,
    Int.ofNat 11903001, Int.negSucc 13702973, Int.ofNat 7577164, Int.ofNat 3627058, Int.negSucc 9840887, Int.ofNat 7749872, Int.negSucc 819043, Int.negSucc 3661137,
    Int.ofNat 3135735, Int.negSucc 1104073, Int.negSucc 241868, Int.ofNat 584385, Int.negSucc 420610, Int.ofNat 191731, Int.negSucc 5613, Int.negSucc 71076,
    Int.ofNat 57627, Int.negSucc 15186, Int.negSucc 9534, Int.ofNat 10886, Int.negSucc 3584, Int.negSucc 1313, Int.ofNat 2072, Int.negSucc 1064,
    Int.ofNat 171, Int.ofNat 159, Int.negSucc 158, Int.ofNat 77, Int.negSucc 21, Int.negSucc 0, Int.ofNat 4, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9208235, Int.negSucc 18273314, Int.ofNat 17571043, Int.negSucc 17805199, Int.ofNat 17473189, Int.negSucc 16394731, Int.ofNat 12876377, Int.negSucc 9801669,
    Int.ofNat 7020860, Int.negSucc 7265662, Int.ofNat 7322726, Int.negSucc 8679650, Int.ofNat 7766041, Int.negSucc 7310064, Int.ofNat 4587476, Int.negSucc 2352863,
    Int.negSucc 1337079, Int.ofNat 4575051, Int.negSucc 7695023, Int.ofNat 10146370, Int.negSucc 10401768, Int.ofNat 9745787, Int.negSucc 5715357, Int.ofNat 1410996,
    Int.ofNat 4721534, Int.negSucc 9109250, Int.ofNat 11201338, Int.negSucc 10066992, Int.ofNat 4322497, Int.ofNat 1980235, Int.negSucc 8645527, Int.ofNat 10640919,
    Int.negSucc 7422043, Int.ofNat 1215568, Int.ofNat 5727234, Int.negSucc 7731761, Int.ofNat 4685749, Int.ofNat 411671, Int.negSucc 3322297, Int.ofNat 2547656,
    Int.negSucc 800922, Int.negSucc 302166, Int.ofNat 561201, Int.negSucc 386955, Int.ofNat 168478, Int.ofNat 1809, Int.negSucc 70208, Int.ofNat 56299,
    Int.negSucc 15186, Int.negSucc 9491, Int.ofNat 11317, Int.negSucc 4020, Int.negSucc 1209, Int.ofNat 2200, Int.negSucc 1208, Int.ofNat 236,
    Int.ofNat 156, Int.negSucc 175, Int.ofNat 91, Int.negSucc 27, Int.ofNat 1, Int.ofNat 4, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3836808, Int.ofNat 6868074, Int.negSucc 7381433, Int.ofNat 6426815, Int.negSucc 6772221, Int.ofNat 5368750, Int.negSucc 4988799, Int.ofNat 3020331,
    Int.negSucc 2342605, Int.ofNat 478310, Int.ofNat 378031, Int.negSucc 2305075, Int.ofNat 3707051, Int.negSucc 5508879, Int.ofNat 7019571, Int.negSucc 7814237,
    Int.ofNat 8509834, Int.negSucc 7381006, Int.ofNat 6381783, Int.negSucc 3092953, Int.ofNat 374171, Int.ofNat 3720093, Int.negSucc 6505454, Int.ofNat 8396218,
    Int.negSucc 8503630, Int.ofNat 5775495, Int.negSucc 2297791, Int.negSucc 3070198, Int.ofNat 6464792, Int.negSucc 8102650, Int.ofNat 6472969, Int.negSucc 1869788,
    Int.negSucc 2530180, Int.ofNat 5821415, Int.negSucc 5317996, Int.ofNat 2168881, Int.ofNat 1243096, Int.negSucc 2855405, Int.ofNat 1935234, Int.negSucc 493258,
    Int.negSucc 355298, Int.ofNat 523831, Int.negSucc 340788, Int.ofNat 136862, Int.ofNat 12332, Int.negSucc 68171, Int.ofNat 52430, Int.negSucc 13712,
    Int.negSucc 9534, Int.ofNat 11317, Int.negSucc 4173, Int.negSucc 1149, Int.ofNat 2277, Int.negSucc 1312, Int.ofNat 290, Int.ofNat 151,
    Int.negSucc 188, Int.ofNat 103, Int.negSucc 33, Int.ofNat 2, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1749182, Int.ofNat 3295015, Int.negSucc 3705597, Int.ofNat 3727580, Int.negSucc 4258741, Int.ofNat 4542191, Int.negSucc 5133934, Int.ofNat 5630530,
    Int.negSucc 6024899, Int.ofNat 6513574, Int.negSucc 6416597, Int.ofNat 6676540, Int.negSucc 5818047, Int.ofNat 5536106, Int.negSucc 3705400, Int.ofNat 2637264,
    Int.negSucc 21237, Int.negSucc 1655154, Int.ofNat 4179835, Int.negSucc 5631807, Int.ofNat 6606831, Int.negSucc 6610364, Int.ofNat 4907874, Int.negSucc 2923571,
    Int.negSucc 725794, Int.ofNat 3299138, Int.negSucc 5792545, Int.ofNat 6152315, Int.negSucc 4654339, Int.ofNat 1989237, Int.ofNat 1742635, Int.negSucc 3882005,
    Int.ofNat 4591975, Int.negSucc 3009061, Int.ofNat 353798, Int.ofNat 1640769, Int.negSucc 2292954, Int.ofNat 1346844, Int.negSucc 214282, Int.negSucc 388941,
    Int.ofNat 470434, Int.negSucc 284472, Int.ofNat 100525, Int.ofNat 23649, Int.negSucc 64515, Int.ofNat 46363, Int.negSucc 11013, Int.negSucc 9620,
    Int.ofNat 10886, Int.negSucc 4020, Int.negSucc 1149, Int.ofNat 2303, Int.negSucc 1366, Int.ofNat 325, Int.ofNat 147, Int.negSucc 198,
    Int.ofNat 113, Int.negSucc 38, Int.ofNat 4, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2593473, Int.negSucc 4776959, Int.ofNat 5098661, Int.negSucc 4563359, Int.ofNat 4786489, Int.negSucc 4060400, Int.ofNat 4139092, Int.negSucc 3139756,
    Int.ofNat 2983958, Int.negSucc 1651244, Int.ofNat 1187237, Int.ofNat 420651, Int.negSucc 1173282, Int.ofNat 2800902, Int.negSucc 3644817, Int.ofNat 4788655,
    Int.negSucc 5301594, Int.ofNat 5320047, Int.negSucc 4998792, Int.ofNat 3508489, Int.negSucc 2182360, Int.negSucc 357361, Int.ofNat 2046451, Int.negSucc 4092265,
    Int.ofNat 4770932, Int.negSucc 4583727, Int.ofNat 3352937, Int.negSucc 942219, Int.negSucc 1093742, Int.ofNat 3139326, Int.negSucc 3512503, Int.ofNat 2817440,
    Int.negSucc 1150083, Int.negSucc 729796, Int.ofNat 1651341, Int.negSucc 1689514, Int.ofNat 825434, Int.ofNat 9240, Int.negSucc 394555, Int.ofNat 402076,
    Int.negSucc 222114, Int.ofNat 63697, Int.ofNat 33359, Int.negSucc 58883, Int.ofNat 38658, Int.negSucc 7536, Int.negSucc 9638, Int.ofNat 10052,
    Int.negSucc 3584, Int.negSucc 1209, Int.ofNat 2277, Int.negSucc 1366, Int.ofNat 337, Int.ofNat 144, Int.negSucc 205, Int.ofNat 120,
    Int.negSucc 43, Int.ofNat 5, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 845049, Int.negSucc 1354646, Int.ofNat 1839842, Int.negSucc 1669400, Int.ofNat 2273037, Int.negSucc 2267796, Int.ofNat 2927434, Int.negSucc 3062867,
    Int.ofNat 3666356, Int.negSucc 3873401, Int.ofNat 4240958, Int.negSucc 4386472, Int.ofNat 4285135, Int.negSucc 4185146, Int.ofNat 3409051, Int.negSucc 2904209,
    Int.ofNat 1437123, Int.negSucc 542578, Int.negSucc 1247700, Int.ofNat 2191226, Int.negSucc 3507965, Int.ofNat 3878013, Int.negSucc 3854100, Int.ofNat 3180267,
    Int.negSucc 1662609, Int.ofNat 283355, Int.ofNat 1589548, Int.negSucc 2438916, Int.ofNat 2951025, Int.negSucc 2338709, Int.ofNat 1162691, Int.ofNat 91665,
    Int.negSucc 1194270, Int.ofNat 1403014, Int.negSucc 1121454, Int.ofNat 408998, Int.ofNat 159404, Int.negSucc 369161, Int.ofNat 323041, Int.negSucc 159178,
    Int.ofNat 30514, Int.ofNat 39537, Int.negSucc 51241, Int.ofNat 30058, Int.negSucc 3832, Int.negSucc 9446, Int.ofNat 8868, Int.negSucc 2922,
    Int.negSucc 1313, Int.ofNat 2200, Int.negSucc 1312, Int.ofNat 325, Int.ofNat 144, Int.negSucc 207, Int.ofNat 124, Int.negSucc 45,
    Int.ofNat 6, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1706702, Int.ofNat 3354362, Int.negSucc 3403031, Int.ofNat 3302477, Int.negSucc 3344356, Int.ofNat 3145698, Int.negSucc 3156866, Int.ofNat 2785669,
    Int.negSucc 2719694, Int.ofNat 2103599, Int.negSucc 1907270, Int.ofNat 1015958, Int.negSucc 663828, Int.negSucc 430598, Int.ofNat 885010, Int.negSucc 1951953,
    Int.ofNat 2335744, Int.negSucc 2994762, Int.ofNat 3045637, Int.negSucc 2917970, Int.ofNat 2444175, Int.negSucc 1457534, Int.ofNat 588409, Int.ofNat 753160,
    Int.negSucc 1463268, Int.ofNat 2232173, Int.negSucc 2162530, Int.ofNat 1778485, Int.negSucc 961938, Int.negSucc 46461, Int.ofNat 723125, Int.negSucc 1175884,
    Int.ofNat 1006395, Int.negSucc 618732, Int.ofNat 106131, Int.ofNat 240937, Int.negSucc 318000, Int.ofNat 241324, Int.negSucc 101529, Int.ofNat 4315,
    Int.ofNat 41174, Int.negSucc 41999, Int.ofNat 21397, Int.negSucc 449, Int.negSucc 8926, Int.ofNat 7422, Int.negSucc 2121, Int.negSucc 1429,
    Int.ofNat 2072, Int.negSucc 1208, Int.ofNat 290, Int.ofNat 147, Int.negSucc 205, Int.ofNat 124, Int.negSucc 46, Int.ofNat 7,
    Int.ofNat 4, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 179732, Int.ofNat 194601, Int.negSucc 443075, Int.ofNat 365034, Int.negSucc 690122, Int.ofNat 699291, Int.negSucc 1082995, Int.ofNat 1171387,
    Int.negSucc 1572642, Int.ofNat 1713036, Int.negSucc 2055426, Int.ofNat 2189829, Int.negSucc 2359247, Int.ofNat 2397327, Int.negSucc 2266021, Int.ofNat 2109848,
    Int.negSucc 1601470, Int.ofNat 1207655, Int.negSucc 393913, Int.negSucc 145562, Int.ofNat 978659, Int.negSucc 1408533, Int.ofNat 1836075, Int.negSucc 1860446,
    Int.ofNat 1600486, Int.negSucc 1155733, Int.ofNat 400440, Int.ofNat 161609, Int.negSucc 773201, Int.ofNat 940868, Int.negSucc 924066, Int.ofNat 619269,
    Int.negSucc 218197, Int.negSucc 80254, Int.ofNat 275600, Int.negSucc 251285, Int.ofNat 168725, Int.negSucc 53864, Int.negSucc 12703, Int.ofNat 38411,
    Int.negSucc 31947, Int.ofNat 13489, Int.ofNat 2181, Int.negSucc 8023, Int.ofNat 5828, Int.negSucc 1280, Int.negSucc 1523, Int.ofNat 1895,
    Int.negSucc 1064, Int.ofNat 236, Int.ofNat 151, Int.negSucc 198, Int.ofNat 120, Int.negSucc 45, Int.ofNat 7, Int.ofNat 4,
    Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p7 : List (List Int) := [
  [
    Int.ofNat 654651, Int.negSucc 1318731, Int.ofNat 1337273, Int.negSucc 1359467, Int.ofNat 1410814, Int.negSucc 1420175, Int.ofNat 1497327, Int.negSucc 1457683,
    Int.ofNat 1539602, Int.negSucc 1407152, Int.ofNat 1458901, Int.negSucc 1193012, Int.ofNat 1173393, Int.negSucc 759155, Int.ofNat 640517, Int.negSucc 120442,
    Int.negSucc 81638, Int.ofNat 583934, Int.negSucc 789034, Int.ofNat 1087198, Int.negSucc 1169954, Int.ofNat 1106407, Int.negSucc 980724, Int.ofNat 568688,
    Int.negSucc 295573, Int.negSucc 208284, Int.ofNat 413423, Int.negSucc 657078, Int.ofNat 610693, Int.negSucc 474187, Int.ofNat 254046, Int.ofNat 8314,
    Int.negSucc 135019, Int.ofNat 220460, Int.negSucc 161765, Int.ofNat 95861, Int.negSucc 15969, Int.negSucc 22227, Int.ofNat 32480, Int.negSucc 22190,
    Int.ofNat 6990, Int.ofNat 3812, Int.negSucc 6772, Int.ofNat 4217, Int.negSucc 498, Int.negSucc 1562, Int.ofNat 1676, Int.negSucc 892,
    Int.ofNat 171, Int.ofNat 156, Int.negSucc 188, Int.ofNat 113, Int.negSucc 43, Int.ofNat 6, Int.ofNat 4, Int.negSucc 5,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 116884, Int.ofNat 270588, Int.negSucc 217296, Int.ofNat 233884, Int.negSucc 166392, Int.ofNat 157349, Int.negSucc 77851, Int.ofNat 37534,
    Int.ofNat 49355, Int.negSucc 123457, Int.ofNat 207466, Int.negSucc 309469, Int.ofNat 371937, Int.negSucc 482075, Int.ofNat 496562, Int.negSucc 579850,
    Int.ofNat 520150, Int.negSucc 535605, Int.ofNat 393519, Int.negSucc 317515, Int.ofNat 124653, Int.ofNat 20204, Int.negSucc 185890, Int.ofNat 323007,
    Int.negSucc 370972, Int.ofNat 412093, Int.negSucc 312273, Int.ofNat 237314, Int.negSucc 71599, Int.negSucc 35527, Int.ofNat 129490, Int.negSucc 164041,
    Int.ofNat 135389, Int.negSucc 95433, Int.ofNat 27928, Int.ofNat 5701, Int.negSucc 28063, Int.ofNat 24210, Int.negSucc 14063, Int.ofNat 2192,
    Int.ofNat 4400, Int.negSucc 5290, Int.ofNat 2719, Int.ofNat 147, Int.negSucc 1527, Int.ofNat 1425, Int.negSucc 707, Int.ofNat 102,
    Int.ofNat 159, Int.negSucc 175, Int.ofNat 103, Int.negSucc 38, Int.ofNat 5, Int.ofNat 4, Int.negSucc 5, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 74314, Int.ofNat 140595, Int.negSucc 164530, Int.ofNat 169693, Int.negSucc 210830, Int.ofNat 225056, Int.negSucc 282279, Int.ofNat 299164,
    Int.negSucc 367037, Int.ofNat 376834, Int.negSucc 443550, Int.ofNat 433032, Int.negSucc 479943, Int.ofNat 434941, Int.negSucc 440273, Int.ofNat 352499,
    Int.negSucc 301313, Int.ofNat 178770, Int.negSucc 77314, Int.negSucc 47628, Int.ofNat 162532, Int.negSucc 238899, Int.ofNat 310405, Int.negSucc 296988,
    Int.ofNat 285203, Int.negSucc 190187, Int.ofNat 112836, Int.negSucc 5025, Int.negSucc 66937, Int.ofNat 109672, Int.negSucc 119765, Int.ofNat 88087,
    Int.negSucc 54552, Int.ofNat 10725, Int.ofNat 10262, Int.negSucc 20373, Int.ofNat 15295, Int.negSucc 6871, Int.negSucc 775, Int.ofNat 4180,
    Int.negSucc 3747, Int.ofNat 1447, Int.ofNat 607, Int.negSucc 1413, Int.ofNat 1156, Int.negSucc 524, Int.ofNat 37, Int.ofNat 159,
    Int.negSucc 158, Int.ofNat 91, Int.negSucc 33, Int.ofNat 4, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 46982, Int.negSucc 97187, Int.ofNat 99987, Int.negSucc 106991, Int.ofNat 117232, Int.negSucc 124889, Int.ofNat 142849, Int.negSucc 146888,
    Int.ofNat 171031, Int.negSucc 165950, Int.ofNat 192184, Int.negSucc 171907, Int.ofNat 193446, Int.negSucc 153396, Int.ofNat 162216, Int.negSucc 103017,
    Int.ofNat 93567, Int.negSucc 25166, Int.negSucc 604, Int.ofNat 57910, Int.negSucc 87896, Int.ofNat 110280, Int.negSucc 127054, Int.ofNat 102883,
    Int.negSucc 96829, Int.ofNat 41727, Int.negSucc 22357, Int.negSucc 25173, Int.ofNat 36055, Int.negSucc 45915, Int.ofNat 38843, Int.negSucc 19241,
    Int.ofNat 8747, Int.ofNat 7791, Int.negSucc 6609, Int.ofNat 7096, Int.negSucc 615, Int.negSucc 2173, Int.ofNat 3526, Int.negSucc 2305,
    Int.ofNat 480, Int.ofNat 866, Int.negSucc 1231, Int.ofNat 888, Int.negSucc 355, Int.negSucc 17, Int.ofNat 153, Int.negSucc 138,
    Int.ofNat 77, Int.negSucc 27, Int.ofNat 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10810, Int.ofNat 24024, Int.negSucc 22787, Int.ofNat 25541, Int.negSucc 26092, Int.ofNat 28164, Int.negSucc 30885, Int.ofNat 30990,
    Int.negSucc 35898, Int.ofNat 32565, Int.negSucc 39134, Int.ofNat 31004, Int.negSucc 38073, Int.ofNat 24551, Int.negSucc 30505, Int.ofNat 12697,
    Int.negSucc 16063, Int.negSucc 2452, Int.ofNat 2140, Int.negSucc 15659, Int.ofNat 17364, Int.negSucc 20451, Int.ofNat 22314, Int.negSucc 13850,
    Int.ofNat 14996, Int.negSucc 824, Int.ofNat 2401, Int.ofNat 7704, Int.negSucc 4454, Int.ofNat 5280, Int.negSucc 2229, Int.negSucc 1825,
    Int.ofNat 1098, Int.negSucc 2847, Int.negSucc 852, Int.ofNat 1447, Int.negSucc 3153, Int.ofNat 2351, Int.negSucc 1211, Int.negSucc 187,
    Int.ofNat 939, Int.negSucc 1004, Int.ofNat 638, Int.negSucc 210, Int.negSucc 58, Int.ofNat 143, Int.negSucc 117, Int.ofNat 63,
    Int.negSucc 21, Int.ofNat 1, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1072, Int.ofNat 1365, Int.negSucc 2056, Int.ofNat 1361, Int.negSucc 1780, Int.ofNat 1339, Int.negSucc 1292, Int.ofNat 1272,
    Int.negSucc 567, Int.ofNat 1112, Int.ofNat 393, Int.ofNat 794, Int.ofNat 1531, Int.ofNat 250, Int.ofNat 2694, Int.negSucc 556,
    Int.ofNat 3625, Int.negSucc 1554, Int.ofNat 3979, Int.negSucc 2458, Int.ofNat 3405, Int.negSucc 2734, Int.ofNat 1709, Int.negSucc 1805,
    Int.negSucc 868, Int.ofNat 383, Int.negSucc 3371, Int.ofNat 2739, Int.negSucc 4241, Int.ofNat 3306, Int.negSucc 2420, Int.ofNat 1149,
    Int.ofNat 976, Int.negSucc 1759, Int.ofNat 2813, Int.negSucc 2220, Int.ofNat 1509, Int.negSucc 293, Int.negSucc 519, Int.ofNat 880,
    Int.negSucc 760, Int.ofNat 420, Int.negSucc 97, Int.negSucc 84, Int.ofNat 127, Int.negSucc 96, Int.ofNat 49, Int.negSucc 15,
    Int.negSucc 0, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1350, Int.negSucc 2512, Int.ofNat 2605, Int.negSucc 2333, Int.ofNat 2297, Int.negSucc 1942, Int.ofNat 1729, Int.negSucc 1284,
    Int.ofNat 844, Int.negSucc 314, Int.negSucc 374, Int.ofNat 946, Int.negSucc 1836, Int.ofNat 2343, Int.negSucc 3268, Int.ofNat 3526,
    Int.negSucc 4193, Int.ofNat 3979, Int.negSucc 4038, Int.ofNat 3210, Int.negSucc 2455, Int.ofNat 1137, Int.ofNat 240, Int.negSucc 1538,
    Int.ofNat 2844, Int.negSucc 3376, Int.ofNat 3747, Int.negSucc 3069, Int.ofNat 2206, Int.negSucc 752, Int.negSucc 579, Int.ofNat 1622,
    Int.negSucc 2179, Int.ofNat 1994, Int.negSucc 1431, Int.ofNat 536, Int.ofNat 195, Int.negSucc 656, Int.ofNat 722, Int.negSucc 530,
    Int.ofNat 244, Int.negSucc 17, Int.negSucc 94, Int.ofNat 109, Int.negSucc 76, Int.ofNat 37, Int.negSucc 10, Int.negSucc 1,
    Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 323, Int.negSucc 680, Int.ofNat 766, Int.negSucc 921, Int.ofNat 1120, Int.negSucc 1390, Int.ofNat 1684, Int.negSucc 2044,
    Int.ofNat 2391, Int.negSucc 2782, Int.ofNat 3102, Int.negSucc 3420, Int.ofNat 3585, Int.negSucc 3679, Int.ofNat 3540, Int.negSucc 3257,
    Int.ofNat 2700, Int.negSucc 1973, Int.ofNat 1033, Int.ofNat 1, Int.negSucc 1051, Int.ofNat 2003, Int.negSucc 2684, Int.ofNat 3040,
    Int.negSucc 2928, Int.ofNat 2418, Int.negSucc 1531, Int.ofNat 476, Int.ofNat 556, Int.negSucc 1350, Int.ofNat 1734, Int.negSucc 1681,
    Int.ofNat 1243, Int.negSucc 613, Int.negSucc 7, Int.ofNat 439, Int.negSucc 604, Int.ofNat 533, Int.negSucc 330, Int.ofNat 115,
    Int.ofNat 33, Int.negSucc 93, Int.ofNat 88, Int.negSucc 57, Int.ofNat 26, Int.negSucc 6, Int.negSucc 1, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p8 : List (List Int) := [
  [
    Int.negSucc 792, Int.ofNat 1579, Int.negSucc 1632, Int.ofNat 1669, Int.negSucc 1761, Int.ofNat 1824, Int.negSucc 1933, Int.ofNat 1991,
    Int.negSucc 2078, Int.ofNat 2082, Int.negSucc 2088, Int.ofNat 1976, Int.negSucc 1836, Int.ofNat 1554, Int.negSucc 1221, Int.ofNat 756,
    Int.negSucc 251, Int.negSucc 316, Int.ofNat 862, Int.negSucc 1342, Int.ofNat 1696, Int.negSucc 1841, Int.ofNat 1780, Int.negSucc 1451,
    Int.ofNat 952, Int.negSucc 302, Int.negSucc 329, Int.ofNat 861, Int.negSucc 1161, Int.ofNat 1187, Int.negSucc 958, Int.ofNat 549,
    Int.negSucc 107, Int.negSucc 258, Int.ofNat 448, Int.negSucc 462, Int.ofNat 342, Int.negSucc 174, Int.ofNat 28, Int.ofNat 58,
    Int.negSucc 83, Int.ofNat 68, Int.negSucc 41, Int.ofNat 17, Int.negSucc 3, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 376, Int.negSucc 742, Int.ofNat 734, Int.negSucc 701, Int.ofNat 676, Int.negSucc 611, Int.ofNat 562, Int.negSucc 455,
    Int.ofNat 375, Int.negSucc 217, Int.ofNat 103, Int.ofNat 103, Int.negSucc 243, Int.ofNat 475, Int.negSucc 613, Int.ofNat 817,
    Int.negSucc 900, Int.ofNat 998, Int.negSucc 966, Int.ofNat 886, Int.negSucc 703, Int.ofNat 437, Int.negSucc 144, Int.negSucc 205,
    Int.ofNat 470, Int.negSucc 711, Int.ofNat 780, Int.negSucc 756, Int.ofNat 577, Int.negSucc 326, Int.ofNat 50, Int.ofNat 193,
    Int.negSucc 330, Int.ofNat 370, Int.negSucc 301, Int.ofNat 188, Int.negSucc 65, Int.negSucc 21, Int.ofNat 64, Int.negSucc 68,
    Int.ofNat 50, Int.negSucc 27, Int.ofNat 10, Int.negSucc 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 35, Int.negSucc 76, Int.ofNat 103, Int.negSucc 143, Int.ofNat 200, Int.negSucc 274, Int.ofNat 357, Int.negSucc 460,
    Int.ofNat 558, Int.negSucc 677, Int.ofNat 768, Int.negSucc 877, Int.ofNat 929, Int.negSucc 988, Int.ofNat 962, Int.negSucc 928,
    Int.ofNat 794, Int.negSucc 641, Int.ofNat 405, Int.negSucc 158, Int.negSucc 115, Int.ofNat 368, Int.negSucc 564, Int.ofNat 698,
    Int.negSucc 710, Int.ofNat 647, Int.negSucc 471, Int.ofNat 263, Int.negSucc 30, Int.negSucc 158, Int.ofNat 277, Int.negSucc 316,
    Int.ofNat 272, Int.negSucc 189, Int.ofNat 87, Int.negSucc 7, Int.negSucc 42, Int.ofNat 58, Int.negSucc 51, Int.ofNat 34,
    Int.negSucc 17, Int.ofNat 5, Int.ofNat 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 151, Int.ofNat 304, Int.negSucc 322, Int.ofNat 342, Int.negSucc 378, Int.ofNat 414, Int.negSucc 461, Int.ofNat 505,
    Int.negSucc 554, Int.ofNat 593, Int.negSucc 627, Int.ofNat 640, Int.negSucc 637, Int.ofNat 603, Int.negSucc 542, Int.ofNat 446,
    Int.negSucc 320, Int.ofNat 169, Int.negSucc 2, Int.negSucc 161, Int.ofNat 309, Int.negSucc 416, Int.ofNat 472, Int.negSucc 462,
    Int.ofNat 391, Int.negSucc 268, Int.ofNat 118, Int.ofNat 29, Int.negSucc 145, Int.ofNat 210, Int.negSucc 217, Int.ofNat 175,
    Int.negSucc 108, Int.ofNat 38, Int.ofNat 13, Int.negSucc 40, Int.ofNat 45, Int.negSucc 35, Int.ofNat 22, Int.negSucc 10,
    Int.ofNat 2, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 99, Int.negSucc 197, Int.ofNat 202, Int.negSucc 206, Int.ofNat 214, Int.negSucc 219, Int.ofNat 229, Int.negSucc 231,
    Int.ofNat 238, Int.negSucc 231, Int.ofNat 230, Int.negSucc 208, Int.ofNat 192, Int.negSucc 150, Int.ofNat 114, Int.negSucc 54,
    Int.ofNat 3, Int.ofNat 61, Int.negSucc 113, Int.ofNat 161, Int.negSucc 189, Int.ofNat 195, Int.negSucc 181, Int.ofNat 136,
    Int.negSucc 84, Int.ofNat 13, Int.ofNat 43, Int.negSucc 92, Int.ofNat 111, Int.negSucc 107, Int.ofNat 82, Int.negSucc 43,
    Int.ofNat 8, Int.ofNat 19, Int.negSucc 30, Int.ofNat 30, Int.negSucc 22, Int.ofNat 12, Int.negSucc 4, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 30, Int.ofNat 59, Int.negSucc 57, Int.ofNat 54, Int.negSucc 50, Int.ofNat 42, Int.negSucc 36, Int.ofNat 24,
    Int.negSucc 14, Int.negSucc 2, Int.ofNat 13, Int.negSucc 34, Int.ofNat 45, Int.negSucc 67, Int.ofNat 76, Int.negSucc 93,
    Int.ofNat 94, Int.negSucc 99, Int.ofNat 88, Int.negSucc 76, Int.ofNat 54, Int.negSucc 27, Int.ofNat 0, Int.ofNat 30,
    Int.negSucc 49, Int.ofNat 67, Int.negSucc 67, Int.ofNat 62, Int.negSucc 44, Int.ofNat 24, Int.negSucc 3, Int.negSucc 13,
    Int.ofNat 21, Int.negSucc 24, Int.ofNat 19, Int.negSucc 13, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3, Int.ofNat 7, Int.negSucc 10, Int.ofNat 14, Int.negSucc 20, Int.ofNat 28, Int.negSucc 37, Int.ofNat 47,
    Int.negSucc 58, Int.ofNat 70, Int.negSucc 80, Int.ofNat 91, Int.negSucc 96, Int.ofNat 102, Int.negSucc 99, Int.ofNat 96,
    Int.negSucc 82, Int.ofNat 67, Int.negSucc 43, Int.ofNat 19, Int.ofNat 7, Int.negSucc 32, Int.ofNat 51, Int.negSucc 64,
    Int.ofNat 65, Int.negSucc 60, Int.ofNat 44, Int.negSucc 27, Int.ofNat 7, Int.ofNat 7, Int.negSucc 17, Int.ofNat 21,
    Int.negSucc 19, Int.ofNat 14, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10, Int.negSucc 20, Int.ofNat 22, Int.negSucc 25, Int.ofNat 29, Int.negSucc 34, Int.ofNat 40, Int.negSucc 46,
    Int.ofNat 52, Int.negSucc 58, Int.ofNat 64, Int.negSucc 68, Int.ofNat 70, Int.negSucc 69, Int.ofNat 65, Int.negSucc 58,
    Int.ofNat 47, Int.negSucc 32, Int.ofNat 15, Int.ofNat 1, Int.negSucc 18, Int.ofNat 33, Int.negSucc 42, Int.ofNat 45,
    Int.negSucc 42, Int.ofNat 34, Int.negSucc 21, Int.ofNat 8, Int.ofNat 3, Int.negSucc 11, Int.ofNat 15, Int.negSucc 14,
    Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p9 : List (List Int) := [
  [
    Int.negSucc 7, Int.ofNat 14, Int.negSucc 15, Int.ofNat 16, Int.negSucc 18, Int.ofNat 21, Int.negSucc 23, Int.ofNat 26,
    Int.negSucc 29, Int.ofNat 32, Int.negSucc 34, Int.ofNat 35, Int.negSucc 36, Int.ofNat 34, Int.negSucc 32, Int.ofNat 27,
    Int.negSucc 21, Int.ofNat 12, Int.negSucc 4, Int.negSucc 4, Int.ofNat 13, Int.negSucc 19, Int.ofNat 23, Int.negSucc 23,
    Int.ofNat 20, Int.negSucc 15, Int.ofNat 8, Int.negSucc 1, Int.negSucc 3, Int.ofNat 7, Int.negSucc 8, Int.ofNat 6,
    Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3, Int.negSucc 7, Int.ofNat 7, Int.negSucc 8, Int.ofNat 8, Int.negSucc 9, Int.ofNat 10, Int.negSucc 11,
    Int.ofNat 13, Int.negSucc 14, Int.ofNat 15, Int.negSucc 15, Int.ofNat 15, Int.negSucc 14, Int.ofNat 13, Int.negSucc 10,
    Int.ofNat 8, Int.negSucc 4, Int.ofNat 0, Int.ofNat 3, Int.negSucc 6, Int.ofNat 8, Int.negSucc 9, Int.ofNat 9,
    Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 4, Int.ofNat 4,
    Int.negSucc 4, Int.ofNat 5, Int.negSucc 5, Int.ofNat 5, Int.negSucc 5, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_bxc2_M : List (List Int) := st_LL_bxc2_p0 ++ st_LL_bxc2_p1 ++ st_LL_bxc2_p2 ++ st_LL_bxc2_p3 ++ st_LL_bxc2_p4 ++ st_LL_bxc2_p5 ++ st_LL_bxc2_p6 ++ st_LL_bxc2_p7 ++ st_LL_bxc2_p8 ++ st_LL_bxc2_p9
def st_LL_bxc2 : List (List Int) × Nat := (st_LL_bxc2_M, 62412795476)
private def bx_LL_2_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 31956313049701075605, Int.ofNat 55712009008115218515, Int.negSucc 35219112520486221291, Int.ofNat 13926573402480673734, Int.negSucc 5449045555286695941, Int.ofNat 15324602161554021978, Int.negSucc 35084938663582696895, Int.ofNat 49026754957676763608,
    Int.negSucc 47746447378621317333, Int.ofNat 34313698889416165382, Int.negSucc 18444091661907273249, Int.ofNat 7291083507581944301, Int.negSucc 2017601661979080555, Int.ofNat 353096118546292918, Int.negSucc 20256567513139206, Int.negSucc 28971302777206065,
    Int.ofNat 27401442496919838, Int.negSucc 324457679024652, Int.negSucc 17036558686995908, Int.ofNat 7468180631935478, Int.ofNat 6486982072648535, Int.negSucc 5337818337448084, Int.negSucc 1938699329747195, Int.ofNat 2528692160860040,
    Int.ofNat 601205036961547, Int.negSucc 960315563853727, Int.negSucc 264385177687457, Int.ofNat 297838756588516, Int.ofNat 146442473141963, Int.negSucc 61112998264204, Int.negSucc 74097629644305, Int.negSucc 7259305716793,
    Int.ofNat 26978207562721, Int.ofNat 16335227927504, Int.negSucc 3039626778585, Int.negSucc 9583528640703, Int.negSucc 4521196109375, Int.ofNat 2752302269069, Int.ofNat 4317529953520, Int.ofNat 615377791323,
    Int.negSucc 2230338810126, Int.negSucc 1434674208874, Int.ofNat 651342464468, Int.ofNat 1202232143630, Int.ofNat 92923121306, Int.negSucc 793850746373, Int.negSucc 314811795139, Int.ofNat 509830011830,
    Int.ofNat 301031260131, Int.negSucc 363070075000, Int.negSucc 203143323251, Int.ofNat 292712932365, Int.ofNat 75498553830, Int.negSucc 228401175936, Int.ofNat 50744338738, Int.ofNat 113373468543,
    Int.negSucc 103117018621, Int.ofNat 12004811170, Int.ofNat 49629625689, Int.negSucc 42900853198, Int.ofNat 11100281427, Int.ofNat 4806552707, Int.negSucc 10238204086, Int.ofNat 6403713769,
    Int.negSucc 2026455591, Int.ofNat 603076395, Int.ofNat 497895466, Int.negSucc 200242427, Int.ofNat 213499081, Int.negSucc 56267288, Int.ofNat 32715719, Int.negSucc 6576656,
    Int.ofNat 2876619, Int.negSucc 461849, Int.ofNat 166576, Int.negSucc 23966, Int.ofNat 7135, Int.negSucc 1305, Int.ofNat 272, Int.negSucc 89
],
  [
    Int.ofNat 55712009008115218515, Int.negSucc 96400346398251178777, Int.ofNat 59368349375944950424, Int.negSucc 22398455380889395112, Int.ofNat 10776320033732051742, Int.negSucc 33513141902854601213, Int.ofNat 73006144543046049701, Int.negSucc 99022570454743369959,
    Int.ofNat 94616132139073415336, Int.negSucc 67008446238332399698, Int.ofNat 35527175538441469011, Int.negSucc 13823368663894078712, Int.ofNat 3738767127786516918, Int.negSucc 626465778406106927, Int.ofNat 26094836146146167, Int.ofNat 59677768109129911,
    Int.negSucc 53934003180402888, Int.negSucc 662810002397539, Int.ofNat 34302952599582480, Int.negSucc 14321058836701082, Int.negSucc 13300749075129389, Int.ofNat 10479481324449579, Int.ofNat 4055775305449245, Int.negSucc 5002762548306684,
    Int.negSucc 1274951230236223, Int.ofNat 1902973826357512, Int.ofNat 555205992617068, Int.negSucc 589164737459339, Int.negSucc 299341928215820, Int.ofNat 119263130210604, Int.ofNat 146884686219185, Int.ofNat 16636263025488,
    Int.negSucc 52776317740171, Int.negSucc 34189174662913, Int.ofNat 7376268677117, Int.ofNat 20007050110200, Int.ofNat 6669287737409, Int.negSucc 5881437041809, Int.negSucc 6731420639041, Int.negSucc 1072657206603,
    Int.ofNat 3413770742800, Int.ofNat 2795838557126, Int.negSucc 848719763571, Int.negSucc 2358750221556, Int.negSucc 356803155154, Int.ofNat 1549017827194, Int.ofNat 689807042039, Int.negSucc 983857810362,
    Int.negSucc 620399881908, Int.ofNat 695524041468, Int.ofNat 405870290083, Int.negSucc 564101272267, Int.negSucc 140043578975, Int.ofNat 449237639309, Int.negSucc 116471468159, Int.negSucc 234453367928,
    Int.ofNat 215181086223, Int.negSucc 9360621808, Int.negSucc 94519294738, Int.ofNat 81684193108, Int.negSucc 28841360551, Int.negSucc 14934935675, Int.ofNat 18720456864, Int.negSucc 12185597822,
    Int.ofNat 5356238265, Int.ofNat 12503347, Int.negSucc 234598290, Int.ofNat 797766729, Int.negSucc 248446247, Int.ofNat 180298077, Int.negSucc 41172614, Int.ofNat 20366847,
    Int.negSucc 3630024, Int.ofNat 1430683, Int.negSucc 211718, Int.ofNat 69853, Int.negSucc 10696, Int.ofNat 2744, Int.negSucc 665, Int.ofNat 107
],
  [
    Int.negSucc 35219112520486221291, Int.ofNat 59368349375944950424, Int.negSucc 33437279532291550749, Int.ofNat 11655803690890381241, Int.negSucc 13676762741064693409, Int.ofNat 43095169224970843548, Int.negSucc 81088115419146855249, Int.ofNat 101140651000500293735,
    Int.negSucc 91491129230191263384, Int.ofNat 62061958156539892283, Int.negSucc 31569675566370714400, Int.ofNat 11692311705104347502, Int.negSucc 2935461416834163461, Int.ofNat 420602060812557317, Int.ofNat 8497118296238504, Int.negSucc 63277861509515400,
    Int.ofNat 51031598861869211, Int.ofNat 4541493805479245, Int.negSucc 34831908975897569, Int.ofNat 12430903280991385, Int.ofNat 14213991153354604, Int.negSucc 9849135513916233, Int.negSucc 4581137017346949, Int.ofNat 4825613602777234,
    Int.ofNat 1490149089534102, Int.negSucc 1847424838793323, Int.negSucc 624621838598639, Int.ofNat 564027590183223, Int.ofNat 318185941557852, Int.negSucc 106838871892718, Int.negSucc 151616154861448, Int.negSucc 20959288980662,
    Int.ofNat 52368120197679, Int.ofNat 34493261504018, Int.negSucc 4485246946196, Int.negSucc 19187256736828, Int.negSucc 9761516861861, Int.ofNat 5142423230666, Int.ofNat 8761606744808, Int.ofNat 1490888695001,
    Int.negSucc 4363965226159, Int.negSucc 2973311600830, Int.ofNat 1179956624682, Int.ofNat 2415904208386, Int.ofNat 274659152812, Int.negSucc 1564443488364, Int.negSucc 684686104138, Int.ofNat 991783280599,
    Int.ofNat 637049642176, Int.negSucc 705195860776, Int.negSucc 431479152778, Int.ofNat 574721671219, Int.ofNat 170484394421, Int.negSucc 456357595064, Int.ofNat 88827732898, Int.ofNat 232776983530,
    Int.negSucc 202214523918, Int.ofNat 18576282323, Int.ofNat 100828989568, Int.negSucc 84688521072, Int.ofNat 20590244041, Int.ofNat 10392807340, Int.negSucc 20432064014, Int.ofNat 12595297086,
    Int.negSucc 3862315853, Int.ofNat 1120139921, Int.ofNat 1007688862, Int.negSucc 400691540, Int.ofNat 417917741, Int.negSucc 109530611, Int.ofNat 63146706, Int.negSucc 12624544,
    Int.ofNat 5490236, Int.negSucc 876872, Int.ofNat 314763, Int.negSucc 45253, Int.ofNat 13388, Int.negSucc 2481, Int.ofNat 511, Int.negSucc 170
],
  [
    Int.ofNat 13926573402480673734, Int.negSucc 22398455380889395112, Int.ofNat 11655803690890381241, Int.negSucc 9224777520071490218, Int.ofNat 26496002800772282895, Int.negSucc 60477682974087465949, Int.ofNat 92354638468222533097, Int.negSucc 101994860115041772284,
    Int.ofNat 84846458928083314973, Int.negSucc 53692567646372277701, Int.ofNat 25453246248154360055, Int.negSucc 8617147909432887632, Int.ofNat 1860148853737885221, Int.negSucc 173549080693737394, Int.negSucc 43030867042721364, Int.ofNat 65349032184547338,
    Int.negSucc 45456583766028558, Int.negSucc 10764399159781866, Int.ofNat 35179553652417162, Int.negSucc 9158332507306116, Int.negSucc 15528752954620151, Int.ofNat 8689469117716098, Int.ofNat 5389843406966833, Int.negSucc 4474824625969201,
    Int.negSucc 1831037767033770, Int.ofNat 1733792152106893, Int.ofNat 740702333307572, Int.negSucc 519327124114414, Int.negSucc 347260961221245, Int.ofNat 86862985629963, Int.ofNat 152609991746656, Int.ofNat 29796538835755,
    Int.negSucc 49310533334878, Int.negSucc 37634833277693, Int.ofNat 4218591133537, Int.ofNat 19705548972162, Int.ofNat 8020936624492, Int.negSucc 4880187117124, Int.negSucc 6923606667234, Int.negSucc 1745763461524,
    Int.ofNat 3190560728009, Int.ofNat 3066273769362, Int.negSucc 592090439322, Int.negSucc 2400857080713, Int.negSucc 537728050461, Int.ofNat 1506380260218, Int.ofNat 800947336341, Int.negSucc 927613736051,
    Int.negSucc 691107346132, Int.ofNat 651910621266, Int.ofNat 457066991363, Int.negSucc 540494858651, Int.negSucc 179700473832, Int.ofNat 446156255855, Int.negSucc 90947965248, Int.negSucc 245036722721,
    Int.ofNat 207531061180, Int.ofNat 1272483927, Int.negSucc 98080150027, Int.ofNat 78964235633, Int.negSucc 25671982938, Int.negSucc 16279929382, Int.ofNat 18791504920, Int.negSucc 11659574071,
    Int.ofNat 4997639604, Int.ofNat 162349646, Int.negSucc 280684091, Int.ofNat 780161621, Int.negSucc 239882690, Int.ofNat 170014859, Int.negSucc 38403869, Int.ofNat 18742721,
    Int.negSucc 3303700, Int.ofNat 1288889, Int.negSucc 189242, Int.ofNat 61817, Int.negSucc 9571, Int.ofNat 2410, Int.negSucc 606, Int.ofNat 94
],
  [
    Int.negSucc 5449045555286695941, Int.ofNat 10776320033732051742, Int.negSucc 13676762741064693409, Int.ofNat 26496002800772282895, Int.negSucc 52116441831576675207, Int.ofNat 82610350625440993669, Int.negSucc 101846703989624008416, Int.ofNat 97922859769012057396,
    Int.negSucc 73377769554440202916, Int.ofNat 42264220596563573977, Int.negSucc 18047049645288897380, Int.ofNat 5257830597536218002, Int.negSucc 824561709649375902, Int.negSucc 18593259367582663, Int.ofNat 59689571055870947, Int.negSucc 63763004854176839,
    Int.ofNat 36760330484807485, Int.ofNat 18771400408734372, Int.negSucc 34564231200484944, Int.ofNat 4424328553564441, Int.ofNat 16891161397107937, Int.negSucc 6860764605118092, Int.negSucc 6376267982394944, Int.ofNat 3883759536603242,
    Int.ofNat 2266226186793614, Int.negSucc 1538816026752362, Int.negSucc 884597139701098, Int.ofNat 443142779680021, Int.ofNat 383134881887607, Int.negSucc 55128083654660, Int.negSucc 157322799540869, Int.negSucc 40499984956294,
    Int.ofNat 46046429062043, Int.ofNat 39359545546601, Int.ofNat 574198546438, Int.negSucc 18861341409031, Int.negSucc 11810328202635, Int.ofNat 3930703504310, Int.ofNat 9009061243935, Int.ofNat 2268901571558,
    Int.negSucc 4003062433843, Int.negSucc 3250090954537, Int.ofNat 789447278247, Int.ofNat 2419696933191, Int.ofNat 541061698785, Int.negSucc 1475198462577, Int.negSucc 843424843025, Int.ofNat 896545747675,
    Int.ofNat 735769914508, Int.negSucc 634899472766, Int.negSucc 503023481573, Int.ofNat 537264761502, Int.ofNat 227406574104, Int.negSucc 451333868163, Int.ofNat 50428122977, Int.ofNat 249057657699,
    Int.negSucc 189019387848, Int.ofNat 2491481733, Int.ofNat 104847528449, Int.negSucc 81006749864, Int.ofNat 15828035790, Int.ofNat 12579536251, Int.negSucc 20208498434, Int.ofNat 11938446356,
    Int.negSucc 3308163178, Int.ofNat 876524981, Int.ofNat 1035771224, Int.negSucc 398864612, Int.ofNat 390999501, Int.negSucc 100770662, Int.ofNat 56663614, Int.negSucc 11141439,
    Int.ofNat 4762993, Int.negSucc 748880, Int.ofNat 265017, Int.negSucc 38066, Int.ofNat 11043, Int.negSucc 2132, Int.ofNat 422, Int.negSucc 149
],
  [
    Int.ofNat 15324602161554021978, Int.negSucc 33513141902854601213, Int.ofNat 43095169224970843548, Int.negSucc 60477682974087465949, Int.ofNat 82610350625440993669, Int.negSucc 100261892700525332516, Int.ofNat 102562977897269908915, Int.negSucc 85726897580651026284,
    Int.ofNat 57017139341859073263, Int.negSucc 29101136575638364130, Int.ofNat 10650690248543417665, Int.negSucc 2354425023745788913, Int.ofNat 101340901436618332, Int.ofNat 98528236446338559, Int.negSucc 55936508610319700, Int.ofNat 59234568032263748,
    Int.negSucc 24822982450300755, Int.negSucc 27546648968085967, Int.ofNat 31991315462379400, Int.ofNat 1674381723766068, Int.negSucc 17785771586356658, Int.ofNat 4257577807334597, Int.ofNat 7343393250916167, Int.negSucc 2971782161762495,
    Int.negSucc 2734800360926370, Int.ofNat 1229660419867739, Int.ofNat 1045619072758708, Int.negSucc 331514972767939, Int.negSucc 418442513126199, Int.ofNat 12317098536380, Int.ofNat 154560404906438, Int.ofNat 56037729623227,
    Int.negSucc 39328092022016, Int.negSucc 43146618794736, Int.negSucc 2630924978889, Int.ofNat 18290174486554, Int.ofNat 10553386059308, Int.negSucc 2629442312090, Int.negSucc 7098533186471, Int.negSucc 3080340248989,
    Int.ofNat 2638661475399, Int.ofNat 3533835692493, Int.negSucc 52110640491, Int.negSucc 2423962716012, Int.negSucc 891809450076, Int.ofNat 1383314789835, Int.ofNat 1007185963320, Int.negSucc 793214182218,
    Int.negSucc 818727781169, Int.ofNat 550784629749, Int.ofNat 550840130104, Int.negSucc 483206226833, Int.negSucc 255746522267, Int.ofNat 432799391619, Int.negSucc 39067111480, Int.negSucc 262451087145,
    Int.ofNat 189919191468, Int.ofNat 21894723667, Int.negSucc 103838648758, Int.ofNat 72929015792, Int.negSucc 19432897196, Int.negSucc 18642980807, Int.ofNat 18750144282, Int.negSucc 10586536912,
    Int.ofNat 4306269518, Int.ofNat 429668686, Int.negSucc 357980431, Int.ofNat 741667786, Int.negSucc 222347752, Int.ofNat 150633068, Int.negSucc 33282200, Int.ofNat 15818743,
    Int.negSucc 2726336, Int.ofNat 1042425, Int.negSucc 150819, Int.ofNat 48272, Int.negSucc 7679, Int.ofNat 1858, Int.negSucc 504, Int.ofNat 74
],
  [
    Int.negSucc 35084938663582696895, Int.ofNat 73006144543046049701, Int.negSucc 81088115419146855249, Int.ofNat 92354638468222533097, Int.negSucc 101846703989624008416, Int.ofNat 102562977897269908915, Int.negSucc 89734208056395419889, Int.ofNat 65390117943718603359,
    Int.negSucc 37986668926307289069, Int.ofNat 16505082211388209756, Int.negSucc 4673693869342609771, Int.ofNat 462671803396763760, Int.ofNat 197502148764010544, Int.negSucc 79084570924097291, Int.ofNat 45656118050844229, Int.negSucc 53391829467503857,
    Int.ofNat 9641200172198198, Int.ofNat 35481488030110889, Int.negSucc 26447278230526045, Int.negSucc 8674904880313468, Int.ofNat 17536960418000069, Int.negSucc 877630120053134, Int.negSucc 8019304339007920, Int.ofNat 1692847881854864,
    Int.ofNat 3141526724633246, Int.negSucc 782732140015346, Int.negSucc 1184823176746421, Int.ofNat 172020263775408, Int.ofNat 444533466049093, Int.ofNat 43665522902691, Int.negSucc 150036027693061, Int.negSucc 71772323170561,
    Int.ofNat 30548874621736, Int.ofNat 44919722371317, Int.ofNat 9609021087804, Int.negSucc 16977868403575, Int.negSucc 14715830535780, Int.ofNat 1545309011637, Int.ofNat 8949732568027, Int.ofNat 3517259861542,
    Int.negSucc 3176290441158, Int.negSucc 3578233895500, Int.ofNat 80185562949, Int.ofNat 2322057536727, Int.ofNat 973706869904, Int.negSucc 1264198972200, Int.negSucc 1080004079118, Int.ofNat 702299604644,
    Int.ofNat 875769790755, Int.negSucc 495147645085, Int.negSucc 606422567231, Int.ofNat 458187638720, Int.ofNat 315484037417, Int.negSucc 430892414315, Int.negSucc 13946921352, Int.ofNat 269874594331,
    Int.negSucc 163631369025, Int.negSucc 23276749865, Int.ofNat 109247036391, Int.negSucc 73853720071, Int.ofNat 8197036074, Int.ofNat 15709293749, Int.negSucc 19558785217, Int.ofNat 10792107089,
    Int.negSucc 2447522116, Int.ofNat 517736523, Int.ofNat 1059407520, Int.negSucc 388742770, Int.ofNat 347541066, Int.negSucc 87070260, Int.ofNat 47034020, Int.negSucc 8989617,
    Int.ofNat 3736860, Int.negSucc 572475, Int.ofNat 197845, Int.negSucc 28523, Int.ofNat 7990, Int.negSucc 1666, Int.ofNat 308, Int.negSucc 119
],
  [
    Int.ofNat 49026754957676763608, Int.negSucc 99022570454743369959, Int.ofNat 101140651000500293735, Int.negSucc 101994860115041772284, Int.ofNat 97922859769012057396, Int.negSucc 85726897580651026284, Int.ofNat 65390117943718603359, Int.negSucc 41371864040575485581,
    Int.ofNat 20353362542611278061, Int.negSucc 6892486537661911264, Int.ofNat 1025244003748550067, Int.ofNat 302590986130549440, Int.negSucc 169537285723812193, Int.ofNat 28445453040261798, Int.negSucc 44925333700351085, Int.ofNat 44828600880805336,
    Int.ofNat 8504511611304774, Int.negSucc 40283758992576877, Int.ofNat 17272517825571280, Int.ofNat 15564141296984841, Int.negSucc 15446589158278558, Int.negSucc 3044212123239114, Int.ofNat 8044432705981985, Int.negSucc 60261014725669,
    Int.negSucc 3353695366393923, Int.ofNat 191336443536618, Int.ofNat 1265946550556574, Int.ofNat 30564281186619, Int.negSucc 445947100456067, Int.negSucc 110697279479237, Int.ofNat 131472835691787, Int.ofNat 90989646200285,
    Int.negSucc 17448333482913, Int.negSucc 46953864891815, Int.negSucc 13554029233282, Int.ofNat 14120199922511, Int.ofNat 13640582295177, Int.ofNat 1208216569608, Int.negSucc 6787172525960, Int.negSucc 4945882250402,
    Int.ofNat 1574337411843, Int.ofNat 4010393156509, Int.ofNat 790788135541, Int.negSucc 2299285324344, Int.negSucc 1380844428567, Int.ofNat 1109486663299, Int.ofNat 1263685777691, Int.negSucc 543540922234,
    Int.negSucc 968408687385, Int.ofNat 369291687954, Int.ofNat 665240364161, Int.negSucc 374746626286, Int.negSucc 358332682233, Int.ofNat 395505320815, Int.ofNat 38795889479, Int.negSucc 278780299618,
    Int.ofNat 158510118876, Int.ofNat 50618766343, Int.negSucc 109070749124, Int.ofNat 62652744573, Int.negSucc 10476595814, Int.negSucc 21373061589, Int.ofNat 18274287508, Int.negSucc 8956892807,
    Int.ofNat 3343047277, Int.ofNat 753385268, Int.negSucc 440387639, Int.ofNat 677918552, Int.negSucc 195729589, Int.ofNat 124502021, Int.negSucc 26589573, Int.ofNat 12159828,
    Int.negSucc 2024907, Int.ofNat 751547, Int.negSucc 106715, Int.ofNat 33083, Int.negSucc 5559, Int.ofNat 1259, Int.negSucc 385, Int.ofNat 51
]
]

private def bx_LL_2_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 47746447378621317333, Int.ofNat 94616132139073415336, Int.negSucc 91491129230191263384, Int.ofNat 84846458928083314973, Int.negSucc 73377769554440202916, Int.ofNat 57017139341859073263, Int.negSucc 37986668926307289069, Int.ofNat 20353362542611278061,
    Int.negSucc 7817213611257911542, Int.ofNat 1472101125606087983, Int.ofNat 362860397312112722, Int.negSucc 297643562631103133, Int.ofNat 37583921128009419, Int.negSucc 11985827526849002, Int.ofNat 53847691971115998, Int.negSucc 28457901655397789,
    Int.negSucc 27595457272406520, Int.ofNat 39091843530102979, Int.negSucc 4728650340140932, Int.negSucc 20729312716468672, Int.ofNat 11024036720921684, Int.ofNat 6952710501367046, Int.negSucc 7069865349935460, Int.negSucc 1776147618433455,
    Int.ofNat 3214909316626414, Int.ofNat 510767596730793, Int.negSucc 1228107989686805, Int.negSucc 271804016116758, Int.ofNat 409218075882628, Int.ofNat 183042748869415, Int.negSucc 102975745034505, Int.negSucc 105399683951946,
    Int.ofNat 373731570339, Int.ofNat 45745786909118, Int.ofNat 22183093255459, Int.negSucc 11538946097883, Int.negSucc 17226493965511, Int.negSucc 2319401359929, Int.ofNat 7816082785393, Int.ofNat 5018043696532,
    Int.negSucc 1608942244948, Int.negSucc 3712010601210, Int.negSucc 971427517192, Int.ofNat 1968535956524, Int.ofNat 1516011504302, Int.negSucc 852827606782, Int.negSucc 1331551755178, Int.ofNat 369860003462,
    Int.ofNat 1008891213074, Int.negSucc 261769209150, Int.negSucc 710587931225, Int.ofNat 317697220587, Int.ofNat 419171799527, Int.negSucc 378441470881, Int.negSucc 101354316593, Int.ofNat 285110950799,
    Int.negSucc 122456485780, Int.negSucc 56137558216, Int.ofNat 110699413074, Int.negSucc 62156108661, Int.negSucc 1605974644, Int.ofNat 19008575442, Int.negSucc 18156959709, Int.ofNat 9133080397,
    Int.negSucc 1385460451, Int.ofNat 110289686, Int.ofNat 1051403474, Int.negSucc 363181481, Int.ofNat 290571718, Int.negSucc 69911127, Int.ofNat 35799800, Int.negSucc 6567749,
    Int.ofNat 2627721, Int.negSucc 388539, Int.ofNat 129882, Int.negSucc 19082, Int.ofNat 5059, Int.negSucc 1195, Int.ofNat 199, Int.negSucc 87
],
  [
    Int.ofNat 34313698889416165382, Int.negSucc 67008446238332399698, Int.ofNat 62061958156539892283, Int.negSucc 53692567646372277701, Int.ofNat 42264220596563573977, Int.negSucc 29101136575638364130, Int.ofNat 16505082211388209756, Int.negSucc 6892486537661911264,
    Int.ofNat 1472101125606087983, Int.ofNat 378690358844776970, Int.negSucc 390551746841202825, Int.ofNat 66026276178474311, Int.ofNat 20901204345690560, Int.ofNat 38453927405250461, Int.negSucc 54337947488093249, Int.ofNat 1392254617593326,
    Int.ofNat 42279384204055159, Int.negSucc 29522908671510719, Int.negSucc 9314662728460564, Int.ofNat 22196851638484891, Int.negSucc 4373779871144270, Int.negSucc 9937127197851359, Int.ofNat 4870302480599984, Int.ofNat 3517051912774113,
    Int.negSucc 2591390294672507, Int.negSucc 1230429094483611, Int.ofNat 1025155285065020, Int.ofNat 515697930244229, Int.negSucc 315990881888589, Int.negSucc 251992126628792, Int.ofNat 54554853606091, Int.ofNat 117660478872503,
    Int.ofNat 20338034232352, Int.negSucc 41666746907543, Int.negSucc 27032789940812, Int.ofNat 5112294272003, Int.ofNat 15689370014722, Int.ofNat 6622827758993, Int.negSucc 5242447250915, Int.negSucc 6879220718164,
    Int.negSucc 171673447705, Int.ofNat 4134786274120, Int.ofNat 1872797003681, Int.negSucc 1836505971507, Int.negSucc 1893819621895, Int.ofNat 603253194947, Int.ofNat 1476327101212, Int.negSucc 145167651042,
    Int.negSucc 1073680222821, Int.ofNat 88560399089, Int.ofNat 757954992919, Int.negSucc 197529413619, Int.negSucc 465430942459, Int.ofNat 316935341023, Int.ofNat 137099951951, Int.negSucc 281849706045,
    Int.ofNat 109760331873, Int.ofNat 83342401270, Int.negSucc 109900894013, Int.ofNat 47424895391, Int.ofNat 345362065, Int.negSucc 23543682581, Int.ofNat 17000030083, Int.negSucc 6827178615,
    Int.ofNat 2215198438, Int.ofNat 1053306982, Int.negSucc 497778084, Int.ofNat 587072969, Int.negSucc 161227195, Int.ofNat 94963248, Int.negSucc 19350330, Int.ofNat 8422129,
    Int.negSucc 1338328, Int.ofNat 477811, Int.negSucc 66774, Int.ofNat 19769, Int.negSucc 3676, Int.ofNat 754, Int.negSucc 271, Int.ofNat 32
],
  [
    Int.negSucc 18444091661907273249, Int.ofNat 35527175538441469011, Int.negSucc 31569675566370714400, Int.ofNat 25453246248154360055, Int.negSucc 18047049645288897380, Int.ofNat 10650690248543417665, Int.negSucc 4673693869342609771, Int.ofNat 1025244003748550067,
    Int.ofNat 362860397312112722, Int.negSucc 390551746841202825, Int.ofNat 81462722912440329, Int.ofNat 38999761067264182, Int.ofNat 16904659548091532, Int.negSucc 64074471104083947, Int.ofNat 30022330893336411, Int.ofNat 29512497359891256,
    Int.negSucc 44985236622527545, Int.ofNat 11777348095241713, Int.ofNat 21131229814856872, Int.negSucc 18388894520897796, Int.negSucc 3436253755429628, Int.ofNat 10914460080686013, Int.negSucc 1565882986497767, Int.negSucc 4695940443540082,
    Int.ofNat 1434603938904767, Int.ofNat 1812724005436303, Int.negSucc 623679404204091, Int.negSucc 718852738434628, Int.ofNat 162460557602014, Int.ofNat 298039701264316, Int.ofNat 7920036615882, Int.negSucc 115333599253999,
    Int.negSucc 44437050680298, Int.ofNat 32826471225528, Int.ofNat 34565780626516, Int.negSucc 553247823602, Int.negSucc 16848860593764, Int.negSucc 7410924478598, Int.ofNat 4618229198698, Int.ofNat 6188222266504,
    Int.ofNat 869209328315, Int.negSucc 3263224404564, Int.negSucc 2250990141255, Int.ofNat 1180174337217, Int.ofNat 2015053151986, Int.negSucc 178798262160, Int.negSucc 1477981920697, Int.negSucc 118439271352,
    Int.ofNat 1052715222474, Int.ofNat 74653585577, Int.negSucc 762084097513, Int.ofNat 101805584932, Int.ofNat 508213776292, Int.negSucc 276124903906, Int.negSucc 201151824438, Int.ofNat 280637194786,
    Int.negSucc 63764897104, Int.negSucc 90820909672, Int.ofNat 105126006989, Int.negSucc 45338883157, Int.negSucc 12251261340, Int.ofNat 21465821543, Int.negSucc 15730370424, Int.ofNat 7020961590,
    Int.negSucc 277267164, Int.negSucc 265353216, Int.ofNat 987826109, Int.negSucc 317973153, Int.ofNat 225439549, Int.negSucc 51405449, Int.ofNat 24673085, Int.negSucc 4284537,
    Int.ofNat 1634682, Int.negSucc 231772, Int.ofNat 74174, Int.negSucc 11510, Int.ofNat 2807, Int.negSucc 797, Int.ofNat 116, Int.negSucc 58
],
  [
    Int.ofNat 7291083507581944301, Int.negSucc 13823368663894078712, Int.ofNat 11692311705104347502, Int.negSucc 8617147909432887632, Int.ofNat 5257830597536218002, Int.negSucc 2354425023745788913, Int.ofNat 462671803396763760, Int.ofNat 302590986130549440,
    Int.negSucc 297643562631103133, Int.ofNat 66026276178474311, Int.ofNat 38999761067264182, Int.ofNat 7337127665429950, Int.negSucc 64993989130432881, Int.ofNat 48544443824669599, Int.ofNat 12509887129031895, Int.negSucc 48612790392982644,
    Int.ofNat 31194915913649195, Int.ofNat 9369130409303644, Int.negSucc 26073686404093626, Int.ofNat 9266597127807785, Int.ofNat 10277897429647634, Int.negSucc 9046474450740949, Int.negSucc 2225334121320968, Int.ofNat 4821611445557823,
    Int.ofNat 120553225734319, Int.negSucc 2053742431727155, Int.ofNat 51471922037739, Int.ofNat 806860879061305, Int.ofNat 47184989432461, Int.negSucc 305281961451596, Int.negSucc 83236246566680, Int.ofNat 100771095873735,
    Int.ofNat 66638056257204, Int.negSucc 17726494996387, Int.negSucc 36850354367027, Int.negSucc 9577603219505, Int.ofNat 13784459832779, Int.ofNat 12424743919118, Int.negSucc 1663724423257, Int.negSucc 7840507864416,
    Int.negSucc 2534535115472, Int.ofNat 3373762013249, Int.ofNat 2930749085057, Int.negSucc 844402880056, Int.negSucc 2202677030845, Int.negSucc 172976821204, Int.ofNat 1489448620953, Int.ofNat 393278549632,
    Int.negSucc 1033452544294, Int.negSucc 281806809071, Int.ofNat 763385392790, Int.ofNat 51548600851, Int.negSucc 538109882621, Int.ofNat 183092774847, Int.ofNat 240204044301, Int.negSucc 256870264712,
    Int.ofNat 43428527505, Int.ofNat 112972384444, Int.negSucc 102059165304, Int.ofNat 27530443131, Int.ofNat 11479479515, Int.negSucc 24114028333, Int.ofNat 14670213962, Int.negSucc 4374305082,
    Int.ofNat 1076711750, Int.ofNat 1247936717, Int.negSucc 505750801, Int.ofNat 473283930, Int.negSucc 122026062, Int.ofNat 65866659, Int.negSucc 12618771, Int.ofNat 5177283,
    Int.negSucc 775444, Int.ofNat 264043, Int.negSucc 37009, Int.ofNat 10253, Int.negSucc 2267, Int.ofNat 405, Int.negSucc 177, Int.ofNat 18
],
  [
    Int.negSucc 2017601661979080555, Int.ofNat 3738767127786516918, Int.negSucc 2935461416834163461, Int.ofNat 1860148853737885221, Int.negSucc 824561709649375902, Int.ofNat 101340901436618332, Int.ofNat 197502148764010544, Int.negSucc 169537285723812193,
    Int.ofNat 37583921128009419, Int.ofNat 20901204345690560, Int.ofNat 16904659548091532, Int.negSucc 64993989130432881, Int.ofNat 54678032694061210, Int.ofNat 1505731884693940, Int.negSucc 46315495991961780, Int.ofNat 43214851801943942,
    Int.negSucc 5122666070955721, Int.negSucc 25278806345650700, Int.ofNat 21068570587276069, Int.ofNat 2656759277583985, Int.negSucc 13508443123631432, Int.ofNat 4365148315892935, Int.ofNat 5368159961651619, Int.negSucc 3573994321035379,
    Int.negSucc 1716599921517514, Int.ofNat 1782328231809807, Int.ofNat 586575842667949, Int.negSucc 720599266533074, Int.negSucc 274452701170911, Int.ofNat 248569577264641, Int.ofNat 156806157635171, Int.negSucc 62152395026169,
    Int.negSucc 85170597541903, Int.negSucc 1669665649215, Int.ofNat 37202186789625, Int.ofNat 15360550924907, Int.negSucc 10125921190295, Int.negSucc 12003627906068, Int.negSucc 1248027896535, Int.ofNat 5942608994341,
    Int.ofNat 3953133544673, Int.negSucc 1796928643446, Int.negSucc 3355747613311, Int.negSucc 133027692432, Int.ofNat 2182909666699, Int.ofNat 723721341612, Int.negSucc 1342573027671, Int.negSucc 708905501516,
    Int.ofNat 898008161104, Int.ofNat 478025367372, Int.negSucc 688745907330, Int.negSucc 178909082312, Int.ofNat 536040428483, Int.negSucc 114588051148, Int.negSucc 290773925090, Int.ofNat 241282091427,
    Int.ofNat 8882766122, Int.negSucc 118897481969, Int.ofNat 88921500878, Int.negSucc 24170661242, Int.negSucc 21719414442, Int.ofNat 22041199886, Int.negSucc 12228161460, Int.ofNat 4647492950,
    Int.ofNat 689055644, Int.negSucc 533154571, Int.ofNat 858717311, Int.negSucc 254973569, Int.ofNat 159533813, Int.negSucc 33963707, Int.ofNat 15136183, Int.negSucc 2449656,
    Int.ofNat 884048, Int.negSucc 120501, Int.ofNat 36448, Int.negSucc 6415, Int.ofNat 1382, Int.negSucc 499, Int.ofNat 61, Int.negSucc 35
],
  [
    Int.ofNat 353096118546292918, Int.negSucc 626465778406106927, Int.ofNat 420602060812557317, Int.negSucc 173549080693737394, Int.negSucc 18593259367582663, Int.ofNat 98528236446338559, Int.negSucc 79084570924097291, Int.ofNat 28445453040261798,
    Int.negSucc 11985827526849002, Int.ofNat 38453927405250461, Int.negSucc 64074471104083947, Int.ofNat 48544443824669599, Int.ofNat 1505731884693940, Int.negSucc 44680351885505468, Int.ofNat 48260561343817611, Int.negSucc 15658526456177797,
    Int.negSucc 20175327697046786, Int.ofNat 27857062168055497, Int.negSucc 7449975988603835, Int.negSucc 12571516794870637, Int.ofNat 11302930852633004, Int.ofNat 1740155883706508, Int.negSucc 6555775559645503, Int.ofNat 1125214984773927,
    Int.ofNat 2798714502156913, Int.negSucc 948218064918132, Int.negSucc 1103725384889744, Int.ofNat 424181526244034, Int.ofNat 462543065345768, Int.negSucc 126830019876665, Int.negSucc 207525035483004, Int.ofNat 7102674514867,
    Int.ofNat 89319079773562, Int.ofNat 26772699305986, Int.negSucc 30839689693807, Int.negSucc 25804383098335, Int.ofNat 4663066889120, Int.ofNat 15304060663040, Int.ofNat 4003508282135, Int.negSucc 6240150497890,
    Int.negSucc 4856396406808, Int.ofNat 1234577284082, Int.ofNat 3406149356776, Int.ofNat 701268919016, Int.negSucc 1969018203378, Int.negSucc 1113105539703, Int.ofNat 1115719879267, Int.ofNat 965341831873,
    Int.negSucc 736719827071, Int.negSucc 670399642157, Int.ofNat 605721124866, Int.ofNat 339733621043, Int.negSucc 523266567737, Int.negSucc 4110475017, Int.ofNat 319286298207, Int.negSucc 191490622993,
    Int.negSucc 33752809650, Int.ofNat 129822644393, Int.negSucc 82460512740, Int.ofNat 5027206117, Int.ofNat 20721851741, Int.negSucc 22246896599, Int.ofNat 11303690039, Int.negSucc 1913882776,
    Int.ofNat 105340339, Int.ofNat 1279258870, Int.negSucc 455172437, Int.ofNat 348057035, Int.negSucc 83024322, Int.ofNat 40754027, Int.negSucc 7216362, Int.ofNat 2768472,
    Int.negSucc 387252, Int.ofNat 124711, Int.negSucc 18509, Int.ofNat 4642, Int.negSucc 1333, Int.ofNat 199, Int.negSucc 105, Int.ofNat 9
],
  [
    Int.negSucc 20256567513139206, Int.ofNat 26094836146146167, Int.ofNat 8497118296238504, Int.negSucc 43030867042721364, Int.ofNat 59689571055870947, Int.negSucc 55936508610319700, Int.ofNat 45656118050844229, Int.negSucc 44925333700351085,
    Int.ofNat 53847691971115998, Int.negSucc 54337947488093249, Int.ofNat 30022330893336411, Int.ofNat 12509887129031895, Int.negSucc 46315495991961780, Int.ofNat 48260561343817611, Int.negSucc 19366658093300371, Int.negSucc 16096252033471869,
    Int.ofNat 30233749686233830, Int.negSucc 15547655039194325, Int.negSucc 8129847552615027, Int.ofNat 15487695537377613, Int.negSucc 4205855882556288, Int.negSucc 6690241367898521, Int.ofNat 5004785794100548, Int.ofNat 1713326148679030,
    Int.negSucc 2839709490100713, Int.negSucc 246940509454454, Int.ofNat 1272775638249033, Int.ofNat 33529987284024, Int.negSucc 530279490441236, Int.negSucc 51805778279291, Int.ofNat 214843658538169, Int.ofNat 62330621049165,
    Int.negSucc 77179649970511, Int.negSucc 49004938469694, Int.ofNat 17099184693855, Int.ofNat 28547289084281, Int.ofNat 4718794612423, Int.negSucc 12235364713928, Int.negSucc 8618415925275, Int.ofNat 2989307431359,
    Int.ofNat 6382420073815, Int.ofNat 822902940129, Int.negSucc 3520819250118, Int.negSucc 1758078350153, Int.ofNat 1646844485713, Int.ofNat 1614867898821, Int.negSucc 755185727008, Int.negSucc 1221282441567,
    Int.ofNat 454994845221, Int.ofNat 834183170947, Int.negSucc 426111258897, Int.negSucc 466690258858, Int.ofNat 450079404468, Int.ofNat 92075859366, Int.negSucc 335883960713, Int.ofNat 157836484115,
    Int.ofNat 83473346051, Int.negSucc 130006256358, Int.ofNat 60950109540, Int.negSucc 1435563983, Int.negSucc 27628803364, Int.ofNat 20034050671, Int.negSucc 7964787594, Int.ofNat 2336722377,
    Int.ofNat 1337662541, Int.negSucc 645257127, Int.ofNat 675298767, Int.negSucc 182765725, Int.ofNat 100784709, Int.negSucc 19681048, Int.ofNat 8081723, Int.negSucc 1199255,
    Int.ofNat 406702, Int.negSucc 54834, Int.ofNat 15355, Int.negSucc 3438, Int.ofNat 622, Int.negSucc 292, Int.ofNat 30, Int.negSucc 19
],
  [
    Int.negSucc 28971302777206065, Int.ofNat 59677768109129911, Int.negSucc 63277861509515400, Int.ofNat 65349032184547338, Int.negSucc 63763004854176839, Int.ofNat 59234568032263748, Int.negSucc 53391829467503857, Int.ofNat 44828600880805336,
    Int.negSucc 28457901655397789, Int.ofNat 1392254617593326, Int.ofNat 29512497359891256, Int.negSucc 48612790392982644, Int.ofNat 43214851801943942, Int.negSucc 15658526456177797, Int.negSucc 16096252033471869, Int.ofNat 30635187471387457,
    Int.negSucc 19695305327053936, Int.negSucc 3736488499231797, Int.ofNat 16688630015396561, Int.negSucc 9680154511669460, Int.negSucc 4221624981060290, Int.ofNat 7880583668144399, Int.negSucc 1208050776368879, Int.negSucc 3649695188218145,
    Int.ofNat 1655225618245714, Int.ofNat 1354773606957725, Int.negSucc 952702809722871, Int.negSucc 510735947891660, Int.ofNat 419875182564110, Int.ofNat 232884603768564, Int.negSucc 154261382463058, Int.negSucc 124778819650342,
    Int.ofNat 40609772484060, Int.ofNat 66769780678748, Int.ofNat 1093580475477, Int.negSucc 30756539130908, Int.negSucc 11196854032405, Int.ofNat 10257548567695, Int.ofNat 9612598019872, Int.negSucc 855235011037,
    Int.negSucc 5614637978739, Int.negSucc 2147016631406, Int.ofNat 2545822260015, Int.ofNat 2383764088822, Int.negSucc 895808033250, Int.negSucc 1860403828105, Int.ofNat 252543688714, Int.ofNat 1325821151260,
    Int.negSucc 137209023421, Int.negSucc 922144243334, Int.ofNat 241476564520, Int.ofNat 580256548242, Int.negSucc 372829535907, Int.negSucc 211723439405, Int.ofNat 336335349068, Int.negSucc 84745126725,
    Int.negSucc 105713494769, Int.ofNat 124290621390, Int.negSucc 51426207684, Int.negSucc 15991518978, Int.ofNat 25731428494, Int.negSucc 17733843799, Int.ofNat 7307519134, Int.ofNat 153328364,
    Int.negSucc 546967677, Int.ofNat 1136595904, Int.negSucc 357068201, Int.ofNat 228009321, Int.negSucc 49448064, Int.ofNat 21944726, Int.negSucc 3520003, Int.ofNat 1255087,
    Int.negSucc 164725, Int.ofNat 49658, Int.negSucc 8785, Int.ofNat 1892, Int.negSucc 753, Int.ofNat 92, Int.negSucc 56, Int.ofNat 4
]
]

private def bx_LL_2_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 27401442496919838, Int.negSucc 53934003180402888, Int.ofNat 51031598861869211, Int.negSucc 45456583766028558, Int.ofNat 36760330484807485, Int.negSucc 24822982450300755, Int.ofNat 9641200172198198, Int.ofNat 8504511611304774,
    Int.negSucc 27595457272406520, Int.ofNat 42279384204055159, Int.negSucc 44985236622527545, Int.ofNat 31194915913649195, Int.negSucc 5122666070955721, Int.negSucc 20175327697046786, Int.ofNat 30233749686233830, Int.negSucc 19695305327053936,
    Int.negSucc 1989696536221721, Int.ofNat 16555817321791407, Int.negSucc 13082902562979746, Int.negSucc 1020400512456743, Int.ofNat 8964697752304107, Int.negSucc 4537688364547514, Int.negSucc 2856767971601186, Int.ofNat 3580680319079852,
    Int.ofNat 288083506884205, Int.negSucc 1811697566235606, Int.ofNat 196520125835925, Int.ofNat 796073316332347, Int.negSucc 131911337766115, Int.negSucc 348772967086447, Int.ofNat 36011946828715, Int.ofNat 156623115378416,
    Int.ofNat 12608756433749, Int.negSucc 66966843928141, Int.negSucc 25927132869228, Int.ofNat 23279960009474, Int.ofNat 21807997820174, Int.negSucc 3799100368410, Int.negSucc 13005041022143, Int.negSucc 2867321798875,
    Int.ofNat 5898001966176, Int.ofNat 3808437173820, Int.negSucc 1902683278607, Int.negSucc 2958647057106, Int.ofNat 199969059488, Int.ofNat 1997651806142, Int.ofNat 283800679306, Int.negSucc 1345671605015,
    Int.negSucc 247494340589, Int.ofNat 950107330521, Int.ofNat 24608978574, Int.negSucc 647368523690, Int.ofNat 221623638800, Int.ofNat 292782902283, Int.negSucc 300612207191, Int.ofNat 37277708523,
    Int.ofNat 139465064297, Int.negSucc 115720128177, Int.ofNat 24670245652, Int.ofNat 18180784197, Int.negSucc 28064384569, Int.ofNat 15503581156, Int.negSucc 3637245941, Int.ofNat 466606470,
    Int.ofNat 1568115871, Int.negSucc 601434171, Int.ofNat 468801817, Int.negSucc 113895546, Int.ofNat 55329284, Int.negSucc 9696687, Int.ofNat 3648229, Int.negSucc 490394,
    Int.ofNat 155571, Int.negSucc 22792, Int.ofNat 5673, Int.negSucc 1831, Int.ofNat 266, Int.negSucc 156, Int.ofNat 13, Int.negSucc 8
],
  [
    Int.negSucc 324457679024652, Int.negSucc 662810002397539, Int.ofNat 4541493805479245, Int.negSucc 10764399159781866, Int.ofNat 18771400408734372, Int.negSucc 27546648968085967, Int.ofNat 35481488030110889, Int.negSucc 40283758992576877,
    Int.ofNat 39091843530102979, Int.negSucc 29522908671510719, Int.ofNat 11777348095241713, Int.ofNat 9369130409303644, Int.negSucc 25278806345650700, Int.ofNat 27857062168055497, Int.negSucc 15547655039194325, Int.negSucc 3736488499231797,
    Int.ofNat 16555817321791407, Int.negSucc 14177152995004056, Int.ofNat 1065325273842649, Int.ofNat 8886245753832732, Int.negSucc 7035455262732906, Int.negSucc 1126247359592966, Int.ofNat 4696217357178295, Int.negSucc 1461972420576133,
    Int.negSucc 1939692971964591, Int.ofNat 1296173043086826, Int.ofNat 652079271857407, Int.negSucc 705362000396573, Int.negSucc 234322693675201, Int.ofNat 325531933200195, Int.ofNat 115283194851536, Int.negSucc 136857885660647,
    Int.negSucc 71185207169218, Int.ofNat 48085713137910, Int.ofNat 43562664681414, Int.negSucc 8934765101466, Int.negSucc 23231991978131, Int.negSucc 4796738499253, Int.ofNat 10004925838624, Int.ofNat 6899859548273,
    Int.negSucc 2944334389661, Int.negSucc 5191186483030, Int.negSucc 32114589861, Int.ofNat 3166146354160, Int.ofNat 906482462476, Int.negSucc 1830597029948, Int.negSucc 910351410818, Int.ofNat 1144954761509,
    Int.ofNat 628050621757, Int.negSucc 833294179933, Int.negSucc 269715708827, Int.ofNat 642065069097, Int.negSucc 83552174069, Int.negSucc 369379543856, Int.ofNat 260630106473, Int.ofNat 43277352252,
    Int.negSucc 149427162398, Int.ofNat 92067514402, Int.negSucc 14488024959, Int.negSucc 30292435649, Int.ofNat 25017507683, Int.negSucc 11326725470, Int.ofNat 3427009537, Int.ofNat 1475325015,
    Int.negSucc 813977837, Int.ofNat 865995521, Int.negSucc 238877019, Int.ofNat 129269612, Int.negSucc 24930686, Int.ofNat 9960713, Int.negSucc 1415708, Int.ofNat 468009,
    Int.negSucc 60814, Int.ofNat 16804, Int.negSucc 4253, Int.ofNat 739, Int.negSucc 400, Int.ofNat 39, Int.negSucc 26, Int.ofNat 1
],
  [
    Int.negSucc 17036558686995908, Int.ofNat 34302952599582480, Int.negSucc 34831908975897569, Int.ofNat 35179553652417162, Int.negSucc 34564231200484944, Int.ofNat 31991315462379400, Int.negSucc 26447278230526045, Int.ofNat 17272517825571280,
    Int.negSucc 4728650340140932, Int.negSucc 9314662728460564, Int.ofNat 21131229814856872, Int.negSucc 26073686404093626, Int.ofNat 21068570587276069, Int.negSucc 7449975988603835, Int.negSucc 8129847552615027, Int.ofNat 16688630015396561,
    Int.negSucc 13082902562979746, Int.ofNat 1065325273842649, Int.ofNat 8699196255366109, Int.negSucc 8268467308340136, Int.ofNat 454078605892263, Int.ofNat 4959379946809173, Int.negSucc 3116191882360905, Int.negSucc 1324122967677934,
    Int.ofNat 2241769876978802, Int.negSucc 49292440436646, Int.negSucc 1112175864133990, Int.ofNat 237968375071075, Int.ofNat 493988550489065, Int.negSucc 143831584156981, Int.negSucc 226008950525762, Int.ofNat 54366249754131,
    Int.ofNat 110860043295483, Int.negSucc 7854303883876, Int.negSucc 54437371988916, Int.negSucc 9163158939447, Int.ofNat 23762065937886, Int.ofNat 11471915925775, Int.negSucc 7772352421934, Int.negSucc 8511871129154,
    Int.ofNat 759307402873, Int.ofNat 5015942944468, Int.ofNat 1480046679302, Int.negSucc 2587573803856, Int.negSucc 1730590884372, Int.ofNat 1311292342897, Int.ofNat 1383461123975, Int.negSucc 789228316636,
    Int.negSucc 948124174017, Int.ofNat 638637379094, Int.ofNat 526231123245, Int.negSucc 585314012104, Int.negSucc 109040946203, Int.ofNat 403180992269, Int.negSucc 170701702860, Int.negSucc 89467265491,
    Int.ofNat 154276363521, Int.negSucc 75475122275, Int.negSucc 11193877638, Int.ofNat 29563734281, Int.negSucc 22690766685, Int.ofNat 9486557082, Int.negSucc 127006292, Int.negSucc 677786948,
    Int.ofNat 1406262724, Int.negSucc 451023188, Int.ofNat 279039083, Int.negSucc 59610655, Int.ofNat 25502059, Int.negSucc 3903142, Int.ofNat 1342858, Int.negSucc 165982,
    Int.ofNat 49036, Int.negSucc 9620, Int.ofNat 1982, Int.negSucc 958, Int.ofNat 110, Int.negSucc 73, Int.ofNat 5, Int.negSucc 3
],
  [
    Int.ofNat 7468180631935478, Int.negSucc 14321058836701082, Int.ofNat 12430903280991385, Int.negSucc 9158332507306116, Int.ofNat 4424328553564441, Int.ofNat 1674381723766068, Int.negSucc 8674904880313468, Int.ofNat 15564141296984841,
    Int.negSucc 20729312716468672, Int.ofNat 22196851638484891, Int.negSucc 18388894520897796, Int.ofNat 9266597127807785, Int.ofNat 2656759277583985, Int.negSucc 12571516794870637, Int.ofNat 15487695537377613, Int.negSucc 9680154511669460,
    Int.negSucc 1020400512456743, Int.ofNat 8886245753832732, Int.negSucc 8268467308340136, Int.ofNat 1075081664857509, Int.ofNat 4869607266901471, Int.negSucc 4186479206667111, Int.negSucc 444830481947519, Int.ofNat 2731215043254942,
    Int.negSucc 983570076533625, Int.negSucc 1118667890514384, Int.ofNat 850952144131984, Int.ofNat 365414276018796, Int.negSucc 479765524607523, Int.negSucc 121363067429697, Int.ofNat 234201895198203, Int.ofNat 58743465590398,
    Int.negSucc 106184268590597, Int.negSucc 42076513380853, Int.ofNat 42869741416699, Int.ofNat 31282088689460, Int.negSucc 12914454545520, Int.negSucc 20137806890517, Int.ofNat 538921444184, Int.ofNat 10837548698184,
    Int.ofNat 3143181943469, Int.negSucc 4874764361670, Int.negSucc 3290764624858, Int.ofNat 1822158536808, Int.ofNat 2501473158876, Int.negSucc 584976226609, Int.negSucc 1732294277593, Int.ofNat 252007200575,
    Int.ofNat 1163500257656, Int.negSucc 291694274816, Int.negSucc 710338209659, Int.ofNat 417851397527, Int.ofNat 258619173598, Int.negSucc 390320932909, Int.ofNat 96414020553, Int.ofNat 149633810341,
    Int.negSucc 144929687793, Int.ofNat 39813754035, Int.ofNat 18110240867, Int.negSucc 33799961121, Int.ofNat 18994354523, Int.negSucc 4668566666, Int.ofNat 476070948, Int.ofNat 1913401877,
    Int.negSucc 750200529, Int.ofNat 553841282, Int.negSucc 132128146, Int.ofNat 61155188, Int.negSucc 10184580, Int.ofNat 3658313, Int.negSucc 454724, Int.ofNat 139998,
    Int.negSucc 21723, Int.ofNat 5202, Int.negSucc 2146, Int.ofNat 289, Int.negSucc 191, Int.ofNat 14, Int.negSucc 10, Int.ofNat 0
],
  [
    Int.ofNat 6486982072648535, Int.negSucc 13300749075129389, Int.ofNat 14213991153354604, Int.negSucc 15528752954620151, Int.ofNat 16891161397107937, Int.negSucc 17785771586356658, Int.ofNat 17536960418000069, Int.negSucc 15446589158278558,
    Int.ofNat 11024036720921684, Int.negSucc 4373779871144270, Int.negSucc 3436253755429628, Int.ofNat 10277897429647634, Int.negSucc 13508443123631432, Int.ofNat 11302930852633004, Int.negSucc 4205855882556288, Int.negSucc 4221624981060290,
    Int.ofNat 8964697752304107, Int.negSucc 7035455262732906, Int.ofNat 454078605892263, Int.ofNat 4869607266901471, Int.negSucc 4544404222056126, Int.ofNat 151079126421990, Int.ofNat 2858180424389959, Int.negSucc 1769168719727326,
    Int.negSucc 806054112255248, Int.ofNat 1344944447269217, Int.negSucc 27654280898204, Int.negSucc 698462577004874, Int.ofNat 163675353149015, Int.ofNat 323940173646771, Int.negSucc 111941479613034, Int.negSucc 154257528051907,
    Int.ofNat 50998180781302, Int.ofNat 77964671574870, Int.negSucc 13442859067270, Int.negSucc 39446008176081, Int.negSucc 3376212284879, Int.ofNat 18380406298866, Int.ofNat 7715325372416, Int.negSucc 7243128834630,
    Int.negSucc 6704041300558, Int.ofNat 2034357949390, Int.ofNat 4509607038138, Int.negSucc 28212922671, Int.negSucc 2770035441302, Int.negSucc 476298352500, Int.ofNat 1729171669986, Int.ofNat 381412027400,
    Int.negSucc 1163339341359, Int.negSucc 87953047007, Int.ofNat 795858478736, Int.negSucc 224329888929, Int.negSucc 404334682324, Int.ofNat 345031975139, Int.ofNat 19282373468, Int.negSucc 172840546556,
    Int.ofNat 117015987274, Int.negSucc 21128479388, Int.negSucc 35308715362, Int.ofNat 29848448848, Int.negSucc 13465825108, Int.ofNat 3718567116, Int.ofNat 1890048583, Int.negSucc 1047614854,
    Int.ofNat 1002643172, Int.negSucc 270355876, Int.ofNat 137205207, Int.negSucc 25029644, Int.ofNat 9436756, Int.negSucc 1223906, Int.ofNat 387887, Int.negSucc 50109,
    Int.ofNat 13465, Int.negSucc 4525, Int.ofNat 721, Int.negSucc 463, Int.ofNat 41, Int.negSucc 29, Int.ofNat 1, Int.negSucc 1
],
  [
    Int.negSucc 5337818337448084, Int.ofNat 10479481324449579, Int.negSucc 9849135513916233, Int.ofNat 8689469117716098, Int.negSucc 6860764605118092, Int.ofNat 4257577807334597, Int.negSucc 877630120053134, Int.negSucc 3044212123239114,
    Int.ofNat 6952710501367046, Int.negSucc 9937127197851359, Int.ofNat 10914460080686013, Int.negSucc 9046474450740949, Int.ofNat 4365148315892935, Int.ofNat 1740155883706508, Int.negSucc 6690241367898521, Int.ofNat 7880583668144399,
    Int.negSucc 4537688364547514, Int.negSucc 1126247359592966, Int.ofNat 4959379946809173, Int.negSucc 4186479206667111, Int.ofNat 151079126421990, Int.ofNat 2863601408995827, Int.negSucc 2190510342083262, Int.negSucc 455075858175672,
    Int.ofNat 1611524229296827, Int.negSucc 495948025428748, Int.negSucc 720899413001932, Int.ofNat 507139930868589, Int.ofNat 250522154429366, Int.negSucc 311443641748353, Int.negSucc 84596572600915, Int.ofNat 163865827135132,
    Int.ofNat 38954606176138, Int.negSucc 81131689046655, Int.negSucc 26195364319154, Int.ofNat 37034458279398, Int.ofNat 19211331273895, Int.negSucc 14142381129817, Int.negSucc 12947149678709, Int.ofNat 3443001686402,
    Int.ofNat 7781925335479, Int.ofNat 595307998668, Int.negSucc 4272941230601, Int.negSucc 1563721686187, Int.ofNat 2297797963499, Int.ofNat 1414671378408, Int.negSucc 1359376721114, Int.negSucc 978848548933,
    Int.ofNat 967931476653, Int.ofNat 507978304814, Int.negSucc 764888946427, Int.negSucc 52812587202, Int.ofNat 477604505933, Int.negSucc 230465440157, Int.negSucc 95390617111, Int.ofNat 185173306271,
    Int.negSucc 90746806661, Int.negSucc 13633510047, Int.ofNat 35688491984, Int.negSucc 26395591543, Int.ofNat 10284393946, Int.ofNat 366146019, Int.negSucc 1061407107, Int.ofNat 1631685874,
    Int.negSucc 507307099, Int.ofNat 287552677, Int.negSucc 57786864, Int.ofNat 23015351, Int.negSucc 3182892, Int.ofNat 1035452, Int.negSucc 119353, Int.ofNat 34527,
    Int.negSucc 9061, Int.ofNat 1710, Int.negSucc 1048, Int.ofNat 108, Int.negSucc 76, Int.ofNat 4, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 1938699329747195, Int.ofNat 4055775305449245, Int.negSucc 4581137017346949, Int.ofNat 5389843406966833, Int.negSucc 6376267982394944, Int.ofNat 7343393250916167, Int.negSucc 8019304339007920, Int.ofNat 8044432705981985,
    Int.negSucc 7069865349935460, Int.ofNat 4870302480599984, Int.negSucc 1565882986497767, Int.negSucc 2225334121320968, Int.ofNat 5368159961651619, Int.negSucc 6555775559645503, Int.ofNat 5004785794100548, Int.negSucc 1208050776368879,
    Int.negSucc 2856767971601186, Int.ofNat 4696217357178295, Int.negSucc 3116191882360905, Int.negSucc 444830481947519, Int.ofNat 2858180424389959, Int.negSucc 2190510342083262, Int.negSucc 309647876091926, Int.ofNat 1702254149793625,
    Int.negSucc 841817258601690, Int.negSucc 614291412261740, Int.ofNat 782532145341953, Int.ofNat 57087530997246, Int.negSucc 450262326313691, Int.ofNat 81267992004153, Int.ofNat 220775148605405, Int.negSucc 70561568235193,
    Int.negSucc 109781439212995, Int.ofNat 36505599441502, Int.ofNat 59542114281174, Int.negSucc 12201990820251, Int.negSucc 33229368606921, Int.ofNat 128295487928, Int.ofNat 17433563244537, Int.ofNat 3918680788394,
    Int.negSucc 8199080486618, Int.negSucc 4140085901529, Int.ofNat 3430092195709, Int.ofNat 3180752730261, Int.negSucc 1348529660472, Int.negSucc 2182979871986, Int.ofNat 636477790113, Int.ofNat 1421273137041,
    Int.negSucc 512852592845, Int.negSucc 830590371185, Int.ofNat 560326304089, Int.ofNat 287285062042, Int.negSucc 476079103710, Int.ofNat 117996171668, Int.ofNat 180919663746, Int.negSucc 171067455293,
    Int.ofNat 42463431155, Int.ofNat 25452946428, Int.negSucc 39929469007, Int.ofNat 20806312258, Int.negSucc 4099216961, Int.negSucc 187364393, Int.ofNat 2318699179, Int.negSucc 862914851,
    Int.ofNat 561599467, Int.negSucc 125126261, Int.ofNat 53034240, Int.negSucc 7914966, Int.ofNat 2648846, Int.negSucc 291525, Int.ofNat 87609, Int.negSucc 17487,
    Int.ofNat 3893, Int.negSucc 2220, Int.ofNat 266, Int.negSucc 191, Int.ofNat 12, Int.negSucc 8, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2528692160860040, Int.negSucc 5002762548306684, Int.ofNat 4825613602777234, Int.negSucc 4474824625969201, Int.ofNat 3883759536603242, Int.negSucc 2971782161762495, Int.ofNat 1692847881854864, Int.negSucc 60261014725669,
    Int.negSucc 1776147618433455, Int.ofNat 3517051912774113, Int.negSucc 4695940443540082, Int.ofNat 4821611445557823, Int.negSucc 3573994321035379, Int.ofNat 1125214984773927, Int.ofNat 1713326148679030, Int.negSucc 3649695188218145,
    Int.ofNat 3580680319079852, Int.negSucc 1461972420576133, Int.negSucc 1324122967677934, Int.ofNat 2731215043254942, Int.negSucc 1769168719727326, Int.negSucc 455075858175672, Int.ofNat 1702254149793625, Int.negSucc 964107441445880,
    Int.negSucc 511975869253924, Int.ofNat 933479450041657, Int.negSucc 152809537936635, Int.negSucc 497359268258232, Int.ofNat 269521088077650, Int.ofNat 197619270259237, Int.negSucc 195938250109769, Int.negSucc 70722719058571,
    Int.ofNat 112563283953867, Int.ofNat 31750679949457, Int.negSucc 57712040370877, Int.negSucc 21279045250262, Int.ofNat 26746506240005, Int.ofNat 15981524295375, Int.negSucc 10752716083702, Int.negSucc 11016438367070,
    Int.ofNat 3349603656021, Int.ofNat 6835351876991, Int.negSucc 438216232996, Int.negSucc 4008597984699, Int.negSucc 384068337624, Int.ofNat 2385119465361, Int.ofNat 364396457116, Int.negSucc 1516832983509,
    Int.negSucc 64172631283, Int.ofNat 989813727927, Int.negSucc 273023755807, Int.negSucc 499889429782, Int.ofNat 405982283082, Int.ofNat 42251029352, Int.negSucc 213157279948, Int.ofNat 129790813234,
    Int.negSucc 13542363128, Int.negSucc 45434278531, Int.ofNat 33925975574, Int.negSucc 13035158576, Int.ofNat 2586712507, Int.ofNat 2680804300, Int.negSucc 1301118559, Int.ofNat 1018095498,
    Int.negSucc 253692271, Int.ofNat 115422908, Int.negSucc 18716432, Int.ofNat 6470894, Int.negSucc 716485, Int.ofNat 218826, Int.negSucc 33227, Int.ofNat 8587,
    Int.negSucc 4396, Int.ofNat 617, Int.negSucc 445, Int.ofNat 33, Int.negSucc 24, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def bx_LL_2_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 601205036961547, Int.negSucc 1274951230236223, Int.ofNat 1490149089534102, Int.negSucc 1831037767033770, Int.ofNat 2266226186793614, Int.negSucc 2734800360926370, Int.ofNat 3141526724633246, Int.negSucc 3353695366393923,
    Int.ofNat 3214909316626414, Int.negSucc 2591390294672507, Int.ofNat 1434603938904767, Int.ofNat 120553225734319, Int.negSucc 1716599921517514, Int.ofNat 2798714502156913, Int.negSucc 2839709490100713, Int.ofNat 1655225618245714,
    Int.ofNat 288083506884205, Int.negSucc 1939692971964591, Int.ofNat 2241769876978802, Int.negSucc 983570076533625, Int.negSucc 806054112255248, Int.ofNat 1611524229296827, Int.negSucc 841817258601690, Int.negSucc 511975869253924,
    Int.ofNat 976703512407200, Int.negSucc 283858387449834, Int.negSucc 483209797769487, Int.ofNat 416850656861267, Int.ofNat 120612901754230, Int.negSucc 287889414144490, Int.ofNat 15046290128418, Int.ofNat 158326666715246,
    Int.negSucc 36128683675974, Int.negSucc 82171141754531, Int.ofNat 23669064881364, Int.ofNat 43299339809757, Int.negSucc 9424004730542, Int.negSucc 23182031902484, Int.ofNat 1092691106741, Int.ofNat 12235433455411,
    Int.ofNat 2065698903717, Int.negSucc 6264960473417, Int.negSucc 2508261299977, Int.ofNat 3209715558018, Int.ofNat 1993640824786, Int.negSucc 1800431199119, Int.negSucc 1314498434322, Int.ofNat 1211547838462,
    Int.ofNat 688248956385, Int.negSucc 928622531676, Int.negSucc 124937148457, Int.ofNat 593503471737, Int.negSucc 236286208323, Int.negSucc 150687034929, Int.ofNat 218205127251, Int.negSucc 87592126441,
    Int.negSucc 29504017248, Int.ofNat 44606837484, Int.negSucc 27081542129, Int.ofNat 8589311402, Int.ofNat 1925235475, Int.negSucc 1653267910, Int.ofNat 1701887850, Int.negSucc 480521127,
    Int.ofNat 237201505, Int.negSucc 41980965, Int.ofNat 15066113, Int.negSucc 1735879, Int.ofNat 534176, Int.negSucc 63772, Int.ofNat 18531, Int.negSucc 8147,
    Int.ofNat 1347, Int.negSucc 975, Int.ofNat 85, Int.negSucc 61, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 960315563853727, Int.ofNat 1902973826357512, Int.negSucc 1847424838793323, Int.ofNat 1733792152106893, Int.negSucc 1538816026752362, Int.ofNat 1229660419867739, Int.negSucc 782732140015346, Int.ofNat 191336443536618,
    Int.ofNat 510767596730793, Int.negSucc 1230429094483611, Int.ofNat 1812724005436303, Int.negSucc 2053742431727155, Int.ofNat 1782328231809807, Int.negSucc 948218064918132, Int.negSucc 246940509454454, Int.ofNat 1354773606957725,
    Int.negSucc 1811697566235606, Int.ofNat 1296173043086826, Int.negSucc 49292440436646, Int.negSucc 1118667890514384, Int.ofNat 1344944447269217, Int.negSucc 495948025428748, Int.negSucc 614291412261740, Int.ofNat 933479450041657,
    Int.negSucc 283858387449834, Int.negSucc 468037327727963, Int.ofNat 493998810658228, Int.ofNat 39372020207294, Int.negSucc 334541829927285, Int.ofNat 110253798568910, Int.ofNat 161034614578019, Int.negSucc 110342053616811,
    Int.negSucc 67810072398466, Int.ofNat 75239951627522, Int.ofNat 30855358380385, Int.negSucc 43971435841283, Int.negSucc 17574408234822, Int.ofNat 22803164838478, Int.ofNat 11616209405494, Int.negSucc 10417664338162,
    Int.negSucc 7750632701275, Int.ofNat 4157911757755, Int.ofNat 4975884356395, Int.negSucc 1495908426691, Int.negSucc 3116875659700, Int.ofNat 620778527169, Int.ofNat 1935863781071, Int.negSucc 494153464850,
    Int.negSucc 1134257816353, Int.ofNat 591518492902, Int.ofNat 457596725831, Int.negSucc 552288987366, Int.ofNat 62509741543, Int.ofNat 248058426593, Int.negSucc 185115098397, Int.ofNat 21699550180,
    Int.ofNat 43114335697, Int.negSucc 44414289007, Int.ofNat 19022171678, Int.negSucc 1235791415, Int.negSucc 1510319217, Int.ofNat 2592929824, Int.negSucc 847152063, Int.ofNat 460119748,
    Int.negSucc 89239710, Int.ofNat 33403686, Int.negSucc 4081856, Int.ofNat 1265423, Int.negSucc 126329, Int.ofNat 39472, Int.negSucc 14156, Int.ofNat 2779,
    Int.negSucc 2005, Int.ofNat 202, Int.negSucc 149, Int.ofNat 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 264385177687457, Int.ofNat 555205992617068, Int.negSucc 624621838598639, Int.ofNat 740702333307572, Int.negSucc 884597139701098, Int.ofNat 1045619072758708, Int.negSucc 1184823176746421, Int.ofNat 1265946550556574,
    Int.negSucc 1228107989686805, Int.ofNat 1025155285065020, Int.negSucc 623679404204091, Int.ofNat 51471922037739, Int.ofNat 586575842667949, Int.negSucc 1103725384889744, Int.ofNat 1272775638249033, Int.negSucc 952702809722871,
    Int.ofNat 196520125835925, Int.ofNat 652079271857407, Int.negSucc 1112175864133990, Int.ofNat 850952144131984, Int.negSucc 27654280898204, Int.negSucc 720899413001932, Int.ofNat 782532145341953, Int.negSucc 152809537936635,
    Int.negSucc 483209797769487, Int.ofNat 493998810658228, Int.ofNat 4683806014414, Int.negSucc 350316602940133, Int.ofNat 183900203862815, Int.ofNat 139331658704910, Int.negSucc 168783586693016, Int.negSucc 26225500201274,
    Int.ofNat 108857257921161, Int.negSucc 7424603285704, Int.negSucc 63986367080993, Int.ofNat 8706649370323, Int.ofNat 36947245741514, Int.negSucc 3458641604973, Int.negSucc 20763117562100, Int.negSucc 179208920723,
    Int.ofNat 11175433963665, Int.ofNat 1495110903210, Int.negSucc 5873630457386, Int.negSucc 1495377474595, Int.ofNat 3196303866753, Int.ofNat 1006646267976, Int.negSucc 1920439734333, Int.negSucc 421495564423,
    Int.ofNat 1253703101048, Int.negSucc 116451846888, Int.negSucc 696840888592, Int.ofNat 399833381401, Int.ofNat 148496202234, Int.negSucc 267491204713, Int.ofNat 113409351134, Int.ofNat 16148525420,
    Int.negSucc 59019124028, Int.ofNat 34040098879, Int.negSucc 8470120753, Int.negSucc 110896604, Int.ofNat 3520535991, Int.negSucc 1381478093, Int.ofNat 841883786, Int.negSucc 179762257,
    Int.ofNat 70515544, Int.negSucc 9227944, Int.ofNat 2892529, Int.negSucc 259937, Int.ofNat 83458, Int.negSucc 23130, Int.ofNat 5426, Int.negSucc 3869,
    Int.ofNat 453, Int.negSucc 339, Int.ofNat 19, Int.negSucc 13, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 297838756588516, Int.negSucc 589164737459339, Int.ofNat 564027590183223, Int.negSucc 519327124114414, Int.ofNat 443142779680021, Int.negSucc 331514972767939, Int.ofNat 172020263775408, Int.ofNat 30564281186619,
    Int.negSucc 271804016116758, Int.ofNat 515697930244229, Int.negSucc 718852738434628, Int.ofNat 806860879061305, Int.negSucc 720599266533074, Int.ofNat 424181526244034, Int.ofNat 33529987284024, Int.negSucc 510735947891660,
    Int.ofNat 796073316332347, Int.negSucc 705362000396573, Int.ofNat 237968375071075, Int.ofNat 365414276018796, Int.negSucc 698462577004874, Int.ofNat 507139930868589, Int.ofNat 57087530997246, Int.negSucc 497359268258232,
    Int.ofNat 416850656861267, Int.ofNat 39372020207294, Int.negSucc 350316602940133, Int.ofNat 211950773690940, Int.ofNat 120131555885970, Int.negSucc 205945461929421, Int.ofNat 17551743525992, Int.ofNat 122518009607982,
    Int.negSucc 52534343654566, Int.negSucc 60939874131751, Int.ofNat 43191022176171, Int.ofNat 31007819398293, Int.negSucc 26360451716980, Int.negSucc 17750063428926, Int.ofNat 13860031768402, Int.ofNat 10874703345681,
    Int.negSucc 6662324815718, Int.negSucc 6653690070229, Int.ofNat 3124629646325, Int.ofNat 3988237908835, Int.negSucc 1638407084544, Int.negSucc 2335562220124, Int.ofNat 1128653180150, Int.ofNat 1261755337700,
    Int.negSucc 969025802688, Int.negSucc 443464032212, Int.ofNat 726065044541, Int.negSucc 121332823415, Int.negSucc 271152551513, Int.ofNat 230846009072, Int.negSucc 48547820926, Int.negSucc 59812092624,
    Int.ofNat 51421137660, Int.negSucc 21356848916, Int.ofNat 3713104737, Int.ofNat 4048226811, Int.negSucc 2060904529, Int.ofNat 1451209212, Int.negSucc 343206712, Int.ofNat 141777298,
    Int.negSucc 19960145, Int.ofNat 6354480, Int.negSucc 549005, Int.ofNat 175336, Int.negSucc 35785, Int.ofNat 10068, Int.negSucc 7002, Int.ofNat 957,
    Int.negSucc 730, Int.ofNat 47, Int.negSucc 34, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 146442473141963, Int.negSucc 299341928215820, Int.ofNat 318185941557852, Int.negSucc 347260961221245, Int.ofNat 383134881887607, Int.negSucc 418442513126199, Int.ofNat 444533466049093, Int.negSucc 445947100456067,
    Int.ofNat 409218075882628, Int.negSucc 315990881888589, Int.ofNat 162460557602014, Int.ofNat 47184989432461, Int.negSucc 274452701170911, Int.ofNat 462543065345768, Int.negSucc 530279490441236, Int.ofNat 419875182564110,
    Int.negSucc 131911337766115, Int.negSucc 234322693675201, Int.ofNat 493988550489065, Int.negSucc 479765524607523, Int.ofNat 163675353149015, Int.ofNat 250522154429366, Int.negSucc 450262326313691, Int.ofNat 269521088077650,
    Int.ofNat 120612901754230, Int.negSucc 334541829927285, Int.ofNat 183900203862815, Int.ofNat 120131555885970, Int.negSucc 219071166199676, Int.ofNat 43826316162862, Int.ofNat 126833537690647, Int.negSucc 87268221294019,
    Int.negSucc 45935331484239, Int.ofNat 70896150575807, Int.ofNat 9030918957571, Int.negSucc 44947344775822, Int.ofNat 378833621099, Int.ofNat 25891440938414, Int.negSucc 424467485405, Int.negSucc 14386994248191,
    Int.negSucc 656231592074, Int.ofNat 7940178475776, Int.ofNat 967608957726, Int.negSucc 4486121468396, Int.negSucc 684209848744, Int.ofNat 2666882426793, Int.ofNat 191029266998, Int.negSucc 1626545192862,
    Int.ofNat 294517205472, Int.ofNat 817577803626, Int.negSucc 522890035841, Int.negSucc 128105345922, Int.ofNat 331358288334, Int.negSucc 154088794791, Int.negSucc 31919699714, Int.ofNat 65224195999,
    Int.negSucc 40478202955, Int.ofNat 11441556968, Int.ofNat 3356380016, Int.negSucc 2753239828, Int.ofNat 2351878072, Int.negSucc 621185617, Int.ofNat 271647308, Int.negSucc 41228014,
    Int.ofNat 13384042, Int.negSucc 1164855, Int.ofNat 364697, Int.negSucc 53117, Int.ofNat 17837, Int.negSucc 11867, Int.ofNat 1912, Int.negSucc 1484,
    Int.ofNat 111, Int.negSucc 82, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 61112998264204, Int.ofNat 119263130210604, Int.negSucc 106838871892718, Int.ofNat 86862985629963, Int.negSucc 55128083654660, Int.ofNat 12317098536380, Int.ofNat 43665522902691, Int.negSucc 110697279479237,
    Int.ofNat 183042748869415, Int.negSucc 251992126628792, Int.ofNat 298039701264316, Int.negSucc 305281961451596, Int.ofNat 248569577264641, Int.negSucc 126830019876665, Int.negSucc 51805778279291, Int.ofNat 232884603768564,
    Int.negSucc 348772967086447, Int.ofNat 325531933200195, Int.negSucc 143831584156981, Int.negSucc 121363067429697, Int.ofNat 323940173646771, Int.negSucc 311443641748353, Int.ofNat 81267992004153, Int.ofNat 197619270259237,
    Int.negSucc 287889414144490, Int.ofNat 110253798568910, Int.ofNat 139331658704910, Int.negSucc 205945461929421, Int.ofNat 43826316162862, Int.ofNat 128031493550891, Int.negSucc 104803158100430, Int.negSucc 33531291582237,
    Int.ofNat 85859481731532, Int.negSucc 14301843453851, Int.negSucc 52209503407524, Int.ofNat 24086151129115, Int.ofNat 28736381616314, Int.negSucc 18357966968984, Int.negSucc 15818815211202, Int.ofNat 10708308602432,
    Int.ofNat 8966696091059, Int.negSucc 5544725792316, Int.negSucc 5159570316456, Int.ofNat 2912634965086, Int.ofNat 2913504485121, Int.negSucc 1790968992550, Int.negSucc 1484737544857, Int.ofNat 1323407726578,
    Int.ofNat 456712611930, Int.negSucc 910553884392, Int.ofNat 196482480794, Int.ofNat 347666256523, Int.negSucc 285143639366, Int.ofNat 38925562556, Int.ofNat 65170026150, Int.negSucc 64169148819,
    Int.ofNat 24529818145, Int.ofNat 175928683, Int.negSucc 3139555785, Int.ofNat 3571514024, Int.negSucc 1065945897, Int.ofNat 496349189, Int.negSucc 81290375, Int.ofNat 26993625,
    Int.negSucc 2432513, Int.ofNat 746147, Int.negSucc 77358, Int.ofNat 30380, Int.negSucc 18800, Int.ofNat 3606, Int.negSucc 2849, Int.ofNat 247,
    Int.negSucc 185, Int.ofNat 5, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 74097629644305, Int.ofNat 146884686219185, Int.negSucc 151616154861448, Int.ofNat 152609991746656, Int.negSucc 157322799540869, Int.ofNat 154560404906438, Int.negSucc 150036027693061, Int.ofNat 131472835691787,
    Int.negSucc 102975745034505, Int.ofNat 54554853606091, Int.ofNat 7920036615882, Int.negSucc 83236246566680, Int.ofNat 156806157635171, Int.negSucc 207525035483004, Int.ofNat 214843658538169, Int.negSucc 154261382463058,
    Int.ofNat 36011946828715, Int.ofNat 115283194851536, Int.negSucc 226008950525762, Int.ofNat 234201895198203, Int.negSucc 111941479613034, Int.negSucc 84596572600915, Int.ofNat 220775148605405, Int.negSucc 195938250109769,
    Int.ofNat 15046290128418, Int.ofNat 161034614578019, Int.negSucc 168783586693016, Int.ofNat 17551743525992, Int.ofNat 126833537690647, Int.negSucc 104803158100430, Int.negSucc 29343821271377, Int.ofNat 91093603064913,
    Int.negSucc 28508644117888, Int.negSucc 50437200000939, Int.ofNat 41773620219514, Int.ofNat 22122102815358, Int.negSucc 33812261513481, Int.negSucc 9030199818288, Int.ofNat 21757690187518, Int.ofNat 4043257745797,
    Int.negSucc 12439681528267, Int.negSucc 2051570934418, Int.ofNat 6807215194980, Int.ofNat 958510374528, Int.negSucc 3784312457187, Int.negSucc 167540214749, Int.ofNat 2154440676884, Int.negSucc 428629138674,
    Int.negSucc 1055167934489, Int.ofNat 663564052546, Int.ofNat 206877645889, Int.negSucc 401971178954, Int.ofNat 159175978237, Int.ofNat 37592267472, Int.negSucc 87285378046, Int.ofNat 43795722687,
    Int.negSucc 7156644963, Int.negSucc 2635843802, Int.ofNat 5054172686, Int.negSucc 1734007849, Int.ofNat 865548402, Int.negSucc 153070697, Int.ofNat 52110028, Int.negSucc 4928363,
    Int.ofNat 1490654, Int.negSucc 114093, Int.ofNat 50194, Int.negSucc 27771, Int.ofNat 6419, Int.negSucc 5162, Int.ofNat 521, Int.negSucc 396,
    Int.ofNat 14, Int.negSucc 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7259305716793, Int.ofNat 16636263025488, Int.negSucc 20959288980662, Int.ofNat 29796538835755, Int.negSucc 40499984956294, Int.ofNat 56037729623227, Int.negSucc 71772323170561, Int.ofNat 90989646200285,
    Int.negSucc 105399683951946, Int.ofNat 117660478872503, Int.negSucc 115333599253999, Int.ofNat 100771095873735, Int.negSucc 62152395026169, Int.ofNat 7102674514867, Int.ofNat 62330621049165, Int.negSucc 124778819650342,
    Int.ofNat 156623115378416, Int.negSucc 136857885660647, Int.ofNat 54366249754131, Int.ofNat 58743465590398, Int.negSucc 154257528051907, Int.ofNat 163865827135132, Int.negSucc 70561568235193, Int.negSucc 70722719058571,
    Int.ofNat 158326666715246, Int.negSucc 110342053616811, Int.negSucc 26225500201274, Int.ofNat 122518009607982, Int.negSucc 87268221294019, Int.negSucc 33531291582237, Int.ofNat 91093603064913, Int.negSucc 32723055627249,
    Int.negSucc 46825646142704, Int.ofNat 49591124125605, Int.ofNat 11813410842149, Int.negSucc 40701747499165, Int.ofNat 2776129421609, Int.ofNat 26698750626420, Int.negSucc 5497664502713, Int.negSucc 15597361948171,
    Int.ofNat 4395574580897, Int.ofNat 8538369371035, Int.negSucc 3009512238637, Int.negSucc 4476802931775, Int.ofNat 2145742719705, Int.ofNat 2168199763497, Int.negSucc 1655012930026, Int.negSucc 725278621107,
    Int.ofNat 1139333356442, Int.negSucc 137872916813, Int.negSucc 442838658105, Int.ofNat 319606452022, Int.negSucc 31549343350, Int.negSucc 100580865528, Int.ofNat 68616390158, Int.negSucc 20462567137,
    Int.negSucc 344235331, Int.ofNat 6602674814, Int.negSucc 2673088913, Int.ofNat 1441705066, Int.negSucc 275477320, Int.ofNat 96297530, Int.negSucc 9608601, Int.ofNat 2889161,
    Int.negSucc 175824, Int.ofNat 81319, Int.negSucc 38121, Int.ofNat 10779, Int.negSucc 8826, Int.ofNat 1041, Int.negSucc 806, Int.ofNat 33,
    Int.negSucc 24, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 26978207562721, Int.negSucc 52776317740171, Int.ofNat 52368120197679, Int.negSucc 49310533334878, Int.ofNat 46046429062043, Int.negSucc 39328092022016, Int.ofNat 30548874621736, Int.negSucc 17448333482913,
    Int.ofNat 373731570339, Int.ofNat 20338034232352, Int.negSucc 44437050680298, Int.ofNat 66638056257204, Int.negSucc 85170597541903, Int.ofNat 89319079773562, Int.negSucc 77179649970511, Int.ofNat 40609772484060,
    Int.ofNat 12608756433749, Int.negSucc 71185207169218, Int.ofNat 110860043295483, Int.negSucc 106184268590597, Int.ofNat 50998180781302, Int.ofNat 38954606176138, Int.negSucc 109781439212995, Int.ofNat 112563283953867,
    Int.negSucc 36128683675974, Int.negSucc 67810072398466, Int.ofNat 108857257921161, Int.negSucc 52534343654566, Int.negSucc 45935331484239, Int.ofNat 85859481731532, Int.negSucc 28508644117888, Int.negSucc 46825646142704,
    Int.ofNat 51233217517689, Int.ofNat 4647974742408, Int.negSucc 40552233320718, Int.ofNat 14117653557165, Int.ofNat 24227056316884, Int.negSucc 15962297430558, Int.negSucc 12747033228596, Int.ofNat 11907114453283,
    Int.ofNat 6265510244118, Int.negSucc 7650539017481, Int.negSucc 2799221504712, Int.ofNat 4675089530543, Int.ofNat 897393987208, Int.negSucc 2785838551230, Int.ofNat 204487852477, Int.ofNat 1414450326868,
    Int.negSucc 675801750466, Int.negSucc 337401915841, Int.ofNat 490514854567, Int.negSucc 151971791554, Int.negSucc 91320307225, Int.ofNat 96179771977, Int.negSucc 41291540081, Int.ofNat 4927006501,
    Int.ofNat 7825899689, Int.negSucc 3902413294, Int.ofNat 2295723338, Int.negSucc 474245826, Int.ofNat 170421175, Int.negSucc 17957085, Int.ofNat 5405843, Int.negSucc 286838,
    Int.ofNat 130606, Int.negSucc 48419, Int.ofNat 17061, Int.negSucc 14216, Int.ofNat 1980, Int.negSucc 1559, Int.ofNat 74, Int.negSucc 55,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16335227927504, Int.negSucc 34189174662913, Int.ofNat 34493261504018, Int.negSucc 37634833277693, Int.ofNat 39359545546601, Int.negSucc 43146618794736, Int.ofNat 44919722371317, Int.negSucc 46953864891815,
    Int.ofNat 45745786909118, Int.negSucc 41666746907543, Int.ofNat 32826471225528, Int.negSucc 17726494996387, Int.negSucc 1669665649215, Int.ofNat 26772699305986, Int.negSucc 49004938469694, Int.ofNat 66769780678748,
    Int.negSucc 66966843928141, Int.ofNat 48085713137910, Int.negSucc 7854303883876, Int.negSucc 42076513380853, Int.ofNat 77964671574870, Int.negSucc 81131689046655, Int.ofNat 36505599441502, Int.ofNat 31750679949457,
    Int.negSucc 82171141754531, Int.ofNat 75239951627522, Int.negSucc 7424603285704, Int.negSucc 60939874131751, Int.ofNat 70896150575807, Int.negSucc 14301843453851, Int.negSucc 50437200000939, Int.ofNat 49591124125605,
    Int.ofNat 4647974742408, Int.negSucc 39412949414669, Int.ofNat 20726049726626, Int.ofNat 18525031598071, Int.negSucc 23961604789700, Int.negSucc 5278840331833, Int.ofNat 17971313925784, Int.ofNat 2673721748,
    Int.negSucc 11250548195714, Int.ofNat 1463456786581, Int.ofNat 6381442845571, Int.negSucc 1725833263368, Int.negSucc 3280386794312, Int.ofNat 1675466512132, Int.ofNat 1266927159086, Int.negSucc 1324624733749,
    Int.negSucc 28568138697, Int.ofNat 623803233413, Int.negSucc 324163378561, Int.negSucc 45466590671, Int.ofNat 121159311130, Int.negSucc 70374817441, Int.ofNat 14540677284, Int.ofNat 8114852364,
    Int.negSucc 5389618072, Int.ofNat 3498014407, Int.negSucc 781686172, Int.ofNat 288998808, Int.negSucc 32123325, Int.ofNat 9732110, Int.negSucc 488473, Int.ofNat 209675,
    Int.negSucc 56615, Int.ofNat 25420, Int.negSucc 21538, Int.ofNat 3576, Int.negSucc 2869, Int.ofNat 158, Int.negSucc 118, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3039626778585, Int.ofNat 7376268677117, Int.negSucc 4485246946196, Int.ofNat 4218591133537, Int.ofNat 574198546438, Int.negSucc 2630924978889, Int.ofNat 9609021087804, Int.negSucc 13554029233282,
    Int.ofNat 22183093255459, Int.negSucc 27032789940812, Int.ofNat 34565780626516, Int.negSucc 36850354367027, Int.ofNat 37202186789625, Int.negSucc 30839689693807, Int.ofNat 17099184693855, Int.ofNat 1093580475477,
    Int.negSucc 25927132869228, Int.ofNat 43562664681414, Int.negSucc 54437371988916, Int.ofNat 42869741416699, Int.negSucc 13442859067270, Int.negSucc 26195364319154, Int.ofNat 59542114281174, Int.negSucc 57712040370877,
    Int.ofNat 23669064881364, Int.ofNat 30855358380385, Int.negSucc 63986367080993, Int.ofNat 43191022176171, Int.ofNat 9030918957571, Int.negSucc 52209503407524, Int.ofNat 41773620219514, Int.ofNat 11813410842149,
    Int.negSucc 40552233320718, Int.ofNat 20726049726626, Int.ofNat 15681689426941, Int.negSucc 28016420701085, Int.ofNat 2406840381138, Int.ofNat 21437332775144, Int.negSucc 8160455234696, Int.negSucc 12819076572600,
    Int.ofNat 7470656272606, Int.ofNat 6541063527943, Int.negSucc 5305092258244, Int.negSucc 2739802983785, Int.ofNat 3448368818834, Int.ofNat 548858347928, Int.negSucc 1947751519568, Int.ofNat 504847245445,
    Int.ofNat 663742476958, Int.negSucc 536476261056, Int.ofNat 48796770671, Int.ofNat 136178184128, Int.negSucc 107127451137, Int.ofNat 29794584865, Int.ofNat 6674369244, Int.negSucc 7031170712,
    Int.ofNat 5105263035, Int.negSucc 1234663247, Int.ofNat 469904118, Int.negSucc 54998810, Int.ofNat 16824491, Int.negSucc 843149, Int.ofNat 337451, Int.negSucc 60626,
    Int.ofNat 35599, Int.negSucc 30611, Int.ofNat 6139, Int.negSucc 5021, Int.ofNat 321, Int.negSucc 243, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9583528640703, Int.ofNat 20007050110200, Int.negSucc 19187256736828, Int.ofNat 19705548972162, Int.negSucc 18861341409031, Int.ofNat 18290174486554, Int.negSucc 16977868403575, Int.ofNat 14120199922511,
    Int.negSucc 11538946097883, Int.ofNat 5112294272003, Int.negSucc 553247823602, Int.negSucc 9577603219505, Int.ofNat 15360550924907, Int.negSucc 25804383098335, Int.ofNat 28547289084281, Int.negSucc 30756539130908,
    Int.ofNat 23279960009474, Int.negSucc 8934765101466, Int.negSucc 9163158939447, Int.ofNat 31282088689460, Int.negSucc 39446008176081, Int.ofNat 37034458279398, Int.negSucc 12201990820251, Int.negSucc 21279045250262,
    Int.ofNat 43299339809757, Int.negSucc 43971435841283, Int.ofNat 8706649370323, Int.ofNat 31007819398293, Int.negSucc 44947344775822, Int.ofNat 24086151129115, Int.ofNat 22122102815358, Int.negSucc 40701747499165,
    Int.ofNat 14117653557165, Int.ofNat 18525031598071, Int.negSucc 28016420701085, Int.ofNat 5629463953577, Int.ofNat 22744717937850, Int.negSucc 14989328195033, Int.negSucc 12679157595882, Int.ofNat 13629796574268,
    Int.ofNat 5205570889748, Int.negSucc 9131066385343, Int.negSucc 1131639568685, Int.ofNat 5195508053392, Int.negSucc 739148492533, Int.negSucc 2401602187994, Int.ofNat 1234397213773, Int.ofNat 564541136078,
    Int.negSucc 766172289136, Int.ofNat 197106212724, Int.ofNat 133241644164, Int.negSucc 149416071877, Int.ofNat 51600803920, Int.ofNat 2630123936, Int.negSucc 8645909561, Int.ofNat 7144859435,
    Int.negSucc 1870309968, Int.ofNat 733063474, Int.negSucc 90158743, Int.ofNat 27902074, Int.negSucc 1435117, Int.ofNat 542612, Int.negSucc 59348, Int.ofNat 46771,
    Int.negSucc 40669, Int.ofNat 10010, Int.negSucc 8355, Int.ofNat 624, Int.negSucc 480, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4521196109375, Int.ofNat 6669287737409, Int.negSucc 9761516861861, Int.ofNat 8020936624492, Int.negSucc 11810328202635, Int.ofNat 10553386059308, Int.negSucc 14715830535780, Int.ofNat 13640582295177,
    Int.negSucc 17226493965511, Int.ofNat 15689370014722, Int.negSucc 16848860593764, Int.ofNat 13784459832779, Int.negSucc 10125921190295, Int.ofNat 4663066889120, Int.ofNat 4718794612423, Int.negSucc 11196854032405,
    Int.ofNat 21807997820174, Int.negSucc 23231991978131, Int.ofNat 23762065937886, Int.negSucc 12914454545520, Int.negSucc 3376212284879, Int.ofNat 19211331273895, Int.negSucc 33229368606921, Int.ofNat 26746506240005,
    Int.negSucc 9424004730542, Int.negSucc 17574408234822, Int.ofNat 36947245741514, Int.negSucc 26360451716980, Int.ofNat 378833621099, Int.ofNat 28736381616314, Int.negSucc 33812261513481, Int.ofNat 2776129421609,
    Int.ofNat 24227056316884, Int.negSucc 23961604789700, Int.ofNat 2406840381138, Int.ofNat 22744717937850, Int.negSucc 17639207541121, Int.negSucc 12071738675683, Int.ofNat 18199264947554, Int.ofNat 3231320786298,
    Int.negSucc 12445098817054, Int.ofNat 1131249721963, Int.ofNat 6633719774034, Int.negSucc 2420333503196, Int.negSucc 2594787054995, Int.ofNat 2083838341722, Int.ofNat 309096661790, Int.negSucc 984938554593,
    Int.ofNat 395821178679, Int.ofNat 105962262729, Int.negSucc 193768828549, Int.ofNat 80150156510, Int.negSucc 4788665493, Int.negSucc 9990980640, Int.ofNat 9600586698, Int.negSucc 2719425516,
    Int.ofNat 1097890559, Int.negSucc 141587933, Int.ofNat 44375687, Int.negSucc 2366151, Int.ofNat 864805, Int.negSucc 53773, Int.ofNat 57541, Int.negSucc 50249,
    Int.ofNat 15496, Int.negSucc 13211, Int.ofNat 1161, Int.negSucc 908, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2752302269069, Int.negSucc 5881437041809, Int.ofNat 5142423230666, Int.negSucc 4880187117124, Int.ofNat 3930703504310, Int.negSucc 2629442312090, Int.ofNat 1545309011637, Int.ofNat 1208216569608,
    Int.negSucc 2319401359929, Int.ofNat 6622827758993, Int.negSucc 7410924478598, Int.ofNat 12424743919118, Int.negSucc 12003627906068, Int.ofNat 15304060663040, Int.negSucc 12235364713928, Int.ofNat 10257548567695,
    Int.negSucc 3799100368410, Int.negSucc 4796738499253, Int.ofNat 11471915925775, Int.negSucc 20137806890517, Int.ofNat 18380406298866, Int.negSucc 14142381129817, Int.ofNat 128295487928, Int.ofNat 15981524295375,
    Int.negSucc 23182031902484, Int.ofNat 22803164838478, Int.negSucc 3458641604973, Int.negSucc 17750063428926, Int.ofNat 25891440938414, Int.negSucc 18357966968984, Int.negSucc 9030199818288, Int.ofNat 26698750626420,
    Int.negSucc 15962297430558, Int.negSucc 5278840331833, Int.ofNat 21437332775144, Int.negSucc 14989328195033, Int.negSucc 12071738675683, Int.ofNat 19880536929085, Int.ofNat 1818477683890, Int.negSucc 14657308439216,
    Int.ofNat 3315506931846, Int.ofNat 7621067011710, Int.negSucc 4175853761679, Int.negSucc 2530683710447, Int.ofNat 2946083016945, Int.negSucc 78495214565, Int.negSucc 1167254270300, Int.ofNat 630968425610,
    Int.ofNat 52003323855, Int.negSucc 236061955851, Int.ofNat 114656927686, Int.negSucc 16018309720, Int.negSucc 10804598723, Int.ofNat 12403955613, Int.negSucc 3798206145, Int.ofNat 1579458327,
    Int.negSucc 213128665, Int.ofNat 67685660, Int.negSucc 3745223, Int.ofNat 1353061, Int.negSucc 47691, Int.ofNat 66194, Int.negSucc 57302, Int.ofNat 22745,
    Int.negSucc 19835, Int.ofNat 2071, Int.negSucc 1644, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4317529953520, Int.negSucc 6731420639041, Int.ofNat 8761606744808, Int.negSucc 6923606667234, Int.ofNat 9009061243935, Int.negSucc 7098533186471, Int.ofNat 8949732568027, Int.negSucc 6787172525960,
    Int.ofNat 7816082785393, Int.negSucc 5242447250915, Int.ofNat 4618229198698, Int.negSucc 1663724423257, Int.negSucc 1248027896535, Int.ofNat 4003508282135, Int.negSucc 8618415925275, Int.ofNat 9612598019872,
    Int.negSucc 13005041022143, Int.ofNat 10004925838624, Int.negSucc 7772352421934, Int.ofNat 538921444184, Int.ofNat 7715325372416, Int.negSucc 12947149678709, Int.ofNat 17433563244537, Int.negSucc 10752716083702,
    Int.ofNat 1092691106741, Int.ofNat 11616209405494, Int.negSucc 20763117562100, Int.ofNat 13860031768402, Int.negSucc 424467485405, Int.negSucc 15818815211202, Int.ofNat 21757690187518, Int.negSucc 5497664502713,
    Int.negSucc 12747033228596, Int.ofNat 17971313925784, Int.negSucc 8160455234696, Int.negSucc 12679157595882, Int.ofNat 18199264947554, Int.ofNat 1818477683890, Int.negSucc 15429689753160, Int.ofNat 4651579303590,
    Int.ofNat 8162398475053, Int.negSucc 5629246513658, Int.negSucc 2309489195484, Int.ofNat 3707844655155, Int.negSucc 532719456185, Int.negSucc 1298238983346, Int.ofNat 879752198453, Int.negSucc 25097469832,
    Int.negSucc 272514740364, Int.ofNat 153272126846, Int.negSucc 30936530412, Int.negSucc 10870950884, Int.ofNat 15434869455, Int.negSucc 5099725445, Int.ofNat 2183801520, Int.negSucc 307646121,
    Int.ofNat 99040762, Int.negSucc 5672366, Int.ofNat 2060064, Int.negSucc 47359, Int.ofNat 71237, Int.negSucc 59603, Int.ofNat 31612, Int.negSucc 28245,
    Int.ofNat 3543, Int.negSucc 2856, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 615377791323, Int.negSucc 1072657206603, Int.ofNat 1490888695001, Int.negSucc 1745763461524, Int.ofNat 2268901571558, Int.negSucc 3080340248989, Int.ofNat 3517259861542, Int.negSucc 4945882250402,
    Int.ofNat 5018043696532, Int.negSucc 6879220718164, Int.ofNat 6188222266504, Int.negSucc 7840507864416, Int.ofNat 5942608994341, Int.negSucc 6240150497890, Int.ofNat 2989307431359, Int.negSucc 855235011037,
    Int.negSucc 2867321798875, Int.ofNat 6899859548273, Int.negSucc 8511871129154, Int.ofNat 10837548698184, Int.negSucc 7243128834630, Int.ofNat 3443001686402, Int.ofNat 3918680788394, Int.negSucc 11016438367070,
    Int.ofNat 12235433455411, Int.negSucc 10417664338162, Int.negSucc 179208920723, Int.ofNat 10874703345681, Int.negSucc 14386994248191, Int.ofNat 10708308602432, Int.ofNat 4043257745797, Int.negSucc 15597361948171,
    Int.ofNat 11907114453283, Int.ofNat 2673721748, Int.negSucc 12819076572600, Int.ofNat 13629796574268, Int.ofNat 3231320786298, Int.negSucc 14657308439216, Int.ofNat 4651579303590, Int.ofNat 8329854449811,
    Int.negSucc 6451277594539, Int.negSucc 2084584975617, Int.ofNat 4271990629152, Int.negSucc 960515103624, Int.negSucc 1377352852669, Int.ofNat 1114258627130, Int.negSucc 115528672180, Int.negSucc 300651652582,
    Int.ofNat 193212587893, Int.negSucc 48715588950, Int.negSucc 10091811389, Int.ofNat 18532929396, Int.negSucc 6587164748, Int.ofNat 2903189924, Int.negSucc 426002176, Int.ofNat 139078166,
    Int.negSucc 8217903, Int.ofNat 3031861, Int.negSucc 59874, Int.ofNat 72122, Int.negSucc 55445, Int.ofNat 41509, Int.negSucc 38082, Int.ofNat 5815,
    Int.negSucc 4761, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 2230338810126, Int.ofNat 3413770742800, Int.negSucc 4363965226159, Int.ofNat 3190560728009, Int.negSucc 4003062433843, Int.ofNat 2638661475399, Int.negSucc 3176290441158, Int.ofNat 1574337411843,
    Int.negSucc 1608942244948, Int.negSucc 171673447705, Int.ofNat 869209328315, Int.negSucc 2534535115472, Int.ofNat 3953133544673, Int.negSucc 4856396406808, Int.ofNat 6382420073815, Int.negSucc 5614637978739,
    Int.ofNat 5898001966176, Int.negSucc 2944334389661, Int.ofNat 759307402873, Int.ofNat 3143181943469, Int.negSucc 6704041300558, Int.ofNat 7781925335479, Int.negSucc 8199080486618, Int.ofNat 3349603656021,
    Int.ofNat 2065698903717, Int.negSucc 7750632701275, Int.ofNat 11175433963665, Int.negSucc 6662324815718, Int.negSucc 656231592074, Int.ofNat 8966696091059, Int.negSucc 12439681528267, Int.ofNat 4395574580897,
    Int.ofNat 6265510244118, Int.negSucc 11250548195714, Int.ofNat 7470656272606, Int.ofNat 5205570889748, Int.negSucc 12445098817054, Int.ofNat 3315506931846, Int.ofNat 8162398475053, Int.negSucc 6451277594539,
    Int.negSucc 1991679964740, Int.ofNat 4570935455219, Int.negSucc 1265710028633, Int.negSucc 1415978502775, Int.ofNat 1306284532437, Int.negSucc 204658026921, Int.negSucc 319845647390, Int.ofNat 231092086398,
    Int.negSucc 67816688662, Int.negSucc 8541578705, Int.ofNat 21517313898, Int.negSucc 8190926982, Int.ofNat 3712564850, Int.negSucc 566039779, Int.ofNat 187498584, Int.negSucc 11399090,
    Int.ofNat 4294228, Int.negSucc 90557, Int.ofNat 69894, Int.negSucc 44432, Int.ofNat 51339, Int.negSucc 48502, Int.ofNat 9159, Int.negSucc 7617,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1434674208874, Int.ofNat 2795838557126, Int.negSucc 2973311600830, Int.ofNat 3066273769362, Int.negSucc 3250090954537, Int.ofNat 3533835692493, Int.negSucc 3578233895500, Int.ofNat 4010393156509,
    Int.negSucc 3712010601210, Int.ofNat 4134786274120, Int.negSucc 3263224404564, Int.ofNat 3373762013249, Int.negSucc 1796928643446, Int.ofNat 1234577284082, Int.ofNat 822902940129, Int.negSucc 2147016631406,
    Int.ofNat 3808437173820, Int.negSucc 5191186483030, Int.ofNat 5015942944468, Int.negSucc 4874764361670, Int.ofNat 2034357949390, Int.ofNat 595307998668, Int.negSucc 4140085901529, Int.ofNat 6835351876991,
    Int.negSucc 6264960473417, Int.ofNat 4157911757755, Int.ofNat 1495110903210, Int.negSucc 6653690070229, Int.ofNat 7940178475776, Int.negSucc 5544725792316, Int.negSucc 2051570934418, Int.ofNat 8538369371035,
    Int.negSucc 7650539017481, Int.ofNat 1463456786581, Int.ofNat 6541063527943, Int.negSucc 9131066385343, Int.ofNat 1131249721963, Int.ofNat 7621067011710, Int.negSucc 5629246513658, Int.negSucc 2084584975617,
    Int.ofNat 4570935455219, Int.negSucc 1376321623318, Int.negSucc 1429832187985, Int.ofNat 1432037976442, Int.negSucc 276152420075, Int.negSucc 331190421605, Int.ofNat 263384469837, Int.negSucc 86158921751,
    Int.negSucc 6482133026, Int.ofNat 24210127426, Int.negSucc 9811290010, Int.ofNat 4568420339, Int.negSucc 721866899, Int.ofNat 242762553, Int.negSucc 15157222, Int.ofNat 5838634,
    Int.negSucc 140379, Int.ofNat 67417, Int.negSucc 28063, Int.ofNat 59542, Int.negSucc 58159, Int.ofNat 13851, Int.negSucc 11705, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 651342464468, Int.negSucc 848719763571, Int.ofNat 1179956624682, Int.negSucc 592090439322, Int.ofNat 789447278247, Int.negSucc 52110640491, Int.ofNat 80185562949, Int.ofNat 790788135541,
    Int.negSucc 971427517192, Int.ofNat 1872797003681, Int.negSucc 2250990141255, Int.ofNat 2930749085057, Int.negSucc 3355747613311, Int.ofNat 3406149356776, Int.negSucc 3520819250118, Int.ofNat 2545822260015,
    Int.negSucc 1902683278607, Int.negSucc 32114589861, Int.ofNat 1480046679302, Int.negSucc 3290764624858, Int.ofNat 4509607038138, Int.negSucc 4272941230601, Int.ofNat 3430092195709, Int.negSucc 438216232996,
    Int.negSucc 2508261299977, Int.ofNat 4975884356395, Int.negSucc 5873630457386, Int.ofNat 3124629646325, Int.ofNat 967608957726, Int.negSucc 5159570316456, Int.ofNat 6807215194980, Int.negSucc 3009512238637,
    Int.negSucc 2799221504712, Int.ofNat 6381442845571, Int.negSucc 5305092258244, Int.negSucc 1131639568685, Int.ofNat 6633719774034, Int.negSucc 4175853761679, Int.negSucc 2309489195484, Int.ofNat 4271990629152,
    Int.negSucc 1265710028633, Int.negSucc 1429832187985, Int.ofNat 1475783866371, Int.negSucc 315958258954, Int.negSucc 336723747561, Int.ofNat 286920028332, Int.negSucc 101448006215, Int.negSucc 4323460780,
    Int.ofNat 26456874175, Int.negSucc 11327199855, Int.ofNat 5411114087, Int.negSucc 883743696, Int.ofNat 301950057, Int.negSucc 19339840, Int.ofNat 7611905, Int.negSucc 204716,
    Int.ofNat 68872, Int.negSucc 9769, Int.ofNat 64327, Int.negSucc 65345, Int.ofNat 20116, Int.negSucc 17279, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1202232143630, Int.negSucc 2358750221556, Int.ofNat 2415904208386, Int.negSucc 2400857080713, Int.ofNat 2419696933191, Int.negSucc 2423962716012, Int.ofNat 2322057536727, Int.negSucc 2299285324344,
    Int.ofNat 1968535956524, Int.negSucc 1836505971507, Int.ofNat 1180174337217, Int.negSucc 844402880056, Int.negSucc 133027692432, Int.ofNat 701268919016, Int.negSucc 1758078350153, Int.ofNat 2383764088822,
    Int.negSucc 2958647057106, Int.ofNat 3166146354160, Int.negSucc 2587573803856, Int.ofNat 1822158536808, Int.negSucc 28212922671, Int.negSucc 1563721686187, Int.ofNat 3180752730261, Int.negSucc 4008597984699,
    Int.ofNat 3209715558018, Int.negSucc 1495908426691, Int.negSucc 1495377474595, Int.ofNat 3988237908835, Int.negSucc 4486121468396, Int.ofNat 2912634965086, Int.ofNat 958510374528, Int.negSucc 4476802931775,
    Int.ofNat 4675089530543, Int.negSucc 1725833263368, Int.negSucc 2739802983785, Int.ofNat 5195508053392, Int.negSucc 2420333503196, Int.negSucc 2530683710447, Int.ofNat 3707844655155, Int.negSucc 960515103624,
    Int.negSucc 1415978502775, Int.ofNat 1432037976442, Int.negSucc 315958258954, Int.negSucc 338318297631, Int.ofNat 299322308698, Int.negSucc 111599729682, Int.negSucc 2533498483, Int.ofNat 28139056470,
    Int.negSucc 12610404717, Int.ofNat 6170904493, Int.negSucc 1038786837, Int.ofNat 360873491, Int.negSucc 23694553, Int.ofNat 9513451, Int.negSucc 274348, Int.ofNat 78500,
    Int.ofNat 5831, Int.ofNat 64068, Int.negSucc 68309, Int.ofNat 28070, Int.negSucc 24512, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 92923121306, Int.negSucc 356803155154, Int.ofNat 274659152812, Int.negSucc 537728050461, Int.ofNat 541061698785, Int.negSucc 891809450076, Int.ofNat 973706869904, Int.negSucc 1380844428567,
    Int.ofNat 1516011504302, Int.negSucc 1893819621895, Int.ofNat 2015053151986, Int.negSucc 2202677030845, Int.ofNat 2182909666699, Int.negSucc 1969018203378, Int.ofNat 1646844485713, Int.negSucc 895808033250,
    Int.ofNat 199969059488, Int.ofNat 906482462476, Int.negSucc 1730590884372, Int.ofNat 2501473158876, Int.negSucc 2770035441302, Int.ofNat 2297797963499, Int.negSucc 1348529660472, Int.negSucc 384068337624,
    Int.ofNat 1993640824786, Int.negSucc 3116875659700, Int.ofNat 3196303866753, Int.negSucc 1638407084544, Int.negSucc 684209848744, Int.ofNat 2913504485121, Int.negSucc 3784312457187, Int.ofNat 2145742719705,
    Int.ofNat 897393987208, Int.negSucc 3280386794312, Int.ofNat 3448368818834, Int.negSucc 739148492533, Int.negSucc 2594787054995, Int.ofNat 2946083016945, Int.negSucc 532719456185, Int.negSucc 1377352852669,
    Int.ofNat 1306284532437, Int.negSucc 276152420075, Int.negSucc 336723747561, Int.ofNat 299322308698, Int.negSucc 115157874338, Int.negSucc 1519965196, Int.ofNat 29177380841, Int.negSucc 13542757973,
    Int.ofNat 6777071362, Int.negSucc 1172514777, Int.ofNat 414487426, Int.negSucc 27881575, Int.ofNat 11402332, Int.negSucc 338541, Int.ofNat 98888, Int.ofNat 14333,
    Int.ofNat 57790, Int.negSucc 65699, Int.ofNat 37639, Int.negSucc 33426, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 793850746373, Int.ofNat 1549017827194, Int.negSucc 1564443488364, Int.ofNat 1506380260218, Int.negSucc 1475198462577, Int.ofNat 1383314789835, Int.negSucc 1264198972200, Int.ofNat 1109486663299,
    Int.negSucc 852827606782, Int.ofNat 603253194947, Int.negSucc 178798262160, Int.negSucc 172976821204, Int.ofNat 723721341612, Int.negSucc 1113105539703, Int.ofNat 1614867898821, Int.negSucc 1860403828105,
    Int.ofNat 1997651806142, Int.negSucc 1830597029948, Int.ofNat 1311292342897, Int.negSucc 584976226609, Int.negSucc 476298352500, Int.ofNat 1414671378408, Int.negSucc 2182979871986, Int.ofNat 2385119465361,
    Int.negSucc 1800431199119, Int.ofNat 620778527169, Int.ofNat 1006646267976, Int.negSucc 2335562220124, Int.ofNat 2666882426793, Int.negSucc 1790968992550, Int.negSucc 167540214749, Int.ofNat 2168199763497,
    Int.negSucc 2785838551230, Int.ofNat 1675466512132, Int.ofNat 548858347928, Int.negSucc 2401602187994, Int.ofNat 2083838341722, Int.negSucc 78495214565, Int.negSucc 1298238983346, Int.ofNat 1114258627130,
    Int.negSucc 204658026921, Int.negSucc 331190421605, Int.ofNat 286920028332, Int.negSucc 111599729682, Int.negSucc 1519965196, Int.ofNat 29528075382, Int.negSucc 14033561139, Int.ofNat 7168553980,
    Int.negSucc 1271015120, Int.ofNat 457563815, Int.negSucc 31509619, Int.ofNat 13113802, Int.negSucc 388909, Int.ofNat 129460, Int.ofNat 13178, Int.ofNat 45621,
    Int.negSucc 57051, Int.ofNat 48513, Int.negSucc 43825, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 314811795139, Int.ofNat 689807042039, Int.negSucc 684686104138, Int.ofNat 800947336341, Int.negSucc 843424843025, Int.ofNat 1007185963320, Int.negSucc 1080004079118, Int.ofNat 1263685777691,
    Int.negSucc 1331551755178, Int.ofNat 1476327101212, Int.negSucc 1477981920697, Int.ofNat 1489448620953, Int.negSucc 1342573027671, Int.ofNat 1115719879267, Int.negSucc 755185727008, Int.ofNat 252543688714,
    Int.ofNat 283800679306, Int.negSucc 910351410818, Int.ofNat 1383461123975, Int.negSucc 1732294277593, Int.ofNat 1729171669986, Int.negSucc 1359376721114, Int.ofNat 636477790113, Int.ofNat 364396457116,
    Int.negSucc 1314498434322, Int.ofNat 1935863781071, Int.negSucc 1920439734333, Int.ofNat 1128653180150, Int.ofNat 191029266998, Int.negSucc 1484737544857, Int.ofNat 2154440676884, Int.negSucc 1655012930026,
    Int.ofNat 204487852477, Int.ofNat 1266927159086, Int.negSucc 1947751519568, Int.ofNat 1234397213773, Int.ofNat 309096661790, Int.negSucc 1167254270300, Int.ofNat 879752198453, Int.negSucc 115528672180,
    Int.negSucc 319845647390, Int.ofNat 263384469837, Int.negSucc 101448006215, Int.negSucc 2533498483, Int.ofNat 29177380841, Int.negSucc 14033561139, Int.ofNat 7303935991, Int.negSucc 1323299019,
    Int.ofNat 485518083, Int.negSucc 34193398, Int.ofNat 14482414, Int.negSucc 422125, Int.ofNat 165882, Int.ofNat 2854, Int.ofNat 29023, Int.negSucc 43127,
    Int.ofNat 60114, Int.negSucc 55258, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 509830011830, Int.negSucc 983857810362, Int.ofNat 991783280599, Int.negSucc 927613736051, Int.ofNat 896545747675, Int.negSucc 793214182218, Int.ofNat 702299604644, Int.negSucc 543540922234,
    Int.ofNat 369860003462, Int.negSucc 145167651042, Int.negSucc 118439271352, Int.ofNat 393278549632, Int.negSucc 708905501516, Int.ofNat 965341831873, Int.negSucc 1221282441567, Int.ofNat 1325821151260,
    Int.negSucc 1345671605015, Int.ofNat 1144954761509, Int.negSucc 789228316636, Int.ofNat 252007200575, Int.ofNat 381412027400, Int.negSucc 978848548933, Int.ofNat 1421273137041, Int.negSucc 1516832983509,
    Int.ofNat 1211547838462, Int.negSucc 494153464850, Int.negSucc 421495564423, Int.ofNat 1261755337700, Int.negSucc 1626545192862, Int.ofNat 1323407726578, Int.negSucc 428629138674, Int.negSucc 725278621107,
    Int.ofNat 1414450326868, Int.negSucc 1324624733749, Int.ofNat 504847245445, Int.ofNat 564541136078, Int.negSucc 984938554593, Int.ofNat 630968425610, Int.negSucc 25097469832, Int.negSucc 300651652582,
    Int.ofNat 231092086398, Int.negSucc 86158921751, Int.negSucc 4323460780, Int.ofNat 28139056470, Int.negSucc 13542757973, Int.ofNat 7168553980, Int.negSucc 1323299019, Int.ofNat 495208793,
    Int.negSucc 35622234, Int.ofNat 15367065, Int.negSucc 440048, Int.ofNat 200852, Int.negSucc 12965, Int.ofNat 10677, Int.negSucc 25991, Int.ofNat 71625,
    Int.negSucc 67016, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 301031260131, Int.negSucc 620399881908, Int.ofNat 637049642176, Int.negSucc 691107346132, Int.ofNat 735769914508, Int.negSucc 818727781169, Int.ofNat 875769790755, Int.negSucc 968408687385,
    Int.ofNat 1008891213074, Int.negSucc 1073680222821, Int.ofNat 1052715222474, Int.negSucc 1033452544294, Int.ofNat 898008161104, Int.negSucc 736719827071, Int.ofNat 454994845221, Int.negSucc 137209023421,
    Int.negSucc 247494340589, Int.ofNat 628050621757, Int.negSucc 948124174017, Int.ofNat 1163500257656, Int.negSucc 1163339341359, Int.ofNat 967931476653, Int.negSucc 512852592845, Int.negSucc 64172631283,
    Int.ofNat 688248956385, Int.negSucc 1134257816353, Int.ofNat 1253703101048, Int.negSucc 969025802688, Int.ofNat 294517205472, Int.ofNat 456712611930, Int.negSucc 1055167934489, Int.ofNat 1139333356442,
    Int.negSucc 675801750466, Int.negSucc 28568138697, Int.ofNat 663742476958, Int.negSucc 766172289136, Int.ofNat 395821178679, Int.ofNat 52003323855, Int.negSucc 272514740364, Int.ofNat 193212587893,
    Int.negSucc 67816688662, Int.negSucc 6482133026, Int.ofNat 26456874175, Int.negSucc 12610404717, Int.ofNat 6777071362, Int.negSucc 1271015120, Int.ofNat 485518083, Int.negSucc 35622234,
    Int.ofNat 15673057, Int.negSucc 447220, Int.ofNat 226174, Int.negSucc 28539, Int.negSucc 6006, Int.negSucc 8696, Int.ofNat 82070, Int.negSucc 78185,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 363070075000, Int.ofNat 695524041468, Int.negSucc 705195860776, Int.ofNat 651910621266, Int.negSucc 634899472766, Int.ofNat 550784629749, Int.negSucc 495147645085, Int.ofNat 369291687954,
    Int.negSucc 261769209150, Int.ofNat 88560399089, Int.ofNat 74653585577, Int.negSucc 281806809071, Int.ofNat 478025367372, Int.negSucc 670399642157, Int.ofNat 834183170947, Int.negSucc 922144243334,
    Int.ofNat 950107330521, Int.negSucc 833294179933, Int.ofNat 638637379094, Int.negSucc 291694274816, Int.negSucc 87953047007, Int.ofNat 507978304814, Int.negSucc 830590371185, Int.ofNat 989813727927,
    Int.negSucc 928622531676, Int.ofNat 591518492902, Int.negSucc 116451846888, Int.negSucc 443464032212, Int.ofNat 817577803626, Int.negSucc 910553884392, Int.ofNat 663564052546, Int.negSucc 137872916813,
    Int.negSucc 337401915841, Int.ofNat 623803233413, Int.negSucc 536476261056, Int.ofNat 197106212724, Int.ofNat 105962262729, Int.negSucc 236061955851, Int.ofNat 153272126846, Int.negSucc 48715588950,
    Int.negSucc 8541578705, Int.ofNat 24210127426, Int.negSucc 11327199855, Int.ofNat 6170904493, Int.negSucc 1172514777, Int.ofNat 457563815, Int.negSucc 34193398, Int.ofNat 15367065,
    Int.negSucc 447220, Int.ofNat 235424, Int.negSucc 38115, Int.negSucc 17670, Int.ofNat 5351, Int.ofNat 90445, Int.negSucc 87759, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 203143323251, Int.ofNat 405870290083, Int.negSucc 431479152778, Int.ofNat 457066991363, Int.negSucc 503023481573, Int.ofNat 550840130104, Int.negSucc 606422567231, Int.ofNat 665240364161,
    Int.negSucc 710587931225, Int.ofNat 757954992919, Int.negSucc 762084097513, Int.ofNat 763385392790, Int.negSucc 688745907330, Int.ofNat 605721124866, Int.negSucc 426111258897, Int.ofNat 241476564520,
    Int.ofNat 24608978574, Int.negSucc 269715708827, Int.ofNat 526231123245, Int.negSucc 710338209659, Int.ofNat 795858478736, Int.negSucc 764888946427, Int.ofNat 560326304089, Int.negSucc 273023755807,
    Int.negSucc 124937148457, Int.ofNat 457596725831, Int.negSucc 696840888592, Int.ofNat 726065044541, Int.negSucc 522890035841, Int.ofNat 196482480794, Int.ofNat 206877645889, Int.negSucc 442838658105,
    Int.ofNat 490514854567, Int.negSucc 324163378561, Int.ofNat 48796770671, Int.ofNat 133241644164, Int.negSucc 193768828549, Int.ofNat 114656927686, Int.negSucc 30936530412, Int.negSucc 10091811389,
    Int.ofNat 21517313898, Int.negSucc 9811290010, Int.ofNat 5411114087, Int.negSucc 1038786837, Int.ofNat 414487426, Int.negSucc 31509619, Int.ofNat 14482414, Int.negSucc 440048,
    Int.ofNat 226174, Int.negSucc 38115, Int.negSucc 21859, Int.ofNat 13221, Int.ofNat 95871, Int.negSucc 94779, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 292712932365, Int.negSucc 564101272267, Int.ofNat 574721671219, Int.negSucc 540494858651, Int.ofNat 537264761502, Int.negSucc 483206226833, Int.ofNat 458187638720, Int.negSucc 374746626286,
    Int.ofNat 317697220587, Int.negSucc 197529413619, Int.ofNat 101805584932, Int.ofNat 51548600851, Int.negSucc 178909082312, Int.ofNat 339733621043, Int.negSucc 466690258858, Int.ofNat 580256548242,
    Int.negSucc 647368523690, Int.ofNat 642065069097, Int.negSucc 585314012104, Int.ofNat 417851397527, Int.negSucc 224329888929, Int.negSucc 52812587202, Int.ofNat 287285062042, Int.negSucc 499889429782,
    Int.ofNat 593503471737, Int.negSucc 552288987366, Int.ofNat 399833381401, Int.negSucc 121332823415, Int.negSucc 128105345922, Int.ofNat 347666256523, Int.negSucc 401971178954, Int.ofNat 319606452022,
    Int.negSucc 151971791554, Int.negSucc 45466590671, Int.ofNat 136178184128, Int.negSucc 149416071877, Int.ofNat 80150156510, Int.negSucc 16018309720, Int.negSucc 10870950884, Int.ofNat 18532929396,
    Int.negSucc 8190926982, Int.ofNat 4568420339, Int.negSucc 883743696, Int.ofNat 360873491, Int.negSucc 27881575, Int.ofNat 13113802, Int.negSucc 422125, Int.ofNat 200852,
    Int.negSucc 28539, Int.negSucc 17670, Int.ofNat 13221, Int.ofNat 97751, Int.negSucc 98496, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 75498553830, Int.negSucc 140043578975, Int.ofNat 170484394421, Int.negSucc 179700473832, Int.ofNat 227406574104, Int.negSucc 255746522267, Int.ofNat 315484037417, Int.negSucc 358332682233,
    Int.ofNat 419171799527, Int.negSucc 465430942459, Int.ofNat 508213776292, Int.negSucc 538109882621, Int.ofNat 536040428483, Int.negSucc 523266567737, Int.ofNat 450079404468, Int.negSucc 372829535907,
    Int.ofNat 221623638800, Int.negSucc 83552174069, Int.negSucc 109040946203, Int.ofNat 258619173598, Int.negSucc 404334682324, Int.ofNat 477604505933, Int.negSucc 476079103710, Int.ofNat 405982283082,
    Int.negSucc 236286208323, Int.ofNat 62509741543, Int.ofNat 148496202234, Int.negSucc 271152551513, Int.ofNat 331358288334, Int.negSucc 285143639366, Int.ofNat 159175978237, Int.negSucc 31549343350,
    Int.negSucc 91320307225, Int.ofNat 121159311130, Int.negSucc 107127451137, Int.ofNat 51600803920, Int.negSucc 4788665493, Int.negSucc 10804598723, Int.ofNat 15434869455, Int.negSucc 6587164748,
    Int.ofNat 3712564850, Int.negSucc 721866899, Int.ofNat 301950057, Int.negSucc 23694553, Int.ofNat 11402332, Int.negSucc 388909, Int.ofNat 165882, Int.negSucc 12965,
    Int.negSucc 6006, Int.ofNat 5351, Int.ofNat 95871, Int.negSucc 98496, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 228401175936, Int.ofNat 449237639309, Int.negSucc 456357595064, Int.ofNat 446156255855, Int.negSucc 451333868163, Int.ofNat 432799391619, Int.negSucc 430892414315, Int.ofNat 395505320815,
    Int.negSucc 378441470881, Int.ofNat 316935341023, Int.negSucc 276124903906, Int.ofNat 183092774847, Int.negSucc 114588051148, Int.negSucc 4110475017, Int.ofNat 92075859366, Int.negSucc 211723439405,
    Int.ofNat 292782902283, Int.negSucc 369379543856, Int.ofNat 403180992269, Int.negSucc 390320932909, Int.ofNat 345031975139, Int.negSucc 230465440157, Int.ofNat 117996171668, Int.ofNat 42251029352,
    Int.negSucc 150687034929, Int.ofNat 248058426593, Int.negSucc 267491204713, Int.ofNat 230846009072, Int.negSucc 154088794791, Int.ofNat 38925562556, Int.ofNat 37592267472, Int.negSucc 100580865528,
    Int.ofNat 96179771977, Int.negSucc 70374817441, Int.ofNat 29794584865, Int.ofNat 2630123936, Int.negSucc 9990980640, Int.ofNat 12403955613, Int.negSucc 5099725445, Int.ofNat 2903189924,
    Int.negSucc 566039779, Int.ofNat 242762553, Int.negSucc 19339840, Int.ofNat 9513451, Int.negSucc 338541, Int.ofNat 129460, Int.ofNat 2854, Int.ofNat 10677,
    Int.negSucc 8696, Int.ofNat 90445, Int.negSucc 94779, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 50744338738, Int.negSucc 116471468159, Int.ofNat 88827732898, Int.negSucc 90947965248, Int.ofNat 50428122977, Int.negSucc 39067111480, Int.negSucc 13946921352, Int.ofNat 38795889479,
    Int.negSucc 101354316593, Int.ofNat 137099951951, Int.negSucc 201151824438, Int.ofNat 240204044301, Int.negSucc 290773925090, Int.ofNat 319286298207, Int.negSucc 335883960713, Int.ofNat 336335349068,
    Int.negSucc 300612207191, Int.ofNat 260630106473, Int.negSucc 170701702860, Int.ofNat 96414020553, Int.ofNat 19282373468, Int.negSucc 95390617111, Int.ofNat 180919663746, Int.negSucc 213157279948,
    Int.ofNat 218205127251, Int.negSucc 185115098397, Int.ofNat 113409351134, Int.negSucc 48547820926, Int.negSucc 31919699714, Int.ofNat 65170026150, Int.negSucc 87285378046, Int.ofNat 68616390158,
    Int.negSucc 41291540081, Int.ofNat 14540677284, Int.ofNat 6674369244, Int.negSucc 8645909561, Int.ofNat 9600586698, Int.negSucc 3798206145, Int.ofNat 2183801520, Int.negSucc 426002176,
    Int.ofNat 187498584, Int.negSucc 15157222, Int.ofNat 7611905, Int.negSucc 274348, Int.ofNat 98888, Int.ofNat 13178, Int.ofNat 29023, Int.negSucc 25991,
    Int.ofNat 82070, Int.negSucc 87759, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 113373468543, Int.negSucc 234453367928, Int.ofNat 232776983530, Int.negSucc 245036722721, Int.ofNat 249057657699, Int.negSucc 262451087145, Int.ofNat 269874594331, Int.negSucc 278780299618,
    Int.ofNat 285110950799, Int.negSucc 281849706045, Int.ofNat 280637194786, Int.negSucc 256870264712, Int.ofNat 241282091427, Int.negSucc 191490622993, Int.ofNat 157836484115, Int.negSucc 84745126725,
    Int.ofNat 37277708523, Int.ofNat 43277352252, Int.negSucc 89467265491, Int.ofNat 149633810341, Int.negSucc 172840546556, Int.ofNat 185173306271, Int.negSucc 171067455293, Int.ofNat 129790813234,
    Int.negSucc 87592126441, Int.ofNat 21699550180, Int.ofNat 16148525420, Int.negSucc 59812092624, Int.ofNat 65224195999, Int.negSucc 64169148819, Int.ofNat 43795722687, Int.negSucc 20462567137,
    Int.ofNat 4927006501, Int.ofNat 8114852364, Int.negSucc 7031170712, Int.ofNat 7144859435, Int.negSucc 2719425516, Int.ofNat 1579458327, Int.negSucc 307646121, Int.ofNat 139078166,
    Int.negSucc 11399090, Int.ofNat 5838634, Int.negSucc 204716, Int.ofNat 78500, Int.ofNat 14333, Int.ofNat 45621, Int.negSucc 43127, Int.ofNat 71625,
    Int.negSucc 78185, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r0_e0_M : List (List Int) := bx_LL_2_r0_e0_p0 ++ bx_LL_2_r0_e0_p1 ++ bx_LL_2_r0_e0_p2 ++ bx_LL_2_r0_e0_p3 ++ bx_LL_2_r0_e0_p4 ++ bx_LL_2_r0_e0_p5 ++ bx_LL_2_r0_e0_p6
private def bx_LL_2_r0_e0 : List (List Int) × Nat := (bx_LL_2_r0_e0_M, 14893477178677)
private def bx_LL_2_r0 : List (List (List Int) × Nat) := [bx_LL_2_r0_e0]

private def bx_LL_2_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 117402575576936917417, Int.negSucc 239334799602144091861, Int.ofNat 230332278443816217880, Int.negSucc 171753425543983424168, Int.ofNat 67699881001339014543, Int.ofNat 31073954284815400589, Int.negSucc 74725536293293038045, Int.ofNat 58173716127215459398,
    Int.negSucc 16082402532753062992, Int.negSucc 15035382401545537412, Int.ofNat 23077472948180346124, Int.negSucc 16685058521711373512, Int.ofNat 8033827584761696752, Int.negSucc 2741936176282682204, Int.ofNat 663087082249424773, Int.negSucc 110289159668994313,
    Int.ofNat 19120024276350460, Int.negSucc 12074104479507173, Int.ofNat 2648579489518836, Int.ofNat 6689535271365127, Int.negSucc 4434413940907458, Int.negSucc 2138506421558471, Int.ofNat 2706806211500825, Int.ofNat 443415201712431,
    Int.negSucc 1205792030342939, Int.negSucc 70930328089244, Int.ofNat 455634864614837, Int.ofNat 36265021190007, Int.negSucc 153636110808407, Int.negSucc 36949477015404, Int.ofNat 43406909156751, Int.ofNat 26920878009023,
    Int.negSucc 6006356598831, Int.negSucc 13484597663559, Int.negSucc 3998152127680, Int.ofNat 3999875935639, Int.ofNat 4269336221411, Int.ofNat 337446080756, Int.negSucc 2217092467767, Int.negSucc 1394632713826,
    Int.ofNat 587284893038, Int.ofNat 1118495055871, Int.ofNat 181997420254, Int.negSucc 619445550131, Int.negSucc 394318366862, Int.ofNat 285221326803, Int.ofNat 357592584555, Int.negSucc 119386476362,
    Int.negSucc 269121383220, Int.ofNat 69363941505, Int.ofNat 186687078324, Int.negSucc 87602092435, Int.negSucc 92303656471, Int.ofNat 105429736195, Int.ofNat 611968675, Int.negSucc 83504259560,
    Int.ofNat 45348787212, Int.ofNat 30335610407, Int.negSucc 26731346758, Int.ofNat 12543072672, Int.negSucc 5183449466, Int.negSucc 12559760615, Int.ofNat 4287932977, Int.negSucc 1993645231,
    Int.ofNat 1495348785, Int.ofNat 1640710198, Int.ofNat 219084641, Int.ofNat 679297677, Int.ofNat 25553871, Int.ofNat 121043534, Int.ofNat 3322207, Int.ofNat 12791869,
    Int.ofNat 367590, Int.ofNat 887216, Int.ofNat 27501, Int.ofNat 42231, Int.ofNat 1282, Int.ofNat 1403, Int.ofNat 29, Int.ofNat 32
],
  [
    Int.negSucc 239334799602144091861, Int.ofNat 480275276083883134575, Int.negSucc 446185748323461673968, Int.ofNat 317267790366752752790, Int.negSucc 109865711667965023164, Int.negSucc 76923892882170116974, Int.ofNat 152118475371370683685, Int.negSucc 112310459617279386316,
    Int.ofNat 27571812815615308241, Int.ofNat 32307038280590556438, Int.negSucc 46275599354477332345, Int.ofNat 32695783951459348788, Int.negSucc 15483159541160330950, Int.ofNat 5195679077792335784, Int.negSucc 1229712506287430948, Int.ofNat 198277636279070477,
    Int.negSucc 34980804419398947, Int.ofNat 23638905035873007, Int.negSucc 4772782818810841, Int.negSucc 13571071728809903, Int.ofNat 8651619820642806, Int.ofNat 4448000232503545, Int.negSucc 5355765585822018, Int.negSucc 971947036384615,
    Int.ofNat 2400868510401468, Int.ofNat 175936028995326, Int.negSucc 910398825769329, Int.negSucc 83902950422326, Int.ofNat 306400974401090, Int.ofNat 76452028528885, Int.negSucc 84862186931548, Int.negSucc 54250675786510,
    Int.ofNat 10733214926691, Int.ofNat 27632559857957, Int.ofNat 7883280477188, Int.negSucc 8996242871687, Int.negSucc 7714225152066, Int.ofNat 222486062140, Int.ofNat 3685605442785, Int.ofNat 2192744733513,
    Int.negSucc 779082929215, Int.negSucc 1931494425563, Int.negSucc 485699905922, Int.ofNat 1141297008596, Int.ofNat 792043573105, Int.negSucc 591935024228, Int.negSucc 701400403538, Int.ofNat 310522619493,
    Int.ofNat 547006208156, Int.negSucc 217453262554, Int.negSucc 412787724014, Int.ofNat 235080135219, Int.ofNat 248862406602, Int.negSucc 232906123231, Int.negSucc 69972739493, Int.ofNat 141770315939,
    Int.negSucc 54611861336, Int.negSucc 11517443377, Int.ofNat 73759725746, Int.negSucc 38405681400, Int.negSucc 16081517251, Int.ofNat 5714880190, Int.negSucc 15344655644, Int.ofNat 5932010078,
    Int.ofNat 2062888998, Int.ofNat 1212829262, Int.ofNat 2446094606, Int.ofNat 147031803, Int.ofNat 614603688, Int.ofNat 18185783, Int.ofNat 82537706, Int.ofNat 2281294,
    Int.ofNat 6993305, Int.ofNat 210029, Int.ofNat 399392, Int.ofNat 12502, Int.ofNat 15830, Int.ofNat 432, Int.ofNat 437, Int.ofNat 3
],
  [
    Int.ofNat 230332278443816217880, Int.negSucc 446185748323461673968, Int.ofNat 379160814029067244868, Int.negSucc 231400172202801298067, Int.ofNat 36851841190447311645, Int.ofNat 114544745977497942549, Int.negSucc 155348833709104287648, Int.ofNat 98555051889323008019,
    Int.negSucc 14087617828272383141, Int.negSucc 38276032821990257112, Int.ofNat 46193820463447571484, Int.negSucc 30570804333121201443, Int.ofNat 13775979763384475755, Int.negSucc 4387453349882833639, Int.ofNat 969216918676473453, Int.negSucc 140929539213453160,
    Int.ofNat 27325127850001078, Int.negSucc 22371266511920928, Int.ofNat 3229938047666399, Int.ofNat 14085618050069920, Int.negSucc 7967874283749244, Int.negSucc 4944031195805744, Int.ofNat 5167251183506734, Int.ofNat 1224075364130231,
    Int.negSucc 2363755599628381, Int.negSucc 274311349625320, Int.ofNat 901275922328996, Int.ofNat 117596701645585, Int.negSucc 301545258082842, Int.negSucc 87390787180210, Int.ofNat 82457061502989, Int.ofNat 56925478658635,
    Int.negSucc 9453862083772, Int.negSucc 27055556977104, Int.negSucc 9073621982703, Int.ofNat 7554108853300, Int.ofNat 8794748246539, Int.ofNat 982995691104, Int.negSucc 4382336023130, Int.negSucc 2903744616677,
    Int.ofNat 1071463807100, Int.ofNat 2244145795237, Int.ofNat 437156541321, Int.negSucc 1209176135634, Int.negSucc 828028370835, Int.ofNat 537255009681, Int.ofNat 734803813539, Int.negSucc 212211109922,
    Int.negSucc 549242263982, Int.ofNat 119140251743, Int.ofNat 382424824603, Int.negSucc 162230652898, Int.negSucc 193607048681, Int.ofNat 204843714917, Int.ofNat 8162389929, Int.negSucc 166729230426,
    Int.ofNat 87960293009, Int.ofNat 62923353922, Int.negSucc 53926283827, Int.ofNat 23563412413, Int.negSucc 9631556238, Int.negSucc 25107441532, Int.ofNat 8579368050, Int.negSucc 3710980230,
    Int.ofNat 2916960370, Int.ofNat 3287315868, Int.ofNat 422020837, Int.ofNat 1331259668, Int.ofNat 49212948, Int.ofNat 234375968, Int.ofNat 6417208, Int.ofNat 24519734,
    Int.ofNat 706413, Int.ofNat 1684105, Int.ofNat 52334, Int.ofNat 79348, Int.ofNat 2406, Int.ofNat 2606, Int.ofNat 52, Int.ofNat 59
],
  [
    Int.negSucc 171753425543983424168, Int.ofNat 317267790366752752790, Int.negSucc 231400172202801298067, Int.ofNat 89061808474339463975, Int.ofNat 63106747422184597144, Int.negSucc 153804162841990756691, Int.ofNat 146788577341979038842, Int.negSucc 71950112222755985028,
    Int.negSucc 6635958362213008041, Int.ofNat 45702913456528324132, Int.negSucc 44734553656703521211, Int.ofNat 26801631096902422291, Int.negSucc 11119267710620602982, Int.ofNat 3225407870914181584, Int.negSucc 623066247620376593, Int.ofNat 72692064168874161,
    Int.negSucc 20161020331707418, Int.ofNat 20804176823833633, Int.negSucc 722017867478525, Int.negSucc 14749788816327339, Int.ofNat 6748654896055239, Int.ofNat 5698964562718400, Int.negSucc 4795028625827838, Int.negSucc 1626817191439842,
    Int.ofNat 2276002950921838, Int.ofNat 437138550751916, Int.negSucc 880252052594644, Int.negSucc 173000815638018, Int.ofNat 291759010913533, Int.ofNat 102934947121012, Int.negSucc 75241102542291, Int.negSucc 60180412792107,
    Int.ofNat 5484400199457, Int.ofNat 27655604712568, Int.ofNat 9919143173094, Int.negSucc 7975193144302, Int.negSucc 8079286994410, Int.negSucc 489788763247, Int.ofNat 3481040163428, Int.ofNat 2472426776089,
    Int.negSucc 521688408619, Int.negSucc 1962436243406, Int.negSucc 650143807392, Int.ofNat 1082451198728, Int.ofNat 871426806983, Int.negSucc 522475816034, Int.negSucc 733985886999, Int.ofNat 255882360875,
    Int.ofNat 560812514892, Int.negSucc 179426034448, Int.negSucc 424042560200, Int.ofNat 212490649992, Int.ofNat 262980651518, Int.negSucc 225292182152, Int.negSucc 83734700431, Int.ofNat 144672057869,
    Int.negSucc 46409983324, Int.negSucc 16495919757, Int.ofNat 72402486384, Int.negSucc 36904165210, Int.negSucc 17703879049, Int.ofNat 6311959675, Int.negSucc 14654447215, Int.ofNat 5752251104,
    Int.ofNat 2281585752, Int.ofNat 1136061891, Int.ofNat 2386820175, Int.ofNat 135903209, Int.ofNat 582342403, Int.ofNat 16945327, Int.ofNat 76541813, Int.ofNat 2120427,
    Int.ofNat 6358982, Int.ofNat 192109, Int.ofNat 356020, Int.ofNat 11171, Int.ofNat 13810, Int.ofNat 371, Int.ofNat 372, Int.ofNat 2
],
  [
    Int.ofNat 67699881001339014543, Int.negSucc 109865711667965023164, Int.ofNat 36851841190447311645, Int.ofNat 63106747422184597144, Int.negSucc 145297637296800353855, Int.ofNat 164753843929374607568, Int.negSucc 114421808399486901816, Int.ofNat 32801679444669273640,
    Int.ofNat 30032266801459232794, Int.negSucc 50975564586820428169, Int.ofNat 40523435755559800932, Int.negSucc 21402999075098587381, Int.ofNat 7881923956887415578, Int.negSucc 1965253012267396780, Int.ofNat 293634960088193291, Int.negSucc 20348493755719325,
    Int.ofNat 17596148972805980, Int.negSucc 18940854312351124, Int.negSucc 2695722892360429, Int.ofNat 15265197960101567, Int.negSucc 4900561276892383, Int.negSucc 6593128841789041, Int.ofNat 4168280944303337, Int.ofNat 2146383830662798,
    Int.negSucc 2105761131854411, Int.negSucc 653061950047298, Int.ofNat 830875226207081, Int.ofNat 247820153146494, Int.negSucc 271980712072946, Int.negSucc 125356316158399, Int.ofNat 66145525511677, Int.ofNat 64737624085256,
    Int.negSucc 1219235442709, Int.negSucc 26652398524956, Int.negSucc 12217515911250, Int.ofNat 6011386267514, Int.ofNat 9418531944961, Int.ofNat 1920319514713, Int.negSucc 4148476901604, Int.negSucc 3211646814527,
    Int.ofNat 738849080638, Int.ofNat 2234746619717, Int.ofNat 654648501474, Int.negSucc 1103020046259, Int.negSucc 937455212751, Int.ofNat 430227496748, Int.ofNat 785566303337, Int.negSucc 129564403418,
    Int.negSucc 576449038690, Int.ofNat 58843002247, Int.ofNat 405939825669, Int.negSucc 121817522797, Int.negSucc 218863750536, Int.ofNat 185218317637, Int.ofNat 28715958819, Int.negSucc 164693336766,
    Int.ofNat 79326294207, Int.ofNat 69176641802, Int.negSucc 54981882730, Int.ofNat 18981732815, Int.negSucc 7470749994, Int.negSucc 24957469474, Int.ofNat 8552285377, Int.negSucc 2904502470,
    Int.ofNat 2700576501, Int.ofNat 3292172842, Int.ofNat 376559079, Int.ofNat 1250462156, Int.ofNat 43964806, Int.ofNat 212384638, Int.ofNat 5781855, Int.ofNat 21554262,
    Int.ofNat 626066, Int.ofNat 1437408, Int.ofNat 44999, Int.ofNat 65659, Int.ofNat 1980, Int.ofNat 2082, Int.ofNat 38, Int.ofNat 45
],
  [
    Int.ofNat 31073954284815400589, Int.negSucc 76923892882170116974, Int.ofNat 114544745977497942549, Int.negSucc 153804162841990756691, Int.ofNat 164753843929374607568, Int.negSucc 129103499724139995061, Int.ofNat 58820467685508816224, Int.ofNat 10595073606356091891,
    Int.negSucc 48524580377957858946, Int.ofNat 50365655213906354416, Int.negSucc 32905527452014784896, Int.ofNat 14931990442839736708, Int.negSucc 4640019023010206115, Int.ofNat 890549718052882419, Int.negSucc 67379242331325892, Int.negSucc 918285461895788,
    Int.negSucc 19809110470865367, Int.ofNat 16029618737912125, Int.ofNat 6879327081955406, Int.negSucc 15213965318334067, Int.ofNat 2376989535677117, Int.ofNat 7426363081041394, Int.negSucc 3206026321745686, Int.negSucc 2717954943815103,
    Int.ofNat 1809428654136822, Int.ofNat 907000368041755, Int.negSucc 741654805949445, Int.negSucc 336386880568392, Int.ofNat 238448086727120, Int.ofNat 149573048856822, Int.negSucc 49895243843137, Int.negSucc 68872640012028,
    Int.negSucc 5939352626818, Int.ofNat 26322479807290, Int.ofNat 13761941383973, Int.negSucc 5502501960735, Int.negSucc 8533849966944, Int.negSucc 1956492422335, Int.ofNat 2940833181403, Int.ofNat 2973690979396,
    Int.ofNat 22950934805, Int.negSucc 1970650934056, Int.negSucc 968026347009, Int.ofNat 934348527637, Int.ofNat 1010812947256, Int.negSucc 369318347937, Int.negSucc 782663443535, Int.ofNat 139966161553,
    Int.ofNat 576513132031, Int.negSucc 99231025113, Int.negSucc 438495402203, Int.ofNat 163486447937, Int.ofNat 286598793090, Int.negSucc 206606921068, Int.negSucc 109654082239, Int.ofNat 148352809534,
    Int.negSucc 29704984855, Int.negSucc 25921054981, Int.ofNat 68940768523, Int.negSucc 33683071466, Int.negSucc 20633159202, Int.ofNat 7362650519, Int.negSucc 13231675151, Int.ofNat 5380714033,
    Int.ofNat 2668877959, Int.ofNat 993045435, Int.ofNat 2263080134, Int.ofNat 116046835, Int.ofNat 521279019, Int.ofNat 14731823, Int.ofNat 65637221, Int.ofNat 1829960,
    Int.ofNat 5241379, Int.ofNat 160270, Int.ofNat 281872, Int.ofNat 8876, Int.ofNat 10464, Int.ofNat 270, Int.ofNat 267, Int.negSucc 0
],
  [
    Int.negSucc 74725536293293038045, Int.ofNat 152118475371370683685, Int.negSucc 155348833709104287648, Int.ofNat 146788577341979038842, Int.negSucc 114421808399486901816, Int.ofNat 58820467685508816224, Int.ofNat 1993669375926503977, Int.negSucc 43873354886378351481,
    Int.ofNat 54888880306178146872, Int.negSucc 42298312961296498141, Int.ofNat 22806603370026492078, Int.negSucc 8555040698278324299, Int.ofNat 2031323654892892957, Int.negSucc 206545404313981310, Int.negSucc 24746469738513211, Int.negSucc 4491783135565817,
    Int.ofNat 22892369035245953, Int.negSucc 11091313855639132, Int.negSucc 11374496241317704, Int.ofNat 14080372290028333, Int.ofNat 759520822951481, Int.negSucc 7922418331651613, Int.ofNat 1862754120472314, Int.ofNat 3236700129767691,
    Int.negSucc 1350562108550899, Int.negSucc 1163278642064551, Int.ofNat 591762293782052, Int.ofNat 429320688827339, Int.negSucc 185202153247015, Int.negSucc 175070683498099, Int.ofNat 29737910700201, Int.ofNat 71827283958856,
    Int.ofNat 13655002029059, Int.negSucc 23667353977866, Int.negSucc 16897660288901, Int.ofNat 2826273217383, Int.ofNat 9911033269738, Int.ofNat 3470952372597, Int.negSucc 3499768559270, Int.negSucc 3585734282040,
    Int.ofNat 120806341456, Int.ofNat 2113895731691, Int.ofNat 1000481770723, Int.negSucc 872922453903, Int.negSucc 1085599175884, Int.ofNat 230952342216, Int.ofNat 840923315239, Int.ofNat 15028849301,
    Int.negSucc 601365412301, Int.negSucc 44729297164, Int.ofNat 432211572975, Int.negSucc 50729856592, Int.negSucc 254449651402, Int.ofNat 147835970908, Int.ofNat 61582600541, Int.negSucc 157425237004,
    Int.ofNat 63766127733, Int.ofNat 77829778063, Int.negSucc 55651022082, Int.ofNat 11390721991, Int.negSucc 4050273162, Int.negSucc 24350790454, Int.ofNat 8392451790, Int.negSucc 1642553810,
    Int.ofNat 2357789891, Int.ofNat 3260957624, Int.ofNat 310119791, Int.ofNat 1120476998, Int.ofNat 36515173, Int.ofNat 179367117, Int.ofNat 4860294, Int.ofNat 17301034,
    Int.ofNat 510115, Int.ofNat 1097716, Int.ofNat 34769, Int.ofNat 47565, Int.ofNat 1414, Int.ofNat 1420, Int.ofNat 21, Int.ofNat 28
],
  [
    Int.ofNat 58173716127215459398, Int.negSucc 112310459617279386316, Int.ofNat 98555051889323008019, Int.negSucc 71950112222755985028, Int.ofNat 32801679444669273640, Int.ofNat 10595073606356091891, Int.negSucc 43873354886378351481, Int.ofNat 55933825832286071515,
    Int.negSucc 47343298934146468941, Int.ofNat 28977470589805251220, Int.negSucc 12659564094203880591, Int.ofNat 3600019689130500825, Int.negSucc 465771376028034621, Int.negSucc 58405724084689658, Int.ofNat 19215166745137890, Int.ofNat 18137250047607877,
    Int.negSucc 22283934490892861, Int.ofNat 3935430993242599, Int.ofNat 15269889130511227, Int.negSucc 11382170455933271, Int.negSucc 4223847650826866, Int.ofNat 7741572594618775, Int.negSucc 162630377722239, Int.negSucc 3556211351386376,
    Int.ofNat 709433961178761, Int.ofNat 1373158224601663, Int.negSucc 374131883435932, Int.negSucc 509045646574852, Int.ofNat 108935649800240, Int.ofNat 194043406914867, Int.negSucc 515650351746, Int.negSucc 71985461045153,
    Int.negSucc 23844597239954, Int.ofNat 20767450294933, Int.ofNat 18437287359605, Int.negSucc 906725922110, Int.negSucc 8426403441075, Int.negSucc 4131217043255, Int.ofNat 1826619499092, Int.ofNat 3530702502585,
    Int.ofNat 877895436864, Int.negSucc 1841917944407, Int.negSucc 1394714659237, Int.ofNat 643267465320, Int.ofNat 1161341328545, Int.negSucc 112448682454, Int.negSucc 810827377393, Int.negSucc 44155803664,
    Int.ofNat 569043363723, Int.ofNat 27329422063, Int.negSucc 439215469335, Int.ofNat 82702774480, Int.ofNat 309510234725, Int.negSucc 170829684999, Int.negSucc 143571994229, Int.ofNat 148591012500,
    Int.negSucc 4499090383, Int.negSucc 38491281277, Int.ofNat 62067762722, Int.negSucc 28435537677, Int.negSucc 24207310446, Int.ofNat 8586525105, Int.negSucc 11034103862, Int.ofNat 4805984328,
    Int.ofNat 3128582156, Int.ofNat 804029733, Int.ofNat 2068490986, Int.ofNat 91544929, Int.ofNat 438239912, Int.ofNat 11979224, Int.ofNat 51745842, Int.ofNat 1462339,
    Int.ofNat 3891103, Int.ofNat 121200, Int.ofNat 196724, Int.ofNat 6208, Int.ofNat 6821, Int.ofNat 162, Int.ofNat 160, Int.negSucc 1
]
]

private def bx_LL_2_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 16082402532753062992, Int.ofNat 27571812815615308241, Int.negSucc 14087617828272383141, Int.negSucc 6635958362213008041, Int.ofNat 30032266801459232794, Int.negSucc 48524580377957858946, Int.ofNat 54888880306178146872, Int.negSucc 47343298934146468941,
    Int.ofNat 31302069469007429113, Int.negSucc 15322074752452262757, Int.ofNat 5042387739554166801, Int.negSucc 795354423075513227, Int.negSucc 102757836149301491, Int.ofNat 54601195640803888, Int.ofNat 13525017327635556, Int.negSucc 23858030379046834,
    Int.ofNat 16679073198961144, Int.ofNat 4372025282586081, Int.negSucc 17331341249330543, Int.ofNat 6898469265324825, Int.ofNat 7452830890644698, Int.negSucc 6568679240616738, Int.negSucc 1731995316892960, Int.ofNat 3502111015520170,
    Int.ofNat 87170684445612, Int.negSucc 1466677078556666, Int.ofNat 85015097696067, Int.ofNat 554560419666347, Int.negSucc 9429889874585, Int.negSucc 201489962845130, Int.negSucc 32335491823802, Int.ofNat 66559457242164,
    Int.ofNat 33944701384703, Int.negSucc 14698469365838, Int.negSucc 21359990686528, Int.negSucc 2546464942753, Int.ofNat 9284048885071, Int.ofNat 5410713469386, Int.negSucc 2088362327142, Int.negSucc 3756018088081,
    Int.negSucc 819402236766, Int.ofNat 1725889129917, Int.ofNat 1414679339011, Int.negSucc 456820316357, Int.negSucc 1205826744848, Int.negSucc 75829456485, Int.ofNat 851315709837, Int.ofNat 220541512871,
    Int.negSucc 590940483549, Int.negSucc 188766273315, Int.ofNat 439963842313, Int.ofNat 52036416513, Int.negSucc 288579020947, Int.ofNat 87994921801, Int.ofNat 102988987254, Int.negSucc 139725049241,
    Int.ofNat 40380841010, Int.ofNat 86004654760, Int.negSucc 54437397855, Int.ofNat 1154696360, Int.ofNat 268967495, Int.negSucc 22839111010, Int.ofNat 7965616541, Int.negSucc 68922031,
    Int.ofNat 1920076108, Int.ofNat 3146793960, Int.ofNat 234553221, Int.ofNat 950152259, Int.ofNat 28324585, Int.ofNat 140157573, Int.ofNat 3808605, Int.ofNat 12582961,
    Int.ofNat 379727, Int.ofNat 743461, Int.ofNat 23892, Int.ofNat 29841, Int.ofNat 857, Int.ofNat 815, Int.ofNat 6, Int.ofNat 14
],
  [
    Int.negSucc 15035382401545537412, Int.ofNat 32307038280590556438, Int.negSucc 38276032821990257112, Int.ofNat 45702913456528324132, Int.negSucc 50975564586820428169, Int.ofNat 50365655213906354416, Int.negSucc 42298312961296498141, Int.ofNat 28977470589805251220,
    Int.negSucc 15322074752452262757, Int.ofNat 5635531274735684720, Int.negSucc 1038187830702480967, Int.negSucc 141904365926567023, Int.ofNat 100865703116176789, Int.ofNat 13152954978040832, Int.negSucc 25618676694776808, Int.ofNat 19819413178981523,
    Int.negSucc 8168906660076403, Int.negSucc 12069469923600547, Int.ofNat 16392753122839558, Int.negSucc 946729554891064, Int.negSucc 9610707053203491, Int.ofNat 4242591182223476, Int.ofNat 3499475169963909, Int.negSucc 2923457959616438,
    Int.negSucc 946828736846850, Int.ofNat 1372468436841809, Int.ofNat 247787346786533, Int.negSucc 537029346595786, Int.negSucc 107078745203038, Int.ofNat 187724620170255, Int.ofNat 70964195004865, Int.negSucc 54880895055861,
    Int.negSucc 44159078891954, Int.ofNat 7360252217059, Int.ofNat 21296582517978, Int.ofNat 6097625979969, Int.negSucc 6658141571710, Int.negSucc 6590116764815, Int.negSucc 103218723532, Int.ofNat 3791002008303,
    Int.ofNat 1974276880464, Int.negSucc 1405999588158, Int.negSucc 1810468839480, Int.ofNat 155731449718, Int.ofNat 1230612393976, Int.ofNat 253265531712, Int.negSucc 759284600114, Int.negSucc 289646219560,
    Int.ofNat 500825399358, Int.ofNat 195640332408, Int.negSucc 400687038962, Int.negSucc 31578458971, Int.ofNat 315042312462, Int.negSucc 111725079987, Int.negSucc 177308286236, Int.ofNat 139484373046,
    Int.ofNat 27748010188, Int.negSucc 51799104276, Int.ofNat 50364320184, Int.negSucc 21017725426, Int.negSucc 27406484763, Int.ofNat 9595921701, Int.negSucc 8096014962, Int.ofNat 4038296654,
    Int.ofNat 3530546655, Int.ofNat 596580762, Int.ofNat 1802231386, Int.ofNat 66920614, Int.ofNat 342946420, Int.ofNat 9136792, Int.ofNat 37165886, Int.ofNat 1075986,
    Int.ofNat 2575603, Int.ofNat 82204, Int.ofNat 119576, Int.ofNat 3751, Int.ofNat 3766, Int.ofNat 73, Int.ofNat 78, Int.negSucc 2
],
  [
    Int.ofNat 23077472948180346124, Int.negSucc 46275599354477332345, Int.ofNat 46193820463447571484, Int.negSucc 44734553656703521211, Int.ofNat 40523435755559800932, Int.negSucc 32905527452014784896, Int.ofNat 22806603370026492078, Int.negSucc 12659564094203880591,
    Int.ofNat 5042387739554166801, Int.negSucc 1038187830702480967, Int.negSucc 157304337041859768, Int.ofNat 136598468230661300, Int.ofNat 13535154529154401, Int.negSucc 32964913459087064, Int.ofNat 17810597599668858, Int.negSucc 13388168358226591,
    Int.negSucc 1258423546241270, Int.ofNat 17375256932365119, Int.negSucc 11769971064975801, Int.negSucc 5418959239116619, Int.ofNat 9788025222346241, Int.negSucc 950029716402137, Int.negSucc 4663560874918380, Int.ofNat 1762252965029003,
    Int.ofNat 1698143083117455, Int.negSucc 1036615288448648, Int.negSucc 575964904263100, Int.ofNat 436271722336490, Int.ofNat 223526742300213, Int.negSucc 146235257263367, Int.negSucc 105117146391637, Int.ofNat 33136571272119,
    Int.ofNat 51450024055212, Int.ofNat 3153074655052, Int.negSucc 21694215278699, Int.negSucc 9734822565816, Int.ofNat 6112113198875, Int.ofNat 7005154162186, Int.ofNat 370323698070, Int.negSucc 3276596025620,
    Int.negSucc 1988727595970, Int.ofNat 895091288954, Int.ofNat 1749335989984, Int.ofNat 179685058087, Int.negSucc 1185876591713, Int.negSucc 473808855303, Int.ofNat 745093845458, Int.ofNat 461839172345,
    Int.negSucc 499949255055, Int.negSucc 354350190558, Int.ofNat 399064459864, Int.ofNat 178341596177, Int.negSucc 302450551508, Int.ofNat 4388216361, Int.ofNat 144857229427, Int.negSucc 106170382554,
    Int.ofNat 9638853584, Int.ofNat 89575651075, Int.negSucc 49660976999, Int.negSucc 10708646766, Int.ofNat 4861014564, Int.negSucc 19990025301, Int.ofNat 7158864518, Int.ofNat 1592015342,
    Int.ofNat 1436084810, Int.ofNat 2907488769, Int.ofNat 162326837, Int.ofNat 754128906, Int.ofNat 20676727, Int.ofNat 100273156, Int.ofNat 2772216, Int.ofNat 8198277,
    Int.ofNat 255504, Int.ofNat 440663, Int.ofNat 14350, Int.ofNat 15944, Int.ofNat 421, Int.ofNat 384, Int.negSucc 2, Int.ofNat 5
],
  [
    Int.negSucc 16685058521711373512, Int.ofNat 32695783951459348788, Int.negSucc 30570804333121201443, Int.ofNat 26801631096902422291, Int.negSucc 21402999075098587381, Int.ofNat 14931990442839736708, Int.negSucc 8555040698278324299, Int.ofNat 3600019689130500825,
    Int.negSucc 795354423075513227, Int.negSucc 141904365926567023, Int.ofNat 136598468230661300, Int.ofNat 13404262774354948, Int.negSucc 40437114958613514, Int.ofNat 16441757339975030, Int.negSucc 11635287337019327, Int.ofNat 7106732415041437,
    Int.ofNat 11058234146543416, Int.negSucc 18252733169914977, Int.ofNat 3729299694238592, Int.ofNat 10399584280541590, Int.negSucc 7376242291846250, Int.negSucc 2639116483140628, Int.ofNat 4732330934250791, Int.negSucc 157499716992161,
    Int.negSucc 2113023842462538, Int.ofNat 462825241889587, Int.ofNat 814282350934663, Int.negSucc 240921329350114, Int.negSucc 315116952202988, Int.ofNat 74399141310996, Int.ofNat 130754804516694, Int.negSucc 4375356202038,
    Int.negSucc 53528921584788, Int.negSucc 14804668793216, Int.ofNat 17506024511840, Int.ofNat 14042291259276, Int.negSucc 2008148036154, Int.negSucc 8141951765033, Int.negSucc 2808942457165, Int.ofNat 3186117061113,
    Int.ofNat 3017198709108, Int.negSucc 494276762315, Int.negSucc 1980803656353, Int.negSucc 526876127420, Int.ofNat 1082091050024, Int.ofNat 682370073306, Int.negSucc 555882854973, Int.negSucc 554549006903,
    Int.ofNat 330785948753, Int.ofNat 379112519127, Int.negSucc 294148681615, Int.negSucc 169130421986, Int.ofNat 281589739420, Int.negSucc 27327385471, Int.negSucc 197782100850, Int.ofNat 114899213802,
    Int.ofNat 62702659050, Int.negSucc 62202583325, Int.ofNat 33073924005, Int.negSucc 11776709907, Int.negSucc 28953381185, Int.ofNat 9972618415, Int.negSucc 4615040664, Int.ofNat 3129918923,
    Int.ofNat 3736089378, Int.ofNat 400617997, Int.ofNat 1475964740, Int.ofNat 45778806, Int.ofNat 246791162, Int.ofNat 6541935, Int.ofNat 24012332, Int.ofNat 721520,
    Int.ofNat 1498156, Int.ofNat 49170, Int.ofNat 62182, Int.ofNat 1894, Int.ofNat 1718, Int.ofNat 18, Int.ofNat 29, Int.negSucc 2
],
  [
    Int.ofNat 8033827584761696752, Int.negSucc 15483159541160330950, Int.ofNat 13775979763384475755, Int.negSucc 11119267710620602982, Int.ofNat 7881923956887415578, Int.negSucc 4640019023010206115, Int.ofNat 2031323654892892957, Int.negSucc 465771376028034621,
    Int.negSucc 102757836149301491, Int.ofNat 100865703116176789, Int.ofNat 13535154529154401, Int.negSucc 40437114958613514, Int.ofNat 16319524547639475, Int.negSucc 8594136240815060, Int.ofNat 10475935158649607, Int.ofNat 3253747396386087,
    Int.negSucc 18693056135898806, Int.ofNat 12633005227932586, Int.ofNat 5739778488080989, Int.negSucc 11848483546849949, Int.ofNat 2616739802321021, Int.ofNat 5392556259172503, Int.negSucc 3422752491844147, Int.negSucc 1511612362964328,
    Int.ofNat 1982458689271590, Int.ofNat 251399436646120, Int.negSucc 873703838249127, Int.negSucc 23853919682553, Int.ofNat 347402641488507, Int.ofNat 22888512526856, Int.negSucc 134001128813084, Int.negSucc 32254428312277,
    Int.ofNat 47864947851994, Int.ofNat 26831390020595, Int.negSucc 12361375261716, Int.negSucc 15867848223757, Int.negSucc 666405502996, Int.ofNat 6767080145129, Int.ofNat 3649501516165, Int.negSucc 1633325440260,
    Int.negSucc 3000835897413, Int.negSucc 445836174949, Int.ofNat 1740798061028, Int.ofNat 963216262044, Int.negSucc 883565041531, Int.negSucc 874202476525, Int.ofNat 449308848016, Int.ofNat 669357403004,
    Int.negSucc 285985155340, Int.negSucc 494641638191, Int.ofNat 278451012819, Int.ofNat 302520471302, Int.negSucc 272453755322, Int.negSucc 95104052373, Int.ofNat 173829314464, Int.negSucc 54073430573,
    Int.negSucc 25148999423, Int.ofNat 83857825014, Int.negSucc 40097449281, Int.negSucc 22273059599, Int.ofNat 8848391423, Int.negSucc 15601144224, Int.ofNat 5944837189, Int.ofNat 3050149159,
    Int.ofNat 966986214, Int.ofNat 2525006138, Int.ofNat 103186972, Int.ofNat 552324289, Int.ofNat 14329586, Int.ofNat 64757690, Int.ofNat 1857579, Int.ofNat 4710165,
    Int.ofNat 152784, Int.ofNat 224283, Int.ofNat 7322, Int.ofNat 7076, Int.ofNat 150, Int.ofNat 142, Int.negSucc 5, Int.ofNat 1
],
  [
    Int.negSucc 2741936176282682204, Int.ofNat 5195679077792335784, Int.negSucc 4387453349882833639, Int.ofNat 3225407870914181584, Int.negSucc 1965253012267396780, Int.ofNat 890549718052882419, Int.negSucc 206545404313981310, Int.negSucc 58405724084689658,
    Int.ofNat 54601195640803888, Int.ofNat 13152954978040832, Int.negSucc 32964913459087064, Int.ofNat 16441757339975030, Int.negSucc 8594136240815060, Int.ofNat 11047674827061305, Int.negSucc 1479958505132629, Int.negSucc 16228460620597293,
    Int.ofNat 18092677520203290, Int.negSucc 1006026376517474, Int.negSucc 12591692822283098, Int.ofNat 8427138794798452, Int.ofNat 2968381591767221, Int.negSucc 6090254936949296, Int.ofNat 966420776721610, Int.ofNat 2662610464459527,
    Int.negSucc 1231517942657313, Int.negSucc 908132771320357, Int.ofNat 687242340321429, Int.ofNat 301792661644390, Int.negSucc 295084481256098, Int.negSucc 124802418813800, Int.ofNat 108697628181040, Int.ofNat 66024415410249,
    Int.negSucc 31371739709960, Int.negSucc 36705149925475, Int.ofNat 2435705131480, Int.ofNat 18051995176551, Int.ofNat 5536828086807, Int.negSucc 6742198137196, Int.negSucc 5461702115709, Int.ofNat 1139859395396,
    Int.ofNat 3373445488701, Int.ofNat 893518542594, Int.negSucc 1578217245783, Int.negSucc 1259256528135, Int.ofNat 580976848596, Int.ofNat 1037803110519, Int.negSucc 153215060313, Int.negSucc 742283646058,
    Int.ofNat 39786188454, Int.ofNat 517341784799, Int.negSucc 102829775336, Int.negSucc 298755073313, Int.ofNat 189830233956, Int.ofNat 73717837876, Int.negSucc 188664184894, Int.ofNat 71485763499,
    Int.ofNat 92259356676, Int.negSucc 65349625401, Int.ofNat 11115809947, Int.negSucc 1821623662, Int.negSucc 27618998110, Int.ofNat 9401427418, Int.negSucc 1005112913, Int.ofNat 2181756832,
    Int.ofNat 3637625061, Int.ofNat 241147368, Int.ofNat 1117295313, Int.ofNat 29864051, Int.ofNat 160749998, Int.ofNat 4372891, Int.ofNat 13718471, Int.ofNat 433386,
    Int.ofNat 750509, Int.ofNat 25258, Int.ofNat 26959, Int.ofNat 746, Int.ofNat 624, Int.negSucc 5, Int.ofNat 8, Int.negSucc 1
],
  [
    Int.ofNat 663087082249424773, Int.negSucc 1229712506287430948, Int.ofNat 969216918676473453, Int.negSucc 623066247620376593, Int.ofNat 293634960088193291, Int.negSucc 67379242331325892, Int.negSucc 24746469738513211, Int.ofNat 19215166745137890,
    Int.ofNat 13525017327635556, Int.negSucc 25618676694776808, Int.ofNat 17810597599668858, Int.negSucc 11635287337019327, Int.ofNat 10475935158649607, Int.negSucc 1479958505132629, Int.negSucc 14851904899890520, Int.ofNat 20216698618343885,
    Int.negSucc 6324828312583953, Int.negSucc 10831513269262887, Int.ofNat 12552620000698047, Int.negSucc 1202116842499730, Int.negSucc 6819566123315015, Int.ofNat 4153247183191887, Int.ofNat 1749395245351976, Int.negSucc 2753925552178503,
    Int.ofNat 48306103224152, Int.ofNat 1249154783795067, Int.negSucc 268741121766754, Int.negSucc 496826093034695, Int.ofNat 149340639847204, Int.ofNat 203894285722815, Int.negSucc 51309500649328, Int.negSucc 90993195492375,
    Int.ofNat 6131061934356, Int.ofNat 40149474352072, Int.ofNat 8575180218470, Int.negSucc 14716002554636, Int.negSucc 9619864199628, Int.ofNat 2902731695595, Int.ofNat 6345994882578, Int.ofNat 1311723761209,
    Int.negSucc 3080896674574, Int.negSucc 2015875578567, Int.ofNat 1074462920088, Int.ofNat 1615995871973, Int.negSucc 204888330111, Int.negSucc 1086302361321, Int.negSucc 53759148407, Int.ofNat 722740727132,
    Int.ofNat 55163398850, Int.negSucc 532478526544, Int.ofNat 66265829710, Int.ofNat 377120081514, Int.negSucc 179335527525, Int.negSucc 187942306054, Int.ofNat 173291963225, Int.ofNat 12326679252,
    Int.negSucc 56914357561, Int.ofNat 65351402076, Int.negSucc 25858414409, Int.negSucc 30807847815, Int.ofNat 11280052491, Int.negSucc 9929332624, Int.ofNat 4431035292, Int.ofNat 4008174456,
    Int.ofNat 572799916, Int.ofNat 2020940188, Int.ofNat 61570561, Int.ofNat 366725944, Int.ofNat 9456276, Int.ofNat 37056098, Int.ofNat 1125957, Int.ofNat 2335750,
    Int.ofNat 79094, Int.ofNat 95432, Int.ofNat 3016, Int.ofNat 2511, Int.ofNat 21, Int.ofNat 38, Int.negSucc 4, Int.ofNat 0
],
  [
    Int.negSucc 110289159668994313, Int.ofNat 198277636279070477, Int.negSucc 140929539213453160, Int.ofNat 72692064168874161, Int.negSucc 20348493755719325, Int.negSucc 918285461895788, Int.negSucc 4491783135565817, Int.ofNat 18137250047607877,
    Int.negSucc 23858030379046834, Int.ofNat 19819413178981523, Int.negSucc 13388168358226591, Int.ofNat 7106732415041437, Int.ofNat 3253747396386087, Int.negSucc 16228460620597293, Int.ofNat 20216698618343885, Int.negSucc 8269855805777831,
    Int.negSucc 9074507881452635, Int.ofNat 14540107528538291, Int.negSucc 5102162268133976, Int.negSucc 5847103612369068, Int.ofNat 6717136409751354, Int.negSucc 377614024504635, Int.negSucc 3429052782150455, Int.ofNat 1627164899686069,
    Int.ofNat 1103612253327268, Int.negSucc 1085679217315265, Int.negSucc 252901208740750, Int.ofNat 518575797296072, Int.ofNat 55275708122657, Int.negSucc 221668003881092, Int.negSucc 28916529719381, Int.ofNat 91965314641591,
    Int.ofNat 26003178346984, Int.negSucc 35668251259487, Int.negSucc 20155961830105, Int.ofNat 10773977409312, Int.ofNat 12388558073009, Int.negSucc 701062268253, Int.negSucc 6047862933641, Int.negSucc 2244152958453,
    Int.ofNat 2208785719779, Int.ofNat 2312421818820, Int.negSucc 367593428936, Int.negSucc 1675789493316, Int.negSucc 278845316542, Int.ofNat 1084821078160, Int.ofNat 397363270954, Int.negSucc 709838631981,
    Int.negSucc 326319427201, Int.ofNat 520513907901, Int.ofNat 151857834919, Int.negSucc 366175053731, Int.ofNat 37698052688, Int.ofNat 166864722225, Int.negSucc 136742596111, Int.ofNat 12887790935,
    Int.ofNat 105515537382, Int.negSucc 57721849890, Int.negSucc 12095043474, Int.ofNat 6990893907, Int.negSucc 22747344566, Int.ofNat 7829521831, Int.ofNat 2142066105, Int.ofNat 1324371193,
    Int.ofNat 3202917565, Int.ofNat 131036430, Int.ofNat 766401382, Int.ofNat 18974499, Int.ofNat 92876794, Int.ofNat 2682681, Int.ofNat 6774401, Int.ofNat 226962,
    Int.ofNat 314892, Int.ofNat 10668, Int.ofNat 9379, Int.ofNat 187, Int.ofNat 168, Int.negSucc 10, Int.ofNat 1, Int.negSucc 0
]
]

private def bx_LL_2_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 19120024276350460, Int.negSucc 34980804419398947, Int.ofNat 27325127850001078, Int.negSucc 20161020331707418, Int.ofNat 17596148972805980, Int.negSucc 19809110470865367, Int.ofNat 22892369035245953, Int.negSucc 22283934490892861,
    Int.ofNat 16679073198961144, Int.negSucc 8168906660076403, Int.negSucc 1258423546241270, Int.ofNat 11058234146543416, Int.negSucc 18693056135898806, Int.ofNat 18092677520203290, Int.negSucc 6324828312583953, Int.negSucc 9074507881452635,
    Int.ofNat 15059512313337411, Int.negSucc 7326502433981717, Int.negSucc 4436722616724751, Int.ofNat 8128908429515004, Int.negSucc 2717448932416690, Int.negSucc 3094030811023691, Int.ofNat 3116289966391093, Int.ofNat 202160340524360,
    Int.negSucc 1647221469901681, Int.ofNat 435246706554255, Int.ofNat 656790617432094, Int.negSucc 325616694777246, Int.negSucc 247218539354847, Int.ofNat 160346576494174, Int.ofNat 105507158612013, Int.negSucc 64419143202197,
    Int.negSucc 53697172081774, Int.ofNat 19168046998849, Int.ofNat 29064398748823, Int.negSucc 768351167587, Int.negSucc 14401130731947, Int.negSucc 4571493036830, Int.ofNat 5736880136447, Int.ofNat 4487357858679,
    Int.negSucc 1372181133096, Int.negSucc 2958453315902, Int.negSucc 349898262817, Int.ofNat 1646954515831, Int.ofNat 736228910165, Int.negSucc 860899498822, Int.negSucc 638974271279, Int.ofNat 491778163890,
    Int.ofNat 439648567564, Int.negSucc 386097732017, Int.negSucc 199740858779, Int.ofNat 343543674976, Int.negSucc 25574053691, Int.negSucc 237312300997, Int.ofNat 130520593423, Int.ofNat 78397079296,
    Int.negSucc 75827654210, Int.ofNat 34401249218, Int.negSucc 9122359978, Int.negSucc 33516059957, Int.ofNat 11489709472, Int.negSucc 3808985738, Int.ofNat 2857208524, Int.ofNat 4260758137,
    Int.ofNat 293112081, Int.ofNat 1458667223, Int.ofNat 36101940, Int.ofNat 215936857, Int.ofNat 5862492, Int.ofNat 18338186, Int.ofNat 599731, Int.ofNat 971065,
    Int.ofNat 34033, Int.ofNat 32655, Int.ofNat 892, Int.ofNat 669, Int.negSucc 17, Int.ofNat 6, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 12074104479507173, Int.ofNat 23638905035873007, Int.negSucc 22371266511920928, Int.ofNat 20804176823833633, Int.negSucc 18940854312351124, Int.ofNat 16029618737912125, Int.negSucc 11091313855639132, Int.ofNat 3935430993242599,
    Int.ofNat 4372025282586081, Int.negSucc 12069469923600547, Int.ofNat 17375256932365119, Int.negSucc 18252733169914977, Int.ofNat 12633005227932586, Int.negSucc 1006026376517474, Int.negSucc 10831513269262887, Int.ofNat 14540107528538291,
    Int.negSucc 7326502433981717, Int.negSucc 3809290052696685, Int.ofNat 8635980721640887, Int.negSucc 4399294194004385, Int.negSucc 2261214982679602, Int.ofNat 4067139422206057, Int.negSucc 1031822853751872, Int.negSucc 1686582186430643,
    Int.ofNat 1259003164013865, Int.ofNat 388888518578351, Int.negSucc 721124840329367, Int.negSucc 17133332651745, Int.ofNat 332969005992041, Int.negSucc 27060722244203, Int.negSucc 148791580224113, Int.ofNat 9795337509314,
    Int.ofNat 67796773447508, Int.ofNat 4458570961408, Int.negSucc 29537796261369, Int.negSucc 9095978924754, Int.ofNat 10698272797789, Int.ofNat 8007266755917, Int.negSucc 2233609925006, Int.negSucc 5160690915189,
    Int.negSucc 769538750052, Int.ofNat 2711361475515, Int.ofNat 1386847649819, Int.negSucc 1271649149881, Int.negSucc 1190792230962, Int.ofNat 595859946979, Int.ofNat 867859849289, Int.negSucc 342647878332,
    Int.negSucc 618944725837, Int.ofNat 311733687055, Int.ofNat 385343085157, Int.negSucc 311534487429, Int.negSucc 141026862995, Int.ofNat 213987634561, Int.negSucc 43199076024, Int.negSucc 47140790194,
    Int.ofNat 92945300217, Int.negSucc 38997556772, Int.negSucc 30830852902, Int.ofNat 12580607656, Int.negSucc 14825458107, Int.ofNat 5565259287, Int.ofNat 4224580653, Int.ofNat 673172096,
    Int.ofNat 2502394837, Int.ofNat 67772395, Int.ofNat 465133415, Int.ofNat 11753138, Int.ofNat 46382990, Int.ofNat 1462331, Int.ofNat 2804773, Int.ofNat 99481,
    Int.ofNat 106356, Int.ofNat 3404, Int.ofNat 2463, Int.negSucc 6, Int.ofNat 29, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2648579489518836, Int.negSucc 4772782818810841, Int.ofNat 3229938047666399, Int.negSucc 722017867478525, Int.negSucc 2695722892360429, Int.ofNat 6879327081955406, Int.negSucc 11374496241317704, Int.ofNat 15269889130511227,
    Int.negSucc 17331341249330543, Int.ofNat 16392753122839558, Int.negSucc 11769971064975801, Int.ofNat 3729299694238592, Int.ofNat 5739778488080989, Int.negSucc 12591692822283098, Int.ofNat 12552620000698047, Int.negSucc 5102162268133976,
    Int.negSucc 4436722616724751, Int.ofNat 8635980721640887, Int.negSucc 4993948750182023, Int.negSucc 1621214042771749, Int.ofNat 4479019641362185, Int.negSucc 2098808611415529, Int.negSucc 1329767640282720, Int.ofNat 1895379571046862,
    Int.negSucc 177096387186976, Int.negSucc 911240336399142, Int.ofNat 391314791627800, Int.ofNat 338072023276973, Int.negSucc 253245883035983, Int.negSucc 122064801632536, Int.ofNat 126392259139006, Int.ofNat 54355115262885,
    Int.negSucc 56532329310349, Int.negSucc 30974004063299, Int.ofNat 22287123805742, Int.ofNat 18774882375433, Int.negSucc 6324598049408, Int.negSucc 10513168882439, Int.negSucc 154048295363, Int.ofNat 5125542729812,
    Int.ofNat 1973441132952, Int.negSucc 2064341881808, Int.negSucc 1962069230240, Int.ofNat 627887586220, Int.ofNat 1457766515770, Int.negSucc 83186490726, Int.negSucc 985814119764, Int.negSucc 46002214346,
    Int.ofNat 671408705305, Int.negSucc 37671348611, Int.negSucc 411652038104, Int.ofNat 168087025591, Int.ofNat 146231255421, Int.negSucc 205933576874, Int.ofNat 48313496740, Int.ofNat 120478068316,
    Int.negSucc 73355601208, Int.negSucc 2514445571, Int.ofNat 5995377871, Int.negSucc 28904336033, Int.ofNat 9502027434, Int.ofNat 1500041457, Int.ofNat 1515829778, Int.ofNat 3796041329,
    Int.ofNat 132302785, Int.ofNat 925845005, Int.ofNat 21672737, Int.ofNat 109686749, Int.ofNat 3289791, Int.ofNat 7601524, Int.ofNat 268753, Int.ofNat 324965,
    Int.ofNat 11348, Int.ofNat 8461, Int.ofNat 108, Int.ofNat 117, Int.negSucc 17, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 6689535271365127, Int.negSucc 13571071728809903, Int.ofNat 14085618050069920, Int.negSucc 14749788816327339, Int.ofNat 15265197960101567, Int.negSucc 15213965318334067, Int.ofNat 14080372290028333, Int.negSucc 11382170455933271,
    Int.ofNat 6898469265324825, Int.negSucc 946729554891064, Int.negSucc 5418959239116619, Int.ofNat 10399584280541590, Int.negSucc 11848483546849949, Int.ofNat 8427138794798452, Int.negSucc 1202116842499730, Int.negSucc 5847103612369068,
    Int.ofNat 8128908429515004, Int.negSucc 4399294194004385, Int.negSucc 1621214042771749, Int.ofNat 4575096913774338, Int.negSucc 2691050094459003, Int.negSucc 911821104918147, Int.ofNat 2236149295535538, Int.negSucc 784491640529626,
    Int.negSucc 845961766570638, Int.ofNat 798144567324991, Int.ofNat 143783716369482, Int.negSucc 446840449094267, Int.ofNat 37166761407355, Int.ofNat 208576745312686, Int.negSucc 42939630086860, Int.negSucc 96418939654827,
    Int.ofNat 19799143826529, Int.ofNat 47450999933821, Int.negSucc 3200150499687, Int.negSucc 23810578735974, Int.negSucc 3945752831146, Int.ofNat 11009155825452, Int.ofNat 5174200838692, Int.negSucc 4178772717505,
    Int.negSucc 4004986825282, Int.ofNat 983576438015, Int.ofNat 2540660278974, Int.ofNat 159909999611, Int.negSucc 1481686171531, Int.negSucc 381572307234, Int.ofNat 882410218308, Int.ofNat 292033203609,
    Int.negSucc 615820651186, Int.negSucc 86125361544, Int.ofNat 459416099870, Int.negSucc 114634501479, Int.negSucc 270495533080, Int.ofNat 180732546708, Int.ofNat 65604805705, Int.negSucc 86959767704,
    Int.ofNat 53411992182, Int.negSucc 13939352852, Int.negSucc 39020818907, Int.ofNat 13650432947, Int.negSucc 5704144860, Int.ofNat 3208676373, Int.ofNat 4891161261, Int.ofNat 277878670,
    Int.ofNat 1695152120, Int.ofNat 37136382, Int.ofNat 242544799, Int.ofNat 6814436, Int.ofNat 19360430, Int.ofNat 674234, Int.ofNat 933658, Int.ofNat 34223,
    Int.ofNat 27230, Int.ofNat 632, Int.ofNat 434, Int.negSucc 36, Int.ofNat 1, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4434413940907458, Int.ofNat 8651619820642806, Int.negSucc 7967874283749244, Int.ofNat 6748654896055239, Int.negSucc 4900561276892383, Int.ofNat 2376989535677117, Int.ofNat 759520822951481, Int.negSucc 4223847650826866,
    Int.ofNat 7452830890644698, Int.negSucc 9610707053203491, Int.ofNat 9788025222346241, Int.negSucc 7376242291846250, Int.ofNat 2616739802321021, Int.ofNat 2968381591767221, Int.negSucc 6819566123315015, Int.ofNat 6717136409751354,
    Int.negSucc 2717448932416690, Int.negSucc 2261214982679602, Int.ofNat 4479019641362185, Int.negSucc 2691050094459003, Int.negSucc 733552476395677, Int.ofNat 2359133693817628, Int.negSucc 1219801284674451, Int.negSucc 650712175910414,
    Int.ofNat 1075823944031262, Int.negSucc 159033769364650, Int.negSucc 518481951140119, Int.ofNat 263045277192514, Int.ofNat 191501498883021, Int.negSucc 174548299508057, Int.negSucc 66771674673752, Int.ofNat 92807912177543,
    Int.ofNat 28890447320411, Int.negSucc 44216022008697, Int.negSucc 17535523097967, Int.ofNat 18370126824069, Int.ofNat 12052484080233, Int.negSucc 5829949430359, Int.negSucc 7748012566841, Int.ofNat 653630790953,
    Int.ofNat 4425556981825, Int.ofNat 969006776261, Int.negSucc 2334680238089, Int.negSucc 1149428287259, Int.ofNat 1223944610541, Int.ofNat 914987540538, Int.negSucc 707585756590, Int.negSucc 651670012653,
    Int.ofNat 521720939932, Int.ofNat 379257187512, Int.negSucc 422485511279, Int.negSucc 103840837664, Int.ofNat 254153830720, Int.negSucc 85444776177, Int.negSucc 45874539811, Int.ofNat 116266005463,
    Int.negSucc 48580817597, Int.negSucc 33325382601, Int.ofNat 15033411150, Int.negSucc 18175237611, Int.ofNat 6195471185, Int.ofNat 4800218774, Int.ofNat 617682095, Int.ofNat 2832165556,
    Int.ofNat 60832419, Int.ofNat 501236711, Int.ofNat 12943692, Int.ofNat 46395659, Int.ofNat 1574146, Int.ofNat 2527486, Int.ofNat 95036, Int.ofNat 82400,
    Int.ofNat 2484, Int.ofNat 1486, Int.negSucc 63, Int.ofNat 7, Int.negSucc 9, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2138506421558471, Int.ofNat 4448000232503545, Int.negSucc 4944031195805744, Int.ofNat 5698964562718400, Int.negSucc 6593128841789041, Int.ofNat 7426363081041394, Int.negSucc 7922418331651613, Int.ofNat 7741572594618775,
    Int.negSucc 6568679240616738, Int.ofNat 4242591182223476, Int.negSucc 950029716402137, Int.negSucc 2639116483140628, Int.ofNat 5392556259172503, Int.negSucc 6090254936949296, Int.ofNat 4153247183191887, Int.negSucc 377614024504635,
    Int.negSucc 3094030811023691, Int.ofNat 4067139422206057, Int.negSucc 2098808611415529, Int.negSucc 911821104918147, Int.ofNat 2359133693817628, Int.negSucc 1374915208040790, Int.negSucc 500074222399045, Int.ofNat 1211704210518820,
    Int.negSucc 436229761115835, Int.negSucc 477300148812113, Int.ofNat 468459906028840, Int.ofNat 79073217589540, Int.negSucc 275400079093052, Int.ofNat 30457315273532, Int.ofNat 135297844370207, Int.negSucc 34701441594077,
    Int.negSucc 65840815039870, Int.ofNat 19314048165107, Int.ofNat 33615231166646, Int.negSucc 6903146062716, Int.negSucc 17390239639162, Int.ofNat 306184664871, Int.ofNat 8586611481488, Int.ofNat 2064083461298,
    Int.negSucc 3847298832628, Int.negSucc 2314100254625, Int.ofNat 1531881677298, Int.ofNat 1815084347812, Int.negSucc 543315340714, Int.negSucc 1240030248181, Int.ofNat 201254760398, Int.ofNat 815142436171,
    Int.negSucc 186267651117, Int.negSucc 471515749794, Int.ofNat 266176889799, Int.ofNat 150714260089, Int.negSucc 263420124816, Int.ofNat 67514293677, Int.ofNat 140312502609, Int.negSucc 87943868717,
    Int.negSucc 13503554, Int.ofNat 8381429164, Int.negSucc 33796630980, Int.ofNat 10654521094, Int.ofNat 1954340601, Int.ofNat 1379893064, Int.ofNat 4256305385, Int.ofNat 101100995,
    Int.ofNat 966736856, Int.ofNat 22401389, Int.ofNat 104714178, Int.ofNat 3420541, Int.ofNat 6458026, Int.ofNat 245506, Int.ofNat 235062, Int.ofNat 8152,
    Int.ofNat 4754, Int.negSucc 65, Int.ofNat 34, Int.negSucc 22, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2706806211500825, Int.negSucc 5355765585822018, Int.ofNat 5167251183506734, Int.negSucc 4795028625827838, Int.ofNat 4168280944303337, Int.negSucc 3206026321745686, Int.ofNat 1862754120472314, Int.negSucc 162630377722239,
    Int.negSucc 1731995316892960, Int.ofNat 3499475169963909, Int.negSucc 4663560874918380, Int.ofNat 4732330934250791, Int.negSucc 3422752491844147, Int.ofNat 966420776721610, Int.ofNat 1749395245351976, Int.negSucc 3429052782150455,
    Int.ofNat 3116289966391093, Int.negSucc 1031822853751872, Int.negSucc 1329767640282720, Int.ofNat 2236149295535538, Int.negSucc 1219801284674451, Int.negSucc 500074222399045, Int.ofNat 1249244523950631, Int.negSucc 592419406912700,
    Int.negSucc 402054870383305, Int.ofNat 600905551036876, Int.negSucc 69103462892629, Int.negSucc 315512489013402, Int.ofNat 155039572146015, Int.ofNat 122853645068785, Int.negSucc 112382804481079, Int.negSucc 43447308713154,
    Int.ofNat 64338112474876, Int.ofNat 19074189213631, Int.negSucc 33728496003388, Int.negSucc 12233155659415, Int.ofNat 16257927004659, Int.ofNat 8913668773253, Int.negSucc 6776542179342, Int.negSucc 6041551685879,
    Int.ofNat 2127010530964, Int.ofNat 3724196793541, Int.negSucc 270087936870, Int.negSucc 2162896598381, Int.negSucc 234178264819, Int.ofNat 1262453587724, Int.ofNat 230645251484, Int.negSucc 824818324181,
    Int.negSucc 41192016427, Int.ofNat 573161990763, Int.negSucc 161148907128, Int.negSucc 321910196624, Int.ofNat 220553844284, Int.ofNat 74524755443, Int.negSucc 106330491854, Int.ofNat 62686984927,
    Int.negSucc 12458830891, Int.negSucc 45771797968, Int.ofNat 15856427194, Int.negSucc 5450315522, Int.ofNat 2949351375, Int.ofNat 5592698454, Int.ofNat 184542846, Int.ofNat 1735642714,
    Int.ofNat 35009110, Int.ofNat 222737077, Int.ofNat 6904332, Int.ofNat 15598955, Int.ofNat 593620, Int.ofNat 633540, Int.ofNat 23830, Int.ofNat 14281,
    Int.ofNat 87, Int.ofNat 128, Int.negSucc 51, Int.negSucc 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 443415201712431, Int.negSucc 971947036384615, Int.ofNat 1224075364130231, Int.negSucc 1626817191439842, Int.ofNat 2146383830662798, Int.negSucc 2717954943815103, Int.ofNat 3236700129767691, Int.negSucc 3556211351386376,
    Int.ofNat 3502111015520170, Int.negSucc 2923457959616438, Int.ofNat 1762252965029003, Int.negSucc 157499716992161, Int.negSucc 1511612362964328, Int.ofNat 2662610464459527, Int.negSucc 2753925552178503, Int.ofNat 1627164899686069,
    Int.ofNat 202160340524360, Int.negSucc 1686582186430643, Int.ofNat 1895379571046862, Int.negSucc 784491640529626, Int.negSucc 650712175910414, Int.ofNat 1211704210518820, Int.negSucc 592419406912700, Int.negSucc 367799557974510,
    Int.ofNat 657651450337944, Int.negSucc 184302910220318, Int.negSucc 306970743244472, Int.ofNat 261708283176584, Int.ofNat 69030454828666, Int.negSucc 172414832512539, Int.ofNat 13343811596784, Int.ofNat 90713402697245,
    Int.negSucc 22857285215205, Int.negSucc 46063690820402, Int.ofNat 13357537425262, Int.ofNat 24516891256628, Int.negSucc 4467180263643, Int.negSucc 13389986201292, Int.negSucc 71674047482, Int.ofNat 7086600374805,
    Int.ofNat 1523862831052, Int.negSucc 3600348212976, Int.negSucc 1551833908947, Int.ofNat 1833456738164, Int.ofNat 1169359752338, Int.negSucc 1012783195766, Int.negSucc 797005719208, Int.ofNat 687899459702,
    Int.ofNat 454473326565, Int.negSucc 525373945618, Int.negSucc 127654872650, Int.ofNat 315370348934, Int.negSucc 95697645095, Int.negSucc 68173543965, Int.ofNat 135489707214, Int.negSucc 50395204332,
    Int.negSucc 42622311121, Int.ofNat 19310125267, Int.negSucc 18502275569, Int.ofNat 5841713162, Int.ofNat 6003445726, Int.ofNat 382749005, Int.ofNat 2887672703, Int.ofNat 48882865,
    Int.ofNat 446675544, Int.ofNat 12889002, Int.ofNat 35668137, Int.ofNat 1348368, Int.ofNat 1616274, Int.ofNat 63834, Int.ofNat 40437, Int.ofNat 795,
    Int.ofNat 430, Int.negSucc 107, Int.negSucc 4, Int.negSucc 8, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def bx_LL_2_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 1205792030342939, Int.ofNat 2400868510401468, Int.negSucc 2363755599628381, Int.ofNat 2276002950921838, Int.negSucc 2105761131854411, Int.ofNat 1809428654136822, Int.negSucc 1350562108550899, Int.ofNat 709433961178761,
    Int.ofNat 87170684445612, Int.negSucc 946828736846850, Int.ofNat 1698143083117455, Int.negSucc 2113023842462538, Int.ofNat 1982458689271590, Int.negSucc 1231517942657313, Int.ofNat 48306103224152, Int.ofNat 1103612253327268,
    Int.negSucc 1647221469901681, Int.ofNat 1259003164013865, Int.negSucc 177096387186976, Int.negSucc 845961766570638, Int.ofNat 1075823944031262, Int.negSucc 436229761115835, Int.negSucc 402054870383305, Int.ofNat 657651450337944,
    Int.negSucc 226203916285538, Int.negSucc 286546867058946, Int.ofNat 325444900496938, Int.ofNat 4784827863716, Int.negSucc 201561558598621, Int.ofNat 78688376298672, Int.ofNat 89348842513089, Int.negSucc 70306186993018,
    Int.negSucc 33970423490933, Int.ofNat 44314823175170, Int.ofNat 14017191872249, Int.negSucc 23946541569267, Int.negSucc 7960355815678, Int.ofNat 11646010475190, Int.ofNat 5617181274611, Int.negSucc 5100594039563,
    Int.negSucc 4017984907009, Int.ofNat 1998805939394, Int.ofNat 2705567155420, Int.negSucc 707374407461, Int.negSucc 1721985503010, Int.ofNat 257422346711, Int.ofNat 1080986579218, Int.negSucc 212392408164,
    Int.negSucc 622552189810, Int.ofNat 299918142151, Int.ofNat 225593468365, Int.negSucc 307498113609, Int.ofNat 50909430117, Int.ofNat 174851342294, Int.negSucc 98758236084, Int.negSucc 11796222740,
    Int.ofNat 16170143765, Int.negSucc 36039152044, Int.ofNat 10515505152, Int.ofNat 4102762270, Int.ofNat 856748448, Int.ofNat 4417898789, Int.ofNat 60689278, Int.ofNat 844485021,
    Int.ofNat 22073816, Int.ofNat 77303687, Int.ofNat 2882595, Int.ofNat 3909510, Int.ofNat 159146, Int.ofNat 108261, Int.ofNat 3117, Int.ofNat 1321,
    Int.negSucc 200, Int.negSucc 8, Int.negSucc 20, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 70930328089244, Int.ofNat 175936028995326, Int.negSucc 274311349625320, Int.ofNat 437138550751916, Int.negSucc 653061950047298, Int.ofNat 907000368041755, Int.negSucc 1163278642064551, Int.ofNat 1373158224601663,
    Int.negSucc 1466677078556666, Int.ofNat 1372468436841809, Int.negSucc 1036615288448648, Int.ofNat 462825241889587, Int.ofNat 251399436646120, Int.negSucc 908132771320357, Int.ofNat 1249154783795067, Int.negSucc 1085679217315265,
    Int.ofNat 435246706554255, Int.ofNat 388888518578351, Int.negSucc 911240336399142, Int.ofNat 798144567324991, Int.negSucc 159033769364650, Int.negSucc 477300148812113, Int.ofNat 600905551036876, Int.negSucc 184302910220318,
    Int.negSucc 286546867058946, Int.ofNat 345279953890859, Int.negSucc 38049178700475, Int.negSucc 206741902686136, Int.ofNat 132376353487200, Int.ofNat 68338602890256, Int.negSucc 105851839036568, Int.negSucc 4759577434901,
    Int.ofNat 63108472410935, Int.negSucc 11163606919905, Int.negSucc 34826955335516, Int.ofNat 9446572842048, Int.ofNat 19261187765995, Int.negSucc 4582935115699, Int.negSucc 10648476898906, Int.ofNat 1157267339961,
    Int.ofNat 5783502818427, Int.ofNat 335389579665, Int.negSucc 3098222678579, Int.negSucc 637735443285, Int.ofNat 1695612527342, Int.ofNat 482135248088, Int.negSucc 1042126460883, Int.negSucc 181992677674,
    Int.ofNat 710628601723, Int.negSucc 109955664062, Int.negSucc 419214675415, Int.ofNat 233166095640, Int.ofNat 126925180706, Int.negSucc 135947581491, Int.ofNat 52535233865, Int.negSucc 244638579,
    Int.negSucc 53012137966, Int.ofNat 16929224799, Int.negSucc 1891828266, Int.ofNat 1912727384, Int.ofNat 6129500333, Int.ofNat 69545397, Int.ofNat 1504415760, Int.ofNat 34172213,
    Int.ofNat 158982543, Int.ofNat 5803013, Int.ofNat 8979346, Int.ofNat 372803, Int.ofNat 274657, Int.ofNat 9563, Int.ofNat 3772, Int.negSucc 326,
    Int.negSucc 12, Int.negSucc 47, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 455634864614837, Int.negSucc 910398825769329, Int.ofNat 901275922328996, Int.negSucc 880252052594644, Int.ofNat 830875226207081, Int.negSucc 741654805949445, Int.ofNat 591762293782052, Int.negSucc 374131883435932,
    Int.ofNat 85015097696067, Int.ofNat 247787346786533, Int.negSucc 575964904263100, Int.ofNat 814282350934663, Int.negSucc 873703838249127, Int.ofNat 687242340321429, Int.negSucc 268741121766754, Int.negSucc 252901208740750,
    Int.ofNat 656790617432094, Int.negSucc 721124840329367, Int.ofNat 391314791627800, Int.ofNat 143783716369482, Int.negSucc 518481951140119, Int.ofNat 468459906028840, Int.negSucc 69103462892629, Int.negSucc 306970743244472,
    Int.ofNat 325444900496938, Int.negSucc 38049178700475, Int.negSucc 205345346211711, Int.ofNat 162586246556009, Int.ofNat 44046035666014, Int.negSucc 126680755187334, Int.ofNat 28433692242125, Int.ofNat 65952128690452,
    Int.negSucc 38973571526092, Int.negSucc 29878682693354, Int.ofNat 29171735814863, Int.ofNat 14687846360384, Int.negSucc 17703069675225, Int.negSucc 8563222406500, Int.ofNat 9393630258598, Int.ofNat 5432726292060,
    Int.negSucc 4531658507194, Int.negSucc 3416880339267, Int.ofNat 2126326070330, Int.ofNat 2079739084353, Int.negSucc 1085695337456, Int.negSucc 1263543757858, Int.ofNat 720047489130, Int.ofNat 719924114498,
    Int.negSucc 585032911888, Int.negSucc 276532509450, Int.ofNat 397154348217, Int.negSucc 39782497862, Int.negSucc 126549068503, Int.ofNat 139761744728, Int.negSucc 35932799551, Int.negSucc 59772300845,
    Int.ofNat 23837047059, Int.negSucc 13617963580, Int.ofNat 4042876956, Int.ofNat 7501630321, Int.ofNat 88755953, Int.ofNat 2522372325, Int.ofNat 46425897, Int.ofNat 310582950,
    Int.ofNat 10992097, Int.ofNat 19610149, Int.ofNat 825698, Int.ofNat 661491, Int.ofNat 25602, Int.ofNat 10114, Int.negSucc 414, Int.negSucc 11,
    Int.negSucc 104, Int.negSucc 4, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 36265021190007, Int.negSucc 83902950422326, Int.ofNat 117596701645585, Int.negSucc 173000815638018, Int.ofNat 247820153146494, Int.negSucc 336386880568392, Int.ofNat 429320688827339, Int.negSucc 509045646574852,
    Int.ofNat 554560419666347, Int.negSucc 537029346595786, Int.ofNat 436271722336490, Int.negSucc 240921329350114, Int.negSucc 23853919682553, Int.ofNat 301792661644390, Int.negSucc 496826093034695, Int.ofNat 518575797296072,
    Int.negSucc 325616694777246, Int.negSucc 17133332651745, Int.ofNat 338072023276973, Int.negSucc 446840449094267, Int.ofNat 263045277192514, Int.ofNat 79073217589540, Int.negSucc 315512489013402, Int.ofNat 261708283176584,
    Int.ofNat 4784827863716, Int.negSucc 206741902686136, Int.ofNat 162586246556009, Int.ofNat 33412761344266, Int.negSucc 136228719560190, Int.ofNat 54341329475735, Int.ofNat 61096660324180, Int.negSucc 61294701885664,
    Int.negSucc 14754061838407, Int.ofNat 42526635227514, Int.negSucc 746668412069, Int.negSucc 25374711236302, Int.ofNat 2468749212135, Int.ofNat 14457989162123, Int.negSucc 1072301473575, Int.negSucc 8126258503900,
    Int.ofNat 31258508064, Int.ofNat 4557526141022, Int.ofNat 304446488424, Int.negSucc 2579887922412, Int.negSucc 279963697601, Int.ofNat 1525453325672, Int.ofNat 78964075666, Int.negSucc 903952048450,
    Int.ofNat 170881263751, Int.ofNat 411204922932, Int.negSucc 296104669390, Int.negSucc 33819959942, Int.ofNat 216697302002, Int.negSucc 91494317476, Int.negSucc 43536714003, Int.ofNat 28010198000,
    Int.negSucc 31583338521, Int.ofNat 7900305103, Int.ofNat 7575575895, Int.ofNat 170233383, Int.ofNat 3971821868, Int.ofNat 51503078, Int.ofNat 576891184, Int.ofNat 19548740,
    Int.ofNat 40774843, Int.ofNat 1736453, Int.ofNat 1514723, Int.ofNat 62318, Int.ofNat 25601, Int.negSucc 239, Int.ofNat 11, Int.negSucc 212,
    Int.negSucc 9, Int.negSucc 12, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 153636110808407, Int.ofNat 306400974401090, Int.negSucc 301545258082842, Int.ofNat 291759010913533, Int.negSucc 271980712072946, Int.ofNat 238448086727120, Int.negSucc 185202153247015, Int.ofNat 108935649800240,
    Int.negSucc 9429889874585, Int.negSucc 107078745203038, Int.ofNat 223526742300213, Int.negSucc 315116952202988, Int.ofNat 347402641488507, Int.negSucc 295084481256098, Int.ofNat 149340639847204, Int.ofNat 55275708122657,
    Int.negSucc 247218539354847, Int.ofNat 332969005992041, Int.negSucc 253245883035983, Int.ofNat 37166761407355, Int.ofNat 191501498883021, Int.negSucc 275400079093052, Int.ofNat 155039572146015, Int.ofNat 69030454828666,
    Int.negSucc 201561558598621, Int.ofNat 132376353487200, Int.ofNat 44046035666014, Int.negSucc 136228719560190, Int.ofNat 64227154935645, Int.ofNat 57035977808459, Int.negSucc 75638735983134, Int.negSucc 111403515672,
    Int.ofNat 48625681663152, Int.negSucc 18418088071805, Int.negSucc 24749921671109, Int.ofNat 17168311384770, Int.ofNat 12171455623593, Int.negSucc 11147232366342, Int.negSucc 6653072030418, Int.ofNat 6196729356272,
    Int.ofNat 4029896128128, Int.negSucc 3236976059518, Int.negSucc 2462011541878, Int.ofNat 1712783851267, Int.ofNat 1433491337504, Int.negSucc 1048187093897, Int.negSucc 705907839159, Int.ofNat 772727605526,
    Int.ofNat 154742884514, Int.negSucc 533851288936, Int.ofNat 156840911465, Int.ofNat 231700898756, Int.negSucc 156495369531, Int.ofNat 7189698838, Int.ofNat 23819458186, Int.negSucc 53904280154,
    Int.ofNat 14141205841, Int.ofNat 4930995880, Int.ofNat 444395293, Int.ofNat 5852454749, Int.ofNat 35327316, Int.ofNat 1019698087, Int.ofNat 32510298, Int.ofNat 80818804,
    Int.ofNat 3477539, Int.ofNat 3302099, Int.ofNat 140824, Int.ofNat 61398, Int.ofNat 762, Int.ofNat 101, Int.negSucc 404, Int.negSucc 19,
    Int.negSucc 29, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36949477015404, Int.ofNat 76452028528885, Int.negSucc 87390787180210, Int.ofNat 102934947121012, Int.negSucc 125356316158399, Int.ofNat 149573048856822, Int.negSucc 175070683498099, Int.ofNat 194043406914867,
    Int.negSucc 201489962845130, Int.ofNat 187724620170255, Int.negSucc 146235257263367, Int.ofNat 74399141310996, Int.ofNat 22888512526856, Int.negSucc 124802418813800, Int.ofNat 203894285722815, Int.negSucc 221668003881092,
    Int.ofNat 160346576494174, Int.negSucc 27060722244203, Int.negSucc 122064801632536, Int.ofNat 208576745312686, Int.negSucc 174548299508057, Int.ofNat 30457315273532, Int.ofNat 122853645068785, Int.negSucc 172414832512539,
    Int.ofNat 78688376298672, Int.ofNat 68338602890256, Int.negSucc 126680755187334, Int.ofNat 54341329475735, Int.ofNat 57035977808459, Int.negSucc 80701599687224, Int.ofNat 7759104421657, Int.ofNat 50944126956142,
    Int.negSucc 30772410825023, Int.negSucc 19731452450040, Int.ofNat 28559778199228, Int.ofNat 4162390599460, Int.negSucc 19554451483175, Int.ofNat 212400667195, Int.ofNat 11707459795720, Int.negSucc 456435210584,
    Int.negSucc 6572335282989, Int.ofNat 124028220042, Int.ofNat 3604286428948, Int.negSucc 43281396303, Int.negSucc 2036945208160, Int.ofNat 194271615748, Int.ofNat 1187346936185, Int.negSucc 391223957751,
    Int.negSucc 591289758018, Int.ofNat 412403795475, Int.ofNat 132604555717, Int.negSucc 205847722058, Int.ofNat 95806655892, Int.ofNat 3766346223, Int.negSucc 75215073481, Int.ofNat 23083087715,
    Int.negSucc 2165700504, Int.ofNat 1172047290, Int.ofNat 8020418108, Int.negSucc 23900572, Int.ofNat 1716535426, Int.ofNat 50210020, Int.ofNat 152881185, Int.ofNat 6645291,
    Int.ofNat 6861284, Int.ofNat 299099, Int.ofNat 139880, Int.ofNat 3785, Int.ofNat 361, Int.negSucc 713, Int.negSucc 37, Int.negSucc 64,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 43406909156751, Int.negSucc 84862186931548, Int.ofNat 82457061502989, Int.negSucc 75241102542291, Int.ofNat 66145525511677, Int.negSucc 49895243843137, Int.ofNat 29737910700201, Int.negSucc 515650351746,
    Int.negSucc 32335491823802, Int.ofNat 70964195004865, Int.negSucc 105117146391637, Int.ofNat 130754804516694, Int.negSucc 134001128813084, Int.ofNat 108697628181040, Int.negSucc 51309500649328, Int.negSucc 28916529719381,
    Int.ofNat 105507158612013, Int.negSucc 148791580224113, Int.ofNat 126392259139006, Int.negSucc 42939630086860, Int.negSucc 66771674673752, Int.ofNat 135297844370207, Int.negSucc 112382804481079, Int.ofNat 13343811596784,
    Int.ofNat 89348842513089, Int.negSucc 105851839036568, Int.ofNat 28433692242125, Int.ofNat 61096660324180, Int.negSucc 75638735983134, Int.ofNat 7759104421657, Int.ofNat 51618799772120, Int.negSucc 36157014552890,
    Int.negSucc 15424062173701, Int.ofNat 33722320464658, Int.negSucc 4369879070064, Int.negSucc 22697764637792, Int.ofNat 8989519289269, Int.ofNat 13355346744142, Int.negSucc 7163499410829, Int.negSucc 7395938779178,
    Int.ofNat 4450732115333, Int.ofNat 3961122224535, Int.negSucc 2577534848402, Int.negSucc 2091767717945, Int.ofNat 1590060368174, Int.ofNat 1029690065792, Int.negSucc 1075024613756, Int.negSucc 324729078131,
    Int.ofNat 640267985422, Int.negSucc 105424042030, Int.negSucc 201744968704, Int.ofNat 210776602777, Int.negSucc 39595216066, Int.negSucc 86388228554, Int.ofNat 34193263802, Int.negSucc 15387338038,
    Int.ofNat 2794417050, Int.ofNat 10113407104, Int.negSucc 153578637, Int.ofNat 2753936143, Int.ofNat 71147436, Int.ofNat 276321481, Int.ofNat 12133248, Int.ofNat 13603294,
    Int.ofNat 601921, Int.ofNat 303319, Int.ofNat 11065, Int.ofNat 1009, Int.negSucc 1155, Int.negSucc 66, Int.negSucc 135, Int.negSucc 5,
    Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26920878009023, Int.negSucc 54250675786510, Int.ofNat 56925478658635, Int.negSucc 60180412792107, Int.ofNat 64737624085256, Int.negSucc 68872640012028, Int.ofNat 71827283958856, Int.negSucc 71985461045153,
    Int.ofNat 66559457242164, Int.negSucc 54880895055861, Int.ofNat 33136571272119, Int.negSucc 4375356202038, Int.negSucc 32254428312277, Int.ofNat 66024415410249, Int.negSucc 90993195492375, Int.ofNat 91965314641591,
    Int.negSucc 64419143202197, Int.ofNat 9795337509314, Int.ofNat 54355115262885, Int.negSucc 96418939654827, Int.ofNat 92807912177543, Int.negSucc 34701441594077, Int.negSucc 43447308713154, Int.ofNat 90713402697245,
    Int.negSucc 70306186993018, Int.negSucc 4759577434901, Int.ofNat 65952128690452, Int.negSucc 61294701885664, Int.negSucc 111403515672, Int.ofNat 50944126956142, Int.negSucc 36157014552890, Int.negSucc 13936062023685,
    Int.ofNat 34739465753928, Int.negSucc 9682195083098, Int.negSucc 21222649832346, Int.ofNat 15613303478889, Int.ofNat 10489808001770, Int.negSucc 12884641522073, Int.negSucc 4675134038480, Int.ofNat 8477589040309,
    Int.ofNat 1945460469795, Int.negSucc 5018606143666, Int.negSucc 719206387109, Int.ofNat 2864343173401, Int.ofNat 91321462569, Int.negSucc 1582451705539, Int.ofNat 304030103191, Int.ofNat 703643658746,
    Int.negSucc 454224110455, Int.negSucc 103114339704, Int.ofNat 322324942603, Int.negSucc 110465514624, Int.negSucc 75634592953, Int.ofNat 45533410300, Int.negSucc 35770134305, Int.ofNat 5956444031,
    Int.ofNat 11495412965, Int.negSucc 379529387, Int.ofNat 4213795197, Int.ofNat 90366923, Int.ofNat 477728095, Int.ofNat 21186649, Int.ofNat 25759482, Int.ofNat 1154183,
    Int.ofNat 626921, Int.ofNat 26397, Int.ofNat 2466, Int.negSucc 1686, Int.negSucc 112, Int.negSucc 269, Int.negSucc 11, Int.negSucc 9,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 6006356598831, Int.ofNat 10733214926691, Int.negSucc 9453862083772, Int.ofNat 5484400199457, Int.negSucc 1219235442709, Int.negSucc 5939352626818, Int.ofNat 13655002029059, Int.negSucc 23844597239954,
    Int.ofNat 33944701384703, Int.negSucc 44159078891954, Int.ofNat 51450024055212, Int.negSucc 53528921584788, Int.ofNat 47864947851994, Int.negSucc 31371739709960, Int.ofNat 6131061934356, Int.ofNat 26003178346984,
    Int.negSucc 53697172081774, Int.ofNat 67796773447508, Int.negSucc 56532329310349, Int.ofNat 19799143826529, Int.ofNat 28890447320411, Int.negSucc 65840815039870, Int.ofNat 64338112474876, Int.negSucc 22857285215205,
    Int.negSucc 33970423490933, Int.ofNat 63108472410935, Int.negSucc 38973571526092, Int.negSucc 14754061838407, Int.ofNat 48625681663152, Int.negSucc 30772410825023, Int.negSucc 15424062173701, Int.ofNat 34739465753928,
    Int.negSucc 11303128575007, Int.negSucc 18848151752750, Int.ofNat 18693663736453, Int.ofNat 5390412300996, Int.negSucc 15550377794893, Int.ofNat 649584494202, Int.ofNat 10263583416378, Int.negSucc 2133414939266,
    Int.negSucc 6008819152248, Int.ofNat 1946374113216, Int.ofNat 3240832504672, Int.negSucc 1507433686781, Int.negSucc 1542908751079, Int.ofNat 1176222684887, Int.ofNat 465604870870, Int.negSucc 824854197771,
    Int.ofNat 119236778089, Int.ofNat 385862093577, Int.negSucc 206302697154, Int.negSucc 31120369815, Int.ofNat 53404143023, Int.negSucc 63071281043, Int.ofNat 11473153537, Int.ofNat 11253243150,
    Int.negSucc 712996806, Int.ofNat 6153229020, Int.ofNat 97572838, Int.ofNat 790917835, Int.ofNat 35404295, Int.ofNat 46632513, Int.ofNat 2117015, Int.ofNat 1236479,
    Int.ofNat 55649, Int.ofNat 5502, Int.negSucc 2125, Int.negSucc 184, Int.negSucc 509, Int.negSucc 20, Int.negSucc 19, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13484597663559, Int.ofNat 27632559857957, Int.negSucc 27055556977104, Int.ofNat 27655604712568, Int.negSucc 26652398524956, Int.ofNat 26322479807290, Int.negSucc 23667353977866, Int.ofNat 20767450294933,
    Int.negSucc 14698469365838, Int.ofNat 7360252217059, Int.ofNat 3153074655052, Int.negSucc 14804668793216, Int.ofNat 26831390020595, Int.negSucc 36705149925475, Int.ofNat 40149474352072, Int.negSucc 35668251259487,
    Int.ofNat 19168046998849, Int.ofNat 4458570961408, Int.negSucc 30974004063299, Int.ofNat 47450999933821, Int.negSucc 44216022008697, Int.ofNat 19314048165107, Int.ofNat 19074189213631, Int.negSucc 46063690820402,
    Int.ofNat 44314823175170, Int.negSucc 11163606919905, Int.negSucc 29878682693354, Int.ofNat 42526635227514, Int.negSucc 18418088071805, Int.negSucc 19731452450040, Int.ofNat 33722320464658, Int.negSucc 9682195083098,
    Int.negSucc 18848151752750, Int.ofNat 19405603521954, Int.ofNat 1590116335887, Int.negSucc 15695534492627, Int.ofNat 6275738840175, Int.ofNat 9440946552539, Int.negSucc 7018712508770, Int.negSucc 4874125887794,
    Int.ofNat 5209291711782, Int.ofNat 2200634173929, Int.negSucc 3350678996632, Int.negSucc 695650319250, Int.ofNat 2043071551055, Int.negSucc 154175352152, Int.negSucc 1088023380397, Int.ofNat 467818574299,
    Int.ofNat 352920083776, Int.negSucc 315711548027, Int.ofNat 55456166031, Int.ofNat 52487796859, Int.negSucc 95296692170, Int.ofNat 20216586459, Int.ofNat 8274028179, Int.negSucc 1133679805,
    Int.ofNat 8581119177, Int.ofNat 75527256, Int.ofNat 1255278682, Int.ofNat 56648391, Int.ofNat 80775924, Int.ofNat 3724469, Int.ofNat 2329270, Int.ofNat 107140,
    Int.ofNat 11432, Int.negSucc 2045, Int.negSucc 290, Int.negSucc 915, Int.negSucc 35, Int.negSucc 42, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3998152127680, Int.ofNat 7883280477188, Int.negSucc 9073621982703, Int.ofNat 9919143173094, Int.negSucc 12217515911250, Int.ofNat 13761941383973, Int.negSucc 16897660288901, Int.ofNat 18437287359605,
    Int.negSucc 21359990686528, Int.ofNat 21296582517978, Int.negSucc 21694215278699, Int.ofNat 17506024511840, Int.negSucc 12361375261716, Int.ofNat 2435705131480, Int.ofNat 8575180218470, Int.negSucc 20155961830105,
    Int.ofNat 29064398748823, Int.negSucc 29537796261369, Int.ofNat 22287123805742, Int.negSucc 3200150499687, Int.negSucc 17535523097967, Int.ofNat 33615231166646, Int.negSucc 33728496003388, Int.ofNat 13357537425262,
    Int.ofNat 14017191872249, Int.negSucc 34826955335516, Int.ofNat 29171735814863, Int.negSucc 746668412069, Int.negSucc 24749921671109, Int.ofNat 28559778199228, Int.negSucc 4369879070064, Int.negSucc 21222649832346,
    Int.ofNat 18693663736453, Int.ofNat 1590116335887, Int.negSucc 15375087865935, Int.ofNat 9808284947897, Int.ofNat 7491396496509, Int.negSucc 11207628871073, Int.negSucc 2167926860753, Int.ofNat 8213357862739,
    Int.negSucc 172142101326, Int.negSucc 4943358408189, Int.ofNat 965180402887, Int.ofNat 2631956268420, Int.negSucc 1136802525756, Int.negSucc 1119913598178, Int.ofNat 911817905064, Int.ofNat 186872064308,
    Int.negSucc 419440181009, Int.ofNat 185529251014, Int.ofNat 36708870470, Int.negSucc 128666336887, Int.ofNat 32924336423, Int.ofNat 1416148608, Int.negSucc 1574231401, Int.ofNat 11437497748,
    Int.negSucc 428360, Int.ofNat 1911952944, Int.ofNat 86831415, Int.ofNat 133992564, Int.ofNat 6296138, Int.ofNat 4194160, Int.ofNat 191662, Int.ofNat 22373,
    Int.negSucc 649, Int.negSucc 449, Int.negSucc 1559, Int.negSucc 58, Int.negSucc 86, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3999875935639, Int.negSucc 8996242871687, Int.ofNat 7554108853300, Int.negSucc 7975193144302, Int.ofNat 6011386267514, Int.negSucc 5502501960735, Int.ofNat 2826273217383, Int.negSucc 906725922110,
    Int.negSucc 2546464942753, Int.ofNat 6097625979969, Int.negSucc 9734822565816, Int.ofNat 14042291259276, Int.negSucc 15867848223757, Int.ofNat 18051995176551, Int.negSucc 14716002554636, Int.ofNat 10773977409312,
    Int.negSucc 768351167587, Int.negSucc 9095978924754, Int.ofNat 18774882375433, Int.negSucc 23810578735974, Int.ofNat 18370126824069, Int.negSucc 6903146062716, Int.negSucc 12233155659415, Int.ofNat 24516891256628,
    Int.negSucc 23946541569267, Int.ofNat 9446572842048, Int.ofNat 14687846360384, Int.negSucc 25374711236302, Int.ofNat 17168311384770, Int.ofNat 4162390599460, Int.negSucc 22697764637792, Int.ofNat 15613303478889,
    Int.ofNat 5390412300996, Int.negSucc 15695534492627, Int.ofNat 9808284947897, Int.ofNat 6517621745176, Int.negSucc 13572624211074, Int.ofNat 564811575594, Int.ofNat 10357959832010, Int.negSucc 3134210969319,
    Int.negSucc 5973917118507, Int.ofNat 3143779665228, Int.ofNat 2781718598719, Int.negSucc 2357683332597, Int.negSucc 856100618588, Int.ofNat 1393671195578, Int.negSucc 122138325515, Int.negSucc 495219190094,
    Int.ofNat 351968924360, Int.ofNat 800038714, Int.negSucc 158196833741, Int.ofNat 49964774161, Int.negSucc 10242759346, Int.negSucc 1914570258, Int.ofNat 14583766527, Int.negSucc 160783379,
    Int.ofNat 2797752688, Int.ofNat 127576946, Int.ofNat 213026045, Int.ofNat 10238231, Int.ofNat 7223495, Int.ofNat 321975, Int.ofNat 41516, Int.ofNat 3353,
    Int.negSucc 691, Int.negSucc 2522, Int.negSucc 89, Int.negSucc 167, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4269336221411, Int.negSucc 7714225152066, Int.ofNat 8794748246539, Int.negSucc 8079286994410, Int.ofNat 9418531944961, Int.negSucc 8533849966944, Int.ofNat 9911033269738, Int.negSucc 8426403441075,
    Int.ofNat 9284048885071, Int.negSucc 6658141571710, Int.ofNat 6112113198875, Int.negSucc 2008148036154, Int.negSucc 666405502996, Int.ofNat 5536828086807, Int.negSucc 9619864199628, Int.ofNat 12388558073009,
    Int.negSucc 14401130731947, Int.ofNat 10698272797789, Int.negSucc 6324598049408, Int.negSucc 3945752831146, Int.ofNat 12052484080233, Int.negSucc 17390239639162, Int.ofNat 16257927004659, Int.negSucc 4467180263643,
    Int.negSucc 7960355815678, Int.ofNat 19261187765995, Int.negSucc 17703069675225, Int.ofNat 2468749212135, Int.ofNat 12171455623593, Int.negSucc 19554451483175, Int.ofNat 8989519289269, Int.ofNat 10489808001770,
    Int.negSucc 15550377794893, Int.ofNat 6275738840175, Int.ofNat 7491396496509, Int.negSucc 13572624211074, Int.ofNat 1703942164971, Int.ofNat 11429410088601, Int.negSucc 5574921310016, Int.negSucc 6443454785161,
    Int.ofNat 5321099703903, Int.ofNat 2530964765052, Int.negSucc 3619372095300, Int.negSucc 329059373574, Int.ofNat 1847229485292, Int.negSucc 549054036899, Int.negSucc 525381301425, Int.ofNat 539930654641,
    Int.negSucc 57759493336, Int.negSucc 178874861915, Int.ofNat 71124185283, Int.negSucc 27129227008, Int.negSucc 1994453090, Int.ofNat 17811024185, Int.negSucc 437517684, Int.ofNat 3937307124,
    Int.ofNat 179796843, Int.ofNat 324840093, Int.ofNat 16023570, Int.ofNat 11906305, Int.ofNat 511655, Int.ofNat 73353, Int.ofNat 11795, Int.negSucc 1075,
    Int.negSucc 3862, Int.negSucc 124, Int.negSucc 311, Int.negSucc 16, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 337446080756, Int.ofNat 222486062140, Int.ofNat 982995691104, Int.negSucc 489788763247, Int.ofNat 1920319514713, Int.negSucc 1956492422335, Int.ofNat 3470952372597, Int.negSucc 4131217043255,
    Int.ofNat 5410713469386, Int.negSucc 6590116764815, Int.ofNat 7005154162186, Int.negSucc 8141951765033, Int.ofNat 6767080145129, Int.negSucc 6742198137196, Int.ofNat 2902731695595, Int.negSucc 701062268253,
    Int.negSucc 4571493036830, Int.ofNat 8007266755917, Int.negSucc 10513168882439, Int.ofNat 11009155825452, Int.negSucc 5829949430359, Int.ofNat 306184664871, Int.ofNat 8913668773253, Int.negSucc 13389986201292,
    Int.ofNat 11646010475190, Int.negSucc 4582935115699, Int.negSucc 8563222406500, Int.ofNat 14457989162123, Int.negSucc 11147232366342, Int.ofNat 212400667195, Int.ofNat 13355346744142, Int.negSucc 12884641522073,
    Int.ofNat 649584494202, Int.ofNat 9440946552539, Int.negSucc 11207628871073, Int.ofNat 564811575594, Int.ofNat 11429410088601, Int.negSucc 6517325859528, Int.negSucc 6574227943133, Int.ofNat 6923654581991,
    Int.ofNat 2103060476684, Int.negSucc 4706390695047, Int.ofNat 330269337039, Int.ofNat 2219006362782, Int.negSucc 1036096252218, Int.negSucc 504417433795, Int.ofNat 730110563516, Int.negSucc 137040783898,
    Int.negSucc 187135213057, Int.ofNat 95490088312, Int.negSucc 48939976608, Int.negSucc 1648382337, Int.ofNat 20869722249, Int.negSucc 857029227, Int.ofNat 5334621819, Int.ofNat 243277039,
    Int.ofNat 475452454, Int.ofNat 24141195, Int.ofNat 18791280, Int.ofNat 773334, Int.ofNat 123723, Int.ofNat 26975, Int.negSucc 1699, Int.negSucc 5594,
    Int.negSucc 157, Int.negSucc 555, Int.negSucc 30, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2217092467767, Int.ofNat 3685605442785, Int.negSucc 4382336023130, Int.ofNat 3481040163428, Int.negSucc 4148476901604, Int.ofNat 2940833181403, Int.negSucc 3499768559270, Int.ofNat 1826619499092,
    Int.negSucc 2088362327142, Int.negSucc 103218723532, Int.ofNat 370323698070, Int.negSucc 2808942457165, Int.ofNat 3649501516165, Int.negSucc 5461702115709, Int.ofNat 6345994882578, Int.negSucc 6047862933641,
    Int.ofNat 5736880136447, Int.negSucc 2233609925006, Int.negSucc 154048295363, Int.ofNat 5174200838692, Int.negSucc 7748012566841, Int.ofNat 8586611481488, Int.negSucc 6776542179342, Int.negSucc 71674047482,
    Int.ofNat 5617181274611, Int.negSucc 10648476898906, Int.ofNat 9393630258598, Int.negSucc 1072301473575, Int.negSucc 6653072030418, Int.ofNat 11707459795720, Int.negSucc 7163499410829, Int.negSucc 4675134038480,
    Int.ofNat 10263583416378, Int.negSucc 7018712508770, Int.negSucc 2167926860753, Int.ofNat 10357959832010, Int.negSucc 5574921310016, Int.negSucc 6574227943133, Int.ofNat 7512349119884, Int.ofNat 1788844484922,
    Int.negSucc 5436692177357, Int.ofNat 931128858543, Int.ofNat 2481572931836, Int.negSucc 1504769299214, Int.negSucc 442922343648, Int.ofNat 903160456038, Int.negSucc 229882691725, Int.negSucc 182156446065,
    Int.ofNat 121483053993, Int.negSucc 74523356841, Int.negSucc 758282997, Int.ofNat 23517025104, Int.negSucc 1431374915, Int.ofNat 6965765395, Int.ofNat 316395868, Int.ofNat 668411369,
    Int.ofNat 35010661, Int.ofNat 28410910, Int.ofNat 1116486, Int.ofNat 199532, Int.ofNat 51401, Int.negSucc 2723, Int.negSucc 7641, Int.negSucc 169,
    Int.negSucc 949, Int.negSucc 52, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1394632713826, Int.ofNat 2192744733513, Int.negSucc 2903744616677, Int.ofNat 2472426776089, Int.negSucc 3211646814527, Int.ofNat 2973690979396, Int.negSucc 3585734282040, Int.ofNat 3530702502585,
    Int.negSucc 3756018088081, Int.ofNat 3791002008303, Int.negSucc 3276596025620, Int.ofNat 3186117061113, Int.negSucc 1633325440260, Int.ofNat 1139859395396, Int.ofNat 1311723761209, Int.negSucc 2244152958453,
    Int.ofNat 4487357858679, Int.negSucc 5160690915189, Int.ofNat 5125542729812, Int.negSucc 4178772717505, Int.ofNat 653630790953, Int.ofNat 2064083461298, Int.negSucc 6041551685879, Int.ofNat 7086600374805,
    Int.negSucc 5100594039563, Int.ofNat 1157267339961, Int.ofNat 5432726292060, Int.negSucc 8126258503900, Int.ofNat 6196729356272, Int.negSucc 456435210584, Int.negSucc 7395938779178, Int.ofNat 8477589040309,
    Int.negSucc 2133414939266, Int.negSucc 4874125887794, Int.ofNat 8213357862739, Int.negSucc 3134210969319, Int.negSucc 6443454785161, Int.ofNat 6923654581991, Int.ofNat 1788844484922, Int.negSucc 5693360015321,
    Int.ofNat 1288230631624, Int.ofNat 2632489162254, Int.negSucc 1873638519979, Int.negSucc 365431322529, Int.ofNat 1043479445499, Int.negSucc 324517283283, Int.negSucc 166455573003, Int.ofNat 147042159448,
    Int.negSucc 101925684089, Int.ofNat 690684115, Int.ofNat 25570713670, Int.negSucc 2149901805, Int.ofNat 8774570923, Int.ofNat 396089448, Int.ofNat 903150468, Int.ofNat 48865441,
    Int.ofNat 41166428, Int.ofNat 1545078, Int.ofNat 307964, Int.ofNat 87347, Int.negSucc 4371, Int.negSucc 9805, Int.negSucc 134, Int.negSucc 1557,
    Int.negSucc 87, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 587284893038, Int.negSucc 779082929215, Int.ofNat 1071463807100, Int.negSucc 521688408619, Int.ofNat 738849080638, Int.ofNat 22950934805, Int.ofNat 120806341456, Int.ofNat 877895436864,
    Int.negSucc 819402236766, Int.ofNat 1974276880464, Int.negSucc 1988727595970, Int.ofNat 3017198709108, Int.negSucc 3000835897413, Int.ofNat 3373445488701, Int.negSucc 3080896674574, Int.ofNat 2208785719779,
    Int.negSucc 1372181133096, Int.negSucc 769538750052, Int.ofNat 1973441132952, Int.negSucc 4004986825282, Int.ofNat 4425556981825, Int.negSucc 3847298832628, Int.ofNat 2127010530964, Int.ofNat 1523862831052,
    Int.negSucc 4017984907009, Int.ofNat 5783502818427, Int.negSucc 4531658507194, Int.ofNat 31258508064, Int.ofNat 4029896128128, Int.negSucc 6572335282989, Int.ofNat 4450732115333, Int.ofNat 1945460469795,
    Int.negSucc 6008819152248, Int.ofNat 5209291711782, Int.negSucc 172142101326, Int.negSucc 5973917118507, Int.ofNat 5321099703903, Int.ofNat 2103060476684, Int.negSucc 5436692177357, Int.ofNat 1288230631624,
    Int.ofNat 2681010770778, Int.negSucc 2076502773470, Int.negSucc 302210375462, Int.ofNat 1140988855522, Int.negSucc 406657627044, Int.negSucc 145449893331, Int.ofNat 169917705372, Int.negSucc 128610368029,
    Int.ofNat 2572480285, Int.ofNat 26953367905, Int.negSucc 2973940016, Int.ofNat 10672915944, Int.ofNat 478118524, Int.ofNat 1173588079, Int.ofNat 65622974, Int.ofNat 57186323,
    Int.ofNat 2055408, Int.ofNat 455118, Int.ofNat 136287, Int.negSucc 6926, Int.negSucc 11747, Int.negSucc 14, Int.negSucc 2453, Int.negSucc 140,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1118495055871, Int.negSucc 1931494425563, Int.ofNat 2244145795237, Int.negSucc 1962436243406, Int.ofNat 2234746619717, Int.negSucc 1970650934056, Int.ofNat 2113895731691, Int.negSucc 1841917944407,
    Int.ofNat 1725889129917, Int.negSucc 1405999588158, Int.ofNat 895091288954, Int.negSucc 494276762315, Int.negSucc 445836174949, Int.ofNat 893518542594, Int.negSucc 2015875578567, Int.ofNat 2312421818820,
    Int.negSucc 2958453315902, Int.ofNat 2711361475515, Int.negSucc 2064341881808, Int.ofNat 983576438015, Int.ofNat 969006776261, Int.negSucc 2314100254625, Int.ofNat 3724196793541, Int.negSucc 3600348212976,
    Int.ofNat 1998805939394, Int.ofNat 335389579665, Int.negSucc 3416880339267, Int.ofNat 4557526141022, Int.negSucc 3236976059518, Int.ofNat 124028220042, Int.ofNat 3961122224535, Int.negSucc 5018606143666,
    Int.ofNat 1946374113216, Int.ofNat 2200634173929, Int.negSucc 4943358408189, Int.ofNat 3143779665228, Int.ofNat 2530964765052, Int.negSucc 4706390695047, Int.ofNat 931128858543, Int.ofNat 2632489162254,
    Int.negSucc 2076502773470, Int.negSucc 277970492615, Int.ofNat 1190639221918, Int.negSucc 462591556558, Int.negSucc 126010326186, Int.ofNat 187994123309, Int.negSucc 151812507523, Int.ofNat 4620691288,
    Int.ofNat 27710762523, Int.negSucc 3837005926, Int.ofNat 12546352101, Int.ofNat 557595089, Int.ofNat 1467395642, Int.ofNat 84772052, Int.ofNat 76186204, Int.ofNat 2634484,
    Int.ofNat 644140, Int.ofNat 198327, Int.negSucc 10687, Int.negSucc 13015, Int.ofNat 236, Int.negSucc 3710, Int.negSucc 215, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 181997420254, Int.negSucc 485699905922, Int.ofNat 437156541321, Int.negSucc 650143807392, Int.ofNat 654648501474, Int.negSucc 968026347009, Int.ofNat 1000481770723, Int.negSucc 1394714659237,
    Int.ofNat 1414679339011, Int.negSucc 1810468839480, Int.ofNat 1749335989984, Int.negSucc 1980803656353, Int.ofNat 1740798061028, Int.negSucc 1578217245783, Int.ofNat 1074462920088, Int.negSucc 367593428936,
    Int.negSucc 349898262817, Int.ofNat 1386847649819, Int.negSucc 1962069230240, Int.ofNat 2540660278974, Int.negSucc 2334680238089, Int.ofNat 1531881677298, Int.negSucc 270087936870, Int.negSucc 1551833908947,
    Int.ofNat 2705567155420, Int.negSucc 3098222678579, Int.ofNat 2126326070330, Int.ofNat 304446488424, Int.negSucc 2462011541878, Int.ofNat 3604286428948, Int.negSucc 2577534848402, Int.negSucc 719206387109,
    Int.ofNat 3240832504672, Int.negSucc 3350678996632, Int.ofNat 965180402887, Int.ofNat 2781718598719, Int.negSucc 3619372095300, Int.ofNat 330269337039, Int.ofNat 2481572931836, Int.negSucc 1873638519979,
    Int.negSucc 302210375462, Int.ofNat 1190639221918, Int.negSucc 482435699787, Int.negSucc 114421178716, Int.ofNat 199569938287, Int.negSucc 168958547439, Int.ofNat 6476168136, Int.ofNat 27995037756,
    Int.negSucc 4651802752, Int.ofNat 14264779593, Int.ofNat 629632816, Int.ofNat 1766303888, Int.ofNat 105315745, Int.ofNat 97369457, Int.ofNat 3259265, Int.ofNat 873147,
    Int.ofNat 271794, Int.negSucc 15897, Int.negSucc 13109, Int.ofNat 664, Int.negSucc 5389, Int.negSucc 318, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 619445550131, Int.ofNat 1141297008596, Int.negSucc 1209176135634, Int.ofNat 1082451198728, Int.negSucc 1103020046259, Int.ofNat 934348527637, Int.negSucc 872922453903, Int.ofNat 643267465320,
    Int.negSucc 456820316357, Int.ofNat 155731449718, Int.ofNat 179685058087, Int.negSucc 526876127420, Int.ofNat 963216262044, Int.negSucc 1259256528135, Int.ofNat 1615995871973, Int.negSucc 1675789493316,
    Int.ofNat 1646954515831, Int.negSucc 1271649149881, Int.ofNat 627887586220, Int.ofNat 159909999611, Int.negSucc 1149428287259, Int.ofNat 1815084347812, Int.negSucc 2162896598381, Int.ofNat 1833456738164,
    Int.negSucc 707374407461, Int.negSucc 637735443285, Int.ofNat 2079739084353, Int.negSucc 2579887922412, Int.ofNat 1712783851267, Int.negSucc 43281396303, Int.negSucc 2091767717945, Int.ofNat 2864343173401,
    Int.negSucc 1507433686781, Int.negSucc 695650319250, Int.ofNat 2631956268420, Int.negSucc 2357683332597, Int.negSucc 329059373574, Int.ofNat 2219006362782, Int.negSucc 1504769299214, Int.negSucc 365431322529,
    Int.ofNat 1140988855522, Int.negSucc 462591556558, Int.negSucc 114421178716, Int.ofNat 203553485282, Int.negSucc 178068723603, Int.ofNat 7773271169, Int.ofNat 28014678959, Int.negSucc 5323452910,
    Int.ofNat 15696786630, Int.ofNat 689938847, Int.ofNat 2047632509, Int.ofNat 125804560, Int.ofNat 119410139, Int.ofNat 3897106, Int.ofNat 1133519, Int.ofNat 353141,
    Int.negSucc 22644, Int.negSucc 11602, Int.ofNat 1305, Int.negSucc 7519, Int.negSucc 451, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 394318366862, Int.ofNat 792043573105, Int.negSucc 828028370835, Int.ofNat 871426806983, Int.negSucc 937455212751, Int.ofNat 1010812947256, Int.negSucc 1085599175884, Int.ofNat 1161341328545,
    Int.negSucc 1205826744848, Int.ofNat 1230612393976, Int.negSucc 1185876591713, Int.ofNat 1082091050024, Int.negSucc 883565041531, Int.ofNat 580976848596, Int.negSucc 204888330111, Int.negSucc 278845316542,
    Int.ofNat 736228910165, Int.negSucc 1190792230962, Int.ofNat 1457766515770, Int.negSucc 1481686171531, Int.ofNat 1223944610541, Int.negSucc 543315340714, Int.negSucc 234178264819, Int.ofNat 1169359752338,
    Int.negSucc 1721985503010, Int.ofNat 1695612527342, Int.negSucc 1085695337456, Int.negSucc 279963697601, Int.ofNat 1433491337504, Int.negSucc 2036945208160, Int.ofNat 1590060368174, Int.ofNat 91321462569,
    Int.negSucc 1542908751079, Int.ofNat 2043071551055, Int.negSucc 1136802525756, Int.negSucc 856100618588, Int.ofNat 1847229485292, Int.negSucc 1036096252218, Int.negSucc 442922343648, Int.ofNat 1043479445499,
    Int.negSucc 406657627044, Int.negSucc 126010326186, Int.ofNat 199569938287, Int.negSucc 178068723603, Int.ofNat 8239274494, Int.ofNat 27965592787, Int.negSucc 5766421763, Int.ofNat 16725476690,
    Int.ofNat 735194029, Int.ofNat 2286950467, Int.ofNat 144477329, Int.ofNat 140547772, Int.ofNat 4507658, Int.ofNat 1409180, Int.ofNat 437220, Int.negSucc 30761,
    Int.negSucc 8277, Int.ofNat 2169, Int.negSucc 10083, Int.negSucc 616, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 285221326803, Int.negSucc 591935024228, Int.ofNat 537255009681, Int.negSucc 522475816034, Int.ofNat 430227496748, Int.negSucc 369318347937, Int.ofNat 230952342216, Int.negSucc 112448682454,
    Int.negSucc 75829456485, Int.ofNat 253265531712, Int.negSucc 473808855303, Int.ofNat 682370073306, Int.negSucc 874202476525, Int.ofNat 1037803110519, Int.negSucc 1086302361321, Int.ofNat 1084821078160,
    Int.negSucc 860899498822, Int.ofNat 595859946979, Int.negSucc 83186490726, Int.negSucc 381572307234, Int.ofNat 914987540538, Int.negSucc 1240030248181, Int.ofNat 1262453587724, Int.negSucc 1012783195766,
    Int.ofNat 257422346711, Int.ofNat 482135248088, Int.negSucc 1263543757858, Int.ofNat 1525453325672, Int.negSucc 1048187093897, Int.ofNat 194271615748, Int.ofNat 1029690065792, Int.negSucc 1582451705539,
    Int.ofNat 1176222684887, Int.negSucc 154175352152, Int.negSucc 1119913598178, Int.ofNat 1393671195578, Int.negSucc 549054036899, Int.negSucc 504417433795, Int.ofNat 903160456038, Int.negSucc 324517283283,
    Int.negSucc 145449893331, Int.ofNat 187994123309, Int.negSucc 168958547439, Int.ofNat 7773271169, Int.ofNat 27965592787, Int.negSucc 5921187394, Int.ofNat 17263263562, Int.ofNat 763166130,
    Int.ofNat 2461470926, Int.ofNat 159499361, Int.ofNat 158798139, Int.ofNat 5046412, Int.ofNat 1677484, Int.ofNat 517874, Int.negSucc 39766, Int.negSucc 3256,
    Int.ofNat 3230, Int.negSucc 12996, Int.negSucc 807, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 357592584555, Int.negSucc 701400403538, Int.ofNat 734803813539, Int.negSucc 733985886999, Int.ofNat 785566303337, Int.negSucc 782663443535, Int.ofNat 840923315239, Int.negSucc 810827377393,
    Int.ofNat 851315709837, Int.negSucc 759284600114, Int.ofNat 745093845458, Int.negSucc 555882854973, Int.ofNat 449308848016, Int.negSucc 153215060313, Int.negSucc 53759148407, Int.ofNat 397363270954,
    Int.negSucc 638974271279, Int.ofNat 867859849289, Int.negSucc 985814119764, Int.ofNat 882410218308, Int.negSucc 707585756590, Int.ofNat 201254760398, Int.ofNat 230645251484, Int.negSucc 797005719208,
    Int.ofNat 1080986579218, Int.negSucc 1042126460883, Int.ofNat 720047489130, Int.ofNat 78964075666, Int.negSucc 705907839159, Int.ofNat 1187346936185, Int.negSucc 1075024613756, Int.ofNat 304030103191,
    Int.ofNat 465604870870, Int.negSucc 1088023380397, Int.ofNat 911817905064, Int.negSucc 122138325515, Int.negSucc 525381301425, Int.ofNat 730110563516, Int.negSucc 229882691725, Int.negSucc 166455573003,
    Int.ofNat 169917705372, Int.negSucc 151812507523, Int.ofNat 6476168136, Int.ofNat 28014678959, Int.negSucc 5766421763, Int.ofNat 17263263562, Int.ofNat 772619728, Int.ofNat 2553547570,
    Int.ofNat 169256433, Int.ofNat 172250968, Int.ofNat 5469675, Int.ofNat 1911901, Int.ofNat 588731, Int.negSucc 48863, Int.ofNat 2944, Int.ofNat 4417,
    Int.negSucc 16104, Int.negSucc 1018, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 119386476362, Int.ofNat 310522619493, Int.negSucc 212211109922, Int.ofNat 255882360875, Int.negSucc 129564403418, Int.ofNat 139966161553, Int.ofNat 15028849301, Int.negSucc 44155803664,
    Int.ofNat 220541512871, Int.negSucc 289646219560, Int.ofNat 461839172345, Int.negSucc 554549006903, Int.ofNat 669357403004, Int.negSucc 742283646058, Int.ofNat 722740727132, Int.negSucc 709838631981,
    Int.ofNat 491778163890, Int.negSucc 342647878332, Int.negSucc 46002214346, Int.ofNat 292033203609, Int.negSucc 651670012653, Int.ofNat 815142436171, Int.negSucc 824818324181, Int.ofNat 687899459702,
    Int.negSucc 212392408164, Int.negSucc 181992677674, Int.ofNat 719924114498, Int.negSucc 903952048450, Int.ofNat 772727605526, Int.negSucc 391223957751, Int.negSucc 324729078131, Int.ofNat 703643658746,
    Int.negSucc 824854197771, Int.ofNat 467818574299, Int.ofNat 186872064308, Int.negSucc 495219190094, Int.ofNat 539930654641, Int.negSucc 137040783898, Int.negSucc 182156446065, Int.ofNat 147042159448,
    Int.negSucc 128610368029, Int.ofNat 4620691288, Int.ofNat 27995037756, Int.negSucc 5323452910, Int.ofNat 16725476690, Int.ofNat 763166130, Int.ofNat 2553547570, Int.ofNat 172640352,
    Int.ofNat 179395015, Int.ofNat 5740363, Int.ofNat 2086197, Int.ofNat 643992, Int.negSucc 57037, Int.ofNat 9456, Int.ofNat 5620, Int.negSucc 19187,
    Int.negSucc 1235, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 269121383220, Int.ofNat 547006208156, Int.negSucc 549242263982, Int.ofNat 560812514892, Int.negSucc 576449038690, Int.ofNat 576513132031, Int.negSucc 601365412301, Int.ofNat 569043363723,
    Int.negSucc 590940483549, Int.ofNat 500825399358, Int.negSucc 499949255055, Int.ofNat 330785948753, Int.negSucc 285985155340, Int.ofNat 39786188454, Int.ofNat 55163398850, Int.negSucc 326319427201,
    Int.ofNat 439648567564, Int.negSucc 618944725837, Int.ofNat 671408705305, Int.negSucc 615820651186, Int.ofNat 521720939932, Int.negSucc 186267651117, Int.negSucc 41192016427, Int.ofNat 454473326565,
    Int.negSucc 622552189810, Int.ofNat 710628601723, Int.negSucc 585032911888, Int.ofNat 170881263751, Int.ofNat 154742884514, Int.negSucc 591289758018, Int.ofNat 640267985422, Int.negSucc 454224110455,
    Int.ofNat 119236778089, Int.ofNat 352920083776, Int.negSucc 419440181009, Int.ofNat 351968924360, Int.negSucc 57759493336, Int.negSucc 187135213057, Int.ofNat 121483053993, Int.negSucc 101925684089,
    Int.ofNat 2572480285, Int.ofNat 27710762523, Int.negSucc 4651802752, Int.ofNat 15696786630, Int.ofNat 735194029, Int.ofNat 2461470926, Int.ofNat 169256433, Int.ofNat 179395015,
    Int.ofNat 5833528, Int.ofNat 2179244, Int.ofNat 679086, Int.negSucc 63236, Int.ofNat 15208, Int.ofNat 6702, Int.negSucc 21986, Int.negSucc 1440,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 69363941505, Int.negSucc 217453262554, Int.ofNat 119140251743, Int.negSucc 179426034448, Int.ofNat 58843002247, Int.negSucc 99231025113, Int.negSucc 44729297164, Int.ofNat 27329422063,
    Int.negSucc 188766273315, Int.ofNat 195640332408, Int.negSucc 354350190558, Int.ofNat 379112519127, Int.negSucc 494641638191, Int.ofNat 517341784799, Int.negSucc 532478526544, Int.ofNat 520513907901,
    Int.negSucc 386097732017, Int.ofNat 311733687055, Int.negSucc 37671348611, Int.negSucc 86125361544, Int.ofNat 379257187512, Int.negSucc 471515749794, Int.ofNat 573161990763, Int.negSucc 525373945618,
    Int.ofNat 299918142151, Int.negSucc 109955664062, Int.negSucc 276532509450, Int.ofNat 411204922932, Int.negSucc 533851288936, Int.ofNat 412403795475, Int.negSucc 105424042030, Int.negSucc 103114339704,
    Int.ofNat 385862093577, Int.negSucc 315711548027, Int.ofNat 185529251014, Int.ofNat 800038714, Int.negSucc 178874861915, Int.ofNat 95490088312, Int.negSucc 74523356841, Int.ofNat 690684115,
    Int.ofNat 26953367905, Int.negSucc 3837005926, Int.ofNat 14264779593, Int.ofNat 689938847, Int.ofNat 2286950467, Int.ofNat 159499361, Int.ofNat 172250968, Int.ofNat 5740363,
    Int.ofNat 2179244, Int.ofNat 691114, Int.negSucc 66584, Int.ofNat 19165, Int.ofNat 7521, Int.negSucc 24229, Int.negSucc 1617, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 186687078324, Int.negSucc 412787724014, Int.ofNat 382424824603, Int.negSucc 424042560200, Int.ofNat 405939825669, Int.negSucc 438495402203, Int.ofNat 432211572975, Int.negSucc 439215469335,
    Int.ofNat 439963842313, Int.negSucc 400687038962, Int.ofNat 399064459864, Int.negSucc 294148681615, Int.ofNat 278451012819, Int.negSucc 102829775336, Int.ofNat 66265829710, Int.ofNat 151857834919,
    Int.negSucc 199740858779, Int.ofNat 385343085157, Int.negSucc 411652038104, Int.ofNat 459416099870, Int.negSucc 422485511279, Int.ofNat 266176889799, Int.negSucc 161148907128, Int.negSucc 127654872650,
    Int.ofNat 225593468365, Int.negSucc 419214675415, Int.ofNat 397154348217, Int.negSucc 296104669390, Int.ofNat 156840911465, Int.ofNat 132604555717, Int.negSucc 201744968704, Int.ofNat 322324942603,
    Int.negSucc 206302697154, Int.ofNat 55456166031, Int.ofNat 36708870470, Int.negSucc 158196833741, Int.ofNat 71124185283, Int.negSucc 48939976608, Int.negSucc 758282997, Int.ofNat 25570713670,
    Int.negSucc 2973940016, Int.ofNat 12546352101, Int.ofNat 629632816, Int.ofNat 2047632509, Int.ofNat 144477329, Int.ofNat 158798139, Int.ofNat 5469675, Int.ofNat 2086197,
    Int.ofNat 679086, Int.negSucc 66584, Int.ofNat 20576, Int.ofNat 7963, Int.negSucc 25683, Int.negSucc 1746, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 87602092435, Int.ofNat 235080135219, Int.negSucc 162230652898, Int.ofNat 212490649992, Int.negSucc 121817522797, Int.ofNat 163486447937, Int.negSucc 50729856592, Int.ofNat 82702774480,
    Int.ofNat 52036416513, Int.negSucc 31578458971, Int.ofNat 178341596177, Int.negSucc 169130421986, Int.ofNat 302520471302, Int.negSucc 298755073313, Int.ofNat 377120081514, Int.negSucc 366175053731,
    Int.ofNat 343543674976, Int.negSucc 311534487429, Int.ofNat 168087025591, Int.negSucc 114634501479, Int.negSucc 103840837664, Int.ofNat 150714260089, Int.negSucc 321910196624, Int.ofNat 315370348934,
    Int.negSucc 307498113609, Int.ofNat 233166095640, Int.negSucc 39782497862, Int.negSucc 33819959942, Int.ofNat 231700898756, Int.negSucc 205847722058, Int.ofNat 210776602777, Int.negSucc 110465514624,
    Int.negSucc 31120369815, Int.ofNat 52487796859, Int.negSucc 128666336887, Int.ofNat 49964774161, Int.negSucc 27129227008, Int.negSucc 1648382337, Int.ofNat 23517025104, Int.negSucc 2149901805,
    Int.ofNat 10672915944, Int.ofNat 557595089, Int.ofNat 1766303888, Int.ofNat 125804560, Int.ofNat 140547772, Int.ofNat 5046412, Int.ofNat 1911901, Int.ofNat 643992,
    Int.negSucc 63236, Int.ofNat 19165, Int.ofNat 7963, Int.negSucc 26186, Int.negSucc 1815, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 92303656471, Int.ofNat 248862406602, Int.negSucc 193607048681, Int.ofNat 262980651518, Int.negSucc 218863750536, Int.ofNat 286598793090, Int.negSucc 254449651402, Int.ofNat 309510234725,
    Int.negSucc 288579020947, Int.ofNat 315042312462, Int.negSucc 302450551508, Int.ofNat 281589739420, Int.negSucc 272453755322, Int.ofNat 189830233956, Int.negSucc 179335527525, Int.ofNat 37698052688,
    Int.negSucc 25574053691, Int.negSucc 141026862995, Int.ofNat 146231255421, Int.negSucc 270495533080, Int.ofNat 254153830720, Int.negSucc 263420124816, Int.ofNat 220553844284, Int.negSucc 95697645095,
    Int.ofNat 50909430117, Int.ofNat 126925180706, Int.negSucc 126549068503, Int.ofNat 216697302002, Int.negSucc 156495369531, Int.ofNat 95806655892, Int.negSucc 39595216066, Int.negSucc 75634592953,
    Int.ofNat 53404143023, Int.negSucc 95296692170, Int.ofNat 32924336423, Int.negSucc 10242759346, Int.negSucc 1994453090, Int.ofNat 20869722249, Int.negSucc 1431374915, Int.ofNat 8774570923,
    Int.ofNat 478118524, Int.ofNat 1467395642, Int.ofNat 105315745, Int.ofNat 119410139, Int.ofNat 4507658, Int.ofNat 1677484, Int.ofNat 588731, Int.negSucc 57037,
    Int.ofNat 15208, Int.ofNat 7521, Int.negSucc 25683, Int.negSucc 1815, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 105429736195, Int.negSucc 232906123231, Int.ofNat 204843714917, Int.negSucc 225292182152, Int.ofNat 185218317637, Int.negSucc 206606921068, Int.ofNat 147835970908, Int.negSucc 170829684999,
    Int.ofNat 87994921801, Int.negSucc 111725079987, Int.ofNat 4388216361, Int.negSucc 27327385471, Int.negSucc 95104052373, Int.ofNat 73717837876, Int.negSucc 187942306054, Int.ofNat 166864722225,
    Int.negSucc 237312300997, Int.ofNat 213987634561, Int.negSucc 205933576874, Int.ofNat 180732546708, Int.negSucc 85444776177, Int.ofNat 67514293677, Int.ofNat 74524755443, Int.negSucc 68173543965,
    Int.ofNat 174851342294, Int.negSucc 135947581491, Int.ofNat 139761744728, Int.negSucc 91494317476, Int.ofNat 7189698838, Int.ofNat 3766346223, Int.negSucc 86388228554, Int.ofNat 45533410300,
    Int.negSucc 63071281043, Int.ofNat 20216586459, Int.ofNat 1416148608, Int.negSucc 1914570258, Int.ofNat 17811024185, Int.negSucc 857029227, Int.ofNat 6965765395, Int.ofNat 396089448,
    Int.ofNat 1173588079, Int.ofNat 84772052, Int.ofNat 97369457, Int.ofNat 3897106, Int.ofNat 1409180, Int.ofNat 517874, Int.negSucc 48863, Int.ofNat 9456,
    Int.ofNat 6702, Int.negSucc 24229, Int.negSucc 1746, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 611968675, Int.negSucc 69972739493, Int.ofNat 8162389929, Int.negSucc 83734700431, Int.ofNat 28715958819, Int.negSucc 109654082239, Int.ofNat 61582600541, Int.negSucc 143571994229,
    Int.ofNat 102988987254, Int.negSucc 177308286236, Int.ofNat 144857229427, Int.negSucc 197782100850, Int.ofNat 173829314464, Int.negSucc 188664184894, Int.ofNat 173291963225, Int.negSucc 136742596111,
    Int.ofNat 130520593423, Int.negSucc 43199076024, Int.ofNat 48313496740, Int.ofNat 65604805705, Int.negSucc 45874539811, Int.ofNat 140312502609, Int.negSucc 106330491854, Int.ofNat 135489707214,
    Int.negSucc 98758236084, Int.ofNat 52535233865, Int.negSucc 35932799551, Int.negSucc 43536714003, Int.ofNat 23819458186, Int.negSucc 75215073481, Int.ofNat 34193263802, Int.negSucc 35770134305,
    Int.ofNat 11473153537, Int.ofNat 8274028179, Int.negSucc 1574231401, Int.ofNat 14583766527, Int.negSucc 437517684, Int.ofNat 5334621819, Int.ofNat 316395868, Int.ofNat 903150468,
    Int.ofNat 65622974, Int.ofNat 76186204, Int.ofNat 3259265, Int.ofNat 1133519, Int.ofNat 437220, Int.negSucc 39766, Int.ofNat 2944, Int.ofNat 5620,
    Int.negSucc 21986, Int.negSucc 1617, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 83504259560, Int.ofNat 141770315939, Int.negSucc 166729230426, Int.ofNat 144672057869, Int.negSucc 164693336766, Int.ofNat 148352809534, Int.negSucc 157425237004, Int.ofNat 148591012500,
    Int.negSucc 139725049241, Int.ofNat 139484373046, Int.negSucc 106170382554, Int.ofNat 114899213802, Int.negSucc 54073430573, Int.ofNat 71485763499, Int.ofNat 12326679252, Int.ofNat 12887790935,
    Int.ofNat 78397079296, Int.negSucc 47140790194, Int.ofNat 120478068316, Int.negSucc 86959767704, Int.ofNat 116266005463, Int.negSucc 87943868717, Int.ofNat 62686984927, Int.negSucc 50395204332,
    Int.negSucc 11796222740, Int.negSucc 244638579, Int.negSucc 59772300845, Int.ofNat 28010198000, Int.negSucc 53904280154, Int.ofNat 23083087715, Int.negSucc 15387338038, Int.ofNat 5956444031,
    Int.ofNat 11253243150, Int.negSucc 1133679805, Int.ofNat 11437497748, Int.negSucc 160783379, Int.ofNat 3937307124, Int.ofNat 243277039, Int.ofNat 668411369, Int.ofNat 48865441,
    Int.ofNat 57186323, Int.ofNat 2634484, Int.ofNat 873147, Int.ofNat 353141, Int.negSucc 30761, Int.negSucc 3256, Int.ofNat 4417, Int.negSucc 19187,
    Int.negSucc 1440, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r1_e0_M : List (List Int) := bx_LL_2_r1_e0_p0 ++ bx_LL_2_r1_e0_p1 ++ bx_LL_2_r1_e0_p2 ++ bx_LL_2_r1_e0_p3 ++ bx_LL_2_r1_e0_p4 ++ bx_LL_2_r1_e0_p5 ++ bx_LL_2_r1_e0_p6
private def bx_LL_2_r1_e0 : List (List Int) × Nat := (bx_LL_2_r1_e0_M, 9818364357964)
private def bx_LL_2_r1 : List (List (List Int) × Nat) := [bx_LL_2_r1_e0]

private def bx_LL_2_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 65031667368822365678, Int.negSucc 134438377400452150335, Int.ofNat 133462409046401290824, Int.negSucc 103538980656199558454, Int.ofNat 44023314840576587012, Int.ofNat 16715635048640208119, Int.negSucc 47693074758242749702, Int.ofNat 42333411511454102791,
    Int.negSucc 18560107339748584423, Int.negSucc 1820218924851829296, Int.ofNat 9618085130110960089, Int.negSucc 8186136235891144128, Int.ofNat 4250353027939331338, Int.negSucc 1520565980754774858, Int.ofNat 382295140617937371, Int.negSucc 67221874128165273,
    Int.ofNat 7594875332145712, Int.ofNat 507985447318257, Int.negSucc 443704821321121, Int.negSucc 986425197273109, Int.ofNat 1184673266749058, Int.ofNat 224911729153570, Int.negSucc 1031156893797467, Int.ofNat 219872257447755,
    Int.ofNat 558886794564622, Int.negSucc 243572391740074, Int.negSucc 234117243366425, Int.ofNat 138295001545837, Int.ofNat 87247273371394, Int.negSucc 55467062398048, Int.negSucc 32583395768872, Int.ofNat 15469835718019,
    Int.ofNat 12500151069772, Int.negSucc 1350731106096, Int.negSucc 4315023655507, Int.negSucc 1784476365244, Int.ofNat 922870581133, Int.ofNat 1487590328376, Int.ofNat 228838625414, Int.negSucc 701003420996,
    Int.negSucc 406950955539, Int.ofNat 184598700116, Int.ofNat 295105994960, Int.ofNat 40563976739, Int.negSucc 169078178910, Int.negSucc 98071254591, Int.ofNat 84101420893, Int.ofNat 98078618383,
    Int.negSucc 47069172901, Int.negSucc 76813276121, Int.ofNat 37361493591, Int.ofNat 41949822743, Int.negSucc 26832700204, Int.negSucc 10445869068, Int.ofNat 14547350254, Int.negSucc 12022897174,
    Int.negSucc 4812491010, Int.ofNat 19003443752, Int.ofNat 132268494, Int.negSucc 4887741308, Int.negSucc 225290796, Int.negSucc 5257122955, Int.negSucc 583136235, Int.ofNat 583064743,
    Int.ofNat 351643176, Int.ofNat 1013090964, Int.ofNat 283665823, Int.ofNat 313493130, Int.ofNat 73822886, Int.ofNat 52054799, Int.ofNat 10393140, Int.ofNat 5458274,
    Int.ofNat 927817, Int.ofNat 370437, Int.ofNat 59691, Int.ofNat 13028, Int.ofNat 3375, Int.negSucc 429, Int.ofNat 201, Int.negSucc 103
],
  [
    Int.negSucc 134438377400452150335, Int.ofNat 272969626741347191028, Int.negSucc 260749345109709744380, Int.ofNat 192787083780002341002, Int.negSucc 72975680579706208977, Int.negSucc 42892073079256128221, Int.ofNat 97766563995694514839, Int.negSucc 82690194745184310106,
    Int.ofNat 34361469944444652290, Int.ofNat 5238119930968967478, Int.negSucc 19578203506696396286, Int.ofNat 16136171091162697183, Int.negSucc 8222424336577993523, Int.ofNat 2890229011096000516, Int.negSucc 711410658238902444, Int.ofNat 121499148475047557,
    Int.negSucc 12962992727435757, Int.negSucc 1272070469567483, Int.ofNat 848684032263914, Int.ofNat 2015806917009944, Int.negSucc 2339650093609122, Int.negSucc 502615791739819, Int.ofNat 2062462845555684, Int.negSucc 404849178990990,
    Int.negSucc 1127856926244579, Int.ofNat 471510767690243, Int.ofNat 475873005671319, Int.negSucc 271040565611950, Int.negSucc 177791872780258, Int.ofNat 108723279325514, Int.ofNat 66095493270991, Int.negSucc 29857831350180,
    Int.negSucc 25338353267868, Int.ofNat 2409425344398, Int.ofNat 8987644298643, Int.ofNat 3371031569706, Int.negSucc 2185803194321, Int.negSucc 2648454854445, Int.negSucc 225906246879, Int.ofNat 1144862592147,
    Int.ofNat 677578667371, Int.negSucc 229457172995, Int.negSucc 506767973493, Int.negSucc 122346058808, Int.ofNat 287095227014, Int.ofNat 176359293526, Int.negSucc 144882476776, Int.negSucc 149949276806,
    Int.ofNat 95942001530, Int.ofNat 104832264587, Int.negSucc 97958914164, Int.negSucc 47709517952, Int.ofNat 92438006236, Int.ofNat 8771838661, Int.negSucc 70477599800, Int.ofNat 6863903883,
    Int.ofNat 30927220068, Int.negSucc 6861123272, Int.ofNat 12792537986, Int.ofNat 1716549559, Int.negSucc 15862606825, Int.negSucc 1748396140, Int.negSucc 3172437228, Int.ofNat 12215837,
    Int.ofNat 2421847077, Int.ofNat 787514528, Int.ofNat 1237831176, Int.ofNat 315841607, Int.ofNat 270246712, Int.ofNat 58631812, Int.ofNat 35223447, Int.ofNat 6460120,
    Int.ofNat 2978065, Int.ofNat 479430, Int.ofNat 154758, Int.ofNat 28031, Int.ofNat 1824, Int.ofNat 1614, Int.negSucc 546, Int.ofNat 97
],
  [
    Int.ofNat 133462409046401290824, Int.negSucc 260749345109709744380, Int.ofNat 226833546612130156636, Int.negSucc 144486739802397938440, Int.ofNat 29126840466338556719, Int.ofNat 67579719012360561002, Int.negSucc 102019169794140196386, Int.ofNat 75608952444158225219,
    Int.negSucc 26129175344978009148, Int.negSucc 9633734899830441768, Int.ofNat 20325975376241293150, Int.negSucc 15339928910862433460, Int.ofNat 7396877549206437955, Int.negSucc 2463361678560388863, Int.ofNat 566823862477235245, Int.negSucc 87880570555566101,
    Int.ofNat 7516549480252985, Int.ofNat 1828422468736495, Int.negSucc 704749787832386, Int.negSucc 2140657453802693, Int.ofNat 2243425398060627, Int.ofNat 659447883981655, Int.negSucc 2057869850651805, Int.ofNat 301034959599846,
    Int.ofNat 1154288586907629, Int.negSucc 422995586203513, Int.negSucc 496794153398320, Int.ofNat 252380192778653, Int.ofNat 188057541204841, Int.negSucc 102524215621916, Int.negSucc 69786161893601, Int.ofNat 27990192515429,
    Int.ofNat 26008653911251, Int.negSucc 1661280467752, Int.negSucc 8601764774977, Int.negSucc 3888194087431, Int.ofNat 1678533206041, Int.ofNat 3028150844522, Int.ofNat 557501394161, Int.negSucc 1378840562140,
    Int.negSucc 848259905206, Int.ofNat 340310896798, Int.ofNat 592762254543, Int.ofNat 99589888374, Int.negSucc 331367599814, Int.negSucc 205742013712, Int.ofNat 161109177215, Int.ofNat 201281161836,
    Int.negSucc 88830397023, Int.negSucc 157583713786, Int.ofNat 71672151531, Int.ofNat 87632918435, Int.negSucc 52579220474, Int.negSucc 23965617495, Int.ofNat 29059368382, Int.negSucc 22202070350,
    Int.negSucc 9870071791, Int.ofNat 37688735188, Int.ofNat 412427899, Int.negSucc 10261163036, Int.negSucc 508330687, Int.negSucc 10306210343, Int.negSucc 1137875502, Int.ofNat 1254927649,
    Int.ofNat 715400394, Int.ofNat 2007966300, Int.ofNat 560185086, Int.ofNat 612544701, Int.ofNat 143863275, Int.ofNat 100703465, Int.ofNat 20040970, Int.ofNat 10462389,
    Int.ofNat 1772569, Int.ofNat 702199, Int.ofNat 113282, Int.ofNat 24017, Int.ofNat 6402, Int.negSucc 890, Int.ofNat 383, Int.negSucc 200
],
  [
    Int.negSucc 103538980656199558454, Int.ofNat 192787083780002341002, Int.negSucc 144486739802397938440, Int.ofNat 60982613016141274391, Int.ofNat 33057548827673040744, Int.negSucc 95350477183447629463, Int.ofNat 100442975139627069579, Int.negSucc 61007339188280828038,
    Int.ofNat 13050798108447485543, Int.ofNat 15561486757906590211, Int.negSucc 20719442308902794624, Int.ofNat 13785426031701814420, Int.negSucc 6076329797860986091, Int.ofNat 1839451520829969330, Int.negSucc 372056214238213478, Int.ofNat 46924840075449922,
    Int.negSucc 1749368599397933, Int.negSucc 2239282148165762, Int.ofNat 407675151981782, Int.ofNat 2326141147103945, Int.negSucc 2059639559830687, Int.negSucc 912262958283860, Int.ofNat 2029879852430065, Int.negSucc 125531053985821,
    Int.negSucc 1188192805061526, Int.ofNat 339424148465767, Int.ofNat 527824988669947, Int.negSucc 220310810456160, Int.negSucc 203142187666013, Int.ofNat 90940954973897, Int.ofNat 74796453813481, Int.negSucc 23677520653093,
    Int.negSucc 27191570329317, Int.ofNat 311824211900, Int.ofNat 8856649379838, Int.ofNat 3958477168621, Int.negSucc 1801561809213, Int.negSucc 2709051168601, Int.negSucc 457853163019, Int.ofNat 1072772269103,
    Int.ofNat 763536240318, Int.negSucc 159163409104, Int.negSucc 518230878656, Int.negSucc 165328842731, Int.ofNat 273216504192, Int.ofNat 198247150283, Int.negSucc 127185816970, Int.negSucc 160585003370,
    Int.ofNat 80989298379, Int.ofNat 111383389017, Int.negSucc 88150248875, Int.negSucc 52582120775, Int.ofNat 88145754854, Int.ofNat 11852540127, Int.negSucc 70412283239, Int.ofNat 5448287876,
    Int.ofNat 33066177409, Int.negSucc 6500333810, Int.ofNat 11139093220, Int.ofNat 1685337403, Int.negSucc 15864108401, Int.negSucc 1769036953, Int.negSucc 2799497292, Int.ofNat 71049993,
    Int.ofNat 2445379535, Int.ofNat 782738673, Int.ofNat 1195545673, Int.ofNat 303414090, Int.ofNat 255192558, Int.ofNat 55042760, Int.ofNat 32645130, Int.ofNat 5945517,
    Int.ofNat 2706949, Int.ofNat 433970, Int.ofNat 136429, Int.ofNat 25181, Int.ofNat 1168, Int.ofNat 1457, Int.negSucc 528, Int.ofNat 88
],
  [
    Int.ofNat 44023314840576587012, Int.negSucc 72975680579706208977, Int.ofNat 29126840466338556719, Int.ofNat 33057548827673040744, Int.negSucc 88122977183353121171, Int.ofNat 108010974799532978303, Int.negSucc 84847600796556795674, Int.ofNat 38155162287938403489,
    Int.ofNat 2584134384842272695, Int.negSucc 20890481705613868490, Int.ofNat 19793157158379860412, Int.negSucc 11346352771487394769, Int.ofNat 4410383921488476682, Int.negSucc 1146990851570518260, Int.ofNat 182711002315552514, Int.negSucc 13819201427802992,
    Int.negSucc 1701723436674955, Int.ofNat 2209077248391738, Int.ofNat 56154094712565, Int.negSucc 2530233460930978, Int.ofNat 1757664782252456, Int.ofNat 1243664942876049, Int.negSucc 1950588227338436, Int.negSucc 118713647899056,
    Int.ofNat 1212407987214078, Int.negSucc 217073450955736, Int.negSucc 561378956350851, Int.ofNat 171161617630213, Int.ofNat 221405944643776, Int.negSucc 73771942365417, Int.negSucc 81248009456300, Int.ofNat 18120383727417,
    Int.ofNat 28257654992344, Int.ofNat 1615830414897, Int.negSucc 8280001278795, Int.negSucc 4801755046492, Int.ofNat 1122905844605, Int.ofNat 3137100194213, Int.ofNat 856066402401, Int.negSucc 1284887531114,
    Int.negSucc 940655081072, Int.ofNat 246523058824, Int.ofNat 592321866427, Int.ofNat 154807147642, Int.negSucc 306578327563, Int.negSucc 232435501790, Int.ofNat 137707080237, Int.ofNat 214568935156,
    Int.negSucc 71832372499, Int.negSucc 167939196271, Int.ofNat 61834220943, Int.ofNat 98003271596, Int.negSucc 48861836191, Int.negSucc 32940600784, Int.ofNat 28703576590, Int.negSucc 16557790678,
    Int.negSucc 10510176524, Int.ofNat 36534678125, Int.ofNat 835824686, Int.negSucc 11634207186, Int.negSucc 681049405, Int.negSucc 9663688486, Int.negSucc 1048839037, Int.ofNat 1504683689,
    Int.ofNat 748760801, Int.ofNat 1950281660, Int.ofNat 538397605, Int.ofNat 570439338, Int.ofNat 132905716, Int.ofNat 91027490, Int.ofNat 17936803, Int.ofNat 9197395,
    Int.ofNat 1542921, Int.ofNat 596562, Int.ofNat 96709, Int.ofNat 18606, Int.ofNat 5466, Int.negSucc 956, Int.ofNat 330, Int.negSucc 182
],
  [
    Int.ofNat 16715635048640208119, Int.negSucc 42892073079256128221, Int.ofNat 67579719012360561002, Int.negSucc 95350477183447629463, Int.ofNat 108010974799532978303, Int.negSucc 92730176074010569065, Int.ofNat 53872433465230686370, Int.negSucc 11046347656052788970,
    Int.negSucc 16472023888328650447, Int.ofNat 23209941323923295863, Int.negSucc 16901790735252205135, Int.ofNat 8191690309195856700, Int.negSucc 2676542491222027255, Int.ofNat 538629084161377278, Int.negSucc 48292885626009115, Int.negSucc 2251886791810736,
    Int.ofNat 2257701069650749, Int.negSucc 1825663905486346, Int.negSucc 645505005645487, Int.ofNat 2684353923428133, Int.negSucc 1304859879069281, Int.negSucc 1618596864872602, Int.ofNat 1782174654107318, Int.ofNat 424555244197224,
    Int.negSucc 1204586105570973, Int.ofNat 55618237495378, Int.ofNat 587553460760093, Int.negSucc 104342676975475, Int.negSucc 238132696236817, Int.ofNat 49195581994576, Int.ofNat 87048763959192, Int.negSucc 9547757498429,
    Int.negSucc 29254639493382, Int.negSucc 4116982608844, Int.ofNat 8101639325557, Int.ofNat 5033095125582, Int.negSucc 919466782468, Int.negSucc 2737898675866, Int.negSucc 923325555159, Int.ofNat 888493142593,
    Int.ofNat 916677299312, Int.negSucc 9604682519, Int.negSucc 526965727340, Int.negSucc 248947465428, Int.ofNat 238012626971, Int.ofNat 237739186532, Int.negSucc 88315865931, Int.negSucc 178418148283,
    Int.ofNat 49113620760, Int.ofNat 122294947666, Int.negSucc 66874851445, Int.negSucc 61264164472, Int.ofNat 78073149286, Int.ofNat 17706533545, Int.negSucc 69198741750, Int.ofNat 2596378559,
    Int.ofNat 36858496609, Int.negSucc 5704123198, Int.ofNat 7817101129, Int.ofNat 1582498482, Int.negSucc 15732740488, Int.negSucc 1793154306, Int.negSucc 2078957152, Int.ofNat 185183316,
    Int.ofNat 2473229408, Int.ofNat 769793245, Int.ofNat 1111918865, Int.ofNat 279205619, Int.ofNat 226991862, Int.ofNat 48377895, Int.ofNat 27969125, Int.ofNat 5021918,
    Int.ofNat 2229125, Int.ofNat 354725, Int.ofNat 105188, Int.ofNat 20314, Int.ofNat 139, Int.ofNat 1191, Int.negSucc 489, Int.ofNat 72
],
  [
    Int.negSucc 47693074758242749702, Int.ofNat 97766563995694514839, Int.negSucc 102019169794140196386, Int.ofNat 100442975139627069579, Int.negSucc 84847600796556795674, Int.ofNat 53872433465230686370, Int.negSucc 16777743781591978927, Int.negSucc 12090878678889694236,
    Int.ofNat 23994314997327325716, Int.negSucc 21129241065015843317, Int.ofNat 12284031651016140831, Int.negSucc 4880330842382768459, Int.ofNat 1221608411057443590, Int.negSucc 136125618648972822, Int.negSucc 10460773024871776, Int.ofNat 3030994137416962,
    Int.negSucc 1568528784698583, Int.ofNat 1355193108598727, Int.ofNat 1308936824966587, Int.negSucc 2703747901305661, Int.ofNat 681927085177272, Int.ofNat 1978673165060953, Int.negSucc 1486235475277112, Int.negSucc 768009465220424,
    Int.ofNat 1135546110817860, Int.ofNat 141354462310476, Int.negSucc 592140670672169, Int.ofNat 18256773741896, Int.ofNat 248823490888428, Int.negSucc 17706173366105, Int.negSucc 91038566038468, Int.negSucc 638229732675,
    Int.ofNat 29106213568842, Int.ofNat 7275872660191, Int.negSucc 6934401611968, Int.negSucc 6090484490496, Int.ofNat 43601149960, Int.ofNat 3136578738444, Int.ofNat 1333223220619, Int.negSucc 1048989729259,
    Int.negSucc 1052917309211, Int.ofNat 70469031183, Int.ofNat 563828677985, Int.ofNat 243758119074, Int.negSucc 251273026204, Int.negSucc 268694223223, Int.ofNat 92472587323, Int.ofNat 229189093315,
    Int.negSucc 40508091671, Int.negSucc 179774754660, Int.ofNat 43478309730, Int.ofNat 112213859903, Int.negSucc 41268499843, Int.negSucc 46834175410, Int.ofNat 27304488166, Int.negSucc 6916223555,
    Int.negSucc 11251292753, Int.ofNat 33987187294, Int.ofNat 1463981728, Int.negSucc 13629956476, Int.negSucc 962353804, Int.negSucc 8544525917, Int.negSucc 889295681, Int.ofNat 1865968336,
    Int.ofNat 794433452, Int.ofNat 1845565464, Int.ofNat 501231876, Int.ofNat 504400009, Int.ofNat 115933089, Int.ofNat 76605552, Int.ofNat 14839947, Int.ofNat 7384719,
    Int.ofNat 1218810, Int.ofNat 451087, Int.ofNat 74114, Int.ofNat 11603, Int.ofNat 4208, Int.negSucc 997, Int.ofNat 258, Int.negSucc 154
],
  [
    Int.ofNat 42333411511454102791, Int.negSucc 82690194745184310106, Int.ofNat 75608952444158225219, Int.negSucc 61007339188280828038, Int.ofNat 38155162287938403489, Int.negSucc 11046347656052788970, Int.negSucc 12090878678889694236, Int.ofNat 23901131297306615010,
    Int.negSucc 23250795677923262258, Int.ofNat 15403085759715839273, Int.negSucc 7152444601672360221, Int.ofNat 2157641269218385477, Int.negSucc 304439879355129436, Int.negSucc 30018231568922121, Int.ofNat 11345662711015078, Int.ofNat 1305010904258540,
    Int.ofNat 1629275683843911, Int.negSucc 810087807957462, Int.negSucc 1998485342280284, Int.ofNat 2486350847705192, Int.ofNat 99866440840702, Int.negSucc 2238071882145284, Int.ofNat 1033079391303306, Int.ofNat 1108498266656782,
    Int.negSucc 977245123688248, Int.negSucc 359026590062228, Int.ofNat 559146301859651, Int.ofNat 82538247815768, Int.negSucc 245839042045675, Int.negSucc 21120705645471, Int.ofNat 90462352685878, Int.ofNat 13706070812662,
    Int.negSucc 27770745294720, Int.negSucc 10669821732627, Int.ofNat 5742870416612, Int.ofNat 6229324170484, Int.ofNat 618377089022, Int.negSucc 2528770772516, Int.negSucc 1584204786901, Int.ofNat 521394599542,
    Int.ofNat 1084596113378, Int.ofNat 226992291216, Int.negSucc 502210143356, Int.negSucc 362682586943, Int.ofNat 168132762112, Int.ofNat 283571935002, Int.negSucc 23374563774, Int.negSucc 195394405176,
    Int.negSucc 2006860236, Int.ofNat 132578996817, Int.negSucc 31836217698, Int.negSucc 71234377363, Int.ofNat 59721452903, Int.ofNat 25469513320, Int.negSucc 64763413766, Int.negSucc 1609706632,
    Int.ofNat 41241004915, Int.negSucc 4365673253, Int.ofNat 2891189705, Int.ofNat 1335752496, Int.negSucc 15224197432, Int.negSucc 1785968261, Int.negSucc 1071489966, Int.ofNat 345538472,
    Int.ofNat 2471316639, Int.ofNat 742728485, Int.ofNat 989994733, Int.ofNat 244701250, Int.ofNat 189245292, Int.ofNat 39587187, Int.ofNat 22035911, Int.ofNat 3870836,
    Int.ofNat 1651322, Int.ofNat 260641, Int.ofNat 69554, Int.ofNat 14722, Int.negSucc 855, Int.ofNat 883, Int.negSucc 424, Int.ofNat 53
]
]

private def bx_LL_2_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 18560107339748584423, Int.ofNat 34361469944444652290, Int.negSucc 26129175344978009148, Int.ofNat 13050798108447485543, Int.ofNat 2584134384842272695, Int.negSucc 16472023888328650447, Int.ofNat 23994314997327325716, Int.negSucc 23250795677923262258,
    Int.ofNat 16558525151935396946, Int.negSucc 8608301339042919511, Int.ofNat 3012220507667923174, Int.negSucc 522509655453621596, Int.negSucc 54526297735152509, Int.ofNat 33912750155874223, Int.ofNat 5200848211718555, Int.negSucc 1503319808596248,
    Int.negSucc 2493884471293084, Int.negSucc 138590843334764, Int.ofNat 2590885191057619, Int.negSucc 1930670928576876, Int.negSucc 971620870270393, Int.ofNat 2289744148548488, Int.negSucc 421417700658273, Int.negSucc 1379847361087419,
    Int.ofNat 707518027608149, Int.ofNat 571544061463888, Int.negSucc 473257829705015, Int.negSucc 190443130233558, Int.ofNat 222908752523118, Int.ofNat 63470025362201, Int.negSucc 82912318198236, Int.negSucc 27336026050875,
    Int.ofNat 23773987074559, Int.ofNat 14384821447444, Int.negSucc 3455165690739, Int.negSucc 7115383156014, Int.negSucc 1659361755623, Int.ofNat 2719874059215, Int.ofNat 1895095789156, Int.negSucc 569974183055,
    Int.negSucc 1104437713168, Int.negSucc 200449110210, Int.ofNat 465549531625, Int.ofNat 352883708336, Int.negSucc 148459806803, Int.negSucc 298484251695, Int.ofNat 19586405121, Int.ofNat 232371517246,
    Int.ofNat 7321362786, Int.negSucc 184036091440, Int.ofNat 14944437344, Int.ofNat 124780599005, Int.negSucc 28250668405, Int.negSucc 63275572895, Int.ofNat 23794218913, Int.ofNat 6575247913,
    Int.negSucc 11595788580, Int.ofNat 29277560864, Int.ofNat 2152084835, Int.negSucc 15779239696, Int.negSucc 1326554559, Int.negSucc 6920444733, Int.negSucc 648641694, Int.ofNat 2259613515,
    Int.ofNat 837876110, Int.ofNat 1686038490, Int.ofNat 448410806, Int.ofNat 420739620, Int.ofNat 94818406, Int.ofNat 59642282, Int.ofNat 11268312, Int.ofNat 5374971,
    Int.ofNat 867819, Int.ofNat 299410, Int.ofNat 50851, Int.ofNat 5031, Int.ofNat 2933, Int.negSucc 958, Int.ofNat 184, Int.negSucc 120
],
  [
    Int.negSucc 1820218924851829296, Int.ofNat 5238119930968967478, Int.negSucc 9633734899830441768, Int.ofNat 15561486757906590211, Int.negSucc 20890481705613868490, Int.ofNat 23209941323923295863, Int.negSucc 21129241065015843317, Int.ofNat 15403085759715839273,
    Int.negSucc 8608301339042919511, Int.ofNat 3361926075922529253, Int.negSucc 683811254800921889, Int.negSucc 72720043802033201, Int.ofNat 66508391051201110, Int.ofNat 6736935167613918, Int.negSucc 8892091554396620, Int.negSucc 2798846526681000,
    Int.ofNat 2311640166474653, Int.ofNat 1582744974325222, Int.negSucc 2794965380165667, Int.ofNat 986348295567081, Int.ofNat 1788032471690848, Int.negSucc 2028470674673999, Int.negSucc 301317521291568, Int.ofNat 1501171563445103,
    Int.negSucc 326781316171145, Int.negSucc 736874864402441, Int.ofNat 324688704414283, Int.ofNat 288809827735216, Int.negSucc 173292426161172, Int.negSucc 105485138947914, Int.ofNat 66247405642391, Int.ofNat 41238020560481,
    Int.negSucc 17340533420140, Int.negSucc 17270828463609, Int.ofNat 683998745210, Int.ofNat 6639793641367, Int.ofNat 2803989803517, Int.negSucc 1760239411483, Int.negSucc 2276804416853, Int.negSucc 93894324011,
    Int.ofNat 1158501127947, Int.ofNat 533331265810, Int.negSucc 396813416013, Int.negSucc 476916882465, Int.ofNat 49702223924, Int.ofNat 313446817122, Int.ofNat 68948178650, Int.negSucc 197482071957,
    Int.negSucc 71408128350, Int.ofNat 133823580418, Int.ofNat 17574452773, Int.negSucc 78010080226, Int.ofNat 30789734150, Int.ofNat 33325345368, Int.negSucc 54415144016, Int.negSucc 6757344085,
    Int.ofNat 44484192479, Int.negSucc 2436147159, Int.negSucc 3323541406, Int.ofNat 864072578, Int.negSucc 14043024770, Int.negSucc 1697061656, Int.ofNat 113033678, Int.ofNat 534302637,
    Int.ofNat 2399619761, Int.ofNat 694794293, Int.ofNat 836625173, Int.ofNat 202481262, Int.ofNat 146763252, Int.ofNat 29900220, Int.ofNat 15833932, Int.ofNat 2698950,
    Int.ofNat 1087371, Int.ofNat 171110, Int.ofNat 37730, Int.ofNat 9611, Int.negSucc 1486, Int.ofNat 597, Int.negSucc 338, Int.ofNat 36
],
  [
    Int.ofNat 9618085130110960089, Int.negSucc 19578203506696396286, Int.ofNat 20325975376241293150, Int.negSucc 20719442308902794624, Int.ofNat 19793157158379860412, Int.negSucc 16901790735252205135, Int.ofNat 12284031651016140831, Int.negSucc 7152444601672360221,
    Int.ofNat 3012220507667923174, Int.negSucc 683811254800921889, Int.negSucc 78961000084183035, Int.ofNat 91388236607206312, Int.ofNat 5066436492082830, Int.negSucc 18287583955693436, Int.negSucc 929297163185321, Int.ofNat 5218919223926515,
    Int.negSucc 29239251977084, Int.negSucc 2842087897438463, Int.ofNat 2292686851678549, Int.ofNat 240222790723578, Int.negSucc 2328289406878880, Int.ofNat 1394308437270309, Int.ofNat 1022526851299541, Int.negSucc 1389811454735949,
    Int.negSucc 131749382834679, Int.ofNat 806073268874643, Int.negSucc 118213128580442, Int.negSucc 356436840425377, Int.ofNat 96171084660683, Int.ofNat 137809973163307, Int.negSucc 38895370345718, Int.negSucc 51603492230320,
    Int.ofNat 7318373286534, Int.ofNat 19300602947085, Int.ofNat 2874116631166, Int.negSucc 6570242598164, Int.negSucc 3759370018836, Int.ofNat 1484005194801, Int.ofNat 2289756467768, Int.ofNat 222788634976,
    Int.negSucc 963311955458, Int.negSucc 541859619860, Int.ofNat 249067785566, Int.ofNat 446340470184, Int.ofNat 13205495384, Int.negSucc 294635060749, Int.negSucc 80377942741, Int.ofNat 205494777608,
    Int.ofNat 69441172606, Int.negSucc 167692352050, Int.negSucc 23185621571, Int.ofNat 127112707483, Int.negSucc 8981075514, Int.negSucc 77744325791, Int.ofNat 17113770670, Int.ofNat 22758775703,
    Int.negSucc 10901310503, Int.ofNat 21728971303, Int.ofNat 2664187898, Int.negSucc 17414415124, Int.negSucc 1710724694, Int.negSucc 4831845945, Int.negSucc 324733974, Int.ofNat 2586268670,
    Int.ofNat 860445249, Int.ofNat 1469623854, Int.ofNat 381277211, Int.ofNat 328071600, Int.ofNat 71976798, Int.ofNat 42564544, Int.ofNat 7771006, Int.ofNat 3505689,
    Int.ofNat 551839, Int.ofNat 170002, Int.ofNat 31210, Int.ofNat 326, Int.ofNat 1866, Int.negSucc 823, Int.ofNat 119, Int.negSucc 85
],
  [
    Int.negSucc 8186136235891144128, Int.ofNat 16136171091162697183, Int.negSucc 15339928910862433460, Int.ofNat 13785426031701814420, Int.negSucc 11346352771487394769, Int.ofNat 8191690309195856700, Int.negSucc 4880330842382768459, Int.ofNat 2157641269218385477,
    Int.negSucc 522509655453621596, Int.negSucc 72720043802033201, Int.ofNat 91388236607206312, Int.ofNat 3668534903663040, Int.negSucc 24888126084548679, Int.ofNat 2124832355869186, Int.ofNat 7898267859617631, Int.negSucc 2198807919208842,
    Int.negSucc 2726489284378458, Int.ofNat 2948583858828536, Int.negSucc 1082570553408977, Int.negSucc 1445744472094723, Int.ofNat 2365075294964214, Int.negSucc 432843885065227, Int.negSucc 1566826563112595, Int.ofNat 999312331212832,
    Int.ofNat 588170651999934, Int.negSucc 731460362700746, Int.negSucc 122430568393416, Int.ofNat 368211388194892, Int.ofNat 3224292977643, Int.negSucc 152059778605294, Int.ofNat 3109583844515, Int.ofNat 56145679796691,
    Int.ofNat 4816996322798, Int.negSucc 18617572904630, Int.negSucc 6925073473980, Int.ofNat 4744511741367, Int.ofNat 5041280857119, Int.negSucc 125340361049, Int.negSucc 2608703511544, Int.negSucc 928014432531,
    Int.ofNat 967339064238, Int.ofNat 829033641670, Int.negSucc 161527680288, Int.negSucc 531768577856, Int.negSucc 118701305832, Int.ofNat 292650497539, Int.ofNat 177672056554, Int.negSucc 165605664436,
    Int.negSucc 149155447029, Int.ofNat 114920153035, Int.ofNat 76535464680, Int.negSucc 75224875117, Int.negSucc 8605849172, Int.ofNat 38248901252, Int.negSucc 35803458554, Int.negSucc 11850995208,
    Int.ofNat 44300298836, Int.negSucc 56235159, Int.negSucc 10072401135, Int.ofNat 122561969, Int.negSucc 11945929907, Int.negSucc 1469850063, Int.ofNat 1309503777, Int.ofNat 722426324,
    Int.ofNat 2225144008, Int.ofNat 621076134, Int.ofNat 663662710, Int.ofNat 156317021, Int.ofNat 104776920, Int.ofNat 20595033, Int.ofNat 10254096, Int.ofNat 1682165,
    Int.ofNat 624081, Int.ofNat 99791, Int.ofNat 14800, Int.ofNat 5698, Int.negSucc 1637, Int.ofNat 371, Int.negSucc 243, Int.ofNat 21
],
  [
    Int.ofNat 4250353027939331338, Int.negSucc 8222424336577993523, Int.ofNat 7396877549206437955, Int.negSucc 6076329797860986091, Int.ofNat 4410383921488476682, Int.negSucc 2676542491222027255, Int.ofNat 1221608411057443590, Int.negSucc 304439879355129436,
    Int.negSucc 54526297735152509, Int.ofNat 66508391051201110, Int.ofNat 5066436492082830, Int.negSucc 24888126084548679, Int.ofNat 3651375823271797, Int.ofNat 9454749381678057, Int.negSucc 4326443093603772, Int.negSucc 2572569348337283,
    Int.ofNat 3509592595423613, Int.negSucc 1778375777399387, Int.negSucc 392736017218998, Int.ofNat 2236228281887005, Int.negSucc 1771194084012657, Int.negSucc 665259202674686, Int.ofNat 1738604959438571, Int.negSucc 359160612725608,
    Int.negSucc 925020200878403, Int.ofNat 493408731901568, Int.ofNat 347032612183097, Int.negSucc 305244119126056, Int.negSucc 108221159439389, Int.ofNat 137766462802465, Int.ofNat 37446631068343, Int.negSucc 50997636189639,
    Int.negSucc 18381494829545, Int.ofNat 15386579681491, Int.ofNat 10432438134283, Int.negSucc 2809388379818, Int.negSucc 5247380383463, Int.negSucc 790314482369, Int.ofNat 2057403447076, Int.ofNat 1231416028145,
    Int.negSucc 480123735052, Int.negSucc 844726307416, Int.negSucc 107332795737, Int.ofNat 457296054347, Int.ofNat 219310264233, Int.negSucc 222188238833, Int.negSucc 189960937996, Int.ofNat 129003234216,
    Int.ofNat 133728339110, Int.negSucc 117027045339, Int.negSucc 65017527765, Int.ofNat 108748894692, Int.ofNat 15022992564, Int.negSucc 83389112644, Int.ofNat 6908236206, Int.ofNat 38779527181,
    Int.negSucc 8584482636, Int.ofNat 11235994116, Int.ofNat 2698097698, Int.negSucc 17763717099, Int.negSucc 2002666900, Int.negSucc 2441521838, Int.ofNat 64218287, Int.ofNat 2746142361,
    Int.ofNat 843025685, Int.ofNat 1205373173, Int.ofNat 303817359, Int.ofNat 236314232, Int.ofNat 50021770, Int.ofNat 27495688, Int.ofNat 4798984, Int.ofNat 2013715,
    Int.ofNat 310087, Int.ofNat 78193, Int.ofNat 17223, Int.negSucc 2084, Int.ofNat 1094, Int.negSucc 624, Int.ofNat 70, Int.negSucc 53
],
  [
    Int.negSucc 1520565980754774858, Int.ofNat 2890229011096000516, Int.negSucc 2463361678560388863, Int.ofNat 1839451520829969330, Int.negSucc 1146990851570518260, Int.ofNat 538629084161377278, Int.negSucc 136125618648972822, Int.negSucc 30018231568922121,
    Int.ofNat 33912750155874223, Int.ofNat 6736935167613918, Int.negSucc 18287583955693436, Int.ofNat 2124832355869186, Int.ofNat 9454749381678057, Int.negSucc 5239308182785186, Int.negSucc 2410862480395518, Int.ofNat 4070020632013066,
    Int.negSucc 2130844106175036, Int.ofNat 193998955786692, Int.ofNat 1593832152781951, Int.negSucc 2316349566911771, Int.ofNat 624182804227199, Int.ofNat 1572755568335475, Int.negSucc 1399863695867644, Int.negSucc 390405143735154,
    Int.ofNat 1014455324313523, Int.negSucc 120875012431225, Int.negSucc 491039576560012, Int.ofNat 165876378584898, Int.ofNat 193085970947010, Int.negSucc 91783451498646, Int.negSucc 72396055752326, Int.ofNat 34534792352347,
    Int.ofNat 29711077274472, Int.negSucc 8139779099601, Int.negSucc 13347179848560, Int.negSucc 631426036145, Int.ofNat 5714305489602, Int.ofNat 2243778719125, Int.negSucc 1970262297697, Int.negSucc 1708792027032,
    Int.ofNat 344496363570, Int.ofNat 938143184884, Int.ofNat 210478708786, Int.negSucc 440612375073, Int.negSucc 304015203973, Int.ofNat 183511510277, Int.ofNat 269287223436, Int.negSucc 82961593685,
    Int.negSucc 210663016918, Int.ofNat 66247695841, Int.ofNat 130721690287, Int.negSucc 56391811510, Int.negSucc 52945389326, Int.ofNat 36411597926, Int.negSucc 8654871926, Int.negSucc 15231224774,
    Int.ofNat 38398113179, Int.ofNat 2319044911, Int.negSucc 16072341387, Int.negSucc 833525745, Int.negSucc 8881490855, Int.negSucc 1063249698, Int.ofNat 2313567816, Int.ofNat 870770590,
    Int.ofNat 1936249786, Int.ofNat 521529981, Int.ofNat 487470175, Int.ofNat 110861095, Int.ofNat 67926589, Int.ofNat 12730200, Int.ofNat 5885757, Int.ofNat 923479,
    Int.ofNat 301494, Int.ofNat 51649, Int.ofNat 1782, Int.ofNat 3118, Int.negSucc 1406, Int.ofNat 211, Int.negSucc 155, Int.ofNat 11
],
  [
    Int.ofNat 382295140617937371, Int.negSucc 711410658238902444, Int.ofNat 566823862477235245, Int.negSucc 372056214238213478, Int.ofNat 182711002315552514, Int.negSucc 48292885626009115, Int.negSucc 10460773024871776, Int.ofNat 11345662711015078,
    Int.ofNat 5200848211718555, Int.negSucc 8892091554396620, Int.negSucc 929297163185321, Int.ofNat 7898267859617631, Int.negSucc 4326443093603772, Int.negSucc 2410862480395518, Int.ofNat 4317933662994604, Int.negSucc 2329886757346199,
    Int.ofNat 360324983489684, Int.ofNat 1069906067685368, Int.negSucc 2205765505834556, Int.ofNat 1572783990770595, Int.ofNat 756724253898052, Int.negSucc 1918240369400065, Int.ofNat 578555447760472, Int.ofNat 1005454485637659,
    Int.negSucc 779024713088775, Int.negSucc 289448616552670, Int.ofNat 490408307691159, Int.ofNat 24149663006954, Int.negSucc 227848937692463, Int.ofNat 18757278420004, Int.ofNat 92184536737107, Int.negSucc 8178515888078,
    Int.negSucc 35718039481899, Int.negSucc 1575764033642, Int.ofNat 13303279011486, Int.ofNat 4270591888642, Int.negSucc 4209111999615, Int.negSucc 3490297758987, Int.ofNat 705208191811, Int.ofNat 2003002248568,
    Int.ofNat 380130208820, Int.negSucc 887219710152, Int.negSucc 534090469058, Int.ofNat 301751383048, Int.ofNat 403710503087, Int.negSucc 56567537581, Int.negSucc 265268554334, Int.negSucc 3748959924,
    Int.ofNat 174139188357, Int.negSucc 26455592407, Int.negSucc 96903799676, Int.ofNat 61931795966, Int.ofNat 38223844923, Int.negSucc 72525400829, Int.negSucc 5524295184, Int.ofNat 49901141843,
    Int.negSucc 4510312888, Int.negSucc 1187092013, Int.ofNat 1991487034, Int.negSucc 16179292405, Int.negSucc 2052440423, Int.negSucc 55689662, Int.ofNat 469738670, Int.ofNat 2668283085,
    Int.ofNat 772086186, Int.ofNat 915617251, Int.ofNat 222928033, Int.ofNat 154910252, Int.ofNat 31261452, Int.ofNat 15806836, Int.ofNat 2606307, Int.ofNat 991244,
    Int.ofNat 152674, Int.ofNat 24820, Int.ofNat 8697, Int.negSucc 2637, Int.ofNat 597, Int.negSucc 413, Int.ofNat 36, Int.negSucc 29
],
  [
    Int.negSucc 67221874128165273, Int.ofNat 121499148475047557, Int.negSucc 87880570555566101, Int.ofNat 46924840075449922, Int.negSucc 13819201427802992, Int.negSucc 2251886791810736, Int.ofNat 3030994137416962, Int.ofNat 1305010904258540,
    Int.negSucc 1503319808596248, Int.negSucc 2798846526681000, Int.ofNat 5218919223926515, Int.negSucc 2198807919208842, Int.negSucc 2572569348337283, Int.ofNat 4070020632013066, Int.negSucc 2329886757346199, Int.ofNat 376252531141807,
    Int.ofNat 843974615727584, Int.negSucc 1919252035421505, Int.ofNat 1984959426292683, Int.negSucc 133462375529849, Int.negSucc 1819534247892263, Int.ofNat 1453976364243754, Int.ofNat 460669393701817, Int.negSucc 1216758285121653,
    Int.ofNat 259095181369164, Int.ofNat 590007479205537, Int.negSucc 322178964489445, Int.negSucc 206553304206609, Int.ofNat 190389778653535, Int.ofNat 62715467191491, Int.negSucc 84966093096097, Int.negSucc 23227661423977,
    Int.ofNat 32599781210788, Int.ofNat 12657143897592, Int.negSucc 10939856821737, Int.negSucc 7636382440586, Int.ofNat 2696181737745, Int.ofNat 4103251223989, Int.ofNat 53585073507, Int.negSucc 1825486687593,
    Int.negSucc 667081321982, Int.ofNat 625970270487, Int.ofNat 606802406520, Int.negSucc 135281826002, Int.negSucc 418025769627, Int.negSucc 24615307586, Int.ofNat 285362442723, Int.ofNat 47925819031,
    Int.negSucc 217285784726, Int.negSucc 11193157882, Int.ofNat 155470159032, Int.negSucc 19297948286, Int.negSucc 89145403848, Int.ofNat 24855485444, Int.ofNat 23085342840, Int.negSucc 14973120189,
    Int.ofNat 25626054715, Int.ofNat 3915978225, Int.negSucc 19691148378, Int.negSucc 1793101752, Int.negSucc 5119316882, Int.negSucc 484388922, Int.ofNat 2928658436, Int.ofNat 937958927,
    Int.ofNat 1552854134, Int.ofNat 403249763, Int.ofNat 326108085, Int.ofNat 70811362, Int.ofNat 39287651, Int.ofNat 6916113, Int.ofNat 2922639, Int.ofNat 439664,
    Int.ofNat 113578, Int.ofNat 24037, Int.negSucc 3412, Int.ofNat 1606, Int.negSucc 997, Int.ofNat 109, Int.negSucc 86, Int.ofNat 5
]
]

private def bx_LL_2_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 7594875332145712, Int.negSucc 12962992727435757, Int.ofNat 7516549480252985, Int.negSucc 1749368599397933, Int.negSucc 1701723436674955, Int.ofNat 2257701069650749, Int.negSucc 1568528784698583, Int.ofNat 1629275683843911,
    Int.negSucc 2493884471293084, Int.ofNat 2311640166474653, Int.negSucc 29239251977084, Int.negSucc 2726489284378458, Int.ofNat 3509592595423613, Int.negSucc 2130844106175036, Int.ofNat 360324983489684, Int.ofNat 843974615727584,
    Int.negSucc 1791710547663421, Int.ofNat 2076657371125161, Int.negSucc 717607455924842, Int.negSucc 1430763646743836, Int.ofNat 1947303308728255, Int.negSucc 289523482547150, Int.negSucc 1242399994988669, Int.ofNat 873993042812016,
    Int.ofNat 350203889615718, Int.negSucc 638213104067835, Int.ofNat 30854009568766, Int.ofNat 308910075864165, Int.negSucc 83597810157766, Int.negSucc 123668172484978, Int.ofNat 49212972429372, Int.ofNat 48708197486221,
    Int.negSucc 18897036987413, Int.negSucc 21366508593881, Int.ofNat 4350252685819, Int.ofNat 10114608414135, Int.ofNat 682402027291, Int.negSucc 4561620730976, Int.negSucc 1635083089076, Int.ofNat 1725822865687,
    Int.ofNat 1299426568100, Int.negSucc 421164687529, Int.negSucc 805966217804, Int.negSucc 55746817933, Int.ofNat 441437725274, Int.ofNat 177895199869, Int.negSucc 241613839132, Int.negSucc 164168606983,
    Int.ofNat 155664508072, Int.ofNat 87653369967, Int.negSucc 99335236797, Int.negSucc 10013957821, Int.ofNat 50960412345, Int.negSucc 40761981955, Int.negSucc 16587796749, Int.ofNat 50594063264,
    Int.ofNat 549267044, Int.negSucc 13112671774, Int.ofNat 515000833, Int.negSucc 12474589482, Int.negSucc 1725262215, Int.ofNat 1923320661, Int.ofNat 813855086, Int.ofNat 2340710632,
    Int.ofNat 646763726, Int.ofNat 632522009, Int.ofNat 147373850, Int.ofNat 90696722, Int.ofNat 17166912, Int.ofNat 7901399, Int.ofNat 1218496, Int.ofNat 397780,
    Int.ofNat 66085, Int.ofNat 780, Int.ofNat 4150, Int.negSucc 2154, Int.ofNat 302, Int.negSucc 236, Int.ofNat 16, Int.negSucc 13
],
  [
    Int.ofNat 507985447318257, Int.negSucc 1272070469567483, Int.ofNat 1828422468736495, Int.negSucc 2239282148165762, Int.ofNat 2209077248391738, Int.negSucc 1825663905486346, Int.ofNat 1355193108598727, Int.negSucc 810087807957462,
    Int.negSucc 138590843334764, Int.ofNat 1582744974325222, Int.negSucc 2842087897438463, Int.ofNat 2948583858828536, Int.negSucc 1778375777399387, Int.ofNat 193998955786692, Int.ofNat 1069906067685368, Int.negSucc 1919252035421505,
    Int.ofNat 2076657371125161, Int.negSucc 908331478491078, Int.negSucc 1132748145146425, Int.ofNat 2110673005230654, Int.negSucc 906542116534914, Int.negSucc 976273771921521, Int.ofNat 1306863230326666, Int.negSucc 108859930614252,
    Int.negSucc 749042249884070, Int.ofNat 385623555975488, Int.ofNat 260666069314863, Int.negSucc 274376604785295, Int.negSucc 56797791831690, Int.ofNat 135990381722326, Int.ofNat 6967970888541, Int.negSucc 58381214671351,
    Int.negSucc 2437571829263, Int.ofNat 23928557072493, Int.ofNat 3874786476152, Int.negSucc 9313114170199, Int.negSucc 3826586771192, Int.ofNat 3101095497992, Int.ofNat 2700929745786, Int.negSucc 621585289777,
    Int.negSucc 1525876343269, Int.negSucc 195646426451, Int.ofNat 746009213985, Int.ofNat 328868478398, Int.negSucc 333065035881, Int.negSucc 267478086042, Int.ofNat 166383727296, Int.ofNat 183169511696,
    Int.negSucc 133345125742, Int.negSucc 94458380697, Int.ofNat 124216614140, Int.ofNat 27853627915, Int.negSucc 98606334351, Int.ofNat 4463573265, Int.ofNat 50153800682, Int.negSucc 9987792540,
    Int.ofNat 7424130418, Int.ofNat 3906359639, Int.negSucc 19515125677, Int.negSucc 2400630715, Int.negSucc 1279874176, Int.ofNat 181609058, Int.ofNat 3036371977, Int.ofNat 895523026,
    Int.ofNat 1125806979, Int.ofNat 280323025, Int.ofNat 194756500, Int.ofNat 39717168, Int.ofNat 19806398, Int.ofNat 3217930, Int.ofNat 1207526, Int.ofNat 179965,
    Int.ofNat 25356, Int.ofNat 10462, Int.negSucc 4046, Int.ofNat 785, Int.negSucc 593, Int.ofNat 50, Int.negSucc 41, Int.ofNat 2
],
  [
    Int.negSucc 443704821321121, Int.ofNat 848684032263914, Int.negSucc 704749787832386, Int.ofNat 407675151981782, Int.ofNat 56154094712565, Int.negSucc 645505005645487, Int.ofNat 1308936824966587, Int.negSucc 1998485342280284,
    Int.ofNat 2590885191057619, Int.negSucc 2794965380165667, Int.ofNat 2292686851678549, Int.negSucc 1082570553408977, Int.negSucc 392736017218998, Int.ofNat 1593832152781951, Int.negSucc 2205765505834556, Int.ofNat 1984959426292683,
    Int.negSucc 717607455924842, Int.negSucc 1132748145146425, Int.ofNat 2133674556479016, Int.negSucc 1228368779038800, Int.negSucc 676601451851093, Int.ofNat 1502280845864605, Int.negSucc 572125663069416, Int.negSucc 645589268648093,
    Int.ofNat 700463025950118, Int.ofNat 48388552987439, Int.negSucc 400684557082515, Int.ofNat 109025422549669, Int.ofNat 165553574507576, Int.negSucc 86288242614497, Int.negSucc 60930932193711, Int.ofNat 43550319221618,
    Int.ofNat 24830029251503, Int.negSucc 18114687648667, Int.negSucc 12270582935526, Int.ofNat 6373941408281, Int.ofNat 6544667703937, Int.negSucc 1562491520472, Int.negSucc 3300492915184, Int.negSucc 116631070567,
    Int.ofNat 1480450585014, Int.ofNat 520836641087, Int.negSucc 593662565841, Int.negSucc 482357567880, Int.ofNat 211031098104, Int.ofNat 366575843736, Int.negSucc 75070161707, Int.negSucc 272581170848,
    Int.ofNat 57337962849, Int.ofNat 177011524620, Int.negSucc 57749153869, Int.negSucc 84288273985, Int.ofNat 43313663710, Int.ofNat 6953533055, Int.negSucc 21137300799, Int.ofNat 37386710637,
    Int.ofNat 4767134670, Int.negSucc 21147186750, Int.negSucc 1333599788, Int.negSucc 7220364474, Int.negSucc 993627613, Int.ofNat 3126208934, Int.ofNat 1009605690, Int.ofNat 1825161347,
    Int.ofNat 483351226, Int.ofNat 389016499, Int.ofNat 85399615, Int.ofNat 46306398, Int.ofNat 8042102, Int.ofNat 3319068, Int.ofNat 480705, Int.ofNat 114725,
    Int.ofNat 26063, Int.negSucc 6066, Int.ofNat 1927, Int.negSucc 1371, Int.ofNat 137, Int.negSucc 114, Int.ofNat 6, Int.negSucc 5
],
  [
    Int.negSucc 986425197273109, Int.ofNat 2015806917009944, Int.negSucc 2140657453802693, Int.ofNat 2326141147103945, Int.negSucc 2530233460930978, Int.ofNat 2684353923428133, Int.negSucc 2703747901305661, Int.ofNat 2486350847705192,
    Int.negSucc 1930670928576876, Int.ofNat 986348295567081, Int.ofNat 240222790723578, Int.negSucc 1445744472094723, Int.ofNat 2236228281887005, Int.negSucc 2316349566911771, Int.ofNat 1572783990770595, Int.negSucc 133462375529849,
    Int.negSucc 1430763646743836, Int.ofNat 2110673005230654, Int.negSucc 1228368779038800, Int.negSucc 551693739503134, Int.ofNat 1551042545878150, Int.negSucc 886723095822940, Int.negSucc 450485045183723, Int.ofNat 887079043401035,
    Int.negSucc 228558883657421, Int.negSucc 407202703808008, Int.ofNat 302645440550253, Int.ofNat 103115482941431, Int.negSucc 182356576580082, Int.negSucc 4586208643989, Int.ofNat 84871107990211, Int.negSucc 8584527380580,
    Int.negSucc 37124138193799, Int.ofNat 3691859515931, Int.ofNat 16839354800419, Int.ofNat 363300444382, Int.negSucc 7794803235569, Int.negSucc 1688442100499, Int.ofNat 3385811011531, Int.ofNat 1585004018006,
    Int.negSucc 1239015873024, Int.negSucc 1106232687802, Int.ofNat 316068838712, Int.ofNat 665716988887, Int.ofNat 14225905234, Int.negSucc 381918589967, Int.negSucc 83721191453, Int.ofNat 233879006207,
    Int.ofNat 35252135058, Int.negSucc 136735280716, Int.ofNat 30148686641, Int.ofNat 63522857649, Int.negSucc 67022631913, Int.negSucc 17425433549, Int.ofNat 60298193209, Int.negSucc 1509977295,
    Int.negSucc 11390336598, Int.ofNat 1979811916, Int.negSucc 15193008419, Int.negSucc 2296910390, Int.ofNat 1824097845, Int.ofNat 772727082, Int.ofNat 2658648484, Int.ofNat 745164608,
    Int.ofNat 721891240, Int.ofNat 170121040, Int.ofNat 101290109, Int.ofNat 18934552, Int.ofNat 8427399, Int.ofNat 1245391, Int.ofNat 383552, Int.ofNat 64704,
    Int.negSucc 4841, Int.ofNat 4511, Int.negSucc 2904, Int.ofNat 355, Int.negSucc 295, Int.ofNat 19, Int.negSucc 16, Int.ofNat 0
],
  [
    Int.ofNat 1184673266749058, Int.negSucc 2339650093609122, Int.ofNat 2243425398060627, Int.negSucc 2059639559830687, Int.ofNat 1757664782252456, Int.negSucc 1304859879069281, Int.ofNat 681927085177272, Int.ofNat 99866440840702,
    Int.negSucc 971620870270393, Int.ofNat 1788032471690848, Int.negSucc 2328289406878880, Int.ofNat 2365075294964214, Int.negSucc 1771194084012657, Int.ofNat 624182804227199, Int.ofNat 756724253898052, Int.negSucc 1819534247892263,
    Int.ofNat 1947303308728255, Int.negSucc 906542116534914, Int.negSucc 676601451851093, Int.ofNat 1551042545878150, Int.negSucc 994879340354910, Int.negSucc 308625069858043, Int.ofNat 959794366260381, Int.negSucc 462258961300278,
    Int.negSucc 324176690590374, Int.ofNat 452103839385271, Int.negSucc 27759728304078, Int.negSucc 232272293208715, Int.ofNat 92470283788897, Int.ofNat 88791964517764, Int.negSucc 63463200726886, Int.negSucc 31220960697613,
    Int.ofNat 32119133971307, Int.ofNat 12955202257095, Int.negSucc 14130660063745, Int.negSucc 6998887239826, Int.ofNat 5461803583028, Int.ofNat 4178904984795, Int.negSucc 1663769855931, Int.negSucc 2369751860479,
    Int.ofNat 202113149754, Int.ofNat 1241485653844, Int.ofNat 207933716470, Int.negSucc 615730026859, Int.negSucc 241356992765, Int.ofNat 325220402912, Int.ofNat 179281019321, Int.negSucc 224485570769,
    Int.negSucc 89363525724, Int.ofNat 175032636459, Int.ofNat 18348938709, Int.negSucc 120489353447, Int.ofNat 13736403464, Int.ofNat 52596847722, Int.negSucc 15537418043, Int.ofNat 12621582157,
    Int.ofNat 5951170296, Int.negSucc 22414744024, Int.negSucc 2734595026, Int.negSucc 1740279405, Int.negSucc 21575746, Int.ofNat 3386150936, Int.ofNat 1001159125, Int.ofNat 1241059956,
    Int.ofNat 312635166, Int.ofNat 207610015, Int.ofNat 41876232, Int.ofNat 19972197, Int.ofNat 3099543, Int.ofNat 1104096, Int.ofNat 160233, Int.ofNat 10789,
    Int.ofNat 10179, Int.negSucc 5562, Int.ofNat 860, Int.negSucc 710, Int.ofNat 53, Int.negSucc 45, Int.ofNat 1, Int.negSucc 1
],
  [
    Int.ofNat 224911729153570, Int.negSucc 502615791739819, Int.ofNat 659447883981655, Int.negSucc 912262958283860, Int.ofNat 1243664942876049, Int.negSucc 1618596864872602, Int.ofNat 1978673165060953, Int.negSucc 2238071882145284,
    Int.ofNat 2289744148548488, Int.negSucc 2028470674673999, Int.ofNat 1394308437270309, Int.negSucc 432843885065227, Int.negSucc 665259202674686, Int.ofNat 1572755568335475, Int.negSucc 1918240369400065, Int.ofNat 1453976364243754,
    Int.negSucc 289523482547150, Int.negSucc 976273771921521, Int.ofNat 1502280845864605, Int.negSucc 886723095822940, Int.negSucc 308625069858043, Int.ofNat 974870910477336, Int.negSucc 590152219222119, Int.negSucc 229417527773534,
    Int.ofNat 533410116913870, Int.negSucc 170069133978971, Int.negSucc 223797738368198, Int.ofNat 192174751158450, Int.ofNat 46975036081688, Int.negSucc 112126542792805, Int.ofNat 4862491179959, Int.ofNat 53081495005350,
    Int.negSucc 9514036347106, Int.negSucc 24338318687131, Int.ofNat 5101655096348, Int.ofNat 11558993956824, Int.negSucc 1584918666334, Int.negSucc 5540103418855, Int.negSucc 60850485981, Int.ofNat 2541867097845,
    Int.ofNat 566602884137, Int.negSucc 1103393386965, Int.negSucc 568319580669, Int.ofNat 456744565987, Int.ofNat 441930646040, Int.negSucc 194968362373, Int.negSucc 322723788706, Int.ofNat 119562178528,
    Int.ofNat 201718054736, Int.negSucc 92771009518, Int.negSucc 88060109321, Int.ofNat 61714020298, Int.negSucc 451016079, Int.negSucc 28472158646, Int.ofNat 45492539296, Int.ofNat 6304054827,
    Int.negSucc 23903310235, Int.negSucc 1067825039, Int.negSucc 8063882688, Int.negSucc 1377242838, Int.ofNat 3532907959, Int.ofNat 1108049991, Int.ofNat 1966683651, Int.ofNat 526585573,
    Int.ofNat 398938134, Int.ofNat 86810599, Int.ofNat 44430164, Int.ofNat 7359421, Int.ofNat 2877957, Int.ofNat 393417, Int.ofNat 71179, Int.ofNat 22435,
    Int.negSucc 9383, Int.ofNat 1958, Int.negSucc 1593, Int.ofNat 140, Int.negSucc 120, Int.ofNat 5, Int.negSucc 4, Int.ofNat 0
],
  [
    Int.negSucc 1031156893797467, Int.ofNat 2062462845555684, Int.negSucc 2057869850651805, Int.ofNat 2029879852430065, Int.negSucc 1950588227338436, Int.ofNat 1782174654107318, Int.negSucc 1486235475277112, Int.ofNat 1033079391303306,
    Int.negSucc 421417700658273, Int.negSucc 301317521291568, Int.ofNat 1022526851299541, Int.negSucc 1566826563112595, Int.ofNat 1738604959438571, Int.negSucc 1399863695867644, Int.ofNat 578555447760472, Int.ofNat 460669393701817,
    Int.negSucc 1242399994988669, Int.ofNat 1306863230326666, Int.negSucc 572125663069416, Int.negSucc 450485045183723, Int.ofNat 959794366260381, Int.negSucc 590152219222119, Int.negSucc 189753688433632, Int.ofNat 563602302128234,
    Int.negSucc 272246846020131, Int.negSucc 183950759051666, Int.ofNat 264821871229993, Int.negSucc 21671246414358, Int.negSucc 135755686674545, Int.ofNat 58296673382029, Int.ofNat 52182425731823, Int.negSucc 40959898699819,
    Int.negSucc 18687618764383, Int.ofNat 22256096812020, Int.ofNat 8041209510462, Int.negSucc 11010831497436, Int.negSucc 4512669886118, Int.ofNat 5043916654725, Int.ofNat 2802582271719, Int.negSucc 2031892353492,
    Int.negSucc 1711648604771, Int.ofNat 660183903576, Int.ofNat 988002692947, Int.negSucc 122352009163, Int.negSucc 552401799482, Int.negSucc 31618333302, Int.ofNat 322871048863, Int.ofNat 9839508216,
    Int.negSucc 182259295495, Int.ofNat 50841994720, Int.ofNat 83232651232, Int.negSucc 84415020936, Int.negSucc 22684938032, Int.ofNat 70800897966, Int.negSucc 2013335025, Int.negSucc 13875014936,
    Int.ofNat 3186715346, Int.negSucc 16579165454, Int.negSucc 2846625609, Int.ofNat 2387391841, Int.ofNat 848276743, Int.ofNat 2846958961, Int.ofNat 804211500, Int.ofNat 718478117,
    Int.ofNat 168334003, Int.ofNat 93076670, Int.ofNat 16596312, Int.ofNat 6948371, Int.ofNat 948277, Int.ofNat 249859, Int.ofNat 48938, Int.negSucc 13039,
    Int.ofNat 4206, Int.negSucc 3321, Int.ofNat 344, Int.negSucc 298, Int.ofNat 16, Int.negSucc 14, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 219872257447755, Int.negSucc 404849178990990, Int.ofNat 301034959599846, Int.negSucc 125531053985821, Int.negSucc 118713647899056, Int.ofNat 424555244197224, Int.negSucc 768009465220424, Int.ofNat 1108498266656782,
    Int.negSucc 1379847361087419, Int.ofNat 1501171563445103, Int.negSucc 1389811454735949, Int.ofNat 999312331212832, Int.negSucc 359160612725608, Int.negSucc 390405143735154, Int.ofNat 1005454485637659, Int.negSucc 1216758285121653,
    Int.ofNat 873993042812016, Int.negSucc 108859930614252, Int.negSucc 645589268648093, Int.ofNat 887079043401035, Int.negSucc 462258961300278, Int.negSucc 229417527773534, Int.ofNat 563602302128234, Int.negSucc 308324026334534,
    Int.negSucc 151846855834371, Int.ofNat 302551337201138, Int.negSucc 86484304598169, Int.negSucc 134221777504506, Int.ofNat 109806973064565, Int.ofNat 30447197653404, Int.negSucc 67925661680063, Int.ofNat 2786624717720,
    Int.ofNat 33946960567283, Int.negSucc 6519099837234, Int.negSucc 16424004398006, Int.ofNat 3667984050401, Int.ofNat 8226316315542, Int.negSucc 1190494027708, Int.negSucc 4157371490739, Int.negSucc 4622114533,
    Int.ofNat 2047244825525, Int.ofNat 345199992297, Int.negSucc 978219344486, Int.negSucc 331369360372, Int.ofNat 487297483970, Int.ofNat 232942807929, Int.negSucc 302896125371, Int.negSucc 116881812448,
    Int.ofNat 220510861051, Int.ofNat 26429456358, Int.negSucc 147573196209, Int.ofNat 16024079831, Int.ofNat 65217257302, Int.negSucc 19891493247, Int.ofNat 10994945151, Int.ofNat 8384074976,
    Int.negSucc 24965655081, Int.negSucc 3396482951, Int.negSucc 869671300, Int.ofNat 517360, Int.ofNat 3701415903, Int.ofNat 1092157608, Int.ofNat 1211416255, Int.ofNat 304533114,
    Int.ofNat 183956387, Int.ofNat 35453226, Int.ofNat 15720731, Int.ofNat 2221261, Int.ofNat 710792, Int.ofNat 106672, Int.negSucc 11445, Int.ofNat 8575,
    Int.negSucc 6414, Int.ofNat 794, Int.negSucc 694, Int.ofNat 44, Int.negSucc 37, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0
]
]

private def bx_LL_2_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 558886794564622, Int.negSucc 1127856926244579, Int.ofNat 1154288586907629, Int.negSucc 1188192805061526, Int.ofNat 1212407987214078, Int.negSucc 1204586105570973, Int.ofNat 1135546110817860, Int.negSucc 977245123688248,
    Int.ofNat 707518027608149, Int.negSucc 326781316171145, Int.negSucc 131749382834679, Int.ofNat 588170651999934, Int.negSucc 925020200878403, Int.ofNat 1014455324313523, Int.negSucc 779024713088775, Int.ofNat 259095181369164,
    Int.ofNat 350203889615718, Int.negSucc 749042249884070, Int.ofNat 700463025950118, Int.negSucc 228558883657421, Int.negSucc 324176690590374, Int.ofNat 533410116913870, Int.negSucc 272246846020131, Int.negSucc 151846855834371,
    Int.ofNat 313175377368221, Int.negSucc 123817211914359, Int.negSucc 121554345625000, Int.ofNat 145539841965007, Int.negSucc 491885651974, Int.negSucc 82663692105089, Int.ofNat 30975986481131, Int.ofNat 34623014580470,
    Int.negSucc 25376108288256, Int.negSucc 12850939375908, Int.ofNat 14932472140333, Int.ofNat 5187950685752, Int.negSucc 7616697547133, Int.negSucc 2654051441070, Int.ofNat 3520346850746, Int.ofNat 1627240345843,
    Int.negSucc 1510500893343, Int.negSucc 1037027703990, Int.ofNat 617500428389, Int.ofNat 661529085127, Int.negSucc 257420438779, Int.negSucc 435495066966, Int.ofNat 147958738674, Int.ofNat 265974841997,
    Int.negSucc 113589312525, Int.negSucc 121932154606, Int.ofNat 78446178029, Int.ofNat 11549301236, Int.negSucc 38570672278, Int.ofNat 47270460617, Int.ofNat 10029962551, Int.negSucc 28913084124,
    Int.negSucc 1651728088, Int.negSucc 6856224630, Int.negSucc 1499539278, Int.ofNat 4169341090, Int.ofNat 1266738838, Int.ofNat 1908106635, Int.ofNat 512028220, Int.ofNat 343373720,
    Int.ofNat 71633418, Int.ofNat 33547131, Int.ofNat 5015475, Int.ofNat 1795705, Int.ofNat 233048, Int.ofNat 9113, Int.ofNat 16706, Int.negSucc 11409,
    Int.ofNat 1721, Int.negSucc 1519, Int.ofNat 111, Int.negSucc 96, Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 243572391740074, Int.ofNat 471510767690243, Int.negSucc 422995586203513, Int.ofNat 339424148465767, Int.negSucc 217073450955736, Int.ofNat 55618237495378, Int.ofNat 141354462310476, Int.negSucc 359026590062228,
    Int.ofNat 571544061463888, Int.negSucc 736874864402441, Int.ofNat 806073268874643, Int.negSucc 731460362700746, Int.ofNat 493408731901568, Int.negSucc 120875012431225, Int.negSucc 289448616552670, Int.ofNat 590007479205537,
    Int.negSucc 638213104067835, Int.ofNat 385623555975488, Int.ofNat 48388552987439, Int.negSucc 407202703808008, Int.ofNat 452103839385271, Int.negSucc 170069133978971, Int.negSucc 183950759051666, Int.ofNat 302551337201138,
    Int.negSucc 123817211914359, Int.negSucc 114789196872354, Int.ofNat 162152975905862, Int.negSucc 26610701972928, Int.negSucc 85796056138375, Int.ofNat 56489574591148, Int.ofNat 25903703668384, Int.negSucc 40840803490838,
    Int.negSucc 1658504900000, Int.ofNat 22796231383559, Int.negSucc 3690670236833, Int.negSucc 11794303735290, Int.ofNat 2998314897659, Int.ofNat 6033534770916, Int.negSucc 1453397730582, Int.negSucc 3100528418588,
    Int.ofNat 448683995624, Int.ofNat 1590859302580, Int.negSucc 7615464990, Int.negSucc 819697286234, Int.negSucc 111079326262, Int.ofNat 449145035904, Int.ofNat 63088174957, Int.negSucc 250438264124,
    Int.ofNat 26557362749, Int.ofNat 120487655814, Int.negSucc 83502097405, Int.negSucc 39042673255, Int.ofNat 81703946247, Int.ofNat 2116341392, Int.negSucc 22864408067, Int.ofNat 3286609969,
    Int.negSucc 15512715298, Int.negSucc 3332403452, Int.ofNat 3692631756, Int.ofNat 1125783035, Int.ofNat 2796922121, Int.ofNat 795222283, Int.ofNat 605713191, Int.ofNat 136763666,
    Int.ofNat 67771416, Int.ofNat 10855832, Int.ofNat 4174758, Int.ofNat 508153, Int.ofNat 80230, Int.ofNat 31422, Int.negSucc 18482, Int.ofNat 3509,
    Int.negSucc 3117, Int.ofNat 265, Int.negSucc 233, Int.ofNat 9, Int.negSucc 8, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 234117243366425, Int.ofNat 475873005671319, Int.negSucc 496794153398320, Int.ofNat 527824988669947, Int.negSucc 561378956350851, Int.ofNat 587553460760093, Int.negSucc 592140670672169, Int.ofNat 559146301859651,
    Int.negSucc 473257829705015, Int.ofNat 324688704414283, Int.negSucc 118213128580442, Int.negSucc 122430568393416, Int.ofNat 347032612183097, Int.negSucc 491039576560012, Int.ofNat 490408307691159, Int.negSucc 322178964489445,
    Int.ofNat 30854009568766, Int.ofNat 260666069314863, Int.negSucc 400684557082515, Int.ofNat 302645440550253, Int.negSucc 27759728304078, Int.negSucc 223797738368198, Int.ofNat 264821871229993, Int.negSucc 86484304598169,
    Int.negSucc 121554345625000, Int.ofNat 162152975905862, Int.negSucc 36767331298629, Int.negSucc 84042595112990, Int.ofNat 73704789851665, Int.ofNat 13629204280048, Int.negSucc 50132661920524, Int.ofNat 12395427025320,
    Int.ofNat 24340325207366, Int.negSucc 14390458570479, Int.negSucc 10501744858820, Int.ofNat 9965797210390, Int.ofNat 4763745859954, Int.negSucc 5661965379072, Int.negSucc 2488905247611, Int.ofNat 2846523503669,
    Int.ofNat 1421616432387, Int.negSucc 1315259082414, Int.negSucc 817354683999, Int.ofNat 601375677411, Int.ofNat 463512698799, Int.negSucc 338735344066, Int.negSucc 232249576559, Int.ofNat 246543558907,
    Int.ofNat 79601270776, Int.negSucc 178084940399, Int.negSucc 1318986505, Int.ofNat 92532655968, Int.negSucc 18782684467, Int.negSucc 2054234814, Int.ofNat 10571753559, Int.negSucc 25571405593,
    Int.negSucc 4606644795, Int.ofNat 1567173200, Int.ofNat 422092828, Int.ofNat 3789803109, Int.ofNat 1129005191, Int.ofNat 1010070188, Int.ofNat 246520713, Int.ofNat 129904762,
    Int.ofNat 22450671, Int.ofNat 9086878, Int.ofNat 1095900, Int.ofNat 267896, Int.ofNat 57780, Int.negSucc 26652, Int.ofNat 6737, Int.negSucc 5999,
    Int.ofNat 594, Int.negSucc 531, Int.ofNat 25, Int.negSucc 21, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 138295001545837, Int.negSucc 271040565611950, Int.ofNat 252380192778653, Int.negSucc 220310810456160, Int.ofNat 171161617630213, Int.negSucc 104342676975475, Int.ofNat 18256773741896, Int.ofNat 82538247815768,
    Int.negSucc 190443130233558, Int.ofNat 288809827735216, Int.negSucc 356436840425377, Int.ofNat 368211388194892, Int.negSucc 305244119126056, Int.ofNat 165876378584898, Int.ofNat 24149663006954, Int.negSucc 206553304206609,
    Int.ofNat 308910075864165, Int.negSucc 274376604785295, Int.ofNat 109025422549669, Int.ofNat 103115482941431, Int.negSucc 232272293208715, Int.ofNat 192174751158450, Int.negSucc 21671246414358, Int.negSucc 134221777504506,
    Int.ofNat 145539841965007, Int.negSucc 26610701972928, Int.negSucc 84042595112990, Int.ofNat 79769859134762, Int.ofNat 4899186155160, Int.negSucc 54537106308055, Int.ofNat 24834430047620, Int.ofNat 21620411519650,
    Int.negSucc 23422036946588, Int.negSucc 4655096547375, Int.ofNat 14934701830890, Int.negSucc 454224915629, Int.negSucc 8288402528063, Int.ofNat 937077235869, Int.ofNat 4368199926030, Int.negSucc 493513965255,
    Int.negSucc 2256474685329, Int.ofNat 171023960481, Int.ofNat 1178872719663, Int.negSucc 45219333843, Int.negSucc 666599475317, Int.ofNat 47149054586, Int.ofNat 393897989682, Int.negSucc 77925029428,
    Int.negSucc 203449741042, Int.ofNat 77550376440, Int.ofNat 57219052705, Int.negSucc 47945734961, Int.ofNat 34410500856, Int.ofNat 16516631745, Int.negSucc 34187490294, Int.negSucc 3888632888,
    Int.negSucc 2912660858, Int.negSucc 1038593308, Int.ofNat 4688983095, Int.ofNat 1437303737, Int.ofNat 1592371189, Int.ofNat 419081358, Int.ofNat 236611561, Int.ofNat 44290315,
    Int.ofNat 18689150, Int.ofNat 2313923, Int.ofNat 700614, Int.ofNat 105300, Int.negSucc 32391, Int.ofNat 12189, Int.negSucc 10811, Int.ofNat 1259,
    Int.negSucc 1143, Int.ofNat 62, Int.negSucc 54, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 87247273371394, Int.negSucc 177791872780258, Int.ofNat 188057541204841, Int.negSucc 203142187666013, Int.ofNat 221405944643776, Int.negSucc 238132696236817, Int.ofNat 248823490888428, Int.negSucc 245839042045675,
    Int.ofNat 222908752523118, Int.negSucc 173292426161172, Int.ofNat 96171084660683, Int.ofNat 3224292977643, Int.negSucc 108221159439389, Int.ofNat 193085970947010, Int.negSucc 227848937692463, Int.ofNat 190389778653535,
    Int.negSucc 83597810157766, Int.negSucc 56797791831690, Int.ofNat 165553574507576, Int.negSucc 182356576580082, Int.ofNat 92470283788897, Int.ofNat 46975036081688, Int.negSucc 135755686674545, Int.ofNat 109806973064565,
    Int.negSucc 491885651974, Int.negSucc 85796056138375, Int.ofNat 73704789851665, Int.ofNat 4899186155160, Int.negSucc 55805498253909, Int.ofNat 32189603766132, Int.ofNat 18409104124411, Int.negSucc 29634399066410,
    Int.ofNat 2170365275813, Int.ofNat 16992327702003, Int.negSucc 7165758563021, Int.negSucc 7949169009373, Int.ofNat 5807222473578, Int.ofNat 3573933709049, Int.negSucc 3505377943148, Int.negSucc 1739789688810,
    Int.ofNat 1870179532259, Int.ofNat 947042867214, Int.negSucc 956368230351, Int.negSucc 557409189204, Int.ofNat 520193300790, Int.ofNat 297563134933, Int.negSucc 305662625872, Int.negSucc 96613648104,
    Int.ofNat 167056186578, Int.negSucc 34451115272, Int.negSucc 69086886662, Int.ofNat 80457540283, Int.ofNat 14688159784, Int.negSucc 37000381249, Int.ofNat 369121242, Int.negSucc 10218307506,
    Int.negSucc 3232518568, Int.ofNat 5167951915, Int.ofNat 1574665591, Int.ofNat 2372709525, Int.ofNat 670805120, Int.ofNat 409979861, Int.ofNat 83305259, Int.ofNat 36509443,
    Int.ofNat 4741880, Int.ofNat 1614716, Int.ofNat 192372, Int.negSucc 27493, Int.ofNat 20809, Int.negSucc 18207, Int.ofNat 2522, Int.negSucc 2322,
    Int.ofNat 145, Int.negSucc 128, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 55467062398048, Int.ofNat 108723279325514, Int.negSucc 102524215621916, Int.ofNat 90940954973897, Int.negSucc 73771942365417, Int.ofNat 49195581994576, Int.negSucc 17706173366105, Int.negSucc 21120705645471,
    Int.ofNat 63470025362201, Int.negSucc 105485138947914, Int.ofNat 137809973163307, Int.negSucc 152059778605294, Int.ofNat 137766462802465, Int.negSucc 91783451498646, Int.ofNat 18757278420004, Int.ofNat 62715467191491,
    Int.negSucc 123668172484978, Int.ofNat 135990381722326, Int.negSucc 86288242614497, Int.negSucc 4586208643989, Int.ofNat 88791964517764, Int.negSucc 112126542792805, Int.ofNat 58296673382029, Int.ofNat 30447197653404,
    Int.negSucc 82663692105089, Int.ofNat 56489574591148, Int.ofNat 13629204280048, Int.negSucc 54537106308055, Int.ofNat 32189603766132, Int.ofNat 17118371850323, Int.negSucc 32867972596085, Int.ofNat 6953163527368,
    Int.ofNat 17376348975773, Int.negSucc 12576656168205, Int.negSucc 5605354284361, Int.ofNat 9924159913650, Int.ofNat 674010697376, Int.negSucc 6110296052464, Int.ofNat 452824790764, Int.ofNat 3365860632473,
    Int.negSucc 375691896111, Int.negSucc 1759301340814, Int.ofNat 175904682050, Int.ofNat 916262593411, Int.negSucc 122526178138, Int.negSucc 466716855337, Int.ofNat 153964295659, Int.ofNat 203694688626,
    Int.negSucc 167188263557, Int.negSucc 57388522553, Int.ofNat 121567899817, Int.negSucc 1951591814, Int.negSucc 28836072276, Int.ofNat 8951856666, Int.negSucc 20300489094, Int.negSucc 5722194974,
    Int.ofNat 4780468852, Int.ofNat 1322830489, Int.ofNat 3339555734, Int.ofNat 1008353005, Int.ofNat 676430679, Int.ofNat 149409290, Int.ofNat 67947501, Int.ofNat 9373258,
    Int.ofNat 3422707, Int.ofNat 354135, Int.ofNat 3918, Int.ofNat 33602, Int.negSucc 28567, Int.ofNat 4768, Int.negSucc 4457, Int.ofNat 322,
    Int.negSucc 290, Int.ofNat 7, Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32583395768872, Int.ofNat 66095493270991, Int.negSucc 69786161893601, Int.ofNat 74796453813481, Int.negSucc 81248009456300, Int.ofNat 87048763959192, Int.negSucc 91038566038468, Int.ofNat 90462352685878,
    Int.negSucc 82912318198236, Int.ofNat 66247405642391, Int.negSucc 38895370345718, Int.ofNat 3109583844515, Int.ofNat 37446631068343, Int.negSucc 72396055752326, Int.ofNat 92184536737107, Int.negSucc 84966093096097,
    Int.ofNat 49212972429372, Int.ofNat 6967970888541, Int.negSucc 60930932193711, Int.ofNat 84871107990211, Int.negSucc 63463200726886, Int.ofNat 4862491179959, Int.ofNat 52182425731823, Int.negSucc 67925661680063,
    Int.ofNat 30975986481131, Int.ofNat 25903703668384, Int.negSucc 50132661920524, Int.ofNat 24834430047620, Int.ofNat 18409104124411, Int.negSucc 32867972596085, Int.ofNat 8582736078888, Int.ofNat 17368353371779,
    Int.negSucc 15528533823300, Int.negSucc 3203714556902, Int.ofNat 12026113977385, Int.negSucc 2746266595933, Int.negSucc 7109422610235, Int.ofNat 3400571782245, Int.ofNat 3726425842725, Int.negSucc 2355866199564,
    Int.negSucc 1845562898373, Int.ofNat 1337196544451, Int.ofNat 891044962328, Int.negSucc 758676513518, Int.negSucc 391315881339, Int.ofNat 475745884714, Int.ofNat 116988130104, Int.negSucc 294771610174,
    Int.ofNat 9318413156, Int.ofNat 136445389581, Int.negSucc 36933466833, Int.negSucc 5066286985, Int.ofNat 20768929129, Int.negSucc 32329967810, Int.negSucc 7511387972, Int.ofNat 3006197592,
    Int.ofNat 415798189, Int.ofNat 4434855767, Int.ofNat 1417426849, Int.ofNat 1063715854, Int.ofNat 255648991, Int.ofNat 120700973, Int.ofNat 17804534, Int.ofNat 6807554,
    Int.ofNat 655090, Int.ofNat 89410, Int.ofNat 51532, Int.negSucc 41554, Int.ofNat 8512, Int.negSucc 8074, Int.ofNat 680, Int.negSucc 620,
    Int.ofNat 18, Int.negSucc 16, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15469835718019, Int.negSucc 29857831350180, Int.ofNat 27990192515429, Int.negSucc 23677520653093, Int.ofNat 18120383727417, Int.negSucc 9547757498429, Int.negSucc 638229732675, Int.ofNat 13706070812662,
    Int.negSucc 27336026050875, Int.ofNat 41238020560481, Int.negSucc 51603492230320, Int.ofNat 56145679796691, Int.negSucc 50997636189639, Int.ofNat 34534792352347, Int.negSucc 8178515888078, Int.negSucc 23227661423977,
    Int.ofNat 48708197486221, Int.negSucc 58381214671351, Int.ofNat 43550319221618, Int.negSucc 8584527380580, Int.negSucc 31220960697613, Int.ofNat 53081495005350, Int.negSucc 40959898699819, Int.ofNat 2786624717720,
    Int.ofNat 34623014580470, Int.negSucc 40840803490838, Int.ofNat 12395427025320, Int.ofNat 21620411519650, Int.negSucc 29634399066410, Int.ofNat 6953163527368, Int.ofNat 17368353371779, Int.negSucc 16380323474749,
    Int.negSucc 1909964707366, Int.ofNat 12473023650599, Int.negSucc 5201723730565, Int.negSucc 6477728590024, Int.ofNat 5796376012526, Int.ofNat 2675527017504, Int.negSucc 4091731510664, Int.negSucc 920284552987,
    Int.ofNat 2394105161900, Int.ofNat 243094654821, Int.negSucc 1321147502213, Int.ofNat 21592237364, Int.ofNat 719125457020, Int.negSucc 127847514374, Int.negSucc 348547114050, Int.ofNat 134969337383,
    Int.ofNat 102322361290, Int.negSucc 85706000098, Int.ofNat 36660893877, Int.ofNat 31990994045, Int.negSucc 44565118906, Int.negSucc 7055869994, Int.negSucc 669286092, Int.negSucc 1398275250,
    Int.ofNat 5545821446, Int.ofNat 1850003468, Int.ofNat 1595862675, Int.ofNat 417618501, Int.ofNat 204923239, Int.ofNat 32436606, Int.ofNat 12837782, Int.ofNat 1206856,
    Int.ofNat 273578, Int.ofNat 75570, Int.negSucc 55611, Int.ofNat 14340, Int.negSucc 13796, Int.ofNat 1362, Int.negSucc 1262, Int.ofNat 43,
    Int.negSucc 38, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 12500151069772, Int.negSucc 25338353267868, Int.ofNat 26008653911251, Int.negSucc 27191570329317, Int.ofNat 28257654992344, Int.negSucc 29254639493382, Int.ofNat 29106213568842, Int.negSucc 27770745294720,
    Int.ofNat 23773987074559, Int.negSucc 17340533420140, Int.ofNat 7318373286534, Int.ofNat 4816996322798, Int.negSucc 18381494829545, Int.ofNat 29711077274472, Int.negSucc 35718039481899, Int.ofNat 32599781210788,
    Int.negSucc 18897036987413, Int.negSucc 2437571829263, Int.ofNat 24830029251503, Int.negSucc 37124138193799, Int.ofNat 32119133971307, Int.negSucc 9514036347106, Int.negSucc 18687618764383, Int.ofNat 33946960567283,
    Int.negSucc 25376108288256, Int.negSucc 1658504900000, Int.ofNat 24340325207366, Int.negSucc 23422036946588, Int.ofNat 2170365275813, Int.ofNat 17376348975773, Int.negSucc 15528533823300, Int.negSucc 1909964707366,
    Int.ofNat 12423146204381, Int.negSucc 6295973033240, Int.negSucc 5252513065536, Int.ofNat 6994907462232, Int.ofNat 772547496247, Int.negSucc 4884058845292, Int.ofNat 793000614166, Int.ofNat 2799542437602,
    Int.negSucc 943944012322, Int.negSucc 1471896933293, Int.ofNat 727555082777, Int.ofNat 712217945464, Int.negSucc 496602979155, Int.negSucc 259761886467, Int.ofNat 294103834550, Int.ofNat 2610384198,
    Int.negSucc 133201075633, Int.ofNat 94904461218, Int.ofNat 36038669536, Int.negSucc 54438961422, Int.negSucc 2509009048, Int.negSucc 6655046730, Int.negSucc 4263509507, Int.ofNat 6509258205,
    Int.ofNat 2213952480, Int.ofNat 2286632576, Int.ofNat 651841781, Int.ofNat 332883268, Int.ofNat 56638346, Int.ofNat 23083774, Int.ofNat 2189659, Int.ofNat 625168,
    Int.ofNat 107123, Int.negSucc 67587, Int.ofNat 22772, Int.negSucc 22207, Int.ofNat 2596, Int.negSucc 2443, Int.ofNat 95, Int.negSucc 86,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1350731106096, Int.ofNat 2409425344398, Int.negSucc 1661280467752, Int.ofNat 311824211900, Int.ofNat 1615830414897, Int.negSucc 4116982608844, Int.ofNat 7275872660191, Int.negSucc 10669821732627,
    Int.ofNat 14384821447444, Int.negSucc 17270828463609, Int.ofNat 19300602947085, Int.negSucc 18617572904630, Int.ofNat 15386579681491, Int.negSucc 8139779099601, Int.negSucc 1575764033642, Int.ofNat 12657143897592,
    Int.negSucc 21366508593881, Int.ofNat 23928557072493, Int.negSucc 18114687648667, Int.ofNat 3691859515931, Int.ofNat 12955202257095, Int.negSucc 24338318687131, Int.ofNat 22256096812020, Int.negSucc 6519099837234,
    Int.negSucc 12850939375908, Int.ofNat 22796231383559, Int.negSucc 14390458570479, Int.negSucc 4655096547375, Int.ofNat 16992327702003, Int.negSucc 12576656168205, Int.negSucc 3203714556902, Int.ofNat 12473023650599,
    Int.negSucc 6295973033240, Int.negSucc 4667009580836, Int.ofNat 7307340265174, Int.negSucc 969101790679, Int.negSucc 4762705149719, Int.ofNat 2693216200569, Int.ofNat 2378669569668, Int.negSucc 2345469887541,
    Int.negSucc 1023046334816, Int.ofNat 1547679314411, Int.ofNat 342940024458, Int.negSucc 889409111050, Int.ofNat 12231033797, Int.ofNat 434432886482, Int.negSucc 166027273586, Int.negSucc 155961665295,
    Int.ofNat 163851745969, Int.ofNat 24817915114, Int.negSucc 58918896612, Int.ofNat 7804215325, Int.negSucc 15159632941, Int.negSucc 8115191026, Int.ofNat 7131783499, Int.ofNat 2370429906,
    Int.ofNat 3132892515, Int.ofNat 973029041, Int.ofNat 517932023, Int.ofNat 94796299, Int.ofNat 39696842, Int.ofNat 3873361, Int.ofNat 1246243, Int.ofNat 149060,
    Int.negSucc 72799, Int.ofNat 34043, Int.negSucc 33608, Int.ofNat 4703, Int.negSucc 4495, Int.ofNat 203, Int.negSucc 185, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4315023655507, Int.ofNat 8987644298643, Int.negSucc 8601764774977, Int.ofNat 8856649379838, Int.negSucc 8280001278795, Int.ofNat 8101639325557, Int.negSucc 6934401611968, Int.ofNat 5742870416612,
    Int.negSucc 3455165690739, Int.ofNat 683998745210, Int.ofNat 2874116631166, Int.negSucc 6925073473980, Int.ofNat 10432438134283, Int.negSucc 13347179848560, Int.ofNat 13303279011486, Int.negSucc 10939856821737,
    Int.ofNat 4350252685819, Int.ofNat 3874786476152, Int.negSucc 12270582935526, Int.ofNat 16839354800419, Int.negSucc 14130660063745, Int.ofNat 5101655096348, Int.ofNat 8041209510462, Int.negSucc 16424004398006,
    Int.ofNat 14932472140333, Int.negSucc 3690670236833, Int.negSucc 10501744858820, Int.ofNat 14934701830890, Int.negSucc 7165758563021, Int.negSucc 5605354284361, Int.ofNat 12026113977385, Int.negSucc 5201723730565,
    Int.negSucc 5252513065536, Int.ofNat 7307340265174, Int.negSucc 1663367269207, Int.negSucc 4385421071809, Int.ofNat 4129672321558, Int.ofNat 1485275363890, Int.negSucc 3582700462351, Int.negSucc 78832558499,
    Int.ofNat 2267904079288, Int.negSucc 372444497779, Int.negSucc 1187300108656, Int.ofNat 458418022398, Int.ofNat 496278518994, Int.negSucc 390484645215, Int.negSucc 129440083029, Int.ofNat 234227568142,
    Int.negSucc 8915114102, Int.negSucc 55124747051, Int.ofNat 24809627675, Int.negSucc 26124143752, Int.negSucc 12611709233, Int.ofNat 7224514449, Int.ofNat 2144369951, Int.ofNat 4109923615,
    Int.ofNat 1390484113, Int.ofNat 772708081, Int.ofNat 152157635, Int.ofNat 65395794, Int.ofNat 6630729, Int.ofNat 2282630, Int.ofNat 207370, Int.negSucc 65759,
    Int.ofNat 47817, Int.negSucc 47690, Int.ofNat 8102, Int.negSucc 7868, Int.ofNat 412, Int.negSucc 381, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1784476365244, Int.ofNat 3371031569706, Int.negSucc 3888194087431, Int.ofNat 3958477168621, Int.negSucc 4801755046492, Int.ofNat 5033095125582, Int.negSucc 6090484490496, Int.ofNat 6229324170484,
    Int.negSucc 7115383156014, Int.ofNat 6639793641367, Int.negSucc 6570242598164, Int.ofNat 4744511741367, Int.negSucc 2809388379818, Int.negSucc 631426036145, Int.ofNat 4270591888642, Int.negSucc 7636382440586,
    Int.ofNat 10114608414135, Int.negSucc 9313114170199, Int.ofNat 6373941408281, Int.ofNat 363300444382, Int.negSucc 6998887239826, Int.ofNat 11558993956824, Int.negSucc 11010831497436, Int.ofNat 3667984050401,
    Int.ofNat 5187950685752, Int.negSucc 11794303735290, Int.ofNat 9965797210390, Int.negSucc 454224915629, Int.negSucc 7949169009373, Int.ofNat 9924159913650, Int.negSucc 2746266595933, Int.negSucc 6477728590024,
    Int.ofNat 6994907462232, Int.negSucc 969101790679, Int.negSucc 4385421071809, Int.ofNat 4658422383207, Int.ofNat 781841483997, Int.negSucc 4393829060320, Int.ofNat 979204586477, Int.ofNat 2755057148759,
    Int.negSucc 1272616483204, Int.negSucc 1317611963397, Int.ofNat 1015543016983, Int.ofNat 441792594534, Int.negSucc 643739209359, Int.negSucc 38332279491, Int.ofNat 295716536286, Int.negSucc 68773389900,
    Int.negSucc 41106143959, Int.ofNat 48218756347, Int.negSucc 39198486369, Int.negSucc 17143342613, Int.ofNat 6645258959, Int.ofNat 1350972979, Int.ofNat 5170744826, Int.ofNat 1904391388,
    Int.ofNat 1106725941, Int.ofNat 234378159, Int.ofNat 103300682, Int.ofNat 10933337, Int.ofNat 3932716, Int.ofNat 293128, Int.negSucc 41583, Int.ofNat 62953,
    Int.negSucc 63200, Int.ofNat 13269, Int.negSucc 13094, Int.ofNat 801, Int.negSucc 752, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 922870581133, Int.negSucc 2185803194321, Int.ofNat 1678533206041, Int.negSucc 1801561809213, Int.ofNat 1122905844605, Int.negSucc 919466782468, Int.ofNat 43601149960, Int.ofNat 618377089022,
    Int.negSucc 1659361755623, Int.ofNat 2803989803517, Int.negSucc 3759370018836, Int.ofNat 5041280857119, Int.negSucc 5247380383463, Int.ofNat 5714305489602, Int.negSucc 4209111999615, Int.ofNat 2696181737745,
    Int.ofNat 682402027291, Int.negSucc 3826586771192, Int.ofNat 6544667703937, Int.negSucc 7794803235569, Int.ofNat 5461803583028, Int.negSucc 1584918666334, Int.negSucc 4512669886118, Int.ofNat 8226316315542,
    Int.negSucc 7616697547133, Int.ofNat 2998314897659, Int.ofNat 4763745859954, Int.negSucc 8288402528063, Int.ofNat 5807222473578, Int.ofNat 674010697376, Int.negSucc 7109422610235, Int.ofNat 5796376012526,
    Int.ofNat 772547496247, Int.negSucc 4762705149719, Int.ofNat 4129672321558, Int.ofNat 781841483997, Int.negSucc 4671127692983, Int.ofNat 1671970190560, Int.ofNat 3001799993380, Int.negSucc 2099697621033,
    Int.negSucc 1295681393848, Int.ofNat 1580862392624, Int.ofNat 278870356286, Int.negSucc 892160533927, Int.ofNat 114361005565, Int.ofNat 340203156953, Int.negSucc 152601797472, Int.negSucc 16597832040,
    Int.ofNat 76391659204, Int.negSucc 53762134487, Int.negSucc 20943841597, Int.ofNat 5337250100, Int.negSucc 163612200, Int.ofNat 6250778701, Int.ofNat 2503067068, Int.ofNat 1523729779,
    Int.ofNat 346725845, Int.ofNat 156569764, Int.ofNat 17320242, Int.ofNat 6448695, Int.ofNat 423941, Int.ofNat 2295, Int.ofNat 77433, Int.negSucc 77768,
    Int.ofNat 20647, Int.negSucc 20710, Int.ofNat 1491, Int.negSucc 1420, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1487590328376, Int.negSucc 2648454854445, Int.ofNat 3028150844522, Int.negSucc 2709051168601, Int.ofNat 3137100194213, Int.negSucc 2737898675866, Int.ofNat 3136578738444, Int.negSucc 2528770772516,
    Int.ofNat 2719874059215, Int.negSucc 1760239411483, Int.ofNat 1484005194801, Int.negSucc 125340361049, Int.negSucc 790314482369, Int.ofNat 2243778719125, Int.negSucc 3490297758987, Int.ofNat 4103251223989,
    Int.negSucc 4561620730976, Int.ofNat 3101095497992, Int.negSucc 1562491520472, Int.negSucc 1688442100499, Int.ofNat 4178904984795, Int.negSucc 5540103418855, Int.ofNat 5043916654725, Int.negSucc 1190494027708,
    Int.negSucc 2654051441070, Int.ofNat 6033534770916, Int.negSucc 5661965379072, Int.ofNat 937077235869, Int.ofNat 3573933709049, Int.negSucc 6110296052464, Int.ofNat 3400571782245, Int.ofNat 2675527017504,
    Int.negSucc 4884058845292, Int.ofNat 2693216200569, Int.ofNat 1485275363890, Int.negSucc 4393829060320, Int.ofNat 1671970190560, Int.ofNat 3071722202087, Int.negSucc 2593954392927, Int.negSucc 1211848747144,
    Int.ofNat 2039887529088, Int.ofNat 64921280623, Int.negSucc 1104190920060, Int.ofNat 304063835790, Int.ofNat 364558355906, Int.negSucc 251902521920, Int.ofNat 16480979682, Int.ofNat 106625853510,
    Int.negSucc 68979370794, Int.negSucc 23293040159, Int.ofNat 3353070533, Int.negSucc 2474945392, Int.ofNat 7277701836, Int.ofNat 3162302293, Int.ofNat 2019378878, Int.ofNat 492968042,
    Int.ofNat 227837359, Int.ofNat 26332515, Int.ofNat 10122088, Int.ofNat 623729, Int.ofNat 64875, Int.ofNat 88631, Int.negSucc 88072, Int.ofNat 30503,
    Int.negSucc 31105, Int.ofNat 2659, Int.negSucc 2573, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 228838625414, Int.negSucc 225906246879, Int.ofNat 557501394161, Int.negSucc 457853163019, Int.ofNat 856066402401, Int.negSucc 923325555159, Int.ofNat 1333223220619, Int.negSucc 1584204786901,
    Int.ofNat 1895095789156, Int.negSucc 2276804416853, Int.ofNat 2289756467768, Int.negSucc 2608703511544, Int.ofNat 2057403447076, Int.negSucc 1970262297697, Int.ofNat 705208191811, Int.ofNat 53585073507,
    Int.negSucc 1635083089076, Int.ofNat 2700929745786, Int.negSucc 3300492915184, Int.ofNat 3385811011531, Int.negSucc 1663769855931, Int.negSucc 60850485981, Int.ofNat 2802582271719, Int.negSucc 4157371490739,
    Int.ofNat 3520346850746, Int.negSucc 1453397730582, Int.negSucc 2488905247611, Int.ofNat 4368199926030, Int.negSucc 3505377943148, Int.ofNat 452824790764, Int.ofNat 3726425842725, Int.negSucc 4091731510664,
    Int.ofNat 793000614166, Int.ofNat 2378669569668, Int.negSucc 3582700462351, Int.ofNat 979204586477, Int.ofNat 3001799993380, Int.negSucc 2593954392927, Int.negSucc 1169045404555, Int.ofNat 2296511381904,
    Int.negSucc 114669118163, Int.negSucc 1256476695632, Int.ofNat 489543559647, Int.ofNat 371646982603, Int.negSucc 353156158874, Int.ofNat 54006203168, Int.ofNat 135779721896, Int.negSucc 83875129224,
    Int.negSucc 23754154666, Int.ofNat 856239576, Int.negSucc 5538451469, Int.ofNat 8184531634, Int.ofNat 3847506345, Int.ofNat 2579873994, Int.ofNat 674078785, Int.ofNat 318510940,
    Int.ofNat 38413086, Int.ofNat 15245816, Int.ofNat 919810, Int.ofNat 141630, Int.ofNat 93963, Int.negSucc 90476, Int.ofNat 42743, Int.negSucc 44311,
    Int.ofNat 4549, Int.negSucc 4469, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 701003420996, Int.ofNat 1144862592147, Int.negSucc 1378840562140, Int.ofNat 1072772269103, Int.negSucc 1284887531114, Int.ofNat 888493142593, Int.negSucc 1048989729259, Int.ofNat 521394599542,
    Int.negSucc 569974183055, Int.negSucc 93894324011, Int.ofNat 222788634976, Int.negSucc 928014432531, Int.ofNat 1231416028145, Int.negSucc 1708792027032, Int.ofNat 2003002248568, Int.negSucc 1825486687593,
    Int.ofNat 1725822865687, Int.negSucc 621585289777, Int.negSucc 116631070567, Int.ofNat 1585004018006, Int.negSucc 2369751860479, Int.ofNat 2541867097845, Int.negSucc 2031892353492, Int.negSucc 4622114533,
    Int.ofNat 1627240345843, Int.negSucc 3100528418588, Int.ofNat 2846523503669, Int.negSucc 493513965255, Int.negSucc 1739789688810, Int.ofNat 3365860632473, Int.negSucc 2355866199564, Int.negSucc 920284552987,
    Int.ofNat 2799542437602, Int.negSucc 2345469887541, Int.negSucc 78832558499, Int.ofNat 2755057148759, Int.negSucc 2099697621033, Int.negSucc 1211848747144, Int.ofNat 2296511381904, Int.negSucc 184507750146,
    Int.negSucc 1335451144571, Int.ofNat 624923274692, Int.ofNat 368873360247, Int.negSucc 440647543368, Int.ofNat 90232228213, Int.ofNat 160976666285, Int.negSucc 97420990555, Int.negSucc 22358982859,
    Int.negSucc 1900370493, Int.negSucc 9166576455, Int.ofNat 8922572497, Int.ofNat 4518513372, Int.ofNat 3181990484, Int.ofNat 887014608, Int.ofNat 428049321, Int.ofNat 53780832,
    Int.ofNat 22050311, Int.ofNat 1336998, Int.ofNat 226242, Int.ofNat 91828, Int.negSucc 82125, Int.ofNat 56724, Int.negSucc 59777, Int.ofNat 7466,
    Int.negSucc 7448, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 406950955539, Int.ofNat 677578667371, Int.negSucc 848259905206, Int.ofNat 763536240318, Int.negSucc 940655081072, Int.ofNat 916677299312, Int.negSucc 1052917309211, Int.ofNat 1084596113378,
    Int.negSucc 1104437713168, Int.ofNat 1158501127947, Int.negSucc 963311955458, Int.ofNat 967339064238, Int.negSucc 480123735052, Int.ofNat 344496363570, Int.ofNat 380130208820, Int.negSucc 667081321982,
    Int.ofNat 1299426568100, Int.negSucc 1525876343269, Int.ofNat 1480450585014, Int.negSucc 1239015873024, Int.ofNat 202113149754, Int.ofNat 566602884137, Int.negSucc 1711648604771, Int.ofNat 2047244825525,
    Int.negSucc 1510500893343, Int.ofNat 448683995624, Int.ofNat 1421616432387, Int.negSucc 2256474685329, Int.ofNat 1870179532259, Int.negSucc 375691896111, Int.negSucc 1845562898373, Int.ofNat 2394105161900,
    Int.negSucc 943944012322, Int.negSucc 1023046334816, Int.ofNat 2267904079288, Int.negSucc 1272616483204, Int.negSucc 1295681393848, Int.ofNat 2039887529088, Int.negSucc 114669118163, Int.negSucc 1335451144571,
    Int.ofNat 674526131055, Int.ofNat 364710028463, Int.negSucc 499915057123, Int.ofNat 118925955874, Int.ofNat 180101663319, Int.negSucc 108626586431, Int.negSucc 19657024117, Int.negSucc 4613338108,
    Int.negSucc 13035324463, Int.ofNat 9470418691, Int.ofNat 5135918596, Int.ofNat 3794674801, Int.ofNat 1123882273, Int.ofNat 553388987, Int.ofNat 72298835, Int.ofNat 30620732,
    Int.ofNat 1889701, Int.ofNat 313558, Int.ofNat 82541, Int.negSucc 62205, Int.ofNat 71145, Int.negSucc 76188, Int.ofNat 11759, Int.negSucc 11917,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 184598700116, Int.negSucc 229457172995, Int.ofNat 340310896798, Int.negSucc 159163409104, Int.ofNat 246523058824, Int.negSucc 9604682519, Int.ofNat 70469031183, Int.ofNat 226992291216,
    Int.negSucc 200449110210, Int.ofNat 533331265810, Int.negSucc 541859619860, Int.ofNat 829033641670, Int.negSucc 844726307416, Int.ofNat 938143184884, Int.negSucc 887219710152, Int.ofNat 625970270487,
    Int.negSucc 421164687529, Int.negSucc 195646426451, Int.ofNat 520836641087, Int.negSucc 1106232687802, Int.ofNat 1241485653844, Int.negSucc 1103393386965, Int.ofNat 660183903576, Int.ofNat 345199992297,
    Int.negSucc 1037027703990, Int.ofNat 1590859302580, Int.negSucc 1315259082414, Int.ofNat 171023960481, Int.ofNat 947042867214, Int.negSucc 1759301340814, Int.ofNat 1337196544451, Int.ofNat 243094654821,
    Int.negSucc 1471896933293, Int.ofNat 1547679314411, Int.negSucc 372444497779, Int.negSucc 1317611963397, Int.ofNat 1580862392624, Int.ofNat 64921280623, Int.negSucc 1256476695632, Int.ofNat 624923274692,
    Int.ofNat 364710028463, Int.negSucc 520873006457, Int.ofNat 134793291114, Int.ofNat 191926150066, Int.negSucc 116633719337, Int.negSucc 16586611435, Int.negSucc 6974687666, Int.negSucc 16723493792,
    Int.ofNat 9836093507, Int.ofNat 5667091348, Int.ofNat 4381977384, Int.ofNat 1371818216, Int.ofNat 688693705, Int.ofNat 93366731, Int.ofNat 40813577, Int.ofNat 2574189,
    Int.ofNat 402329, Int.ofNat 68815, Int.negSucc 32905, Int.ofNat 84103, Int.negSucc 91446, Int.ofNat 17782, Int.negSucc 18312, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 295105994960, Int.negSucc 506767973493, Int.ofNat 592762254543, Int.negSucc 518230878656, Int.ofNat 592321866427, Int.negSucc 526965727340, Int.ofNat 563828677985, Int.negSucc 502210143356,
    Int.ofNat 465549531625, Int.negSucc 396813416013, Int.ofNat 249067785566, Int.negSucc 161527680288, Int.negSucc 107332795737, Int.ofNat 210478708786, Int.negSucc 534090469058, Int.ofNat 606802406520,
    Int.negSucc 805966217804, Int.ofNat 746009213985, Int.negSucc 593662565841, Int.ofNat 316068838712, Int.ofNat 207933716470, Int.negSucc 568319580669, Int.ofNat 988002692947, Int.negSucc 978219344486,
    Int.ofNat 617500428389, Int.negSucc 7615464990, Int.negSucc 817354683999, Int.ofNat 1178872719663, Int.negSucc 956368230351, Int.ofNat 175904682050, Int.ofNat 891044962328, Int.negSucc 1321147502213,
    Int.ofNat 727555082777, Int.ofNat 342940024458, Int.negSucc 1187300108656, Int.ofNat 1015543016983, Int.ofNat 278870356286, Int.negSucc 1104190920060, Int.ofNat 489543559647, Int.ofNat 368873360247,
    Int.negSucc 499915057123, Int.ofNat 134793291114, Int.ofNat 195912690911, Int.negSucc 120806775021, Int.negSucc 14194318989, Int.negSucc 8715024242, Int.negSucc 19779027957, Int.ofNat 10051385894,
    Int.ofNat 6089967010, Int.ofNat 4906770507, Int.ofNat 1613794628, Int.ofNat 825564391, Int.ofNat 115872448, Int.ofNat 52198700, Int.ofNat 3363757, Int.ofNat 495984,
    Int.ofNat 55409, Int.ofNat 494, Int.ofNat 93348, Int.negSucc 102887, Int.ofNat 25826, Int.negSucc 27032, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40563976739, Int.negSucc 122346058808, Int.ofNat 99589888374, Int.negSucc 165328842731, Int.ofNat 154807147642, Int.negSucc 248947465428, Int.ofNat 243758119074, Int.negSucc 362682586943,
    Int.ofNat 352883708336, Int.negSucc 476916882465, Int.ofNat 446340470184, Int.negSucc 531768577856, Int.ofNat 457296054347, Int.negSucc 440612375073, Int.ofNat 301751383048, Int.negSucc 135281826002,
    Int.negSucc 55746817933, Int.ofNat 328868478398, Int.negSucc 482357567880, Int.ofNat 665716988887, Int.negSucc 615730026859, Int.ofNat 456744565987, Int.negSucc 122352009163, Int.negSucc 331369360372,
    Int.ofNat 661529085127, Int.negSucc 819697286234, Int.ofNat 601375677411, Int.negSucc 45219333843, Int.negSucc 557409189204, Int.ofNat 916262593411, Int.negSucc 758676513518, Int.ofNat 21592237364,
    Int.ofNat 712217945464, Int.negSucc 889409111050, Int.ofNat 458418022398, Int.ofNat 441792594534, Int.negSucc 892160533927, Int.ofNat 304063835790, Int.ofNat 371646982603, Int.negSucc 440647543368,
    Int.ofNat 118925955874, Int.ofNat 191926150066, Int.negSucc 120806775021, Int.negSucc 13294650302, Int.negSucc 9637048139, Int.negSucc 21799006472, Int.ofNat 10159860719, Int.ofNat 6393480434,
    Int.ofNat 5334555044, Int.ofNat 1830372163, Int.ofNat 953764247, Int.ofNat 138235244, Int.ofNat 64052185, Int.ofNat 4208901, Int.ofNat 600353, Int.ofNat 47815,
    Int.ofNat 30712, Int.ofNat 96769, Int.negSucc 107767, Int.ofNat 36036, Int.negSucc 38348, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 169078178910, Int.ofNat 287095227014, Int.negSucc 331367599814, Int.ofNat 273216504192, Int.negSucc 306578327563, Int.ofNat 238012626971, Int.negSucc 251273026204, Int.ofNat 168132762112,
    Int.negSucc 148459806803, Int.ofNat 49702223924, Int.ofNat 13205495384, Int.negSucc 118701305832, Int.ofNat 219310264233, Int.negSucc 304015203973, Int.ofNat 403710503087, Int.negSucc 418025769627,
    Int.ofNat 441437725274, Int.negSucc 333065035881, Int.ofNat 211031098104, Int.ofNat 14225905234, Int.negSucc 241356992765, Int.ofNat 441930646040, Int.negSucc 552401799482, Int.ofNat 487297483970,
    Int.negSucc 257420438779, Int.negSucc 111079326262, Int.ofNat 463512698799, Int.negSucc 666599475317, Int.ofNat 520193300790, Int.negSucc 122526178138, Int.negSucc 391315881339, Int.ofNat 719125457020,
    Int.negSucc 496602979155, Int.ofNat 12231033797, Int.ofNat 496278518994, Int.negSucc 643739209359, Int.ofNat 114361005565, Int.ofNat 364558355906, Int.negSucc 353156158874, Int.ofNat 90232228213,
    Int.ofNat 180101663319, Int.negSucc 116633719337, Int.negSucc 14194318989, Int.negSucc 9637048139, Int.negSucc 22505394337, Int.ofNat 10202021999, Int.ofNat 6574818498, Int.ofNat 5636744532,
    Int.ofNat 2002182518, Int.ofNat 1062403073, Int.ofNat 158556878, Int.ofNat 75415005, Int.ofNat 5042971, Int.ofNat 718912, Int.ofNat 50300, Int.ofNat 50628,
    Int.ofNat 93000, Int.negSucc 103973, Int.ofNat 48321, Int.negSucc 52293, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 98071254591, Int.ofNat 176359293526, Int.negSucc 205742013712, Int.ofNat 198247150283, Int.negSucc 232435501790, Int.ofNat 237739186532, Int.negSucc 268694223223, Int.ofNat 283571935002,
    Int.negSucc 298484251695, Int.ofNat 313446817122, Int.negSucc 294635060749, Int.ofNat 292650497539, Int.negSucc 222188238833, Int.ofNat 183511510277, Int.negSucc 56567537581, Int.negSucc 24615307586,
    Int.ofNat 177895199869, Int.negSucc 267478086042, Int.ofNat 366575843736, Int.negSucc 381918589967, Int.ofNat 325220402912, Int.negSucc 194968362373, Int.negSucc 31618333302, Int.ofNat 232942807929,
    Int.negSucc 435495066966, Int.ofNat 449145035904, Int.negSucc 338735344066, Int.ofNat 47149054586, Int.ofNat 297563134933, Int.negSucc 466716855337, Int.ofNat 475745884714, Int.negSucc 127847514374,
    Int.negSucc 259761886467, Int.ofNat 434432886482, Int.negSucc 390484645215, Int.negSucc 38332279491, Int.ofNat 340203156953, Int.negSucc 251902521920, Int.ofNat 54006203168, Int.ofNat 160976666285,
    Int.negSucc 108626586431, Int.negSucc 16586611435, Int.negSucc 8715024242, Int.negSucc 21799006472, Int.ofNat 10202021999, Int.ofNat 6634979411, Int.ofNat 5793073576, Int.ofNat 2112714835,
    Int.ofNat 1141408707, Int.ofNat 174871589, Int.ofNat 85214747, Int.ofNat 5791874, Int.ofNat 847798, Int.ofNat 64041, Int.ofNat 55825, Int.ofNat 81974,
    Int.negSucc 90760, Int.ofNat 62281, Int.negSucc 68562, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 84101420893, Int.negSucc 144882476776, Int.ofNat 161109177215, Int.negSucc 127185816970, Int.ofNat 137707080237, Int.negSucc 88315865931, Int.ofNat 92472587323, Int.negSucc 23374563774,
    Int.ofNat 19586405121, Int.ofNat 68948178650, Int.negSucc 80377942741, Int.ofNat 177672056554, Int.negSucc 189960937996, Int.ofNat 269287223436, Int.negSucc 265268554334, Int.ofNat 285362442723,
    Int.negSucc 241613839132, Int.ofNat 166383727296, Int.negSucc 75070161707, Int.negSucc 83721191453, Int.ofNat 179281019321, Int.negSucc 322723788706, Int.ofNat 322871048863, Int.negSucc 302896125371,
    Int.ofNat 147958738674, Int.ofNat 63088174957, Int.negSucc 232249576559, Int.ofNat 393897989682, Int.negSucc 305662625872, Int.ofNat 153964295659, Int.ofNat 116988130104, Int.negSucc 348547114050,
    Int.ofNat 294103834550, Int.negSucc 166027273586, Int.negSucc 129440083029, Int.ofNat 295716536286, Int.negSucc 152601797472, Int.ofNat 16480979682, Int.ofNat 135779721896, Int.negSucc 97420990555,
    Int.negSucc 19657024117, Int.negSucc 6974687666, Int.negSucc 19779027957, Int.ofNat 10159860719, Int.ofNat 6574818498, Int.ofNat 5793073576, Int.ofNat 2150864021, Int.ofNat 1183022849,
    Int.ofNat 185454474, Int.ofNat 92429029, Int.ofNat 6385135, Int.ofNat 973580, Int.ofNat 86193, Int.ofNat 46483, Int.ofNat 65244, Int.negSucc 69305,
    Int.ofNat 77175, Int.negSucc 86448, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 98078618383, Int.negSucc 149949276806, Int.ofNat 201281161836, Int.negSucc 160585003370, Int.ofNat 214568935156, Int.negSucc 178418148283, Int.ofNat 229189093315, Int.negSucc 195394405176,
    Int.ofNat 232371517246, Int.negSucc 197482071957, Int.ofNat 205494777608, Int.negSucc 165605664436, Int.ofNat 129003234216, Int.negSucc 82961593685, Int.negSucc 3748959924, Int.ofNat 47925819031,
    Int.negSucc 164168606983, Int.ofNat 183169511696, Int.negSucc 272581170848, Int.ofNat 233879006207, Int.negSucc 224485570769, Int.ofNat 119562178528, Int.ofNat 9839508216, Int.negSucc 116881812448,
    Int.ofNat 265974841997, Int.negSucc 250438264124, Int.ofNat 246543558907, Int.negSucc 77925029428, Int.negSucc 96613648104, Int.ofNat 203694688626, Int.negSucc 294771610174, Int.ofNat 134969337383,
    Int.ofNat 2610384198, Int.negSucc 155961665295, Int.ofNat 234227568142, Int.negSucc 68773389900, Int.negSucc 16597832040, Int.ofNat 106625853510, Int.negSucc 83875129224, Int.negSucc 22358982859,
    Int.negSucc 4613338108, Int.negSucc 16723493792, Int.ofNat 10051385894, Int.ofNat 6393480434, Int.ofNat 5636744532, Int.ofNat 2112714835, Int.ofNat 1183022849, Int.ofNat 189122512,
    Int.ofNat 96256296, Int.ofNat 6765678, Int.ofNat 1075734, Int.ofNat 110476, Int.ofNat 27674, Int.ofNat 45859, Int.negSucc 42809, Int.ofNat 91953,
    Int.negSucc 104842, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 47069172901, Int.ofNat 95942001530, Int.negSucc 88830397023, Int.ofNat 80989298379, Int.negSucc 71832372499, Int.ofNat 49113620760, Int.negSucc 40508091671, Int.negSucc 2006860236,
    Int.ofNat 7321362786, Int.negSucc 71408128350, Int.ofNat 69441172606, Int.negSucc 149155447029, Int.ofNat 133728339110, Int.negSucc 210663016918, Int.ofNat 174139188357, Int.negSucc 217285784726,
    Int.ofNat 155664508072, Int.negSucc 133345125742, Int.ofNat 57337962849, Int.ofNat 35252135058, Int.negSucc 89363525724, Int.ofNat 201718054736, Int.negSucc 182259295495, Int.ofNat 220510861051,
    Int.negSucc 113589312525, Int.ofNat 26557362749, Int.ofNat 79601270776, Int.negSucc 203449741042, Int.ofNat 167056186578, Int.negSucc 167188263557, Int.ofNat 9318413156, Int.ofNat 102322361290,
    Int.negSucc 133201075633, Int.ofNat 163851745969, Int.negSucc 8915114102, Int.negSucc 41106143959, Int.ofNat 76391659204, Int.negSucc 68979370794, Int.negSucc 23754154666, Int.negSucc 1900370493,
    Int.negSucc 13035324463, Int.ofNat 9836093507, Int.ofNat 6089967010, Int.ofNat 5334555044, Int.ofNat 2002182518, Int.ofNat 1141408707, Int.ofNat 185454474, Int.ofNat 96256296,
    Int.ofNat 6896740, Int.ofNat 1133388, Int.ofNat 129245, Int.ofNat 7720, Int.ofNat 27790, Int.negSucc 16021, Int.ofNat 105363, Int.negSucc 122315,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 76813276121, Int.ofNat 104832264587, Int.negSucc 157583713786, Int.ofNat 111383389017, Int.negSucc 167939196271, Int.ofNat 122294947666, Int.negSucc 179774754660, Int.ofNat 132578996817,
    Int.negSucc 184036091440, Int.ofNat 133823580418, Int.negSucc 167692352050, Int.ofNat 114920153035, Int.negSucc 117027045339, Int.ofNat 66247695841, Int.negSucc 26455592407, Int.negSucc 11193157882,
    Int.ofNat 87653369967, Int.negSucc 94458380697, Int.ofNat 177011524620, Int.negSucc 136735280716, Int.ofNat 175032636459, Int.negSucc 92771009518, Int.ofNat 50841994720, Int.ofNat 26429456358,
    Int.negSucc 121932154606, Int.ofNat 120487655814, Int.negSucc 178084940399, Int.ofNat 77550376440, Int.negSucc 34451115272, Int.negSucc 57388522553, Int.ofNat 136445389581, Int.negSucc 85706000098,
    Int.ofNat 94904461218, Int.ofNat 24817915114, Int.negSucc 55124747051, Int.ofNat 48218756347, Int.negSucc 53762134487, Int.negSucc 23293040159, Int.ofNat 856239576, Int.negSucc 9166576455,
    Int.ofNat 9470418691, Int.ofNat 5667091348, Int.ofNat 4906770507, Int.ofNat 1830372163, Int.ofNat 1062403073, Int.ofNat 174871589, Int.ofNat 92429029, Int.ofNat 6765678,
    Int.ofNat 1133388, Int.ofNat 136294, Int.negSucc 4906, Int.ofNat 14989, Int.ofNat 5758, Int.ofNat 116114, Int.negSucc 137293, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37361493591, Int.negSucc 97958914164, Int.ofNat 71672151531, Int.negSucc 88150248875, Int.ofNat 61834220943, Int.negSucc 66874851445, Int.ofNat 43478309730, Int.negSucc 31836217698,
    Int.ofNat 14944437344, Int.ofNat 17574452773, Int.negSucc 23185621571, Int.ofNat 76535464680, Int.negSucc 65017527765, Int.ofNat 130721690287, Int.negSucc 96903799676, Int.ofNat 155470159032,
    Int.negSucc 99335236797, Int.ofNat 124216614140, Int.negSucc 57749153869, Int.ofNat 30148686641, Int.ofNat 18348938709, Int.negSucc 88060109321, Int.ofNat 83232651232, Int.negSucc 147573196209,
    Int.ofNat 78446178029, Int.negSucc 83502097405, Int.negSucc 1318986505, Int.ofNat 57219052705, Int.negSucc 69086886662, Int.ofNat 121567899817, Int.negSucc 36933466833, Int.ofNat 36660893877,
    Int.ofNat 36038669536, Int.negSucc 58918896612, Int.ofNat 24809627675, Int.negSucc 39198486369, Int.negSucc 20943841597, Int.ofNat 3353070533, Int.negSucc 5538451469, Int.ofNat 8922572497,
    Int.ofNat 5135918596, Int.ofNat 4381977384, Int.ofNat 1613794628, Int.ofNat 953764247, Int.ofNat 158556878, Int.ofNat 85214747, Int.ofNat 6385135, Int.ofNat 1075734,
    Int.ofNat 129245, Int.negSucc 4906, Int.ofNat 10365, Int.ofNat 17967, Int.ofNat 123081, Int.negSucc 148276, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41949822743, Int.negSucc 47709517952, Int.ofNat 87632918435, Int.negSucc 52582120775, Int.ofNat 98003271596, Int.negSucc 61264164472, Int.ofNat 112213859903, Int.negSucc 71234377363,
    Int.ofNat 124780599005, Int.negSucc 78010080226, Int.ofNat 127112707483, Int.negSucc 75224875117, Int.ofNat 108748894692, Int.negSucc 56391811510, Int.ofNat 61931795966, Int.negSucc 19297948286,
    Int.negSucc 10013957821, Int.ofNat 27853627915, Int.negSucc 84288273985, Int.ofNat 63522857649, Int.negSucc 120489353447, Int.ofNat 61714020298, Int.negSucc 84415020936, Int.ofNat 16024079831,
    Int.ofNat 11549301236, Int.negSucc 39042673255, Int.ofNat 92532655968, Int.negSucc 47945734961, Int.ofNat 80457540283, Int.negSucc 1951591814, Int.negSucc 5066286985, Int.ofNat 31990994045,
    Int.negSucc 54438961422, Int.ofNat 7804215325, Int.negSucc 26124143752, Int.negSucc 17143342613, Int.ofNat 5337250100, Int.negSucc 2474945392, Int.ofNat 8184531634, Int.ofNat 4518513372,
    Int.ofNat 3794674801, Int.ofNat 1371818216, Int.ofNat 825564391, Int.ofNat 138235244, Int.ofNat 75415005, Int.ofNat 5791874, Int.ofNat 973580, Int.ofNat 110476,
    Int.ofNat 7720, Int.ofNat 14989, Int.ofNat 17967, Int.ofNat 125494, Int.negSucc 154091, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26832700204, Int.ofNat 92438006236, Int.negSucc 52579220474, Int.ofNat 88145754854, Int.negSucc 48861836191, Int.ofNat 78073149286, Int.negSucc 41268499843, Int.ofNat 59721452903,
    Int.negSucc 28250668405, Int.ofNat 30789734150, Int.negSucc 8981075514, Int.negSucc 8605849172, Int.ofNat 15022992564, Int.negSucc 52945389326, Int.ofNat 38223844923, Int.negSucc 89145403848,
    Int.ofNat 50960412345, Int.negSucc 98606334351, Int.ofNat 43313663710, Int.negSucc 67022631913, Int.ofNat 13736403464, Int.negSucc 451016079, Int.negSucc 22684938032, Int.ofNat 65217257302,
    Int.negSucc 38570672278, Int.ofNat 81703946247, Int.negSucc 18782684467, Int.ofNat 34410500856, Int.ofNat 14688159784, Int.negSucc 28836072276, Int.ofNat 20768929129, Int.negSucc 44565118906,
    Int.negSucc 2509009048, Int.negSucc 15159632941, Int.negSucc 12611709233, Int.ofNat 6645258959, Int.negSucc 163612200, Int.ofNat 7277701836, Int.ofNat 3847506345, Int.ofNat 3181990484,
    Int.ofNat 1123882273, Int.ofNat 688693705, Int.ofNat 115872448, Int.ofNat 64052185, Int.ofNat 5042971, Int.ofNat 847798, Int.ofNat 86193, Int.ofNat 27674,
    Int.ofNat 27790, Int.ofNat 5758, Int.ofNat 123081, Int.negSucc 154091, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10445869068, Int.ofNat 8771838661, Int.negSucc 23965617495, Int.ofNat 11852540127, Int.negSucc 32940600784, Int.ofNat 17706533545, Int.negSucc 46834175410, Int.ofNat 25469513320,
    Int.negSucc 63275572895, Int.ofNat 33325345368, Int.negSucc 77744325791, Int.ofNat 38248901252, Int.negSucc 83389112644, Int.ofNat 36411597926, Int.negSucc 72525400829, Int.ofNat 24855485444,
    Int.negSucc 40761981955, Int.ofNat 4463573265, Int.ofNat 6953533055, Int.negSucc 17425433549, Int.ofNat 52596847722, Int.negSucc 28472158646, Int.ofNat 70800897966, Int.negSucc 19891493247,
    Int.ofNat 47270460617, Int.ofNat 2116341392, Int.negSucc 2054234814, Int.ofNat 16516631745, Int.negSucc 37000381249, Int.ofNat 8951856666, Int.negSucc 32329967810, Int.negSucc 7055869994,
    Int.negSucc 6655046730, Int.negSucc 8115191026, Int.ofNat 7224514449, Int.ofNat 1350972979, Int.ofNat 6250778701, Int.ofNat 3162302293, Int.ofNat 2579873994, Int.ofNat 887014608,
    Int.ofNat 553388987, Int.ofNat 93366731, Int.ofNat 52198700, Int.ofNat 4208901, Int.ofNat 718912, Int.ofNat 64041, Int.ofNat 46483, Int.ofNat 45859,
    Int.negSucc 16021, Int.ofNat 116114, Int.negSucc 148276, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14547350254, Int.negSucc 70477599800, Int.ofNat 29059368382, Int.negSucc 70412283239, Int.ofNat 28703576590, Int.negSucc 69198741750, Int.ofNat 27304488166, Int.negSucc 64763413766,
    Int.ofNat 23794218913, Int.negSucc 54415144016, Int.ofNat 17113770670, Int.negSucc 35803458554, Int.ofNat 6908236206, Int.negSucc 8654871926, Int.negSucc 5524295184, Int.ofNat 23085342840,
    Int.negSucc 16587796749, Int.ofNat 50153800682, Int.negSucc 21137300799, Int.ofNat 60298193209, Int.negSucc 15537418043, Int.ofNat 45492539296, Int.negSucc 2013335025, Int.ofNat 10994945151,
    Int.ofNat 10029962551, Int.negSucc 22864408067, Int.ofNat 10571753559, Int.negSucc 34187490294, Int.ofNat 369121242, Int.negSucc 20300489094, Int.negSucc 7511387972, Int.negSucc 669286092,
    Int.negSucc 4263509507, Int.ofNat 7131783499, Int.ofNat 2144369951, Int.ofNat 5170744826, Int.ofNat 2503067068, Int.ofNat 2019378878, Int.ofNat 674078785, Int.ofNat 428049321,
    Int.ofNat 72298835, Int.ofNat 40813577, Int.ofNat 3363757, Int.ofNat 600353, Int.ofNat 50300, Int.ofNat 55825, Int.ofNat 65244, Int.negSucc 42809,
    Int.ofNat 105363, Int.negSucc 137293, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12022897174, Int.ofNat 6863903883, Int.negSucc 22202070350, Int.ofNat 5448287876, Int.negSucc 16557790678, Int.ofNat 2596378559, Int.negSucc 6916223555, Int.negSucc 1609706632,
    Int.ofNat 6575247913, Int.negSucc 6757344085, Int.ofNat 22758775703, Int.negSucc 11850995208, Int.ofNat 38779527181, Int.negSucc 15231224774, Int.ofNat 49901141843, Int.negSucc 14973120189,
    Int.ofNat 50594063264, Int.negSucc 9987792540, Int.ofNat 37386710637, Int.negSucc 1509977295, Int.ofNat 12621582157, Int.ofNat 6304054827, Int.negSucc 13875014936, Int.ofNat 8384074976,
    Int.negSucc 28913084124, Int.ofNat 3286609969, Int.negSucc 25571405593, Int.negSucc 3888632888, Int.negSucc 10218307506, Int.negSucc 5722194974, Int.ofNat 3006197592, Int.negSucc 1398275250,
    Int.ofNat 6509258205, Int.ofNat 2370429906, Int.ofNat 4109923615, Int.ofNat 1904391388, Int.ofNat 1523729779, Int.ofNat 492968042, Int.ofNat 318510940, Int.ofNat 53780832,
    Int.ofNat 30620732, Int.ofNat 2574189, Int.ofNat 495984, Int.ofNat 47815, Int.ofNat 50628, Int.ofNat 81974, Int.negSucc 69305, Int.ofNat 91953,
    Int.negSucc 122315, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r2_e0_M : List (List Int) := bx_LL_2_r2_e0_p0 ++ bx_LL_2_r2_e0_p1 ++ bx_LL_2_r2_e0_p2 ++ bx_LL_2_r2_e0_p3 ++ bx_LL_2_r2_e0_p4 ++ bx_LL_2_r2_e0_p5 ++ bx_LL_2_r2_e0_p6
private def bx_LL_2_r2_e0 : List (List Int) × Nat := (bx_LL_2_r2_e0_M, 8924064526470)
private def bx_LL_2_r2 : List (List (List Int) × Nat) := [bx_LL_2_r2_e0]

private def bx_LL_2_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 16622301774158208582, Int.ofNat 31504197255465267025, Int.negSucc 25406318872622997193, Int.ofNat 14895444591021059686, Int.negSucc 4032751818476553283, Int.negSucc 1224852154256263152, Int.negSucc 1133415916227037579, Int.ofNat 7146952221366351477,
    Int.negSucc 11072772625797936449, Int.ofNat 10485434864225470287, Int.negSucc 7015724505862102328, Int.ofNat 3458018683280515658, Int.negSucc 1263008717401069108, Int.ofNat 338304538592156521, Int.negSucc 64748010234329793, Int.ofNat 7590768770981284,
    Int.ofNat 14627852787075, Int.negSucc 284785344061660, Int.ofNat 946366466804937, Int.negSucc 894805463034483, Int.negSucc 589431826082678, Int.ofNat 1265383246031843, Int.negSucc 110958811132618, Int.negSucc 862232655546032,
    Int.ofNat 332864169262790, Int.ofNat 417901442811651, Int.negSucc 252442289711446, Int.negSucc 171018445067039, Int.ofNat 126735953032292, Int.ofNat 68718067892241, Int.negSucc 46298062813856, Int.negSucc 29304569280423,
    Int.ofNat 9852939016740, Int.ofNat 11998920340313, Int.ofNat 1990871690994, Int.negSucc 3581607689716, Int.negSucc 3507243042915, Int.ofNat 281730138, Int.ofNat 2127181004551, Int.ofNat 954764198559,
    Int.negSucc 765186493498, Int.negSucc 838876474287, Int.ofNat 46755183327, Int.ofNat 503012211980, Int.ofNat 199949978555, Int.negSucc 254698018883, Int.negSucc 229469213448, Int.ofNat 131146784868,
    Int.ofNat 189070755301, Int.negSucc 90631291480, Int.negSucc 132962602642, Int.ofNat 89158337763, Int.ofNat 68933046372, Int.negSucc 87601567072, Int.negSucc 3488200197, Int.ofNat 57155439153,
    Int.negSucc 33982394888, Int.negSucc 8375646894, Int.ofNat 22994606653, Int.negSucc 13865897853, Int.ofNat 1663549968, Int.ofNat 4325175234, Int.negSucc 4174218313, Int.ofNat 2026663973,
    Int.negSucc 551565310, Int.negSucc 126475655, Int.ofNat 218952937, Int.negSucc 146691919, Int.ofNat 75062943, Int.negSucc 28364266, Int.ofNat 10545461, Int.negSucc 2886363,
    Int.ofNat 871706, Int.negSucc 182476, Int.ofNat 46734, Int.negSucc 7399, Int.ofNat 1628, Int.negSucc 158, Int.ofNat 29, Int.ofNat 2
],
  [
    Int.ofNat 31504197255465267025, Int.negSucc 59244305481446159163, Int.ofNat 46704186758815144204, Int.negSucc 26171149181312272887, Int.ofNat 5954354478596558365, Int.ofNat 2812861382274911060, Int.ofNat 2937274634909316327, Int.negSucc 15009455914250514221,
    Int.ofNat 22368500754675393796, Int.negSucc 20753958943587418321, Int.ofNat 13681082944037071901, Int.negSucc 6652199957385470678, Int.ofNat 2393745182773834287, Int.negSucc 629315616235190575, Int.ofNat 117253281089921864, Int.negSucc 12912463213924323,
    Int.negSucc 295180548351094, Int.ofNat 599261056208782, Int.negSucc 1910486816929375, Int.ofNat 1750166161276881, Int.ofNat 1232287978095452, Int.negSucc 2519443596409620, Int.ofNat 172986926812747, Int.ofNat 1734440756612314,
    Int.negSucc 638719130273592, Int.negSucc 848301246046754, Int.ofNat 494498449218786, Int.ofNat 349070010198265, Int.negSucc 249495385109203, Int.negSucc 139805856077608, Int.ofNat 90162121977220, Int.ofNat 59321272040957,
    Int.negSucc 18539646394504, Int.negSucc 24648019635805, Int.negSucc 3806750905582, Int.ofNat 7910515711630, Int.ofNat 6234220517784, Int.negSucc 608650797739, Int.negSucc 3562335749214, Int.negSucc 1541559177321,
    Int.ofNat 1138270314797, Int.ofNat 1501900609155, Int.ofNat 74392704732, Int.negSucc 937943257437, Int.negSucc 459192200380, Int.ofNat 488445191350, Int.ofNat 478327006089, Int.negSucc 257939613798,
    Int.negSucc 385781370341, Int.ofNat 181530374197, Int.ofNat 270912211955, Int.negSucc 179447887727, Int.negSucc 142488183316, Int.ofNat 176135337603, Int.ofNat 11059630650, Int.negSucc 114468272206,
    Int.ofNat 65550129673, Int.ofNat 15970215147, Int.negSucc 45842668516, Int.ofNat 28439344691, Int.negSucc 2538988047, Int.negSucc 8575643293, Int.ofNat 8161869383, Int.negSucc 4221641351,
    Int.ofNat 971331266, Int.ofNat 220521996, Int.negSucc 438733269, Int.ofNat 301339080, Int.negSucc 141789790, Int.ofNat 60331541, Int.negSucc 19139203, Int.ofNat 6355956,
    Int.negSucc 1514730, Int.ofNat 419404, Int.negSucc 76708, Int.ofNat 18193, Int.negSucc 2386, Int.ofNat 483, Int.negSucc 19, Int.ofNat 2
],
  [
    Int.negSucc 25406318872622997193, Int.ofNat 46704186758815144204, Int.negSucc 34276059595179051249, Int.ofNat 16207611755302590759, Int.negSucc 819500996056310580, Int.negSucc 3053120277249974712, Int.negSucc 5237218048541646039, Int.ofNat 17069793888413571165,
    Int.negSucc 22863608130262985912, Int.ofNat 20005601082824460364, Int.negSucc 12621273113104009892, Int.ofNat 5889915751900736988, Int.negSucc 2024110406372948207, Int.ofNat 501494315516319779, Int.negSucc 85467223824283426, Int.ofNat 7344973432744371,
    Int.ofNat 873738472457471, Int.negSucc 664588703922042, Int.ofNat 1956672106113658, Int.negSucc 1624201726330818, Int.negSucc 1392344140049682, Int.ofNat 2480323584859749, Int.negSucc 28559242582421, Int.negSucc 1759756878791471,
    Int.ofNat 558114088414786, Int.ofNat 881131588802998, Int.negSucc 458831838798084, Int.negSucc 369592217331412, Int.ofNat 236012053697589, Int.ofNat 149148463615050, Int.negSucc 85958554690426, Int.negSucc 62115647217999,
    Int.ofNat 17081837668582, Int.ofNat 24444292059078, Int.ofNat 4939347362795, Int.negSucc 6876330481622, Int.negSucc 7251129599979, Int.negSucc 264208330723, Int.ofNat 4229811788588, Int.ofNat 2030056757734,
    Int.negSucc 1454286492334, Int.negSucc 1703701182966, Int.ofNat 35418846022, Int.ofNat 993615472678, Int.ofNat 432317876401, Int.negSucc 488562277622, Int.negSucc 475164183531, Int.ofNat 243908285131,
    Int.ofNat 387297135352, Int.negSucc 167860673118, Int.negSucc 273144770523, Int.ofNat 170210785422, Int.ofNat 144704231692, Int.negSucc 172306005580, Int.negSucc 12357948724, Int.ofNat 115301614653,
    Int.negSucc 65635531073, Int.negSucc 18705553406, Int.ofNat 46204198298, Int.negSucc 26997835020, Int.ofNat 2710183470, Int.ofNat 8825774361, Int.negSucc 8278210788, Int.ofNat 3939192421,
    Int.negSucc 1033721817, Int.negSucc 274644611, Int.ofNat 439130375, Int.negSucc 288951847, Int.ofNat 146581659, Int.negSucc 54950988, Int.ofNat 20319843, Int.negSucc 5524495,
    Int.ofNat 1660960, Int.negSucc 345253, Int.ofNat 88047, Int.negSucc 13808, Int.ofNat 3023, Int.negSucc 286, Int.ofNat 52, Int.ofNat 5
],
  [
    Int.ofNat 14895444591021059686, Int.negSucc 26171149181312272887, Int.ofNat 16207611755302590759, Int.negSucc 3866776781897112441, Int.negSucc 3676011537679724370, Int.ofNat 1045774561280776876, Int.ofNat 9644912690130498286, Int.negSucc 20045567366170897042,
    Int.ofNat 23102452553278116095, Int.negSucc 18477884495329868095, Int.ofNat 10857945877852327225, Int.negSucc 4725443101616186735, Int.ofNat 1495674943376431418, Int.negSucc 331062818920011378, Int.ofNat 46660517935125377, Int.negSucc 1400334907692204,
    Int.negSucc 1296375815434396, Int.ofNat 726665013109510, Int.negSucc 2017110486085906, Int.ofNat 1397638135364951, Int.ofNat 1642740509214509, Int.negSucc 2389559320460357, Int.negSucc 212474933519182, Int.ofNat 1785455828872940,
    Int.negSucc 418645091307386, Int.negSucc 929656920223784, Int.ofNat 398288925669985, Int.ofNat 400539928160908, Int.negSucc 212442479327313, Int.negSucc 162010725621610, Int.ofNat 76077847921683, Int.ofNat 65969039289926,
    Int.negSucc 13129650189686, Int.negSucc 25383928139186, Int.negSucc 5649140466799, Int.ofNat 7213917028043, Int.ofNat 6601560637278, Int.ofNat 11940628669, Int.negSucc 3441584955085, Int.negSucc 1833051396856,
    Int.ofNat 951582417762, Int.ofNat 1574569162245, Int.ofNat 202836355000, Int.negSucc 919482837420, Int.negSucc 526563916302, Int.ofNat 448112655353, Int.ofNat 510173552295, Int.negSucc 221239132144,
    Int.negSucc 402938410268, Int.ofNat 154573561712, Int.ofNat 284435070297, Int.negSucc 163061652346, Int.negSucc 155661906047, Int.ofNat 170208462871, Int.ofNat 21711764733, Int.negSucc 116405638837,
    Int.ofNat 60764159385, Int.ofNat 19894416177, Int.negSucc 46128609261, Int.ofNat 26964971307, Int.negSucc 1344867734, Int.negSucc 8935918514, Int.ofNat 8004237708, Int.negSucc 3991657575,
    Int.ofNat 839648859, Int.ofNat 265840525, Int.negSucc 439166822, Int.ofNat 292606283, Int.negSucc 134907412, Int.ofNat 56671778, Int.negSucc 17727017, Int.ofNat 5830353,
    Int.negSucc 1370862, Int.ofNat 376311, Int.negSucc 67750, Int.ofNat 15926, Int.negSucc 2030, Int.ofNat 406, Int.negSucc 11, Int.ofNat 1
],
  [
    Int.negSucc 4032751818476553283, Int.ofNat 5954354478596558365, Int.negSucc 819500996056310580, Int.negSucc 3676011537679724370, Int.ofNat 2864912511327106408, Int.ofNat 4939434259436158881, Int.negSucc 15782889012267482999, Int.ofNat 22837310972619693083,
    Int.negSucc 22275727053697600057, Int.ofNat 15924098857682530741, Int.negSucc 8495540694989905484, Int.ofNat 3336569133407310859, Int.negSucc 925515335698904368, Int.ofNat 167106371183710693, Int.negSucc 14825262964500746, Int.negSucc 2246405317367583,
    Int.ofNat 1272550957607792, Int.negSucc 791777175213485, Int.ofNat 2068500959822898, Int.negSucc 1046330516546542, Int.negSucc 1960423758423478, Int.ofNat 2215292807326365, Int.ofNat 540761005053937, Int.negSucc 1786648638502976,
    Int.ofNat 218724994777695, Int.ofNat 979163670840283, Int.negSucc 305347587061389, Int.negSucc 437451262331112, Int.ofNat 175738769363748, Int.ofNat 178995394020118, Int.negSucc 63160578199273, Int.negSucc 70748630906196,
    Int.ofNat 8517496972103, Int.ofNat 25124338397522, Int.ofNat 7815627818727, Int.negSucc 5826270386986, Int.negSucc 7851294299927, Int.negSucc 1078517432807, Int.ofNat 4084154523415, Int.ofNat 2367992709491,
    Int.negSucc 1198714950402, Int.negSucc 1758487480241, Int.negSucc 142727725382, Int.ofNat 942727081657, Int.ofNat 525563023635, Int.negSucc 419446446382, Int.negSucc 518817560976, Int.ofNat 185624542839,
    Int.ofNat 410785428718, Int.negSucc 125776582471, Int.negSucc 292202883366, Int.ofNat 144322727990, Int.ofNat 163931353724, Int.negSucc 162265986479, Int.negSucc 28280954374, Int.ofNat 117431745270,
    Int.negSucc 58333742411, Int.negSucc 24331488598, Int.ofNat 46569916667, Int.negSucc 24720695621, Int.ofNat 915138978, Int.ofNat 9285566432, Int.negSucc 8038972355, Int.ofNat 3598021523,
    Int.negSucc 834151594, Int.negSucc 333666873, Int.ofNat 440347001, Int.negSucc 275328291, Int.ofNat 136172784, Int.negSucc 49856189, Int.ofNat 18140925, Int.negSucc 4833390,
    Int.ofNat 1433708, Int.negSucc 291700, Int.ofNat 73437, Int.negSucc 11179, Int.ofNat 2410, Int.negSucc 207, Int.ofNat 36, Int.ofNat 6
],
  [
    Int.negSucc 1224852154256263152, Int.ofNat 2812861382274911060, Int.negSucc 3053120277249974712, Int.ofNat 1045774561280776876, Int.ofNat 4939434259436158881, Int.negSucc 13872466657594894649, Int.ofNat 21576830498919521087, Int.negSucc 23755760532702392503,
    Int.ofNat 19645846495809534924, Int.negSucc 12353357224793114951, Int.ofNat 5822933988142239273, Int.negSucc 1972706607328549966, Int.ofNat 439187355968564696, Int.negSucc 50850488847887186, Int.negSucc 1725989636611272, Int.ofNat 2892415471536739,
    Int.negSucc 932718779895872, Int.ofNat 913947366571888, Int.negSucc 2073677895271030, Int.ofNat 549443457839398, Int.ofNat 2295065173989090, Int.negSucc 1913143175036087, Int.negSucc 940100650942698, Int.ofNat 1729449566216203,
    Int.ofNat 42323626916490, Int.negSucc 1013508533318037, Int.ofNat 180348166720539, Int.ofNat 471811980964632, Int.negSucc 124378671277137, Int.negSucc 194962359768233, Int.ofNat 42778644598174, Int.ofNat 75217823183006,
    Int.negSucc 1145529026722, Int.negSucc 25469003188080, Int.negSucc 9290388559095, Int.ofNat 5423411643054, Int.ofNat 7129088743298, Int.ofNat 1302259420381, Int.negSucc 3078794413790, Int.negSucc 2374884163401,
    Int.ofNat 538934398788, Int.ofNat 1677592306150, Int.ofNat 460094884705, Int.negSucc 857316256116, Int.negSucc 650397873397, Int.ofNat 355278825610, Int.ofNat 562788420923, Int.negSucc 142123984085,
    Int.negSucc 428888504044, Int.ofNat 97186760726, Int.ofNat 306043015134, Int.negSucc 127286418064, Int.negSucc 179245653314, Int.ofNat 155701873580, Int.ofNat 42430115233, Int.negSucc 118591296149,
    Int.ofNat 50638214109, Int.ofNat 27256076463, Int.negSucc 46155451125, Int.ofNat 23869732142, Int.ofNat 922216401, Int.negSucc 9523073356, Int.ofNat 7637299327, Int.negSucc 3534208637,
    Int.ofNat 593918334, Int.ofNat 344271208, Int.negSucc 435631150, Int.ofNat 274446628, Int.negSucc 121644347, Int.ofNat 49829352, Int.negSucc 15154286, Int.ofNat 4889102,
    Int.negSucc 1118546, Int.ofNat 301775, Int.negSucc 52587, Int.ofNat 12138, Int.negSucc 1452, Int.ofNat 282, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1133415916227037579, Int.ofNat 2937274634909316327, Int.negSucc 5237218048541646039, Int.ofNat 9644912690130498286, Int.negSucc 15782889012267482999, Int.ofNat 21576830498919521087, Int.negSucc 24018967241523731211, Int.ofNat 21458036684683988681,
    Int.negSucc 15149224986254301586, Int.ofNat 8244703020089588712, Int.negSucc 3305215386257622991, Int.ofNat 889411573328367870, Int.negSucc 124741952998628210, Int.negSucc 2475684818280064, Int.ofNat 4368631435293513, Int.negSucc 1981981698462449,
    Int.ofNat 654279674806276, Int.negSucc 1127353385617943, Int.ofNat 1967249874063873, Int.ofNat 103338712206120, Int.negSucc 2576070416642349, Int.ofNat 1445015229961653, Int.ofNat 1368622991702185, Int.negSucc 1573078143316196,
    Int.negSucc 352724609291937, Int.ofNat 1006768578801093, Int.negSucc 19709026622414, Int.negSucc 493882158256608, Int.ofNat 56671922804308, Int.ofNat 207815620895172, Int.negSucc 18130547707399, Int.negSucc 77833175039244,
    Int.negSucc 7214819648379, Int.ofNat 23890268771405, Int.ofNat 12358629999776, Int.negSucc 3480630772359, Int.negSucc 8423676553076, Int.negSucc 2457961102684, Int.ofNat 3600319841338, Int.ofNat 2831804095720,
    Int.negSucc 692155391708, Int.negSucc 1768102055129, Int.negSucc 444502554223, Int.ofNat 813600016762, Int.ofNat 663357919286, Int.negSucc 284647969235, Int.negSucc 572883083769, Int.ofNat 80126997630,
    Int.ofNat 435713631302, Int.negSucc 50783570310, Int.negSucc 314650201245, Int.ofNat 96745407554, Int.ofNat 191141766382, Int.negSucc 141353178125, Int.negSucc 53678470090, Int.ofNat 118177936077,
    Int.negSucc 45311655571, Int.negSucc 32822160987, Int.ofNat 46277990432, Int.negSucc 20731062779, Int.negSucc 1867594812, Int.ofNat 9835983065, Int.negSucc 7555999394, Int.ofNat 3039023031,
    Int.negSucc 531145356, Int.negSucc 412862987, Int.ofNat 435057260, Int.negSucc 251896440, Int.ofNat 119656807, Int.negSucc 42139518, Int.ofNat 14930907, Int.negSucc 3844957,
    Int.ofNat 1115144, Int.negSucc 218689, Int.ofNat 53867, Int.negSucc 7770, Int.ofNat 1630, Int.negSucc 113, Int.ofNat 18, Int.ofNat 6
],
  [
    Int.ofNat 7146952221366351477, Int.negSucc 15009455914250514221, Int.ofNat 17069793888413571165, Int.negSucc 20045567366170897042, Int.ofNat 22837310972619693083, Int.negSucc 23755760532702392503, Int.ofNat 21458036684683988681, Int.negSucc 16153124313900024254,
    Int.ofNat 9735846247363734947, Int.negSucc 4457350824795329221, Int.ofNat 1409759120085506767, Int.negSucc 237902916460007358, Int.negSucc 6756273104759270, Int.ofNat 8739011660076685, Int.negSucc 1514402585260866, Int.ofNat 1406674767341844,
    Int.negSucc 612233162579182, Int.ofNat 1377348613368687, Int.negSucc 1663447195996342, Int.negSucc 885289265541514, Int.ofNat 2697568129315750, Int.negSucc 786087915509077, Int.negSucc 1763217025473021, Int.ofNat 1280402365956866,
    Int.ofNat 687285307445812, Int.negSucc 933584793477352, Int.negSucc 165955849523545, Int.ofNat 488785525281681, Int.ofNat 25985138541101, Int.negSucc 210438732977552, Int.negSucc 14351114588708, Int.ofNat 77330544742817,
    Int.ofNat 17927616687774, Int.negSucc 21910194161143, Int.negSucc 14120547302112, Int.ofNat 1860730519708, Int.ofNat 7299533688244, Int.ofNat 3252096673530, Int.negSucc 2243568329832, Int.negSucc 3035264968486,
    Int.negSucc 151051523838, Int.ofNat 1713834184806, Int.ofNat 828909466404, Int.negSucc 702731073765, Int.negSucc 800158962397, Int.ofNat 190446691869, Int.ofNat 610367764428, Int.negSucc 13366956628,
    Int.negSucc 445252325037, Int.ofNat 5305475107, Int.ofNat 323746492477, Int.negSucc 67781480696, Int.negSucc 206718567046, Int.ofNat 127986375111, Int.ofNat 71266905700, Int.negSucc 117678552747,
    Int.ofNat 34459632280, Int.ofNat 36897091832, Int.negSucc 44904647862, Int.ofNat 18973570930, Int.ofNat 3978920986, Int.negSucc 10082588561, Int.ofNat 6979529001, Int.negSucc 2865174919,
    Int.ofNat 270304020, Int.ofNat 433459141, Int.negSucc 420997828, Int.ofNat 246201811, Int.negSucc 103136383, Int.ofNat 40722752, Int.negSucc 11871895, Int.ofNat 3721573,
    Int.negSucc 816357, Int.ofNat 214547, Int.negSucc 35486, Int.ofNat 7959, Int.negSucc 848, Int.ofNat 157, Int.ofNat 8, Int.negSucc 1
]
]

private def bx_LL_2_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 11072772625797936449, Int.ofNat 22368500754675393796, Int.negSucc 22863608130262985912, Int.ofNat 23102452553278116095, Int.negSucc 22275727053697600057, Int.ofNat 19645846495809534924, Int.negSucc 15149224986254301586, Int.ofNat 9735846247363734947,
    Int.negSucc 4915423183287693433, Int.ofNat 1768857476650966794, Int.negSucc 351601850422897687, Int.negSucc 12007313247255972, Int.ofNat 19132505071420815, Int.ofNat 346860846065230, Int.ofNat 702462988926092, Int.negSucc 1560969301210997,
    Int.ofNat 641449482443020, Int.negSucc 1560206222907362, Int.ofNat 1087335143376572, Int.ofNat 1710028568900049, Int.negSucc 2541349944130996, Int.negSucc 41913154967937, Int.ofNat 2026142626714076, Int.negSucc 827273085471333,
    Int.negSucc 998470864126918, Int.ofNat 767861054849672, Int.ofNat 363236828428094, Int.negSucc 444119679869477, Int.negSucc 118134141760500, Int.ofNat 198079283932804, Int.ofNat 49015617094020, Int.negSucc 70544429267135,
    Int.negSucc 28923731283620, Int.ofNat 17092173379611, Int.ofNat 17252643904657, Int.ofNat 803385425712, Int.negSucc 8153133134277, Int.negSucc 4263412835833, Int.ofNat 2442121644125, Int.ofNat 3207384035257,
    Int.ofNat 138936960117, Int.negSucc 1600791642161, Int.negSucc 847263430652, Int.ofNat 548402830678, Int.ofNat 805454382001, Int.negSucc 65232700618, Int.negSucc 603898204193, Int.negSucc 77093015694,
    Int.ofNat 438436694264, Int.ofNat 59073403620, Int.negSucc 324882375058, Int.ofNat 23936477815, Int.ofNat 217495131587, Int.negSucc 104638115687, Int.negSucc 85523923701, Int.ofNat 113493374006,
    Int.negSucc 25989699998, Int.negSucc 42568651531, Int.ofNat 44114806875, Int.negSucc 14931317323, Int.negSucc 5257480086, Int.ofNat 10180315132, Int.negSucc 6741130112, Int.ofNat 2293553589,
    Int.negSucc 170357256, Int.negSucc 487310879, Int.ofNat 415196634, Int.negSucc 218687036, Int.ofNat 98504551, Int.negSucc 32880801, Int.ofNat 11230789, Int.negSucc 2754975,
    Int.ofNat 774183, Int.negSucc 143811, Int.ofNat 34324, Int.negSucc 4538, Int.ofNat 912, Int.negSucc 35, Int.ofNat 4, Int.ofNat 5
],
  [
    Int.ofNat 10485434864225470287, Int.negSucc 20753958943587418321, Int.ofNat 20005601082824460364, Int.negSucc 18477884495329868095, Int.ofNat 15924098857682530741, Int.negSucc 12353357224793114951, Int.ofNat 8244703020089588712, Int.negSucc 4457350824795329221,
    Int.ofNat 1768857476650966794, Int.negSucc 400620751137733003, Int.negSucc 14932711833071445, Int.ofNat 31722069354042461, Int.ofNat 1479842957454864, Int.negSucc 2602552698381605, Int.negSucc 2604591240847282, Int.ofNat 1374134230550872,
    Int.negSucc 611851623427365, Int.ofNat 1587177159690359, Int.negSucc 210009510748603, Int.negSucc 2413156670807859, Int.ofNat 1996791439768555, Int.ofNat 953909254336664, Int.negSucc 2048802454746983, Int.ofNat 228362890881737,
    Int.ofNat 1218996687552814, Int.negSucc 497838331859747, Int.negSucc 538872998667899, Int.ofNat 346157089670246, Int.ofNat 209470556770324, Int.negSucc 164328454672857, Int.negSucc 85984104775359, Int.ofNat 57217164516329,
    Int.ofNat 39836767349461, Int.negSucc 10715921388227, Int.negSucc 17953203291265, Int.negSucc 3946304232048, Int.ofNat 6173578519012, Int.ofNat 5542962571563, Int.negSucc 670768988549, Int.negSucc 3507713108795,
    Int.negSucc 1112686659322, Int.ofNat 1521404840265, Int.ofNat 1238279842183, Int.negSucc 395248690016, Int.negSucc 911729058996, Int.negSucc 60104879009, Int.ofNat 608305100936, Int.ofNat 164051749491,
    Int.negSucc 422557921818, Int.negSucc 119318046414, Int.ofNat 318124584349, Int.ofNat 17297343875, Int.negSucc 226499273739, Int.ofNat 82247649785, Int.ofNat 103582681951, Int.negSucc 109019029299,
    Int.ofNat 12165057203, Int.ofNat 46736320867, Int.negSucc 41092601764, Int.ofNat 12279023546, Int.ofNat 7327138647, Int.negSucc 10277165613, Int.ofNat 5961882350, Int.negSucc 2030791065,
    Int.negSucc 77304038, Int.ofNat 505527313, Int.negSucc 388437362, Int.ofNat 208387831, Int.negSucc 81276826, Int.ofNat 30604054, Int.negSucc 8428943, Int.ofNat 2543363,
    Int.negSucc 526228, Int.ofNat 133467, Int.negSucc 20429, Int.ofNat 4395, Int.negSucc 374, Int.ofNat 62, Int.ofNat 12, Int.negSucc 2
],
  [
    Int.negSucc 7015724505862102328, Int.ofNat 13681082944037071901, Int.negSucc 12621273113104009892, Int.ofNat 10857945877852327225, Int.negSucc 8495540694989905484, Int.ofNat 5822933988142239273, Int.negSucc 3305215386257622991, Int.ofNat 1409759120085506767,
    Int.negSucc 351601850422897687, Int.negSucc 14932711833071445, Int.ofNat 37506688019700231, Int.ofNat 1421140672265554, Int.negSucc 6610961467897235, Int.negSucc 2480824368143948, Int.ofNat 3258904586096971, Int.negSucc 365325530759047,
    Int.ofNat 761286130083981, Int.negSucc 1347466280900959, Int.negSucc 912831771872536, Int.ofNat 2755355334934493, Int.negSucc 1026170277815960, Int.negSucc 1775739109760311, Int.ofNat 1729328205300697, Int.ofNat 451430926732935,
    Int.negSucc 1270796322654975, Int.ofNat 135027967810215, Int.ofNat 655389089726938, Int.negSucc 194671828056736, Int.negSucc 282218781013640, Int.ofNat 106386457935868, Int.ofNat 115479302850775, Int.negSucc 34015788972832,
    Int.negSucc 48029911694277, Int.ofNat 1331272295776, Int.ofNat 19044601387175, Int.ofNat 7007415034069, Int.negSucc 5780816433374, Int.negSucc 5928254121457, Int.ofNat 298540561935, Int.ofNat 3105403034310,
    Int.ofNat 1270488498656, Int.negSucc 1084725824757, Int.negSucc 1257974901426, Int.ofNat 98400967640, Int.ofNat 874006525161, Int.ofNat 238774131368, Int.negSucc 560041472530, Int.negSucc 274492317923,
    Int.ofNat 385304857532, Int.ofNat 195117129243, Int.negSucc 300291604806, Int.negSucc 72173614788, Int.ofNat 228736530687, Int.negSucc 48586462834, Int.negSucc 117401703549, Int.ofNat 98534126320,
    Int.negSucc 957590150, Int.negSucc 50977755579, Int.ofNat 38767984877, Int.negSucc 7545255226, Int.negSucc 8640908460, Int.ofNat 9978883875, Int.negSucc 5544075742, Int.ofNat 1430812676,
    Int.ofNat 186312515, Int.negSucc 530390877, Int.ofNat 374677614, Int.negSucc 177426665, Int.ofNat 74974346, Int.negSucc 23378904, Int.ofNat 7622986, Int.negSucc 1753222,
    Int.ofNat 472946, Int.negSucc 81453, Int.ofNat 18627, Int.negSucc 2131, Int.ofNat 399, Int.ofNat 9, Int.negSucc 3, Int.ofNat 4
],
  [
    Int.ofNat 3458018683280515658, Int.negSucc 6652199957385470678, Int.ofNat 5889915751900736988, Int.negSucc 4725443101616186735, Int.ofNat 3336569133407310859, Int.negSucc 1972706607328549966, Int.ofNat 889411573328367870, Int.negSucc 237902916460007358,
    Int.negSucc 12007313247255972, Int.ofNat 31722069354042461, Int.ofNat 1421140672265554, Int.negSucc 8384884725591598, Int.negSucc 1771794576219721, Int.ofNat 4989651958537015, Int.negSucc 1093520642715209, Int.negSucc 290944740124454,
    Int.negSucc 1225689592266060, Int.ofNat 602401923245348, Int.ofNat 2069335831382203, Int.negSucc 2472808516041240, Int.negSucc 268755782578846, Int.ofNat 2266051389154121, Int.negSucc 1036452438159144, Int.negSucc 1076039077794641,
    Int.ofNat 1087162121335014, Int.ofNat 272635833093017, Int.negSucc 665680612462880, Int.negSucc 1105084678116, Int.ofNat 316991373196255, Int.negSucc 27191184374782, Int.negSucc 132784853744926, Int.ofNat 4472256598570,
    Int.ofNat 50882723995902, Int.ofNat 9609688636455, Int.negSucc 16283749544708, Int.negSucc 11039280752205, Int.ofNat 2580337086921, Int.ofNat 7186032029755, Int.ofNat 1706509210336, Int.negSucc 3258495689122,
    Int.negSucc 2160218874089, Int.ofNat 904706450001, Int.ofNat 1519976697516, Int.ofNat 100560944074, Int.negSucc 879826067240, Int.negSucc 378782211829, Int.ofNat 496725438047, Int.ofNat 365189266526,
    Int.negSucc 324722620325, Int.negSucc 259235691789, Int.ofNat 264666435542, Int.ofNat 121028350835, Int.negSucc 221963282979, Int.ofNat 16938548985, Int.ofNat 130827235498, Int.negSucc 87847372318,
    Int.negSucc 14533493135, Int.ofNat 53705719995, Int.negSucc 33604239634, Int.ofNat 4243617895, Int.ofNat 10247828497, Int.negSucc 9769488119, Int.ofNat 4583161189, Int.negSucc 1121205627,
    Int.negSucc 383742093, Int.ofNat 534506559, Int.negSucc 334957936, Int.ofNat 163656000, Int.negSucc 58622744, Int.ofNat 20842988, Int.negSucc 5339560, Int.ofNat 1536316,
    Int.negSucc 294037, Int.ofNat 71231, Int.negSucc 9710, Int.ofNat 1965, Int.negSucc 92, Int.ofNat 10, Int.ofNat 12, Int.negSucc 1
],
  [
    Int.negSucc 1263008717401069108, Int.ofNat 2393745182773834287, Int.negSucc 2024110406372948207, Int.ofNat 1495674943376431418, Int.negSucc 925515335698904368, Int.ofNat 439187355968564696, Int.negSucc 124741952998628210, Int.negSucc 6756273104759270,
    Int.ofNat 19132505071420815, Int.ofNat 1479842957454864, Int.negSucc 6610961467897235, Int.negSucc 1771794576219721, Int.ofNat 5649030492553993, Int.negSucc 1906900270563207, Int.negSucc 890135677137039, Int.negSucc 462249427096337,
    Int.ofNat 1375461961150720, Int.ofNat 784608993224387, Int.negSucc 2792127040325452, Int.ofNat 1401723347904411, Int.ofNat 1580202670041488, Int.negSucc 2177865929349991, Int.ofNat 58282971826316, Int.ofNat 1467072672577967,
    Int.negSucc 652653655164798, Int.negSucc 636222835060858, Int.ofNat 539575624516074, Int.ofNat 205676017952541, Int.negSucc 292466891608759, Int.negSucc 64218317800441, Int.ofNat 127089231207671, Int.ofNat 31156577322300,
    Int.negSucc 46263919431254, Int.negSucc 21057552217760, Int.ofNat 12364052467314, Int.ofNat 12936127975438, Int.negSucc 211970861108, Int.negSucc 6188040787468, Int.negSucc 2724875356687, Int.ofNat 2014787420754,
    Int.ofNat 2415369086915, Int.negSucc 97356281156, Int.negSucc 1468584438693, Int.negSucc 515502065204, Int.ofNat 754170736185, Int.ofNat 575264499327, Int.negSucc 382135249445, Int.negSucc 466746118819,
    Int.ofNat 242207471251, Int.ofNat 327428958111, Int.negSucc 216633515428, Int.negSucc 177132965841, Int.ofNat 206717534142, Int.ofNat 24634210811, Int.negSucc 138746983814, Int.ofNat 69461980593,
    Int.ofNat 26847481553, Int.negSucc 54658075078, Int.ofNat 29387241375, Int.ofNat 630554086, Int.negSucc 11209977896, Int.ofNat 8957386492, Int.negSucc 4009703042, Int.ofNat 563575595,
    Int.ofNat 470888047, Int.negSucc 522135097, Int.ofNat 312869187, Int.negSucc 132058201, Int.ofNat 51872241, Int.negSucc 14884483, Int.ofNat 4589080, Int.negSucc 971521,
    Int.ofNat 249113, Int.negSucc 38609, Int.ofNat 8330, Int.negSucc 720, Int.ofNat 116, Int.ofNat 24, Int.negSucc 4, Int.ofNat 3
],
  [
    Int.ofNat 338304538592156521, Int.negSucc 629315616235190575, Int.ofNat 501494315516319779, Int.negSucc 331062818920011378, Int.ofNat 167106371183710693, Int.negSucc 50850488847887186, Int.negSucc 2475684818280064, Int.ofNat 8739011660076685,
    Int.ofNat 346860846065230, Int.negSucc 2602552698381605, Int.negSucc 2480824368143948, Int.ofNat 4989651958537015, Int.negSucc 1906900270563207, Int.negSucc 1046501428870093, Int.ofNat 144751508827822, Int.ofNat 1521533370505754,
    Int.negSucc 290545777025516, Int.negSucc 2339425607208420, Int.ofNat 2480745401168886, Int.ofNat 288662879979984, Int.negSucc 2416509348931488, Int.ofNat 1396382990174023, Int.ofNat 951695890165196, Int.negSucc 1446962535355223,
    Int.ofNat 35514367515601, Int.ofNat 844905887339836, Int.negSucc 277111911072081, Int.negSucc 370901758511376, Int.ofNat 201322372159262, Int.ofNat 146418245756154, Int.negSucc 94634895695829, Int.negSucc 62632188810046,
    Int.ofNat 31302425418379, Int.ofNat 30928951145025, Int.negSucc 4285980064756, Int.negSucc 15351060179093, Int.negSucc 3794385834047, Int.ofNat 6371035977134, Int.ofNat 4296876012932, Int.negSucc 1676882014168,
    Int.negSucc 2793861984662, Int.negSucc 232060435542, Int.ofNat 1400506473502, Int.ofNat 720864713807, Int.negSucc 582344276913, Int.negSucc 681797141331, Int.ofNat 224896581139, Int.ofNat 524595918618,
    Int.negSucc 126178851092, Int.negSucc 371604913017, Int.ofNat 143571573794, Int.ofNat 220640362498, Int.negSucc 175401626828, Int.negSucc 61279832438, Int.ofNat 140788962116, Int.negSucc 51717670783,
    Int.negSucc 41130647922, Int.ofNat 54240406273, Int.negSucc 22165212910, Int.negSucc 4013443651, Int.ofNat 11913194978, Int.negSucc 8353040606, Int.ofNat 2958552628, Int.negSucc 267759705,
    Int.negSucc 587312848, Int.ofNat 505333846, Int.negSucc 264034864, Int.ofNat 116910279, Int.negSucc 37945029, Int.ofNat 12619829, Int.negSucc 2954481, Int.ofNat 802800,
    Int.negSucc 138552, Int.ofNat 31650, Int.negSucc 3566, Int.ofNat 650, Int.ofNat 25, Int.negSucc 8, Int.ofNat 8, Int.negSucc 1
],
  [
    Int.negSucc 64748010234329793, Int.ofNat 117253281089921864, Int.negSucc 85467223824283426, Int.ofNat 46660517935125377, Int.negSucc 14825262964500746, Int.negSucc 1725989636611272, Int.ofNat 4368631435293513, Int.negSucc 1514402585260866,
    Int.ofNat 702462988926092, Int.negSucc 2604591240847282, Int.ofNat 3258904586096971, Int.negSucc 1093520642715209, Int.negSucc 890135677137039, Int.ofNat 144751508827822, Int.ofNat 1494468065140532, Int.negSucc 839507074835897,
    Int.negSucc 1761567208242046, Int.ofNat 2903831658902460, Int.negSucc 894063132911604, Int.negSucc 1949029902164265, Int.ofNat 2300220741667613, Int.negSucc 92786495623471, Int.negSucc 1621875747804601, Int.ofNat 949230942384718,
    Int.ofNat 588775073795025, Int.negSucc 798788499926453, Int.negSucc 68328198409532, Int.ofNat 436033265434299, Int.negSucc 52282603913120, Int.negSucc 196888817183759, Int.ofNat 36500709562318, Int.ofNat 83969002305678,
    Int.negSucc 8254706324505, Int.negSucc 35077227105056, Int.negSucc 5331245980142, Int.ofNat 13118720118273, Int.ofNat 7632119417529, Int.negSucc 3345165003394, Int.negSucc 5478110458975, Int.negSucc 348791911777,
    Int.ofNat 2884936099969, Int.ofNat 1232565425091, Int.negSucc 1173631416275, Int.negSucc 1114968571144, Int.ofNat 339747915349, Int.ofNat 808467413875, Int.negSucc 41198080328, Int.negSucc 563852089436,
    Int.negSucc 513587316, Int.ofNat 398995397367, Int.negSucc 62649743794, Int.negSucc 258439860118, Int.ofNat 136237485408, Int.ofNat 102190393006, Int.negSucc 136444981934, Int.ofNat 26462800038,
    Int.ofNat 51444892299, Int.negSucc 50332624988, Int.ofNat 16330343978, Int.ofNat 8139355824, Int.negSucc 12150223903, Int.ofNat 7049020089, Int.negSucc 2314402208, Int.negSucc 168110931,
    Int.ofNat 627922675, Int.negSucc 457479500, Int.ofNat 236361515, Int.negSucc 88190024, Int.ofNat 31934361, Int.negSucc 8292061, Int.ofNat 2394489, Int.negSucc 455929,
    Int.ofNat 109878, Int.negSucc 14570, Int.ofNat 2884, Int.negSucc 98, Int.ofNat 3, Int.ofNat 22, Int.negSucc 3, Int.ofNat 1
],
  [
    Int.ofNat 7590768770981284, Int.negSucc 12912463213924323, Int.ofNat 7344973432744371, Int.negSucc 1400334907692204, Int.negSucc 2246405317367583, Int.ofNat 2892415471536739, Int.negSucc 1981981698462449, Int.ofNat 1406674767341844,
    Int.negSucc 1560969301210997, Int.ofNat 1374134230550872, Int.negSucc 365325530759047, Int.negSucc 290944740124454, Int.negSucc 462249427096337, Int.ofNat 1521533370505754, Int.negSucc 839507074835897, Int.negSucc 1517432884651319,
    Int.ofNat 2984875614995546, Int.negSucc 1625010486348056, Int.negSucc 1293702479660789, Int.ofNat 2642345734933092, Int.negSucc 1117138964352932, Int.negSucc 1218348002807453, Int.ofNat 1614797896170408, Int.negSucc 101348991772840,
    Int.negSucc 984163640499248, Int.ofNat 476928054905284, Int.ofNat 387792116429862, Int.negSucc 362581820624347, Int.negSucc 115138669149766, Int.ofNat 189279155709814, Int.ofNat 36432086732574, Int.negSucc 82844312113773,
    Int.negSucc 20780299948816, Int.ofNat 32169207048695, Int.ofNat 15559409968379, Int.negSucc 10165714020024, Int.negSucc 10197007825807, Int.ofNat 1410408456295, Int.ofNat 5400802941423, Int.ofNat 1325237263401,
    Int.negSucc 2240386916758, Int.negSucc 1617912758162, Int.ofNat 617995141424, Int.ofNat 1213592868290, Int.ofNat 29658081956, Int.negSucc 800313673320, Int.negSucc 192765876390, Int.ofNat 536714703771,
    Int.ofNat 154651665892, Int.negSucc 389358100582, Int.negSucc 40510298301, Int.ofNat 275236856789, Int.negSucc 78308866372, Int.negSucc 133309163434, Int.ofNat 121155882458, Int.negSucc 3891157341,
    Int.negSucc 60329504179, Int.ofNat 45615780370, Int.negSucc 8051286507, Int.negSucc 10771544504, Int.ofNat 11658783307, Int.negSucc 6095638906, Int.ofNat 1328877882, Int.ofNat 386090268,
    Int.negSucc 650612223, Int.ofNat 420997596, Int.negSucc 185700732, Int.ofNat 74194157, Int.negSucc 21495448, Int.ofNat 6626232, Int.negSucc 1387254, Int.ofNat 352313,
    Int.negSucc 52732, Int.ofNat 11131, Int.negSucc 828, Int.ofNat 113, Int.ofNat 47, Int.negSucc 9, Int.ofNat 5, Int.negSucc 0
]
]

private def bx_LL_2_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 14627852787075, Int.negSucc 295180548351094, Int.ofNat 873738472457471, Int.negSucc 1296375815434396, Int.ofNat 1272550957607792, Int.negSucc 932718779895872, Int.ofNat 654279674806276, Int.negSucc 612233162579182,
    Int.ofNat 641449482443020, Int.negSucc 611851623427365, Int.ofNat 761286130083981, Int.negSucc 1225689592266060, Int.ofNat 1375461961150720, Int.negSucc 290545777025516, Int.negSucc 1761567208242046, Int.ofNat 2984875614995546,
    Int.negSucc 1862421209832737, Int.negSucc 871384306970777, Int.ofNat 2662067051489352, Int.negSucc 1809637653237010, Int.negSucc 595299561637796, Int.ofNat 1858596976178914, Int.negSucc 860285513008275, Int.negSucc 745743972834623,
    Int.ofNat 950198227968854, Int.ofNat 24384954231013, Int.negSucc 552660818907396, Int.ofNat 156627273445616, Int.ofNat 243357204837324, Int.negSucc 118490150348065, Int.negSucc 99561024349475, Int.ofNat 56285589395327,
    Int.ofNat 45657880782901, Int.negSucc 18559177142694, Int.negSucc 24008417039872, Int.ofNat 2080255349335, Int.ofNat 12455503782662, Int.ofNat 2978271794131, Int.negSucc 5511730666696, Int.negSucc 3287711088001,
    Int.ofNat 1781254841882, Int.ofNat 2278314958572, Int.negSucc 162379406828, Int.negSucc 1320202429097, Int.negSucc 346811132927, Int.ofNat 734326094426, Int.ofNat 394789433940, Int.negSucc 452974150410,
    Int.negSucc 289911338677, Int.ofNat 339251938940, Int.ofNat 136728743416, Int.negSucc 269557086021, Int.ofNat 18387671881, Int.ofNat 158642680410, Int.negSucc 100495535797, Int.negSucc 23033214498,
    Int.ofNat 64705679186, Int.negSucc 36575199285, Int.ofNat 1747415131, Int.ofNat 13150390523, Int.negSucc 10981247504, Int.ofNat 4508879411, Int.negSucc 746241924, Int.negSucc 639418099,
    Int.ofNat 636104080, Int.negSucc 350192233, Int.ofNat 157542552, Int.negSucc 51427647, Int.ofNat 17029671, Int.negSucc 3920715, Int.ofNat 1050078, Int.negSucc 173987,
    Int.ofNat 38798, Int.negSucc 3905, Int.ofNat 651, Int.ofNat 76, Int.negSucc 20, Int.ofNat 13, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 284785344061660, Int.ofNat 599261056208782, Int.negSucc 664588703922042, Int.ofNat 726665013109510, Int.negSucc 791777175213485, Int.ofNat 913947366571888, Int.negSucc 1127353385617943, Int.ofNat 1377348613368687,
    Int.negSucc 1560206222907362, Int.ofNat 1587177159690359, Int.negSucc 1347466280900959, Int.ofNat 602401923245348, Int.ofNat 784608993224387, Int.negSucc 2339425607208420, Int.ofNat 2903831658902460, Int.negSucc 1625010486348056,
    Int.negSucc 871384306970777, Int.ofNat 2633331406660969, Int.negSucc 2127705454119663, Int.negSucc 100699834016086, Int.ofNat 1817448739179807, Int.negSucc 1420242060994485, Int.negSucc 279268248566709, Int.ofNat 1158117958472118,
    Int.negSucc 470744355788824, Int.negSucc 484901735095516, Int.ofNat 469172005177310, Int.ofNat 109132563816968, Int.negSucc 272348625603299, Int.ofNat 82891330890, Int.ofNat 129645814595717, Int.negSucc 7892619142223,
    Int.negSucc 58202683217827, Int.negSucc 1608391895679, Int.ofNat 25272084082275, Int.ofNat 6503506927419, Int.negSucc 9797889405898, Int.negSucc 6359206440724, Int.ofNat 2762494359472, Int.ofNat 4317231318203,
    Int.negSucc 13976498128, Int.negSucc 2376404172293, Int.negSucc 752868625307, Int.ofNat 1144967109741, Int.ofNat 776759363238, Int.negSucc 536633471767, Int.negSucc 605739874594, Int.ofNat 303625079050,
    Int.ofNat 418727029009, Int.negSucc 250047053367, Int.negSucc 235329186289, Int.ofNat 238110246112, Int.ofNat 53444907914, Int.negSucc 169198433677, Int.ofNat 67325987670, Int.ofNat 44167377926,
    Int.negSucc 64198642689, Int.ofNat 27943285196, Int.ofNat 5666117577, Int.negSucc 14223385219, Int.ofNat 9354380344, Int.negSucc 3411047278, Int.ofNat 284976, Int.ofNat 737162270,
    Int.negSucc 578305756, Int.ofNat 303197835, Int.negSucc 113272954, Int.ofNat 40638842, Int.negSucc 10317346, Int.ofNat 2920819, Int.negSucc 530860, Int.ofNat 124420,
    Int.negSucc 14936, Int.ofNat 2770, Int.ofNat 32, Int.negSucc 30, Int.ofNat 34, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0
],
  [
    Int.ofNat 946366466804937, Int.negSucc 1910486816929375, Int.ofNat 1956672106113658, Int.negSucc 2017110486085906, Int.ofNat 2068500959822898, Int.negSucc 2073677895271030, Int.ofNat 1967249874063873, Int.negSucc 1663447195996342,
    Int.ofNat 1087335143376572, Int.negSucc 210009510748603, Int.negSucc 912831771872536, Int.ofNat 2069335831382203, Int.negSucc 2792127040325452, Int.ofNat 2480745401168886, Int.negSucc 894063132911604, Int.negSucc 1293702479660789,
    Int.ofNat 2662067051489352, Int.negSucc 2127705454119663, Int.ofNat 79926435294355, Int.ofNat 1720237151294094, Int.negSucc 1716910454569435, Int.ofNat 161254652765067, Int.ofNat 1132083592943191, Int.negSucc 887269791216186,
    Int.negSucc 213607388308220, Int.ofNat 663528079687984, Int.negSucc 164253777310772, Int.negSucc 310256086675508, Int.ofNat 177148475113634, Int.ofNat 117161762872047, Int.negSucc 104080480284240, Int.negSucc 46728102954035,
    Int.ofNat 48996376507627, Int.ofNat 24442975708874, Int.negSucc 19952467628322, Int.negSucc 14953731773491, Int.ofNat 6381444692149, Int.ofNat 8749258929572, Int.negSucc 735429564018, Int.negSucc 4497967615673,
    Int.negSucc 1063540241578, Int.ofNat 1971945052181, Int.ofNat 1262937540662, Int.negSucc 715465782463, Int.negSucc 996520448510, Int.ofNat 212048604578, Int.ofNat 705319767938, Int.negSucc 82422291659,
    Int.negSucc 486003552242, Int.ofNat 112334476489, Int.ofNat 302702225240, Int.negSucc 173299054619, Int.negSucc 114770934972, Int.ofNat 163095102219, Int.negSucc 33324817329, Int.negSucc 63686282064,
    Int.ofNat 59780508179, Int.negSucc 15738340960, Int.negSucc 10611781369, Int.ofNat 14213110303, Int.negSucc 7917751754, Int.ofNat 1902000374, Int.ofNat 391170371, Int.negSucc 795545757,
    Int.ofNat 520832277, Int.negSucc 228568269, Int.ofNat 89913720, Int.negSucc 25304582, Int.ofNat 7600166, Int.negSucc 1509551, Int.ofNat 370952, Int.negSucc 50456,
    Int.ofNat 10076, Int.negSucc 419, Int.ofNat 7, Int.ofNat 77, Int.negSucc 15, Int.ofNat 6, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 894805463034483, Int.ofNat 1750166161276881, Int.negSucc 1624201726330818, Int.ofNat 1397638135364951, Int.negSucc 1046330516546542, Int.ofNat 549443457839398, Int.ofNat 103338712206120, Int.negSucc 885289265541514,
    Int.ofNat 1710028568900049, Int.negSucc 2413156670807859, Int.ofNat 2755355334934493, Int.negSucc 2472808516041240, Int.ofNat 1401723347904411, Int.ofNat 288662879979984, Int.negSucc 1949029902164265, Int.ofNat 2642345734933092,
    Int.negSucc 1809637653237010, Int.negSucc 100699834016086, Int.ofNat 1720237151294094, Int.negSucc 1802966361255467, Int.ofNat 414364490503682, Int.ofNat 1021752836873480, Int.negSucc 1137151884551371, Int.ofNat 104968494884057,
    Int.ofNat 692354047389303, Int.negSucc 449367135177353, Int.negSucc 204986263843569, Int.ofNat 336734065433238, Int.ofNat 2419991962986, Int.negSucc 174473012019514, Int.ofNat 31311895100067, Int.ofNat 80990717059506,
    Int.negSucc 18168951469940, Int.negSucc 39216852333470, Int.ofNat 4415003650435, Int.ofNat 20046661835091, Int.ofNat 2053605945633, Int.negSucc 9821469592374, Int.negSucc 3512507688275, Int.ofNat 4165795620867,
    Int.ofNat 2897484202406, Int.negSucc 1355023682529, Int.negSucc 1904616125869, Int.ofNat 199147486367, Int.ofNat 1156197067028, Int.ofNat 144102614812, Int.negSucc 720967616601, Int.negSucc 152626405273,
    Int.ofNat 491760817065, Int.ofNat 39681599584, Int.negSucc 338157257489, Int.ofNat 90766777801, Int.ofNat 169889039128, Int.negSucc 141537488063, Int.negSucc 8267807090, Int.ofNat 74638211729,
    Int.negSucc 48786804477, Int.ofNat 5714141128, Int.ofNat 14961395556, Int.negSucc 13401477879, Int.ofNat 5661047365, Int.negSucc 959234192, Int.negSucc 782873578, Int.ofNat 774208529,
    Int.negSucc 418843338, Int.ofNat 183866542, Int.negSucc 57837403, Int.ofNat 18524753, Int.negSucc 4018662, Int.ofNat 1034937, Int.negSucc 155664, Int.ofNat 32930,
    Int.negSucc 2427, Int.ofNat 287, Int.ofNat 153, Int.negSucc 35, Int.ofNat 17, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 589431826082678, Int.ofNat 1232287978095452, Int.negSucc 1392344140049682, Int.ofNat 1642740509214509, Int.negSucc 1960423758423478, Int.ofNat 2295065173989090, Int.negSucc 2576070416642349, Int.ofNat 2697568129315750,
    Int.negSucc 2541349944130996, Int.ofNat 1996791439768555, Int.negSucc 1026170277815960, Int.negSucc 268755782578846, Int.ofNat 1580202670041488, Int.negSucc 2416509348931488, Int.ofNat 2300220741667613, Int.negSucc 1117138964352932,
    Int.negSucc 595299561637796, Int.ofNat 1817448739179807, Int.negSucc 1716910454569435, Int.ofNat 414364490503682, Int.ofNat 966572783653065, Int.negSucc 1242498257999029, Int.ofNat 340315297588688, Int.ofNat 624061196039154,
    Int.negSucc 652456428773503, Int.negSucc 18450556848998, Int.ofNat 410204792366199, Int.negSucc 164303536293116, Int.negSucc 169742041729305, Int.ofNat 136090940789445, Int.ofNat 57713214799139, Int.negSucc 77055073432427,
    Int.negSucc 22376867819452, Int.ofNat 37445858959999, Int.ofNat 13165378524697, Int.negSucc 16235633384669, Int.negSucc 9382291339012, Int.ofNat 5890984360808, Int.ofNat 6258203042602, Int.negSucc 1375151053546,
    Int.negSucc 3685929410692, Int.negSucc 253418514580, Int.ofNat 1966014974210, Int.ofNat 636986558584, Int.negSucc 1020289824863, Int.negSucc 580532039620, Int.ofNat 582757781381, Int.ofNat 407829628332,
    Int.negSucc 409881633652, Int.negSucc 209470491194, Int.ofNat 322114592962, Int.ofNat 15973095100, Int.negSucc 199651339807, Int.ofNat 99227553574, Int.ofNat 42737002967, Int.negSucc 77683753889,
    Int.ofNat 36395555654, Int.ofNat 5511059050, Int.negSucc 16873794493, Int.ofNat 11218082920, Int.negSucc 3977707920, Int.negSucc 105122542, Int.ofNat 922386689, Int.negSucc 685758859,
    Int.ofNat 345574500, Int.negSucc 123043457, Int.ofNat 42315326, Int.negSucc 10042551, Int.ofNat 2713306, Int.negSucc 445827, Int.ofNat 98979, Int.negSucc 9449,
    Int.ofNat 1462, Int.ofNat 252, Int.negSucc 75, Int.ofNat 42, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1265383246031843, Int.negSucc 2519443596409620, Int.ofNat 2480323584859749, Int.negSucc 2389559320460357, Int.ofNat 2215292807326365, Int.negSucc 1913143175036087, Int.ofNat 1445015229961653, Int.negSucc 786087915509077,
    Int.negSucc 41913154967937, Int.ofNat 953909254336664, Int.negSucc 1775739109760311, Int.ofNat 2266051389154121, Int.negSucc 2177865929349991, Int.ofNat 1396382990174023, Int.negSucc 92786495623471, Int.negSucc 1218348002807453,
    Int.ofNat 1858596976178914, Int.negSucc 1420242060994485, Int.ofNat 161254652765067, Int.ofNat 1021752836873480, Int.negSucc 1242498257999029, Int.ofNat 425317135859789, Int.ofNat 559720346392432, Int.negSucc 758311267170023,
    Int.ofNat 156927586649175, Int.ofNat 400761841734409, Int.negSucc 317180863415967, Int.negSucc 92856182044912, Int.ofNat 216987475593388, Int.negSucc 17607317861966, Int.negSucc 110785447714514, Int.ofNat 29319696015253,
    Int.ofNat 53394131275326, Int.negSucc 17676096973380, Int.negSucc 27162344787605, Int.ofNat 7162279055828, Int.ofNat 14346171359787, Int.negSucc 1367148305014, Int.negSucc 7336789485304, Int.negSucc 933759483386,
    Int.ofNat 3458350471889, Int.ofNat 1402022358887, Int.negSucc 1480613710076, Int.negSucc 1189831489946, Int.ofNat 602779522389, Int.ofNat 856568217587, Int.negSucc 291245152273, Int.negSucc 575026156351,
    Int.ofNat 234552433928, Int.ofNat 338455569631, Int.negSucc 247979822971, Int.negSucc 113847313480, Int.ofNat 201909984695, Int.negSucc 50070188902, Int.negSucc 73790513558, Int.ofNat 72332230888,
    Int.negSucc 19074371284, Int.negSucc 12976858922, Int.ofNat 16929334821, Int.negSucc 9029923108, Int.ofNat 1886645544, Int.ofNat 647354204, Int.negSucc 970175616, Int.ofNat 591093548,
    Int.negSucc 242994775, Int.ofNat 90556027, Int.negSucc 23594704, Int.ofNat 6703254, Int.negSucc 1196096, Int.ofNat 277162, Int.negSucc 30985, Int.ofNat 5460,
    Int.ofNat 267, Int.negSucc 133, Int.ofNat 96, Int.negSucc 17, Int.ofNat 7, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 110958811132618, Int.ofNat 172986926812747, Int.negSucc 28559242582421, Int.negSucc 212474933519182, Int.ofNat 540761005053937, Int.negSucc 940100650942698, Int.ofNat 1368622991702185, Int.negSucc 1763217025473021,
    Int.ofNat 2026142626714076, Int.negSucc 2048802454746983, Int.ofNat 1729328205300697, Int.negSucc 1036452438159144, Int.ofNat 58282971826316, Int.ofNat 951695890165196, Int.negSucc 1621875747804601, Int.ofNat 1614797896170408,
    Int.negSucc 860285513008275, Int.negSucc 279268248566709, Int.ofNat 1132083592943191, Int.negSucc 1137151884551371, Int.ofNat 340315297588688, Int.ofNat 559720346392432, Int.negSucc 789511814394314, Int.ofNat 256293893664877,
    Int.ofNat 361732541517874, Int.negSucc 416701654903719, Int.ofNat 11513311621362, Int.ofNat 251160727380826, Int.negSucc 113305393592095, Int.negSucc 101261865743863, Int.ofNat 90562124513193, Int.ofNat 34163351044561,
    Int.negSucc 53217856968243, Int.negSucc 13817353080047, Int.ofNat 28506728425090, Int.ofNat 8669476303766, Int.negSucc 14357790632837, Int.negSucc 6415560983703, Int.ofNat 6497707391397, Int.ofNat 4437616615711,
    Int.negSucc 2459643943498, Int.negSucc 2783131876075, Int.ofNat 670088049794, Int.ofNat 1654457672114, Int.negSucc 43599055358, Int.negSucc 997743554463, Int.negSucc 70796171938, Int.ofNat 642760464721,
    Int.negSucc 10233378534, Int.negSucc 416270029865, Int.ofNat 132147382055, Int.ofNat 201221839433, Int.negSucc 173895193343, Int.negSucc 10012266488, Int.ofNat 90337943997, Int.negSucc 56792135929,
    Int.ofNat 4404646974, Int.ofNat 18775582353, Int.negSucc 15444731525, Int.ofNat 5863905381, Int.negSucc 590660860, Int.negSucc 1088618351, Int.ofNat 903330660, Int.negSucc 443365245,
    Int.ofNat 181335626, Int.negSucc 52160358, Int.ofNat 15634898, Int.negSucc 3022092, Int.ofNat 728777, Int.negSucc 91228, Int.ofNat 17468, Int.negSucc 205,
    Int.negSucc 169, Int.ofNat 203, Int.negSucc 42, Int.ofNat 17, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 862232655546032, Int.ofNat 1734440756612314, Int.negSucc 1759756878791471, Int.ofNat 1785455828872940, Int.negSucc 1786648638502976, Int.ofNat 1729449566216203, Int.negSucc 1573078143316196, Int.ofNat 1280402365956866,
    Int.negSucc 827273085471333, Int.ofNat 228362890881737, Int.ofNat 451430926732935, Int.negSucc 1076039077794641, Int.ofNat 1467072672577967, Int.negSucc 1446962535355223, Int.ofNat 949230942384718, Int.negSucc 101348991772840,
    Int.negSucc 745743972834623, Int.ofNat 1158117958472118, Int.negSucc 887269791216186, Int.ofNat 104968494884057, Int.ofNat 624061196039154, Int.negSucc 758311267170023, Int.ofNat 256293893664877, Int.ofNat 342878986311200,
    Int.negSucc 459984999538704, Int.ofNat 92568919425478, Int.ofNat 247933460055571, Int.negSucc 194560312218841, Int.negSucc 59915990433154, Int.ofNat 137050799321356, Int.negSucc 11473622069669, Int.negSucc 72717710197378,
    Int.ofNat 20407397189657, Int.ofNat 36806959955509, Int.negSucc 12612043421608, Int.negSucc 19781132923440, Int.ofNat 5127537461889, Int.ofNat 11033418087773, Int.negSucc 1053370875116, Int.negSucc 5986624338968,
    Int.negSucc 513061198593, Int.ofNat 3081390745532, Int.ofNat 843837958022, Int.negSucc 1554973729792, Int.negSucc 723321090899, Int.ofNat 843271849481, Int.ofNat 493343726466, Int.negSucc 546677614758,
    Int.negSucc 250836542757, Int.ofNat 402381625406, Int.ofNat 23716599520, Int.negSucc 245865679339, Int.ofNat 112541709112, Int.ofNat 59611490748, Int.negSucc 92848978886, Int.ofNat 37958912079,
    Int.ofNat 10612946612, Int.negSucc 20638022554, Int.ofNat 12031802176, Int.negSucc 3491117097, Int.negSucc 662613157, Int.ofNat 1186170818, Int.negSucc 741214836, Int.ofNat 338968298,
    Int.negSucc 108518095, Int.ofNat 34472704, Int.negSucc 7215282, Int.ofNat 1808707, Int.negSucc 247875, Int.ofNat 50367, Int.negSucc 2377, Int.negSucc 4,
    Int.ofNat 392, Int.negSucc 95, Int.ofNat 41, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def bx_LL_2_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 332864169262790, Int.negSucc 638719130273592, Int.ofNat 558114088414786, Int.negSucc 418645091307386, Int.ofNat 218724994777695, Int.ofNat 42323626916490, Int.negSucc 352724609291937, Int.ofNat 687285307445812,
    Int.negSucc 998470864126918, Int.ofNat 1218996687552814, Int.negSucc 1270796322654975, Int.ofNat 1087162121335014, Int.negSucc 652653655164798, Int.ofNat 35514367515601, Int.ofNat 588775073795025, Int.negSucc 984163640499248,
    Int.ofNat 950198227968854, Int.negSucc 470744355788824, Int.negSucc 213607388308220, Int.ofNat 692354047389303, Int.negSucc 652456428773503, Int.ofNat 156927586649175, Int.ofNat 361732541517874, Int.negSucc 459984999538704,
    Int.ofNat 121852060752390, Int.ofNat 234583327923014, Int.negSucc 242485624063997, Int.negSucc 11081397109569, Int.ofNat 159089448030209, Int.negSucc 62842056352134, Int.negSucc 70260399451170, Int.ofNat 57817010495029,
    Int.ofNat 25502999704144, Int.negSucc 36830902596990, Int.negSucc 9773452051845, Int.ofNat 20326915170064, Int.ofNat 5329283624327, Int.negSucc 10257747247248, Int.negSucc 3803897235315, Int.ofNat 4756260783917,
    Int.ofNat 2754464730089, Int.negSucc 2021944544315, Int.negSucc 1868873448597, Int.ofNat 816209808737, Int.ofNat 1210029315625, Int.negSucc 375892647809, Int.negSucc 765770904058, Int.ofNat 278587141484,
    Int.ofNat 444524174044, Int.negSucc 287398146755, Int.negSucc 166046378127, Int.ofNat 241280222190, Int.negSucc 38780291189, Int.negSucc 99144074488, Int.ofNat 81115549379, Int.negSucc 13526239811,
    Int.negSucc 19661951178, Int.ofNat 19348103019, Int.negSucc 8645096603, Int.ofNat 915234996, Int.ofNat 1202299507, Int.negSucc 1118255050, Int.ofNat 589045854, Int.negSucc 212380721,
    Int.ofNat 71907522, Int.negSucc 16314747, Int.ofNat 4251990, Int.negSucc 630295, Int.ofNat 134044, Int.negSucc 9395, Int.ofNat 917, Int.ofNat 691,
    Int.negSucc 198, Int.ofNat 92, Int.negSucc 14, Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 417901442811651, Int.negSucc 848301246046754, Int.ofNat 881131588802998, Int.negSucc 929656920223784, Int.ofNat 979163670840283, Int.negSucc 1013508533318037, Int.ofNat 1006768578801093, Int.negSucc 933584793477352,
    Int.ofNat 767861054849672, Int.negSucc 497838331859747, Int.ofNat 135027967810215, Int.ofNat 272635833093017, Int.negSucc 636222835060858, Int.ofNat 844905887339836, Int.negSucc 798788499926453, Int.ofNat 476928054905284,
    Int.ofNat 24384954231013, Int.negSucc 484901735095516, Int.ofNat 663528079687984, Int.negSucc 449367135177353, Int.negSucc 18450556848998, Int.ofNat 400761841734409, Int.negSucc 416701654903719, Int.ofNat 92568919425478,
    Int.ofNat 234583327923014, Int.negSucc 257195257998254, Int.ofNat 21166021563955, Int.ofNat 162395307420453, Int.negSucc 104282269783924, Int.negSucc 52755971008061, Int.ofNat 85053631408061, Int.ofNat 1421695600284,
    Int.negSucc 50578537629357, Int.ofNat 11151358678425, Int.ofNat 27734651472783, Int.negSucc 9424971316921, Int.negSucc 15262237482986, Int.ofNat 5109192665302, Int.ofNat 8429160512987, Int.negSucc 1950709283335,
    Int.negSucc 4579984395532, Int.ofNat 375046445812, Int.ofNat 2465640445481, Int.ofNat 163483626983, Int.negSucc 1373558794470, Int.negSucc 210488267683, Int.ofNat 834811442620, Int.ofNat 71345403847,
    Int.negSucc 533829186877, Int.ofNat 103326661077, Int.ofNat 277482216615, Int.negSucc 185975756074, Int.negSucc 44577197046, Int.ofNat 113903946854, Int.negSucc 54796607919, Int.negSucc 6016724527,
    Int.ofNat 24701950682, Int.negSucc 15999346944, Int.ofNat 4404408512, Int.ofNat 514603353, Int.negSucc 1476009176, Int.ofNat 944890692, Int.negSucc 390553806, Int.ofNat 141963219,
    Int.negSucc 34993355, Int.ofNat 9492200, Int.negSucc 1511845, Int.ofNat 333622, Int.negSucc 28734, Int.ofNat 4062, Int.ofNat 1080, Int.negSucc 381,
    Int.ofNat 193, Int.negSucc 34, Int.ofNat 13, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 252442289711446, Int.ofNat 494498449218786, Int.negSucc 458831838798084, Int.ofNat 398288925669985, Int.negSucc 305347587061389, Int.ofNat 180348166720539, Int.negSucc 19709026622414, Int.negSucc 165955849523545,
    Int.ofNat 363236828428094, Int.negSucc 538872998667899, Int.ofNat 655389089726938, Int.negSucc 665680612462880, Int.ofNat 539575624516074, Int.negSucc 277111911072081, Int.negSucc 68328198409532, Int.ofNat 387792116429862,
    Int.negSucc 552660818907396, Int.ofNat 469172005177310, Int.negSucc 164253777310772, Int.negSucc 204986263843569, Int.ofNat 410204792366199, Int.negSucc 317180863415967, Int.ofNat 11513311621362, Int.ofNat 247933460055571,
    Int.negSucc 242485624063997, Int.ofNat 21166021563955, Int.ofNat 160966842684760, Int.negSucc 127237222431680, Int.negSucc 33009907709535, Int.ofNat 100378548123716, Int.negSucc 25112343944214, Int.negSucc 51563770986760,
    Int.ofNat 33104298983941, Int.ofNat 22497270965237, Int.negSucc 24903106460189, Int.negSucc 10385148369770, Int.ofNat 15422453056427, Int.ofNat 5749954101382, Int.negSucc 8448569569945, Int.negSucc 3582934670262,
    Int.ofNat 4208062060806, Int.ofNat 2274168163620, Int.negSucc 1994803697901, Int.negSucc 1415882772629, Int.ofNat 997545284564, Int.ofNat 850979706129, Int.negSucc 612600430400, Int.negSucc 449413193354,
    Int.ofNat 461181078851, Int.ofNat 126536242780, Int.negSucc 310697586703, Int.ofNat 83407960591, Int.ofNat 105392642910, Int.negSucc 103964551315, Int.ofNat 25596720035, Int.ofNat 22609468643,
    Int.negSucc 24118479042, Int.ofNat 10445672243, Int.negSucc 1527014578, Int.negSucc 1576467413, Int.ofNat 1381585898, Int.negSucc 673396292, Int.ofNat 265284776, Int.negSucc 71285304,
    Int.ofNat 20161030, Int.negSucc 3437243, Int.ofNat 782832, Int.negSucc 76896, Int.ofNat 12883, Int.ofNat 1406, Int.negSucc 669, Int.ofNat 379,
    Int.negSucc 77, Int.ofNat 30, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 171018445067039, Int.ofNat 349070010198265, Int.negSucc 369592217331412, Int.ofNat 400539928160908, Int.negSucc 437451262331112, Int.ofNat 471811980964632, Int.negSucc 493882158256608, Int.ofNat 488785525281681,
    Int.negSucc 444119679869477, Int.ofNat 346157089670246, Int.negSucc 194671828056736, Int.negSucc 1105084678116, Int.ofNat 205676017952541, Int.negSucc 370901758511376, Int.ofNat 436033265434299, Int.negSucc 362581820624347,
    Int.ofNat 156627273445616, Int.ofNat 109132563816968, Int.negSucc 310256086675508, Int.ofNat 336734065433238, Int.negSucc 164303536293116, Int.negSucc 92856182044912, Int.ofNat 251160727380826, Int.negSucc 194560312218841,
    Int.negSucc 11081397109569, Int.ofNat 162395307420453, Int.negSucc 127237222431680, Int.negSucc 24397118885165, Int.ofNat 107075231446086, Int.negSucc 45675396597773, Int.negSucc 46629711821017, Int.ofNat 50248557410997,
    Int.ofNat 9596058956640, Int.negSucc 34551445610890, Int.ofNat 2589271981306, Int.ofNat 20531158609707, Int.negSucc 3609107920486, Int.negSucc 11665039450527, Int.ofNat 2043499774493, Int.ofNat 6487045137166,
    Int.negSucc 772867553509, Int.negSucc 3558478181660, Int.ofNat 181323199231, Int.ofNat 1972810918706, Int.negSucc 34049147930, Int.negSucc 1140794680774, Int.ofNat 99806760302, Int.ofNat 665352196200,
    Int.negSucc 221856575636, Int.negSucc 306241610441, Int.ofNat 255055509876, Int.ofNat 26148674709, Int.negSucc 138263453000, Int.ofNat 74758777142, Int.ofNat 6146438727, Int.negSucc 29518455000,
    Int.ofNat 19054473782, Int.negSucc 5694468416, Int.negSucc 984826506, Int.ofNat 1796359496, Int.negSucc 1084678356, Int.ofNat 469090214, Int.negSucc 138055649, Int.ofNat 40801038,
    Int.negSucc 7430080, Int.ofNat 1740921, Int.negSucc 188072, Int.ofNat 34836, Int.ofNat 1204, Int.negSucc 1044, Int.ofNat 699, Int.negSucc 165,
    Int.ofNat 67, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 126735953032292, Int.negSucc 249495385109203, Int.ofNat 236012053697589, Int.negSucc 212442479327313, Int.ofNat 175738769363748, Int.negSucc 124378671277137, Int.ofNat 56671922804308, Int.ofNat 25985138541101,
    Int.negSucc 118134141760500, Int.ofNat 209470556770324, Int.negSucc 282218781013640, Int.ofNat 316991373196255, Int.negSucc 292466891608759, Int.ofNat 201322372159262, Int.negSucc 52282603913120, Int.negSucc 115138669149766,
    Int.ofNat 243357204837324, Int.negSucc 272348625603299, Int.ofNat 177148475113634, Int.ofNat 2419991962986, Int.negSucc 169742041729305, Int.ofNat 216987475593388, Int.negSucc 113305393592095, Int.negSucc 59915990433154,
    Int.ofNat 159089448030209, Int.negSucc 104282269783924, Int.negSucc 33009907709535, Int.ofNat 107075231446086, Int.negSucc 53528246932408, Int.negSucc 42726054228415, Int.ofNat 61219214663678, Int.negSucc 2592938373961,
    Int.negSucc 38445703565775, Int.ofNat 16764445258146, Int.ofNat 18838961597344, Int.negSucc 15166755722582, Int.negSucc 8724695488748, Int.ofNat 9874829986908, Int.ofNat 4448964216046, Int.negSucc 5532727435802,
    Int.negSucc 2572666179401, Int.ofNat 2902537683717, Int.ofNat 1561025009477, Int.negSucc 1551116572010, Int.negSucc 913076333298, Int.ofNat 931293251069, Int.ofNat 447529258258, Int.negSucc 634198514001,
    Int.negSucc 85340437384, Int.ofNat 389324534798, Int.negSucc 131206832721, Int.negSucc 124819725637, Int.ofNat 130632503789, Int.negSucc 30397247982, Int.negSucc 26541896036, Int.ofNat 28946140398,
    Int.negSucc 12631914082, Int.ofNat 953372106, Int.ofNat 1960094967, Int.negSucc 1622162328, Int.ofNat 784314721, Int.negSucc 254399356, Int.ofNat 78771748, Int.negSucc 15302917,
    Int.ofNat 3682543, Int.negSucc 429025, Int.ofNat 84888, Int.negSucc 620, Int.negSucc 1363, Int.ofNat 1208, Int.negSucc 330, Int.ofNat 139,
    Int.negSucc 18, Int.ofNat 7, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68718067892241, Int.negSucc 139805856077608, Int.ofNat 149148463615050, Int.negSucc 162010725621610, Int.ofNat 178995394020118, Int.negSucc 194962359768233, Int.ofNat 207815620895172, Int.negSucc 210438732977552,
    Int.ofNat 198079283932804, Int.negSucc 164328454672857, Int.ofNat 106386457935868, Int.negSucc 27191184374782, Int.negSucc 64218317800441, Int.ofNat 146418245756154, Int.negSucc 196888817183759, Int.ofNat 189279155709814,
    Int.negSucc 118490150348065, Int.ofNat 82891330890, Int.ofNat 117161762872047, Int.negSucc 174473012019514, Int.ofNat 136090940789445, Int.negSucc 17607317861966, Int.negSucc 101261865743863, Int.ofNat 137050799321356,
    Int.negSucc 62842056352134, Int.negSucc 52755971008061, Int.ofNat 100378548123716, Int.negSucc 45675396597773, Int.negSucc 42726054228415, Int.ofNat 65115255977758, Int.negSucc 9172137023526, Int.negSucc 39771368731736,
    Int.ofNat 26533769634734, Int.ofNat 14053724830545, Int.negSucc 23707011179293, Int.negSucc 1519767059166, Int.ofNat 15867680964673, Int.negSucc 1695783457708, Int.negSucc 9309437273820, Int.ofNat 1445874596844,
    Int.ofNat 5131818030155, Int.negSucc 735469564864, Int.negSucc 2787779637920, Int.ofNat 361768183875, Int.ofNat 1545666194029, Int.negSucc 294195646027, Int.negSucc 853101270609, Int.ofNat 347897909434,
    Int.ofNat 375198536162, Int.negSucc 332450979205, Int.negSucc 32865275967, Int.ofNat 169903604558, Int.negSucc 87420580416, Int.negSucc 8276754841, Int.ofNat 36917084554, Int.negSucc 22437009642,
    Int.ofNat 5058089636, Int.ofNat 1473536029, Int.negSucc 2228187957, Int.ofNat 1238362091, Int.negSucc 446388969, Int.ofNat 145234423, Int.negSucc 30076612, Int.ofNat 7428058,
    Int.negSucc 922752, Int.ofNat 191161, Int.negSucc 6324, Int.negSucc 1209, Int.ofNat 1958, Int.negSucc 625, Int.ofNat 271, Int.negSucc 42,
    Int.ofNat 16, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 46298062813856, Int.ofNat 90162121977220, Int.negSucc 85958554690426, Int.ofNat 76077847921683, Int.negSucc 63160578199273, Int.ofNat 42778644598174, Int.negSucc 18130547707399, Int.negSucc 14351114588708,
    Int.ofNat 49015617094020, Int.negSucc 85984104775359, Int.ofNat 115479302850775, Int.negSucc 132784853744926, Int.ofNat 127089231207671, Int.negSucc 94634895695829, Int.ofNat 36500709562318, Int.ofNat 36432086732574,
    Int.negSucc 99561024349475, Int.ofNat 129645814595717, Int.negSucc 104080480284240, Int.ofNat 31311895100067, Int.ofNat 57713214799139, Int.negSucc 110785447714514, Int.ofNat 90562124513193, Int.negSucc 11473622069669,
    Int.negSucc 70260399451170, Int.ofNat 85053631408061, Int.negSucc 25112343944214, Int.negSucc 46629711821017, Int.ofNat 61219214663678, Int.negSucc 9172137023526, Int.negSucc 40171189222166, Int.ofNat 30809361403122,
    Int.ofNat 10333287475041, Int.negSucc 27386543942060, Int.ofNat 5555689103179, Int.ofNat 17623703482418, Int.negSucc 8866486476463, Int.negSucc 9858587010829, Int.ofNat 6846545362943, Int.ofNat 5205641892794,
    Int.negSucc 4154140696640, Int.negSucc 2699128959555, Int.ofNat 2318641550275, Int.ofNat 1371439919304, Int.negSucc 1345416130280, Int.negSucc 614579115031, Int.ofNat 852327369310, Int.ofNat 123688600816,
    Int.negSucc 496384557604, Int.ofNat 147817380680, Int.ofNat 160158825861, Int.negSucc 155841369343, Int.ofNat 31262687970, Int.ofNat 37636568699, Int.negSucc 34146477318, Int.ofNat 12147761259,
    Int.negSucc 249667216, Int.negSucc 2753681406, Int.ofNat 1842507998, Int.negSucc 746362825, Int.ofNat 255969682, Int.negSucc 56480366, Int.ofNat 14313932, Int.negSucc 1882886,
    Int.ofNat 403324, Int.negSucc 20157, Int.ofNat 361, Int.ofNat 2964, Int.negSucc 1114, Int.ofNat 499, Int.negSucc 89, Int.ofNat 34,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29304569280423, Int.ofNat 59321272040957, Int.negSucc 62115647217999, Int.ofNat 65969039289926, Int.negSucc 70748630906196, Int.ofNat 75217823183006, Int.negSucc 77833175039244, Int.ofNat 77330544742817,
    Int.negSucc 70544429267135, Int.ofNat 57217164516329, Int.negSucc 34015788972832, Int.ofNat 4472256598570, Int.ofNat 31156577322300, Int.negSucc 62632188810046, Int.ofNat 83969002305678, Int.negSucc 82844312113773,
    Int.ofNat 56285589395327, Int.negSucc 7892619142223, Int.negSucc 46728102954035, Int.ofNat 80990717059506, Int.negSucc 77055073432427, Int.ofNat 29319696015253, Int.ofNat 34163351044561, Int.negSucc 72717710197378,
    Int.ofNat 57817010495029, Int.ofNat 1421695600284, Int.negSucc 51563770986760, Int.ofNat 50248557410997, Int.negSucc 2592938373961, Int.negSucc 39771368731736, Int.ofNat 30809361403122, Int.ofNat 9103931297819,
    Int.negSucc 28024891626373, Int.ofNat 9710453583397, Int.ofNat 16007913018776, Int.negSucc 13881631841716, Int.negSucc 7034227779700, Int.ofNat 11044512628296, Int.ofNat 2583375018514, Int.negSucc 7016191602835,
    Int.negSucc 796760109107, Int.ofNat 4000712567024, Int.ofNat 119769561265, Int.negSucc 2194551128139, Int.ofNat 191562306982, Int.ofNat 1170966687032, Int.negSucc 371622325492, Int.negSucc 512982043915,
    Int.ofNat 390279023578, Int.ofNat 69514357610, Int.negSucc 215060525982, Int.ofNat 94082346975, Int.ofNat 24201306916, Int.negSucc 45300810664, Int.ofNat 22756635976, Int.negSucc 3947840496,
    Int.negSucc 2924826077, Int.ofNat 2574680879, Int.negSucc 1189919726, Int.ofNat 431647693, Int.negSucc 101447740, Int.ofNat 26387333, Int.negSucc 3658477, Int.ofNat 803959,
    Int.negSucc 49598, Int.ofNat 5178, Int.ofNat 4185, Int.negSucc 1870, Int.ofNat 870, Int.negSucc 179, Int.ofNat 71, Int.negSucc 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 9852939016740, Int.negSucc 18539646394504, Int.ofNat 17081837668582, Int.negSucc 13129650189686, Int.ofNat 8517496972103, Int.negSucc 1145529026722, Int.negSucc 7214819648379, Int.ofNat 17927616687774,
    Int.negSucc 28923731283620, Int.ofNat 39836767349461, Int.negSucc 48029911694277, Int.ofNat 50882723995902, Int.negSucc 46263919431254, Int.ofNat 31302425418379, Int.negSucc 8254706324505, Int.negSucc 20780299948816,
    Int.ofNat 45657880782901, Int.negSucc 58202683217827, Int.ofNat 48996376507627, Int.negSucc 18168951469940, Int.negSucc 22376867819452, Int.ofNat 53394131275326, Int.negSucc 53217856968243, Int.ofNat 20407397189657,
    Int.ofNat 25502999704144, Int.negSucc 50578537629357, Int.ofNat 33104298983941, Int.ofNat 9596058956640, Int.negSucc 38445703565775, Int.ofNat 26533769634734, Int.ofNat 10333287475041, Int.negSucc 28024891626373,
    Int.ofNat 10920855939194, Int.ofNat 13977605876111, Int.negSucc 15954741725601, Int.negSucc 2785049796231, Int.ofNat 12597693483825, Int.negSucc 1800595477190, Int.negSucc 7887187036137, Int.ofNat 2518867816992,
    Int.ofNat 4383960035000, Int.negSucc 2006143111225, Int.negSucc 2254053081870, Int.ofNat 1423197480170, Int.ofNat 1025744148591, Int.negSucc 1002550750735, Int.negSucc 282507645024, Int.ofNat 626219277862,
    Int.negSucc 120188964952, Int.negSucc 235152538428, Int.ofNat 175390979268, Int.negSucc 10407706209, Int.negSucc 51831117546, Int.ofNat 36791572489, Int.negSucc 10406809258, Int.negSucc 2327244625,
    Int.ofNat 3361014258, Int.negSucc 1810135847, Int.ofNat 697093709, Int.negSucc 174453816, Int.ofNat 46585163, Int.negSucc 6784183, Int.ofNat 1522245, Int.negSucc 107088,
    Int.ofNat 16415, Int.ofNat 5493, Int.negSucc 2949, Int.ofNat 1431, Int.negSucc 343, Int.ofNat 140, Int.negSucc 12, Int.ofNat 4,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11998920340313, Int.negSucc 24648019635805, Int.ofNat 24444292059078, Int.negSucc 25383928139186, Int.ofNat 25124338397522, Int.negSucc 25469003188080, Int.ofNat 23890268771405, Int.negSucc 21910194161143,
    Int.ofNat 17092173379611, Int.negSucc 10715921388227, Int.ofNat 1331272295776, Int.ofNat 9609688636455, Int.negSucc 21057552217760, Int.ofNat 30928951145025, Int.negSucc 35077227105056, Int.ofNat 32169207048695,
    Int.negSucc 18559177142694, Int.negSucc 1608391895679, Int.ofNat 24442975708874, Int.negSucc 39216852333470, Int.ofNat 37445858959999, Int.negSucc 17676096973380, Int.negSucc 13817353080047, Int.ofNat 36806959955509,
    Int.negSucc 36830902596990, Int.ofNat 11151358678425, Int.ofNat 22497270965237, Int.negSucc 34551445610890, Int.ofNat 16764445258146, Int.ofNat 14053724830545, Int.negSucc 27386543942060, Int.ofNat 9710453583397,
    Int.ofNat 13977605876111, Int.negSucc 16350732030950, Int.ofNat 231295915394, Int.ofNat 12223451778331, Int.negSucc 6159157273885, Int.negSucc 6672140794375, Int.ofNat 6220817792563, Int.ofNat 3052441891432,
    Int.negSucc 4416768851681, Int.negSucc 1180175719313, Int.ofNat 2732600488042, Int.ofNat 246228206156, Int.negSucc 1572618224585, Int.ofNat 240654300461, Int.ofNat 761435085706, Int.negSucc 402467197909,
    Int.negSucc 183968853949, Int.ofNat 262546157917, Int.negSucc 71223833361, Int.negSucc 48488380437, Int.ofNat 53247016885, Int.negSucc 20289907547, Int.negSucc 424885277, Int.ofNat 4062529550,
    Int.negSucc 2629335347, Int.ofNat 1079146535, Int.negSucc 287474467, Int.ofNat 78829498, Int.negSucc 12023936, Int.ofNat 2747770, Int.negSucc 212234, Int.ofNat 39093,
    Int.ofNat 6692, Int.negSucc 4354, Int.ofNat 2215, Int.negSucc 625, Int.ofNat 263, Int.negSucc 25, Int.ofNat 9, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1990871690994, Int.negSucc 3806750905582, Int.ofNat 4939347362795, Int.negSucc 5649140466799, Int.ofNat 7815627818727, Int.negSucc 9290388559095, Int.ofNat 12358629999776, Int.negSucc 14120547302112,
    Int.ofNat 17252643904657, Int.negSucc 17953203291265, Int.ofNat 19044601387175, Int.negSucc 16283749544708, Int.ofNat 12364052467314, Int.negSucc 4285980064756, Int.negSucc 5331245980142, Int.ofNat 15559409968379,
    Int.negSucc 24008417039872, Int.ofNat 25272084082275, Int.negSucc 19952467628322, Int.ofNat 4415003650435, Int.ofNat 13165378524697, Int.negSucc 27162344787605, Int.ofNat 28506728425090, Int.negSucc 12612043421608,
    Int.negSucc 9773452051845, Int.ofNat 27734651472783, Int.negSucc 24903106460189, Int.ofNat 2589271981306, Int.ofNat 18838961597344, Int.negSucc 23707011179293, Int.ofNat 5555689103179, Int.ofNat 16007913018776,
    Int.negSucc 15954741725601, Int.ofNat 231295915394, Int.ofNat 11779024912818, Int.negSucc 8810334231838, Int.negSucc 4723266374488, Int.ofNat 9241003906398, Int.ofNat 557845296273, Int.negSucc 6482167035829,
    Int.ofNat 892050506135, Int.ofNat 3748227332942, Int.negSucc 1133307140428, Int.negSucc 1880807578358, Int.ofNat 1021563719319, Int.ofNat 709088343478, Int.negSucc 743877415594, Int.negSucc 37574977640,
    Int.ofNat 337007717178, Int.negSucc 159222218441, Int.negSucc 29891816045, Int.ofNat 70132255714, Int.negSucc 33935932827, Int.ofNat 3373218313, Int.ofNat 4475235634, Int.negSucc 3649914667,
    Int.ofNat 1602949268, Int.negSucc 454321653, Int.ofNat 127947809, Int.negSucc 20388264, Int.ofNat 4740212, Int.negSucc 394246, Int.ofNat 80530, Int.ofNat 7587,
    Int.negSucc 5987, Int.ofNat 3220, Int.negSucc 1084, Int.ofNat 469, Int.negSucc 52, Int.ofNat 19, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3581607689716, Int.ofNat 7910515711630, Int.negSucc 6876330481622, Int.ofNat 7213917028043, Int.negSucc 5826270386986, Int.ofNat 5423411643054, Int.negSucc 3480630772359, Int.ofNat 1860730519708,
    Int.ofNat 803385425712, Int.negSucc 3946304232048, Int.ofNat 7007415034069, Int.negSucc 11039280752205, Int.ofNat 12936127975438, Int.negSucc 15351060179093, Int.ofNat 13118720118273, Int.negSucc 10165714020024,
    Int.ofNat 2080255349335, Int.ofNat 6503506927419, Int.negSucc 14953731773491, Int.ofNat 20046661835091, Int.negSucc 16235633384669, Int.ofNat 7162279055828, Int.ofNat 8669476303766, Int.negSucc 19781132923440,
    Int.ofNat 20326915170064, Int.negSucc 9424971316921, Int.negSucc 10385148369770, Int.ofNat 20531158609707, Int.negSucc 15166755722582, Int.negSucc 1519767059166, Int.ofNat 17623703482418, Int.negSucc 13881631841716,
    Int.negSucc 2785049796231, Int.ofNat 12223451778331, Int.negSucc 8810334231838, Int.negSucc 3807345472195, Int.ofNat 10889328745561, Int.negSucc 1819227367188, Int.negSucc 7847282524167, Int.ofNat 3343800279516,
    Int.ofNat 4279066361775, Int.negSucc 2859740596952, Int.negSucc 1824237297296, Int.ofNat 1950079583632, Int.ofNat 428664987743, Int.negSucc 1093234557029, Int.ofNat 209553500531, Int.ofNat 379449706650,
    Int.negSucc 270135649516, Int.ofNat 7962808333, Int.ofNat 84737209064, Int.negSucc 51184458292, Int.ofNat 9596877045, Int.ofNat 4351219390, Int.negSucc 4846857894, Int.ofNat 2286934342,
    Int.negSucc 689153874, Int.ofNat 199321104, Int.negSucc 33099722, Int.ofNat 7828510, Int.negSucc 693992, Int.ofNat 150570, Int.ofNat 8126, Int.negSucc 7598,
    Int.ofNat 4372, Int.negSucc 1789, Int.ofNat 798, Int.negSucc 101, Int.ofNat 38, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3507243042915, Int.ofNat 6234220517784, Int.negSucc 7251129599979, Int.ofNat 6601560637278, Int.negSucc 7851294299927, Int.ofNat 7129088743298, Int.negSucc 8423676553076, Int.ofNat 7299533688244,
    Int.negSucc 8153133134277, Int.ofNat 6173578519012, Int.negSucc 5780816433374, Int.ofNat 2580337086921, Int.negSucc 211970861108, Int.negSucc 3794385834047, Int.ofNat 7632119417529, Int.negSucc 10197007825807,
    Int.ofNat 12455503782662, Int.negSucc 9797889405898, Int.ofNat 6381444692149, Int.ofNat 2053605945633, Int.negSucc 9382291339012, Int.ofNat 14346171359787, Int.negSucc 14357790632837, Int.ofNat 5127537461889,
    Int.ofNat 5329283624327, Int.negSucc 15262237482986, Int.ofNat 15422453056427, Int.negSucc 3609107920486, Int.negSucc 8724695488748, Int.ofNat 15867680964673, Int.negSucc 8866486476463, Int.negSucc 7034227779700,
    Int.ofNat 12597693483825, Int.negSucc 6159157273885, Int.negSucc 4723266374488, Int.ofNat 10889328745561, Int.negSucc 2790373772397, Int.negSucc 8482817564966, Int.ofNat 5313265497186, Int.ofNat 4400453759247,
    Int.negSucc 4536047760774, Int.negSucc 1461909936996, Int.ofNat 2874876343391, Int.negSucc 47049904489, Int.negSucc 1399254347115, Int.ofNat 538668297870, Int.ofNat 376643219813, Int.negSucc 394790302144,
    Int.ofNat 66131853822, Int.ofNat 94258394830, Int.negSucc 71294902683, Int.ofNat 18565361192, Int.ofNat 3443850227, Int.negSucc 6165097213, Int.ofNat 3137273103, Int.negSucc 1004103018,
    Int.ofNat 298190994, Int.negSucc 51481384, Int.ofNat 12391933, Int.negSucc 1164526, Int.ofNat 261414, Int.ofNat 8608, Int.negSucc 8758, Int.ofNat 5502,
    Int.negSucc 2810, Int.ofNat 1295, Int.negSucc 189, Int.ofNat 72, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 281730138, Int.negSucc 608650797739, Int.negSucc 264208330723, Int.ofNat 11940628669, Int.negSucc 1078517432807, Int.ofNat 1302259420381, Int.negSucc 2457961102684, Int.ofNat 3252096673530,
    Int.negSucc 4263412835833, Int.ofNat 5542962571563, Int.negSucc 5928254121457, Int.ofNat 7186032029755, Int.negSucc 6188040787468, Int.ofNat 6371035977134, Int.negSucc 3345165003394, Int.ofNat 1410408456295,
    Int.ofNat 2978271794131, Int.negSucc 6359206440724, Int.ofNat 8749258929572, Int.negSucc 9821469592374, Int.ofNat 5890984360808, Int.negSucc 1367148305014, Int.negSucc 6415560983703, Int.ofNat 11033418087773,
    Int.negSucc 10257747247248, Int.ofNat 5109192665302, Int.ofNat 5749954101382, Int.negSucc 11665039450527, Int.ofNat 9874829986908, Int.negSucc 1695783457708, Int.negSucc 9858587010829, Int.ofNat 11044512628296,
    Int.negSucc 1800595477190, Int.negSucc 6672140794375, Int.ofNat 9241003906398, Int.negSucc 1819227367188, Int.negSucc 8482817564966, Int.ofNat 6065394624839, Int.ofNat 4357921888245, Int.negSucc 5747873497062,
    Int.negSucc 997060964844, Int.ofNat 3647412274999, Int.negSucc 611500126575, Int.negSucc 1628262389815, Int.ofNat 907888971491, Int.ofNat 327483496514, Int.negSucc 520979316870, Int.ofNat 141611213550,
    Int.ofNat 96650873214, Int.negSucc 93003788283, Int.ofNat 30238224844, Int.ofNat 1572308468, Int.negSucc 7524209542, Int.ofNat 4142978324, Int.negSucc 1406195098, Int.ofNat 428626052,
    Int.negSucc 76754253, Int.ofNat 18816434, Int.negSucc 1868569, Int.ofNat 426837, Int.ofNat 9888, Int.negSucc 8875, Int.ofNat 6322, Int.negSucc 4200,
    Int.ofNat 2006, Int.negSucc 338, Int.ofNat 131, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2127181004551, Int.negSucc 3562335749214, Int.ofNat 4229811788588, Int.negSucc 3441584955085, Int.ofNat 4084154523415, Int.negSucc 3078794413790, Int.ofNat 3600319841338, Int.negSucc 2243568329832,
    Int.ofNat 2442121644125, Int.negSucc 670768988549, Int.ofNat 298540561935, Int.ofNat 1706509210336, Int.negSucc 2724875356687, Int.ofNat 4296876012932, Int.negSucc 5478110458975, Int.ofNat 5400802941423,
    Int.negSucc 5511730666696, Int.ofNat 2762494359472, Int.negSucc 735429564018, Int.negSucc 3512507688275, Int.ofNat 6258203042602, Int.negSucc 7336789485304, Int.ofNat 6497707391397, Int.negSucc 1053370875116,
    Int.negSucc 3803897235315, Int.ofNat 8429160512987, Int.negSucc 8448569569945, Int.ofNat 2043499774493, Int.ofNat 4448964216046, Int.negSucc 9309437273820, Int.ofNat 6846545362943, Int.ofNat 2583375018514,
    Int.negSucc 7887187036137, Int.ofNat 6220817792563, Int.ofNat 557845296273, Int.negSucc 7847282524167, Int.ofNat 5313265497186, Int.ofNat 4357921888245, Int.negSucc 6189127147823, Int.negSucc 679914588555,
    Int.ofNat 4154591578382, Int.negSucc 1113964790266, Int.negSucc 1772741813706, Int.ofNat 1260331412452, Int.ofNat 245350148206, Int.negSucc 636178961450, Int.ofNat 227137253081, Int.ofNat 91429209199,
    Int.negSucc 114717210091, Int.ofNat 44110068510, Int.negSucc 1308591087, Int.negSucc 8830914735, Int.ofNat 5272980702, Int.negSucc 1894030525, Int.ofNat 592253953, Int.negSucc 109751904,
    Int.ofNat 27423925, Int.negSucc 2871379, Int.ofNat 660639, Int.ofNat 13488, Int.negSucc 7275, Int.ofNat 6445, Int.negSucc 5968, Int.ofNat 2967,
    Int.negSucc 578, Int.ofNat 228, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 954764198559, Int.negSucc 1541559177321, Int.ofNat 2030056757734, Int.negSucc 1833051396856, Int.ofNat 2367992709491, Int.negSucc 2374884163401, Int.ofNat 2831804095720, Int.negSucc 3035264968486,
    Int.ofNat 3207384035257, Int.negSucc 3507713108795, Int.ofNat 3105403034310, Int.negSucc 3258495689122, Int.ofNat 2014787420754, Int.negSucc 1676882014168, Int.negSucc 348791911777, Int.ofNat 1325237263401,
    Int.negSucc 3287711088001, Int.ofNat 4317231318203, Int.negSucc 4497967615673, Int.ofNat 4165795620867, Int.negSucc 1375151053546, Int.negSucc 933759483386, Int.ofNat 4437616615711, Int.negSucc 5986624338968,
    Int.ofNat 4756260783917, Int.negSucc 1950709283335, Int.negSucc 3582934670262, Int.ofNat 6487045137166, Int.negSucc 5532727435802, Int.ofNat 1445874596844, Int.ofNat 5205641892794, Int.negSucc 7016191602835,
    Int.ofNat 2518867816992, Int.ofNat 3052441891432, Int.negSucc 6482167035829, Int.ofNat 3343800279516, Int.ofNat 4400453759247, Int.negSucc 5747873497062, Int.negSucc 679914588555, Int.ofNat 4330621672061,
    Int.negSucc 1409408656469, Int.negSucc 1846213795717, Int.ofNat 1536672628265, Int.ofNat 155167716061, Int.negSucc 730006351424, Int.ofNat 312103718408, Int.ofNat 80088302361, Int.negSucc 134781756674,
    Int.ofNat 59189886835, Int.negSucc 5054247014, Int.negSucc 9996922422, Int.ofNat 6476224703, Int.negSucc 2454948004, Int.ofNat 786985562, Int.negSucc 150591624, Int.ofNat 38379851,
    Int.negSucc 4228182, Int.ofNat 974243, Int.ofNat 21516, Int.negSucc 3344, Int.ofNat 5427, Int.negSucc 8061, Int.ofNat 4190, Int.negSucc 948,
    Int.ofNat 380, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 765186493498, Int.ofNat 1138270314797, Int.negSucc 1454286492334, Int.ofNat 951582417762, Int.negSucc 1198714950402, Int.ofNat 538934398788, Int.negSucc 692155391708, Int.negSucc 151051523838,
    Int.ofNat 138936960117, Int.negSucc 1112686659322, Int.ofNat 1270488498656, Int.negSucc 2160218874089, Int.ofNat 2415369086915, Int.negSucc 2793861984662, Int.ofNat 2884936099969, Int.negSucc 2240386916758,
    Int.ofNat 1781254841882, Int.negSucc 13976498128, Int.negSucc 1063540241578, Int.ofNat 2897484202406, Int.negSucc 3685929410692, Int.ofNat 3458350471889, Int.negSucc 2459643943498, Int.negSucc 513061198593,
    Int.ofNat 2754464730089, Int.negSucc 4579984395532, Int.ofNat 4208062060806, Int.negSucc 772867553509, Int.negSucc 2572666179401, Int.ofNat 5131818030155, Int.negSucc 4154140696640, Int.negSucc 796760109107,
    Int.ofNat 4383960035000, Int.negSucc 4416768851681, Int.ofNat 892050506135, Int.ofNat 4279066361775, Int.negSucc 4536047760774, Int.negSucc 997060964844, Int.ofNat 4154591578382, Int.negSucc 1409408656469,
    Int.negSucc 1867823002702, Int.ofNat 1688405212286, Int.ofNat 85683875802, Int.negSucc 795493708661, Int.ofNat 384452513923, Int.ofNat 65903071830, Int.negSucc 151743910575, Int.ofNat 74087970784,
    Int.negSucc 9313608492, Int.negSucc 10956983756, Int.ofNat 7685176853, Int.negSucc 3063522533, Int.ofNat 1006051345, Int.negSucc 198372056, Int.ofNat 51594273, Int.negSucc 5966918,
    Int.ofNat 1373591, Int.ofNat 36309, Int.ofNat 3295, Int.ofNat 2853, Int.negSucc 10341, Int.ofNat 5654, Int.negSucc 1494, Int.ofNat 608,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 838876474287, Int.ofNat 1501900609155, Int.negSucc 1703701182966, Int.ofNat 1574569162245, Int.negSucc 1758487480241, Int.ofNat 1677592306150, Int.negSucc 1768102055129, Int.ofNat 1713834184806,
    Int.negSucc 1600791642161, Int.ofNat 1521404840265, Int.negSucc 1084725824757, Int.ofNat 904706450001, Int.negSucc 97356281156, Int.negSucc 232060435542, Int.ofNat 1232565425091, Int.negSucc 1617912758162,
    Int.ofNat 2278314958572, Int.negSucc 2376404172293, Int.ofNat 1971945052181, Int.negSucc 1355023682529, Int.negSucc 253418514580, Int.ofNat 1402022358887, Int.negSucc 2783131876075, Int.ofNat 3081390745532,
    Int.negSucc 2021944544315, Int.ofNat 375046445812, Int.ofNat 2274168163620, Int.negSucc 3558478181660, Int.ofNat 2902537683717, Int.negSucc 735469564864, Int.negSucc 2699128959555, Int.ofNat 4000712567024,
    Int.negSucc 2006143111225, Int.negSucc 1180175719313, Int.ofNat 3748227332942, Int.negSucc 2859740596952, Int.negSucc 1461909936996, Int.ofNat 3647412274999, Int.negSucc 1113964790266, Int.negSucc 1846213795717,
    Int.ofNat 1688405212286, Int.ofNat 59646573555, Int.negSucc 828945391684, Int.ofNat 433092030592, Int.ofNat 53081630841, Int.negSucc 164515325590, Int.ofNat 87205605799, Int.negSucc 13564478306,
    Int.negSucc 11680908615, Int.ofNat 8822312451, Int.negSucc 3682153444, Int.ofNat 1237694893, Int.negSucc 250986099, Int.ofNat 66640602, Int.negSucc 8069299, Int.ofNat 1855718,
    Int.ofNat 59837, Int.ofNat 12632, Int.negSucc 1556, Int.negSucc 12589, Int.ofNat 7294, Int.negSucc 2259, Int.ofNat 935, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46755183327, Int.ofNat 74392704732, Int.ofNat 35418846022, Int.ofNat 202836355000, Int.negSucc 142727725382, Int.ofNat 460094884705, Int.negSucc 444502554223, Int.ofNat 828909466404,
    Int.negSucc 847263430652, Int.ofNat 1238279842183, Int.negSucc 1257974901426, Int.ofNat 1519976697516, Int.negSucc 1468584438693, Int.ofNat 1400506473502, Int.negSucc 1173631416275, Int.ofNat 617995141424,
    Int.negSucc 162379406828, Int.negSucc 752868625307, Int.ofNat 1262937540662, Int.negSucc 1904616125869, Int.ofNat 1966014974210, Int.negSucc 1480613710076, Int.ofNat 670088049794, Int.ofNat 843837958022,
    Int.negSucc 1868873448597, Int.ofNat 2465640445481, Int.negSucc 1994803697901, Int.ofNat 181323199231, Int.ofNat 1561025009477, Int.negSucc 2787779637920, Int.ofNat 2318641550275, Int.ofNat 119769561265,
    Int.negSucc 2254053081870, Int.ofNat 2732600488042, Int.negSucc 1133307140428, Int.negSucc 1824237297296, Int.ofNat 2874876343391, Int.negSucc 611500126575, Int.negSucc 1772741813706, Int.ofNat 1536672628265,
    Int.ofNat 85683875802, Int.negSucc 828945391684, Int.ofNat 450237774339, Int.ofNat 45508801189, Int.negSucc 172408886156, Int.ofNat 96993804570, Int.negSucc 17200764082, Int.negSucc 12174733279,
    Int.ofNat 9808441946, Int.negSucc 4264147797, Int.ofNat 1465790456, Int.negSucc 305133099, Int.ofNat 82720077, Int.negSucc 10455287, Int.ofNat 2405751, Int.ofNat 92983,
    Int.ofNat 24189, Int.negSucc 7851, Int.negSucc 14534, Int.ofNat 9004, Int.negSucc 3282, Int.ofNat 1380, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 503012211980, Int.negSucc 937943257437, Int.ofNat 993615472678, Int.negSucc 919482837420, Int.ofNat 942727081657, Int.negSucc 857316256116, Int.ofNat 813600016762, Int.negSucc 702731073765,
    Int.ofNat 548402830678, Int.negSucc 395248690016, Int.ofNat 98400967640, Int.ofNat 100560944074, Int.negSucc 515502065204, Int.ofNat 720864713807, Int.negSucc 1114968571144, Int.ofNat 1213592868290,
    Int.negSucc 1320202429097, Int.ofNat 1144967109741, Int.negSucc 715465782463, Int.ofNat 199147486367, Int.ofNat 636986558584, Int.negSucc 1189831489946, Int.ofNat 1654457672114, Int.negSucc 1554973729792,
    Int.ofNat 816209808737, Int.ofNat 163483626983, Int.negSucc 1415882772629, Int.ofNat 1972810918706, Int.negSucc 1551116572010, Int.ofNat 361768183875, Int.ofNat 1371439919304, Int.negSucc 2194551128139,
    Int.ofNat 1423197480170, Int.ofNat 246228206156, Int.negSucc 1880807578358, Int.ofNat 1950079583632, Int.negSucc 47049904489, Int.negSucc 1628262389815, Int.ofNat 1260331412452, Int.ofNat 155167716061,
    Int.negSucc 795493708661, Int.ofNat 433092030592, Int.ofNat 45508801189, Int.negSucc 175074475007, Int.ofNat 102226406796, Int.negSucc 19654411655, Int.negSucc 12470015715, Int.ofNat 10571407932,
    Int.negSucc 4759146318, Int.ofNat 1671468317, Int.negSucc 356581098, Int.ofNat 98695758, Int.negSucc 12977097, Int.ofNat 2995287, Int.ofNat 134911, Int.ofNat 37071,
    Int.negSucc 15788, Int.negSucc 15900, Int.ofNat 10649, Int.negSucc 4580, Int.ofNat 1958, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 199949978555, Int.negSucc 459192200380, Int.ofNat 432317876401, Int.negSucc 526563916302, Int.ofNat 525563023635, Int.negSucc 650397873397, Int.ofNat 663357919286, Int.negSucc 800158962397,
    Int.ofNat 805454382001, Int.negSucc 911729058996, Int.ofNat 874006525161, Int.negSucc 879826067240, Int.ofNat 754170736185, Int.negSucc 582344276913, Int.ofNat 339747915349, Int.ofNat 29658081956,
    Int.negSucc 346811132927, Int.ofNat 776759363238, Int.negSucc 996520448510, Int.ofNat 1156197067028, Int.negSucc 1020289824863, Int.ofNat 602779522389, Int.negSucc 43599055358, Int.negSucc 723321090899,
    Int.ofNat 1210029315625, Int.negSucc 1373558794470, Int.ofNat 997545284564, Int.negSucc 34049147930, Int.negSucc 913076333298, Int.ofNat 1545666194029, Int.negSucc 1345416130280, Int.ofNat 191562306982,
    Int.ofNat 1025744148591, Int.negSucc 1572618224585, Int.ofNat 1021563719319, Int.ofNat 428664987743, Int.negSucc 1399254347115, Int.ofNat 907888971491, Int.ofNat 245350148206, Int.negSucc 730006351424,
    Int.ofNat 384452513923, Int.ofNat 53081630841, Int.negSucc 172408886156, Int.ofNat 102226406796, Int.negSucc 20521096971, Int.negSucc 12604999163, Int.ofNat 11053806401, Int.negSucc 5120108085,
    Int.ofNat 1835579374, Int.negSucc 400672195, Int.ofNat 113206055, Int.negSucc 15427765, Int.ofNat 3583149, Int.ofNat 182757, Int.ofNat 50134, Int.negSucc 24835,
    Int.negSucc 16485, Int.ofNat 12092, Int.negSucc 6141, Int.ofNat 2670, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 254698018883, Int.ofNat 488445191350, Int.negSucc 488562277622, Int.ofNat 448112655353, Int.negSucc 419446446382, Int.ofNat 355278825610, Int.negSucc 284647969235, Int.ofNat 190446691869,
    Int.negSucc 65232700618, Int.negSucc 60104879009, Int.ofNat 238774131368, Int.negSucc 378782211829, Int.ofNat 575264499327, Int.negSucc 681797141331, Int.ofNat 808467413875, Int.negSucc 800313673320,
    Int.ofNat 734326094426, Int.negSucc 536633471767, Int.ofNat 212048604578, Int.ofNat 144102614812, Int.negSucc 580532039620, Int.ofNat 856568217587, Int.negSucc 997743554463, Int.ofNat 843271849481,
    Int.negSucc 375892647809, Int.negSucc 210488267683, Int.ofNat 850979706129, Int.negSucc 1140794680774, Int.ofNat 931293251069, Int.negSucc 294195646027, Int.negSucc 614579115031, Int.ofNat 1170966687032,
    Int.negSucc 1002550750735, Int.ofNat 240654300461, Int.ofNat 709088343478, Int.negSucc 1093234557029, Int.ofNat 538668297870, Int.ofNat 327483496514, Int.negSucc 636178961450, Int.ofNat 312103718408,
    Int.ofNat 65903071830, Int.negSucc 164515325590, Int.ofNat 96993804570, Int.negSucc 19654411655, Int.negSucc 12604999163, Int.ofNat 11218827197, Int.negSucc 5310554685, Int.ofNat 1941578374,
    Int.negSucc 432996752, Int.ofNat 124847378, Int.negSucc 17565999, Int.ofNat 4119133, Int.ofNat 231806, Int.ofNat 62218, Int.negSucc 34238, Int.negSucc 16225,
    Int.ofNat 13227, Int.negSucc 7915, Int.ofNat 3500, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 229469213448, Int.ofNat 478327006089, Int.negSucc 475164183531, Int.ofNat 510173552295, Int.negSucc 518817560976, Int.ofNat 562788420923, Int.negSucc 572883083769, Int.ofNat 610367764428,
    Int.negSucc 603898204193, Int.ofNat 608305100936, Int.negSucc 560041472530, Int.ofNat 496725438047, Int.negSucc 382135249445, Int.ofNat 224896581139, Int.negSucc 41198080328, Int.negSucc 192765876390,
    Int.ofNat 394789433940, Int.negSucc 605739874594, Int.ofNat 705319767938, Int.negSucc 720967616601, Int.ofNat 582757781381, Int.negSucc 291245152273, Int.negSucc 70796171938, Int.ofNat 493343726466,
    Int.negSucc 765770904058, Int.ofNat 834811442620, Int.negSucc 612600430400, Int.ofNat 99806760302, Int.ofNat 447529258258, Int.negSucc 853101270609, Int.ofNat 852327369310, Int.negSucc 371622325492,
    Int.negSucc 282507645024, Int.ofNat 761435085706, Int.negSucc 743877415594, Int.ofNat 209553500531, Int.ofNat 376643219813, Int.negSucc 520979316870, Int.ofNat 227137253081, Int.ofNat 80088302361,
    Int.negSucc 151743910575, Int.ofNat 87205605799, Int.negSucc 17200764082, Int.negSucc 12470015715, Int.ofNat 11053806401, Int.negSucc 5310554685, Int.ofNat 1978236900, Int.negSucc 450105809,
    Int.ofNat 132394064, Int.negSucc 19154157, Int.ofNat 4550635, Int.ofNat 276180, Int.ofNat 72357, Int.negSucc 43130, Int.negSucc 15235, Int.ofNat 13999,
    Int.negSucc 9808, Int.ofNat 4414, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 131146784868, Int.negSucc 257939613798, Int.ofNat 243908285131, Int.negSucc 221239132144, Int.ofNat 185624542839, Int.negSucc 142123984085, Int.ofNat 80126997630, Int.negSucc 13366956628,
    Int.negSucc 77093015694, Int.ofNat 164051749491, Int.negSucc 274492317923, Int.ofNat 365189266526, Int.negSucc 466746118819, Int.ofNat 524595918618, Int.negSucc 563852089436, Int.ofNat 536714703771,
    Int.negSucc 452974150410, Int.ofNat 303625079050, Int.negSucc 82422291659, Int.negSucc 152626405273, Int.ofNat 407829628332, Int.negSucc 575026156351, Int.ofNat 642760464721, Int.negSucc 546677614758,
    Int.ofNat 278587141484, Int.ofNat 71345403847, Int.negSucc 449413193354, Int.ofNat 665352196200, Int.negSucc 634198514001, Int.ofNat 347897909434, Int.ofNat 123688600816, Int.negSucc 512982043915,
    Int.ofNat 626219277862, Int.negSucc 402467197909, Int.negSucc 37574977640, Int.ofNat 379449706650, Int.negSucc 394790302144, Int.ofNat 141611213550, Int.ofNat 91429209199, Int.negSucc 134781756674,
    Int.ofNat 74087970784, Int.negSucc 13564478306, Int.negSucc 12174733279, Int.ofNat 10571407932, Int.negSucc 5120108085, Int.ofNat 1941578374, Int.negSucc 450105809, Int.ofNat 135008790,
    Int.negSucc 20001418, Int.ofNat 4831097, Int.ofNat 309911, Int.ofNat 79902, Int.negSucc 50661, Int.negSucc 13805, Int.ofNat 14427, Int.negSucc 11686,
    Int.ofNat 5353, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 189070755301, Int.negSucc 385781370341, Int.ofNat 387297135352, Int.negSucc 402938410268, Int.ofNat 410785428718, Int.negSucc 428888504044, Int.ofNat 435713631302, Int.negSucc 445252325037,
    Int.ofNat 438436694264, Int.negSucc 422557921818, Int.ofNat 385304857532, Int.negSucc 324722620325, Int.ofNat 242207471251, Int.negSucc 126178851092, Int.negSucc 513587316, Int.ofNat 154651665892,
    Int.negSucc 289911338677, Int.ofNat 418727029009, Int.negSucc 486003552242, Int.ofNat 491760817065, Int.negSucc 409881633652, Int.ofNat 234552433928, Int.negSucc 10233378534, Int.negSucc 250836542757,
    Int.ofNat 444524174044, Int.negSucc 533829186877, Int.ofNat 461181078851, Int.negSucc 221856575636, Int.negSucc 85340437384, Int.ofNat 375198536162, Int.negSucc 496384557604, Int.ofNat 390279023578,
    Int.negSucc 120188964952, Int.negSucc 183968853949, Int.ofNat 337007717178, Int.negSucc 270135649516, Int.ofNat 66131853822, Int.ofNat 96650873214, Int.negSucc 114717210091, Int.ofNat 59189886835,
    Int.negSucc 9313608492, Int.negSucc 11680908615, Int.ofNat 9808441946, Int.negSucc 4759146318, Int.ofNat 1835579374, Int.negSucc 432996752, Int.ofNat 132394064, Int.negSucc 20001418,
    Int.ofNat 4928406, Int.ofNat 328139, Int.ofNat 84512, Int.negSucc 56111, Int.negSucc 12339, Int.ofNat 14590, Int.negSucc 13390, Int.ofNat 6245,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 90631291480, Int.ofNat 181530374197, Int.negSucc 167860673118, Int.ofNat 154573561712, Int.negSucc 125776582471, Int.ofNat 97186760726, Int.negSucc 50783570310, Int.ofNat 5305475107,
    Int.ofNat 59073403620, Int.negSucc 119318046414, Int.ofNat 195117129243, Int.negSucc 259235691789, Int.ofNat 327428958111, Int.negSucc 371604913017, Int.ofNat 398995397367, Int.negSucc 389358100582,
    Int.ofNat 339251938940, Int.negSucc 250047053367, Int.ofNat 112334476489, Int.ofNat 39681599584, Int.negSucc 209470491194, Int.ofNat 338455569631, Int.negSucc 416270029865, Int.ofNat 402381625406,
    Int.negSucc 287398146755, Int.ofNat 103326661077, Int.ofNat 126536242780, Int.negSucc 306241610441, Int.ofNat 389324534798, Int.negSucc 332450979205, Int.ofNat 147817380680, Int.ofNat 69514357610,
    Int.negSucc 235152538428, Int.ofNat 262546157917, Int.negSucc 159222218441, Int.ofNat 7962808333, Int.ofNat 94258394830, Int.negSucc 93003788283, Int.ofNat 44110068510, Int.negSucc 5054247014,
    Int.negSucc 10956983756, Int.ofNat 8822312451, Int.negSucc 4264147797, Int.ofNat 1671468317, Int.negSucc 400672195, Int.ofNat 124847378, Int.negSucc 19154157, Int.ofNat 4831097,
    Int.ofNat 328139, Int.ofNat 86057, Int.negSucc 58969, Int.negSucc 11252, Int.ofNat 14602, Int.negSucc 14757, Int.ofNat 7010, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 132962602642, Int.ofNat 270912211955, Int.negSucc 273144770523, Int.ofNat 284435070297, Int.negSucc 292202883366, Int.ofNat 306043015134, Int.negSucc 314650201245, Int.ofNat 323746492477,
    Int.negSucc 324882375058, Int.ofNat 318124584349, Int.negSucc 300291604806, Int.ofNat 264666435542, Int.negSucc 216633515428, Int.ofNat 143571573794, Int.negSucc 62649743794, Int.negSucc 40510298301,
    Int.ofNat 136728743416, Int.negSucc 235329186289, Int.ofNat 302702225240, Int.negSucc 338157257489, Int.ofNat 322114592962, Int.negSucc 247979822971, Int.ofNat 132147382055, Int.ofNat 23716599520,
    Int.negSucc 166046378127, Int.ofNat 277482216615, Int.negSucc 310697586703, Int.ofNat 255055509876, Int.negSucc 131206832721, Int.negSucc 32865275967, Int.ofNat 160158825861, Int.negSucc 215060525982,
    Int.ofNat 175390979268, Int.negSucc 71223833361, Int.negSucc 29891816045, Int.ofNat 84737209064, Int.negSucc 71294902683, Int.ofNat 30238224844, Int.negSucc 1308591087, Int.negSucc 9996922422,
    Int.ofNat 7685176853, Int.negSucc 3682153444, Int.ofNat 1465790456, Int.negSucc 356581098, Int.ofNat 113206055, Int.negSucc 17565999, Int.ofNat 4550635, Int.ofNat 309911,
    Int.ofNat 84512, Int.negSucc 58969, Int.negSucc 10851, Int.ofNat 14574, Int.negSucc 15642, Int.ofNat 7571, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 89158337763, Int.negSucc 179447887727, Int.ofNat 170210785422, Int.negSucc 163061652346, Int.ofNat 144322727990, Int.negSucc 127286418064, Int.ofNat 96745407554, Int.negSucc 67781480696,
    Int.ofNat 23936477815, Int.ofNat 17297343875, Int.negSucc 72173614788, Int.ofNat 121028350835, Int.negSucc 177132965841, Int.ofNat 220640362498, Int.negSucc 258439860118, Int.ofNat 275236856789,
    Int.negSucc 269557086021, Int.ofNat 238110246112, Int.negSucc 173299054619, Int.ofNat 90766777801, Int.ofNat 15973095100, Int.negSucc 113847313480, Int.ofNat 201221839433, Int.negSucc 245865679339,
    Int.ofNat 241280222190, Int.negSucc 185975756074, Int.ofNat 83407960591, Int.ofNat 26148674709, Int.negSucc 124819725637, Int.ofNat 169903604558, Int.negSucc 155841369343, Int.ofNat 94082346975,
    Int.negSucc 10407706209, Int.negSucc 48488380437, Int.ofNat 70132255714, Int.negSucc 51184458292, Int.ofNat 18565361192, Int.ofNat 1572308468, Int.negSucc 8830914735, Int.ofNat 6476224703,
    Int.negSucc 3063522533, Int.ofNat 1237694893, Int.negSucc 305133099, Int.ofNat 98695758, Int.negSucc 15427765, Int.ofNat 4119133, Int.ofNat 276180, Int.ofNat 79902,
    Int.negSucc 56111, Int.negSucc 11252, Int.ofNat 14574, Int.negSucc 15949, Int.ofNat 7868, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68933046372, Int.negSucc 142488183316, Int.ofNat 144704231692, Int.negSucc 155661906047, Int.ofNat 163931353724, Int.negSucc 179245653314, Int.ofNat 191141766382, Int.negSucc 206718567046,
    Int.ofNat 217495131587, Int.negSucc 226499273739, Int.ofNat 228736530687, Int.negSucc 221963282979, Int.ofNat 206717534142, Int.negSucc 175401626828, Int.ofNat 136237485408, Int.negSucc 78308866372,
    Int.ofNat 18387671881, Int.ofNat 53444907914, Int.negSucc 114770934972, Int.ofNat 169889039128, Int.negSucc 199651339807, Int.ofNat 201909984695, Int.negSucc 173895193343, Int.ofNat 112541709112,
    Int.negSucc 38780291189, Int.negSucc 44577197046, Int.ofNat 105392642910, Int.negSucc 138263453000, Int.ofNat 130632503789, Int.negSucc 87420580416, Int.ofNat 31262687970, Int.ofNat 24201306916,
    Int.negSucc 51831117546, Int.ofNat 53247016885, Int.negSucc 33935932827, Int.ofNat 9596877045, Int.ofNat 3443850227, Int.negSucc 7524209542, Int.ofNat 5272980702, Int.negSucc 2454948004,
    Int.ofNat 1006051345, Int.negSucc 250986099, Int.ofNat 82720077, Int.negSucc 12977097, Int.ofNat 3583149, Int.ofNat 231806, Int.ofNat 72357, Int.negSucc 50661,
    Int.negSucc 12339, Int.ofNat 14602, Int.negSucc 15642, Int.ofNat 7868, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 87601567072, Int.ofNat 176135337603, Int.negSucc 172306005580, Int.ofNat 170208462871, Int.negSucc 162265986479, Int.ofNat 155701873580, Int.negSucc 141353178125, Int.ofNat 127986375111,
    Int.negSucc 104638115687, Int.ofNat 82247649785, Int.negSucc 48586462834, Int.ofNat 16938548985, Int.ofNat 24634210811, Int.negSucc 61279832438, Int.ofNat 102190393006, Int.negSucc 133309163434,
    Int.ofNat 158642680410, Int.negSucc 169198433677, Int.ofNat 163095102219, Int.negSucc 141537488063, Int.ofNat 99227553574, Int.negSucc 50070188902, Int.negSucc 10012266488, Int.ofNat 59611490748,
    Int.negSucc 99144074488, Int.ofNat 113903946854, Int.negSucc 103964551315, Int.ofNat 74758777142, Int.negSucc 30397247982, Int.negSucc 8276754841, Int.ofNat 37636568699, Int.negSucc 45300810664,
    Int.ofNat 36791572489, Int.negSucc 20289907547, Int.ofNat 3373218313, Int.ofNat 4351219390, Int.negSucc 6165097213, Int.ofNat 4142978324, Int.negSucc 1894030525, Int.ofNat 786985562,
    Int.negSucc 198372056, Int.ofNat 66640602, Int.negSucc 10455287, Int.ofNat 2995287, Int.ofNat 182757, Int.ofNat 62218, Int.negSucc 43130, Int.negSucc 13805,
    Int.ofNat 14590, Int.negSucc 14757, Int.ofNat 7571, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3488200197, Int.ofNat 11059630650, Int.negSucc 12357948724, Int.ofNat 21711764733, Int.negSucc 28280954374, Int.ofNat 42430115233, Int.negSucc 53678470090, Int.ofNat 71266905700,
    Int.negSucc 85523923701, Int.ofNat 103582681951, Int.negSucc 117401703549, Int.ofNat 130827235498, Int.negSucc 138746983814, Int.ofNat 140788962116, Int.negSucc 136444981934, Int.ofNat 121155882458,
    Int.negSucc 100495535797, Int.ofNat 67325987670, Int.negSucc 33324817329, Int.negSucc 8267807090, Int.ofNat 42737002967, Int.negSucc 73790513558, Int.ofNat 90337943997, Int.negSucc 92848978886,
    Int.ofNat 81115549379, Int.negSucc 54796607919, Int.ofNat 25596720035, Int.ofNat 6146438727, Int.negSucc 26541896036, Int.ofNat 36917084554, Int.negSucc 34146477318, Int.ofNat 22756635976,
    Int.negSucc 10406809258, Int.negSucc 424885277, Int.ofNat 4475235634, Int.negSucc 4846857894, Int.ofNat 3137273103, Int.negSucc 1406195098, Int.ofNat 592253953, Int.negSucc 150591624,
    Int.ofNat 51594273, Int.negSucc 8069299, Int.ofNat 2405751, Int.ofNat 134911, Int.ofNat 50134, Int.negSucc 34238, Int.negSucc 15235, Int.ofNat 14427,
    Int.negSucc 13390, Int.ofNat 7010, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 57155439153, Int.negSucc 114468272206, Int.ofNat 115301614653, Int.negSucc 116405638837, Int.ofNat 117431745270, Int.negSucc 118591296149, Int.ofNat 118177936077, Int.negSucc 117678552747,
    Int.ofNat 113493374006, Int.negSucc 109019029299, Int.ofNat 98534126320, Int.negSucc 87847372318, Int.ofNat 69461980593, Int.negSucc 51717670783, Int.ofNat 26462800038, Int.negSucc 3891157341,
    Int.negSucc 23033214498, Int.ofNat 44167377926, Int.negSucc 63686282064, Int.ofNat 74638211729, Int.negSucc 77683753889, Int.ofNat 72332230888, Int.negSucc 56792135929, Int.ofNat 37958912079,
    Int.negSucc 13526239811, Int.negSucc 6016724527, Int.ofNat 22609468643, Int.negSucc 29518455000, Int.ofNat 28946140398, Int.negSucc 22437009642, Int.ofNat 12147761259, Int.negSucc 3947840496,
    Int.negSucc 2327244625, Int.ofNat 4062529550, Int.negSucc 3649914667, Int.ofNat 2286934342, Int.negSucc 1004103018, Int.ofNat 428626052, Int.negSucc 109751904, Int.ofNat 38379851,
    Int.negSucc 5966918, Int.ofNat 1855718, Int.ofNat 92983, Int.ofNat 37071, Int.negSucc 24835, Int.negSucc 16225, Int.ofNat 13999, Int.negSucc 11686,
    Int.ofNat 6245, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_2_r3_e0_M : List (List Int) := bx_LL_2_r3_e0_p0 ++ bx_LL_2_r3_e0_p1 ++ bx_LL_2_r3_e0_p2 ++ bx_LL_2_r3_e0_p3 ++ bx_LL_2_r3_e0_p4 ++ bx_LL_2_r3_e0_p5 ++ bx_LL_2_r3_e0_p6
private def bx_LL_2_r3_e0 : List (List Int) × Nat := (bx_LL_2_r3_e0_M, 18345096544168)
private def bx_LL_2_r3 : List (List (List Int) × Nat) := [bx_LL_2_r3_e0]

private def bx_LL_2_pms : List BSMonomPM := [
  BSMonomPM.mk 56 4543417 0x6f060755f23527801074 true 0x8bd072dc6ec84815ae99eb40c0445d63729252d1068b17d07d277dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a8e6f416c05144ee5285713ceaf112897251704a8ccdb7eecc12c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dc6dad866535c40ed72e9c23d4bb2ae1ffe73f21b2760d5ea161cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3a02e2169e5d772fe50a33b5f34b0cd0d06575b139c5444a3439d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012249cf5ac458bcd44aa9e51538b811d8b2a15be799c8d8cae9c523800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cb92bd4f3a5dee33c52c68afbc61b76fd1e29f6ba8baf57898fc6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a77753be3dacfae541f87b1aa80d3718594df938ea66acdc726f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9d3ec09d76ba820673d326d4278fb169fea343335e367a5a21f550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143f0052ef9384752b155cdfe62a19c5cbb5c11b4507f89fe54ff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001875117c8b34a095fdd75de234cfc4d9c2a7cca1832bbc4782f2350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fa6fc660295a64a1584e6e44f6cc8ee3a38b7a599ad10ee7b630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a4fa63f13bfe46f6bf603ced48c4a6d3ec997ab6e3978ffbd799900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c539616cb57690f2002406915712e238f06acb67ba7c4f58218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001403a44caa54cc2d69110783117164cd2795aa74c593087c92e8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c47f842678d5c215fb6adf10bf954f1dba8051580e5d93a0cd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6bbda9614baa57574d5761db74db8a74c198f55fd95c193ebcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002155dc082fa2eaf86a15a45f8ab727b9e769d5760e679bf22680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000510237c7d587f040c1dbceb2620b9ef425bba3776bbdfb4eaee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043a722c5a2527c23e66be355f7e6190c90afd2b91b10dbd46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6cee0204447d6f976ab1743190f40c33de607c8d614db5e4a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068a41de6683a6e8e5347bd3a09e6fe4cd6fe771137dd2de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f6529bb31c8b1ae579ab93752f7e58a5eca23c109f8d7b5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f69efbf97ac01ad0ae3ebdde462424e2761559a72699000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8f5dd3abcddf1d3db605563860edddee3fcb5889bc6e51a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad8402b3c06b37b76b2ebe72f184968fa4469ab0e2dba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051ee96f91563e091f9fdb4616c45adbaf5a97a95e86a01180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031142e912d32f24358cb48501ca1e9f26bed76b7b4d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb7437e18f23c5dae76a0952710bd51d62cbfd2263bdd6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146cd62c99653ccb04085b9416cf265d1609e495d1a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015485644eda98c992f82e1e3dda142275164326bc6e6e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060bf429ec9184038f7462663d2e1a371f809496d5a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e82b9ad2612976a05dcd803c496bc5d6da3ff7c12ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136f74df17d57aee93e7e99a85972e1338f2193ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002240183dcaff742c77c6e35e3d0b7d6c62655a454280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b365d83750902a498b22921f3fd936b9b66db340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dcfd3c453bbd4bf16fbc09c3ff2656edbaadf5aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436a4e6be35efe4e4e72633659b07ab66e98eb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e0195da1eae951d11356631377a6920282a6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a38da64d6b62c7e91702860099b92c68c2d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a001d139cac968edc10e3bd94f40feedd4eab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000398b442382c70ca0e4f43b669578cd3bd9e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bbb7c734fe092a9287795cf532150843b500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f22d6543f77bd362251d57e5d6fdc6d460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104364f2eac8febd826b6ec97d2e30f98e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9e5b2ba2b9b282d7022978069753248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000334a93e916a20df19a86be3012d8fbb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300684d90bb11bd75aa89203c984d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ad8f64819a9fcf882f0adb023b3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096eea9716d25bf1e145d74baa6980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120b895204884dc452dc577148a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd21173701a4696b8b5bb2668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039fbbc4d32d4b9f3273930dec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004752f02ccf314a3e85a407f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a86ee153594da7b3f07b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f5aa7da2012b79bfafa 0x112e482e6d4ad1fe68c51a5d4bb3d1df89c78cde050f96b02e9c88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000233a35f40eee4cc2333a5cda932dbb359e6f41369580279794a3a2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022984590d659176aaebeebb43127933d125dfd402ff4eb395481b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b96670eaf48bae30dda8d152c40c2f682f7d49261eba30471b2c5e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204ce545a28547b9ddeb3008670e6f46e38be4dc2783adcadebde04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176d886649271f19eb2c47c4af430c8f4191bdaa49f612fd283b81c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000925b237ee484b6db47983eb676b31b90cd760331138fcc4ffa890e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184f8a23b4bcf9c04c21f388bd03272d91e285216644840c99c30c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142334d6853585644fba71ffbfd251f375de6ca3688732aa284764c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eff6f6136d39829be442a407ee6b1ff38446dfbb5862076ef6fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9efb214fa9500ea7ec34006d8a7f6101233cc81d4b5cf7fd113c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006027dc4c9de867779b329b0ee339b7be6b0a23d968ed5e8b33f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017dbf7e671081b06ed4d8986a7b2d2947570bfe15d0bdf7f9df8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a88c002902472720475c3db7d17f0e9891848e559c6cb75ba8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa167995e102b73db797734766d99f9bbaee20fe8c6fbc41308e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540c4dea9837918a90034213e504751a7178573b96bb423bcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d625a3b1500e87ce92fc2c3b4ce1a32d8f64eff36383a06cb08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4bb79e6838c649d36ca730dfb9f96a0e6d46b78438f416c980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000315fe785b343b0ac647b02eb2027275ca4fa43d6a842f191ac4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015bcc649bf7b7b15e2374843ee51e67f8eb798958964e59d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f784c42ef9f6f3685a967b0de276878e8a37c2e9c8bac56240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d96cb1b03a1b8907e46ad83b227566785c8b411ac55c3100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e0569059447652a3aaf928fbab0403e0d979d739bd70bb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022580ce2761be8b08719ae0d644d58be43f153b3a6b7ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c70009c48a18fd2bae005e3444ca288e46048ae4e63e2494000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f3381c401010687bebcbb6eb28dd6b3a0d8986c37018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe0f48ffc7d2423006627183aaf636633917febc7d0970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209364a47fb75b7ad7b6f7846de261481ab23be58db5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041085738df173e18af3158107a6c19322b3d60bf271e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bacc63463201ad5cfbb1d31815994b7ebdcf31301080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069098887e209c2b4ffe8a2f301b9c1bdf3e0fe4e93aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d76639d303ede34317ec5040a42790e8049dd5b8900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008565256af02c1f193f809e32b15272db2b30283d4c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007940bea26870386db1042c38d800e4937f650610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840a21e493a4e3cbb1e4cd557f798078084967be600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e18bf57b6c4e8a1564356b5284ee20b1c6b2cfe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064c0fe91d179202bb282615c0a5d5f00168e2530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001278910e60a0232abcae5da2461a6b30125bb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a78e81f23cc95cc11d3b9484ef1dc0817723000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001113df80b6845f2d47ff58f5382b2b6daad1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001965f8ac97cbd033ea87cee80c271eb6da3a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b13c47a0ad66884a911bd6fb7abea1416b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081cecf3a9c445ac92315d543da4c3e4202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fbdf72a6e34c1436cb757c87ba0428d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0d91c2356487e2aad6b2a0b56fe2c4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018ad90aadf53c11cc8579358f0489450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051781ed47914976e6cf50c1ba7711c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056f18b434e4a4cc8e5e3c9e6d951e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b75811bd7bb75a38eeca4b5900480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105af9bb22fd7d1b448975787a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f68198ca2cc1ad8bf2a7a63c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310d16292d2fcc1548f28cdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000627c2b263869410c53fc31b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a03d65c0c04d3cefc05aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac0dbe715012b7e14e71 0x920434f95766857e693ddbd1bbe375f281a98a82b4a3c26c98a2825e832158857ccffdb9cc9cbaa8f91ab73404715e 0x136fe3df813422b8e4b38149f6386d1acac559bcee7c7dc2a84ac0e75e2c3e92baa4d98c1ff63f068ffd96b0426a1cb,
  BSMonomPM.mk 56 15511931 0x687b165fce5b5babba50 true 0x56701e8845ce6ba7eacd58cf3318f9899687875e867bf2a709369b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2b0635461a956c897f03aea91725087e2389b1da1660c12d6cefc84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047fc0dedbda8a0694ad85b288b9fd0933a491dae16066a38a1780ee300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8ed3ccac645da15a7739d4fbf080cfd78e2daf15bcf4658d1efc01800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d522ad01d4f12f3bf20fd3af31d71eb82a6cd88c80743ce187650eb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab33d0f487ea3a57a5ab7d527bcdc0e7e5af0665a3d68ff72b2b2ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628b0edf4376951f5c3802ce140d5713282cc99c8a8cb14f2e804300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c6fa518ce399240a1b13bc5996754d79fa57f5d9b436fe124a33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001497d226fd0b4f1f97fab8c49c8d0d9f1b6915a19241b736000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109edeafd950fb388b687fb6a66382dd5c4873548e186616643ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f079bd3609f6ecb54f82f996dbd26605c5104c53e49b7c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000541d0a3c5f2a766175affc76d518c517901f7fd13beb1cd660080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000324628bc48f310961a8216a9cdb8f9d46b88af47c0e95c1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001648df5e91b6fddccf75b66b55e6ccea9ce0213ace6cb3b3492000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c21b4fb3746d2f2400d6bbc5d884884039c641afd53f6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d8bddd1c0123472b0074bc840b16d3ecdc78303fd66d41f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f9d9f176188d84da509a3bba9b21e713f3de065513c51c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d98112069c413ac14816df69324b00b33f4d1977d059df3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b8553a8660fbd3f8310cdb33393ecb40ee0df34def2ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e55cbb78bbf7fa902957b1d0b1281d7e94a67a1dbdc6b8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1551fa3a33d451b9d74183ace64941c609d211b141e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035649a602200c2a2c5f0cb8e39471cc75861a500c1de6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295815dac6a5488ff7e0499fa0d88a8567d233ee9e0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b671e1a56212dc9402eb8bd4f1d8ee45843128ee8680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d4ca31e7c36ea560bd5145058da3ce0b473189643e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fa44fe199ebaf63f1e5c787ab6d7b9d065dbb28d0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0a83e9d6c24dbe3804e435d61a053914215e02ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043af3b98e4b8a30ba87898396839ed5ba72ef43c0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122c8bd5030ff79af2a87b19dc8de8bb2e55a691c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e51714d82acf73dc8a91d132c2fa4256a8affa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012925c757ce446cbe60d04d458792f2ea592b130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b03dc6c9d356b7ba1f8c550f446bdc624c8810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de8090a52301f504d08ac26e8076970b7da0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7c80633d973b07ce34ad6ab8ad4c376b4ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000798dfdca2eec0ee19a3f56429974f9ec84c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073f76a09a0d9c648abfb1f3127860d7e8b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303885afbf2096ad308b9c56871131bf7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d6e31088200a4d90e6b65d583b7cb4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df277cf660f13ab3b0c800a5953db1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010cbd7d3feaac81e5277b6edd5d981c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031041e0db32099200872cd74da1de4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000466f39cf54ad191b7985d6c68f4bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095efcc59263e94c09ace359b330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001022432e5f2c3177a82614e64870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce6c9b9a04f545afa00e0563c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363dcfec68a48e40a9db7b26c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190129482c35f4b4ada62a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d7e46c20acab93caaad2e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f51b3310af7872681f7 0x2df704a71937a87ca2dc053ebda4b77ad9b4855605b8e15684e7e6ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223a4bdbaa7cd44eea0b3c620cb89c9caae0f4b9830594ba424209ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078d9fc9ffc74ca6b7fde313a3ca87cb7751070f3a9d4fbb80ab0c1ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca8d75090e9b649584acb41bb24b0cc6aa71e558c444367ebe0735a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8789e1b1baf05af498221d4a9f5b2f561c04a2d665ea71b071ef440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008692dbfb5956c98b9453d74c0fa7a1c5a5ca3b180b33ffe484650f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043ebdb1f2256e97a150f0fdabd30b94df53aba41bdb801aa3e5d0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026bb6b4116ff46278131757eea1fd514cee2e6193aad3188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc2e4a77bd67340041862353d0be0a32c3d32e0a1b185d0b43400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056aa4fb8f9c818f89d45c436df10b4e4ceeda2de78de65c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098bf762383b9106def51f4ded850a3ac8cdfeb59912758fc28dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eeb363064b6741883167054649c06f0cb73a7598da41688800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c5168ab8927dba6d130166cf32833af9ad007b7efc6cc4fba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043444e24930bd8c2e90d72d1468f4a466e3afdb723ac05f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaa632e72525a5790901b9773197dd660b8bb5b0402c91cf18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a5ad0fd7d0be016c50902301d54a5e5a29be59794edefe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002162df158f9e766b8b13aa99e3c1903c1cfaccd720e6f8660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303d244c38000dbf390f0128ce0b629393ed5c697a8e3358000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053a2b6b0fe94a3d6500869b06872c56cc09b51edebcdb30c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000d8e8da75da5f7a477f5edfd98ebf89f771a85b4390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5e567fd74151a46fb01634406e8fec8be8855a1ab1cc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000598762e9bca7c87dd31ec6710db567250b55be8da878e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102bd4608133b11dda584935130a84b7abc5269cb4e334000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001185432fe775702629d69b9f7d21cf1206b2bf2fe3bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013bff53c2c5d28cee6ecd3ef690c6ffe069e75136d640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274a098105a4818099f234e54e0e427aa3bf9baeca2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e5edd9ef60a6726ac2f00c5438d2b82fccbe9187c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040064bfc91060e26620dc74c29356a17ba28415dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e581639613158596b9d48096a8fa7a1bf3512c0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c635d0c89ded07061d31d76ea0aef7fb9bdfd9a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fa2edfef73f151bb7eda7e786956ac11c2f3080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042d825be19f42efe418c0f049442d806659d2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fafd3fc6dd134c3e4aa1c1e68957623dd6a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac826b24064c9afcfbf0b8a77eed996a5fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000297dae603d08f497ecfa8fe15907e85cf2a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ec834ee4864e4a29d18e80f906c3d1cab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001380d7d00cd68bd3181ad8409ff6e063a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bca6bda1f4c849600ee335b7f49c4aba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077b03395513ba78361fdb84377a16a780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae993a4779901d81ab21be30807e4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235608d3c1180153b77a2bcc2af8200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005616441fde562b11fb15b93325014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087b4c5a1e9e2a54e641e66939ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107fcbf15de3b331caec3f34bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e5d4e8240783f0d83e782658800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f494ad1ea5eb95ea15a49cc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005367279c13e8248c9913e5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044341aa3cb3acfff66f5a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000998058020af78639d0bd 0x62e3ca8e84b4fa53595a0832bc4c572809fb579d0068000e9d8c4ccf744810fea67e835163943cc40f86a54e2f16485 0x302243ba05271de3d8588b63b8350326a0da13a78099a12da396b3a76916468db2c00158d60764d16b2a4919ddf0063,
  BSMonomPM.mk 56 11577165 0x3ac17e70115467e8e5d8 true 0xfc0dea090f8bfc52f725ab5de06b3fd4f8005ef4d5bfce727e5e118000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a6dddf6615d67d6db5fc75805985e745d871745b554dba15774f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a35e5a0f5aab52f3674c904196328ced97429c5c51a6fc53b0b83ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002383cc177d54d718b4ae40e825d2d5bfcb70425b44f211d11676d840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8a1ca3b85ac0a7a2bd4568705dcecce7c88a1d9f7f700815017e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d620df8e61000cf38a77c81e20fb2a54fd981466b586fabdfce8c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029b7f15f410c2ec0906a4276e8368306606f462a0cfbdf50e0e87280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000232a5c6b5fd2bac2a6bba059579208271a2c77756f914c272d5ee9a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fcd718b42803347448eb231caa5921e571085bc072e4dd4426b520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034023a832114b31c1f01d90b0edc4088fca792d164969e9094368fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f231e2789af2458e750d6719503307ccfaa44f23da7407f03437000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320640bd77ddca65ad3ddde38413776304766133f3a2281a022c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4bf139109dee1190c27f3a0413849f09947918b68b9728fc18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000224abeeea497ee7edc6ba1b5011f8b99da10904fe91630072c2900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115d978314abe956de001e46daf55f15a3d622716b25c041a4a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c5d4324ac0a546517860adf6ef398adc57aa03b907a67d0918c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7dc176c0b0ed138187fd96789a60c324bdce1844ce6fa4a540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000737f98b7a0e1727c23a44ff9c55d526f9fe382904aed0424b5a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005913a8a26c40b9a8328b3a30c05762bdae3f9f9ef303b3020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002579ad7166142c0c9b68abbbc9348858b6da218678825c6ba8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008500f61552ed86eb77893498cb4e90d523309e81a1f49ac80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009caf18eba75d7cfb911e49624081c9581c5be337625df837700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fcfdb3a88ac2560f3d16f419ba6d36278f26b59e09f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021063de261e84dbd4636db5cd3e814f46586f000908904f4f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c305d15690354efc23d53f561f9846fc0b2a2c959cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059a231549f873370e4a5326f89942343bc9e99bab8285e14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e3361f91e65970f6a0dc151055de80b310b71b373330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2f2dd8f9b05d061513e8db520ce749a35236562a08bec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025058ea675e17c808e6af72dde40a4f0da56800d76440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000151c58799e45ef87b7b0937d905db55d227e4a494624880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a179d5b86a1dcadf0c6dc15d084833b871e8ee9d680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ced7e761b0f535e97d305318704eb31508faa59cc2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e1ade319b5a34bf07b24bb4892ce809087b76c5ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f14f08125277f4c7757292138a18eb78d9750e5ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea1b2551efdeb842029c376a81fe4d40415b6b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019edcea8d6bfd1b3a718b97a33a390558a1392642000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c27967be4fd975e8e70210fc1945627588fa600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109d0eb69c6fe148671b8ea20f1a00adcdd4f9300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006098c0155a63909abf7784813105a8978b8880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000817bc02a709e8af81d5f6b4c1f38a7f09e2cf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484c9162534be36c071319971f150ef999d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002faf0645e242dc43171ee2b24a567f42529800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026a75bdbd97851553362896974d7e315ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6340f6a687d117ff35fdeb3bc228718a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed6267bc246c4c76c0cbc365698429200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fb439769a1fdca34637c622389b7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004303e10e46f44cc5a923e7d3e6ebe400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092a616df07fddaade2bc67bce6b240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb37bc58d265c6554252f3ad869800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0cdeb8458d616f07b2b15b7a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002866b4e7ae4ee212e8c5d5793000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a38d7c6ce725d74b0202a7040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042d7a2c69f0049c108c936500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003622dc0a0e3845e3a82d9a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555999ea995f1afd25d7 0x1f81bd4121f17f8a5ee4b56bbc0d67fa9f000bde9ab7f9ce4fcbc23000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001788cd165603f046683363f95ffc3307c5d38489a54bba0a59c2e20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e6e1cee189769c1961a83ed2d82dc4131930e09add4d74835d15f980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000912f42e8705440c23f7c9c9df8bcba81e48c2b7514b3c09b4e3ca300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d7d6691c386e9a8ba42ae1532623d59cf03ddc1e722b53d359ffe400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006315437a32d2ea52e673daf00a8fd2874c23c7116fa294dbd75eeb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c2fcf72ee956fc272b4e3fa24faddcb00860880f5cd31df346d1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001798708c823f91a96a9e0ceca2caa111de20755f9c7beff1201b0b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026db016f4e26f453f9f4893282f184127cf42fc7cad6822fb86006400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d76cfaf76cc3fb129fc26023e1eb6805e5d8949f5d27acdf0f520200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001726f88c4b095ca06d4d423cd303ccada3bc2803c3b111bf638d9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000357821f7d6c5e9fc786b1a90ed2883650b3a693b9377c0986e87e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f56fe327b0cc5e698de22e52f77049de2b4d6058bbcd5ad822b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b05d702749709db1e0c2d31f1a45f3c41f1a9ee360fa16c3e30bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026302f8e7a7ec96d3fe62f9e2fba679dcf664e1cf8a989280ed5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000197f17a92b87ce743394cb5b41d1369a1eab2b87701be8f44b6c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074c182d8cc584183f5479a8aafce53b79f3daba8db4a12107ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba8d191baf4dbd5395b410448a6d08d1c853428da3b9afdd2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107b7b726131122bad423987bae1d1415aae693580dea3c06a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000439d87622b20fdffa0838db548b2ff0aeaf28d870081a61f64e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1cf9d982d13fe04e11579962d2cd5a04637ad67ce2f08840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ad9fff7fdaf9003d12820c142374f499059d7c7c787fe6388000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002514d426b052bd777d78ee158fc0f38ceaaebc29bb2587e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049e5c3ab21e4ddfd9b41c734145d514ca34af5f3e4515336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d77fd57a0186811e43faaa4bbb5521072122750ef109000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfaa82ba6e87061fc0bd737c91bbd4cf67ab6bc3b0b47e9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000903fb2465c7cd5f55b2a128a1ef164dcb032f0f25bbc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021fc82acb48a9b753a686a2075e5adcfd095d1f04426c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d62972bc1b750f9999d6633129ba55df238baab1aac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042078ef5048caa1bb11d49eb19682c03a1a5ed8897f4dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144b04914a8ff4b5a55db561cb5cdad96f3fb35547900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065d764186e7095e753a787ca505edc4f2b075b8f3c68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004904f610688c58e76e5cb531bdad93112a4162e9fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bb778f90e4ee1a39baf5a675aa53b3ea414ec5e2dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b580cd8e1e3c957749ebf6323ced77928412f269800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000754844e7e95b4a30b00e1fbdc1ae0b099d441b58e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d25caa8f262dac712b2620a869c39bbfd2a9f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055dcd96e7a32d19cff94d53a9914521610be40a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189a5cd49c35f91fc7a9541cf02a7d70ec5efa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003005e93d7ce228b19bc0a7985a0c9cd3c0d8e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ca538f8ad23abb0cdfe6d72737d58ef8be100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001457a4cb1233b916b6b1da42e168de2ecaa6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc8542a14ec29dc58aa4129b24cdbddcea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006864dd6d21a8f05f3f9e739087613988c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063c2582d3af23211cf80eee7c51d690520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e74507f0d67a24c812660891b109e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020aca5d0ffe392e19052f9d325a86760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054a72927b47c90e1d033cfdbc234f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008114f01b7b356a785f7ea9c7bc65e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa017e281e57929e1c0ef4ef8cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195070939c9c82b1302adc555a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002934df1dfaac4a25b46acd5030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039322ea2c76b8223abcbadb540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042d14155d7ae55c123131750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000397f2c38ad6834dd6391aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005191ea5f695f1badcce1 0x107f14d9f4d61c7d0f93817c024498b50fa706b4a2a9c972080ad07a61f4b988d378e0582a94b0618c6fec30a59da01 0x239d9e2345e6f064735b1aa1f052e3b30afc6408e729bab0179d67239e83c16cc7e85df0e55add7f15d6587dea67b1b,
  BSMonomPM.mk 56 9210359 0x3054084a4188950f63ec true 0x109d66f8b59e7312a9fb6488e85fae5d66b22f99e6a73b20485334960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040186bc52a4000038300b66baa563fd99bc25fd3fa7a17c361b94c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b388bcae672c1796c9dee0b40cf1ae4185307cbc0dd37f1c8ff01ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4c1aa531c1ea89679a4ebbad23661fb5b915afa94db8a62eec49300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f7208bf697ddf4ea4931ccf4dfec034c6f87244c583cb21d9ac26c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054de5baadb3a938c124d1b0edb11c15e28ab00bdc6877d87c17b58800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031c1e9f37bfbfd064c16c3857dc3b4b4dfa1fb5d5f24fa1ffe58ccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101191d3f73093ca9799385441f3e1abe9dacf0881f2d4a720fbcff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002782c21718af5dc4ae1958a65db133040a04c70288390e8fa0c765800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9113d5e80e702f8da09efc5aa9d3c43fff489b4bb3f46e530bc9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001396c13160a5cbf1479894e5d54bc1464c5991889f829a94c50d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c21cdbe7541d686ea1802c6bee4bb3755e490b7a85b1df45e5e6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068314e1d7682b3540503d6e011fe44d3bc7ae14275ec04ab2ab9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015108da3552435b6da68f5de4b8900f4bc97165e9cef9503d67d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186220c04c5a21ec2c89568231d496e11349befb4797c8a482fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be23da3636fa43a30579189b398edfef2aa4e1becb6129ff76ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000428a70fcd946770c7449f8afce12350ea6a67dc80a396055ca400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005400af811e3aa2679d1b0dac418ab6d19b994e38555c81bb664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087be58802d9e3b041937662e57ff4ce707bec9bd416520f06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dac153be543ca5f796d78fa9b2242edc23733633c7f94dbccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2ece48671c986155ae6ee0f76aa6ec0d4b958e119a60dd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000874836ae0866c9be36457370ea4451ed93d2f149687822d110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fde6a9441689ec8b8e42c5828ab429182d6f49ac04e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f284b5a649180f7692fc99a4633053f8d2de56397051cac80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107df844a89ba3e04fd0d0d25fc16c69bdf693569e9dd6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c9e9bc92f103288b590927fee6b58866b0051670159593c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002590e4c6fb5f9f7edf8788a06e1507f2b77a186edc810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd27d4de50ffc82349b7b5040b1afa6aea22e1c7d7db5b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7b0980f2dfdc6cce3d3e75ca083a0ce52dc451953800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a5ab3851d8ba4b462c65294de6e6703ff33a2ba59fda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000556c7ccedf98ce4ef47bee923d253606666978681c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027d3418cdb2b999dd04405b663542a85d53deb8f42ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d17b6360d851c7b5f4efdca38eb3f3b74f24f87400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f43f2f527808ee626b00dd27391338d8c6a6556580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321f63bf489577a2ecca8ec4a16ea54411416dce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b93dee75844cb4041bd8c0e20899c58e17b122a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057f56c79afc4a6d8020f68511e16141f6ea097000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ecfeceff97e1c5bdade70817d288cab7a0947f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c2dd2be88f2ad63ef1a0541717092fbc1818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107733ed07014c1241808ad987455f93df4c1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d7c1d451b9adf6841cabac1250c910331640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068d529992d91597903ec7421dbec7c8c48a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003898d0f989677c6dd62a303f8ef58f093800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ebeca5361e3f0bed39df0c2add72e5c9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e496955c2983bd2a59fb833e297e2f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b1df7f6ab36cebb0b01ac5214c15360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070d8741f1e2e328b4ba24c1e1a4c7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123646b209b8c2199060b42d02975a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017dc60e3368ba1e77106491fca15800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a7960c3fe3d922fa155b78e7410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a54021b8b806c81f1f5748ddc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000528a621da5e923fc7ed95d3c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004feadfb11a15a1a80d4f74f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004deacfd5697fc815d538ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fb2319ba74c2139250f 0x208d3129b18543aae5f7dc39817737ef2da572d516f1455524f2e9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000433683f18440ac707fa9339a4be22333170f60deb652d68a8afb2d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000261460f5ab7a7f5445556b45174411b902984fe08592062f3605b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000164224e301a5e134e70344fba0b788406db5f54cd7788627b37d11f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023bd797384276ca55b849ebd028c29108882bcbb6b3a4fc4cb5c8a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d4bc54ad3221ce5585b9e7b973ed09110a294215169f4870b9fce600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a18be805892530443d1b3e6dc62a0c723e497c10774e5ca8b4883200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f4c667c643386ba4a0a60e7106438e94fac476ba528a872244f8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001605913a8d028075fb7b993a8cd93c5ff57b8c313723eff73bbdfae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5b3e59b68edd049c49e9f405b8c84d28d2abdbe9574c45d4b94c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb250fcae1d6dca10363a9ee753c8823f01b6e28cccf92090a8b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd50c8e6d1a751bfa52a469c25678b35b00d606e5ef036ee1a9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000194da1fc5374b2db5eb89271e37d5bc4407f20402364bcef1e296c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000348980b2d02dd4c4c57b47a72bfcce30c2c35b9c3ce79dd44cbe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001058153e0a359561e264ff2539ba5d8d0620d8c7c33d7ed6578dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a752b3d7ae8cd88173a206deb3a5bbcc3088ebeb5c54c7ea14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008216f4410c936325e6612815ab967304c2498e99e78d413c960c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189b9b42ed0c2f9acb829c51310944db8037710ee15709980200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000334d3e381262ba76e9e9f011f71652a9717e3459d4f2b37d6ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bb9550efa40e4896b4131294227eeea9a1cb9548e5b351fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104433d3842853b6e5ab937ece579778593a74e3def98c9b270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba36f3e809339335f5614d2cf94cc49e7c40fa85acd6ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042ad84b84384339284161d6455a62278b53edb26b3ca297480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406c17beb99bc229dca24c163648468b37eabd8654329c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcc68c541bb475aa67bce43d2189d23cab88a715d29b83a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051519dd3d1d4e823ae35faebc2db4150765a36f7c2bbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c922b3d1cfceab6a259611f37a906a97fd95290c69556000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178176307151b9dd8452b3cc10384575dae411d4075f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e8e38e009ca5c99e55c929578766356747b042ea12544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098a68934322661cf81cb25de30faa13af222c6e262000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000857ad0b36e2d226adac547c1e02a495bb4d32cf6f15c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b3a2d6177b4cb73572e5be82dd34b326e6f309bae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2fab8966e5126c498498577d2f0dd65a91a0ce6fac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008416a3ce97b6ca5bb60afef0be13b747e22ffb6e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb80018ad9d551bf5caa59ff984449b2ae1dcce4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115c7cf2422a413f2958a10870d5dd815195eb92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097a6760be112333c67dbe690c0f171ad0789279800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000197c8f2e420a89f0b47bfb6a486c5bb73ef6520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d653e878467d8a6adc66afcc56653f204e45c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a46edd792b0e0da8799812b1cfe3f27ef5d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b24a68f82f58d6902c77f9966ea66dbb03e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013049b71b62d1797051d5c7da27dccf74eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebf6cc4f9684990ff69760e41d39132ca60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099e61b98ae76bc957d5269a9164685f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b75315548eacb52297e1c3ac12a61590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000364077a4458243f51ad2aa4a386392200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b537e73e8e5de8fc7d9f40aa7553a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7e447fdcc84516895f1c905d1f160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c37ebe23e4212edb835b619374280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270ac69d9e74b0c434a98422c7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d8858c177c68825870ee24f0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c42556a059b3eb10d7c70870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e6ec3cdc49710d9c1cd1da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e94262398fba8d61e060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004999a020074c21c5aec2 0x1157ddec7d69c2bfd38db1adc325671db9e74fbb46b98e840cffd9f43cc105ad4833a784430b295ec60318957ac7b2b 0x24d98eaf52bf6a7a3d3f391414f9ca0d65e5f1ed77ad6d4839aa58afd80ef5df53c53426989ae389ae374e1b5149fc2
]

private theorem bx_LL_2_hne :
    (bsSlice 8 4 raw_sep_bL_cL_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_LL_2_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice 8 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_2_r0) = true := by decide +kernel

private theorem bx_LL_2_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice (8 + 1) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_2_r1) = true := by decide +kernel

private theorem bx_LL_2_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice (8 + 2) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_2_r2) = true := by decide +kernel

private theorem bx_LL_2_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice ((8 + 2) + 1) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_2_r3) = true := by decide +kernel

private theorem bx_LL_2_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 8 4 raw_sep_bL_cL_2a_uvs) bx_LL_2_pms = true := by decide +kernel

private theorem bx_LL_2_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 1196 = true := by decide +kernel

private theorem bx_LL_2_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 448 = true := by decide +kernel

private theorem bx_LL_2_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 366 = true := by decide +kernel

private theorem bx_LL_2_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 362 = true := by decide +kernel

private theorem bx_LL_2_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 361 = true := by decide +kernel

private theorem bx_LL_2_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 351 = true := by decide +kernel

private theorem bx_LL_2_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 346 = true := by decide +kernel

private theorem bx_LL_2_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 355 = true := by decide +kernel

private theorem bx_LL_2_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 359 = true := by decide +kernel

private theorem bx_LL_2_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2.1 352 = true := by decide +kernel

private theorem bx_LL_2_hj :
    bsCheckConv80JoinFast bx_LL_2_pms ((bx_LL_2_r0 ++ bx_LL_2_r1) ++ (bx_LL_2_r2 ++ bx_LL_2_r3)) st_LL_bxc2 (1196 + 448) (366 + 362) (361 + 351) (346 + 355) (359 + 352) = true := by decide +kernel

theorem cert_LL_bxc2 :
    bTube2DEq (fStageBCxChunk true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_bxc2 = true :=
  cert_fStageBCxChunk_v10 true 8 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs lit_pURev_bpL_cL_2a
    bx_LL_2_r0 bx_LL_2_r1 bx_LL_2_r2 bx_LL_2_r3 bx_LL_2_pms st_LL_bxc2 1196 448 366 362 361 351 346 355 359 352
    eq_pURev_bpL_cL_2a bx_LL_2_hne bx_LL_2_hp0 bx_LL_2_hp1 bx_LL_2_hp2 bx_LL_2_hp3 bx_LL_2_hpm bx_LL_2_hs0 bx_LL_2_hs1 bx_LL_2_hs2 bx_LL_2_hs3 bx_LL_2_hs4 bx_LL_2_hs5 bx_LL_2_hs6 bx_LL_2_hs7 bx_LL_2_hs8 bx_LL_2_hs9 bx_LL_2_hj

end TruthMines.UnconditionalPrimeGaps
